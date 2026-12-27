import FormalConjectures.ErdosProblems.«827»
import Mathlib

/-! Geometric restrictions on chord pairings for Erdős 827, n_five_le.
This is local research. It does not prove the bound n 5 ≤ 37. -/
open EuclideanGeometry Erdos827 Finset
open scoped Classical ComplexConjugate
noncomputable section
namespace Chord827
def z : ℝ² ≃ₗᵢ[ℝ] ℂ := Complex.orthonormalBasisOneI.repr.symm

def dir (a b : ℝ²) : ℂ := (z a - z b) / conj (z a - z b)

lemma zn {a b : ℝ²} (h : a ≠ b) : z a - z b ≠ 0 :=
  sub_ne_zero.mpr (z.injective.ne h)

lemma conj_ne {w : ℂ} (h : w ≠ 0) : conj w ≠ 0 := by
  simpa using h

lemma dn {a b : ℝ²} (h : a ≠ b) : dir a b ≠ 0 :=
  div_ne_zero (zn h) (conj_ne (zn h))

lemma normid {a o : ℝ²} {r : ℝ} (h : dist a o = r) :
    (z a - z o) * conj (z a - z o) = (r : ℂ)^2 := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, ← dist_eq_norm, z.isometry.dist_eq, h,
    Complex.ofReal_pow]

lemma chord {a b o : ℝ²} {r : ℝ} (ab : a ≠ b) (ha : dist a o = r)
    (hb : dist b o = r) :
    dir a b * (r : ℂ)^2 = -(z a - z o) * (z b - z o) := by
  unfold dir
  rw [div_mul_eq_mul_div, div_eq_iff (conj_ne (zn ab))]
  have ea := normid ha
  have eb := normid hb
  simp only [map_sub] at ea eb ⊢
  linear_combination (z b - z o) * ea - (z a - z o) * eb

lemma centers {a b o p : ℝ²} {r : ℝ} (ab : a ≠ b) (op : o ≠ p)
    (ha : dist a o = r) (hb : dist b o = r)
    (ha' : dist a p = r) (hb' : dist b p = r) :
    z a + z b = z o + z p := by
  apply sub_eq_zero.mp
  apply (mul_eq_zero.mp (show (z o - z p) * (z a + z b - (z o + z p)) = 0 by
    linear_combination chord ab ha' hb' - chord ab ha hb)).resolve_left (zn op)

lemma offset {a b o : ℝ²} {r : ℝ} (ab : a ≠ b)
    (ha : dist a o = r) (hb : dist b o = r) : z a - z o ≠ 0 := by
  apply zn
  rintro rfl
  rw [dist_self] at ha
  exact ab (dist_eq_zero.mp (hb.trans ha.symm)).symm

lemma ratio {a b c o : ℝ²} {r : ℝ} (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (ha : dist a o = r) (hb : dist b o = r) (hc : dist c o = r) :
    dir a c / dir b c = (z a - z o) / (z b - z o) := by
  have rr : (r : ℂ) ≠ 0 := by
    have : r ≠ 0 := fun e => ab ((dist_eq_zero.mp (ha.trans e)).trans
      (dist_eq_zero.mp (hb.trans e)).symm)
    exact_mod_cast this
  rw [div_eq_div_iff (dn bc) (offset ab.symm hb ha)]
  apply mul_right_cancel₀ (pow_ne_zero 2 rr)
  linear_combination (z b - z o) * chord ac ha hc - (z a - z o) * chord bc hb hc

def Q (a b x : ℝ²) := dir a x / dir b x

def Same (a b x y : ℝ²) : Prop :=
  ∃ r, OnCircleOfRadius {a,b,x} r ∧ OnCircleOfRadius {a,b,y} r

variable {X S : Finset ℝ²} {a b c x y : ℝ²}

lemma distinct_centers (gen : InGeneralPosition (X : Set ℝ²))
    (ha : a ∈ X) (hb : b ∈ X) (hx : x ∈ X) (hy : y ∈ X)
    (ab : a ≠ b) (ax : a ≠ x) (ay : a ≠ y) (bx : b ≠ x) (by' : b ≠ y) (xy : x ≠ y)
    {o p : ℝ²} {r s : ℝ}
    (ho : ∀ i ∈ ({a,b,x} : Finset ℝ²), dist i o = r)
    (hp : ∀ i ∈ ({a,b,y} : Finset ℝ²), dist i p = s) : o ≠ p := by
  rintro rfl
  have rs := (ho a (by simp)).symm.trans (hp a (by simp))
  apply gen.2 (↑({a,b,x,y} : Finset ℝ²))
  · exact Finset.coe_subset.mpr (insert_subset ha (insert_subset hb
      (insert_subset hx (singleton_subset_iff.mpr hy))))
  · rw [Set.ncard_coe_finset]
    simp [ab,ax,ay,bx,by',xy]
  · refine ⟨o,r,?_⟩
    intro i hi
    simp only [mem_coe,mem_insert,mem_singleton] at hi
    rcases hi with rfl|rfl|rfl|rfl
    · exact ho _ (by simp)
    · exact ho _ (by simp)
    · exact ho _ (by simp)
    · exact (hp _ (by simp)).trans rs.symm

lemma same_prod (gen : InGeneralPosition (X : Set ℝ²))
    (ha : a ∈ X) (hb : b ∈ X) (hx : x ∈ X) (hy : y ∈ X)
    (ab : a ≠ b) (ax : a ≠ x) (ay : a ≠ y) (bx : b ≠ x) (by' : b ≠ y) (xy : x ≠ y)
    (h : Same a b x y) : Q a b x * Q a b y = 1 := by
  obtain ⟨r,⟨o,ho⟩,⟨p,hp⟩⟩ := h
  have op := distinct_centers gen ha hb hx hy ab ax ay bx by' xy ho hp
  have ao := ho a (by simp)
  have bo := ho b (by simp)
  have ap := hp a (by simp)
  have bp := hp b (by simp)
  have cen := centers ab op ao bo ap bp
  unfold Q
  rw [ratio ab ax bx ao bo (ho x (by simp)),ratio ab ay by' ap bp (hp y (by simp)),
    div_mul_div_comm, div_eq_one_iff_eq (mul_ne_zero (offset ab.symm bo ao) (offset ab.symm bp ap))]
  linear_combination (z a - z b) * cen

lemma circle_exists (gen : InGeneralPosition (X : Set ℝ²))
    (ha : a ∈ X) (hb : b ∈ X) (hx : x ∈ X) (ab : a ≠ b) (ax : a ≠ x) (bx : b ≠ x) :
    ∃ o : ℝ², ∃ r : ℝ, dist a o = r ∧ dist b o = r ∧ dist x o = r := by
  have hi : AffineIndependent ℝ ![a,b,x] :=
    affineIndependent_iff_not_collinear_set.mpr (gen.1 ha hb hx ab bx ax)
  obtain ⟨s,⟨_,hs⟩,_⟩ := hi.existsUnique_dist_eq
  exact ⟨s.center,s.radius, mem_sphere.mp (hs ⟨0,rfl⟩),mem_sphere.mp (hs ⟨1,rfl⟩),
    mem_sphere.mp (hs ⟨2,rfl⟩)⟩

lemma prod_same (gen : InGeneralPosition (X : Set ℝ²))
    (ha : a ∈ X) (hb : b ∈ X) (hx : x ∈ X) (hy : y ∈ X)
    (ab : a ≠ b) (ax : a ≠ x) (ay : a ≠ y) (bx : b ≠ x) (by' : b ≠ y)
    (h : Q a b x * Q a b y = 1) : Same a b x y := by
  obtain ⟨o,r,ao,bo,xo⟩ := circle_exists gen ha hb hx ab ax bx
  obtain ⟨p,s,ap,bp,yp⟩ := circle_exists gen ha hb hy ab ay by'
  unfold Q at h
  rw [ratio ab ax bx ao bo xo,ratio ab ay by' ap bp yp,
    div_mul_div_comm,div_eq_one_iff_eq (mul_ne_zero (offset ab.symm bo ao) (offset ab.symm bp ap))] at h
  have eq : z a - z o = -(z b - z p) := by
    apply sub_eq_zero.mp
    apply (mul_eq_zero.mp (show (z a - z b) * (z a - z o - -(z b - z p)) = 0 by
      linear_combination h)).resolve_left (zn ab)
  have rs : r = s := by
    have e := congrArg norm eq
    rwa [norm_neg,← dist_eq_norm,← dist_eq_norm,z.isometry.dist_eq,z.isometry.dist_eq,ao,bp] at e
  rw [←rs] at ap bp yp
  refine ⟨r,⟨o,?_⟩,⟨p,?_⟩⟩
  · simp [ao,bo,xo]
  · simp [ap,bp,yp]

/-- All third points in S paired with distinct partners on chord ab. -/
def Paired (a b : ℝ²) (S : Finset ℝ²) : Prop :=
  ∃ f : ℝ² → ℝ², ∀ x ∈ S, f x ∈ S ∧ f x ≠ x ∧ f (f x) = x ∧ Same a b x (f x)

def potential (S : Finset ℝ²) (a : ℝ²) := ∏ x ∈ S, dir a x

lemma invariant (gen : InGeneralPosition (X : Set ℝ²)) (sub : S ⊆ X)
    (ha : a ∈ X) (hb : b ∈ X) (ab : a ≠ b)
    (as' : a ∉ S) (bs : b ∉ S) (pairs : Paired a b S) :
    potential S a = potential S b := by
  obtain ⟨f,hf⟩ := pairs
  have val : (∏ x ∈ S, Q a b x) = 1 := by
    apply prod_involution (fun x _ => f x)
    · intro x hx
      obtain ⟨hy,ne,_,same⟩ := hf x hx
      exact same_prod gen ha hb (sub hx) (sub hy) ab
        (ne_of_mem_of_not_mem hx as').symm (ne_of_mem_of_not_mem hy as').symm
        (ne_of_mem_of_not_mem hx bs).symm (ne_of_mem_of_not_mem hy bs).symm ne.symm same
    · exact fun x hx _ => (hf x hx).2.1
    · exact fun x hx => (hf x hx).1
    · exact fun x hx => (hf x hx).2.2.1
  unfold Q at val
  rw [prod_div_distrib, div_eq_one_iff_eq (prod_ne_zero_iff.mpr fun x hx =>
    dn (ne_of_mem_of_not_mem hx bs).symm)] at val
  exact val

/-- Over the same outsider set S, perfect pairings on ab and ac
rule out exactly two unmatched outsiders on bc. -/
theorem close_two (gen : InGeneralPosition (X : Set ℝ²)) (sub : S ⊆ X)
    (ha : a ∈ X) (hb : b ∈ X) (hc : c ∈ X)
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (as' : a ∉ S) (bs : b ∉ S) (cs : c ∉ S)
    (left : Paired a b S) (right : Paired a c S)
    (hx : x ∈ S) (hy : y ∈ S) (xy : x ≠ y)
    (rest : Paired b c ((S.erase x).erase y)) : Same b c x y := by
  have e := (invariant gen sub ha hb ab as' bs left).symm.trans
    (invariant gen sub ha hc ac as' cs right)
  have inc : (S.erase x).erase y ⊆ S :=
    (erase_subset _ _).trans (erase_subset _ _)
  have part := invariant gen (inc.trans sub) hb hc bc
    (fun h => bs (inc h)) (fun h => cs (inc h)) rest
  have byx : y ∈ S.erase x := mem_erase.mpr ⟨xy.symm,hy⟩
  have expand (p : ℝ²) :
      potential S p = (dir p x * dir p y) * potential ((S.erase x).erase y) p := by
    unfold potential
    rw [mul_assoc,mul_prod_erase _ _ byx,mul_prod_erase _ _ hx]
  rw [expand b,expand c,part] at e
  have nonzero : potential ((S.erase x).erase y) c ≠ 0 :=
    prod_ne_zero_iff.mpr fun u hu => dn (ne_of_mem_of_not_mem (inc hu) cs).symm
  have bx := (ne_of_mem_of_not_mem hx bs).symm
  have by' := (ne_of_mem_of_not_mem hy bs).symm
  have cx := (ne_of_mem_of_not_mem hx cs).symm
  have cy := (ne_of_mem_of_not_mem hy cs).symm
  apply prod_same gen hb hc (sub hx) (sub hy) bc bx by' cx cy
  unfold Q
  rw [div_mul_div_comm,div_eq_one_iff_eq (mul_ne_zero (dn cx) (dn cy))]
  exact mul_right_cancel₀ nonzero e

#print axioms close_two

lemma dir_symm (a b : ℝ²) : dir a b = dir b a := by
  unfold dir
  rw [show z a - z b = -(z b - z a) by ring, map_neg, neg_div_neg_eq]

lemma Q_injective (gen : InGeneralPosition (X : Set ℝ²))
    (ha : a ∈ X) (hb : b ∈ X) (ab : a ≠ b)
    (hx : x ∈ X) (hy : y ∈ X)
    (ax : a ≠ x) (ay : a ≠ y) (bx : b ≠ x) (by' : b ≠ y)
    (eq : Q a b x = Q a b y) : x = y := by
  by_contra xy
  obtain ⟨o,r,ao,bo,xo⟩ := circle_exists gen ha hb hx ab ax bx
  obtain ⟨p,s,ap,bp,yp⟩ := circle_exists gen ha hb hy ab ay by'
  have op : o ≠ p :=
    distinct_centers gen ha hb hx hy ab ax ay bx by' xy
      (r := r) (s := s) (by simp [ao,bo,xo]) (by simp [ap,bp,yp])
  unfold Q at eq
  rw [ratio ab ax bx ao bo xo,ratio ab ay by' ap bp yp,
    div_eq_div_iff (offset ab.symm bo ao) (offset ab.symm bp ap)] at eq
  apply mul_ne_zero (zn ab) (zn op)
  linear_combination eq

def weight (X : Finset ℝ²) (a : ℝ²) := potential (X.erase a) a

lemma weight_ne (X : Finset ℝ²) (a : ℝ²) : weight X a ≠ 0 :=
  prod_ne_zero_iff.mpr fun _ h => dn (mem_erase.mp h).1.symm

/-- An edge has at most one such third point, even if it has many unpaired points. -/
def Candidate (X : Finset ℝ²) (a b x : ℝ²) : Prop :=
  x ∈ X ∧ a ≠ x ∧ b ≠ x ∧ weight X a * dir b x = weight X b * dir a x

theorem unique_candidate (gen : InGeneralPosition (X : Set ℝ²))
    (ha : a ∈ X) (hb : b ∈ X) (ab : a ≠ b)
    (left : Candidate X a b x) (right : Candidate X a b y) : x = y := by
  obtain ⟨hx,ax,bx,ex⟩ := left
  obtain ⟨hy,ay,by',ey⟩ := right
  apply Q_injective gen ha hb ab hx hy ax ay bx by'
  unfold Q
  rw [div_eq_div_iff (dn bx) (dn by')]
  apply mul_left_cancel₀ (weight_ne X b)
  linear_combination dir b x * ey - dir b y * ex

/-- Distinct endpoints whose third point is the same belong to the same
equivalence class for that third point. -/
theorem same_candidate (left : Candidate X a b x) (right : Candidate X a c x) :
    Candidate X b c x := by
  obtain ⟨hx,ax,bx,ex⟩ := left
  obtain ⟨_,_,cx,ey⟩ := right
  refine ⟨hx,bx,cx,?_⟩
  apply mul_right_cancel₀ (dn ax)
  linear_combination dir b x * ey - dir c x * ex

theorem triangle_candidate (ha : a ∈ X)
    (left : Candidate X a b c) (right : Candidate X a c b) : Candidate X b c a := by
  obtain ⟨_,ac,bc,ex⟩ := left
  obtain ⟨_,ab,_,ey⟩ := right
  refine ⟨ha,ab.symm,ac.symm,?_⟩
  rw [dir_symm c a, dir_symm b a]
  rw [dir_symm c b] at ey
  exact ex.symm.trans ey

def AllBut (X : Finset ℝ²) (a b x : ℝ²) : Prop :=
  x ∈ X ∧ a ≠ x ∧ b ≠ x ∧ Paired a b (((X.erase a).erase b).erase x)

lemma factor_weight (hb : b ∈ X) (hx : x ∈ X) (ab : a ≠ b) (ax : a ≠ x) (bx : b ≠ x) :
    weight X a = dir a b * (dir a x * potential (((X.erase a).erase b).erase x) a) := by
  have h₁ := mem_erase.mpr ⟨ab.symm,hb⟩
  have h₂ := mem_erase.mpr ⟨bx.symm,mem_erase.mpr ⟨ax.symm,hx⟩⟩
  unfold weight potential
  rw [mul_prod_erase _ _ h₂,mul_prod_erase _ _ h₁]

theorem forced (gen : InGeneralPosition (X : Set ℝ²)) (ha : a ∈ X) (hb : b ∈ X)
    (ab : a ≠ b) (pairs : AllBut X a b x) : Candidate X a b x := by
  obtain ⟨hx,ax,bx,h⟩ := pairs
  have sub : ((X.erase a).erase b).erase x ⊆ X :=
    (erase_subset _ _).trans ((erase_subset _ _).trans (erase_subset _ _))
  have p := invariant gen sub ha hb ab (by simp) (by simp) h
  refine ⟨hx,ax,bx,?_⟩
  rw [factor_weight hb hx ab ax bx, factor_weight ha hx ab.symm bx ax, dir_symm b a,
    erase_right_comm (s := X) (a := b) (b := a), p]
  ring

/-- In particular, for 37 points, if each edge of a triangle has 17 pairs,
exactly two of the three edges cannot leave this triangle unpaired. -/
theorem saturated_triangle (gen : InGeneralPosition (X : Set ℝ²))
    (ha : a ∈ X) (hb : b ∈ X) (hc : c ∈ X)
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (left : AllBut X a b c) (right : AllBut X a c b) (last : AllBut X b c x) :
    x = a :=
  unique_candidate gen hb hc bc (forced gen hb hc bc last)
    (triangle_candidate ha (forced gen ha hb ab left) (forced gen ha hc ac right))

#print axioms saturated_triangle
#print axioms same_candidate

/-- A wedge is counted only when the third side does not complete it. -/
def wedges (X : Finset ℝ²) (b c : ℝ²) :=
  X.filter fun a => AllBut X a b c ∧ AllBut X a c b ∧ ¬ AllBut X b c a

theorem wedge_bound (gen : InGeneralPosition (X : Set ℝ²))
    (hb : b ∈ X) (hc : c ∈ X) (bc : b ≠ c) :
    (wedges X b c).card ≤ if ∃ x, AllBut X b c x then 0 else 1 := by
  have cand (a : ℝ²) (h : a ∈ wedges X b c) : Candidate X b c a := by
    obtain ⟨ha,left,right,_⟩ := mem_filter.mp h
    exact triangle_candidate ha (forced gen ha hb right.2.1 left)
      (forced gen ha hc left.2.1 right)
  split
  · rename_i h
    obtain ⟨x,last⟩ := h
    have empty : wedges X b c = ∅ := by
      apply eq_empty_of_forall_notMem
      intro a ha
      have e := unique_candidate gen hb hc bc (forced gen hb hc bc last) (cand a ha)
      exact (mem_filter.mp ha).2.2.2 (e ▸ last)
    simp [empty]
  · exact card_le_one.mpr fun x hx y hy =>
      unique_candidate gen hb hc bc (cand x hx) (cand y hy)

#print axioms wedge_bound

/-- Opposite vertices of an equal-radius four-cycle in the link of a
sum to the same vector. The apex does not enter this sum. -/
theorem link_parallelogram (gen : InGeneralPosition (X : Set ℝ²))
    {d e : ℝ²} {r : ℝ}
    (ha : a ∈ X) (hb : b ∈ X) (hc : c ∈ X) (hd : d ∈ X) (he : e ∈ X)
    (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d) (ae : a ≠ e)
    (bc : b ≠ c) (bd : b ≠ d) (be : b ≠ e)
    (cd : c ≠ d) (ce : c ≠ e) (de : d ≠ e)
    (h₁ : OnCircleOfRadius {a,b,c} r) (h₂ : OnCircleOfRadius {a,c,d} r)
    (h₃ : OnCircleOfRadius {a,d,e} r) (h₄ : OnCircleOfRadius {a,e,b} r) :
    b + d = c + e := by
  obtain ⟨o,ho⟩ := h₁
  obtain ⟨p,hp⟩ := h₂
  obtain ⟨q,hq⟩ := h₃
  obtain ⟨w,hw⟩ := h₄
  have ho' : ∀ i ∈ ({a,c,b} : Finset ℝ²), dist i o = r := by
    rw [Finset.pair_comm c b]
    exact ho
  have hp' : ∀ i ∈ ({a,d,c} : Finset ℝ²), dist i p = r := by
    rw [Finset.pair_comm d c]
    exact hp
  have hq' : ∀ i ∈ ({a,e,d} : Finset ℝ²), dist i q = r := by
    rw [Finset.pair_comm e d]
    exact hq
  have hw' : ∀ i ∈ ({a,b,e} : Finset ℝ²), dist i w = r := by
    rw [Finset.pair_comm b e]
    exact hw
  have op := distinct_centers gen ha hc hb hd ac ab ad bc.symm cd bd ho' hp
  have pq := distinct_centers gen ha hd hc he ad ac ae cd.symm de ce hp' hq
  have qw := distinct_centers gen ha he hd hb ae ad ab de.symm be.symm bd.symm hq' hw
  have wo := distinct_centers gen ha hb he hc ab ae ac be bc ce.symm hw' ho
  have C := centers ac op (ho a (by simp)) (ho c (by simp)) (hp a (by simp)) (hp c (by simp))
  have D := centers ad pq (hp a (by simp)) (hp d (by simp)) (hq a (by simp)) (hq d (by simp))
  have E := centers ae qw (hq a (by simp)) (hq e (by simp)) (hw a (by simp)) (hw e (by simp))
  have B := centers ab wo (hw a (by simp)) (hw b (by simp)) (ho a (by simp)) (ho b (by simp))
  apply z.injective
  rw [map_add,map_add]
  linear_combination B + D - C - E

#print axioms link_parallelogram

lemma turn_dist (p y u o : ℝ²) (h : p + y = u) : dist p (u-o) = dist y o := by
  rw [←h,dist_eq_norm,dist_eq_norm,show p-(p+y-o) = -(y-o) by abel,norm_neg]

lemma diagonal (gen : InGeneralPosition (X : Set ℝ²)) {d : ℝ²}
    (ha : a ∈ X) (hb : b ∈ X) (hc : c ∈ X)
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (par : a+b = c+d) : Same a b c d := by
  obtain ⟨o,r,ao,bo,co⟩ := circle_exists gen ha hb hc ab ac bc
  have da := (turn_dist a b (a+b) o rfl).trans bo
  have db := (turn_dist b a (a+b) o (add_comm b a)).trans ao
  have dd := (turn_dist d c (a+b) o ((add_comm d c).trans par.symm)).trans co
  refine ⟨r,⟨o,?_⟩,⟨a+b-o,?_⟩⟩
  · simp [ao,bo,co]
  · intro i hi
    simp only [mem_insert,mem_singleton] at hi
    rcases hi with rfl | rfl | rfl
    · exact da
    · exact db
    · exact dd

theorem para_double (gen : InGeneralPosition (X : Set ℝ²)) {d : ℝ²}
    (ha : a ∈ X) (hb : b ∈ X) (hc : c ∈ X) (hd : d ∈ X)
    (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d) (bc : b ≠ c) (cd : c ≠ d)
    (par : a+b = c+d) : Same a b c d ∧ Same c d a b :=
  ⟨diagonal gen ha hb hc ab ac bc par,
    diagonal gen hc hd ha cd ac.symm ad.symm par.symm⟩

theorem para_cap (S : Finset ℝ²) (a b c : ℝ²) :
    (S.filter (fun x => x+a = b+c ∨ x+b = a+c ∨ x+c = a+b)).card ≤ 3 := by
  have sub : (S.filter (fun x => x+a = b+c ∨ x+b = a+c ∨ x+c = a+b)) ⊆
      ({b+c-a,a+c-b,a+b-c} : Finset ℝ²) := by
    intro x hx
    simpa only [mem_insert,mem_singleton,eq_sub_iff_add_eq] using (mem_filter.mp hx).2
  apply (card_le_card sub).trans
  have h₁ := card_insert_le (b+c-a) ({a+c-b,a+b-c} : Finset ℝ²)
  have h₂ := card_insert_le (a+c-b) ({a+b-c} : Finset ℝ²)
  rw [card_singleton] at h₂
  omega

#print axioms para_double
#print axioms para_cap
end Chord827

namespace Chord827.Audit
/- These are checks on parts of the paper argument in DenseCount.md.
The counting hypotheses in combine are NOT established here. -/
theorem path_coefficients :
    (45/90 + 60*(2/90+1/60) + 15*(3/90+2/60+1/30) : ℚ) = 13/3 ∧
    ((60+15)/6 + 15/5 : ℚ) = 31/2 := by norm_num

theorem shadow_pointwise (k : ℤ) (hk : 0 ≤ k) (le : k ≤ 5) :
    20 * (if 0 < k then 1 else 0) + 4*k*(k-1) + k*(k-1)*(5-k) ≤ 20*k := by
  interval_cases k <;> norm_num

theorem cycle_cost (q : ℤ) :
    15 * (2*q - 15) ≤ 4 * (q - 5) * (q - 6) := by
  nlinarith [sq_nonneg (4*q-37)]

theorem combine (P D B F L C₃ C₄ H e h σ J : ℤ)
    (pairs : P ≤ 11322) (dup : D ≤ P)
    (excess : 0 ≤ e)
    (path : 108*H ≤ 26*h + 93*e)
    (degree : 4*D ≤ 5*7770 + H + e)
    (variance : e + J ≤ σ)
    (shadow : 20*B + 8*σ + h ≤ 20*(25*D + 6*7770))
    (fresh : 2*F ≤ 15*23310 + L - 12*P + 6*C₃ + 4*C₄)
    (cycles : 15*C₃ + 10*C₄ ≤ 75*(P-D) + 2*J)
    (cover : 435897 ≤ B + F) :
    174492 + 2384*(P-D) + 4724*(11322-P) ≤ 130*L ∧ 1343 ≤ L := by
  have main : 174492 + 2384*(P-D) + 4724*(11322-P) ≤ 130*L := by
    linarith
  exact ⟨main, by omega⟩

theorem thin {ι : Type*} (s : Finset ι) (m : ι → ℕ)
    (cap : ∀ i ∈ s, m i ≤ 14) :
    (∑ i ∈ s, (m i : ℤ) * ((m i : ℤ) - 14)) ≤ 0 := by
  apply sum_nonpos
  intro i hi
  have := cap i hi
  exact mul_nonpos_of_nonneg_of_nonpos (by omega) (by omega)

#print axioms combine
#print axioms thin
#print axioms cycle_cost
#print axioms path_coefficients
#print axioms shadow_pointwise
#check (show (type_of% @Erdos827.erdos_827.variants.n_five_le) = (Erdos827.n 5 ≤ 37) from rfl)
end Chord827.Audit
