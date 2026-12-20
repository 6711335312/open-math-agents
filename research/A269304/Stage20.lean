-- A269304 | Partial results only. The coalescence conjecture remains open.
-- Standalone snapshot. Check separately with the OMA statement module built.
-- AI-assisted Lean 4.33.1 proof, @6711335312. Apache-2.0.
import OMAStatements.S_oeis_a269304
import Mathlib
open OMA.S_oeis_a269304

namespace Shadow269304

def P (n : ℕ) : ℕ := max 1 (n.primeFactors.sup id)
def c (n : ℕ) : ℕ := n / P n

def Visit (a x : ℕ) : Prop := ∃ i : ℕ, (step^[i]) a = x

def Shared (a b : ℕ) : Prop :=
  ∃ i j : ℕ, ∀ k : ℕ, (step^[i+k]) a = (step^[j+k]) b

def Near (D x y : ℕ) : Prop := x ≤ y+D ∧ y ≤ x+D

def Tracks (X D a b : ℕ) : Prop :=
  ∀ x : ℕ, Visit a x → X ≤ 2*x → x ≤ 4*X+D+1 →
    ∃ y : ℕ, Visit b y ∧ Near D x y

def Smooth (D n : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → p ∣ n → p ≤ D

def Twin (X D m n : ℕ) : Prop :=
  m < n ∧ n ≤ m+D ∧ X ≤ 4*m ∧ n ≤ 3*X ∧ Smooth D m ∧ Smooth D n

def Ticket (X D z : ℕ) : Prop :=
  ∃ s e h u v p q : ℕ,
    2*D < s ∧ 0 < e ∧ e ≤ 2*D ∧ 0 < h ∧
    (u ≤ D ∧ v ≤ D ∧ (u = 0 ∨ v = 0) ∧ 0 < u+v) ∧
    p.Prime ∧ q.Prime ∧
    h*s+u = q*e+v ∧ h*(s+e)+u = p*e+v ∧
    h*s^2 ≤ 6*e*X ∧ X ≤ 4*(p*s) ∧ X ≤ 4*(q*(s+e)) ∧
    (z = p*s ∨ z = q*(s+e)) ∧ c z ≤ s+e

def Eligible (X D z : ℕ) : Prop :=
  X ≤ 2*z ∧ z ≤ 2*X ∧ (c z ≤ 4*D ∨ Ticket X D z)

def Light (X D : ℕ) : Prop :=
  ∃ A : Finset ℕ, (∀ z : ℕ, Eligible X D z → z ∈ A) ∧
    (∑ z ∈ A, (c z+1)) < X

lemma step_eq (n : ℕ) : step n = n+c n+1 := rfl

lemma factor {n : ℕ} (hn : 1 < n) : (P n).Prime ∧ P n*c n = n := by
  obtain ⟨p,hp,he⟩ := Finset.exists_mem_eq_sup n.primeFactors
    (Nat.nonempty_primeFactors.mpr hn) id
  change n.primeFactors.sup id = p at he
  have h := Nat.prime_of_mem_primeFactors hp
  unfold c P
  rw [he,max_eq_right h.one_le]
  exact ⟨h,Nat.mul_div_cancel' (Nat.dvd_of_mem_primeFactors hp)⟩

lemma smooth_of_top {n D : ℕ} (hn : 0 < n) (h : P n ≤ D) : Smooth D n := by
  intro p hp hd
  have hm := Nat.mem_primeFactors.mpr ⟨hp,hd,by omega⟩
  have hl : p ≤ n.primeFactors.sup id := Finset.le_sup (f := id) hm
  exact hl.trans ((le_max_right _ _).trans h)

lemma visit_next {a x : ℕ} (hx : Visit a x) : Visit a (step x) := by
  obtain ⟨i,hi⟩ := hx
  exact ⟨i+1,by rw [Function.iterate_succ_apply',hi]⟩

lemma common_visit {a b x : ℕ} (ha : Visit a x) (hb : Visit b x) :
    Shared a b := by
  obtain ⟨i,hi⟩ := ha
  obtain ⟨j,hj⟩ := hb
  refine ⟨i,j,fun k => ?_⟩
  rw [Nat.add_comm i k,Nat.add_comm j k,
    Function.iterate_add_apply step k i,Function.iterate_add_apply step k j,hi,hj]

lemma run_lower (a i : ℕ) : a+i ≤ (step^[i]) a := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Function.iterate_succ_apply',step_eq]
    omega

lemma run_mono (a : ℕ) : Monotone (fun i : ℕ => (step^[i]) a) := by
  apply monotone_nat_of_le_succ
  intro i
  change (step^[i]) a ≤ (step^[i+1]) a
  rw [Function.iterate_succ_apply',step_eq]
  omega

lemma outside_gap {a x z : ℕ} (hx : Visit a x) (hz : Visit a z) :
    z ≤ x ∨ step x ≤ z := by
  obtain ⟨i,rfl⟩ := hx
  obtain ⟨j,rfl⟩ := hz
  rcases le_or_gt j i with h|h
  · exact Or.inl (run_mono a h)
  · have he : (step^[i+1]) a ≤ (step^[j]) a :=
      run_mono a (show i+1 ≤ j by omega)
    rw [Function.iterate_succ_apply'] at he
    exact Or.inr he

lemma bracket {a t : ℕ} (ha : a ≤ t) :
    ∃ x : ℕ, Visit a x ∧ x ≤ t ∧ t < step x := by
  classical
  have hex : ∃ i : ℕ, t < (step^[i]) a :=
    ⟨t+1,by have := run_lower a (t+1); omega⟩
  have hi := Nat.find_spec hex
  have hn : Nat.find hex ≠ 0 := by
    intro he
    rw [he] at hi
    change t < a at hi
    omega
  obtain ⟨j,hj⟩ : ∃ j : ℕ, Nat.find hex = j+1 :=
    ⟨Nat.find hex-1,by omega⟩
  have hprev := Nat.find_min hex (show j < Nat.find hex by omega)
  rw [hj,Function.iterate_succ_apply'] at hi
  exact ⟨(step^[j]) a,⟨j,rfl⟩,by omega,hi⟩

lemma matched_gap {a b X D x : ℕ} (hb : 2*b ≤ X)
    (hab : Tracks X D a b) (hba : Tracks X D b a)
    (hx : Visit a x) (hl : X ≤ 2*x) (hu : x ≤ 2*X)
    (hc : 4*D < c x) :
    ∃ y : ℕ, Visit b y ∧ Near D x y ∧ Near D (step x) (step y) := by
  have hs := step_eq x
  have hcx : c x ≤ x := Nat.div_le_self _ _
  obtain ⟨v,hv,hv0⟩ := hab x hx hl (by omega)
  obtain ⟨w,hw,hw0⟩ := hab (step x) (visit_next hx) (by omega) (by omega)
  unfold Near at hv0 hw0
  obtain ⟨y,hy,hy0,hy1⟩ := bracket (a := b) (t := x+D) (by omega)
  have hv1 := outside_gap hy hv
  have hw1 := outside_gap hy hw
  have hsy : step y ≤ w := by omega
  obtain ⟨r,hr,hr0⟩ := hba (step y) (visit_next hy) (by omega) (by omega)
  unfold Near at hr0
  have hr1 := outside_gap hx hr
  refine ⟨y,hy,?_,?_⟩ <;> unfold Near <;> omega

lemma common_small {D x y r : ℕ} (hne : x ≠ y) (h : Near D x y)
    (hx : r ∣ x) (hy : r ∣ y) : r ≤ D := by
  unfold Near at h
  rcases lt_or_gt_of_ne hne with hxy|hyx
  · have := Nat.le_of_dvd (by omega : 0 < y-x) (Nat.dvd_sub hy hx)
    omega
  · have := Nat.le_of_dvd (by omega : 0 < x-y) (Nat.dvd_sub hx hy)
    omega

lemma make_ticket {X D x y z s d p q : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hx : p*s = x) (hy : q*d = y)
    (hs : 2*D < s) (hsd : s < d) (hne : x ≠ y) (hpq : p ≠ q)
    (h0 : Near D x y) (h1 : Near D (x+s+1) (y+d+1))
    (hlx : X ≤ 4*x) (hly : X ≤ 4*y) (hux : x ≤ 3*X)
    (hz : z = x ∨ z = y) (hcz : c z ≤ d) : Ticket X D z := by
  unfold Near at h0 h1
  have hqp : q < p := by
    by_contra! hle
    have hh := Nat.mul_le_mul (show p+1 ≤ q by omega) hsd.le
    rw [add_mul,one_mul] at hh
    omega
  obtain ⟨e,he,hd⟩ : ∃ e : ℕ, 0 < e ∧ d = s+e :=
    ⟨d-s,by omega,by omega⟩
  obtain ⟨h,hh,hp0⟩ : ∃ h : ℕ, 0 < h ∧ p = q+h :=
    ⟨p-q,by omega,by omega⟩
  let u := y-x
  let v := x-y
  have huv : u ≤ D ∧ v ≤ D ∧ (u = 0 ∨ v = 0) ∧ 0 < u+v := by
    unfold u v
    omega
  have eq1 : h*s+u = q*e+v := by
    have eq : p*s+u = q*d+v := by unfold u v; omega
    rw [hp0,hd,add_mul,mul_add] at eq
    omega
  have eq2 : h*(s+e)+u = p*e+v := by
    rw [mul_add,hp0,add_mul]
    omega
  have hsmall : h*s ≤ 2*(q*e) := by
    have hl := Nat.mul_le_mul_right s (show 1 ≤ h by omega)
    rw [one_mul] at hl
    have hv := huv.2.1
    omega
  have hbound : h*s^2 ≤ 6*e*X := by
    calc
      h*s^2 = (h*s)*s := by ring
      _ ≤ (2*(q*e))*s := Nat.mul_le_mul_right s hsmall
      _ = (2*e)*(q*s) := by ring
      _ ≤ (2*e)*(p*s) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right s hqp.le)
      _ ≤ (2*e)*(3*X) := Nat.mul_le_mul_left _ (by omega)
      _ = 6*e*X := by ring
  refine ⟨s,e,h,u,v,p,q,hs,he,by omega,hh,huv,hp,hq,eq1,eq2,hbound,?_,?_,?_,?_⟩
  · rw [hx]
    exact hlx
  · rw [← hd,hy]
    exact hly
  · rw [hx,← hd,hy]
    exact hz
  · omega

lemma classify_gap {X D x y : ℕ} (hX : 8 ≤ X) (hD : 4*D ≤ X)
    (hl : X ≤ 2*x) (hu : x ≤ 2*X) (hc : 4*D < c x)
    (hne : x ≠ y) (h0 : Near D x y) (h1 : Near D (step x) (step y)) :
    Ticket X D x ∨ ∃ m n : ℕ, Twin X D m n := by
  rw [step_eq,step_eq] at h1
  unfold Near at h0 h1
  obtain ⟨hp,hx⟩ := factor (n := x) (by omega)
  obtain ⟨hq,hy⟩ := factor (n := y) (by omega)
  by_cases he : P x = P y
  · right
    have dx : P x ∣ x := ⟨c x,hx.symm⟩
    have dy : P x ∣ y := ⟨c y,by rw [he,hy]⟩
    have hs := common_small hne (D := D) h0 dx dy
    have sx := smooth_of_top (n := x) (by omega) hs
    have sy := smooth_of_top (n := y) (D := D) (by omega) (by omega)
    rcases lt_or_gt_of_ne hne with h|h
    · exact ⟨x,y,h,by omega,by omega,by omega,sx,sy⟩
    · exact ⟨y,x,h,by omega,by omega,by omega,sy,sx⟩
  · left
    rcases lt_trichotomy (c x) (c y) with h|h|h
    · exact make_ticket hp hq hx hy (by omega) h hne he h0 h1
        (by omega) (by omega) (by omega) (Or.inl rfl) h.le
    · have dx : c x ∣ x := ⟨P x,by rw [mul_comm,hx]⟩
      have dy : c x ∣ y := ⟨P y,by rw [h,mul_comm,hy]⟩
      have := common_small hne (D := D) h0 dx dy
      omega
    · exact make_ticket hq hp hy hx (by omega) h (Ne.symm hne) (Ne.symm he)
        ⟨h0.2,h0.1⟩ ⟨h1.2,h1.1⟩ (by omega) (by omega) (by omega)
        (Or.inr rfl) le_rfl

theorem twin_at_window {X D a b : ℕ} (hX : 8 ≤ X) (hD : 4*D ≤ X)
    (ha : 2*a ≤ X) (hb : 2*b ≤ X) (hab : Tracks X D a b)
    (hba : Tracks X D b a) (light : Light X D) (dis : ¬ Shared a b) :
    ∃ m n : ℕ, Twin X D m n := by
  classical
  obtain ⟨A,hA,hsmall⟩ := light
  by_contra hno
  let U (x : ℕ) := Finset.Ico x (step x)
  have sub : Finset.Ico X (2*X) ⊆ A.biUnion U := by
    intro t ht
    obtain ⟨ht0,ht1⟩ := Finset.mem_Ico.mp ht
    obtain ⟨x,hx,hxt,htx⟩ := bracket (a := a) (t := t) (by omega)
    have hl : X ≤ 2*x := by
      have hc : c x ≤ x := Nat.div_le_self _ _
      have he := step_eq x
      omega
    have hu : x ≤ 2*X := by omega
    have elig : Eligible X D x := by
      refine ⟨hl,hu,?_⟩
      by_cases hs : c x ≤ 4*D
      · exact Or.inl hs
      · obtain ⟨y,hy,h0,h1⟩ := matched_gap hb hab hba hx hl hu (by omega)
        have ne : x ≠ y := by
          intro he
          subst y
          exact dis (common_visit hx hy)
        exact Or.inr ((classify_gap hX hD hl hu (by omega) ne h0 h1).resolve_right hno)
    exact Finset.mem_biUnion.mpr ⟨x,hA x elig,Finset.mem_Ico.mpr ⟨hxt,htx⟩⟩
  have hbnd : (A.biUnion U).card ≤ ∑ x ∈ A, (U x).card := by
    apply Finset.card_biUnion_le
  have hu (x : ℕ) : (U x).card = c x+1 := by
    unfold U
    rw [Nat.card_Ico,step_eq]
    omega
  have hcard := (Finset.card_le_card sub).trans hbnd
  rw [Nat.card_Ico] at hcard
  simp only [hu] at hcard
  omega

def chunk (n p : ℕ) : ℕ := p^n.factorization p

def bin (B L n : ℕ) : ℕ :=
  ((Finset.range (L+1)).filter (fun i : ℕ => B^i ≤ n)).sup id

lemma bin_le (B L n : ℕ) : bin B L n ≤ L := by
  unfold bin
  apply Finset.sup_le
  intro i hi
  exact Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_filter.mp hi).1)

lemma bin_limits {B L n : ℕ} (hB : 0 < B) (hn : 0 < n) (hu : n ≤ B^L) :
    B^(bin B L n) ≤ n ∧ n ≤ B^(bin B L n)*B := by
  let I := (Finset.range (L+1)).filter (fun i : ℕ => B^i ≤ n)
  have hz : 0 ∈ I := Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (by omega),by rw [pow_zero]; omega⟩
  obtain ⟨i,hi,he⟩ := Finset.exists_mem_eq_sup I ⟨0,hz⟩ id
  change bin B L n = i at he
  have hil : i ≤ L := by rw [← he]; exact bin_le _ _ _
  have hip : B^i ≤ n := (Finset.mem_filter.mp hi).2
  rw [he]
  refine ⟨hip,?_⟩
  by_cases h : i < L
  · by_contra! hlt
    have hnext : i+1 ∈ I := Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (by omega),by rw [pow_succ]; exact hlt.le⟩
    have hle : i+1 ≤ bin B L n := Finset.le_sup (f := id) hnext
    omega
  · rw [show i = L by omega]
    have hm := Nat.mul_le_mul_left (B^L) (show 1 ≤ B by omega)
    rw [mul_one] at hm
    exact hu.trans hm

lemma chunk_bounds {n : ℕ} (hn : 0 < n) (p : ℕ) :
    0 < chunk n p ∧ chunk n p ≤ n := by
  have hd : chunk n p ∣ n := Nat.ordProj_dvd n p
  refine ⟨?_,Nat.le_of_dvd hn hd⟩
  by_contra! hz
  obtain ⟨v,hv⟩ := hd
  rw [show chunk n p = 0 by omega,zero_mul] at hv
  omega

lemma chunk_prod {D n : ℕ} (hn : 0 < n) (hs : Smooth D n) :
    (∏ p ∈ Finset.range (D+1), chunk n p) = n := by
  have sub : n.primeFactors ⊆ Finset.range (D+1) := by
    intro p hp
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le
      (hs p (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp)))
  have hprod : (∏ p ∈ n.primeFactors, chunk n p) = n :=
    Nat.prod_factorization_pow_eq_self (by omega)
  have he : (∏ p ∈ n.primeFactors, chunk n p) =
      ∏ p ∈ Finset.range (D+1), chunk n p := by
    apply Finset.prod_subset sub
    intro p _ hp
    have hz : n.factorization p = 0 := by
      by_contra hne
      have hm : p ∈ n.factorization.support := Finsupp.mem_support_iff.mpr hne
      exact hp (by simpa only [Nat.support_factorization] using hm)
    simp [chunk,hz]
  exact he.symm.trans hprod

lemma pair_dvd {a b u v : ℕ} (ha : a ∣ b) (hu : u ∣ v) : a*u ∣ b*v := by
  obtain ⟨k,hk⟩ := ha
  obtain ⟨l,hl⟩ := hu
  exact ⟨k*l,by rw [hk,hl]; ring⟩

lemma product_dvd (f g : ℕ → ℕ) (h : ∀ i : ℕ, f i ∣ g i) (A : Finset ℕ) :
    (∏ i ∈ A, f i) ∣ ∏ i ∈ A, g i := by
  induction A using Finset.induction_on with
  | empty => simp
  | @insert i A hi ih =>
    rw [Finset.prod_insert hi,Finset.prod_insert hi]
    exact pair_dvd (h i) ih

abbrev Row (D L : ℕ) := Fin (D+1) → Fin (L+1)

def row (B D L n : ℕ) : Row D L := fun p =>
  ⟨bin B L (chunk n p.val),Nat.lt_succ_of_le (bin_le _ _ _)⟩

lemma common_chunk {B D L m n : ℕ} (hB : 0 < B)
    (hm : 0 < m) (hn : 0 < n) (hmL : m ≤ B^L) (hnL : n ≤ B^L)
    (hsm : Smooth D m) (hsn : Smooth D n)
    (he : row B D L m = row B D L n) :
    ∃ g : ℕ, g ∣ m ∧ g ∣ n ∧ n ≤ B^(D+1)*g := by
  let u (p : ℕ) := p^(min (m.factorization p) (n.factorization p))
  let g := ∏ p ∈ Finset.range (D+1), u p
  have hmdiv : g ∣ m := by
    have hd := product_dvd u (chunk m)
      (fun p => pow_dvd_pow p (min_le_left (m.factorization p) (n.factorization p)))
      (Finset.range (D+1))
    rw [chunk_prod hm hsm] at hd
    exact hd
  have hndiv : g ∣ n := by
    have hd := product_dvd u (chunk n)
      (fun p => pow_dvd_pow p (min_le_right (m.factorization p) (n.factorization p)))
      (Finset.range (D+1))
    rw [chunk_prod hn hsn] at hd
    exact hd
  have hle (p : ℕ) (hp : p ∈ Finset.range (D+1)) : chunk n p ≤ B*u p := by
    have heq : bin B L (chunk m p) = bin B L (chunk n p) :=
      congrArg (fun t : Fin (L+1) => t.val)
        (congrFun he ⟨p,Finset.mem_range.mp hp⟩)
    have am := chunk_bounds hm p
    have an := chunk_bounds hn p
    have low := (bin_limits hB am.1 (am.2.trans hmL)).1
    have high := (bin_limits hB an.1 (an.2.trans hnL)).2
    rw [heq] at low
    rcases le_total (m.factorization p) (n.factorization p) with h|h
    · unfold u
      rw [min_eq_left h,mul_comm B]
      exact high.trans (Nat.mul_le_mul_right B low)
    · unfold u
      rw [min_eq_right h]
      change chunk n p ≤ B*chunk n p
      have ht := Nat.mul_le_mul_right (chunk n p) (show 1 ≤ B by omega)
      rw [one_mul] at ht
      exact ht
  refine ⟨g,hmdiv,hndiv,?_⟩
  calc
    n = ∏ p ∈ Finset.range (D+1), chunk n p := (chunk_prod hn hsn).symm
    _ ≤ ∏ p ∈ Finset.range (D+1), B*u p := Finset.prod_le_prod' hle
    _ = B^(D+1)*g := by
      simp only [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_range,g]

lemma determinant_gap {a b u v g k D R : ℕ}
    (hab : a < b) (hbd : b ≤ a+D) (hau : a < u) (huv : u < v)
    (he : b-a = v-u) (hga : g ∣ a) (hgu : g ∣ u)
    (hkb : k ∣ b) (hkv : k ∣ v) (hU : u ≤ R*g) (hV : v ≤ R*k)
    (large : R^2*D < v) : False := by
  obtain ⟨s,hs,hb,hv⟩ : ∃ s : ℕ, 0 < s ∧ b = a+s ∧ v = u+s :=
    ⟨b-a,by omega,by omega,by omega⟩
  obtain ⟨t,ht,hu⟩ : ∃ t : ℕ, 0 < t ∧ u = a+t :=
    ⟨u-a,by omega,by omega⟩
  have eq : u*b = a*v+t*s := by rw [hv,hb,hu]; ring
  have hd1 := pair_dvd hgu hkb
  have hd2 := pair_dvd hga hkv
  rw [eq] at hd1
  have hd3 : g*k ∣ t*s := (Nat.dvd_add_iff_right hd2).mpr hd1
  have hprod : g*k ≤ u*D :=
    (Nat.le_of_dvd (Nat.mul_pos ht hs) hd3).trans
      (Nat.mul_le_mul (by omega) (by omega))
  have bound : u*v ≤ u*(R^2*D) := by
    calc
      u*v ≤ (R*g)*(R*k) := Nat.mul_le_mul hU hV
      _ = R^2*(g*k) := by ring
      _ ≤ R^2*(u*D) := Nat.mul_le_mul_left _ hprod
      _ = u*(R^2*D) := by ring
  exact (Nat.mul_lt_mul_of_pos_left large (show 0 < u by omega)).not_ge bound

abbrev Code (D L : ℕ) := Fin (D+1) × Row D L × Row D L

def key (B D L m n : ℕ) : Code D L :=
  (⟨min (n-m) D,Nat.lt_succ_of_le (min_le_right _ _)⟩,
    row B D L m,row B D L n)

lemma incompatible_keys {B D L X Y m n u v : ℕ}
    (hB : 0 < B) (hX : 0 < X) (hsep : 16*X ≤ Y)
    (hcapX : 3*X ≤ B^L) (hcapY : 3*Y ≤ B^L)
    (hfloor : 4*((B^(D+1))^2*D) < Y)
    (hx : Twin X D m n) (hy : Twin Y D u v) :
    key B D L m n ≠ key B D L u v := by
  intro he
  obtain ⟨hmn,hnd,hlm,hun,hsm,hsn⟩ := hx
  obtain ⟨huv,hvd,hlu,huv0,hsu,hsv⟩ := hy
  have hd : min (n-m) D = min (v-u) D :=
    congrArg (fun w : Code D L => w.1.val) he
  rw [min_eq_left (show n-m ≤ D by omega),min_eq_left (show v-u ≤ D by omega)] at hd
  have hr1 : row B D L m = row B D L u :=
    congrArg (fun w : Code D L => w.2.1) he
  have hr2 : row B D L n = row B D L v :=
    congrArg (fun w : Code D L => w.2.2) he
  obtain ⟨g,hgm,hgu,hgu0⟩ := common_chunk hB (by omega) (by omega)
    (by omega) (by omega) hsm hsu hr1
  obtain ⟨k,hkn,hkv,hkv0⟩ := common_chunk hB (by omega) (by omega)
    (by omega) (by omega) hsn hsv hr2
  exact determinant_gap hmn hnd (by omega) huv hd hgm hgu hkn hkv
    hgu0 hkv0 (by omega)

def Window (a b B D L X : ℕ) : Prop :=
  8 ≤ X ∧ 4*D ≤ X ∧ 2*a ≤ X ∧ 2*b ≤ X ∧
  3*X ≤ B^L ∧ 4*((B^(D+1))^2*D) < X ∧
  Tracks X D a b ∧ Tracks X D b a ∧ Light X D

theorem finite_shadow_criterion {a b B D L : ℕ} (hB : 0 < B)
    (S : Finset ℕ) (book : Finset (Code D L))
    (windows : ∀ X ∈ S, Window a b B D L X)
    (sep : ∀ X ∈ S, ∀ Y ∈ S, X < Y → 16*X ≤ Y)
    (contains : ∀ X ∈ S, ∀ m n : ℕ, Twin X D m n → key B D L m n ∈ book)
    (size : book.card < S.card) : Shared a b := by
  classical
  by_contra dis
  have get (X : ℕ) (hX : X ∈ S) : ∃ m n : ℕ, Twin X D m n := by
    obtain ⟨h8,hD,ha,hb,_,_,hab,hba,light⟩ := windows X hX
    exact twin_at_window h8 hD ha hb hab hba light dis
  choose! m n hmn using get
  let f (X : ℕ) := key B D L (m X) (n X)
  have distinct (X Y : ℕ) (hX : X ∈ S) (hY : Y ∈ S) (hlt : X < Y) :
      f X ≠ f Y := by
    obtain ⟨h8,_,_,_,hcX,_,_,_,_⟩ := windows X hX
    obtain ⟨_,_,_,_,hcY,hfY,_,_,_⟩ := windows Y hY
    exact incompatible_keys hB (by omega) (sep X hX Y hY hlt)
      hcX hcY hfY (hmn X hX) (hmn Y hY)
  obtain ⟨X,hX,Y,hY,hne,he⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to size (f := f)
      (by intro Z hZ; exact contains Z hZ _ _ (hmn Z hZ))
  rcases lt_or_gt_of_ne hne with h|h
  · exact distinct X Y hX hY h he
  · exact distinct Y X hY hX h he.symm

lemma periodic_upper {T : ℕ} (f : ℕ → ℝ) (w : ℝ) (ht : 0 < T)
    (hw : 0 ≤ w) (hper : ∀ n : ℕ, f (T+n) = f n)
    (hmean : (∑ n ∈ Finset.range T, f n) = (T : ℝ)*w)
    (hle : ∀ n : ℕ, f n ≤ 1) (N : ℕ) :
    (∑ n ∈ Finset.range N, f n) ≤ (N : ℝ)*w+(T : ℝ) := by
  induction N using Nat.strong_induction_on with
  | h N ih =>
    by_cases h : N < T
    · calc
        (∑ n ∈ Finset.range N, f n) ≤ ∑ _n ∈ Finset.range N, (1 : ℝ) :=
          Finset.sum_le_sum (fun n _ => hle n)
        _ = (N : ℝ) := by simp
        _ ≤ (T : ℝ) := by exact_mod_cast h.le
        _ ≤ (N : ℝ)*w+(T : ℝ) :=
          le_add_of_nonneg_left (mul_nonneg (Nat.cast_nonneg _) hw)
    · have hi := ih (N-T) (by omega)
      have hn : T+(N-T) = N := by omega
      have hs := Finset.sum_range_add f T (N-T)
      rw [hn,hmean] at hs
      simp only [hper] at hs
      have hc : (T : ℝ)+((N-T : ℕ) : ℝ) = (N : ℝ) := by exact_mod_cast hn
      rw [hs]
      calc
        _ ≤ (T : ℝ)*w+(((N-T : ℕ) : ℝ)*w+(T : ℝ)) := add_le_add le_rfl hi
        _ = ((T : ℝ)+((N-T : ℕ) : ℝ))*w+(T : ℝ) := by ring
        _ = (N : ℝ)*w+(T : ℝ) := by rw [hc]

theorem periodic_square_bound (I S : Finset ℕ) (N R : ℕ)
    (f : ℕ → ℕ → ℝ) (w : ℕ → ℝ)
    (sub : S ⊆ Finset.range N)
    (hw : ∀ i ∈ I, 0 ≤ w i)
    (hit : ∀ n ∈ S, ∀ i ∈ I, f i n = w i)
    (hle : ∀ i ∈ I, ∀ j ∈ I, ∀ n : ℕ, f i n*f j n ≤ 1)
    (periods : ∀ i ∈ I, ∀ j ∈ I, ∃ T : ℕ, 0 < T ∧ T ≤ R^2 ∧
      (∀ n : ℕ, f i (T+n)*f j (T+n) = f i n*f j n) ∧
      (∑ n ∈ Finset.range T, f i n*f j n) =
        (T : ℝ)*(if i = j then w i else 0)) :
    (S.card : ℝ)*(∑ i ∈ I, w i)^2 ≤
      (N : ℝ)*(∑ i ∈ I, w i)+(I.card : ℝ)^2*(R : ℝ)^2 := by
  have corr (i : ℕ) (hi : i ∈ I) (j : ℕ) (hj : j ∈ I) :
      (∑ n ∈ Finset.range N, f i n*f j n) ≤
        (if i = j then (N : ℝ)*w i else 0)+(R : ℝ)^2 := by
    obtain ⟨T,ht,htr,hper,hmean⟩ := periods i hi j hj
    have hw0 : 0 ≤ (if i = j then w i else 0) := by
      split
      · exact hw i hi
      · exact le_rfl
    have hz := periodic_upper (fun n => f i n*f j n)
      (if i = j then w i else 0) ht hw0 hper hmean (hle i hi j hj) N
    have hb : (T : ℝ) ≤ (R : ℝ)^2 := by exact_mod_cast htr
    have he : (N : ℝ)*(if i = j then w i else 0) =
        (if i = j then (N : ℝ)*w i else 0) := by
      by_cases h : i = j <;> simp [h]
    rw [he] at hz
    exact hz.trans (add_le_add le_rfl hb)
  have rows (i : ℕ) (hi : i ∈ I) :
      (∑ j ∈ I, ∑ n ∈ Finset.range N, f i n*f j n) ≤
        (N : ℝ)*w i+(I.card : ℝ)*(R : ℝ)^2 := by
    calc
      _ ≤ ∑ j ∈ I, ((if i = j then (N : ℝ)*w i else 0)+(R : ℝ)^2) :=
        Finset.sum_le_sum (corr i hi)
      _ = _ := by rw [Finset.sum_add_distrib]; simp [hi]
  have vals (n : ℕ) (hn : n ∈ S) :
      (∑ i ∈ I, f i n) = ∑ i ∈ I, w i := Finset.sum_congr rfl (hit n hn)
  calc
    (S.card : ℝ)*(∑ i ∈ I, w i)^2 =
        ∑ _n ∈ S, (∑ i ∈ I, w i)^2 := by simp
    _ = ∑ n ∈ S, (∑ i ∈ I, f i n)^2 := by
      apply Finset.sum_congr rfl
      intro n hn
      rw [vals n hn]
    _ ≤ ∑ n ∈ Finset.range N, (∑ i ∈ I, f i n)^2 :=
      Finset.sum_le_sum_of_subset_of_nonneg sub (by
        intro n _ _
        exact sq_nonneg _)
    _ = ∑ n ∈ Finset.range N, ∑ i ∈ I, ∑ j ∈ I, f i n*f j n := by
      apply Finset.sum_congr rfl
      intro n _
      rw [pow_two,Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.mul_sum]
    _ = ∑ i ∈ I, ∑ j ∈ I, ∑ n ∈ Finset.range N, f i n*f j n := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_comm]
    _ ≤ ∑ i ∈ I, ((N : ℝ)*w i+(I.card : ℝ)*(R : ℝ)^2) :=
      Finset.sum_le_sum rows
    _ = (N : ℝ)*(∑ i ∈ I, w i)+(I.card : ℝ)^2*(R : ℝ)^2 := by
      rw [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,nsmul_eq_mul]
      ring

end Shadow269304
