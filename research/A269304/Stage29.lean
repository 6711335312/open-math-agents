-- A269304 | Partial results only. The coalescence conjecture remains open.
-- Standalone snapshot. Check separately with the OMA statement module built.
-- AI-assisted Lean 4.33.1 proof, @6711335312. Apache-2.0.
import OMAStatements.S_oeis_a269304
import Mathlib
open OMA.S_oeis_a269304

namespace OMA.S_oeis_a269304

def topE269 (n : ℕ) : ℕ := max 1 (n.primeFactors.sup id)

def tagE269 (x i : ℕ) : ℕ := topE269 ((step^[i]) x)

def invE269 (p : ℕ → ℕ) (i : ℕ) : ℚ := 1 / (p i : ℚ)

def firstE269 (t : ℕ → ℕ) (s : Finset ℕ) : ℕ :=
  if h : s.Nonempty then (s.image t).min' (h.image t) else 0

def atomE269 (z : ℚ) (t : ℕ → ℕ) (w : ℕ → ℚ) (s : Finset ℕ) : ℚ :=
  (z + (firstE269 t s : ℚ)) * ∏ i ∈ s, w i

def accumE269 (z : ℚ) (t : ℕ → ℕ) (w : ℕ → ℚ) (A : Finset ℕ) : ℚ :=
  ∑ s ∈ A.powerset, atomE269 z t w s

def costE269 (d : ℕ) (t : ℕ → ℕ) (s : Finset ℕ) : ℚ :=
  if s = ∅ then 0 else (d : ℚ) + (firstE269 t s : ℚ) - (firstE269 id s : ℚ)

def entryE269 (d : ℕ) (t : ℕ → ℕ) (w : ℕ → ℚ) (s : Finset ℕ) : ℚ :=
  costE269 d t s * ∏ i ∈ s, w i

def energyE269 (d : ℕ) (t : ℕ → ℕ) (w : ℕ → ℚ) (A : Finset ℕ) : ℚ :=
  ∑ s ∈ A.powerset, entryE269 d t w s

def denomE269 (p : ℕ → ℕ) (A : Finset ℕ) : ℕ := ∏ i ∈ A, p i

def cutE269 (p : ℕ → ℕ) (m d : ℕ) (A : Finset ℕ) : Prop :=
  A ⊆ Finset.range m ∧
  ∀ i < m, i ∉ A → denomE269 p A * (d+m) * 2^m < p i

lemma first_nilE269 (t : ℕ → ℕ) : firstE269 t ∅ = 0 := by
  simp [firstE269]

lemma first_memE269 (t : ℕ → ℕ) {s : Finset ℕ} (h : s.Nonempty) :
    ∃ i ∈ s, t i = firstE269 t s := by
  unfold firstE269
  rw [dif_pos h]
  exact Finset.mem_image.mp (Finset.min'_mem (s.image t) (h.image t))

lemma first_leE269 (t : ℕ → ℕ) {s : Finset ℕ} {i : ℕ} (hi : i ∈ s) :
    firstE269 t s ≤ t i := by
  have h : s.Nonempty := ⟨i,hi⟩
  unfold firstE269
  rw [dif_pos h]
  exact Finset.min'_le _ _ (Finset.mem_image_of_mem t hi)

lemma first_singleE269 (t : ℕ → ℕ) (i : ℕ) : firstE269 t {i} = t i := by
  obtain ⟨j,hj,e⟩ := first_memE269 t (Finset.singleton_nonempty i)
  have h : j = i := Finset.mem_singleton.mp hj
  subst j
  exact e.symm

lemma first_lateE269 (t : ℕ → ℕ) {s : Finset ℕ} {i : ℕ}
    (h : s.Nonempty) (hl : ∀ j ∈ s, t j ≤ t i) :
    firstE269 t (insert i s) = firstE269 t s := by
  obtain ⟨a,ha,ea⟩ := first_memE269 t h
  obtain ⟨b,hb,eb⟩ := first_memE269 t (Finset.insert_nonempty i s)
  apply le_antisymm
  · rw [← ea]
    exact first_leE269 t (Finset.mem_insert.mpr (Or.inr ha))
  · rw [← eb]
    rcases Finset.mem_insert.mp hb with he|he
    · rw [he,← ea]
      exact hl a ha
    · exact first_leE269 t he

lemma powerset_insertE269 {A : Finset ℕ} {i : ℕ} (hi : i ∉ A)
    (f : Finset ℕ → ℚ) :
    (∑ s ∈ (insert i A : Finset ℕ).powerset, f s) =
      (∑ s ∈ A.powerset, f s) + ∑ s ∈ A.powerset, f (insert i s) := by
  let g : Finset ℕ → Finset ℕ := fun s => insert i s
  have avoid (s : Finset ℕ) (hs : s ∈ A.powerset) : i ∉ s :=
    fun h => hi (Finset.mem_powerset.mp hs h)
  have decomp : (insert i A : Finset ℕ).powerset =
      A.powerset ∪ A.powerset.image g := by
    ext s
    constructor
    · intro hs
      have hsub := Finset.mem_powerset.mp hs
      apply Finset.mem_union.mpr
      by_cases h : i ∈ s
      · right
        refine Finset.mem_image.mpr ⟨s.erase i,Finset.mem_powerset.mpr ?_,?_⟩
        · intro j hj
          obtain ⟨hne,hjs⟩ := Finset.mem_erase.mp hj
          exact (Finset.mem_insert.mp (hsub hjs)).resolve_left hne
        · exact Finset.insert_erase h
      · left
        apply Finset.mem_powerset.mpr
        intro j hj
        rcases Finset.mem_insert.mp (hsub hj) with e|e
        · subst j
          exact False.elim (h hj)
        · exact e
    · intro hs
      apply Finset.mem_powerset.mpr
      rcases Finset.mem_union.mp hs with hs|hs
      · intro j hj
        exact Finset.mem_insert.mpr (Or.inr (Finset.mem_powerset.mp hs hj))
      · obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hs
        intro j hj
        rcases Finset.mem_insert.mp hj with e|e
        · exact Finset.mem_insert.mpr (Or.inl e)
        · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_powerset.mp hv e))
  have dis : Disjoint A.powerset (A.powerset.image g) := by
    apply Finset.disjoint_left.mpr
    intro s hs hg
    obtain ⟨v,_,e⟩ := Finset.mem_image.mp hg
    apply avoid s hs
    rw [← e]
    exact Finset.mem_insert_self _ _
  have inj : Set.InjOn g ↑A.powerset := by
    intro s hs v hv e
    have es : (g s).erase i = s := Finset.erase_insert (avoid s hs)
    have ev : (g v).erase i = v := Finset.erase_insert (avoid v hv)
    exact es.symm.trans ((congrArg (fun u : Finset ℕ => u.erase i) e).trans ev)
  rw [decomp,Finset.sum_union dis,Finset.sum_image inj]

lemma accum_insertE269 (z : ℚ) (t : ℕ → ℕ) (w : ℕ → ℚ)
    {A : Finset ℕ} {i : ℕ} (hi : i ∉ A) (hl : ∀ j ∈ A, t j ≤ t i) :
    accumE269 z t w (insert i A) =
      (1+w i)*accumE269 z t w A + w i*(t i : ℚ) := by
  have hterm (s : Finset ℕ) (hs : s ∈ A.powerset) :
      atomE269 z t w (insert i s) = w i * atomE269 z t w s +
        (if s = ∅ then w i*(t i : ℚ) else 0) := by
    by_cases e : s = ∅
    · subst s
      rw [if_pos rfl]
      change atomE269 z t w {i} = _
      unfold atomE269
      rw [first_singleE269,first_nilE269,Finset.prod_singleton,Finset.prod_empty,
        Nat.cast_zero]
      ring
    · have hn := Finset.nonempty_iff_ne_empty.mpr e
      have his : i ∉ s := fun h => hi (Finset.mem_powerset.mp hs h)
      have hle (j : ℕ) (hj : j ∈ s) : t j ≤ t i :=
        hl j (Finset.mem_powerset.mp hs hj)
      rw [if_neg e,add_zero]
      unfold atomE269
      rw [first_lateE269 t hn hle,Finset.prod_insert his]
      ring
  have hh : (∑ s ∈ A.powerset, atomE269 z t w (insert i s)) =
      ∑ s ∈ A.powerset, (w i * atomE269 z t w s +
        (if s = ∅ then w i*(t i : ℚ) else 0)) := Finset.sum_congr rfl hterm
  have h0 : (∑ s ∈ A.powerset, if s = ∅ then w i*(t i : ℚ) else 0) =
      w i*(t i : ℚ) := by simp
  unfold accumE269
  rw [powerset_insertE269 hi,hh,Finset.sum_add_distrib,← Finset.mul_sum,h0]
  ring

lemma energy_diffE269 (z : ℚ) (d : ℕ) (t : ℕ → ℕ) (w : ℕ → ℚ)
    (A : Finset ℕ) :
    energyE269 d t w A = accumE269 (z+(d : ℚ)) t w A -
      accumE269 z id w A - (d : ℚ) := by
  have ht (s : Finset ℕ) : entryE269 d t w s =
      atomE269 (z+(d : ℚ)) t w s - atomE269 z id w s -
        (if s = ∅ then (d : ℚ) else 0) := by
    by_cases h : s = ∅
    · subst s
      unfold entryE269 costE269 atomE269
      rw [if_pos rfl,if_pos rfl,first_nilE269,first_nilE269,
        Nat.cast_zero,Finset.prod_empty]
      ring
    · simp only [entryE269,costE269,atomE269,if_neg h]
      ring
  have hz : (∑ s ∈ A.powerset, if s = ∅ then (d : ℚ) else 0) =
      (d : ℚ) := by simp
  unfold energyE269 accumE269
  simp only [ht,Finset.sum_sub_distrib,hz]

lemma top_posE269 (n : ℕ) : 0 < topE269 n :=
  lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)

lemma factorE269 {n : ℕ} (hn : 1 < n) :
    topE269 n * (n / topE269 n) = n := by
  obtain ⟨p,hp,he⟩ := Finset.exists_mem_eq_sup n.primeFactors
    (Nat.nonempty_primeFactors.mpr hn) id
  change n.primeFactors.sup id = p at he
  have h := Nat.prime_of_mem_primeFactors hp
  unfold topE269
  rw [he,max_eq_right h.one_le]
  exact Nat.mul_div_cancel' (Nat.dvd_of_mem_primeFactors hp)

lemma lowerE269 (x i : ℕ) : x ≤ (step^[i]) x := by
  induction i with
  | zero => exact le_rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    have h (n : ℕ) : n < step n :=
      Nat.lt_succ_of_le (Nat.le_add_right n (n / topE269 n))
    exact ih.trans (h _).le

lemma rateE269 {x : ℕ} (hx : 1 < x) (i : ℕ) :
    ((step^[i+1]) x : ℚ) =
      (1 + 1 / (tagE269 x i : ℚ)) * ((step^[i]) x : ℚ) + 1 := by
  rw [Function.iterate_succ_apply']
  let n := (step^[i]) x
  have hn : 1 < n := hx.trans_le (lowerE269 x i)
  have hf := factorE269 hn
  have he : (topE269 n : ℚ) * ((n / topE269 n : ℕ) : ℚ) = (n : ℚ) := by
    exact_mod_cast hf
  have hp : (topE269 n : ℚ) ≠ 0 := by exact_mod_cast (top_posE269 n).ne'
  have hd : (1 / (topE269 n : ℚ)) * (n : ℚ) =
      ((n / topE269 n : ℕ) : ℚ) := by
    rw [one_div,← he,← mul_assoc,inv_mul_cancel₀ hp,one_mul]
  change (step n : ℚ) = (1 + 1 / (topE269 n : ℚ)) * (n : ℚ) + 1
  rw [show step n = n + n / topE269 n + 1 by rfl,
    Nat.cast_add,Nat.cast_add,Nat.cast_one,add_mul,one_mul,hd]

lemma orbit_evalE269 {x m : ℕ} (hx : 1 < x) (t u : ℕ → ℕ) (w : ℕ → ℚ)
    (ht : ∀ i < m, t (u i) = i)
    (hw : ∀ i < m, w (u i) = 1 / (tagE269 x i : ℚ)) :
    ((step^[m]) x : ℚ) = accumE269 (x : ℚ) t w ((Finset.range m).image u) +
      (m : ℚ) := by
  induction m with
  | zero => simp [accumE269,atomE269,first_nilE269]
  | succ m ih =>
    have hn : u m ∉ (Finset.range m).image u := by
      intro h
      obtain ⟨i,hi,e⟩ := Finset.mem_image.mp h
      have him := Finset.mem_range.mp hi
      have f := congrArg t e
      rw [ht i (by omega),ht m (by omega)] at f
      omega
    have hl (j : ℕ) (hj : j ∈ (Finset.range m).image u) : t j ≤ t (u m) := by
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hj
      have him := Finset.mem_range.mp hi
      rw [ht i (by omega),ht m (by omega)]
      omega
    have e := ih (fun i hi => ht i (by omega)) (fun i hi => hw i (by omega))
    have hs : ((step^[m+1]) x : ℚ) =
        (1+w (u m))*((step^[m]) x : ℚ)+1 := by
      rw [hw m (by omega)]
      exact rateE269 hx m
    rw [hs,e,Finset.range_add_one,Finset.image_insert,
      accum_insertE269 (x : ℚ) t w hn hl,ht m (by omega),Nat.cast_add,Nat.cast_one]
    ring

lemma actual_zeroE269 {x d m : ℕ} (hx : 1 < x) (π : Equiv.Perm ℕ)
    (hπ : ∀ i, π i < m ↔ i < m)
    (hmatch : ∀ i < m, tagE269 x i = tagE269 (x+d) (π i))
    (hoff : (step^[m]) (x+d) = (step^[m]) x+d) :
    energyE269 d π (invE269 (tagE269 x)) (Finset.range m) = 0 := by
  let w := invE269 (tagE269 x)
  have X := orbit_evalE269 (m := m) hx id id w (fun _ _ => rfl) (fun _ _ => rfl)
  have him : (Finset.range m).image (id : ℕ → ℕ) = Finset.range m := by
    ext i
    simp
  rw [him] at X
  have hinv (i : ℕ) (hi : i < m) : π.symm i < m :=
    (hπ _).mp (by simpa using hi)
  have hyw (i : ℕ) (hi : i < m) : w (π.symm i) =
      1 / (tagE269 (x+d) i : ℚ) := by
    have h := hmatch _ (hinv i hi)
    rw [π.apply_symm_apply] at h
    change 1 / (tagE269 x (π.symm i) : ℚ) = _
    rw [h]
  have Y := orbit_evalE269 (x := x+d) (m := m) (by omega) π π.symm w
    (fun i _ => π.apply_symm_apply i) hyw
  have him' : (Finset.range m).image π.symm = Finset.range m := by
    ext i
    constructor
    · intro h
      obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp h
      exact Finset.mem_range.mpr (hinv j (Finset.mem_range.mp hj))
    · intro h
      exact Finset.mem_image.mpr ⟨π i,Finset.mem_range.mpr
        ((hπ i).mpr (Finset.mem_range.mp h)),π.symm_apply_apply i⟩
  simp only [him',hoff,Nat.cast_add] at Y
  change energyE269 d π w (Finset.range m) = 0
  rw [energy_diffE269 (x : ℚ)]
  linarith only [X,Y]

lemma freshE269 {A B s : Finset ℕ} (h : s ∈ B.powerset \ A.powerset) :
    s ⊆ B ∧ ∃ i ∈ s, i ∉ A := by
  obtain ⟨hb,ha⟩ := Finset.mem_sdiff.mp h
  refine ⟨Finset.mem_powerset.mp hb,?_⟩
  by_contra! bad
  exact ha (Finset.mem_powerset.mpr (fun i hi => bad i hi))

lemma cost_nonnegE269 {d : ℕ} {t : ℕ → ℕ} {s : Finset ℕ}
    (hs : s.Nonempty) (h : firstE269 id s ≤ d + firstE269 t s) :
    0 ≤ costE269 d t s := by
  rw [costE269,if_neg hs.ne_empty]
  apply sub_nonneg.mpr
  exact_mod_cast h

lemma cost_singleE269 {d i : ℕ} {t : ℕ → ℕ} (h : i < d+t i) :
    0 < costE269 d t {i} := by
  rw [costE269,if_neg (Finset.singleton_ne_empty _),first_singleE269,first_singleE269]
  change 0 < (d : ℚ) + (t i : ℚ) - (i : ℚ)
  apply sub_pos.mpr
  exact_mod_cast h

lemma energy_riseE269 {d : ℕ} {t : ℕ → ℕ} {w : ℕ → ℚ}
    {A B : Finset ℕ} (hw : ∀ i, 0 < w i) (hab : A ⊆ B)
    (h0 : ∀ s ∈ B.powerset \ A.powerset, 0 ≤ costE269 d t s)
    (h1 : ∃ s ∈ B.powerset \ A.powerset, 0 < costE269 d t s) :
    energyE269 d t w A < energyE269 d t w B := by
  have hsub : A.powerset ⊆ B.powerset := by
    intro s hs
    exact Finset.mem_powerset.mpr (fun i hi => hab (Finset.mem_powerset.mp hs hi))
  have prod (s : Finset ℕ) : 0 < ∏ i ∈ s, w i := Finset.prod_pos (fun i _ => hw i)
  have pos : 0 < ∑ s ∈ B.powerset \ A.powerset, entryE269 d t w s := by
    refine Finset.sum_pos' (fun s hs => mul_nonneg (h0 s hs) (prod s).le) ?_
    obtain ⟨s,hs,hp⟩ := h1
    exact ⟨s,hs,mul_pos hp (prod s)⟩
  have add : (∑ s ∈ B.powerset \ A.powerset, entryE269 d t w s) +
      energyE269 d t w A = energyE269 d t w B := by
    unfold energyE269
    exact Finset.sum_sdiff hsub
  linarith only [pos,add]

lemma pivotE269 {m d : ℕ} {w : ℕ → ℚ} (π : Equiv.Perm ℕ)
    (hd : 0 < d) (hm : 0 < m) (hw : ∀ i, 0 < w i)
    (hz : energyE269 d π w (Finset.range m) = 0) :
    ∃ j, d+j < m ∧ (∀ i < m, π i < j → i ≤ d+π i) ∧
      d+j < d+π (d+j) := by
  classical
  have hex : ∃ j : ℕ, ∃ i < m, π i = j ∧ d+j < i := by
    by_contra bad
    have hall (i : ℕ) (hi : i < m) : i ≤ d+π i := by
      by_contra! h
      exact bad ⟨π i,i,hi,rfl,h⟩
    have he : energyE269 d π w ∅ = 0 := by
      simp [energyE269,entryE269,costE269]
    have rise : energyE269 d π w ∅ < energyE269 d π w (Finset.range m) := by
      refine energy_riseE269 hw (Finset.empty_subset _) ?_ ?_
      · intro s hs
        obtain ⟨sub,i,hi,_⟩ := freshE269 hs
        have hn : s.Nonempty := ⟨i,hi⟩
        obtain ⟨a,ha,ea⟩ := first_memE269 π hn
        apply cost_nonnegE269 hn
        rw [← ea]
        have hle : firstE269 id s ≤ a := first_leE269 id ha
        exact hle.trans (hall a (Finset.mem_range.mp (sub ha)))
      · refine ⟨{0},?_,cost_singleE269 (by omega)⟩
        simp [hm]
    linarith only [rise,he,hz]
  let j := Nat.find hex
  have spec : ∃ i < m, π i = j ∧ d+j < i := Nat.find_spec hex
  obtain ⟨i,hi,e,lt⟩ := spec
  have hmin (r : ℕ) (hr : r < m) (h : π r < j) : r ≤ d+π r := by
    by_contra! hh
    exact Nat.find_min hex h ⟨r,hr,rfl,hh⟩
  have hkm : d+j < m := lt.trans hi
  refine ⟨j,hkm,hmin,?_⟩
  have hne : π (d+j) ≠ j := by
    intro h
    have he : d+j = i := π.injective (h.trans e.symm)
    omega
  by_contra! h
  have hh := hmin (d+j) hkm (by omega)
  omega

lemma new_indexE269 {m d j : ℕ} {π : Equiv.Perm ℕ} {w : ℕ → ℚ}
    {A B : Finset ℕ} (hw : ∀ i, 0 < w i)
    (hmin : ∀ i < m, π i < j → i ≤ d+π i)
    (hp : d+j < d+π (d+j)) (hab : A ⊆ B) (hb : B ⊆ Finset.range m)
    (he : energyE269 d π w A = energyE269 d π w B)
    (hnew : ∃ i ∈ B, i ∉ A) :
    ∃ i ∈ B, i ∉ A ∧ (d+j < i ∨ (i = d+π i ∧ i < d+j)) := by
  by_contra bad
  have safe (i : ℕ) (hi : i ∈ B) (ni : i ∉ A) : i ≤ d+j ∧ i < d+π i := by
    have h1 : i ≤ d+j := by
      by_contra! h
      exact bad ⟨i,hi,ni,Or.inl h⟩
    have h2 : i ≤ d+π i := by
      by_cases h : π i < j
      · exact hmin i (Finset.mem_range.mp (hb hi)) h
      · omega
    refine ⟨h1,lt_of_le_of_ne h2 ?_⟩
    intro e
    have hn : i ≠ d+j := by
      intro eq
      rw [eq] at e
      omega
    exact bad ⟨i,hi,ni,Or.inr ⟨e,lt_of_le_of_ne h1 hn⟩⟩
  obtain ⟨a,ha,na⟩ := hnew
  have rise : energyE269 d π w A < energyE269 d π w B := by
    refine energy_riseE269 hw hab ?_ ?_
    · intro s hs
      obtain ⟨sub,i,hi,ni⟩ := freshE269 hs
      have hn : s.Nonempty := ⟨i,hi⟩
      obtain ⟨b,hb',eb⟩ := first_memE269 π hn
      apply cost_nonnegE269 hn
      rw [← eb]
      by_cases h : π b < j
      · have hle : firstE269 id s ≤ b := first_leE269 id hb'
        exact hle.trans (hmin b (Finset.mem_range.mp (hb (sub hb'))) h)
      · have hle : firstE269 id s ≤ i := first_leE269 id hi
        have hcap := (safe i (sub hi) ni).1
        omega
    · refine ⟨{a},?_,cost_singleE269 (safe a ha na).2⟩
      simp [ha,na]
  exact (ne_of_lt rise) he

lemma zero_chainE269 {m d n : ℕ} {w : ℕ → ℚ} (π : Equiv.Perm ℕ)
    (hd : 0 < d) (hm : 0 < m) (hw : ∀ i, 0 < w i)
    (hz : energyE269 d π w (Finset.range m) = 0)
    (U : ℕ → Finset ℕ)
    (hsub : ∀ r ≤ n, U r ⊆ Finset.range m)
    (hmono : ∀ r s, r ≤ s → s ≤ n → U r ⊆ U s)
    (hstrict : ∀ r < n, ∃ i ∈ U (r+1), i ∉ U r)
    (hzero : ∀ r ≤ n, energyE269 d π w (U r) = 0) :
    n+d+1 ≤ m := by
  classical
  obtain ⟨j,hjm,hmin,hp⟩ := pivotE269 π hd hm hw hz
  have inc (r : ℕ) (hr : r < n) :
      ∃ i, i ∈ U (r+1) ∧ i ∉ U r ∧ d ≤ i ∧ i < m ∧ i ≠ d+j := by
    obtain ⟨i,hi,ni,good⟩ := new_indexE269 hw hmin hp
      (hmono r (r+1) (by omega) hr) (hsub _ hr)
      ((hzero r hr.le).trans (hzero (r+1) hr).symm) (hstrict r hr)
    have him := Finset.mem_range.mp (hsub _ hr hi)
    refine ⟨i,hi,ni,?_,him,?_⟩
    · rcases good with h|⟨e,h⟩ <;> omega
    · rcases good with h|⟨e,h⟩ <;> omega
  choose! a ha hb hc he hf using inc
  let V := (Finset.Ico d m).erase (d+j)
  have hv : V.card = m-d-1 := by
    have hk : d+j ∈ Finset.Ico d m := Finset.mem_Ico.mpr ⟨by omega,hjm⟩
    simp [V,Finset.card_erase_of_mem hk]
  have maps (r : ℕ) (hr : r ∈ Finset.range n) : a r ∈ V := by
    have h := Finset.mem_range.mp hr
    exact Finset.mem_erase.mpr ⟨hf r h,Finset.mem_Ico.mpr ⟨hc r h,he r h⟩⟩
  have distinct (r s : ℕ) (hrs : r < s) (hs : s < n) (eq : a r = a s) : False := by
    have hmem : a r ∈ U s := hmono (r+1) s hrs hs.le (ha r (by omega))
    rw [eq] at hmem
    exact hb s hs hmem
  by_contra! bad
  have card : V.card < (Finset.range n).card := by
    rw [hv,Finset.card_range]
    omega
  obtain ⟨r,hr,s,hs,ne,e⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to card (f := a) maps
  rcases lt_or_gt_of_ne ne with lt|lt
  · exact distinct r s lt (Finset.mem_range.mp hs) e
  · exact distinct s r lt (Finset.mem_range.mp hr) e.symm

lemma denom_posE269 {p : ℕ → ℕ} (hp : ∀ i, 0 < p i) (A : Finset ℕ) :
    0 < denomE269 p A := by
  unfold denomE269
  exact Finset.prod_pos (fun i _ => hp i)

lemma reciprocal_prodE269 (p : ℕ → ℕ) (A : Finset ℕ) :
    (∏ i ∈ A, invE269 p i) = 1 / (denomE269 p A : ℚ) := by
  induction A using Finset.induction_on with
  | empty => simp [denomE269]
  | @insert i A hi ih =>
    have hd : denomE269 p (insert i A) = p i * denomE269 p A := by
      unfold denomE269
      rw [Finset.prod_insert hi]
    rw [Finset.prod_insert hi,ih,hd,Nat.cast_mul,invE269,div_mul_div_comm,one_mul]

lemma integral_energyE269 {p : ℕ → ℕ} (hp : ∀ i, 0 < p i)
    (d : ℕ) (t : ℕ → ℕ) (A : Finset ℕ) :
    ∃ z : ℤ, (denomE269 p A : ℚ) * energyE269 d t (invE269 p) A = (z : ℚ) := by
  let Z : Finset ℕ → ℤ := fun s => if s = ∅ then 0 else
    (denomE269 p (A \ s) : ℤ) *
      ((d : ℤ)+(firstE269 t s : ℤ)-(firstE269 id s : ℤ))
  refine ⟨∑ s ∈ A.powerset, Z s,?_⟩
  unfold energyE269
  rw [Finset.mul_sum,Int.cast_sum]
  apply Finset.sum_congr rfl
  intro s hs
  by_cases h : s = ∅
  · subst s
    simp [entryE269,costE269,Z]
  have hd : denomE269 p (A \ s) * denomE269 p s = denomE269 p A := by
    unfold denomE269
    exact Finset.prod_sdiff (Finset.mem_powerset.mp hs)
  have hn : (denomE269 p s : ℚ) ≠ 0 := by
    exact_mod_cast (denom_posE269 hp s).ne'
  dsimp only [Z]
  rw [if_neg h,entryE269,costE269,if_neg h,reciprocal_prodE269,← hd]
  push_cast
  field_simp

lemma cut_zeroE269 {m d : ℕ} {p : ℕ → ℕ} (hp : ∀ i, 0 < p i)
    (t : ℕ → ℕ) (ht : ∀ i < m, t i < m)
    (hz : energyE269 d t (invE269 p) (Finset.range m) = 0)
    {A : Finset ℕ} (hcut : cutE269 p m d A) :
    energyE269 d t (invE269 p) A = 0 := by
  let D := denomE269 p A
  let C := D * (d+m) * 2^m
  let R := C+1
  let U := (Finset.range m).powerset \ A.powerset
  let f : Finset ℕ → ℚ := fun s => (D : ℚ) * entryE269 d t (invE269 p) s
  have hD : 0 < (D : ℚ) := by exact_mod_cast denom_posE269 hp A
  have hR : 0 < (R : ℚ) := by exact_mod_cast (show 0 < R from Nat.succ_pos C)
  have term_bound (s : Finset ℕ) (hs : s ∈ U) :
      |f s| * (R : ℚ) ≤ (D : ℚ)*((d : ℚ)+(m : ℚ)) := by
    obtain ⟨sub,i,hi,ni⟩ := freshE269 hs
    have him := Finset.mem_range.mp (sub hi)
    have hri : R ≤ p i := hcut.2 i him ni
    have hdv : p i ∣ denomE269 p s := Finset.dvd_prod_of_mem p hi
    have hrn : R ≤ denomE269 p s := hri.trans (Nat.le_of_dvd (denom_posE269 hp s) hdv)
    have hr : (R : ℚ) ≤ (denomE269 p s : ℚ) := by exact_mod_cast hrn
    have hden : 0 < (denomE269 p s : ℚ) := by exact_mod_cast denom_posE269 hp s
    have hn : s.Nonempty := ⟨i,hi⟩
    have hi1 : firstE269 id s ≤ i := first_leE269 id hi
    have hi2 := first_leE269 t hi
    have hu1 : (firstE269 id s : ℚ) ≤ (m : ℚ) := by
      exact_mod_cast (hi1.trans him.le)
    have hu2 : (firstE269 t s : ℚ) ≤ (m : ℚ) := by
      exact_mod_cast (hi2.trans (ht i him).le)
    have hc : |costE269 d t s| ≤ (d : ℚ)+(m : ℚ) := by
      have h1 : (0 : ℚ) ≤ (firstE269 id s : ℚ) := by positivity
      have h2 : (0 : ℚ) ≤ (firstE269 t s : ℚ) := by positivity
      have h3 : (0 : ℚ) ≤ (d : ℚ) := by positivity
      rw [costE269,if_neg hn.ne_empty,abs_le]
      constructor <;> linarith only [hu1,hu2,h1,h2,h3]
    have hdiv : (R : ℚ) / (denomE269 p s : ℚ) ≤ 1 :=
      (div_le_iff₀ hden).mpr (by simpa using hr)
    dsimp only [f]
    rw [entryE269,reciprocal_prodE269,abs_mul,abs_mul,
      abs_of_pos hD,abs_of_pos (one_div_pos.mpr hden)]
    calc
      _ = ((D : ℚ)*|costE269 d t s|)*((R : ℚ)/(denomE269 p s : ℚ)) := by ring
      _ ≤ ((D : ℚ)*|costE269 d t s|)*1 :=
        mul_le_mul_of_nonneg_left hdiv (mul_nonneg hD.le (abs_nonneg _))
      _ ≤ _ := by
        rw [mul_one]
        exact mul_le_mul_of_nonneg_left hc hD.le
  have hcard : U.card ≤ 2^m := by
    have sub : U ⊆ (Finset.range m).powerset := by
      intro s hs
      exact (Finset.mem_sdiff.mp hs).1
    simpa only [Finset.card_powerset,Finset.card_range] using Finset.card_le_card sub
  have bound : |∑ s ∈ U, f s| * (R : ℚ) ≤ (C : ℚ) := by
    calc
      _ ≤ (∑ s ∈ U, |f s|)*(R : ℚ) :=
        mul_le_mul_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) hR.le
      _ = ∑ s ∈ U, |f s| * (R : ℚ) := by rw [Finset.sum_mul]
      _ ≤ ∑ _s ∈ U, (D : ℚ)*((d : ℚ)+(m : ℚ)) := Finset.sum_le_sum term_bound
      _ = (U.card : ℚ)*((D : ℚ)*((d : ℚ)+(m : ℚ))) := by
        simp [nsmul_eq_mul]
      _ ≤ (2 : ℚ)^m*((D : ℚ)*((d : ℚ)+(m : ℚ))) := by
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
      _ = _ := by
        unfold C
        push_cast
        ring
  obtain ⟨z,he⟩ := integral_energyE269 hp d t A
  change (D : ℚ)*energyE269 d t (invE269 p) A = (z : ℚ) at he
  have hs : (∑ s ∈ U, f s) + (z : ℚ) = 0 := by
    have hsub : A.powerset ⊆ (Finset.range m).powerset := by
      intro s h
      exact Finset.mem_powerset.mpr (fun i hi => hcut.1 (Finset.mem_powerset.mp h hi))
    have add : (∑ s ∈ U, entryE269 d t (invE269 p) s) +
        energyE269 d t (invE269 p) A = energyE269 d t (invE269 p) (Finset.range m) := by
      unfold energyE269 U
      exact Finset.sum_sdiff hsub
    rw [← he]
    dsimp only [f]
    rw [← Finset.mul_sum,← mul_add,add,hz,mul_zero]
  have hzero : z = 0 := by
    by_contra hne
    have one : (1 : ℚ) ≤ |(z : ℚ)| := by
      rcases lt_or_gt_of_ne hne with h|h
      · have hl : (z : ℚ) ≤ -1 := by exact_mod_cast (show z ≤ -1 by omega)
        linarith only [hl,neg_le_abs (z : ℚ)]
      · have hl : (1 : ℚ) ≤ (z : ℚ) := by exact_mod_cast (show 1 ≤ z by omega)
        exact hl.trans (le_abs_self _)
    have ef : (∑ s ∈ U, f s) = -(z : ℚ) := by linarith only [hs]
    rw [ef,abs_neg] at bound
    have clt : (C : ℚ) < (R : ℚ) := by
      exact_mod_cast (show C < R from Nat.lt_succ_self C)
    have hm := mul_le_mul_of_nonneg_right one hR.le
    linarith only [bound,clt,hm]
  rw [hzero,Int.cast_zero] at he
  exact (mul_eq_zero.mp he).resolve_left hD.ne'

theorem separated_chainE269 {x d m n : ℕ} (hx : 1 < x) (hd : 0 < d)
    (hm : 0 < m) (π : Equiv.Perm ℕ) (hπ : ∀ i, π i < m ↔ i < m)
    (hmatch : ∀ i < m, tagE269 x i = tagE269 (x+d) (π i))
    (hoff : (step^[m]) (x+d) = (step^[m]) x+d)
    (U : ℕ → Finset ℕ)
    (hmono : ∀ r s, r ≤ s → s ≤ n → U r ⊆ U s)
    (hstrict : ∀ r < n, ∃ i ∈ U (r+1), i ∉ U r)
    (hcut : ∀ r ≤ n, cutE269 (tagE269 x) m d (U r)) :
    n+d+1 ≤ m := by
  have hp (i : ℕ) : 0 < tagE269 x i := top_posE269 _
  have hw (i : ℕ) : 0 < invE269 (tagE269 x) i := by
    unfold invE269
    apply one_div_pos.mpr
    exact_mod_cast hp i
  have hz := actual_zeroE269 hx π hπ hmatch hoff
  apply zero_chainE269 π hd hm hw hz U (fun r hr => (hcut r hr).1) hmono hstrict
  intro r hr
  exact cut_zeroE269 hp π (fun i hi => (hπ i).mpr hi) hz (hcut r hr)

lemma strip_largeE269 {u v a : ℕ} (hv : v.Prime) (hl : u < v)
    (hu : 0 < u) (h : u ∣ v*a) : u ∣ a := by
  obtain ⟨b,hb⟩ := h
  have hd : v ∣ u*b := ⟨a,hb.symm⟩
  have hn : ¬ v ∣ u := fun h' => (not_le_of_gt hl) (Nat.le_of_dvd hu h')
  obtain ⟨c,hc⟩ := (hv.dvd_mul.mp hd).resolve_left hn
  refine ⟨c,?_⟩
  apply Nat.eq_of_mul_eq_mul_left hv.pos
  rw [hb,hc]
  ring

lemma reverse_residuesE269 {p q r t z : ℕ} (hq : 0 < q)
    (hr : r.Prime) (hz : z.Prime) (hrp : p+1 < r) (hzp : p+1 < z)
    (hfirst : q*r = (6*p+3)*r+(4*p+2)*q+5*p+3)
    (hfull : (2*p+1)*((q+1)*(r+1))*z + (p+1)*(2*r+q+2)*(z+t+1) =
      (p+1)*(q*r*t)) :
    p+1 ∣ q-1 ∧ p+1 ∣ 2*(r+1) := by
  have hg : p+1 ∣ (q+1)*(r+1) := by
    apply strip_largeE269 hz hzp (by omega)
    have h0 : p+1 ∣ (p+1)*(q*r*t) := dvd_mul_of_dvd_left (dvd_refl _) _
    apply (Nat.dvd_add_iff_right h0).mpr
    refine ⟨2*((q+1)*(r+1))*z+(2*r+q+2)*(z+t+1),?_⟩
    rw [← hfull]
    ring
  have hd : p+1 ∣ q+2*r+1 := by
    apply (Nat.dvd_add_iff_right hg).mpr
    refine ⟨6*r+4*q+5,?_⟩
    calc
      _ = q*r+(2*q+3*r+2) := by ring
      _ = _ := by rw [hfirst]; ring
  have h2 : p+1 ∣ 2*(r+1) := by
    apply strip_largeE269 hr hrp (by omega)
    apply (Nat.dvd_add_iff_right hg).mpr
    rw [show (q+1)*(r+1)+r*(2*(r+1)) = (q+2*r+1)*(r+1) by ring]
    exact dvd_mul_of_dvd_left hd _
  refine ⟨?_,h2⟩
  apply (Nat.dvd_add_iff_right h2).mpr
  rw [show 2*(r+1)+(q-1) = q+2*r+1 by omega]
  exact hd

lemma reverse_sizeE269 {p q r a b : ℕ} (hp : 228 ≤ p)
    (hfirst : q*r = (6*p+3)*r+(4*p+2)*q+5*p+3)
    (hQ : q = 6*p+7+a*(p+1)) (hR : 2*r = 8*p+6+b*(p+1)) :
    a = 0 ∨ b = 0 := by
  have h : q*(2*r) = (6*p+3)*(2*r)+2*(4*p+2)*q+2*(5*p+3) := by
    calc
      _ = 2*(q*r) := by ring
      _ = _ := by rw [hfirst]; ring
  rw [hQ,hR] at h
  have eq : a*b*(p+1)+38+2*a+4*b = 48*(p+1) := by
    apply Nat.eq_of_mul_eq_mul_left (show 0 < p+1 by omega)
    nlinarith only [h]
  have hsmall : a*b ≤ 47 := by
    by_contra! hh
    have hm := Nat.mul_le_mul_right (p+1) (show 48 ≤ a*b by omega)
    omega
  by_cases ha : a = 0
  · exact Or.inl ha
  right
  by_contra hb
  have hsum : a+b ≤ a*b+1 := by
    nlinarith only [show 1 ≤ a by omega,show 1 ≤ b by omega]
  have ub := Nat.mul_le_mul_right (p+1) hsmall
  omega

end OMA.S_oeis_a269304
