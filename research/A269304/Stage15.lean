-- A269304 | Partial results only. The coalescence conjecture remains open.
-- Standalone snapshot. Check separately with the OMA statement module built.
-- AI-assisted Lean 4.33.1 proof, @6711335312. Apache-2.0.
import OMAStatements.S_oeis_a269304
import Mathlib
open OMA.S_oeis_a269304

namespace OMA.S_oeis_a269304

def P269 (n : ℕ) : ℕ := max 1 (n.primeFactors.sup id)
def c269 (n : ℕ) : ℕ := n / P269 n

lemma step_form269 (n : ℕ) : step n = n + c269 n + 1 := rfl

lemma factor_pair269 {n : ℕ} (hn : 1 < n) :
    (P269 n).Prime ∧ P269 n * c269 n = n := by
  obtain ⟨p,hp,he⟩ := Finset.exists_mem_eq_sup n.primeFactors
    (Nat.nonempty_primeFactors.mpr hn) id
  change n.primeFactors.sup id = p at he
  have hprime := Nat.prime_of_mem_primeFactors hp
  change (max 1 (n.primeFactors.sup id)).Prime ∧
    max 1 (n.primeFactors.sup id) * (n / max 1 (n.primeFactors.sup id)) = n
  rw [he, max_eq_right hprime.one_le]
  exact ⟨hprime,Nat.mul_div_cancel' (Nat.dvd_of_mem_primeFactors hp)⟩

lemma cofactor_dvd269 {n : ℕ} (hn : 1 < n) : c269 n ∣ n := by
  refine ⟨P269 n, ?_⟩
  rw [Nat.mul_comm]
  exact (factor_pair269 hn).2.symm

lemma odd_data269 {n : ℕ} (hn : 1 < n) (ho : n % 2 = 1) :
    0 < c269 n ∧ c269 n % 2 = 1 ∧ P269 n % 2 = 1 ∧ 3 ≤ P269 n := by
  obtain ⟨hp,hf⟩ := factor_pair269 hn
  have hnd : ¬ 2 ∣ n := by omega
  have hnc : ¬ 2 ∣ c269 n := fun h =>
    hnd (dvd_trans h (cofactor_dvd269 hn))
  have hnp : ¬ 2 ∣ P269 n := fun h =>
    hnd (dvd_trans h (show P269 n ∣ n from ⟨c269 n,hf.symm⟩))
  have h2 := hp.two_le
  omega

lemma odd_orbit269 {a : ℕ} (ha : 1 < a) (ho : a % 2 = 1) (i : ℕ) :
    1 < (step^[i]) a ∧ (step^[i]) a % 2 = 1 := by
  induction i with
  | zero => exact ⟨ha,ho⟩
  | succ i ih =>
    have hc := odd_data269 ih.1 ih.2
    rw [Function.iterate_succ_apply',step_form269]
    omega

lemma strip_twos269 {k m : ℕ} (hk : k % 2 = 1) (v : ℕ) :
    k ∣ 2^v * m → k ∣ m := by
  induction v with
  | zero => simp
  | succ v ih =>
    intro h
    rw [pow_succ',mul_assoc] at h
    obtain ⟨u,hu⟩ := h
    have he : 2 ∣ k * u := ⟨2^v * m,hu.symm⟩
    have hd : 2 ∣ u := (Nat.prime_two.dvd_mul.mp he).resolve_left (by omega)
    obtain ⟨w,hw⟩ := hd
    apply ih
    refine ⟨w,?_⟩
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2)
    calc
      2 * (2^v * m) = k * u := hu
      _ = 2 * (k * w) := by rw [hw]; ring

lemma cofactor_escape269 {a m : ℕ} (ha : 1 < a) (ho : a % 2 = 1)
    (hm : m % 2 = 1) :
    ∃ i < 5*m, ¬ c269 ((step^[i]) a) ∣ m := by
  let q := a / (6*m)
  let T := 6*(m*q) + 9*m
  have hTform : T = 3*(2*q+3)*m := by unfold T; ring
  have hT : 9*m ≤ T ∧ a < T ∧ T ≤ a + 9*m ∧ T % 2 = 1 := by
    have hdiv := Nat.mod_add_div a (6*m)
    change a % (6*m) + 6*m*q = a at hdiv
    rw [Nat.mul_assoc 6 m q] at hdiv
    have hmod := Nat.mod_lt a (show 0 < 6*m by omega)
    unfold T
    omega
  have barrier (u : ℕ) (hu : 1 < u) (huo : u % 2 = 1)
      (hut : u ≤ T) (hcm : c269 u ∣ m) : step u ≤ T := by
    obtain ⟨hp,hf⟩ := factor_pair269 hu
    obtain ⟨hcp,hco,_,_⟩ := odd_data269 hu huo
    have hne : u ≠ T := by
      intro he
      have hd : 3 ∣ P269 u := by
        obtain ⟨w,hw⟩ := hcm
        refine ⟨(2*q+3)*w,?_⟩
        apply Nat.eq_of_mul_eq_mul_left hcp
        calc
          c269 u * P269 u = u := by rw [Nat.mul_comm]; exact hf
          _ = T := he
          _ = c269 u * (3*((2*q+3)*w)) := by
            rw [hTform,hw]
            ring
      have hprime := hp.eq_one_or_self_of_dvd 3 hd
      have hle := Nat.le_of_dvd (show 0 < m by omega) hcm
      rw [show P269 u = 3 by omega] at hf
      omega
    have hcT : c269 u ∣ T := by
      rw [hTform]
      exact dvd_mul_of_dvd_right hcm _
    have hle := Nat.le_of_dvd (show 0 < T-u by omega)
      (Nat.dvd_sub hcT (cofactor_dvd269 hu))
    rw [step_form269]
    omega
  by_contra bad
  have bounds (i : ℕ) (hi : i ≤ 5*m) :
      a + 2*i ≤ (step^[i]) a ∧ (step^[i]) a ≤ T := by
    induction i with
    | zero =>
      change a + 2*0 ≤ a ∧ a ≤ T
      omega
    | succ i ih =>
      obtain ⟨hlo,hup⟩ := ih (by omega)
      obtain ⟨hx,hxo⟩ := odd_orbit269 ha ho i
      have hcp := (odd_data269 hx hxo).1
      have hd : c269 ((step^[i]) a) ∣ m := by
        by_contra hnd
        exact bad ⟨i,by omega,hnd⟩
      have hnext := barrier _ hx hxo hup hd
      rw [Function.iterate_succ_apply']
      refine ⟨?_,hnext⟩
      rw [step_form269]
      omega
  have hlast := bounds (5*m) le_rfl
  omega

lemma first_cofactor_difference269 {a b m v : ℕ}
    (ha : 1 < a) (ho : a % 2 = 1) (hab : a < b)
    (hd : b-a = 2^v*m) (hm : m % 2 = 1) :
    ∃ t < 5*m, (step^[t]) a < (step^[t]) b ∧
      (step^[t]) b - (step^[t]) a = 2^v*m ∧
      c269 ((step^[t]) a) ≠ c269 ((step^[t]) b) := by
  obtain ⟨r,hr,hnot⟩ := cofactor_escape269 ha ho hm
  by_contra bad
  have same (t : ℕ) (ht : t < 5*m)
      (hl : (step^[t]) a < (step^[t]) b)
      (hg : (step^[t]) b - (step^[t]) a = 2^v*m) :
      c269 ((step^[t]) a) = c269 ((step^[t]) b) := by
    by_contra hne
    exact bad ⟨t,ht,hl,hg,hne⟩
  have offset (t : ℕ) (ht : t ≤ 5*m) :
      (step^[t]) a < (step^[t]) b ∧
      (step^[t]) b - (step^[t]) a = 2^v*m := by
    induction t with
    | zero => exact ⟨hab,hd⟩
    | succ t ih =>
      obtain ⟨hl,hg⟩ := ih (by omega)
      have hc := same t (by omega) hl hg
      rw [Function.iterate_succ_apply' step t a,
          Function.iterate_succ_apply' step t b,
          step_form269 ((step^[t]) a),step_form269 ((step^[t]) b)]
      omega
  obtain ⟨hl,hg⟩ := offset r hr.le
  have hc := same r hr hl hg
  obtain ⟨hx,hxo⟩ := odd_orbit269 ha ho r
  have hco := (odd_data269 hx hxo).2.1
  have d1 := cofactor_dvd269 hx
  have d2 : c269 ((step^[r]) a) ∣ (step^[r]) b := by
    rw [hc]
    exact cofactor_dvd269 (hx.trans hl)
  apply hnot
  apply strip_twos269 hco v
  rw [← hg]
  exact Nat.dvd_sub d2 d1

lemma common_prime_shrink269 {a b m v : ℕ}
    (ha : 1 < a) (ho : a % 2 = 1) (hab : a < b)
    (hd : b-a = 2^v*m) (he : P269 a = P269 b) :
    step a < step b ∧
      ∃ s : ℕ, step b - step a = 2^(v+1)*s ∧ 3*s ≤ 2*m := by
  have hf := (factor_pair269 ha).2
  have hf' := (factor_pair269 (ha.trans hab)).2
  rw [← he] at hf'
  obtain ⟨_,_,hpo,hp3⟩ := odd_data269 ha ho
  have hc : c269 a ≤ c269 b := by
    by_contra! hlt
    have hmul := Nat.mul_le_mul_left (P269 a) hlt.le
    rw [hf,hf'] at hmul
    omega
  have hgap : b-a = P269 a * (c269 b - c269 a) := by
    have hsum : P269 a * ((c269 b - c269 a) + c269 a) = b := by
      rw [Nat.sub_add_cancel hc]
      exact hf'
    rw [mul_add,hf] at hsum
    omega
  have hpm : P269 a ∣ m := by
    apply strip_twos269 hpo v
    rw [← hd]
    exact ⟨c269 b - c269 a,hgap⟩
  obtain ⟨z,hz⟩ := hpm
  have hdiff : c269 b - c269 a = 2^v*z := by
    apply Nat.eq_of_mul_eq_mul_left (show 0 < P269 a by omega)
    calc
      P269 a * (c269 b - c269 a) = b-a := hgap.symm
      _ = 2^v*m := hd
      _ = P269 a * (2^v*z) := by rw [hz]; ring
  obtain ⟨q,hq⟩ : 2 ∣ P269 a + 1 := by omega
  have hstep : step a < step b := by
    rw [step_form269 a,step_form269 b]
    omega
  refine ⟨hstep,q*z,?_,?_⟩
  · calc
      step b - step a = (b-a) + (c269 b - c269 a) := by
        rw [step_form269 b,step_form269 a]
        omega
      _ = (P269 a + 1) * (c269 b - c269 a) := by
        rw [hgap,add_mul,one_mul]
      _ = 2^(v+1)*(q*z) := by
        rw [hq,hdiff,pow_succ]
        ring
  · have hsmall := Nat.mul_le_mul_right z
      (show 3*q ≤ 2*P269 a by omega)
    calc
      3*(q*z) = (3*q)*z := by ring
      _ ≤ (2*P269 a)*z := hsmall
      _ = 2*m := by rw [hz]; ring

lemma minimal_gap_mismatch269 {a b m v : ℕ}
    (ha : 1 < a) (ho : a % 2 = 1) (hab : a < b)
    (hd : b-a = 2^v*m) (hm : m % 2 = 1)
    (low : ∀ i j w s : ℕ, (step^[i]) a < (step^[j]) b →
      (step^[j]) b - (step^[i]) a = 2^w*s → m ≤ s) :
    ∃ t < 5*m, (step^[t]) a < (step^[t]) b ∧
      (step^[t]) b - (step^[t]) a = 2^v*m ∧
      P269 ((step^[t]) a) ≠ P269 ((step^[t]) b) ∧
      c269 ((step^[t]) a) ≠ c269 ((step^[t]) b) := by
  obtain ⟨t,ht,hl,hg,hc⟩ := first_cofactor_difference269 ha ho hab hd hm
  refine ⟨t,ht,hl,hg,?_,hc⟩
  intro he
  obtain ⟨hx,hxo⟩ := odd_orbit269 ha ho t
  obtain ⟨hn,s,hs,hbound⟩ := common_prime_shrink269 hx hxo hl hg he
  have hmin := low (t+1) (t+1) (v+1) s
    (by simpa only [Function.iterate_succ_apply'] using hn)
    (by simpa only [Function.iterate_succ_apply'] using hs)
  omega

def BothDifferent269 (x y : ℕ) : Prop :=
  P269 x ≠ P269 y ∧ c269 x ≠ c269 y

lemma two_factor_bound_aux269 (B : ℕ) :
    ∀ a b m v : ℕ, m ≤ B → 1 < a → a % 2 = 1 → a < b →
      b-a = 2^v*m →
      ∃ t < 15*m, BothDifferent269 ((step^[t]) a) ((step^[t]) b) := by
  induction B with
  | zero =>
    intro a b m v hm ha ho hab hd
    rw [show m = 0 by omega,mul_zero] at hd
    omega
  | succ B ih =>
    intro a b m v hm ha ho hab hd
    have hpos : 0 < m := by
      by_contra! hzero
      rw [show m = 0 by omega,mul_zero] at hd
      omega
    by_cases hodd : m % 2 = 1
    · obtain ⟨t,ht,hl,hg,hc⟩ := first_cofactor_difference269 ha ho hab hd hodd
      by_cases he : P269 ((step^[t]) a) = P269 ((step^[t]) b)
      · obtain ⟨hx,hxo⟩ := odd_orbit269 ha ho t
        obtain ⟨hn,s,hs,hbound⟩ := common_prime_shrink269 hx hxo hl hg he
        have hnext : (step^[t+1]) a < (step^[t+1]) b := by
          simpa only [Function.iterate_succ_apply'] using hn
        have hgap : (step^[t+1]) b - (step^[t+1]) a = 2^(v+1)*s := by
          simpa only [Function.iterate_succ_apply'] using hs
        obtain ⟨ha',ho'⟩ := odd_orbit269 ha ho (t+1)
        obtain ⟨u,hu,hdis⟩ := ih ((step^[t+1]) a) ((step^[t+1]) b)
          s (v+1) (by omega) ha' ho' hnext hgap
        refine ⟨u+(t+1),by omega,?_⟩
        simpa only [Function.iterate_add_apply] using hdis
      · exact ⟨t,by omega,he,hc⟩
    · have hd' : b-a = 2^(v+1)*(m/2) := by
        calc
          b-a = 2^v*m := hd
          _ = 2^v*(2*(m/2)) := by rw [show 2*(m/2) = m by omega]
          _ = 2^(v+1)*(m/2) := by rw [pow_succ,mul_assoc]
      obtain ⟨t,ht,hdis⟩ := ih a b (m/2) (v+1) (by omega) ha ho hab hd'
      exact ⟨t,by omega,hdis⟩

theorem two_factor_separation269 {a b m v : ℕ}
    (ha : 1 < a) (ho : a % 2 = 1) (hab : a < b)
    (hd : b-a = 2^v*m) :
    ∃ t < 15*m, P269 ((step^[t]) a) ≠ P269 ((step^[t]) b) ∧
      c269 ((step^[t]) a) ≠ c269 ((step^[t]) b) :=
  two_factor_bound_aux269 m a b m v le_rfl ha ho hab hd

theorem mixed_rigidity269 {a b : ℕ}
    (ha : 1 < a) (hoa : a % 2 = 1)
    (hb : 1 < b) (hob : b % 2 = 1)
    (h : ∀ t < 15*(a-b+(b-a)),
      P269 ((step^[t]) a) = P269 ((step^[t]) b) ∨
      c269 ((step^[t]) a) = c269 ((step^[t]) b)) : a = b := by
  rcases lt_trichotomy a b with hab | he | hba
  · obtain ⟨t,ht,hp,hc⟩ := two_factor_separation269
      (m := b-a) (v := 0) ha hoa hab (by simp)
    exact False.elim ((h t (by omega)).elim hp hc)
  · exact he
  · obtain ⟨t,ht,hp,hc⟩ := two_factor_separation269
      (m := a-b) (v := 0) hb hob hba (by simp)
    exact False.elim ((h t (by omega)).elim
      (fun e => hp e.symm) (fun e => hc e.symm))

lemma step_odd_gt_two269 {n : ℕ} (hn : 2 < n) : step n % 2 = 1 := by
  have hn' : 1 < n := by omega
  rw [step_form269]
  by_cases ho : n % 2 = 1
  · have hc := odd_data269 hn' ho
    omega
  obtain ⟨hp,hf⟩ := factor_pair269 hn'
  have he : 2 ∣ P269 n * c269 n := by rw [hf]; omega
  rcases hp2 : Nat.prime_two.dvd_mul.mp he with h | h
  · have heq := hp.eq_one_or_self_of_dvd 2 h
    have ep : P269 n = 2 := by omega
    rw [ep] at hf
    obtain ⟨r,hr,hd⟩ := Nat.exists_prime_and_dvd (n := c269 n) (by omega)
    have hdn := dvd_trans hd (cofactor_dvd269 hn')
    have hmem := Nat.mem_primeFactors.mpr ⟨hr,hdn,by omega⟩
    have hle : r ≤ n.primeFactors.sup id := Finset.le_sup (f := id) hmem
    have hmax : n.primeFactors.sup id ≤ P269 n := le_max_right _ _
    have hr2 := hr.two_le
    rw [show r = 2 by omega] at hd
    omega
  · omega

lemma late_odd269 (a i : ℕ) :
    1 < (step^[i+4]) a ∧ (step^[i+4]) a % 2 = 1 := by
  have grow (t : ℕ) : t ≤ (step^[t]) a := by
    induction t with
    | zero => exact Nat.zero_le _
    | succ t ih =>
      rw [Function.iterate_succ_apply',step_form269]
      omega
  have hlt : 2 < (step^[i+3]) a := by
    have := grow (i+3)
    omega
  constructor
  · have := grow (i+4)
    omega
  · change (step^[(i+3)+1]) a % 2 = 1
    rw [Function.iterate_succ_apply']
    exact step_odd_gt_two269 hlt

theorem factor_tail_iff269 (a b : ℕ) :
    (∃ i j : ℕ, ∀ k : ℕ, (step^[i+k]) a = (step^[j+k]) b) ↔
    (∃ i j : ℕ, ∀ k : ℕ,
      P269 ((step^[i+k]) a) = P269 ((step^[j+k]) b) ∨
      c269 ((step^[i+k]) a) = c269 ((step^[j+k]) b)) := by
  constructor
  · rintro ⟨i,j,h⟩
    exact ⟨i,j,fun k => Or.inl (congrArg P269 (h k))⟩
  · rintro ⟨i,j,h⟩
    obtain ⟨hi,hoi⟩ := late_odd269 a i
    obtain ⟨hj,hoj⟩ := late_odd269 b j
    have he : (step^[i+4]) a = (step^[j+4]) b := by
      apply mixed_rigidity269 hi hoi hj hoj
      intro t ht
      have reorder (x l : ℕ) :
          (step^[t]) ((step^[l+4]) x) = (step^[l+(4+t)]) x := by
        rw [← Nat.add_assoc l 4 t,Nat.add_comm (l+4) t,
          Function.iterate_add_apply step t (l+4)]
      rw [reorder a i,reorder b j]
      exact h (4+t)
    refine ⟨i+4,j+4,fun k => ?_⟩
    rw [Nat.add_comm (i+4) k,Nat.add_comm (j+4) k,
      Function.iterate_add_apply step k (i+4),
      Function.iterate_add_apply step k (j+4),he]

end OMA.S_oeis_a269304
