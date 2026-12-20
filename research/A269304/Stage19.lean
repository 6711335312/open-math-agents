-- A269304 | Partial results only. The coalescence conjecture remains open.
-- Standalone snapshot. Check separately with the OMA statement module built.
-- AI-assisted Lean 4.33.1 proof, @6711335312. Apache-2.0.
import OMAStatements.S_oeis_a269304
import Mathlib
open OMA.S_oeis_a269304

namespace OMA.S_oeis_a269304

def P269 (n : ℕ) : ℕ := max 1 (n.primeFactors.sup id)
def c269 (n : ℕ) : ℕ := n / P269 n
def G269 (n : ℕ) : ℕ := n + c269 n

def Basin269 (n : ℕ) : Prop :=
  ∃ i j : ℕ, (step^[i]) n = (step^[j]) 1

def Full269 : Prop := ∀ a b : ℕ, 1 ≤ a → 1 ≤ b →
  ∃ i j : ℕ, ∀ k : ℕ, (step^[i+k]) a = (step^[j+k]) b

def Probe269 (n : ℕ) : Prop :=
  2 ∣ n ∧ (P269 n ≤ 3 ∨ ∃ j t : ℕ,
    2^j ≤ n ∧ 2^t ∣ n ∧ P269 n*(n-2^j) ≤ t*n)

def Quiet269 (C : ℕ → Prop) (k : ℕ) : Prop :=
  ∀ n : ℕ, 2^k ≤ n → n^2 ≤ ((2 : ℕ)^k)^3 → Probe269 n →
    (C n ↔ C (n+1))

lemma prime_le269 {r n : ℕ} (hn : 0 < n) (hr : r.Prime) (hd : r ∣ n) :
    r ≤ P269 n := by
  have hm := Nat.mem_primeFactors.mpr ⟨hr,hd,by omega⟩
  have hl : r ≤ n.primeFactors.sup id := Finset.le_sup (f := id) hm
  exact hl.trans (le_max_right _ _)

lemma factors269 {n : ℕ} (hn : 1 < n) :
    (P269 n).Prime ∧ P269 n*c269 n = n := by
  obtain ⟨p,hp,he⟩ := Finset.exists_mem_eq_sup n.primeFactors
    (Nat.nonempty_primeFactors.mpr hn) id
  change n.primeFactors.sup id = p at he
  have hpr := Nat.prime_of_mem_primeFactors hp
  change (max 1 (n.primeFactors.sup id)).Prime ∧
    max 1 (n.primeFactors.sup id)*(n/max 1 (n.primeFactors.sup id)) = n
  rw [he,max_eq_right hpr.one_le]
  exact ⟨hpr,Nat.mul_div_cancel' (Nat.dvd_of_mem_primeFactors hp)⟩

lemma g_form269 {n : ℕ} (hn : 1 < n) :
    G269 n = (P269 n+1)*c269 n := by
  unfold G269
  rw [add_mul,one_mul,(factors269 hn).2]

lemma g_growth269 {n : ℕ} (hn : 1 < n) :
    n < G269 n ∧ G269 n < 2*n := by
  obtain ⟨hp,hf⟩ := factors269 hn
  have hc : 0 < c269 n := by
    by_contra! hz
    rw [show c269 n = 0 by omega,mul_zero] at hf
    omega
  have h := Nat.mul_le_mul_right (c269 n) hp.two_le
  unfold G269
  omega

lemma prime_two_power269 {p k : ℕ} (hp : p.Prime)
    (hd : p ∣ (2 : ℕ)^k) : p = 2 := by
  induction k with
  | zero =>
    rw [pow_zero] at hd
    have := Nat.eq_one_of_dvd_one hd
    have := hp.two_le
    omega
  | succ k ih =>
    rw [pow_succ] at hd
    rcases hp.dvd_mul.mp hd with h | h
    · exact ih h
    · have := Nat.le_of_dvd (by decide : 0 < (2 : ℕ)) h
      have := hp.two_le
      omega

lemma only_two269 {n : ℕ} (hn : 0 < n)
    (h : ∀ p : ℕ, p.Prime → p ∣ n → p ≤ 2) :
    ∃ j : ℕ, n = 2^j := by
  by_cases he : n = 1
  · exact ⟨0,by simpa using he⟩
  obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd (n := n) he
  have hp2 : p = 2 := le_antisymm (h p hp hd) hp.two_le
  rw [hp2] at hd
  have hs : n.primeFactors = {2} := by
    ext r
    rw [Finset.mem_singleton]
    constructor
    · intro hr
      have hpr := Nat.prime_of_mem_primeFactors hr
      exact le_antisymm (h r hpr (Nat.dvd_of_mem_primeFactors hr)) hpr.two_le
    · intro hr
      subst r
      exact Nat.mem_primeFactors.mpr ⟨Nat.prime_two,hd,by omega⟩
  have hf : ∏ r ∈ n.primeFactors, r^n.factorization r = n :=
    Nat.prod_factorization_pow_eq_self (by omega)
  rw [hs,Finset.prod_singleton] at hf
  exact ⟨n.factorization 2,hf.symm⟩

lemma g_binary269 {p : ℕ} (hp : p.Prime) (j : ℕ) :
    P269 (p*2^j) = p ∧ G269 (p*2^j) = (p+1)*2^j := by
  have hpow : 1 ≤ (2 : ℕ)^j := pow_pos (by decide : 0 < (2 : ℕ)) j
  have hp2 := hp.two_le
  have hm := Nat.mul_le_mul_left p hpow
  rw [mul_one] at hm
  have hn : 1 < p*2^j := by omega
  obtain ⟨hr,hf⟩ := factors269 hn
  have hlo := prime_le269 (n := p*2^j) (by omega) hp ⟨_,rfl⟩
  have hd : P269 (p*2^j) ∣ p*2^j := ⟨_,hf.symm⟩
  have hhi : P269 (p*2^j) ≤ p := by
    rcases hr.dvd_mul.mp hd with h | h
    · exact Nat.le_of_dvd hp.pos h
    · rw [prime_two_power269 hr h]
      exact hp.two_le
  have he := le_antisymm hhi hlo
  rw [he] at hf
  have hc := Nat.eq_of_mul_eq_mul_left hp.pos hf
  exact ⟨he,by rw [g_form269 hn,he,hc]⟩

lemma odd_top269 {n : ℕ} (hn : 1 < n) (hne : P269 n ≠ 2) :
    3 ≤ P269 n ∧ 2 ∣ P269 n+1 := by
  have hp := (factors269 hn).1
  have hnot : ¬ 2 ∣ P269 n := by
    intro hd
    have := hp.eq_one_or_self_of_dvd 2 hd
    omega
  have := hp.two_le
  omega

lemma g_prime_bound269 {n : ℕ} (hn : 1 < n) (hne : P269 n ≠ 2) :
    P269 (G269 n) ≤ P269 n := by
  obtain ⟨_,hf⟩ := factors269 hn
  obtain ⟨hr,hg⟩ := factors269 (hn.trans (g_growth269 hn).1)
  have hd : P269 (G269 n) ∣ (P269 n+1)*c269 n := by
    refine ⟨c269 (G269 n),?_⟩
    exact (g_form269 hn).symm.trans hg.symm
  rcases hr.dvd_mul.mp hd with h | h
  · have hle := Nat.le_of_dvd (show 0 < P269 n+1 by omega) h
    by_contra! hgt
    have he : P269 (G269 n) = P269 n+1 := by omega
    have h2 : 2 ∣ P269 (G269 n) := by
      rw [he]
      exact (odd_top269 hn hne).2
    have := hr.eq_one_or_self_of_dvd 2 h2
    have := (odd_top269 hn hne).1
    omega
  · have hc : c269 n ∣ n := ⟨P269 n,hf.symm.trans (Nat.mul_comm _ _)⟩
    exact prime_le269 (by omega) hr (dvd_trans h hc)

lemma cofactor_twos269 {n t : ℕ} (hn : 1 < n) (hne : P269 n ≠ 2)
    (hd : 2^t ∣ n) : 2^t ∣ c269 n := by
  obtain ⟨hp,hf⟩ := factors269 hn
  obtain ⟨u,hu⟩ := hd
  have hpu : P269 n ∣ 2^t*u := ⟨c269 n,hu.symm.trans hf.symm⟩
  have hnot : ¬ P269 n ∣ 2^t := fun h => hne (prime_two_power269 hp h)
  obtain ⟨v,hv⟩ := (hp.dvd_mul.mp hpu).resolve_left hnot
  refine ⟨v,?_⟩
  apply Nat.eq_of_mul_eq_mul_left hp.pos
  calc
    P269 n*c269 n = n := hf
    _ = 2^t*u := hu
    _ = P269 n*(2^t*v) := by rw [hv]; ring

lemma probe_step269 {k n : ℕ} (hn : 1 < n) (hne : P269 n ≠ 2)
    (hcross : 2^k ≤ G269 n) (hstart : n ≤ 2^k ∨ Probe269 n) :
    Probe269 (G269 n) := by
  have hmax := g_prime_bound269 hn hne
  have hform := g_form269 hn
  have hf := (factors269 hn).2
  have h2 := (odd_top269 hn hne).2
  have heven : 2 ∣ G269 n := by
    rw [hform]
    exact dvd_mul_of_dvd_left h2 _
  have hgrow := (g_growth269 hn).1
  refine ⟨heven,?_⟩
  rcases hstart with hs | hs
  · right
    refine ⟨k,1,hcross,by simpa using heven,?_⟩
    have hle : G269 n-2^k ≤ c269 n := by unfold G269; omega
    have hmul := Nat.mul_le_mul hmax hle
    rw [hf] at hmul
    rw [one_mul]
    omega
  · rcases hs.2 with hsmall | ⟨j,t,hj,ht,hb⟩
    · exact Or.inl (hmax.trans hsmall)
    · right
      obtain ⟨u,hu⟩ := cofactor_twos269 hn hne ht
      obtain ⟨v,hv⟩ := h2
      refine ⟨j,t+1,hj.trans hgrow.le,?_,?_⟩
      · refine ⟨v*u,?_⟩
        rw [hform,hv,hu,pow_succ]
        ring
      · have e : G269 n-2^j = (n-2^j)+c269 n := by
          unfold G269
          omega
        calc
          P269 (G269 n)*(G269 n-2^j) ≤ P269 n*(G269 n-2^j) :=
            Nat.mul_le_mul_right _ hmax
          _ = P269 n*(n-2^j)+n := by rw [e,mul_add,hf]
          _ ≤ t*n+n := Nat.add_le_add_right hb _
          _ = (t+1)*n := by ring
          _ ≤ (t+1)*G269 n := Nat.mul_le_mul_left _ hgrow.le

lemma prime_cube269 {p : ℕ} (hp : 3 ≤ p) (he : 2 ∣ p+1) :
    ∃ s : ℕ, 2^s ∣ p+1 ∧ (p+1)^3 ≤ 2^s*p^3 := by
  by_cases h : p = 3
  · subst p
    exact ⟨2,by decide,by decide⟩
  have hp5 : 5 ≤ p := by omega
  let r := p-5
  have hr : p = 5+r := by unfold r; omega
  refine ⟨1,by simpa using he,?_⟩
  rw [pow_one]
  calc
    (p+1)^3 ≤ (p+1)^3+(r^3+12*r^2+42*r+34) := Nat.le_add_right _ _
    _ = 2*p^3 := by rw [hr]; ring

lemma energy_drop269 {n t a : ℕ} (hn : 1 < n) (hne : P269 n ≠ 2)
    (ha : n = 2^t*a) :
    ∃ s b : ℕ, G269 n = 2^s*b ∧ b < a ∧ (G269 n)^2*b ≤ n^2*a := by
  obtain ⟨hp,he⟩ := odd_top269 hn hne
  obtain ⟨r,hdiv,hcube⟩ := prime_cube269 hp he
  obtain ⟨v,hv⟩ := hdiv
  obtain ⟨u,hu⟩ := cofactor_twos269 hn hne (show 2^t ∣ n from ⟨a,ha⟩)
  let b := v*u
  have hm : G269 n = 2^(t+r)*b := by
    rw [g_form269 hn,hv,hu,pow_add]
    unfold b
    ring
  have hf := (factors269 hn).2
  have hcube' : (G269 n)^3 ≤ 2^r*n^3 := by
    calc
      (G269 n)^3 = (P269 n+1)^3*(c269 n)^3 := by
        rw [g_form269 hn,mul_pow]
      _ ≤ 2^r*(P269 n)^3*(c269 n)^3 := Nat.mul_le_mul_right _ hcube
      _ = 2^r*(P269 n*c269 n)^3 := by ring
      _ = 2^r*n^3 := by rw [hf]
  have hscaled : 2^(t+r)*((G269 n)^2*b) ≤ 2^(t+r)*(n^2*a) := by
    calc
      2^(t+r)*((G269 n)^2*b) = (G269 n)^2*(2^(t+r)*b) := by ring
      _ = (G269 n)^3 := by rw [← hm]; ring
      _ ≤ 2^r*n^3 := hcube'
      _ = 2^r*n^2*n := by ring
      _ = 2^r*n^2*(2^t*a) := congrArg (fun z => 2^r*n^2*z) ha
      _ = 2^(t+r)*(n^2*a) := by rw [pow_add]; ring
  have henergy : (G269 n)^2*b ≤ n^2*a := by
    by_contra! hgt
    exact (Nat.mul_lt_mul_of_pos_left hgt
      (show 0 < (2 : ℕ)^(t+r) from pow_pos (by decide) _)).not_ge hscaled
  have ha0 : 0 < a := by
    by_contra! hz
    rw [show a = 0 by omega,mul_zero] at ha
    omega
  have hg := (g_growth269 hn).1
  have hsq : n^2 < (G269 n)^2 := by
    rw [pow_two,pow_two]
    exact (Nat.mul_lt_mul_of_pos_right hg (by omega)).trans_le
      (Nat.mul_le_mul_left _ hg.le)
  refine ⟨t+r,b,hm,?_,henergy⟩
  by_contra! hle
  have h1 := Nat.mul_lt_mul_of_pos_right hsq ha0
  have h2 := Nat.mul_le_mul_left ((G269 n)^2) hle
  omega

lemma across269 {C : ℕ → Prop} (inv : ∀ n, C n ↔ C (step n))
    {x y : ℕ} (he : G269 x = y) (hy : C y ↔ C (y+1)) : C x ↔ C y := by
  have hstep : step x = y+1 := congrArg (fun z : ℕ => z+1) he
  have hx := inv x
  rw [hstep] at hx
  exact hx.trans hy.symm

lemma power_link269 {C : ℕ → Prop} {k j : ℕ}
    (inv : ∀ n, C n ↔ C (step n)) (H : Quiet269 C k)
    (hk : 2 ≤ k) (hj : k ≤ j)
    (hcap : ((2 : ℕ)^(j+1))^2 ≤ ((2 : ℕ)^k)^3) :
    C (2^j) ↔ C (2^(j+1)) := by
  obtain ⟨i,hi⟩ : ∃ i : ℕ, j = i+1 := ⟨j-1,by omega⟩
  subst j
  have he1 : G269 (2^(i+1)) = 3*2^i := by
    rw [pow_succ' (2 : ℕ) i]
    exact (g_binary269 Nat.prime_two i).2
  have he2 : G269 (3*2^i) = 2^(i+1+1) := by
    rw [(g_binary269 (by decide : Nat.Prime 3) i).2,
      pow_succ (2 : ℕ) (i+1),pow_succ (2 : ℕ) i]
    ring
  have hp3 := (g_binary269 (by decide : Nat.Prime 3) i).1
  have hp2 : P269 (2^(i+1+1)) = 2 := by
    rw [pow_succ' (2 : ℕ) (i+1)]
    exact (g_binary269 Nat.prime_two (i+1)).1
  have hdiv : 2 ∣ (2 : ℕ)^i := by
    simpa only [pow_one] using
      (pow_dvd_pow (2 : ℕ) (show 1 ≤ i by omega))
  have ha : Probe269 (3*2^i) :=
    ⟨dvd_mul_of_dvd_right hdiv _,Or.inl hp3.le⟩
  have hb : Probe269 (2^(i+1+1)) := by
    refine ⟨⟨2^(i+1),pow_succ' _ _⟩,Or.inl ?_⟩
    omega
  have hl := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hj
  have hmid : (2 : ℕ)^(i+1) ≤ 3*2^i ∧ 3*2^i ≤ 2^(i+1+1) := by
    rw [pow_succ (2 : ℕ) (i+1),pow_succ (2 : ℕ) i]
    omega
  have hA := H _ (hl.trans hmid.1)
    ((Nat.pow_le_pow_left hmid.2 2).trans hcap) ha
  have hB := H _ ((hl.trans hmid.1).trans hmid.2) hcap hb
  exact (across269 inv he1 hA).trans (across269 inv he2 hB)

lemma power_path269 {C : ℕ → Prop} {k j : ℕ}
    (inv : ∀ n, C n ↔ C (step n)) (H : Quiet269 C k)
    (hk : 2 ≤ k) (hj : k ≤ j)
    (hcap : ((2 : ℕ)^j)^2 ≤ ((2 : ℕ)^k)^3) :
    C (2^j) ↔ C (2^k) := by
  induction j with
  | zero => omega
  | succ j ih =>
    by_cases h : k ≤ j
    · have hl := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ))
        (Nat.le_succ j)
      have hi := ih h ((Nat.pow_le_pow_left hl 2).trans hcap)
      exact (power_link269 inv H hk h hcap).symm.trans hi
    · rw [show k = j+1 by omega]

lemma normalize_probe269 {C : ℕ → Prop} {k : ℕ}
    (inv : ∀ n, C n ↔ C (step n)) (H : Quiet269 C k) (hk : 2 ≤ k)
    (d : ℕ) :
    ∀ n t a : ℕ, a ≤ d → 1 < n → n = 2^t*a → 2^k ≤ G269 n →
      (n ≤ 2^k ∨ Probe269 n) → n^2*a ≤ ((2 : ℕ)^k)^3 →
      (C n ↔ C (2^k)) := by
  induction d with
  | zero =>
    intro n t a ha hn he
    rw [show a = 0 by omega,mul_zero] at he
    omega
  | succ d ih =>
    intro n t a ha hn he hcross hs henergy
    have ha0 : 0 < a := by
      by_contra! hz
      rw [show a = 0 by omega,mul_zero] at he
      omega
    have grow := g_growth269 hn
    by_cases hp : P269 n = 2
    · obtain ⟨j,hj⟩ := only_two269 (n := n) (by omega)
        (fun r hr hd => (prime_le269 (by omega) hr hd).trans hp.le)
      have hjk : k ≤ j := by
        by_contra! hlt
        have hpow := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ))
          (show j+1 ≤ k by omega)
        rw [pow_succ] at hpow
        omega
      have hmul := Nat.mul_le_mul_left (n^2) (show 1 ≤ a by omega)
      rw [mul_one] at hmul
      have hsize := hmul.trans henergy
      rw [hj] at hsize ⊢
      exact power_path269 inv H hk hjk hsize
    · obtain ⟨s,b,hm,hb,hdrop⟩ := energy_drop269 hn hp he
      have hprobe := probe_step269 hn hp hcross hs
      have hb0 : 0 < b := by
        by_contra! hz
        rw [show b = 0 by omega,mul_zero] at hm
        omega
      have henergy' := hdrop.trans henergy
      have hmul := Nat.mul_le_mul_left ((G269 n)^2) (show 1 ≤ b by omega)
      rw [mul_one] at hmul
      have hquiet := H _ hcross (hmul.trans henergy') hprobe
      have hn' : 1 < G269 n := by omega
      have hcross' := hcross.trans (g_growth269 hn').1.le
      have hnext := ih (G269 n) s b (by omega) hn' hm hcross'
        (Or.inr hprobe) henergy'
      exact (across269 inv (rfl : G269 n = G269 n) hquiet).trans hnext

theorem shell_uniform269 {C : ℕ → Prop} {k : ℕ}
    (inv : ∀ n, C n ↔ C (step n)) (H : Quiet269 C k) (hk : 2 ≤ k)
    (a : ℕ) (ha : a ≤ 2^k) : C a ↔ C (2^k) := by
  classical
  let x (i : ℕ) := (step^[i]) a
  have hs (i : ℕ) : x (i+1) = step (x i) :=
    Function.iterate_succ_apply' _ _ _
  have lower (i : ℕ) : a+i ≤ x i := by
    induction i with
    | zero => exact le_rfl
    | succ i ih =>
      rw [hs]
      change a+(i+1) ≤ x i+c269 (x i)+1
      omega
  have same (i : ℕ) : C a ↔ C (x i) := by
    induction i with
    | zero => exact Iff.rfl
    | succ i ih => rw [hs]; exact ih.trans (inv _)
  have hex : ∃ i : ℕ, 2^k < x i := by
    exact ⟨2^k+1,by have := lower (2^k+1); omega⟩
  let i := Nat.find hex
  have hi : 2^k < x i := Nat.find_spec hex
  have hi0 : i ≠ 0 := by
    intro he
    rw [he] at hi
    change 2^k < a at hi
    omega
  obtain ⟨j,hj⟩ : ∃ j : ℕ, i = j+1 := ⟨i-1,by omega⟩
  have hprev : x j ≤ 2^k := Nat.le_of_not_gt
    (Nat.find_min hex (show j < i by omega))
  have he : x i = G269 (x j)+1 := by rw [hj,hs]; rfl
  have hcross : 2^k ≤ G269 (x j) := by omega
  have hfour : 4 ≤ (2 : ℕ)^k :=
    Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hk
  have hc : c269 (x j) ≤ x j := Nat.div_le_self _ _
  have hn : 1 < x j := by
    change 2^k ≤ x j+c269 (x j) at hcross
    omega
  have henergy : (x j)^2*x j ≤ ((2 : ℕ)^k)^3 := by
    rw [← pow_succ]
    exact Nat.pow_le_pow_left hprev 3
  have hnorm := normalize_probe269 inv H hk (x j) (x j) 0 (x j)
    le_rfl hn (by simp) hcross (Or.inl hprev) henergy
  exact (same j).trans hnorm

lemma basin_invariant269 (n : ℕ) : Basin269 n ↔ Basin269 (step n) := by
  constructor
  · rintro ⟨i,j,he⟩
    refine ⟨i,j+1,?_⟩
    change (step^[i+1]) n = (step^[j+1]) 1
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply',he]
  · rintro ⟨i,j,he⟩
    exact ⟨i+1,j,he⟩

lemma power_large269 (a : ℕ) : a < (2 : ℕ)^a := by
  induction a with
  | zero => simp
  | succ a ih => rw [pow_succ]; omega

theorem sparse_shell_iff269 :
    Full269 ↔ ∀ L : ℕ, ∃ k : ℕ, L ≤ k ∧ 2 ≤ k ∧ Quiet269 Basin269 k := by
  constructor
  · intro h L
    have good (n : ℕ) (hn : 1 ≤ n) : Basin269 n := by
      obtain ⟨i,j,he⟩ := h n 1 hn le_rfl
      exact ⟨i,j,he 0⟩
    refine ⟨L+2,by omega,by omega,?_⟩
    intro n hn _ _
    have hp : 0 < (2 : ℕ)^(L+2) := pow_pos (by decide) _
    exact ⟨fun _ => good _ (by omega),fun _ => good _ (by omega)⟩
  · intro h
    have good (a : ℕ) : Basin269 a := by
      obtain ⟨k,ha,hk,H⟩ := h a
      have hsame := shell_uniform269 basin_invariant269 H hk
      have hpow := power_large269 k
      have h1 : Basin269 1 := ⟨0,0,rfl⟩
      exact (hsame a (by omega)).mpr ((hsame 1 (by omega)).mp h1)
    intro a b _ _
    obtain ⟨i,j,hi⟩ := good a
    obtain ⟨u,v,hu⟩ := good b
    have meet : (step^[v+i]) a = (step^[j+u]) b := by
      rw [Function.iterate_add_apply,Function.iterate_add_apply,hi,hu]
      exact Function.Commute.iterate_iterate_self step _ _ _
    refine ⟨v+i,j+u,fun k => ?_⟩
    rw [Nat.add_comm (v+i) k,Nat.add_comm (j+u) k,
      Function.iterate_add_apply step k (v+i),
      Function.iterate_add_apply step k (j+u),meet]

lemma quotient_bound269 {a b c : ℕ} (hb : 0 < b) (h : a*b ≤ c) :
    a ≤ c/b := by
  by_contra! hlt
  have hm := Nat.mul_le_mul_left b (show c/b+1 ≤ a by omega)
  rw [mul_add,mul_one,mul_comm b a] at hm
  have he := Nat.mod_add_div c b
  have hr := Nat.mod_lt c hb
  omega

lemma positive_card269 (N : ℕ) (A : Finset ℕ)
    (h : ∀ n ∈ A, 0 < n ∧ n ≤ N) : A.card ≤ N := by
  have sub : A ⊆ (Finset.range N).image Nat.succ := by
    intro n hn
    obtain ⟨hn0,hnN⟩ := h n hn
    exact Finset.mem_image.mpr
      ⟨n-1,Finset.mem_range.mpr (by omega),by omega⟩
  have hc := (Finset.card_le_card sub).trans Finset.card_image_le
  simpa only [Finset.card_range] using hc

lemma smooth_count269 (s b t : ℕ) :
    ∀ (N : ℕ) (A : Finset ℕ), N < 2^(s+1) →
      (∀ n ∈ A, 0 < n ∧ n ≤ N ∧ (b+2)^t ≤ n ∧
        ∀ p : ℕ, p.Prime → p ∣ n → p ≤ b+2) →
      2^t*A.card ≤ (s+1)*N*(b+2)*(b+1) := by
  classical
  induction b generalizing t with
  | zero =>
    intro N A hN hA
    have sub : A ⊆ (Finset.range (s+1)).image (fun j : ℕ => (2 : ℕ)^j) := by
      intro n hn
      obtain ⟨hn0,hnN,_,hsm⟩ := hA n hn
      obtain ⟨j,hj⟩ := only_two269 hn0 hsm
      have hjs : j < s+1 := by
        by_contra! hle
        have hp := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hle
        omega
      exact Finset.mem_image.mpr ⟨j,Finset.mem_range.mpr hjs,hj.symm⟩
    have hcard := (Finset.card_le_card sub).trans Finset.card_image_le
    rw [Finset.card_range] at hcard
    by_cases hne : A.Nonempty
    · obtain ⟨n,hn⟩ := hne
      obtain ⟨_,hnN,hl,_⟩ := hA n hn
      have hpow : (2 : ℕ)^t ≤ N := hl.trans hnN
      calc
        2^t*A.card ≤ N*(s+1) := Nat.mul_le_mul hpow hcard
        _ ≤ (s+1)*N*(0+2)*(0+1) := by
          rw [mul_comm N (s+1)]
          omega
    · have hz : A.card = 0 := by
        by_contra! hh
        exact hne (Finset.card_pos.mp (by omega))
      rw [hz,mul_zero]
      exact Nat.zero_le _
  | succ b ihB =>
    induction t with
    | zero =>
      intro N A hN hA
      have hc := positive_card269 N A (fun n hn =>
        ⟨(hA n hn).1,(hA n hn).2.1⟩)
      have hp : 0 < (s+1)*(b+3)*(b+2) := by positivity
      have hm := Nat.mul_le_mul_right N
        (show 1 ≤ (s+1)*(b+3)*(b+2) by omega)
      rw [one_mul] at hm
      rw [pow_zero,one_mul]
      calc
        A.card ≤ N := hc
        _ ≤ (s+1)*(b+3)*(b+2)*N := hm
        _ = (s+1)*N*(b.succ+2)*(b.succ+1) := by rw [Nat.succ_eq_add_one]; ring
    | succ t ihT =>
      intro N A hN hA
      let B := b+3
      let V := A.filter (fun n => ¬ B ∣ n)
      let U := (A.filter (fun n => B ∣ n)).image (fun n => n/B)
      have hB : 0 < B := by unfold B; omega
      have hcard : A.card ≤ V.card+U.card := by
        have sub : A ⊆ V ∪ U.image (fun n => B*n) := by
          intro n hn
          by_cases hd : B ∣ n
          · have hu : n/B ∈ U := Finset.mem_image.mpr
              ⟨n,Finset.mem_filter.mpr ⟨hn,hd⟩,rfl⟩
            exact Finset.mem_union.mpr (Or.inr
              (Finset.mem_image.mpr ⟨n/B,hu,Nat.mul_div_cancel' hd⟩))
          · exact Finset.mem_union.mpr
              (Or.inl (Finset.mem_filter.mpr ⟨hn,hd⟩))
        exact (Finset.card_le_card sub).trans
          ((Finset.card_union_le _ _).trans
            (Nat.add_le_add_left Finset.card_image_le _))
      have hv : 2^(t+1)*V.card ≤ (s+1)*N*(b+2)*(b+1) := by
        apply ihB (t+1) N V hN
        intro n hn
        obtain ⟨hma,hnd⟩ := Finset.mem_filter.mp hn
        obtain ⟨hn0,hnN,hl,hsm⟩ := hA n hma
        refine ⟨hn0,hnN,?_,?_⟩
        · exact (Nat.pow_le_pow_left
            (show b+2 ≤ b.succ+2 by omega) (t+1)).trans hl
        · intro p hp hd
          have hle := hsm p hp hd
          by_contra! hgt
          have he : p = B := by unfold B; omega
          rw [he] at hd
          exact hnd hd
      have hu : 2^t*U.card ≤ (s+1)*(N/B)*B*(b+2) := by
        apply ihT (N/B) U ((Nat.div_le_self N B).trans_lt hN)
        intro m hm
        obtain ⟨n,hn,rfl⟩ := Finset.mem_image.mp hm
        obtain ⟨hma,hd⟩ := Finset.mem_filter.mp hn
        obtain ⟨hn0,hnN,hl,hsm⟩ := hA n hma
        have he := Nat.mul_div_cancel' hd
        change B^(t+1) ≤ n at hl
        rw [pow_succ'] at hl
        have hlt : B^t ≤ n/B := by
          by_contra! hgt
          have := Nat.mul_lt_mul_of_pos_left hgt hB
          omega
        have hm0 : 0 < n/B := (pow_pos hB t).trans_le hlt
        have hmN : n/B ≤ N/B := by
          apply quotient_bound269 hB
          rw [mul_comm,he]
          exact hnN
        have hdn : n/B ∣ n := ⟨B,he.symm.trans (Nat.mul_comm _ _)⟩
        exact ⟨hm0,hmN,hlt,fun p hp hpm => hsm p hp (dvd_trans hpm hdn)⟩
      have hu' : 2^t*U.card ≤ (s+1)*N*(b+2) := by
        calc
          2^t*U.card ≤ (s+1)*(N/B)*B*(b+2) := hu
          _ = (s+1)*(N/B*B)*(b+2) := by ring
          _ ≤ (s+1)*N*(b+2) := Nat.mul_le_mul_right _
            (Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _))
      calc
        2^(t+1)*A.card ≤ 2^(t+1)*(V.card+U.card) :=
          Nat.mul_le_mul_left _ hcard
        _ = 2^(t+1)*V.card+2*(2^t*U.card) := by rw [pow_succ]; ring
        _ ≤ (s+1)*N*(b+2)*(b+1)+2*((s+1)*N*(b+2)) :=
          Nat.add_le_add hv (Nat.mul_le_mul_left _ hu')
        _ = (s+1)*N*(b.succ+2)*(b.succ+1) := by rw [Nat.succ_eq_add_one]; ring

theorem probe_count269 (s h : ℕ) (hh : 2 ≤ h) (hs : 3*h*h ≤ s)
    (A : Finset ℕ)
    (ha : ∀ n ∈ A, 2^s ≤ n ∧ n < 2^(s+1) ∧ Probe269 n) :
    2^h*A.card ≤ (2*s+1)*2^(s+1)+2^h := by
  classical
  let B := (2 : ℕ)^h
  let Y := (2 : ℕ)^(s+1)
  let b := B-2
  have hB4 : 4 ≤ B := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hh
  have hB : 0 < B := by omega
  have hbe : b+2 = B := by unfold b; omega
  have hY : 0 < Y := pow_pos (by decide) _
  let U := A.filter (fun n => P269 n ≤ B)
  let V := A.filter (fun n => B < P269 n)
  have hcard : A.card ≤ U.card+V.card := by
    have sub : A ⊆ U ∪ V := by
      intro n hn
      by_cases he : P269 n ≤ B
      · exact Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr ⟨hn,he⟩))
      · exact Finset.mem_union.mpr
          (Or.inr (Finset.mem_filter.mpr ⟨hn,by omega⟩))
    exact (Finset.card_le_card sub).trans (Finset.card_union_le _ _)
  have hU : 2^(3*h)*U.card ≤ (s+1)*(Y-1)*(b+2)*(b+1) := by
    apply smooth_count269 s b (3*h) (Y-1) U
    · change Y-1 < Y
      omega
    intro n hn
    obtain ⟨hma,hle⟩ := Finset.mem_filter.mp hn
    obtain ⟨hl,hu,_⟩ := ha n hma
    have hn0 : 0 < n := (show 0 < (2 : ℕ)^s from pow_pos (by decide) _).trans_le hl
    have hl' : (b+2)^(3*h) ≤ n := by
      rw [hbe]
      change ((2 : ℕ)^h)^(3*h) ≤ n
      rw [← pow_mul,show h*(3*h) = 3*h*h by ring]
      exact (Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hs).trans hl
    change n < Y at hu
    refine ⟨hn0,by omega,hl',?_⟩
    intro p hp hd
    rw [hbe]
    exact (prime_le269 hn0 hp hd).trans hle
  have hU' : B*U.card ≤ (s+1)*Y := by
    have scaled : B*B*(B*U.card) ≤ B*B*((s+1)*Y) := by
      calc
        B*B*(B*U.card) = 2^(3*h)*U.card := by
          unfold B
          rw [show 3*h = h+h+h by omega,pow_add,pow_add]
          ring
        _ ≤ (s+1)*(Y-1)*(b+2)*(b+1) := hU
        _ ≤ (s+1)*Y*B*B := Nat.mul_le_mul
          (Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) hbe.le) (by omega)
        _ = B*B*((s+1)*Y) := by ring
    by_contra! hgt
    exact (Nat.mul_lt_mul_of_pos_left hgt (Nat.mul_pos hB hB)).not_ge scaled
  have hV : V.card ≤ s*Y/B+1 := by
    have sub : V ⊆ (Finset.range (s*Y/B+1)).image (fun i => 2^s+i) := by
      intro n hn
      obtain ⟨hma,hlarge⟩ := Finset.mem_filter.mp hn
      obtain ⟨hl,hu,hprobe⟩ := ha n hma
      have hn0 : 0 < n := (show 0 < (2 : ℕ)^s from pow_pos (by decide) _).trans_le hl
      obtain ⟨j,t,hj,ht,hb⟩ := hprobe.2.resolve_left (by omega)
      have hj' : j ≤ s := by
        by_contra! hgt
        have hp := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ))
          (show s+1 ≤ j by omega)
        omega
      have ht' : t ≤ s := by
        have hle := Nat.le_of_dvd hn0 ht
        by_contra! hgt
        have hp := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ))
          (show s+1 ≤ t by omega)
        omega
      have hpj := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hj'
      change n < Y at hu
      have hnear : n-2^s ≤ s*Y/B := by
        apply quotient_bound269 hB
        calc
          (n-2^s)*B = B*(n-2^s) := Nat.mul_comm _ _
          _ ≤ P269 n*(n-2^j) := Nat.mul_le_mul hlarge.le (by omega)
          _ ≤ t*n := hb
          _ ≤ s*Y := Nat.mul_le_mul ht' hu.le
      exact Finset.mem_image.mpr
        ⟨n-2^s,Finset.mem_range.mpr (by omega),Nat.add_sub_of_le hl⟩
    have hc := (Finset.card_le_card sub).trans Finset.card_image_le
    rw [Finset.card_range] at hc
    exact hc
  have hV' : B*V.card ≤ s*Y+B := by
    calc
      B*V.card ≤ B*(s*Y/B+1) := Nat.mul_le_mul_left _ hV
      _ = s*Y/B*B+B := by ring
      _ ≤ s*Y+B := Nat.add_le_add_right (Nat.div_mul_le_self _ _) _
  change B*A.card ≤ (2*s+1)*Y+B
  calc
    B*A.card ≤ B*(U.card+V.card) := Nat.mul_le_mul_left _ hcard
    _ = B*U.card+B*V.card := by ring
    _ ≤ (s+1)*Y+(s*Y+B) := Nat.add_le_add hU' hV'
    _ = (2*s+1)*Y+B := by ring

end OMA.S_oeis_a269304
