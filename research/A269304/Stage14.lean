-- A269304 | Partial results only. The coalescence conjecture remains open.
-- Standalone snapshot. Check separately with the OMA statement module built.
-- AI-assisted Lean 4.33.1 proof, @6711335312. Apache-2.0.
import OMAStatements.S_oeis_a269304
import Mathlib
open OMA.S_oeis_a269304

namespace OMA.S_oeis_a269304

def P269 (n : ℕ) : ℕ := max 1 (n.primeFactors.sup id)
def c269 (n : ℕ) : ℕ := n / P269 n

lemma factor269 {n : ℕ} (hn : 1 < n) : P269 n * c269 n = n := by
  obtain ⟨p, hp, he⟩ := Finset.exists_mem_eq_sup n.primeFactors
    (Nat.nonempty_primeFactors.mpr hn) id
  change n.primeFactors.sup id = p at he
  have hprime := Nat.prime_of_mem_primeFactors hp
  change max 1 (n.primeFactors.sup id) *
      (n / max 1 (n.primeFactors.sup id)) = n
  rw [he, max_eq_right hprime.one_le]
  exact Nat.mul_div_cancel' (Nat.dvd_of_mem_primeFactors hp)

lemma split_affine269 {n : ℕ} (hn : 1 < n) :
    step n = c269 n * (P269 n + 1) + 1 := by
  have hfac := factor269 hn
  calc
    step n = n + c269 n + 1 := rfl
    _ = P269 n * c269 n + c269 n + 1 := by rw [hfac]
    _ = c269 n * (P269 n + 1) + 1 := by ring

def orbitIncrementSum (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | t + 1 => orbitIncrementSum n t + (c269 ((step^[t]) n) + 1)

lemma iterate_repeat_divides {n r : ℕ} (hn : 1 < n)
    (hrep : c269 ((step^[r]) n) = c269 n) :
    c269 n ∣ orbitIncrementSum n r := by
  have hgt (t : ℕ) : 1 < (step^[t]) n := by
    induction t with
    | zero => simpa using hn
    | succ t ih =>
        rw [Function.iterate_succ_apply']
        change 1 < (step^[t]) n + c269 ((step^[t]) n) + 1
        omega
  have hsum (t : ℕ) :
      (step^[t]) n = n + orbitIncrementSum n t := by
    induction t with
    | zero => simp [orbitIncrementSum]
    | succ t ih =>
        calc
          (step^[Nat.succ t]) n =
              (step^[t]) n + c269 ((step^[t]) n) + 1 := by
            rw [Function.iterate_succ_apply']
            rfl
          _ = (n + orbitIncrementSum n t) +
              c269 ((step^[t]) n) + 1 := by
            exact congrArg
              (fun z => z + c269 ((step^[t]) n) + 1) ih
          _ = n + orbitIncrementSum n (Nat.succ t) := by
            simp [orbitIncrementSum] <;> ring
  have hcr : c269 ((step^[r]) n) ∣ (step^[r]) n := by
    refine ⟨P269 ((step^[r]) n), ?_⟩
    rw [Nat.mul_comm]
    exact (factor269 (hgt r)).symm
  have hcr0 : c269 n ∣ (step^[r]) n := by
    rw [← hrep]
    exact hcr
  have hdlarge : c269 n ∣ n + orbitIncrementSum n r := by
    rw [← hsum r]
    exact hcr0
  have hd0 : c269 n ∣ n := by
    refine ⟨P269 n, ?_⟩
    rw [Nat.mul_comm]
    exact (factor269 hn).symm
  have hminus := Nat.dvd_sub hdlarge hd0
  rw [Nat.add_sub_cancel_left] at hminus
  exact hminus

lemma cofactor_or_prime_growth {n : ℕ} (hn : 1 < n) :
    c269 n < c269 (step n) ∨ P269 n < P269 (step n) := by
  have hnext : 1 < step n := by
    change 1 < n + c269 n + 1
    omega
  have hfac := factor269 hn
  have hfac' := factor269 hnext
  by_cases hp : P269 (step n) ≤ P269 n
  · left
    by_contra hc
    have hc' : c269 (step n) ≤ c269 n := Nat.le_of_not_gt hc
    have hprod := Nat.mul_le_mul hp hc'
    rw [hfac', hfac] at hprod
    change n + c269 n + 1 ≤ n at hprod
    omega
  · right
    exact lt_of_not_ge hp

lemma cofactor_drop_of_prime_growth {n : ℕ} (hn : 1 < n)
    (hc : 1 < c269 n)
    (hg : P269 n < P269 (step n)) :
    c269 (step n) < c269 n := by
  have hnext : 1 < step n := by
    change 1 < n + c269 n + 1
    omega
  have hfac' := factor269 hnext
  have heq : step n = c269 n * (P269 n + 1) + 1 :=
    split_affine269 hn
  have hdexpr : P269 (step n) ∣ c269 n * (P269 n + 1) + 1 := by
    refine ⟨c269 (step n), ?_⟩
    calc
      c269 n * (P269 n + 1) + 1 = step n := heq.symm
      _ = P269 (step n) * c269 (step n) := hfac'.symm
  have hgap : P269 n + 2 ≤ P269 (step n) := by
    by_contra hbad
    have hle : P269 (step n) ≤ P269 n + 1 := by omega
    have heqP : P269 (step n) = P269 n + 1 := by omega
    have hd1 : P269 n + 1 ∣ c269 n * (P269 n + 1) + 1 := by
      simpa [heqP] using hdexpr
    have hd0 : P269 n + 1 ∣ c269 n * (P269 n + 1) := by
      refine ⟨c269 n, ?_⟩
      ring
    have hunit := Nat.dvd_sub hd1 hd0
    rw [Nat.add_sub_cancel_left] at hunit
    have hleone : P269 n + 1 ≤ 1 :=
      Nat.le_of_dvd (by omega : 0 < (1 : ℕ)) hunit
    have hP : 1 ≤ P269 n := by
      unfold P269
      exact le_max_left _ _
    omega
  by_contra hdrop
  have hcle : c269 n ≤ c269 (step n) := Nat.le_of_not_gt hdrop
  have hchain : (P269 n + 2) * c269 n ≤
      c269 n * (P269 n + 1) + 1 := by
    calc
      (P269 n + 2) * c269 n ≤ P269 (step n) * c269 n :=
        Nat.mul_le_mul_right _ hgap
      _ ≤ P269 (step n) * c269 (step n) :=
        Nat.mul_le_mul_left _ hcle
      _ = step n := hfac'
      _ = c269 n * (P269 n + 1) + 1 := heq
  have hsum : c269 n * (P269 n + 1) + c269 n ≤
      c269 n * (P269 n + 1) + 1 := by
    calc
      c269 n * (P269 n + 1) + c269 n =
          (P269 n + 2) * c269 n := by ring
      _ ≤ c269 n * (P269 n + 1) + 1 := hchain
  have hleone : c269 n ≤ 1 := Nat.le_of_add_le_add_left hsum
  omega

lemma cofactor_drop_iff_prime_growth {n : ℕ} (hn : 1 < n)
    (hc : 1 < c269 n) :
    c269 (step n) < c269 n ↔ P269 n < P269 (step n) := by
  constructor
  · intro hdrop
    by_contra hnot
    have hnon : P269 (step n) ≤ P269 n := Nat.le_of_not_gt hnot
    rcases cofactor_or_prime_growth hn with hrise | hpg
    · omega
    · omega
  · intro hpg
    exact cofactor_drop_of_prime_growth hn hc hpg

lemma cofactor_rise_iff_prime_nonrise {n : ℕ} (hn : 1 < n)
    (hc : 1 < c269 n) :
    c269 n < c269 (step n) ↔ P269 (step n) ≤ P269 n := by
  constructor
  · intro hrise
    by_contra hnot
    have hpg : P269 n < P269 (step n) := lt_of_not_ge hnot
    have hdrop := cofactor_drop_of_prime_growth hn hc hpg
    omega
  · intro hnon
    exact (cofactor_or_prime_growth hn).resolve_right (not_lt_of_ge hnon)

lemma consecutive_cofactors_coprime {n : ℕ} (hn : 1 < n) :
    Nat.Coprime (c269 n) (c269 (step n)) := by
  have hnext : 1 < step n := by
    change 1 < n + c269 n + 1
    omega
  have hfac' := factor269 hnext
  have heq : step n = c269 n * (P269 n + 1) + 1 :=
    split_affine269 hn
  have hprev : c269 n ∣ step n - 1 := by
    refine ⟨P269 n + 1, ?_⟩
    rw [heq]
    omega
  have hnextdiv : c269 (step n) ∣ step n := by
    refine ⟨P269 (step n), ?_⟩
    rw [Nat.mul_comm]
    exact hfac'.symm
  change Nat.gcd (c269 n) (c269 (step n)) = 1
  have hleft := Nat.gcd_dvd_left (c269 n) (c269 (step n))
  have hright := Nat.gcd_dvd_right (c269 n) (c269 (step n))
  have hminus :=
    Nat.dvd_sub (dvd_trans hright hnextdiv) (dvd_trans hleft hprev)
  have hcalc : step n - (step n - 1) = 1 := by omega
  rw [hcalc] at hminus
  exact Nat.eq_one_of_dvd_one hminus

lemma prime_chain_length_two {p : ℕ} (hp : p.Prime) (hgt : 3 < p)
    (hq : (p + 2).Prime) : ¬ (p + 4).Prime := by
  intro hr
  have hm : p % 3 < 3 := Nat.mod_lt p (by decide)
  have hcases : p % 3 = 0 ∨ p % 3 = 1 ∨ p % 3 = 2 := by omega
  rcases hcases with h0 | hrest
  · have hh := hp.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero h0)
    omega
  · rcases hrest with h1 | h2
    · have hz : (p + 2) % 3 = 0 := by omega
      have hh := hq.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero hz)
      omega
    · have hz : (p + 4) % 3 = 0 := by omega
      have hh := hr.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero hz)
      omega

end OMA.S_oeis_a269304
