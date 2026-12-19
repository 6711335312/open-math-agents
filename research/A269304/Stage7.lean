-- A269304 | Partial results only. The coalescence conjecture remains open.
-- Standalone snapshot. Check separately with the OMA statement module built.
-- AI-assisted Lean 4.33.1 proof, @6711335312. Apache-2.0.
import OMAStatements.S_oeis_a269304
import Mathlib
open OMA.S_oeis_a269304

namespace OMA.S_oeis_a269304

theorem step_gt (n : ℕ) : n < step n := by
  unfold step
  change n < Nat.succ (n + n / max 1 (n.primeFactors.sup id))
  exact Nat.lt_succ_of_le (Nat.le_add_right _ _)

theorem iterate_ge (n k : ℕ) : n + k ≤ (step^[k]) n := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [Function.iterate_succ_apply']
      have h := step_gt ((step^[k]) n)
      omega

theorem orbit_injective (n : ℕ) :
    Function.Injective (fun k : ℕ => (step^[k]) n) := by
  intro i j hij
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hle : i ≤ j := Nat.le_of_lt hlt
    let d := j - i
    have hdecomp : j = d + i := by
      dsimp [d]
      omega
    have hinc : (step^[i]) n < (step^[i]) n + d := by
      omega
    have hbound : (step^[i]) n + d ≤ (step^[d]) ((step^[i]) n) :=
      iterate_ge ((step^[i]) n) d
    have hstrict : (step^[i]) n < (step^[d]) ((step^[i]) n) :=
      hinc.trans_le hbound
    rw [hdecomp] at hij
    change (step^[i]) n = (step^[d + i]) n at hij
    rw [Function.iterate_add_apply] at hij
    exact (Nat.ne_of_lt hstrict) hij
  · have hle : j ≤ i := Nat.le_of_lt hgt
    let d := i - j
    have hdecomp : i = d + j := by
      dsimp [d]
      omega
    have hinc : (step^[j]) n < (step^[j]) n + d := by
      omega
    have hbound : (step^[j]) n + d ≤ (step^[d]) ((step^[j]) n) :=
      iterate_ge ((step^[j]) n) d
    have hstrict : (step^[j]) n < (step^[d]) ((step^[j]) n) :=
      hinc.trans_le hbound
    rw [hdecomp] at hij
    change (step^[d + j]) n = (step^[j]) n at hij
    rw [Function.iterate_add_apply] at hij
    exact (Nat.ne_of_lt hstrict) hij.symm

end OMA.S_oeis_a269304
