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

theorem iterate_succ_gt (n k : ℕ) :
    (step^[k]) n < (step^[k + 1]) n := by
  rw [Function.iterate_succ_apply']
  exact step_gt _

end OMA.S_oeis_a269304
