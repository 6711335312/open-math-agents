-- A269304 | Partial results only. The coalescence conjecture remains open.
-- Standalone snapshot. Check separately with the OMA statement module built.
-- AI-assisted Lean 4.33.1 proof, @6711335312. Apache-2.0.
import OMAStatements.S_oeis_a269304
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
open OMA.S_oeis_a269304

namespace OMA.S_oeis_a269304

def valueO269 (f : ℕ → ℝ) (x n : ℕ) : ℝ :=
  ∑ i ∈ Finset.range n, f ((step^[i]) x)

def visitsO269 (x n v : ℕ) : ℝ :=
  ∑ i ∈ Finset.range n, if (step^[i]) x = v then (1 : ℝ) else 0

lemma pathO269 (U : Finset ℕ) (u f r : ℕ → ℝ)
    (law : ∀ v ∈ U, u (step v) = u v + f v + r v)
    (x n : ℕ) (inside : ∀ i < n, (step^[i]) x ∈ U) :
    u ((step^[n]) x) = u x + valueO269 f x n +
      ∑ v ∈ U, visitsO269 x n v * r v := by
  induction n with
  | zero => simp [valueO269,visitsO269]
  | succ n ih =>
    have hm := inside n (Nat.lt_succ_self _)
    have prev := ih (fun i hi => inside i (by omega))
    have hs : (∑ v ∈ U, visitsO269 x (n+1) v * r v) =
        (∑ v ∈ U, visitsO269 x n v * r v) + r ((step^[n]) x) := by
      have delta (v : ℕ) :
          (if (step^[n]) x = v then (1 : ℝ) else 0) * r v =
            if (step^[n]) x = v then r v else 0 := by
        split <;> simp
      unfold visitsO269
      simp only [Finset.sum_range_succ,add_mul,Finset.sum_add_distrib,delta]
      simp [hm]
    rw [Function.iterate_succ_apply',law _ hm,prev,hs]
    unfold valueO269
    rw [Finset.sum_range_succ]
    linarith

lemma clipO269 {α : Type*} (J : Finset α) (w b : α → ℝ)
    {d c s : ℝ} (hd : 0 ≤ d) (hc : 0 ≤ c)
    (pos : ∀ j ∈ J, 0 ≤ b j)
    (sign : ∀ j ∈ J, w j ≤ 0 ∨ w j = 1)
    (bound : s ≤ (∑ j ∈ J, w j * b j) + c) :
    min d (max s 0) ≤ (∑ j ∈ J, max (w j) 0 * min d (b j)) + c := by
  have hn (j : α) (hj : j ∈ J) : 0 ≤ max (w j) 0 * min d (b j) :=
    mul_nonneg (le_max_right _ _) (le_min hd (pos j hj))
  by_cases ex : ∃ j ∈ J, w j = 1 ∧ d ≤ b j
  · obtain ⟨j,hj,he,hb⟩ := ex
    have h := Finset.single_le_sum
      (f := fun j => max (w j) 0 * min d (b j)) hn hj
    rw [he,max_eq_left (zero_le_one : (0 : ℝ) ≤ 1),one_mul,min_eq_left hb] at h
    apply (min_le_left _ _).trans
    linarith only [h,hc]
  · have hh : (∑ j ∈ J, w j * b j) ≤
        ∑ j ∈ J, max (w j) 0 * min d (b j) := by
      apply Finset.sum_le_sum
      intro j hj
      rcases sign j hj with hw | hw
      · exact (mul_nonpos_of_nonpos_of_nonneg hw (pos j hj)).trans (hn j hj)
      · have lt : b j < d := lt_of_not_ge (fun h => ex ⟨j,hj,hw,h⟩)
        rw [hw,max_eq_left (zero_le_one : (0 : ℝ) ≤ 1),min_eq_right lt.le]
    exact (min_le_right _ _).trans
      (max_le (bound.trans (add_le_add hh le_rfl))
        (add_nonneg (Finset.sum_nonneg hn) hc))

theorem signed_comparisonsO269 {ι κ : Type*}
    (I : Finset ι) (J : Finset κ) (U : Finset ℕ)
    (a b n m : κ → ℕ) (w : ι → κ → ℝ)
    (u f r : ℕ → ℝ) (d K : ℝ)
    (hd : 0 ≤ d) (hr : ∀ v ∈ U, 0 ≤ r v)
    (law : ∀ v ∈ U, u (step v) = u v + f v + r v)
    (space : ∀ j ∈ J, u (a j) ≤ u (b j))
    (meet : ∀ j ∈ J, (step^[n j]) (a j) = (step^[m j]) (b j))
    (ax : ∀ j ∈ J, ∀ k < n j, (step^[k]) (a j) ∈ U)
    (bx : ∀ j ∈ J, ∀ k < m j, (step^[k]) (b j) ∈ U)
    (sign : ∀ i ∈ I, ∀ j ∈ J, w i j ≤ 0 ∨ w i j = 1)
    (col : ∀ j ∈ J, (∑ i ∈ I, max (w i j) 0) ≤ 1)
    (load : ∀ v ∈ U, (∑ i ∈ I, max (∑ j ∈ J, w i j *
      (visitsO269 (b j) (m j) v - visitsO269 (a j) (n j) v)) 0) ≤ K) :
    (∑ i ∈ I, min d (max (∑ j ∈ J, w i j *
      (valueO269 f (a j) (n j) - valueO269 f (b j) (m j))) 0)) ≤
    (∑ j ∈ J, min d (u (b j) - u (a j))) + K * (∑ v ∈ U, r v) := by
  let L (j : κ) := u (b j) - u (a j)
  let P (j : κ) (v : ℕ) := visitsO269 (b j) (m j) v - visitsO269 (a j) (n j) v
  let A (j : κ) := valueO269 f (a j) (n j) - valueO269 f (b j) (m j)
  let T (i : ι) (v : ℕ) := ∑ j ∈ J, w i j * P j v
  have pos (j : κ) (hj : j ∈ J) : 0 ≤ L j := sub_nonneg.mpr (space j hj)
  have arc (j : κ) (hj : j ∈ J) : A j = L j + ∑ v ∈ U, P j v * r v := by
    have ha := pathO269 U u f r law (a j) (n j) (ax j hj)
    have hb := pathO269 U u f r law (b j) (m j) (bx j hj)
    rw [meet j hj] at ha
    unfold A L P
    simp only [sub_mul,Finset.sum_sub_distrib]
    linarith only [ha,hb]
  have expand (i : ι) : (∑ j ∈ J, w i j * A j) =
      (∑ j ∈ J, w i j * L j) + ∑ v ∈ U, T i v * r v := by
    calc
      _ = ∑ j ∈ J, w i j * (L j + ∑ v ∈ U, P j v * r v) := by
        apply Finset.sum_congr rfl
        intro j hj
        rw [arc j hj]
      _ = _ := by
        simp only [mul_add,Finset.sum_add_distrib,Finset.mul_sum]
        apply congrArg (fun t : ℝ => (∑ j ∈ J, w i j * L j) + t)
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro v _
        unfold T
        rw [Finset.sum_mul]
        simp only [mul_assoc]
  have line (i : ι) (hi : i ∈ I) :
      min d (max (∑ j ∈ J, w i j * A j) 0) ≤
      (∑ j ∈ J, max (w i j) 0 * min d (L j)) +
        ∑ v ∈ U, max (T i v) 0 * r v := by
    refine clipO269 J (w i) L hd ?_ pos (sign i hi) ?_
    · apply Finset.sum_nonneg
      intro v hv
      exact mul_nonneg (le_max_right _ _) (hr v hv)
    · rw [expand i]
      apply add_le_add le_rfl
      apply Finset.sum_le_sum
      intro v hv
      exact mul_le_mul_of_nonneg_right (le_max_left _ _) (hr v hv)
  change (∑ i ∈ I, min d (max (∑ j ∈ J, w i j * A j) 0)) ≤
    (∑ j ∈ J, min d (L j)) + K * (∑ v ∈ U, r v)
  apply (Finset.sum_le_sum line).trans
  rw [Finset.sum_add_distrib]
  apply add_le_add
  · rw [Finset.sum_comm]
    apply Finset.sum_le_sum
    intro j hj
    rw [← Finset.sum_mul]
    exact (mul_le_mul_of_nonneg_right (col j hj)
      (le_min hd (pos j hj))).trans (one_mul _).le
  · rw [Finset.sum_comm,Finset.mul_sum]
    apply Finset.sum_le_sum
    intro v hv
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (load v hv) (hr v hv)

end OMA.S_oeis_a269304
