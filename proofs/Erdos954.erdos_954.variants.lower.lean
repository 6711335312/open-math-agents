import FormalConjectures.ErdosProblems.«954»

/-
Shorter proof following bd3e47e83a. Suppose fewer than x pairs are counted.
For 2 ≤ j ≤ x the earlier pairs used to define aⱼ form a subset of those
counted at x, so x qualifies in the minimum and aⱼ ≤ x. Since a₁ = 1,
the rectangle {0} × [1, x] alone contributes x pairs, a contradiction.
-/

open Erdos954 Finset

theorem OMA.solution : type_of% @Erdos954.erdos_954.variants.lower := by
  have st (k i : ℕ) (h : i ≤ k + 1) : rosenAux k i = rosen i := by
    induction k with
    | zero => interval_cases i <;> rfl
    | succ k ih =>
      by_cases e : i = k + 2
      · subst i; simp [rosen, rosenAux]
      · simp [rosenAux, e, ih (by omega)]
  intro x
  by_contra! hx
  refine hx.not_ge (le_trans (by simp) (card_le_card (s := {0} ×ˢ Icc 1 x) ?_))
  rintro ⟨i, j⟩ h
  simp at h
  obtain ⟨⟨hj, hjx⟩, rfl⟩ := h
  simp [rosen_zero, hj, hjx]
  rcases j with _ | _ | k
  · omega
  · exact hjx
  simp [rosen, rosenAux]
  apply Nat.sInf_le
  refine lt_of_le_of_lt (card_le_card fun p hp => ?_) hx
  simp at hp ⊢
  grind
