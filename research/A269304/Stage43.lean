-- A269304 | Partial results only. The coalescence conjecture remains open.
-- Standalone snapshot. Check separately with the OMA statement module built.
-- AI-assisted Lean 4.33.1 proof, @6711335312. Apache-2.0.
import OMAStatements.S_oeis_a269304
import Mathlib.Data.Finset.Card
import Mathlib.Order.ConditionallyCompleteLattice.Basic
open OMA.S_oeis_a269304

namespace OMA.S_oeis_a269304

def tipN269 (a : ℕ × ℕ) : ℕ := (step^[a.2]) a.1

def spanN269 (a : ℕ × ℕ) : Finset ℕ :=
  (Finset.range (a.2+1)).image (fun i => (step^[i]) a.1)

def packedN269 (bad : ℕ × ℕ → Prop) (s : Finset (ℕ × ℕ)) : Prop :=
  (∀ a ∈ s, bad a) ∧ ∀ a ∈ s, ∀ b ∈ s, a ≠ b →
    Disjoint (spanN269 a) (spanN269 b)

lemma travelN269 (x i : ℕ) : x+i ≤ (step^[i]) x := by
  induction i with
  | zero => exact le_rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    let y := (step^[i]) x
    exact Nat.succ_le_succ (ih.trans
      (Nat.le_add_right y (y / max 1 (y.primeFactors.sup id))))

lemma tip_memN269 (a : ℕ × ℕ) : tipN269 a ∈ spanN269 a := by
  exact Finset.mem_image.mpr ⟨a.2,Finset.mem_range.mpr (Nat.lt_succ_self _),rfl⟩

lemma overlapN269 {a b : ℕ × ℕ} {x : ℕ}
    (hle : tipN269 a ≤ tipN269 b)
    (ha : x ∈ spanN269 a) (hb : x ∈ spanN269 b) :
    tipN269 a ∈ spanN269 b := by
  obtain ⟨i,hi,ei⟩ := Finset.mem_image.mp ha
  obtain ⟨j,hj,ej⟩ := Finset.mem_image.mp hb
  have ia : i ≤ a.2 := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  have jb : j ≤ b.2 := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  have ea : (step^[a.2-i]) x = tipN269 a := by
    unfold tipN269
    rw [← ei,← Function.iterate_add_apply,Nat.sub_add_cancel ia]
  have eb : (step^[b.2-j]) x = tipN269 b := by
    unfold tipN269
    rw [← ej,← Function.iterate_add_apply,Nat.sub_add_cancel jb]
  have le : a.2-i ≤ b.2-j := by
    by_contra! h
    have t := travelN269 ((step^[b.2-j]) x) (a.2-i-(b.2-j))
    rw [← Function.iterate_add_apply,Nat.sub_add_cancel h.le,ea,eb] at t
    omega
  refine Finset.mem_image.mpr ⟨a.2-i+j,Finset.mem_range.mpr (by omega),?_⟩
  rw [Function.iterate_add_apply,ej,ea]

theorem coverN269 (bad : ℕ × ℕ → Prop) (k : ℕ)
    (cap : ∀ s : Finset (ℕ × ℕ), packedN269 bad s → s.card ≤ k) :
    ∃ g : Finset ℕ, g.card ≤ k ∧
      ∀ a, bad a → ∃ x ∈ g, x ∈ spanN269 a := by
  classical
  induction k generalizing bad with
  | zero =>
    refine ⟨∅,by simp,?_⟩
    intro a ha
    have hs : packedN269 bad {a} := by simp [packedN269,ha]
    have h := cap _ hs
    simp at h
  | succ k ih =>
    by_cases ex : ∃ t, ∃ a, bad a ∧ tipN269 a = t
    · obtain ⟨a,ha,ea⟩ := Nat.find_spec ex
      let rest (b : ℕ × ℕ) := bad b ∧ tipN269 a ∉ spanN269 b
      have far (b : ℕ × ℕ) (hb : rest b) :
          Disjoint (spanN269 a) (spanN269 b) := by
        have lo : Nat.find ex ≤ tipN269 b := Nat.find_min' ex ⟨b,hb.1,rfl⟩
        apply Finset.disjoint_left.mpr
        intro x hx hy
        exact hb.2 (overlapN269 (ea.le.trans lo) hx hy)
      have cap' (s : Finset (ℕ × ℕ)) (hs : packedN269 rest s) :
          s.card ≤ k := by
        have na : a ∉ s := fun h => (hs.1 a h).2 (tip_memN269 a)
        have hi : packedN269 bad (insert a s) := by
          constructor
          · intro b hb
            rcases Finset.mem_insert.mp hb with h | h
            · rw [h]
              exact ha
            · exact (hs.1 b h).1
          · intro b hb c hc ne
            rcases Finset.mem_insert.mp hb with h | h
            · rcases Finset.mem_insert.mp hc with e | e
              · exact (ne (h.trans e.symm)).elim
              · rw [h]
                exact far c (hs.1 c e)
            · rcases Finset.mem_insert.mp hc with e | e
              · rw [e]
                exact (far b (hs.1 b h)).symm
              · exact hs.2 b h c e ne
        have h := cap _ hi
        rw [Finset.card_insert_of_notMem na] at h
        exact Nat.le_of_succ_le_succ h
      obtain ⟨g,hg,hcover⟩ := ih rest cap'
      refine ⟨insert (tipN269 a) g,?_,?_⟩
      · by_cases h : tipN269 a ∈ g
        · rw [Finset.insert_eq_of_mem h]
          omega
        · rw [Finset.card_insert_of_notMem h]
          omega
      · intro b hb
        by_cases h : tipN269 a ∈ spanN269 b
        · exact ⟨tipN269 a,Finset.mem_insert_self _ _,h⟩
        obtain ⟨x,hx,hy⟩ := hcover b ⟨hb,h⟩
        exact ⟨x,Finset.mem_insert_of_mem hx,hy⟩
    · exact ⟨∅,by simp,fun a ha => (ex ⟨tipN269 a,a,ha,rfl⟩).elim⟩

theorem compressN269 {α : Type*} [ConditionallyCompleteLinearOrder α]
    (h l : ℕ → α) (k : ℕ)
    (mon : ∀ x, h (step x) ≤ h x)
    (low : ∀ x, l x ≤ h x)
    (bound : ∃ b, ∀ x, b ≤ h x)
    (cap : ∀ s : Finset (ℕ × ℕ),
      packedN269 (fun a => h (step (tipN269 a)) < l a.1) s → s.card ≤ k) :
    ∃ g : Finset ℕ, g.card ≤ k ∧ ∃ f : ℕ → α,
      (∀ x, l x ≤ f x ∧ f x ≤ h x ∧ f (step x) ≤ f x) ∧
      ∀ x, x ∉ g → f (step x) = f x := by
  classical
  obtain ⟨g,hg,cover⟩ := coverN269
    (fun a => h (step (tipN269 a)) < l a.1) k cap
  let S (x : ℕ) : Set α := {y | ∃ i : ℕ,
    (∀ j < i, (step^[j]) x ∉ g) ∧ y = h ((step^[i]) x)}
  let f (x : ℕ) := sInf (S x)
  have base (x : ℕ) : h x ∈ S x := by
    exact ⟨0,fun j hj => (Nat.not_lt_zero j hj).elim,rfl⟩
  have ne (x : ℕ) : (S x).Nonempty := ⟨h x,base x⟩
  have bd (x : ℕ) : BddBelow (S x) := by
    obtain ⟨b,hb⟩ := bound
    refine ⟨b,?_⟩
    rintro y ⟨i,_,rfl⟩
    exact hb _
  have up (x : ℕ) : f x ≤ h x := csInf_le (bd x) (base x)
  have lower (x : ℕ) : l x ≤ f x := by
    apply le_csInf (ne x)
    rintro y ⟨i,hi,rfl⟩
    cases i with
    | zero => exact low x
    | succ i =>
      apply le_of_not_gt
      intro lt
      rw [Function.iterate_succ_apply'] at lt
      obtain ⟨t,tg,ts⟩ := cover (x,i) lt
      obtain ⟨j,hj,ej⟩ := Finset.mem_image.mp ts
      apply hi j (Finset.mem_range.mp hj)
      rw [← ej] at tg
      exact tg
  have dec (x : ℕ) : f (step x) ≤ f x := by
    apply le_csInf (ne x)
    rintro y ⟨i,hi,rfl⟩
    cases i with
    | zero => exact (up (step x)).trans (mon x)
    | succ i =>
      apply csInf_le (bd (step x))
      exact ⟨i,fun j hj => hi (j+1) (Nat.succ_lt_succ hj),rfl⟩
  refine ⟨g,hg,f,fun x => ⟨lower x,up x,dec x⟩,?_⟩
  intro x hx
  refine le_antisymm (dec x) ?_
  apply le_csInf (ne (step x))
  rintro y ⟨i,hi,rfl⟩
  apply csInf_le (bd x)
  refine ⟨i+1,?_,rfl⟩
  intro j hj
  cases j with
  | zero => exact hx
  | succ j => exact hi j (Nat.lt_of_succ_lt_succ hj)

end OMA.S_oeis_a269304
