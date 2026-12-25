-- A269304 | Partial results only. The coalescence conjecture remains open.
-- Standalone snapshot. Check separately with the OMA statement module built.
-- AI-assisted Lean 4.33.1 proof, @6711335312. Apache-2.0.
import OMAStatements.S_oeis_a269304
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
open OMA.S_oeis_a269304

namespace OMA.S_oeis_a269304

def topK269 (n : ℕ) : ℕ := max 1 (n.primeFactors.sup id)

def factorsK269 (s : Finset ℕ) (n : ℕ) : Finset ℕ :=
  s.filter (fun q => q ∣ n)

def scoreK269 (s : Finset ℕ) (n : ℕ) : ℕ :=
  (factorsK269 s n).card + (s.filter (fun q => q*q ∣ n)).card

lemma factorK269 {n : ℕ} (hn : 1 < n) :
    (topK269 n).Prime ∧ topK269 n * (n / topK269 n) = n := by
  obtain ⟨p,hp,he⟩ := Finset.exists_mem_eq_sup n.primeFactors
    (Nat.nonempty_primeFactors.mpr hn) id
  change n.primeFactors.sup id = p at he
  have pp := Nat.prime_of_mem_primeFactors hp
  unfold topK269
  rw [he,max_eq_right pp.one_le]
  exact ⟨pp,Nat.mul_div_cancel' (Nat.dvd_of_mem_primeFactors hp)⟩

lemma score_shiftK269 (s : Finset ℕ) {n : ℕ} (hn : 1 < n)
    (pr : ∀ q ∈ s, Nat.Prime q) (low : ∀ q ∈ s, q < topK269 n) :
    (factorsK269 s n).card + (factorsK269 s (topK269 n+1)).card ≤
      scoreK269 s (step n-1) := by
  let p := topK269 n
  let d := n/p
  let A := factorsK269 s n
  let B := factorsK269 s (p+1)
  have pp : p.Prime := (factorK269 hn).1
  have fac : p*d = n := (factorK269 hn).2
  have shift : step n-1 = (p+1)*d := by
    change n+d+1-1 = (p+1)*d
    rw [Nat.add_sub_cancel,Nat.add_mul,one_mul,fac]
  have strip (q : ℕ) (hq : q ∈ A) : q ∣ d := by
    obtain ⟨hs,hd⟩ := Finset.mem_filter.mp hq
    have hprod : q ∣ p*d := by rw [fac]; exact hd
    rcases (pr q hs).dvd_mul.mp hprod with h | h
    · have hq2 := (pr q hs).two_le
      have hlt : q < p := low q hs
      have := pp.eq_one_or_self_of_dvd q h
      omega
    · exact h
  have hu : A ∪ B ⊆ factorsK269 s (step n-1) := by
    intro q hq
    rw [shift]
    rcases Finset.mem_union.mp hq with h | h
    · exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp h).1,
        dvd_mul_of_dvd_right (strip q h) _⟩
    · obtain ⟨hs,hd⟩ := Finset.mem_filter.mp h
      exact Finset.mem_filter.mpr ⟨hs,dvd_mul_of_dvd_left hd _⟩
  have hi : A ∩ B ⊆ s.filter (fun q => q*q ∣ step n-1) := by
    intro q hq
    obtain ⟨ha,hb⟩ := Finset.mem_inter.mp hq
    obtain ⟨hs,hd⟩ := Finset.mem_filter.mp hb
    obtain ⟨i,hi⟩ := hd
    obtain ⟨j,hj⟩ := strip q ha
    refine Finset.mem_filter.mpr ⟨hs,i*j,?_⟩
    rw [shift,hi,hj,mul_mul_mul_comm q i q j]
  have h := Nat.add_le_add (Finset.card_le_card hu) (Finset.card_le_card hi)
  rw [Finset.card_union_add_card_inter] at h
  exact h

theorem image_boundK269 (s A T : Finset ℕ) (k l : ℕ)
    (pr : ∀ q ∈ s, Nat.Prime q)
    (data : ∀ n ∈ A, 1 < n ∧ ∀ q ∈ s, q < topK269 n)
    (cover : ∀ n ∈ A, step n ∈ T) :
    (A.image step).card ≤
      (A.filter (fun n => (factorsK269 s n).card < k)).card +
      (A.filter (fun n => (factorsK269 s (topK269 n+1)).card < l)).card +
      (T.filter (fun t => k+l ≤ scoreK269 s (t-1))).card := by
  let U := A.filter (fun n => (factorsK269 s n).card < k)
  let V := A.filter (fun n => (factorsK269 s (topK269 n+1)).card < l)
  let Z := T.filter (fun t => k+l ≤ scoreK269 s (t-1))
  have sub : A.image step ⊆ (U ∪ V).image step ∪ Z := by
    intro t ht
    obtain ⟨n,hn,rfl⟩ := Finset.mem_image.mp ht
    apply Finset.mem_union.mpr
    by_cases h : n ∈ U ∪ V
    · exact Or.inl (Finset.mem_image.mpr ⟨n,h,rfl⟩)
    right
    have hu : k ≤ (factorsK269 s n).card := by
      by_contra! hh
      exact h (Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr ⟨hn,hh⟩)))
    have hv : l ≤ (factorsK269 s (topK269 n+1)).card := by
      by_contra! hh
      exact h (Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨hn,hh⟩)))
    exact Finset.mem_filter.mpr ⟨cover n hn,(Nat.add_le_add hu hv).trans
      (score_shiftK269 s (data n hn).1 pr (data n hn).2)⟩
  calc
    _ ≤ ((U ∪ V).image step ∪ Z).card := Finset.card_le_card sub
    _ ≤ ((U ∪ V).image step).card + Z.card := Finset.card_union_le _ _
    _ ≤ U.card + V.card + Z.card :=
      Nat.add_le_add (Finset.card_image_le.trans (Finset.card_union_le U V)) le_rfl

theorem small_fibersK269 (A : Finset ℕ) (k : ℕ) :
    (A.filter (fun n => (A.filter (fun m => step m = step n)).card ≤ k)).card ≤
      (A.image step).card*k := by
  let B := A.filter (fun n => (A.filter (fun m => step m = step n)).card ≤ k)
  have count : B.card = ∑ t ∈ A.image step,
      (B.filter (fun n => step n = t)).card := by
    calc
      B.card = ∑ _n ∈ B, (1 : ℕ) := by simp
      _ = ∑ n ∈ B, ∑ t ∈ A.image step, if step n = t then 1 else 0 := by
        apply Finset.sum_congr rfl
        intro n hn
        have hm : step n ∈ A.image step :=
          Finset.mem_image.mpr ⟨n,(Finset.mem_filter.mp hn).1,rfl⟩
        simp [hm]
      _ = _ := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro t _
        rw [← Finset.sum_filter]
        simp
  change B.card ≤ _
  rw [count]
  calc
    _ ≤ ∑ _t ∈ A.image step, k := by
      apply Finset.sum_le_sum
      intro t _
      by_cases h : (B.filter (fun n => step n = t)).Nonempty
      · obtain ⟨n,hn⟩ := h
        obtain ⟨hb,he⟩ := Finset.mem_filter.mp hn
        have bound : (A.filter (fun m => step m = step n)).card ≤ k :=
          (Finset.mem_filter.mp hb).2
        rw [he] at bound
        apply le_trans _ bound
        apply Finset.card_le_card
        intro m hm
        obtain ⟨hm1,hm2⟩ := Finset.mem_filter.mp hm
        exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hm1).1,hm2⟩
      · rw [Finset.not_nonempty_iff_eq_empty.mp h,Finset.card_empty]
        exact Nat.zero_le _
    _ = _ := by simp

end OMA.S_oeis_a269304
