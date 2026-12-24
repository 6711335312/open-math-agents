-- A269304 | Partial results only. The coalescence conjecture remains open.
-- Standalone snapshot. Check separately with the OMA statement module built.
-- AI-assisted Lean 4.33.1 proof, @6711335312. Apache-2.0.
import OMAStatements.S_oeis_a269304
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
open OMA.S_oeis_a269304

namespace OMA.S_oeis_a269304

def topI269 (x : ℕ) : ℕ := max 1 (x.primeFactors.sup id)

def loadI269 (d : ℕ → ℕ) (n r k : ℕ) : ℕ :=
  ∑ i ∈ Finset.range n, min (2^k*d i) r

def apartI269 (d : ℕ → ℕ) (n r q D k : ℕ) : Prop :=
  ∀ i < n, ∀ j < n, i < j → r < 2^(k+2)*d i → r < 2^(k+2)*d j →
    i*(D+2^(k+2))+q ≤ j*(D+2^(k+2))

lemma tallyI269 {s : Finset ℕ} {n q w : ℕ}
    (bound : ∀ i ∈ s, i < n)
    (sep : ∀ i ∈ s, ∀ j ∈ s, i < j → i*w+q ≤ j*w) :
    s.card*q ≤ q+n*w := by
  have aux (b : ℕ) : ∀ t : Finset ℕ, t ⊆ s → t.card ≤ b →
      t.Nonempty → ∃ i ∈ t, t.card*q ≤ q+i*w := by
    induction b with
    | zero =>
      intro t _ ht hn
      have := Finset.card_pos.mpr hn
      omega
    | succ b ih =>
      intro t hsub ht hn
      let j := t.max' hn
      have hj : j ∈ t := t.max'_mem hn
      refine ⟨j,hj,?_⟩
      have hc := Finset.card_erase_add_one hj
      rw [← hc,Nat.add_mul,one_mul]
      by_cases he : (t.erase j).Nonempty
      · have sub : t.erase j ⊆ t := Finset.erase_subset j t
        have hs : t.erase j ⊆ s := fun _ h => hsub (sub h)
        obtain ⟨i,hi,hcost⟩ := ih _ hs (by omega) he
        have lt : i < j := lt_of_le_of_ne (Finset.le_max' t i (sub hi))
          (Finset.mem_erase.mp hi).1
        have := sep i (hsub (sub hi)) j (hsub hj) lt
        omega
      · rw [Finset.not_nonempty_iff_eq_empty.mp he,Finset.card_empty,zero_mul,zero_add]
        exact Nat.le_add_right _ _
  by_cases hn : s.Nonempty
  · obtain ⟨i,hi,h⟩ := aux s.card s (fun _ h => h) le_rfl hn
    exact h.trans (Nat.add_le_add le_rfl (Nat.mul_le_mul_right _ (bound i hi).le))
  · rw [Finset.not_nonempty_iff_eq_empty.mp hn,Finset.card_empty,zero_mul]
    exact Nat.zero_le _

lemma rampI269 {d : ℕ → ℕ} {n r q D k : ℕ}
    (h : apartI269 d n r q D k) :
    2*(q*loadI269 d n r (k+1)) ≤
      q*loadI269 d n r (k+2)+r*(q+n*(D+2^(k+2))) := by
  let s := (Finset.range n).filter (fun i => r < 2^(k+2)*d i)
  have hs : s.card*q ≤ q+n*(D+2^(k+2)) := by
    apply tallyI269
    · intro i hi
      exact Finset.mem_range.mp (Finset.mem_filter.mp hi).1
    · intro i hi j hj hij
      obtain ⟨hi1,hi2⟩ := Finset.mem_filter.mp hi
      obtain ⟨hj1,hj2⟩ := Finset.mem_filter.mp hj
      exact h i (Finset.mem_range.mp hi1) j (Finset.mem_range.mp hj1) hij hi2 hj2
  have he : s.card*r = ∑ i ∈ Finset.range n,
      if r < 2^(k+2)*d i then r else 0 := by
    rw [← Finset.sum_filter]
    simp [s]
  have hm : 2*loadI269 d n r (k+1) ≤ loadI269 d n r (k+2)+s.card*r := by
    rw [he]
    unfold loadI269
    rw [Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i _
    rw [show 2^(k+2)*d i = 2*(2^(k+1)*d i) by
      rw [show k+2=k+1+1 by omega,pow_succ',mul_assoc]]
    split <;> omega
  linarith only [Nat.mul_le_mul_left q hm,Nat.mul_le_mul_left r hs]

lemma layersI269 {d : ℕ → ℕ} {n r q D b : ℕ}
    (hw : ∀ k < b, apartI269 d n r q D k) :
    2^b*q*loadI269 d n r 1+r*(q+n*D) ≤
      q*loadI269 d n r (b+1)+2^b*r*(q+n*D+2*n*b) := by
  induction b with
  | zero => simp
  | succ b ih =>
    have prev := ih (fun k hk => hw k (by omega))
    have cur := rampI269 (hw b (by omega))
    rw [pow_add (2 : ℕ) b 2,show (2 : ℕ)^2=4 by rfl] at cur
    rw [pow_succ]
    linarith only [prev,cur]

theorem smooth_pairI269 (x : ℕ → ℕ) (n r b D : ℕ)
    (hx : ∀ i < n, 1 < x i ∧ x i ≤ r)
    (hb : 8*n ≤ 2^b)
    (hsum : 5*r < 8*(∑ i ∈ Finset.range n, (step (x i)-(x i+1)))) :
    ∃ i < n, ∃ j < n, i < j ∧
      (j-i)*(D+max (topI269 (x i)) (topI269 (x j))) ≤ 8*n*(D+2*b) := by
  let d (i : ℕ) := step (x i)-(x i+1)
  let q := 8*n*(D+2*b)+1
  change 5*r < 8*(∑ i ∈ Finset.range n, d i) at hsum
  have fee (i : ℕ) (hi : i < n) : topI269 (x i)*d i ≤ r := by
    have e : d i = x i / topI269 (x i) := by
      unfold d step topI269
      rw [Nat.add_sub_add_right, Nat.add_sub_cancel_left]
    rw [e]
    have hm := Nat.mod_add_div (x i) (topI269 (x i))
    have hr := (hx i hi).2
    omega
  have small (i : ℕ) (hi : i < n) : 2*d i ≤ r := by
    obtain ⟨p,hp⟩ := Nat.nonempty_primeFactors.mpr (hx i hi).1
    have hle : p ≤ (x i).primeFactors.sup id := Finset.le_sup (f := id) hp
    have hl : 2 ≤ topI269 (x i) :=
      (Nat.prime_of_mem_primeFactors hp).two_le.trans (hle.trans (le_max_right _ _))
    exact (Nat.mul_le_mul_right _ hl).trans (fee i hi)
  by_contra bad
  have hw (k : ℕ) (_hk : k < b) : apartI269 d n r q D k := by
    intro i hi j hj hij li lj
    have below (t : ℕ) (ht : t < n) (h : r < 2^(k+2)*d t) :
        topI269 (x t) ≤ 2^(k+2) := by
      by_contra hne
      have hmul := Nat.mul_le_mul_right (d t)
        (show 2^(k+2) ≤ topI269 (x t) by omega)
      exact h.not_ge (hmul.trans (fee t ht))
    have hq : q ≤ (j-i)*(D+max (topI269 (x i)) (topI269 (x j))) := by
      unfold q
      exact Nat.succ_le_of_lt (lt_of_not_ge (fun e => bad ⟨i,hi,j,hj,hij,e⟩))
    have hmax : D+max (topI269 (x i)) (topI269 (x j)) ≤ D+2^(k+2) :=
      Nat.add_le_add le_rfl (max_le (below i hi li) (below j hj lj))
    calc
      _ ≤ i*(D+2^(k+2))+(j-i)*(D+2^(k+2)) :=
        Nat.add_le_add le_rfl (hq.trans (Nat.mul_le_mul_left _ hmax))
      _ = _ := by rw [← Nat.add_mul,Nat.add_sub_of_le hij.le]
  have first : loadI269 d n r 1 = 2*(∑ i ∈ Finset.range n, d i) := by
    unfold loadI269
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    rw [pow_one,min_eq_left (small i (Finset.mem_range.mp hi))]
  have last : loadI269 d n r (b+1) ≤ n*r := by
    unfold loadI269
    calc
      _ ≤ ∑ _i ∈ Finset.range n, r := by
        apply Finset.sum_le_sum
        intro i _
        exact min_le_right _ _
      _ = n*r := by simp
  have key := layersI269 hw
  rw [first] at key
  have hq : 8*n*(D+2*b) ≤ q := Nat.le_succ _
  have hp : 0 < 2^b*q := Nat.mul_pos (pow_pos (by decide) _) (Nat.succ_pos _)
  have ht := Nat.mul_lt_mul_of_pos_left hsum hp
  have hu := Nat.mul_le_mul_right (q*r) hb
  have hv := Nat.mul_le_mul_left (2^b*r) hq
  have hz := Nat.mul_le_mul_left q last
  have hn : 0 ≤ r*(q+n*D) := Nat.zero_le _
  linarith only [key,ht,hu,hv,hz,hn]

end OMA.S_oeis_a269304
