-- A269304 | Partial results only. The coalescence conjecture remains open.
-- Standalone snapshot. Check separately with the OMA statement module built.
-- AI-assisted Lean 4.33.1 proof, @6711335312. Apache-2.0.
import OMAStatements.S_oeis_a269304
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
open OMA.S_oeis_a269304

namespace OMA.S_oeis_a269304

def cutH269 (a : ℕ) : ℕ → ℕ
  | 0 => a
  | t+1 => if step (cutH269 a t) = t+1 then t+1 else cutH269 a t

def gapH269 (x y : ℕ) : ℕ := x-y+(y-x)

def ageH269 (a t : ℕ) : ℕ := t-cutH269 a t

def restH269 (a u t : ℕ) : ℕ := min (step (cutH269 a t)) u-t

def driftH269 (a b t : ℕ) : ℕ := gapH269 (cutH269 a t) (cutH269 b t)

def tickH269 (a b c d : ℕ) : Prop :=
  (b = 1 ∧ c = 0) ∨ (b = d+1 ∧ c = a+1)

def reserveH269 (a b c d : ℕ) : ℕ :=
  a*b+c*d-2*(min a c*min b d)

def heldH269 (a b u t : ℕ) : ℕ :=
  reserveH269 (ageH269 a t) (restH269 a u t)
    (ageH269 b t) (restH269 b u t)

lemma limitsH269 (x : ℕ) : x < step x ∧ step x ≤ 2*x+1 := by
  have h : x / max 1 (x.primeFactors.sup id) ≤ x := Nat.div_le_self _ _
  unfold step
  constructor
  · exact Nat.lt_succ_of_le (Nat.le_add_right _ _)
  · omega

lemma cut_specH269 (a t : ℕ) :
    cutH269 a t ≤ max a t ∧ t < step (cutH269 a t) ∧
      ∃ i : ℕ, (step^[i]) a = cutH269 a t := by
  induction t with
  | zero =>
    rw [cutH269]
    exact ⟨le_max_left _ _,(Nat.zero_le a).trans_lt (limitsH269 a).1,0,rfl⟩
  | succ t ih =>
    obtain ⟨hu,hs,i,hi⟩ := ih
    by_cases h : step (cutH269 a t) = t+1
    · rw [cutH269,if_pos h]
      refine ⟨le_max_right _ _,(limitsH269 _).1,i+1,?_⟩
      rw [Function.iterate_succ_apply',hi,h]
    · rw [cutH269,if_neg h]
      exact ⟨by omega,by omega,i,hi⟩

lemma path_tickH269 {a u t : ℕ} (ha : a ≤ t) (ht : t < u) :
    tickH269 (ageH269 a t) (restH269 a u t)
      (ageH269 a (t+1)) (restH269 a u (t+1)) := by
  obtain ⟨hx,hs,_⟩ := cut_specH269 a t
  have hc : cutH269 a (t+1) =
      if step (cutH269 a t) = t+1 then t+1 else cutH269 a t := by
    rw [cutH269]
  unfold tickH269 ageH269 restH269
  by_cases h : step (cutH269 a t) = t+1
  · left
    rw [hc,if_pos h]
    omega
  · right
    rw [hc,if_neg h]
    omega

lemma tick_minH269 {a b c d e f g h : ℕ}
    (p : tickH269 a b e f) (q : tickH269 c d g h) :
    tickH269 (min a c) (min b d) (min e g) (min f h) := by
  unfold tickH269 at p q ⊢
  rcases p with ⟨p1,p2⟩|⟨p1,p2⟩ <;>
    rcases q with ⟨q1,q2⟩|⟨q1,q2⟩ <;> omega

lemma tick_areaH269 {a b c d : ℕ} (h : tickH269 a b c d) :
    c*d+a+1 = a*b+b := by
  rcases h with ⟨hb,hc⟩|⟨hb,hc⟩
  · rw [hb,hc,Nat.zero_mul,Nat.mul_one,Nat.zero_add]
  · rw [hb,hc,Nat.add_mul,Nat.one_mul,Nat.mul_add,Nat.mul_one]
    omega

lemma reserve_eqH269 (a b c d : ℕ) :
    reserveH269 a b c d+2*(min a c*min b d) = a*b+c*d := by
  unfold reserveH269
  apply Nat.sub_add_cancel
  have h1 := Nat.mul_le_mul (min_le_left a c) (min_le_left b d)
  have h2 := Nat.mul_le_mul (min_le_right a c) (min_le_right b d)
  omega

lemma gap_eqH269 (a b : ℕ) : gapH269 a b+2*min a b = a+b := by
  unfold gapH269
  omega

lemma balanceH269 {a b c d e f g h : ℕ}
    (p : tickH269 a b e f) (q : tickH269 c d g h) :
    gapH269 b d+reserveH269 a b c d = gapH269 a c+reserveH269 e f g h := by
  have h1 := tick_areaH269 p
  have h2 := tick_areaH269 q
  have h3 := tick_areaH269 (tick_minH269 p q)
  have h4 := reserve_eqH269 a b c d
  have h5 := reserve_eqH269 e f g h
  have h6 := gap_eqH269 a c
  have h7 := gap_eqH269 b d
  omega

lemma price_stepH269 {a b u t : ℕ} (ha : a ≤ t) (hb : b ≤ t) (ht : t < u) :
    gapH269 (restH269 a u t) (restH269 b u t)+heldH269 a b u t =
      driftH269 a b t+heldH269 a b u (t+1) := by
  have he : gapH269 (ageH269 a t) (ageH269 b t) = driftH269 a b t := by
    have h1 := (cut_specH269 a t).1
    have h2 := (cut_specH269 b t).1
    unfold driftH269 ageH269 gapH269
    omega
  rw [← he]
  exact balanceH269 (path_tickH269 ha ht) (path_tickH269 hb ht)

lemma accrualH269 {a b L u : ℕ} (ha : a ≤ L) (hb : b ≤ L)
    (w : ℕ → ℕ)
    (hw : ∀ t, L ≤ t → t < u → w t ≤ driftH269 a b t+
      gapH269 (restH269 a u t) (restH269 b u t))
    (n : ℕ) (hn : L+n ≤ u) :
    (∑ i ∈ Finset.range n, w (L+i))+heldH269 a b u L ≤
      2*(∑ i ∈ Finset.range n, driftH269 a b (L+i))+heldH269 a b u (L+n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ,Finset.sum_range_succ,Nat.add_succ L n]
    have h1 := ih (by omega)
    have h2 := hw (L+n) (by omega) (by omega)
    have h3 := price_stepH269 (a := a) (b := b) (u := u) (t := L+n)
      (by omega) (by omega) (by omega)
    rw [← Nat.succ_eq_add_one (L+n)] at h3
    omega

lemma clipped_gapH269 {a b L t : ℕ} (ha : a ≤ t) (hb : b ≤ t)
    (ht : t < 2*L) :
    gapH269 (restH269 a (L+3*L) t) (restH269 b (L+3*L) t) =
      gapH269 (step (cutH269 a t)) (step (cutH269 b t)) := by
  obtain ⟨h1,h2,_⟩ := cut_specH269 a t
  obtain ⟨h3,h4,_⟩ := cut_specH269 b t
  have h5 := (limitsH269 (cutH269 a t)).2
  have h6 := (limitsH269 (cutH269 b t)).2
  unfold gapH269 restH269
  omega

lemma held_endH269 (a b u : ℕ) : heldH269 a b u u = 0 := by
  have h (x : ℕ) : restH269 x u u = 0 := by
    unfold restH269
    omega
  unfold heldH269 reserveH269
  rw [h a,h b]
  simp

theorem windowH269 {a b L : ℕ} (ha : a ≤ L) (hb : b ≤ L)
    (w : ℕ → ℕ) (hz : ∀ t, 2*L ≤ t → w t = 0)
    (hsep : ∀ t, L ≤ t → t < 2*L → ∀ x y : ℕ,
      x ≤ t → t < step x → y ≤ t → t < step y → x ≠ y →
      w t ≤ gapH269 x y+gapH269 (step x) (step y))
    (hcost : 2*(∑ i ∈ Finset.range (3*L), driftH269 a b (L+i)) <
      ∑ i ∈ Finset.range (3*L), w (L+i)) :
    ∃ i j : ℕ, (step^[i]) a < 4*L ∧
      ∀ k : ℕ, (step^[i+k]) a = (step^[j+k]) b := by
  by_contra bad
  have hw (t : ℕ) (hl : L ≤ t) (_hu : t < L+3*L) :
      w t ≤ driftH269 a b t+
        gapH269 (restH269 a (L+3*L) t) (restH269 b (L+3*L) t) := by
    by_cases ht : t < 2*L
    · obtain ⟨h1,h2,i,hi⟩ := cut_specH269 a t
      obtain ⟨h3,h4,j,hj⟩ := cut_specH269 b t
      have ne : cutH269 a t ≠ cutH269 b t := by
        intro he
        apply bad
        refine ⟨i,j,by omega,fun k => ?_⟩
        rw [Nat.add_comm i k,Nat.add_comm j k,
          Function.iterate_add_apply step k i,Function.iterate_add_apply step k j,
          hi,hj,he]
      rw [clipped_gapH269 (ha.trans hl) (hb.trans hl) ht]
      exact hsep t hl ht _ _ (by omega) h2 (by omega) h4 ne
    · rw [hz t (by omega)]
      exact Nat.zero_le _
  have h := accrualH269 ha hb w hw (3*L) le_rfl
  rw [held_endH269] at h
  omega

end OMA.S_oeis_a269304
