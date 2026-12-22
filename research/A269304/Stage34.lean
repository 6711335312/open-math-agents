-- A269304 | Partial results only. The coalescence conjecture remains open.
-- Standalone snapshot. Check separately with the OMA statement module built.
-- AI-assisted Lean 4.33.1 proof, @6711335312. Apache-2.0.
import OMAStatements.S_oeis_a269304
import Mathlib.Data.Nat.Find
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Choose
open OMA.S_oeis_a269304

namespace OMA.S_oeis_a269304

def cofG269 (n : ℕ) : ℕ := n / max 1 (n.primeFactors.sup id)

def visitG269 (a x : ℕ) : Prop := ∃ i : ℕ, (step^[i]) a = x

def skipSumG269 (w : ℕ → ℕ) (j : ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => skipSumG269 w j i + (if i = j then 0 else cofG269 (w i))

def burdenG269 (N H m : ℕ) : Prop :=
  ∃ (w : ℕ → ℕ) (r : ℕ), r ≤ 2*m ∧
    (∀ i < r, N ≤ w i ∧ w i < 5*N ∧
      step (w i) ≤ w (i+1) ∧ w (i+1) ≤ step (w i)+H) ∧
    ∀ j : ℕ, N ≤ 4*skipSumG269 w j r

def spreadG269 (N H m : ℕ) (w : ℕ → ℕ) : Prop :=
  (∀ i ≤ m, N ≤ w i ∧ w i < 5*N) ∧
  ∀ i < m, w i+H < w (i+1)

lemma advanceG269 (n : ℕ) : n < step n :=
  Nat.lt_succ_of_le (Nat.le_add_right n _)

lemma upperG269 (n : ℕ) : step n ≤ 2*n+1 := by
  have h : cofG269 n ≤ n := Nat.div_le_self _ _
  change n+cofG269 n+1 ≤ 2*n+1
  omega

lemma lowerG269 (a i : ℕ) : a+i ≤ (step^[i]) a := by
  induction i with
  | zero => exact le_rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    have h := advanceG269 ((step^[i]) a)
    omega

lemma lastG269 (a t : ℕ) (hat : a ≤ t) :
    ∃ x : ℕ, a ≤ x ∧ x ≤ t ∧ t < step x ∧ visitG269 a x := by
  have hex : ∃ i : ℕ, t < (step^[i]) a := by
    refine ⟨t+1,?_⟩
    have h := lowerG269 a (t+1)
    omega
  have h := Nat.find_spec hex
  have hn : Nat.find hex ≠ 0 := by
    intro e
    rw [e] at h
    exact (not_lt_of_ge hat) h
  obtain ⟨i,hi⟩ : ∃ i, Nat.find hex = i+1 := ⟨Nat.find hex-1,by omega⟩
  have hp : ¬ t < (step^[i]) a := Nat.find_min hex (show i < Nat.find hex by omega)
  rw [hi,Function.iterate_succ_apply'] at h
  exact ⟨(step^[i]) a,(Nat.le_add_right a i).trans (lowerG269 a i),
    le_of_not_gt hp,h,⟨i,rfl⟩⟩

lemma visit_transG269 {a b c : ℕ} (hab : visitG269 a b) (hbc : visitG269 b c) :
    visitG269 a c := by
  obtain ⟨i,hi⟩ := hab
  obtain ⟨j,hj⟩ := hbc
  exact ⟨j+i,by rw [Function.iterate_add_apply,hi,hj]⟩

lemma skip_boundG269 {w : ℕ → ℕ} {H : ℕ}
    (hw : ∀ i, w (i+1) ≤ step (w i)+H) (j n : ℕ) :
    w n ≤ 2*(w 0+n*(H+1)+skipSumG269 w j n) ∧
    (n ≤ j → w n ≤ w 0+n*(H+1)+skipSumG269 w j n) := by
  induction n with
  | zero =>
    simp only [skipSumG269,Nat.zero_mul,Nat.add_zero]
    omega
  | succ n ih =>
    have hs : w (n+1) ≤ w n+cofG269 (w n)+1+H := hw n
    rw [skipSumG269,Nat.succ_mul n (H+1)]
    by_cases h : n = j
    · rw [if_pos h]
      have h0 := ih.2 h.le
      have hc : cofG269 (w n) ≤ w n := Nat.div_le_self _ _
      omega
    · rw [if_neg h]
      have h0 := ih.1
      refine ⟨by omega,fun hn => ?_⟩
      have h1 := ih.2 (by omega)
      omega

lemma slowG269 {N H m : ℕ} (hm : 1 ≤ m)
    (hs : 12*(m*(H+1)) ≤ N) (hf : ¬ burdenG269 N H m)
    (w : ℕ → ℕ) (h0 : w 0 ≤ 2*N+(H+1)) (hlo : ∀ i, N ≤ w i)
    (hw : ∀ i, step (w i) ≤ w (i+1) ∧ w (i+1) ≤ step (w i)+H) :
    ∀ i ≤ 2*m, w i < 5*N := by
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro hi
    by_contra hfar
    apply hf
    refine ⟨w,i,hi,?_,?_⟩
    · intro k hk
      exact ⟨hlo k,ih k hk (by omega),hw k⟩
    · intro j
      have hsum := (skip_boundG269 (fun k => (hw k).2) j i).1
      have hi' := Nat.mul_le_mul_right (H+1) hi
      rw [Nat.mul_assoc] at hi'
      have h1 := Nat.mul_le_mul_right (H+1) hm
      omega

lemma packingG269 {a N H m : ℕ} (ha : a < N) (hm : 1 ≤ m)
    (hs : 12*(m*(H+1)) ≤ N) (hf : ¬ burdenG269 N H m) :
    ∃ w : ℕ → ℕ, spreadG269 N H m w ∧ ∀ i ≤ m, visitG269 a (w i) := by
  obtain ⟨u,_,hu,hn,hit⟩ := lastG269 a (N-1) (by omega)
  let f (n : ℕ) := Classical.choose
    (lastG269 (step n) (step n+H) (Nat.le_add_right _ _))
  have hF (n : ℕ) : step n ≤ f n ∧ f n ≤ step n+H ∧
      step n+H < step (f n) ∧ visitG269 (step n) (f n) :=
    Classical.choose_spec (lastG269 (step n) (step n+H) (Nat.le_add_right _ _))
  have next (n : ℕ) (h : visitG269 a n) : visitG269 a (f n) :=
    visit_transG269 (visit_transG269 h ⟨1,rfl⟩) (hF n).2.2.2
  let w (i : ℕ) := (f^[i+1]) u
  have hw (i : ℕ) : w (i+1) = f (w i) := Function.iterate_succ_apply' _ _ _
  have hstart : N ≤ w 0 ∧ w 0 ≤ 2*N+(H+1) := by
    change N ≤ f u ∧ f u ≤ 2*N+(H+1)
    have h1 := (hF u).1
    have h2 := (hF u).2.1
    have h3 := upperG269 u
    omega
  have link (i : ℕ) : step (w i) ≤ w (i+1) ∧ w (i+1) ≤ step (w i)+H := by
    rw [hw]
    exact ⟨(hF _).1,(hF _).2.1⟩
  have lo (i : ℕ) : N ≤ w i := by
    induction i with
    | zero => exact hstart.1
    | succ i ih => exact ih.trans ((advanceG269 _).le.trans (link i).1)
  have reach (i : ℕ) : visitG269 a (w i) := by
    induction i with
    | zero => exact next u hit
    | succ i ih => rw [hw]; exact next _ ih
  have bound := slowG269 hm hs hf w hstart.2 lo link
  refine ⟨fun i => w (2*i),⟨?_,?_⟩,fun i _ => reach (2*i)⟩
  · intro i hi
    exact ⟨lo _,bound _ (Nat.mul_le_mul_left 2 hi)⟩
  · intro i _
    change w (2*i)+H < w (2*(i+1))
    rw [show 2*(i+1) = 2*i+1+1 by omega]
    have h1 := (hF (w (2*i))).2.2.1
    rw [← hw (2*i)] at h1
    have h2 := (link (2*i+1)).1
    have h3 := advanceG269 (w (2*i))
    omega

lemma spread_distanceG269 {N H m : ℕ} {w : ℕ → ℕ}
    (hw : spreadG269 N H m w) {i j : ℕ} (hij : i < j) (hj : j ≤ m) :
    w i+H < w j := by
  induction j with
  | zero => omega
  | succ j ih =>
    have h := hw.2 j hj
    by_cases he : i = j
    · rw [he]
      exact h
    · have h' := ih (by omega) (by omega)
      omega

lemma shell_transferG269 {N H m z : ℕ} (hm : 1 ≤ m)
    (hs : 12*(m*(H+1)) ≤ N) (hf : ¬ burdenG269 N H m)
    (p : ℕ → ℕ)
    (hc : ∀ x : ℕ, N ≤ x → x < 5*N → ¬ visitG269 x z →
      ∃ j < m, p j ≤ x ∧ x ≤ p j+H) :
    ∀ a < N, visitG269 a z := by
  intro a ha
  obtain ⟨w,hw,hit⟩ := packingG269 ha hm hs hf
  by_contra hn
  have hex (i : ℕ) (hi : i ≤ m) : ∃ j < m, p j ≤ w i ∧ w i ≤ p j+H :=
    hc _ (hw.1 i hi).1 (hw.1 i hi).2 (fun h => hn (visit_transG269 (hit i hi) h))
  choose! k hk hl hu using hex
  have maps (i : ℕ) (hi : i ∈ Finset.range (m+1)) : k i ∈ Finset.range m :=
    Finset.mem_range.mpr (hk i (Nat.le_of_lt_succ (Finset.mem_range.mp hi)))
  have distinct (i j : ℕ) (hij : i < j) (hj : j ≤ m) (he : k i = k j) : False := by
    have h1 := hl i (by omega)
    have h2 := hu j hj
    rw [← he] at h2
    have h3 := spread_distanceG269 hw hij hj
    omega
  have card : (Finset.range m).card < (Finset.range (m+1)).card := by simp
  obtain ⟨i,hi,j,hj,ne,he⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to card (f := k) maps
  rcases lt_or_gt_of_ne ne with h|h
  · exact distinct i j h (Nat.le_of_lt_succ (Finset.mem_range.mp hj)) he
  · exact distinct j i h (Nat.le_of_lt_succ (Finset.mem_range.mp hi)) he.symm

theorem coarse_fullG269
    (hc : ∀ L : ℕ, ∃ (N H m z : ℕ) (p : ℕ → ℕ), L < N ∧ 1 ≤ m ∧
      12*(m*(H+1)) ≤ N ∧ ¬ burdenG269 N H m ∧
      ∀ x : ℕ, N ≤ x → x < 5*N → ¬ visitG269 x z →
        ∃ j < m, p j ≤ x ∧ x ≤ p j+H) :
    ∀ a b : ℕ, 1 ≤ a → 1 ≤ b →
      ∃ i j : ℕ, ∀ k : ℕ, (step^[i+k]) a = (step^[j+k]) b := by
  intro a b _ _
  obtain ⟨N,H,m,z,p,hN,hm,hs,hf,hcover⟩ := hc (a+b)
  have reaches := shell_transferG269 hm hs hf p hcover
  obtain ⟨i,hi⟩ := reaches a (by omega)
  obtain ⟨j,hj⟩ := reaches b (by omega)
  refine ⟨i,j,fun k => ?_⟩
  rw [Nat.add_comm i k,Nat.add_comm j k,Function.iterate_add_apply step k i,
    Function.iterate_add_apply step k j,hi,hj]

end OMA.S_oeis_a269304
