-- A269304 | Partial results only. The coalescence conjecture remains open.
-- Standalone snapshot. Check separately with the OMA statement module built.
-- AI-assisted Lean 4.33.1 proof, @6711335312. Apache-2.0.
import OMAStatements.S_oeis_a269304
import Mathlib
open OMA.S_oeis_a269304

namespace OMA.S_oeis_a269304

def peakD269 (n : ℕ) : ℕ := max 1 (n.primeFactors.sup id)

def weightD269 (x i : ℕ) : ℚ :=
  1 / (peakD269 ((step^[i]) x) : ℚ)

def massD269 (x m : ℕ) : ℚ :=
  ∑ i ∈ Finset.range m, weightD269 x i

def slopeD269 (x m : ℕ) : ℚ :=
  ∏ i ∈ Finset.range m, (1 + weightD269 x i)

def labelsD269 (x : ℕ) : ℕ → List ℕ
  | 0 => []
  | m+1 => peakD269 ((step^[m]) x) :: labelsD269 x m

def blockSumD269 (w : ℕ → ℚ) (a m : ℕ) : ℚ :=
  ∑ i ∈ Finset.range m, w (a+i)

def spacedD269 (x m : ℕ) (D : ℚ) : Prop :=
  ∀ i j : ℕ, i < j → j < m →
    D ≤ ((j : ℚ)-(i : ℚ)) *
      max (peakD269 ((step^[i]) x) : ℚ) (peakD269 ((step^[j]) x) : ℚ)

lemma peak_posD269 (n : ℕ) : 0 < (peakD269 n : ℚ) := by
  have h : 0 < peakD269 n := lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
  exact_mod_cast h

lemma factorD269 {n : ℕ} (hn : 1 < n) :
    (peakD269 n).Prime ∧ peakD269 n * (n / peakD269 n) = n := by
  obtain ⟨p,hp,he⟩ := Finset.exists_mem_eq_sup n.primeFactors
    (Nat.nonempty_primeFactors.mpr hn) id
  change n.primeFactors.sup id = p at he
  have h := Nat.prime_of_mem_primeFactors hp
  unfold peakD269
  rw [he,max_eq_right h.one_le]
  exact ⟨h,Nat.mul_div_cancel' (Nat.dvd_of_mem_primeFactors hp)⟩

lemma nextD269 (n : ℕ) : n < step n := by
  exact Nat.lt_succ_of_le (Nat.le_add_right n (n / peakD269 n))

lemma lowerD269 (x i : ℕ) : x ≤ (step^[i]) x := by
  induction i with
  | zero => exact le_rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    exact ih.trans (nextD269 _).le

lemma weight_posD269 (x i : ℕ) : 0 < weightD269 x i := by
  unfold weightD269
  exact one_div_pos.mpr (peak_posD269 _)

lemma formulaD269 {n : ℕ} (hn : 1 < n) :
    (step n : ℚ) = (1 + 1 / (peakD269 n : ℚ)) * (n : ℚ) + 1 := by
  have hf := (factorD269 hn).2
  have he : (peakD269 n : ℚ) * ((n / peakD269 n : ℕ) : ℚ) = (n : ℚ) := by
    exact_mod_cast hf
  have hd : (1 / (peakD269 n : ℚ)) * (n : ℚ) =
      ((n / peakD269 n : ℕ) : ℚ) := by
    rw [one_div,← he,← mul_assoc,inv_mul_cancel₀ (peak_posD269 n).ne',one_mul]
  rw [show step n = n + n / peakD269 n + 1 by rfl,
    Nat.cast_add,Nat.cast_add,Nat.cast_one,add_mul,one_mul,hd]

lemma point_nextD269 {x : ℕ} (hx : 1 < x) (m : ℕ) :
    ((step^[m+1]) x : ℚ) = (1+weightD269 x m) * ((step^[m]) x : ℚ) + 1 := by
  rw [Function.iterate_succ_apply']
  exact formulaD269 (hx.trans_le (lowerD269 x m))

lemma mass_nextD269 (x m : ℕ) :
    massD269 x (m+1) = massD269 x m + weightD269 x m := by
  unfold massD269
  rw [Finset.sum_range_succ]

lemma slope_nextD269 (x m : ℕ) :
    slopeD269 x (m+1) = slopeD269 x m * (1+weightD269 x m) := by
  unfold slopeD269
  rw [Finset.prod_range_succ]

lemma slope_wordD269 (x m : ℕ) :
    slopeD269 x m = ((labelsD269 x m).map
      (fun p : ℕ => (1 : ℚ) + 1 / (p : ℚ))).prod := by
  induction m with
  | zero => simp [slopeD269,labelsD269]
  | succ m ih =>
    rw [slope_nextD269,ih]
    simp only [labelsD269,List.map_cons,List.prod_cons,weightD269]
    exact mul_comm _ _

lemma perm_slopeD269 {x y m : ℕ} (h : (labelsD269 x m).Perm (labelsD269 y m)) :
    slopeD269 x m = slopeD269 y m := by
  rw [slope_wordD269,slope_wordD269]
  exact (h.map (fun p : ℕ => (1 : ℚ) + 1 / (p : ℚ))).prod_eq

lemma block_pairD269 (w : ℕ → ℚ) (a m : ℕ) :
    blockSumD269 w a (m+m) = blockSumD269 w a m + blockSumD269 w (a+m) m := by
  unfold blockSumD269
  rw [Finset.sum_range_add]
  simp only [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]

theorem dyadic_weightD269 (w : ℕ → ℚ) (t a : ℕ)
    (hsep : ∀ i j : ℕ, a ≤ i → i < j → j < a+2^t →
      min (w i) (w j) ≤ (j : ℚ)-(i : ℚ)) :
    ∃ i : ℕ, a ≤ i ∧ i < a+2^t ∧
      blockSumD269 w a (2^t) ≤ w i + (t : ℚ)*2^t := by
  induction t generalizing a with
  | zero =>
    refine ⟨a,le_rfl,by simp,?_⟩
    simp [blockSumD269]
  | succ t ih =>
    have hlen : (2 : ℕ)^(t+1) = 2^t+2^t := by
      rw [pow_succ]
      omega
    rw [hlen] at hsep ⊢
    obtain ⟨i,hi,hi',hl⟩ := ih a (by
      intro i j ha hij hj
      exact hsep i j ha hij (by omega))
    obtain ⟨j,hj,hj',hr⟩ := ih (a+2^t) (by
      intro i j ha hij hj
      exact hsep i j (by omega) hij (by omega))
    have hmin := hsep i j hi (by omega) (by omega)
    have hdist : (j : ℚ) < (i : ℚ) + 2*(2 : ℚ)^t := by
      exact_mod_cast (show j < i+2*2^t by omega)
    have hm : min (w i) (w j) ≤ 2*(2 : ℚ)^t := by
      linarith only [hmin,hdist]
    have hnum : ((t+1 : ℕ) : ℚ)*(2 : ℚ)^(t+1) =
        (t : ℚ)*2^t+(t : ℚ)*2^t+2*2^t := by
      rw [Nat.cast_add,Nat.cast_one,pow_succ]
      ring
    rw [block_pairD269,hnum]
    rcases le_total (w i) (w j) with h|h
    · rw [min_eq_left h] at hm
      refine ⟨j,by omega,by omega,?_⟩
      linarith only [hl,hr,hm]
    · rw [min_eq_right h] at hm
      refine ⟨i,hi,by omega,?_⟩
      linarith only [hl,hr,hm]

theorem dyadic_massD269 {x t : ℕ} {D b : ℚ}
    (hsep : spacedD269 x (2^t) D)
    (hcap : ∀ i : ℕ, i < 2^t → D ≤ b*(peakD269 ((step^[i]) x) : ℚ)) :
    D * massD269 x (2^t) ≤ b + (t : ℚ)*2^t := by
  let w : ℕ → ℚ := fun i => D*weightD269 x i
  have scale (i : ℕ) (r : ℚ)
      (h : D ≤ r*(peakD269 ((step^[i]) x) : ℚ)) : w i ≤ r := by
    change D*(1 / (peakD269 ((step^[i]) x) : ℚ)) ≤ r
    rw [← mul_div_assoc,mul_one]
    exact (div_le_iff₀ (peak_posD269 _)).mpr h
  have sep (i j : ℕ) (_hi : 0 ≤ i) (hij : i < j) (hj : j < 0+2^t) :
      min (w i) (w j) ≤ (j : ℚ)-(i : ℚ) := by
    have h := hsep i j hij (by omega)
    rcases le_total (peakD269 ((step^[i]) x) : ℚ)
        (peakD269 ((step^[j]) x) : ℚ) with hle|hle
    · rw [max_eq_right hle] at h
      exact (min_le_right _ _).trans (scale j _ h)
    · rw [max_eq_left hle] at h
      exact (min_le_left _ _).trans (scale i _ h)
  obtain ⟨i,_,hi,hs⟩ := dyadic_weightD269 w t 0 sep
  have hb : w i ≤ b := scale i b (hcap i (by omega))
  have he : blockSumD269 w 0 (2^t) = D*massD269 x (2^t) := by
    simp only [blockSumD269,w,zero_add,massD269,Finset.mul_sum]
  rw [he] at hs
  linarith only [hs,hb]

theorem affine_boundsD269 {x : ℕ} (hx : 1 < x) (m : ℕ) :
    1 ≤ slopeD269 x m ∧
    slopeD269 x m*(x : ℚ)+(m : ℚ) ≤ ((step^[m]) x : ℚ) ∧
    ((step^[m]) x : ℚ) ≤ slopeD269 x m*((x : ℚ)+(m : ℚ)) ∧
    slopeD269 x m-1 ≤ slopeD269 x m*massD269 x m := by
  induction m with
  | zero => simp [slopeD269,massD269]
  | succ m ih =>
    obtain ⟨hs,hl,hu,hb⟩ := ih
    have hr := weight_posD269 x m
    have hp : 0 ≤ 1+weightD269 x m := by linarith only [hr]
    have hs0 : 0 ≤ slopeD269 x m := by linarith only [hs]
    have hi : 1 ≤ slopeD269 x m*(1+weightD269 x m) := by
      have hm := mul_nonneg hs0 hr.le
      linarith only [hm,hs]
    have hl' := mul_le_mul_of_nonneg_left hl hp
    have hu' := mul_le_mul_of_nonneg_left hu hp
    have hb' := mul_le_mul_of_nonneg_left hb hp
    have hinc := mul_le_mul_of_nonneg_right hi hr.le
    have hm0 : 0 ≤ (m : ℚ) := by positivity
    have hw := mul_nonneg hr.le hm0
    rw [slope_nextD269,mass_nextD269,point_nextD269 hx,Nat.cast_add,Nat.cast_one]
    refine ⟨hi,?_,?_,?_⟩
    · linarith only [hl',hw]
    · linarith only [hu',hi]
    · linarith only [hb',hinc]

theorem dyadic_growthD269 {x t : ℕ} {D : ℚ}
    (hx : 3*2^t ≤ x) (hD : 0 < D)
    (hlarge : 6*(t : ℚ)*2^t ≤ D)
    (hsep : spacedD269 x (2^t) D) :
    (step^[2^t]) x ≤ 4*x := by
  have ht : 0 < (2 : ℕ)^t := pow_pos (by decide) _
  have hx1 : 1 < x := by omega
  have hcap (i : ℕ) (_hi : i < 2^t) :
      D ≤ D/2*(peakD269 ((step^[i]) x) : ℚ) := by
    have hn := hx1.trans_le (lowerD269 x i)
    have hp : (2 : ℚ) ≤ (peakD269 ((step^[i]) x) : ℚ) := by
      exact_mod_cast (factorD269 hn).1.two_le
    have hm := mul_le_mul_of_nonneg_left hp hD.le
    linarith only [hm]
  have hb := dyadic_massD269 hsep hcap
  have hmass : massD269 x (2^t) ≤ 2/3 := by
    by_contra! h
    have hm := mul_lt_mul_of_pos_left h hD
    linarith only [hm,hb,hlarge]
  obtain ⟨hs,_,hu,hb'⟩ := affine_boundsD269 hx1 (2^t)
  have hs0 : 0 ≤ slopeD269 x (2^t) := by linarith only [hs]
  have hs3 : slopeD269 x (2^t) ≤ 3 := by
    have hm := mul_le_mul_of_nonneg_left hmass hs0
    linarith only [hm,hb']
  have hfx : 3*(2 : ℚ)^t ≤ (x : ℚ) := by exact_mod_cast hx
  have hz : ((step^[2^t]) x : ℚ) ≤ 4*(x : ℚ) := by
    have hm := mul_le_mul_of_nonneg_right hs3
      (show (0 : ℚ) ≤ (x : ℚ)+(2 : ℚ)^t by positivity)
    push_cast at hu
    linarith only [hu,hm,hfx]
  exact_mod_cast hz

theorem offsetD269 {x d m : ℕ} (hx : 1 < x) (hm : 0 < m) (hd : d ≤ m)
    (he : slopeD269 (x+d) m = slopeD269 x m)
    (hsmall : 3*(m : ℚ)*massD269 x m < 1) :
    (step^[m]) (x+d) = (step^[m]) x+d := by
  obtain ⟨hs,hl,hu,hb⟩ := affine_boundsD269 hx m
  obtain ⟨_,hly,huy,_⟩ := affine_boundsD269 (x := x+d) (by omega) m
  rw [he,Nat.cast_add] at hly huy
  have hM : 0 ≤ massD269 x m := by
    unfold massD269
    exact Finset.sum_nonneg (fun i _ => (weight_posD269 x i).le)
  have hm1 : (1 : ℚ) ≤ (m : ℚ) := by
    exact_mod_cast (show 1 ≤ m by omega)
  have hd1 : (d : ℚ) ≤ (m : ℚ) := by exact_mod_cast hd
  have hs0 : 0 < slopeD269 x m := by linarith only [hs]
  have hsum := mul_le_mul_of_nonneg_right
    (show 2*(m : ℚ)+1 ≤ 3*(m : ℚ) by linarith only [hm1]) hM
  have ha := mul_lt_mul_of_pos_left (hsum.trans_lt hsmall) hs0
  have hb' := mul_le_mul_of_nonneg_left hb
    (show (0 : ℚ) ≤ 2*(m : ℚ)+1 by positivity)
  have ht : 2*(m : ℚ)*(slopeD269 x m-1) < 1 := by
    linarith only [ha,hb']
  have h0 : 0 ≤ slopeD269 x m-1 := by linarith only [hs]
  have hdm := mul_le_mul_of_nonneg_right hd1 h0
  have hd0 := mul_nonneg (show (0 : ℚ) ≤ d by positivity) h0
  have hm0 := mul_nonneg (show (0 : ℚ) ≤ m by positivity) h0
  have hq1 : ((step^[m]) (x+d) : ℚ) <
      ((step^[m]) x : ℚ)+(d : ℚ)+1 := by
    linarith only [hl,huy,hdm,ht]
  have hq2 : ((step^[m]) x : ℚ)+(d : ℚ) <
      ((step^[m]) (x+d) : ℚ)+1 := by
    linarith only [hu,hly,hd0,hm0,ht]
  have h1 : (step^[m]) (x+d) < (step^[m]) x+d+1 := by exact_mod_cast hq1
  have h2 : (step^[m]) x+d < (step^[m]) (x+d)+1 := by exact_mod_cast hq2
  omega

theorem dyadic_offsetD269 {x d t : ℕ} {D : ℚ}
    (hx : 1 < x) (hd : d ≤ 2^t)
    (hperm : (labelsD269 (x+d) (2^t)).Perm (labelsD269 x (2^t)))
    (hsep : spacedD269 x (2^t) D)
    (hcap : ∀ i : ℕ, i < 2^t →
      D ≤ (2 : ℚ)^t*(peakD269 ((step^[i]) x) : ℚ))
    (hlarge : 3*(2 : ℚ)^t*((2 : ℚ)^t+(t : ℚ)*2^t) < D) :
    (step^[2^t]) (x+d) = (step^[2^t]) x+d := by
  have hb := dyadic_massD269 hsep hcap
  have hD : 0 < D :=
    (show (0 : ℚ) < 3*(2 : ℚ)^t*((2 : ℚ)^t+(t : ℚ)*2^t) by positivity).trans hlarge
  have hm : 0 < (2 : ℕ)^t := pow_pos (by decide) _
  apply offsetD269 hx hm hd (perm_slopeD269 hperm)
  push_cast
  by_contra! h
  have h1 := mul_le_mul_of_nonneg_left h hD.le
  have h2 := mul_le_mul_of_nonneg_left hb
    (show (0 : ℚ) ≤ 3*(2 : ℚ)^t by positivity)
  linarith only [h1,h2,hlarge]

end OMA.S_oeis_a269304
