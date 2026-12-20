-- A269304 | Partial results only. The coalescence conjecture remains open.
-- Standalone snapshot. Check separately with the OMA statement module built.
-- AI-assisted Lean 4.33.1 proof, @6711335312. Apache-2.0.
import OMAStatements.S_oeis_a269304
import Mathlib
open OMA.S_oeis_a269304

namespace OMA.S_oeis_a269304

def peakC269 (n : ℕ) : ℕ := max 1 (n.primeFactors.sup id)

def labelC269 (n : ℕ) : ℤ := (peakC269 n : ℤ)

def wordC269 (x : ℕ) : List ℤ :=
  [labelC269 x,labelC269 (step x),labelC269 (step (step x)),
    labelC269 (step (step (step x)))]

def blockC269 (x a b c p z : ℤ) : Prop :=
  ∃ u v w t : ℤ, x = a*u ∧ (a+1)*u+1 = b*v ∧
    (b+1)*v+1 = c*w ∧ (c+1)*w+1 = p*t ∧ (p+1)*t+1 = z

def tailC269 (a b c p : ℤ) : ℤ :=
  a*(3*b*c+2*b*p+c*p+2*b+c+p+1)

def riseC269 (a b c p : ℤ) : ℤ := (a+2*b+2)*(c+1)*(p+1)

def orderC269 (a b c p e f g h : ℤ) : Prop :=
  e = p ∧ ((f = b ∧ g = c ∧ h = a) ∨
    (f = c ∧ g = a ∧ h = b) ∨ (f = c ∧ g = b ∧ h = a)) ∧
    a*b*c = riseC269 a b c p + tailC269 p f g h

lemma factorC269 {n : ℕ} (hn : 1 < n) :
    (peakC269 n).Prime ∧ peakC269 n*(n/peakC269 n) = n := by
  obtain ⟨p,hp,he⟩ := Finset.exists_mem_eq_sup n.primeFactors
    (Nat.nonempty_primeFactors.mpr hn) id
  change n.primeFactors.sup id = p at he
  have h := Nat.prime_of_mem_primeFactors hp
  unfold peakC269
  rw [he,max_eq_right h.one_le]
  exact ⟨h,Nat.mul_div_cancel' (Nat.dvd_of_mem_primeFactors hp)⟩

lemma nextC269 (n : ℕ) : n < step n := by
  exact Nat.lt_succ_of_le (Nat.le_add_right n (n / peakC269 n))

lemma label_posC269 (n : ℕ) : 0 < labelC269 n := by
  have hp : 0 < peakC269 n := lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
  unfold labelC269
  exact_mod_cast hp

lemma carryC269 {n : ℕ} (hn : 1 < n) :
    ∃ u : ℤ, (n : ℤ) = labelC269 n*u ∧
      (labelC269 n+1)*u+1 = (step n : ℤ) := by
  have hf := (factorC269 hn).2
  have he : (peakC269 n+1)*(n/peakC269 n)+1 = step n := by
    rw [add_mul,one_mul,hf]
    rfl
  refine ⟨((n/peakC269 n : ℕ) : ℤ),?_,?_⟩
  · unfold labelC269
    exact_mod_cast hf.symm
  · unfold labelC269
    exact_mod_cast he

lemma actual_blockC269 {x : ℕ} (hx : 1 < x) :
    blockC269 (x : ℤ) (labelC269 x) (labelC269 (step x))
      (labelC269 (step (step x))) (labelC269 (step (step (step x))))
      (((step^[4]) x : ℕ) : ℤ) := by
  have h1 := hx.trans (nextC269 x)
  have h2 := h1.trans (nextC269 (step x))
  have h3 := h2.trans (nextC269 (step (step x)))
  obtain ⟨u,hu,eu⟩ := carryC269 hx
  obtain ⟨v,hv,ev⟩ := carryC269 h1
  obtain ⟨w,hw,ew⟩ := carryC269 h2
  obtain ⟨t,ht,et⟩ := carryC269 h3
  exact ⟨u,v,w,t,hu,eu.trans hv,ev.trans hw,ew.trans ht,et⟩

lemma affine_fourC269 {x a b c p z : ℤ} (h : blockC269 x a b c p z) :
    a*b*c*p*z = (a+1)*(b+1)*(c+1)*(p+1)*x +
      4*(a*b*c*p) + tailC269 a b c p := by
  obtain ⟨u,v,w,t,h0,h1,h2,h3,h4⟩ := h
  unfold tailC269
  linear_combination -(a+1)*(b+1)*(c+1)*(p+1)*h0 -
    a*(b+1)*(c+1)*(p+1)*h1 - a*b*(c+1)*(p+1)*h2 -
    a*b*c*(p+1)*h3 - a*b*c*p*h4

lemma matched_identityC269 {x a b c p e f g h z w : ℤ}
    (hx : blockC269 x a b c p z) (hy : blockC269 (x+2) e f g h w)
    (hd : a*b*c*p = e*f*g*h)
    (hs : (a+1)*(b+1)*(c+1)*(p+1) = (e+1)*(f+1)*(g+1)*(h+1)) :
    a*b*c*(1+p*(w-z-2)) = riseC269 a b c p + tailC269 e f g h := by
  have hu := affine_fourC269 hx
  have hv := affine_fourC269 hy
  rw [← hd,← hs] at hv
  unfold riseC269 tailC269
  unfold tailC269 at hu hv
  linear_combination hv - hu

lemma positive_small_factorC269 {a t L : ℤ} (ha : 0 < a)
    (hl : 0 < L) (he : a*t = L) : a ≤ L := by
  have ht : 0 < t := by
    by_contra! h
    have := mul_nonpos_of_nonneg_of_nonpos ha.le h
    omega
  have hm := mul_le_mul_of_nonneg_left (show 1 ≤ t by omega) ha.le
  rw [mul_one,he] at hm
  exact hm

lemma no_first_matchC269 {x a b c p g h z w : ℤ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hp : 0 < p)
    (hg : 0 < g) (hh : 0 < h)
    (hx : blockC269 x a b c p z) (hy : blockC269 (x+2) p a g h w)
    (hprod : a*b*c = a*g*h)
    (ht : a*b*c = riseC269 a b c p + tailC269 p a g h) : False := by
  have hbc : b*c = g*h := by
    apply mul_left_cancel₀ ha.ne'
    linear_combination hprod
  have hR : 2*(p+1)*b*c < riseC269 a b c p := by
    apply sub_pos.mp
    unfold riseC269
    ring_nf
    positivity
  have hT : p*(g*h) < tailC269 p a g h := by
    apply sub_pos.mp
    unfold tailC269
    ring_nf
    positivity
  rw [← hbc] at hT
  have hlarge : 3*p+2 < a := by
    by_contra! hle
    have hm := mul_le_mul_of_nonneg_right hle (show 0 ≤ b*c by positivity)
    rw [show a*(b*c) = a*b*c by ring,ht,
      show (3*p+2)*(b*c) = 2*(p+1)*b*c+p*(b*c) by ring] at hm
    omega
  obtain ⟨u,_,_,_,h0,_,_,_,_⟩ := hx
  obtain ⟨v,t,_,_,h1,h2,_,_,_⟩ := hy
  have he : a*(p*t-(p+1)*u) = 3*p+2 := by
    linear_combination (p+1)*h0 - (p+1)*h1 - p*h2
  exact hlarge.not_ge (positive_small_factorC269 ha (by omega) he)

lemma no_second_matchC269 {x a b c p z w : ℤ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hp : 0 < p)
    (hx : blockC269 x a b c p z) (hy : blockC269 (x+2) p b a c w)
    (ht : a*b*c = riseC269 a b c p + tailC269 p b a c) : False := by
  let L := (4*p+2)*b+(2*p+1)*a+3*p+2
  have hl : 0 < L := by unfold L; positivity
  have hlt : c*L < riseC269 a b c p + tailC269 p b a c := by
    apply sub_pos.mp
    unfold L riseC269 tailC269
    ring_nf
    positivity
  have hsmall : L < a*b := by
    by_contra! hle
    have hm := mul_le_mul_of_nonneg_left hle hc.le
    rw [show c*(a*b) = a*b*c by ring,ht] at hm
    exact hlt.not_ge hm
  obtain ⟨u,v,_,_,h0,h1,_,_,_⟩ := hx
  obtain ⟨s,t,r,_,g0,g1,g2,_,_⟩ := hy
  have hu : a*b*((b+1)*v+1) = (a+1)*(b+1)*x+a*(b+1)+a*b := by
    linear_combination -(a+1)*(b+1)*h0 - a*(b+1)*h1
  have hv : p*b*a*((a+1)*r+1) = (p+1)*(b+1)*(a+1)*(x+2)+
      p*(b+1)*(a+1)+p*b*(a+1)+p*b*a := by
    linear_combination -(p+1)*(b+1)*(a+1)*g0 - p*(b+1)*(a+1)*g1 -
      p*b*(a+1)*g2
  have he : a*b*(p*((a+1)*r+1)-(p+1)*((b+1)*v+1)-3*p) = L := by
    unfold L
    linear_combination hv - (p+1)*hu
  exact hsmall.not_ge (positive_small_factorC269 (by positivity) hl he)

lemma pair_optionsC269 {q u v g h : ℤ} (hq : 0 < q)
    (hd : q*(u*v) = q*(g*h))
    (hs : (q+1)*((u+1)*(v+1)) = (q+1)*((g+1)*(h+1))) :
    (g = u ∧ h = v) ∨ (g = v ∧ h = u) := by
  have he : u*v = g*h := mul_left_cancel₀ hq.ne' hd
  have hp : (u+1)*(v+1) = (g+1)*(h+1) :=
    mul_left_cancel₀ (show q+1 ≠ 0 by omega) hs
  have hadd : g+h = u+v := by linear_combination he - hp
  have hz : (g-u)*(g-v) = 0 := by linear_combination g*hadd + he
  rcases mul_eq_zero.mp hz with h0|h0
  · exact Or.inl ⟨by omega,by omega⟩
  · exact Or.inr ⟨by omega,by omega⟩

theorem classify_fourC269 {x a b c p e f g h z w : ℤ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hp : 0 < p)
    (he : 0 < e) (hf : 0 < f) (hg : 0 < g) (hh : 0 < h)
    (hx : blockC269 x a b c p z) (hy : blockC269 (x+2) e f g h w)
    (perm : [a,b,c,p].Perm [e,f,g,h]) (hend : w ≤ z+2) :
    w = z+2 ∧ orderC269 a b c p e f g h := by
  have hd : a*b*c*p = e*f*g*h := by
    simpa [mul_assoc] using perm.prod_eq
  have hs : (a+1)*(b+1)*(c+1)*(p+1) = (e+1)*(f+1)*(g+1)*(h+1) := by
    simpa [mul_assoc] using (perm.map (fun i : ℤ => i+1)).prod_eq
  have hid := matched_identityC269 hx hy hd hs
  have hR : 0 < riseC269 a b c p := by unfold riseC269; positivity
  have hV : 0 < tailC269 e f g h := by unfold tailC269; positivity
  have heq : w = z+2 := by
    by_contra hne
    have hneg := mul_le_mul_of_nonneg_left (show w-z-2 ≤ -1 by omega) hp.le
    rw [mul_neg_one] at hneg
    have hz0 := mul_nonpos_of_nonneg_of_nonpos
      (show 0 ≤ a*b*c by positivity) (show 1+p*(w-z-2) ≤ 0 by omega)
    rw [hid] at hz0
    omega
  have total : a*b*c = riseC269 a b c p + tailC269 e f g h := by
    rw [show w-z-2 = 0 by omega,mul_zero,add_zero,mul_one] at hid
    exact hid
  have hlate : ¬ (p = f ∨ p = g ∨ p = h) := by
    intro hp0
    have hlt : p*tailC269 e f g h < e*f*g*h := by
      rw [← hd,mul_comm p]
      exact mul_lt_mul_of_pos_right (by omega) hp
    have hle : 0 ≤ p*tailC269 e f g h-e*f*g*h := by
      unfold tailC269
      rcases hp0 with eq|eq|eq <;> rw [eq] <;> ring_nf <;> positivity
    omega
  have hpm : p = e ∨ p = f ∨ p = g ∨ p = h := by
    simpa using perm.mem_iff.mp (show p ∈ [a,b,c,p] by simp)
  have ep : p = e := hpm.resolve_right hlate
  subst e
  have hd3 : a*b*c = f*g*h := by
    apply mul_right_cancel₀ hp.ne'
    linear_combination hd
  have hs3 : (a+1)*(b+1)*(c+1) = (f+1)*(g+1)*(h+1) := by
    apply mul_right_cancel₀ (show p+1 ≠ 0 by omega)
    linear_combination hs
  refine ⟨heq,rfl,?_,total⟩
  have hfm : f = a ∨ f = b ∨ f = c ∨ f = p := by
    simpa using perm.mem_iff.mpr (show f ∈ [p,f,g,h] by simp)
  rcases hfm with eq|eq|eq|eq
  · subst f
    exact False.elim (no_first_matchC269 ha hb hc hp hg hh hx hy hd3 total)
  · subst f
    have alt := pair_optionsC269 (u := a) (v := c) (g := g) (h := h) hb
      (by linear_combination hd3) (by linear_combination hs3)
    rcases alt with ⟨hga,hhc⟩|⟨hgc,hha⟩
    · subst g
      subst h
      exact False.elim (no_second_matchC269 ha hb hc hp hx hy total)
    · exact Or.inl ⟨rfl,hgc,hha⟩
  · subst f
    have alt := pair_optionsC269 (u := a) (v := b) (g := g) (h := h) hc
      (by linear_combination hd3) (by linear_combination hs3)
    rcases alt with ⟨hga,hhb⟩|⟨hgb,hha⟩
    · exact Or.inr (Or.inl ⟨rfl,hga,hhb⟩)
    · exact Or.inr (Or.inr ⟨rfl,hgb,hha⟩)
  · exact False.elim (hlate (Or.inl eq.symm))

theorem actual_fourC269 {x : ℕ} (hx : 1 < x)
    (hperm : (wordC269 x).Perm (wordC269 (x+2)))
    (hend : (step^[4]) (x+2) ≤ (step^[4]) x+2) :
    (step^[4]) (x+2) = (step^[4]) x+2 ∧
    orderC269 (labelC269 x) (labelC269 (step x))
      (labelC269 (step (step x))) (labelC269 (step (step (step x))))
      (labelC269 (x+2)) (labelC269 (step (x+2)))
      (labelC269 (step (step (x+2)))) (labelC269 (step (step (step (x+2))))) := by
  have hy := actual_blockC269 (x := x+2) (by omega)
  rw [show ((x+2 : ℕ) : ℤ) = (x : ℤ)+2 by omega] at hy
  obtain ⟨he,ho⟩ := classify_fourC269
    (label_posC269 _) (label_posC269 _) (label_posC269 _) (label_posC269 _)
    (label_posC269 _) (label_posC269 _) (label_posC269 _) (label_posC269 _)
    (actual_blockC269 hx) hy hperm (by exact_mod_cast hend)
  exact ⟨by exact_mod_cast he,ho⟩

def cubicC269 (p a b c : ℤ) : Prop :=
  ∃ A B C D E F : ℤ, 0 < A ∧ 0 < B ∧ 0 < C ∧
    0 < D ∧ 0 < E ∧ 0 < F ∧ A+B+C = 9*p+3 ∧ D+E+F = 9*p+5 ∧
    a*b*c = A*b*c+B*a*c+C*a*b+D*c+E*b+F*a+(3*p+2)

lemma order_to_cubicC269 {a b c p e f g h : ℤ} (hp : 0 < p)
    (ho : orderC269 a b c p e f g h) : cubicC269 p a b c := by
  obtain ⟨_,hs,ht⟩ := ho
  unfold riseC269 tailC269 at ht
  rcases hs with ⟨hf,hg,hh⟩|⟨hf,hg,hh⟩|⟨hf,hg,hh⟩
  · rw [hf,hg,hh] at ht
    refine ⟨5*p+2,2*p+1,2*p,3*p+2,4*p+2,2*p+1,
      by omega,by omega,by omega,by omega,by omega,by omega,by ring,by ring,?_⟩
    linear_combination ht
  · rw [hf,hg,hh] at ht
    refine ⟨4*p+2,4*p+1,p,4*p+2,3*p+2,2*p+1,
      by omega,by omega,hp,by omega,by omega,by omega,by ring,by ring,?_⟩
    linear_combination ht
  · rw [hf,hg,hh] at ht
    refine ⟨5*p+2,3*p+1,p,4*p+2,3*p+2,2*p+1,
      by omega,by omega,hp,by omega,by omega,by omega,by ring,by ring,?_⟩
    linear_combination ht

lemma rotate_cubicC269 {p a b c : ℤ} (ho : cubicC269 p a b c) : cubicC269 p b c a := by
  obtain ⟨A,B,C,D,E,F,hA,hB,hC,hD,hE,hF,hs,ht,he⟩ := ho
  refine ⟨B,C,A,F,D,E,hB,hC,hA,hF,hD,hE,by omega,by omega,?_⟩
  linear_combination he

lemma minimum_cubicC269 {p t u v : ℤ} (_hp : 0 < p) (ht : 0 < t)
    (htu : t ≤ u) (htv : t ≤ v) (ho : cubicC269 p t u v) :
    t ≤ 9*p+4 := by
  obtain ⟨A,B,C,D,E,F,hA,hB,hC,hD,hE,hF,hs,hl,he⟩ := ho
  have hu : 0 < u := by omega
  have hv : 0 < v := by omega
  by_contra! hbig
  have hquad : A*u*v+B*t*v+C*t*u ≤ (9*p+3)*u*v := by
    calc
      _ ≤ A*u*v+B*u*v+C*v*u :=
        add_le_add (add_le_add le_rfl
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left htu hB.le) hv.le))
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left htv hC.le) hu.le)
      _ = _ := by rw [← hs]; ring
  have hlin : D*v+E*u+F*t ≤ u*v := by
    rcases le_total u v with huv|hvu
    · calc
        _ ≤ D*v+E*v+F*v := add_le_add
          (add_le_add le_rfl (mul_le_mul_of_nonneg_left huv hE.le))
          (mul_le_mul_of_nonneg_left htv hF.le)
        _ = (9*p+5)*v := by rw [← hl]; ring
        _ ≤ u*v := mul_le_mul_of_nonneg_right (by omega) hv.le
    · calc
        _ ≤ D*u+E*u+F*u := add_le_add
          (add_le_add (mul_le_mul_of_nonneg_left hvu hD.le) le_rfl)
          (mul_le_mul_of_nonneg_left htu hF.le)
        _ = (9*p+5)*u := by rw [← hl]; ring
        _ ≤ v*u := mul_le_mul_of_nonneg_right (by omega) hu.le
        _ = u*v := mul_comm _ _
  have hu0 : u ≤ u*v := by
    have hm := mul_le_mul_of_nonneg_left (show (1 : ℤ) ≤ v by omega) hu.le
    rw [mul_one] at hm
    exact hm
  have hlow := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (show 9*p+5 ≤ t by omega) hu.le) hv.le
  rw [show (9*p+5)*u*v = (9*p+3)*u*v+u*v+u*v by ring] at hlow
  omega

theorem cubic_boundC269 {p a b c : ℤ} (hp : 0 < p) (ha : 0 < a)
    (hb : 0 < b) (hc : 0 < c) (ho : cubicC269 p a b c) :
    a ≤ 9*p+4 ∨ b ≤ 9*p+4 ∨ c ≤ 9*p+4 := by
  have h1 := rotate_cubicC269 ho
  have h2 := rotate_cubicC269 h1
  by_cases h : a ≤ b ∧ a ≤ c
  · exact Or.inl (minimum_cubicC269 hp ha h.1 h.2 ho)
  by_cases h' : b ≤ c ∧ b ≤ a
  · exact Or.inr (Or.inl (minimum_cubicC269 hp hb h'.1 h'.2 h1))
  exact Or.inr (Or.inr (minimum_cubicC269 hp hc (by omega) (by omega) h2))

theorem divisor_pairC269 {p t u v A B C D E F : ℤ}
    (hp : 0 < p) (ht : 0 < t) (hu : 0 < u) (hv : 0 < v)
    (hB : 0 < B) (hC : 0 < C) (hD : 0 < D) (hE : 0 < E) (hF : 0 < F)
    (he : t*u*v = A*u*v+B*t*v+C*t*u+D*v+E*u+F*t+(3*p+2)) :
    A < t ∧ 0 < (t-A)*u-(B*t+D) ∧ 0 < (t-A)*v-(C*t+E) ∧
    ((t-A)*u-(B*t+D))*((t-A)*v-(C*t+E)) =
      (B*t+D)*(C*t+E)+(t-A)*(F*t+(3*p+2)) := by
  have hq : (t-A)*u*v = (B*t+D)*v+(C*t+E)*u+(F*t+(3*p+2)) := by
    linear_combination he
  have hta : A < t := by
    by_contra! hbad
    have hn := mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (show t-A ≤ 0 by omega) hu.le) hv.le
    have hpos : 0 < (t-A)*u*v := by rw [hq]; positivity
    exact hpos.not_ge hn
  have h1 : 0 < (t-A)*u-(B*t+D) := by
    have eq : ((t-A)*u-(B*t+D))*v = (C*t+E)*u+(F*t+(3*p+2)) := by
      linear_combination hq
    by_contra! hbad
    have hn := mul_nonpos_of_nonpos_of_nonneg hbad hv.le
    rw [eq] at hn
    have hp0 : 0 < (C*t+E)*u+(F*t+(3*p+2)) := by positivity
    exact hp0.not_ge hn
  have h2 : 0 < (t-A)*v-(C*t+E) := by
    have eq : ((t-A)*v-(C*t+E))*u = (B*t+D)*v+(F*t+(3*p+2)) := by
      linear_combination hq
    by_contra! hbad
    have hn := mul_nonpos_of_nonpos_of_nonneg hbad hu.le
    rw [eq] at hn
    have hp0 : 0 < (B*t+D)*v+(F*t+(3*p+2)) := by positivity
    exact hp0.not_ge hn
  refine ⟨hta,h1,h2,?_⟩
  linear_combination (t-A)*hq

lemma lift_blockC269 {x a b c p z : ℤ} (hb : blockC269 x a b c p z) (s : ℤ) :
    blockC269 (x+a*b*c*p*s) a b c p (z+(a+1)*(b+1)*(c+1)*(p+1)*s) := by
  obtain ⟨u,v,w,t,h0,h1,h2,h3,h4⟩ := hb
  refine ⟨u+b*c*p*s,v+(a+1)*c*p*s,w+(a+1)*(b+1)*p*s,
    t+(a+1)*(b+1)*(c+1)*s,?_,?_,?_,?_,?_⟩
  · linear_combination h0
  · linear_combination h1
  · linear_combination h2
  · linear_combination h3
  · linear_combination h4

lemma example_primesC269 :
    Nat.Prime 3 ∧ Nat.Prime 5 ∧ Nat.Prime 17 ∧ Nat.Prime 19 ∧
    Nat.Prime 29 ∧ Nat.Prime 59 ∧ Nat.Prime 67 ∧ Nat.Prime 107 ∧ Nat.Prime 277 := by
  norm_num

lemma integral_example_oneC269 :
    blockC269 204073 29 107 19 3 299069 ∧
    blockC269 204075 3 107 19 29 299071 := by
  constructor
  · refine ⟨7037,1973,11215,74767,?_,?_,?_,?_,?_⟩ <;> norm_num
  · refine ⟨68025,2543,14455,9969,?_,?_,?_,?_,?_⟩ <;> norm_num

lemma integral_example_twoC269 :
    blockC269 93349 277 17 19 3 139229 ∧
    blockC269 93351 3 19 277 17 139231 := by
  constructor
  · refine ⟨337,5511,5221,34807,?_,?_,?_,?_,?_⟩ <;> norm_num
  · refine ⟨31117,6551,473,7735,?_,?_,?_,?_,?_⟩ <;> norm_num

lemma integral_example_threeC269 :
    blockC269 372453 67 59 17 5 488443 ∧
    blockC269 372455 5 17 59 67 488445 := by
  constructor
  · refine ⟨5559,6407,22613,81407,?_,?_,?_,?_,?_⟩ <;> norm_num
  · refine ⟨74491,26291,8021,7183,?_,?_,?_,?_,?_⟩ <;> norm_num

lemma pure_powerC269 {n : ℕ} (hn : 1 < n)
    (hs : ∀ q : ℕ, q.Prime → q < peakC269 n → q ∣ n → False) :
    ∃ j : ℕ, n = (peakC269 n)^j := by
  obtain ⟨hp,hf⟩ := factorC269 hn
  have hset : n.primeFactors = {peakC269 n} := by
    ext q
    rw [Finset.mem_singleton]
    constructor
    · intro hq
      have hle : q ≤ n.primeFactors.sup id := Finset.le_sup (f := id) hq
      have ht : q ≤ peakC269 n := hle.trans (le_max_right _ _)
      exact le_antisymm ht (le_of_not_gt (fun h => hs q
        (Nat.prime_of_mem_primeFactors hq) h (Nat.dvd_of_mem_primeFactors hq)))
    · intro hq
      subst q
      exact Nat.mem_primeFactors.mpr ⟨hp,⟨_,hf.symm⟩,by omega⟩
  have hprod : (∏ q ∈ n.primeFactors, q^n.factorization q) = n :=
    Nat.prod_factorization_pow_eq_self (by omega)
  rw [hset,Finset.prod_singleton] at hprod
  exact ⟨n.factorization (peakC269 n),hprod.symm⟩

lemma odd_boundsC269 {n : ℕ} (hn : 1 < n) (ho : n % 2 = 1) :
    step n % 2 = 1 ∧ 3*step n ≤ 4*n+3 := by
  obtain ⟨hp,hf⟩ := factorC269 hn
  have htwo := hp.two_le
  have hthree : 3 ≤ peakC269 n := by
    by_contra! hbad
    rw [show peakC269 n = 2 by omega] at hf
    omega
  have hco : n/peakC269 n % 2 = 1 := by
    by_contra! hbad
    have hd : 2 ∣ n/peakC269 n := by omega
    have hm := dvd_mul_of_dvd_right hd (peakC269 n)
    rw [hf] at hm
    omega
  have hm := Nat.mul_le_mul_right (n/peakC269 n) hthree
  rw [hf] at hm
  change (n+n/peakC269 n+1) % 2 = 1 ∧ 3*(n+n/peakC269 n+1) ≤ 4*n+3
  omega

lemma odd_three_powerC269 {n : ℕ} (hn : 1 < n) (ho : n % 2 = 1)
    (ht : peakC269 n = 3) : ∃ j : ℕ, n = 3^j := by
  have hs (q : ℕ) (hq : q.Prime) (hl : q < peakC269 n) (hd : q ∣ n) : False := by
    have := hq.two_le
    rw [show q = 2 by omega] at hd
    omega
  obtain ⟨j,hj⟩ := pure_powerC269 hn hs
  rw [ht] at hj
  exact ⟨j,hj⟩

theorem no_three_extremalC269 {x : ℕ} (hx : 1 < x) (ho : x % 2 = 1)
    (hy : peakC269 (x+2) = 3) :
    peakC269 (step (step (step x))) ≠ 3 := by
  intro hbad
  have g0 := nextC269 x
  have g1 := nextC269 (step x)
  have g2 := nextC269 (step (step x))
  obtain ⟨ho1,hb1⟩ := odd_boundsC269 hx ho
  obtain ⟨ho2,hb2⟩ := odd_boundsC269 (n := step x) (by omega) ho1
  obtain ⟨ho3,hb3⟩ := odd_boundsC269 (n := step (step x)) (by omega) ho2
  have hlo : x+2 < step (step (step x)) := by omega
  have hup : step (step (step x)) < 3*(x+2) := by omega
  obtain ⟨i,hi⟩ := odd_three_powerC269 (n := x+2) (by omega) (by omega) hy
  obtain ⟨j,hj⟩ := odd_three_powerC269 (by omega) ho3 hbad
  by_cases h : i < j
  · have hp := Nat.pow_le_pow_right (by decide : 0 < (3 : ℕ))
      (show i+1 ≤ j by omega)
    rw [pow_succ] at hp
    omega
  · have hp := Nat.pow_le_pow_right (by decide : 0 < (3 : ℕ))
      (show j ≤ i by omega)
    omega

theorem no_seventeen_fiveC269 {x : ℕ} (hx : 1 < x) (ho : x % 2 = 1)
    (ht : peakC269 x = 17) : peakC269 (step x) ≠ 5 := by
  intro hbad
  have hf := (factorC269 hx).2
  rw [ht] at hf
  have he : step x = x+x/17+1 := by
    change x+x/peakC269 x+1 = _
    rw [ht]
  have h3 : step x % 3 = 1 := by omega
  have h4 : step x % 4 = 3 := by omega
  have hn := hx.trans (nextC269 x)
  have hs (q : ℕ) (hq : q.Prime) (hl : q < peakC269 (step x))
      (hd : q ∣ step x) : False := by
    have ht2 := hq.two_le
    have hn4 : q ≠ 4 := by
      intro eq
      subst q
      exact (by decide : ¬ Nat.Prime 4) hq
    rcases show q = 2 ∨ q = 3 by omega with eq|eq
    · rw [eq] at hd
      omega
    · rw [eq] at hd
      omega
  obtain ⟨j,hj⟩ := pure_powerC269 hn hs
  rw [hbad] at hj
  have hpow (i : ℕ) : (5 : ℕ)^i % 4 = 1 := by
    induction i with
    | zero => decide
    | succ i ih => rw [pow_succ,Nat.mul_mod,ih]
  rw [hj,hpow] at h4
  omega

def fiveResiduesC269 (n : ℕ) : Prop :=
  n^29 % 59 = 1 ∧
  ((n^15 % 31 = 1 ∧ n^39 % 79 = 1) ∨
    (n^15 % 31 = 30 ∧ n^39 % 79 = 78)) ∧
  ((n^18 % 37 = 1 ∧ (n%8 = 1 ∨ n%8 = 3)) ∨
    (n^18 % 37 = 36 ∧ (n%8 = 5 ∨ n%8 = 7))) ∧
  (n%3 = 0 ∨ n%504 = 1 ∨ n%504 = 5 ∨ n%504 = 25 ∨
    n%504 = 125 ∨ n%504 = 121 ∨ n%504 = 101)

lemma five_mulC269 {p n : ℕ} (h : p = 3 ∨ p = 5)
    (hn : fiveResiduesC269 n) : fiveResiduesC269 (p*n) := by
  obtain ⟨hu,hv,hw,ht⟩ := hn
  refine ⟨?_,?_,?_,?_⟩
  · rw [mul_pow,Nat.mul_mod,hu]
    rcases h with e|e <;> rw [e] <;> norm_num
  · simp only [mul_pow]
    rw [Nat.mul_mod (p^15) (n^15) 31,Nat.mul_mod (p^39) (n^39) 79]
    rcases hv with ⟨a,b⟩|⟨a,b⟩ <;> rw [a,b] <;>
      rcases h with e|e <;> rw [e] <;> norm_num
  · rw [mul_pow,Nat.mul_mod (p^18) (n^18) 37,Nat.mul_mod p n 8]
    rcases hw with ⟨a,b⟩|⟨a,b⟩ <;> rcases b with b|b <;>
      rw [a,b] <;> rcases h with e|e <;> rw [e] <;> norm_num
  · rcases h with e|e
    · left
      rw [e,Nat.mul_mod]
      simp
    · rw [e]
      rcases ht with h3|ht
      · left
        rw [Nat.mul_mod,h3]
      · right
        rw [Nat.mul_mod 5 n 504]
        rcases ht with a|a|a|a|a|a <;> rw [a] <;> norm_num

theorem five_profileC269 {n : ℕ} (ho : n%2 = 1) (hs : peakC269 n ≤ 5) :
    fiveResiduesC269 n := by
  suffices aux : ∀ k u : ℕ, u ≤ k → u%2 = 1 → peakC269 u ≤ 5 →
      fiveResiduesC269 u from aux n n le_rfl ho hs
  intro k
  induction k with
  | zero =>
    intro u hu hu' _
    omega
  | succ k ih =>
    intro u hu hu' hb
    by_cases hu1 : u = 1
    · rw [hu1]
      unfold fiveResiduesC269
      norm_num
    obtain ⟨hp,hf⟩ := factorC269 (n := u) (by omega)
    obtain ⟨d,hd⟩ : ∃ d : ℕ, u = peakC269 u*d := ⟨_,hf.symm⟩
    have ht := hp.two_le
    have hoddp : ¬ 2 ∣ peakC269 u := by
      intro he
      have hm := dvd_mul_of_dvd_left he d
      rw [← hd] at hm
      omega
    have hq : peakC269 u = 3 ∨ peakC269 u = 5 := by omega
    have hdo : d%2 = 1 := by
      by_contra! he
      have hm := dvd_mul_of_dvd_right (show 2 ∣ d by omega) (peakC269 u)
      rw [← hd] at hm
      omega
    have hdk : d ≤ k := by
      have hm := Nat.mul_le_mul_right d ht
      rw [← hd] at hm
      omega
    have hdsmall : peakC269 d ≤ 5 := by
      by_cases hd1 : d = 1
      · rw [hd1]
        simp [peakC269]
      obtain ⟨hp',hf'⟩ := factorC269 (n := d) (by omega)
      have hdiv : peakC269 d ∣ d := ⟨_,hf'.symm⟩
      have hdu : d ∣ u := ⟨_,hd.trans (Nat.mul_comm _ _)⟩
      have hmem := Nat.mem_primeFactors.mpr ⟨hp',dvd_trans hdiv hdu,by omega⟩
      have hle : peakC269 d ≤ u.primeFactors.sup id := Finset.le_sup (f := id) hmem
      exact (hle.trans (le_max_right 1 _)).trans hb
    rw [hd]
    exact five_mulC269 hq (ih d hdk hdo hdsmall)

theorem affine_determinantC269 {A B C u v s w g h : ℤ}
    (ha : 0 < A) (hc : C ≠ 0) (hus : u < s)
    (hv : A*v = B*u+C) (hw : A*w = B*s+C)
    (hg : 0 < g) (hh : 0 < h)
    (hgu : g ∣ u) (hgs : g ∣ s) (hhv : h ∣ v) (hhw : h ∣ w) :
    A*(g*h) ≤ |C| * (s-u) := by
  have he : A*(s*v-u*w) = C*(s-u) := by
    linear_combination s*hv - u*hw
  have hne : s*v-u*w ≠ 0 := by
    intro hz
    rw [hz,mul_zero] at he
    exact (mul_ne_zero hc (sub_pos.mpr hus).ne') he.symm
  have hd : g*h ∣ s*v-u*w := by
    obtain ⟨a,ea⟩ := hgu
    obtain ⟨b,eb⟩ := hgs
    obtain ⟨c,ec⟩ := hhv
    obtain ⟨d,ed⟩ := hhw
    exact ⟨b*c-a*d,by rw [ea,eb,ec,ed]; ring⟩
  have hlow : g*h ≤ |s*v-u*w| := by
    obtain ⟨j,hj⟩ := hd
    apply positive_small_factorC269 (t := |j|) (mul_pos hg hh) (abs_pos.mpr hne)
    rw [hj,abs_mul,abs_of_pos (mul_pos hg hh)]
  calc
    A*(g*h) ≤ A * |s*v-u*w| := mul_le_mul_of_nonneg_left hlow ha.le
    _ = |A*(s*v-u*w)| := by rw [abs_mul,abs_of_pos ha]
    _ = |C| * (s-u) := by rw [he,abs_mul,abs_of_pos (sub_pos.mpr hus)]

lemma index_splitC269 {s : Finset ℕ} {i : ℕ} (hi : i ∈ s) (f : ℕ → ℕ) :
    (∏ j ∈ s, f j) = f i * (∏ j ∈ s.erase i, f j) := by
  have hn : i ∉ s.erase i := by simp
  rw [← Finset.prod_insert hn,Finset.insert_erase hi]

lemma index_primeC269 {p : ℕ} (hp : p.Prime) (s : Finset ℕ) (f : ℕ → ℕ)
    (hd : p ∣ ∏ j ∈ s, f j) : ∃ i ∈ s, p ∣ f i := by
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty] at hd
    have he := Nat.eq_one_of_dvd_one hd
    have ht := hp.two_le
    exact False.elim (by omega)
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi] at hd
    rcases hp.dvd_mul.mp hd with h|h
    · exact ⟨i,Finset.mem_insert.mpr (Or.inl rfl),h⟩
    · obtain ⟨j,hj,hj'⟩ := ih h
      exact ⟨j,Finset.mem_insert.mpr (Or.inr hj),hj'⟩

lemma high_pairC269 {K u v : ℕ} {s t : Finset ℕ} {f g : ℕ → ℕ}
    (hK : 2 ≤ K) (hv : 1 < v) (hvs : peakC269 v ≤ K)
    (hs : ∀ i ∈ s, (f i).Prime ∧ K < f i)
    (ht : ∀ j ∈ t, (g j).Prime ∧ K < g j)
    (hne : s.Nonempty)
    (he : u*(∏ i ∈ s, f i)*(∏ j ∈ t, (g j+1)) =
      v*(∏ j ∈ t, g j)*(∏ i ∈ s, (f i+1))) :
    ∃ i ∈ s, ∃ j ∈ t, f i = g j := by
  obtain ⟨i,hi,hmax⟩ := Finset.exists_mem_eq_sup s hne f
  obtain ⟨hp,hgt⟩ := hs i hi
  have hd : f i ∣ ∏ a ∈ s, f a := by
    rw [index_splitC269 hi f]
    exact ⟨_,rfl⟩
  have hm : f i ∣ u*(∏ a ∈ s, f a)*(∏ j ∈ t, (g j+1)) :=
    dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hd u) _
  rw [he] at hm
  rcases hp.dvd_mul.mp hm with h|h
  · rcases hp.dvd_mul.mp h with h|h
    · have hmem := Nat.mem_primeFactors.mpr ⟨hp,h,by omega⟩
      have hle : f i ≤ v.primeFactors.sup id := Finset.le_sup (f := id) hmem
      exact False.elim (hgt.not_ge ((hle.trans (le_max_right 1 _)).trans hvs))
    · obtain ⟨j,hj,hdiv⟩ := index_primeC269 hp t g h
      have hself := (ht j hj).1.eq_one_or_self_of_dvd (f i) hdiv
      exact ⟨i,hi,j,hj,by omega⟩
  · obtain ⟨j,hj,hdiv⟩ := index_primeC269 hp s (fun a => f a+1) h
    change f i ∣ f j+1 at hdiv
    have hle : f j ≤ f i := (Finset.le_sup (f := f) hj).trans hmax.le
    have ho (l : ℕ) (hl : l ∈ s) : ¬ 2 ∣ f l := by
      intro heven
      obtain ⟨hp',hgt'⟩ := hs l hl
      have := hp'.eq_one_or_self_of_dvd 2 heven
      omega
    have hi2 := ho i hi
    have hj2 := ho j hj
    have hlo := Nat.le_of_dvd (Nat.succ_pos (f j)) hdiv
    have eq : f j = f i := by omega
    rw [eq] at hdiv
    have hone : f i ∣ 1 := (Nat.dvd_add_iff_right (dvd_refl (f i))).mpr hdiv
    have := Nat.eq_one_of_dvd_one hone
    exact False.elim (by omega)

theorem smooth_cancelC269 {K u v : ℕ} (hK : 2 ≤ K)
    (hu : 1 < u) (hv : 1 < v) (hus : peakC269 u ≤ K) (hvs : peakC269 v ≤ K)
    (s t : Finset ℕ) (f g : ℕ → ℕ)
    (hs : ∀ i ∈ s, (f i).Prime ∧ K < f i)
    (ht : ∀ j ∈ t, (g j).Prime ∧ K < g j)
    (he : u*(∏ i ∈ s, f i)*(∏ j ∈ t, (g j+1)) =
      v*(∏ j ∈ t, g j)*(∏ i ∈ s, (f i+1))) : u = v := by
  suffices aux : ∀ n : ℕ, ∀ S T : Finset ℕ, S.card = n →
      (∀ i ∈ S, (f i).Prime ∧ K < f i) →
      (∀ j ∈ T, (g j).Prime ∧ K < g j) →
      u*(∏ i ∈ S, f i)*(∏ j ∈ T, (g j+1)) =
        v*(∏ j ∈ T, g j)*(∏ i ∈ S, (f i+1)) → u = v from
    aux s.card s t rfl hs ht he
  intro n
  induction n with
  | zero =>
    intro S T hS hF hG hEq
    have hs0 := Finset.card_eq_zero.mp hS
    have hT : T.card = 0 := by
      by_contra hne
      have hn : T.Nonempty := Finset.card_pos.mp (Nat.pos_of_ne_zero hne)
      obtain ⟨j,_,i,hi,_⟩ := high_pairC269 hK hu hus hG hF hn hEq.symm
      simp [hs0] at hi
    have ht0 := Finset.card_eq_zero.mp hT
    simpa [hs0,ht0] using hEq
  | succ n ih =>
    intro S T hS hF hG hEq
    have hn : S.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨i,hi,j,hj,hij⟩ := high_pairC269 hK hv hvs hF hG hn hEq
    refine ih (S.erase i) (T.erase j) ?_
      (fun l hl => hF l (Finset.mem_erase.mp hl).2)
      (fun l hl => hG l (Finset.mem_erase.mp hl).2) ?_
    · have hc := Finset.card_insert_of_notMem (show i ∉ S.erase i by simp)
      rw [Finset.insert_erase hi] at hc
      omega
    · rw [index_splitC269 hi f,index_splitC269 hj (fun l => g l+1),
        index_splitC269 hj g,index_splitC269 hi (fun l => f l+1)] at hEq
      have hpos := (hF i hi).1.pos
      apply mul_left_cancel₀ (show f i*(f i+1) ≠ 0 by positivity)
      simpa only [← hij,mul_assoc,mul_comm,mul_left_comm] using hEq

end OMA.S_oeis_a269304
