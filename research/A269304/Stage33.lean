-- A269304 | Partial results only. The coalescence conjecture remains open.
-- Standalone snapshot. Check separately with the OMA statement module built.
-- AI-assisted Lean 4.33.1 proof, @6711335312. Apache-2.0.
import OMAStatements.S_oeis_a269304
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Ring
open OMA.S_oeis_a269304

namespace OMA.S_oeis_a269304

def labelF269 (x i : ℕ) : ℕ :=
  max 1 (((step^[i]) x).primeFactors.sup id)

def smoothF269 (n K : ℕ) : Prop :=
  ∀ l : ℕ, l.Prime → l ∣ n → l ≤ K

def wordF269 (x a b c d e : ℕ) : Prop :=
  labelF269 x 0 = a ∧ labelF269 x 1 = b ∧ labelF269 x 2 = c ∧
  labelF269 x 3 = d ∧ labelF269 x 4 = e

lemma lowerF269 (x i : ℕ) : x ≤ (step^[i]) x := by
  induction i with
  | zero => exact le_rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    have h (n : ℕ) : n < step n :=
      Nat.lt_succ_of_le (Nat.le_add_right n _)
    exact ih.trans (h _).le

lemma dataF269 {x i p : ℕ} (hx : 1 < x) (ht : labelF269 x i = p) :
    p.Prime ∧ smoothF269 ((step^[i]) x) p ∧
    ∃ k : ℕ, (step^[i]) x = p*k ∧ (step^[i+1]) x = (p+1)*k+1 := by
  let n := (step^[i]) x
  have hn : 1 < n := hx.trans_le (lowerF269 x i)
  have ht' : max 1 (n.primeFactors.sup id) = p := ht
  obtain ⟨q,hq,he⟩ := Finset.exists_mem_eq_sup n.primeFactors
    (Nat.nonempty_primeFactors.mpr hn) id
  change n.primeFactors.sup id = q at he
  have hp := Nat.prime_of_mem_primeFactors hq
  have eq : q = p := by
    rw [he,max_eq_right hp.one_le] at ht'
    exact ht'
  have hf : p*(n/p) = n := by
    rw [← eq]
    exact Nat.mul_div_cancel' (Nat.dvd_of_mem_primeFactors hq)
  refine ⟨by rw [← eq]; exact hp,?_,n/p,hf.symm,?_⟩
  · intro l hl hd
    have hm : l ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hl,hd,by omega⟩
    have hle : l ≤ n.primeFactors.sup id := Finset.le_sup (f := id) hm
    exact hle.trans ((le_max_right _ _).trans ht'.le)
  · rw [Function.iterate_succ_apply']
    change n + n / max 1 (n.primeFactors.sup id) + 1 = (p+1)*(n/p)+1
    rw [ht',add_mul,hf,one_mul]

lemma odd_divisorF269 {n l : ℕ} (ho : n%2 = 1) (hd : l ∣ n) : l%2 = 1 := by
  by_contra! h
  have h2 : 2 ∣ l := by omega
  have := h2.trans hd
  omega

lemma odd_pathF269 {x : ℕ} (hx : 1 < x) (ho : x%2 = 1) (i : ℕ) :
    ((step^[i]) x)%2 = 1 := by
  induction i with
  | zero => exact ho
  | succ i ih =>
    obtain ⟨_,_,k,hk,he⟩ := dataF269 (i := i) hx rfl
    have hd : k ∣ (step^[i]) x := ⟨_,hk.trans (mul_comm _ _)⟩
    have hko := odd_divisorF269 ih hd
    have hstep : (step^[i+1]) x = (step^[i]) x+k+1 := by
      rw [he,hk,add_mul,one_mul]
    omega

lemma smooth_inductionF269 {n K : ℕ} (hn : 0 < n) (hs : smoothF269 n K)
    (C : ℕ → Prop) (h1 : C 1)
    (hm : ∀ l : ℕ, l.Prime → l ≤ K → l ∣ n → ∀ k, C k → C (l*k)) : C n := by
  have all (b : ℕ) (hb : b ∣ n) : C b := by
    induction b using Nat.strong_induction_on with
    | h b ih =>
      by_cases e : b = 1
      · rw [e]
        exact h1
      have hb0 : 0 < b := by
        by_contra! h
        obtain ⟨v,hv⟩ := hb
        rw [show b = 0 by omega,zero_mul] at hv
        omega
      obtain ⟨l,hl,hd⟩ := Nat.exists_prime_and_dvd (n := b) (by omega)
      have hln := hd.trans hb
      obtain ⟨k,hk⟩ := hd
      have hk0 : 0 < k := by
        by_contra! h
        rw [show k = 0 by omega,mul_zero] at hk
        omega
      have hlt : k < b := by nlinarith [hl.two_le]
      have hkb : k ∣ b := ⟨l,hk.trans (mul_comm _ _)⟩
      rw [hk]
      exact hm l hl (hs l hl hln) hln k (ih k hlt (hkb.trans hb))
  exact all n (dvd_refl n)

lemma character_fiveF269 {n : ℕ} (ho : n%2 = 1) (hs : smoothF269 n 5) :
    (n : ZMod 29)^14 = if n%4 = 1 then 1 else -1 := by
  have h : n%2 = 1 ∧
      (n : ZMod 29)^14 = (if n%4 = 1 then 1 else -1) := by
    refine smooth_inductionF269 (show 0 < n by omega) hs
      (fun k => k%2 = 1 ∧ (k : ZMod 29)^14 = (if k%4 = 1 then 1 else -1))
      (by decide) ?_
    intro l hl hle hd k hk
    obtain ⟨hko,he⟩ := hk
    have hlo := odd_divisorF269 ho hd
    have hl2 := hl.two_le
    have opt : l = 3 ∨ l = 5 := by omega
    constructor
    · rw [Nat.mul_mod,hlo,hko]
    · rw [Nat.cast_mul,mul_pow,he]
      rcases opt with e|e <;> subst l <;> split_ifs <;> first | decide | omega
  exact h.2

lemma character_elevenF269 {n : ℕ} (ho : n%2 = 1) (h3 : n%3 ≠ 0)
    (hs : smoothF269 n 11) :
    n%24 = 1 ∨ n%24 = 5 ∨ n%24 = 7 ∨ n%24 = 11 := by
  refine smooth_inductionF269 (show 0 < n by omega) hs
    (fun k => k%24 = 1 ∨ k%24 = 5 ∨ k%24 = 7 ∨ k%24 = 11)
    (by decide) ?_
  intro l hl hle hd k hk
  have hlo := odd_divisorF269 ho hd
  have hl3 : l%3 ≠ 0 := by
    intro h
    have hdn := (Nat.dvd_of_mod_eq_zero h).trans hd
    omega
  have hl2 := hl.two_le
  have opt : l = 5 ∨ l = 7 ∨ l = 11 := by omega
  rcases opt with e|e|e <;> subst l <;> omega

lemma common_residueF269 {R : Type*} [CommRing R] {p t z a b c e g : R}
    (h1 : t*a = 1) (h2 : z*b = 2) (h3 : z*c = 2+a)
    (h4 : p*e = 3+a+c) (h5 : p*g = 3+b)
    (h6 : (p+1)*e = -2) (h7 : (t+1)*((p+1)*g+1)+t = 0) :
    p*e = p*g+1 ∧ z*t = z+1 ∧ p*e = 2*(t+1) := by
  have hE : (2*t+1)*(p*e) = 2*(t+1)*(p*g) := by
    linear_combination p*e*h7 - p*g*(t+1)*h6
  have hD : z*(p*e-p*g) = a*(z+1) := by
    linear_combination z*h4 - z*h5 + h3 - h2
  have hb : z*(p*g) = 3*z+2 := by
    linear_combination z*h5 + h2
  have hd : a*(z+1) = z := by
    linear_combination z*hE - (2*t+1)*hD + hb - 2*(z+1)*h1
  have hu : t*(c-b)*z = 1 := by
    linear_combination t*h3 - t*h2 + h1
  have he : p*e = p*g+1 := by
    linear_combination t*(c-b)*hD + t*(c-b)*hd - (p*e-p*g-1)*hu
  refine ⟨he,?_,?_⟩
  · linear_combination (z+1)*h1 - t*hd
  · linear_combination 2*(t+1)*he - hE

lemma residues29F269 {t z a b c e g l u v w j : ℕ}
    (h1 : t*a = 812*u+1) (h2 : z*b = 29*v+2)
    (h3 : z*c = (t+1)*a+1) (h4 : 5*e = (z+1)*c+1)
    (h5 : 5*g = (z+1)*b+1) (h6 : 6*e+1+2 = 812*w+1)
    (h7 : t*l = 6*g+1) (h8 : (t+1)*l+1 = 29*j) :
    ((5*e : ℕ) : ZMod 29) = 8 ∧ ((5*g : ℕ) : ZMod 29) = 7 := by
  have a1 := congrArg (Nat.cast : ℕ → ZMod 29) h1
  have a2 := congrArg (Nat.cast : ℕ → ZMod 29) h2
  have a3 := congrArg (Nat.cast : ℕ → ZMod 29) h3
  have a4 := congrArg (Nat.cast : ℕ → ZMod 29) h4
  have a5 := congrArg (Nat.cast : ℕ → ZMod 29) h5
  have a6 := congrArg (Nat.cast : ℕ → ZMod 29) h6
  have a7 := congrArg (Nat.cast : ℕ → ZMod 29) h7
  have a8 := congrArg (Nat.cast : ℕ → ZMod 29) h8
  push_cast at a1 a2 a3 a4 a5 a6 a7 a8
  have h29 : (29 : ZMod 29) = 0 := by decide
  have h812 : (812 : ZMod 29) = 0 := by decide
  simp only [h29,h812,zero_mul,zero_add] at a1 a2 a6 a8
  have b3 : (z : ZMod 29)*c = 2+a := by linear_combination a3 + a1
  have b4 : (5 : ZMod 29)*e = 3+a+c := by linear_combination a4 + b3
  have b5 : (5 : ZMod 29)*g = 3+b := by linear_combination a5 + a2
  have b6 : ((5 : ZMod 29)+1)*e = -2 := by linear_combination a6
  have b7 : ((t : ZMod 29)+1)*((5+1)*g+1)+t = 0 := by
    linear_combination (t : ZMod 29)*a8 - ((t : ZMod 29)+1)*a7
  have hd := (common_residueF269 a1 a2 b3 b4 b5 b6 b7).1
  have he : (5 : ZMod 29)*e = 8 := by
    calc
      _ = (25 : ZMod 29)*((5+1)*e) := by
        rw [← mul_assoc,show (25 : ZMod 29)*(5+1) = 5 by decide]
      _ = 8 := by
        rw [b6]
        decide
  have hg : (5 : ZMod 29)*g = 7 := by linear_combination he - hd
  push_cast
  exact ⟨he,hg⟩

lemma odd_step_mod_fourF269 {z k : ℕ} (hz : z%2 = 1) (hk : k%2 = 1) :
    ((z+1)*k+1)%4 = (z+2)%4 := by
  obtain ⟨u,hu⟩ : ∃ u, z = 2*u+1 := ⟨z/2,by omega⟩
  obtain ⟨v,hv⟩ : ∃ v, k = 2*v+1 := ⟨k/2,by omega⟩
  have e : (z+1)*k+1 = z+2+4*((u+1)*v) := by rw [hu,hv]; ring
  rw [e]
  omega

theorem no_direct_fiveF269 {x t z : ℕ} (hx : 1 < x) (ho : x%2 = 1)
    (X : wordF269 x 29 811 t z 5) (Y : wordF269 (x+2) z 5 t 29 811)
    (hoff : (step^[5]) x+2 = (step^[5]) (x+2)) : False := by
  obtain ⟨X0,X1,X2,X3,X4⟩ := X
  obtain ⟨Y0,Y1,Y2,Y3,Y4⟩ := Y
  have hy : 1 < x+2 := by omega
  obtain ⟨_,_,v,hv,_⟩ := dataF269 hx X0
  obtain ⟨_,_,u,_,hu⟩ := dataF269 hx X1
  obtain ⟨_,_,a,ha,ha'⟩ := dataF269 hx X2
  obtain ⟨_,_,c,hc,hc'⟩ := dataF269 hx X3
  obtain ⟨_,sx,e,he,he'⟩ := dataF269 hx X4
  obtain ⟨_,_,b,hb,hb'⟩ := dataF269 hy Y0
  obtain ⟨_,sy,g,hg,hg'⟩ := dataF269 hy Y1
  obtain ⟨_,_,l,hl,hl'⟩ := dataF269 hy Y2
  obtain ⟨_,_,j,hj,_⟩ := dataF269 hy Y3
  obtain ⟨_,_,w,_,hw⟩ := dataF269 hy Y4
  change x = 29*v at hv
  change x+2 = z*b at hb
  have h2 : z*b = 29*v+2 := hb.symm.trans (congrArg (fun n : ℕ => n+2) hv)
  have h6 : 6*e+1+2 = 812*w+1 := by
    change (step^[5]) x = 6*e+1 at he'
    change (step^[5]) (x+2) = 812*w+1 at hw
    rw [← he',hoff,hw]
  obtain ⟨re,rg⟩ := residues29F269 (ha.symm.trans hu) h2 (hc.symm.trans ha')
    (he.symm.trans hc') (hg.symm.trans hb') h6 (hl.symm.trans hg') (hl'.symm.trans hj)
  have hyo : (x+2)%2 = 1 := by omega
  have hz : z%2 = 1 := odd_divisorF269 hyo ⟨b,hb⟩
  have hbo : b%2 = 1 := odd_divisorF269 hyo ⟨z,hb.trans (mul_comm _ _)⟩
  have hco : c%2 = 1 := odd_divisorF269 (odd_pathF269 hx ho 3)
    ⟨z,hc.trans (mul_comm _ _)⟩
  have same : ((step^[4]) x)%4 = ((step^[1]) (x+2))%4 := by
    rw [hc',hb',odd_step_mod_fourF269 hz hco,odd_step_mod_fourF269 hz hbo]
  have hchar : ((step^[4]) x : ZMod 29)^14 = ((step^[1]) (x+2) : ZMod 29)^14 := by
    rw [character_fiveF269 (odd_pathF269 hx ho 4) sx,
      character_fiveF269 (odd_pathF269 hy hyo 1) sy,same]
  rw [he,hg,re,rg] at hchar
  exact (by decide : (8 : ZMod 29)^14 ≠ 7^14) hchar

lemma prime_oddF269 {p : ℕ} (hp : p.Prime) (hl : 3 < p) :
    p%2 = 1 ∧ p%3 ≠ 0 := by
  constructor
  · by_contra! h
    have he := hp.eq_one_or_self_of_dvd 2 (by omega)
    omega
  · intro h
    have he := hp.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero h)
    omega

lemma compositeF269 {n a b : ℕ} (hn : n.Prime) (ha : 1 < a) (hb : 1 < b)
    (he : n = a*b) : False := by
  have h := hn.eq_one_or_self_of_dvd a ⟨b,he⟩
  have hlt := Nat.mul_lt_mul_of_pos_left hb (show 0 < a by omega)
  rw [mul_one] at hlt
  omega

theorem direct_lowerF269 {x p q r t z : ℕ} (hx : 1 < x) (ho : x%2 = 1)
    (hp5 : 5 ≤ p) (hq : q = 5*p+4) (hr : r+q+1 = q^2)
    (X : wordF269 x q r t z p) (Y : wordF269 (x+2) z p t q r)
    (hoff : (step^[5]) x+2 = (step^[5]) (x+2)) : 29 ≤ p := by
  have pp := (dataF269 hx X.2.2.2.2).1
  have pq := (dataF269 hx X.1).1
  have pr := (dataF269 hx X.2.1).1
  obtain ⟨h2,h3⟩ := prime_oddF269 pp (by omega)
  have hq3 := (prime_oddF269 pq (by omega)).2
  by_contra! bad
  have opt : p = 5 ∨ p = 11 ∨ p = 17 ∨ p = 23 := by
    subst q
    interval_cases p <;> omega
  rcases opt with h|h|h|h
  · subst p
    have eq : q = 29 := by omega
    subst q
    have er : r = 811 := by norm_num at hr; omega
    subst r
    exact no_direct_fiveF269 hx ho X Y hoff
  · have eq : q = 59 := by omega
    rw [eq] at hr
    norm_num at hr
    exact compositeF269 (a := 11) (b := 311) pr (by decide) (by decide) (by omega)
  · have eq : q = 89 := by omega
    rw [eq] at hr
    norm_num at hr
    exact compositeF269 (a := 41) (b := 191) pr (by decide) (by decide) (by omega)
  · exact compositeF269 (a := 7) (b := 17) pq (by decide) (by decide) (by omega)

lemma stripF269 {u v a : ℕ} (hv : v.Prime) (hl : u < v)
    (hu : 0 < u) (h : u ∣ v*a) : u ∣ a := by
  obtain ⟨b,hb⟩ := h
  have hd : v ∣ u*b := ⟨a,hb.symm⟩
  have hn : ¬ v ∣ u := fun h' => (not_le_of_gt hl) (Nat.le_of_dvd hu h')
  obtain ⟨c,hc⟩ := (hv.dvd_mul.mp hd).resolve_left hn
  refine ⟨c,?_⟩
  apply Nat.eq_of_mul_eq_mul_left hv.pos
  rw [hb,hc]
  ring

lemma odd_productF269 {a b : ℕ} (ha : a%2 = 1) (hb : b%2 = 1) :
    a*b%2 = 1 := by
  rw [Nat.mul_mod,ha,hb]

lemma reverse_divisorsF269 {p q r t z : ℕ} (hp5 : 5 ≤ p)
    (hq : q.Prime) (hr : r.Prime) (ht : t.Prime) (hz : z.Prime)
    (htp : p+1 < t) (hzp : p+1 < z)
    (hfirst : q*r = (6*p+3)*r+(4*p+2)*q+5*p+3)
    (hfull : (2*p+1)*((q+1)*(r+1))*z+(p+1)*(2*r+q+2)*(z+t+1) =
      (p+1)*(q*r*t)) : p+1 ∣ q-1 ∧ p+1 ∣ r+1 := by
  have hqb : 6*p+3 < q := by
    by_contra! h
    have := Nat.mul_le_mul_right r h
    omega
  have hrb : 4*p+2 < r := by
    by_contra! h
    have hh := Nat.mul_le_mul_right q h
    rw [mul_comm r q] at hh
    omega
  have hqo := (prime_oddF269 hq (by omega)).1
  have hro := (prime_oddF269 hr (by omega)).1
  have hto := (prime_oddF269 ht (by omega)).1
  have hzo := (prime_oddF269 hz (by omega)).1
  have hg : p+1 ∣ (q+1)*(r+1) := by
    apply stripF269 hz hzp (by omega)
    have h0 : p+1 ∣ (p+1)*(q*r*t) := dvd_mul_of_dvd_left (dvd_refl _) _
    apply (Nat.dvd_add_iff_right h0).mpr
    refine ⟨2*((q+1)*(r+1))*z+(2*r+q+2)*(z+t+1),?_⟩
    rw [← hfull]
    ring
  have hd : p+1 ∣ q+2*r+1 := by
    apply (Nat.dvd_add_iff_right hg).mpr
    refine ⟨6*r+4*q+5,?_⟩
    calc
      _ = q*r+(2*q+3*r+2) := by ring
      _ = _ := by rw [hfirst]; ring
  obtain ⟨k,hk⟩ := hg
  have hh : (2*p+1)*k*z+(2*r+q+2)*(z+t+1) = q*r*t := by
    rw [hk] at hfull
    apply Nat.eq_of_mul_eq_mul_left (show 0 < p+1 by omega)
    nlinarith only [hfull]
  have hke : k%2 = 0 := by
    by_contra! bad
    have h1 := odd_productF269
      (odd_productF269 (show (2*p+1)%2 = 1 by omega) (show k%2 = 1 by omega)) hzo
    have h2 := odd_productF269 (show (2*r+q+2)%2 = 1 by omega)
      (show (z+t+1)%2 = 1 by omega)
    have h3 := odd_productF269 (odd_productF269 hqo hro) hto
    omega
  obtain ⟨u,hu⟩ : ∃ u, k = 2*u := ⟨k/2,by omega⟩
  obtain ⟨v,hv⟩ : ∃ v, r+1 = 2*v := ⟨(r+1)/2,by omega⟩
  obtain ⟨w,hw⟩ := hd
  have hsum : (p+1)*u+r*(r+1) = (p+1)*(w*v) := by
    apply Nat.eq_of_mul_eq_mul_left (show 0 < 2 by decide)
    calc
      _ = (q+1)*(r+1)+2*r*(r+1) := by rw [hk,hu]; ring
      _ = (q+2*r+1)*(r+1) := by ring
      _ = _ := by rw [hw,hv]; ring
  have hrv : p+1 ∣ r+1 := by
    apply stripF269 hr (by omega) (by omega)
    have h0 : p+1 ∣ (p+1)*u := dvd_mul_of_dvd_left (dvd_refl _) _
    exact (Nat.dvd_add_iff_right h0).mpr ⟨w*v,hsum⟩
  have h2 : p+1 ∣ 2*(r+1) := dvd_mul_of_dvd_right hrv _
  refine ⟨?_,hrv⟩
  apply (Nat.dvd_add_iff_right h2).mpr
  rw [show 2*(r+1)+(q-1) = q+2*r+1 by omega]
  exact ⟨w,hw⟩

lemma finite_reverseF269 {p q r a c : ℕ} (hp5 : 5 ≤ p)
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hQ : q = 6*p+7+a*(p+1)) (hR : r = 4*p+3+c*(p+1))
    (eq : a*c*(p+1)+19+a+4*c = 24*(p+1)) : c = 0 := by
  obtain ⟨hpo,hp3⟩ := prime_oddF269 hp (by omega)
  have h91 : q ≠ 91 := by
    intro h
    exact compositeF269 (a := 7) (b := 13) hq (by decide) (by decide) (by omega)
  have h1403 : r ≠ 1403 := by
    intro h
    exact compositeF269 (a := 23) (b := 61) hr (by decide) (by decide) (by omega)
  have hae : a%2 = 1 := by
    have he : a*c*(p+1)%2 = 0 := by
      rw [Nat.mul_mod,show (p+1)%2 = 0 by omega,mul_zero]
      decide
    omega
  have small : a*c ≤ 23 := by
    by_contra! h
    have hm := Nat.mul_le_mul_right (p+1) (show 24 ≤ a*c by omega)
    omega
  have bound : 125 ≤ 6*(a*c)+a+4*c := by
    have hm : a*c*(p+1)+144 ≤ 6*(a*c)+24*(p+1) := by
      nlinarith only [hp5,small]
    omega
  by_contra hc
  have cases : c = 1 ∨ c = 2 ∨ a = 1 ∨ a = 3 ∨ a = 5 ∨ a = 7 := by
    by_contra! h
    have hm := Nat.mul_le_mul (show 9 ≤ a by omega) (show 3 ≤ c by omega)
    omega
  rcases cases with h|h|h|h|h|h
  · subst c
    norm_num at small bound
    have opt : a = 19 ∨ a = 21 ∨ a = 23 := by omega
    rcases opt with e|e|e <;> subst a <;> norm_num at eq <;> omega
  · subst c
    have opt : a = 9 ∨ a = 11 := by omega
    rcases opt with e|e <;> subst a <;> norm_num at eq hQ <;> omega
  · subst a
    have lo : 13 ≤ c := by omega
    have hi : c ≤ 23 := by omega
    interval_cases c <;> norm_num at eq hR <;> omega
  · subst a
    have opt : c = 6 ∨ c = 7 := by omega
    rcases opt with e|e <;> subst c <;> norm_num at eq <;> omega
  · subst a
    have e : c = 4 := by omega
    subst c
    norm_num at eq
    omega
  · subst a
    have e : c = 3 := by omega
    subst c
    norm_num at eq
    omega

lemma reverse_polynomialF269 {p q r t z : ℕ} (hp5 : 5 ≤ p)
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (ht : t.Prime) (hz : z.Prime)
    (htp : p+1 < t) (hzp : p+1 < z)
    (hfirst : q*r = (6*p+3)*r+(4*p+2)*q+5*p+3)
    (hfull : (2*p+1)*((q+1)*(r+1))*z+(p+1)*(2*r+q+2)*(z+t+1) =
      (p+1)*(q*r*t)) :
    r = 4*p+3 ∧ q = 24*p^2+35*p+12 := by
  obtain ⟨hqv,hrv⟩ := reverse_divisorsF269 hp5 hq hr ht hz htp hzp hfirst hfull
  have hqb : 6*p+3 < q := by
    by_contra! h
    have := Nat.mul_le_mul_right r h
    omega
  have hrb : 4*p+2 < r := by
    by_contra! h
    have hm := Nat.mul_le_mul_right q h
    rw [mul_comm r q] at hm
    omega
  obtain ⟨u,hu⟩ := hqv
  obtain ⟨v,hv⟩ := hrv
  have hu6 : 6 ≤ u := by
    by_contra! h
    have hm := Nat.mul_le_mul_left (p+1) (show u ≤ 5 by omega)
    omega
  have hv4 : 4 ≤ v := by
    by_contra! h
    have hm := Nat.mul_le_mul_left (p+1) (show v ≤ 3 by omega)
    omega
  obtain ⟨a,ha⟩ : ∃ a, u = 6+a := ⟨u-6,by omega⟩
  obtain ⟨c,hc⟩ : ∃ c, v = 4+c := ⟨v-4,by omega⟩
  rw [ha,mul_add,mul_comm (p+1) a] at hu
  rw [hc,mul_add,mul_comm (p+1) c] at hv
  have hQ : q = 6*p+7+a*(p+1) := by omega
  have hR : r = 4*p+3+c*(p+1) := by omega
  have he := hfirst
  rw [hQ,hR] at he
  have eq : a*c*(p+1)+19+a+4*c = 24*(p+1) := by
    apply Nat.eq_of_mul_eq_mul_left (show 0 < p+1 by omega)
    nlinarith only [he]
  have hzero := finite_reverseF269 hp5 hp hq hr hQ hR eq
  have er : r = 4*p+3 := by simpa [hzero] using hR
  rw [er] at hfirst
  exact ⟨er,by nlinarith only [hfirst]⟩

lemma cast_threeF269 (x : ℕ) : ((x%3 : ℕ) : ZMod 3) = (x : ZMod 3) := by
  have h := congrArg (Nat.cast : ℕ → ZMod 3) (Nat.mod_add_div x 3)
  rw [Nat.cast_add,Nat.cast_mul,show ((3 : ℕ) : ZMod 3) = 0 by decide,
    zero_mul,add_zero] at h
  exact h

lemma reverse_threeF269 {p q r t z : ℕ}
    (hp3 : p%3 ≠ 0) (ht3 : t%3 ≠ 0) (hz3 : z%3 ≠ 0)
    (hr : r = 4*p+3) (hq : q = 24*p^2+35*p+12)
    (hfull : (2*p+1)*((q+1)*(r+1))*z+(p+1)*(2*r+q+2)*(z+t+1) =
      (p+1)*(q*r*t)) : p%3 = 2 ∧ z%3 = 2 := by
  have h : 4*(2*p+1)*(q+1)*z+(2*r+q+2)*(z+t+1) = q*r*t := by
    have e : r+1 = 4*(p+1) := by omega
    rw [e] at hfull
    apply Nat.eq_of_mul_eq_mul_left (show 0 < p+1 by omega)
    nlinarith only [hfull]
  rw [hq,hr] at h
  have hmod := congrArg (Nat.cast : ℕ → ZMod 3) h
  push_cast at hmod
  rw [← cast_threeF269 p,← cast_threeF269 z,← cast_threeF269 t] at hmod
  have op : p%3 = 1 ∨ p%3 = 2 := by omega
  have ot : t%3 = 1 ∨ t%3 = 2 := by omega
  have oz : z%3 = 1 ∨ z%3 = 2 := by omega
  rcases op with ep|ep <;> rcases ot with et|et <;> rcases oz with ez|ez <;>
    rw [ep,et,ez] at hmod <;> first | omega | exact absurd hmod (by decide)

lemma reverse_eightF269 {p q r e i j : ℕ} (hp : p%2 = 1)
    (hr : r = 4*p+3) (hq : q = 24*p^2+35*p+12)
    (h4 : q*j = (r+1)*i+1)
    (h5 : (p+1)*e+1+2 = (q+1)*j+1) : p*e%8 = 3 := by
  have hjo : j%2 = 1 := by
    by_contra! h
    obtain ⟨u,hu⟩ : ∃ u, j = 2*u := ⟨j/2,by omega⟩
    rw [hu,hr] at h4
    ring_nf at h4
    omega
  have hh4 := h4
  have hh5 := h5
  rw [hr,hq] at hh4
  rw [hq] at hh5
  have he : e+(24*p+11)*j = 8*i := by
    apply Nat.eq_of_mul_eq_mul_left (show 0 < p+1 by omega)
    nlinarith only [hh4,hh5]
  have hv : p*e+4*i+1 = 4*p*i+(24*p+12)*j := by
    have hm : p*(e+(24*p+11)*j) = p*(8*i) :=
      congrArg (fun n : ℕ => p*n) he
    nlinarith only [hm,hh4]
  obtain ⟨s,hs⟩ : ∃ s, p = 2*s+1 := ⟨p/2,by omega⟩
  obtain ⟨u,hu⟩ : ∃ u, j = 2*u+1 := ⟨j/2,by omega⟩
  have hres : p*e = 8*(s*i+3*p*j+3*u+1)+3 := by
    rw [hs,hu] at hv ⊢
    nlinarith only [hv]
  rw [hres]
  omega

lemma reverse_lowerF269 {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (_hp5 : 5 ≤ p) (hp3 : p%3 = 2)
    (er : r = 4*p+3) (eq : q = 24*p^2+35*p+12)
    (hlarge : 11 < p) : 47 ≤ p := by
  have ho := (prime_oddF269 hp (by omega)).1
  by_contra! bad
  have opt : p = 17 ∨ p = 23 ∨ p = 29 ∨ p = 35 ∨ p = 41 := by omega
  rcases opt with h|h|h|h|h
  · exact compositeF269 (a := 19) (b := 397) hq (by decide) (by decide)
      (by rw [eq,h]; norm_num)
  · exact compositeF269 (a := 5) (b := 19) hr (by decide) (by decide) (by omega)
  · exact compositeF269 (a := 7) (b := 17) hr (by decide) (by decide) (by omega)
  · exact compositeF269 (a := 5) (b := 7) hp (by decide) (by decide) (by omega)
  · exact compositeF269 (a := 23) (b := 1817) hq (by decide) (by decide)
      (by rw [eq,h]; norm_num)

theorem reverse_actualF269 {x p q r t z : ℕ}
    (hx : 1 < x) (ho : x%2 = 1) (hp5 : 5 ≤ p)
    (htp : p+1 < t) (hzp : p+1 < z)
    (X : wordF269 x q r t z p) (Y : wordF269 (x+2) z p t r q)
    (hoff : (step^[5]) x+2 = (step^[5]) (x+2))
    (hfirst : q*r = (6*p+3)*r+(4*p+2)*q+5*p+3)
    (hfull : (2*p+1)*((q+1)*(r+1))*z+(p+1)*(2*r+q+2)*(z+t+1) =
      (p+1)*(q*r*t)) :
    r = 4*p+3 ∧ q = 24*p^2+35*p+12 ∧
      ((step^[4]) x)%24 = 19 ∧ 47 ≤ p := by
  have hy : 1 < x+2 := by omega
  obtain ⟨X0,X1,X2,X3,X4⟩ := X
  obtain ⟨_,_,_,Y3,Y4⟩ := Y
  have hq := (dataF269 hx X0).1
  have hr := (dataF269 hx X1).1
  have ht := (dataF269 hx X2).1
  obtain ⟨hz,_,c,_,hc⟩ := dataF269 hx X3
  obtain ⟨hp,hs,e,he,he'⟩ := dataF269 hx X4
  obtain ⟨_,_,i,_,hi⟩ := dataF269 hy Y3
  obtain ⟨_,_,j,hj,hj'⟩ := dataF269 hy Y4
  obtain ⟨er,eq⟩ := reverse_polynomialF269 hp5 hp hq hr ht hz htp hzp hfirst hfull
  obtain ⟨hpo,hp3⟩ := prime_oddF269 hp (by omega)
  have ht3 := (prime_oddF269 ht (by omega)).2
  have hz3 := (prime_oddF269 hz (by omega)).2
  obtain ⟨ep3,ez3⟩ := reverse_threeF269 hp3 ht3 hz3 er eq hfull
  have h5 : (p+1)*e+1+2 = (q+1)*j+1 := by
    rw [← he',hoff,hj']
  have h8 : ((step^[4]) x)%8 = 3 := by
    rw [he]
    exact reverse_eightF269 hpo er eq (hj.symm.trans hi) h5
  have h3 : ((step^[4]) x)%3 = 1 := by
    rw [hc,Nat.add_mod,Nat.mul_mod,show (z+1)%3 = 0 by omega,zero_mul]
    decide
  have h24 : ((step^[4]) x)%24 = 19 := by omega
  have hl : 11 < p := by
    by_contra! small
    have hs11 : smoothF269 ((step^[4]) x) 11 :=
      fun l hl hd => (hs l hl hd).trans small
    have hb := character_elevenF269 (odd_pathF269 hx ho 4) (by omega) hs11
    omega
  exact ⟨er,eq,h24,reverse_lowerF269 hp hq hr hp5 ep3 er eq hl⟩

lemma same_pairF269 {q r x y u v : ℕ} (hr : r+q+1 = q^2)
    (hx : x = q*v) (hm : r*u = (q+1)*v+1) (hy : y = (r+1)*u+1) :
    r*y = (r+q)*x+2*r+1 := by
  have hs : (r+1)*(q+1) = (r+q)*q := by nlinarith only [hr]
  calc
    _ = (r+1)*(r*u)+r := by rw [hy]; ring
    _ = (r+1)*(q+1)*v+2*r+1 := by rw [hm]; ring
    _ = _ := by rw [hs,hx]; ring

lemma direct_coordinateF269 {p q r t z a b c e g l : ℕ}
    (hq : q = 5*p+4) (hr : r+q+1 = q^2) (hz : 0 < z)
    (hu : r*(t*a)+(10*p+7) = (r+q)*(z*b))
    (hv : r*((p+1)*e+1+2) = (r+q)*((t+1)*l+1)+2*r+1)
    (hz3 : z*c = (t+1)*a+1) (he : p*e = (z+1)*c+1)
    (hg : p*g = (z+1)*b+1) (hl : t*l = (p+1)*g+1) :
    ∃ n : ℕ, r*c = (r+q)*b+n ∧
      t*n = (r+q)*b+(r+q+(5*p+1)*q+3) ∧
      (5*p+1)*q*t = (r+q+(5*p+1)*q+3)*z+(10*p+7) ∧
      ∃ m : ℕ, (z+1)*n = 5*m+4 := by
  let D := (5*p+1)*q
  let G := 5*p*(5*p+3)
  let K := r+q+D+3
  have hr' := hr
  rw [hq] at hr'
  have hf : r+q = 5*(p+1)*(5*p+3) := by
    rw [hq]
    nlinarith only [hr']
  have hdc : D+(10*p+7) = r := by
    unfold D
    rw [hq]
    nlinarith only [hr']
  have hgd : D = G+5*p+q := by
    unfold D G
    rw [hq]
    ring
  have hk : K = (r+q)+G+(10*p+7) := by
    unfold K
    rw [hgd,hq]
    ring
  have hrc : z*(r*c) = z*((r+q)*b)+(r*a+D) := by
    calc
      _ = r*(z*c) := by ring
      _ = r*(t*a)+(10*p+7)+(r*a+D) := by
        rw [hz3]
        nlinarith only [hdc]
      _ = _ := by rw [hu]; ring
  have hle : (r+q)*b ≤ r*c := by
    by_contra! h
    have hm := Nat.mul_lt_mul_of_pos_left h hz
    omega
  obtain ⟨n,hn⟩ : ∃ n : ℕ, r*c = (r+q)*b+n :=
    ⟨r*c-(r+q)*b,by omega⟩
  have hzn : z*n = r*a+D := by
    rw [hn,mul_add] at hrc
    omega
  have hre : r*e = 5*(5*p+3)*((t+1)*l)+5 := by
    apply Nat.eq_of_mul_eq_mul_left (show 0 < p+1 by omega)
    have hh : (p+1)*(r*e) = (r+q)*((t+1)*l)+q+1 := by
      nlinarith only [hv]
    rw [hh,hf,hq]
    ring
  have hX : r*(p*e)+q = (r+q)*(p*g)+(z+1)*n := by
    rw [he,hg]
    calc
      _ = (z+1)*(r*c)+(r+q) := by ring
      _ = _ := by rw [hn]; ring
  have hY : r*(p*e)+q = (r+q)*(p*g)+(G*l+D) := by
    calc
      _ = p*(r*e)+q := by ring
      _ = G*(t*l)+(G*l+5*p+q) := by rw [hre]; unfold G; ring
      _ = _ := by rw [hl,hf,hgd]; unfold G; ring
  have hlift : (z+1)*n = G*l+D := Nat.add_left_cancel (hX.symm.trans hY)
  have hnk : n+r*a = G*l := by
    rw [add_mul,one_mul,hzn] at hlift
    omega
  have htn : t*n = (r+q)*b+K := by
    have hh : t*n+r*(t*a) = (r+q)*(z*b)+(r+q)*b+(r+q)+G := by
      calc
        _ = t*(n+r*a) := by ring
        _ = G*(t*l) := by rw [hnk]; ring
        _ = (r+q)*(p*g)+G := by rw [hl,hf]; unfold G; ring
        _ = _ := by rw [hg]; ring
    omega
  have hlin : D*t = K*z+(10*p+7) := by
    have hh : (z*n)*t = z*(t*n) := by ring
    rw [hzn,htn] at hh
    nlinarith only [hh,hu]
  refine ⟨n,hn,htn,hlin,p*(5*p+3)*l+p*(5*p+3)+2*p,?_⟩
  rw [hlift,hgd,hq]
  unfold G
  ring

lemma coordinate_modF269 {p q r t z v b c e w n : ℕ}
    (hq : q = 5*p+4) (hr : r+q+1 = q^2)
    (hlin : (5*p+1)*q*t = (r+q+(5*p+1)*q+3)*z+(10*p+7))
    (hb : z*b = q*v+2) (he : p*e = (z+1)*c+1)
    (hw : (p+1)*e+2 = (r+1)*w) (hn : r*c = (r+q)*b+n) :
    q ∣ 3*n+2 := by
  have Q := congrArg (Nat.cast : ℕ → ZMod q) hq
  have R := congrArg (Nat.cast : ℕ → ZMod q) hr
  have L := congrArg (Nat.cast : ℕ → ZMod q) hlin
  have B := congrArg (Nat.cast : ℕ → ZMod q) hb
  have E := congrArg (Nat.cast : ℕ → ZMod q) he
  have W := congrArg (Nat.cast : ℕ → ZMod q) hw
  have N := congrArg (Nat.cast : ℕ → ZMod q) hn
  push_cast at Q R L B E W N
  have h0 : (q : ZMod q) = 0 := ZMod.natCast_self q
  have p0 : 5*(p : ZMod q)+4 = 0 := by simpa [h0] using Q.symm
  have r0 : (r : ZMod q)+1 = 0 := by simpa [h0] using R
  simp only [h0] at L B N
  have z2 : 2*(z : ZMod q) = 1 := by
    linear_combination -L - (z : ZMod q)*r0 - 2*p0
  have b4 : (b : ZMod q) = 4 := by
    linear_combination 2*B - (b : ZMod q)*z2
  have e8 : (p : ZMod q)*e = 8 := by
    linear_combination (e : ZMod q)*p0 - 4*W - 4*(w : ZMod q)*r0
  have c14 : 3*(c : ZMod q) = 14 := by
    linear_combination 2*e8 - 2*E - (c : ZMod q)*z2
  have hn0 : ((3*n+2 : ℕ) : ZMod q) = 0 := by
    push_cast
    linear_combination -3*N + 3*((c : ZMod q)-b)*r0 + 3*b4 - c14
  exact (ZMod.natCast_eq_zero_iff _ _).mp hn0

lemma coordinate_lowerF269 {p q z n m : ℕ} (hp3 : p%3 ≠ 0)
    (hq : q = 5*p+4) (hz : z.Prime) (hz5 : 5 < z)
    (hno : n%2 = 1) (hd : q ∣ 3*n+2) (he : (z+1)*n = 5*m+4) :
    7*q ≤ 3*n+2 := by
  obtain ⟨j,hj⟩ := hd
  have hjo : j%2 = 1 := odd_divisorF269 (show (3*n+2)%2 = 1 by omega)
    ⟨q,hj.trans (mul_comm _ _)⟩
  have hn1 : j ≠ 1 := by
    intro h
    rw [h,mul_one,hq] at hj
    have heq : 3*n = 5*p+2 := by omega
    have hh : (z+1)*(3*n) = 3*(5*m+4) := by
      rw [← he]
      ring
    rw [heq] at hh
    have h5 : 5 ∣ 2*z := by
      have h0 : 5 ∣ 5*(p*(z+1)) := dvd_mul_of_dvd_left (dvd_refl _) _
      apply (Nat.dvd_add_iff_right h0).mpr
      exact ⟨3*m+2,by nlinarith only [hh]⟩
    have hdz := ((show Nat.Prime 5 by decide).dvd_mul.mp h5).resolve_left (by decide)
    have := hz.eq_one_or_self_of_dvd 5 hdz
    omega
  have hn3 : j ≠ 3 := by
    intro h
    rw [h] at hj
    omega
  have hn5 : j ≠ 5 := by
    intro h
    rw [h,hq] at hj
    have hv : 3 ∣ p := ⟨n-(8*p+6),by omega⟩
    omega
  have h7 : 7 ≤ j := by omega
  rw [hj,mul_comm q]
  exact Nat.mul_le_mul_right q h7

theorem direct_heightF269 {x p q r t z : ℕ} (hx : 1 < x) (ho : x%2 = 1)
    (hp5 : 5 ≤ p) (hz5 : 5 < z) (hq : q = 5*p+4) (hr : r+q+1 = q^2)
    (X : wordF269 x q r t z p) (Y : wordF269 (x+2) z p t q r)
    (hoff : (step^[5]) x+2 = (step^[5]) (x+2)) :
    ∃ n : ℕ, q ∣ 3*n+2 ∧ 7*q ≤ 3*n+2 ∧
      (r+q)*(x+2)+(r+q+(5*p+1)*q+3)*z = t*z*n ∧
      (5*p+1)*q*t = (r+q+(5*p+1)*q+3)*z+(10*p+7) := by
  obtain ⟨X0,X1,X2,X3,X4⟩ := X
  obtain ⟨Y0,Y1,Y2,Y3,Y4⟩ := Y
  have hy : 1 < x+2 := by omega
  obtain ⟨pq,_,v,hv,hv'⟩ := dataF269 hx X0
  obtain ⟨pr,_,u,hu,hu'⟩ := dataF269 hx X1
  obtain ⟨_,_,a,ha,ha'⟩ := dataF269 hx X2
  obtain ⟨_,_,c,hc,hc'⟩ := dataF269 hx X3
  obtain ⟨pp,_,e,he,he'⟩ := dataF269 hx X4
  obtain ⟨pz,_,b,hb,hb'⟩ := dataF269 hy Y0
  obtain ⟨_,_,g,hg,hg'⟩ := dataF269 hy Y1
  obtain ⟨_,_,l,hl,hl'⟩ := dataF269 hy Y2
  obtain ⟨_,_,j,hj,hj'⟩ := dataF269 hy Y3
  obtain ⟨_,_,w,hw,hw'⟩ := dataF269 hy Y4
  change x = q*v at hv
  change x+2 = z*b at hb
  have hpre := same_pairF269 hr hv (hu.symm.trans hv') (ha.symm.trans hu')
  have hstart : r*(t*a)+(10*p+7) = (r+q)*(z*b) := by
    rw [hpre,← hb,hq]
    ring
  have hend : (p+1)*e+1+2 = (r+1)*w+1 := by rw [← he',hoff,hw']
  have hpost := same_pairF269 hr (hl'.symm.trans hj) (hw.symm.trans hj') hend
  obtain ⟨n,hn,htn,hlin,m,hm⟩ := direct_coordinateF269 hq hr pz.pos hstart hpost
    (hc.symm.trans ha') (he.symm.trans hc') (hg.symm.trans hb') (hl.symm.trans hg')
  have hb0 : z*b = q*v+2 := hb.symm.trans (congrArg (fun k : ℕ => k+2) hv)
  have hw0 : (p+1)*e+2 = (r+1)*w := by omega
  have hd := coordinate_modF269 hq hr hlin hb0 (he.symm.trans hc') hw0 hn
  have hco : c%2 = 1 := odd_divisorF269 (odd_pathF269 hx ho 3)
    ⟨z,hc.trans (mul_comm _ _)⟩
  have hr3 : 3 < r := by
    have hqq := Nat.mul_le_mul_left q (show 5 ≤ q by omega)
    rw [pow_two] at hr
    omega
  have hro := (prime_oddF269 pr hr3).1
  have hqo := (prime_oddF269 pq (by omega)).1
  have hno : n%2 = 1 := by
    have hrc := odd_productF269 hro hco
    have hfb : (r+q)*b%2 = 0 := by
      rw [Nat.mul_mod,show (r+q)%2 = 0 by omega,zero_mul]
      decide
    omega
  have hp3 := (prime_oddF269 pp (by omega)).2
  have low := coordinate_lowerF269 hp3 hq pz hz5 hno hd hm
  refine ⟨n,hd,low,?_,hlin⟩
  calc
    _ = z*((r+q)*b+(r+q+(5*p+1)*q+3)) := by rw [hb]; ring
    _ = _ := by rw [← htn]; ring

lemma quadraticF269 {D K L n s t v c y : ℕ}
    (ht : D*t+L = K*v) (hn : n*t = s*c+K) (hy : y = v*c+1) :
    D*s*y+(n*L+D*K)*v = n*K*v^2+D*s := by
  calc
    _ = D*v*(s*c+K)+n*v*L+D*s := by rw [hy]; ring
    _ = n*v*(D*t+L)+D*s := by rw [← hn]; ring
    _ = _ := by rw [ht]; ring

def acceptsF269 (n L s m : ℕ) : Prop :=
  ∃ w : ZMod m, w^2 = ((n : ZMod m)*L+21754*43957)^2 -
    4*(n : ZMod m)*43957*21754*s

lemma discriminantF269 {n L s v y m : ℕ}
    (h : 21754*s*y+(n*L+21754*43957)*v = n*43957*v^2+21754*s)
    (hd : m ∣ y) : acceptsF269 n L s m := by
  have e := congrArg (Nat.cast : ℕ → ZMod m) h
  push_cast at e
  have hy : (y : ZMod m) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  rw [hy,mul_zero,zero_add] at e
  refine ⟨2*(n : ZMod m)*43957*v-((n : ZMod m)*L+21754*43957),?_⟩
  linear_combination -4*(n : ZMod m)*43957*e

lemma support29F269 {l : ℕ} (hl : l.Prime) (ho : l%2 = 1) (hu : l ≤ 29) :
    l = 3 ∨ l = 5 ∨ l = 7 ∨ l = 11 ∨ l = 13 ∨ l = 17 ∨ l = 19 ∨
      l = 23 ∨ l = 29 := by
  have hl2 := hl.two_le
  by_cases h : l ≤ 5
  · omega
  have h3 := (prime_oddF269 hl (by omega)).2
  have h5 : l%5 ≠ 0 := by
    intro he
    have := hl.eq_one_or_self_of_dvd 5 (Nat.dvd_of_mod_eq_zero he)
    omega
  interval_cases l <;> omega

lemma required_aF269 {y : ℕ} (ho : y%2 = 1) (hs : smoothF269 y 29)
    (hr : (y : ZMod 149) = 8) :
    3 ∣ y ∨ 11 ∣ y ∨ 13 ∣ y ∨ 23 ∣ y := by
  by_contra bad
  have hpow : (y : ZMod 149)^74 = 1 := by
    refine smooth_inductionF269 (show 0 < y by omega) hs
      (fun k => (k : ZMod 149)^74 = 1) (by decide) ?_
    intro l hl hu hd k hk
    have opt := support29F269 hl (odd_divisorF269 ho hd) hu
    have n3 : l ≠ 3 := by
      intro h
      rw [h] at hd
      exact bad (Or.inl hd)
    have n11 : l ≠ 11 := by
      intro h
      rw [h] at hd
      exact bad (Or.inr (Or.inl hd))
    have n13 : l ≠ 13 := by
      intro h
      rw [h] at hd
      exact bad (Or.inr (Or.inr (Or.inl hd)))
    have n23 : l ≠ 23 := by
      intro h
      rw [h] at hd
      exact bad (Or.inr (Or.inr (Or.inr hd)))
    have good : l = 5 ∨ l = 7 ∨ l = 17 ∨ l = 19 ∨ l = 29 := by omega
    rw [Nat.cast_mul,mul_pow,hk,mul_one]
    rcases good with e|e|e|e|e <;> subst l <;> decide
  rw [hr] at hpow
  exact (by decide : (8 : ZMod 149)^74 ≠ 1) hpow

lemma required_bF269 {y : ℕ} (ho : y%2 = 1) (hs : smoothF269 y 29)
    (hr : (y : ZMod 149) = 7) (h4 : y%4 = 3) :
    7 ∣ y ∨ 13 ∣ y ∨ 19 ∣ y := by
  by_contra bad
  have hpow : y%2 = 1 ∧ (y : ZMod 149)^74 =
      (if y%4 = 1 then 1 else -1) := by
    refine smooth_inductionF269 (show 0 < y by omega) hs
      (fun k => k%2 = 1 ∧ (k : ZMod 149)^74 =
        (if k%4 = 1 then 1 else -1)) (by decide) ?_
    intro l hl hu hd k hk
    obtain ⟨hko,he⟩ := hk
    have hlo := odd_divisorF269 ho hd
    have opt := support29F269 hl hlo hu
    have n7 : l ≠ 7 := by
      intro h
      rw [h] at hd
      exact bad (Or.inl hd)
    have n13 : l ≠ 13 := by
      intro h
      rw [h] at hd
      exact bad (Or.inr (Or.inl hd))
    have n19 : l ≠ 19 := by
      intro h
      rw [h] at hd
      exact bad (Or.inr (Or.inr hd))
    have good : l = 3 ∨ l = 5 ∨ l = 11 ∨ l = 17 ∨ l = 23 ∨ l = 29 := by omega
    refine ⟨odd_productF269 hlo hko,?_⟩
    rw [Nat.cast_mul,mul_pow,he]
    rcases good with e|e|e|e|e|e <;> subst l <;>
      split_ifs <;> first | decide | omega
  have h := hpow.2
  rw [hr,if_neg (show y%4 ≠ 1 by omega)] at h
  exact (by decide : (7 : ZMod 149)^74 ≠ -1) h

lemma first_sieveF269 {n t b : ℕ} (hd : 149 ∣ 3*n+2)
    (hl : 7*149 ≤ 3*n+2) (ho : n%2 = 1)
    (ht : t*n = 22200*b+43957)
    (ha : acceptsF269 n 21906 22051 3 ∨ acceptsF269 n 21906 22051 11 ∨
      acceptsF269 n 21906 22051 13 ∨ acceptsF269 n 21906 22051 23) :
    943 ≤ n := by
  have ne347 : n ≠ 347 := by
    intro h
    subst n
    rcases ha with ⟨w,hw⟩|⟨w,hw⟩|⟨w,hw⟩|⟨w,hw⟩
    · have he : w^2 = 2 := hw.trans (by decide)
      exact (by decide : ∀ u : ZMod 3, u^2 ≠ 2) w he
    · have he : w^2 = 6 := hw.trans (by decide)
      exact (by decide : ∀ u : ZMod 11, u^2 ≠ 6) w he
    · have he : w^2 = 7 := hw.trans (by decide)
      exact (by decide : ∀ u : ZMod 13, u^2 ≠ 7) w he
    · have he : w^2 = 7 := hw.trans (by decide)
      exact (by decide : ∀ u : ZMod 23, u^2 ≠ 7) w he
  have ne645 : n ≠ 645 := by
    intro h
    rw [h] at ht
    omega
  obtain ⟨k,hk⟩ := hd
  by_contra! low
  have kl : 7 ≤ k := by omega
  have ku : k ≤ 18 := by omega
  interval_cases k <;> omega

lemma residues149F269 {x t z b e j w : ℕ}
    (hx : x = 149*j) (hb : x+2 = z*b)
    (hl : 21754*t = 43957*z+297)
    (he : 30*e+2 = 22052*w) :
    ((29*e : ℕ) : ZMod 149) = 8 ∧
      (((z+1)*b+1 : ℕ) : ZMod 149) = 7 := by
  have hzb : z*b = 149*j+2 := by rw [← hb,hx]
  have L := congrArg (Nat.cast : ℕ → ZMod 149) hl
  have B := congrArg (Nat.cast : ℕ → ZMod 149) hzb
  have E := congrArg (Nat.cast : ℕ → ZMod 149) he
  push_cast at L B E
  rw [show (21754 : ZMod 149) = 0 by decide,
    show (43957 : ZMod 149) = 2 by decide,
    show (297 : ZMod 149) = -1 by decide,zero_mul] at L
  rw [show (149 : ZMod 149) = 0 by decide,zero_mul,zero_add] at B
  rw [show (22052 : ZMod 149) = 0 by decide,zero_mul] at E
  have z2 : 2*(z : ZMod 149) = 1 := by linear_combination -L
  push_cast
  constructor
  · calc
      _ = (-4 : ZMod 149)*(30*e) := by
        rw [← mul_assoc,show (-4 : ZMod 149)*30 = 29 by decide]
      _ = 8 := by linear_combination -4*E
  · linear_combination 3*B - (b : ZMod 149)*z2

lemma coordinates149F269 {x t z n a b c : ℕ}
    (ht : 0 < t) (hz : 0 < z)
    (hh : 22200*(x+2)+43957*z = t*z*n)
    (hlin : 21754*t = 43957*z+297)
    (hpre : 22051*(t*a) = (22051+149)*x+2*22051+1)
    (hzc : z*c = (t+1)*a+1) (hb : x+2 = z*b) :
    t*n = 22200*b+43957 ∧ n*(t+1) = 22051*c+43957 := by
  have hstart : 22051*(t*a)+297 = 22200*(x+2) := by
    rw [hpre]
    ring
  have htn : t*n = 22200*b+43957 := by
    apply Nat.eq_of_mul_eq_mul_left hz
    calc
      _ = t*z*n := by ring
      _ = _ := by rw [← hh,hb]; ring
  have hzn : z*n = 22051*a+21754 := by
    apply Nat.eq_of_mul_eq_mul_left ht
    calc
      _ = t*z*n := by ring
      _ = 22051*(t*a)+(43957*z+297) := by rw [← hh,← hstart]; ring
      _ = _ := by rw [← hlin]; ring
  refine ⟨htn,?_⟩
  apply Nat.eq_of_mul_eq_mul_left hz
  calc
    _ = t*z*n+z*n := by ring
    _ = 22051*((t+1)*a+1)+43957*z := by rw [← hh,← hstart,hzn]; ring
    _ = _ := by rw [← hzc]; ring

lemma forms149F269 {t z n b c A B : ℕ}
    (hlin : 21754*t = 43957*z+297)
    (htn : t*n = 22200*b+43957)
    (hcn : n*(t+1) = 22051*c+43957)
    (hA : A = (z+1)*c+1) (hB : B = (z+1)*b+1) :
    21754*22051*A+(n*21906+21754*43957)*(z+1) =
        n*43957*(z+1)^2+21754*22051 ∧
    21754*22200*B+(n*43660+21754*43957)*(z+1) =
        n*43957*(z+1)^2+21754*22200 := by
  have ha : 21754*(t+1)+21906 = 43957*(z+1) := by
    rw [Nat.mul_add, hlin]; ring
  have hb : 21754*t+43660 = 43957*(z+1) := by
    rw [hlin]; ring
  exact ⟨quadraticF269 ha hcn hA,
    quadraticF269 hb ((mul_comm n t).trans htn) hB⟩

lemma parity149F269 {t z : ℕ} (hlin : 21754*t = 43957*z+297)
    (hto : t%2 = 1) : (z+2)%4 = 3 := by
  have h := congrArg (fun u : ℕ => u%4) hlin
  clear hlin
  change 21754*t%4 = (43957*z+297)%4 at h
  rw [Nat.mul_mod,Nat.add_mod,Nat.mul_mod 43957] at h
  change (2*(t%4))%4 = ((1*(z%4))%4+1)%4 at h
  have ht : t%4 = 1 ∨ t%4 = 3 := by omega
  rcases ht with e|e <;> rw [e] at h <;> omega

lemma end149F269 {n t z b e w : ℕ}
    (hlin : 21754*t = 43957*z+297)
    (htn : t*n = 22200*b+43957)
    (hfin : (29+1)*e+1+2 = (22051+1)*w+1)
    (hto : t%2 = 1) (hzo : z%2 = 1) (hbo : b%2 = 1) :
    30*e+2 = 22052*w ∧ ((z+1)*b+1)%4 = 3 ∧ n%2 = 1 := by
  refine ⟨Nat.succ.inj hfin,?_,?_⟩
  · rw [odd_step_mod_fourF269 hzo hbo]
    exact parity149F269 hlin hto
  · have h : (t*n)%2 = 1 := by
      rw [htn,Nat.add_mod,Nat.mul_mod,show 22200%2=0 by decide,zero_mul]
      decide
    exact odd_divisorF269 h ⟨t,mul_comm _ _⟩

lemma apply_a149F269 {A n v : ℕ} (ho : A%2 = 1) (hs : smoothF269 A 29)
    (hr : (A : ZMod 149) = 8)
    (qa : 21754*22051*A+(n*21906+21754*43957)*v =
      n*43957*v^2+21754*22051) :
    acceptsF269 n 21906 22051 3 ∨ acceptsF269 n 21906 22051 11 ∨
      acceptsF269 n 21906 22051 13 ∨ acceptsF269 n 21906 22051 23 := by
  rcases required_aF269 ho hs hr with h|h|h|h
  · exact Or.inl (discriminantF269 qa h)
  · exact Or.inr (Or.inl (discriminantF269 qa h))
  · exact Or.inr (Or.inr (Or.inl (discriminantF269 qa h)))
  · exact Or.inr (Or.inr (Or.inr (discriminantF269 qa h)))

lemma apply_b149F269 {B n v : ℕ} (ho : B%2 = 1) (hs : smoothF269 B 29)
    (hr : (B : ZMod 149) = 7) (h4 : B%4 = 3)
    (qb : 21754*22200*B+(n*43660+21754*43957)*v =
      n*43957*v^2+21754*22200) :
    acceptsF269 n 43660 22200 7 ∨ acceptsF269 n 43660 22200 13 ∨
      acceptsF269 n 43660 22200 19 := by
  rcases required_bF269 ho hs hr h4 with h|h|h
  · exact Or.inl (discriminantF269 qb h)
  · exact Or.inr (Or.inl (discriminantF269 qb h))
  · exact Or.inr (Or.inr (discriminantF269 qb h))

theorem direct_sieveF269 {x t z : ℕ} (hx : 1 < x) (ho : x%2 = 1)
    (hz : 5 < z)
    (X : wordF269 x 149 22051 t z 29)
    (Y : wordF269 (x+2) z 29 t 149 22051)
    (hoff : (step^[5]) x+2 = (step^[5]) (x+2)) :
    ∃ n : ℕ, 149 ∣ 3*n+2 ∧ 943 ≤ n ∧
      22200*(x+2)+43957*z = t*z*n ∧ 21754*t = 43957*z+297 ∧
      21754*22051*((step^[4]) x)+(n*21906+21754*43957)*(z+1) =
        n*43957*(z+1)^2+21754*22051 ∧
      21754*22200*((step^[1]) (x+2))+(n*43660+21754*43957)*(z+1) =
        n*43957*(z+1)^2+21754*22200 ∧
      (acceptsF269 n 21906 22051 3 ∨ acceptsF269 n 21906 22051 11 ∨
        acceptsF269 n 21906 22051 13 ∨ acceptsF269 n 21906 22051 23) ∧
      (acceptsF269 n 43660 22200 7 ∨ acceptsF269 n 43660 22200 13 ∨
        acceptsF269 n 43660 22200 19) := by
  obtain ⟨n,hd,hl,hh,hlin⟩ := direct_heightF269 hx ho
    (p := 29) (q := 149) (r := 22051) (by decide) hz
    (by decide) (by decide) X Y hoff
  change 22200*(x+2)+43957*z = t*z*n at hh
  change 21754*t = 43957*z+297 at hlin
  have hy : 1 < x+2 := by omega
  have hyo : (x+2)%2 = 1 := by omega
  obtain ⟨X0,X1,X2,X3,X4⟩ := X
  obtain ⟨Y0,Y1,_,_,Y4⟩ := Y
  obtain ⟨_,_,j,hj,hj'⟩ := dataF269 hx X0
  obtain ⟨_,_,u,hu,hu'⟩ := dataF269 hx X1
  obtain ⟨pt,_,a,ha,ha'⟩ := dataF269 hx X2
  obtain ⟨_,_,c,hc,hc'⟩ := dataF269 hx X3
  obtain ⟨_,sa,e,he,he'⟩ := dataF269 hx X4
  obtain ⟨_,_,b,hb,hb'⟩ := dataF269 hy Y0
  have sb := (dataF269 hy Y1).2.1
  obtain ⟨_,_,w,_,hw'⟩ := dataF269 hy Y4
  change x = 149*j at hj
  change x+2 = z*b at hb
  have hpre := same_pairF269 (q := 149) (r := 22051) (by decide)
    hj (hu.symm.trans hj') (ha.symm.trans hu')
  obtain ⟨htn,hcn⟩ := coordinates149F269 pt.pos
    (lt_trans (by decide : 0 < 5) hz) hh hlin hpre (hc.symm.trans ha') hb
  obtain ⟨qa,qb⟩ := forms149F269 hlin htn hcn hc' hb'
  have hfin : (29+1)*e+1+2 = (22051+1)*w+1 := by rw [← he',hoff,hw']
  have hto : t%2 = 1 := odd_divisorF269 (odd_pathF269 hx ho 2) ⟨a,ha⟩
  have hzo : z%2 = 1 := odd_divisorF269 hyo ⟨b,hb⟩
  have hbo : b%2 = 1 := odd_divisorF269 hyo ⟨z,hb.trans (mul_comm _ _)⟩
  obtain ⟨hew,h4b,hno⟩ := end149F269 hlin htn hfin hto hzo hbo
  obtain ⟨ra,rb⟩ := residues149F269 hj hb hlin hew
  have hA : ((step^[4]) x : ZMod 149) = 8 := by rw [he]; exact ra
  have hB : ((step^[1]) (x+2) : ZMod 149) = 7 := by rw [hb']; exact rb
  have h4 : ((step^[1]) (x+2))%4 = 3 := by rw [hb']; exact h4b
  have aa := apply_a149F269 (odd_pathF269 hx ho 4) sa hA qa
  have ab := apply_b149F269 (odd_pathF269 hy hyo 1) sb hB h4 qb
  exact ⟨n,hd,first_sieveF269 hd hl hno htn aa,hh,hlin,qa,qb,aa,ab⟩

lemma tail_identityF269 {p q r t e g l : ℕ}
    (hq : q = 5*p+4) (hr : r+q+1 = q^2)
    (hpost : r*((p+1)*e+1+2) = (r+q)*((t+1)*l+1)+2*r+1)
    (ht : t*l = (p+1)*g+1) :
    r*t*e+5 = (r+q)*(t+1)*g+5*q*(t+1) := by
  have hr' := hr
  rw [hq] at hr'
  have hf : r+q = 5*(p+1)*(5*p+3) := by
    rw [hq]
    nlinarith only [hr']
  have hre : r*e = 5*(5*p+3)*((t+1)*l)+5 := by
    apply Nat.eq_of_mul_eq_mul_left (show 0 < p+1 by omega)
    have hh : (p+1)*(r*e) = (r+q)*((t+1)*l)+q+1 := by
      nlinarith only [hpost]
    rw [hh,hf,hq]
    ring
  calc
    _ = t*(r*e)+5 := by ring
    _ = 5*(5*p+3)*(t+1)*(t*l)+5*t+5 := by rw [hre]; ring
    _ = _ := by rw [ht,hf,hq]; ring

lemma direct_tailF269 {x p q r t z : ℕ} (hx : 1 < x)
    (hq : q = 5*p+4) (hr : r+q+1 = q^2)
    (hX : labelF269 x 4 = p) (Y : wordF269 (x+2) z p t q r)
    (hoff : (step^[5]) x+2 = (step^[5]) (x+2)) :
    ∃ e g : ℕ, (step^[4]) x = p*e ∧ (step^[1]) (x+2) = p*g ∧
      r*t*e+5 = (r+q)*(t+1)*g+5*q*(t+1) := by
  have hy : 1 < x+2 := by omega
  obtain ⟨_,Y1,Y2,Y3,Y4⟩ := Y
  obtain ⟨_,_,e,he,he'⟩ := dataF269 hx hX
  obtain ⟨_,_,g,hg,hg'⟩ := dataF269 hy Y1
  obtain ⟨_,_,l,hl,hl'⟩ := dataF269 hy Y2
  obtain ⟨_,_,j,hj,hj'⟩ := dataF269 hy Y3
  obtain ⟨_,_,w,hw,hw'⟩ := dataF269 hy Y4
  have hend : (p+1)*e+1+2 = (r+1)*w+1 := by rw [← he',hoff,hw']
  have hpost := same_pairF269 hr (hl'.symm.trans hj) (hw.symm.trans hj') hend
  exact ⟨e,g,he,hg,tail_identityF269 hq hr hpost (hl.symm.trans hg')⟩

lemma linear_liftF269 {R : Type*} [CommRing R] {v n t b c e g : R}
    (hN : 11*c = 15*b+n) (hH : t*n = 15*b+22)
    (hE : 0 = v*c+1) (hG : 0 = v*b+1)
    (hT : 11*t*e+5 = 15*(t+1)*g+20*(t+1)) :
    11*(88-15*n)*e+20*n = 15*(88-11*n)*g+20*(88-11*n) := by
  have hV : v*n = 4 := by
    linear_combination -v*hN - 11*hE + 15*hG
  have hM : 4*t*n = 88-15*n := by
    linear_combination 4*hH - 15*n*hG - 15*b*hV
  linear_combination 4*n*hT - (11*e-15*g-20)*hM

lemma direct_liftF269 {p q r t n v b c e g : ℕ}
    (hq : q = 5*p+4) (hr : r+q+1 = q^2)
    (hn : r*c = (r+q)*b+n)
    (htn : t*n = (r+q)*b+(r+q+(5*p+1)*q+3))
    (he : p*e = v*c+1) (hg : p*g = v*b+1)
    (htail : r*t*e+5 = (r+q)*(t+1)*g+5*q*(t+1)) :
    11*(88-15*(n : ZMod p))*e+20*(n : ZMod p) =
      15*(88-11*(n : ZMod p))*g+20*(88-11*(n : ZMod p)) := by
  have Q := congrArg (Nat.cast : ℕ → ZMod p) hq
  have R := congrArg (Nat.cast : ℕ → ZMod p) hr
  have N := congrArg (Nat.cast : ℕ → ZMod p) hn
  have H := congrArg (Nat.cast : ℕ → ZMod p) htn
  have E := congrArg (Nat.cast : ℕ → ZMod p) he
  have G := congrArg (Nat.cast : ℕ → ZMod p) hg
  have T := congrArg (Nat.cast : ℕ → ZMod p) htail
  push_cast at Q R N H E G T
  have hp0 : (p : ZMod p) = 0 := ZMod.natCast_self p
  have hq4 : (q : ZMod p) = 4 := by simpa [hp0] using Q
  rw [hq4] at R
  have hr11 : (r : ZMod p) = 11 := by linear_combination R
  rw [hr11,hq4] at N T
  rw [hr11,hq4,hp0] at H
  rw [hp0,zero_mul] at E G
  have nn : 11*(c : ZMod p) = 15*(b : ZMod p)+n := by linear_combination N
  have hh : (t : ZMod p)*n = 15*(b : ZMod p)+22 := by linear_combination H
  have tt : 11*(t : ZMod p)*e+5 =
      15*((t : ZMod p)+1)*g+20*((t : ZMod p)+1) := by
    linear_combination T
  exact linear_liftF269 nn hh E G tt

lemma lift19F269 {n e g : ZMod 29} (hn : n = 19) (he : e = 0)
    (h : 11*(88-15*n)*e+20*n = 15*(88-11*n)*g+20*(88-11*n)) :
    g = 11 := by
  rw [hn,he,mul_zero,zero_add,
    show (20 : ZMod 29)*19 = 3 by decide,
    show (15 : ZMod 29)*(88-11*19) = 12 by decide,
    show (20 : ZMod 29)*(88-11*19) = 16 by decide] at h
  have h12 : 12*g = 3-16 := by linear_combination -h
  calc
    _ = (17 : ZMod 29)*(12*g) := by
      rw [← mul_assoc,show (17 : ZMod 29)*12 = 1 by decide,one_mul]
    _ = 11 := by rw [h12]; decide

end OMA.S_oeis_a269304
