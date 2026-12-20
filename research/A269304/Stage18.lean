-- A269304 | Partial results only. The coalescence conjecture remains open.
-- Standalone snapshot. Check separately with the OMA statement module built.
-- AI-assisted Lean 4.33.1 proof, @6711335312. Apache-2.0.
import OMAStatements.S_oeis_a269304
import Mathlib
open OMA.S_oeis_a269304

namespace OMA.S_oeis_a269304

def P269 (n : ℕ) : ℕ := max 1 (n.primeFactors.sup id)
def c269 (n : ℕ) : ℕ := n / P269 n

def Join269 (a b : ℕ) : Prop :=
  ∃ i j : ℕ, (step^[i]) a = (step^[j]) b

def Full269 : Prop := ∀ a b : ℕ, 1 ≤ a → 1 ≤ b →
  ∃ i j : ℕ, ∀ k : ℕ, (step^[i+k]) a = (step^[j+k]) b

lemma refl269 (a : ℕ) : Join269 a a := ⟨0,0,rfl⟩

lemma symm269 {a b : ℕ} (h : Join269 a b) : Join269 b a := by
  obtain ⟨i,j,e⟩ := h
  exact ⟨j,i,e.symm⟩

lemma trans269 {a b d : ℕ} (h : Join269 a b) (g : Join269 b d) :
    Join269 a d := by
  obtain ⟨i,j,h⟩ := h
  obtain ⟨u,v,g⟩ := g
  refine ⟨u+i,j+v,?_⟩
  rw [Function.iterate_add_apply,Function.iterate_add_apply,h,← g]
  exact Function.Commute.iterate_iterate_self step _ _ _

lemma prime_le269 {r n : ℕ} (hn : 0 < n) (hr : r.Prime) (hd : r ∣ n) :
    r ≤ P269 n := by
  have hm := Nat.mem_primeFactors.mpr ⟨hr,hd,by omega⟩
  have hle : r ≤ n.primeFactors.sup id := Finset.le_sup (f := id) hm
  exact hle.trans (le_max_right _ _)

lemma factors269 {n : ℕ} (hn : 1 < n) :
    (P269 n).Prime ∧ P269 n*c269 n = n := by
  obtain ⟨p,hp,he⟩ := Finset.exists_mem_eq_sup n.primeFactors
    (Nat.nonempty_primeFactors.mpr hn) id
  change n.primeFactors.sup id = p at he
  have hpr := Nat.prime_of_mem_primeFactors hp
  change (max 1 (n.primeFactors.sup id)).Prime ∧
    max 1 (n.primeFactors.sup id)*(n/max 1 (n.primeFactors.sup id)) = n
  rw [he,max_eq_right hpr.one_le]
  exact ⟨hpr,Nat.mul_div_cancel' (Nat.dvd_of_mem_primeFactors hp)⟩

lemma two_factor269 {p k : ℕ} (hp : p.Prime) (hd : p ∣ (2 : ℕ)^k) :
    p = 2 := by
  induction k with
  | zero =>
    rw [pow_zero] at hd
    have := Nat.eq_one_of_dvd_one hd
    have := hp.two_le
    omega
  | succ k ih =>
    rw [pow_succ] at hd
    rcases hp.dvd_mul.mp hd with h | h
    · exact ih h
    · have := Nat.le_of_dvd (by decide : 0 < (2 : ℕ)) h
      have := hp.two_le
      omega

lemma eval269 {p d : ℕ} (hp : p.Prime) (hd : 0 < d)
    (hs : ∀ r : ℕ, r.Prime → r ∣ d → r ≤ p) :
    step (p*d) = (p+1)*d+1 := by
  have hn : 1 < p*d := by
    have h := Nat.mul_le_mul_left p (show 1 ≤ d by omega)
    rw [mul_one] at h
    have := hp.two_le
    omega
  obtain ⟨hr,hf⟩ := factors269 hn
  have hlo := prime_le269 (n := p*d) (by omega) hp ⟨d,rfl⟩
  have hdiv : P269 (p*d) ∣ p*d := ⟨_,hf.symm⟩
  have hhi : P269 (p*d) ≤ p := by
    rcases hr.dvd_mul.mp hdiv with h | h
    · exact Nat.le_of_dvd hp.pos h
    · exact hs _ hr h
  rw [le_antisymm hhi hlo] at hf
  have hc := Nat.eq_of_mul_eq_mul_left hp.pos hf
  change p*d+c269 (p*d)+1 = (p+1)*d+1
  rw [hc,add_mul,one_mul]

def Wide269 (K n : ℕ) : Prop :=
  ∃ a b : ℕ, K < a ∧ K < b ∧ n = a*b

lemma wide_gt269 {K n : ℕ} (h : Wide269 K n) : K < n := by
  obtain ⟨a,b,ha,hb,he⟩ := h
  have hl := Nat.mul_le_mul_left a (show 1 ≤ b by omega)
  rw [mul_one] at hl
  omega

lemma wide_mono269 {K L n : ℕ} (h : Wide269 L n) (hle : K ≤ L) :
    Wide269 K n := by
  obtain ⟨a,b,ha,hb,he⟩ := h
  exact ⟨a,b,by omega,by omega,he⟩

lemma wide_mul269 {K n b : ℕ} (h : Wide269 K n) (hb : 0 < b) :
    Wide269 K (n*b) := by
  obtain ⟨u,v,hu,hv,he⟩ := h
  have hl := Nat.mul_le_mul_left v (show 1 ≤ b by omega)
  rw [mul_one] at hl
  exact ⟨u,v*b,hu,by omega,by rw [he,mul_assoc]⟩

lemma wide_lmul269 {K n b : ℕ} (h : Wide269 K n) (hb : 0 < b) :
    Wide269 K (b*n) := by
  rw [mul_comm]
  exact wide_mul269 h hb

lemma wide_replace269 {K p d : ℕ} (hp : p.Prime)
    (h : Wide269 K (p*d)) : Wide269 K ((p+1)*d) := by
  obtain ⟨a,b,ha,hb,he⟩ := h
  have hd : p ∣ a*b := ⟨d,he.symm⟩
  rcases hp.dvd_mul.mp hd with hda | hdb
  · obtain ⟨u,hu⟩ := hda
    have he' : d = u*b := by
      apply Nat.eq_of_mul_eq_mul_left hp.pos
      rw [he,hu,mul_assoc]
    refine ⟨(p+1)*u,b,?_,hb,?_⟩
    · rw [add_mul,one_mul]
      omega
    · rw [he',mul_assoc]
  · obtain ⟨u,hu⟩ := hdb
    have he' : d = a*u := by
      apply Nat.eq_of_mul_eq_mul_left hp.pos
      calc
        p*d = a*b := he
        _ = p*(a*u) := by rw [hu]; ring
    refine ⟨a,(p+1)*u,ha,?_,?_⟩
    · rw [add_mul,one_mul]
      omega
    · rw [he']
      ring

lemma wide_of_large_cofactor269 {K n : ℕ}
    (hc : K+K*K*K+1 < c269 n) : Wide269 K n := by
  classical
  have hcn : c269 n ≤ n := Nat.div_le_self _ _
  have hn : 1 < n := by omega
  obtain ⟨hp,hf⟩ := factors269 hn
  by_cases hlarge : K < P269 n
  · exact ⟨P269 n,c269 n,hlarge,by omega,hf.symm⟩
  have hex : ∃ d : ℕ, K < d ∧ d ∣ n := ⟨n,by omega,dvd_refl _⟩
  let d := Nat.find hex
  have spec : K < d ∧ d ∣ n := Nat.find_spec hex
  obtain ⟨hdk,hdn⟩ := spec
  have hp2 := hp.two_le
  obtain ⟨r,hr,hrd⟩ := Nat.exists_prime_and_dvd (n := d) (by omega)
  have hrK := prime_le269 (n := n) (by omega) hr (dvd_trans hrd hdn)
  obtain ⟨u,hu⟩ := hrd
  have hu0 : 0 < u := by
    by_contra! hz
    rw [show u = 0 by omega,mul_zero] at hu
    omega
  have hmul := Nat.mul_le_mul_right u hr.two_le
  have hud : u < d := by omega
  have hsmall : u ≤ K := by
    by_contra! hgt
    have hdu : u ∣ d := ⟨r,hu.trans (Nat.mul_comm _ _)⟩
    exact Nat.find_min hex (show u < d from hud) ⟨hgt,dvd_trans hdu hdn⟩
  have hdle : d ≤ K*K := by
    rw [hu]
    exact Nat.mul_le_mul (by omega) hsmall
  obtain ⟨w,hw⟩ := hdn
  refine ⟨d,w,hdk,?_,hw⟩
  by_contra! hle
  have := Nat.mul_le_mul hdle hle
  omega

lemma wide_block269 (K L A : ℕ) :
    ∃ T : ℕ, A < T ∧ ∀ u r : ℕ, 0 < u → K < r → r ≤ L →
      Wide269 K (T*u+r) := by
  let T := L.factorial*(A+L*K+1)
  have hT : A+L*K+1 ≤ T := by
    have h := Nat.mul_le_mul_right (A+L*K+1)
      (show 1 ≤ L.factorial from Nat.factorial_pos _)
    rw [one_mul] at h
    exact h
  refine ⟨T,by omega,?_⟩
  intro u r hu hr hrl
  have hd : r ∣ T := dvd_mul_of_dvd_left
    (Nat.dvd_factorial (by omega) hrl) _
  obtain ⟨w,hw⟩ := dvd_add (dvd_mul_of_dvd_left hd u) (dvd_refl r)
  have htu := Nat.mul_le_mul_left T (show 1 ≤ u by omega)
  rw [mul_one] at htu
  refine ⟨r,w,hr,?_,hw⟩
  by_contra! hle
  have := Nat.mul_le_mul hrl hle
  omega

lemma orbit_wide269 (a K : ℕ) :
    ∃ i : ℕ, Wide269 K ((step^[i]) a) := by
  classical
  let x (i : ℕ) := (step^[i]) a
  let R := K+K*K*K+1
  obtain ⟨T,hT,hblock⟩ := wide_block269 K (K+R+1) a
  have hs (i : ℕ) : x (i+1) = x i+c269 (x i)+1 := by
    exact Function.iterate_succ_apply' _ _ _
  have lower (i : ℕ) : a+i ≤ x i := by
    induction i with
    | zero => exact le_rfl
    | succ i ih => rw [hs]; omega
  have hex : ∃ i : ℕ, T+K+1 ≤ x i :=
    ⟨T+K+1,by have := lower (T+K+1); omega⟩
  let i := Nat.find hex
  have hi : T+K+1 ≤ x i := Nat.find_spec hex
  have hi0 : i ≠ 0 := by
    intro he
    rw [he] at hi
    change T+K+1 ≤ a at hi
    omega
  obtain ⟨j,hj⟩ : ∃ j : ℕ, i = j+1 := ⟨i-1,by omega⟩
  have hprev : ¬ T+K+1 ≤ x j := Nat.find_min hex (show j < i by omega)
  have hstep : x i = x j+c269 (x j)+1 := by rw [hj,hs]
  change ∃ t : ℕ, Wide269 K (x t)
  by_cases hlarge : R < c269 (x j)
  · exact ⟨j,wide_of_large_cofactor269 hlarge⟩
  let r := x i-T
  have hr : K < r ∧ r ≤ K+R+1 := by unfold r; omega
  have he : x i = T*1+r := by unfold r; rw [mul_one]; omega
  refine ⟨i,?_⟩
  rw [he]
  exact hblock 1 r (by decide) hr.1 hr.2

def Bridge269 (K : ℕ) : Prop :=
  ∀ z : ℕ, 2 ∣ z → Wide269 K z → Join269 (z+1) (2*z)

lemma virtual269 {K p d : ℕ} (H : Bridge269 K) (hp : p.Prime)
    (hd : 0 < d) (hs : ∀ r : ℕ, r.Prime → r ∣ d → r ≤ p)
    (hw : Wide269 K (p*d)) (he : 2 ∣ (p+1)*d) :
    p*d ≤ 2*((p+1)*d) ∧ Wide269 K (2*((p+1)*d)) ∧
      Join269 (p*d) (2*((p+1)*d)) := by
  have hw' := wide_replace269 hp hw
  have hj : Join269 (p*d) ((p+1)*d+1) := ⟨1,0,eval269 hp hd hs⟩
  refine ⟨?_,wide_lmul269 hw' (by decide),trans269 hj (H _ he hw')⟩
  rw [add_mul,one_mul]
  omega

lemma lt_pow269 (n : ℕ) : n < (2 : ℕ)^n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ]; omega

lemma wide_pow269 {K i : ℕ} (h : 2*K ≤ i) : Wide269 K (2^i) := by
  have h1 := lt_pow269 K
  have h2 := lt_pow269 (i-K)
  refine ⟨2^K,2^(i-K),h1,by omega,?_⟩
  rw [← pow_add,show K+(i-K) = i by omega]

lemma prime_divides_two_power269 {r e : ℕ} (hr : r.Prime) (hd : r ∣ 2^e) : r = 2 :=
  (Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp (hr.dvd_of_dvd_pow hd)

lemma power_period_three269 {K i : ℕ} (H : Bridge269 K)
    (hi : 3*(K+1) ≤ i) : Join269 (2^i) (2^(i+3)) := by
  obtain ⟨j,hj⟩ : ∃ j : ℕ, i = j+2 := ⟨i-2,by omega⟩
  subst i
  have hw : Wide269 K (2^(j+2)) := wide_pow269 (by omega)
  have hw' : Wide269 K (2*2^(j+1)) := by
    rw [← pow_succ']
    exact hw
  have h2 : 2 ∣ (2+1)*2^(j+1) := by
    rw [pow_succ']
    exact dvd_mul_of_dvd_right ⟨2^j,rfl⟩ _
  obtain ⟨_,ha,hja⟩ := virtual269 H Nat.prime_two
    (show 0 < (2 : ℕ)^(j+1) from pow_pos (by decide) _)
    (fun r hr hd => (prime_divides_two_power269 hr hd).le) hw' h2
  have ea : 2*((2+1)*2^(j+1)) = 3*2^(j+2) := by
    rw [pow_succ (2 : ℕ) (j+1)]
    ring
  rw [ea] at ha hja
  have h3 : 2 ∣ (3+1)*2^(j+2) :=
    dvd_mul_of_dvd_left (by decide : 2 ∣ (3 : ℕ)+1) _
  obtain ⟨_,_,hjb⟩ := virtual269 H (by decide : Nat.Prime 3)
    (show 0 < (2 : ℕ)^(j+2) from pow_pos (by decide) _)
    (fun r hr hd => by rw [prime_divides_two_power269 hr hd]; decide) ha h3
  have eb : 2*((3+1)*2^(j+2)) = 2^(j+2+3) := by
    rw [pow_add (2 : ℕ) (j+2) 3]
    ring
  rw [eb] at hjb
  rw [← pow_succ' (2 : ℕ) (j+1)] at hja
  exact trans269 hja hjb

def root269 (n : ℕ) : ℕ :=
  if 2 ∣ n then n/2 else ((P269 n+1)/2)*c269 n

def shift269 (n : ℕ) : ℕ := if 2 ∣ n then 1 else 2

lemma odd_top269 {n : ℕ} (hn : 1 < n) (ho : ¬ 2 ∣ n) :
    2 ∣ P269 n+1 ∧ 0 < c269 n ∧ 2 < P269 n := by
  obtain ⟨hp,hf⟩ := factors269 hn
  have hnp : ¬ 2 ∣ P269 n := fun h =>
    ho (dvd_trans h (show P269 n ∣ n from ⟨_,hf.symm⟩))
  have hc : 0 < c269 n := by
    by_contra! hz
    rw [show c269 n = 0 by omega,mul_zero] at hf
    omega
  have := hp.two_le
  omega

lemma root_bounds269 {n : ℕ} (hn : 1 < n) :
    0 < root269 n ∧ root269 n < n := by
  unfold root269
  split
  · omega
  · rename_i ho
    obtain ⟨_,hc,hp⟩ := odd_top269 hn ho
    have hf := (factors269 hn).2
    have hlt := Nat.mul_lt_mul_of_pos_right
      (show (P269 n+1)/2 < P269 n by omega) hc
    exact ⟨Nat.mul_pos (by omega) hc,by omega⟩

def weight269 (n : ℕ) : ℕ :=
  if hn : 1 < n then shift269 n + weight269 (root269 n) else 0
termination_by n
decreasing_by exact (root_bounds269 hn).2

lemma weight_one269 : weight269 1 = 0 := by
  rw [weight269] <;> simp

lemma weight_step269 {n : ℕ} (hn : 1 < n) :
    weight269 n = shift269 n + weight269 (root269 n) := by
  rw [weight269]
  simp [hn]

lemma weight_even269 {n : ℕ} (hn : 0 < n) :
    weight269 (2*n) = 1+weight269 n := by
  have he : 2 ∣ 2*n := ⟨n,rfl⟩
  rw [weight_step269 (show 1 < 2*n by omega)]
  simp only [shift269,root269,if_pos he]
  rw [show 2*n/2 = n by omega]

lemma reduce_product269 {K a b i : ℕ} (H : Bridge269 K)
    (ha : 1 < a) (hb : 0 < b) (hm : P269 b ≤ P269 a)
    (hw : Wide269 K (2^i*(a*b))) :
    2^i*(a*b) ≤ 2^(i+shift269 a)*(root269 a*b) ∧
    Wide269 K (2^(i+shift269 a)*(root269 a*b)) ∧
    Join269 (2^i*(a*b)) (2^(i+shift269 a)*(root269 a*b)) := by
  by_cases he : 2 ∣ a
  · have eq : 2^(i+shift269 a)*(root269 a*b) = 2^i*(a*b) := by
      simp only [shift269,root269,if_pos he,pow_add,pow_one]
      calc
        2^i*2*(a/2*b) = 2^i*((2*(a/2))*b) := by ring
        _ = 2^i*(a*b) := by rw [Nat.mul_div_cancel' he]
    rw [eq]
    exact ⟨le_rfl,hw,refl269 _⟩
  obtain ⟨hp,hf⟩ := factors269 ha
  obtain ⟨heven,hc,hp2⟩ := odd_top269 ha he
  let d := 2^i*(c269 a*b)
  have hd : 0 < d := Nat.mul_pos (pow_pos (by decide) _) (Nat.mul_pos hc hb)
  have hca : c269 a ∣ a := ⟨P269 a,hf.symm.trans (Nat.mul_comm _ _)⟩
  have hs (r : ℕ) (hr : r.Prime) (h : r ∣ d) : r ≤ P269 a := by
    change r ∣ 2^i*(c269 a*b) at h
    rcases hr.dvd_mul.mp h with h | h
    · rw [prime_divides_two_power269 hr h]
      omega
    · rcases hr.dvd_mul.mp h with h | h
      · exact prime_le269 (by omega) hr (dvd_trans h hca)
      · exact (prime_le269 hb hr h).trans hm
  have hx : 2^i*(a*b) = P269 a*d := by
    unfold d
    calc
      2^i*(a*b) = 2^i*((P269 a*c269 a)*b) := by rw [hf]
      _ = P269 a*(2^i*(c269 a*b)) := by ring
  have hz : 2^(i+shift269 a)*(root269 a*b) = 2*((P269 a+1)*d) := by
    simp only [shift269,root269,if_neg he,pow_add]
    calc
      2^i*2^2*((P269 a+1)/2*c269 a*b) =
          2*((2*((P269 a+1)/2))*d) := by unfold d; ring
      _ = 2*((P269 a+1)*d) := by rw [Nat.mul_div_cancel' heven]
  rw [hx] at hw
  rw [hx,hz]
  exact virtual269 H hp hd hs hw (dvd_mul_of_dvd_left heven _)

lemma normalize_product269 {K : ℕ} (H : Bridge269 K) :
    ∀ a b i : ℕ, 0 < a → 0 < b → Wide269 K (2^i*(a*b)) →
      2^i*(a*b) ≤ 2^(i+(weight269 a+weight269 b)) ∧
      Join269 (2^i*(a*b)) (2^(i+(weight269 a+weight269 b))) := by
  have aux (d : ℕ) : ∀ a b i : ℕ, a+b ≤ d → 0 < a → 0 < b →
      Wide269 K (2^i*(a*b)) →
      2^i*(a*b) ≤ 2^(i+(weight269 a+weight269 b)) ∧
      Join269 (2^i*(a*b)) (2^(i+(weight269 a+weight269 b))) := by
    induction d with
    | zero =>
      intro a b i hab ha hb
      omega
    | succ d ih =>
      intro a b i hab ha hb hw
      have advance (x y : ℕ) (hx : 1 < x) (hy : 0 < y)
          (hxy : x+y ≤ d+1) (hm : P269 y ≤ P269 x)
          (hwide : Wide269 K (2^i*(x*y))) :
          2^i*(x*y) ≤ 2^(i+(weight269 x+weight269 y)) ∧
          Join269 (2^i*(x*y)) (2^(i+(weight269 x+weight269 y))) := by
        obtain ⟨hle,hw',hj⟩ := reduce_product269 H hx hy hm hwide
        obtain ⟨hr0,hrlt⟩ := root_bounds269 hx
        obtain ⟨hle',hj'⟩ := ih (root269 x) y (i+shift269 x)
          (by omega) hr0 hy hw'
        have he : i+(weight269 x+weight269 y) =
            i+shift269 x+(weight269 (root269 x)+weight269 y) := by
          rw [weight_step269 hx]
          omega
        rw [he]
        exact ⟨hle.trans hle',trans269 hj hj'⟩
      by_cases hboth : a = 1 ∧ b = 1
      · obtain ⟨rfl,rfl⟩ := hboth
        simp only [one_mul,mul_one,weight_one269,add_zero,zero_add]
        exact ⟨le_rfl,refl269 _⟩
      rcases le_total (P269 b) (P269 a) with hle | hle
      · have ha1 : 1 < a := by
          by_contra! hsmall
          have ha' : a = 1 := by omega
          have hb' : 1 < b := by omega
          have hpb := (factors269 hb').1.two_le
          rw [ha',show P269 1 = 1 by simp [P269]] at hle
          omega
        exact advance a b ha1 hb hab hle hw
      · have hb1 : 1 < b := by
          by_contra! hsmall
          have hb' : b = 1 := by omega
          have ha' : 1 < a := by omega
          have hpa := (factors269 ha').1.two_le
          rw [hb',show P269 1 = 1 by simp [P269]] at hle
          omega
        have hw' : Wide269 K (2^i*(b*a)) := by rw [mul_comm b a]; exact hw
        have h := advance b a hb1 ha (by omega) hle hw'
        rw [mul_comm b a,add_comm (weight269 b) (weight269 a)] at h
        exact h
  intro a b i ha hb hw
  exact aux (a+b) a b i le_rfl ha hb hw

def anchor269 (K u : ℕ) : ℕ := 2^(3*(K+1)+u)

lemma power_anchor269 {K e : ℕ} (H : Bridge269 K) (he : 3*(K+1) ≤ e) :
    Join269 (2^e) (anchor269 K (e%3)) := by
  have jump (u j : ℕ) :
      Join269 (2^(3*(K+1)+u+3*j)) (anchor269 K u) := by
    induction j with
    | zero =>
      simp only [mul_zero,add_zero,anchor269]
      exact refl269 _
    | succ j ih =>
      have hs := power_period_three269 H
        (show 3*(K+1) ≤ 3*(K+1)+u+3*j by omega)
      rw [show 3*(K+1)+u+3*(j+1) = 3*(K+1)+u+3*j+3 by omega]
      exact trans269 (symm269 hs) ih
  let j := (e-3*(K+1))/3
  have h := jump (e%3) j
  have eq : 3*(K+1)+e%3+3*j = e := by unfold j; omega
  rw [eq] at h
  exact h

lemma tagged269 {K : ℕ} (H : Bridge269 K) (i : ℕ) {a b : ℕ}
    (ha : Wide269 (2^(3*(K+1))) a) (hb : 0 < b) :
    Join269 (2^i*(a*b)) (anchor269 K ((i+(weight269 a+weight269 b))%3)) := by
  have hbk := lt_pow269 (3*(K+1))
  have hax := wide_gt269 ha
  have hw := wide_lmul269 (wide_mul269 ha hb)
    (show 0 < (2 : ℕ)^i from pow_pos (by decide) _)
  have hx := wide_gt269 hw
  have hw' := wide_mono269 hw (show K ≤ 2^(3*(K+1)) by omega)
  obtain ⟨hle,hj⟩ := normalize_product269 H a b i (by omega) hb hw'
  have he : 3*(K+1) ≤ i+(weight269 a+weight269 b) := by
    by_contra! hlt
    have hpow := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hlt.le
    omega
  exact trans269 hj (power_anchor269 H he)

lemma isolated269 (A : ℕ → ℕ)
    (h : ¬ ∀ u < 3, Join269 (A u) (A 0)) :
    ∃ t < 3, ∀ u < 3, Join269 (A u) (A t) → u = t := by
  by_cases h1 : Join269 (A 1) (A 0)
  · have h2 : ¬ Join269 (A 2) (A 0) := by
      intro h2
      apply h
      intro u hu
      rcases (show u = 0 ∨ u = 1 ∨ u = 2 by omega) with e | e | e
      · subst u; exact refl269 _
      · subst u; exact h1
      · subst u; exact h2
    refine ⟨2,by decide,?_⟩
    intro u hu hj
    by_contra hne
    have hu0 : Join269 (A u) (A 0) := by
      rcases (show u = 0 ∨ u = 1 by omega) with e | e
      · subst u; exact refl269 _
      · subst u; exact h1
    exact h2 (trans269 (symm269 hj) hu0)
  by_cases h2 : Join269 (A 2) (A 0)
  · refine ⟨1,by decide,?_⟩
    intro u hu hj
    by_contra hne
    have hu0 : Join269 (A u) (A 0) := by
      rcases (show u = 0 ∨ u = 2 by omega) with e | e
      · subst u; exact refl269 _
      · subst u; exact h2
    exact h1 (trans269 (symm269 hj) hu0)
  · refine ⟨0,by decide,?_⟩
    intro u hu hj
    by_contra hne
    rcases (show u = 1 ∨ u = 2 by omega) with e | e
    · subst u; exact h1 hj
    · subst u; exact h2 hj

def rank269 (t a b : ℕ) : ℕ :=
  if t = 0 then
    if a = 0 then (if b = 0 then 0 else 2)
    else if a = 1 then (if b = 2 then 1 else 0)
    else if b = 0 then 1 else if b = 1 then 0 else 2
  else if t = 1 then
    if a = 0 then (if b = 1 then 1 else 2)
    else if a = 1 then (if b = 0 then 1 else 3)
    else if b = 2 then 0 else 2
  else
    if a = 0 then (if b = 0 then 2 else if b = 1 then 4 else 0)
    else if a = 1 then (if b = 0 then 4 else if b = 1 then 2 else 3)
    else if b = 1 then 1 else 3

lemma rank_bound269 : ∀ t a b : Fin 3,
    rank269 t.val a.val b.val < 5 := by decide

lemma rank_drop269 : ∀ t a b c : Fin 3,
    (c.val = t.val ↔ (a.val+2)%3 = t.val) →
    ((2*c.val)%3 = t.val ↔ (a.val+b.val)%3 = t.val) →
    rank269 t.val ((a.val+1)%3) c.val < rank269 t.val a.val b.val ∨
    rank269 t.val c.val ((b.val+1)%3) < rank269 t.val a.val b.val := by
  decide

lemma no_binary_descent269 (D : ℕ) (s : ℕ → ℕ)
    (bound : ∀ n, s n < 5)
    (drop : ∀ n, Wide269 D n → Wide269 D (2*n+1) →
      s (2*n) < s n ∨ s (2*n+1) < s n) : False := by
  let L := 2^5*(D+2)
  obtain ⟨T,_,hblock⟩ := wide_block269 D L 0
  have aux (d : ℕ) : ∀ u r : ℕ, 0 < u → D < r → 2^d*(r+1) ≤ L →
      d ≤ s (T*u+r) := by
    induction d with
    | zero =>
      intro u r hu hr hl
      exact Nat.zero_le _
    | succ d ih =>
      intro u r hu hr hl
      have h1 : 2^d*(2*r+1+1) ≤ L := by
        calc
          2^d*(2*r+1+1) = 2^(d+1)*(r+1) := by rw [pow_succ]; ring
          _ ≤ L := hl
      have h0 : 2^d*(2*r+1) ≤ L :=
        (Nat.mul_le_mul_left _ (show 2*r+1 ≤ 2*r+1+1 by omega)).trans h1
      have hpow : 1 ≤ (2 : ℕ)^d := pow_pos (by decide : 0 < (2 : ℕ)) d
      have hlower := Nat.mul_le_mul_right (2*r+1) hpow
      rw [one_mul] at hlower
      have hw := hblock u r hu hr (by omega)
      have hw' := hblock (2*u) (2*r+1) (by omega) (by omega) (by omega)
      have e0 : 2*(T*u+r) = T*(2*u)+2*r := by ring
      have e1 : 2*(T*u+r)+1 = T*(2*u)+(2*r+1) := by ring
      have hnext := drop (T*u+r) hw (by rw [e1]; exact hw')
      rw [e0,show T*(2*u)+2*r+1 = T*(2*u)+(2*r+1) by omega] at hnext
      have hi0 := ih (2*u) (2*r) (by omega) (by omega) h0
      have hi1 := ih (2*u) (2*r+1) (by omega) (by omega) h1
      omega
  have h := aux 5 1 (D+1) (by decide) (by omega)
    (show 2^5*(D+1+1) ≤ L by unfold L; exact le_rfl)
  exact (bound _).not_ge h

lemma collapse_anchors269 {K : ℕ} (H : Bridge269 K) :
    ∀ u < 3, Join269 (anchor269 K u) (anchor269 K 0) := by
  classical
  by_contra bad
  obtain ⟨t,ht,isolated⟩ := isolated269 (anchor269 K) bad
  let D := (2 : ℕ)^(3*(K+1))
  let w (n : ℕ) := weight269 n % 3
  let s (n : ℕ) := rank269 t (w n) (w (n+1))
  have hD : K ≤ D := by
    have := lt_pow269 (3*(K+1))
    unfold D
    omega
  have hw (n : ℕ) : w n < 3 := Nat.mod_lt _ (by decide)
  have bound (n : ℕ) : s n < 5 :=
    rank_bound269 ⟨t,ht⟩ ⟨w n,hw n⟩ ⟨w (n+1),hw (n+1)⟩
  have compare {x y e g : ℕ}
      (he : Join269 x (anchor269 K (e%3)))
      (hg : Join269 y (anchor269 K (g%3))) (hj : Join269 x y) :
      (e%3 = t ↔ g%3 = t) := by
    have h := trans269 (symm269 he) (trans269 hj hg)
    constructor
    · intro ht'
      rw [ht'] at h
      exact isolated _ (Nat.mod_lt _ (by decide)) (symm269 h)
    · intro ht'
      rw [ht'] at h
      exact isolated _ (Nat.mod_lt _ (by decide)) h
  have double (n : ℕ) (hn : 0 < n) : w (2*n) = (w n+1)%3 := by
    unfold w
    rw [weight_even269 hn]
    omega
  apply no_binary_descent269 D s bound
  intro n hn hy
  have hn0 : 0 < n := by have := wide_gt269 hn; omega
  have hy0 : 0 < 2*n+1 := by omega
  have h2n : Wide269 K (2*n) := wide_lmul269 (wide_mono269 hn hD) (by decide)
  have hj1 : Join269 (2*n+1) (4*n) := by
    have h := H (2*n) ⟨n,rfl⟩ h2n
    rw [show 2*(2*n) = 4*n by ring] at h
    exact h
  have hw4 : Wide269 K (4*(n*(n+1))) :=
    wide_lmul269 (wide_mul269 (wide_mono269 hn hD) (by omega)) (by decide)
  have hj2 : Join269 ((2*n+1)*(2*n+1)) (2^3*(n*(n+1))) := by
    have h := H (4*(n*(n+1))) ⟨2*(n*(n+1)),by ring⟩ hw4
    rw [show (2*n+1)*(2*n+1) = 4*(n*(n+1))+1 by ring,
        show (2 : ℕ)^3*(n*(n+1)) = 2*(4*(n*(n+1))) by ring]
    exact h
  have ty := tagged269 H 0 hy (show 0 < (1 : ℕ) by decide)
  have tn := tagged269 H 2 hn (show 0 < (1 : ℕ) by decide)
  simp only [pow_zero,one_mul,mul_one,weight_one269,add_zero,zero_add] at ty tn
  have hfirst := compare ty tn hj1
  have tyy := tagged269 H 0 hy hy0
  have tnn := tagged269 H 3 hn (show 0 < n+1 by omega)
  simp only [pow_zero,one_mul,zero_add] at tyy
  have hsecond := compare tyy tnn hj2
  have e1 : w (2*n+1) = t ↔ (w n+2)%3 = t := by
    unfold w
    omega
  have e2 : (2*w (2*n+1))%3 = t ↔ (w n+w (n+1))%3 = t := by
    unfold w
    omega
  have hdrop := rank_drop269 ⟨t,ht⟩ ⟨w n,hw n⟩
    ⟨w (n+1),hw (n+1)⟩ ⟨w (2*n+1),hw (2*n+1)⟩ e1 e2
  change rank269 t (w (2*n)) (w (2*n+1)) < rank269 t (w n) (w (n+1)) ∨
    rank269 t (w (2*n+1)) (w (2*n+1+1)) < rank269 t (w n) (w (n+1))
  rw [double n hn0,show 2*n+1+1 = 2*(n+1) by omega,double (n+1) (by omega)]
  exact hdrop

theorem bridge_iff269 : Full269 ↔ ∃ K : ℕ, Bridge269 K := by
  constructor
  · intro h
    refine ⟨0,?_⟩
    intro z he hw
    have hz := wide_gt269 hw
    obtain ⟨i,j,hij⟩ := h (z+1) (2*z) (by omega) (by omega)
    exact ⟨i,j,hij 0⟩
  · rintro ⟨K,H⟩
    have good (a : ℕ) : Join269 a (anchor269 K 0) := by
      obtain ⟨i,hi⟩ := orbit_wide269 a (2^(3*(K+1)))
      have ht := tagged269 H 0 hi (show 0 < (1 : ℕ) by decide)
      simp only [pow_zero,one_mul,mul_one,weight_one269,add_zero,zero_add] at ht
      have hc := collapse_anchors269 H
        (weight269 ((step^[i]) a)%3) (Nat.mod_lt _ (by decide))
      exact trans269 (show Join269 a ((step^[i]) a) from ⟨i,0,rfl⟩)
        (trans269 ht hc)
    intro a b _ _
    obtain ⟨i,j,hij⟩ := trans269 (good a) (symm269 (good b))
    refine ⟨i,j,fun k => ?_⟩
    rw [Nat.add_comm i k,Nat.add_comm j k,
      Function.iterate_add_apply step k i,Function.iterate_add_apply step k j,hij]

end OMA.S_oeis_a269304
