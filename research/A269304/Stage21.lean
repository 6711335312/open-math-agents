-- A269304 | Partial results only. The coalescence conjecture remains open.
-- Standalone snapshot. Check separately with the OMA statement module built.
-- AI-assisted Lean 4.33.1 proof, @6711335312. Apache-2.0.
import OMAStatements.S_oeis_a269304
import Mathlib
open OMA.S_oeis_a269304

namespace OMA.S_oeis_a269304

def topA269 (n : ℕ) : ℕ := max 1 (n.primeFactors.sup id)

def coA269 (n : ℕ) : ℕ := n / topA269 n

def blockA269 (y k : ℕ) : ℕ :=
  ∏ i ∈ Finset.range k, coA269 ((step^[i]) y)

lemma stepA269 (n : ℕ) : step n = n + coA269 n + 1 := rfl

lemma factorA269 {n : ℕ} (hn : 1 < n) :
    (topA269 n).Prime ∧ topA269 n * coA269 n = n := by
  obtain ⟨p,hp,he⟩ := Finset.exists_mem_eq_sup n.primeFactors
    (Nat.nonempty_primeFactors.mpr hn) id
  change n.primeFactors.sup id = p at he
  have h := Nat.prime_of_mem_primeFactors hp
  unfold coA269 topA269
  rw [he,max_eq_right h.one_le]
  exact ⟨h,Nat.mul_div_cancel' (Nat.dvd_of_mem_primeFactors hp)⟩

lemma lowerA269 (y k : ℕ) : y+k ≤ (step^[k]) y := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply',stepA269]
    omega

lemma block_succA269 (y k : ℕ) :
    blockA269 y (k+1) = blockA269 y k * coA269 ((step^[k]) y) := by
  unfold blockA269
  rw [Finset.prod_range_succ]

lemma prime_multiplierA269 {k A B q : ℕ}
    (ha : 0 < A) (hab : A ≤ B) (hs : 0 < k → A < B)
    (hq : q.Prime)
    (prev : ∀ p : ℕ, p.Prime → p ∣ A →
      (p+1)*A ≤ p*B ∧ (2 ≤ k → (p+1)*A < p*B)) :
    ∀ p : ℕ, p.Prime → p ∣ q*A →
      (p+1)*(q*A) ≤ p*((q+1)*B) ∧
      (2 ≤ k+1 → (p+1)*(q*A) < p*((q+1)*B)) := by
  intro p hp hd
  rcases hp.dvd_mul.mp hd with h|h
  · have ep : p = q := by
      have := hq.eq_one_or_self_of_dvd p h
      have := hp.two_le
      omega
    subst p
    have ht : 0 < (q+1)*q := Nat.mul_pos (by omega) hq.pos
    have e1 : (q+1)*(q*A) = ((q+1)*q)*A := by ring
    have e2 : q*((q+1)*B) = ((q+1)*q)*B := by ring
    rw [e1,e2]
    exact ⟨Nat.mul_le_mul_left _ hab,
      fun h2 => Nat.mul_lt_mul_of_pos_left (hs (by omega)) ht⟩
  · have hprev := (prev p hp h).1
    have hb : 0 < p*B := Nat.mul_pos hp.pos (by omega)
    have hlt : (p+1)*(q*A) < p*((q+1)*B) := by
      calc
        (p+1)*(q*A) = q*((p+1)*A) := by ring
        _ ≤ q*(p*B) := Nat.mul_le_mul_left _ hprev
        _ < (q+1)*(p*B) := Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self q) hb
        _ = p*((q+1)*B) := by ring
    exact ⟨hlt.le,fun _ => hlt⟩

lemma block_coefficientsA269 (y k : ℕ) (hy : 1 < y) :
    ∃ A B C : ℕ, 0 < A ∧ A ≤ B ∧ (0 < k → A < B) ∧
      A*((step^[k]) y) = B*y+C ∧ C ≤ k*B ∧
      B*blockA269 y k ≤ ((step^[k]) y)^k ∧
      ∀ p : ℕ, p.Prime → p ∣ A →
        (p+1)*A ≤ p*B ∧ (2 ≤ k → (p+1)*A < p*B) := by
  induction k with
  | zero =>
    refine ⟨1,1,0,by decide,le_rfl,by omega,by simp,by simp,
      by simp [blockA269],?_⟩
    intro p hp hd
    have := Nat.eq_one_of_dvd_one hd
    have := hp.two_le
    omega
  | succ k ih =>
    obtain ⟨A,B,C,ha,hab,hs,he,hc,hm,hprev⟩ := ih
    let z := (step^[k]) y
    let q := topA269 z
    have hz : 1 < z := by
      have := lowerA269 y k
      unfold z
      omega
    have hq : q.Prime := (factorA269 hz).1
    have hf : q*coA269 z = z := (factorA269 hz).2
    have hform : q*step z = (q+1)*z+q := by
      rw [stepA269,mul_add,mul_add,hf,mul_one,add_mul,one_mul]
    have hco : (q+1)*coA269 z ≤ step z := by
      rw [add_mul,one_mul,hf,stepA269]
      omega
    have hnext : q*A < (q+1)*B := by
      exact (Nat.mul_le_mul_left q hab).trans_lt
        (Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self q) (by omega))
    change A*z = B*y+C at he
    change B*blockA269 y k ≤ z^k at hm
    refine ⟨q*A,(q+1)*B,(q+1)*C+q*A,Nat.mul_pos hq.pos ha,
      hnext.le,fun _ => hnext,?_,?_,?_,?_⟩
    · rw [Function.iterate_succ_apply']
      change (q*A)*step z = (q+1)*B*y+((q+1)*C+q*A)
      calc
        (q*A)*step z = A*(q*step z) := by ring
        _ = (q+1)*(A*z)+q*A := by rw [hform]; ring
        _ = (q+1)*B*y+((q+1)*C+q*A) := by rw [he]; ring
    · calc
        (q+1)*C+q*A ≤ (q+1)*(k*B)+(q+1)*B :=
          Nat.add_le_add (Nat.mul_le_mul_left _ hc) hnext.le
        _ = (k+1)*((q+1)*B) := by ring
    · rw [block_succA269,Function.iterate_succ_apply']
      change (q+1)*B*(blockA269 y k*coA269 z) ≤ (step z)^(k+1)
      have hzs : z ≤ step z := by rw [stepA269]; omega
      calc
        (q+1)*B*(blockA269 y k*coA269 z) =
            (B*blockA269 y k)*((q+1)*coA269 z) := by ring
        _ ≤ z^k*step z := Nat.mul_le_mul hm hco
        _ ≤ (step z)^k*step z := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hzs k)
        _ = (step z)^(k+1) := (pow_succ _ _).symm
    · exact prime_multiplierA269 ha hab hs hq hprev

lemma distinct_multiplierA269 {A B k p : ℕ} (hp : p.Prime) (hk : 2 ≤ k)
    (hdiv : p ∣ A → (p+1)*A ≤ p*B ∧ (2 ≤ k → (p+1)*A < p*B)) :
    A*(p+1) ≠ B*p := by
  intro he
  have he' : (p+1)*A = p*B := by rw [mul_comm (p+1),he,mul_comm B p]
  have hd : p ∣ (p+1)*A := ⟨B,he'⟩
  rcases hp.dvd_mul.mp hd with hd|hd
  · have h := Nat.dvd_sub hd (dvd_refl p)
    rw [Nat.add_sub_cancel_left] at h
    have := Nat.eq_one_of_dvd_one h
    have := hp.two_le
    omega
  · exact ((hdiv hd).2 hk).ne he'

lemma affine_gapA269 {A B C p c x y w z k D : ℕ}
    (hk : 1 ≤ k) (hab : A ≤ B) (hc : C ≤ k*B)
    (he : A*z = B*y+C) (hx : p*c = x) (hw : (p+1)*c+1 = w)
    (hne : A*(p+1) ≠ B*p)
    (h0 : x ≤ y+D ∧ y ≤ x+D) (h1 : w ≤ z+D ∧ z ≤ w+D) :
    c ≤ (2*D+k)*B := by
  have u : (A*(p+1))*c+A = A*w := by
    rw [mul_assoc,← hw,mul_add,mul_one]
  have v : (B*p)*c = B*x := by rw [mul_assoc,hx]
  have d0 := Nat.mul_le_mul_left B h0.1
  have d1 := Nat.mul_le_mul_left B h0.2
  have d2 := Nat.mul_le_mul_left A h1.1
  have d3 := Nat.mul_le_mul_left A h1.2
  rw [mul_add] at d0 d1 d2 d3
  have dab := Nat.mul_le_mul_right D hab
  have hkb := Nat.mul_le_mul_right B hk
  rw [one_mul] at hkb
  rw [show (2*D+k)*B = 2*(B*D)+k*B by ring]
  rcases lt_or_gt_of_ne hne with h|h
  · have hm := Nat.mul_le_mul_right c (show A*(p+1)+1 ≤ B*p by omega)
    rw [add_mul,one_mul] at hm
    omega
  · have hm := Nat.mul_le_mul_right c (show B*p+1 ≤ A*(p+1) by omega)
    rw [add_mul,one_mul] at hm
    omega

theorem block_productA269 {x y k D : ℕ} (hx : 1 < x) (hy : 1 < y)
    (hk : 2 ≤ k) (h0 : x ≤ y+D ∧ y ≤ x+D)
    (h1 : step x ≤ (step^[k]) y+D ∧ (step^[k]) y ≤ step x+D) :
    coA269 x * blockA269 y k ≤ (2*D+k)*((step^[k]) y)^k := by
  obtain ⟨pprime,pfac⟩ := factorA269 hx
  obtain ⟨A,B,C,_,hab,_,he,hc,hm,hdiv⟩ := block_coefficientsA269 y k hy
  have hne := distinct_multiplierA269 pprime hk (hdiv _ pprime)
  have hw : (topA269 x+1)*coA269 x+1 = step x := by
    rw [add_mul,one_mul,pfac,stepA269]
  have hgap := affine_gapA269 (show 1 ≤ k by omega) hab hc he pfac hw hne h0 h1
  calc
    coA269 x * blockA269 y k ≤ (2*D+k)*B*blockA269 y k :=
      Nat.mul_le_mul_right _ hgap
    _ = (2*D+k)*(B*blockA269 y k) := by ring
    _ ≤ (2*D+k)*((step^[k]) y)^k := Nat.mul_le_mul_left _ hm

theorem two_gap_energyA269 {x y D L : ℕ} (hx : 1 < x) (hy : 1 < y)
    (h0 : x ≤ y+D ∧ y ≤ x+D)
    (h1 : step x ≤ step (step y)+D ∧ step (step y) ≤ step x+D)
    (hl : 2*D+1 ≤ L) (hd : L ≤ coA269 y) (hr : L ≤ coA269 (step y)) :
    L*(coA269 x)^2 ≤ 4*(2*D+2)*(step (step y))^2 := by
  have hm : blockA269 y 2 = coA269 y * coA269 (step y) := by
    rw [block_succA269,block_succA269]
    have hz : blockA269 y 0 = 1 := by simp [blockA269]
    rw [hz,one_mul]
    rfl
  have hb := block_productA269 (k := 2) hx hy le_rfl h0 h1
  rw [hm] at hb
  change coA269 x * (coA269 y * coA269 (step y)) ≤
    (2*D+2)*(step (step y))^2 at hb
  have hcx : coA269 x ≤ 2*(coA269 y+coA269 (step y)) := by
    have ex := stepA269 x
    have ey := stepA269 y
    have ez := stepA269 (step y)
    omega
  have hleft := Nat.mul_le_mul_right (coA269 (step y)) hd
  have hright := Nat.mul_le_mul_right (coA269 y) hr
  rw [mul_comm (coA269 (step y)) (coA269 y)] at hright
  have hscale : L*coA269 x ≤ 4*(coA269 y*coA269 (step y)) := by
    have h := Nat.mul_le_mul_left L hcx
    rw [show L*(2*(coA269 y+coA269 (step y))) =
      2*(L*coA269 y+L*coA269 (step y)) by ring] at h
    omega
  calc
    L*(coA269 x)^2 = (L*coA269 x)*coA269 x := by ring
    _ ≤ (4*(coA269 y*coA269 (step y)))*coA269 x :=
      Nat.mul_le_mul_right _ hscale
    _ = 4*(coA269 x*(coA269 y*coA269 (step y))) := by ring
    _ ≤ 4*((2*D+2)*(step (step y))^2) := Nat.mul_le_mul_left _ hb
    _ = 4*(2*D+2)*(step (step y))^2 := by ring

def splitSystemA269 (p q t c d r a b : ℤ) : Prop :=
  let K := 1+a-b
  c = d+r+K ∧
  (t-p)*r = (p+1)*(d+K)+b ∧
  (q-p)*d = p*(r+K)+a ∧
  (t*(q-p)-p*(q+1))*d = t*(p*K+a)+p ∧
  (d+K)*d*q = (t-p)*r^2+((t-p-1)*(d+K)-b)*r-(d+K)*(d+1) ∧
  (r+K)*r*t = (q-p)*d^2+((q-p+1)*(r+K)-a)*d+(r+K) ∧
  d ∣ (t-p)*r^2+((t-p-1)*K-b)*r-K ∧
  r ∣ (q-p)*d^2+((q-p+1)*K-a)*d+K

lemma split_algebraA269 {p q t c d r a b : ℤ}
    (ec : c = d+r+(1+a-b)) (ef : q*d = p*c+a) (eg : t*r = q*d+d+1) :
    splitSystemA269 p q t c d r a b := by
  let K : ℤ := 1+a-b
  change c = d+r+K at ec
  have eR : (t-p)*r = (p+1)*(d+K)+b := by
    rw [sub_mul,eg,ef,ec]
    unfold K
    ring
  have eL : (q-p)*d = p*(r+K)+a := by
    rw [sub_mul,ef,ec]
    ring
  have det : (t*(q-p)-p*(q+1))*d = t*(p*K+a)+p := by
    calc
      (t*(q-p)-p*(q+1))*d = t*((q-p)*d)-p*(q*d+d) := by ring
      _ = t*(p*(r+K)+a)+p-p*(t*r) := by rw [eL,eg]; ring
      _ = t*(p*K+a)+p := by ring
  have sq1 : (d+K)*d*q =
      (t-p)*r^2+((t-p-1)*(d+K)-b)*r-(d+K)*(d+1) := by
    calc
      (d+K)*d*q = (d+K)*(q*d) := by ring
      _ = ((t-p)*r)*(r+(d+K))-((d+K)+b)*r-(d+K)*(d+1) := by
        rw [eR,ef,ec]
        unfold K
        ring
      _ = _ := by ring
  have sq2 : (r+K)*r*t =
      (q-p)*d^2+((q-p+1)*(r+K)-a)*d+(r+K) := by
    calc
      (r+K)*r*t = (r+K)*(t*r) := by ring
      _ = ((q-p)*d)*(d+r+K)+(r+K-a)*d+(r+K) := by
        rw [eg,ef,ec,eL]
        ring
      _ = _ := by ring
  have div1 : d ∣ (t-p)*r^2+((t-p-1)*K-b)*r-K := by
    refine ⟨(d+K)*q+(d+K+1)-(t-p-1)*r,?_⟩
    calc
      (t-p)*r^2+((t-p-1)*K-b)*r-K =
          ((t-p)*r^2+((t-p-1)*(d+K)-b)*r-(d+K)*(d+1))+
            d*(d+K+1-(t-p-1)*r) := by ring
      _ = _ := by rw [← sq1]; ring
  have div2 : r ∣ (q-p)*d^2+((q-p+1)*K-a)*d+K := by
    refine ⟨(r+K)*t-((q-p+1)*d+1),?_⟩
    calc
      (q-p)*d^2+((q-p+1)*K-a)*d+K =
          ((q-p)*d^2+((q-p+1)*(r+K)-a)*d+(r+K))-
            r*((q-p+1)*d+1) := by ring
      _ = _ := by rw [← sq2]; ring
  exact ⟨ec,eR,eL,det,sq1,sq2,div1,div2⟩

theorem actual_splitA269 {x y : ℕ} (hx : 1 < x) (hy : 1 < y)
    (a b : ℤ) (ha : (y : ℤ) = (x : ℤ)+a)
    (hb : (step (step y) : ℤ) = (step x : ℤ)+b) :
    splitSystemA269 (topA269 x) (topA269 y) (topA269 (step y))
      (coA269 x) (coA269 y) (coA269 (step y)) a b := by
  have hz : 1 < step y := by rw [stepA269]; omega
  have fx : (topA269 x : ℤ)*(coA269 x : ℤ) = (x : ℤ) := by
    exact_mod_cast (factorA269 hx).2
  have fy : (topA269 y : ℤ)*(coA269 y : ℤ) = (y : ℤ) := by
    exact_mod_cast (factorA269 hy).2
  have fz : (topA269 (step y) : ℤ)*(coA269 (step y) : ℤ) = (step y : ℤ) := by
    exact_mod_cast (factorA269 hz).2
  apply split_algebraA269
  · have e1 := stepA269 x
    have e2 := stepA269 y
    have e3 := stepA269 (step y)
    omega
  · rw [fy,fx,ha]
  · rw [fz,fy]
    exact_mod_cast stepA269 y

def shortRunA269 (Y k x : ℕ) : Prop :=
  ∀ j : ℕ, j < k → coA269 ((step^[j]) x) ≤ Y

theorem orbit_countA269 (a X k Y : ℕ) (T A : Finset ℕ)
    (hk : k*(Y+1) ≤ X)
    (hT : ∀ i ∈ T, X ≤ (step^[i]) a ∧ (step^[i]) a ≤ 2*X)
    (hA : ∀ x : ℕ, X ≤ x → x ≤ 2*X → shortRunA269 Y k x → x ∈ A) :
    T.card ≤ A.card + k*(3*X/(Y+1)+1) := by
  classical
  let z (i : ℕ) := (step^[i]) a
  have hs (i : ℕ) : z (i+1) = step (z i) := Function.iterate_succ_apply' _ _ _
  have hm : Monotone z := by
    apply monotone_nat_of_le_succ
    intro i
    rw [hs,stepA269]
    omega
  have advance (i j : ℕ) (h : i < j) : step (z i) ≤ z j := by
    rw [← hs i]
    exact hm (show i+1 ≤ j by omega)
  have inj : Function.Injective z := by
    intro i j he
    rcases lt_trichotomy i j with h|h|h
    · have hn := advance i j h
      rw [stepA269] at hn
      omega
    · exact h
    · have hn := advance j i h
      rw [stepA269] at hn
      omega
  let G := T.filter (fun i => shortRunA269 Y k (z i))
  let B := T.filter (fun i => ¬ shortRunA269 Y k (z i))
  have cover : T ⊆ G ∪ B := by
    intro i hi
    by_cases h : shortRunA269 Y k (z i)
    · exact Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr ⟨hi,h⟩))
    · exact Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨hi,h⟩))
  have gcard : G.card ≤ A.card := by
    by_contra! hgt
    have maps (i : ℕ) (hi : i ∈ G) : z i ∈ A := by
      obtain ⟨ht,hr⟩ := Finset.mem_filter.mp hi
      exact hA _ (hT i ht).1 (hT i ht).2 hr
    obtain ⟨i,_,j,_,hne,he⟩ :=
      Finset.exists_ne_map_eq_of_card_lt_of_maps_to hgt (f := z) maps
    exact hne (inj he)
  have witness (i : ℕ) (hi : i ∈ B) :
      ∃ j : ℕ, j < k ∧ Y < coA269 (z (i+j)) ∧ z (i+j) ≤ 3*X := by
    obtain ⟨hit,hno⟩ := Finset.mem_filter.mp hi
    have hex : ∃ j : ℕ, j < k ∧ Y < coA269 (z (i+j)) := by
      by_contra hn
      apply hno
      intro j hj
      have he : z (i+j) = (step^[j]) (z i) := by
        unfold z
        rw [Nat.add_comm i j,Function.iterate_add_apply]
      rw [← he]
      exact le_of_not_gt (fun h => hn ⟨j,hj,h⟩)
    let r := Nat.find hex
    have hr : r < k ∧ Y < coA269 (z (i+r)) := Nat.find_spec hex
    have bound (t : ℕ) (ht : t ≤ r) : z (i+t) ≤ z i+t*(Y+1) := by
      induction t with
      | zero => simp
      | succ t ih =>
        have hf := Nat.find_min hex (show t < Nat.find hex by change t < r; omega)
        have hsmall : coA269 (z (i+t)) ≤ Y := by
          by_contra! hlt
          exact hf ⟨by omega,hlt⟩
        have hprev := ih (by omega)
        rw [← Nat.add_assoc,hs,stepA269,add_mul,one_mul]
        omega
    have hbr := bound r le_rfl
    have hmul := Nat.mul_le_mul_right (Y+1) hr.1.le
    have hstart : z i ≤ 2*X := (hT i hit).2
    exact ⟨r,hr.1,hr.2,by omega⟩
  choose! j hj hlarge hupper using witness
  let key (i : ℕ) := (j i,z (i+j i)/(Y+1))
  let R := Finset.product (Finset.range k) (Finset.range (3*X/(Y+1)+1))
  have maps (i : ℕ) (hi : i ∈ B) : key i ∈ R := by
    have hdiv : z (i+j i)/(Y+1) ≤ 3*X/(Y+1) := Nat.div_le_div_right (hupper i hi)
    exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (hj i hi),
      Finset.mem_range.mpr (Nat.lt_succ_of_le hdiv)⟩
  have distinct (i t : ℕ) (hi : i ∈ B) (ht : t ∈ B) (hlt : i < t) :
      key i ≠ key t := by
    intro he
    have he1 : j i = j t := congrArg Prod.fst he
    have he2 : z (i+j i)/(Y+1) = z (t+j t)/(Y+1) := congrArg Prod.snd he
    have hnext := advance (i+j i) (t+j t) (by omega)
    rw [stepA269] at hnext
    have hbig := hlarge i hi
    have hu := Nat.mod_add_div (z (i+j i)) (Y+1)
    have hv := Nat.mod_add_div (z (t+j t)) (Y+1)
    have hv0 := Nat.mod_lt (z (t+j t)) (show 0 < Y+1 by omega)
    rw [he2] at hu
    omega
  have bcard : B.card ≤ R.card := by
    by_contra! hgt
    obtain ⟨i,hi,t,ht,hne,he⟩ :=
      Finset.exists_ne_map_eq_of_card_lt_of_maps_to hgt (f := key) maps
    rcases lt_or_gt_of_ne hne with h|h
    · exact distinct i t hi ht h he
    · exact distinct t i ht hi h he.symm
  have rc : R.card = k*(3*X/(Y+1)+1) := by
    simp only [R, Finset.product_eq_sprod, Finset.card_product, Finset.card_range]
  have htotal := (Finset.card_le_card cover).trans (Finset.card_union_le G B)
  omega

end OMA.S_oeis_a269304
