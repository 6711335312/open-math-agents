-- A269304 | Partial results only. The coalescence conjecture remains open.
-- Standalone snapshot. Check separately with the OMA statement module built.
-- AI-assisted Lean 4.33.1 proof, @6711335312. Apache-2.0.
import OMAStatements.S_oeis_a269304
import Mathlib
open OMA.S_oeis_a269304

namespace OMA.S_oeis_a269304

def P269 (n : ℕ) : ℕ := max 1 (n.primeFactors.sup id)
def c269 (n : ℕ) : ℕ := n / P269 n

def band269 (j v : ℕ) : Finset ℕ :=
  (Finset.range (2^(j+1))).filter fun p =>
    p.Prime ∧ 2^j ≤ p ∧
    p+1 = 2^v*((p+1)/2^v) ∧ (p+1)/2^v % 2 = 1

def below269 (h : ℕ) : Finset ℕ :=
  (Finset.range (2^h)).filter Nat.Prime

def cost269 (k t : ℕ) : ℕ := (t+2)^3*(k+1)

lemma cover_card269 {ι : Type} (I : Finset ι) (F : ι → Finset ℕ)
    (A : Finset ℕ) (K : ℕ)
    (hc : ∀ n ∈ A, ∃ i ∈ I, n ∈ F i)
    (hb : ∀ i ∈ I, (F i).card ≤ K) :
    A.card ≤ I.card*K := by
  classical
  have hsub : A ⊆ I.biUnion F := by
    intro n hn
    exact Finset.mem_biUnion.mpr (hc n hn)
  calc
    A.card ≤ (I.biUnion F).card := Finset.card_le_card hsub
    _ ≤ ∑ i ∈ I, (F i).card := by apply Finset.card_biUnion_le
    _ ≤ ∑ _i ∈ I, K := Finset.sum_le_sum hb
    _ = I.card*K := by simp

lemma binary_decomposition269 (b : ℕ) :
    ∀ n : ℕ, 0 < n → n ≤ b →
      ∃ v r : ℕ, n = 2^v*r ∧ r % 2 = 1 := by
  induction b with
  | zero =>
    intro n hn hle
    omega
  | succ b ih =>
    intro n hn hle
    by_cases ho : n % 2 = 1
    · exact ⟨0,n,by simp,ho⟩
    obtain ⟨v,r,he,hr⟩ := ih (n/2) (by omega) (by omega)
    refine ⟨v+1,r,?_,hr⟩
    rw [pow_succ',mul_assoc,← he]
    omega

lemma power_index269 {a b : ℕ} (h : (2 : ℕ)^a ≤ 2^b) : a ≤ b := by
  by_contra! hlt
  have he := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ))
    (show b+1 ≤ a by omega)
  rw [pow_succ] at he
  have hp : 0 < (2 : ℕ)^b := pow_pos (by decide) _
  omega

lemma dyadic_interval269 {p h : ℕ} (hp : 0 < p) (hb : p < 2^h) :
    ∃ j < h, 2^j ≤ p ∧ p < 2^(j+1) := by
  induction h with
  | zero =>
    rw [pow_zero] at hb
    omega
  | succ h ih =>
    by_cases ht : p < 2^h
    · obtain ⟨j,hj,hl,hu⟩ := ih ht
      exact ⟨j,by omega,hl,hu⟩
    · exact ⟨h,by omega,by omega,hb⟩

lemma prime_count_from_bands269 {k : ℕ}
    (small : ∀ j v : ℕ, (band269 j v).card ≤ k) (h : ℕ) :
    (below269 h).card ≤ (h+1)^2*(k+1) := by
  let I := (Finset.range h).product (Finset.range (h+1))
  let F : ℕ × ℕ → Finset ℕ := fun z => band269 z.1 z.2
  have hc : ∀ p ∈ below269 h, ∃ z ∈ I, p ∈ F z := by
    intro p hp
    obtain ⟨hr,hpr⟩ := Finset.mem_filter.mp hp
    have hlt := Finset.mem_range.mp hr
    obtain ⟨j,hj,hl,hu⟩ := dyadic_interval269 hpr.pos hlt
    obtain ⟨v,u,he,ho⟩ := binary_decomposition269 (p+1) (p+1)
      (by omega) le_rfl
    have hv0 : 2^v ≤ p+1 := Nat.le_of_dvd (by omega) ⟨u,he⟩
    have hv : v ≤ h := power_index269 (by omega)
    have hd : (p+1)/2^v = u := by
      rw [he]
      exact Nat.mul_div_cancel_left u (pow_pos (by decide) _)
    refine ⟨(j,v),Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr hj,Finset.mem_range.mpr (by omega)⟩,?_⟩
    change p ∈ band269 j v
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hu,hpr,hl,?_,?_⟩
    · rw [hd]
      exact he
    · rw [hd]
      exact ho
  have bound := cover_card269 I F (below269 h) k hc
    (fun z _ => small z.1 z.2)
  simp only [I,Finset.product_eq_sprod,Finset.card_product,Finset.card_range] at bound
  calc
    (below269 h).card ≤ h*(h+1)*k := bound
    _ ≤ (h+1)^2*(k+1) := by
      rw [pow_two]
      exact Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.le_succ h))
        (Nat.le_succ k)

lemma cost_ratio269 (k t : ℕ) (ht : 10 ≤ t) :
    2*cost269 k (t+1) ≤ 3*cost269 k t := by
  have hcube : 2*(t+1+2)^3 ≤ 3*(t+2)^3 := by
    let z := t-10
    have he : t = 10+z := by unfold z; omega
    rw [he]
    calc
      2*(10+z+1+2)^3 ≤ 2*(10+z+1+2)^3 +
          (z^3+30*z^2+282*z+790) := Nat.le_add_right _ _
      _ = 3*(10+z+2)^3 := by ring
  unfold cost269
  rw [← mul_assoc,← mul_assoc]
  exact Nat.mul_le_mul_right _ hcube

lemma large_level269 (k : ℕ) :
    ∃ t : ℕ, 10 ≤ t ∧ 8*cost269 k t < 2^t := by
  induction k with
  | zero =>
    refine ⟨20,by decide,?_⟩
    norm_num [cost269]
  | succ k ih =>
    obtain ⟨t,ht,hb⟩ := ih
    refine ⟨t+4,by omega,?_⟩
    have hcube := Nat.pow_le_pow_left
      (show t+4+2 ≤ 2*(t+2) by omega) 3
    have hk : k+1+1 ≤ 2*(k+1) := by omega
    have hs : cost269 (k+1) (t+4) ≤ 16*cost269 k t := by
      unfold cost269
      calc
        (t+4+2)^3*(k+1+1) ≤ (2*(t+2))^3*(2*(k+1)) :=
          Nat.mul_le_mul hcube hk
        _ = 16*((t+2)^3*(k+1)) := by ring
    rw [pow_add,show (2 : ℕ)^4 = 16 by decide]
    omega

lemma power_band_count269 {k t N : ℕ}
    (cnt : ∀ h : ℕ, (below269 h).card ≤ (h+1)^2*(k+1))
    (ht : 10 ≤ t) (s : Finset ℕ)
    (hs : ∀ n ∈ s, 0 < n ∧ n ≤ N ∧
      ∃ p e : ℕ, p.Prime ∧ 2^t ≤ p^e ∧ p^e < 2^(t+1) ∧ p^e ∣ n) :
    2^t*s.card ≤ cost269 k t*N := by
  let box := ((below269 (t+1)).product (Finset.range (t+2))).product
    (Finset.range (N/2^t))
  let f : (ℕ × ℕ) × ℕ → ℕ := fun x => x.1.1^x.1.2*(x.2+1)
  have sub : s ⊆ box.image f := by
    intro n hn
    obtain ⟨hn0,hnN,p,e,hp,hlo,hhi,hd⟩ := hs n hn
    have he : 0 < e := by
      have htwo := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ))
        (show 1 ≤ t by omega)
      rw [pow_one] at htwo
      by_contra! hz
      rw [show e = 0 by omega,pow_zero] at hlo
      omega
    have hsmall : p < 2^(t+1) := by
      calc
        p = p^1 := (pow_one p).symm
        _ ≤ p^e := Nat.pow_le_pow_right hp.pos he
        _ < 2^(t+1) := hhi
    have he' : e ≤ t+1 := power_index269
      ((Nat.pow_le_pow_left hp.two_le e).trans hhi.le)
    obtain ⟨z,hz⟩ := hd
    have hz0 : 0 < z := by
      by_contra! hzero
      rw [show z = 0 by omega,mul_zero] at hz
      omega
    have hzle : z ≤ N/2^t := by
      apply (Nat.le_div_iff_mul_le
        (show 0 < (2 : ℕ)^t from pow_pos (by decide) _)).mpr
      calc
        z*2^t = 2^t*z := Nat.mul_comm _ _
        _ ≤ p^e*z := Nat.mul_le_mul_right _ hlo
        _ = n := hz.symm
        _ ≤ N := hnN
    refine Finset.mem_image.mpr ⟨((p,e),z-1),?_,?_⟩
    · exact Finset.mem_product.mpr
        ⟨Finset.mem_product.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hsmall,hp⟩,
            Finset.mem_range.mpr (show e < t+2 by omega)⟩,
          Finset.mem_range.mpr (show z-1 < N/2^t by omega)⟩
    · change p^e*(z-1+1) = n
      rw [show z-1+1 = z by omega]
      exact hz.symm
  have hcard : s.card ≤ box.card :=
    (Finset.card_le_card sub).trans Finset.card_image_le
  simp only [box,Finset.product_eq_sprod,Finset.card_product,Finset.card_range] at hcard
  calc
    2^t*s.card ≤ 2^t*((below269 (t+1)).card*(t+2)*(N/2^t)) :=
      Nat.mul_le_mul_left _ hcard
    _ ≤ 2^t*((t+2)^2*(k+1)*(t+2)*(N/2^t)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _
        (Nat.mul_le_mul_right _ (cnt (t+1))))
    _ = cost269 k t*(N/2^t*2^t) := by unfold cost269; ring
    _ ≤ cost269 k t*N := Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _)

lemma power_tail_count269 {k N : ℕ}
    (cnt : ∀ h : ℕ, (below269 h).card ≤ (h+1)^2*(k+1)) (L : ℕ) :
    ∀ t : ℕ, 10 ≤ t → ∀ s : Finset ℕ,
      (∀ n ∈ s, 0 < n ∧ n ≤ N ∧
        ∃ p e : ℕ, p.Prime ∧ 2^t ≤ p^e ∧ p^e < 2^(t+L) ∧ p^e ∣ n) →
      2^t*s.card ≤ 4*(cost269 k t*N) := by
  classical
  induction L with
  | zero =>
    intro t ht s hs
    have sub : s ⊆ (∅ : Finset ℕ) := by
      intro n hn
      obtain ⟨_,_,p,e,_,hl,hu,_⟩ := hs n hn
      exact (not_lt_of_ge hl hu).elim
    have h := Finset.card_le_card sub
    rw [Finset.card_empty] at h
    rw [show s.card = 0 by omega,mul_zero]
    exact Nat.zero_le _
  | succ L ih =>
    intro t ht s hs
    let low : ℕ → Prop := fun n =>
      ∃ p e : ℕ, p.Prime ∧ 2^t ≤ p^e ∧ p^e < 2^(t+1) ∧ p^e ∣ n
    let a := s.filter low
    let b := s.filter (fun n => ¬ low n)
    have hcard : s.card ≤ a.card+b.card := by
      have hsub : s ⊆ a ∪ b := by
        intro n hn
        by_cases h : low n
        · exact Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr ⟨hn,h⟩))
        · exact Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨hn,h⟩))
      exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have ha : 2^t*a.card ≤ cost269 k t*N := by
      apply power_band_count269 cnt ht
      intro n hn
      obtain ⟨hmem,hlow⟩ := Finset.mem_filter.mp hn
      exact ⟨(hs n hmem).1,(hs n hmem).2.1,hlow⟩
    have hb : 2^(t+1)*b.card ≤ 4*(cost269 k (t+1)*N) := by
      apply ih (t+1) (by omega) b
      intro n hn
      obtain ⟨hmem,hnot⟩ := Finset.mem_filter.mp hn
      obtain ⟨hn0,hnN,p,e,hp,hlo,hhi,hd⟩ := hs n hmem
      have hlo' : 2^(t+1) ≤ p^e := by
        by_contra! hlt
        exact hnot ⟨p,e,hp,hlo,hlt,hd⟩
      rw [show t+L.succ = t+1+L by omega] at hhi
      exact ⟨hn0,hnN,p,e,hp,hlo',hhi,hd⟩
    have hr := Nat.mul_le_mul_right N (cost_ratio269 k t ht)
    rw [mul_assoc 2,mul_assoc 3] at hr
    rw [pow_succ',mul_assoc] at hb
    have htotal := Nat.mul_le_mul_left ((2 : ℕ)^t) hcard
    rw [mul_add] at htotal
    omega

lemma large_prime_power269 {n D : ℕ} (hD : 0 < D) (hn : D^(D+1) < n) :
    ∃ p e : ℕ, p.Prime ∧ D < p^e ∧ p^e ∣ n := by
  by_contra bad
  have hsub : n.primeFactors ⊆ Finset.range (D+1) := by
    intro p hp
    have hpr := Nat.prime_of_mem_primeFactors hp
    have hd := Nat.dvd_of_mem_primeFactors hp
    have hle : p ≤ D := by
      by_contra! hgt
      exact bad ⟨p,1,hpr,by simpa using hgt,by simpa using hd⟩
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le hle)
  have hle (p : ℕ) (hp : p ∈ n.primeFactors) :
      p^n.factorization p ≤ D := by
    by_contra! hgt
    exact bad ⟨p,n.factorization p,Nat.prime_of_mem_primeFactors hp,
      hgt,Nat.ordProj_dvd n p⟩
  have hprod : ∏ p ∈ n.primeFactors, p^n.factorization p = n :=
    Nat.prod_factorization_pow_eq_self (by omega)
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_range] at hcard
  apply hn.not_ge
  calc
    n = ∏ p ∈ n.primeFactors, p^n.factorization p := hprod.symm
    _ ≤ ∏ _p ∈ n.primeFactors, D := Finset.prod_le_prod' hle
    _ = D^n.primeFactors.card := Finset.prod_const _
    _ ≤ D^(D+1) := Nat.pow_le_pow_right hD hcard

lemma lt_two_power269 (n : ℕ) : n < (2 : ℕ)^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ]
    omega

theorem unbounded_band269 (k : ℕ) :
    ∃ j v : ℕ, k < (band269 j v).card := by
  by_contra! small
  have cnt := prime_count_from_bands269 small
  obtain ⟨t,ht,hbig⟩ := large_level269 k
  let B := (2 : ℕ)^t
  let A := B^(B+1)
  have hB : 0 < B := pow_pos (by decide) _
  have hA : 0 < A := pow_pos hB _
  let s := Finset.Ioc A (2*A)
  have hsize : s.card = A := by
    unfold s
    rw [Nat.card_Ioc]
    omega
  have hcover : ∀ n ∈ s, 0 < n ∧ n ≤ 2*A ∧
      ∃ p e : ℕ, p.Prime ∧ 2^t ≤ p^e ∧ p^e < 2^(t+2*A) ∧ p^e ∣ n := by
    intro n hn
    obtain ⟨hlo,hhi⟩ := Finset.mem_Ioc.mp hn
    obtain ⟨p,e,hp,hpow,hd⟩ := large_prime_power269 hB hlo
    have hpos : 0 < n := by omega
    have hle := Nat.le_of_dvd hpos hd
    have htall := lt_two_power269 (t+2*A)
    exact ⟨hpos,hhi,p,e,hp,hpow.le,by omega,hd⟩
  have htail := power_tail_count269 (N := 2*A) cnt (2*A) t ht s hcover
  rw [hsize] at htail
  have hle : 2^t*A ≤ 8*cost269 k t*A := by
    calc
      2^t*A ≤ 4*(cost269 k t*(2*A)) := htail
      _ = 8*cost269 k t*A := by ring
  exact (Nat.mul_lt_mul_of_pos_right hbig hA).not_ge hle

lemma rich_band269 (k N : ℕ) :
    ∃ j v : ℕ, N < 2^j ∧ k < (band269 j v).card := by
  obtain ⟨j,v,h⟩ := unbounded_band269 (k+2*N)
  have sub : band269 j v ⊆ Finset.range (2^(j+1)) := by
    intro p hp
    exact (Finset.mem_filter.mp hp).1
  have hcard := Finset.card_le_card sub
  rw [Finset.card_range,pow_succ] at hcard
  exact ⟨j,v,by omega,by omega⟩

lemma odd_smooth_product269 (B : ℕ) (f : ℕ → ℕ) (s : Finset ℕ)
    (h : ∀ i ∈ s, f i % 2 = 1 ∧ f i ≤ B) :
    (∏ i ∈ s, f i) % 2 = 1 ∧
      ∀ q : ℕ, q.Prime → q ∣ (∏ i ∈ s, f i) → q ≤ B := by
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty]
    refine ⟨by decide,?_⟩
    intro q hq hd
    have he := Nat.eq_one_of_dvd_one hd
    have h2 := hq.two_le
    omega
  | @insert i s hi ih =>
    obtain ⟨hio,hib⟩ := h i (Finset.mem_insert.mpr (Or.inl rfl))
    obtain ⟨hso,hsb⟩ := ih (fun z hz =>
      h z (Finset.mem_insert.mpr (Or.inr hz)))
    rw [Finset.prod_insert hi]
    constructor
    · rw [Nat.mul_mod,hio,hso] <;> decide
    · intro q hq hd
      rcases hq.dvd_mul.mp hd with hd | hd
      · exact (Nat.le_of_dvd (show 0 < f i by omega) hd).trans hib
      · exact hsb q hq hd

lemma eval_smooth269 {p c : ℕ} (hp : p.Prime) (hc : 0 < c)
    (hs : ∀ q : ℕ, q.Prime → q ∣ c → q ≤ p) :
    P269 (p*c) = p ∧ c269 (p*c) = c ∧ step (p*c) = (p+1)*c+1 := by
  have hmem : p ∈ (p*c).primeFactors := Nat.mem_primeFactors.mpr
    ⟨hp,⟨c,rfl⟩,(Nat.mul_pos hp.pos hc).ne'⟩
  have hlo : p ≤ (p*c).primeFactors.sup id := Finset.le_sup (f := id) hmem
  have hhi : (p*c).primeFactors.sup id ≤ p := by
    apply Finset.sup_le
    intro q hq
    change q ≤ p
    have hpr := Nat.prime_of_mem_primeFactors hq
    rcases hpr.dvd_mul.mp (Nat.dvd_of_mem_primeFactors hq) with hd | hd
    · exact Nat.le_of_dvd hp.pos hd
    · exact hs q hpr hd
  have he : P269 (p*c) = p := by
    unfold P269
    rw [le_antisymm hhi hlo,max_eq_right hp.one_le]
  have hec : c269 (p*c) = c := by
    unfold c269
    rw [he]
    exact Nat.mul_div_cancel_left c hp.pos
  refine ⟨he,hec,?_⟩
  change p*c + c269 (p*c) + 1 = (p+1)*c+1
  rw [hec,add_mul,one_mul]

theorem scaled_common_successor269 (k N D : ℕ) (hD : D % 2 = 1) :
    ∃ (S : Finset ℕ) (C : ℕ → ℕ) (W : ℕ), k < S.card ∧
      ∀ p ∈ S, N < p ∧ N < C p ∧ D ∣ C p ∧ (p*C p) % 2 = 1 ∧
        ∀ t : ℕ, 0 < t → (∀ q : ℕ, q.Prime → q ∣ t → q ≤ p) →
          P269 (t*(p*C p)) = p ∧ c269 (t*(p*C p)) = t*C p ∧
          step (t*(p*C p)) = t*W+1 := by
  let M := D*(2*N+1)
  have hMo : M % 2 = 1 := by
    unfold M
    rw [Nat.mul_mod,hD,show (2*N+1) % 2 = 1 by omega] <;> decide
  have hMN : N < M := by
    have h := Nat.mul_le_mul_right (2*N+1) (show 1 ≤ D by omega)
    rw [one_mul] at h
    unfold M
    omega
  obtain ⟨j,v,hj,hk⟩ := rich_band269 k (M+2)
  let S := band269 j v
  let u (p : ℕ) := (p+1)/2^v
  have info (p : ℕ) (hp : p ∈ S) :
      p.Prime ∧ 2^j ≤ p ∧ p % 2 = 1 ∧ p+1 = 2^v*u p ∧
        u p % 2 = 1 ∧ u p ≤ 2^j := by
    obtain ⟨hr,hpr,hl,he,ho⟩ := Finset.mem_filter.mp hp
    have hu := Finset.mem_range.mp hr
    change p+1 = 2^v*u p at he
    change u p % 2 = 1 at ho
    have hpo : p % 2 = 1 := by
      by_contra hn
      have hh := hpr.eq_one_or_self_of_dvd 2 (by omega)
      omega
    have hv : 1 ≤ v := by
      by_contra! hz
      rw [show v = 0 by omega,pow_zero,one_mul] at he
      omega
    have hmul := Nat.mul_le_mul_right (u p)
      (Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hv)
    rw [pow_one] at hmul
    rw [pow_succ] at hu
    exact ⟨hpr,hl,hpo,he,ho,by omega⟩
  let L (p : ℕ) := ∏ q ∈ S.erase p, u q
  let C (p : ℕ) := M*L p
  let W := 2^v*M*(∏ q ∈ S, u q)
  refine ⟨S,C,W,hk,?_⟩
  intro p hp
  obtain ⟨hpr,hpl,hpo,hpe,_,_⟩ := info p hp
  have hsmall (q : ℕ) (hq : q ∈ S.erase p) :
      u q % 2 = 1 ∧ u q ≤ 2^j :=
    (info q (Finset.mem_erase.mp hq).2).2.2.2.2
  obtain ⟨hLo,hLs⟩ := odd_smooth_product269 (2^j) u (S.erase p) hsmall
  change L p % 2 = 1 at hLo
  change ∀ q : ℕ, q.Prime → q ∣ L p → q ≤ 2^j at hLs
  have hCo : C p % 2 = 1 := by
    change (M*L p) % 2 = 1
    rw [Nat.mul_mod,hMo,hLo] <;> decide
  have hCN : N < C p := by
    have h := Nat.mul_le_mul_left M (show 1 ≤ L p by omega)
    rw [mul_one] at h
    change N < M*L p
    omega
  have hW : (p+1)*C p = W := by
    have hprod : u p*L p = ∏ q ∈ S, u q :=
      Finset.mul_prod_erase S u hp
    change (p+1)*(M*L p) = 2^v*M*(∏ q ∈ S, u q)
    rw [hpe,← hprod]
    ring
  refine ⟨by omega,hCN,?_,?_,?_⟩
  · change D ∣ M*L p
    exact dvd_mul_of_dvd_left (show D ∣ M from ⟨2*N+1,rfl⟩) _
  · rw [Nat.mul_mod,hpo,hCo] <;> decide
  · intro t ht htq
    have hs (q : ℕ) (hq : q.Prime) (hd : q ∣ t*C p) : q ≤ p := by
      rcases hq.dvd_mul.mp hd with h | h
      · exact htq q hq h
      · change q ∣ M*L p at h
        rcases hq.dvd_mul.mp h with h | h
        · have := Nat.le_of_dvd (show 0 < M by omega) h
          omega
        · exact (hLs q hq h).trans hpl
    obtain ⟨he,hc,hstep⟩ := eval_smooth269 hpr
      (Nat.mul_pos ht (show 0 < C p by omega)) hs
    have heq : t*(p*C p) = p*(t*C p) := by ring
    rw [heq]
    refine ⟨he,hc,?_⟩
    rw [hstep,← hW]
    ring

lemma odd_unit_power269 {u : ℕ} (hu : u % 2 = 1) (e : ℕ) :
    ∃ w : ℕ, u^(2^e) = 1 + 2^(e+1)*w := by
  induction e with
  | zero =>
    refine ⟨u/2,?_⟩
    change u^1 = 1 + 2*(u/2)
    rw [pow_one]
    omega
  | succ e ih =>
    obtain ⟨w,hw⟩ := ih
    refine ⟨w+2^e*w*w,?_⟩
    calc
      u^(2^(e+1)) = (u^(2^e))^2 := by
        rw [pow_succ (2 : ℕ) e,pow_mul]
      _ = 1 + 2^(e+1+1)*(w+2^e*w*w) := by
        rw [hw,pow_succ (2 : ℕ) (e+1),pow_succ (2 : ℕ) e]
        ring

theorem rich_odd_fiber269 (k N D r h : ℕ)
    (hD : D % 2 = 1) (hr : r % 2 = 1) :
    ∃ y : ℕ, ∃ A : Finset ℕ,
      k < A.card ∧ k < (A.image P269).card ∧
      ∀ x ∈ A, x % 2 = 1 ∧ (∃ l : ℕ, x = r*(1+2^(h+1)*l)) ∧
        N < P269 x ∧ N < c269 x ∧ D ∣ c269 x ∧ step x = y ∧
        ∀ i : ℕ, (step^[1+i]) x = (step^[i]) y := by
  let Q := (2 : ℕ)^(h+1)
  have hQ : 0 < Q := pow_pos (by decide) _
  have hQform : Q = 2*2^h := pow_succ' _ _
  let B := N + r*Q^(Q-1)
  have hNB : N ≤ B := Nat.le_add_right _ _
  obtain ⟨S,C,W,hS,props⟩ := scaled_common_successor269 (Q*k) B D hD
  let F (u : ℕ) := S.filter (fun p => (p*C p) % Q = u)
  have large : ∃ u < Q, k < (F u).card := by
    by_contra! small
    have hc : S.card ≤ (Finset.range Q).card*k := by
      apply cover_card269 (Finset.range Q) F S k
      · intro p hp
        exact ⟨(p*C p) % Q,Finset.mem_range.mpr (Nat.mod_lt _ hQ),
          Finset.mem_filter.mpr ⟨hp,rfl⟩⟩
      · intro u hu
        exact small u (Finset.mem_range.mp hu)
    rw [Finset.card_range] at hc
    omega
  obtain ⟨u,hu,hg⟩ := large
  have mem (p : ℕ) (hp : p ∈ F u) : p ∈ S ∧ (p*C p) % Q = u :=
    Finset.mem_filter.mp hp
  obtain ⟨p0,hp0⟩ := Finset.card_pos.mp (show 0 < (F u).card by omega)
  obtain ⟨hp0s,hres⟩ := mem p0 hp0
  have hodd := (props p0 hp0s).2.2.2.1
  have huo : u % 2 = 1 := by
    have he := Nat.mod_add_div (p0*C p0) Q
    rw [hres] at he
    have he' : u + 2*(2^h*((p0*C p0)/Q)) = p0*C p0 := by
      rw [← mul_assoc,← hQform]
      exact he
    omega
  let t := r*u^(Q-1)
  have htp : 0 < t := Nat.mul_pos (by omega) (pow_pos (by omega) _)
  have htb : t ≤ B := by
    have hm := Nat.mul_le_mul_left r (Nat.pow_le_pow_left hu.le (Q-1))
    unfold t B
    omega
  obtain ⟨w,hw⟩ := odd_unit_power269 huo (h+1)
  change u^Q = 1 + 2^(h+1+1)*w at hw
  have htu : u^(Q-1)*u = 1 + Q*(2*w) := by
    rw [← pow_succ,Nat.sub_add_cancel (show 1 ≤ Q by omega),hw]
    rw [pow_succ (2 : ℕ) (h+1)]
    unfold Q
    ring
  let X (p : ℕ) := t*(p*C p)
  have repr (p : ℕ) (hp : p ∈ F u) :
      ∃ l : ℕ, X p = r*(1+Q*l) := by
    have he := Nat.mod_add_div (p*C p) Q
    rw [(mem p hp).2] at he
    let z := (p*C p)/Q
    change u + Q*z = p*C p at he
    refine ⟨2*w+u^(Q-1)*z,?_⟩
    calc
      X p = r*(u^(Q-1)*u+Q*(u^(Q-1)*z)) := by
        change r*u^(Q-1)*(p*C p) = _
        rw [← he]
        ring
      _ = r*(1+Q*(2*w+u^(Q-1)*z)) := by rw [htu]; ring
  have facts (p : ℕ) (hp : p ∈ F u) :
      P269 (X p) = p ∧ c269 (X p) = t*C p ∧ step (X p) = t*W+1 := by
    obtain ⟨hpl,_,_,_,he⟩ := props p (mem p hp).1
    exact he t htp (fun q _ hd =>
      (Nat.le_of_dvd htp hd).trans (htb.trans hpl.le))
  let A := (F u).image X
  have sub : F u ⊆ A.image P269 := by
    intro p hp
    exact Finset.mem_image.mpr
      ⟨X p,Finset.mem_image.mpr ⟨p,hp,rfl⟩,(facts p hp).1⟩
  have hPcard : k < (A.image P269).card :=
    hg.trans_le (Finset.card_le_card sub)
  have hAcard : k < A.card := hPcard.trans_le Finset.card_image_le
  refine ⟨t*W+1,A,hAcard,hPcard,?_⟩
  intro x hx
  obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨hpl,hcl,hd,_,_⟩ := props p (mem p hp).1
  obtain ⟨heP,heC,heS⟩ := facts p hp
  obtain ⟨l,hl⟩ := repr p hp
  have hxodd : X p % 2 = 1 := by
    have hinner : (1+Q*l) % 2 = 1 := by
      rw [hQform,mul_assoc]
      omega
    rw [hl,Nat.mul_mod,hr,hinner] <;> decide
  have hcm := Nat.mul_le_mul_right (C p) (show 1 ≤ t by omega)
  rw [one_mul] at hcm
  refine ⟨hxodd,⟨l,hl⟩,?_,?_,?_,heS,?_⟩
  · rw [heP]
    omega
  · rw [heC]
    omega
  · rw [heC]
    exact dvd_mul_of_dvd_right hd _
  · intro i
    rw [Nat.add_comm 1 i,Function.iterate_add_apply step i 1]
    change (step^[i]) (step (X p)) = (step^[i]) (t*W+1)
    rw [heS]

end OMA.S_oeis_a269304
