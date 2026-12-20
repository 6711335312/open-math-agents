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

lemma join_refl269 (a : ℕ) : Join269 a a := ⟨0,0,rfl⟩

lemma join_symm269 {a b : ℕ} (h : Join269 a b) : Join269 b a := by
  obtain ⟨i,j,he⟩ := h
  exact ⟨j,i,he.symm⟩

lemma join_trans269 {a b d : ℕ} (h : Join269 a b) (g : Join269 b d) :
    Join269 a d := by
  obtain ⟨i,j,h⟩ := h
  obtain ⟨u,v,g⟩ := g
  refine ⟨u+i,j+v,?_⟩
  rw [Function.iterate_add_apply,Function.iterate_add_apply,h,← g]
  exact Function.Commute.iterate_iterate_self step _ _ _

lemma join_via_double269 {n m : ℕ} (he : step n = 2*m+1)
    (h : Join269 m (2*m+1)) : Join269 n m := by
  have h1 : Join269 n (2*m+1) := ⟨1,0,he⟩
  exact join_trans269 h1 (join_symm269 h)

lemma top_factor269 {n : ℕ} (hn : 1 < n) :
    (P269 n).Prime ∧ P269 n*c269 n = n ∧
    ∀ r : ℕ, r.Prime → r ∣ n → r ≤ P269 n := by
  obtain ⟨p,hp,he⟩ := Finset.exists_mem_eq_sup n.primeFactors
    (Nat.nonempty_primeFactors.mpr hn) id
  change n.primeFactors.sup id = p at he
  have hpr := Nat.prime_of_mem_primeFactors hp
  have hP : P269 n = p := by
    unfold P269
    rw [he,max_eq_right hpr.one_le]
  refine ⟨?_,?_,?_⟩
  · rw [hP]
    exact hpr
  · unfold c269
    rw [hP]
    exact Nat.mul_div_cancel' (Nat.dvd_of_mem_primeFactors hp)
  · intro r hr hd
    have hm := Nat.mem_primeFactors.mpr ⟨hr,hd,by omega⟩
    have hle : r ≤ n.primeFactors.sup id := Finset.le_sup (f := id) hm
    exact hle.trans (le_max_right _ _)

lemma prime_divides_two_power269 {p k : ℕ} (hp : p.Prime)
    (hd : p ∣ (2 : ℕ)^k) : p = 2 := by
  induction k with
  | zero =>
    rw [pow_zero] at hd
    have h := Nat.eq_one_of_dvd_one hd
    have := hp.two_le
    omega
  | succ k ih =>
    rw [pow_succ] at hd
    rcases hp.dvd_mul.mp hd with h | h
    · exact ih h
    · have := Nat.le_of_dvd (by decide : 0 < (2 : ℕ)) h
      have := hp.two_le
      omega

lemma binary_value269 {n : ℕ} (hn : 1 < n) (h : P269 n = 2) :
    ∃ j : ℕ, n = 2^j := by
  obtain ⟨hp,hf,hmax⟩ := top_factor269 hn
  have hd : P269 n ∣ n := ⟨c269 n,hf.symm⟩
  rw [h] at hd
  have hs : n.primeFactors = {2} := by
    ext r
    rw [Finset.mem_singleton]
    constructor
    · intro hr
      have hpr := Nat.prime_of_mem_primeFactors hr
      have hle := hmax r hpr (Nat.dvd_of_mem_primeFactors hr)
      have := hpr.two_le
      omega
    · intro hr
      subst r
      exact Nat.mem_primeFactors.mpr ⟨Nat.prime_two,hd,by omega⟩
  have he : ∏ p ∈ n.primeFactors, p^n.factorization p = n :=
    Nat.prod_factorization_pow_eq_self (by omega)
  rw [hs,Finset.prod_singleton] at he
  exact ⟨n.factorization 2,he.symm⟩

lemma eval_product269 {p c : ℕ} (hp : p.Prime) (hc : 0 < c)
    (hs : ∀ r : ℕ, r.Prime → r ∣ c → r ≤ p) :
    c269 (p*c) = c ∧ step (p*c) = (p+1)*c+1 := by
  have hpc : 1 < p*c := by
    have h := Nat.mul_le_mul_left p (show 1 ≤ c by omega)
    rw [mul_one] at h
    have := hp.two_le
    omega
  obtain ⟨hr,hf,hmax⟩ := top_factor269 hpc
  have hlo := hmax p hp ⟨c,rfl⟩
  have hd : P269 (p*c) ∣ p*c := ⟨_,hf.symm⟩
  have hhi : P269 (p*c) ≤ p := by
    rcases hr.dvd_mul.mp hd with h | h
    · exact Nat.le_of_dvd hp.pos h
    · exact hs _ hr h
  have he := le_antisymm hhi hlo
  rw [he] at hf
  have hec := Nat.eq_of_mul_eq_mul_left hp.pos hf
  refine ⟨hec,?_⟩
  change p*c + c269 (p*c) + 1 = (p+1)*c+1
  rw [hec,add_mul,one_mul]

lemma eval_binary_product269 {p : ℕ} (hp : p.Prime) (k : ℕ) :
    c269 (p*2^k) = 2^k ∧ step (p*2^k) = (p+1)*2^k+1 := by
  apply eval_product269 hp (pow_pos (by decide) _)
  intro r hr hd
  rw [prime_divides_two_power269 hr hd]
  exact hp.two_le

lemma lt_pow_two269 (k : ℕ) : k < (2 : ℕ)^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ]
    omega

def Dilates269 (K : ℕ) : Prop :=
  ∀ m : ℕ, K < c269 m → Join269 m (2*m+1)

lemma binary_link269 {K k : ℕ} (H : Dilates269 K) (hk : K ≤ k) :
    Join269 (2^(k+2)) (2^(k+1)) := by
  have hb : K < (2 : ℕ)^k := hk.trans_lt (lt_pow_two269 k)
  obtain ⟨hc3,ht3⟩ := eval_binary_product269 (by decide : Nat.Prime 3) k
  obtain ⟨hc2,_⟩ := eval_binary_product269 Nat.prime_two k
  have ht2 := (eval_binary_product269 Nat.prime_two (k+1)).2
  have he1 : step (2^(k+2)) = 2*(3*2^k)+1 := by
    rw [pow_succ' (2 : ℕ) (k+1),ht2,pow_succ' (2 : ℕ) k]
    ring
  have he2 : step (3*2^k) = 2*(2^(k+1))+1 := by
    rw [ht3,pow_succ' (2 : ℕ) k]
    ring
  have hc2' : c269 (2^(k+1)) = 2^k := by
    rw [pow_succ' (2 : ℕ) k]
    exact hc2
  exact join_trans269
    (join_via_double269 he1 (H _ (by rw [hc3]; exact hb)))
    (join_via_double269 he2 (H _ (by rw [hc2']; exact hb)))

lemma binary_tail269 {K j : ℕ} (H : Dilates269 K) (hj : K+1 ≤ j) :
    Join269 (2^j) (2^(K+1)) := by
  induction j with
  | zero => omega
  | succ j ih =>
    by_cases he : j = K
    · subst j
      exact join_refl269 _
    · have hprev := ih (by omega)
      obtain ⟨k,hk⟩ : ∃ k : ℕ, j = k+1 := ⟨j-1,by omega⟩
      have hlink := binary_link269 H (show K ≤ k by omega)
      rw [hk] at hprev ⊢
      exact join_trans269 hlink hprev

lemma two_power_period269 {p : ℕ} (hp : p.Prime) (h3 : 2 < p) :
    ∃ k : ℕ, 0 < k ∧ k ≤ p ∧ p ∣ (2 : ℕ)^k-1 := by
  have hcard : (Finset.range p).card < (Finset.range (p+1)).card := by simp
  obtain ⟨i,hi,j,hj,hne,he⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard
      (f := fun i : ℕ => (2 : ℕ)^i % p)
      (fun i _ => Finset.mem_range.mpr (Nat.mod_lt _ hp.pos))
  have hi' := Finset.mem_range.mp hi
  have hj' := Finset.mem_range.mp hj
  have pair : ∃ u v : ℕ, u < v ∧ v ≤ p ∧ (2 : ℕ)^u % p = 2^v % p := by
    rcases lt_or_gt_of_ne hne with hl | hl
    · exact ⟨i,j,hl,by omega,he⟩
    · exact ⟨j,i,hl,by omega,he.symm⟩
  obtain ⟨u,v,huv,hvp,hmod⟩ := pair
  let k := v-u
  have hpos : 0 < k := by unfold k; omega
  have hle : k ≤ p := by unfold k; omega
  have hd : p ∣ (2 : ℕ)^v - 2^u := by
    have hu := Nat.mod_add_div ((2 : ℕ)^u) p
    have hv := Nat.mod_add_div ((2 : ℕ)^v) p
    have hsub : (2 : ℕ)^v - 2^u =
        p*(2^v/p) - p*(2^u/p) := by omega
    rw [hsub]
    exact Nat.dvd_sub ⟨_,rfl⟩ ⟨_,rfl⟩
  have hpow : 1 ≤ (2 : ℕ)^k := pow_pos (by decide : 0 < (2 : ℕ)) k
  have hcalc : (2 : ℕ)^u*(2^k-1)+2^u = 2^v := by
    calc
      (2 : ℕ)^u*(2^k-1)+2^u = 2^u*((2^k-1)+1) := by ring
      _ = 2^u*2^k := by rw [Nat.sub_add_cancel hpow]
      _ = 2^v := by rw [← pow_add,show u+k = v by unfold k; omega]
  have hdif : (2 : ℕ)^v - 2^u = 2^u*(2^k-1) := by omega
  rw [hdif] at hd
  rcases hp.dvd_mul.mp hd with h | h
  · have := prime_divides_two_power269 hp h
    omega
  · exact ⟨k,hpos,hle,h⟩

def chain_value269 (r i : ℕ) : ℕ := 2^i*(r-1)+1

lemma prime_chain_break269 {p : ℕ} (hp : p.Prime) :
    ∃ j ≤ p+3, ¬ (chain_value269 p j).Prime := by
  by_cases he : p = 2
  · subst p
    exact ⟨3,by decide,by decide⟩
  have h3 : 2 < p := by have := hp.two_le; omega
  obtain ⟨k,hk,hkp,hd⟩ := two_power_period269 hp h3
  have hk2 := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ))
    (show 1 ≤ k by omega)
  rw [pow_one] at hk2
  have hmul := Nat.mul_le_mul_right (p-1) hk2
  have hs : (2 : ℕ)^k*(p-1)+2^k = 2^k*p := by
    calc
      (2 : ℕ)^k*(p-1)+2^k = 2^k*((p-1)+1) := by ring
      _ = 2^k*p := by rw [Nat.sub_add_cancel (show 1 ≤ p by omega)]
  have hdiv := Nat.dvd_sub
    (show p ∣ (2 : ℕ)^k*p from ⟨2^k,Nat.mul_comm _ _⟩) hd
  have e : (2 : ℕ)^k*p-(2^k-1) = chain_value269 p k := by
    unfold chain_value269
    omega
  rw [e] at hdiv
  refine ⟨k,by omega,?_⟩
  intro hpr
  have h := hpr.eq_one_or_self_of_dvd p hdiv
  unfold chain_value269 at h
  omega

def PrimeClosure269 (B r : ℕ) : Prop :=
  ∃ p i : ℕ, p.Prime ∧ p ≤ B ∧ r = chain_value269 p i ∧
    ∀ j ≤ i, (chain_value269 p j).Prime

lemma closure_base269 {B p : ℕ} (hp : p.Prime) (hb : p ≤ B) :
    PrimeClosure269 B p := by
  have he : chain_value269 p 0 = p := by
    unfold chain_value269
    rw [pow_zero,one_mul]
    have := hp.two_le
    omega
  refine ⟨p,0,hp,hb,he.symm,?_⟩
  intro j hj
  rw [show j = 0 by omega,he]
  exact hp

lemma closure_raise269 {B p q : ℕ} (hq : PrimeClosure269 B q)
    (hp : p.Prime) (he : p+1 = 2*q) : PrimeClosure269 B p := by
  obtain ⟨r,i,hr,hb,hri,hchain⟩ := hq
  have hstep : chain_value269 r (i+1)+1 = 2*chain_value269 r i := by
    unfold chain_value269
    rw [pow_succ]
    ring
  have hnew : p = chain_value269 r (i+1) := by omega
  refine ⟨r,i+1,hr,hb,hnew,?_⟩
  intro j hj
  by_cases hji : j ≤ i
  · exact hchain j hji
  · rw [show j = i+1 by omega,← hnew]
    exact hp

lemma closure_bound269 {B r : ℕ} (h : PrimeClosure269 B r) :
    r ≤ 2^(B+3)*B+1 := by
  obtain ⟨p,i,hp,hb,he,hc⟩ := h
  obtain ⟨j,hj,hnot⟩ := prime_chain_break269 hp
  have hlt : i < j := by
    by_contra! hle
    exact hnot (hc j hle)
  have hpow := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ))
    (show i ≤ B+3 by omega)
  rw [he]
  unfold chain_value269
  exact Nat.add_le_add_right (Nat.mul_le_mul hpow (by omega)) 1

def Pieces269 : ℕ → ℕ → Prop
  | 0, _ => True
  | k+1, n => ∃ a b : ℕ, 1 < a ∧ n = a*b ∧ Pieces269 k b

lemma pieces_lt269 {k n : ℕ} (hn : 0 < n) (h : Pieces269 k n) : k < n := by
  induction k generalizing n with
  | zero => exact hn
  | succ k ih =>
    obtain ⟨a,b,ha,he,hb⟩ := h
    have hb0 : 0 < b := by
      by_contra! hz
      rw [show b = 0 by omega,mul_zero] at he
      omega
    have hi := ih hb0 hb
    have hmul := Nat.mul_le_mul_right b (show 2 ≤ a by omega)
    omega

lemma pieces_mul269 {k a b : ℕ} (ha : 0 < a) (h : Pieces269 k b) :
    Pieces269 k (a*b) := by
  cases k with
  | zero => exact True.intro
  | succ k =>
    obtain ⟨u,v,hu,he,hv⟩ := h
    have hmul := Nat.mul_le_mul_right u (show 1 ≤ a by omega)
    rw [one_mul] at hmul
    exact ⟨a*u,v,by omega,by rw [he,mul_assoc],hv⟩

lemma pieces_strip269 {k p c : ℕ} (hp : p.Prime)
    (h : Pieces269 (k+1) (p*c)) : Pieces269 k c := by
  induction k generalizing c with
  | zero => exact True.intro
  | succ k ih =>
    obtain ⟨a,b,ha,he,hb⟩ := h
    have hd : p ∣ a*b := ⟨c,he.symm⟩
    rcases hp.dvd_mul.mp hd with hda | hdb
    · obtain ⟨u,hu⟩ := hda
      have hu0 : 0 < u := by
        by_contra! hz
        rw [show u = 0 by omega,mul_zero] at hu
        omega
      have hc : c = u*b := by
        apply Nat.eq_of_mul_eq_mul_left hp.pos
        rw [he,hu,mul_assoc]
      rw [hc]
      exact pieces_mul269 hu0 hb
    · obtain ⟨u,hu⟩ := hdb
      have hc : c = a*u := by
        apply Nat.eq_of_mul_eq_mul_left hp.pos
        calc
          p*c = a*b := he
          _ = p*(a*u) := by rw [hu]; ring
      rw [hu] at hb
      exact ⟨a,u,ha,hc,ih hb⟩

lemma pieces_replace269 {k p q c : ℕ} (hp : p.Prime) (hq : 1 < q)
    (h : Pieces269 k (p*c)) : Pieces269 k (q*c) := by
  cases k with
  | zero => exact True.intro
  | succ k => exact ⟨q,c,hq,rfl,pieces_strip269 hp h⟩

lemma pieces_force_prime269 {k p q c : ℕ} (hp : p.Prime) (hq : 1 < q)
    (h : Pieces269 k (p*c)) (hno : ¬ Pieces269 (k+1) (q*c)) :
    q.Prime := by
  by_contra hnp
  obtain ⟨r,hr,hd⟩ := Nat.exists_prime_and_dvd (n := q) (by omega)
  obtain ⟨u,he⟩ := hd
  have hu : 1 < u := by
    by_contra! hle
    have hcases : u = 0 ∨ u = 1 := by omega
    rcases hcases with hz | hz
    · rw [hz,mul_zero] at he
      omega
    · rw [hz,mul_one] at he
      exact hnp (he.symm ▸ hr)
  apply hno
  cases k with
  | zero => exact ⟨q,c,hq,rfl,True.intro⟩
  | succ k =>
    have hc := pieces_strip269 hp h
    exact ⟨r,u*c,hr.one_lt,by rw [he,mul_assoc],⟨u,c,hu,rfl,hc⟩⟩

lemma pieces_upper269 {k n R : ℕ} (hR : 0 < R) (hn : 0 < n)
    (hs : ∀ p : ℕ, p.Prime → p ∣ n → p ≤ R)
    (h : ¬ Pieces269 (k+1) n) : n ≤ R^k := by
  induction k generalizing n with
  | zero =>
    rw [pow_zero]
    by_contra! hgt
    exact h ⟨n,1,hgt,(mul_one n).symm,True.intro⟩
  | succ k ih =>
    by_cases he : n = 1
    · rw [he]
      exact pow_pos hR _
    obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd (n := n) (by omega)
    have hple := hs p hp hd
    obtain ⟨u,hu⟩ := hd
    have hu0 : 0 < u := by
      by_contra! hz
      rw [show u = 0 by omega,mul_zero] at hu
      omega
    have hdu : u ∣ n := ⟨p,hu.trans (Nat.mul_comm _ _)⟩
    have hsmall (r : ℕ) (hr : r.Prime) (hdr : r ∣ u) : r ≤ R :=
      hs r hr (dvd_trans hdr hdu)
    have hno : ¬ Pieces269 (k+1) u := fun h' =>
      h ⟨p,u,hp.one_lt,hu,h'⟩
    have hub := ih hu0 hsmall hno
    calc
      n = p*u := hu
      _ ≤ R*R^k := Nat.mul_le_mul hple hub
      _ = R^(k+1) := (pow_succ' _ _).symm

theorem bounded_replacements269 (B : ℕ) (S : ℕ → Prop)
    (rule : ∀ n : ℕ, B < n → S n → ∃ p q c : ℕ,
      p.Prime ∧ 1 < q ∧ 0 < c ∧ p+1 = 2*q ∧ n = p*c ∧ S (q*c)) :
    ∃ M : ℕ, ∀ n : ℕ, S n → n ≤ M := by
  let Cut (k : ℕ) := ∃ L : ℕ, ∀ n : ℕ, S n → Pieces269 k n → n ≤ L
  have top : Cut (B+1) := by
    have aux (d : ℕ) : ∀ n ≤ d, 0 < n → S n → ¬ Pieces269 (B+1) n := by
      induction d with
      | zero =>
        intro n hn hn0
        omega
      | succ d ih =>
        intro n hnd hn0 hS hparts
        have hlarge := pieces_lt269 hn0 hparts
        obtain ⟨p,q,c,hp,hq,hc,hpq,he,hsm⟩ := rule n (by omega) hS
        have hlt := Nat.mul_lt_mul_of_pos_right (show q < p by omega) hc
        rw [he] at hparts
        exact ih (q*c) (by omega) (Nat.mul_pos (by omega) hc) hsm
          (pieces_replace269 hp hq hparts)
    refine ⟨0,?_⟩
    intro n hs hp
    by_contra! hpos
    exact aux n n le_rfl hpos hs hp
  have down (k : ℕ) (hcut : Cut (k+1)) : Cut k := by
    obtain ⟨L,hL⟩ := hcut
    let A := B+2*L+1
    let R := 2^(A+3)*A+1
    have closed (d : ℕ) : ∀ n ≤ d, 0 < n → S n → Pieces269 k n →
        ∀ r : ℕ, r.Prime → r ∣ n → PrimeClosure269 A r := by
      induction d with
      | zero =>
        intro n hn hn0
        omega
      | succ d ih =>
        intro n hnd hn0 hS hparts r hr hdr
        by_cases hsmall : n ≤ A
        · exact closure_base269 hr ((Nat.le_of_dvd hn0 hdr).trans hsmall)
        have hbig : B+2*L+1 < n := by unfold A at hsmall; omega
        obtain ⟨p,q,c,hp,hq,hc,hpq,he,hsm⟩ := rule n (by omega) hS
        have hlt := Nat.mul_lt_mul_of_pos_right (show q < p by omega) hc
        have hhalf := Nat.mul_lt_mul_of_pos_right (show p < 2*q by omega) hc
        rw [mul_assoc] at hhalf
        have hlarge : L < q*c := by omega
        rw [he] at hparts hdr
        have hm := pieces_replace269 hp hq hparts
        have hno : ¬ Pieces269 (k+1) (q*c) := fun h =>
          hlarge.not_ge (hL (q*c) hsm h)
        have hqp := pieces_force_prime269 hp hq hparts hno
        have prev := ih (q*c) (by omega) (Nat.mul_pos (by omega) hc) hsm hm
        rcases hr.dvd_mul.mp hdr with hdp | hdc
        · have heq := hp.eq_one_or_self_of_dvd r hdp
          have := hr.two_le
          rw [show r = p by omega]
          exact closure_raise269 (prev q hqp ⟨c,rfl⟩) hp hpq
        · exact prev r hr (dvd_mul_of_dvd_right hdc q)
    refine ⟨L+R^k,?_⟩
    intro n hs hk
    by_cases hle : n ≤ L
    · omega
    have hn : 0 < n := by omega
    have hbound (r : ℕ) (hr : r.Prime) (hd : r ∣ n) : r ≤ R :=
      closure_bound269 (closed n n le_rfl hn hs hk r hr hd)
    have hno : ¬ Pieces269 (k+1) n := fun h => hle (hL n hs h)
    have hR : 0 < R := by unfold R; omega
    have hupper := pieces_upper269 hR hn hbound hno
    omega
  have descend (k : ℕ) : Cut k → Cut 0 := by
    induction k with
    | zero => exact fun h => h
    | succ k ih => exact fun h => ih (down k h)
  obtain ⟨M,hM⟩ := descend (B+1) top
  exact ⟨M,fun n hn => hM n hn True.intro⟩

lemma large_cofactor_transfer269 {p q c K : ℕ}
    (hq : 1 < q) (hpq : p+1 = 2*q) (hc : K < c)
    (hbig : 4*K*K < p*c)
    (hs : ∀ r : ℕ, r.Prime → r ∣ c → r ≤ p) : K < c269 (q*c) := by
  have hc0 : 0 < c := by omega
  have hm : 1 < q*c := by
    have h := Nat.mul_le_mul_left q (show 1 ≤ c by omega)
    rw [mul_one] at h
    omega
  obtain ⟨hr,hf,_⟩ := top_factor269 hm
  have hd : P269 (q*c) ∣ q*c := ⟨_,hf.symm⟩
  by_contra! hshort
  rcases hr.dvd_mul.mp hd with hdq | hdc
  · have hle := Nat.le_of_dvd (show 0 < q by omega) hdq
    have hmul := Nat.mul_le_mul hle hshort
    rw [hf] at hmul
    exact (Nat.mul_lt_mul_of_pos_left hc (show 0 < q by omega)).not_ge hmul
  · have hle := Nat.le_of_dvd hc0 hdc
    have hmul := Nat.mul_le_mul hle hshort
    rw [hf,mul_comm c K] at hmul
    have hqK : q ≤ K := by
      by_contra! hgt
      exact (Nat.mul_lt_mul_of_pos_right hgt hc0).not_ge hmul
    have hrp := hs _ hr hdc
    have hlim := Nat.mul_le_mul (show P269 (q*c) ≤ 2*K by omega) hshort
    rw [hf] at hlim
    have hlim' := Nat.mul_le_mul_left 2 hlim
    rw [show 2*(2*K*K) = 4*K*K by ring] at hlim'
    have he : 2*(q*c) = p*c+c := by
      rw [← mul_assoc,← hpq,add_mul,one_mul]
    omega

lemma big_product269 {n a b K : ℕ} (ha : K < a) (hb : K < b)
    (he : n = a*b) (hn : 1 < n) : K < c269 n := by
  obtain ⟨hp,hf,_⟩ := top_factor269 hn
  have hd : P269 n ∣ a*b := ⟨c269 n,he.symm.trans hf.symm⟩
  by_contra! hle
  rcases hp.dvd_mul.mp hd with hda | hdb
  · have h1 := Nat.le_of_dvd (show 0 < a by omega) hda
    have h2 := Nat.mul_le_mul h1 hle
    have h3 := Nat.mul_lt_mul_of_pos_left hb (show 0 < a by omega)
    omega
  · have h1 := Nat.le_of_dvd (show 0 < b by omega) hdb
    have h2 := Nat.mul_le_mul h1 hle
    have h3 := Nat.mul_lt_mul_of_pos_left ha (show 0 < b by omega)
    rw [mul_comm b a] at h3
    omega

lemma late_large_cofactor269 (a K M : ℕ) :
    ∃ i : ℕ, M < (step^[i]) a ∧ K < c269 ((step^[i]) a) := by
  classical
  let x (i : ℕ) := (step^[i]) a
  let T := (2*K+1).factorial
  let b := a+2*M+(2*K+1)*(K+1)+3
  let m := T*b
  have ht : 0 < T := Nat.factorial_pos _
  have hm : a+2*M+(2*K+1)*(K+1)+3 ≤ m := by
    have h := Nat.mul_le_mul_right b (show 1 ≤ T by omega)
    rw [one_mul] at h
    exact h
  have hs (i : ℕ) : x (i+1) = x i+c269 (x i)+1 := by
    change (step^[i+1]) a = _
    rw [Function.iterate_succ_apply']
    rfl
  have hlow (i : ℕ) : a+i ≤ x i := by
    induction i with
    | zero => exact le_rfl
    | succ i ih => rw [hs]; omega
  have hex : ∃ i : ℕ, m+K+1 ≤ x i := by
    exact ⟨m+K+1,by have := hlow (m+K+1); omega⟩
  let i := Nat.find hex
  have hi : m+K+1 ≤ x i := Nat.find_spec hex
  have hi0 : i ≠ 0 := by
    intro he
    rw [he] at hi
    change m+K+1 ≤ a at hi
    omega
  obtain ⟨j,hj⟩ : ∃ j : ℕ, i = j+1 := ⟨i-1,by omega⟩
  have hprev : ¬ m+K+1 ≤ x j := Nat.find_min hex (show j < i by omega)
  have hstep : x i = x j+c269 (x j)+1 := by rw [hj,hs]
  have hcj : c269 (x j) ≤ x j := Nat.div_le_self _ _
  have hmj : M < x j := by omega
  by_cases hlarge : K < c269 (x j)
  · exact ⟨j,hmj,hlarge⟩
  let r := x i-m
  have hr : K < r ∧ r ≤ 2*K+1 := by unfold r; omega
  have rd : r ∣ T := Nat.dvd_factorial (by omega) hr.2
  have rm : r ∣ m := dvd_mul_of_dvd_left rd _
  have hx : x i = m+r := by unfold r; omega
  obtain ⟨u,hu⟩ := dvd_add rm (dvd_refl r)
  have hb : K < u := by
    by_contra! hle
    have h := Nat.mul_le_mul hr.2 (show u ≤ K+1 by omega)
    omega
  exact ⟨i,show M < x i by omega,big_product269 (n := x i) hr.1 hb (hx.trans hu) (by omega)⟩

lemma bounded_exception269 {K : ℕ} (H : Dilates269 K) :
    ∃ M : ℕ, ∀ n : ℕ, K < c269 n → ¬ Join269 n (2^(K+1)) → n ≤ M := by
  let R := (2 : ℕ)^(K+1)
  let B := 4*K*K+R+2
  let S (n : ℕ) := K < c269 n ∧ ¬ Join269 n R
  have rule (n : ℕ) (hn : B < n) (hs : S n) :
      ∃ p q c : ℕ, p.Prime ∧ 1 < q ∧ 0 < c ∧ p+1 = 2*q ∧
        n = p*c ∧ S (q*c) := by
    obtain ⟨hc,hbad⟩ := hs
    have hn1 : 1 < n := lt_of_le_of_lt ((show 1 ≤ 2 by decide).trans (Nat.le_add_left _ _)) hn
    obtain ⟨hp,hf,hmax⟩ := top_factor269 hn1
    have hne : P269 n ≠ 2 := by
      intro he
      obtain ⟨j,hj⟩ := binary_value269 hn1 he
      have hR : R < n := by unfold B at hn; omega
      have hkj : K+1 ≤ j := by
        by_contra! hlt
        have hle := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ))
          (show j ≤ K+1 by omega)
        unfold R at hR
        omega
      apply hbad
      rw [hj]
      exact binary_tail269 H hkj
    have hodd : ¬ 2 ∣ P269 n := by
      intro hd
      have := hp.eq_one_or_self_of_dvd 2 hd
      omega
    obtain ⟨q,hq⟩ : 2 ∣ P269 n+1 := by omega
    have hp2 := hp.two_le
    have hq1 : 1 < q := by omega
    have hdc : c269 n ∣ n := ⟨P269 n,hf.symm.trans (Nat.mul_comm _ _)⟩
    have hsmall (r : ℕ) (hr : r.Prime) (hd : r ∣ c269 n) : r ≤ P269 n :=
      hmax r hr (dvd_trans hd hdc)
    have hbig : 4*K*K < P269 n*c269 n := by
      rw [hf]
      exact lt_of_le_of_lt ((Nat.le_add_right _ R).trans (Nat.le_add_right _ 2)) hn
    have hnew := large_cofactor_transfer269 hq1 hq hc hbig hsmall
    have he : step n = 2*(q*c269 n)+1 := by
      calc
        step n = n+c269 n+1 := rfl
        _ = (P269 n+1)*c269 n+1 := by rw [add_mul,one_mul,hf]
        _ = 2*(q*c269 n)+1 := by rw [hq,mul_assoc]
    have hj := join_via_double269 he (H _ hnew)
    refine ⟨P269 n,q,c269 n,hp,hq1,by omega,hq,hf.symm,hnew,?_⟩
    intro hg
    exact hbad (join_trans269 hj hg)
  obtain ⟨M,hM⟩ := bounded_replacements269 B S rule
  exact ⟨M,fun n hc hb => hM n ⟨hc,hb⟩⟩

theorem dilation_iff269 : Full269 ↔ ∃ K : ℕ, Dilates269 K := by
  constructor
  · intro h
    refine ⟨0,?_⟩
    intro m hm
    have hc : c269 m ≤ m := Nat.div_le_self _ _
    obtain ⟨i,j,he⟩ := h m (2*m+1) (by omega) (by omega)
    exact ⟨i,j,he 0⟩
  · rintro ⟨K,H⟩
    obtain ⟨M,hM⟩ := bounded_exception269 H
    have good (a : ℕ) : Join269 a (2^(K+1)) := by
      obtain ⟨i,hi,hc⟩ := late_large_cofactor269 a K M
      have hj : Join269 ((step^[i]) a) (2^(K+1)) := by
        by_contra hbad
        exact hi.not_ge (hM _ hc hbad)
      exact join_trans269 (show Join269 a ((step^[i]) a) from ⟨i,0,rfl⟩) hj
    intro a b _ _
    obtain ⟨i,j,he⟩ := join_trans269 (good a) (join_symm269 (good b))
    refine ⟨i,j,fun k => ?_⟩
    rw [Nat.add_comm i k,Nat.add_comm j k,
      Function.iterate_add_apply step k i,Function.iterate_add_apply step k j,he]

theorem dilation_obstruction269 (h : ¬ Full269) (K : ℕ) :
    ∃ m : ℕ, K < c269 m ∧ ¬ Join269 m (2*m+1) ∧
      ∀ p : ℕ, p.Prime → m < p →
        step (p*m) = p*m+m+1 ∧
        (¬ Join269 m (p*m) ∨ ¬ Join269 (2*m+1) (p*m+m+1)) := by
  classical
  have hn : ¬ Dilates269 K := fun hd => h (dilation_iff269.mpr ⟨K,hd⟩)
  unfold Dilates269 at hn
  push Not at hn
  obtain ⟨m,hm,hbad⟩ := hn
  have hcm : c269 m ≤ m := Nat.div_le_self _ _
  have hm0 : 0 < m := by omega
  refine ⟨m,hm,hbad,?_⟩
  intro p hp hmp
  have hs (r : ℕ) (_ : r.Prime) (hd : r ∣ m) : r ≤ p :=
    (Nat.le_of_dvd hm0 hd).trans hmp.le
  have he := (eval_product269 hp hm0 hs).2
  rw [add_mul,one_mul] at he
  refine ⟨he,?_⟩
  by_cases hj : Join269 m (p*m)
  · right
    intro hj'
    have hlink : Join269 (p*m) (p*m+m+1) := ⟨1,0,he⟩
    exact hbad (join_trans269 (join_trans269 hj hlink) (join_symm269 hj'))
  · exact Or.inl hj

end OMA.S_oeis_a269304
