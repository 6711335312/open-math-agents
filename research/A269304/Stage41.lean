-- A269304 | Partial results only. The coalescence conjecture remains open.
-- Standalone snapshot. Check separately with the OMA statement module built.
-- AI-assisted Lean 4.33.1 proof, @6711335312. Apache-2.0.
import OMAStatements.S_oeis_a269304
open OMA.S_oeis_a269304

namespace OMA.S_oeis_a269304

def topL269 (n : ℕ) : ℕ := max 1 (n.primeFactors.sup id)

lemma factorL269 {n : ℕ} (hn : 1 < n) :
    (topL269 n).Prime ∧ topL269 n * (n / topL269 n) = n := by
  obtain ⟨p,hp,he⟩ := Finset.exists_mem_eq_sup n.primeFactors
    (Nat.nonempty_primeFactors.mpr hn) id
  change n.primeFactors.sup id = p at he
  have pp := Nat.prime_of_mem_primeFactors hp
  unfold topL269
  rw [he,max_eq_right pp.one_le]
  exact ⟨pp,Nat.mul_div_cancel' (Nat.dvd_of_mem_primeFactors hp)⟩

lemma power_topL269 {p r k : ℕ} (hp : p.Prime) (hr : r.Prime)
    (hrp : r < p) : 1 < p*r^k ∧ topL269 (p*r^k) = p := by
  have hpow : 0 < r^k := pow_pos hr.pos _
  have hmul := Nat.mul_le_mul_left p (show 1 ≤ r^k by omega)
  rw [mul_one] at hmul
  have hp2 := hp.two_le
  have hn : 1 < p*r^k := by omega
  refine ⟨hn,?_⟩
  let q := topL269 (p*r^k)
  have hq : q.Prime := (factorL269 hn).1
  have hdiv : q ∣ p*r^k := ⟨p*r^k/q,(factorL269 hn).2.symm⟩
  have pm : p ∈ (p*r^k).primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hp,⟨r^k,rfl⟩,by omega⟩
  have pl : p ≤ (p*r^k).primeFactors.sup id := Finset.le_sup (f := id) pm
  have aux (j : ℕ) : q ∣ r^j → q ≤ r := by
    induction j with
    | zero =>
      intro h
      rw [pow_zero] at h
      have := Nat.eq_one_of_dvd_one h
      have := hq.two_le
      omega
    | succ j ih =>
      intro h
      rw [pow_succ] at h
      rcases hq.dvd_mul.mp h with h | h
      · exact ih h
      · exact Nat.le_of_dvd hr.pos h
  apply le_antisymm _ (pl.trans (le_max_right _ _))
  change q ≤ p
  rcases hq.dvd_mul.mp hdiv with h | h
  · exact Nat.le_of_dvd hp.pos h
  · exact (aux k h).trans hrp.le

lemma divisor_powerL269 {a m r k : ℕ} (hr : r.Prime) (hd : a ∣ m*r^k) :
    ∃ b j : ℕ, b ∣ m ∧ j ≤ k ∧ a = b*r^j := by
  induction k generalizing a with
  | zero =>
    rw [pow_zero,mul_one] at hd
    exact ⟨a,0,hd,le_rfl,by simp⟩
  | succ k ih =>
    rw [pow_succ,← Nat.mul_assoc] at hd
    obtain ⟨v,hv⟩ := hd
    have hrv : r ∣ a*v := ⟨m*r^k,by rw [← hv,Nat.mul_comm (m*r^k) r]⟩
    rcases hr.dvd_mul.mp hrv with h | h
    · obtain ⟨a',ha⟩ := h
      have rem : a' ∣ m*r^k := by
        refine ⟨v,Nat.eq_of_mul_eq_mul_left hr.pos ?_⟩
        rw [Nat.mul_comm r (m*r^k),hv,ha,Nat.mul_assoc r a' v]
      obtain ⟨b,j,hb,hj,he⟩ := ih rem
      refine ⟨b,j+1,hb,by omega,?_⟩
      rw [ha,he,Nat.mul_comm r (b*r^j),pow_succ,Nat.mul_assoc b (r^j) r]
    · obtain ⟨v',he⟩ := h
      have rem : a ∣ m*r^k := by
        refine ⟨v',Nat.eq_of_mul_eq_mul_left hr.pos ?_⟩
        rw [Nat.mul_comm r (m*r^k),hv,he,Nat.mul_left_comm a r v']
      obtain ⟨b,j,hb,hj,ha⟩ := ih rem
      exact ⟨b,j,hb,by omega,ha⟩

lemma higher_parentL269 {x y : ℕ} (hx : 1 < x) (hxy : x < y)
    (he : step y = step x) :
    (topL269 y).Prime ∧ topL269 x < topL269 y ∧
      topL269 y+1 ∣ step x-1 := by
  obtain ⟨_,fx⟩ := factorL269 hx
  obtain ⟨py,fy⟩ := factorL269 (show 1 < y by omega)
  have eq : y+y/topL269 y+1 = x+x/topL269 x+1 := he
  refine ⟨py,?_,y/topL269 y,?_⟩
  · by_contra! h
    have hm := Nat.mul_le_mul h (show y/topL269 y ≤ x/topL269 x by omega)
    rw [fx,fy] at hm
    omega
  · rw [← he]
    change y+y/topL269 y+1-1 = (topL269 y+1)*(y/topL269 y)
    rw [Nat.add_sub_cancel,Nat.add_mul,one_mul,fy]

lemma shifted_divisorL269 {p q r m k : ℕ} (hp : p.Prime) (hr : r.Prime)
    (hm : p+1 = 2*m) (hq : q.Prime) (hl : p < q)
    (hd : q+1 ∣ 2*(m*r^k)) :
    ∃ b j : ℕ, b ∣ m ∧ 0 < j ∧ j ≤ k ∧ q+1 = 2*b*r^j := by
  have hp2 := hp.two_le
  have even : 2 ∣ q+1 := by
    by_contra h
    have h2 : 2 ∣ q := by omega
    have := hq.eq_one_or_self_of_dvd 2 h2
    omega
  obtain ⟨a,ha⟩ := even
  rw [ha] at hd
  obtain ⟨v,hv⟩ := hd
  have da : a ∣ m*r^k := by
    refine ⟨v,Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) ?_⟩
    rw [hv,Nat.mul_assoc]
  obtain ⟨b,j,hb,hj,he⟩ := divisor_powerL269 hr da
  have pos : 0 < j := by
    by_contra h
    rw [show j = 0 by omega,pow_zero,mul_one] at he
    have := Nat.le_of_dvd (by omega : 0 < m) hb
    omega
  refine ⟨b,j,hb,pos,hj,?_⟩
  rw [ha,he,Nat.mul_assoc]

theorem empty_gapL269 {p r m k : ℕ} (hp : p.Prime) (hr : r.Prime)
    (hrp : r < p) (hm : p+1 = 2*m)
    (avoid : ∀ b j : ℕ, b ∣ m → 0 < j → j ≤ k → ¬ (2*b*r^j-1).Prime)
    {x : ℕ} (lo : p*r^k < x) (hi : x < step (p*r^k)) (i : ℕ) :
    (step^[i]) x ≠ step (p*r^k) := by
  obtain ⟨hn,ht⟩ := power_topL269 (k := k) hp hr hrp
  have fac := (factorL269 hn).2
  rw [ht] at fac
  have div : p*r^k/p = r^k := Nat.eq_of_mul_eq_mul_left hp.pos fac
  have shift : step (p*r^k)-1 = 2*(m*r^k) := by
    change p*r^k+p*r^k/topL269 (p*r^k)+1-1 = 2*(m*r^k)
    rw [ht,div,Nat.add_sub_cancel]
    calc
      _ = (p+1)*r^k := by rw [Nat.add_mul,one_mul]
      _ = _ := by rw [hm,Nat.mul_assoc]
  have mono (j : ℕ) : x ≤ (step^[j]) x := by
    induction j with
    | zero => exact le_rfl
    | succ j ih =>
      rw [Function.iterate_succ_apply']
      have grow (y : ℕ) : y ≤ step y :=
        Nat.le_trans (Nat.le_add_right y (y / topL269 y)) (Nat.le_succ _)
      exact ih.trans (grow ((step^[j]) x))
  cases i with
  | zero => exact hi.ne
  | succ i =>
    rw [Function.iterate_succ_apply']
    intro he
    obtain ⟨hq,hl,hd⟩ := higher_parentL269 hn (lo.trans_le (mono i)) he
    rw [ht] at hl
    rw [shift] at hd
    obtain ⟨b,j,hb,hj,hk,eq⟩ := shifted_divisorL269 hp hr hm hq hl hd
    apply avoid b j hb hj hk
    rw [← eq,Nat.add_sub_cancel]
    exact hq

end OMA.S_oeis_a269304
