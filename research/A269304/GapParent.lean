-- A269304 | Partial results only. The coalescence conjecture remains open.
-- Standalone snapshot. Check separately with the OMA statement module built.
-- AI-assisted Lean 4.33.1 proof, @6711335312. Apache-2.0.
import OMAStatements.S_oeis_a269304
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
open OMA.S_oeis_a269304
namespace OMA.S_oeis_a269304

def peakR269 (n : ℕ) := max 1 (n.primeFactors.sup id)

lemma peak_factorR269 {n : ℕ} (hn : 1 < n) :
    (peakR269 n).Prime ∧ peakR269 n * (n / peakR269 n) = n := by
  obtain ⟨p,hp,he⟩ := Finset.exists_mem_eq_sup n.primeFactors
    (Nat.nonempty_primeFactors.mpr hn) id
  change n.primeFactors.sup id = p at he
  have pp := Nat.prime_of_mem_primeFactors hp
  unfold peakR269
  rw [he,max_eq_right pp.one_le]
  exact ⟨pp,Nat.mul_div_cancel' (Nat.dvd_of_mem_primeFactors hp)⟩

lemma imageR269 {n : ℕ} (hn : 1 < n) :
    step n = (peakR269 n+1)*(n/peakR269 n)+1 := by
  rw [add_mul,one_mul,(peak_factorR269 hn).2]
  rfl

theorem gap_parentR269 {n q : ℕ} (hn : 1 < n) (hq : q.Prime) :
    (∃ m, n < m ∧ m < step n ∧ step m = step n ∧ peakR269 m = q) ↔
      peakR269 n < q ∧ q+1 ∣ step n-1 := by
  let p := peakR269 n
  let d := n/p
  have hpd : p*d = n := (peak_factorR269 hn).2
  have dpos : 0 < d := Nat.pos_of_ne_zero (by intro hz; rw [hz,mul_zero] at hpd; omega)
  have hs : step n = n+d+1 := rfl
  constructor
  · rintro ⟨m,hm,_,he,hq'⟩
    have hi := imageR269 (hn.trans hm)
    rw [hq', he] at hi
    have hd : m/q < d := by
      change m + m/peakR269 m + 1 = step n at he
      rw [hq'] at he
      omega
    refine ⟨?_, ⟨m/q,by omega⟩⟩
    by_contra! h
    have hf := (peak_factorR269 (hn.trans hm)).2
    rw [hq'] at hf
    have bound := (Nat.mul_le_mul h hd.le).trans hpd.le
    rw [hf] at bound
    exact hm.not_ge bound
  · rintro ⟨hlt,e,he⟩
    have hmul : (p+1)*d = (q+1)*e := by
      rw [imageR269 hn, Nat.add_sub_cancel] at he
      exact he
    have hepos : 0 < e := by
      by_contra! hz
      rw [show e = 0 by omega,mul_zero] at he
      exact (Nat.mul_pos (Nat.succ_pos p) dpos).ne' (hmul.trans (by rw [show e = 0 by omega,mul_zero]))
    have hed : e < d := by
      by_contra! hh
      have bad := Nat.mul_lt_mul_of_pos_right (Nat.succ_lt_succ hlt) hepos
      exact (bad.trans_le (hmul.ge.trans (Nat.mul_le_mul_left (p+1) hh))).false
    have hme : n+d = q*e+e := by
      rw [add_mul,add_mul,one_mul,one_mul,hpd] at hmul
      exact hmul
    have hm : n < q*e := by omega
    have ht : peakR269 (q*e) = q := by
      unfold peakR269
      apply le_antisymm
      · refine max_le hq.one_le (Finset.sup_le ?_)
        intro l hl
        have pl := Nat.prime_of_mem_primeFactors hl
        change l ≤ q
        rcases pl.dvd_mul.mp (Nat.dvd_of_mem_primeFactors hl) with h|h
        · exact Nat.le_of_dvd hq.pos h
        have ld : l ∣ n+d := hme.symm ▸ (show l ∣ q*e+e from dvd_add (dvd_mul_of_dvd_right h _) h)
        have rewriteN : n+d = (p+1)*d := by rw [Nat.succ_mul,hpd]
        rw [rewriteN] at ld
        rcases pl.dvd_mul.mp ld with h'|h'
        · exact (Nat.le_of_dvd (Nat.succ_pos p) h').trans hlt
        have ln : l ∣ n := dvd_trans h' (show d ∣ n from ⟨p,by rw [mul_comm,hpd]⟩)
        exact (Finset.le_sup (f := id) (Nat.mem_primeFactors.mpr ⟨pl,ln,by omega⟩)).trans
          ((le_max_right _ _).trans hlt.le)
      · exact le_max_of_le_right (Finset.le_sup (f := id)
          (Nat.mem_primeFactors.mpr ⟨hq,dvd_mul_right q e,by omega⟩))
    refine ⟨q*e,hm,by omega,?_,ht⟩
    rw [imageR269 (hn.trans hm),ht,Nat.mul_div_cancel_left _ hq.pos,← hmul]
    exact (imageR269 hn).symm

end OMA.S_oeis_a269304
