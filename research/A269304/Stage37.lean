-- A269304 | Partial results only. The coalescence conjecture remains open.
-- Standalone snapshot. Check separately with the OMA statement module built.
-- AI-assisted Lean 4.33.1 proof, @6711335312. Apache-2.0.
import OMAStatements.S_oeis_a269304
import Mathlib.Data.Finset.Card
open OMA.S_oeis_a269304

namespace OMA.S_oeis_a269304

def topWindowJ269 (x r d w p : ℕ) : Prop :=
  ∃ c : ℕ, p*c ≤ x ∧ x ≤ p*c+r ∧ d ≤ c+1 ∧ c ≤ d+w+r

lemma topWindow_orderJ269 {x r d w b p q : ℕ}
    (big : b*(b*(w+r+1)+r)+r < x) (hpq : p < q) (hqb : q ≤ b)
    (hp : topWindowJ269 x r d w p) (hq : topWindowJ269 x r d w q) :
    False := by
  obtain ⟨u,_,hu,_,hu'⟩ := hp
  obtain ⟨v,hv,hx,hv',_⟩ := hq
  have h1 := Nat.mul_le_mul_right v (show p+1 ≤ q by omega)
  have h2 := Nat.mul_le_mul_left p (show u ≤ v+(w+r+1) by omega)
  rw [Nat.add_mul,one_mul] at h1
  rw [Nat.mul_add] at h2
  have h3 := Nat.mul_le_mul_right (w+r+1) (hpq.le.trans hqb)
  have hvb : v ≤ b*(w+r+1)+r := by omega
  have h4 := Nat.mul_le_mul hqb hvb
  omega

lemma pair_alternativeJ269 {x r d w n p q : ℕ}
    (hn : 1 < n) (hl : n ≤ x) (hr : x ≤ n+r)
    (hp : p.Prime) (hq : q.Prime) (hlt : q < p) (hd : p*q ∣ n)
    (lo : x+d ≤ step n) (hi : step n ≤ x+d+w) :
    topWindowJ269 x r d w p ∨
      ∃ k : ℕ, d ≤ p*q*k+1 ∧ p*q*k ≤ d+w+r := by
  obtain ⟨l,hm,he⟩ := Finset.exists_mem_eq_sup n.primeFactors
    (Nat.nonempty_primeFactors.mpr hn) id
  change n.primeFactors.sup id = l at he
  have hprime := Nat.prime_of_mem_primeFactors hm
  obtain ⟨a,ha⟩ := hd
  have hpn : p ∣ n := ⟨q*a,by rw [ha,Nat.mul_assoc]⟩
  have hpm : p ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hp,hpn,by omega⟩
  have hpl : p ≤ n.primeFactors.sup id := Finset.le_sup (f := id) hpm
  rw [he] at hpl
  let c := n/l
  have fac : l*c = n := Nat.mul_div_cancel' (Nat.dvd_of_mem_primeFactors hm)
  have hs : step n = n+c+1 := by
    unfold step
    rw [he,max_eq_right hprime.one_le]
  have lc : d ≤ c+1 := by omega
  have uc : c ≤ d+w+r := by omega
  by_cases heq : p = l
  · left
    rw [heq]
    exact ⟨c,fac.le.trans hl,by omega,lc,uc⟩
  have hprod : l ∣ p*q*a := by
    rw [← ha]
    exact Nat.dvd_of_mem_primeFactors hm
  have hla : l ∣ a := by
    rcases hprime.dvd_mul.mp hprod with h | h
    · rcases hprime.dvd_mul.mp h with h | h
      · have := Nat.le_of_dvd hp.pos h
        omega
      · have := Nat.le_of_dvd hq.pos h
        omega
    · exact h
  obtain ⟨k,hk⟩ := hla
  have hc : c = p*q*k := by
    apply Nat.eq_of_mul_eq_mul_left hprime.pos
    rw [fac,ha,hk,Nat.mul_left_comm (p*q) l k]
  exact Or.inr ⟨k,by omega,by omega⟩

theorem pair_capJ269 (s t : Finset (ℕ × ℕ)) (a : ℕ × ℕ → ℕ)
    (x r d w b L : ℕ) (big : b*(b*(w+r+1)+r)+r < x)
    (data : ∀ i ∈ s, 1 < a i ∧ a i ≤ x ∧ x ≤ a i+r ∧ i.1 ≤ b ∧
      Nat.Prime i.1 ∧ Nat.Prime i.2 ∧ i.2 < i.1 ∧ i.1*i.2 ∣ a i)
    (rows : ∀ p : ℕ, (s.filter (fun i => i.1 = p)).card ≤ L)
    (res : ∀ i ∈ s, ∀ k : ℕ, d ≤ i.1*i.2*k+1 →
      i.1*i.2*k ≤ d+w+r → i ∈ t) :
    (s.filter (fun i => x+d ≤ step (a i) ∧ step (a i) ≤ x+d+w)).card ≤
      L+t.card := by
  classical
  have row : ∃ p : ℕ, ∀ q ≤ b, topWindowJ269 x r d w q → q = p := by
    by_cases h : ∃ p : ℕ, p ≤ b ∧ topWindowJ269 x r d w p
    · obtain ⟨p,hp,he⟩ := h
      refine ⟨p,?_⟩
      intro q hq hq'
      rcases lt_trichotomy q p with h | h | h
      · exact (topWindow_orderJ269 big h hp hq' he).elim
      · exact h
      · exact (topWindow_orderJ269 big h hq he hq').elim
    · exact ⟨0,fun q hq he => (h ⟨q,hq,he⟩).elim⟩
  obtain ⟨p,hp⟩ := row
  let u := s.filter (fun i => i.1 = p)
  have bound : (u ∪ t).card ≤ L+t.card :=
    (Finset.card_union_le u t).trans (Nat.add_le_add (rows p) le_rfl)
  apply le_trans _ bound
  apply Finset.card_le_card
  intro i hi
  obtain ⟨his,lo,up⟩ := Finset.mem_filter.mp hi
  obtain ⟨hn,hl,hr,hb,h1,h2,hlt,hd⟩ := data i his
  apply Finset.mem_union.mpr
  rcases pair_alternativeJ269 hn hl hr h1 h2 hlt hd lo up with h | ⟨k,hk,hu⟩
  · exact Or.inl (Finset.mem_filter.mpr ⟨his,hp _ hb h⟩)
  · exact Or.inr (res i his k hk hu)

end OMA.S_oeis_a269304
