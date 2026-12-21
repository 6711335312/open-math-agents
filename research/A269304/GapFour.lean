-- Partial results for A269304. Independent Lean 4.33.1 file.
-- AI-assisted research, @6711335312. Apache-2.0.
import OMAStatements.S_oeis_a269304
import Mathlib

/-!
A269304. Separation of odd states in short orbit blocks.
The results concern local obstructions only. The full conjecture is open.
The final examples explicitly relax the greatest-prime condition.
-/
open OMA.S_oeis_a269304

namespace GapFour269

def largest (n : ℕ) := max 1 (n.primeFactors.sup id)
def third (n : ℕ) := step (step (step n))

lemma odd_step_bounds {n : ℕ} (hn : 1 < n) (ho : n % 2 = 1) :
    n + 2 ≤ step n ∧ 3 * step n ≤ 4 * n + 3 ∧ step n % 2 = 1 := by
  obtain ⟨p, hp, he⟩ := Finset.exists_mem_eq_sup n.primeFactors
    (Nat.nonempty_primeFactors.mpr hn) id
  change n.primeFactors.sup id = p at he
  have hpr := Nat.prime_of_mem_primeFactors hp
  have hd := Nat.dvd_of_mem_primeFactors hp
  have hf : p * (n / p) = n := Nat.mul_div_cancel' hd
  have h2 := hpr.two_le
  have hnp : ¬ 2 ∣ p := fun h => (show ¬ 2 ∣ n by omega) (dvd_trans h hd)
  have hnc : ¬ 2 ∣ n / p := by
    intro h
    have hc : n / p ∣ n := ⟨p, hf.symm.trans (Nat.mul_comm _ _)⟩
    exact (show ¬ 2 ∣ n by omega) (dvd_trans h hc)
  have h3 := Nat.mul_le_mul_right (n / p) (show 3 ≤ p by omega)
  rw [hf] at h3
  unfold step
  rw [he, max_eq_right hpr.one_le]
  omega

theorem three_step_window {x : ℕ} (hx : 1 < x) (ho : x % 2 = 1) :
    x + 6 ≤ third x ∧ 27 * third x ≤ 64 * x + 111 ∧ third x % 2 = 1 := by
  obtain ⟨h1,b1,o1⟩ := odd_step_bounds hx ho
  obtain ⟨h2,b2,o2⟩ := odd_step_bounds (show 1 < step x by omega) o1
  obtain ⟨h3,b3,o3⟩ := odd_step_bounds (show 1 < step (step x) by omega) o2
  unfold third
  omega

lemma odd_nondivisibility {y z : ℕ} (hlt : y < z) (hub : z < 3*y)
    (hz : z % 2 = 1) : ¬ y ∣ z := by
  rintro ⟨k,hk⟩
  have hk1 : 1 < k := by
    by_contra! h
    have hh := Nat.mul_le_mul_left y h
    rw [mul_one] at hh
    omega
  have hk3 : k < 3 := by
    by_contra! h
    have hh := Nat.mul_le_mul_left y h
    rw [mul_comm y 3] at hh
    omega
  rw [show k = 2 by omega] at hk
  omega

lemma odd_prime_in_quotient {n d : ℕ} (hn : 1 < n) (ho : n % 2 = 1)
    (hd : d ∣ n) (hlt : d < n) :
    ∃ q : ℕ, q.Prime ∧ 3 ≤ q ∧ q ≤ largest n ∧ q ∣ n / d := by
  have he : d * (n / d) = n := Nat.mul_div_cancel' hd
  have hne : n / d ≠ 1 := by
    intro h
    rw [h,mul_one] at he
    omega
  obtain ⟨q,hq,hqd⟩ := Nat.exists_prime_and_dvd hne
  have hdiv : q ∣ n := dvd_trans hqd ⟨d, he.symm.trans (Nat.mul_comm _ _)⟩
  have ht := hq.two_le
  have hodd : ¬ 2 ∣ q := fun h => (show ¬ 2 ∣ n by omega) (dvd_trans h hdiv)
  have hm := Nat.mem_primeFactors.mpr ⟨hq,hdiv,by omega⟩
  have hqle : q ≤ n.primeFactors.sup id := Finset.le_sup (f := id) hm
  exact ⟨q,hq,by omega,hqle.trans (le_max_right _ _),hqd⟩

/-- After cancellation both sides still have an odd prime, and they differ. -/
theorem distinct_residual_primes {y z : ℕ} (hy : 1 < y) (oy : y % 2 = 1)
    (oz : z % 2 = 1) (hlt : y < z) (hub : z < 3*y) :
    ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ 3 ≤ r ∧ 3 ≤ s ∧
      r ≤ largest y ∧ s ≤ largest z ∧ r ≠ s ∧
      r ∣ y / Nat.gcd y z ∧ s ∣ z / Nat.gcd y z := by
  have hl := Nat.gcd_dvd_left y z
  have hr := Nat.gcd_dvd_right y z
  have hd : Nat.gcd y z < y := by
    have hle := Nat.le_of_dvd (show 0 < y by omega) hl
    by_contra! h
    rw [le_antisymm hle h] at hr
    exact odd_nondivisibility hlt hub oz hr
  obtain ⟨r,rp,r3,rl,rd⟩ := odd_prime_in_quotient hy oy hl hd
  obtain ⟨s,sp,s3,sl,sd⟩ := odd_prime_in_quotient (by omega) oz hr (hd.trans hlt)
  refine ⟨r,s,rp,sp,r3,s3,rl,sl,?_,rd,sd⟩
  intro he
  subst s
  exact Nat.not_coprime_of_dvd_of_dvd rp.one_lt rd sd
    (Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_left z (by omega)))

/-- A common greatest prime at the two specified positions cannot be 3.
This applies to every odd intermediate start in the indicated interval. -/
theorem short_block_prime_barrier {x y : ℕ} (hx : 1 < x) (ho : x % 2 = 1)
    (hy : x + 2 ≤ y) (oy : y % 2 = 1) (hlt : y < third x) :
    5 ≤ max (largest y) (largest (third x)) := by
  obtain ⟨_,hb,oz⟩ := three_step_window hx ho
  obtain ⟨r,s,rp,sp,r3,s3,rl,sl,hne,_,_⟩ :=
    distinct_residual_primes (by omega) oy oz hlt (by omega)
  have rn : r ≠ 4 := by intro h; subst r; exact (by decide : ¬ Nat.Prime 4) rp
  have sn : s ≠ 4 := by intro h; subst s; exact (by decide : ¬ Nat.Prime 4) sp
  omega

theorem common_extreme_prime {x p : ℕ} (hx : 1 < x) (ho : x % 2 = 1)
    (hstart : largest (x+2) = p) (hend : largest (third x) = p) : 5 ≤ p := by
  have h := (three_step_window hx ho).1
  have hbound := short_block_prime_barrier hx ho (y := x+2) le_rfl (by omega) (by omega)
  rwa [hstart,hend,max_self] at hbound

/-- The relaxed rule accepts any prime divisor. -/
def hop (p x y : ℕ) : Prop :=
  p.Prime ∧ ∃ c : ℕ, x = p*c ∧ y = (p+1)*c+1

def path4 (a b c d x z : ℕ) : Prop :=
  ∃ i j k : ℕ, hop a x i ∧ hop b i j ∧ hop c j k ∧ hop d k z

lemma hop_formula {p x y : ℕ} (h : hop p x y) :
    p ∣ x ∧ y = x + x/p + 1 := by
  obtain ⟨hp,c,rfl,rfl⟩ := h
  refine ⟨dvd_mul_right _ _,?_⟩
  rw [Nat.mul_div_cancel_left _ hp.pos, add_mul, one_mul]

theorem relaxed_bca (t : ℕ) :
    ∃ x z : ℕ, t < x ∧ x % 2 = 1 ∧
      path4 29 107 19 3 x z ∧ path4 3 107 19 29 (x+2) (z+2) := by
  refine ⟨(353742*t+204073),(518400*t+299069),by omega,by omega,?_,?_⟩
  · refine ⟨(365940*t+211111),(369360*t+213085),(388800*t+224301),?_,?_,?_,?_⟩
    · exact ⟨by decide,(12198*t+7037),by ring,by ring⟩
    · exact ⟨by decide,(3420*t+1973),by ring,by ring⟩
    · exact ⟨by decide,(19440*t+11215),by ring,by ring⟩
    · exact ⟨by decide,(129600*t+74767),by ring,by ring⟩
  · refine ⟨(471656*t+272101),(476064*t+274645),(501120*t+289101),?_,?_,?_,?_⟩
    · exact ⟨by decide,(117914*t+68025),by ring,by ring⟩
    · exact ⟨by decide,(4408*t+2543),by ring,by ring⟩
    · exact ⟨by decide,(25056*t+14455),by ring,by ring⟩
    · exact ⟨by decide,(17280*t+9969),by ring,by ring⟩

theorem relaxed_cab (t : ℕ) :
    ∃ x z : ℕ, t < x ∧ x % 2 = 1 ∧
      path4 277 17 19 3 x z ∧ path4 3 19 277 17 (x+2) (z+2) := by
  refine ⟨(536826*t+93349),(800640*t+139229),by omega,by omega,?_,?_⟩
  · refine ⟨(538764*t+93687),(570456*t+99199),(600480*t+104421),?_,?_,?_,?_⟩
    · exact ⟨by norm_num,(1938*t+337),by ring,by ring⟩
    · exact ⟨by decide,(31692*t+5511),by ring,by ring⟩
    · exact ⟨by decide,(30024*t+5221),by ring,by ring⟩
    · exact ⟨by decide,(200160*t+34807),by ring,by ring⟩
  · refine ⟨(715768*t+124469),(753440*t+131021),(756160*t+131495),?_,?_,?_,?_⟩
    · exact ⟨by decide,(178942*t+31117),by ring,by ring⟩
    · exact ⟨by decide,(37672*t+6551),by ring,by ring⟩
    · exact ⟨by norm_num,(2720*t+473),by ring,by ring⟩
    · exact ⟨by decide,(44480*t+7735),by ring,by ring⟩

theorem relaxed_cba (t : ℕ) :
    ∃ x z : ℕ, t < x ∧ x % 2 = 1 ∧
      path4 67 59 17 5 x z ∧ path4 5 17 59 67 (x+2) (z+2) := by
  refine ⟨(672010*t+372453),(881280*t+488443),by omega,by omega,?_,?_⟩
  · refine ⟨(682040*t+378013),(693600*t+384421),(734400*t+407035),?_,?_,?_,?_⟩
    · exact ⟨by decide,(10030*t+5559),by ring,by ring⟩
    · exact ⟨by decide,(11560*t+6407),by ring,by ring⟩
    · exact ⟨by decide,(40800*t+22613),by ring,by ring⟩
    · exact ⟨by decide,(146880*t+81407),by ring,by ring⟩
  · refine ⟨(806412*t+446947),(853848*t+473239),(868320*t+481261),?_,?_,?_,?_⟩
    · exact ⟨by decide,(134402*t+74491),by ring,by ring⟩
    · exact ⟨by decide,(47436*t+26291),by ring,by ring⟩
    · exact ⟨by decide,(14472*t+8021),by ring,by ring⟩
    · exact ⟨by decide,(12960*t+7183),by ring,by ring⟩

end GapFour269

