import Mathlib.Tactic

-- A269304. Standalone extension of the reduction in PR #307180.
-- Step definition from @MMexicann, open-math-agents (Apache-2.0).
-- https://oeis.org/A269304
namespace A269304

def step (n : ℕ) : ℕ :=
  n + n / max 1 (n.primeFactors.sup id) + 1

def Meet (a b : ℕ) := ∃ i j : ℕ, (step^[i]) a = (step^[j]) b

theorem Meet.trans {a b d : ℕ} (h : Meet a b) (k : Meet b d) : Meet a d := by
  obtain ⟨i,j,h⟩ := h
  obtain ⟨u,v,k⟩ := k
  refine ⟨u+i,j+v,?_⟩
  rw [Function.iterate_add_apply, Function.iterate_add_apply, h, ← k]
  exact Function.Commute.iterate_iterate_self step _ _ _

theorem Meet.symm {a b : ℕ} (h : Meet a b) : Meet b a := by
  obtain ⟨i,j,h⟩ := h
  exact ⟨j,i,h.symm⟩

theorem move (n : ℕ) : Meet n (step n) := ⟨1,0,rfl⟩

private theorem prime_step {p : ℕ} (hp : p.Prime) : step p = p+2 := by
  simp [step, hp.primeFactors, max_eq_right hp.one_le, Nat.div_self hp.pos]

private theorem primes (h : ∀ p : ℕ, 3 < p → p.Prime → ¬ (p+2).Prime →
    ∃ i j : ℕ, (step^[i]) p = (step^[j]) 1) {p : ℕ} (hp : p.Prime) (hl : 3 < p) :
    ∃ i j : ℕ, (step^[i]) p = (step^[j]) 1 := by
  have away (r : ℕ) (hr : r.Prime) (hlt : 3 < r) : r % 3 ≠ 0 := by
    intro hz
    have := hr.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero hz)
    omega
  by_cases hq : (p+2).Prime
  · apply (move p).trans
    rw [prime_step hp]
    apply h _ (by omega) hq
    intro hr
    have := away p hp hl
    have hq' := away _ hq (by omega)
    have hr' := away _ hr (by omega)
    omega
  · exact h p hl hp hq

private theorem factor (n : ℕ) (hn : 1 ≤ n) :
    let p := max 1 (n.primeFactors.sup id)
    p * (n / p) = n ∧ (n / p = 1 → n = 1 ∨ n.Prime) := by
  by_cases he : n = 1
  · subst n
    simp
  obtain ⟨p,hp,hs⟩ := Finset.exists_mem_eq_sup n.primeFactors
    (Nat.nonempty_primeFactors.mpr (by omega)) id
  have hprime := Nat.prime_of_mem_primeFactors hp
  change n.primeFactors.sup id = p at hs
  have hm := Nat.mul_div_cancel' (Nat.dvd_of_mem_primeFactors hp)
  simp only [hs, max_eq_right hprime.one_le]
  refine ⟨hm, fun h => Or.inr ?_⟩
  rw [h, mul_one] at hm
  exact hm ▸ hprime

private theorem odd_next {n : ℕ} (hn : n % 2 = 1) : step n % 2 = 1 := by
  let p := max 1 (n.primeFactors.sup id)
  have hm : p * (n / p) = n := (factor n (by omega)).1
  have hk : n / p % 2 = 1 := by
    by_contra hh
    have hz : n / p % 2 = 0 := by omega
    have : (p * (n / p)) % 2 = 0 := by rw [Nat.mul_mod, hz]; simp
    rw [hm] at this
    omega
  change (n + n / p + 1) % 2 = 1
  omega

/-- Equal consecutive cofactors must divide the unit increment. -/
private theorem equal_cofactor {m p q k : ℕ} (hm : p * k = m)
    (hn : q * k = m + k + 1) : k = 1 := by
  have hd : k ∣ m+k+1 := ⟨q, by rw [mul_comm, hn]⟩
  have he : k ∣ m := ⟨p, by rw [mul_comm, hm]⟩
  have hf := Nat.dvd_sub hd (dvd_add he (dvd_refl k))
  rw [Nat.add_sub_cancel_left] at hf
  exact Nat.eq_one_of_dvd_one hf

/-- The last prime in a run of odd primes spaced two apart. -/
def H1 : Prop :=
  ∀ p : ℕ, 3 < p → p.Prime → ¬ (p+2).Prime →
    ∃ i j : ℕ, (step^[i]) p = (step^[j]) 1

/-- At a composite cofactor minimum, meet a smaller-cofactor odd orbit.
The new starting value need not be smaller than n. -/
def H2 : Prop :=
  let g := fun n : ℕ => max 1 (n.primeFactors.sup id)
  let c := fun n : ℕ => n / g n
  ∀ n : ℕ, 1 < n → n % 2 = 1 → ¬ n.Prime →
    g (step n) ≤ g n → c n < c (step n) →
    (∀ m : ℕ, m % 2 = 1 → step m = n → c n < c m) →
    ∃ m : ℕ, m % 2 = 1 ∧ c m < c n ∧ ∃ i j : ℕ, (step^[i]) n = (step^[j]) m


def PrimeAccess := ∀ a : ℕ, a % 2 = 1 → ∃ p : ℕ, p.Prime ∧ p % 2 = 1 ∧ Meet a p

theorem descent_iff : H2 ↔ PrimeAccess := by
  classical
  constructor
  · intro hvalley a ha
    let meets := fun n : ℕ => ∃ p : ℕ, p.Prime ∧ p % 2 = 1 ∧ Meet n p
    have transfer {u v : ℕ} (h : Meet u v) (k : meets v) : meets u := by
      obtain ⟨p,hp,ho,hv⟩ := k
      exact ⟨p,hp,ho,h.trans hv⟩
    let g := fun n : ℕ => max 1 (n.primeFactors.sup id)
    let c := fun n : ℕ => n / g n
    change meets a
    by_contra hbad
    have hex : ∃ k : ℕ, ∃ n, n % 2 = 1 ∧ ¬ meets n ∧ c n = k :=
      ⟨c a,a,ha,hbad,rfl⟩
    obtain ⟨n,ho,hno,he⟩ := Nat.find_spec hex
    have low (m : ℕ) (odd : m % 2 = 1) (bad : ¬ meets m) : c n ≤ c m :=
      he.le.trans (Nat.find_min' hex ⟨m,odd,bad,rfl⟩)
    have hn : 1 < n := by
      by_contra h
      have : n = 1 := by omega
      subst n
      exact hno ⟨3, by decide, by decide, 1,0,by change step 1 = 3; simp [step]⟩
    have hnp : ¬ n.Prime := by
      intro hp
      exact hno ⟨n,hp,ho,0,0,rfl⟩
    have hnfac : g n * c n = n := (factor n (by omega)).1
    have hne : c n ≠ 1 := by
      intro heq
      exact hnp (((factor n (by omega)).2 heq).resolve_left (by omega))
    have hnxt := odd_next ho
    have hf : g (step n) * c (step n) = n + c n + 1 :=
      (factor (step n) (by omega)).1
    have rise : c n < c (step n) := by
      apply lt_of_le_of_ne (low _ hnxt (fun h => hno (transfer (move n) h)))
      intro eq
      rw [← eq] at hf
      exact hne (equal_cofactor hnfac hf)
    have drop : g (step n) ≤ g n := by
      by_contra! h
      have hmul := Nat.mul_le_mul h rise
      have hg : 1 ≤ g n := le_max_left _ _
      nlinarith
    have parents (m : ℕ) (hm : m % 2 = 1) (hs : step m = n) : c n < c m := by
      have bad : ¬ meets m := by
        intro h
        exact hno (transfer (by rw [← hs]; exact (move m).symm) h)
      apply lt_of_le_of_ne (low m hm bad)
      intro eq
      have fm : g m * c m = m := (factor m (by omega)).1
      have fn : g n * c m = m + c m + 1 := by
        conv_lhs => rw [← eq, hnfac]
        exact hs.symm
      exact hne (eq.trans (equal_cofactor fm fn))
    obtain ⟨m,hm,lt,i,j,hij⟩ := hvalley n hn ho hnp drop rise parents
    have good : meets m := by
      by_contra bad
      exact (not_lt_of_ge (low m hm bad)) lt
    exact hno (transfer ⟨i,j,hij⟩ good)
  · intro h n hn ho hnp _ _ _
    obtain ⟨p,hp,hpo,hmeet⟩ := h n ho
    refine ⟨p,hpo,?_,hmeet⟩
    let g := max 1 (n.primeFactors.sup id)
    have he : g * (n / g) = n := (factor n (by omega)).1
    have hne : n / g ≠ 1 := fun e => hnp (((factor n (by omega)).2 e).resolve_left (by omega))
    have hz : n / g ≠ 0 := by
      intro h0
      rw [h0,mul_zero] at he
      omega
    have ep : p / max 1 (p.primeFactors.sup id) = 1 := by
      simp [hp.primeFactors, max_eq_right hp.one_le, Nat.div_self hp.pos]
    change p / max 1 (p.primeFactors.sup id) < n / g
    rw [ep]
    exact lt_of_le_of_ne (Nat.one_le_iff_ne_zero.mpr hz) (Ne.symm hne)

theorem eventually_odd (n : ℕ) (hn : 1 ≤ n) : ∃ m : ℕ, m % 2 = 1 ∧ Meet n m := by
  by_cases ho : n % 2 = 1
  · exact ⟨n,ho,0,0,rfl⟩
  by_cases ht : n = 2
  · subst n
    refine ⟨7,by decide,2,0,?_⟩
    change step (step 2) = 7
    rw [prime_step (by decide : Nat.Prime 2)]
    have h4 : (4 : ℕ).primeFactors = {2} := by
      rw [show 4 = (2 : ℕ)*2 by rfl,Nat.primeFactors_mul (by decide) (by decide)]
      simp [Nat.prime_two.primeFactors]
    change step 4 = 7
    simp [step,h4]
  refine ⟨step n,?_,move n⟩
  obtain ⟨p,hp,hg⟩ := Finset.exists_mem_eq_sup n.primeFactors
    (Nat.nonempty_primeFactors.mpr (by omega)) id
  change n.primeFactors.sup id = p at hg
  have pp := Nat.prime_of_mem_primeFactors hp
  have hm := Nat.mul_div_cancel' (Nat.dvd_of_mem_primeFactors hp)
  unfold step
  rw [hg,max_eq_right pp.one_le]
  have hd : 2 ∣ n / p := by
    have hn2 : 2 ∣ n := by omega
    rw [← hm] at hn2
    rcases Nat.prime_two.dvd_mul.mp hn2 with h|h
    · have ep : p = 2 := by have := pp.eq_one_or_self_of_dvd 2 h; omega
      rw [ep]
      obtain ⟨r,hr,hd⟩ := Nat.exists_prime_and_dvd (n := n / 2) (by omega)
      have hmem := Nat.mem_primeFactors.mpr ⟨hr, dvd_trans hd (Nat.div_dvd_of_dvd (by omega : 2 ∣ n)) , by omega⟩
      have hle : r ≤ n.primeFactors.sup id := Finset.le_sup (f := id) hmem
      have := hr.two_le
      rwa [show r = 2 by omega] at hd
    · exact h
  omega

def Full := ∀ a b : ℕ, 1 ≤ a → 1 ≤ b →
    ∃ i j : ℕ, ∀ k : ℕ, (step^[i+k]) a = (step^[j+k]) b

theorem exact_split : Full ↔ H1 ∧ H2 := by
  constructor
  · intro h
    have meet (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) : Meet a b := by
      obtain ⟨i,j,he⟩ := h a b ha hb
      exact ⟨i,j,he 0⟩
    refine ⟨fun p hp _ _ => meet p 1 (by omega) le_rfl, descent_iff.mpr ?_⟩
    intro a ha
    exact ⟨3,by decide,by decide,meet a 3 (by omega) (by decide)⟩
  · rintro ⟨h1,h2⟩ a b ha hb
    have good (n : ℕ) (hn : 1 ≤ n) : Meet n 1 := by
      obtain ⟨m,ho,hm⟩ := eventually_odd n hn
      obtain ⟨p,hp,hpo,hmp⟩ := descent_iff.mp h2 m ho
      apply (hm.trans hmp).trans
      by_cases hl : 3 < p
      · exact primes h1 hp hl
      have := hp.two_le
      rw [show p = 3 by omega]
      exact ⟨0,1,by change 3 = step 1; simp [step]⟩
    obtain ⟨i,j,h⟩ := (good a ha).trans (good b hb).symm
    refine ⟨i,j,fun k => ?_⟩
    rw [Nat.add_comm i, Nat.add_comm j, Function.iterate_add_apply, Function.iterate_add_apply,h]

/-- A prime two below any visited value gives a prime-orbit witness. -/
theorem prime_parent {a p i : ℕ} (hp : p.Prime)
    (h : (step^[i]) a = p+2) : Meet a p :=
  ⟨i,1,by change (step^[i]) a = step p; rw [prime_step hp,h]⟩

end A269304

#print axioms A269304.exact_split
#print axioms A269304.descent_iff
