-- A269304 | Partial results only. The coalescence conjecture remains open.
-- Standalone snapshot. Check separately with the OMA statement module built.
-- AI-assisted Lean 4.33.1 proof, @6711335312. Apache-2.0.
import OMAStatements.S_oeis_a269304
import Mathlib
open OMA.S_oeis_a269304

namespace OMA.S_oeis_a269304

def topB269 (n : ℕ) : ℕ := max 1 (n.primeFactors.sup id)

def coB269 (n : ℕ) : ℕ := n / topB269 n

def selectedB269 (n : ℕ) (S : Finset ℕ) : ℕ :=
  ∏ i ∈ S, topB269 ((step^[i]) n)

lemma stepB269 (n : ℕ) : step n = n+coB269 n+1 := rfl

lemma factorB269 {n : ℕ} (hn : 1 < n) :
    (topB269 n).Prime ∧ topB269 n*coB269 n = n := by
  obtain ⟨p,hp,he⟩ := Finset.exists_mem_eq_sup n.primeFactors
    (Nat.nonempty_primeFactors.mpr hn) id
  change n.primeFactors.sup id = p at he
  have h := Nat.prime_of_mem_primeFactors hp
  unfold coB269 topB269
  rw [he,max_eq_right h.one_le]
  exact ⟨h,Nat.mul_div_cancel' (Nat.dvd_of_mem_primeFactors hp)⟩

lemma partsB269 {n : ℕ} (hn : 1 < n) :
    0 < coB269 n ∧ 2*coB269 n ≤ n := by
  obtain ⟨hp,hf⟩ := factorB269 hn
  have hm := Nat.mul_le_mul_right (coB269 n) hp.two_le
  refine ⟨?_,by omega⟩
  by_contra! h
  rw [show coB269 n = 0 by omega,mul_zero] at hf
  omega

lemma orbit_boundsB269 {n : ℕ} (hn : 1 < n) (i : ℕ) :
    n ≤ (step^[i]) n ∧ (step^[i]) n ≤ 2^i*n := by
  induction i with
  | zero => simp
  | succ i ih =>
    have hz : 1 < (step^[i]) n := hn.trans_le ih.1
    have hc := (partsB269 hz).2
    have hm := Nat.mul_le_mul_left 2 ih.2
    rw [Function.iterate_succ_apply',stepB269,pow_succ]
    rw [show 2^i*2*n = 2*(2^i*n) by ring]
    omega

lemma selected_posB269 (n : ℕ) (S : Finset ℕ) : 0 < selectedB269 n S := by
  unfold selectedB269
  apply Finset.prod_pos
  intro i _
  exact lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)

lemma selected_insertB269 {n i : ℕ} {S : Finset ℕ} (hi : i ∉ S) :
    selectedB269 n (insert i S) = topB269 ((step^[i]) n)*selectedB269 n S := by
  unfold selectedB269
  rw [Finset.prod_insert hi]

lemma selected_affineB269 {n F : ℕ} (hn : 1 < n) (hF : 0 < F) (k : ℕ) :
    ∀ S : Finset ℕ, S ⊆ Finset.range k →
      (∀ i : ℕ, i < k → i ∉ S → coB269 ((step^[i]) n)+1 ≤ F) →
      ∃ B E : ℕ, 0 < B ∧ (0 < k → 0 < E) ∧
        selectedB269 n S * ((step^[k]) n) = B*n+E ∧
        E+selectedB269 n S*F ≤ 2^k*(selectedB269 n S*F) := by
  induction k with
  | zero =>
    intro S _ _
    exact ⟨selectedB269 n S,0,selected_posB269 _ _,by omega,by simp,by simp⟩
  | succ k ih =>
    intro S hS hout
    let z := (step^[k]) n
    have hz : 1 < z := hn.trans_le (orbit_boundsB269 hn k).1
    rw [Function.iterate_succ_apply']
    by_cases hk : k ∈ S
    · let U := S.erase k
      have hku : k ∉ U := by simp [U]
      have hsub : U ⊆ Finset.range k := by
        intro i hi
        obtain ⟨hne,hmem⟩ := Finset.mem_erase.mp hi
        have := Finset.mem_range.mp (hS hmem)
        exact Finset.mem_range.mpr (by omega)
      have hu (i : ℕ) (hi : i < k) (hni : i ∉ U) :
          coB269 ((step^[i]) n)+1 ≤ F := by
        apply hout i (by omega)
        intro hin
        exact hni (Finset.mem_erase.mpr ⟨by omega,hin⟩)
      obtain ⟨B,E,hb,_,he,hbound⟩ := ih U hsub hu
      let A := selectedB269 n U
      let p := topB269 z
      have hp : 0 < p := (factorB269 hz).1.pos
      have ha : 0 < A := selected_posB269 n U
      have hf : p*coB269 z = z := (factorB269 hz).2
      have ep : selectedB269 n S = p*A := by
        have es : S = insert k U := (Finset.insert_erase hk).symm
        exact (congrArg (selectedB269 n) es).trans (selected_insertB269 hku)
      have hform : p*step z = (p+1)*z+p := by
        rw [stepB269,mul_add,mul_add,hf,mul_one,add_mul,one_mul]
      change A*z = B*n+E at he
      change E+A*F ≤ 2^k*(A*F) at hbound
      rw [ep]
      refine ⟨(p+1)*B,(p+1)*E+p*A,Nat.mul_pos (by omega) hb,?_,?_,?_⟩
      · intro _
        have := Nat.mul_pos hp ha
        omega
      · change p*A*step z = (p+1)*B*n+((p+1)*E+p*A)
        calc
          p*A*step z = A*(p*step z) := by ring
          _ = (p+1)*(A*z)+p*A := by rw [hform]; ring
          _ = _ := by rw [he]; ring
      · have h1 := Nat.mul_le_mul_right E (show p+1 ≤ 2*p by omega)
        have h2 := Nat.mul_le_mul_left (p*A) (show 1 ≤ F by omega)
        rw [mul_one] at h2
        calc
          (p+1)*E+p*A+p*A*F ≤ 2*p*E+p*A*F+p*A*F :=
            Nat.add_le_add (Nat.add_le_add h1 h2) le_rfl
          _ = 2*p*(E+A*F) := by ring
          _ ≤ 2*p*(2^k*(A*F)) := Nat.mul_le_mul_left _ hbound
          _ = 2^(k+1)*(p*A*F) := by rw [pow_succ]; ring
    · have hsub : S ⊆ Finset.range k := by
        intro i hi
        have hlt := Finset.mem_range.mp (hS hi)
        have hne : i ≠ k := by intro h; subst i; exact hk hi
        exact Finset.mem_range.mpr (by omega)
      obtain ⟨B,E,hb,_,he,hbound⟩ := ih S hsub
        (fun i hi hni => hout i (by omega) hni)
      let A := selectedB269 n S
      let d := coB269 z+1
      have ha : 0 < A := selected_posB269 _ _
      have hd : 0 < d := by unfold d; omega
      have hdF : d ≤ F := hout k (by omega) hk
      have hs : step z = z+d := by rw [stepB269]; unfold d; omega
      change A*z = B*n+E at he
      change E+A*F ≤ 2^k*(A*F) at hbound
      refine ⟨B,E+A*d,hb,?_,?_,?_⟩
      · intro _
        have := Nat.mul_pos ha hd
        omega
      · change A*step z = B*n+(E+A*d)
        rw [hs,mul_add,he,add_assoc]
      · change E+A*d+A*F ≤ 2^(k+1)*(A*F)
        have hmul := Nat.mul_le_mul_left A hdF
        calc
          E+A*d+A*F ≤ 2*(E+A*F) := by omega
          _ ≤ 2*(2^k*(A*F)) := Nat.mul_le_mul_left _ hbound
          _ = _ := by rw [pow_succ]; ring

lemma selected_upperB269 {n k r a d F : ℕ} {S : Finset ℕ}
    (hn : 1 < n) (hk : 0 < k) (hr : 0 < r) (hF : 0 < F)
    (hrel : r*((step^[k]) n)+d = a*n) (hsub : S ⊆ Finset.range k)
    (hout : ∀ i : ℕ, i < k → i ∉ S → coB269 ((step^[i]) n)+1 ≤ F) :
    n ≤ selectedB269 n S*(2^k*r*F+d) := by
  obtain ⟨B,E,_,hE,he,hbound⟩ := selected_affineB269 hn hF k S hsub hout
  let A := selectedB269 n S
  change A*((step^[k]) n) = B*n+E at he
  change E+A*F ≤ 2^k*(A*F) at hbound
  have hd : n ∣ r*(A*((step^[k]) n))+A*d := by
    refine ⟨A*a,?_⟩
    calc
      _ = A*(r*((step^[k]) n)+d) := by ring
      _ = _ := by rw [hrel]; ring
  rw [he,mul_add,add_assoc] at hd
  have hd0 : n ∣ r*(B*n) := ⟨r*B,by ring⟩
  have hdiv : n ∣ r*E+A*d := (Nat.dvd_add_iff_right hd0).mpr hd
  have hpos := Nat.mul_pos hr (hE hk)
  have he0 : E ≤ 2^k*(A*F) := by omega
  calc
    n ≤ r*E+A*d := Nat.le_of_dvd (by omega) hdiv
    _ ≤ r*(2^k*(A*F))+A*d := Nat.add_le_add (Nat.mul_le_mul_left _ he0) le_rfl
    _ = A*(2^k*r*F+d) := by ring

lemma extend_selectedB269 {n k r a d : ℕ} {S : Finset ℕ}
    (hn : 1 < n) (hk : 0 < k) (hr : 0 < r)
    (hrel : r*((step^[k]) n)+d = a*n)
    (hsub : S ⊆ Finset.range k) (hlt : S.card < k) :
    ∃ i : ℕ, i < k ∧ i ∉ S ∧
      topB269 ((step^[i]) n) ≤ (2^(k+1)*2^k*(r+d))*selectedB269 n S := by
  classical
  let U := Finset.range k \ S
  have hne : U.Nonempty := by
    by_contra h
    have rev : Finset.range k ⊆ S := by
      intro i hi
      by_contra hiS
      exact h ⟨i,Finset.mem_sdiff.mpr ⟨hi,hiS⟩⟩
    have hcard := Finset.card_le_card rev
    rw [Finset.card_range] at hcard
    omega
  obtain ⟨i,hi,hmax⟩ := Finset.exists_mem_eq_sup U hne
    (fun j : ℕ => coB269 ((step^[j]) n))
  obtain ⟨hi0,hiS⟩ := Finset.mem_sdiff.mp hi
  have hik := Finset.mem_range.mp hi0
  let c := coB269 ((step^[i]) n)
  let p := topB269 ((step^[i]) n)
  let A := selectedB269 n S
  have hzi := orbit_boundsB269 hn i
  have hz : 1 < (step^[i]) n := hn.trans_le hzi.1
  have hc : 0 < c := (partsB269 hz).1
  have hf : p*c = (step^[i]) n := (factorB269 hz).2
  have hout (j : ℕ) (hj : j < k) (hjS : j ∉ S) :
      coB269 ((step^[j]) n)+1 ≤ 2*c := by
    have hmem : j ∈ U := Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr hj,hjS⟩
    have hle : coB269 ((step^[j]) n) ≤ c :=
      (Finset.le_sup (f := fun t : ℕ => coB269 ((step^[t]) n)) hmem).trans hmax.le
    omega
  have hu := selected_upperB269 hn hk hr (show 0 < 2*c by omega) hrel hsub hout
  have hone : 1 ≤ 2^k*(2*c) := Nat.mul_pos (pow_pos (by decide) _) (by omega)
  have hd := Nat.mul_le_mul_right d hone
  rw [one_mul] at hd
  have hx : n ≤ A*(2^(k+1)*(r+d)*c) := by
    calc
      n ≤ A*(2^k*r*(2*c)+d) := hu
      _ ≤ A*(2^k*r*(2*c)+2^k*(2*c)*d) :=
        Nat.mul_le_mul_left _ (Nat.add_le_add le_rfl hd)
      _ = _ := by rw [pow_succ]; ring
  have hpc : p*c ≤ 2^k*n := by
    rw [hf]
    exact hzi.2.trans (Nat.mul_le_mul_right _
      (Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hik.le))
  have hmul : p*n ≤ (2^(k+1)*2^k*(r+d)*A)*n := by
    calc
      p*n ≤ p*(A*(2^(k+1)*(r+d)*c)) := Nat.mul_le_mul_left _ hx
      _ = (2^(k+1)*(r+d)*A)*(p*c) := by ring
      _ ≤ (2^(k+1)*(r+d)*A)*(2^k*n) := Nat.mul_le_mul_left _ hpc
      _ = _ := by ring
  refine ⟨i,hik,hiS,?_⟩
  change p ≤ 2^(k+1)*2^k*(r+d)*A
  by_contra! hgt
  exact (Nat.mul_lt_mul_of_pos_right hgt (show 0 < n by omega)).not_ge hmul

theorem rational_spacingB269 {n k r a d : ℕ}
    (hn : 1 < n) (hk : 0 < k) (hr : 0 < r)
    (hrel : r*((step^[k]) n)+d = a*n) :
    n ≤ (2^(k+1)*2^k*(r+d))^(2^k) := by
  classical
  let C := 2^(k+1)*2^k*(r+d)
  have build (j : ℕ) (hj : j ≤ k) :
      ∃ S : Finset ℕ, S ⊆ Finset.range k ∧ S.card = j ∧
        selectedB269 n S*C ≤ C^(2^j) := by
    induction j with
    | zero =>
      exact ⟨∅,Finset.empty_subset _,by simp,by simp [selectedB269]⟩
    | succ j ih =>
      obtain ⟨S,hS,hcard,hprod⟩ := ih (by omega)
      obtain ⟨i,hi,hiS,hp⟩ := extend_selectedB269 hn hk hr hrel hS (by omega)
      change topB269 ((step^[i]) n) ≤ C*selectedB269 n S at hp
      refine ⟨insert i S,Finset.insert_subset (Finset.mem_range.mpr hi) hS,
        by rw [Finset.card_insert_of_notMem hiS,hcard],?_⟩
      rw [selected_insertB269 hiS]
      calc
        topB269 ((step^[i]) n)*selectedB269 n S*C ≤
            (C*selectedB269 n S)*selectedB269 n S*C :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hp)
        _ = (selectedB269 n S*C)^2 := by ring
        _ ≤ (C^(2^j))^2 := Nat.pow_le_pow_left hprod 2
        _ = C^(2^(j+1)) := by rw [pow_succ (2 : ℕ) j,pow_mul]
  obtain ⟨S,hS,hcard,hprod⟩ := build k le_rfl
  have he : S = Finset.range k := Finset.eq_of_subset_of_card_le hS
    (by rw [Finset.card_range,hcard])
  have hout (i : ℕ) (hi : i < k) (hiS : i ∉ S) :
      coB269 ((step^[i]) n)+1 ≤ 1 := by
    rw [he] at hiS
    exact False.elim (hiS (Finset.mem_range.mpr hi))
  have hu := selected_upperB269 hn hk hr (by decide : 0 < (1 : ℕ)) hrel hS hout
  have hp : 1 ≤ (2 : ℕ)^k := pow_pos (by decide : 0 < (2 : ℕ)) k
  have hp' : 1 ≤ (2 : ℕ)^(k+1) := pow_pos (by decide : 0 < (2 : ℕ)) (k+1)
  have hd := Nat.mul_le_mul_right d hp
  rw [one_mul] at hd
  have hc : 2^k*r*1+d ≤ C := by
    calc
      _ ≤ 2^k*(r+d) := by rw [mul_one,mul_add]; omega
      _ ≤ 2^(k+1)*(2^k*(r+d)) := by
        have h := Nat.mul_le_mul_right (2^k*(r+d)) hp'
        rw [one_mul] at h
        exact h
      _ = C := by unfold C; ring
  exact hu.trans ((Nat.mul_le_mul_left _ hc).trans hprod)

theorem gcd_spacingB269 {n k : ℕ} (hn : 1 < n) (hk : 0 < k) :
    n ≤ (2^(k+1)*2^k*(n / Nat.gcd n ((step^[k]) n)))^(2^k) := by
  let y := (step^[k]) n
  let g := Nat.gcd n y
  have hx : g*(n/g) = n := Nat.mul_div_cancel' (Nat.gcd_dvd_left n y)
  have hy : g*(y/g) = y := Nat.mul_div_cancel' (Nat.gcd_dvd_right n y)
  have hr : 0 < n/g := by
    apply Nat.pos_of_ne_zero
    intro h
    rw [h,mul_zero] at hx
    omega
  have he : (n/g)*y+0 = (y/g)*n := by
    calc
      (n/g)*y+0 = (n/g)*(g*(y/g)) := by rw [hy,add_zero]
      _ = (y/g)*(g*(n/g)) := by ring
      _ = _ := by rw [hx]
  have h := rational_spacingB269 (n := n) (k := k) (a := y/g) (d := 0) hn hk hr he
  rw [add_zero] at h
  exact h

theorem no_multiple_returnB269 {n k : ℕ} (hn : 1 < n) (hk : 0 < k)
    (hbig : (2^(k+1)*2^k)^(2^k) < n) : ¬ n ∣ (step^[k]) n := by
  rintro ⟨a,ha⟩
  have he : 1*((step^[k]) n)+0 = a*n := by rw [one_mul,add_zero,ha,mul_comm]
  have h := rational_spacingB269 hn hk (by decide : 0 < (1 : ℕ)) he
  rw [add_zero,mul_one] at h
  omega

lemma floor_powerB269 {x L e : ℕ} (he : 0 < e) (hL : L^e ≤ x) :
    ∃ t : ℕ, L ≤ t ∧ t^e ≤ x ∧ x < (t+1)^e := by
  classical
  have hex : ∃ j : ℕ, x < j^e := by
    have hm := Nat.pow_le_pow_right (show 0 < x+1 by omega) (show 1 ≤ e by omega)
    rw [pow_one] at hm
    exact ⟨x+1,by omega⟩
  have hi := Nat.find_spec hex
  have hlt : L < Nat.find hex := by
    by_contra! h
    have := Nat.pow_le_pow_left h e
    omega
  obtain ⟨t,ht⟩ : ∃ t : ℕ, Nat.find hex = t+1 := ⟨Nat.find hex-1,by omega⟩
  have hp := Nat.find_min hex (show t < Nat.find hex by omega)
  rw [ht] at hi
  exact ⟨t,by omega,by omega,hi⟩

lemma empty_bandB269 (f : ℕ → ℕ) {t R : ℕ} (ht : 0 < t) (hR : 0 < R)
    (k : ℕ) : ∃ i : ℕ, i ≤ k ∧ ∀ j : ℕ, j < k →
      f j ≤ t^(R^i) ∨ t^(R^(i+1)) ≤ f j := by
  classical
  by_contra hno
  have bad (i : ℕ) (hi : i < k+1) :
      ∃ j : ℕ, j < k ∧ t^(R^i) < f j ∧ f j < t^(R^(i+1)) := by
    by_contra hn
    apply hno
    refine ⟨i,by omega,?_⟩
    intro j hj
    by_cases h : f j ≤ t^(R^i)
    · exact Or.inl h
    · exact Or.inr (le_of_not_gt (fun hlt => hn ⟨j,hj,by omega,hlt⟩))
  choose! j hj hlow hhigh using bad
  have distinct (u v : ℕ) (hu : u < k+1) (hv : v < k+1) (hlt : u < v) :
      j u ≠ j v := by
    intro he
    have hpow := Nat.pow_le_pow_right ht
      (Nat.pow_le_pow_right hR (show u+1 ≤ v by omega))
    have h1 := hhigh u hu
    have h2 := hlow v hv
    rw [he] at h1
    omega
  have card : (Finset.range k).card < (Finset.range (k+1)).card := by simp
  obtain ⟨u,hu,v,hv,hne,he⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to card (f := j) (by
      intro i hi
      exact Finset.mem_range.mpr (hj i (Finset.mem_range.mp hi)))
  have hu' := Finset.mem_range.mp hu
  have hv' := Finset.mem_range.mp hv
  rcases lt_or_gt_of_ne hne with h|h
  · exact distinct u v hu' hv' h he
  · exact distinct v u hv' hu' h he.symm

lemma band_certificateB269 {x k b : ℕ} (hx : 1 < x) (hk : 0 < k)
    (hb : 2 ≤ b) (hT : b^(36*k) ≤ x)
    (band : ∀ j : ℕ, j < k → topB269 ((step^[j]) x) ≤ b ∨
        b^(36*k) ≤ topB269 ((step^[j]) x)) :
    ∃ A B E : ℕ, 0 < A ∧ A ≤ (b^k)^2 ∧ 0 < B ∧ B ≤ (b^k)^2 ∧
      0 < E ∧ A*((step^[k]) x) = B*x+E ∧ ((b^k)^2)^16*E ≤ x := by
  classical
  let T := b^(36*k)
  let H := (b^k)^2
  let F := (2^k*x)/T+1
  let S := (Finset.range k).filter (fun i => topB269 ((step^[i]) x) ≤ b)
  let A := selectedB269 x S
  have ht : 0 < T := pow_pos (by omega) _
  have hf : 0 < F := Nat.succ_pos ((2^k*x)/T)
  have hsub : S ⊆ Finset.range k := Finset.filter_subset _ _
  have hFT : T*F ≤ 2^(k+1)*x := by
    have hm := Nat.mod_add_div (2^k*x) T
    have hpow : 1 ≤ (2 : ℕ)^k := pow_pos (by decide : 0 < (2 : ℕ)) k
    have hxx := Nat.mul_le_mul_right x hpow
    rw [one_mul] at hxx
    have htx : T ≤ x := hT
    unfold F
    rw [mul_add,mul_one,pow_succ,show 2^k*2*x = 2^k*x+2^k*x by ring]
    omega
  have hout (j : ℕ) (hj : j < k) (hjs : j ∉ S) :
      coB269 ((step^[j]) x)+1 ≤ F := by
    have hlarge : T ≤ topB269 ((step^[j]) x) := by
      rcases band j hj with h|h
      · exact False.elim (hjs (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj,h⟩))
      · exact h
    have hz := orbit_boundsB269 hx j
    have hfac := (factorB269 (hx.trans_le hz.1)).2
    have hmul := Nat.mul_le_mul_right (coB269 ((step^[j]) x)) hlarge
    rw [hfac] at hmul
    have hmax := Nat.mul_le_mul_right x
      (Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hj.le)
    have hle := hmul.trans (hz.2.trans hmax)
    by_contra! hgt
    have hq : (2^k*x)/T+1 ≤ coB269 ((step^[j]) x) := by unfold F at hgt; omega
    have hq' := Nat.mul_le_mul_left T hq
    rw [mul_add,mul_one] at hq'
    have hm := Nat.mod_add_div (2^k*x) T
    have hr := Nat.mod_lt (2^k*x) ht
    omega
  obtain ⟨B,E,hB,hE,he,hbound⟩ := selected_affineB269 hx hf k S hsub hout
  change A*((step^[k]) x) = B*x+E at he
  change E+A*F ≤ 2^k*(A*F) at hbound
  have ha : 0 < A := selected_posB269 x S
  have hcard : S.card ≤ k := by
    have h := Finset.card_le_card hsub
    rwa [Finset.card_range] at h
  have hA : A ≤ b^k := by
    calc
      A ≤ ∏ _i ∈ S, b := Finset.prod_le_prod' (fun i hi => (Finset.mem_filter.mp hi).2)
      _ = b^S.card := Finset.prod_const _
      _ ≤ b^k := Nat.pow_le_pow_right (by omega) hcard
  have hbk : (2 : ℕ)^k ≤ b^k := Nat.pow_le_pow_left hb k
  have hAB : 2^k*A ≤ H := by
    unfold H
    rw [pow_two]
    exact Nat.mul_le_mul hbk hA
  have haH : A ≤ H := by
    have hp : 1 ≤ (2 : ℕ)^k := pow_pos (by decide : 0 < (2 : ℕ)) k
    have hm := Nat.mul_le_mul_right A hp
    rw [one_mul] at hm
    exact hm.trans hAB
  have hbH : B ≤ H := by
    have hz := (orbit_boundsB269 hx k).2
    have hm : B*x ≤ H*x := by
      calc
        B*x ≤ A*((step^[k]) x) := by omega
        _ ≤ A*(2^k*x) := Nat.mul_le_mul_left A hz
        _ = (2^k*A)*x := by ring
        _ ≤ H*x := Nat.mul_le_mul_right x hAB
    by_contra! hgt
    exact (Nat.mul_lt_mul_of_pos_right hgt (show 0 < x by omega)).not_ge hm
  have h2H : 2^(k+1) ≤ H := by
    calc
      (2 : ℕ)^(k+1) ≤ 2^(k*2) := Nat.pow_le_pow_right (by decide) (by omega)
      _ = (2^k)^2 := pow_mul _ _ _
      _ ≤ H := Nat.pow_le_pow_left hbk 2
  have eT : T = H^18 := by
    calc
      T = b^(k*(2*18)) := by unfold T; rw [show 36*k = k*(2*18) by ring]
      _ = (b^k)^(2*18) := pow_mul _ _ _
      _ = H^18 := pow_mul _ _ _
  have hscaled : T*E ≤ H^2*x := by
    have hu : E ≤ 2^k*(A*F) := by omega
    calc
      T*E ≤ T*(2^k*(A*F)) := Nat.mul_le_mul_left T hu
      _ = (2^k*A)*(T*F) := by ring
      _ ≤ H*(2^(k+1)*x) := Nat.mul_le_mul hAB hFT
      _ ≤ H*(H*x) := Nat.mul_le_mul_left H (Nat.mul_le_mul_right x h2H)
      _ = H^2*x := by ring
  have hpos : 0 < H^2 := pow_pos (by omega) _
  have h18 : H^18 = H^2*H^16 := by rw [← pow_add]
  rw [eT,h18,mul_assoc] at hscaled
  refine ⟨A,B,E,ha,haH,hB,hbH,hE hk,he,?_⟩
  change H^16*E ≤ x
  by_contra! hgt
  exact (Nat.mul_lt_mul_of_pos_left hgt hpos).not_ge hscaled

theorem scale_certificateB269 (k L : ℕ) (hk : 0 < k) :
    ∃ N : ℕ, ∀ x : ℕ, N ≤ x → 1 < x ∧
      ∃ H A B E : ℕ, L ≤ H ∧ x ≤ H^(2*((36*k)^(k+1))) ∧
        0 < A ∧ A ≤ H ∧ 0 < B ∧ B ≤ H ∧ 0 < E ∧
        A*((step^[k]) x) = B*x+E ∧ H^16*E ≤ x := by
  let R := 36*k
  let W := R^(k+1)
  have hR : 0 < R := by unfold R; omega
  have hW : 0 < W := pow_pos hR _
  refine ⟨(L+2)^W,?_⟩
  intro x hx
  obtain ⟨t,ht,htx,hxt⟩ := floor_powerB269 hW hx
  have htp : 0 < t := by omega
  have hlow := Nat.pow_le_pow_right htp (show 1 ≤ W by omega)
  rw [pow_one] at hlow
  have hx1 : 1 < x := by omega
  obtain ⟨i,hi,hband⟩ := empty_bandB269
    (fun j => topB269 ((step^[j]) x)) htp hR k
  let b := t^(R^i)
  have hbi : t ≤ b := by
    have hp : 1 ≤ R^i := pow_pos hR _
    have hm := Nat.pow_le_pow_right htp hp
    rw [pow_one] at hm
    exact hm
  have hbe : b^(36*k) = t^(R^(i+1)) := by
    change (t^(R^i))^R = t^(R^(i+1))
    rw [← pow_mul,pow_succ]
  have hbt : b^(36*k) ≤ x := by
    rw [hbe]
    exact (Nat.pow_le_pow_right htp
      (Nat.pow_le_pow_right hR (show i+1 ≤ k+1 by omega))).trans htx
  have hb : 2 ≤ b := by omega
  have hsplit (j : ℕ) (hj : j < k) :
      topB269 ((step^[j]) x) ≤ b ∨ b^(36*k) ≤ topB269 ((step^[j]) x) := by
    rw [hbe]
    exact hband j hj
  obtain ⟨A,B,E,ha,ha',hb0,hb',he,heq,herr⟩ :=
    band_certificateB269 hx1 hk hb hbt hsplit
  let H := (b^k)^2
  have hbH : b ≤ H := by
    have h1 := Nat.pow_le_pow_right (show 0 < b by omega) (show 1 ≤ k by omega)
    rw [pow_one] at h1
    have h2 := Nat.pow_le_pow_right (show 0 < b^k from pow_pos (by omega) _)
      (show 1 ≤ (2 : ℕ) by decide)
    rw [pow_one] at h2
    exact h1.trans h2
  have htH : t+1 ≤ H^2 := by
    have h2 : 2 ≤ H := by omega
    have hm := Nat.mul_le_mul_right H h2
    rw [pow_two]
    omega
  have hxH : x ≤ H^(2*((36*k)^(k+1))) := by
    change x ≤ H^(2*W)
    rw [pow_mul]
    exact hxt.le.trans (Nat.pow_le_pow_left htH W)
  exact ⟨hx1,H,A,B,E,by omega,hxH,ha,ha',hb0,hb',he,heq,herr⟩

def SmoothSeparationB269 : Prop :=
  ∀ K L : ℕ, ∃ H₀ : ℕ, ∀ H x y A B E : ℕ,
    H₀ ≤ H → 1 < x → 1 < y → topB269 x ≤ K → topB269 y ≤ K →
    x ≤ H^L → 0 < A → A ≤ H → 0 < B → B ≤ H → 0 < E →
    A*y = B*x+E → H^16*E ≤ x → False

theorem fixed_lag_escapeB269 (h : SmoothSeparationB269) (K k : ℕ) (hk : 0 < k) :
    ∃ N : ℕ, ∀ x : ℕ, N ≤ x → topB269 x ≤ K → K < topB269 ((step^[k]) x) := by
  obtain ⟨L,hL⟩ := h K (2*((36*k)^(k+1)))
  obtain ⟨N,hN⟩ := scale_certificateB269 k L hk
  refine ⟨N,?_⟩
  intro x hx hs
  obtain ⟨hx1,H,A,B,E,hH,hxH,ha,ha',hb,hb',he,heq,herr⟩ := hN x hx
  have hy := hx1.trans_le (orbit_boundsB269 hx1 k).1
  by_contra! hbad
  exact hL H x ((step^[k]) x) A B E hH hx1 hy hs hbad hxH
    ha ha' hb hb' he heq herr

lemma bounded_lagsB269 (h : SmoothSeparationB269) (K m : ℕ) :
    ∃ N : ℕ, ∀ x : ℕ, N ≤ x → ∀ k : ℕ, 0 < k → k ≤ m →
      topB269 x ≤ K → K < topB269 ((step^[k]) x) := by
  induction m with
  | zero => exact ⟨0,by intros; omega⟩
  | succ m ih =>
    obtain ⟨N,hN⟩ := ih
    obtain ⟨M,hM⟩ := fixed_lag_escapeB269 h K (m+1) (by omega)
    refine ⟨max M N,?_⟩
    intro x hx k hk hkm hs
    by_cases hl : k ≤ m
    · exact hN x (by omega) k hk hl hs
    · rw [show k = m+1 by omega]
      exact hM x (by omega) hs

theorem eventual_doublingB269 (h : SmoothSeparationB269) (m : ℕ) (hm : 0 < m) :
    ∃ N : ℕ, ∀ x : ℕ, N ≤ x → (step^[m]) x ≤ 2*x := by
  let K := 20*m
  obtain ⟨N,hN⟩ := bounded_lagsB269 h K m
  refine ⟨N+K+6,?_⟩
  intro x hx
  have hx1 : 1 < x := by omega
  let z (i : ℕ) := (step^[i]) x
  have hs (i : ℕ) : z (i+1) = step (z i) := Function.iterate_succ_apply' _ _ _
  have mono : Monotone z := by
    apply monotone_nat_of_le_succ
    intro i
    rw [hs,stepB269]
    omega
  have low (i : ℕ) : x ≤ z i := (orbit_boundsB269 hx1 i).1
  have apart (i j : ℕ) (hij : i < j) (hj : j ≤ m)
      (hi : topB269 (z i) ≤ K) : K < topB269 (z j) := by
    have hlo := low i
    have he : z j = (step^[j-i]) (z i) := by
      unfold z
      rw [← Function.iterate_add_apply,Nat.sub_add_cancel hij.le]
    rw [he]
    exact hN (z i) (by omega) (j-i) (by omega) (by omega) hi
  have slow (i : ℕ) (hi : i < m) (hp : K < topB269 (z i)) :
      K*z (i+1) ≤ K*z i+2*z m := by
    have hlo := low i
    have hhi := mono hi.le
    have hf := (factorB269 (n := z i) (by omega)).2
    have hc := Nat.mul_le_mul_right (coB269 (z i)) hp.le
    rw [hf] at hc
    rw [hs,stepB269,mul_add,mul_add,mul_one]
    omega
  have fast (i : ℕ) : 3*(K*z (i+1)) ≤ 5*(K*z i) := by
    have hlo := low i
    have hc := (partsB269 (n := z i) (by omega)).2
    have he : 3*z (i+1) ≤ 5*z i := by rw [hs,stepB269]; omega
    calc
      3*(K*z (i+1)) = K*(3*z (i+1)) := by ring
      _ ≤ K*(5*z i) := Nat.mul_le_mul_left _ he
      _ = 5*(K*z i) := by ring
  have free (i : ℕ) (hi : i ≤ m)
      (hg : ∀ j : ℕ, j < i → K < topB269 (z j)) :
      K*z i ≤ K*x+2*i*z m := by
    induction i with
    | zero => simp [z]
    | succ i ih =>
      have hprev := ih (by omega) (fun j hj => hg j (by omega))
      have hn := slow i (by omega) (hg i (by omega))
      rw [show 2*(i+1)*z m = 2*i*z m+2*z m by ring]
      omega
  have general (i : ℕ) (hi : i ≤ m) :
      3*(K*z i) ≤ 5*(K*x+2*i*z m) := by
    induction i with
    | zero => simp [z]; omega
    | succ i ih =>
      rw [show 2*(i+1)*z m = 2*i*z m+2*z m by ring]
      by_cases hp : K < topB269 (z i)
      · have hprev := ih (by omega)
        have hn := slow i (by omega) hp
        omega
      · have good (j : ℕ) (hj : j < i) : K < topB269 (z j) := by
          by_contra! hbad
          exact hp (apart j i hj (by omega) hbad)
        have hprev := free i (by omega) good
        have hn := fast i
        omega
  have hg := general m le_rfl
  have hmul : m*z m ≤ m*(2*x) := by
    unfold K at hg
    rw [show 20*m*z m = 20*(m*z m) by ring,
      show 20*m*x = 20*(m*x) by ring,
      show 2*m*z m = 2*(m*z m) by ring] at hg
    rw [show m*(2*x) = 2*(m*x) by ring]
    omega
  change z m ≤ 2*x
  by_contra! hgt
  exact (Nat.mul_lt_mul_of_pos_left hgt hm).not_ge hmul

theorem nested_spanB269 {x y k : ℕ} (hx : 1 < x) (hk : 0 < k)
    (hxy : x ≤ y) (hz : (step^[k]) y < step x) :
    y ≤ (2^(k+1)*2^k*((topB269 x+1)*(y-x)+
      topB269 x*(step x-(step^[k]) y)))^(2^k) := by
  let p := topB269 x
  let z := (step^[k]) y
  let u := (p+1)*(y-x)+p*(step x-z)
  have hp : 0 < p := (factorB269 hx).1.pos
  have hf : p*coB269 x = x := (factorB269 hx).2
  have hs : p*step x = (p+1)*x+p := by
    rw [stepB269,mul_add,mul_add,hf,mul_one,add_mul,one_mul]
  have hz' : z < step x := hz
  have he : p*z+u = (p+1)*y+p := by
    calc
      p*z+u = p*(z+(step x-z))+(p+1)*(y-x) := by unfold u; ring
      _ = (p+1)*x+p+(p+1)*(y-x) := by rw [Nat.add_sub_of_le hz'.le,hs]
      _ = (p+1)*(x+(y-x))+p := by ring
      _ = (p+1)*y+p := by rw [Nat.add_sub_of_le hxy]
  have hu : p ≤ u := by
    have hv : 1 ≤ step x-z := Nat.sub_pos_of_lt hz'
    have hl := Nat.mul_le_mul_left p hv
    rw [mul_one] at hl
    exact hl.trans (Nat.le_add_left _ _)
  have hrel : p*((step^[k]) y)+(u-p) = (p+1)*y := by
    change p*z+(u-p) = (p+1)*y
    omega
  have h := rational_spacingB269 (n := y) (k := k) (r := p)
    (a := p+1) (d := u-p) (hx.trans_le hxy) hk hp hrel
  rw [Nat.add_sub_of_le hu] at h
  exact h

end OMA.S_oeis_a269304
