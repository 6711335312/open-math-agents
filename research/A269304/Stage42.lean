-- A269304 | Partial results only. The coalescence conjecture remains open.
-- Standalone snapshot. Check separately with the OMA statement module built.
-- AI-assisted Lean 4.33.1 proof, @6711335312. Apache-2.0.
import OMAStatements.S_oeis_a269304
open OMA.S_oeis_a269304

namespace OMA.S_oeis_a269304

def topM269 (x : ℕ) : ℕ := max 1 (x.primeFactors.sup id)

def coM269 (x : ℕ) : ℕ := x / topM269 x

def digitM269 (L x : ℕ) : ℕ := coM269 x / Nat.gcd x L

def wordM269 : ℕ → ℕ → ℕ → List ℕ
  | 0, _, _ => []
  | k+1, L, x => digitM269 L x :: wordM269 k (L*digitM269 L x) (step x)

lemma factorM269 {x : ℕ} (hx : 1 < x) :
    (topM269 x).Prime ∧ topM269 x * coM269 x = x := by
  obtain ⟨p,hp,he⟩ := Finset.exists_mem_eq_sup x.primeFactors
    (Nat.nonempty_primeFactors.mpr hx) id
  change x.primeFactors.sup id = p at he
  have pp := Nat.prime_of_mem_primeFactors hp
  unfold coM269 topM269
  rw [he,max_eq_right pp.one_le]
  exact ⟨pp,Nat.mul_div_cancel' (Nat.dvd_of_mem_primeFactors hp)⟩

lemma co_dvdM269 {x : ℕ} (hx : 1 < x) : coM269 x ∣ x := by
  exact ⟨topM269 x,by rw [Nat.mul_comm]; exact (factorM269 hx).2.symm⟩

lemma decodeM269 {x L : ℕ} (hx : 1 < x) (hl : ¬ topM269 x ∣ L) :
    Nat.gcd x L * digitM269 L x = coM269 x := by
  obtain ⟨hp,hf⟩ := factorM269 hx
  unfold digitM269
  apply Nat.mul_div_cancel'
  obtain ⟨a,ha⟩ := Nat.gcd_dvd_left x L
  have hd : topM269 x ∣ Nat.gcd x L * a :=
    ⟨coM269 x,ha.symm.trans hf.symm⟩
  rcases hp.dvd_mul.mp hd with h | h
  · exact (hl (dvd_trans h (Nat.gcd_dvd_right x L))).elim
  obtain ⟨b,hb⟩ := h
  refine ⟨b,Nat.eq_of_mul_eq_mul_left hp.pos ?_⟩
  calc
    _ = x := hf
    _ = Nat.gcd x L * a := ha
    _ = _ := by rw [hb,Nat.mul_left_comm (Nat.gcd x L) (topM269 x) b]

theorem power_digitM269 {x L p b : ℕ} (hx : 1 < x)
    (hl : ¬ topM269 x ∣ L) (hb : p^b ∣ L) (he : p ∣ digitM269 L x) :
    p^b ∣ Nat.gcd x L := by
  have aux (i : ℕ) (hi : i ≤ b) : p^i ∣ Nat.gcd x L := by
    induction i with
    | zero => rw [pow_zero]; exact one_dvd _
    | succ i ih =>
      apply Nat.dvd_gcd
      · refine dvd_trans ?_ (co_dvdM269 hx)
        obtain ⟨a,ha⟩ := ih (by omega)
        obtain ⟨c,hc⟩ := he
        refine ⟨a*c,?_⟩
        rw [← decodeM269 hx hl,ha,hc,pow_succ,mul_mul_mul_comm (p^i) a p c]
      · exact dvd_trans (pow_dvd_pow p hi) hb
  exact aux b le_rfl

lemma residueM269 {L x y : ℕ} (hx : 1 < x) (hy : 1 < y)
    (hxy : x ≤ y) (hm : L ∣ y-x)
    (ax : ¬ topM269 x ∣ L) (ay : ¬ topM269 y ∣ L)
    (he : digitM269 L x = digitM269 L y) :
    coM269 x = coM269 y ∧ L*digitM269 L x ∣ y-x := by
  have hg : Nat.gcd x L = Nat.gcd y L := by
    apply Nat.dvd_antisymm
    · refine Nat.dvd_gcd ?_ (Nat.gcd_dvd_right x L)
      have h := dvd_add (Nat.gcd_dvd_left x L)
        (dvd_trans (Nat.gcd_dvd_right x L) hm)
      rwa [Nat.add_sub_of_le hxy] at h
    · refine Nat.dvd_gcd ?_ (Nat.gcd_dvd_right y L)
      have h := Nat.dvd_sub (Nat.gcd_dvd_left y L)
        (dvd_trans (Nat.gcd_dvd_right y L) hm)
      rwa [show y-(y-x)=x by omega] at h
  have dc : coM269 x = coM269 y := by
    rw [← decodeM269 hx ax,← decodeM269 hy ay,hg,he]
  refine ⟨dc,?_⟩
  have hd : coM269 x ∣ y-x := Nat.dvd_sub
    (by rw [dc]; exact co_dvdM269 hy) (co_dvdM269 hx)
  have gd : Nat.gcd (coM269 x) L = Nat.gcd x L := by
    apply Nat.dvd_antisymm
    · exact Nat.dvd_gcd (dvd_trans (Nat.gcd_dvd_left _ _) (co_dvdM269 hx))
        (Nat.gcd_dvd_right _ _)
    · exact Nat.dvd_gcd ⟨digitM269 L x,(decodeM269 hx ax).symm⟩
        (Nat.gcd_dvd_right _ _)
  have gp : 0 < Nat.gcd x L := by
    obtain ⟨a,ha⟩ := Nat.gcd_dvd_left x L
    by_contra h
    rw [show Nat.gcd x L = 0 by omega,Nat.zero_mul] at ha
    omega
  have eq : Nat.lcm (coM269 x) L = L*digitM269 L x := by
    apply Nat.eq_of_mul_eq_mul_left gp
    calc
      _ = coM269 x * L := by rw [← gd,Nat.gcd_mul_lcm]
      _ = _ := by
        rw [Nat.mul_left_comm (Nat.gcd x L) L (digitM269 L x),
          decodeM269 hx ax,Nat.mul_comm L (coM269 x)]
  rw [← eq]
  exact Nat.lcm_dvd hd hm

theorem traceM269 {D k L x y : ℕ} (hx : 1 < x) (hxy : x ≤ y)
    (hm : L ∣ y-x)
    (sm : ∀ p : ℕ, p.Prime → D < p → ¬ p ∣ L)
    (ax : ∀ i < k, D < topM269 ((step^[i]) x) ∧ coM269 ((step^[i]) x) ≤ D)
    (ay : ∀ i < k, D < topM269 ((step^[i]) y) ∧ coM269 ((step^[i]) y) ≤ D)
    (hw : wordM269 k L x = wordM269 k L y) :
    L*(wordM269 k L x).prod ∣ y-x ∧
      ∀ i ≤ k, (step^[i]) y = (step^[i]) x + (y-x) := by
  induction k generalizing L x y with
  | zero =>
    constructor
    · simpa [wordM269] using hm
    · intro i hi
      rw [show i = 0 by omega]
      exact (Nat.add_sub_of_le hxy).symm
  | succ k ih =>
    have hy : 1 < y := hx.trans_le hxy
    have xx : D < topM269 x ∧ coM269 x ≤ D := ax 0 (Nat.succ_pos _)
    have yy : D < topM269 y ∧ coM269 y ≤ D := ay 0 (Nat.succ_pos _)
    have px := sm _ (factorM269 hx).1 xx.1
    have py := sm _ (factorM269 hy).1 yy.1
    simp only [wordM269,List.cons.injEq] at hw
    obtain ⟨he,ht⟩ := hw
    obtain ⟨dc,dm⟩ := residueM269 hx hy hxy hm px py he
    rw [← he] at ht
    have ep : 0 < digitM269 L x := by
      by_contra h
      have hz := decodeM269 hx px
      rw [show digitM269 L x = 0 by omega,Nat.mul_zero] at hz
      have hf := (factorM269 hx).2
      rw [← hz,Nat.mul_zero] at hf
      omega
    have sm' (p : ℕ) (hp : p.Prime) (hl : D < p) :
        ¬ p ∣ L*digitM269 L x := by
      intro hd
      rcases hp.dvd_mul.mp hd with h | h
      · exact sm p hp hl h
      · have bound : digitM269 L x ≤ coM269 x := Nat.div_le_self _ _
        exact hl.not_ge (((Nat.le_of_dvd ep h).trans bound).trans xx.2)
    have gap : step y - step x = y-x := by
      change y+coM269 y+1-(x+coM269 x+1) = y-x
      rw [dc,Nat.add_sub_add_right,Nat.add_sub_add_right]
    have mono : step x ≤ step y := by
      change x+coM269 x+1 ≤ y+coM269 y+1
      rw [dc]
      exact Nat.succ_le_succ (Nat.add_le_add_right hxy _)
    have hx' : 1 < step x := hx.trans_le
      (Nat.le_trans (Nat.le_add_right x (coM269 x)) (Nat.le_succ _))
    obtain ⟨hu,ho⟩ := ih (L := L*digitM269 L x) (x := step x) (y := step y)
      hx' mono (by rw [gap]; exact dm) sm'
      (fun i hi => ax (i+1) (Nat.succ_lt_succ hi))
      (fun i hi => ay (i+1) (Nat.succ_lt_succ hi)) ht
    rw [gap] at hu ho
    constructor
    · simpa only [wordM269,List.prod_cons,Nat.mul_assoc] using hu
    · intro i hi
      cases i with
      | zero => exact (Nat.add_sub_of_le hxy).symm
      | succ i => exact ho i (Nat.le_of_succ_le_succ hi)

end OMA.S_oeis_a269304
