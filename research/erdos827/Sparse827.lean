import FormalConjectures.ErdosProblems.«827»
import Mathlib
/-! Partial result for Erdős 827. Apache-2.0.
Adapted from lefttosolve2/open-math-agents, proofs/Erdos827.erdos_827.variants.n_five_le.R1.H2.lean
(Marcus Buffett, #4926). This version counts only pairs whose union contains no bad four-set.
It bounds the number of available extension points locally and reverses the incidence
count over the same restricted relation. The unrestricted 37-point result remains open here.
-/
namespace OMA.RainbowFive
open Finset
open scoped Classical
variable {α : Type*} [DecidableEq α]

lemma exchange {β γ : Type*} (S : Finset β) (T : Finset γ) (R : β → γ → Prop) [∀ a b, Decidable (R a b)] :
    (∑ a ∈ S, (T.filter (R a)).card) = ∑ b ∈ T, (S.filter fun a => R a b).card := by
  simp only [card_filter]
  exact sum_comm

lemma restrict_below (X d : Finset α) (sub : d⊆X) (k : ℕ) :
    ((X.powersetCard k).filter (· ⊆ d)) = d.powersetCard k := by
  ext z
  simp only [mem_filter,mem_powersetCard]
  exact ⟨fun h => ⟨h.2,h.1.2⟩, fun h => ⟨⟨h.1.trans sub,h.2⟩,h.1⟩⟩


lemma edge_fiber (X B : Finset α) (c : Finset α → ℝ) (r : ℝ) (sb : B.card=2)
    (cap : ((X\B).filter fun z => c (insert z B)=r).card ≤ 2) :
    (((X.powersetCard 3).filter (B ⊆ ·)).filter (fun T => c T=r)).card ≤ 2 := by
  let S := ((X.powersetCard 3).filter (B ⊆ ·)).filter fun T => c T=r
  let Z := (X\B).filter fun z => c (insert z B)=r
  have sub : S ⊆ Z.image (fun z => insert z B) := by
    intro T h
    obtain ⟨hT,col⟩ := mem_filter.mp h
    obtain ⟨hT,contains⟩ := mem_filter.mp hT
    obtain ⟨tx,st⟩ := mem_powersetCard.mp hT
    have cs : (T\B).card=1 := by rw [card_sdiff_of_subset contains,st,sb]
    obtain ⟨z,hz⟩ := card_eq_one.mp cs
    have inD : z∈T\B := by rw [hz]; simp
    have eq : insert z B=T := by
      rw [←singleton_union,←hz,sdiff_union_of_subset contains]
    exact mem_image.mpr ⟨z,mem_filter.mpr ⟨mem_sdiff.mpr
      ⟨tx (mem_sdiff.mp inD).1,(mem_sdiff.mp inD).2⟩,eq ▸ col⟩,eq⟩
  exact (card_le_card sub).trans (card_image_le.trans cap)

end OMA.RainbowFive


namespace OMA.RainbowFive
open Finset
open scoped Classical
variable {α : Type*} [DecidableEq α]
lemma weightedSwap {β γ : Type*} (A : Finset β) (B : Finset γ)
    (R : β → γ → Prop) [∀ a b, Decidable (R a b)] (w : γ → ℕ) :
    (∑ a ∈ A, ∑ b ∈ B.filter (R a), w b) =
    ∑ b ∈ B, (A.filter fun a => R a b).card * w b := by
  simp only [sum_filter,card_filter,sum_mul,ite_mul,one_mul,zero_mul]
  exact sum_comm


/-- Count pairs of triangles whose union is a clean five-set. The extension bound
is applied twice, first to each triangle and then to its same-colour partners. -/
lemma weightedLink (S : Finset (Finset α)) (c : Finset α → ℝ) (F : Finset (Finset α))
    (p q : Finset α → Finset α) (W : Finset α → ℕ)
    (d : Finset α → ℕ) (E : Finset (Finset α)) (fe : F ⊆ E)
    (pair : ∀ Y∈F, p Y∈S ∧ q Y∈S ∧ p Y ≠ q Y ∧ c (p Y)=c (q Y) ∧ p Y ∪ q Y=Y)
    (pos : ∀ T ∈ S, 0 < W T → 0 < d T)
    (lim : ∀ T ∈ S, let G := S.filter (fun U => c U=c T ∧ T∪U∈E);
      G.card + d T ≤ 34 ∧ 2*G.card + d T ≤ 34 + ∑ U ∈ G, W U) :
    4*F.card + (∑ T ∈ S, d T) ≤ 34*S.card + 33*(∑ T ∈ S, W T) := by
  let R (Y T : Finset α) := T=p Y ∨ T=q Y
  have low (Y) (h : Y∈F) : 2 ≤ (S.filter (R Y)).card := by
    obtain ⟨hp,hq,ne,_,_⟩ := pair Y h
    have eq : S.filter (R Y)={p Y,q Y} := by ext T; simp [R]; aesop
    simp [eq,ne]
  let K (T U : Finset α) := c U=c T ∧ T∪U∈E
  have high (T) (hT : T ∈ S) : 2*(F.filter (fun Y => R Y T)).card + d T ≤
      34 + ∑ U ∈ S.filter (K T), W U := by
    let other (Y : Finset α) := if T=p Y then q Y else p Y
    have info {Y} (h : Y ∈ F.filter (fun Y => R Y T)) :
        other Y ∈ S ∧ other Y ≠ T ∧ c (other Y) = c T ∧ T ∪ other Y=Y := by
      obtain ⟨hY,rel⟩ := mem_filter.mp h
      obtain ⟨hp,hq,ne,col,un⟩ := pair Y hY
      rcases rel with e|e
      · simp only [other,e,ite_true]
        exact ⟨hq,ne.symm,col.symm,un⟩
      · simp only [other,e,if_neg ne.symm]
        exact ⟨hp,ne,col,(union_comm _ _).trans un⟩
    have cmp : (F.filter (fun Y => R Y T)).card ≤ (S.filter (K T)).card := by
      apply card_le_card_of_injOn other
      · intro Y h
        obtain ⟨hs,_,hc,hu⟩ := info h
        exact mem_filter.mpr ⟨hs,hc,hu.symm ▸ fe (mem_filter.mp h).1⟩
      · intro Y hY Z hZ eq
        rw [←(info hY).2.2.2,←(info hZ).2.2.2,eq]
    exact le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left 2 cmp) _) (lim T hT).2
  have l := sum_le_sum low
  rw [exchange F S R,sum_const,smul_eq_mul] at l
  have u := sum_le_sum high
  rw [sum_add_distrib,← mul_sum,sum_add_distrib,sum_const,smul_eq_mul,weightedSwap S S K W] at u
  have b : (∑ U ∈ S, (S.filter fun T => K T U).card * W U) ≤ 33*(∑ U ∈ S, W U) := by
    rw [mul_sum]
    apply sum_le_sum
    intro U hu
    by_cases h : W U = 0
    · simp [h]
    apply Nat.mul_le_mul_right
    have e : (S.filter fun T => K T U) = S.filter (fun T => c T=c U ∧ U∪T∈E) := by
      ext T
      simp only [mem_filter,K,union_comm T U,show (c U = c T) ↔ (c T = c U) from eq_comm]
    rw [e]
    have hh := (lim U hu).1
    have := pos U hu (by omega)
    omega
  omega

/-- A triangle marked at an apex has a second same-colour triangle sharing
an edge through the apex. Multiplicity is deliberately discarded. -/
noncomputable def mark (X : Finset α) (c : Finset α → ℝ) (a : α) (T : Finset α) : ℕ :=
  if ∃ U ∈ X.powersetCard 3, a∈U ∧ c U=c T ∧ (T ∪ U).card = 4 then 1 else 0

noncomputable def marks (X : Finset α) (c : Finset α → ℝ) : ℕ :=
  ∑ a ∈ X, ∑ T ∈ (X.powersetCard 3).filter ({a} ⊆ ·), mark X c a T

theorem rainbow_five (X : Finset α) (c : Finset α → ℝ) (hX : X.card=37)
    (edges : ∀ B⊆X, B.card=2 → ∀ r, ((X\B).filter (fun z => c (insert z B)=r)).card≤2)
    (sparse : let D := (X.powersetCard 4).filter (fun Y => ¬ Set.InjOn c
      (Y.powersetCard 3 : Set (Finset α)));
      D.card ≤ 1843 ∨ 120*D.card + 33*marks X c < 951048 ∨
        4*((X.powersetCard 5).filter (fun Y => ∃ d ∈ D, d ⊆ Y)).card + 33*marks X c <
          951048 + 12*D.card) :
    ∃ Y⊆X, Y.card=5 ∧ Set.InjOn c (Y.powersetCard 3 : Set (Finset α)) := by
  classical
  by_contra! no
  let bad (Y : Finset α) := ¬ Set.InjOn c (Y.powersetCard 3 : Set (Finset α))
  let D := (X.powersetCard 4).filter bad
  let E := (X.powersetCard 5).filter fun Y => ¬ ∃ d∈D,d⊆Y
  let F := D∪E
  have fd : D ⊆ F := subset_union_left
  have fe : E ⊆ F := subset_union_right
  have dX : D ⊆ X.powersetCard 4 := filter_subset _ _
  have eX : E ⊆ X.powersetCard 5 := filter_subset _ _
  have points {Y : Finset α} (hY : Y ∈ F) : Y⊆X := by
    rcases mem_union.mp hY with h|h
    · exact (mem_powersetCard.mp (dX h)).1
    · exact (mem_powersetCard.mp (eX h)).1
  have de : Disjoint D E := disjoint_left.mpr fun Y hd he => by
    have four := (mem_powersetCard.mp (dX hd)).2
    have five := (mem_powersetCard.mp (eX he)).2
    omega
  have pick (Y : Finset α) (hY : Y∈F) :
      ∃ p q : Finset α, p ∈ X.powersetCard 3 ∧ q ∈ X.powersetCard 3 ∧
        p≠q ∧ c p=c q ∧ p∪q=Y := by
    have hb : bad Y := by
      rcases mem_union.mp hY with h|h
      · exact (mem_filter.mp h).2
      · exact no Y (points hY) (mem_powersetCard.mp (eX h)).2
    change ¬ Set.InjOn _ _ at hb
    simp only [Set.InjOn,not_forall] at hb
    push Not at hb
    obtain ⟨p,hp,q,hq,col,ne⟩ := hb
    obtain ⟨py,sp⟩ := mem_powersetCard.mp hp
    obtain ⟨qy,sq⟩ := mem_powersetCard.mp hq
    have un : p∪q ⊆ Y := union_subset py qy
    have more : 3 < (p∪q).card := by
      by_contra! le
      have ep := eq_of_subset_of_card_le (subset_union_left (s₂ := q)) (show (p∪q).card ≤ p.card by omega)
      have eq := eq_of_subset_of_card_le (subset_union_right (s₁ := p)) (show (p∪q).card ≤ q.card by omega)
      exact ne (ep.trans eq.symm)
    refine ⟨p,q,mem_powersetCard.mpr ⟨py.trans (points hY),sp⟩,
      mem_powersetCard.mpr ⟨qy.trans (points hY),sq⟩,ne,col,?_⟩
    apply eq_of_subset_of_card_le un
    rcases mem_union.mp hY with hd|he
    · rw [(mem_powersetCard.mp (dX hd)).2]; omega
    · have sz := (mem_powersetCard.mp (eX he)).2
      by_contra! lt
      have su : (p∪q).card=4 := by omega
      apply (mem_filter.mp he).2
      refine ⟨p∪q,mem_filter.mpr ⟨mem_powersetCard.mpr ⟨un.trans (points hY),su⟩,?_⟩,un⟩
      intro injective
      exact ne (injective (mem_powersetCard.mpr ⟨subset_union_left,sp⟩)
        (mem_powersetCard.mpr ⟨subset_union_right,sq⟩) col)
  choose! p q pair using pick
  let I (Y : Finset α) := p Y ∩ q Y
  have iX (Y) (hy : Y∈F) : I Y ⊆ X :=
    inter_subset_left.trans (mem_powersetCard.mp (pair Y hy).1).1
  have ic (Y) (hy : Y∈F) : Y.card+(I Y).card=6 := by
    obtain ⟨hp,hq,_,_,un⟩ := pair Y hy
    simpa only [I,un,(mem_powersetCard.mp hp).2,(mem_powersetCard.mp hq).2] using card_union_add_card_inter (p Y) (q Y)
  let S (B : Finset α) := (X.powersetCard 3).filter (B⊆·)
  let L (B : Finset α) := E.filter fun Y => B⊆I Y
  let W (T : Finset α) := (D.filter (T⊆·)).card
  have mark_le (a : α) (T : Finset α) (hT : T∈S {a}) : mark X c a T ≤ W T := by
    unfold mark
    split
    · rename_i h
      obtain ⟨U,hu,_,eq,sz⟩ := h
      obtain ⟨tx,st⟩ := mem_powersetCard.mp (mem_filter.mp hT).1
      obtain ⟨ux,su⟩ := mem_powersetCard.mp hu
      have bad' : bad (T ∪ U) := by
        intro inj
        have e := inj (mem_powersetCard.mpr ⟨subset_union_right,su⟩)
          (mem_powersetCard.mpr ⟨subset_union_left,st⟩) eq
        rw [e,union_idempotent] at sz
        omega
      exact card_pos.mpr ⟨T ∪ U,mem_filter.mpr ⟨mem_filter.mpr
        ⟨mem_powersetCard.mpr ⟨union_subset tx ux,sz⟩,bad'⟩,subset_union_left⟩⟩
    · exact Nat.zero_le _
  have degree (a : α) (ha : a∈X) :
      4*(L {a}).card + (∑ T ∈ S {a}, W T) ≤
        34*(S {a}).card + 33*(∑ T ∈ S {a}, mark X c a T) := by
    apply weightedLink (S {a}) c _ p q _ W E (filter_subset _ _)
    · intro Y hy
      obtain ⟨ye,bi⟩ := mem_filter.mp hy
      obtain ⟨hp,hq,ne,col,un⟩ := pair Y (fe ye)
      exact ⟨mem_filter.mpr ⟨hp,bi.trans inter_subset_left⟩,mem_filter.mpr ⟨hq,bi.trans inter_subset_right⟩,ne,col,un⟩
    · exact fun T ht h => lt_of_lt_of_le h (mark_le a T ht)
    intro A hA
    obtain ⟨hAX,haA⟩ := mem_filter.mp hA
    obtain ⟨ax,sa⟩ := mem_powersetCard.mp hAX
    have am := singleton_subset_iff.mp haA
    let V := (X \ A).filter fun b => insert b A ∉ D
    have vs : V.card + W A ≤ 34 := by
      let B := (X \ A).filter fun b => insert b A ∈ D
      have cov : D.filter (A⊆·) ⊆ B.image (fun b => insert b A) := by
        intro Y hy
        obtain ⟨hd,ay⟩ := mem_filter.mp hy
        obtain ⟨yx,sy⟩ := mem_powersetCard.mp (dX hd)
        have c1 : (Y \ A).card=1 := by rw [card_sdiff_of_subset ay,sy,sa]
        obtain ⟨b,hb⟩ := card_eq_one.mp c1
        have h : b∈Y \ A := by simp [hb]
        have e : insert b A=Y := by rw [←singleton_union,←hb,sdiff_union_of_subset ay]
        exact mem_image.mpr ⟨b,mem_filter.mpr ⟨mem_sdiff.mpr
          ⟨yx (mem_sdiff.mp h).1,(mem_sdiff.mp h).2⟩,e ▸ hd⟩,e⟩
      have b : W A ≤ B.card := (card_le_card cov).trans card_image_le
      have h := card_filter_add_card_filter_not (s := X \ A) (fun b => insert b A ∈ D)
      change B.card + V.card = _ at h
      rw [card_sdiff_of_subset ax,hX,sa] at h
      omega
    let r := c A
    let G := (S {a}).filter (fun U => c U=r ∧ A∪U∈E)
    let P (b : α) := G.filter (fun T => b∈T)
    have info {T} (h : T∈G) : T⊆X ∧ T.card=3 ∧ a∈T ∧ c T=r := by
      simp only [G,S,mem_filter,mem_powersetCard,singleton_subset_iff] at h
      exact ⟨h.1.1.1,h.1.1.2,h.1.2,h.2.1⟩
    have vsub : V ⊆ X.erase a := by
      intro b hb
      obtain ⟨bx,ba⟩ := mem_sdiff.mp (mem_filter.mp hb).1
      exact mem_erase.mpr ⟨fun e => ba (e.symm ▸ am),bx⟩
    have per (b) (hb : b∈V) :
        (P b).card ≤ 2 ∧ 2*(P b).card ≤ 2 + ∑ T ∈ P b, mark X c a T := by
      obtain ⟨ne,bx⟩ := mem_erase.mp (vsub hb)
      have sb : ({b,a}:Finset α).card=2 := by simp [ne]
      have bx' : ({b,a}:Finset α) ⊆ X := insert_subset bx (singleton_subset_iff.mpr ha)
      have cap := edge_fiber X {b,a} c r sb (edges _ bx' sb r)
      have le : (P b).card ≤ 2 := by
        apply le_trans _ cap
        apply card_le_card
        intro T ht
        obtain ⟨hg,bt⟩ := mem_filter.mp ht
        obtain ⟨tx,st,at',ct⟩ := info hg
        exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_powersetCard.mpr ⟨tx,st⟩,
          insert_subset bt (singleton_subset_iff.mpr at')⟩,ct⟩
      refine ⟨le,?_⟩
      by_cases big : 1 < (P b).card
      · have pos (T) (ht : T∈P b) : 1 ≤ mark X c a T := by
          obtain ⟨U,hu,un⟩ := exists_mem_ne big T
          obtain ⟨gt,bt⟩ := mem_filter.mp ht
          obtain ⟨gu,bu⟩ := mem_filter.mp hu
          obtain ⟨tx,st,at',ct⟩ := info gt
          obtain ⟨ux,su,au,cu⟩ := info gu
          have hsub : ({b,a}:Finset α) ⊆ T ∩ U :=
            subset_inter (insert_subset bt (singleton_subset_iff.mpr at'))
              (insert_subset bu (singleton_subset_iff.mpr au))
          have lb := card_le_card hsub
          have lt : T.card < (T ∪ U).card := by
            apply card_lt_card
            refine ⟨subset_union_left,fun h => un ?_⟩
            exact eq_of_subset_of_card_le (Subset.trans subset_union_right h) (by omega)
          have sz := card_union_add_card_inter T U
          have witness : ∃ U ∈ X.powersetCard 3, a∈U ∧ c U=c T ∧ (T ∪ U).card = 4 :=
            ⟨U,mem_powersetCard.mpr ⟨ux,su⟩,au,cu.trans ct.symm,by omega⟩
          rw [mark,if_pos witness]
        have hh := sum_le_sum pos
        rw [sum_const,smul_eq_mul,mul_one] at hh
        omega
      · omega
    have deg (T) (h : T∈G) : (V.filter (fun b => b∈T)).card = 2 := by
      obtain ⟨tx,st,at',_⟩ := info h
      have clean : A∪T∈E := (mem_filter.mp h).2.2
      have u5 := (mem_powersetCard.mp (eX clean)).2
      have sz := card_union_add_card_inter A T
      have i : A ∩ T = {a} := by
        exact (eq_of_subset_of_card_le (singleton_subset_iff.mpr (mem_inter.mpr ⟨am,at'⟩))
          (by rw [card_singleton];omega)).symm
      have eq : V.filter (fun b => b∈T) = T.erase a := by
        ext b
        rw [mem_filter,mem_erase]
        refine ⟨fun h => ⟨(mem_erase.mp (vsub h.1)).1,h.2⟩,?_⟩
        rintro ⟨ba,bt⟩
        have out : b∉A := by
          intro h
          have hh := mem_inter.mpr ⟨h,bt⟩
          rw [i] at hh
          exact ba (mem_singleton.mp hh)
        refine ⟨mem_filter.mpr ⟨mem_sdiff.mpr ⟨tx bt,out⟩,?_⟩,bt⟩
        intro hd
        exact (mem_filter.mp clean).2 ⟨insert b A,hd,insert_subset
          (mem_union_right _ bt) subset_union_left⟩
      rw [eq,card_erase_of_mem at',st]
    have eq : (∑ b ∈ V, (P b).card) = G.card * 2 := by
      rw [exchange V G (fun b T => b∈T),sum_congr rfl deg,sum_const,smul_eq_mul]
    have eqw : (∑ b ∈ V, ∑ T ∈ P b, mark X c a T) = 2*∑ T ∈ G, mark X c a T := by
      rw [weightedSwap V G (fun b T => b∈T) (mark X c a),mul_sum]
      exact sum_congr rfl fun T h => by rw [deg T h]
    have l := sum_le_sum (fun b hb => (per b hb).1)
    have u := sum_le_sum (fun b hb => (per b hb).2)
    rw [eq,sum_const,smul_eq_mul] at l
    rw [← mul_sum,eq,sum_add_distrib,sum_const,smul_eq_mul,eqw] at u
    change G.card + W A ≤ 34 ∧ 2*G.card + W A ≤ 34 + ∑ T ∈ G, mark X c a T
    omega
  have countV : (∑ a ∈ X, (L {a}).card)=E.card := by
    change (∑ a ∈ X, (E.filter (fun Y => {a}⊆I Y)).card)=_
    rw [exchange X E (fun a Y => {a}⊆I Y)]
    have each (Y) (hy : Y∈E) : (X.filter fun a => {a}⊆I Y).card = (I Y).card := by
      congr 1; ext a
      simp only [mem_filter,singleton_subset_iff]
      exact ⟨And.right,fun ha => ⟨iX Y (fe hy) ha,ha⟩⟩
    rw [sum_congr rfl each]
    have ecount (Y) (hy : Y∈E) : (I Y).card=1 := by
      have := ic Y (fe hy); have := (mem_powersetCard.mp (eX hy)).2; omega
    rw [sum_congr rfl ecount]
    simp
  have many := sum_le_sum degree
  let A := X.powersetCard 3
  let Z := X.powersetCard 5
  let n (B : Finset α) := (D.filter (B ⊆ ·)).card
  let k (Y : Finset α) := (D.filter (· ⊆ Y)).card
  have hd := dX
  have na : (∑ B ∈ A, n B) = 4*D.card := by
    change (∑ B ∈ A, (D.filter (B⊆·)).card) = _
    rw [exchange A D (fun B d => B⊆d)]
    have one (d) (h : d∈D) : (A.filter (·⊆d)).card=4 := by
      obtain ⟨s,sz⟩ := mem_powersetCard.mp (hd h)
      dsimp only [A]
      rw [restrict_below _ _ s,card_powersetCard,sz]; decide
    simpa [mul_comm] using sum_congr rfl one
  have kz : (∑ Y ∈ Z, k Y) = 33*D.card := by
    change (∑ Y ∈ Z, (D.filter (·⊆Y)).card) = _
    rw [exchange Z D (fun Y d => d⊆Y)]
    have one (d) (h : d∈D) : (Z.filter (d⊆·)).card=33 := by
      obtain ⟨s,sz⟩ := mem_powersetCard.mp (hd h)
      dsimp only [Z]
      rw [card_filter_powersetCard_subset _ _ _ s (by omega),sz,hX]; decide
    simpa [mul_comm] using sum_congr rfl one
  have wt : (∑ a ∈ X, ∑ T ∈ S {a}, W T) = 3*(4*D.card) := by
    rw [weightedSwap X A (fun a T => {a}⊆T) W,← na,mul_sum]
    apply sum_congr rfl
    intro T h
    obtain ⟨tx,st⟩ := mem_powersetCard.mp h
    have e : X.filter (fun a => {a}⊆T) = T := by
      ext x
      simp only [mem_filter,singleton_subset_iff]
      exact ⟨And.right,fun hx => ⟨tx hx,hx⟩⟩
    rw [e,st]

  have sz (a) (ha : a∈X) : (S {a}).card=630 := by
    dsimp only [S]; rw [card_filter_powersetCard_subset _ _ _ (singleton_subset_iff.mpr ha) (by simp),hX,card_singleton]; decide
  rw [sum_add_distrib,←mul_sum,countV,wt,sum_add_distrib,←mul_sum,←mul_sum,
    sum_congr rfl sz,sum_const,smul_eq_mul,hX] at many
  change 4*E.card + 3*(4*D.card) ≤ 34*(37*630) + 33*marks X c at many
  have mb : marks X c ≤ 3*(4*D.card) := by
    rw [← wt]
    exact sum_le_sum fun a _ => sum_le_sum (mark_le a)
  have shadow : ((X.powersetCard 5).filter fun Y => ∃ d∈D,d⊆Y).card ≤ 33*D.card := by
    rw [← kz,card_filter]
    apply sum_le_sum
    intro Y _
    split
    · rename_i h
      obtain ⟨d,hd',sub⟩ := h
      exact card_pos.mpr ⟨d,mem_filter.mpr ⟨hd',sub⟩⟩
    · exact Nat.zero_le _
  change D.card ≤ 1843 ∨ 120*D.card + 33*marks X c < 951048 ∨
    4*((X.powersetCard 5).filter (fun Y => ∃ d ∈ D, d ⊆ Y)).card + 33*marks X c <
      951048 + 12*D.card at sparse
  have parts := card_filter_add_card_filter_not (s := X.powersetCard 5) (fun Y => ∃ d∈D,d⊆Y)
  change _ + E.card = _ at parts
  rw [card_powersetCard,hX] at parts
  rw [show Nat.choose 37 5 = 435897 by decide] at parts
  omega
end OMA.RainbowFive
#print axioms OMA.RainbowFive.rainbow_five

open Erdos827 EuclideanGeometry Finset
open scoped Classical
def H1 : Prop := ∀ X : Finset ℝ², InGeneralPosition (X:Set ℝ²) →
  ∃ c : Finset ℝ²→ℝ,
    (∀ T⊆X,T.card=3 → ∀ r, c T=r ↔ OnCircleOfRadius T r) ∧
    ∀ B⊆X,B.card=2 → ∀ r, ((X\B).filter (fun z => c (insert z B)=r)).card≤2

-- Step Erdos827.erdos_827.variants.n_five_le.R1.H1: hypothesis H1 of reduction
-- Erdos827.erdos_827.variants.n_five_le.R1
-- Credit: @ivillar
--
-- REUSE. The lemmas two_distances, radius_unique_at_insert, three_insert_impossible and
-- radius_unique below are taken unchanged from the merged proof
-- proofs/Erdos827.erdos_827.variants.martinez_roldan_pensado.lean by @Genbox (PR #1550).

/-
Three non-collinear points are affinely independent, so they lie on a circle
(`AffineIndependent.existsUnique_dist_eq`); its radius is unique (`radius_unique`), so the chosen
radius `c T` satisfies `c T = r ↔ OnCircleOfRadius T r`. With no four points concyclic, at most two
third points complete a fixed chord to a triangle of a given radius (`three_insert_impossible`).
-/

open Erdos827 EuclideanGeometry Finset

namespace OMA.Erdos827FiveH1

private theorem two_distances {a b c d e : ℝ²} {r s : ℝ}
    (hab : a ≠ b) (hcd : c ≠ d)
    (ha : dist c a = r) (hb : dist d a = r) (he : dist e a = r)
    (ha' : dist c b = s) (hb' : dist d b = s) (he' : dist e b = s) :
    e = c ∨ e = d :=
  eq_of_dist_eq_of_dist_eq_of_finrank_eq_two (by simp) hab hcd ha hb he ha' hb' he'

private theorem radius_unique_at_insert {E : Finset ℝ²} (hE : E.card = 2)
    {x : ℝ²} (hx : x ∉ E) {r s : ℝ}
    (h₁ : OnCircleOfRadius (insert x E) r) (h₂ : OnCircleOfRadius (insert x E) s) :
    r = s := by
  classical
  obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hE
  obtain ⟨c, hc⟩ := h₁
  obtain ⟨d, hd⟩ := h₂
  have hax : a ∈ (insert x {a, b} : Finset ℝ²) := by simp
  have hbx : b ∈ (insert x {a, b} : Finset ℝ²) := by simp
  have hxx : x ∈ (insert x {a, b} : Finset ℝ²) := by simp
  by_cases he : c = d
  · exact (hc x hxx).symm.trans (he ▸ hd x hxx)
  · exact False.elim (hx (by
      rcases two_distances he hab (hc a hax) (hc b hbx) (hc x hxx)
        (hd a hax) (hd b hbx) (hd x hxx) with h | h <;> simp [h]))

private theorem three_insert_impossible {X E : Finset ℝ²}
    (hX : NoFourConcyclic (X : Set ℝ²)) (hEX : E ⊆ X) (hE : E.card = 2)
    {x y z : ℝ²} (hxX : x ∈ X) (hyX : y ∈ X) (hzX : z ∈ X)
    (hx : x ∉ E) (hy : y ∉ E) (hz : z ∉ E)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) {r : ℝ}
    (h₁ : OnCircleOfRadius (insert x E) r) (h₂ : OnCircleOfRadius (insert y E) r)
    (h₃ : OnCircleOfRadius (insert z E) r) : False := by
  classical
  have centers_ne {u v c : ℝ²} (huX : u ∈ X) (hvX : v ∈ X)
      (hu : u ∉ E) (hv : v ∉ E) (huv : u ≠ v)
      (huc : ∀ w ∈ insert u E, dist w c = r)
      (hvc : ∀ w ∈ insert v E, dist w c = r) : False := by
    apply hX (↑(insert u (insert v E)) : Set ℝ²)
    · intro w hw
      obtain rfl | hw := Finset.mem_insert.mp (Finset.mem_coe.mp hw)
      · exact huX
      · obtain rfl | hw := Finset.mem_insert.mp hw
        · exact hvX
        · exact hEX hw
    · rw [Set.ncard_coe_finset, Finset.card_insert_of_notMem (by simp [huv, hu]),
        Finset.card_insert_of_notMem hv, hE]
    · refine ⟨c, r, ?_⟩
      intro w hw
      obtain rfl | hw := Finset.mem_insert.mp (Finset.mem_coe.mp hw)
      · exact huc _ (Finset.mem_insert_self ..)
      · exact hvc w hw
  obtain ⟨c, hc⟩ := h₁
  obtain ⟨d, hd⟩ := h₂
  obtain ⟨e, he⟩ := h₃
  have hcd : c ≠ d := fun hh => centers_ne hxX hyX hx hy hxy hc (hh ▸ hd)
  obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hE
  have ha (w : ℝ²) : a ∈ (insert w {a, b} : Finset ℝ²) := by simp
  have hb (w : ℝ²) : b ∈ (insert w {a, b} : Finset ℝ²) := by simp
  obtain h | h := two_distances hab hcd
    ((dist_comm _ _).trans (hc a (ha x))) ((dist_comm _ _).trans (hd a (ha y)))
    ((dist_comm _ _).trans (he a (ha z))) ((dist_comm _ _).trans (hc b (hb x)))
    ((dist_comm _ _).trans (hd b (hb y))) ((dist_comm _ _).trans (he b (hb z)))
  · exact centers_ne hxX hzX hx hz hxz hc (h ▸ he)
  · exact centers_ne hyX hzX hy hz hyz hd (h ▸ he)

private theorem radius_unique {T : Finset ℝ²} (hT : T.card = 3) {r s : ℝ}
    (hr : OnCircleOfRadius T r) (hs : OnCircleOfRadius T s) : r = s := by
  classical
  obtain ⟨p, hp⟩ := Finset.card_pos.mp (by omega : 0 < T.card)
  have hE : (T.erase p).card = 2 := by
    have := Finset.card_erase_add_one hp
    omega
  exact radius_unique_at_insert hE (notMem_erase p T)
    (by simpa [insert_erase hp] using hr) (by simpa [insert_erase hp] using hs)

private theorem exists_radius {X : Finset ℝ²} (hX : NonTrilinear (X : Set ℝ²)) {T : Finset ℝ²}
    (hT : T ⊆ X) (h3 : T.card = 3) : ∃ r, OnCircleOfRadius T r := by
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp h3
  have hcol : ¬ Collinear ℝ ({a, b, c} : Set ℝ²) :=
    hX (hT (by simp)) (hT (by simp)) (hT (by simp)) hab hbc hac
  have hind : AffineIndependent ℝ ![a, b, c] := affineIndependent_iff_not_collinear_set.mpr hcol
  obtain ⟨cs, ⟨_, hcs⟩, _⟩ := hind.existsUnique_dist_eq
  refine ⟨cs.radius, cs.center, fun p hp => ?_⟩
  have hp' : p ∈ Set.range ![a, b, c] := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩
  exact EuclideanGeometry.mem_sphere.mp (hcs hp')

end OMA.Erdos827FiveH1

open Erdos827 EuclideanGeometry Finset OMA.Erdos827FiveH1 in
theorem chordColor : H1 := by
  unfold H1
  intro X hX
  obtain ⟨hNT, hNF⟩ := hX
  classical
  let c : Finset ℝ² → ℝ := fun T => if h : ∃ r, OnCircleOfRadius T r then h.choose else 0
  have hc : ∀ T ⊆ X, T.card = 3 → OnCircleOfRadius T (c T) := by
    intro T hT h3
    have h := exists_radius hNT hT h3
    simp only [c, dif_pos h]
    exact h.choose_spec
  refine ⟨c, ?_, ?_⟩
  · intro T hT h3 r
    constructor
    · rintro rfl
      exact hc T hT h3
    · intro hr
      exact radius_unique h3 (hc T hT h3) hr
  · intro B hB h2 r
    by_contra hlt
    rw [not_le] at hlt
    obtain ⟨x, y, z, hx, hy, hz, hxy, hxz, hyz⟩ := Finset.two_lt_card_iff.mp hlt
    rw [Finset.mem_filter, Finset.mem_sdiff] at hx hy hz
    have hins (w : ℝ²) (hw : w ∈ X) (hwB : w ∉ B) :
        OnCircleOfRadius (insert w B) (c (insert w B)) :=
      hc _ (Finset.insert_subset hw hB) (by rw [Finset.card_insert_of_notMem hwB, h2])
    have ox := hins x hx.1.1 hx.1.2
    have oy := hins y hy.1.1 hy.1.2
    have oz := hins z hz.1.1 hz.1.2
    rw [hx.2] at ox
    rw [hy.2] at oy
    rw [hz.2] at oz
    exact three_insert_impossible hNF hB h2 hx.1.1 hy.1.1 hz.1.1 hx.1.2 hy.1.2 hz.1.2
      hxy hxz hyz ox oy oz


namespace Sparse827
open OMA.RainbowFive

/-- The four-sets containing two distinct faces of equal circumradius. -/
noncomputable def badFours (X : Finset ℝ²) :=
  (X.powersetCard 4).filter (fun Y => ¬ HasDistinctCircumradii Y)

/-- Five-sets containing at least one bad four-set, counted without multiplicity. -/
noncomputable def covered (X : Finset ℝ²) :=
  ((X.powersetCard 5).filter (fun Y => ∃ d ∈ badFours X, d ⊆ Y)).card

/-- Count marked incidences (a,T). Some other triangle U of the same radius
shares an edge with T, and a is one endpoint of this edge. -/
noncomputable def marked (X : Finset ℝ²) : ℕ :=
  ∑ a ∈ X, ∑ T ∈ (X.powersetCard 3).filter ({a} ⊆ ·),
    if ∃ U ∈ X.powersetCard 3, a ∈ U ∧
        (∃ r, OnCircleOfRadius U r ∧ OnCircleOfRadius T r) ∧ (T ∪ U).card = 4
    then 1 else 0

/-- Three sufficient conditions, including one that takes account of the
overlap among extensions of bad four-sets. No condition is presumed automatic. -/
theorem five_of_budget (X : Finset ℝ²) (size : X.card = 37)
    (general : InGeneralPosition (X : Set ℝ²))
    (budget : (badFours X).card ≤ 1843 ∨
       120*(badFours X).card + 33*marked X < 951048 ∨
       4*covered X + 33*marked X < 951048 + 12*(badFours X).card) :
    ∃ Y ⊆ X, Y.card = 5 ∧ HasDistinctCircumradii Y := by
  obtain ⟨c,track,cap⟩ := chordColor X general
  have exactD : ((X.powersetCard 4).filter (fun Y => ¬ Set.InjOn c
      (Y.powersetCard 3 : Set (Finset ℝ²)))) = badFours X := by
    ext Y
    simp only [badFours,mem_filter]
    refine and_congr_right fun m => not_congr ?_
    have sub := (mem_powersetCard.mp m).1
    constructor
    · intro inj T ty U uy st su ne r ht hu
      exact ne (inj (mem_powersetCard.mpr ⟨ty,st⟩) (mem_powersetCard.mpr ⟨uy,su⟩)
        (((track T (ty.trans sub) st r).mpr ht).trans ((track U (uy.trans sub) su r).mpr hu).symm))
    · intro good T ht U hu eq
      obtain ⟨ty,st⟩ := mem_powersetCard.mp ht
      obtain ⟨uy,su⟩ := mem_powersetCard.mp hu
      by_contra ne
      exact good T ty U uy st su ne (c U) ((track T (ty.trans sub) st _).mp eq)
        ((track U (uy.trans sub) su _).mp rfl)
  have m : marks X c ≤ marked X := by
    apply sum_le_sum
    intro a _
    apply sum_le_sum
    intro T ht
    obtain ⟨tx,st⟩ := mem_powersetCard.mp (mem_filter.mp ht).1
    unfold mark
    split
    · rename_i h
      obtain ⟨U,hu,au,e,sz⟩ := h
      obtain ⟨ux,su⟩ := mem_powersetCard.mp hu
      have w : ∃ U ∈ X.powersetCard 3, a ∈ U ∧
          (∃ r, OnCircleOfRadius U r ∧ OnCircleOfRadius T r) ∧ (T ∪ U).card = 4 :=
        ⟨U,hu,au,⟨c T,(track U ux su _).mp e,(track T tx st _).mp rfl⟩,sz⟩
      rw [if_pos w]
    · exact Nat.zero_le _
  have good : ∃ Y⊆X, Y.card=5 ∧ Set.InjOn c (Y.powersetCard 3 : Set (Finset ℝ²)) := by
    apply rainbow_five X c size cap
    rw [exactD]
    change (badFours X).card ≤ 1843 ∨
       120*(badFours X).card + 33*marks X c < 951048 ∨
       4*covered X + 33*marks X c < 951048 + 12*(badFours X).card
    omega
  obtain ⟨Y,yx,sy,inj⟩ := good
  refine ⟨Y,yx,sy,?_⟩
  intro T ty U uy st su ne r ht hu
  exact ne (inj (mem_powersetCard.mpr ⟨ty,st⟩) (mem_powersetCard.mpr ⟨uy,su⟩)
    (((track T (ty.trans yx) st r).mpr ht).trans ((track U (uy.trans yx) su r).mpr hu).symm))

theorem five (X : Finset ℝ²) (size : X.card = 37) (general : InGeneralPosition (X : Set ℝ²))
    (sparse : ((X.powersetCard 4).filter (fun Y => ¬ HasDistinctCircumradii Y)).card ≤ 1843) :
    ∃ Y ⊆ X, Y.card = 5 ∧ HasDistinctCircumradii Y :=
  five_of_budget X size general (.inl sparse)

/-- Every bad four-set has a unique unordered pair of equal-radius faces. -/
def SimpleCollisions (X : Finset ℝ²) : Prop :=
  ∀ Y ∈ badFours X, ∃ P Q : Finset ℝ², P ∈ Y.powersetCard 3 ∧ Q ∈ Y.powersetCard 3 ∧
    P ≠ Q ∧ ∀ T ∈ Y.powersetCard 3, ∀ U ∈ Y.powersetCard 3, T ≠ U →
    (∃ r, OnCircleOfRadius U r ∧ OnCircleOfRadius T r) →
    (T = P ∧ U = Q) ∨ (T = Q ∧ U = P)

/-- A unique pair marks only the two common vertices of the two faces. -/
theorem simple_bound (X : Finset ℝ²) (simple : SimpleCollisions X) :
    marked X ≤ 4*(badFours X).card := by
  classical
  unfold SimpleCollisions at simple
  choose! p q hp hq ne uniq using simple
  let D := badFours X
  let I (Y : Finset ℝ²) := p Y ∩ q Y
  let S (a : ℝ²) := (X.powersetCard 3).filter ({a} ⊆ ·)
  let R (a : ℝ²) (T Y : Finset ℝ²) := a ∈ I Y ∧ T ∈ ({p Y,q Y} : Finset (Finset ℝ²))
  have one (a : ℝ²) (T : Finset ℝ²) (ht : T∈S a) :
      (if ∃ U ∈ X.powersetCard 3, a ∈ U ∧
        (∃ r, OnCircleOfRadius U r ∧ OnCircleOfRadius T r) ∧ (T ∪ U).card = 4
      then 1 else 0) ≤ (D.filter (R a T)).card := by
    split
    · rename_i h
      obtain ⟨U,hu,au,col,sz⟩ := h
      obtain ⟨tx,st⟩ := mem_powersetCard.mp (mem_filter.mp ht).1
      have at' := singleton_subset_iff.mp (mem_filter.mp ht).2
      obtain ⟨ux,su⟩ := mem_powersetCard.mp hu
      have tu : T ≠ U := by
        intro e
        rw [e,union_idempotent] at sz
        omega
      have d : T ∪ U ∈ D := by
        refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨union_subset tx ux,sz⟩,?_⟩
        obtain ⟨r,h₁,h₂⟩ := col
        exact fun good => good T subset_union_left U subset_union_right st su tu r h₂ h₁
      refine card_pos.mpr ⟨T ∪ U,mem_filter.mpr ⟨d,?_⟩⟩
      have e := uniq _ d T (mem_powersetCard.mpr ⟨subset_union_left,st⟩)
        U (mem_powersetCard.mpr ⟨subset_union_right,su⟩) tu col
      rcases e with ⟨ep,eq⟩ | ⟨eq,ep⟩
      · exact ⟨mem_inter.mpr ⟨ep ▸ at',eq ▸ au⟩,by simp [← ep]⟩
      · exact ⟨mem_inter.mpr ⟨ep ▸ au,eq ▸ at'⟩,by simp [← eq]⟩
    · exact Nat.zero_le _
  have cap (a : ℝ²) (Y : Finset ℝ²) (hy : Y∈D) :
      ((S a).filter (fun T => R a T Y)).card ≤ if a∈I Y then 2 else 0 := by
    split
    · have sub : (S a).filter (fun T => R a T Y) ⊆ {p Y,q Y} :=
        fun _ h => (mem_filter.mp h).2.2
      exact (card_le_card sub).trans (by simp [ne Y hy])
    · rename_i h
      simp [R,h]
  have outer (Y) (hy : Y∈D) : (∑ a ∈ X, if a∈I Y then 2 else 0) ≤ 4 := by
    have lt : (I Y).card < (p Y).card := by
      apply card_lt_card
      refine ⟨inter_subset_left,fun h => ne Y hy ?_⟩
      apply eq_of_subset_of_card_le (Subset.trans h inter_subset_right)
      rw [(mem_powersetCard.mp (hp Y hy)).2,(mem_powersetCard.mp (hq Y hy)).2]
    rw [(mem_powersetCard.mp (hp Y hy)).2] at lt
    rw [← sum_filter,sum_const,smul_eq_mul]
    have sub : X.filter (fun a => a∈I Y) ⊆ I Y := fun a h => (mem_filter.mp h).2
    have := card_le_card sub
    omega
  calc
    marked X ≤ ∑ a ∈ X, ∑ T ∈ S a, (D.filter (R a T)).card :=
      sum_le_sum fun a _ => sum_le_sum (one a)
    _ ≤ ∑ a ∈ X, ∑ Y ∈ D, if a∈I Y then 2 else 0 := by
      apply sum_le_sum
      intro a _
      rw [exchange (S a) D (R a)]
      exact sum_le_sum (cap a)
    _ ≤ 4*D.card := by
      rw [sum_comm]
      simpa only [sum_const,smul_eq_mul,mul_comm D.card] using sum_le_sum outer

theorem five_of_simple (X : Finset ℝ²) (size : X.card = 37)
    (general : InGeneralPosition (X : Set ℝ²))
    (simple : SimpleCollisions X) (bound : (badFours X).card ≤ 3773) :
    ∃ Y ⊆ X, Y.card = 5 ∧ HasDistinctCircumradii Y := by
  have m := simple_bound X simple
  exact five_of_budget X size general (.inr (.inl (by omega)))

#print axioms five_of_simple

end Sparse827
#print axioms Sparse827.five_of_budget
#print axioms Sparse827.five

