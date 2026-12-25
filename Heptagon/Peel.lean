/-
Copyright (c) 2026 Wilhelm Klopp. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AI systems (Claude, by Anthropic), directed by Wilhelm Klopp
-/
module

public import Heptagon.Cut19

/-!
# Families of 6-cups and their labels

All 6-cups of `Q` are to be met. The labels are those of `Q` and stay fixed when points are deleted. The file has the notions that the
proofs with 22 and 21 points share: `allSix` (all 6-cups of a set), `Peel` (a run of deletions that empties a family), and what follows if the leftmost
start and the rightmost end of a family both have a label that occurs a second time.
-/

@[expose] public section

open Finset

namespace Heptagon

open FourCap

variable {P : Type*} [LinearOrder P] {cup : P → P → P → Prop}

/-! ### Runs -/

section Run

variable {Λ : Type*} [DecidableEq Λ]

variable {L R : P → Λ} {ok : Finset (Finset P) → P → Prop} {F : Finset (Finset P)} {T : Finset P}
  {d : ℕ}

theorem del_ssubset {v : P} (h : ∃ D ∈ F, v ∈ D) : del F v ⊂ F := by
  obtain ⟨D, hD, hv⟩ := h
  exact (ssubset_iff_of_subset del_subset).2 ⟨D, hD, fun h1 => (mem_del.1 h1).2 hv⟩

end Run

/-! ### All 6-cups of a set, windows -/

section Windows

variable [∀ a b c, Decidable (cup a b c)] {Q : Finset P}

variable (cup Q) in
/-- All 6-cups of `Q`. -/
def allSix : Finset (Finset P) := Q.powerset.filter fun D => IsCup cup D ∧ #D = 6

theorem mem_allSix {D : Finset P} : D ∈ allSix cup Q ↔ D ⊆ Q ∧ IsCup cup D ∧ #D = 6 := by
  simp [allSix]

theorem sixCups_allSix : SixCups cup Q (allSix cup Q) := fun _ hD => mem_allSix.1 hD

omit [∀ a b c, Decidable (cup a b c)] in
/-- The first start and the last end of a nonempty family of 6-cups. -/
theorem SixCups.exists_extremes {F : Finset (Finset P)} (h : SixCups cup Q F) (hne : F.Nonempty) :
    ∃ x ∈ starts F, ∃ p ∈ ends F, (∀ y ∈ starts F, x ≤ y) ∧ (∀ q ∈ ends F, q ≤ p) ∧
      ∀ D ∈ F, ∀ d ∈ D, x ≤ d ∧ d ≤ p := by
  obtain ⟨D₀, hD₀⟩ := hne
  obtain ⟨x₀, p₀, _, hx₀, hp₀⟩ := h.exists_start hD₀
  obtain ⟨x, hx, hmin⟩ := exists_first ⟨x₀, hx₀⟩
  obtain ⟨p, hp, hmax⟩ := exists_last ⟨p₀, hp₀⟩
  refine ⟨x, hx, p, hp, hmin, hmax, fun D hD d hd => ?_⟩
  obtain ⟨y, q, hA, hy, hq⟩ := h.exists_start hD
  exact ⟨(hmin y hy).trans (hA.start_le d hd), (hA.le_end d hd).trans (hmax q hq)⟩

omit [∀ a b c, Decidable (cup a b c)] in
/-- **A vertex of the upper hull splits.** If `v ∈ Q` is above every segment between live points on both sides
of it, every live 6-cup without `v` lies on one side of `v`. -/
theorem hull_split (B : Ban cup Q) {F : Finset (Finset P)} (hF : SixCups cup Q F) {v : P} (hv : v ∈ Q)
    (hull : ∀ D ∈ F, ∀ D' ∈ F, ∀ a ∈ D, ∀ b ∈ D', a < v → v < b → ¬ cup a v b) :
    ∀ D ∈ del F v, (∀ d ∈ D, d < v) ∨ ∀ d ∈ D, v < d := by
  intro D hD
  obtain ⟨hDF, hvD⟩ := mem_del.1 hD
  obtain ⟨x, p, hA, _, _⟩ := hF.exists_start hDF
  rcases lt_or_gt_of_ne (fun e => hvD (e ▸ hA.mem_start) : x ≠ v) with h1 | h1
  · rcases lt_or_gt_of_ne (fun e => hvD (e ▸ hA.mem_end) : p ≠ v) with h2 | h2
    · exact Or.inl fun d hd => (hA.le_end d hd).trans_lt h2
    · exact absurd (hA.chord B hv h1 h2) (hull D hDF D hDF x hA.mem_start p hA.mem_end h1 h2)
  · exact Or.inr fun d hd => h1.trans_le (hA.start_le d hd)

end Windows

/-! ### Stuck states -/

section Stuck

variable [∀ a b c, Decidable (cup a b c)] {Q : Finset P}

variable (cup Q) in
/-- Every label of a live start is used by another live start, and every label of a live end by another
live end. -/
def Stuck (F : Finset (Finset P)) : Prop :=
  F.Nonempty ∧ (∀ x ∈ starts F, ∃ y ∈ starts F, y ≠ x ∧ lab cup Q y = lab cup Q x) ∧
    ∀ p ∈ ends F, ∃ q ∈ ends F, q ≠ p ∧ labR cup Q q = labR cup Q p

/-- A label used by two points has second part at least 1. -/
theorem one_le_sec_of_lab_eq (B : Ban cup Q) {x y : P} (hx : x ∈ Q) (hy : y ∈ Q) (hne : x ≠ y)
    (h : lab cup Q x = lab cup Q y) : 1 ≤ sec cup Q x := by
  have key : ∀ {x y : P}, x ∈ Q → y ∈ Q → x < y → lab cup Q x = lab cup Q y → 1 ≤ sec cup Q y := by
    intro x y hx hy hxy h
    have h1 := three_le_rk_of_lab B.rule hx hy hxy h
    exact (one_le_rk (c := neg cup) hx hy hxy).trans (le_sec (c := cup) hx (by omega))
  rcases lt_or_gt_of_ne hne with h1 | h1
  · have h2 : sec cup Q x = sec cup Q y := congrArg Prod.snd h
    exact h2 ▸ key hx hy h1 h
  · exact key hy hx h1 h.symm

end Stuck

/-! ### The extreme points of a family -/

section Extreme

variable [∀ a b c, Decidable (cup a b c)] {Q : Finset P}

variable (cup Q) in
/-- A double stage: `x` is the leftmost live start and `p` the rightmost live end, some other live start has
the label of `x` and some other live end the label of `p`. -/
structure Double (F : Finset (Finset P)) (x p : P) : Prop where
  start : x ∈ starts F
  first : ∀ y ∈ starts F, x ≤ y
  isEnd : p ∈ ends F
  last : ∀ q ∈ ends F, q ≤ p
  repStart : ∃ y ∈ starts F, y ≠ x ∧ lab cup Q y = lab cup Q x
  repEnd : ∃ q ∈ ends F, q ≠ p ∧ labR cup Q q = labR cup Q p

end Extreme

/-! ### Failures

From here on all heptagons are forbidden (`NoGon`), not only those of a 6-cup and one point above it. -/

/-- No convex 7-gon: a cup and a cap with the same first and last point have at most 8 points together (the
two common points counted twice). The same as `NoSeven` in `Ballot.lean`. -/
def NoGon (cup : P → P → P → Prop) (Q : Finset P) : Prop :=
  ∀ A ⊆ Q, ∀ B ⊆ Q, IsCup cup A → IsCap cup B → ∀ a z, a < z → a ∈ A → z ∈ A → a ∈ B → z ∈ B →
    (∀ v ∈ A, a ≤ v ∧ v ≤ z) → (∀ v ∈ B, a ≤ v ∧ v ≤ z) → #A + #B ≤ 8

theorem NoGon.dual {Q : Finset P} (h : NoGon cup Q) : NoGon (P := Pᵒᵈ) (rev cup) Q :=
  fun A hA B hB hcup hcap a z haz haA hzA haB hzB h1 h2 =>
    h A hA B hB (isCup_rev.1 hcup) (isCap_rev.1 hcap) z a haz hzA haA hzB haB
      (fun v hv => (h1 v hv).symm) fun v hv => (h2 v hv).symm

theorem isCap_of_isCup_neg {A : Finset P} (h : IsCup (neg cup) A) : IsCap cup A := h

/-- `NoGon`, no 6-cap and the four-point rule give all of `Ban`. -/
theorem NoGon.ban (hr : FourPointRule cup) {Q : Finset P} (h6 : NoCap cup 6 Q) (h : NoGon cup Q) :
    Ban cup Q where
  rule := hr
  noCap := h6
  noCup := fun A hA hcup hcard => by
    obtain ⟨a, ha, ha'⟩ := exists_first (card_pos.1 (by omega : 0 < #A))
    obtain ⟨z, hz, hz'⟩ := exists_last (card_pos.1 (by omega : 0 < #A))
    have haz : a < z := by
      refine lt_of_le_of_ne (ha' z hz) fun e => ?_
      have : #A ≤ 1 := card_le_one.2 fun u hu v hv => by
        rw [le_antisymm (hz' u hu) (e ▸ ha' u hu), le_antisymm (hz' v hv) (e ▸ ha' v hv)]
      omega
    have := h A hA {a, z} (insert_subset (hA ha) (singleton_subset_iff.2 (hA hz))) hcup
      (isCap_of_isCup_neg isCup_pair) a z haz ha hz (by simp) (by simp)
      (fun v hv => ⟨ha' v hv, hz' v hv⟩) (fun v hv => by
        rcases mem_insert.1 hv with rfl | hv
        · exact ⟨le_rfl, haz.le⟩
        · rw [mem_singleton.1 hv]; exact ⟨haz.le, le_rfl⟩)
    rw [card_pair haz.ne] at this
    omega
  noPlus := fun D hDQ hD hcard a ha y hy hfirst hlast z hz haz hzy => by
    by_contra hc
    obtain ⟨c1, n1, t1⟩ := (tail_pair haz).extend (neg_rule hr) isCup_pair hzy hc
    have := h D hDQ _ (insert_subset (hDQ hy) (insert_subset (hDQ ha) (singleton_subset_iff.2 hz)))
      hD (isCap_of_isCup_neg c1) a y (haz.trans hzy) ha hy (by simp) (by simp)
      (fun v hv => ⟨hfirst v hv, hlast v hv⟩) (fun v hv => ⟨by
        simp only [mem_insert, mem_singleton] at hv
        rcases hv with rfl | rfl | rfl
        · exact (haz.trans hzy).le
        · exact le_rfl
        · exact haz.le, t1.le v hv⟩)
    rw [n1, card_pair haz.ne] at this
    omega

section

variable [∀ a b c, Decidable (cup a b c)] {Q : Finset P}

/-- **Nonextension.** A point `y` after the end `z` of a 6-cup: a 3-cap ends with `z, y`. -/
theorem Arc.two_le_cap (B : Ban cup Q) {D : Finset P} {s z y : P} (h : Arc cup Q D s z) (hy : y ∈ Q)
    (hzy : z < y) : 2 ≤ rk (neg cup) Q z y := by
  obtain ⟨e, he, _, hez, h5⟩ := h.exists_last_edge
  have hz := h.subset h.mem_end
  have hc : ¬ cup e z y := fun hc => by
    have h1 := rk_step B.rule he hz hy hez hzy hc
    have h2 := one_le_rkO (cup := cup) hz hy hzy
    have := B.cups z y
    omega
  have h1 := rk_step (neg_rule B.rule) he hz hy hez hzy hc
  have h2 := one_le_rk (c := neg cup) he hz hez
  omega

/-- The signs at a failure: `x < z < y < p`, the edge `x, y` ends a cup with three edges, the edge
`z, p` starts one, `z` and `y` lie below the segment from `x` to `p`, and a 3-cap ends with `z, y`. If `y` has the
label of `x`, then the second part of the label is at least 2 and `x, z` ends a longer cap. -/
theorem Ban.fail_left (B : Ban cup Q) {x z y p : P} (hx : x ∈ Q) (hz : z ∈ Q) (hy : y ∈ Q) (hp : p ∈ Q)
    (hxz : x < z) (hzy : z < y) (hyp : y < p) (c2 : cup x z p)
    (h1 : 3 ≤ rk cup Q x y) (h2 : 3 ≤ rkO cup Q z p) (h3 : 2 ≤ rk (neg cup) Q z y)
    (hs : sec cup Q x = sec cup Q y) :
    2 ≤ sec cup Q x ∧ sec cup Q x + 1 ≤ rk (neg cup) Q x z := by
  have h4 : rk cup Q x z ≤ 2 := by
    by_contra h
    have := rk_step B.rule hx hz hp hxz (hzy.trans hyp) c2
    have := B.cups z p
    omega
  have c3 : cup x z y := by
    by_contra h
    have := rk_mono' B.rule hx hz hxz hzy h
    omega
  have h5 := rk_step B.rule hx hz hy hxz hzy c3
  have h6 := one_le_rk (c := cup) hx hz hxz
  have h7 := le_sec (c := cup) (x := y) hz (by omega)
  have h8 : 2 ≤ sec cup Q x := by omega
  refine ⟨h8, ?_⟩
  obtain ⟨v, hv, hv2, he⟩ := sec_spec (c := cup) (Q := Q) (x := x) (by omega)
  have hvx := (rk_mem (c := cup) (Q := Q) (x := v) (y := x) (by omega)).2.2
  by_cases hc : cup v x z
  · have := rk_step B.rule hv hx hz hvx hxz hc
    omega
  · have := rk_step (neg_rule B.rule) hv hx hz hvx hxz hc
    omega

omit [∀ a b c, Decidable (cup a b c)] in
/-- The points of a 6-cup in order. -/
theorem Arc.points {D : Finset P} {x p : P} (h : Arc cup Q D x p) :
    ∃ b ∈ D, ∃ c ∈ D, ∃ d ∈ D, ∃ e ∈ D, x < b ∧ b < c ∧ c < d ∧ d < e ∧ e < p := by
  have h6 := h.card
  obtain ⟨e, p', h1⟩ := exists_tail (A := D) (by omega)
  have hp : p' = p := le_antisymm (h.le_end _ h1.2.1) (h1.le _ h.mem_end)
  rw [hp] at h1
  have n1 := card_erase_of_mem h1.2.1
  obtain ⟨d, h2⟩ := h1.prev (by omega)
  have n2 := card_erase_of_mem h2.2.1
  obtain ⟨c, h3⟩ := h2.prev (by omega)
  have n3 := card_erase_of_mem h3.2.1
  obtain ⟨b, h4⟩ := h3.prev (by omega)
  have n4 := card_erase_of_mem h4.2.1
  obtain ⟨a, h5⟩ := h4.prev (by omega)
  have mb := mem_of_mem_erase (mem_of_mem_erase (mem_of_mem_erase h4.1))
  have mc := mem_of_mem_erase (mem_of_mem_erase h3.1)
  have md := mem_of_mem_erase h2.1
  have ma := mem_of_mem_erase (mem_of_mem_erase (mem_of_mem_erase (mem_of_mem_erase h5.1)))
  exact ⟨b, mb, c, mc, d, md, e, h1.1, (h.start_le a ma).trans_lt h5.2.2.1, h4.2.2.1, h3.2.2.1,
    h2.2.2.1, h1.2.2.1⟩

/-! ### Failures -/

variable (cup) in
/-- The live points lie below the segment from `x` to `p`: the upper hull of the live points between `x` and
`p` has only the two vertices `x` and `p`. -/
def Roof (F : Finset (Finset P)) (x p : P) : Prop :=
  ∀ D ∈ F, ∀ u ∈ D, x < u → u < p → cup x u p

/-- What a failure (a double stage with a two-point hull) forces. Here `a` is any other live start whose
label is not larger than that of `x`, and `z` is any other live end with the label of `p`. -/
structure FailFacts (cup : P → P → P → Prop) [∀ a b c, Decidable (cup a b c)] (Q : Finset P)
    (x p a z : P) : Prop where
  lt1 : x < z
  lt2 : z < a
  lt3 : a < p
  signA : cup x a p
  signZ : cup x z p
  rankA : 3 ≤ rk cup Q x a
  rankZ : 3 ≤ rkO cup Q z p

theorem Double.facts (B : Ban cup Q) {F : Finset (Finset P)} (hF : SixCups cup Q F) {x p a z : P}
    (h : Double cup Q F x p) (hroof : Roof cup F x p) (ha : a ∈ starts F) (hax : a ≠ x)
    (hh : hgt cup Q a ≤ hgt cup Q x) (hs : sec cup Q a ≤ sec cup Q x) (hz : z ∈ ends F) (hzp : z ≠ p)
    (hR : labR cup Q z = labR cup Q p) : FailFacts cup Q x p a z := by
  obtain ⟨Dx, _, _, _, hAx⟩ := hF.arc_of_start h.start
  obtain ⟨Dp, _, _, _, hAp⟩ := hF.arc_of_end h.isEnd
  obtain ⟨Da, hDa, q, hq, hAa⟩ := hF.arc_of_start ha
  obtain ⟨Dz, hDz, s, hs', hAz⟩ := hF.arc_of_end hz
  have hxQ := hAx.subset hAx.mem_start
  have hpQ := hAp.subset hAp.mem_end
  have haQ := hAa.subset hAa.mem_start
  have hzQ := hAz.subset hAz.mem_end
  have hxa : x < a := lt_of_le_of_ne (h.first a ha) hax.symm
  have hzp : z < p := lt_of_le_of_ne (h.last z hz) hzp
  have hap : a < p := hAa.lt.trans_le (h.last q hq)
  have hxz : x < z := (h.first s hs').trans_lt hAz.lt
  have c1 := hroof Da hDa a hAa.mem_start hxa hap
  have c2 := hroof Dz hDz z hAz.mem_end hxz hzp
  have h1 := three_le_rk B.rule hxQ haQ hxa hh hs
  have h2 := three_le_rkO_of_labR B.rule hzQ hpQ hzp hR
  exact ⟨hxz, not_le.1 fun hle => B.no_missed hxQ haQ hzQ hpQ hxa hle hzp c1 c2 h1 h2, hap, c1, c2, h1, h2⟩

end

end Heptagon
