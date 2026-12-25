/-
Copyright (c) 2026 Wilhelm Klopp. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AI systems (Claude, by Anthropic), directed by Wilhelm Klopp
-/
module

public import Heptagon.Labels

/-!
# The labels of the ends of 6-cups, and families of 6-cups

`Q` has no 7-cup, no 6-cap and no convex polygon made of a 6-cup and one point above it (`Ban`). Then the start of a 6-cup has one of ten labels
(`Arc.lab_mem_ten`), and so has the end (`Arc.labR_mem_ten`). `starts F`, `ends F`: the first and the last points of a family `F` of 6-cups.
-/

@[expose] public section

open Finset

namespace Heptagon

open FourCap

variable {P : Type*} [LinearOrder P] {cup : P → P → P → Prop}

/-- What is forbidden in `Q`: 7-cups, 6-caps, and a 6-cup with a point above the segment from its first
to its last point. -/
structure Ban (cup : P → P → P → Prop) (Q : Finset P) : Prop where
  rule : FourPointRule cup
  noCup : NoCup cup 7 Q
  noCap : NoCap cup 6 Q
  noPlus : NoCupPlusOne cup 6 Q

/-- `D` is a 6-cup of `Q` from `x` to `p`. -/
structure Arc (cup : P → P → P → Prop) (Q D : Finset P) (x p : P) : Prop where
  subset : D ⊆ Q
  isCup : IsCup cup D
  card : #D = 6
  mem_start : x ∈ D
  start_le : ∀ d ∈ D, x ≤ d
  mem_end : p ∈ D
  le_end : ∀ d ∈ D, d ≤ p

theorem Ban.dual {Q : Finset P} (B : Ban cup Q) : Ban (P := Pᵒᵈ) (rev cup) Q where
  rule := B.rule.dual
  noCup := fun A hA h => B.noCup A hA (isCup_rev.1 h)
  noCap := fun A hA h => B.noCap A hA (isCap_rev.1 h)
  noPlus := fun D hDQ hD hcard a ha y hy hfirst hlast z hz haz hzy =>
    B.noPlus D hDQ (isCup_rev.1 hD) hcard y hy a ha hlast hfirst z hz hzy haz

theorem Arc.dual {Q D : Finset P} {x p : P} (h : Arc cup Q D x p) :
    Arc (P := Pᵒᵈ) (rev cup) Q D p x :=
  ⟨h.subset, isCup_rev.2 h.isCup, h.card, h.mem_end, h.le_end, h.mem_start, h.start_le⟩

section

variable {Q : Finset P} {D D' : Finset P} {x p : P}

theorem Arc.lt (h : Arc cup Q D x p) : x < p := by
  refine lt_of_le_of_ne (h.start_le p h.mem_end) fun hxp => ?_
  have : #D ≤ 1 := card_le_one.2 fun a ha b hb => by
    have h1 := le_antisymm (h.le_end a ha) (hxp ▸ h.start_le a ha)
    have h2 := le_antisymm (h.le_end b hb) (hxp ▸ h.start_le b hb)
    rw [h1, h2]
  have := h.card
  omega

/-- **Chord.** A point of `Q` between the ends of a 6-cup lies below the chord. -/
theorem Arc.chord (B : Ban cup Q) (h : Arc cup Q D x p) {y : P} (hy : y ∈ Q) (hxy : x < y)
    (hyp : y < p) : cup x y p :=
  B.noPlus D h.subset h.isCup h.card x h.mem_start p h.mem_end h.start_le h.le_end y hy hxy hyp

variable [∀ a b c, Decidable (cup a b c)]

theorem Ban.cups (B : Ban cup Q) (x y : P) : rk cup Q x y + rkO cup Q x y ≤ 6 :=
  rk_add_rkO_le B.rule (by norm_num) B.noCup x y

theorem Ban.caps (B : Ban cup Q) (x y : P) : rk (neg cup) Q x y + rkE cup Q x y ≤ 5 :=
  rk_add_rkO_le (cup := neg cup) (neg_rule B.rule) (by norm_num) B.noCap x y

/-- The last edge `e, p` of a 6-cup has rank at least 5. -/
theorem Arc.exists_last_edge (h : Arc cup Q D x p) : ∃ e ∈ Q, x < e ∧ e < p ∧ 5 ≤ rk cup Q e p := by
  obtain ⟨e, p', hT⟩ := exists_tail (A := D) (by rw [h.card]; norm_num)
  have hp : p' = p := le_antisymm (h.le_end _ hT.2.1) (hT.le _ h.mem_end)
  rw [hp] at hT
  obtain ⟨d, hd⟩ := hT.prev (by rw [h.card]; norm_num)
  exact ⟨e, h.subset hT.1, (h.start_le d (mem_of_mem_erase hd.1)).trans_lt hd.2.2.1, hT.2.2.1,
    le_rk ⟨D, h.subset, h.isCup, h.card, hT⟩⟩

/-- The first edge `x, b` of a 6-cup has rank at least 5. -/
theorem Arc.exists_first_edge (h : Arc cup Q D x p) :
    ∃ b ∈ Q, x < b ∧ b < p ∧ 5 ≤ rkO cup Q x b := by
  obtain ⟨b, hb, h1, h2, h3⟩ := h.dual.exists_last_edge
  exact ⟨b, hb, h2, h1, h3⟩

/-- **Ten labels.** A cap that ends at the start of a 6-cup has at most three edges. -/
theorem Arc.hgt_le (B : Ban cup Q) (h : Arc cup Q D x p) : hgt cup Q x ≤ 3 := by
  by_contra hlt
  obtain ⟨u, hu, he⟩ := hgt_spec (c := cup) (Q := Q) (x := x) (by omega)
  obtain ⟨hu, hx, hux⟩ := rk_mem (c := neg cup) (Q := Q) (x := u) (y := x) (by omega)
  obtain ⟨b, hb, hxb, _, h5⟩ := h.exists_first_edge
  by_cases hc : cup u x b
  · have h1 := rk_step B.rule hu hx hb hux hxb hc
    have h2 := one_le_rk (c := cup) hu hx hux
    have := B.cups x b
    omega
  · have h1 := rk_step (neg_rule B.rule) hu hx hb hux hxb hc
    have h2 : 1 ≤ rkE cup Q x b := one_le_rk (P := Pᵒᵈ) hb hx hxb
    have := B.caps x b
    omega

/-- The ten labels `(i, j)`, `j ≤ i ≤ 3`. -/
def ten : Finset (ℕ × ℕ) := (range 4 ×ˢ range 4).filter fun t => t.2 ≤ t.1

theorem card_ten : #ten = 10 := by decide

theorem Arc.lab_mem_ten (B : Ban cup Q) (h : Arc cup Q D x p) : lab cup Q x ∈ ten := by
  have h1 := h.hgt_le B
  have h2 := sec_le_hgt (c := cup) (Q := Q) (x := x)
  simp only [ten, lab, mem_filter, mem_product, mem_range]
  omega

theorem Arc.labR_mem_ten (B : Ban cup Q) (h : Arc cup Q D x p) : labR cup Q p ∈ ten :=
  h.dual.lab_mem_ten B.dual

/-- **No missed arc**, in terms of signs: if `x, y, p` and `x, z, p` are cups, `x < y ≤ z < p`, some cup with
three edges ends with `x, y`, then none with three edges starts with `z, p`. -/
theorem Ban.no_missed (B : Ban cup Q) {y z : P} (hx : x ∈ Q) (hy : y ∈ Q) (hz : z ∈ Q) (hp : p ∈ Q)
    (hxy : x < y) (hyz : y ≤ z) (hzp : z < p) (c1 : cup x y p) (c2 : cup x z p)
    (h1 : 3 ≤ rk cup Q x y) (h2 : 3 ≤ rkO cup Q z p) : False := by
  have h3 := rk_step B.rule hx hy hp hxy (hyz.trans_lt hzp) c1
  rcases hyz.eq_or_lt with rfl | hyz
  · have := B.cups y p
    omega
  · by_cases hc : cup x y z
    · have h4 := rk_mono B.rule hx hz hxy hyz hc
      have h5 := rk_step B.rule hx hz hp (hxy.trans hyz) hzp c2
      have := B.cups z p
      omega
    · have h4 : cup y z p := by_contra fun n => (B.rule x y z p hxy hyz hzp).2.2.2.2.2.1 ⟨hc, c2, n⟩
      have h5 := rkO_mono B.rule hy hp hyz hzp h4
      have := B.cups y p
      omega

end

/-! ### Families of 6-cups, their starts and ends -/

/-- First points of the members of `F`. -/
def starts (F : Finset (Finset P)) : Finset P := F.biUnion fun D => D.filter fun x => ∀ d ∈ D, x ≤ d

/-- Last points of the members of `F`. -/
def ends (F : Finset (Finset P)) : Finset P := F.biUnion fun D => D.filter fun p => ∀ d ∈ D, d ≤ p

/-- The members of `F` that survive the deletion of the point `v`. -/
def del (F : Finset (Finset P)) (v : P) : Finset (Finset P) := F.filter fun D => v ∉ D

/-- All members of `F` are 6-cups of `Q`. -/
def SixCups (cup : P → P → P → Prop) (Q : Finset P) (F : Finset (Finset P)) : Prop :=
  ∀ D ∈ F, D ⊆ Q ∧ IsCup cup D ∧ #D = 6

theorem mem_starts {F : Finset (Finset P)} {x : P} :
    x ∈ starts F ↔ ∃ D ∈ F, x ∈ D ∧ ∀ d ∈ D, x ≤ d := by simp [starts]

theorem mem_ends {F : Finset (Finset P)} {p : P} :
    p ∈ ends F ↔ ∃ D ∈ F, p ∈ D ∧ ∀ d ∈ D, d ≤ p := by simp [ends]

theorem mem_del {F : Finset (Finset P)} {v : P} {D : Finset P} : D ∈ del F v ↔ D ∈ F ∧ v ∉ D :=
  mem_filter

theorem starts_mono {F G : Finset (Finset P)} (h : F ⊆ G) : starts F ⊆ starts G :=
  biUnion_subset_biUnion_of_subset_left _ h

theorem ends_mono {F G : Finset (Finset P)} (h : F ⊆ G) : ends F ⊆ ends G :=
  biUnion_subset_biUnion_of_subset_left _ h

theorem del_subset {F : Finset (Finset P)} {v : P} : del F v ⊆ F := filter_subset _ _

theorem notMem_starts_del {F : Finset (Finset P)} {v : P} : v ∉ starts (del F v) := fun h => by
  obtain ⟨D, hD, h1, _⟩ := mem_starts.1 h
  exact (mem_del.1 hD).2 h1

theorem notMem_ends_del {F : Finset (Finset P)} {v : P} : v ∉ ends (del F v) := fun h => by
  obtain ⟨D, hD, h1, _⟩ := mem_ends.1 h
  exact (mem_del.1 hD).2 h1

theorem SixCups.mono {Q : Finset P} {F G : Finset (Finset P)} (h : SixCups cup Q G) (hF : F ⊆ G) :
    SixCups cup Q F := fun D hD => h D (hF hD)

theorem SixCups.exists_start {Q : Finset P} {F : Finset (Finset P)} (h : SixCups cup Q F) {D : Finset P}
    (hD : D ∈ F) : ∃ x p, Arc cup Q D x p ∧ x ∈ starts F ∧ p ∈ ends F := by
  obtain ⟨h1, h2, h3⟩ := h D hD
  have hne : D.Nonempty := card_pos.1 (by omega)
  obtain ⟨x, hx, hx'⟩ := exists_first hne
  obtain ⟨p, hp, hp'⟩ := exists_last hne
  exact ⟨x, p, ⟨h1, h2, h3, hx, hx', hp, hp'⟩, mem_starts.2 ⟨D, hD, hx, hx'⟩,
    mem_ends.2 ⟨D, hD, hp, hp'⟩⟩

theorem SixCups.arc_of_start {Q : Finset P} {F : Finset (Finset P)} (h : SixCups cup Q F) {x : P}
    (hx : x ∈ starts F) : ∃ D ∈ F, ∃ p ∈ ends F, Arc cup Q D x p := by
  obtain ⟨D, hD, hxD, hx'⟩ := mem_starts.1 hx
  obtain ⟨y, p, hA, _, hp⟩ := h.exists_start hD
  obtain rfl : y = x := le_antisymm (hA.start_le x hxD) (hx' y hA.mem_start)
  exact ⟨D, hD, p, hp, hA⟩

theorem SixCups.arc_of_end {Q : Finset P} {F : Finset (Finset P)} (h : SixCups cup Q F) {p : P}
    (hp : p ∈ ends F) : ∃ D ∈ F, ∃ x ∈ starts F, Arc cup Q D x p := by
  obtain ⟨D, hD, hpD, hp'⟩ := mem_ends.1 hp
  obtain ⟨x, q, hA, hx, _⟩ := h.exists_start hD
  obtain rfl : q = p := le_antisymm (hp' q hA.mem_end) (hA.le_end p hpD)
  exact ⟨D, hD, x, hx, hA⟩

section Labels

variable {Λ : Type*} [DecidableEq Λ] (L R : P → Λ)

/-- The number of labels on starts plus the number of labels on ends. -/
def numLabels (F : Finset (Finset P)) : ℕ := #((starts F).image L) + #((ends F).image R)

variable {L R}

theorem numLabels_mono {F G : Finset (Finset P)} (h : F ⊆ G) : numLabels L R F ≤ numLabels L R G :=
  Nat.add_le_add (card_le_card (image_subset_image (starts_mono h)))
    (card_le_card (image_subset_image (ends_mono h)))

theorem SixCups.two_le_numLabels {Q : Finset P} {F : Finset (Finset P)} (h : SixCups cup Q F)
    (hne : F.Nonempty) : 2 ≤ numLabels L R F := by
  obtain ⟨D, hD⟩ := hne
  obtain ⟨x, p, _, hx, hp⟩ := h.exists_start hD
  have h1 := card_pos.2 ⟨_, mem_image_of_mem L hx⟩
  have h2 := card_pos.2 ⟨_, mem_image_of_mem R hp⟩
  unfold numLabels
  omega

end Labels

/-! ### At most twenty labels -/

section Main

variable [∀ a b c, Decidable (cup a b c)] {Q : Finset P}

/-- At most ten labels on each side. -/
theorem SixCups.numLabels_le (B : Ban cup Q) {F : Finset (Finset P)} (h : SixCups cup Q F) :
    numLabels (lab cup Q) (labR cup Q) F ≤ 20 := by
  have h1 : (starts F).image (lab cup Q) ⊆ ten := fun l hl => by
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hl
    obtain ⟨_, _, _, _, hA⟩ := h.arc_of_start hx
    exact hA.lab_mem_ten B
  have h2 : (ends F).image (labR cup Q) ⊆ ten := fun l hl => by
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hl
    obtain ⟨_, _, _, _, hA⟩ := h.arc_of_end hx
    exact hA.labR_mem_ten B
  have h3 := card_le_card h1
  have h4 := card_le_card h2
  rw [card_ten] at h3 h4
  unfold numLabels
  omega

end Main

/-! ### Sanity check: the hypotheses can hold -/

section Examples

/-- Six points on a cup and a seventh far below on the right: the triple is a cup unless it ends at 6. -/
def exSigns (_ _ c : Fin 7) : Prop := c ≠ 6

instance (a b c : Fin 7) : Decidable (exSigns a b c) := by unfold exSigns; infer_instance

example : Ban exSigns univ where
  rule := by unfold FourPointRule; decide +kernel
  noCup := by unfold NoCup; decide +kernel
  noCap := by unfold NoCap IsCap; decide +kernel
  noPlus := by unfold NoCupPlusOne; decide +kernel

example : Arc exSigns univ {0, 1, 2, 3, 4, 5} 0 5 := by constructor <;> decide +kernel

end Examples

end Heptagon
