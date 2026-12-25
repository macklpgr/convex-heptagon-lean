/-
Copyright (c) 2026 Wilhelm Klopp. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AI systems (Claude, by Anthropic), directed by Wilhelm Klopp
-/
module

public import Heptagon.ThreeViews.Interface

/-!
# The first keeper is low; low points and labels

After "Three projections of a set without convex heptagons, and ES(7) at most 67" (hexagonmath.org/2612.07769).

`Private cup M r`: some 6-cup meets `M` only in `r`. For a cover `M` of all 6-cups that is minimal under inclusion (or of the
smallest size) every point has such a cup (`private_of_minimal`, `private_of_card_le`). `firstKeeper_low`: the first point outside
such a cover is low, i.e. every triple that ends there is a cap. Low points are those whose label has second digit 0 (`low_iff_sec`), and
their heights increase strictly (`Low.hgt_lt`).
-/

@[expose] public section

open Finset

namespace Heptagon.ThreeViews

open Cover22 FourCap

section
variable {P : Type} [LinearOrder P] [Fintype P] {cup : P → P → P → Prop}

/-- `x` is low if it is not the last point of any 3-cup. -/
def Low (cup : P → P → P → Prop) (k : P) : Prop := ∀ i r, i < r → r < k → ¬ cup i r k

/-- For every point of `M` there is a 6-cup whose five other points are outside `M`. -/
def Private (cup : P → P → P → Prop) (M : Finset P) (r : P) : Prop :=
  ∃ D : Finset P, IsCup cup D ∧ #D = 6 ∧ r ∈ D ∧ ∀ d ∈ D, d ∈ M → d = r

/-- **The first keeper is low.** `K`, the complement of `M`, contains no 6-cup, every point of `M` before `k` has a private cup, and all points before
`k` are in `M`. -/
theorem firstKeeper_low (A : Ambient cup univ) {M : Finset P} (hM : ∀ D : Finset P, IsCup cup D → #D = 6 → ∃ v ∈ D, v ∈ M)
    (hpriv : ∀ r ∈ M, Private cup M r) {k : P} (hk : k ∉ M) (hfirst : ∀ i < k, i ∈ M) : Low cup k := by
  intro i r hir hrk
  have hr := A.rule
  obtain ⟨D, hD, h6, hrD, hDM⟩ := hpriv r (hfirst r hrk)
  -- all other points of the private cup are keepers, so they are not before `k`
  have hge : ∀ d ∈ D, d ≠ r → k ≤ d := fun d hd hne => not_lt.1 fun h => hne (hDM d hd (hfirst d h))
  have c1 := card_erase_of_mem hrD
  obtain ⟨t, ht, ht'⟩ := exists_first (card_pos.1 (by omega : 0 < #(D.erase r)))
  have c2 := card_erase_of_mem ht
  obtain ⟨u, hu, hu'⟩ := exists_first (card_pos.1 (by omega : 0 < #((D.erase r).erase t)))
  have htD := mem_of_mem_erase ht
  have hkt := hge t htD (ne_of_mem_erase ht)
  have huD := mem_of_mem_erase (mem_of_mem_erase hu)
  have hrt := hrk.trans_le hkt
  have htu : t < u := lt_of_le_of_ne (ht' u (mem_of_mem_erase hu)) (ne_of_mem_erase hu).symm
  have n1 : ∀ d ∈ D, d = r ∨ t ≤ d := fun d hd => or_iff_not_imp_left.2 fun h => ht' d (mem_erase.2 ⟨h, hd⟩)
  have n2 : ∀ d ∈ D.erase r, d = t ∨ u ≤ d := fun d hd => or_iff_not_imp_left.2 fun h => hu' d (mem_erase.2 ⟨h, hd⟩)
  -- nonextension
  have hirt : ¬ cup i r t := fun hc => by
    have hi : i ∉ D := fun h => (n1 i h).elim (fun e => hir.ne e) fun e => absurd (hir.trans hrt) (not_lt.2 e)
    exact A.ban.noCup (insert i D) (subset_univ _) (hD.insert_front hr hrD htD hrt hir n1 hc)
      (by rw [card_insert_of_notMem hi, h6])
  rcases hkt.eq_or_lt with rfl | hkt
  · exact hirt
  -- otherwise `k` replaces `r`
  have hktu : ¬ cup k t u := fun hc => by
    have hkD : k ∉ D.erase r := fun h => absurd hkt (not_lt.2 (ht' k h))
    obtain ⟨v, hv, hvM⟩ := hM (insert k (D.erase r))
      ((hD.mono (erase_subset _ _)).insert_front hr ht (mem_of_mem_erase hu) htu hkt n2 hc)
      (by rw [card_insert_of_notMem hkD, c1, h6])
    rcases mem_insert.1 hv with rfl | hv
    · exact hk hvM
    · exact ne_of_mem_erase hv (hDM v (mem_of_mem_erase hv) hvM)
  have hrkt := hr.first hrk hkt htu (hD r hrD t htD u huD hrt htu) hktu
  exact fun hc => (hr i r k t hir hrk hkt).2.2.1 ⟨hc, hirt, hrkt⟩

/-- A cover that is minimal under inclusion. -/
theorem private_of_minimal {M : Finset P} (hM : ∀ D : Finset P, IsCup cup D → #D = 6 → ∃ v ∈ D, v ∈ M)
    (hmin : ∀ T ⊂ M, ¬ ∀ D : Finset P, IsCup cup D → #D = 6 → ∃ v ∈ D, v ∈ T) : ∀ r ∈ M, Private cup M r := by
  intro r hr
  by_contra h
  refine hmin _ (erase_ssubset hr) fun D hD h6 => ?_
  by_contra h1
  have h2 : ∀ d ∈ D, d ∈ M → d = r := fun d hd hdM => by_contra fun hne => h1 ⟨d, hd, mem_erase.2 ⟨hne, hdM⟩⟩
  obtain ⟨v, hv, hvM⟩ := hM D hD h6
  exact h ⟨D, hD, h6, h2 v hv hvM ▸ hv, h2⟩

/-- A cover of the smallest size. -/
theorem private_of_card_le {M : Finset P} (hM : ∀ D : Finset P, IsCup cup D → #D = 6 → ∃ v ∈ D, v ∈ M)
    (hmin : ∀ T : Finset P, (∀ D : Finset P, IsCup cup D → #D = 6 → ∃ v ∈ D, v ∈ T) → #M ≤ #T) :
    ∀ r ∈ M, Private cup M r :=
  private_of_minimal hM fun T hT h => absurd (hmin T h) (not_le.2 (card_lt_card hT))

/-! ### Low points and labels -/

variable [∀ a b c, Decidable (cup a b c)]

theorem mem_six {D : Finset P} : D ∈ six cup ↔ IsCup cup D ∧ #D = 6 := by
  rw [six, mem_allSix]
  exact and_iff_right (subset_univ _)

/-- For starts: the labels whose second digit is 0. -/
theorem low_iff_sec (hr : FourPointRule cup) {k : P} : Low cup k ↔ sec cup univ k = 0 := by
  constructor
  · intro h
    by_contra h0
    obtain ⟨z, _, h2, _⟩ := sec_spec (c := cup) (Q := univ) (x := k) (by omega)
    obtain ⟨u, _, huz, hc, _⟩ := rk_pred h2
    exact h u z huz (rk_mem (c := cup) (Q := univ) (x := z) (y := k) (by omega)).2.2 hc
  · intro h i r hir hrk hc
    have h1 := rk_step hr (mem_univ i) (mem_univ r) (mem_univ k) hir hrk hc
    have h2 := one_le_rk (c := cup) (mem_univ i) (mem_univ r) hir
    have h3 := le_sec (c := cup) (mem_univ r) (show 2 ≤ rk cup univ r k by omega)
    have h4 := one_le_rk (c := neg cup) (mem_univ r) (mem_univ k) hrk
    omega

/-- A longest cap that ends at an earlier point goes on to `x`, so the heights of low points increase. -/
theorem Low.hgt_lt (hr : FourPointRule cup) {x k : P} (hk : Low cup k) (hxk : x < k) : hgt cup univ x < hgt cup univ k := by
  have h1 := one_le_rk (c := neg cup) (mem_univ x) (mem_univ k) hxk
  have h2 := le_hgt (c := cup) (Q := univ) (x := k) (mem_univ x)
  rcases Nat.eq_zero_or_pos (hgt cup univ x) with h0 | h0
  · omega
  obtain ⟨u, _, hu⟩ := hgt_spec (c := cup) (Q := univ) (x := x) h0
  obtain ⟨_, _, hux⟩ := rk_mem (c := neg cup) (Q := univ) (x := u) (y := x) (by omega)
  have h3 := rk_step (neg_rule hr) (mem_univ u) (mem_univ x) (mem_univ k) hux hxk (hk u x hux hxk)
  omega

/-- Low points of the same height are equal. -/
theorem Low.eq_of_hgt (hr : FourPointRule cup) {x y : P} (hx : Low cup x) (hy : Low cup y)
    (h : hgt cup univ x = hgt cup univ y) : x = y := by
  rcases lt_trichotomy x y with h1 | h1 | h1
  · exact absurd h (hy.hgt_lt hr h1).ne
  · exact h1
  · exact absurd h (hx.hgt_lt hr h1).ne'

end

end Heptagon.ThreeViews
