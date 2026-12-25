/-
Copyright (c) 2026 Wilhelm Klopp. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AI systems (Claude, by Anthropic), directed by Wilhelm Klopp
-/
module

public import Heptagon.ThreeViews.Views
public import Heptagon.ThreeViews.Rotation
public import Heptagon.ThreeViews.Split

/-!
# `65 + c` points from the family theorem and the two matching bounds

After "Three projections of a set without convex heptagons, and ES(7) at most 67" (hexagonmath.org/2612.07769).
-/

@[expose] public section

open Finset

namespace Heptagon.ThreeViews

/-- **The reduction by three projections.** If every family of 6-cups has a cover of `N + c` points (`Family c`), then every
`65 + c` points, no three on a line, contain 7 points in convex position, provided that the two matching bounds hold and
the 62 formulas for the kept points are unsatisfiable. `c = 2`: 67 points. `c = 1`: 66 points. -/
theorem points_of_family {c : ℕ} (hc : 1 ≤ c) (hF : Family c) (hT : TwoSided) (hO : OneSided) (hk : ∀ x ∈ kept, x.IsUnsat) :
    ∀ S : Finset (ℝ × ℝ), 65 + c ≤ #S →
      (∀ a ∈ S, ∀ b ∈ S, ∀ d ∈ S, a ≠ b → a ≠ d → b ≠ d → ¬ Collinear ℝ {a, b, d}) →
      ∃ T ⊆ S, #T = 7 ∧ ConvexIndependent ℝ ((↑) : T → ℝ × ℝ) :=
  points_of (noCorner hF hT) (prefixHit hF) (split hc hF hT hO (rotation hc hF)) hk

end Heptagon.ThreeViews
