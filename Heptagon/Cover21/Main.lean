/-
Copyright (c) 2026 Wilhelm Klopp. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AI systems (Claude, by Anthropic), directed by Wilhelm Klopp
-/
module

public import Heptagon.Cover21.Corners
public import Heptagon.Cover21.Flows
public import Heptagon.ThreeViews.Interface

/-!
# The label-sensitive transversal with N + 1 points

After "Twenty-one points meet every six-cup, and ES(7) at most 66" (hexagonmath.org/2612.07818).

`family_one_of_rows`: if no configuration of any of the 168 rows exists (`Rows`, Interface.lean), then in every finite linear order with
the four-point rule, without a 6-cap and without a convex 7-gon (`Ambient`), every family of 6-cups with `N` labels is met by `N + 1` points. `N` is the
number of labels of starts plus the number of labels of ends, both with ranks in the whole of `Q`. `Rows` is a hypothesis here; the files of the
single groups derive it from the unsatisfiability of the 168 formulas.
-/

@[expose] public section

open Finset

namespace Heptagon.Cover21

open FourCap Cover22

/-- **The theorem from the rows.** -/
theorem family_one_of_rows (rows : Rows) : ThreeViews.Family 1 := by
  intro P _ _ cup _ Q Am F hF
  by_contra hc
  obtain ⟨G, hG⟩ := exists_min F hF hc
  exact no_min rows flows Am hG

end Heptagon.Cover21
