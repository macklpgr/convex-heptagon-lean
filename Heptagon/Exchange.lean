/-
Copyright (c) 2026 Wilhelm Klopp. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AI systems (Claude, by Anthropic), directed by Wilhelm Klopp
-/
module

public import Heptagon.Signs

/-!
# The four-point rule read from right to left
-/

@[expose] public section

open Finset

namespace Heptagon

variable {P : Type*} [LinearOrder P] {cup : P → P → P → Prop}

/-- The four-point rule read from right to left. -/
theorem FourPointRule.dual (hr : FourPointRule cup) :
    FourPointRule (P := Pᵒᵈ) fun a b c => cup c.ofDual b.ofDual a.ofDual := by
  intro a b c d hab hbc hcd
  obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8⟩ :=
    hr d.ofDual c.ofDual b.ofDual a.ofDual hcd hbc hab
  exact ⟨fun h => g7 ⟨h.2.2, h.2.1, h.1⟩, fun h => g8 ⟨h.2.2, h.2.1, h.1⟩,
    fun h => g5 ⟨h.2.2, h.2.1, h.1⟩, fun h => g6 ⟨h.2.2, h.2.1, h.1⟩,
    fun h => g3 ⟨h.2.2, h.2.1, h.1⟩, fun h => g4 ⟨h.2.2, h.2.1, h.1⟩,
    fun h => g1 ⟨h.2.2, h.2.1, h.1⟩, fun h => g2 ⟨h.2.2, h.2.1, h.1⟩⟩

end Heptagon
