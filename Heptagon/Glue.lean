/-
Copyright (c) 2026 Wilhelm Klopp. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AI systems (Claude, by Anthropic), directed by Wilhelm Klopp
-/
module

public import Heptagon.Covers

/-!
# The signs of a colour

`col cup true` are the signs, `col cup false` the reversed signs, for which the caps are the cups. The four-point rule holds for both.
-/

@[expose] public section

open Finset

namespace Heptagon

variable {P : Type*} [LinearOrder P]

/-- The signs of colour `c`: cups for `true`, caps for `false`. -/
def col (cup : P → P → P → Prop) (c : Bool) : P → P → P → Prop := fun x y z => (cup x y z ↔ c = true)

variable {cup : P → P → P → Prop}

theorem FourPointRule.col (hr : FourPointRule cup) (c : Bool) : FourPointRule (Heptagon.col cup c) := by
  cases c with
  | true => simpa [Heptagon.col, FourPointRule] using hr
  | false =>
    intro x y z w hxy hyz hzw
    obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8⟩ := hr x y z w hxy hyz hzw
    simp only [Heptagon.col, Bool.false_eq_true, iff_false, not_not]
    exact ⟨g2, g1, g4, g3, g6, g5, g8, g7⟩

end Heptagon
