/-
Copyright (c) 2026 Wilhelm Klopp. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AI systems (Claude, by Anthropic), directed by Wilhelm Klopp
-/
module

public import Heptagon.Signs

/-!
# Caps
-/

@[expose] public section

open Finset

namespace Heptagon

variable {P : Type*} [LinearOrder P] {cup : P → P → P → Prop}

/-- `A` is a cap: no triple of it is a cup. -/
def IsCap (cup : P → P → P → Prop) (A : Finset P) : Prop :=
  ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, a < b → b < c → ¬ cup a b c

end Heptagon
