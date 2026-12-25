/-
Copyright (c) 2026 Wilhelm Klopp. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AI systems (Claude, by Anthropic), directed by Wilhelm Klopp
-/
module

public import Heptagon.KeptFacts

/-!
# No convex 7-gon

`NoSeven cup Q`: a cup and a cap of `Q` with the same first and last point have at most 8 points together. For points of the plane that says
that there is no convex 7-gon. The signs of the caps are those of the cups reversed (`col cup false`).
-/

@[expose] public section

open Finset

namespace Heptagon

variable {P : Type*} [LinearOrder P] {cup : P → P → P → Prop}

open FourCap (Tail exists_tail)

/-- No convex 7-gon: a cup and a cap with the same first and last point have at most 8 points together
(the two common points counted twice). -/
def NoSeven (cup : P → P → P → Prop) (Q : Finset P) : Prop :=
  ∀ A ⊆ Q, ∀ B ⊆ Q, IsCup cup A → IsCap cup B → ∀ a z, a < z → a ∈ A → z ∈ A → a ∈ B → z ∈ B →
    (∀ v ∈ A, a ≤ v ∧ v ≤ z) → (∀ v ∈ B, a ≤ v ∧ v ≤ z) → #A + #B ≤ 8

/-! ### Colours -/

theorem isCup_true {A : Finset P} : IsCup (col cup true) A ↔ IsCup cup A := by
  simp [IsCup, col]

theorem isCap_col {A : Finset P} : IsCup (col cup false) A ↔ IsCap cup A := by
  simp [IsCup, IsCap, col]

theorem noCup_true {s : ℕ} {S : Finset P} : NoCup (col cup true) s S ↔ NoCup cup s S := by
  simp [NoCup, isCup_true]

end Heptagon
