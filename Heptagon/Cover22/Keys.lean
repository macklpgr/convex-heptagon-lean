/-
Copyright (c) 2026 Wilhelm Klopp. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AI systems (Claude, by Anthropic), directed by Wilhelm Klopp
-/
module

public import Heptagon.Cover22.Account
public import Heptagon.Cover22.Row

/-!
# The shapes used in the count are the shapes of the 153 rows

After "Twenty-two points meet every six-cup, and an upper bound for the convex heptagon problem" (hexagonmath.org/2612.07752).

`Shapes.lean` (used by `Account.lean`) and `Row.lean` (compared with the generator) were written from the ledger by two different programs.
-/

@[expose] public section

namespace Heptagon.Cover22

/-- The same 153 shapes. -/
theorem shapes_perm : (rows.map Row.shape).Perm shapes := by decide +kernel

theorem excluded_of_rows (h : ∀ R ∈ rows, Excluded R.shape) : ∀ S ∈ shapes, Excluded S := by
  intro S hS
  obtain ⟨R, hR, rfl⟩ := List.mem_map.1 (shapes_perm.mem_iff.2 hS)
  exact h R hR

/-- `transversal_22` for the list `rows` of `Row.lean`. -/
theorem transversal_22_of_rows (h : ∀ R ∈ rows, Excluded R.shape) {n : ℕ} (cup : Fin n → Fin n → Fin n → Prop)
    (hp : Planar cup) (h6 : NoCup (Heptagon.col cup false) 6 Finset.univ) (h7 : NoSeven cup Finset.univ) :
    ∃ T : Finset (Fin n), T.card ≤ 22 ∧ ∀ A : Finset (Fin n), IsCup cup A → A.card = 6 → ∃ t ∈ A, t ∈ T :=
  transversal_22 (excluded_of_rows h) cup hp h6 h7

end Heptagon.Cover22

