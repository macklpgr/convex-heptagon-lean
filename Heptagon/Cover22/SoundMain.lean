/-
Copyright (c) 2026 Wilhelm Klopp. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AI systems (Claude, by Anthropic), directed by Wilhelm Klopp
-/
module

public import Heptagon.Cover22.Sound
public import Heptagon.Cover22.Keys

/-!
# 22 points meet all 6-cups if the 153 formulas are unsatisfiable

After "Twenty-two points meet every six-cup, and an upper bound for the convex heptagon problem" (hexagonmath.org/2612.07752).
-/

@[expose] public section

open Finset

namespace Heptagon.Cover22

/-- A row whose formula is unsatisfiable has no configuration. -/
theorem excluded_of_unsat {R : Row} (hR : R ∈ rows) (h : Cnf.Unsat (formula R)) : Excluded R.shape :=
  fun _ _ _ _ _ A c => sound A hR c h

/-- **The transversal from the 153 formulas.** -/
theorem transversal_22_of_unsat (h : ∀ R ∈ rows, Cnf.Unsat (formula R)) {n : ℕ} (cup : Fin n → Fin n → Fin n → Prop)
    (hp : Planar cup) (h6 : NoCup (Heptagon.col cup false) 6 univ) (h7 : NoSeven cup univ) :
    ∃ T : Finset (Fin n), #T ≤ 22 ∧ ∀ A : Finset (Fin n), IsCup cup A → #A = 6 → ∃ t ∈ A, t ∈ T :=
  transversal_22_of_rows (fun R hR => excluded_of_unsat hR (h R hR)) cup hp h6 h7

end Heptagon.Cover22
