/-
Copyright (c) 2026 Wilhelm Klopp. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AI systems (Claude, by Anthropic), directed by Wilhelm Klopp
-/
module

public import Heptagon.ThreeViews.Count
public import Heptagon.ThreeViews.MatchMain

/-!
# 67 points

After "Three projections of a set without convex heptagons, and ES(7) at most 67" (hexagonmath.org/2612.07769). The only hypotheses are that propositional formulas are unsatisfiable: the
153 formulas for the 22-point theorem (`Cover22.rows`), the three formulas for the matching bounds (`two 9 1`, `two 7 3`, `weak 14`) and the
62 formulas for the kept points (`kept`, after Uyar and Rey González).
-/

@[expose] public section

open Finset

namespace Heptagon

/-- **67 points, from unsatisfiable formulas only.** Every set of at least 67 points of the plane, no three on a line, contains seven
points in convex position, provided that 153 + 3 + 62 propositional formulas are unsatisfiable. -/
theorem sixtySeven (h153 : ∀ R ∈ Cover22.rows, Cnf.Unsat (Cover22.formula R))
    (h91 : Cnf.Unsat (ThreeViews.two 9 1)) (h73 : Cnf.Unsat (ThreeViews.two 7 3)) (h14 : Cnf.Unsat (ThreeViews.weak 14))
    (h62 : ∀ x ∈ kept, x.IsUnsat) :
    ∀ S : Finset (ℝ × ℝ), 67 ≤ #S →
      (∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a ≠ b → a ≠ c → b ≠ c → ¬ Collinear ℝ {a, b, c}) →
      ∃ T ⊆ S, #T = 7 ∧ ConvexIndependent ℝ ((↑) : T → ℝ × ℝ) :=
  ThreeViews.points_of_family (c := 2) (by norm_num) (ThreeViews.family_two h153) (ThreeViews.twoSided_of_unsat h91 h73)
    (ThreeViews.oneSided_of_unsat h14) h62

/-- **66 points**, if every family of 6-cups has a cover of `N + 1` points (a hypothesis here: the
21-point theorem in its form with labels, N + 1, for every finite order with the four-point rule, not only for points of the plane). -/
theorem sixtySix_of_family (h21 : ThreeViews.Family 1)
    (h91 : Cnf.Unsat (ThreeViews.two 9 1)) (h73 : Cnf.Unsat (ThreeViews.two 7 3)) (h14 : Cnf.Unsat (ThreeViews.weak 14))
    (h62 : ∀ x ∈ kept, x.IsUnsat) :
    ∀ S : Finset (ℝ × ℝ), 66 ≤ #S →
      (∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a ≠ b → a ≠ c → b ≠ c → ¬ Collinear ℝ {a, b, c}) →
      ∃ T ⊆ S, #T = 7 ∧ ConvexIndependent ℝ ((↑) : T → ℝ × ℝ) :=
  ThreeViews.points_of_family (c := 1) le_rfl h21 (ThreeViews.twoSided_of_unsat h91 h73) (ThreeViews.oneSided_of_unsat h14) h62

end Heptagon
