/-
Copyright (c) 2026 Wilhelm Klopp. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AI systems (Claude, by Anthropic), directed by Wilhelm Klopp
-/
module

public import Heptagon.Cover21.Main
public import Heptagon.Cover21.SplitFSound
public import Heptagon.Cover21.Chord
public import Heptagon.Cover21.Pair
public import Heptagon.Cover21.Three
public import Heptagon.Cover21.Isolated
public import Heptagon.Cover21.Ends
public import Heptagon.Cover21.Sand
public import Heptagon.Cover21.Lower
public import Heptagon.ThreeViews.Main

/-!
# 66 points from unsatisfiable formulas

After "Twenty-one points meet every six-cup, and ES(7) at most 66" (hexagonmath.org/2612.07818), with the two papers before it.

`Formulas21`: the 168 formulas of the ledger of the 21-point theorem are unsatisfiable. `family_21`: then every family of 6-cups with `N` labels is met by `N + 1`
points, in every finite linear order with the four-point rule, without a 6-cap and without a convex 7-gon. `Heptagon.sixtySix`: 66 points contain a convex 7-gon,
provided that 168 + 3 + 62 formulas are unsatisfiable.
-/

@[expose] public section

open Finset

namespace Heptagon.Cover21

/-- **The 168 formulas are unsatisfiable**, group by group as in the ledger. -/
structure Formulas21 : Prop where
  /-- 26 + 47 formulas of the splits (cover22, split21) -/
  split : ∀ S ∈ SplitF.rowsF, Cnf.Unsat (SplitF.formulaS S)
  /-- 10 formulas (chord.cpp) -/
  chord : ∀ K ∈ Base.chordKeys, Cnf.Unsat (Base.chordFormula K.2)
  /-- 13 formulas (stage.cpp) -/
  stage : ∀ K ∈ Base.stageKeys, Cnf.Unsat (Base.stageFormula K.2.1 K.2.2.1 K.2.2.2)
  /-- 1 formula (ordered.py) -/
  pair : Cnf.Unsat Py.pairFormula
  /-- 4 formulas (special3.py) -/
  three : ∀ k : Fin 4, Cnf.Unsat (Py.threeFormula k)
  /-- 7 formulas (isolated.py, one isolated cup, four or five labels) -/
  one : ∀ K ∈ Isolated.oneKeys, Cnf.Unsat (Isolated.formula K.2)
  /-- 4 formulas (isolated.py, two isolated cups) -/
  two : ∀ K ∈ Isolated.twoKeys, Cnf.Unsat (Isolated.formula K.2)
  /-- 24 formulas (isolated.py, one isolated cup, six labels and more) -/
  upper : ∀ K ∈ Isolated.upperKeys, Cnf.Unsat (Isolated.formula K.2)
  /-- 12 formulas (sand.cpp) -/
  sand : ∀ K ∈ Base.sandKeys, Cnf.Unsat (Base.sandFormula K.2)
  /-- 9 formulas (ends21.cpp) -/
  ends : ∀ K ∈ Base.endsKeys, Cnf.Unsat (Base.endsFormula K.2)
  /-- 11 formulas (lower.cpp) -/
  lower : ∀ K ∈ Base.lowerKeys, Cnf.Unsat (Base.lowerFormula K.2)

/-- They are 168. -/
theorem formulas21_count : SplitF.rowsF.length + Base.chordKeys.length + Base.stageKeys.length + 1 + 4 + Isolated.oneKeys.length + Isolated.twoKeys.length +
    Isolated.upperKeys.length + Base.sandKeys.length + Base.endsKeys.length + Base.lowerKeys.length = 168 := by decide +kernel

/-- No configuration of any row exists. -/
theorem rows_of_formulas (h : Formulas21) : Rows where
  split := SplitF.splitRows_of_unsat h.split
  chord := chordRows_of_unsat h.chord
  stage := stageRows_of_unsat h.stage
  pair := noPair_of_unsat h.pair
  three := threeRows_of_unsat h.three
  one := Isolated.oneRows_of_unsat h.one
  two := Isolated.twoRows_of_unsat h.two
  ends := endsRows_of_unsat h.ends
  lower := lowerRows_of_unsat h.lower
  upper := Isolated.upperRows_of_unsat h.upper fun R hR =>
    sandRows_of_unsat h.sand R ((by decide +kernel : ∀ R ∈ Isolated.sandPart, R ∈ sandRows) R hR)

/-- **The 21-point theorem with labels**, provided that the 168 formulas are unsatisfiable. -/
theorem family_21 (h : Formulas21) : ThreeViews.Family 1 := family_one_of_rows (rows_of_formulas h)

end Heptagon.Cover21

namespace Heptagon

/-- **66 points, from unsatisfiable formulas only.** Every set of at least 66 points of the plane, no three on a line, contains seven points in convex position,
provided that 168 + 3 + 62 propositional formulas are unsatisfiable. -/
theorem sixtySix (h168 : Cover21.Formulas21)
    (h91 : Cnf.Unsat (ThreeViews.two 9 1)) (h73 : Cnf.Unsat (ThreeViews.two 7 3)) (h14 : Cnf.Unsat (ThreeViews.weak 14))
    (h62 : ∀ x ∈ kept, x.IsUnsat) :
    ∀ S : Finset (ℝ × ℝ), 66 ≤ #S →
      (∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a ≠ b → a ≠ c → b ≠ c → ¬ Collinear ℝ {a, b, c}) →
      ∃ T ⊆ S, #T = 7 ∧ ConvexIndependent ℝ ((↑) : T → ℝ × ℝ) :=
  sixtySix_of_family (Cover21.family_21 h168) h91 h73 h14 h62

end Heptagon
