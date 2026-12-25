/-
Copyright (c) 2026 Wilhelm Klopp. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AI systems (Claude, by Anthropic), directed by Wilhelm Klopp
-/
module

public import Heptagon.Bridge

/-!
# The formulas, as explicit lists

`kept` is the list of the 62 formulas for the kept points, each with a name: T24 (Uyar), S23_3 to S23_11 and Y12
(Lemma 4.1), and the 51 others of C. Rey González, "Sixty-Nine Points Force a Convex Heptagon"; the numbers of
lemmas are those of that preprint.
-/

@[expose] public section

namespace Heptagon

/-- The formulas for the kept points. -/
inductive Kept where
  | t24
  | s (h : ℕ)
  | y
  | s20
  | m (h : ℕ)
  | kr (h m : ℕ)
  | v (h : ℕ)
  | r (h a b e : ℕ)
  | ab
  | d (a b : ℕ) (c : Bool)
  deriving DecidableEq, Repr

/-- The formula is unsatisfiable. -/
def Kept.IsUnsat : Kept → Prop
  | t24 => Sym.Unsat GenT.blocks
  | s h => Sym.Unsat (GenM.blocks ⟨.S, 23, h⟩)
  | y => Sym.Unsat (GenA.blocks ⟨false, 12⟩)
  | s20 => Sym.Unsat (GenM.blocks ⟨.S, 20, 0⟩)
  | m h => Sym.Unsat (GenM.blocks ⟨.M, 23, h⟩)
  | kr h q => Sym.Unsat (GenR.blocks ⟨h, q, 0, 0, 0, false, false, false, 23, 4, false, 0⟩)
  | v h => Sym.Unsat (GenF.blocks ⟨h, 0, 4, 0, 0, false, false, false, 23, 4, false, 0⟩)
  | r h a b e => Sym.Unsat (GenR.blocks ⟨h, a, 0, b, 4, true, true, false, 23, 4, false, e⟩)
  | ab => Sym.Unsat (GenF.blocks ⟨0, 0, 0, 0, 0, false, false, false, 19, 10, true, 0⟩)
  | d a b c => Sym.Unsat (GenD.blocks ⟨a, b, c⟩)

/-- The 62 formulas for the kept points. -/
def kept : List Kept :=
  [.t24, .y, .s20, .ab, .v 3, .v 4, .d 11 12 true, .d 11 12 false, .d 12 11 true, .d 12 11 false,
    .s 3, .s 4, .s 5, .s 6, .s 7, .s 8, .s 9, .s 10, .s 11, .m 3, .m 4, .m 5, .m 6, .m 7, .m 8, .m 9, .m 10, .m 11,
    .kr 3 4, .kr 4 4, .kr 5 4, .kr 3 5, .kr 4 5, .kr 5 5, .kr 6 5, .kr 3 6, .kr 4 6, .kr 5 6, .kr 6 6, .kr 7 6,
    .r 3 1 1 1, .r 3 2 1 1, .r 3 3 1 1, .r 4 2 1 1, .r 4 3 1 1, .r 5 2 2 2, .r 5 3 1 1, .r 6 3 2 2, .r 6 4 1 1,
    .r 7 3 3 3, .r 7 4 2 2, .r 7 5 1 1, .r 8 4 3 3, .r 8 5 2 2, .r 8 6 1 3, .r 9 4 4 4, .r 9 5 3 3, .r 9 6 2 3,
    .r 10 5 4 4, .r 10 6 3 3, .r 11 5 5 5, .r 11 6 4 4]

variable (hk : ∀ x ∈ kept, x.IsUnsat)
include hk

theorem t24_of_kept : ES7.T24Unsat := hk .t24 (by decide)

theorem s23_of_kept : ES7.Same23Unsat where
  s h h3 h11 := hk (.s h) ((by decide : ∀ h < 12, 3 ≤ h → Kept.s h ∈ kept) h (by omega) h3)
  y := hk .y (by decide)

theorem f69_of_kept : ES7.Formulas69 where
  marks h m h4 h6 h3 hm := hk (.kr h m) (by interval_cases m <;> interval_cases h <;> decide)
  vm h h3 h4 := hk (.v h) ((by decide : ∀ h < 5, 3 ≤ h → Kept.v h ∈ kept) h (by omega) h3)
  f h a h1 h6 h3 h11 h2 ha := hk (.r h a (max (h - 1 - a) 1) (ES7.antesF h a)) (by
    rcases ha with ha | ha <;> interval_cases a <;> interval_cases h <;> decide)
  m23 h h3 h11 := hk (.m h) ((by decide : ∀ h < 12, 3 ≤ h → Kept.m h ∈ kept) h (by omega) h3)
  s20 := hk .s20 (by decide)
  ab := hk .ab (by decide)
  d11 b := hk (.d 11 12 b) (by cases b <;> decide)
  d12 b := hk (.d 12 11 b) (by cases b <;> decide)

end Heptagon
