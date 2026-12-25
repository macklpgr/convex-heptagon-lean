/-
Copyright (c) 2026 Wilhelm Klopp. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AI systems (Claude, by Anthropic), directed by Wilhelm Klopp
-/
module

public import Mathlib

/-!
# Propositional formulas with named variables

`V` is a type of variable names. A formula is a list of clauses, a clause a list of literals; the constants
`tt` and `ff` are literals too, as in the generators.
-/

@[expose] public section

namespace Heptagon.Cnf

/-- Literals, with constants. -/
inductive Lit (V : Type) where
  | tt : Lit V
  | ff : Lit V
  | pos : V → Lit V
  | neg : V → Lit V
  deriving DecidableEq, Repr

variable {V : Type}

namespace Lit

/-- The opposite literal. -/
def not : Lit V → Lit V
  | tt => ff
  | ff => tt
  | pos v => neg v
  | neg v => pos v

/-- The truth value under an assignment. -/
def eval (v : V → Bool) : Lit V → Bool
  | tt => true
  | ff => false
  | pos x => v x
  | neg x => !v x

@[simp] theorem eval_not (v : V → Bool) (l : Lit V) : l.not.eval v = !l.eval v := by
  cases l <;> simp [not, eval]

end Lit

/-- The clause `c` holds under `v`. -/
def Holds (v : V → Bool) (c : List (Lit V)) : Prop := ∃ l ∈ c, l.eval v = true

/-- No assignment satisfies all clauses. -/
def Unsat (F : List (List (Lit V))) : Prop := ¬ ∃ v : V → Bool, ∀ c ∈ F, Holds v c

/-- The clause without constants, or `none` if it is true. -/
def norm (c : List (Lit V)) : Option (List (V × Bool)) :=
  c.foldr (fun l r => match l, r with
    | _, none => none
    | .tt, _ => none
    | .ff, some r => some r
    | .pos x, some r => some ((x, true) :: r)
    | .neg x, some r => some ((x, false) :: r)) (some [])

end Heptagon.Cnf
