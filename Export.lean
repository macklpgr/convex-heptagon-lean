/-
Copyright (c) 2026 Wilhelm Klopp. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AI systems (Claude, by Anthropic), directed by Wilhelm Klopp
-/
import Heptagon

/-!
# The formulas as DIMACS files

    lake env lean --run Export.lean                    prints the names of all 386 formulas
    lake env lean --run Export.lean DIR NAME...        writes DIR/NAME.cnf and prints NAME, the number of variables, the number of clauses

The theorems `Heptagon.sixtyEight`, `sixtySeven`, `sixtySix` and `kept44_abstract` assume that certain propositional formulas are unsatisfiable:
153 (`Cover22.rows`), 3 (`ThreeViews.two 9 1`, `two 7 3`, `weak 14`), 168 (`Cover21.Formulas21`) and 62 (`kept`), together 386.
This program writes them for a SAT solver. It runs the definitions that stand in the theorems, there is no second version of them.

`items` is the list of all 386. An item gives its formula in pieces, because the whole list of clauses would need too much memory; the
theorems `*_eq` say that the pieces together are the formula, and `rows_of_items`, `threeViews_of_items`, `formulas21_of_items`,
`kept_of_items` say that the hypotheses of these theorems hold if every item of the list is unsatisfiable. `norm_iff` is the
reason why the constants can be left out of the file. Lean checks these theorems whenever the program is started.

Not proved, only programmed: `writeClauses` (the variables get the numbers 1, 2, … in the order in which they occur first, by a hash table
whose keys are the names of the variables themselves) and `Sym.exportCNF`, which does the same for the last 62.
-/

namespace Heptagon.Export

open Heptagon.Cnf

/-! ### The formulas in pieces -/

/-- A formula in pieces. -/
abbrev Pieces (V : Type) := List (Unit → List (List (Lit V)))

/-- The formula that the pieces make up. -/
abbrev join {V : Type} (p : Pieces V) : List (List (Lit V)) := p.flatMap (· ())

section Cover22
open Heptagon.Cover22

def rowPieces (R : Row) : Pieces Var :=
  let T := R.tab
  [fun _ => T.movesC, fun _ => T.splitC] ++ T.N.map (fun i _ => T.oneF i) ++ T.N.flatMap fun i => T.N.map fun j _ => T.twoF i j

theorem row_eq (R : Row) : join (rowPieces R) = formula R := by
  simp [join, rowPieces, formula, Tab.clauses, List.flatMap_map, List.flatMap_assoc]

end Cover22

section ThreeViews
open Heptagon.ThreeViews

def cfgPieces (C : Cfg) : Pieces Va := C.names.flatMap fun i => C.names.map fun j _ => C.pairC i j

theorem cfg_eq (C : Cfg) : join (cfgPieces C) = C.clauses := by
  simp [join, cfgPieces, Cfg.clauses, List.flatMap_map, List.flatMap_assoc]

end ThreeViews

section Split
open Heptagon.Cover22 Heptagon.Cover21.SplitF

def splitPieces (S : SRow) : Pieces Var :=
  let T := S.row.tab
  let U := S.xtab
  [fun _ => U.movesC, fun _ => T.splitC, fun _ => if S.inc then incC T else [],
    fun _ => S.extras.zipIdx.flatMap (fun e => actC1 U e.1.1 e.1.2 (SRow.wit e.2))] ++
  U.N.map (fun i _ => U.oneF i) ++ U.N.flatMap fun i => U.N.map fun j _ => U.twoF i j

theorem split_eq (S : SRow) : join (splitPieces S) = formulaS S := by
  simp [join, splitPieces, formulaS, clausesS, List.flatMap_map, List.flatMap_assoc]

end Split

section Base
open Heptagon.Cover21.Base

/-- The clauses of one row, then the general ones. -/
def basePieces (T : Tab) (own : Unit → List Clause) : Pieces Var :=
  own :: (T.F.names.map (fun i _ => T.oneF i) ++ T.F.names.flatMap fun i => T.F.names.map fun j _ => T.twoF i j)

theorem base_eq (T : Tab) (own : Unit → List Clause) : join (basePieces T own) = own () ++ T.general := by
  simp [join, basePieces, Tab.general, List.flatMap_map, List.flatMap_assoc]

def chordPieces (k : ChordKey) : Pieces Var := let T := (chordFrame k).tab; basePieces T fun _ => chordOwn T k
def stagePieces (a b : ℕ) (big : Bool) : Pieces Var := let T := (stageFrame a b).tab; basePieces T fun _ => stageOwn T a b big
def sandPieces (k : SandKey) : Pieces Var := let T := (sandFrame k).tab; basePieces T fun _ => sandOwn T k
def endsPieces (k : EndsKey) : Pieces Var := let T := (endsFrame k).tab; basePieces T fun _ => endsOwn T k
def lowerPieces (k : LowerKey) : Pieces Var := let T := (lowerFrame k).tab; basePieces T fun _ => lowerOwn T k

theorem chord_eq (k : ChordKey) : join (chordPieces k) = chordFormula k := base_eq ..
theorem stage_eq (a b : ℕ) (big : Bool) : join (stagePieces a b big) = stageFormula a b big := base_eq ..
theorem sand_eq (k : SandKey) : join (sandPieces k) = sandFormula k := base_eq ..
theorem ends_eq (k : EndsKey) : join (endsPieces k) = endsFormula k := base_eq ..
theorem lower_eq (k : LowerKey) : join (lowerPieces k) = lowerFormula k := base_eq ..

end Base

section Py
open Heptagon.Cover21.Py
open Heptagon.Cover21.Base (Tab)
open Heptagon.Cover21.Isolated (V Clause)

def pyPieces (c : Tab) (own : Unit → List Clause) : Pieces V :=
  own :: c.F.names.flatMap fun i => (fun _ => pinC i) :: c.F.names.map fun j _ => if i = j then [] else
    orderC c i j ++ rankC c i j ++ chainC c i j ++ tieC c i j ++ youngC c false i j ++ youngC c true i j

theorem py_eq (c : Tab) (own : Unit → List Clause) : join (pyPieces c own) = own () ++ gen c := by
  simp only [join, pyPieces, gen, List.flatMap_cons, List.flatMap_assoc, List.flatMap_map]

def pairPieces : Pieces V := let T := pairFrame.tab; pyPieces T fun _ => pairOwn T
def threePieces (k : Fin 4) : Pieces V := let T := (threeFrame k).tab; pyPieces T fun _ => threeOwn T k

theorem pair_eq : join pairPieces = pairFormula := py_eq ..
theorem three_eq (k : Fin 4) : join (threePieces k) = threeFormula k := py_eq ..

end Py

section Isolated
open Heptagon.Cover21.Isolated

def isoPieces (k : Key) : Pieces V :=
  let c := k.ctx
  (c.N.flatMap fun i => (fun _ => Ctx.pinC i) :: c.N.map fun j _ => if i = j then [] else
    c.orderC i j ++ c.rankC i j ++ c.chainC i j ++ c.tieC i j ++ c.youngC false i j ++ c.youngC true i j) ++
  [fun _ => (List.range c.K).flatMap c.arcC, fun _ => c.cornerC, fun _ => c.lastC,
    fun _ => (List.range c.K).flatMap fun i => (List.range c.K).flatMap fun j => if i < j then c.pairC i j else [],
    fun _ => c.countC false c.k.a, fun _ => c.countC true c.k.b, fun _ => c.repC,
    fun _ => if c.k.on 12 then c.b12 else [], fun _ => if c.k.on 13 then c.b13 else [], fun _ => if c.k.on 15 then c.b15 else [],
    fun _ => if c.k.on 17 then c.b17 else [], fun _ => if c.k.on 18 then c.b18 else [], fun _ => c.altC, fun _ => if c.k.on 26 then c.b26 else [],
    fun _ => if c.k.on 27 then c.b27 else [], fun _ => if c.k.on 28 then c.b28 else [], fun _ => if c.k.on 29 then c.b29 else [],
    fun _ => if c.k.on 30 then c.b30 else [], fun _ => if c.k.on 31 then c.b31 else [], fun _ => if c.k.on 34 then c.b34 else [],
    fun _ => if c.k.on 35 then c.b35 else []]

theorem iso_eq (k : Key) : join (isoPieces k) = formula k := by
  simp only [join, isoPieces, formula, Ctx.all, Ctx.base, List.flatMap_append, List.flatMap_assoc, List.flatMap_cons, List.flatMap_map,
    List.flatMap_nil, List.append_assoc, List.append_nil]

end Isolated

/-! ### The list of all formulas -/

deriving instance Hashable for Cover22.Var
deriving instance Hashable for ThreeViews.Pt
deriving instance Hashable for ThreeViews.Va
deriving instance Hashable for Cover21.Base.Ax
deriving instance Hashable for Cover21.Base.Var
deriving instance Hashable for Cover21.Isolated.V

/-- `f` for the blocks of the formula `x`. -/
def keptWith {β : Type} (x : Kept) (f : ∀ {α : Type} [DecidableEq α] [Hashable α] [Repr α], List (Sym.Block α) → β) : β :=
  match x with
  | .t24 => f GenT.blocks
  | .s h => f (GenM.blocks ⟨.S, 23, h⟩)
  | .y => f (GenA.blocks ⟨false, 12⟩)
  | .s20 => f (GenM.blocks ⟨.S, 20, 0⟩)
  | .m h => f (GenM.blocks ⟨.M, 23, h⟩)
  | .kr h q => f (GenR.blocks ⟨h, q, 0, 0, 0, false, false, false, 23, 4, false, 0⟩)
  | .v h => f (GenF.blocks ⟨h, 0, 4, 0, 0, false, false, false, 23, 4, false, 0⟩)
  | .r h a b e => f (GenR.blocks ⟨h, a, 0, b, 4, true, true, false, 23, 4, false, e⟩)
  | .ab => f (GenF.blocks ⟨0, 0, 0, 0, 0, false, false, false, 19, 10, true, 0⟩)
  | .d a b c => f (GenD.blocks ⟨a, b, c⟩)

/-- These are the blocks in `Kept.IsUnsat`. -/
theorem kept_eq (x : Kept) : keptWith x (fun b => Sym.Unsat b) = x.IsUnsat := by cases x <;> rfl

/-- A formula with the name of its file: in pieces, or one of the 62 of the list `kept`, which have generators of their own. -/
inductive Item : Type 1 where
  | cnf (name : String) (V : Type) (eq : DecidableEq V) (hash : Hashable V) (pieces : Unit → Pieces V)
  | kept (x : Kept)

/-- The formula of the item is unsatisfiable. -/
def Item.IsUnsat : Item → Prop
  | .cnf _ _ _ _ p => Cnf.Unsat (join (p ()))
  | .kept x => keptWith x fun b => Sym.Unsat b

def item {V : Type} [e : DecidableEq V] [h : Hashable V] (name : String) (p : Unit → Pieces V) : Item := .cnf name V e h p

def items22 : List Item := Cover22.named.map fun x => item s!"cover22 {x.1} {x.2.1}" fun _ => rowPieces x.2.2

def items3 : List Item :=
  [item "threeviews two 9 1" fun _ => cfgPieces ⟨9, 1, false⟩, item "threeviews two 7 3" fun _ => cfgPieces ⟨7, 3, false⟩,
    item "threeviews weak 14" fun _ => cfgPieces ⟨14, 0, true⟩]

open Cover21 in
/-- In the order of the fields of `Cover21.Formulas21`. -/
def items21 : List Item :=
  (SplitF.rowsF.map fun S => item s!"split {S.key}" fun _ => splitPieces S) ++
  (Base.chordKeys.map fun K => item s!"chord {K.1}" fun _ => chordPieces K.2) ++
  (Base.stageKeys.map fun K => item s!"stage {K.1}" fun _ => stagePieces K.2.1 K.2.2.1 K.2.2.2) ++
  [item "pair" fun _ => pairPieces] ++
  ((List.finRange 4).map fun k => item s!"three {k.1 + 1}" fun _ => threePieces k) ++
  (Isolated.oneKeys.map fun K => item K.1 fun _ => isoPieces K.2) ++
  (Isolated.twoKeys.map fun K => item K.1 fun _ => isoPieces K.2) ++
  (Isolated.upperKeys.map fun K => item K.1 fun _ => isoPieces K.2) ++
  (Base.sandKeys.map fun K => item K.1 fun _ => sandPieces K.2) ++
  (Base.endsKeys.map fun K => item s!"ends {K.1}" fun _ => endsPieces K.2) ++
  (Base.lowerKeys.map fun K => item s!"lower {K.1}" fun _ => lowerPieces K.2)

def itemsKept : List Item := Heptagon.kept.map .kept

/-- **All formulas.** -/
def items : List Item := items22 ++ items3 ++ items21 ++ itemsKept

theorem length_items : items22.length = 153 ∧ items3.length = 3 ∧ items21.length = 168 ∧ itemsKept.length = 62 ∧ items.length = 386 := by
  decide +kernel

/-! ### Nothing is missing: the hypotheses of the theorems, from the list -/

section Complete
variable (h : ∀ x ∈ items, x.IsUnsat)
include h

theorem rows_of_items : ∀ R ∈ Cover22.rows, Cnf.Unsat (Cover22.formula R) := by
  intro R hR
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hR
  rw [← row_eq]
  exact h (item _ fun _ => rowPieces x.2.2) (by simp only [items, items22, List.mem_append, List.mem_map]; exact .inl (.inl (.inl ⟨x, hx, rfl⟩)))

theorem threeViews_of_items :
    Cnf.Unsat (ThreeViews.two 9 1) ∧ Cnf.Unsat (ThreeViews.two 7 3) ∧ Cnf.Unsat (ThreeViews.weak 14) := by
  have h3 : ∀ x ∈ items3, x.IsUnsat := fun x hx => h x (by simp only [items, List.mem_append]; exact .inl (.inl (.inr hx)))
  simp only [items3, List.forall_mem_cons] at h3
  obtain ⟨h1, h2, h3, -⟩ := h3
  exact ⟨by rw [ThreeViews.two, ← cfg_eq]; exact h1, by rw [ThreeViews.two, ← cfg_eq]; exact h2, by rw [ThreeViews.weak, ← cfg_eq]; exact h3⟩

theorem formulas21_of_items : Cover21.Formulas21 := by
  have h21 : ∀ x ∈ items21, x.IsUnsat := fun x hx => h x (by simp only [items, List.mem_append]; exact .inl (.inr hx))
  simp only [items21, List.forall_mem_append, List.forall_mem_map, List.forall_mem_singleton] at h21
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨split, chord⟩, stage⟩, pair⟩, three⟩, one⟩, two⟩, upper⟩, sand⟩, ends⟩, lower⟩ := h21
  exact {
    split := fun S hS => split_eq S ▸ split S hS
    chord := fun K hK => chord_eq K.2 ▸ chord K hK
    stage := fun K hK => stage_eq K.2.1 K.2.2.1 K.2.2.2 ▸ stage K hK
    pair := pair_eq ▸ pair
    three := fun k => three_eq k ▸ three k (List.mem_finRange k)
    one := fun K hK => iso_eq K.2 ▸ one K hK
    two := fun K hK => iso_eq K.2 ▸ two K hK
    upper := fun K hK => iso_eq K.2 ▸ upper K hK
    sand := fun K hK => sand_eq K.2 ▸ sand K hK
    ends := fun K hK => ends_eq K.2 ▸ ends K hK
    lower := fun K hK => lower_eq K.2 ▸ lower K hK }

theorem kept_of_items : ∀ x ∈ Heptagon.kept, x.IsUnsat := fun x hx => kept_eq x ▸
  h (.kept x) (by simp only [items, List.mem_append]; exact .inr (List.mem_map_of_mem hx))

/-- **66 points, if every formula of the list is unsatisfiable.** -/
theorem sixtySix_of_items : ∀ S : Finset (ℝ × ℝ), 66 ≤ S.card →
    (∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a ≠ b → a ≠ c → b ≠ c → ¬ Collinear ℝ {a, b, c}) →
    ∃ T ⊆ S, T.card = 7 ∧ ConvexIndependent ℝ ((↑) : T → ℝ × ℝ) :=
  let ⟨h91, h73, h14⟩ := threeViews_of_items h
  sixtySix (formulas21_of_items h) h91 h73 h14 (kept_of_items h)

/-- **At most 44 points in a signed order without a six-cup**, if every formula of the list is unsatisfiable. The last 62 are enough. -/
theorem fortyFour_of_items {P : Type*} [LinearOrder P] {cup : P → P → P → Prop} (hr : FourPointRule cup) {K : Finset P} (h6 : NoCup cup 6 K)
    (h6' : NoCap cup 6 K) (h7 : NoSeven cup K) : K.card ≤ 44 := kept44_abstract hr h6 h6' h7 (kept_of_items h)

end Complete

/-- What `norm` leaves out does not matter: a clause holds if and only if it is dropped as true or one of the literals that remain holds. -/
theorem norm_iff {V : Type} (v : V → Bool) (c : List (Lit V)) :
    Holds v c ↔ ∀ r, Cnf.norm c = some r → ∃ x ∈ r, v x.1 = x.2 := by
  induction c with
  | nil => simp [Holds, Cnf.norm]
  | cons l c ih =>
    have hc : Holds v (l :: c) ↔ l.eval v = true ∨ Holds v c := by simp [Holds]
    have hn : Cnf.norm (l :: c) = match (generalizing := false) l, Cnf.norm c with
      | _, none => none
      | .tt, _ => none
      | .ff, some r => some r
      | .pos x, some r => some ((x, true) :: r)
      | .neg x, some r => some ((x, false) :: r) := rfl
    rw [hc, ih, hn]
    cases hr : Cnf.norm c <;> cases l <;> simp [Lit.eval, exists_or]

/-! ### The program -/

/-- Writes the clauses and returns the numbers of variables and clauses. -/
def writeClauses {V : Type} [DecidableEq V] [Hashable V] (out : IO.FS.Handle) (p : Pieces V) : IO (Nat × Nat) := do
  let mut num : Std.HashMap V Nat := {}
  let mut clauses := 0
  let mut buf := ""
  for f in p do
    for c in f () do
      if let some r := Cnf.norm c then
        clauses := clauses + 1
        for (x, sign) in r do
          let mut n := num.getD x 0
          if n = 0 then
            n := num.size + 1
            num := num.insert x n
          buf := buf ++ (if sign then "" else "-") ++ toString n ++ " "
        buf := buf ++ "0\n"
        if buf.utf8ByteSize > 1000000 then
          out.putStr buf
          buf := ""
  out.putStr buf
  return (num.size, clauses)

def keptName : Kept → String
  | .t24 => "T24" | .s h => s!"S23_{h}" | .y => "Y0_12" | .s20 => "S20_0" | .m h => s!"M23_{h}"
  | .kr h q => s!"KR_{h}_{q}" | .v h => s!"V_{h}" | .r h a b _ => s!"R_{h}_{a}_{b}" | .ab => "AB19_10"
  | .d a b c => s!"D{if c then "c" else "t"}{a}_{b}"

/-- The name of the file, without `.cnf`. -/
def Item.name : Item → String
  | .cnf name .. => name.map fun c => if c = ' ' then '_' else c
  | .kept x => "kept_" ++ keptName x

/-- The first two lines, always 100 characters: the counts are known only at the end, then the program goes back and fills them in. -/
def header (name : String) (vars clauses : Nat) : IO String := do
  let p := s!"p cnf {vars} {clauses}\n"
  let c := s!"c {name}"
  if 99 < c.length + p.length then throw (IO.userError s!"{name}: no room for the header")
  return c.pushn ' ' (99 - c.length - p.length) ++ "\n" ++ p

/-- Appends the file `path`. -/
partial def append (out : IO.FS.Handle) (path : System.FilePath) : IO Unit :=
  IO.FS.withFile path .read fun h =>
    let rec loop : IO Unit := do
      let b ← h.read 1000000
      if b.isEmpty then return
      out.write b
      loop
    loop

/-- Writes `DIR/NAME.cnf`, under the name `NAME.cnf.part` until it is complete. -/
def Item.write (dir : System.FilePath) (x : Item) : IO Unit := do
  let path := dir / (x.name ++ ".cnf")
  let part := dir / (x.name ++ ".cnf.part")
  let (vars, clauses) ← IO.FS.withFile part .write fun out => do
    match x with
    | .cnf _ _ _ _ p =>
      out.putStr (← header x.name 0 0)
      let n ← writeClauses out (p ())
      out.flush
      out.rewind
      out.putStr (← header x.name n.1 n.2)
      out.flush
      return n
    | .kept k =>
      let body := dir / (x.name ++ ".body")
      let n ← keptWith k fun b => Sym.exportCNF b body
      out.putStr (← header x.name n.1 n.2)
      append out body
      out.flush
      IO.FS.removeFile body
      return n
  IO.FS.rename part path
  IO.println s!"{x.name} {vars} {clauses}"
  (← IO.getStdout).flush

end Heptagon.Export

open Heptagon.Export in
/-- Without a NAME: the names of all formulas. Otherwise the files `DIR/NAME.cnf`; prints names, variables, clauses. -/
def main (args : List String) : IO Unit := do
  let names := items.map Item.name
  unless (names.map String.toLower).eraseDups.length = 386 do throw (IO.userError "the names are not 386 different ones")
  match args with
  | dir :: only@(_ :: _) =>
    for n in only do
      unless names.contains n do throw (IO.userError s!"no formula has the name {n}")
    for n in only do
      for x in items do
        if x.name = n then x.write dir
  | _ => for n in names do IO.println n
