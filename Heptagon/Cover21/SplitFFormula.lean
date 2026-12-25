/-
Copyright (c) 2026 Wilhelm Klopp. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AI systems (Claude, by Anthropic), directed by Wilhelm Klopp
-/
module

public import Heptagon.Cover21.Interface
public import Heptagon.Cover22.Formula

/-!
# The clauses of the 73 split rows, with named variables

After "Twenty-one points meet every six-cup, and ES(7) at most 66" (hexagonmath.org/2612.07818).

cover22 (26 rows) and split21 (47 rows) are the same program up to two more functions, `inclusive` (families I and U) and `actual` (family U). The rest
is `Cover22.formula` for a row `split w k l inc limit tight none` with `w = []` or `w = [b]`. So the list here is: the clauses of `Cover22.Formula` with
some more names, then `incC` and `actC`.

* `SRow`: a row of `splitRows` with the choices that only decide which clauses are written down: mode bits 1 (`ps`), 2 (`mids`), the clauses `dense`
  (all families but T), flag f (`fan`), `inclusive` (`inc`), flags g, G, u, U (`act`; they occur together), flag v (`old`).
* More names (family U): `lone true n` is the ambient point that belongs to entry `n` of `extras`: `(v, d)` stands for a start `v` (`d = false`) or
  an end `v` (`d = true`). These names are never marked and never live, so they occur in the general clauses and in `repeated` only.
* `xtab`: the names and the table of known comparisons; nothing is known about the new names (the program's `L[x][y]` is a unit clause of `actual`).
-/

@[expose] public section

namespace Heptagon.Cover21.SplitF

open Heptagon.Cnf Cover22

/-! ### Rows -/

structure SRow where
  key : String
  shape : SShape
  ps : Bool := false
  mids : Bool := false
  dense : Bool := false
  fan : Bool := false
  inc : Bool := false
  act : Bool := false
  old : Bool := false
  deriving Repr

namespace SRow

variable (S : SRow)

/-- The row of the old generator. -/
def row : Row where
  shape := .split (if S.shape.pre then [.b] else []) S.shape.k S.shape.l S.shape.inc S.shape.limit S.shape.tight none
  ps := S.ps
  mids := S.mids
  dense := S.dense
  fan := S.fan

/-- `beginextra`: endpoints with their roles, in the program's order. -/
def extras : List (Nm × Bool) :=
  if S.act then
    ([false, true].flatMap fun d =>
      (List.range (S.row.cups d)).map (fun j => (.w d j 5, !d)) ++ (List.range (S.row.cups d)).map (fun j => (.w d j 0, d)) ++
        if S.row.extOn d then [(.H, !d), (.ext 0, d)] else []) ++
      if S.old && S.shape.pre then [(.ev 0 .q, true)] else []
  else []

/-- The name of the ambient point for entry `n`. -/
def wit (n : ℕ) : Nm := .lone true n

/-- The new names. -/
def more : List Nm := (List.range S.extras.length).map wit

/-- Names and known comparisons. -/
def xtab : Tab := ⟨S.row, S.row.names ++ S.more, S.row.tab.T⟩

end SRow

/-! ### `inclusive` -/

section
variable (T : Tab)

/-- The part of `inclusive` for the two orders of a strict path and the extra path. -/
def ordC (d : Bool) (x y : ℕ → Nm) : List Clause :=
  let high := cell d (x 0) 1 3
  let lt := T.lt' d (x 0) (y 0)
  [[high.not, T.D d (x 0) (x 1) 4], [high.not, (T.eq (x 1) (y 0)).not], [high.not, (cell d (y 0) 1 3).not, lt.not, T.lt' d (x 1) (y 1)]] ++
  (if isF (T.lt' d (x 5) (y 1)) then [] else [[(T.lt' d (x 5) (y 1)).not, T.D d (y 1) (y 2) 3]]) ++
  if isF lt then [] else
    Tab.sameC d (x 0) (y 0) ++ Tab.sameC (!d) (x 5) (y 5) ++
    [[.neg (.same d (x 0) (y 0)), lt.not, T.rnk d true (x 0) (y 0) 3],
      [.neg (.same d (x 0) (y 0)), .neg (.same (!d) (x 5) (y 5)), lt.not, (T.lt' d (y 0) (x 5)).not]]

/-- `inclusive` for the strict path `j` of the side `d`. -/
def incC1 (d : Bool) (j : ℕ) : List Clause :=
  let r : ℕ → Nm := .w d j
  [(T.eq (r 0) (extN 0)).not] ::
    [1, 2, 3, 4].map (fun q =>
      [(T.eq (r q) (extN q)).not, (sg (r (q - 1)) (r q) (extN (q + 1))).not, (sg (extN (q - 1)) (extN q) (r (q + 1))).not]) ++
    (ordC T d r extN ++ ordC T d extN r)

def incC : List Clause :=
  [false, true].flatMap fun d => if T.R.extOn d then (List.range (T.R.cups d)).flatMap (incC1 T d) else []

/-- `actual` for the endpoint `v` with role `d` and its ambient point `p`. -/
def actC1 (v : Nm) (d : Bool) (p : Nm) : List Clause :=
  [[T.lt' d p v], [T.rnk d true p v 2], [(cell d v 2 2).not, T.rnk d false p v 2], [(cell d v 2 3).not, T.rnk d false p v 3]]

end

/-! ### The formula -/

/-- All clauses, for the tables `T` (names of the row) and `U` (all names); as a function of the tables so that each is computed once. -/
def clausesS (S : SRow) (T U : Tab) : List Clause :=
  U.movesC ++ T.splitC ++ (if S.inc then incC T else []) ++
    S.extras.zipIdx.flatMap (fun e => actC1 U e.1.1 e.1.2 (SRow.wit e.2)) ++
    (U.N.flatMap U.oneF ++ U.N.flatMap fun i => U.N.flatMap (U.twoF i))

/-- **The formula of a split row.** -/
def formulaS (S : SRow) : List Clause := clausesS S S.row.tab S.xtab

/-! ### The table -/

/-- The 73 rows of the ledger, with the choices read off from the keys. -/
def rowsF : List SRow := [
  { key := "D 0510F+", shape := ⟨false, 5, 1, .none, 22, false, false⟩, dense := true },
  { key := "T 03102", shape := ⟨false, 3, 1, .none, 2, false, false⟩ },
  { key := "T 02212", shape := ⟨false, 2, 2, .endsAt, 2, false, false⟩ },
  { key := "T 04103", shape := ⟨false, 4, 1, .none, 3, false, false⟩ },
  { key := "T 03203", shape := ⟨false, 3, 2, .none, 3, false, false⟩ },
  { key := "T 03304", shape := ⟨false, 3, 3, .none, 4, false, false⟩ },
  { key := "T 04204", shape := ⟨false, 4, 2, .none, 4, false, false⟩ },
  { key := "D 04305+df", shape := ⟨false, 4, 3, .none, 5, true, false⟩, dense := true, fan := true },
  { key := "D 04406+df", shape := ⟨false, 4, 4, .none, 6, true, false⟩, dense := true, fan := true },
  { key := "D 21212b+df", shape := ⟨true, 1, 2, .endsAt, 2, true, false⟩, mids := true, dense := true, fan := true },
  { key := "D 21222b+df", shape := ⟨true, 1, 2, .startsAt, 2, true, false⟩, mids := true, dense := true, fan := true },
  { key := "D 02112b+df", shape := ⟨true, 2, 1, .endsAt, 2, true, false⟩, dense := true, fan := true },
  { key := "D 32122b+df", shape := ⟨true, 2, 1, .startsAt, 2, true, false⟩, ps := true, mids := true, dense := true, fan := true },
  { key := "D 21303b+f", shape := ⟨true, 1, 3, .none, 3, false, false⟩, mids := true, dense := true, fan := true },
  { key := "D 22203b+f", shape := ⟨true, 2, 2, .none, 3, false, false⟩, mids := true, dense := true, fan := true },
  { key := "D 23103b+f", shape := ⟨true, 3, 1, .none, 3, false, false⟩, mids := true, dense := true, fan := true },
  { key := "D 01404b+df", shape := ⟨true, 1, 4, .none, 4, true, false⟩, dense := true, fan := true },
  { key := "D 02304b+df", shape := ⟨true, 2, 3, .none, 4, true, false⟩, dense := true, fan := true },
  { key := "D 03204b+df", shape := ⟨true, 3, 2, .none, 4, true, false⟩, dense := true, fan := true },
  { key := "D 04104b+df", shape := ⟨true, 4, 1, .none, 4, true, false⟩, dense := true, fan := true },
  { key := "D 02405b+df", shape := ⟨true, 2, 4, .none, 5, true, false⟩, dense := true, fan := true },
  { key := "D 03305b+df", shape := ⟨true, 3, 3, .none, 5, true, false⟩, dense := true, fan := true },
  { key := "D 04205b+df", shape := ⟨true, 4, 2, .none, 5, true, false⟩, dense := true, fan := true },
  { key := "D 03406b+df", shape := ⟨true, 3, 4, .none, 6, true, false⟩, dense := true, fan := true },
  { key := "D 04306b+df", shape := ⟨true, 4, 3, .none, 6, true, false⟩, dense := true, fan := true },
  { key := "D 04407b+df", shape := ⟨true, 4, 4, .none, 7, true, false⟩, dense := true, fan := true },
  { key := "U 02112+fgGuU", shape := ⟨false, 2, 1, .endsAt, 2, false, true⟩, dense := true, fan := true, inc := true, act := true },
  { key := "U 02122+fgGuU", shape := ⟨false, 2, 1, .startsAt, 2, false, true⟩, dense := true, fan := true, inc := true, act := true },
  { key := "U 02213+fgGuU", shape := ⟨false, 2, 2, .endsAt, 3, false, true⟩, dense := true, fan := true, inc := true, act := true },
  { key := "D 03113+f", shape := ⟨false, 3, 1, .endsAt, 3, false, true⟩, dense := true, fan := true },
  { key := "U 03123+fgGuU", shape := ⟨false, 3, 1, .startsAt, 3, false, true⟩, dense := true, fan := true, inc := true, act := true },
  { key := "D 03214+f", shape := ⟨false, 3, 2, .endsAt, 4, false, true⟩, dense := true, fan := true },
  { key := "I 03224+f", shape := ⟨false, 3, 2, .startsAt, 4, false, true⟩, dense := true, fan := true, inc := true },
  { key := "D 04114+df", shape := ⟨false, 4, 1, .endsAt, 4, true, true⟩, dense := true, fan := true },
  { key := "I 04124+f", shape := ⟨false, 4, 1, .startsAt, 4, false, true⟩, dense := true, fan := true, inc := true },
  { key := "D 03315+f", shape := ⟨false, 3, 3, .endsAt, 5, false, true⟩, dense := true, fan := true },
  { key := "D 04215+df", shape := ⟨false, 4, 2, .endsAt, 5, true, true⟩, dense := true, fan := true },
  { key := "D 04225+f", shape := ⟨false, 4, 2, .startsAt, 5, false, true⟩, dense := true, fan := true },
  { key := "D 04316+df", shape := ⟨false, 4, 3, .endsAt, 6, true, true⟩, dense := true, fan := true },
  { key := "D 04326+df", shape := ⟨false, 4, 3, .startsAt, 6, true, true⟩, dense := true, fan := true },
  { key := "D 04417+df", shape := ⟨false, 4, 4, .endsAt, 7, true, true⟩, dense := true, fan := true },
  { key := "I 21112b+f", shape := ⟨true, 1, 1, .endsAt, 2, false, true⟩, mids := true, dense := true, fan := true, inc := true },
  { key := "U 21122b+fgGuUv", shape := ⟨true, 1, 1, .startsAt, 2, false, true⟩, mids := true, dense := true, fan := true, inc := true, act := true, old := true },
  { key := "U 21213b+fgGuUv", shape := ⟨true, 1, 2, .endsAt, 3, false, true⟩, mids := true, dense := true, fan := true, inc := true, act := true, old := true },
  { key := "I 21223b+f", shape := ⟨true, 1, 2, .startsAt, 3, false, true⟩, mids := true, dense := true, fan := true, inc := true },
  { key := "I 22113b+f", shape := ⟨true, 2, 1, .endsAt, 3, false, true⟩, mids := true, dense := true, fan := true, inc := true },
  { key := "I 22123b+f", shape := ⟨true, 2, 1, .startsAt, 3, false, true⟩, mids := true, dense := true, fan := true, inc := true },
  { key := "I 21314b+f", shape := ⟨true, 1, 3, .endsAt, 4, false, true⟩, mids := true, dense := true, fan := true, inc := true },
  { key := "I 21324b+f", shape := ⟨true, 1, 3, .startsAt, 4, false, true⟩, mids := true, dense := true, fan := true, inc := true },
  { key := "I 02214b+f", shape := ⟨true, 2, 2, .endsAt, 4, false, true⟩, dense := true, fan := true, inc := true },
  { key := "I 22224b+f", shape := ⟨true, 2, 2, .startsAt, 4, false, true⟩, mids := true, dense := true, fan := true, inc := true },
  { key := "I 03114b+f", shape := ⟨true, 3, 1, .endsAt, 4, false, true⟩, dense := true, fan := true, inc := true },
  { key := "I 03124b+f", shape := ⟨true, 3, 1, .startsAt, 4, false, true⟩, dense := true, fan := true, inc := true },
  { key := "I 21415b+df", shape := ⟨true, 1, 4, .endsAt, 5, true, true⟩, mids := true, dense := true, fan := true, inc := true },
  { key := "I 21425b+df", shape := ⟨true, 1, 4, .startsAt, 5, true, true⟩, mids := true, dense := true, fan := true, inc := true },
  { key := "I 22315b+df", shape := ⟨true, 2, 3, .endsAt, 5, true, true⟩, mids := true, dense := true, fan := true, inc := true },
  { key := "I 22325b+df", shape := ⟨true, 2, 3, .startsAt, 5, true, true⟩, mids := true, dense := true, fan := true, inc := true },
  { key := "I 23215b+df", shape := ⟨true, 3, 2, .endsAt, 5, true, true⟩, mids := true, dense := true, fan := true, inc := true },
  { key := "I 23225b+df", shape := ⟨true, 3, 2, .startsAt, 5, true, true⟩, mids := true, dense := true, fan := true, inc := true },
  { key := "I 24115b+df", shape := ⟨true, 4, 1, .endsAt, 5, true, true⟩, mids := true, dense := true, fan := true, inc := true },
  { key := "I 24125b+df", shape := ⟨true, 4, 1, .startsAt, 5, true, true⟩, mids := true, dense := true, fan := true, inc := true },
  { key := "I 22416b+df", shape := ⟨true, 2, 4, .endsAt, 6, true, true⟩, mids := true, dense := true, fan := true, inc := true },
  { key := "I 22426b+df", shape := ⟨true, 2, 4, .startsAt, 6, true, true⟩, mids := true, dense := true, fan := true, inc := true },
  { key := "I 23316b+df", shape := ⟨true, 3, 3, .endsAt, 6, true, true⟩, mids := true, dense := true, fan := true, inc := true },
  { key := "I 23326b+df", shape := ⟨true, 3, 3, .startsAt, 6, true, true⟩, mids := true, dense := true, fan := true, inc := true },
  { key := "I 24216b+df", shape := ⟨true, 4, 2, .endsAt, 6, true, true⟩, mids := true, dense := true, fan := true, inc := true },
  { key := "I 24226b+df", shape := ⟨true, 4, 2, .startsAt, 6, true, true⟩, mids := true, dense := true, fan := true, inc := true },
  { key := "I 23417b+df", shape := ⟨true, 3, 4, .endsAt, 7, true, true⟩, mids := true, dense := true, fan := true, inc := true },
  { key := "I 23427b+df", shape := ⟨true, 3, 4, .startsAt, 7, true, true⟩, mids := true, dense := true, fan := true, inc := true },
  { key := "I 24317b+df", shape := ⟨true, 4, 3, .endsAt, 7, true, true⟩, mids := true, dense := true, fan := true, inc := true },
  { key := "I 24327b+df", shape := ⟨true, 4, 3, .startsAt, 7, true, true⟩, mids := true, dense := true, fan := true, inc := true },
  { key := "I 24418b+df", shape := ⟨true, 4, 4, .endsAt, 8, true, true⟩, mids := true, dense := true, fan := true, inc := true },
  { key := "I 24428b+df", shape := ⟨true, 4, 4, .startsAt, 8, true, true⟩, mids := true, dense := true, fan := true, inc := true }]

theorem rowsF_eq : rowsF.map (fun S => (S.key, S.shape)) = splitRows := by decide +kernel

/-- Different names of a row have different codes, all below 512 (used by the program that compares the formulas; it is not in this folder). -/
theorem codes_ok : ∀ S ∈ rowsF, (S.xtab.N.map Nm.code).Nodup ∧ ∀ a ∈ S.xtab.N, a.code < 512 := by decide +kernel

theorem base_nodup : ∀ S ∈ rowsF, S.row.base.Nodup := by decide +kernel

/-- `inclusive` is written down only where the witness is in the selection. -/
theorem joint_ok : ∀ S ∈ rowsF, S.inc = true → S.shape.joint = true := by decide +kernel

end Heptagon.Cover21.SplitF
