/-
Copyright (c) 2026 Wilhelm Klopp. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AI systems (Claude, by Anthropic), directed by Wilhelm Klopp
-/
module

public import Heptagon.Cover21.BaseFormula

/-!
# The clauses of ends21.cpp

After "Twenty-one points meet every six-cup, and ES(7) at most 66" (hexagonmath.org/2612.07818).

`K = a + b + 2` paths; the first one ends at the corner `H = w 0 5` (the program's `q0`), the last one starts at the corner `Y = w (K-1) 0` (the program's `r0`) and ends at `p`.
`Frame.at' d i h` is the program's `pos(i,h)` in `strengthen` and `pt(i,h)` in `shore`: point `h` of path `i`, for `d = true` read from right to left with the last
path first. Then `lt' d`, `rnk d` are the program's `lt`, `rs` and `D`; the program's `os(a,b,c,r)` is `rnk (!d) u b a r`.

| the program's routine | here |
|---|---|
| `prices`, `paircuts` | `endC`, `priceC`, `no11C`, `lowC`, `pathC` |
| `limits` | `cornerC`, `cornerC'`, `underC` |
| `extras` (mode bit 4096 is always set) | `tieC` (bit 128), `outerC`, `edgeC` |
| `predecessor` | `predC` |
| `strengthen` (families S, W) | `strongC` = `strongA`, `transC`, `overC`, `digitC` |
| `shore` (family W) | `shoreC` = `sepC`, `deepC`, `farC` |

In families S and W the program's `block` is 0 at `H`, `Y` and the last end only after `order`; `grp` has these zeros from the beginning, which only adds clauses of the
kind `eq → s → s`.
-/

@[expose] public section

namespace Heptagon.Cover21.Base

open Heptagon.Cnf

/-- `pos(i,h)`. -/
def Frame.at' (F : Frame) (d : Bool) (i h : ℕ) : Nm := if d then .w (F.K - 1 - i) (5 - h) else .w i h

namespace Tab

variable (T : Tab)

/-- `lt(i,j) != F`, read from the side `d`. -/
def ok' (d : Bool) (i j : Nm) : Bool := !isF (T.lt' d i j)

/-- `price`: the label 11 does not occur at the paths of the list. -/
def no11C (d : Bool) (l : List ℕ) : List Clause := l.map fun i => [(tag d (tip d i) (1, 1)).not]

/-- `prices`: an end with the label 11 is not before a start. -/
def lowC : List Clause :=
  (List.range T.F.K).flatMap fun i => (List.range T.F.K).map fun j => [(tag true (.w j 5) (1, 1)).not, (T.lt (.w j 5) (.w i 0)).not]

/-- `limits`: the corner at `H`. -/
def cornerC : List Clause :=
  (List.range (T.F.K - 1)).flatMap fun i => [0, 1, 2, 3, 4, 5].flatMap fun j => [0, 1, 2, 3, 4].map fun a =>
    [(sg (.w 0 a) (.w 0 5) (.w (i + 1) j)).not]

/-- `limits`, `two`: the last path ends at `p`; the corner at `Y`. -/
def cornerC' : List Clause :=
  [T.eq (.w (T.F.K - 1) 5) .p] :: (List.range (T.F.K - 1)).flatMap fun i => [0, 1, 2, 3, 4, 5].flatMap fun h => [1, 2, 3, 4, 5].map fun j =>
    [(sg (.w i h) (.w (T.F.K - 1) 0) (.w (T.F.K - 1) j)).not]

/-- `limits`: the paths `1, …, n` lie below the chord from `H` to `y` (the program's `r0`). -/
def underC (n : ℕ) (y : Nm) : List Clause :=
  (List.range n).flatMap fun i => [0, 1, 2, 3, 4, 5].map fun j => [(T.lt (.w (i + 1) j) y).not, sg (.w 0 5) (.w (i + 1) j) y]

/-- `extras`, and a part of `dune` in sand.cpp: a path after the corner. -/
def outer1 (d : Bool) (i : ℕ) : List Clause :=
  let H := T.F.at' d 0 5
  let a := T.F.at' d i 0
  [[T.rnk d false H a 2], [T.rnk d false (T.F.at' d i 1) (T.F.at' d i 2) 3]] ++
  (T.F.names.flatMap fun w => if T.ok' d H w && T.ok' d w a then
    [[(T.lt' d H w).not, (T.lt' d w a).not, cell d a 1 3, sg H w a]] else []) ++
  (List.range (T.F.K - 1)).map fun j => [(tag d a (2, 1)).not, (T.lt' d (T.F.at' d (j + 1) 5) a).not]

def outerC (d : Bool) : List Clause := (List.range (T.F.K - 1)).flatMap fun i => T.outer1 d (i + 1)

/-- Two paths have no common edge at the same position. -/
def edgeC : List Clause :=
  (List.range T.F.K).flatMap fun i => (List.range T.F.K).flatMap fun j => if i < j then [0, 1, 2, 3, 4].map fun h =>
    [(T.eq (.w i h) (.w j h)).not, (T.eq (.w i (h + 1)) (.w j (h + 1))).not] else []

/-- `strengthen`, `i > 0`; `i + 1 < K` for the last two clauses. -/
def strongA (d : Bool) (i : ℕ) : List Clause :=
  let H := T.F.at' d 0 5
  let s := T.F.at' d i 0
  let b := T.F.at' d i 1
  [[T.rnk (!d) false s H 2]] ++
  if i + 1 < T.F.K then [[T.rnk (!d) true s H 2], [cell (!d) H 2 3, (T.rnk (!d) false b s 2).not]] else []

/-- `strengthen` and `dune`: comparison of the labels of two starts. -/
def transC (d : Bool) (i j : ℕ) : List Clause :=
  let s := T.F.at' d i 0
  let t := T.F.at' d j 0
  if T.ok' d s t then T.F.types.flatMap fun h => T.F.types.flatMap fun g => if g.1 ≤ h.1 then
    [[(T.lt' d s t).not, (tag d s h).not, (tag d t g).not, T.rnk d true s t (if g.2 ≤ h.2 then 3 else 2)]] else [] else []

/-- `strengthen`, "stronger mixed overlap consequence". -/
def overC (d : Bool) (i j : ℕ) : List Clause :=
  let s := T.F.at' d i 0
  let e := T.F.at' d i 5
  let t := T.F.at' d j 0
  let f := T.F.at' d j 5
  if T.ok' d s t && T.ok' d t e then
    [[(T.lt' d s t).not, (T.lt' d t e).not, (T.rnk d true s t 3).not, (T.lt' d e f).not, (T.rnk (!d) true f e 2).not],
      [(T.lt' d s t).not, (T.lt' d t e).not, (T.rnk d true s t 3).not, (T.lt' d f e).not, (T.rnk (!d) true e f 3).not]] else []

/-- `strengthen` and `dune`: the end `e` of path `i` before the start `t` of path `j` with second digit 1. -/
def digitC (d : Bool) (i j : ℕ) : List Clause :=
  let H := T.F.at' d 0 5
  let e := T.F.at' d i 5
  let t := T.F.at' d j 0
  if T.ok' d e t then
    [[(T.lt' d e t).not, cell d t 2 2, (T.rnk d true e t 2).not], [(T.lt' d e t).not, cell d t 2 2, (cell d e 1 3).not]] ++
    if 0 < i then [[(T.lt' d e t).not, cell d t 2 2, (sg H e t).not]] else [] else []

/-- `strengthen` for the side `d`. -/
def strongC (d : Bool) : List Clause :=
  ((List.range (T.F.K - 1)).flatMap fun i => T.strongA d (i + 1)) ++
  (List.range T.F.K).flatMap fun i => (List.range T.F.K).flatMap fun j => if i = j then [] else T.transC d i j ++ T.overC d i j ++ T.digitC d i j

/-- `shore`, `dune`, and the row L of `sand`: separation of path `i` at the isolated path `m`. -/
def sepC (d : Bool) (m i : ℕ) : List Clause :=
  let A := T.F.at' d m
  let r := T.F.at' d i
  let h := sg (A 4) (r 2) (r 3)
  ([0, 1, 2, 3, 4, 5].map fun j => [(sg (A 3) (A 4) (r j)).not]) ++
  ([0, 1, 2, 3, 4].flatMap fun j => [[(sg (A j) (r 0) (r 2)).not], [(sg (A j) (r 1) (r 2)).not]]) ++
  [[h, T.rnk d false (r 2) (r 3) 3]] ++
  T.F.names.flatMap fun w => if T.ok' d (A 5) w && T.ok' d w (r 5) then
    [[h.not, (T.lt' d (A 5) w).not, (T.lt' d w (r 5)).not, sg (A 5) w (r 5)]] else []

/-- The clauses with `j < 4` in `shore` and `dune`. -/
def deepC (d : Bool) (m i : ℕ) : List Clause :=
  let A := T.F.at' d m
  let r := T.F.at' d i
  [0, 1, 2, 3].map fun j => [(sg (A 4) (r 2) (r 3)).not, (sg (A j) (A 4) (r 2)).not]

/-- `shore`, the point `far`. -/
def farC (d : Bool) (i : ℕ) : List Clause :=
  let r := T.F.at' d i
  [[sg (T.F.at' d 0 4) (r 2) (r 3), sg (r 2) (r 3) (T.F.at' d (T.F.K - 1) 1)]]

/-- `shore` for the side `d`. -/
def shoreC (d : Bool) : List Clause :=
  (List.range (T.F.K - 2)).flatMap fun i => T.sepC d 0 (i + 1) ++ T.deepC d 0 (i + 1) ++ T.farC d (i + 1)

end Tab

/-- A row of ends21.cpp; `strong`: family S or W, `shore`: family W. -/
structure EndsKey where
  a : ℕ
  b : ℕ
  strong : Bool
  shore : Bool
  deriving DecidableEq, Repr

/-- The frame of ends21.cpp. -/
def endsFrame (k : EndsKey) : Frame where
  K := k.a + k.b + 2
  types := six
  names := Frame.pathNames (k.a + k.b + 2) true ++ [.p]
  st := fun
    | .w _ 0 => true
    | _ => false
  en := fun
    | .w _ 5 => true
    | .p => true
    | _ => false
  forced := Frame.forcePaths (k.a + k.b + 2) true ++ ((List.range (k.a + k.b + 1)).map fun i => (.w 0 5, .w (i + 1) 0)) ++
    (List.range (k.a + k.b)).map fun i => (.w (i + 1) 5, .w (k.a + k.b + 1) 0)
  grp := fun
    | .w j i => if j = 0 ∧ i = 0 ∨ k.strong = true ∧ (j = 0 ∧ i = 5 ∨ j = k.a + k.b + 1 ∧ (i = 0 ∨ i = 5)) then 0 else j + 1
    | _ => 0
  loc := true

/-- The clauses of ends21.cpp other than the general ones. -/
def endsOwn (T : Tab) (k : EndsKey) : List Clause :=
  T.endC ++ T.priceC false k.a ++ T.priceC true k.b ++ Tab.no11C false (List.range T.F.K) ++ Tab.no11C true (List.range T.F.K) ++ T.lowC ++ T.pathC ++
  T.cornerC ++ T.cornerC' ++ T.underC (T.F.K - 2) (.w (T.F.K - 1) 0) ++
  (if k.a = k.b then T.tieC else []) ++ [[cell true (.w 0 5) 2 2], [cell false (.w (T.F.K - 1) 0) 2 2]] ++ T.outerC false ++ T.outerC true ++ T.edgeC ++
  ((List.range (T.F.K - 1)).flatMap fun i => T.predC (i + 1)) ++
  (if k.strong then T.strongC false ++ T.strongC true else []) ++ if k.shore then T.shoreC false ++ T.shoreC true else []

/-- **The formula of a row of ends21.cpp.** -/
def endsFormula (k : EndsKey) : List Clause := endsOwn (endsFrame k).tab k ++ (endsFrame k).tab.general

/-- The ledger keys of ends21.cpp. -/
def endsKeys : List (String × EndsKey) := [
  ("B D1564353", ⟨1, 5, false, false⟩), ("S D24612545", ⟨2, 4, true, false⟩), ("S D33612673", ⟨3, 3, true, false⟩),
  ("W D25612545", ⟨2, 5, true, true⟩), ("W D34612545", ⟨3, 4, true, true⟩), ("W D35612545", ⟨3, 5, true, true⟩),
  ("W D44612673", ⟨4, 4, true, true⟩), ("W D45612545", ⟨4, 5, true, true⟩), ("W D55612673", ⟨5, 5, true, true⟩)]

end Heptagon.Cover21.Base
