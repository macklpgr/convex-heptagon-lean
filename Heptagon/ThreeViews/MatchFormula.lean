/-
Copyright (c) 2026 Wilhelm Klopp. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AI systems (Claude, by Anthropic), directed by Wilhelm Klopp
-/
module

public import Heptagon.Cnf.Basic

/-!
# The clauses of `two.cpp` and `weak.cpp`, with named variables

After "Three projections of a set without convex heptagons, and ES(7) at most 67" (hexagonmath.org/2612.07769).

`two k l` is the list of all clauses of `two.cpp k l`, `weak k` that of `weak.cpp k`. Both come from one list `clauses C`. Names of points (`Pt`), all
different points:

* `w i` (i < 4): with `p 0` a five-cup that ends at `p 0`; `p i`, `e i` (i < k): the sorted final pairs before `H`;
* `s i`, `g i` (i < l): the sorted first pairs after `H`; `v i` (i < 4): with `g (l-1)` a five-cup that starts there. Not in `weak`.

Variables: `lt` only for the pairs whose order is open; `sg` = the program's `sg` (true for a cup); `inc u i j r` = `I(i,j,c,r)`, `out u i j r` = `O(i,j,c,r)`;
`four` = A, `fourTo` = B, `five` = C, `sixTo` = D; colour `true` for cups (the program's 0), `false` for caps (the program's 1). Constants stay in the clauses; the program's `add` drops
false literals and true clauses, and so does the comparison (`Cnf.norm`).
-/

@[expose] public section

namespace Heptagon.ThreeViews

open Heptagon.Cnf

/-- The names of the points. -/
inductive Pt
  | w (i : ℕ)
  | p (i : ℕ)
  | e (i : ℕ)
  | H
  | s (i : ℕ)
  | g (i : ℕ)
  | v (i : ℕ)
  deriving DecidableEq, Repr

namespace Pt

/-- A number for each name, in the order of the program's indices. -/
def code : Pt → ℕ
  | w i => i
  | p i => 32 + i
  | e i => 64 + i
  | H => 96
  | s i => 128 + i
  | g i => 160 + i
  | v i => 192 + i

def isP : Pt → Bool
  | p _ => true
  | _ => false

def isE : Pt → Bool
  | e _ => true
  | _ => false

def isS : Pt → Bool
  | s _ => true
  | _ => false

def isG : Pt → Bool
  | g _ => true
  | _ => false

/-- Before `H`. -/
def bef : Pt → Bool
  | w _ => true
  | p _ => true
  | e _ => true
  | _ => false

/-- After `H`. -/
def aft : Pt → Bool
  | s _ => true
  | g _ => true
  | v _ => true
  | _ => false

/-- The order of the two names is open. -/
def free : Pt → Pt → Bool
  | p i, e j => Nat.blt j i
  | s i, g j => Nat.blt j i
  | _, _ => false

/-- `p i`, `e j` with `j ≤ i`: a final pair, if in this order. -/
def pairL : Pt → Pt → Bool
  | p i, e j => Nat.ble j i
  | _, _ => false

/-- `s i`, `g j` with `j ≤ i`: a first pair, if in this order. -/
def pairR : Pt → Pt → Bool
  | s i, g j => Nat.ble j i
  | _, _ => false

/-- Points of the five-cup that ends at `p 0`. -/
def lowW : Pt → Bool
  | w _ => true
  | p i => i == 0
  | _ => false

/-- Points of the five-cup that starts at `g (l-1)`. -/
def highW (l : ℕ) : Pt → Bool
  | v _ => true
  | g i => i + 1 == l
  | _ => false

end Pt

/-- `k` pairs before `H`, `l` pairs after `H`; `one`: the formula `weak`, nothing after `H`. -/
structure Cfg where
  k : ℕ
  l : ℕ
  one : Bool

/-- All names. -/
def Cfg.names (C : Cfg) : List Pt :=
  (List.range 4).map .w ++ (List.range C.k).map .p ++ (List.range C.k).map .e ++ [.H] ++
    (List.range C.l).map .s ++ (List.range C.l).map .g ++ if C.one then [] else (List.range 4).map .v

/-- Names of the variables. -/
inductive Va
  /-- `i` is before `j` -/
  | lt (i j : Pt)
  /-- the triple is a cup (arguments sorted by their codes) -/
  | sg (i j k : Pt)
  /-- a chain of colour `u` with `r` edges has the last edge `i, j` -/
  | inc (u : Bool) (i j : Pt) (r : ℕ)
  /-- a chain of colour `u` with `r` edges has the first edge `i, j` -/
  | out (u : Bool) (i j : Pt) (r : ℕ)
  /-- a chain of colour `u` with four points starts at `i` and has the last edge `j, k` -/
  | four (u : Bool) (i j k : Pt)
  /-- a chain of colour `u` with four points goes from `i` to `k` -/
  | fourTo (u : Bool) (i k : Pt)
  /-- a cup with five points starts at `i` and has the last edge `j, k` -/
  | five (i j k : Pt)
  /-- a cup with six points goes from `i` to `k` -/
  | sixTo (i k : Pt)
  deriving DecidableEq, Repr

abbrev Li := Lit Va
abbrev Cl := List Li

def isFalse : Li → Bool
  | .ff => true
  | _ => false

/-- The literal for colour `true`, its opposite for `false`. -/
def colL (u : Bool) (x : Li) : Li := if u then x else x.not

/-- `sg[i][j][k]`: the order of the arguments does not matter. -/
def sgL (i j k : Pt) : Li :=
  if i.code < j.code then
    if j.code < k.code then .pos (.sg i j k) else if i.code < k.code then .pos (.sg i k j) else .pos (.sg k i j)
  else
    if i.code < k.code then .pos (.sg j i k) else if j.code < k.code then .pos (.sg j k i) else .pos (.sg k j i)

/-- `lt[i][j]`. -/
def ltL (i j : Pt) : Li :=
  if i.code < j.code then (if i.free j then .pos (.lt i j) else .tt) else if j.free i then .neg (.lt j i) else .ff

/-- `i` may be before `j`. -/
def okL (i j : Pt) : Bool := !isFalse (ltL i j)

/-- 6 for cups, 5 for caps: this rank does not occur. -/
def capN (u : Bool) : ℕ := if u then 6 else 5

/-- `mi` in `ranks()`: the largest incoming rank. -/
def maxI (u : Bool) (i j : Pt) : ℕ :=
  if u then (if j.isP || (i.isE && j.bef) then 4 else 5) else (if j.isS || (i.isG && j.isG) then 3 else 4)

/-- `mo` in `ranks()`: the largest outgoing rank. -/
def maxO (u : Bool) (i j : Pt) : ℕ :=
  if u then (if i.isG || (j.isS && i.aft) then 4 else 5) else (if i.isE || (i.isP && j.isP) then 3 else 4)

/-- `I(i,j,c,r)`. -/
def incL (u : Bool) (i j : Pt) (r : ℕ) : Li :=
  if r = 0 then .tt else if r = 1 then ltL i j else if okL i j && Nat.ble r (maxI u i j) then .pos (.inc u i j r) else .ff

/-- `O(i,j,c,r)`. -/
def outL (u : Bool) (i j : Pt) (r : ℕ) : Li :=
  if r = 0 then .tt else if r = 1 then ltL i j else if okL i j && Nat.ble r (maxO u i j) then .pos (.out u i j r) else .ff

namespace Cfg

variable (C : Cfg)

/-- `init()`: transitivity, the two witness cups, the corner. -/
def initC (i j h : Pt) : List Cl :=
  [(ltL i j).not, (ltL j h).not, ltL i h] ::
  if i.code < j.code ∧ j.code < h.code then
    (if h.lowW then [[sgL i j h]] else []) ++ (if i.highW C.l then [[sgL i j h]] else []) ++
      if j = .H then [[(sgL i j h).not]] else []
  else []

/-- Thresholds are nested; the sum of the two ranks of an edge. -/
def nestC (i j : Pt) : List Cl :=
  [true, false].flatMap fun u => [2, 3, 4, 5].flatMap fun r => if r < capN u then
    [[(incL u i j r).not, incL u i j (r - 1)], [(outL u i j r).not, outL u i j (r - 1)],
      [(incL u i j r).not, (outL u i j (capN u + 1 - r)).not]] else []

/-- Edges at the points of the pairs. -/
def roleC (i j : Pt) : List Cl :=
  let a := (ltL i j).not
  (if j.isP then [[a, outL true i j 2]] else []) ++ (if i.isE then [[a, incL false i j 2]] else []) ++
  (if i.isP then [[a, incL false i j 2, incL true i j 5]] else []) ++ (if i.isG then [[a, incL true i j 2]] else []) ++
  (if j.isS then [[a, outL false i j 2]] else []) ++ if j.isG then [[a, outL false i j 2, outL true i j 5]] else []

/-- Edges before `H`. -/
def leftC (i j : Pt) : List Cl :=
  let a := (ltL i j).not
  let t := sgL i j .H
  (if j.bef || (j == .H && !C.one) then
    [[(incL true i j 4).not, (incL false i j 3).not], [(incL true i j 4).not, outL false i j 3]] else []) ++
  if j.bef then
    [[a, t, outL false i j 4], [a, t.not, (incL true i j 5).not]] ++
    (if i.isP || i.isE then [[a, t, incL true i j 5], [a, t.not, incL false i j 2]] else []) ++
    (if i.pairL j then [[a, t.not]] else []) ++ if i.isE || (i.isP && j.isP) then [[a, t]] else []
  else []

/-- Edges after `H`. -/
def rightC (i j : Pt) : List Cl :=
  let a := (ltL i j).not
  let t := sgL .H i j
  (if i.aft || i == .H then
    [[(outL true i j 4).not, (outL false i j 3).not], [(outL true i j 4).not, incL false i j 3]] else []) ++
  if i.aft then
    [[a, t, incL false i j 4], [a, t.not, (outL true i j 5).not]] ++
    (if j.isS || j.isG then [[a, t, outL true i j 5], [a, t.not, outL false i j 2]] else []) ++
    (if i.pairR j then [[a, t.not]] else []) ++ if j.isS || (i.isG && j.isG) then [[a, t]] else []
  else []

/-- The ranks along a turn `i, j, h`, and chains of four, five and six points. -/
def turnC (i j h : Pt) : List Cl :=
  let a := (ltL i j).not
  let f := (ltL j h).not
  let t := sgL i j h
  [.neg (.sixTo i h), a, f, t] ::
  ([true, false].flatMap fun u =>
    let p := colL u t
    ([1, 2, 3, 4, 5].flatMap fun r => if r < capN u then
      [[p.not, (incL u i j r).not, f, incL u j h (r + 1)], [p.not, (outL u j h r).not, a, outL u i j (r + 1)],
        [p.not, (incL u i j r).not, f, incL u i h r], [p, a, f, (incL u i h r).not, incL u i j r],
        [p.not, (outL u j h r).not, a, outL u i h r], [p, a, f, (outL u i h r).not, outL u j h r]] else []) ++
    [[.neg (.four u i j h), ltL i j], [.neg (.four u i j h), incL u j h 3], [.neg (.four u i j h), p],
      [.neg (.four u i j h), .pos (.fourTo u i h)]]) ++
  [[.neg (.five i j h), ltL i j], [.neg (.five i j h), incL true j h 4], [.neg (.five i j h), t],
    [.neg (.five i j h), .neg (.fourTo false i h)]]

/-- The four-point rule, and longer chains. -/
def pathC (i j k l : Pt) : List Cl :=
  let a := (ltL i j).not
  let b := (ltL j k).not
  let c := (ltL k l).not
  let x := sgL i j k
  let y := sgL i j l
  let z := sgL i k l
  let w := sgL j k l
  ([true, false].flatMap fun u =>
    [[a, b, c, (colL u x).not, colL u y, (colL u z).not], [a, b, c, (colL u x).not, colL u z, (colL u w).not],
      [a, b, c, (colL u x).not, (colL u w).not, .pos (.four u i k l)],
      [.neg (.four u i j k), c, (colL u w).not, .neg (.fourTo (!u) i l)]]) ++
  [[.neg (.four true i j k), c, w.not, .pos (.five i k l)], [.neg (.five i j k), c, w.not, .pos (.sixTo i l)]]

/-- The clauses for one pair of names. -/
def pairC (i j : Pt) : List Cl :=
  (C.names.flatMap (C.initC i j)) ++ nestC i j ++ roleC i j ++ C.leftC i j ++ rightC i j ++
  if okL i j then C.names.flatMap fun h => if okL i h && okL j h then
    turnC i j h ++ C.names.flatMap fun m => if okL i m && okL j m && okL h m then pathC i j h m else []
    else [] else []

/-- All clauses. -/
def clauses : List Cl := C.names.flatMap fun i => C.names.flatMap (C.pairC i)

end Cfg

/-- **The formula of `two.cpp k l`.** -/
def two (k l : ℕ) : List Cl := Cfg.clauses ⟨k, l, false⟩

/-- **The formula of `weak.cpp k`.** -/
def weak (k : ℕ) : List Cl := Cfg.clauses ⟨k, 0, true⟩

end Heptagon.ThreeViews
