/-
Copyright (c) 2026 Wilhelm Klopp. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AI systems (Claude, by Anthropic), directed by Wilhelm Klopp
-/
module

public import Heptagon.Cover21.SandFormula
public import Heptagon.Cover21.Interface

/-!
# The clauses of lower.cpp

After "Twenty-one points meet every six-cup, and ES(7) at most 66" (hexagonmath.org/2612.07818); check/details/lower.md.

`K = a + b + 2` paths and the last end `p`; the first path is isolated and ends at `H = w 0 5`. The digits of a mode, as they occur in the 11 rows:

| bits | flag | the program's routine | here |
|---|---|---|---|
| 1, 32, 64, 128, 256 | all rows | `prices`, `paircuts`, `extra`, `ledges`, `predecessor` | `endC`, `priceC`, `pathC`, `cornerC`, `cornerP`, `underC`; `outerC`, `stepC`, `mix2C`; `ledge2C`; `dropC` |
| 8192, 16384, 32768, 65536, 131072, 262144, 524288 | `ext` | `price`, `sharpen`, `separation`, `upper`, `quota`, `local4` | `countC`, `sharpC`, `sepC`, `upperC`, `quotaC`, `wideC` |
| 1048576 | `srt` | `autosort` | `sortC` |
| 4194304 and 1, 2, 3, 4 times 8388608 | `br` = L, R, C, E | `sides` | `sidesC` |
| 134217728, 268435456, 536870912 | `big` | `tail`, `ridge`, names `gy`, `ge` | `tailC`, `ridgeC` |

The other bits (4, 8, 16, 67108864, 2097152) do not occur. Names: `gy`, `ge` are `ex 0`, `ex 1`, with the flag `big` they are `w 1 0`, `w 1 5`.

Free variables, in the order of the source: `aux 3 0`, `aux 3 1`, `aux 3 2` are `core`, `left2`, `right2`; `aux 4`, `aux 5`, `aux 6` belong to `predecessor`;
`aux 7`, `aux 8`, `aux 9` to `quota`; `aux 10`, `aux 11`, `aux 12` to `sides`; `aux 13` is `low` of `tail`. `aux 0` and `aux 2` are those of `sharpC` and `sortC` (SandFormula.lean).
A label `t` is numbered by `num t`.
-/

@[expose] public section

namespace Heptagon.Cover21.Base

open Heptagon.Cnf

namespace Tab

variable (T : Tab)

/-- The numbers `1, …, K - 1` of the strict paths. -/
def strict : List ℕ := (List.range (T.F.K - 1)).map (· + 1)

/-- The numbers `1, …, K - 2`. -/
def middle : List ℕ := (List.range (T.F.K - 2)).map (· + 1)

/-- A condition in front of every clause. -/
def gd (l : L) (C : List Clause) : List Clause := C.map (l :: ·)

def core : L := .pos (.ax (.aux 3 0 0 0))
def left2 : L := .pos (.ax (.aux 3 1 0 0))
def right2 : L := .pos (.ax (.aux 3 2 0 0))

/-! ### All rows -/

/-- `price`, bit 8192: "equivalent monotone label-count clauses". -/
def countC (d : Bool) (total : ℕ) : List Clause :=
  let l := if d then six else six.drop 1
  ((l.sublistsLen (total + 1)).map fun s => s.map fun t => (.neg (.ax (.used d t.1 t.2)) : L)) ++
  (l.sublistsLen (l.length - total + 1)).map fun s => s.map fun t => .pos (.ax (.used d t.1 t.2))

/-- `prices`: the corner at `H` for the name `p`, and `B(H) ≥ 2`. -/
def cornerP : List Clause := [cell true (.w 0 5) 2 2] :: [0, 1, 2, 3, 4].map fun h => [(sg (.w 0 h) (.w 0 5) .p).not]

/-- `extra`, bit 32: comparison of the digits of two starts, and of two ends. -/
def stepC : List Clause :=
  T.strict.flatMap fun i => (List.range T.F.K).flatMap fun j => if i = j then [] else
    let a : Nm := .w i 0
    let e : Nm := .w i 5
    let t : Nm := .w j 0
    let f : Nm := .w j 5
    [1, 2, 3].flatMap fun h =>
      [[(T.lt a t).not, (cell false a 1 h).not, cell false t 1 (h + 1), T.inc true a t 2],
        [(T.lt a t).not, (cell false a 2 h).not, cell false t 2 (h + 1), (T.inc true a t 2).not, T.inc true a t 3],
        [(T.lt f e).not, (cell true e 1 h).not, cell true f 1 (h + 1), T.out true f e 2],
        [(T.lt f e).not, (cell true e 2 h).not, cell true f 2 (h + 1), (T.out true f e 2).not, T.out true f e 3]]

/-- The names of the strict paths. -/
def strictNames : List Nm := T.strict.flatMap fun j => [0, 1, 2, 3, 4, 5].map (.w j)

/-- `extra`, bit 64: `extraC` of BaseFormula.lean with the corner `H` as left anchor and explicit guards. -/
def mix2C : List Clause :=
  let H : Nm := .w 0 5
  T.strictNames.flatMap fun i => T.strictNames.flatMap fun j => if i = j then [] else
    [[(T.lt i j).not, (T.inc true H i 3).not, (T.out true j .p 3).not],
      [(T.lt i j).not, (T.inc true H j 3).not, (T.out true i .p 3).not, sg H i j],
      [(T.lt i j).not, (T.inc true H j 3).not, (T.out true i .p 3).not, sg i j .p]] ++
    (if T.F.st j then [[(cell false H 2 2).not, (T.lt i j).not, T.inc true H i 3, sg H i j]] else []) ++
    if T.F.en i then [[(cell true .p 2 2).not, (T.lt i j).not, T.out true j .p 3, (T.lt j .p).not, sg i j .p]] else []

/-! ### `predecessor` -/

/-- `both(tag(v,d,h),tag(path0[j][5*d],d,h))` for path `i` -/
def twinL (i : ℕ) (d : Bool) (j : ℕ) (t : ℕ × ℕ) : L :=
  andL (tag d (tip d i) t) (tag d (tip d j) t) (.aux 5 (2 * i + if d then 1 else 0) j (num t))
def twinC (i : ℕ) (d : Bool) (j : ℕ) (t : ℕ × ℕ) : List Clause :=
  andC (tag d (tip d i) t) (tag d (tip d j) t) (.aux 5 (2 * i + if d then 1 else 0) j (num t))

/-- `duplicate[d]` for path `i` -/
def dupV (i : ℕ) (d : Bool) : Ax := .aux 6 i (if d then 1 else 0) 0

/-- `any(same)`: "`x` and `gy` have the same label" -/
def sameL (y : Nm) (t : ℕ × ℕ) : L := andL (tag false (.w 0 0) t) (tag false y t) (.aux 4 0 t.1 t.2)
def sameC (y : Nm) : List Clause :=
  (T.F.types.flatMap fun t => andC (tag false (.w 0 0) t) (tag false y t) (.aux 4 0 t.1 t.2)) ++ orC (T.F.types.map (sameL y)) (.aux 4 1 0 0)

/-- `both(core,any(same))` -/
def freeL : L := andL core (.pos (.ax (.aux 4 1 0 0))) (.aux 4 2 0 0)

/-- `predecessor` for path `i`; `permit`: the additional exceptions. -/
def dropC (permit : List L) (i : ℕ) : List Clause :=
  let J := (List.range T.F.K).filter (· != i)
  ([false, true].flatMap fun d => (J.flatMap fun j => T.F.types.flatMap fun t => T.agC i d j t) ++
    orC (J.flatMap fun j => T.F.types.map fun t => T.agL i d j t) (.avail i d)) ++
  ([false, true].flatMap fun d => (J.flatMap fun j => T.F.types.flatMap fun t => twinC i d j t) ++
    orC (J.flatMap fun j => T.F.types.map fun t => twinL i d j t) (dupV i d)) ++
  [false, true].map fun d => [T.eq (.w i 5) .p, .neg (.ax (.avail i false)), .neg (.ax (.avail i true)), .pos (.ax (dupV i d))] ++ permit

/-! ### `upper`, bits 32768, 65536, 131072, 262144 -/

/-- `upper`; `y`, `e` are the program's `gy`, `ge`. -/
def upperC (y e : Nm) : List Clause :=
  let x : Nm := .w 0 0
  let H : Nm := .w 0 5
  let U : Nm := .w (T.F.K - 1) 0
  let c := core.not
  [[core, left2, right2], [c, left2.not], [c, right2.not], [left2.not, right2.not], [.pos (.sixTo y e)], [(T.lt (.w 1 0) y).not], [(T.lt .p e).not],
    [sg H y .p], [(T.lt e .p).not, sg H e .p], [(tag false y (1, 1)).not], [c, (T.lt e .p).not, sg y e .p]] ++
  ([0, 1, 2, 3, 4].flatMap fun i => [[(sg (.w 0 i) H y).not], [(sg (.w 0 i) H e).not]]) ++
  (T.strictNames.map fun v => [c, (T.lt y v).not, (T.lt v .p).not, sg y v .p]) ++
  (T.F.types.flatMap fun a => T.F.types.map fun b => [c, (tag false x a).not, (tag true .p b).not, tag false y a, tag true H b]) ++
  (T.F.types.map fun a => [c, (tag false x a).not, (tag false y a).not, T.eq y (.w 1 0)]) ++
  (T.strict.flatMap fun i => T.F.types.flatMap fun t =>
    [[c, (tag true .p t).not, tag true H t, (T.lt y (.w i 0)).not, (tag false (.w i 0) (2, 1)).not]] ++
    T.F.types.flatMap fun h => if h = t then [] else [(1, 1), (2, 1)].flatMap fun r => [(2, 2), (3, 2), (3, 3)].map fun v =>
      [c, (tag false y t).not, (tag false x h).not, (tag true .p v).not, (tag true (.w i 5) r).not]) ++
  [[left2.not, T.lt (.w 1 5) (.w 2 0)]] ++
  ([0, 1, 2, 3, 4].flatMap fun a => (List.range (T.F.K - 2)).flatMap fun j => [0, 1, 2, 3, 4, 5].map fun b =>
    [left2.not, (sg (.w 1 a) (.w 1 5) (.w (j + 2) b)).not]) ++
  [[right2.not, T.eq (.w (T.F.K - 1) 5) .p]] ++
  T.middle.flatMap fun i => [[right2.not, T.lt (.w i 5) U]] ++
    [0, 1, 2, 3, 4, 5].flatMap fun a => [1, 2, 3, 4, 5].map fun b => [right2.not, (sg (.w i a) U (.w (T.F.K - 1) b)).not]

/-! ### `quota`, bit 524288 -/

/-- `both(both(tag(p,1,t),tag(e,1,t)),L[e][p])` for the end `e` of path `k`; `m` numbers the loop over the labels. -/
def rep1L (m k : ℕ) (t : ℕ × ℕ) : L := andL (tag true .p t) (tag true (.w k 5) t) (.aux 7 m k (num t))
def rep2L (m k : ℕ) (t : ℕ × ℕ) : L := andL (rep1L m k t) (T.lt (.w k 5) .p) (.aux 8 m k (num t))
def repC (m : ℕ) : List Clause :=
  (T.strict.flatMap fun k => T.F.types.flatMap fun t => andC (tag true .p t) (tag true (.w k 5) t) (.aux 7 m k (num t)) ++
    andC (rep1L m k t) (T.lt (.w k 5) .p) (.aux 8 m k (num t))) ++
  orC (T.strict.flatMap fun k => T.F.types.map fun t => T.rep2L m k t) (.aux 9 m 0 0)

/-- `quota` -/
def quotaC (y e : Nm) : List Clause :=
  let x : Nm := .w 0 0
  let c := core.not
  [[core, T.eq y (.w 1 0)], [core, T.eq e (.w 1 5)]] ++
  (T.F.types.flatMap fun m => [[c, (tag false x m).not, (tag false y m).not, T.eq e (.w 1 5)]] ++ T.repC (num m) ++
    (List.range (T.F.K - 2)).map fun k => [c, (tag false x m).not, (tag false y m).not, .neg (.ax (.aux 9 (num m) 0 0)), (tag false (.w (k + 2) 0) m).not]) ++
  ([false, true].flatMap fun d => (List.range T.F.K).flatMap fun i => (List.range T.F.K).flatMap fun j => if i = j then [] else T.transC d i j) ++
  T.strict.flatMap fun i =>
    let a : Nm := .w i 0
    [[sg x (.w 0 1) a]] ++ T.strict.flatMap fun j => if i = j then [] else
      let b : Nm := .w j 0
      let l := (T.lt a b).not
      let g := (tag false b (2, 1)).not
      [[l, g, sg (.w 0 1) a b], [l, g, (sg (.w 0 2) (.w 0 3) a).not], [l, g, (sg (.w 0 3) (.w 0 4) a).not]]

/-- `local4`, bit 524288: the clauses with first name `x` or last name `p` are kept for all names. -/
def wideC : List Clause :=
  let N := T.F.names
  let x : Nm := .w 0 0
  (N.flatMap fun j => N.flatMap fun k => if T.ok x j && T.ok x k && T.ok j k then
    N.flatMap fun l => if T.ok x l && T.ok j l && T.ok k l && !T.F.loc4 2 x j k l then T.path1 x j k l else [] else []) ++
  (N.flatMap fun i => N.flatMap fun j => if T.ok i j && T.ok i .p && T.ok j .p then
    N.flatMap fun k => if T.ok i k && T.ok j k && T.ok k .p && !T.F.loc4 2 i j k .p then T.path1 i j k .p else [] else []) ++
  N.flatMap fun i => N.flatMap fun j => if i = j ∨ isF (T.eq i j) = true then [] else
    N.flatMap fun k => if k ≠ i ∧ k ≠ j ∧ T.F.loc4 3 i j k .p = false then [[(T.eq i j).not, (sg i k .p).not, sg j k .p]] else []

/-! ### `sides`, bit 4194304 -/

/-- `both(L[e][p],both(tag(e,1,h),tag(p,1,h)))` for path `j` -/
def moreP1 (j : ℕ) (t : ℕ × ℕ) : L := andL (tag true (.w j 5) t) (tag true .p t) (.aux 10 0 j (num t))
def moreP (j : ℕ) (t : ℕ × ℕ) : L := andL (T.lt (.w j 5) .p) (moreP1 j t) (.aux 11 0 j (num t))
/-- `both(L[gy][a],both(tag(a,0,h),tag(gy,0,h)))` for path `j` -/
def moreY1 (y : Nm) (j : ℕ) (t : ℕ × ℕ) : L := andL (tag false (.w j 0) t) (tag false y t) (.aux 10 1 j (num t))
def moreY (y : Nm) (j : ℕ) (t : ℕ × ℕ) : L := andL (T.lt y (.w j 0)) (moreY1 y j t) (.aux 11 1 j (num t))

/-- `manyP`, `manyY` -/
def manyP : L := .pos (.ax (.aux 12 0 0 0))
def manyY : L := .pos (.ax (.aux 12 1 0 0))

def manyC (y : Nm) : List Clause :=
  (T.strict.flatMap fun j => T.F.types.flatMap fun t =>
    andC (tag true (.w j 5) t) (tag true .p t) (.aux 10 0 j (num t)) ++ andC (T.lt (.w j 5) .p) (moreP1 j t) (.aux 11 0 j (num t)) ++
    andC (tag false (.w j 0) t) (tag false y t) (.aux 10 1 j (num t)) ++ andC (T.lt y (.w j 0)) (moreY1 y j t) (.aux 11 1 j (num t))) ++
  orC (T.strict.flatMap fun j => T.F.types.map fun t => T.moreP j t) (.aux 12 0 0 0) ++
  orC (T.strict.flatMap fun j => T.F.types.map fun t => T.moreY y j t) (.aux 12 1 0 0)

/-- The alternative of the row. -/
def branchC (y : Nm) : Alt → List Clause
  | .L => [[left2]]
  | .R => [[right2]]
  | .C => [core] :: T.F.types.map fun h => [(tag false (.w 0 0) h).not, tag false y h]
  | .E => [core] :: T.F.types.map fun h => [(tag false (.w 0 0) h).not, (tag false y h).not]

/-- `sides`, the clauses of the branch L. -/
def sideL : List Clause :=
  let z : Nm := .w 1 5
  ((List.range T.F.K).flatMap fun i => let g := (tag false (.w i 0) (2, 1)).not
    [[g, tag false (.w 0 0) (2, 1)], [g, tag false (.w 1 0) (2, 1)]]) ++
  ([0, 1, 2, 3, 4].map fun j => [sg (.w 0 5) (.w 1 j) z]) ++
  (List.range (T.F.K - 2)).flatMap fun i => [[(tag false (.w (i + 2) 0) (2, 1)).not]] ++ [0, 1, 2, 3, 4, 5].map fun v => [(sg (.w 1 3) (.w 1 4) (.w (i + 2) v)).not]

/-- `sides`, the clauses of the branch R. -/
def sideR : List Clause :=
  let U : Nm := .w (T.F.K - 1) 0
  no11C true (List.range T.F.K) ++ (T.middle.flatMap fun i => [0, 1, 2, 3, 4, 5].map fun t => [sg (.w 0 5) (.w i t) U]) ++ T.shoreC true

/-- `sides`, the clauses of the branches C and E. -/
def sideU (y : Nm) : List Clause :=
  [[(T.eq y (.w 1 0)).not, manyP.not, manyY.not]] ++
  ((List.range T.F.K).flatMap fun i => let g := (tag false (.w i 0) (2, 1)).not
    [[manyP.not, g, tag false (.w 0 0) (2, 1)], [manyP.not, g, tag false y (2, 1)]]) ++
  T.strict.flatMap fun i =>
    let a : Nm := .w i 0
    let l := (T.lt y a).not
    let g := (T.inc true y a 3).not
    [[l, manyP.not, (tag false a (2, 1)).not], [l, manyP.not, (tag false a (3, 1)).not, tag false y (2, 1), tag false y (2, 2)]] ++
    T.strict.flatMap fun j =>
      let b : Nm := .w j 5
      let o := (T.out true b .p 3).not
      [[g, o, T.lt b a], [g, o, cell false a 2 2], [g, o, cell true b 2 2]]

/-- `sides` -/
def sidesC (y : Nm) (br : Alt) : List Clause :=
  T.branchC y br ++ T.manyC y ++ gd left2.not T.sideL ++ gd right2.not T.sideR ++ gd core.not (T.sideU y) ++
  T.strict.flatMap fun i => ([0, 1, 2, 3, 4, 5].map fun v => [(sg (.w 0 3) (.w 0 4) (.w i v)).not]) ++
    T.strict.flatMap fun j => if i = j then [] else T.lateC i j

/-! ### `tail`, `ridge`, bits 134217728, 268435456 -/

/-- `low` -/
def low : L := .pos (.ax (.aux 13 0 0 0))

/-- `tail` -/
def tailC (y e : Nm) : List Clause :=
  let R : List (Nm × Nm) := (T.strict.map fun i => (.w i 0, .w i 5)) ++ [(y, e)]
  orC (R.flatMap fun r => [tag true r.2 (1, 1), tag true r.2 (2, 1)]) (.aux 13 0 0 0) ++
  (R.flatMap fun q => R.flatMap fun t =>
    [[(tag true q.2 (1, 1)).not, (T.lt q.2 t.1).not]] ++
    (R.map fun z => [(tag true q.2 (1, 1)).not, (T.lt q.2 z.2).not, (T.inc true z.1 t.1 3).not]) ++
    R.map fun b => [(tag true q.2 (2, 1)).not, (T.lt q.2 t.1).not, (T.lt t.1 b.1).not]) ++
  (T.F.types.map fun t => [low.not, core.not, (tag false (.w 0 0) t).not, tag false y t]) ++
  (R.map fun t => [low.not, core.not, (T.inc true y t.1 3).not]) ++
  T.strict.flatMap fun i => R.map fun t => [low.not, (T.eq (.w i 5) .p).not, (T.inc true (.w i 0) t.1 3).not]

/-- `ridge`, `a` is `countL`. -/
def ridgeC (a : ℕ) : List Clause :=
  let H : Nm := .w 0 5
  let h : Nm := .w 0 4
  let U : Nm := .w (T.F.K - 1) 0
  let f : Nm := .w (T.F.K - 1) 1
  [[cell false U 2 2]] ++
  (T.middle.flatMap fun i =>
    let r : ℕ → Nm := .w i
    let g := (tag true (r 5) (2, 1)).not
    [[T.out false (r 5) U 2], [T.out false (r 3) (r 4) 3], [(tag false (r 0) (2, 1)).not, (cell false h 1 2).not], [g, (cell true f 1 2).not], [g, (cell true U 1 2).not]] ++
    T.deepC true 0 (T.F.K - 1 - i) ++ T.deepC false 0 i ++
    T.middle.flatMap fun j =>
      let t : ℕ → Nm := .w j
      let v := t 5
      [[g, (T.lt (r 5) (t 0)).not]] ++
      (if i = j then [] else
        [[(T.eq (r 2) (t 2)).not, T.inc false (r 2) (r 3) 2, T.inc false (t 2) (t 3) 2],
          [(T.eq (r 3) (t 3)).not, (T.inc false (r 2) (r 3) 2).not, (T.inc false (t 2) (t 3) 2).not],
          [(T.lt v (r 2)).not, (T.out false (r 2) (r 3) 3).not, sg v (r 2) (r 3)], [(T.lt v (r 2)).not, (T.out false (r 2) (r 3) 3).not, T.out true v (r 2) 4],
          [(T.lt v (r 3)).not, sg v (r 3) (r 4)], [(T.lt v (r 3)).not, T.out true v (r 3) 3]]) ++
      [0, 1, 2, 3, 4, 5].flatMap fun m =>
        let w := t m
        let q := (T.inc true H (r 0) 3).not
        let o := (T.out true w U 3).not
        [[q, o, T.lt w (r 0)], [(T.lt (r 5) w).not, cell true (r 5) 1 3, sg (r 5) w U]] ++ if w = r 0 then [] else [[q, o, sg H w (r 0)], [q, o, sg w (r 0) U]]) ++
  if a = 5 then [[(cell false h 1 2).not]] else []

end Tab

/-- A row of lower.cpp. -/
structure LowerKey where
  a : ℕ
  b : ℕ
  /-- bits 8192, 16384, 32768, 65536, 131072, 262144, 524288 -/
  ext : Bool := true
  /-- bit 1048576 -/
  srt : Bool := true
  /-- bit 4194304 and the three bits above it -/
  br : Option Alt := none
  /-- bits 134217728, 268435456, 536870912 -/
  big : Bool := false
  deriving DecidableEq, Repr

namespace LowerKey

/-- `gy` -/
def y (k : LowerKey) : Nm := if k.big then .w 1 0 else .ex 0

/-- `ge` -/
def e (k : LowerKey) : Nm := if k.big then .w 1 5 else .ex 1

end LowerKey

/-- The frame of lower.cpp. -/
def lowerFrame (k : LowerKey) : Frame where
  K := k.a + k.b + 2
  types := six
  names := Frame.pathNames (k.a + k.b + 2) true ++ [.p] ++ if k.ext && !k.big then [.ex 0, .ex 1] else []
  st := fun
    | .w _ 0 => true
    | .ex 0 => true
    | _ => false
  en := fun
    | .w _ 5 => true
    | .p => true
    | .ex 1 => true
    | _ => false
  forced := Frame.forcePaths (k.a + k.b + 2) true ++ (((List.range (k.a + k.b + 1)).map fun i => (.w 0 5, .w (i + 1) 0)) ++
    ((match k.br with
      | some .L => [(.w 1 5, .w 2 0)]
      | some .R => (List.range (k.a + k.b)).map fun i => (.w (i + 1) 5, .w (k.a + k.b + 1) 0)
      | _ => []) ++
    if k.ext && !k.big then [(.w 0 5, .ex 0), (.ex 0, .ex 1), (.ex 0, .p)] else []))
  grp := fun
    | .w j i => if j = 0 ∧ (i = 0 ∨ i = 5) then 0 else j + 1
    | .ex _ => 100
    | _ => 0
  loc := true

/-- The exceptions of `predecessor` for path 1 when `K > 8`: "with the extra protections for K≥9". -/
def LowerKey.permit (k : LowerKey) (i : ℕ) : List L :=
  if k.ext = true ∧ i = 1 ∧ 6 < k.a + k.b then [Tab.left2, if k.br.isSome then Tab.freeL else Tab.core] else []

/-- The clauses of lower.cpp other than the general ones. -/
def lowerOwn (T : Tab) (k : LowerKey) : List Clause :=
  T.endC ++ T.priceC false k.a ++ T.priceC true k.b ++ T.lowC ++ T.pathC ++ Tab.no11C false (List.range T.F.K) ++ T.cornerC ++ Tab.cornerP ++
  T.underC (T.F.K - 1) .p ++ T.outerC false ++ T.stepC ++ T.mix2C ++ T.ledge2C ++
  (if k.br.isSome then T.sameC k.y ++ andC Tab.core (.pos (.ax (.aux 4 1 0 0))) (.aux 4 2 0 0) else []) ++ (T.strict.flatMap fun i => T.dropC (k.permit i) i) ++
  (if k.ext then Tab.countC false k.a ++ Tab.countC true k.b ++ T.sharpC k.a k.b ++ (T.strict.flatMap fun i => T.sepC false 0 i) ++ T.upperC k.y k.e ++
    T.quotaC k.y k.e ++ T.wideC else []) ++
  (if k.srt then T.sortC false ++ T.sortC true else []) ++
  (match k.br with
    | some br => T.sidesC k.y br
    | none => []) ++
  if k.big then T.tailC k.y k.e ++ T.ridgeC k.a else []

/-- **The formula of a row of lower.cpp.** -/
def lowerFormula (k : LowerKey) : List Clause := lowerOwn (lowerFrame k).tab k ++ (lowerFrame k).tab.general

/-- The ledger keys of lower.cpp. -/
def lowerKeys : List (String × LowerKey) := [
  ("426481", { a := 4, b := 2, ext := false, srt := false }), ("5261040865", { a := 5, b := 2, srt := false }),
  ("43614672353", { a := 4, b := 3, br := some .L }), ("43623060961", { a := 4, b := 3, br := some .R }),
  ("43631449569", { a := 4, b := 3, br := some .C }), ("43639838177", { a := 4, b := 3, br := some .E }), ("5362089441", { a := 5, b := 3 }),
  ("54614672353", { a := 5, b := 4, br := some .L }), ("546962585057", { a := 5, b := 4, br := some .R, big := true }),
  ("54631449569", { a := 5, b := 4, br := some .C }), ("54639838177", { a := 5, b := 4, br := some .E })]

end Heptagon.Cover21.Base
