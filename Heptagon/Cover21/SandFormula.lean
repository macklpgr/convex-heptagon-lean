/-
Copyright (c) 2026 Wilhelm Klopp. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AI systems (Claude, by Anthropic), directed by Wilhelm Klopp
-/
module

public import Heptagon.Cover21.EndsFormula

/-!
# The clauses of sand.cpp

After "Twenty-one points meet every six-cup, and ES(7) at most 66" (hexagonmath.org/2612.07818).

`K = a + b + 2` paths and the last end `p`; the first path ends at the corner `H = w 0 5`. The keys of the ledger have no prefix (`two = false`, `r0 = p`), width 6 and
the bits 1, 256, 8192, with 32768 for the row L, 65536 for R, neither for C. So the routine `extra` (bits 4, 8, 16) is empty.

| the program's routine | here |
|---|---|
| `prices`, `paircuts` | `endC`, `priceC`, `no11C`, `lowC`, `pathC` |
| `limits` | `cornerC`, `underC` |
| `sharpen` | `sharpC` |
| `dune` | `outerC false`, `duneC`, `digitC`, `sepC`, `deepC`, `eligC`, `edgeC`, `transC` |
| `chronology` | `chronC` = `lateC`, `beforeC` |
| `predecessor` | `predC` from path 2 on |
| `autosort` | `sortC` |
| `ledges` | `ledge2C` |
| `sand` | `sandL`, `sandR` (with `shore`), `sandU` (row C), `lowEndC` |

Free variables: `aux 0` the program's `occurs`, `aux 1 i` the program's `eligible[i]` in `dune`, `aux 2 d i` the program's `g[i]` in `autosort`.
`grp` has the zeros of bit 8192 from the beginning, as in EndsFormula.lean.
-/

@[expose] public section

namespace Heptagon.Cover21.Base

open Heptagon.Cnf

namespace Tab

variable (T : Tab)

/-- `occurs` -/
def occ : L := .pos (.ax (.aux 0 0 0 0))

/-- `eligible[i]` -/
def elg (i : ℕ) : L := .pos (.ax (.aux 1 i 0 0))

/-- `g[i]` -/
def srt (d : Bool) (i : ℕ) : L := .pos (.ax (.aux 2 (if d then 1 else 0) i 0))

/-- `sharpen`; `a`, `b` are `countL`, `countR`. -/
def sharpC (a b : ℕ) : List Clause :=
  let H : Nm := .w 0 5
  let J := (List.range (T.F.K - 1)).map (· + 1)
  let hi : ℕ → L := fun i => T.inc true H (.w i 0) 3
  (J.flatMap fun i =>
    let a : Nm := .w i 0
    [[hi i, (cell false H 2 2).not, cell false a 1 3], [(hi i).not, cell true .p 2 2], [(tag false a (2, 1)).not, (cell false H 1 2).not],
      [(tag false a (3, 1)).not, (cell false H 1 3).not], [(tag false a (2, 1)).not, (T.inc true H a 2).not],
      [(tag false a (3, 1)).not, (T.inc true H a 2).not]] ++
    J.flatMap fun j =>
      let e : Nm := .w j 5
      let o := (T.out true e .p 3).not
      [[(hi i).not, o, T.lt e a], [(hi i).not, o, cell true e 2 2], [(hi i).not, o, cell false a 2 2], [(hi i).not, o, sg H e a],
        [(hi i).not, o, sg e a .p], [(hi i).not, (T.lt e .p).not, T.lt e a, T.out false e .p 3]]) ++
  orC (J.map hi) (.aux 0 0 0 0) ++
  (J.flatMap fun i =>
    let e : Nm := .w i 5
    [[occ.not, (tag true e (1, 1)).not], [occ.not, (tag true e (2, 1)).not], [occ.not, (tag true e (3, 1)).not, tag true .p (2, 2)]] ++
    J.map fun j => [occ.not, (tag true e (3, 1)).not, (T.lt e (.w j 0)).not]) ++
  (if a = 5 then [[(cell false H 1 2).not]] else []) ++ if 4 < b then [[occ.not]] else []

/-- `dune`: `B(H) ≥ 2`, and `O(H,s)`, `W(H,s)`, `W(s,b)`. -/
def duneC : List Clause :=
  let H : Nm := .w 0 5
  [cell true H 2 2] :: (List.range (T.F.K - 1)).flatMap fun i =>
    let a : Nm := .w (i + 1) 0
    [[T.out false H a 2], [T.out true H a 2], [cell true H 2 3, (T.out false a (.w (i + 1) 1) 2).not]]

/-- `dune`: the eligible starts. -/
def eligC : List Clause :=
  (List.range (T.F.K - 1)).flatMap fun i =>
    let a : Nm := .w (i + 1) 0
    let b : Nm := .w (i + 1) 1
    let g := elg (i + 1)
    [[(cell false a 1 3).not, g]] ++
    (T.F.names.flatMap fun u => if T.ok u a then [[(T.lt u a).not, T.out false u a 3, g]] else []) ++
    [[g.not, (T.out false a b 2).not]] ++
    (List.range (T.F.K - 1)).flatMap fun j => if i = j then [] else
      let v : Nm := .w (j + 1) 1
      let w : Nm := .w (j + 1) 2
      [[g.not, (T.eq b (.w (j + 1) 0)).not], [g.not, (T.lt b v).not, (sg b v w).not]] ++
      if j < i then [[g.not, (elg (j + 1)).not, T.lt v b]] else []

/-- `chronology`, `i < j`. -/
def lateC (i j : ℕ) : List Clause :=
  let r : ℕ → Nm := .w i
  let t : Nm := .w j 0
  let f : Nm := .w j 5
  [[(T.lt (r 2) t).not, sg (r 1) (r 2) t], [(T.lt (r 2) t).not, T.inc true (r 2) t 3],
    [(T.inc false (r 2) (r 3) 3).not, (T.lt (r 3) t).not, sg (r 2) (r 3) t], [(T.inc false (r 2) (r 3) 3).not, (T.lt (r 3) t).not, T.inc true (r 3) t 4]] ++
  [1, 2, 3].map fun h =>
    [(T.inc true (r 0) t 3).not, (T.lt t (r 5)).not, (T.lt (r 5) f).not, (cell true f 1 h).not, cell true (r 5) 1 (h + 1)]

/-- `chronology`, the end `e` of path `i` before the start `t` of path `j`. -/
def beforeC (i j : ℕ) : List Clause :=
  let H : Nm := .w 0 5
  let e : Nm := .w i 5
  let t : Nm := .w j 0
  let low := cell true e 2 2
  let l := (T.lt e t).not
  let c := cell false t 2 2
  if T.ok e t then
    [[l, c, low], [l, low, sg H e t], [l, c, cell true H 2 3]] ++
    ((List.range T.F.K).flatMap fun k => if k ≤ j then [] else
      let w : Nm := .w k 0
      [[l, low, cell true e 1 3], [l, low, cell false w 1 3], [l, low, (T.out false t w 3).not]] ++
      (List.range T.F.K).flatMap fun m => if m ≤ k then [] else [[l, low, sg t w (.w m 0)]]) ++
    (List.range T.F.K).flatMap fun k => if k = 0 ∨ k = i ∨ k = j then [] else
      let w : Nm := .w k 5
      if T.ok e w && T.ok w t then
        [[(T.lt e w).not, (T.lt w t).not, c, cell true e 1 3], [(T.lt e w).not, (T.lt w t).not, c, sg H e w]] ++
        (List.range T.F.K).flatMap fun m => if m = 0 ∨ m = k ∨ m = j ∨ m = i then [] else
          let h : Nm := .w m 5
          if T.ok w h && T.ok h t then [[(T.lt e w).not, (T.lt w h).not, (T.lt h t).not, c, sg e w h]] else []
      else []
  else []

/-- `chronology` -/
def chronC : List Clause :=
  (List.range T.F.K).flatMap fun i => if i = 0 then [] else (List.range T.F.K).flatMap fun j => if j = 0 ∨ i = j then [] else
    (if i < j then T.lateC i j else []) ++ T.beforeC i j

/-- `autosort` for the side `d`. -/
def sortC (d : Bool) : List Clause :=
  let v : ℕ → Nm := tip d
  let w : ℕ → Nm := fun i => .w i (if d then 4 else 1)
  let c : ℕ → Nm := fun i => .w i (if d then 3 else 2)
  (List.range T.F.K).flatMap fun i =>
    [[(cell d (v i) 1 3).not, srt d i]] ++
    (T.F.names.flatMap fun j => if T.ok' d j (v i) then [[(T.lt' d j (v i)).not, T.rnk (!d) false (v i) j 3, srt d i]] else []) ++
    [[(srt d i).not, (T.rnk (!d) false (w i) (v i) 2).not]] ++
    (List.range T.F.K).flatMap fun j => if i = j then [] else
      [[(srt d i).not, (srt d j).not, (T.lt (v i) (v j)).not, T.lt (w i) (w j)], [(srt d i).not, (T.eq (w i) (v j)).not]] ++
      if T.ok' d (w i) (w j) then [[(srt d i).not, (T.lt' d (w i) (w j)).not, (sg (w i) (w j) (c j)).not]] else []

/-- `ledges` -/
def ledge2C : List Clause :=
  let H : Nm := .w 0 5
  let capL := (cell false H 2 2).not
  let capR := (cell true .p 2 2).not
  (List.range T.F.K).flatMap fun i => if i = 0 then [] else
    let r : ℕ → Nm := .w i
    ((List.range T.F.K).flatMap fun j => if j = 0 ∨ i = j then [] else
      let q : Nm := .w j 4
      let u : Nm := .w j 1
      (if T.ok (r 4) q then [[capR, (T.lt (r 4) q).not, (T.out false q (.w j 5) 4).not, T.out true q .p 3, sg (r 4) q .p]] else []) ++
      if T.ok u (r 1) then [[capL, (T.lt u (r 1)).not, (T.inc false (.w j 0) u 4).not, T.inc true H u 3, sg H u (r 1)]] else []) ++
    [[capR, T.out true (r 0) .p 3, T.out true (r 4) .p 3, (T.inc false (r 3) (r 4) 3).not],
      [capL, T.inc true H (r 5) 3, T.inc true H (r 1) 3, (T.out false (r 1) (r 2) 3).not]]

/-- `sand`, all rows: a low end `f` before the end `e` of path `i` forbids `I(a,t) ≥ 3` at a later start `t`. -/
def lowEndC (i : ℕ) : List Clause :=
  let e : Nm := .w i 5
  (List.range T.F.K).flatMap fun j => if j ≤ i then [] else
    let t : Nm := .w j 0
    let h := (T.inc true (.w i 0) t 3).not
    [[(T.eq e .p).not, h]] ++ (List.range T.F.K).flatMap fun r => if r = 0 ∨ r = i then [] else
      let f : Nm := .w r 5
      if T.ok f e then
        [[(tag true f (1, 1)).not, (T.lt f e).not, (T.lt t e).not, h],
          [(tag true f (2, 1)).not, tag true e (1, 1), (T.lt f e).not, (T.lt t e).not, h]] else []

/-- `sand`, the row L, for the path `i > 1`: separation at the second isolated cup, path 1. -/
def sandL (i : ℕ) : List Clause :=
  let z : Nm := .w 1 5
  let q : ℕ → Nm := .w i
  [[(tag false (q 0) (2, 1)).not]] ++
  ([0, 1, 2, 3, 4].flatMap fun j => [[sg (.w 0 5) (.w 1 j) z]] ++ [0, 1, 2, 3, 4, 5].map fun u => [(sg (.w 1 j) z (q u)).not]) ++
  T.sepC false 1 i

/-- `sand`, the row R, for the path `i < K - 1`: the corner at the start `U = w (K-1) 0` of the last path. -/
def sandR (i : ℕ) : List Clause :=
  let U : Nm := .w (T.F.K - 1) 0
  let q : ℕ → Nm := .w i
  let H : Nm := .w 0 5
  let e := q 5
  [[T.out false e U 2], [T.out false (q 3) (q 4) 3]] ++
  ([0, 1, 2, 3, 4, 5].flatMap fun v => [[sg H (q v) U]] ++ [1, 2, 3, 4, 5].map fun j => [(sg (q v) U (.w (T.F.K - 1) j)).not]) ++
  (List.range (T.F.K - 1)).flatMap fun t => if t = 0 then [] else
    let v : Nm := .w t 0
    let h := (T.inc true H v 3).not
    let o := (T.out true e U 3).not
    [[(tag true e (2, 1)).not, (T.lt e v).not], [h, o, T.lt e v], [h, o, sg H e v], [h, o, sg e v U]]

/-- `sand`, the row C, for the path `i`: the chord from the start `y` of path 1 to `p`; `a` is `countL`. -/
def sandU (a i : ℕ) : List Clause :=
  let x : Nm := .w 0 0
  let y : Nm := .w 1 0
  let q : ℕ → Nm := .w i
  ([0, 1, 2, 3, 4, 5].flatMap fun u => if q u = y then [] else [[(T.lt y (q u)).not, (T.lt (q u) .p).not, sg y (q u) .p]]) ++
  if 1 < i then
    [[(T.inc true y (q 0) 3).not], [(tag false (q 0) (2, 1)).not]] ++
    (T.F.types.flatMap fun h => [[(tag false x h).not, (tag false (q 0) h).not]] ++
      if a = 2 then [[(tag false (.w 2 0) h).not, tag false (q 0) h]] else []) ++
    if a = 2 then (List.range T.F.K).flatMap fun j => if j ≤ i then [] else [[T.inc true (q 0) (.w j 0) 3]] else []
  else []

end Tab

/-- The rows L, R, C. -/
inductive Br
  | L | R | C
  deriving DecidableEq, Repr

/-- A row of sand.cpp. -/
structure SandKey where
  a : ℕ
  b : ℕ
  br : Br
  deriving DecidableEq, Repr

/-- The frame of sand.cpp. -/
def sandFrame (k : SandKey) : Frame where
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
  forced := Frame.forcePaths (k.a + k.b + 2) true ++ (((List.range (k.a + k.b + 1)).map fun i => (.w 0 5, .w (i + 1) 0)) ++
    match k.br with
    | .L => [(.w 1 5, .w 2 0)]
    | .R => (List.range (k.a + k.b)).map fun i => (.w (i + 1) 5, .w (k.a + k.b + 1) 0)
    | .C => [])
  grp := fun
    | .w j i => if j = 0 ∧ (i = 0 ∨ i = 5) then 0 else j + 1
    | _ => 0
  loc := true

/-- `sand` -/
def sandAll (T : Tab) (k : SandKey) : List Clause :=
  (match k.br with
    | .L => (List.range T.F.K).flatMap fun i => if i ≤ 1 then [] else T.sandL i
    | .R => [[T.eq (.w (T.F.K - 1) 5) .p], [cell false (.w (T.F.K - 1) 0) 2 2]] ++ T.shoreC true ++ Tab.no11C true ((List.range (T.F.K - 1)).map (· + 1)) ++
        (List.range (T.F.K - 1)).flatMap fun i => if i = 0 then [] else T.sandR i
    | .C => (T.F.types.map fun h => [(tag false (.w 0 0) h).not, tag false (.w 1 0) h]) ++
        (List.range T.F.K).flatMap fun i => if i = 0 then [] else T.sandU k.a i) ++
  (List.range T.F.K).flatMap fun i => if i = 0 then [] else T.lowEndC i

/-- The clauses of sand.cpp other than the general ones. -/
def sandOwn (T : Tab) (k : SandKey) : List Clause :=
  T.endC ++ T.priceC false k.a ++ T.priceC true k.b ++ T.lowC ++ T.pathC ++ Tab.no11C false (List.range T.F.K) ++ Tab.no11C true [0] ++
  T.cornerC ++ T.underC (T.F.K - 1) .p ++ T.sharpC k.a k.b ++
  T.outerC false ++ T.duneC ++
  ((List.range (T.F.K - 1)).flatMap fun i => (List.range (T.F.K - 1)).flatMap fun j => T.digitC false (j + 1) (i + 1)) ++
  ((List.range (T.F.K - 1)).flatMap fun i => T.sepC false 0 (i + 1) ++ T.deepC false 0 (i + 1)) ++ T.eligC ++ T.edgeC ++
  ([false, true].flatMap fun d => (List.range T.F.K).flatMap fun i => (List.range T.F.K).flatMap fun j => if i = j then [] else T.transC d i j) ++
  T.chronC ++ ((List.range (T.F.K - 2)).flatMap fun i => T.predC (i + 2)) ++ T.sortC false ++ T.sortC true ++ T.ledge2C ++ sandAll T k

/-- **The formula of a row of sand.cpp.** -/
def sandFormula (k : SandKey) : List Clause := sandOwn (sandFrame k).tab k ++ (sandFrame k).tab.general

/-- The ledger keys of sand.cpp. -/
def sandKeys : List (String × SandKey) := [
  ("sand L25641217", ⟨2, 5, .L⟩), ("sand L25673985", ⟨2, 5, .R⟩), ("sand L2568449", ⟨2, 5, .C⟩), ("sand L26641217", ⟨2, 6, .L⟩),
  ("sand L2668449", ⟨2, 6, .C⟩), ("sand L35673985", ⟨3, 5, .R⟩), ("sand L36641217", ⟨3, 6, .L⟩), ("sand L3668449", ⟨3, 6, .C⟩),
  ("sand L45673985", ⟨4, 5, .R⟩), ("sand L46641217", ⟨4, 6, .L⟩), ("sand L55673985", ⟨5, 5, .R⟩), ("sand L56641217", ⟨5, 6, .L⟩)]

end Heptagon.Cover21.Base
