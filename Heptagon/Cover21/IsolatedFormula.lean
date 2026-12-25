/-
Copyright (c) 2026 Wilhelm Klopp. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AI systems (Claude, by Anthropic), directed by Wilhelm Klopp
-/
module

public import Heptagon.Cover21.BaseFormula
public import Heptagon.Cover21.Interface

/-!
# The clauses of isolated.py, with named variables

After "Twenty-one points meet every six-cup, and ES(7) at most 66" (hexagonmath.org/2612.07818); check/details/isolated.md.

`isolated.py` is called as `isolated d kind a b mode`: `Key`. Points are the names `Nm` of BaseFormula.lean: `w j i` is point `i` of path `j` (the program's
arcs[j][i]), so `w 0 0` = x, `w 0 5` = H, `w (K-1) 0` = Y; `ex 0`, `ex 1` are the program's y, yp (kind 4), `old 0 i` the program's X0, …, X5 (bit 1073741824). There is no name p: `last j`
says that the end of path `j` is the last one.

* `V`: the variables: those of the base (`V.b`), five-point caps (`cap5`, the program's `path(i,j,k,-1,5)`), `last`, and propositional formulas. The program's `both(a,b)` and
  `some(l)` create a variable; here it is named by the formula itself (`both`, `any`), and `defL` lists its defining clauses. So the meaning needs no choice.
* `Ctx`: a key with the table of the known comparisons. `inc true`, `inc false`, `out true`, `out false` are the program's I, R, O, W; false on an edge that is known
  to be reversed. `pin`, `tag`, `sig`, `lt` as there; `ok i j` is `lt[i][j]!=-1`, `kn i j` is `lt[i][j]==1`.
* The groups have the names of the bits: `b12` = bit 4096 and so on. Bits 1, 2, 4, 8, 16, 32, 128, 256 are set in all rows, 64 and 512 in none; bits 10, 11, 32, 33 omit clauses.

Two parts of the source are not written down, because no row uses them: the branches `if mode&1073741824` inside the bits 2147483648 and 34359738368
(`keys_apart` in Isolated.lean). Constants stay in the clauses here; the program's `add` drops false literals and true clauses.
-/

set_option linter.constructorNameAsVariable false

@[expose] public section

namespace Heptagon.Cover21.Isolated

open Heptagon.Cnf
open Base (Nm Tab Frame isF col)

/-! ### Variables -/

inductive V
  | b (x : Base.Var)
  /-- a cap with five points starts at `i` and has the last edge `j, k` -/
  | cap5 (i j k : Nm)
  /-- the end of path `j` is the last end -/
  | last (j : ℕ)
  | tt
  | no (a : V)
  | and (a b : V)
  /-- the program's `some`; the list is `cons a (cons b … nil)` -/
  | any (l : V)
  | nil
  | cons (a l : V)
  deriving DecidableEq, Repr

abbrev L := Lit V
abbrev Clause := List L

def enc : L → V
  | .tt => .tt
  | .ff => .no .tt
  | .pos x => x
  | .neg x => .no x

def dec : V → L
  | .tt => .tt
  | .no a => (dec a).not
  | x => .pos x

/-- `both(a,b)`. -/
def both (a b : L) : L := .pos (.and (enc a) (enc b))

def enl : List L → V
  | [] => .nil
  | a :: l => .cons (enc a) (enl l)

/-- `some(l)`. -/
def any (l : List L) : L := .pos (.any (enl l))

def V.list : V → List L
  | .cons a l => dec a :: l.list
  | _ => []

/-- The defining clauses of a variable, and of all variables in it. -/
def V.defs : V → List Clause
  | .no a => a.defs
  | .and a d => [[.neg (.and a d), dec a], [.neg (.and a d), dec d], [(dec a).not, (dec d).not, .pos (.and a d)]] ++ a.defs ++ d.defs
  | .any l => [.neg (.any l) :: l.list] ++ l.list.map (fun a => [a.not, .pos (.any l)]) ++ l.defs
  | .cons a l => a.defs ++ l.defs
  | _ => []

def defL : L → List Clause
  | .pos x => x.defs
  | .neg x => x.defs
  | _ => []

/-- A literal of the base. -/
def up : Lit Base.Var → L
  | .tt => .tt
  | .ff => .ff
  | .pos x => .pos (.b x)
  | .neg x => .neg (.b x)

/-! ### Rows -/

/-- `isolated det kind a b mode`; kind 0 is `none`, 1 to 4 are L, R, C, E. -/
structure Key where
  det : ℕ
  alt : Option Alt
  a : ℕ
  b : ℕ
  mode : ℕ
  deriving DecidableEq, Repr

namespace Key
variable (k : Key)

def K : ℕ := k.a + k.b + 2

/-- `mode & (1<<n)` -/
def on (n : ℕ) : Bool := k.mode.testBit n

/-- "assert (kind==0 and K<=7)or(det==1 and kind in(1,2,3,4)and K>=8)": kind 1 and so on -/
def is (m : Alt) : Bool := k.alt = some m

def pathNames : List Nm := Frame.pathNames k.K true

def names : List Nm :=
  k.pathNames ++ (if k.is .E then [.ex 0, .ex 1] else []) ++ if k.on 30 then (List.range 6).map (.old 0) else []

/-- `rows`: consecutive entries, the rest by transitivity. -/
def forced : List (Nm × Nm) :=
  ((List.range k.K).flatMap fun j => (List.range 5).map fun i => (.w j i, .w j (i + 1))) ++
  ((List.range (k.K - 1)).map fun j => (.w j 0, .w (j + 1) 0)) ++
  ((List.range (k.K - 1)).map fun j => (.w 0 5, .w (j + 1) 0)) ++
  (if k.is .L then (List.range (k.K - 2)).map fun j => (.w 1 5, .w (j + 2) 0) else []) ++
  (if k.is .R then (List.range (k.K - 2)).map fun j => (.w (j + 1) 5, .w (k.K - 1) 0) else []) ++
  (if k.is .E then [(.w 0 5, .ex 0), (.ex 0, .ex 1)] else []) ++
  (if k.on 30 then ((List.range 5).map fun i => (.old 0 i, .old 0 (i + 1))) ++ [(.w 0 5, .old 0 0)] else []) ++
  if k.det = 2 then (List.range (k.K - 1)).map fun j => (.w j 5, .w (k.K - 1) 0) else []

/-- `bit`: the number of the group plus one, 0 for no group. -/
def grp : Nm → ℕ
  | .w j i => if k.on 11 && (i == 0 || i == 5) && (j == 0 || (k.det == 2 && j + 1 == k.K)) then 0 else j + 1
  | .old _ _ => k.K + 4
  | _ => 0

/-- Marked: the selected starts and ends. -/
def frame : Frame where
  K := k.K
  types := Base.six
  names := k.names
  st := fun
    | .w _ 0 => true
    | _ => false
  en := fun
    | .w _ 5 => true
    | _ => false
  forced := k.forced
  grp := k.grp
  loc := true

end Key

/-- A row with the table of the known comparisons. -/
structure Ctx where
  k : Key
  T : Tab

def Key.ctx (k : Key) : Ctx := ⟨k, k.frame.tab⟩

/-- `codes` -/
abbrev codes : List (ℕ × ℕ) := Base.six

namespace Ctx

variable (c : Ctx)

/-! ### Literals -/

def K : ℕ := c.k.K
def N : List Nm := c.k.names
/-- `live`: without the last name X5. -/
def live : List Nm := c.N.filter (· != .old 0 5)
def lt (i j : Nm) : L := up (c.T.lt i j)
def kn (i j : Nm) : Bool := c.T.kn i j
def ok (i j : Nm) : Bool := c.T.ok i j
/-- `I` (`true`), `R` (`false`) -/
def inc (u : Bool) (i j : Nm) (r : ℕ) : L := if c.ok i j then up (c.T.inc u i j r) else .ff
/-- `O` (`true`), `W` (`false`) -/
def out (u : Bool) (i j : Nm) (r : ℕ) : L := if c.ok i j then up (c.T.out u i j r) else .ff
abbrev I := c.inc true
abbrev R := c.inc false
abbrev O := c.out true
abbrev W := c.out false

end Ctx

def sig (i j k : Nm) : L := up (Base.sg i j k)
def pin (r : Bool) (v : Nm) (c d : ℕ) : L := up (Base.cell r v c d)
def tag (r : Bool) (v : Nm) (t : ℕ × ℕ) : L := up (Base.tag r v t)
def six6 (i k : Nm) : L := .pos (.b (.sixTo i k))
def span4 (u : Bool) (i k : Nm) : L := .pos (.b (.fourTo u i k))
def path4 (u : Bool) (i j k : Nm) : L := .pos (.b (.four u i j k))
def path5 (u : Bool) (i j k : Nm) : L := if u then .pos (.b (.five i j k)) else .pos (.cap5 i j k)
def last (j : ℕ) : L := .pos (.last j)
/-- `t` or `-t` -/
def cl (u : Bool) (l : L) : L := if u then l else l.not

abbrev x : Nm := .w 0 0
abbrev H : Nm := .w 0 5
/-- start and end of path `j` -/
abbrev S (j : ℕ) : Nm := .w j 0
abbrev E (j : ℕ) : Nm := .w j 5
/-- the start, or the end for `r`, of path `j` -/
def tip (r : Bool) (j : ℕ) : Nm := .w j (if r then 5 else 0)
/-- the numbers from `a` to `b - 1` -/
def rg (a b : ℕ) : List ℕ := (List.range b).filter (a ≤ ·)

namespace Ctx

variable (c : Ctx)

/-! ### General clauses: order, ranks, chains, ties -/

def orderC (i k : Nm) : List Clause :=
  [[(c.lt i k).not, (c.lt k i).not]] ++ if c.ok i k then c.N.map fun t => [(c.lt i k).not, c.lt i t, c.lt t k] else []

def rankC (i j : Nm) : List Clause :=
  [true, false].flatMap fun u =>
    ([2, 3, 4, 5].flatMap fun r => [[(c.inc u i j r).not, c.inc u i j (r - 1)], [(c.out u i j r).not, c.out u i j (r - 1)]]) ++
    [2, 3, 4, 5].flatMap fun r => if r < Base.top u then [[(c.inc u i j r).not, (c.out u i j (Base.top u + 1 - r)).not]] else []

/-- One turn `i, j, k`. -/
def turnC (i j k : Nm) : List Clause :=
  let e := (c.lt i j).not
  let d := (c.lt j k).not
  let t := sig i j k
  ([true, false].flatMap fun u =>
    let b := cl u t
    ([1, 2, 3, 4, 5].flatMap fun z => if z < Base.top u then
      [[b.not, (c.inc u i j z).not, d, c.inc u j k (z + 1)], [b.not, (c.out u j k z).not, e, c.out u i j (z + 1)],
        [b.not, (c.inc u i j z).not, d, c.inc u i k z], [b, (c.inc u i k z).not, e, d, c.inc u i j z],
        [b.not, (c.out u j k z).not, e, c.out u i k z], [b, (c.out u i k z).not, e, d, c.out u j k z]] else []) ++
    [[(path4 u i j k).not, span4 u i k], [(path4 u i j k).not, c.inc u j k 3], [(path5 u i j k).not, (span4 (!u) i k).not]]) ++
  [[e, d, (six6 i k).not, t], [(path5 true i j k).not, c.I j k 4]]

/-- Two turns `i, j, k, l`. -/
def packC (i j k l : Nm) : List Clause :=
  let e := (c.lt i j).not
  let d := (c.lt j k).not
  let u := (c.lt k l).not
  let t := sig i j k
  let q := sig j k l
  let y := sig i j l
  let w := sig i k l
  ([true, false].flatMap fun s =>
    [[e, d, u, (cl s t).not, cl s y, (cl s w).not], [e, d, u, (cl s t).not, cl s w, (cl s q).not],
      [e, d, u, (cl s t).not, (cl s q).not, path4 s i k l], [(path4 s i j k).not, u, (cl s q).not, path5 s i k l]]) ++
  [[(path5 true i j k).not, u, q.not, six6 i l]]

/-- Number of groups. -/
def groups (l : List Nm) : ℕ := ((l.map c.k.grp).filter (· != 0)).eraseDups.length

def inner : Nm → Bool
  | .w _ i => i != 0 && i != 5
  | _ => true

def chainC (i j : Nm) : List Clause :=
  if c.ok i j then c.N.flatMap fun k => if c.ok j k && c.ok i k then
    if c.k.on 33 && (2 < c.groups [i, j, k] : Bool) && inner i && inner j && inner k then [] else
    c.turnC i j k ++ c.N.flatMap fun l => if c.ok k l && c.ok i l && c.ok j l then
      if c.k.on 10 && (2 < c.groups [i, j, k, l] : Bool) then [] else c.packC i j k l else []
    else [] else []

/-- `same(A,B)` -/
def same (i j : Nm) (A B : L) : List Clause := [[c.lt i j, c.lt j i, A.not, B], [c.lt i j, c.lt j i, A, B.not]]

def tieC (i j : Nm) : List Clause :=
  if i.code < j.code ∧ c.kn i j = false ∧ c.kn j i = false then
    (c.N.flatMap fun k =>
      ([true, false].flatMap fun u => [2, 3, 4, 5].flatMap fun z =>
        c.same i j (c.inc u i k z) (c.inc u j k z) ++ c.same i j (c.inc u k i z) (c.inc u k j z) ++
        c.same i j (c.out u i k z) (c.out u j k z) ++ c.same i j (c.out u k i z) (c.out u k j z)) ++
      if k = i ∨ k = j then [] else c.N.flatMap fun l => if k.code < l.code ∧ l ≠ i ∧ l ≠ j then
        if c.k.on 32 && (2 < c.groups [i, j, k, l] : Bool) then [] else c.same i j (sig i k l) (sig j k l) else []) ++
    [false, true].flatMap fun r => [1, 2, 3, 4, 5].flatMap fun a => [1, 2, 3, 4].flatMap fun d => c.same i j (pin r i a d) (pin r j a d)
  else []

/-! ### Diagrams and tags -/

/-- `if mode&256`: one edge. `rev = r`; `x, y` and `c0, d0` as there. -/
def youngC (r : Bool) (i j : Nm) : List Clause :=
  let x := if r then j else i
  let y := if r then i else j
  let c0 := if r then c.O else c.I
  let d0 := if r then c.W else c.R
  if c.ok i j then
    (if (if r then c.T.F.en y else c.T.F.st y) then [[(c.lt i j).not, (pin r x 4 3).not]] else []) ++
    ([1, 2, 3, 4, 5].flatMap fun a => [[(c0 i j (a + 1)).not, pin r x a 1]] ++ [1, 2, 3, 4].flatMap fun d =>
      [[(c0 i j a).not, (d0 i j d).not, pin r y a d], [(c.lt i j).not, (pin r x a d).not, c0 i j (a + 1), d0 i j (d + 1)]]) ++
    [1, 2, 3, 4].map fun d => [(d0 i j (d + 1)).not, pin r x 1 d]
  else []

def pinC (i : Nm) : List Clause :=
  ([false, true].flatMap fun r => [1, 2, 3, 4, 5].flatMap fun a => [1, 2, 3, 4].flatMap fun d =>
    (if 1 < a then [[(pin r i a d).not, pin r i (a - 1) d]] else []) ++ if 1 < d then [[(pin r i a d).not, pin r i a (d - 1)]] else []) ++
  ([1, 2, 3, 4, 5].flatMap fun a => [1, 2, 3, 4].map fun d => [(pin false i a d).not, (pin true i (6 - a) (5 - d)).not]) ++
  [false, true].flatMap fun r => codes.flatMap fun t =>
    [[(tag r i t).not, pin r i 1 t.1], [(tag r i t).not, (pin r i 1 (t.1 + 1)).not], [(tag r i t).not, pin r i 2 t.2],
      [(tag r i t).not, (pin r i 2 (t.2 + 1)).not]]

/-! ### The paths -/

/-- One path: `for arc in arcs`, starts and ends, diagrams at its endpoints. -/
def arcC (j : ℕ) : List Clause :=
  ((List.range 6).flatMap fun a => (List.range 6).flatMap fun b => if a < b then
    [[c.I (.w j a) (.w j b) (a + 1)], [c.O (.w j a) (.w j b) (6 - b)]] ++
      (List.range 6).flatMap fun d => if b < d then [[sig (.w j a) (.w j b) (.w j d)]] else [] else []) ++
  [[six6 (S j) (E j)]] ++
  (c.N.flatMap fun i => [[(c.lt i (S j)).not, c.W i (S j) 2], [(c.lt (E j) i).not, c.R (E j) i 2]]) ++
  [[(pin false (S j) 1 4).not], [(pin true (E j) 1 4).not], [pin true (S j) 5 1], [pin false (E j) 5 1]]

/-- The corners. -/
def cornerC : List Clause :=
  let Y := S (c.K - 1)
  c.live.flatMap fun i =>
    (if c.kn i H then c.live.flatMap fun j => if c.kn H j then [[(sig i H j).not]] else [] else []) ++
    if c.k.det = 2 then
      (if c.kn i Y then c.live.flatMap fun j => if c.kn Y j then [[(sig i Y j).not]] else [] else []) ++
      if c.kn H i && c.kn i Y then [[sig H i Y]] else []
    else []

/-- `last` -/
def lastC : List Clause :=
  [(List.range c.K).map last] ++ (List.range c.K).flatMap fun m => c.live.flatMap fun i => if i = E m then [] else
    [[(last m).not, c.lt i (E m)]] ++ if c.k.det = 1 ∧ m ≠ 0 ∧ c.kn H i then [[(last m).not, sig H i (E m)]] else []

/-- `for one,two in combinations(arcs,2)`, bits 128 and 8, and the end points. -/
def pairC (i j : ℕ) : List Clause :=
  let v : ℕ → Nm := .w i
  let u : ℕ → Nm := .w j
  let s := v 0
  let e := v 5
  let t := u 0
  let f := u 5
  [[c.lt e f, c.lt f e]] ++
  ([1, 2, 3, 4, 5].flatMap fun k =>
    [if k < 5 then [(c.lt t e).not, (c.I s t k).not, (c.O e f (5 - k)).not] else [(c.lt t e).not, (c.I s t k).not, (c.lt e f).not],
      [(c.lt t e).not, (c.I s t k).not, (c.O f e (6 - k)).not]]) ++
  ([1, 2, 3, 4].flatMap fun r =>
    [[c.lt (v r) (u r), c.lt (u r) (v r), (sig (v (r - 1)) (v r) (u (r + 1))).not, (sig (u (r - 1)) (u r) (v (r + 1))).not],
      [c.lt (v r) (u r), c.lt (u r) (v r), c.lt (v (r + 1)) (u (r + 1)), c.lt (u (r + 1)) (v (r + 1))],
      [c.lt (v r) (u r), c.lt (u r) (v r), c.lt (v (r - 1)) (u (r - 1)), c.lt (u (r - 1)) (v (r - 1))]]) ++
  [[(c.R s (v 1) 4).not, (c.R t (u 1) 4).not, c.lt (v 1) (u 1)],
    [(c.W (v 4) e 4).not, (c.W (u 4) f 4).not, (c.lt e f).not, c.lt (v 4) (u 4)],
    [(c.W (v 4) e 4).not, (c.W (u 4) f 4).not, (c.lt f e).not, c.lt (u 4) (v 4)]]

/-! ### Labels -/

/-- `seen` -/
def seen (r : Bool) (t : ℕ × ℕ) : L := any ((List.range c.K).map fun j => tag r (tip r j) t)

/-- `for r,points,nlabels in ...` -/
def countC (r : Bool) (n : ℕ) : List Clause :=
  ((List.range c.K).flatMap fun j => [codes.map (tag r (tip r j))] ++ if r = false ∨ c.k.det = 2 then [[(tag r (tip r j) (1, 1)).not]] else []) ++
  (codes.flatMap fun t => defL (c.seen r t)) ++
  (codes.flatMap fun t => (List.range c.K).flatMap fun u => (List.range c.K).flatMap fun v => if u = v then [] else
    [[(tag r (tip r u) t).not, (tag r (tip r v) t).not, (c.lt (tip r u) (tip r v)).not,
      if r then c.O (tip r u) (tip r v) 3 else c.I (tip r u) (tip r v) 3]]) ++
  ((codes.sublistsLen (n + 1)).map fun s => s.map fun t => (c.seen r t).not) ++
  (codes.sublistsLen (6 - n + 1)).map fun s => s.map (c.seen r)

/-- The two repetitions. -/
def repC : List Clause :=
  codes.flatMap fun t => [(tag false x t).not :: (rg 1 c.K).map fun j => tag false (S j) t] ++
    (List.range c.K).map fun m => [(last m).not, (tag true (E m) t).not] ++ ((List.range c.K).filter (· != m)).map fun j => tag true (E j) t

/-- The clauses of all rows. -/
def base : List Clause :=
  (c.N.flatMap fun i => pinC i ++ c.N.flatMap fun j => if i = j then [] else
    c.orderC i j ++ c.rankC i j ++ c.chainC i j ++ c.tieC i j ++ c.youngC false i j ++ c.youngC true i j) ++
  (List.range c.K).flatMap c.arcC ++ c.cornerC ++ c.lastC ++
  ((List.range c.K).flatMap fun i => (List.range c.K).flatMap fun j => if i < j then c.pairC i j else []) ++
  c.countC false c.k.a ++ c.countC true c.k.b ++ c.repC

/-! ### Bit 4096 -/

/-- The six points of path `j`. -/
def b12arc (j : ℕ) : List Clause :=
  let s := S j
  let b := Nm.w j 1
  let z := Nm.w j 4
  let e := E j
  let Y := S (c.K - 1)
  (if j = 0 then [] else
    [[c.R H s 2], [c.R b (.w j 2) 3]] ++
    (c.N.flatMap fun w => if w = H ∨ w = s then [] else [[(c.lt H w).not, (c.lt w s).not, pin false s 1 3, sig H w s]]) ++
    (rg 1 c.K).map fun f => [(tag false s (2, 1)).not, (c.lt (E f) s).not]) ++
  (if c.k.det = 2 ∧ j ≠ c.K - 1 then
    [[c.W (.w j 3) z 3]] ++
    (c.N.flatMap fun w => if w = Y ∨ w = e then [] else [[(c.lt e w).not, (c.lt w Y).not, pin true e 1 3, sig e w Y]]) ++
    (List.range (c.K - 1)).map fun t => [(tag true e (2, 1)).not, (c.lt e (S t)).not]
  else []) ++
  (List.range c.K).flatMap fun i => if i = j then [] else
    let t := S i
    let u := Nm.w i 1
    let f := E i
    let q := Nm.w i 4
    [[(c.R s b 4).not, c.lt b t, c.lt t b], [(c.W z e 4).not, c.lt z f, c.lt f z],
      [(c.R s b 4).not, (c.lt b u).not, (sig b u (.w i 2)).not], [(c.W z e 4).not, (c.lt q z).not, (sig (.w i 3) q z).not]]

def before (i : Nm) : L := .pos (.b (.before i))
def after (i : Nm) : L := .pos (.b (.after i))

def b12 : List Clause :=
  (List.range c.K).flatMap c.b12arc ++ [[pin true H 2 2]] ++ (if c.k.det = 2 then [[pin false (S (c.K - 1)) 2 2]] else []) ++
  c.N.flatMap fun i => ((List.range c.K).flatMap fun j => [[(c.lt (E j) i).not, before i], [(c.lt i (S j)).not, after i]]) ++
    c.N.flatMap fun j => [[(before i).not, (c.O i j 4).not, c.R i j 3], [(after i).not, (c.I j i 4).not, c.W j i 3]]

/-! ### Bit 8192: predecessor -/

/-- "if K>=9 and k==1 and kind in (1,3): continue" -/
def guarded (k : ℕ) : Bool := (9 ≤ c.K : Bool) && k == 1 && (c.k.is .L || c.k.is .C)

/-- the paths other than `k` -/
def others (k : ℕ) : List ℕ := (List.range c.K).filter (· != k)

/-- a start other than `x`, `s_k` with the label of `x` -/
def repX (k : ℕ) : L := any ((c.others k).flatMap fun j => if j = 0 then [] else codes.map fun t => both (tag false x t) (tag false (S j) t))
/-- `reps` -/
def repP (i k : ℕ) : L := any ((c.others i).flatMap fun j => if j = k then [] else codes.map fun t => both (tag true (E i) t) (tag true (E j) t))
def shared (r : Bool) (k : ℕ) : L := any ((c.others k).flatMap fun j => codes.map fun t => both (tag r (tip r k) t) (tag r (tip r j) t))

def predC (k : ℕ) : List Clause :=
  let skip := [last k, (c.repX k).not] ++ (c.others k).map fun i => both (last i) (c.repP i k).not
  let sh := fun r => c.shared r k
  defL (c.repX k) ++ ((c.others k).flatMap fun i => defL (both (last i) (c.repP i k).not)) ++ defL (sh false) ++ defL (sh true) ++
  [skip ++ [sh false] ++ (if c.K = 7 then [(sh true).not] else []), skip ++ [sh true] ++ if c.K = 7 then [(sh false).not] else []]

def b13 : List Clause := (rg 1 c.K).flatMap fun k => if c.guarded k then [] else c.predC k

/-! ### Bit 32768 -/

/-- The mixed calculation below the chord `u, E m` for the names `i`, `j`; `g` = further negated conditions. -/
def mixC (m : ℕ) (u i j : Nm) (g : Clause) : List Clause :=
  let l := [(last m).not, (c.I u i 3).not, (c.O j (E m) 3).not] ++ g
  [l ++ [c.lt j i], l ++ [sig u j i], l ++ [sig j i (E m)]]

def b15 : List Clause :=
  ((rg 1 c.K).flatMap fun t => c.live.flatMap fun v => if v = H ∨ v = S t then [] else
    [[(c.lt H v).not, (c.lt v (S t)).not, pin true H 2 3, sig H v (S t)]]) ++
  (rg 1 c.K).flatMap fun m =>
    let p := E m
    let at' := (last m).not
    (c.live.flatMap fun i => if i = H ∨ i = p ∨ c.kn H i = false then [] else
      (c.live.flatMap fun j => if j = H ∨ j = p ∨ j = i ∨ c.kn H j = false then [] else c.mixC m H i j []) ++
      [[at', (c.I H i 3).not, (c.O i p 3).not]] ++
      if i ∈ (List.range c.K).map E then [[at', c.O i p 3, (pin true p 2 2).not, pin true i 1 3]] else []) ++
    (rg 1 c.K).flatMap fun j =>
      [[at', (c.I H (S j) 3).not, pin false (S j) 2 2], [at', (c.I H (S j) 3).not, pin true p 2 2],
        [at', (pin true p 2 2).not, c.O (S j) p 3, c.O (.w j 4) p 3, (c.R (.w j 3) (.w j 4) 3).not]] ++
      (rg 1 c.K).flatMap fun i => if i = j then [] else
        [[at', (pin true p 2 2).not, (c.lt (.w j 4) (.w i 4)).not, c.O (.w i 4) p 3, (c.W (.w i 4) (E i) 4).not, sig (.w j 4) (.w i 4) p]]

/-! ### Bit 131072 -/

/-- "Direct label transitions" -/
def transC (r : Bool) (i j : Nm) : List Clause :=
  let a := if r then j else i
  let b := if r then i else j
  let f := if r then c.O else c.I
  [1, 2, 3].flatMap fun k => [[(c.lt i j).not, (pin r a 1 k).not, pin r b 1 (k + 1), f i j 2], [(f i j 2).not, (pin r a 2 k).not, pin r b 2 (k + 1), f i j 3]]

/-- A strict end before a strict start. -/
def lowC (i j : ℕ) : List Clause :=
  let s := S i
  let e := E j
  let l := (c.lt e s).not
  let A := pin false s 2 2
  let B := pin true e 2 2
  [[l, A, B], [l, (tag true e (1, 1)).not], [l, B, sig H e s], [l, A, (sig H e s).not], [l, A, pin true H 2 3]] ++
  ((rg 1 c.K).flatMap fun t => if t ≤ i then [] else
    [[l, B, pin true e 1 3], [l, B, pin false (S t) 1 3]] ++ (rg 1 c.K).flatMap fun u => if u ≤ t then [] else [[l, B, sig s (S t) (S u)]]) ++
  (rg 1 c.K).flatMap fun f => if f = j then [] else
    let g := [(c.lt e (E f)).not, (c.lt (E f) s).not]
    [g ++ [A, pin true e 1 3], g ++ [A, sig H e (E f)]] ++ (rg 1 c.K).flatMap fun h => if h = j ∨ h = f then [] else
      [[(c.lt e (E f)).not, (c.lt (E f) (E h)).not, (c.lt (E h) s).not, A, sig e (E f) (E h)]]

/-- "Source-label and target-label degree-one paths can only occur at protected positions." -/
def uniqueC (i : ℕ) : List Clause :=
  let e := E i
  let s := S i
  let a := codes.map fun l => both (tag false s l) (tag false x l)
  let b := (c.others i).flatMap fun j => codes.map fun l => both (both (last j) (tag true e l)) (tag true (E j) l)
  a.flatMap defL ++ b.flatMap defL ++ codes.flatMap fun t =>
    [[(tag true e t).not] ++ ((c.others i).map fun f => tag true (E f) t) ++ a,
      [(tag false s t).not] ++ ((c.others i).map fun u => tag false (S u) t) ++ [last i] ++ b]

def b17 : List Clause :=
  ([false, true].flatMap fun r => (List.range c.K).flatMap fun i => (List.range c.K).flatMap fun j => if i = j then [] else c.transC r (tip r i) (tip r j)) ++
  ((rg 1 c.K).flatMap fun i => (rg 1 c.K).flatMap fun j => c.lowC i j) ++
  if (8 ≤ c.K : Bool) && c.k.on 13 then (rg 1 c.K).flatMap fun i => if c.guarded i then [] else c.uniqueC i else []

/-! ### Bit 262144: separation -/

/-- The part for a later path `r` that the bit 67108864 repeats at the second isolated cup: `A` = path `h`, its end `z`. -/
def sepC (h j : ℕ) : List Clause :=
  let r : ℕ → Nm := .w j
  let g := (sig (.w h 4) (r 2) (r 3)).not
  [[sig (.w h 4) (r 2) (r 3), c.R (r 2) (r 3) 3]] ++
  ((List.range 5).flatMap fun a => [[(sig (.w h a) (r 0) (r 2)).not], [(sig (.w h a) (r 1) (r 2)).not]]) ++
  c.N.flatMap fun i => if i = E h ∨ i = r 5 ∨ c.ok (E h) i = false ∨ c.ok i (r 5) = false then [] else
    [[g, (c.lt (E h) i).not, (c.lt i (r 5)).not, sig (E h) i (r 5)]]

/-- "for z in live: if lt[H][z]==1" -/
def frontC (h : ℕ) : List Clause := c.live.flatMap fun z => if c.kn (E h) z then [[(sig (.w h 3) (.w h 4) z).not]] else []

def b18arc (j : ℕ) : List Clause :=
  let r : ℕ → Nm := .w j
  let e := r 5
  c.sepC 0 j ++ ((List.range 5).map fun a => [(sig (.w 0 a) (r 0) (r 1)).not]) ++
  ((rg 1 c.K).flatMap fun i => if i = j then [] else
    [[(c.lt (r 3) (S i)).not, (c.R (r 2) (r 3) 3).not, sig (r 2) (r 3) (S i)], [(c.lt (r 3) (S i)).not, (c.R (r 2) (r 3) 3).not, c.I (r 3) (S i) 4],
      [(c.lt (r 2) (S i)).not, sig (r 1) (r 2) (S i)], [(c.lt (r 2) (S i)).not, c.I (r 2) (S i) 3]]) ++
  (rg 1 c.K).flatMap fun f => if f = j ∨ c.ok (E f) e = false then [] else (rg 1 c.K).map fun t =>
    [(sig (.w 0 4) (r 2) (r 3)).not, (c.I H (S t) 3).not, (c.O (E f) e 3).not, (c.lt (S t) e).not, c.lt (E f) (S t)]

def b18 : List Clause :=
  c.frontC 0 ++
  (c.N.flatMap fun i => if c.ok H i then c.N.flatMap fun j => if c.ok i j && c.ok H j then
    [[(c.lt H i).not, (c.O i j 4).not, (sig (.w 0 4) i j).not]] else [] else []) ++
  (rg 1 c.K).flatMap c.b18arc

/-! ### The alternatives -/

/-- `if kind in (1,2)`: `middle` -/
def midC (z : Nm) : List Clause :=
  c.live.flatMap fun i => if c.kn H i && c.kn i z then
    [[sig H i z]] ++ c.live.flatMap fun j => if c.kn z j then [[(sig i z j).not]] else [] else []

/-- the program's `y` -/
def yy : Nm := if c.k.is .C then .w 1 0 else .ex 0

/-- `if kind==4` -/
def eC : List Clause :=
  let y := Nm.ex 0
  let y' := Nm.ex 1
  [[(c.lt (S 1) y).not], codes.tail.map (tag false y), [c.I y y' 3]] ++
  (codes.flatMap fun t => [[(tag false x t).not, (tag false y t).not], [(tag false y t).not, tag false y' t]]) ++
  ([y, y'].flatMap fun v => [[pin true v 5 1], [(pin false v 1 4).not]] ++
    c.N.flatMap fun i => [[(c.lt i v).not, c.W i v 2], [(c.lt i v).not, (pin false i 4 3).not]]) ++
  (List.range c.K).flatMap fun m => codes.map fun t => [(last m).not, (tag true H t).not, tag true (E m) t]

/-- `elif kind in (3,4)`: the chord y, p -/
def chordC : List Clause :=
  let y := c.yy
  (rg 1 c.K).flatMap fun m =>
    let p := E m
    c.live.flatMap fun i => if i = y ∨ i = p ∨ c.kn H i = false then [] else
      [[(last m).not, (c.lt y i).not, sig y i p], [(last m).not, (c.I y i 3).not, (c.O i p 3).not]] ++
      c.live.flatMap fun j => if j = i ∨ j = y ∨ j = p ∨ c.kn H j = false then [] else c.mixC m y i j [(c.lt y j).not]

def altC : List Clause :=
  (if c.k.is .L then c.midC (E 1) else []) ++ (if c.k.is .R then c.midC (S (c.K - 1)) else []) ++
  (if c.k.is .C then codes.map fun t => [(tag false x t).not, tag false (S 1) t] else []) ++ (if c.k.is .E then c.eC else []) ++
  if c.k.is .C || c.k.is .E then c.chordC else []

/-! ### Bit 67108864 -/

def moreY : L := any ((rg 1 c.K).flatMap fun j => codes.map fun t => both (both (tag false c.yy t) (tag false (S j) t)) (c.lt c.yy (S j)))
def moreP (m : ℕ) : L := any ((rg 1 c.K).flatMap fun j => if j = m then [] else codes.map fun t => both (tag true (E m) t) (tag true (E j) t))

/-- "Whenever p repeats on the strict side, both chord extremes in G are repeated." -/
def b26E (m : ℕ) : List Clause :=
  let y := c.yy
  let p := E m
  let g := [(last m).not, (c.moreP m).not]
  [g ++ [pin false y 2 2], g ++ [pin true p 2 2]] ++
  ((rg 1 c.K).flatMap fun j => [g ++ [(tag false (S j) (2, 1)).not], g ++ [(tag false (S j) (3, 1)).not, tag false y (2, 2)]]) ++
  (rg 1 c.K).flatMap fun j =>
    let e := E j
    [g ++ [(tag true e (1, 1)).not], g ++ [(tag true e (2, 1)).not], g ++ [(tag true e (3, 1)).not, tag true p (2, 2)]] ++
    (rg 1 c.K).flatMap fun i => [g ++ [(tag false (S i) (3, 1)).not, (c.lt e (S i)).not], g ++ [(tag true e (3, 1)).not, (c.lt e (S i)).not]]

def b26 : List Clause :=
  (if c.k.is .C || c.k.is .E then
    defL c.moreY ++ (rg 1 c.K).flatMap fun m => defL (c.moreP m) ++
      (if c.k.is .C then [[(last m).not, c.moreY.not, (c.moreP m).not]] else []) ++
      if c.k.is .E then [[(last m).not, c.moreY.not, (c.moreP m).not, c.lt c.yy (S 1)]] ++ c.b26E m else []
  else []) ++
  if c.k.is .L then c.frontC 1 ++ (rg 2 c.K).flatMap (c.sepC 1) else []

/-! ### Bit 134217728: eligible pairs -/

/-- `L` -/
def elL (j : ℕ) : L := any (pin false (S j) 1 3 :: (c.N.filter fun i => c.ok i (S j)).map fun i => both (c.lt i (S j)) (c.W i (S j) 3).not)
/-- `Rg` -/
def elR (j : ℕ) : L := any (pin true (E j) 1 3 :: (c.N.filter fun i => c.ok (E j) i).map fun i => both (c.lt (E j) i) (c.R (E j) i 3).not)

def b27 : List Clause :=
  ((List.range c.K).flatMap fun j =>
    let r : ℕ → Nm := .w j
    let l := (c.elL j).not
    let g := (c.elR j).not
    defL (c.elL j) ++ defL (c.elR j) ++
    [[l, (c.W (r 0) (r 1) 2).not], [g, (c.R (r 4) (r 5) 2).not], [l, (pin true (r 1) 5 1).not], [g, (pin false (r 4) 5 1).not]] ++
    (c.others j).flatMap fun i =>
      let t : ℕ → Nm := .w i
      [[l, c.lt (r 1) (t 0), c.lt (t 0) (r 1)], [g, c.lt (r 4) (t 5), c.lt (t 5) (r 4)], [l, (c.lt (r 1) (t 1)).not, (sig (r 1) (t 1) (t 2)).not],
        [g, (c.lt (t 4) (r 4)).not, (sig (t 3) (t 4) (r 4)).not]]) ++
  (List.range c.K).flatMap fun i => (List.range c.K).flatMap fun j =>
    (if i < j then [[(c.elL i).not, (c.elL j).not, c.lt (.w i 1) (.w j 1)]] else []) ++
    if i = j then [] else [[(c.elR i).not, (c.elR j).not, (c.lt (E i) (E j)).not, c.lt (.w i 4) (.w j 4)]]

/-! ### Bit 268435456 -/

/-- kind 1 -/
def b28L : List Clause :=
  let z := E 1
  [[(tag false (S 1) (2, 1)).not, tag false x (2, 1)]] ++
  (rg 2 c.K).flatMap fun j =>
    [[(tag false (S j) (2, 1)).not], [c.R z (S j) 2]] ++
    c.N.flatMap fun i => if i = S j ∨ i = z then [] else [[(c.lt z i).not, (c.lt i (S j)).not, pin false (S j) 1 3, sig z i (S j)]]

/-- kind 2, one interior path -/
def b28arc (j : ℕ) : List Clause :=
  let q : ℕ → Nm := .w (c.K - 1)
  let U := q 0
  let r : ℕ → Nm := .w j
  let s := r 0
  let e := r 5
  let g := sig (r 2) (r 3) (q 1)
  [[c.W e U 2], [c.W (r 3) (r 4) 3]] ++
  (c.N.flatMap fun i => if i = e ∨ i = U then [] else [[(c.lt e i).not, (c.lt i U).not, pin true e 1 3, sig e i U]]) ++
  ((rg 1 (c.K - 1)).map fun t => [(tag true e (2, 1)).not, (c.lt e (S t)).not]) ++
  ((rg 1 6).flatMap fun a => [[(sig (r 4) e (q a)).not], [(sig (r 3) e (q a)).not], [(sig (r 3) (r 4) (q a)).not]]) ++
  ((List.range 6).map fun i => [(sig (r i) (q 1) (q 2)).not]) ++
  [[g, c.W (r 2) (r 3) 3], [sig (.w 0 4) (r 2) (r 3), g]] ++
  ((rg 2 6).map fun a => [g.not, (sig (r 3) (q 1) (q a)).not]) ++
  (c.N.flatMap fun i => if i = s ∨ i = U then [] else [[g.not, (c.lt s i).not, (c.lt i U).not, sig s i U]]) ++
  ((rg 1 (c.K - 1)).flatMap fun f =>
    [[(c.lt (E f) (r 2)).not, (c.W (r 2) (r 3) 3).not, sig (E f) (r 2) (r 3)], [(c.lt (E f) (r 2)).not, (c.W (r 2) (r 3) 3).not, c.O (E f) (r 2) 4],
      [(c.lt (E f) (r 3)).not, sig (E f) (r 3) (r 4)], [(c.lt (E f) (r 3)).not, c.O (E f) (r 3) 3]]) ++
  (c.live.flatMap fun i => if i = H ∨ i = U ∨ i = s ∨ c.kn H i = false ∨ c.kn i U = false then [] else
    let l := [(c.I H s 3).not, (c.O i U 3).not]
    [l ++ [c.lt i s], l ++ [sig H i s], l ++ [sig i s U]]) ++
  [[(c.I H s 3).not, (c.O s U 3).not]]

def b28 : List Clause :=
  (if c.k.is .L then c.b28L else []) ++
  if c.k.is .R then
    [[pin false (S (c.K - 1)) 2 2]] ++ ((List.range c.K).map fun j => [(tag true (E j) (1, 1)).not]) ++ (rg 1 (c.K - 1)).flatMap c.b28arc
  else []

/-! ### Bit 536870912 -/

/-- `pr` -/
def longP (m : ℕ) : L := any ((rg 1 c.K).flatMap fun j => if j = m then [] else [c.O (E j) (E m) 3])
/-- `yl` -/
def longY : L := any (((rg 1 c.K).flatMap fun j => if S j = c.yy then [] else [c.I c.yy (S j) 3]) ++ if c.k.is .E then [c.I c.yy (.ex 1) 3] else [])

def b29row (m : ℕ) : List Clause :=
  let y := c.yy
  let p := E m
  let at' := (last m).not
  let pr := (c.longP m).not
  let yl := c.longY.not
  let A := (pin false y 2 2).not
  let B := (pin true p 2 2).not
  defL (c.longP m) ++ defL c.longY ++
  ((rg 1 c.K).flatMap fun i =>
    let t := S i
    (if t = y then [] else [[at', pr, (c.I y t 3).not, pin false t 2 2]]) ++
    (if c.k.is .C ∧ t ≠ y then [[at', pr, (tag false t (2, 1)).not]] else []) ++
    (rg 1 c.K).flatMap fun j => if j = m then [] else
      let e := E j
      [[at', yl, (c.O e p 3).not, pin true e 2 2]] ++ if t = y then [] else
        [[at', A, (c.lt e t).not, c.I y e 3, sig y e t], [at', B, (c.lt e t).not, c.O t p 3, sig e t p]]) ++
  ((rg 1 c.K).flatMap fun j => if j = m then [] else
    let e := E j
    [[at', yl, B, (tag true e (1, 1)).not], [at', yl, B, (tag true e (2, 1)).not], [at', yl, B, (tag true e (3, 1)).not, tag true p (2, 2)]] ++
    (rg 1 c.K).map fun i => [at', yl, B, (tag true e (3, 1)).not, (c.lt e (S i)).not]) ++
  (rg 1 c.K).flatMap fun j =>
    [[at', A, c.I y (E j) 3, c.I y (.w j 1) 3, (c.W (.w j 1) (.w j 2) 3).not]] ++
    (rg 1 c.K).flatMap fun i => if i = j then [] else
      [[at', A, (c.lt (.w i 1) (.w j 1)).not, c.I y (.w i 1) 3, (c.R (S i) (.w i 1) 4).not, sig y (.w i 1) (.w j 1)]]

def b29 : List Clause :=
  (rg 1 c.K).flatMap c.b29row ++
  if c.k.is .E then
    let y := Nm.ex 0
    let y' := Nm.ex 1
    c.live.flatMap fun i => if i = y ∨ i = y' ∨ c.kn H i = false then [] else
      [[(c.lt y i).not, (c.lt i y').not, c.I y i 3, (pin false y 2 2).not, sig y i y']]
  else []

/-! ### Bit 1073741824: the extra cup -/

/-- The six points `X0, …, X5`. -/
def extraC : List Clause :=
  let X : ℕ → Nm := .old 0
  let t := X 0
  let e := X 5
  ((List.range 6).flatMap fun a => (List.range 6).flatMap fun b => if a < b then
    [[c.I (X a) (X b) (a + 1)], [c.O (X a) (X b) (6 - b)]] ++ (List.range 6).flatMap fun d => if b < d then [[sig (X a) (X b) (X d)]] else [] else []) ++
  [[six6 t e], [c.R (X 1) (X 2) 3], [pin true t 5 1], [(pin false t 1 4).not], [pin false e 5 1], [(pin true e 1 4).not],
    codes.tail.map (tag false t), codes.map (tag true e)] ++
  ((List.range 5).map fun a => [(sig (.w 0 a) H e).not]) ++
  c.N.flatMap fun i => [[(c.lt i t).not, c.W i t 2], [(c.lt i t).not, (pin false i 4 3).not], [(c.lt e i).not, c.R e i 2], [(c.lt e i).not, (pin true i 4 3).not]]

def b30 : List Clause :=
  let t := Nm.old 0 0
  let e := Nm.old 0 5
  let y := S 1
  c.extraC ++ [[(c.lt t y).not]] ++
  ((rg 1 c.K).flatMap fun m =>
    let p := E m
    let s := S m
    let at' := (last m).not
    let g := (tag true p (1, 1)).not
    [[at', (c.lt p e).not], [at', (c.lt e p).not, sig H e p], [at', (c.lt e p).not, sig y e p]] ++
    (codes.flatMap fun l =>
      let q := [at', (tag false s l).not]
      [q ++ [tag false t l], q ++ [tag false x l, c.lt t s, c.lt s t], q ++ [tag false x l, g, c.lt t s], q ++ [tag false x l, g, c.lt e p]]) ++
    ((rg 1 c.K).map fun i => [at', g, (c.lt s (S i)).not, (c.I s (S i) 3).not]) ++ [[at', g, (c.lt s t).not, (c.I s t 3).not]]) ++
  (List.range c.K).flatMap fun j => codes.flatMap fun l =>
    let g := [(tag false (S j) l).not, (tag false t l).not]
    [g ++ [(c.lt (S j) t).not, c.I (S j) t 3], g ++ [(c.lt t (S j)).not, c.I t (S j) 3]]

/-! ### Bit 2147483648: a low end label -/

/-- `lo` -/
def low : L := any ((List.range c.K).flatMap fun j => [(1, 1), (2, 1)].map (tag true (E j)))

def b31 : List Clause :=
  let lo := c.low.not
  defL c.low ++ (if 5 ≤ c.k.b then [[c.low]] else []) ++ (if c.k.is .E then [[lo]] else []) ++
  (if c.k.is .C then (rg 2 c.K).flatMap fun i =>
    [[lo, (c.I (S 1) (S i) 3).not], [lo, (tag false (S i) (2, 1)).not]] ++ codes.map fun l => [lo, (tag false (S i) l).not, (tag false x l).not] else []) ++
  ((rg 1 c.K).flatMap fun m => (rg 1 c.K).flatMap fun i => if i = m then [] else [[(last m).not, lo, (c.lt (S m) (S i)).not, (c.I (S m) (S i) 3).not]]) ++
  (rg 1 c.K).map fun i => [lo, (c.I H (S i) 3).not]

/-! ### Bit 17179869184 -/

/-- `beforelo` for path `i` -/
def beforelo (i : ℕ) : L :=
  let e := E i
  let Q := (rg 1 c.K).filter (· != i)
  any ((Q.map fun q => both (c.lt (E q) e) (tag true (E q) (1, 1))) ++
    Q.map fun q => both (c.lt (E q) e) (both (tag true (E q) (2, 1)) (tag true e (1, 1)).not))

/-- Two labels: `alpha//10>=beta//10` and so on. -/
def cmpC (i j : ℕ) : List Clause :=
  codes.flatMap fun a => codes.flatMap fun b => if a.1 < b.1 then [] else
    let n := if b.2 ≤ a.2 then 3 else 2
    [[(tag false (S i) a).not, (tag false (S j) b).not, c.I (S i) (S j) n],
      [(tag true (E i) b).not, (tag true (E j) a).not, (c.lt (E i) (E j)).not, c.O (E i) (E j) n],
      [(tag true (E j) b).not, (tag true (E i) a).not, (c.lt (E j) (E i)).not, c.O (E j) (E i) n]]

def b34 : List Clause :=
  let lo := c.low.not
  let y := S 1
  ((rg 1 c.K).flatMap fun i =>
    let t := S i
    [[(tag false t (2, 1)).not, (pin false H 1 2).not], [(tag false t (3, 1)).not, (pin false H 1 3).not]] ++
    if c.k.is .C ∧ i ≠ 1 then codes.flatMap fun a => codes.flatMap fun b => if b.1 ≤ a.1 ∧ b.2 ≤ a.2 then
      [[lo, (tag false y a).not, (tag false t b).not]] else [] else []) ++
  (if 4 ≤ c.k.a then [[lo, (pin false H 2 2).not]] ++ if c.k.is .C then [[lo, tag false y (2, 1), tag false y (2, 2), tag false y (3, 1)]] else [] else []) ++
  (if c.k.a = 5 then [[(pin false H 1 2).not]] ++ (if c.k.is .C then [[lo, tag false y (2, 1)]] else []) ++
    if c.k.is .L then [[tag false y (2, 1)]] else [] else []) ++
  ((rg 1 c.K).flatMap fun j => [[(tag true (E j) (1, 1)).not, (c.lt (E j) (S (c.K - 1))).not], [(tag true (E j) (2, 1)).not, (c.lt (E j) (S (c.K - 2))).not]]) ++
  ((rg 1 c.K).flatMap fun i => defL (c.beforelo i) ++ (rg (i + 1) c.K).map fun t => [(c.beforelo i).not, (c.lt (S t) (E i)).not, (c.I (S i) (S t) 3).not]) ++
  ((rg 1 c.K).flatMap fun i => (rg (i + 1) c.K).flatMap fun j => [[pin true H 2 3, c.lt (.w i 1) (.w j 1)]] ++ c.cmpC i j) ++
  (rg 1 c.K).flatMap fun i =>
    let s := S i
    [[sig (.w 0 0) (.w 0 1) s], [pin true H 2 3, (c.W s (.w i 1) 2).not]] ++
    (rg (i + 1) c.K).flatMap fun t =>
      [[(tag false (S t) (2, 1)).not, (c.R s (S t) 2).not], [(tag false (S t) (2, 1)).not, (sig (.w 0 2) (.w 0 3) s).not]]

/-! ### Bit 34359738368 -/

/-- `lowq` -/
def lowq (m : ℕ) : L := any (((rg 1 c.K).filter (· != m)).map fun q => both (pin true (E q) 2 2).not (c.O (E q) (E m) 3))

def b35 : List Clause :=
  (rg 1 c.K).flatMap fun m =>
    let p := E m
    let g := [(last m).not, (c.lowq m).not]
    defL (c.lowq m) ++
    ((rg 1 c.K).flatMap fun i => [g ++ [(c.I H (S i) 3).not]] ++ (if c.k.is .C ∧ i ≠ 1 then [g ++ [(c.I (S 1) (S i) 3).not]] else []) ++
      if m < i then [g ++ [(pin true p 2 2).not, (c.I (S m) (S i) 3).not]] else []) ++
    if c.k.is .E then [g] ++ if c.k.b = 4 then [[(last m).not, tag true p (2, 2)]] else [] else []

/-! ### The formula -/

def all : List Clause :=
  c.base ++ (if c.k.on 12 then c.b12 else []) ++ (if c.k.on 13 then c.b13 else []) ++ (if c.k.on 15 then c.b15 else []) ++ (if c.k.on 17 then c.b17 else []) ++
  (if c.k.on 18 then c.b18 else []) ++ c.altC ++ (if c.k.on 26 then c.b26 else []) ++ (if c.k.on 27 then c.b27 else []) ++ (if c.k.on 28 then c.b28 else []) ++
  (if c.k.on 29 then c.b29 else []) ++ (if c.k.on 30 then c.b30 else []) ++ (if c.k.on 31 then c.b31 else []) ++ (if c.k.on 34 then c.b34 else []) ++
  if c.k.on 35 then c.b35 else []

end Ctx

/-- **The formula of a row.** -/
def formula (k : Key) : List Clause := k.ctx.all

/-- Group `isolated`, d = 1. -/
def oneKeys : List (String × Key) := [
  ("isolated 1 0 1 3 447", ⟨1, none, 1, 3, 447⟩), ("isolated 1 0 2 2 447", ⟨1, none, 2, 2, 447⟩), ("isolated 1 0 3 1 447", ⟨1, none, 3, 1, 447⟩),
  ("isolated 1 0 1 4 15807", ⟨1, none, 1, 4, 15807⟩), ("isolated 1 0 2 3 12735", ⟨1, none, 2, 3, 12735⟩),
  ("isolated 1 0 3 2 12735", ⟨1, none, 3, 2, 12735⟩), ("isolated 1 0 4 1 15807", ⟨1, none, 4, 1, 15807⟩)]

/-- Group `isolated`, d = 2. -/
def twoKeys : List (String × Key) := [
  ("isolated 2 0 1 3 447", ⟨2, none, 1, 3, 447⟩), ("isolated 2 0 2 2 447", ⟨2, none, 2, 2, 447⟩), ("isolated 2 0 1 4 15807", ⟨2, none, 1, 4, 15807⟩),
  ("isolated 2 0 2 3 15807", ⟨2, none, 2, 3, 15807⟩)]

/-- The rows of `upperRows` that isolated.py makes. -/
def upperKeys : List (String × Key) := [
  ("isolated 1 1 2 4 179647", ⟨1, some .L, 2, 4, 179647⟩), ("isolated 1 2 2 4 179647", ⟨1, some .R, 2, 4, 179647⟩),
  ("isolated 1 3 2 4 201768383", ⟨1, some .C, 2, 4, 201768383⟩), ("isolated 1 4 2 4 201768383", ⟨1, some .E, 2, 4, 201768383⟩),
  ("isolated 1 1 3 3 179647", ⟨1, some .L, 3, 3, 179647⟩), ("isolated 1 2 3 3 403094975", ⟨1, some .R, 3, 3, 403094975⟩),
  ("isolated 1 3 3 3 1812381119", ⟨1, some .C, 3, 3, 1812381119⟩), ("isolated 1 4 3 3 67288511", ⟨1, some .E, 3, 3, 67288511⟩),
  ("isolated 1 1 3 4 470203839", ⟨1, some .L, 3, 4, 470203839⟩), ("isolated 1 2 3 4 403094975", ⟨1, some .R, 3, 4, 403094975⟩),
  ("isolated 1 3 3 4 67310632383", ⟨1, some .C, 3, 4, 67310632383⟩), ("isolated 1 4 3 4 738639295", ⟨1, some .E, 3, 4, 738639295⟩),
  ("isolated 1 1 3 5 470203839", ⟨1, some .L, 3, 5, 470203839⟩), ("isolated 1 3 3 5 67310632383", ⟨1, some .C, 3, 5, 67310632383⟩),
  ("isolated 1 1 4 4 67042196927", ⟨1, some .L, 4, 4, 67042196927⟩), ("isolated 1 2 4 4 403094975", ⟨1, some .R, 4, 4, 403094975⟩),
  ("isolated 1 3 4 4 67310632383", ⟨1, some .C, 4, 4, 67310632383⟩), ("isolated 1 4 4 4 67310632383", ⟨1, some .E, 4, 4, 67310632383⟩),
  ("isolated 1 1 4 5 67042196927", ⟨1, some .L, 4, 5, 67042196927⟩), ("isolated 1 3 4 5 67310632383", ⟨1, some .C, 4, 5, 67310632383⟩),
  ("isolated 1 3 4 6 67310632383", ⟨1, some .C, 4, 6, 67310632383⟩), ("isolated 1 1 5 5 67042196927", ⟨1, some .L, 5, 5, 67042196927⟩),
  ("isolated 1 3 5 5 67310632383", ⟨1, some .C, 5, 5, 67310632383⟩), ("isolated 1 3 5 6 67310632383", ⟨1, some .C, 5, 6, 67310632383⟩)]

end Heptagon.Cover21.Isolated
