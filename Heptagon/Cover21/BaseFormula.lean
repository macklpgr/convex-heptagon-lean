/-
Copyright (c) 2026 Wilhelm Klopp. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AI systems (Claude, by Anthropic), directed by Wilhelm Klopp
-/
module

public import Heptagon.Cnf.Basic

/-!
# The common clauses of chord.cpp, stage.cpp, ends21.cpp, sand.cpp, lower.cpp, with named variables

After "Twenty-one points meet every six-cup, and ES(7) at most 66" (hexagonmath.org/2612.07818).

Nothing depends on a numbering: a point is a name (`Nm`), a variable is a role with names (`Var`). As in Cover22/Formula.lean, but without the moves and
the split, and for any list of names.

* `Nm`: `w j i` is point `i` of the selected path `j` (paths numbered by their starts), `p` the extra name of the last end, `old h i` point `i` of the earlier cup
  `h`, `ex n` further names.
* `Frame`: the names, the marked starts and ends, the comparisons known from the choice of the names (`forced`), the number `K` of selected paths, all six
  positions or only the endpoints (`wide`), the list of labels (`types`), the two points whose labels are repeated (`root`), the blocks of the filter `local4`.
* `Tab`: a frame with the table of the known comparisons, closed under transitivity.
* Literals: `lt i j` = the program's `L[i][j]`, `eq i j`, `sg i j k` = `s[i][j][k]` (true for a cup), `inc u i j r` = `I(i,j,c,r)`, `out u i j r` = `O(i,j,c,r)`;
  colour `u = true` for cups (the program's 0), `false` for caps (the program's 1). `cell d i r e` = `pin(d,i,r,e)`, `tag d i t` with `t = (h, a)` for the program's code `10 h + a`;
  `d = false` for incoming edges and starts (the program's 0), `true` for outgoing edges and ends (the program's 1).
* `Ax`: the variables that the program's `both` and `any` create. `Ax.aux` is free for clause groups of other files.

General clauses: `oneF`, `twoF` (order, ranks, edge, young, tags, paths). Groups for the selected paths: `selfC`, `pairC` (paircuts), `endC`, `priceC`, `predC`
(predecessor). Groups for a chord between the roots: `rootC`, `chordC`, `mixC` (in `prices`), `extraC`, `ledgeC`, `tieC`. `prevC`: an isolated earlier cup.

Constants stay in the clauses here; the program's `add` drops false literals and true clauses, and so does the comparison (`Cnf.norm`). The defining clauses of a tag are
written for all names, both roles and all six labels, the generators write them only for the tags in use.
-/

set_option linter.constructorNameAsVariable false

@[expose] public section

namespace Heptagon.Cover21.Base

open Heptagon.Cnf

/-! ### Names and variables -/

/-- The names. Different names may be the same point. -/
inductive Nm
  | w (j i : ℕ)
  | p
  | old (h i : ℕ)
  | ex (n : ℕ)
  deriving DecidableEq, Repr

/-- A number for each name that occurs (`j < 16`, `i < 8`, `h < 7`); only used to choose one order of the arguments of symmetric variables, and for hashing. -/
def Nm.code : Nm → ℕ
  | w j i => 8 * j + i
  | p => 128
  | old h i => 136 + 8 * h + i
  | ex n => 192 + n

instance : Hashable Nm := ⟨fun a => hash a.code⟩

/-- Defined variables. `v` below is the start (`d = false`) or end of path `j`, `root` that of the frame. -/
inductive Ax
  /-- `used[h]` in `price`: the label occurs among the selected starts (ends) -/
  | used (d : Bool) (h a : ℕ)
  /-- `both(tag(v,d,h),tag(root,d,h))`; `n = 0` in `price`, `n = i` in `predecessor` for path `i` -/
  | bt (n : ℕ) (d : Bool) (j h a : ℕ)
  /-- the same and `v` is not the root -/
  | ag (n : ℕ) (d : Bool) (j h a : ℕ)
  /-- `any(avail)` in `predecessor`: another path than `n` repeats the label of the root -/
  | avail (n : ℕ) (d : Bool)
  /-- `both(I(x,a,0,3),O(b,p,0,3))` in `prices` for the start `a` of path `i` and the end `b` of path `j` -/
  | mix (i j : ℕ)
  /-- free for other files -/
  | aux (k a b c : ℕ)
  deriving DecidableEq, Repr

/-- Names of the variables. Comments: the meaning. -/
inductive Var
  /-- `i` is before `j` -/
  | lt (i j : Nm)
  /-- the same point (the name with the smaller code first) -/
  | eq (i j : Nm)
  /-- the triple is a cup, or two of its points coincide (arguments sorted by their codes) -/
  | sg (i j k : Nm)
  /-- a chain of colour `u` with `r` edges has the last edge `i, j` -/
  | inc (u : Bool) (i j : Nm) (r : ℕ)
  /-- a chain of colour `u` with `r` edges has the first edge `i, j` -/
  | out (u : Bool) (i j : Nm) (r : ℕ)
  /-- some named point before `j` makes a cup with `j, k`; without use -/
  | live (j k : Nm)
  /-- a chain of colour `u` with four points starts at `i` and has the last edge `j, k` -/
  | four (u : Bool) (i j k : Nm)
  /-- a chain of colour `u` with four points goes from `i` to `k` -/
  | fourTo (u : Bool) (i k : Nm)
  /-- a cup with five points starts at `i` and has the last edge `j, k` -/
  | five (i j k : Nm)
  /-- a cup with six points goes from `i` to `k` -/
  | sixTo (i k : Nm)
  /-- a marked end is before `i` -/
  | before (i : Nm)
  /-- a marked start is after `i` -/
  | after (i : Nm)
  /-- one edge into `i` (out of `i` for `d`) has cup rank at least `r` and cap rank at least `e` -/
  | cell (d : Bool) (i : Nm) (r e : ℕ)
  /-- the start label (end label for `d`) of `i` is `(h, a)` -/
  | tag (d : Bool) (i : Nm) (h a : ℕ)
  | ax (e : Ax)
  deriving DecidableEq, Repr

abbrev L := Lit Var
abbrev Clause := List L

/-! ### Frames -/

structure Frame where
  /-- the number of selected paths -/
  K : ℕ
  /-- all six points of a path are written down, otherwise only the endpoints -/
  wide : Bool := true
  /-- the labels that may occur at selected starts and ends -/
  types : List (ℕ × ℕ) := [(2, 2), (3, 1), (3, 2), (3, 3)]
  /-- the start and the end whose labels are repeated -/
  root : Bool → Nm := fun d => if d then .p else .w 0 0
  names : List Nm
  /-- `st[i]`, `en[i]`: marked starts and ends -/
  st : Nm → Bool
  en : Nm → Bool
  /-- the comparisons `force(i,j)` -/
  forced : List (Nm × Nm)
  /-- `block`: `0` for a name that does not count in `local4`, else the number of its block plus one -/
  grp : Nm → ℕ := fun _ => 0
  /-- mode bit 1: use the filter -/
  loc : Bool := false

namespace Frame

variable (F : Frame)

/-- `st` or `en`, by the role. -/
def mark (d : Bool) (i : Nm) : Bool := if d then F.en i else F.st i

/-- The positions that are written down. -/
def pos : List ℕ := if F.wide then [0, 1, 2, 3, 4, 5] else [0, 5]

/-- The names of `K` paths. -/
def pathNames (K : ℕ) (wide : Bool) : List Nm := (List.range K).flatMap fun j => (if wide then [0, 1, 2, 3, 4, 5] else [0, 5]).map (.w j)

/-- The names of all selected paths. -/
def paths : List Nm := pathNames F.K F.wide

/-- `local4(i,j,k,l,a)`: the four names lie in at most `a` blocks. -/
def loc4 (a : ℕ) (i j k l : Nm) : Bool :=
  !F.loc || (([F.grp i, F.grp j, F.grp k, F.grp l].filter (· != 0)).eraseDups.length ≤ a)

/-- The comparisons of `initial()` for the selected paths: starts in increasing order, each path in order, all before `p`. -/
def forcePaths (K : ℕ) (wide : Bool) : List (Nm × Nm) :=
  (List.range (K - 1)).map (fun j => (.w j 0, .w (j + 1) 0)) ++
  (List.range K).flatMap fun j =>
    if wide then ((List.range 5).map fun i => (.w j i, .w j (i + 1))) ++ [(.w j 4, .p)] else [(.w j 0, .w j 5), (.w j 0, .p)]

end Frame

/-- The start (end for `d`) of path `j`. -/
def tip (d : Bool) (j : ℕ) : Nm := .w j (if d then 5 else 0)

/-! ### The comparisons known from the choice of the names -/

/-- One round of the closure: everything before `k` is before everything after `k`. -/
def closeAt (N : List Nm) (T : Std.HashSet (Nm × Nm)) (k : Nm) : Std.HashSet (Nm × Nm) :=
  (N.filter fun i => T.contains (i, k)).foldl (fun S i =>
    (N.filter fun j => T.contains (k, j)).foldl (fun S j => S.insert (i, j)) S) T

/-- The transitive closure. -/
def closure (N : List Nm) (E : List (Nm × Nm)) : Std.HashSet (Nm × Nm) :=
  N.foldl (closeAt N) (E.foldl (fun S e => S.insert e) ∅)

/-- A frame with the table of the known comparisons. -/
structure Tab where
  F : Frame
  T : Std.HashSet (Nm × Nm)

def Frame.tab (F : Frame) : Tab := ⟨F, closure F.names F.forced⟩

/-! ### Literals -/

/-- The six labels with positive second digit. -/
def six : List (ℕ × ℕ) := [(1, 1), (2, 1), (2, 2), (3, 1), (3, 2), (3, 3)]

def isF : L → Bool
  | .ff => true
  | _ => false

/-- The literal for colour `true`, its opposite for `false`. -/
def col (u : Bool) (l : L) : L := if u then l else l.not

/-- `s[i][j][k]`: the order of the arguments does not matter. -/
def sg (i j k : Nm) : L :=
  if i.code < j.code then
    if j.code < k.code then .pos (.sg i j k) else if i.code < k.code then .pos (.sg i k j) else .pos (.sg k i j)
  else
    if i.code < k.code then .pos (.sg j i k) else if j.code < k.code then .pos (.sg j k i) else .pos (.sg k j i)

/-- `pin(d,i,r,e)`. -/
def cell (d : Bool) (i : Nm) (r e : ℕ) : L := if 6 ≤ r ∨ 5 ≤ e then .ff else .pos (.cell d i r e)

/-- `tag(i,d,10 h + a)`. -/
def tag (d : Bool) (i : Nm) (t : ℕ × ℕ) : L := .pos (.tag d i t.1 t.2)

/-- 6 for cups, 5 for caps: this rank does not occur. -/
def top (u : Bool) : ℕ := if u then 6 else 5

/-- `both(a,b)`: the literal; `v` names the new variable if there is one. -/
def andL (a b : L) (v : Ax) : L :=
  match a, b with
  | .ff, _ => .ff
  | _, .ff => .ff
  | .tt, b => b
  | a, .tt => a
  | _, _ => .pos (.ax v)

/-- `both(a,b)`: the clauses. -/
def andC (a b : L) (v : Ax) : List Clause := [[(andL a b v).not, a], [(andL a b v).not, b], [andL a b v, a.not, b.not]]

/-- `any(l)`: the clauses for the new variable `v`. -/
def orC (l : List L) (v : Ax) : List Clause := l.map (fun a => [a.not, .pos (.ax v)]) ++ [.neg (.ax v) :: l]

/-- All assignments of truth values to the elements of a list. -/
def masks {α : Type} : List α → List (List (α × Bool))
  | [] => [[]]
  | a :: l => (masks l).flatMap fun m => [(a, true) :: m, (a, false) :: m]

namespace Tab

variable (T : Tab)

/-- The comparison is known. -/
def kn (i j : Nm) : Bool := T.T.contains (i, j)

/-- `L[i][j]`. -/
def lt (i j : Nm) : L := if T.kn i j then .tt else if T.kn j i || i == j then .ff else .pos (.lt i j)

/-- `eq[i][j]`. -/
def eq (i j : Nm) : L :=
  if i = j then .tt else if T.kn i j || T.kn j i then .ff
  else if i.code < j.code then .pos (.eq i j) else .pos (.eq j i)

/-- `ok(i,j)`: `i` may be before `j`. -/
def ok (i j : Nm) : Bool := !isF (T.lt i j)

/-- `I(i,j,c,r)`. -/
def inc (u : Bool) (i j : Nm) (r : ℕ) : L :=
  if r = 1 then T.lt i j else if r < top u then .pos (.inc u i j r) else .ff

/-- `O(i,j,c,r)`. -/
def out (u : Bool) (i j : Nm) (r : ℕ) : L :=
  if r = 1 then T.lt i j else if r < top u then .pos (.out u i j r) else .ff

/-- Edge into `j` (out of `j` for `d`): `lt`, and the rank of the edge between `i` and `j` on the side of `i`. -/
def lt' (d : Bool) (i j : Nm) : L := if d then T.lt j i else T.lt i j
def rnk (d u : Bool) (i j : Nm) (r : ℕ) : L := if d then T.out u j i r else T.inc u i j r

/-! ### `order` -/

/-- Exactly one of before, after, equal; substitution of equals; transitivity. -/
def orderF (i j : Nm) : List Clause :=
  if i = j then [] else
  (if i.code < j.code then
    [[T.lt i j, T.lt j i, T.eq i j], [(T.lt i j).not, (T.lt j i).not], [(T.lt i j).not, (T.eq i j).not],
      [(T.lt j i).not, (T.eq i j).not]] else []) ++
  T.F.names.flatMap fun k => if i = k ∨ j = k then [] else
    [[(T.lt i j).not, (T.lt j k).not, T.lt i k], [(T.eq i j).not, (T.lt j k).not, T.lt i k],
      [(T.eq i j).not, (T.lt k j).not, T.lt k i]] ++
    if isF (T.eq i j) then [] else T.F.names.flatMap fun l =>
      if k.code < l.code ∧ l ≠ i ∧ l ≠ j ∧ T.F.loc4 3 i j k l = true then [[(T.eq i j).not, (sg i k l).not, sg j k l]] else []

/-! ### `ranks` -/

/-- Thresholds are nested; `I + O ≤ 6`, `D + W ≤ 5`. -/
def rank1 (i j : Nm) : List Clause :=
  [true, false].flatMap fun u =>
    ([2, 3, 4, 5, 6].flatMap fun r => [[(T.inc u i j r).not, T.inc u i j (r - 1)], [(T.out u i j r).not, T.out u i j (r - 1)]]) ++
    [2, 3, 4, 5].flatMap fun r =>
      if r < top u then [[(T.inc u i j r).not, (T.out u i j (top u + 1 - r)).not]] else []

/-- Nonextension at a marked start `j` and a marked end `i`. -/
def rank2 (i j : Nm) : List Clause :=
  (if T.F.st j then [[(T.inc false i j 4).not], [(T.lt i j).not, T.out false i j 2]] else []) ++
  if T.F.en i then [[(T.out false i j 4).not], [(T.lt i j).not, T.inc false i j 2]] else []

/-- The ranks along a turn `i, j, k`, and chains of four and five points. -/
def rank3 (i j k : Nm) : List Clause :=
  let e := (T.lt i j).not
  let f := (T.lt j k).not
  let t := sg i j k
  [[e, f, t.not, .pos (.live j k)], [.neg (.sixTo i k), e, f, t]] ++
  ([true, false].flatMap fun u =>
    let p := col u t
    ([1, 2, 3, 4, 5].flatMap fun r => if r < top u then
      [[p.not, (T.inc u i j r).not, f, T.inc u j k (r + 1)], [p.not, (T.out u j k r).not, e, T.out u i j (r + 1)],
        [p.not, (T.inc u i j r).not, f, T.inc u i k r], [p, e, f, (T.inc u i k r).not, T.inc u i j r],
        [p.not, (T.out u j k r).not, e, T.out u i k r], [p, e, f, (T.out u i k r).not, T.out u j k r]] else []) ++
    [[.neg (.four u i j k), T.lt i j], [.neg (.four u i j k), T.inc u j k 3], [.neg (.four u i j k), p],
      [.neg (.four u i j k), .pos (.fourTo u i k)]]) ++
  [[.neg (.five i j k), T.lt i j], [.neg (.five i j k), T.inc true j k 4], [.neg (.five i j k), t],
    [.neg (.five i j k), .neg (.fourTo false i k)]]

/-- Equal names have equal ranks. -/
def rank4 (i j k : Nm) : List Clause :=
  (if k ≠ i ∧ isF (T.eq i k) = false ∧ T.ok k j then [true, false].flatMap fun u => [2, 3, 4, 5].flatMap fun r =>
    if r < top u then [[(T.eq i k).not, (T.inc u i j r).not, T.inc u k j r], [(T.eq i k).not, (T.out u i j r).not, T.out u k j r]]
    else [] else []) ++
  if k ≠ j ∧ isF (T.eq j k) = false ∧ T.ok i k then [true, false].flatMap fun u => [2, 3, 4, 5].flatMap fun r =>
    if r < top u then [[(T.eq j k).not, (T.inc u i j r).not, T.inc u i k r], [(T.eq j k).not, (T.out u i j r).not, T.out u i k r]]
    else [] else []

def ranksF (i j : Nm) : List Clause :=
  if T.ok i j then T.rank1 i j ++ T.rank2 i j ++ T.F.names.flatMap fun k =>
    (if T.ok i k && T.ok j k then T.rank3 i j k else []) ++ T.rank4 i j k
  else []

/-! ### `edge`, `young`, tags -/

def edgeF (i j : Nm) : List Clause :=
  (if T.F.en j then [[(T.lt j i).not, .pos (.before i)]] else []) ++
  (if T.F.st j then [[(T.lt i j).not, .pos (.after i)]] else []) ++
  if T.ok i j then
    [[.neg (.before i), (T.out true i j 4).not, T.inc false i j 3], [.neg (.after j), (T.inc true i j 4).not, T.out false i j 3]]
  else []

/-- The diagram of `i`. -/
def young1 (d : Bool) (i : Nm) : List Clause :=
  ([1, 2, 3, 4, 5].flatMap fun r => [1, 2, 3, 4].flatMap fun e =>
    let a : L := (cell d i r e).not
    (if 1 < r then [[a, cell d i (r - 1) e]] else []) ++ (if 1 < e then [[a, cell d i r (e - 1)]] else []) ++
    (if T.F.mark d i ∧ e = 4 then [[a]] else []) ++
    if r = 4 ∧ e = 3 then [[a, .neg (if d then .before i else .after i)]] else []) ++
  (if T.F.mark d i then [[cell d i 2 1]] else []) ++
  if T.F.mark (!d) i then [[cell d i 5 1]] else []

/-- Two names: equal ones have the same diagram; the rules for an edge between them. -/
def young2 (d : Bool) (i j : Nm) : List Clause :=
  if i = j then [] else
  (if isF (T.eq i j) then [] else [1, 2, 3, 4, 5].flatMap fun r => [1, 2, 3, 4].map fun e =>
    [(T.eq i j).not, (cell d i r e).not, cell d j r e]) ++
  if isF (T.lt' d i j) then [] else [1, 2, 3, 4, 5].flatMap fun r => [1, 2, 3, 4].flatMap fun e =>
    [[(T.rnk d true i j r).not, (T.rnk d false i j e).not, cell d j r e],
      [(T.lt' d i j).not, (cell d i r e).not, T.rnk d true i j (r + 1), T.rnk d false i j (e + 1)]] ++
    (if e = 1 then [[(T.rnk d true i j (r + 1)).not, cell d i r 1]] else []) ++
    if r = 1 then [[(T.rnk d false i j (e + 1)).not, cell d i 1 e]] else []

/-- Opposite cells. -/
def young3 (i : Nm) : List Clause :=
  [1, 2, 3, 4, 5].flatMap fun r => [1, 2, 3, 4].map fun e => [(cell false i r e).not, (cell true i (6 - r) (5 - e)).not]

/-- The definition of the tags. -/
def tagF (d : Bool) (i : Nm) : List Clause :=
  six.flatMap fun t =>
    let r := tag d i t
    [[r.not, cell d i 1 t.1], [r.not, (cell d i 1 (t.1 + 1)).not], [r.not, cell d i 2 t.2],
      [r.not, (cell d i 2 (t.2 + 1)).not],
      [r, (cell d i 1 t.1).not, cell d i 1 (t.1 + 1), (cell d i 2 t.2).not, cell d i 2 (t.2 + 1)]]

/-! ### `paths` -/

/-- The four-point rule, and chains of four, five and six points. -/
def path1 (i j k l : Nm) : List Clause :=
  let a := (T.lt i j).not
  let b := (T.lt j k).not
  let c := (T.lt k l).not
  let x := sg i j k
  let y := sg i j l
  let z := sg i k l
  let w := sg j k l
  ([true, false].flatMap fun u =>
    [[a, b, c, (col u x).not, col u y, (col u z).not], [a, b, c, (col u x).not, col u z, (col u w).not],
      [a, b, c, (col u x).not, (col u w).not, .pos (.four u i k l)],
      [.neg (.four u i j k), c, (col u w).not, .neg (.fourTo (!u) i l)]]) ++
  [[.neg (.four true i j k), c, w.not, .pos (.five i k l)], [.neg (.five i j k), c, w.not, .pos (.sixTo i l)]]

def pathsF (i j : Nm) : List Clause :=
  if T.ok i j then T.F.names.flatMap fun k => if T.ok i k && T.ok j k then
    T.F.names.flatMap fun l => if T.ok i l && T.ok j l && T.ok k l && T.F.loc4 2 i j k l then T.path1 i j k l else [] else []
  else []

/-! ### All general clauses -/

/-- The clauses for one name. -/
def oneF (i : Nm) : List Clause :=
  T.young1 false i ++ T.young1 true i ++ young3 i ++ tagF false i ++ tagF true i

/-- The clauses for two names. -/
def twoF (i j : Nm) : List Clause :=
  T.orderF i j ++ T.ranksF i j ++ T.edgeF i j ++ T.young2 false i j ++ T.young2 true i j ++ T.pathsF i j

def general : List Clause := T.F.names.flatMap T.oneF ++ T.F.names.flatMap fun i => T.F.names.flatMap (T.twoF i)

/-! ### The selected paths: `paircuts` -/

/-- All triples of the points `r i`, `i` in `l`, are cups. -/
def cupC (l : List ℕ) (r : ℕ → Nm) : List Clause :=
  l.flatMap fun i => l.flatMap fun j => l.flatMap fun k => if i < j ∧ j < k then [[sg (r i) (r j) (r k)]] else []

/-- One path. -/
def selfC (j : ℕ) : List Clause :=
  [[.pos (.sixTo (.w j 0) (.w j 5))]] ++ cupC T.F.pos (.w j) ++
  if T.F.wide then [[T.out true (.w j 0) (.w j 1) 5], [T.inc true (.w j 4) (.w j 5) 5]] else []

/-- The starts of the paths `i < j` and the ends of the paths `i ≠ j` with equal labels; the overlap of two cups. -/
def pairC1 (i j : ℕ) : List Clause :=
  let a : Nm := .w i 0
  let e : Nm := .w i 5
  let l : Nm := .w j 0
  let f : Nm := .w j 5
  (T.F.types.flatMap fun h =>
    (if i < j then [[(tag false a h).not, (tag false l h).not, T.inc true a l 3]] else []) ++
    [[(tag true e h).not, (tag true f h).not, (T.lt e f).not, T.out true e f 3]]) ++
  if i < j then [1, 2, 3, 4, 5].flatMap fun k =>
    [[(T.inc true a l k).not, (T.lt l e).not, (T.out true e f (max 1 (5 - k))).not], [(T.inc true a l k).not, (T.out true f e (6 - k)).not]]
  else []

/-- High starts and ends; shared inner points. -/
def pairC2 (i j : ℕ) : List Clause :=
  let r : ℕ → Nm := .w i
  let t : ℕ → Nm := .w j
  let h := (T.inc false (r 0) (r 1) 4).not
  let g := (T.out false (r 4) (r 5) 4).not
  [[h, (T.eq (r 1) (t 0)).not], [g, (T.eq (r 4) (t 5)).not], [g, (T.out false (t 4) (t 5) 4).not, (T.lt (r 5) (t 5)).not, T.lt (r 4) (t 4)],
    [h, (T.lt (r 1) (t 1)).not, (sg (r 1) (t 1) (t 2)).not], [g, (T.lt (t 4) (r 4)).not, (sg (t 3) (t 4) (r 4)).not]] ++
  (if i < j then [[h, (T.inc false (t 0) (t 1) 4).not, T.lt (r 1) (t 1)]] else []) ++
  [1, 2, 3, 4].map fun k => [(T.eq (r k) (t k)).not, (sg (r (k - 1)) (r k) (t (k + 1))).not, (sg (t (k - 1)) (t k) (r (k + 1))).not]

/-- `paircuts`. -/
def pathC : List Clause :=
  (List.range T.F.K).flatMap fun i => T.selfC i ++ (List.range T.F.K).flatMap fun j => if i = j then [] else
    T.pairC1 i j ++ if T.F.wide then T.pairC2 i j else []

/-! ### `prices` -/

/-- `p` is the last end, and the ends are different. -/
def endC : List Clause :=
  ((List.range T.F.K).map fun i => T.eq (.w i 5) .p) ::
  (List.range T.F.K).flatMap fun i => [(T.lt .p (.w i 5)).not] ::
    (List.range T.F.K).flatMap fun j => if i = j then [] else [[(T.eq (.w i 5) (.w j 5)).not]]

/-- `both(tag(v,d,h),tag(root,d,h))` for path `j`: literal. -/
def btL (n : ℕ) (d : Bool) (j : ℕ) (t : ℕ × ℕ) : L := andL (tag d (tip d j) t) (tag d (T.F.root d) t) (.bt n d j t.1 t.2)

/-- `both(both(tag(v,d,h),tag(root,d,h)),-eq[v][root])` for path `j`: literal. -/
def agL (n : ℕ) (d : Bool) (j : ℕ) (t : ℕ × ℕ) : L := andL (T.btL n d j t) (T.eq (tip d j) (T.F.root d)).not (.ag n d j t.1 t.2)

/-- The defining clauses of both. -/
def agC (n : ℕ) (d : Bool) (j : ℕ) (t : ℕ × ℕ) : List Clause :=
  andC (tag d (tip d j) t) (tag d (T.F.root d) t) (.bt n d j t.1 t.2) ++ andC (T.btL n d j t) (T.eq (tip d j) (T.F.root d)).not (.ag n d j t.1 t.2)

/-- `price(d,total)`: exactly `total` labels, all from the list; the label of the root is repeated. -/
def priceC (d : Bool) (total : ℕ) : List Clause :=
  (T.F.types.flatMap fun t => (List.range T.F.K).flatMap fun j => T.agC 0 d j t) ++
  (T.F.types.flatMap fun t => orC ((List.range T.F.K).map fun j => tag d (tip d j) t) (.used d t.1 t.2)) ++
  [T.F.types.flatMap fun t => (List.range T.F.K).map fun j => T.agL 0 d j t] ++
  ((masks T.F.types).flatMap fun m => if (m.filter (·.2)).length = total then [] else
    [m.map fun x => if x.2 then .neg (.ax (.used d x.1.1 x.1.2)) else .pos (.ax (.used d x.1.1 x.1.2))]) ++
  (List.range T.F.K).map fun j => T.F.types.map (tag d (tip d j))

/-- `predecessor` for path `i`: if the labels of both roots are repeated without it, both of its labels are repeated. -/
def predC (i : ℕ) : List Clause :=
  let J := (List.range T.F.K).filter (· != i)
  ([false, true].flatMap fun d => (J.flatMap fun j => T.F.types.flatMap fun t => T.agC i d j t) ++
    orC (J.flatMap fun j => T.F.types.map fun t => T.agL i d j t) (.avail i d)) ++
  [false, true].flatMap fun d => T.F.types.map fun t =>
    [T.eq (.w i 5) .p, .neg (.ax (.avail i false)), .neg (.ax (.avail i true)), (tag d (tip d i) t).not] ++ J.map fun j => tag d (tip d j) t

/-! ### A chord between the roots -/

/-- The label of a root is 22, 32 or 33; a label 31 needs 22 there. -/
def rootC (d : Bool) : List Clause :=
  let x := T.F.root d
  [tag d x (2, 2), tag d x (3, 2), tag d x (3, 3)] :: (List.range T.F.K).map fun i => [(tag d (tip d i) (3, 1)).not, tag d x (2, 2)]

/-- `10 h + a`. -/
def num (t : ℕ × ℕ) : ℕ := 10 * t.1 + t.2

/-- mode bit 2: the label of the first root is not larger. -/
def tieC : List Clause :=
  T.F.types.flatMap fun a => T.F.types.flatMap fun b =>
    if num b < num a then [[(tag false (T.F.root false) a).not, (tag true (T.F.root true) b).not]] else []

/-- All names of the paths lie below the chord. -/
def chordC : List Clause :=
  let x := T.F.root false
  let p := T.F.root true
  T.F.paths.flatMap fun i => if i = x then [] else [[(T.lt i p).not, sg x i p]]

/-- A start with the label 31 is not after an end, an end with this label not before a start; two long edges at the roots. -/
def mixC : List Clause :=
  let x := T.F.root false
  let p := T.F.root true
  (List.range T.F.K).flatMap fun i => (List.range T.F.K).flatMap fun j =>
    let a : Nm := .w i 0
    let b : Nm := .w j 5
    let r := andL (T.inc true x a 3) (T.out true b p 3) (.mix i j)
    [[(tag false a (3, 1)).not, (T.lt b a).not], [(tag true b (3, 1)).not, (T.lt b a).not]] ++
    if i = 0 then [] else andC (T.inc true x a 3) (T.out true b p 3) (.mix i j) ++ [[r.not, T.lt b a], [r.not, sg x b a], [r.not, sg b a p]]

/-- `extra`, mode bit 64. -/
def extraC : List Clause :=
  let x := T.F.root false
  let p := T.F.root true
  let N := T.F.paths.filter (· != x)
  N.flatMap fun i => N.flatMap fun j => if i = j then [] else
    [[(T.lt i j).not, (T.inc true x i 3).not, (T.out true j p 3).not],
      [(T.lt i j).not, (T.inc true x j 3).not, (T.out true i p 3).not, sg x i j],
      [(T.lt i j).not, (T.inc true x j 3).not, (T.out true i p 3).not, sg i j p]] ++
    (if T.F.st j then [[(T.lt i j).not, T.inc true x i 3, sg x i j]] else []) ++
    if T.F.en i then [[(T.lt i j).not, T.out true j p 3, (T.lt j p).not, sg i j p]] else []

/-- `ledges`, mode bit 128. -/
def ledgeC : List Clause :=
  let x := T.F.root false
  let p := T.F.root true
  (List.range T.F.K).flatMap fun i =>
    let r : ℕ → Nm := .w i
    ((List.range T.F.K).flatMap fun j => if i = j then [] else
      [[(T.lt (r 4) (.w j 4)).not, (T.out false (.w j 4) (.w j 5) 4).not, T.out true (.w j 4) p 3, sg (r 4) (.w j 4) p],
        [(T.lt (.w j 1) (r 1)).not, (T.inc false (.w j 0) (.w j 1) 4).not, T.inc true x (.w j 1) 3, sg x (.w j 1) (r 1)]]) ++
    (if r 0 = x then [] else [[T.out true (r 0) p 3, T.out true (r 4) p 3, (T.inc false (r 3) (r 4) 3).not]]) ++
    [[T.inc true x (r 5) 3, T.inc true x (r 1) 3, (T.out false (r 1) (r 2) 3).not]]

/-! ### An isolated earlier cup -/

/-- `previous`, letter b: the cup `old h`, and the corner at its end for the names in `N`. -/
def prevC (h : ℕ) (N : List Nm) : List Clause :=
  cupC [0, 1, 2, 3, 4, 5] (.old h) ++ N.flatMap fun t => (List.range 5).map fun j => [(sg (.old h j) (.old h 5) t).not]

end Tab

/-! ### The rows of chord.cpp and stage.cpp -/

/-- A row of chord.cpp: `countL`, `countR`, width 6 or 2, and whether the mode is 451 or 3. -/
structure ChordKey where
  a : ℕ
  b : ℕ
  wide : Bool
  big : Bool
  deriving DecidableEq, Repr

/-- The frame of chord.cpp: `a + b + 2` paths and `p`. -/
def chordFrame (k : ChordKey) : Frame where
  K := k.a + k.b + 2
  wide := k.wide
  names := Frame.pathNames (k.a + k.b + 2) k.wide ++ [.p]
  st := fun
    | .w _ 0 => true
    | _ => false
  en := fun
    | .w _ 5 => true
    | .p => true
    | _ => false
  forced := Frame.forcePaths (k.a + k.b + 2) k.wide
  grp := fun
    | .w 0 0 => 0
    | .w j _ => j + 1
    | _ => 0
  loc := true

/-- The clauses of chord.cpp other than the general ones. -/
def chordOwn (T : Tab) (k : ChordKey) : List Clause :=
  T.endC ++ T.priceC false k.a ++ T.priceC true k.b ++ T.rootC false ++ T.rootC true ++ (if k.a = k.b then T.tieC else []) ++ T.chordC ++ T.mixC ++
  T.pathC ++ if k.big then T.extraC ++ T.ledgeC ++ (List.range (k.a + k.b + 1)).flatMap fun i => T.predC (i + 1) else []

/-- **The formula of a row of chord.cpp.** -/
def chordFormula (k : ChordKey) : List Clause := chordOwn (chordFrame k).tab k ++ (chordFrame k).tab.general

/-- The frame of stage.cpp (prefix b): the earlier cup, `a + b + 1` paths and `p`. -/
def stageFrame (a b : ℕ) : Frame where
  K := a + b + 1
  names := Frame.pathNames (a + b + 1) true ++ [.p] ++ (List.range 6).map (.old 0)
  st := fun
    | .w _ 0 => true
    | .old _ 0 => true
    | _ => false
  en := fun
    | .w _ 5 => true
    | .old _ 5 => true
    | .p => true
    | _ => false
  forced := Frame.forcePaths (a + b + 1) true ++ ((List.range 5).map fun i => (.old 0 i, .old 0 (i + 1))) ++
    (Frame.pathNames (a + b + 1) true ++ [Nm.p]).map (Nm.old 0 5, ·)
  grp := fun
    | .w 0 0 => 0
    | .w j _ => j + 1
    | .old h _ => 17 + h
    | _ => 0
  loc := true

/-- The clauses of stage.cpp other than the general ones; `big`: mode 257 instead of 1. -/
def stageOwn (T : Tab) (a b : ℕ) (big : Bool) : List Clause :=
  T.endC ++ T.priceC false a ++ T.priceC true b ++ T.rootC false ++ T.rootC true ++ T.chordC ++ T.mixC ++ T.pathC ++
  (if big then (List.range (a + b)).flatMap fun i => T.predC (i + 1) else []) ++ Tab.prevC 0 (T.F.paths ++ [.p])

/-- **The formula of a row of stage.cpp.** -/
def stageFormula (a b : ℕ) (big : Bool) : List Clause := stageOwn (stageFrame a b).tab a b big ++ (stageFrame a b).tab.general

/-- The ledger keys of chord.cpp. -/
def chordKeys : List (String × ChordKey) := [
  ("1123", ⟨1, 1, false, false⟩), ("1263", ⟨1, 2, true, false⟩), ("1363", ⟨1, 3, true, false⟩), ("2263", ⟨2, 2, true, false⟩),
  ("1463", ⟨1, 4, true, false⟩), ("2363", ⟨2, 3, true, false⟩), ("2463", ⟨2, 4, true, false⟩), ("336451", ⟨3, 3, true, true⟩),
  ("346451", ⟨3, 4, true, true⟩), ("446451", ⟨4, 4, true, true⟩)]

/-- The ledger keys of stage.cpp. -/
def stageKeys : List (String × ℕ × ℕ × Bool) := [
  ("b1361", 1, 3, false), ("b2261", 2, 2, false), ("b3161", 3, 1, false), ("b1461", 1, 4, false), ("b2361", 2, 3, false), ("b3261", 3, 2, false),
  ("b4161", 4, 1, false), ("b2461", 2, 4, false), ("b3361", 3, 3, false), ("b4261", 4, 2, false), ("b346257", 3, 4, true), ("b4361", 4, 3, false),
  ("b446257", 4, 4, true)]

end Heptagon.Cover21.Base
