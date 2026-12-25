/-
Copyright (c) 2026 Wilhelm Klopp. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AI systems (Claude, by Anthropic), directed by Wilhelm Klopp
-/
module

public import Heptagon.Cover22.Interface
public import Heptagon.Cnf.Basic

/-!
# The clauses of `generate.cpp`, with named variables

After "Twenty-two points meet every six-cup, and an upper bound for the convex heptagon problem" (hexagonmath.org/2612.07752).

`formula R` is the list of all clauses of the generator for the row `R`, clause group by clause group, in the order of the program's
functions `order`, `ranks`, `fixed` (`edge`, `young`, `repeated`), `pairpay`, `prefixfixed`, `splitfixed` (`tagbudget`), `dense`
(`degrees`, `fans`), `cycle`, `paths`. Nothing depends on a numbering: a point is a name (`Nm`), a variable is a role with names (`Var`).

* `Nm`: the names. Different names may be the same point.
* `Row`: a `Shape` (Interface.lean) and the choices that only decide which names and clauses are written down: mode bits 1 (`ps`), 2 (`mids`),
  4 (`big`), the clauses `dense`, flag f (`fan`).
* `Tab`: the row, its names, and the table of the comparisons that hold by the choice of the names (`force` in `order()`, closed
  under transitivity).
* Literals: `lt i j` is the program's `L[i][j]`, `eq i j`, `sg i j k` = `s[i][j][k]` (true for a cup), `inc u i j r` = `I(i,j,c,r)`,
  `out u i j r` = `O(i,j,c,r)`; colour `u = true` for cups (the program's 0), `false` for caps (the program's 1). `cell d i r e` = `pin(d,i,r,e)`, `tag d i t` with
  `t = (h, a)` for the program's code `10 h + a`; `d = false` for incoming edges and starts (the program's 0), `true` for outgoing edges and ends (the program's 1).

Constants stay in the clauses here; the program's `add` drops false literals and true clauses, and so does the comparison (`Cnf.norm`).
The only deliberate difference: the five defining clauses of a tag are written for all names, both roles and all six labels, the program's
generator writes them only for the tags in use.
-/

@[expose] public section

namespace Heptagon.Cover22

open Heptagon.Cnf

/-! ### Names -/

/-- The witnesses of one move. `mid i` (1 ≤ i ≤ 4) are the inner points of the cup `x→q` (b) or `y→p` (c). `zz i` and `ff i` are the
points of the two extra cups, `pen` is `zz 4` and `sec` is `ff 1`; `zz 0 … zz 3`, `ff 2 … ff 5` are new names. -/
inductive Wn
  | x | q | y | p | pen | sec
  | mid (i : ℕ)
  | zz (i : ℕ)
  | ff (i : ℕ)
  deriving DecidableEq, Repr

/-- The names of a row: witnesses of move `h`; the corner; point `i` of cup `j` on the side `d` (`false` left, `true` right; in the families
T, D, C the right cups are read from right to left, in S from left to right); the named endpoint of slot `j` when its cup is not
written down (S); point `i ≤ 4` of the witness through `H` (its point 5 is `H`). -/
inductive Nm
  | ev (h : ℕ) (s : Wn)
  | H
  | w (d : Bool) (j i : ℕ)
  | lone (d : Bool) (j : ℕ)
  | ext (i : ℕ)
  deriving DecidableEq, Repr

def Wn.code : Wn → ℕ
  | x => 0 | q => 1 | y => 2 | p => 3 | pen => 4 | sec => 5
  | mid i => 6 + i
  | zz i => 12 + i
  | ff i => 18 + i

/-- A number for each name that occurs; only used to choose one order of the arguments of symmetric variables, and for hashing. -/
def Nm.code : Nm → ℕ
  | ev h s => 32 * h + s.code
  | H => 128
  | ext i => 129 + i
  | lone d j => 136 + 8 * d.toNat + j
  | w d j i => 160 + 64 * d.toNat + 8 * j + i

instance : Hashable Nm := ⟨fun a => hash a.code⟩

/-! ### Rows -/

/-- A row of the ledger. -/
structure Row where
  shape : Shape
  /-- mode bit 1: `pen` and `sec` are written down for all moves -/
  ps : Bool := false
  /-- mode bit 2: `mid` is written down for all moves b, c -/
  mids : Bool := false
  /-- mode bit 4: in P the third move is written down in full too, in S all cups of the slots are -/
  big : Bool := false
  /-- the clauses `dense` (families D and C) -/
  dense : Bool := false
  /-- flag f -/
  fan : Bool := false
  deriving DecidableEq, Repr

namespace Row

variable (R : Row)

/-- All recorded moves. -/
def moves : List Move :=
  match R.shape with
  | .four w m => w ++ [m]
  | .shared w _ => w
  | .split w .. => w

/-- `tailfull`: both extra cups of move `h` are written down. -/
def full (h : ℕ) : Bool :=
  match R.shape with
  | .four .. => h == 3 || (R.big && h == 2)
  | _ => false

def hasPS (h : ℕ) : Bool := R.full h || R.ps
def hasMid (h : ℕ) (m : Move) : Bool := m != .a && (R.full h || R.mids)

/-- The witnesses of move `h` that are written down. -/
def wns (h : ℕ) (m : Move) : List Wn :=
  let l1 : List Wn := [.x, .q, .y, .p]
  let l2 : List Wn := if R.hasMid h m then [.mid 1, .mid 2, .mid 3, .mid 4] else []
  let l3 : List Wn := if R.hasPS h then [.pen, .sec] else []
  let l4 : List Wn := if R.full h then [.zz 0, .zz 1, .zz 2, .zz 3, .ff 2, .ff 3, .ff 4, .ff 5] else []
  l1 ++ l2 ++ l3 ++ l4

/-- The names of move `h`. -/
def frame (h : ℕ) (m : Move) : List Nm := (R.wns h m).map (.ev h)

/-- The roles of the slots (S). -/
def slots : List Role :=
  match R.shape with
  | .shared _ s => s
  | _ => []

/-- The witness through `H`. -/
def inci : Inc :=
  match R.shape with
  | .split _ _ _ i .. => i
  | _ => .none

/-- The witness lies on the side `d`. -/
def extOn (d : Bool) : Bool := R.inci == if d then .startsAt else .endsAt

/-- The number of cups written down on the side `d`. -/
def cups (d : Bool) : ℕ :=
  match R.shape with
  | .four .. => 0
  | .shared _ s => if R.big then s.length else 1
  | .split _ k l .. => if d then l else k

/-- The names on the side `d` (the program's `wing[d]`). -/
def wing (d : Bool) : List Nm :=
  ((List.range (R.cups d)).flatMap fun j => (List.range 6).map fun i => .w d j i) ++
    ((List.range R.slots.length).filter (Nat.ble (R.cups d) ·)).map (.lone d ·) ++
    if R.extOn d then (List.range 5).map .ext else []

/-- The names from the split on: `H` and the sides. -/
def base : List Nm :=
  match R.shape with
  | .four .. => []
  | _ => .H :: (R.wing false ++ R.wing true)

/-- The names after move `h`: those of the later moves and of the split (`last[h] … stop[h]-1`). -/
def later (h : ℕ) : List Nm :=
  (R.moves.zipIdx.filter fun x => Nat.blt h x.2).flatMap (fun x => R.frame x.2 x.1) ++ R.base

/-- All names. -/
def names : List Nm := R.moves.zipIdx.flatMap (fun x => R.frame x.2 x.1) ++ R.base

/-- `true` in the family S, where the right cups are read from left to right. -/
def isS : Bool :=
  match R.shape with
  | .shared .. => true
  | _ => false

/-- The named endpoint of slot `j` on the side `d` (`slot[j].lr[d]`). -/
def slotEnd (d : Bool) (j : ℕ) (r : Role) : Nm :=
  if j < R.cups d then .w d j (if r = .last then 5 else 0) else .lone d j

/-- `st[i]`: a marked start. -/
def st : Nm → Bool
  | .ev _ .x => true
  | .ev _ .y => true
  | .ev _ (.zz 0) => true
  | .ev .. => false
  | .H => R.inci == .startsAt
  | .w d _ i => if d && !R.isS then i == 5 else i == 0
  | .lone _ j => R.slots[j]? == some .start
  | .ext i => i == 0 && R.inci == .endsAt

/-- `en[i]`: a marked end. -/
def en : Nm → Bool
  | .ev _ .q => true
  | .ev _ .p => true
  | .ev _ (.ff 5) => true
  | .ev .. => false
  | .H => R.inci == .endsAt
  | .w d _ i => if d && !R.isS then i == 0 else i == 5
  | .lone _ j => R.slots[j]? == some .last
  | .ext i => i == 0 && R.inci == .startsAt

/-- `st` or `en`, by the role. -/
def mark (d : Bool) (i : Nm) : Bool := if d then R.en i else R.st i

end Row

/-- `mid[h][i]`. -/
def midN (h : ℕ) (m : Move) (i : ℕ) : Nm :=
  if i = 0 then .ev h (if m = .b then .x else .y) else if i = 5 then .ev h (if m = .b then .q else .p) else .ev h (.mid i)

/-- `zz[h][i]`: the cup that ends at `q` (a, c) or `p` (b). -/
def zzN (h : ℕ) (m : Move) (i : ℕ) : Nm :=
  if i = 4 then .ev h .pen else if i = 5 then .ev h (if m = .b then .p else .q) else .ev h (.zz i)

/-- `ff[h][i]`: the cup that starts at `y` (a, b) or `x` (c). -/
def ffN (h : ℕ) (m : Move) (i : ℕ) : Nm :=
  if i = 0 then .ev h (if m = .c then .x else .y) else if i = 1 then .ev h .sec else .ev h (.ff i)

/-- Point `i` of the witness through `H`. -/
def extN (i : ℕ) : Nm := if i = 5 then .H else .ext i

/-! ### The comparisons known from the choice of the names -/

namespace Row

variable (R : Row)

/-- The comparisons `force(i,j)` of one move. -/
def forceEv (h : ℕ) (m : Move) : List (Nm × Nm) :=
  let e : Wn → Nm := .ev h
  (if R.full h then
    ((List.range 5).flatMap fun j => [(zzN h m j, zzN h m (j + 1)), (ffN h m j, ffN h m (j + 1))]) ++
      match m with
      | .a => []
      | .b => [(e .q, zzN h m 0)]
      | .c => [(ffN h m 5, e .y)]
   else []) ++
  (if R.hasMid h m then (List.range 5).map fun i => (midN h m i, midN h m (i + 1)) else []) ++
  match m with
  | .a => [(e .x, e .q), (e .q, e .y), (e .y, e .p)] ++ (R.later h).map (fun j => (e .x, j)) ++
      if R.hasPS h then [(e .x, e .pen), (e .pen, e .q), (e .y, e .sec), (e .sec, e .p)] else []
  | .b => [(e .x, e .q), (e .q, e .y), (e .q, e .p)] ++ (R.later h).map (fun j => (e .q, j)) ++
      if R.hasPS h then [(e .q, e .pen), (e .pen, e .p), (e .y, e .sec)] else []
  | .c => [(e .y, e .p), (e .x, e .y), (e .q, e .y)] ++ (R.later h).map (fun j => (j, e .y)) ++
      if R.hasPS h then [(e .pen, e .q), (e .x, e .sec), (e .sec, e .y)] else []

/-- Swap for the right side of T, D, C, which is read from right to left. -/
def prior (d : Bool) (i j : Nm) : Nm × Nm := if d && !R.isS then (j, i) else (i, j)

/-- The comparisons of a side: `prefixorder`, `splitorder`. -/
def forceSide (d : Bool) : List (Nm × Nm) :=
  (R.wing d).map (fun i => if d then (.H, i) else (i, .H)) ++
  ((List.range (R.cups d)).flatMap fun j => (List.range 5).map fun i => R.prior d (.w d j i) (.w d j (i + 1))) ++
  (if R.isS then [] else (List.range (R.cups d - 1)).map fun j => R.prior d (.w d j 0) (.w d (j + 1) 0)) ++
  if R.extOn d then (List.range 5).map fun i => R.prior d (extN i) (extN (i + 1)) else []

/-- All comparisons `force(i,j)`. -/
def forced : List (Nm × Nm) :=
  R.moves.zipIdx.flatMap (fun x => R.forceEv x.2 x.1) ++ R.forceSide false ++ R.forceSide true

end Row

/-- One round of the closure: everything before `k` is before everything after `k`. -/
def closeAt (N : List Nm) (T : Std.HashSet (Nm × Nm)) (k : Nm) : Std.HashSet (Nm × Nm) :=
  (N.filter fun i => T.contains (i, k)).foldl (fun S i =>
    (N.filter fun j => T.contains (k, j)).foldl (fun S j => S.insert (i, j)) S) T

/-- The transitive closure. -/
def closure (N : List Nm) (E : List (Nm × Nm)) : Std.HashSet (Nm × Nm) :=
  N.foldl (closeAt N) (E.foldl (fun S e => S.insert e) ∅)

/-- A row with its names and the table of the known comparisons. -/
structure Tab where
  R : Row
  N : List Nm
  T : Std.HashSet (Nm × Nm)

def Row.tab (R : Row) : Tab := ⟨R, R.names, closure R.names R.forced⟩

/-! ### Variables and literals -/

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
  /-- some selected point before `j` makes a cup with `j, k`; without use -/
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
  /-- the common start label (end label for `d`) of move `h` is number `c` of the list 21, 22, 31, 32, 33 -/
  | sel (h : ℕ) (d : Bool) (c : ℕ)
  /-- the label occurs among the selected names (`tagbudget`: only from right to left) -/
  | mark (d : Bool) (h a : ℕ)
  /-- the label occurs among the selected names (`degrees`: both directions) -/
  | occ (d : Bool) (h a : ℕ)
  /-- some name `h` of the side `d` makes a cup `h, i, j` (`fans`) -/
  | act (d : Bool) (i j : Nm)
  /-- `i` and `j` both have the label `(h, a)` -/
  | both (d : Bool) (i j : Nm) (h a : ℕ)
  /-- `i` and `j` have the same label -/
  | same (d : Bool) (i j : Nm)
  deriving DecidableEq, Repr

abbrev L := Lit Var
abbrev Clause := List L

/-- The six labels with positive second digit. -/
def six : List (ℕ × ℕ) := [(1, 1), (2, 1), (2, 2), (3, 1), (3, 2), (3, 3)]

/-- The five labels of `repeated`. -/
def fiveTags : List (ℕ × ℕ) := [(2, 1), (2, 2), (3, 1), (3, 2), (3, 3)]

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

/-- All triples of the six points are cups. -/
def cupC (r : ℕ → Nm) : List Clause :=
  (List.range 6).flatMap fun i => (List.range 6).flatMap fun j => (List.range 6).flatMap fun k =>
    if i < j ∧ j < k then [[sg (r i) (r j) (r k)]] else []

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

/-- The names that may be after `i`. -/
def aft (i : Nm) : List Nm := T.N.filter (T.ok i ·)

/-! ### `order` -/

/-- Exactly one of before, after, equal; substitution of equals; transitivity. -/
def orderF (i j : Nm) : List Clause :=
  if i = j then [] else
  (if i.code < j.code then
    [[T.lt i j, T.lt j i, T.eq i j], [(T.lt i j).not, (T.lt j i).not], [(T.lt i j).not, (T.eq i j).not],
      [(T.lt j i).not, (T.eq i j).not]] else []) ++
  T.N.flatMap fun k => if i = k ∨ j = k then [] else
    [[(T.lt i j).not, (T.lt j k).not, T.lt i k], [(T.eq i j).not, (T.lt j k).not, T.lt i k],
      [(T.eq i j).not, (T.lt k j).not, T.lt k i]] ++
    if isF (T.eq i j) then [] else T.N.flatMap fun l =>
      if k.code < l.code ∧ l ≠ i ∧ l ≠ j then [[(T.eq i j).not, (sg i k l).not, sg j k l]] else []

/-- The chord at a move a, the corner at moves b, c, for all names live at that move. -/
def eventF (h : ℕ) (m : Move) : List Clause :=
  let x := Nm.ev h .x
  let q := Nm.ev h .q
  let y := Nm.ev h .y
  let p := Nm.ev h .p
  let V := T.R.frame h m ++ T.R.later h
  match m with
  | .a => V.flatMap fun j => if j = x ∨ j = p then [] else
      [[(T.lt p j).not], [(T.lt j x).not], [(T.lt x j).not, (T.lt j p).not, sg x j p]]
  | .b => (List.range (if T.R.hasMid h m then 5 else 1)).flatMap fun i => V.flatMap fun j =>
      if T.ok q j then [[(T.lt q j).not, (sg (midN h m i) q j).not]] else []
  | .c => ((List.range 6).filter (Nat.ble (if T.R.hasMid h m then 1 else 5) ·)).flatMap fun i => V.flatMap fun j =>
      if T.ok j y then [[(T.lt j y).not, (sg j y (midN h m i)).not]] else []

/-! ### `ranks` -/

/-- Thresholds are nested; `I + O ≤ 6`, `D + W ≤ 5`. -/
def rank1 (i j : Nm) : List Clause :=
  [true, false].flatMap fun u =>
    ([2, 3, 4, 5, 6].flatMap fun r => [[(T.inc u i j r).not, T.inc u i j (r - 1)], [(T.out u i j r).not, T.out u i j (r - 1)]]) ++
    [2, 3, 4, 5].flatMap fun r =>
      if r < top u then [[(T.inc u i j r).not, (T.out u i j (top u + 1 - r)).not]] else []

/-- Nonextension at a marked start `j` and a marked end `i`. -/
def rank2 (i j : Nm) : List Clause :=
  (if T.R.st j then [[(T.inc false i j 4).not], [(T.lt i j).not, T.out false i j 2]] else []) ++
  if T.R.en i then [[(T.out false i j 4).not], [(T.lt i j).not, T.inc false i j 2]] else []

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
  if T.ok i j then T.rank1 i j ++ T.rank2 i j ++ T.N.flatMap fun k =>
    (if T.ok i k && T.ok j k then T.rank3 i j k else []) ++ T.rank4 i j k
  else []

/-! ### `edge`, `young`, tags -/

def edgeF (i j : Nm) : List Clause :=
  (if T.R.en j then [[(T.lt j i).not, .pos (.before i)]] else []) ++
  (if T.R.st j then [[(T.lt i j).not, .pos (.after i)]] else []) ++
  if T.ok i j then
    [[.neg (.before i), (T.out true i j 4).not, T.inc false i j 3], [.neg (.after j), (T.inc true i j 4).not, T.out false i j 3]]
  else []

/-- Edge into `j` (out of `j` for `d`): `lt`, and the rank of the edge between `i` and `j` on the side of `i`. -/
def lt' (d : Bool) (i j : Nm) : L := if d then T.lt j i else T.lt i j
def rnk (d u : Bool) (i j : Nm) (r : ℕ) : L := if d then T.out u j i r else T.inc u i j r

/-- The diagram of `i`. -/
def young1 (d : Bool) (i : Nm) : List Clause :=
  ([1, 2, 3, 4, 5].flatMap fun r => [1, 2, 3, 4].flatMap fun e =>
    let a : L := (cell d i r e).not
    (if 1 < r then [[a, cell d i (r - 1) e]] else []) ++ (if 1 < e then [[a, cell d i r (e - 1)]] else []) ++
    (if T.R.mark d i ∧ e = 4 then [[a]] else []) ++
    if r = 4 ∧ e = 3 then [[a, .neg (if d then .before i else .after i)]] else []) ++
  (if T.R.mark d i then [[cell d i 2 1]] else []) ++
  if T.R.mark (!d) i then [[cell d i 5 1]] else []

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

/-! ### `fixed` -/

/-- `exacttag(v,d,h,a,g)`. -/
def exactC (v : Nm) (d : Bool) (t : ℕ × ℕ) (g : L) : List Clause :=
  [[g.not, cell d v 1 t.1], [g.not, (cell d v 1 (t.1 + 1)).not], [g.not, cell d v 2 t.2], [g.not, (cell d v 2 (t.2 + 1)).not]] ++
  T.N.flatMap fun u =>
    (if isF (T.lt' d u v) then [] else
      [[g.not, (T.rnk d false u v (t.1 + 1)).not], [g.not, (T.rnk d true u v 2).not, (T.rnk d false u v (t.2 + 1)).not]]) ++
    if isF (T.lt' d v u) then [] else
      [[g.not, (T.rnk d false v u (t.1 + 2)).not],
        [g.not, (T.lt' d v u).not, T.rnk d true v u 2, T.rnk d false v u (t.1 + 1)],
        [g.not, (T.lt' d v u).not, T.rnk d true v u 3, T.rnk d false v u (t.2 + 1)]]

/-- `repeated(i,j,d,hi)` at move `h`. -/
def repeatedC (h : ℕ) (i j : Nm) (d hi : Bool) : List Clause :=
  (if hi then [1, 3, 4] else [0, 1, 2, 3, 4]).map (fun c => .pos (.sel h d c)) ::
    [if d then T.out true i j 3 else T.inc true i j 3] ::
    fiveTags.zipIdx.flatMap fun x => [i, j].flatMap fun v => T.exactC v d x.1 (.pos (.sel h d x.2))

def fixedF (h : ℕ) (m : Move) : List Clause :=
  let x := Nm.ev h .x
  let q := Nm.ev h .q
  let y := Nm.ev h .y
  let p := Nm.ev h .p
  (if T.R.hasMid h m then cupC (midN h m) else []) ++
  (if T.R.hasPS h then [[T.out true (if m = .c then x else y) (.ev h .sec) 5], [T.inc true (.ev h .pen) (if m = .b then p else q) 5]]
    else []) ++
  (if T.R.full h then cupC (zzN h m) ++ cupC (ffN h m) else []) ++
  T.repeatedC h x y false (m == .a) ++ T.repeatedC h q p true (m == .a) ++
  match m with
  | .a => [[sg x q y], [sg q y p], [T.inc false x q 3], [T.out false y p 3], [T.out true x q 4], [T.inc true y p 4]]
  | .b => [[.pos (.sixTo x q)]]
  | .c => [[.pos (.sixTo y p)]]

/-! ### `pairpay` -/

def pairF (h : ℕ) (m : Move) : List Clause :=
  if m ≠ .a ∨ T.R.later h = [] then [] else
  let x := Nm.ev h .x
  let p := Nm.ev h .p
  let A := (tag false x (3, 3)).not
  let B := (tag true p (3, 3)).not
  [A, B] :: (T.R.later h).flatMap fun j =>
    [[A, T.lt j p], [B, T.lt j p]] ++ [(2, 2), (3, 2), (3, 3)].flatMap fun t =>
      (if T.R.st j then [[B, (tag false x t).not, (tag false j t).not]] else []) ++
      if T.R.en j then [[A, (tag true p t).not, (tag true j t).not]] else []

/-! ### The split -/

/-- The corner `H`, for `prefixfixed` and `splitfixed`. -/
def cornerC : List Clause :=
  (T.R.wing false).flatMap fun i => (T.R.wing true).map fun j => [(sg i .H j).not]

/-- Strict left ends (right starts): first digit 3, positive turns to `H`. -/
def highC (d : Bool) : List Clause :=
  (T.R.wing d).flatMap fun i => if T.R.mark (!d) i then
    [cell (!d) i 1 3] :: (T.R.wing d).flatMap fun j => if j = i then [] else [[(T.lt' d i j).not, sg i j .H]] else []

def cupsC (d : Bool) : List Clause := (List.range (T.R.cups d)).flatMap fun j => cupC (.w d j)

/-- The shared labels of `prefixfixed`. -/
def slotC : List Clause :=
  T.R.slots.zipIdx.flatMap fun s =>
    let d := s.1 == .last
    let x := T.R.slotEnd false s.2 s.1
    let y := T.R.slotEnd true s.2 s.1
    [if d then T.out true x y 3 else T.inc true x y 3] :: [(3, 1), (3, 2), (3, 3)].map (tag d x ·) ::
      [(3, 1), (3, 2), (3, 3)].flatMap fun t => [(tag d x t).not, tag d y t] ::
        (T.R.slots.zipIdx.filter fun e => e.2 < s.2 ∧ e.1 = s.1).map fun e =>
          [(tag d x t).not, (tag d (T.R.slotEnd false e.2 e.1) t).not]

/-- The sublists of length `n`. -/
def choose {α : Type} : ℕ → List α → List (List α)
  | 0, _ => [[]]
  | _ + 1, [] => []
  | n + 1, a :: l => (choose n l).map (a :: ·) ++ choose (n + 1) l

theorem mem_choose {α : Type} : ∀ {n : ℕ} {l v : List α}, v ∈ choose n l ↔ v.Sublist l ∧ v.length = n
  | 0, l, v => by
    simp only [choose, List.mem_singleton, List.length_eq_zero_iff]
    exact ⟨fun h => ⟨h ▸ List.nil_sublist l, h⟩, fun h => h.2⟩
  | n + 1, [], v => by
    simp only [choose, List.not_mem_nil, List.sublist_nil, false_iff, not_and]
    rintro rfl h
    simp at h
  | n + 1, a :: l, v => by
    simp only [choose, List.mem_append, List.mem_map, mem_choose, List.sublist_cons_iff]
    constructor
    · rintro (⟨w, ⟨h1, h2⟩, rfl⟩ | ⟨h1, h2⟩)
      · exact ⟨Or.inr ⟨w, rfl, h1⟩, by simp [h2]⟩
      · exact ⟨Or.inl h1, h2⟩
    · rintro ⟨h1 | ⟨w, rfl, h1⟩, h2⟩
      · exact Or.inr ⟨h1, h2⟩
      · exact Or.inl ⟨w, ⟨h1, by simpa using h2⟩, rfl⟩

/-- All role labels. -/
def roles : List (Bool × ℕ × ℕ) := six.map (false, ·) ++ six.map (true, ·)

/-- `tagbudget`: at most `limit` labels on the selected names. -/
def budgetC (limit : ℕ) : List Clause :=
  (roles.flatMap fun t => (T.R.base.filter (T.R.mark t.1 ·)).map fun i =>
    [(tag t.1 i t.2).not, .pos (.mark t.1 t.2.1 t.2.2)]) ++
  (choose (limit + 1) roles).map fun v => v.map fun t => .neg (.mark t.1 t.2.1 t.2.2)

/-- Cap rank of an edge of a path, read from its side: incoming on the left, outgoing on the right. -/
def D (d : Bool) (i j : Nm) (r : ℕ) : L := T.rnk d false i j r

/-- The path properties in `splitfixed`, for the paths `j ≠ k` of the side `d`. -/
def pathC (d : Bool) (j k : ℕ) : List Clause :=
  let r : ℕ → Nm := .w d j
  let t : ℕ → Nm := .w d k
  let high := cell d (r 0) 1 3
  let nf := T.D d (r 2) (r 3) 2
  [[(T.eq (r 4) (t 4)).not], [(T.eq (r 5) (t 5)).not], [(T.lt' d (r 5) (t 5)).not, T.lt' d (r 4) (t 4)],
    [(T.lt' d (r 4) (t 4)).not, sg (r 4) (t 4) .H],
    [high.not, (cell d (t 0) 1 3).not, (T.lt' d (r 0) (t 0)).not, T.lt' d (r 1) (t 1)],
    [nf, T.D d (t 2) (t 3) 2, (T.eq (r 2) (t 2)).not], [nf.not, (T.D d (t 2) (t 3) 2).not, (T.eq (r 3) (t 3)).not]] ++
  [1, 2, 3].map fun q =>
    [(T.eq (r q) (t q)).not, (sg (r (q - 1)) (r q) (t (q + 1))).not, (sg (t (q - 1)) (t q) (r (q + 1))).not]

def pathsC (d : Bool) : List Clause :=
  (List.range (T.R.cups d)).flatMap fun j =>
    [(cell d (.w d j 0) 1 3).not, T.D d (.w d j 0) (.w d j 1) 4] ::
      (List.range (T.R.cups d)).flatMap fun k => if j = k then [] else T.pathC d j k

/-! ### `dense` -/

/-- A path of the side `d` on which there is only one, and the witness, are protected from flag d. -/
def droppable : Nm → Bool
  | .w d _ _ => T.R.cups d != 1
  | _ => false

/-- `degrees`. -/
def degreesC (limit : ℕ) : List Clause :=
  (roles.flatMap fun t =>
    let vs := T.R.base.filter (T.R.mark t.1 ·)
    let o : L := .pos (.occ t.1 t.2.1 t.2.2)
    vs.map (fun i => [(tag t.1 i t.2).not, o]) ++ [o.not :: vs.map (tag t.1 · t.2)] ++
    (vs.filter T.droppable).map fun i => vs.map fun j => if j = i then (tag t.1 j t.2).not else tag t.1 j t.2) ++
  (choose (13 - limit) roles).map fun v => v.map fun t => .pos (.occ t.1 t.2.1 t.2.2)

/-- `same(i,j,d)`: the definition. -/
def sameC (d : Bool) (i j : Nm) : List Clause :=
  (six.flatMap fun t =>
    let c : L := .pos (.both d i j t.1 t.2)
    [[(tag d i t).not, (tag d j t).not, c], [c.not, tag d i t], [c.not, tag d j t], [c.not, .pos (.same d i j)]]) ++
  [.neg (.same d i j) :: six.map fun t => .pos (.both d i j t.1 t.2)]

/-- The clauses of `dense` for the paths `j ≠ k` of the side `d`. -/
def denseC (d : Bool) (j k : ℕ) : List Clause :=
  let r : ℕ → Nm := .w d j
  let t : ℕ → Nm := .w d k
  let lt := T.lt' d (r 0) (t 0)
  [[(T.eq (r 4) (t 5)).not], [(T.lt' d (t 5) (r 1)).not, T.D d (r 1) (r 2) 3],
    [(cell d (r 0) 1 3).not, (T.eq (r 1) (t 0)).not]] ++
  if isF lt then [] else
    sameC d (r 0) (t 0) ++ sameC (!d) (r 5) (t 5) ++
    [[.neg (.same d (r 0) (t 0)), lt.not, T.rnk d true (r 0) (t 0) 3],
      [.neg (.same d (r 0) (t 0)), .neg (.same (!d) (r 5) (t 5)), lt.not, (T.lt' d (t 0) (r 5)).not]]

/-- `fans`. -/
def fansC (d : Bool) : List Clause :=
  let W := T.R.wing d
  let ok3 := fun i j k => if d then T.ok k j && T.ok k i && T.ok j i else T.ok i j && T.ok i k && T.ok j k
  W.flatMap fun i => W.flatMap fun j => if isF (T.lt' d i j) then [] else
    (W.flatMap fun h => if ok3 h i j then
      [[(T.lt' d h i).not, (T.lt' d i j).not, (sg h i j).not, .pos (.act d i j)]] else []) ++
    W.flatMap fun k => if ok3 i j k then
      [[.neg (.act d i j), (T.lt' d i j).not, (T.lt' d j k).not, (sg i j k).not, (T.D d i j 3).not, (T.D d j k 2).not]] else []

/-- `dense` without `degrees`. -/
def densesC (d : Bool) : List Clause :=
  (if T.R.fan && Nat.ble 4 (T.R.cups (!d)) then T.fansC d else []) ++
  (List.range (T.R.cups d)).flatMap fun j => (List.range (T.R.cups d)).flatMap fun k =>
    if j = k then [] else T.denseC d j k

/-! ### `cycle` -/

/-- Every label occurs exactly twice among the starts (ends) of the paths of the side `d`. -/
def cycleC (d : Bool) : List Clause :=
  [false, true].flatMap fun e => six.flatMap fun t =>
    let p : ℕ → L := fun j => tag (d ^^ e) (.w d j (if e then 5 else 0)) t
    let J := List.range (T.R.cups d)
    (J.map fun a => J.map fun j => if j = a then (p j).not else p j) ++
    J.flatMap fun a => J.flatMap fun b => J.flatMap fun c =>
      if a < b ∧ b < c then [[(p a).not, (p b).not, (p c).not]] else []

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
  if T.ok i j then T.N.flatMap fun k => if T.ok i k && T.ok j k then
    T.N.flatMap fun l => if T.ok i l && T.ok j l && T.ok k l then T.path1 i j k l else [] else []
  else []

/-! ### The formula -/

/-- The clauses of the moves. -/
def movesC : List Clause :=
  T.R.moves.zipIdx.flatMap fun x => T.eventF x.2 x.1 ++ T.fixedF x.2 x.1 ++ T.pairF x.2 x.1

/-- The clauses of the split. -/
def splitC : List Clause :=
  match T.R.shape with
  | .four .. => []
  | .shared .. => T.cornerC ++ T.highC false ++ T.highC true ++ T.cupsC false ++ T.cupsC true ++ T.slotC
  | .split _ _ _ i limit tight cyc =>
    T.cornerC ++ T.highC false ++ T.highC true ++ T.cupsC false ++ T.cupsC true ++ T.budgetC limit ++
    (if i = .none then [] else cupC extN) ++ T.pathsC false ++ T.pathsC true ++
    (if T.R.dense then (if tight then T.degreesC limit else []) ++ T.densesC false ++ T.densesC true else []) ++
    match cyc with
    | none => []
    | some s => T.cycleC (s == .R)

/-- The clauses for one name. -/
def oneF (i : Nm) : List Clause :=
  T.young1 false i ++ T.young1 true i ++ young3 i ++ tagF false i ++ tagF true i

/-- The clauses for two names. -/
def twoF (i j : Nm) : List Clause :=
  T.orderF i j ++ T.ranksF i j ++ T.edgeF i j ++ T.young2 false i j ++ T.young2 true i j ++ T.pathsF i j

/-- All clauses. -/
def clauses : List Clause :=
  T.movesC ++ T.splitC ++ T.N.flatMap T.oneF ++ T.N.flatMap fun i => T.N.flatMap (T.twoF i)

end Tab

/-- **The formula of a row.** -/
def formula (R : Row) : List Clause := R.tab.clauses

end Heptagon.Cover22
