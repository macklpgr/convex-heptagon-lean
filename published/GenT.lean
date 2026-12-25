module

public import Sym

/-!
# The formula of T24

Lean version of `generate('T', 24)` of Ali Uyar (r2_sources.py, MIT), written in the style of
`GenM.lean` of C. Rey González (MIT). It is part of the port and new: in Uyar's project T24 is read from a
binary plan that is not part of the source.

`blocks` gives the declarations and clauses in the same order as the Python program. The names are `0..34`
(the Young diagrams in the 4 by 3 rectangle, 24 of them occupied) and `35..38` (the last four points of a
five-cup that starts at the last occupied name).
-/

@[expose] public section
namespace GenT
open Sym

/-- Atoms. `c = true` is cup, `c = false` cap. Ranks `r` count from 1, as in the Python program. -/
inductive Atom where
  | tru
  | occupied (i : Nat)
  | count (i k : Nat)
  | before (i j : Nat)
  | live (i j : Nat)
  | turn (i j k : Nat)
  | last (i : Nat)
  | incoming (c : Bool) (i j r : Nat)
  | label (i j x y : Nat)
  | outgoing (c : Bool) (i j r : Nat)
  | pred (c : Bool) (i j k r : Nat)
  | four (c : Bool) (i j k : Nat)
  | ends (c : Bool) (i k : Nat)
  deriving DecidableEq, Hashable, Repr

abbrev L := Sym.Lit Atom
abbrev E := Sym.Ev Atom
def T : L := pos .tru
def F : L := T.neg
def isF (l : L) : Bool := l == F

/-- Omits clauses with the true literal and removes false literals. -/
def add (c : List L) : List E :=
  if c.contains T then [] else [.clause (c.filter fun l => !isF l)]

/-- The 35 nonincreasing 4-tuples with entries at most 3, by area and then lexicographically. -/
def shapeList : List (List Nat) :=
  [[0,0,0,0],[1,0,0,0],[1,1,0,0],[2,0,0,0],[1,1,1,0],[2,1,0,0],[3,0,0,0],[1,1,1,1],[2,1,1,0],
   [2,2,0,0],[3,1,0,0],[2,1,1,1],[2,2,1,0],[3,1,1,0],[3,2,0,0],[2,2,1,1],[2,2,2,0],[3,1,1,1],
   [3,2,1,0],[3,3,0,0],[2,2,2,1],[3,2,1,1],[3,2,2,0],[3,3,1,0],[2,2,2,2],[3,2,2,1],[3,3,1,1],
   [3,3,2,0],[3,2,2,2],[3,3,2,1],[3,3,3,0],[3,3,2,2],[3,3,3,1],[3,3,3,2],[3,3,3,3]]

def sh (i x : Nat) : Nat := (shapeList.getD i []).getD x 0

def core : List Nat := List.range 35
def tail : List Nat := upto 35 39
def names : List Nat := List.range 39

def active (i : Nat) : L := if i < 35 then pos (.occupied i) else T

/-- For `i < j`: is it forced that `i` comes before `j`? -/
def fixed (i j : Nat) : Bool := decide (35 ≤ j) || (List.range 4).all fun x => decide (sh i x ≤ sh j x)

def ord (i j : Nat) : L :=
  if i < j then (if fixed i j then T else pos (.before i j))
  else (if fixed j i then F else (pos (.before j i)).neg)

def live (i j : Nat) : L := if isF (ord i j) then F else pos (.live i j)

/-- Possible labels (cup rank, cap rank) of a pair, both counted from 1. -/
def domain (i j : Nat) : List (Nat × Nat) :=
  (List.range 4).flatMap fun x =>
    ((upto 1 ((if j < 35 then sh j x else 4) + 1)).filter fun y => !(decide (i < 35) && decide (y ≤ sh i x))).map
      fun y => (x + 1, y)

def allowed (i j : Nat) : List (Nat × Nat) := if isF (ord i j) then [] else domain i j

/-- Threshold `r` of an incoming rank: constant, alias or variable, depending on the domain. -/
def incAux (c : Bool) (i j : Nat) (ps : List Nat) : Nat → Nat → L
  | 0, _ => F
  | n+1, r =>
    if ps.all (· < r) then F
    else if ps.all (r ≤ ·) then live i j
    else if !ps.contains r then incAux c i j ps n (r+1)
    else pos (.incoming c i j r)

def coords (c : Bool) (l : List (Nat × Nat)) : List Nat := l.map fun q => if c then q.1 else q.2

def incP (c : Bool) (i j r : Nat) : L := incAux c i j (coords c (allowed i j)) (5 - r) r

def turn (i j k : Nat) : L := let (a, b, c) := sort3 i j k; pos (.turn a b c)

/-! ### Tables: they only speed up the evaluation -/

def B : Nat := 64
def incKey (c : Bool) (i j r : Nat) : Nat := (((if c then 1 else 0) * B + i) * B + j) * 8 + r

structure Tabs where
  inc : Memo fun n => incP (n / 8 / B / B == 1) (n / 8 / B % B) (n / 8 % B) (n % 8)
  liv : Memo fun n => live (n / B) (n % B)
  alw : Memo fun n => allowed (n / B) (n % B)

def Tabs.make : Tabs := ⟨.mk' (2*B*B*8) _, .mk' (B*B) _, .mk' (B*B) _⟩

section
variable (t : Tabs)

def Tabs.I (c : Bool) (i j r : Nat) : L := t.inc.get (incKey c i j r)
def Tabs.L (i j : Nat) : GenT.L := t.liv.get (i * B + j)
def Tabs.A (i j : Nat) : List (Nat × Nat) := t.alw.get (i * B + j)

/-- Threshold `r` of an outgoing rank. -/
def Tabs.O (c : Bool) (i j r : Nat) : GenT.L :=
  if r = 1 then t.L i j
  else if 5 ≤ r ∨ isF (t.L i j) = true then F
  else pos (.outgoing c i j r)

def isTriple (i j l : Nat) : Bool := !isF (t.L i j) && !isF (t.L j l) && !isF (t.L i l)

/-- Ordered pairs in the insertion order of the Python program. -/
def pairs : List (Nat × Nat) :=
  (combs 2 names).flatMap fun | [i, j] => [(i, j), (j, i)] | _ => []

def triples : List (Nat × Nat × Nat) :=
  (combs 3 names).flatMap fun g => (perms3 g).filter fun (i, j, l) => isTriple t i j l

/-! ### Clauses, family by family -/

/-- At least `k` of the first `i` names are occupied. -/
def cnt (i k : Nat) : L := if k = 0 then T else if k ≤ i then pos (.count i k) else F

def bRow (i k : Nat) : List E :=
  (if k ≤ i+1 then [Ev.decl (.count (i+1) k)] else []) ++
  add [(cnt i k).neg, cnt (i+1) k] ++ add [(cnt i (k-1)).neg, (active i).neg, cnt (i+1) k] ++
  add [(cnt (i+1) k).neg, cnt i k, cnt i (k-1)] ++ add [(cnt (i+1) k).neg, cnt i k, active i]

/-- The first two names and one of the next two are occupied; 24 names are occupied in all. -/
def bActive : List E :=
  core.map (fun i => Ev.decl (.occupied i)) ++
  add [active 0] ++ add [active 1] ++ add [active 2, active 3] ++
  (core.flatMap fun i => (upto 1 26).flatMap fun k => bRow i k) ++
  add [cnt 35 24] ++ add [(cnt 35 25).neg]

def bLive1 (u v : Nat) : List E :=
  let o := ord u v
  if isF o then [] else
    let g : GenT.L := pos (.live u v)
    [Ev.decl (.live u v)] ++ add [g.neg, active u] ++ add [g.neg, active v] ++ add [g.neg, o] ++
    add [(active u).neg, (active v).neg, o.neg, g] ++
    (if (allowed u v).isEmpty then add [g.neg] else [])

def bLive (i j : Nat) : List E :=
  (if fixed i j then [] else [Ev.decl (.before i j)]) ++ bLive1 i j ++ bLive1 j i

def bTurn (g : List Nat) : List E :=
  (match g with | [i, j, l] => [Ev.decl (.turn i j l)] | _ => []) ++
  (perms3 g).flatMap fun (i, j, l) =>
    if isF (t.L i j) || isF (t.L j l) then []
    else add [(t.L i j).neg, (t.L j l).neg, t.L i l]

/-- The last four points form a cup. -/
def bTail : List E :=
  (combs 3 tail).flatMap fun | [i, j, k] => add [turn i j k] | _ => []

def bLast (i : Nat) : List E :=
  let z : GenT.L := pos (.last i)
  [Ev.decl (.last i)] ++ add [z.neg, active i] ++
  (core.flatMap fun j => if j != i then add [z.neg, (t.L i j).neg] else []) ++
  (combs 2 tail).flatMap fun | [j, k] => add [z.neg, turn i j k] | _ => []

def bSomeLast : List E := add (core.map fun i => pos (.last i))

def isVar (l : GenT.L) : List E :=
  match l with | ⟨true, .incoming c i j r⟩ => [Ev.decl (.incoming c i j r)] | _ => []

def bLabel (i j x y : Nat) : List E :=
  let z : GenT.L := pos (.label i j x y)
  [Ev.decl (.label i j x y)] ++ add [z.neg, t.I true i j x] ++ add [z.neg, t.I false i j y] ++
  add [z.neg, (t.I true i j (x+1)).neg] ++ add [z.neg, (t.I false i j (y+1)).neg]

def bInc (i j : Nat) : List E :=
  ([true, false].flatMap fun c => (upto 1 5).reverse.flatMap fun r =>
    let x := t.I c i j r
    let hi := t.I c i j (r+1)
    (if (coords c (t.A i j)).contains r then isVar x else []) ++ (if x != hi then add [hi.neg, x] else [])) ++
  ((t.A i j).flatMap fun q => bLabel t i j q.1 q.2) ++
  (if isF (t.L i j) then [] else
    add ((t.L i j).neg :: (t.A i j).map fun q => pos (.label i j q.1 q.2)))

/-- Each corner of the diagram of an occupied name is the label of a pair into it. -/
def bCorner (j : Nat) : List E :=
  (List.range 4).flatMap fun x =>
    if (if x < 3 then sh j (x+1) else 0) < sh j x then
      add ((active j).neg :: ((names.filter fun i =>
        i != j && (t.A i j).contains (x+1, sh j x)).map fun i => pos (.label i j (x+1) (sh j x))))
    else []

def bOut (c : Bool) (i j : Nat) : List E :=
  (upto 2 6).flatMap fun r =>
    (if 5 ≤ r ∨ isF (t.L i j) = true then [] else [Ev.decl (.outgoing c i j r)]) ++
    add [(t.O c i j r).neg, t.O c i j (r-1)] ++ add [(t.O c i j r).neg, (t.I c i j (6-r)).neg]

def bGrow (i j k : Nat) : List E :=
  [true, false].flatMap fun c =>
    let s := (turn i j k).col c
    (upto 1 5).flatMap fun r =>
      let u := t.I c i j r
      let v := t.I c j k (r+1)
      add [u.neg, (t.L j k).neg, s.neg, v] ++
      add [(t.O c j k r).neg, (t.L i j).neg, s.neg, t.O c i j (r+1)] ++
      (if 2 ≤ r then add [u.neg, (t.L j k).neg, s.neg, t.I c i k r] ++
        add [(t.I (!c) i k r).neg, (t.L i j).neg, (t.L j k).neg, s.neg, t.I (!c) i j r] else []) ++
      (if k < 35 ∧ r < 4 ∧ isF v = false ∧ isF u = false then
        let w : GenT.L := pos (.pred c i j k r)
        [Ev.decl (.pred c i j k r)] ++ add [w.neg, u] ++ add [w.neg, s] ++ add [w.neg, t.L j k] else [])

/-- A rank above 1 comes from a predecessor. -/
def bPred (c : Bool) (j k : Nat) : List E :=
  if j = k then [] else
  (upto 1 4).flatMap fun r =>
    add ((t.I c j k (r+1)).neg :: ((names.filter fun i =>
      i != j && i != k && isTriple t i j k && !isF (t.I c i j r)).map fun i => pos (.pred c i j k r)))

def bPaths (i j k : Nat) : List E :=
  [true, false].flatMap fun c =>
    let z : GenT.L := pos (.four c i j k)
    [Ev.decl (.four c i j k)] ++ add [z.neg, t.L i j] ++ add [z.neg, t.I c j k 3] ++
    add [z.neg, (turn i j k).col c] ++ [Ev.decl (.ends c i k)] ++ add [z.neg, pos (.ends c i k)]

def bPacket (i j k l : Nat) : List E :=
  let a := (t.L i j).neg; let b := (t.L j k).neg; let d := (t.L k l).neg
  let u := turn i j k; let v := turn i j l; let w := turn i k l; let x := turn j k l
  add [a, b, d, u.neg, v, w.neg] ++ add [a, b, d, u, v.neg, w] ++
  add [a, b, d, u.neg, v, x.neg] ++ add [a, b, d, u, v.neg, x] ++
  add [a, b, d, u.neg, w, x.neg] ++ add [a, b, d, u, w.neg, x] ++
  add [a, b, d, v.neg, w, x.neg] ++ add [a, b, d, v, w.neg, x] ++
  [true, false].flatMap fun c =>
    (if isF (t.I c j k 2) = false ∧ isF (t.I c k l 3) = false
      then add [a, b, d, (u.col c).neg, (x.col c).neg, pos (.four c i k l)] else []) ++
    (if isF (t.I c j k 3) = false ∧ isF (t.I c k l 4) = false
      then add [(pos (.four c i j k)).neg, d, (x.col c).neg, (pos (.ends (!c) i l)).neg] else [])

end

/-- The whole formula, in blocks and in order. -/
def blocks : List (Block Atom) :=
  let t := Tabs.make
  let ps := pairs
  let ts := triples t
  [fun (_ : Unit) => [.decl .tru, .clause [T]], fun (_ : Unit) => bActive] ++
  ((combs 2 names).map fun g (_ : Unit) => match g with | [i, j] => bLive i j | _ => []) ++
  ((combs 3 names).map fun g (_ : Unit) => bTurn t g) ++
  [fun (_ : Unit) => bTail] ++ (core.map fun i (_ : Unit) => bLast t i) ++
  [fun (_ : Unit) => bSomeLast] ++
  (ps.map fun q (_ : Unit) => bInc t q.1 q.2) ++
  (core.map fun j (_ : Unit) => bCorner t j) ++
  (ps.map fun q (_ : Unit) => bOut t true q.1 q.2) ++
  (ps.map fun q (_ : Unit) => bOut t false q.1 q.2) ++
  (ts.map fun q (_ : Unit) => bGrow t q.1 q.2.1 q.2.2) ++
  (core.map fun j (_ : Unit) => core.flatMap fun k => bPred t true j k) ++
  (core.map fun j (_ : Unit) => core.flatMap fun k => bPred t false j k) ++
  (ts.map fun q (_ : Unit) => bPaths t q.1 q.2.1 q.2.2) ++
  ((combs 4 names).map fun g (_ : Unit) =>
    (orders (fun i j => !isF (ord i j)) 4 g).flatMap fun
      | [i, j, k, l] => bPacket t i j k l | _ => [])

end GenT
