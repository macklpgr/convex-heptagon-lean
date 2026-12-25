/-
Copyright (c) 2026 Wilhelm Klopp. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AI systems (Claude, by Anthropic), directed by Wilhelm Klopp
-/
module

public import Heptagon.Peel

/-!
# The interface between geometry and formulas

After "Twenty-two points meet every six-cup, and an upper bound for the convex heptagon problem" (hexagonmath.org/2612.07752).

What the geometry gives for a failure of the 22-point transversal, without any formula. All points are points of `Q` and may
coincide unless an order is stated. Ranks and labels are those of the whole of `Q` (`Labels.lean`):
the paper's `I(x,y)` is `rk cup Q x y`, `D` is `rk (neg cup) Q`, `O` is `rkO cup Q`, `W` is `rkE cup Q`; the paper's `L(y)` is
`lab cup Q y`, the paper's `R(p)` is `labR cup Q p`.

* `Ambient`: four-point rule, no 6-cap, no convex 7-gon.
* `pts F`: the live points of a live family `F`. `SixIn cup F r`: a genuine 6-cup `r 0 < … < r 5` of live points whose
  first (last) point is a live start (end); it need not be a member of `F`.
* `EventA`, `AfterA`, `EventB`, `EventC` (`EventB` read from right to left), `Event`, `Past`: the charged moves.
* `Corner`: the genuine split at `H`; `left F H`, `right F H`: the strict sides.
* `SideFacts`, `Paths`, `Wit`: facts on the strict left side, on `k` sorted paths there, a cup of the family with last point `H`.
  For the right side the same structures over `Pᵒᵈ`, `rev cup`: there `r 0` is the END of a path and `r 5` its start, and the
  paths are numbered from right to left, as in the generator.
* `Slots`: labels in common (family S).
* `Shape`, `Conf`: the configurations of the rows. The mode digit of a key and the flag f do not occur: they only
  choose which names and clauses are written down.

-/

@[expose] public section

open Finset

namespace Heptagon.Cover22

open FourCap

variable {P : Type*} [LinearOrder P]

/-! ### Setting -/

/-- `Q` in the plane without 6-caps and without convex 7-gons. -/
structure Ambient (cup : P → P → P → Prop) (Q : Finset P) : Prop where
  /-- Along the four triples of `i < j < k < l`, in the order ijk, ijl, ikl, jkl, there is at most one change of sign. -/
  rule : FourPointRule cup
  /-- `Q` is a set without a 6-cap. -/
  noCap : NoCap cup 6 Q
  /-- "... and no seven points in convex position": A cup and a cap with common ends are the two sides of a convex polygon; together they have at most eight points. -/
  noGon : NoGon cup Q

/-- The live points: A point is live if it lies on a cup of the current family. -/
def pts (F : Finset (Finset P)) : Finset P := F.biUnion id

theorem mem_pts {F : Finset (Finset P)} {d : P} : d ∈ pts F ↔ ∃ D ∈ F, d ∈ D := by simp [pts]

/-- A 6-cup of live points from a live start to a live end. Members of `F` give one; so do the paths (The selected paths are 6-cups whose first and last points are a first and a last point of members of the family; the paths need not be members.). -/
structure SixIn (cup : P → P → P → Prop) (F : Finset (Finset P)) (r : Fin 6 → P) : Prop where
  mono : StrictMono r
  isCup : ∀ i j k : Fin 6, i < j → j < k → cup (r i) (r j) (r k)
  live : ∀ i, r i ∈ pts F
  start : r 0 ∈ starts F
  last : r 5 ∈ ends F

/-! ### The charged moves -/

/-- The three moves: `a` deletes an extreme point (or both), `b` an upper corner with nothing strictly to its left,
`c` an upper corner with nothing strictly to its right. -/
inductive Move
  | a | b | c
  deriving DecidableEq, Repr

/-- A charged move: the live family `F` before it (free deletions exhausted), the family `G` right after its deletion, and the
four witnesses. `x`, `y` are starts with the same label, `q`, `p` ends with the same label. -/
structure Event (P : Type*) where
  F : Finset (Finset P)
  G : Finset (Finset P)
  x : P
  q : P
  y : P
  p : P

section Facts

variable (cup : P → P → P → Prop) [∀ a b c, Decidable (cup a b c)] (Q : Finset P)

/-- Move a, everything known before its deletion. This part is symmetric under reflection (`x ↔ p`, `q ↔ y`). -/
structure EventA (E : Event P) : Prop where
  /-- `F` is a nonempty family of 6-cups. (the current family). -/
  six : SixCups cup Q E.F
  /-- Free deletions are repeated as long as possible; then every label in use has at least two points in the same role, and no digit of it is 0. -/
  stuck : Stuck cup Q E.F
  /-- "Here x starts a cup and p ends one." -/
  x_start : E.x ∈ starts E.F
  p_end : E.p ∈ ends E.F
  /-- the segment from the leftmost live start `x` to the rightmost live end `p`: all live points lie between them. -/
  first : ∀ d ∈ pts E.F, E.x ≤ d
  last : ∀ d ∈ pts E.F, d ≤ E.p
  /-- Move a is used if no live point is above the segment from `x` to `p`. -/
  chord : ∀ d ∈ pts E.F, E.x < d → d < E.p → cup E.x d E.p
  /-- There is another start `y > x` with the label of `x` and another end `q < p` with the label of `p`. -/
  y_start : E.y ∈ starts E.F
  q_end : E.q ∈ ends E.F
  lab_eq : lab cup Q E.y = lab cup Q E.x
  labR_eq : labR cup Q E.q = labR cup Q E.p
  /-- These points satisfy `x < q < y < p` and form a cup. -/
  xq : E.x < E.q
  qy : E.q < E.y
  yp : E.y < E.p
  cup_xqy : cup E.x E.q E.y
  cup_qyp : cup E.q E.y E.p
  /-- The segment gives `I(y,p) ≥ 4` and `O(x,q) ≥ 4`. -/
  rank_yp : 4 ≤ rk cup Q E.y E.p
  rank_xq : 4 ≤ rkO cup Q E.x E.q
  /-- If `I(x,q) ≤ 2`, a longest cap that ends at `x` goes on to `q`, so `D(x,q) ≥ 3`; read from right to left, `W(y,p) ≥ 3`. -/
  cap_xq : 3 ≤ rk (neg cup) Q E.x E.q
  cap_yp : 3 ≤ rkE cup Q E.y E.p
  /-- So the label in common is 22, 32 or 33. -/
  lab_x : lab cup Q E.x ∈ ({(2, 2), (3, 2), (3, 3)} : Finset (ℕ × ℕ))
  labR_p : labR cup Q E.p ∈ ({(2, 2), (3, 2), (3, 3)} : Finset (ℕ × ℕ))

/-- Move a, what its deletion leaves. NOT symmetric: `x` is always deleted. The last move of family P has no such facts
(If the last move is an a, nothing about what it deletes is used.). -/
structure AfterA (E : Event P) : Prop where
  sub : E.G ⊆ E.F
  /-- "Delete x ...": "after a, all later names are strictly after x". -/
  gt : ∀ d ∈ pts E.G, E.x < d
  /-- If one of the two labels is 33, both points `x` and `p` are deleted; then all later points are strictly before p. -/
  lt_of_lab : lab cup Q E.x = (3, 3) → ∀ d ∈ pts E.G, d < E.p
  lt_of_labR : labR cup Q E.p = (3, 3) → ∀ d ∈ pts E.G, d < E.p
  /-- For `L(x) = 33`, no end with the label of `p` is left once `x` and `p` are gone. -/
  kills_labR : lab cup Q E.x = (3, 3) → ∀ e ∈ ends E.G, labR cup Q e ≠ labR cup Q E.p
  /-- The case `R(p) = 33` is the same, read from right to left. -/
  kills_lab : labR cup Q E.p = (3, 3) → ∀ s ∈ starts E.G, lab cup Q s ≠ lab cup Q E.x
  /-- If both labels are 33 and cups remain, nothing is paid; only moves that cost something are counted. -/
  not_both : E.G.Nonempty → ¬ (lab cup Q E.x = (3, 3) ∧ labR cup Q E.p = (3, 3))

/-- Move b: `q` is an upper corner, no live 6-cup lies strictly to its left, some lie strictly to its right; `q` is deleted. -/
structure EventB (E : Event P) : Prop where
  six : SixCups cup Q E.F
  /-- As for `EventA`: free deletions are exhausted. -/
  stuck : Stuck cup Q E.F
  /-- `H` is a vertex between the ends of the upper hull of the live points, so `i, H, j` is a cap for all live `i < H < j` (with q=H). -/
  corner : ∀ d ∈ pts E.F, ∀ e ∈ pts E.F, d < E.q → E.q < e → ¬ cup d E.q e
  /-- If cups are left only on the right of `H`, take `q = H` and a cup from some `x` on the left to `H`. -/
  cup_xq : ∃ r, SixIn cup E.F r ∧ r 0 = E.x ∧ r 5 = E.q
  /-- "Delete H." -/
  sub : E.G ⊆ E.F
  /-- All points that stay live lie to the right of `q`. -/
  gt : ∀ d ∈ pts E.G, E.q < d
  /-- If the move is charged, every label stays in use, so there are a start `y` with the label of `x` and an end `p` with the label of `q` among the points that stay; `y ≤ p` or `p ≤ y`. -/
  y_start : E.y ∈ starts E.G
  p_end : E.p ∈ ends E.G
  lab_eq : lab cup Q E.y = lab cup Q E.x
  labR_eq : labR cup Q E.p = labR cup Q E.q
  /-- So such a label is 21, 22, 31, 32 or 33. -/
  lab_x : lab cup Q E.x ∈ ({(2, 1), (2, 2), (3, 1), (3, 2), (3, 3)} : Finset (ℕ × ℕ))
  labR_q : labR cup Q E.q ∈ ({(2, 1), (2, 2), (3, 1), (3, 2), (3, 3)} : Finset (ℕ × ℕ))

end Facts

/-- The event read from right to left: `x ↔ p`, `q ↔ y`. -/
def Event.flip (E : Event P) : Event Pᵒᵈ := ⟨E.F, E.G, E.p, E.y, E.q, E.x⟩

/-- Move c: Move c is move b read from right to left: `y = H`, with a cup from `H` to some `p`. Here `y` is deleted, `q` and `x` survive, `L(x) = L(y)`,
`R(q) = R(p)`, and every future live point is strictly before `y`. -/
def EventC (cup : P → P → P → Prop) [∀ a b c, Decidable (cup a b c)] (Q : Finset P) (E : Event P) : Prop :=
  EventB (P := Pᵒᵈ) (rev cup) Q E.flip

section Facts

variable (cup : P → P → P → Prop) [∀ a b c, Decidable (cup a b c)] (Q : Finset P)

/-- The facts of a charged move that do not mention later moves. -/
def Event.Base : Move → Event P → Prop
  | .a, E => EventA cup Q E
  | .b, E => EventB cup Q E
  | .c, E => EventC cup Q E

/-- What later stages may use about the deletion, beyond `Event.Base`. -/
def Event.After : Move → Event P → Prop
  | .a, E => AfterA cup Q E
  | .b, _ => True
  | .c, _ => True

/-- The charged moves `w`, in this order, before the live family is `F`. The witnesses of a later event are live at all earlier events, and free moves in between do no harm. -/
structure Past (w : List Move) (F : Finset (Finset P)) where
  ev : Fin w.length → Event P
  base : ∀ i, (ev i).Base cup Q (w.get i)
  after : ∀ i, (ev i).After cup Q (w.get i)
  /-- The family at a later event is part of what the earlier deletion left. -/
  chrono : ∀ i j, i < j → (ev j).F ⊆ (ev i).G
  now : ∀ i, F ⊆ (ev i).G

end Facts

/-! ### The genuine split -/

/-- `left F H`: the cups all of whose points are before `H`; `right F H`: those after `H`. -/
def left (F : Finset (Finset P)) (H : P) : Finset (Finset P) := F.filter fun D => ∀ d ∈ D, d < H

/-- The strict right family. -/
def right (F : Finset (Finset P)) (H : P) : Finset (Finset P) := F.filter fun D => ∀ d ∈ D, H < d

section Split

variable (cup : P → P → P → Prop) [∀ a b c, Decidable (cup a b c)] (Q : Finset P)

/-- A genuine split at the live upper corner `H`. -/
structure Corner (F : Finset (Finset P)) (H : P) : Prop where
  six : SixCups cup Q F
  /-- At a split no free deletion is possible, and all selected ends have a label with second digit at least 1. -/
  stuck : Stuck cup Q F
  /-- H is an interior vertex of the upper hull of the live points: It exists since `H` is live. -/
  live : H ∈ pts F
  /-- "Every live triple i,H,j with i<H<j is negative." -/
  corner : ∀ d ∈ pts F, ∀ e ∈ pts F, d < H → H < e → ¬ cup d H e
  /-- If cups are left on both sides, that is a genuine split. -/
  left_ne : (left F H).Nonempty
  right_ne : (right F H).Nonempty

/-- Facts about all cups strictly to the left of the corner. For the right side: `SideFacts (P := Pᵒᵈ) (rev cup) Q F H`. -/
structure SideFacts (F : Finset (Finset P)) (H : P) : Prop where
  /-- "In particular every strict left end has first digit 3 in R." -/
  end_high : ∀ e ∈ ends (left F H), (labR cup Q e).1 = 3
  /-- "Also [e,i,H] is positive whenever e<i<H is live, or p,e,i,H,y,u would be a six-cap." -/
  end_turn : ∀ e ∈ ends (left F H), ∀ i ∈ pts F, e < i → i < H → cup e i H
  /-- "**Lemma.** Suppose there are at least four distinct second vertices on live six-cups strictly right of H. No live four-cup
  Y,a,b,c strictly left of H satisfies D(a,b)≥3 and D(b,c)≥2." -/
  no_fan : ∀ S : Finset P, 4 ≤ #S → (∀ s ∈ S, ∃ r, SixIn cup (right F H) r ∧ r 1 = s) →
    ∀ u ∈ pts F, ∀ a ∈ pts F, ∀ b ∈ pts F, ∀ c ∈ pts F, u < a → a < b → b < c → c < H → cup u a b → cup a b c →
      ¬ (3 ≤ rk (neg cup) Q a b ∧ 2 ≤ rk (neg cup) Q b c)

/-- `k` sorted paths on the strict left side: `r j 0, …, r j 5` are the paper's `a,b,c,z,p,e` of path `j`.
For the right side: `Paths (P := Pᵒᵈ) (rev cup) Q F H`. -/
structure Paths (F : Finset (Finset P)) (H : P) {k : ℕ} (r : Fin k → Fin 6 → P) : Prop where
  /-- The selected paths are 6-cups that start at live starts and end at live ends. -/
  six : ∀ j, SixIn cup (left F H) (r j)
  /-- The starts are different; `splitorder` "indexes the selected paths by their distinct starts". -/
  start_lt : ∀ i j, i < j → r i 0 < r j 0
  /-- "Consequently ... ends are distinct." -/
  end_ne : ∀ i j, i ≠ j → r i 5 ≠ r j 5
  /-- "Thus p cannot be shared across paths ..." -/
  pen_ne : ∀ i j, i ≠ j → r i 4 ≠ r j 4
  /-- "... and cannot be any end." -/
  pen_ne_end : ∀ i j, r i 4 ≠ r j 5
  /-- "For penultimates p<p′ the turn [p,p′,H] is positive." -/
  pen_turn : ∀ i j, r i 4 < r j 4 → cup (r i 4) (r j 4) H
  /-- "We may order the p and e together." -/
  pen_lt : ∀ i j, r i 5 < r j 5 → r i 4 < r j 4
  /-- "When h(a)=3 the edge a,b ends a five-cap and starts a six-cup." -/
  high_rank : ∀ j, (lab cup Q (r j 0)).1 = 3 → 4 ≤ rk (neg cup) Q (r j 0) (r j 1)
  /-- "Hence ... no such b can start a six-cup." -/
  high_ne_start : ∀ i j, (lab cup Q (r i 0)).1 = 3 → r i 1 ≠ r j 0
  /-- "... and such b are distinct among these paths. Order the b with the high starts by removing inversions." -/
  high_lt : ∀ i j, (lab cup Q (r i 0)).1 = 3 → (lab cup Q (r j 0)).1 = 3 → r i 0 < r j 0 → r i 1 < r j 1
  /-- "Two paths with D(c,z)=1 cannot share c, since all earlier turns into c,z are positive." -/
  c_ne : ∀ i j, i ≠ j → rk (neg cup) Q (r i 2) (r i 3) < 2 → rk (neg cup) Q (r j 2) (r j 3) < 2 → r i 2 ≠ r j 2
  /-- "Two paths with D(c,z)≥2 cannot share z either." -/
  z_ne : ∀ i j, i ≠ j → 2 ≤ rk (neg cup) Q (r i 2) (r i 3) → 2 ≤ rk (neg cup) Q (r j 2) (r j 3) → r i 3 ≠ r j 3
  /-- If two paths have the same point `v` at the same inner position, with neighbours `i, j` and `s, t`, then `i, v, t` or `s, v, j` is a cap, at the
  positions b, c, z. -/
  cross_b : ∀ i j, i ≠ j → r i 1 = r j 1 → ¬ cup (r i 0) (r i 1) (r j 2) ∨ ¬ cup (r j 0) (r j 1) (r i 2)
  cross_c : ∀ i j, i ≠ j → r i 2 = r j 2 → ¬ cup (r i 1) (r i 2) (r j 3) ∨ ¬ cup (r j 1) (r j 2) (r i 3)
  cross_z : ∀ i j, i ≠ j → r i 3 = r j 3 → ¬ cup (r i 2) (r i 3) (r j 4) ∨ ¬ cup (r j 2) (r j 3) (r i 4)

end Split

/-- with a cup of the family through `H` where the row asks for it; `H` may be its first or last point, and it may meet the paths. Here it ends at `H`; for a cup that begins there, `Wit (P := Pᵒᵈ) (rev cup)`,
with `r 5 = H` again and `r 0` its end. -/
structure Wit (cup : P → P → P → Prop) (F : Finset (Finset P)) (H : P) (r : Fin 6 → P) : Prop where
  six : SixIn cup F r
  last_eq : r 5 = H

/-! ### The configurations of the rows -/

/-- The witness codes 0, 1, 2 of a key. -/
inductive Inc
  | none | endsAt | startsAt
  deriving DecidableEq, Repr

/-- A role label in common: `start` for the paper's l, `last` for the paper's r. -/
inductive Role
  | start | last
  deriving DecidableEq, Repr

/-- The two strict sides. -/
inductive Side
  | L | R
  deriving DecidableEq, Repr

/-- The rows without the mode digit. `four w m` is family P (three charged moves `w`, then `m`); `shared w s` is family S (split
after `w`, the labels `s` in common); `split` is T, D, C: moves before, numbers of paths, witness through `H`, upper bound for the number of
labels, whether the bound is attained and no label of a droppable path can be missed (flag d), side of the cycle (family C). -/
inductive Shape
  | four (w : List Move) (m : Move)
  | shared (w : List Move) (s : List Role)
  | split (w : List Move) (k l : ℕ) (inc : Inc) (limit : ℕ) (tight : Bool) (cyc : Option Side)
  deriving DecidableEq, Repr

section Conf

variable (cup : P → P → P → Prop) [∀ a b c, Decidable (cup a b c)] (Q : Finset P)

/-- There are never four charged moves one after the other. -/
structure ConfFour (w : List Move) (m : Move) where
  E : Event P
  past : Past cup Q w E.F
  base : E.Base cup Q m

/-- "For each slot choose a cup on each strict side with that label in that role. Labels in the same role must be different across
slots." `u j`, `v j` are the cups of slot `j` on the left and on the right, both from left to right. -/
structure Slots (F : Finset (Finset P)) (H : P) (s : List Role) (u v : Fin s.length → Fin 6 → P) : Prop where
  left_six : ∀ j, SixIn cup (left F H) (u j)
  right_six : ∀ j, SixIn cup (right F H) (v j)
  lab_eq : ∀ j, s.get j = .start → lab cup Q (u j 0) = lab cup Q (v j 0)
  labR_eq : ∀ j, s.get j = .last → labR cup Q (u j 5) = labR cup Q (v j 5)
  lab_ne : ∀ i j, i < j → s.get i = .start → s.get j = .start → lab cup Q (u i 0) ≠ lab cup Q (u j 0)
  labR_ne : ∀ i j, i < j → s.get i = .last → s.get j = .last → labR cup Q (u i 5) ≠ labR cup Q (u j 5)

/-- No genuine split after three charged moves; after two, at most one label in common; after one move a, at most two. Without slots there is nothing in `u`, `v`; a strict cup on each side exists by `Corner`. -/
structure ConfShared (w : List Move) (s : List Role) where
  F : Finset (Finset P)
  H : P
  past : Past cup Q w F
  corner : Corner cup Q F H
  sideL : SideFacts cup Q F H
  sideR : SideFacts (P := Pᵒᵈ) (rev cup) Q F H
  u : Fin s.length → Fin 6 → P
  v : Fin s.length → Fin 6 → P
  slots : Slots cup Q F H s u v

/-- The labels of the selected starts, one entry per NAME: starts of the left paths `r`, of the right paths `s` (their point 5) and of the
witness `t`. The four witnesses of earlier moves are not counted: "The prefix names are excluded." -/
def startLabels {k l : ℕ} (inc : Inc) (r : Fin k → Fin 6 → P) (s : Fin l → Fin 6 → P) (t : Fin 6 → P) :
    List (ℕ × ℕ) :=
  List.ofFn (fun j => lab cup Q (r j 0)) ++ List.ofFn (fun j => lab cup Q (s j 5)) ++
    match inc with
    | .none => []
    | .endsAt => [lab cup Q (t 0)]
    | .startsAt => [lab cup Q (t 5)]

/-- The labels of the selected ends, one entry per name. -/
def endLabels {k l : ℕ} (inc : Inc) (r : Fin k → Fin 6 → P) (s : Fin l → Fin 6 → P) (t : Fin 6 → P) :
    List (ℕ × ℕ) :=
  List.ofFn (fun j => labR cup Q (r j 5)) ++ List.ofFn (fun j => labR cup Q (s j 0)) ++
    match inc with
    | .none => []
    | .endsAt => [labR cup Q (t 5)]
    | .startsAt => [labR cup Q (t 0)]

/-- The number of labels of the selection, start and end labels counted separately. -/
def numSel {k l : ℕ} (inc : Inc) (r : Fin k → Fin 6 → P) (s : Fin l → Fin 6 → P) (t : Fin 6 → P) : ℕ :=
  #(startLabels cup Q inc r s t).toFinset + #(endLabels cup Q inc r s t).toFinset

/-- Flag d: "Thus on a proposed failure the budget is reached exactly and neither label of a droppable path can disappear on removing
it." Droppable: a path "on any side with at least two". The other occurrence may be a name of the witness. -/
structure Tight {k l : ℕ} (inc : Inc) (r : Fin k → Fin 6 → P) (s : Fin l → Fin 6 → P) (t : Fin 6 → P)
    (limit : ℕ) : Prop where
  full : limit ≤ numSel cup Q inc r s t
  left_start : 2 ≤ k → ∀ j, 2 ≤ (startLabels cup Q inc r s t).count (lab cup Q (r j 0))
  left_end : 2 ≤ k → ∀ j, 2 ≤ (endLabels cup Q inc r s t).count (labR cup Q (r j 5))
  right_start : 2 ≤ l → ∀ j, 2 ≤ (startLabels cup Q inc r s t).count (lab cup Q (s j 5))
  right_end : 2 ≤ l → ∀ j, 2 ≤ (endLabels cup Q inc r s t).count (labR cup Q (s j 0))

/-- On these paths, each label of that side belongs to two ends; sorting again does not change that.
`f j`, `g j` are the start and the end label of path `j` of the side. -/
def Twice {k : ℕ} (f g : Fin k → ℕ × ℕ) : Prop :=
  (∀ j, (List.ofFn f).count (f j) = 2) ∧ ∀ j, (List.ofFn g).count (g j) = 2

/-- The rows T, D, C: a split after the moves `w`, with `k` sorted paths on the left and `l` on the right. -/
structure ConfSplit (w : List Move) (k l : ℕ) (inc : Inc) (limit : ℕ) (tight : Bool) (cyc : Option Side) where
  F : Finset (Finset P)
  H : P
  past : Past cup Q w F
  corner : Corner cup Q F H
  sideL : SideFacts cup Q F H
  sideR : SideFacts (P := Pᵒᵈ) (rev cup) Q F H
  r : Fin k → Fin 6 → P
  s : Fin l → Fin 6 → P
  /-- The witness; arbitrary if `inc = none`. -/
  t : Fin 6 → P
  pathsL : Paths cup Q F H r
  pathsR : Paths (P := Pᵒᵈ) (rev cup) Q F H s
  witL : inc = .endsAt → Wit cup F H t
  witR : inc = .startsAt → Wit (P := Pᵒᵈ) (rev cup) F H t
  /-- Each row excludes such a selection already; for C "the budget 9 is harmless". -/
  few : numSel cup Q inc r s t ≤ limit
  isTight : tight = true → Tight cup Q inc r s t limit
  cycL : cyc = some .L → Twice (fun j => lab cup Q (r j 0)) (fun j => labR cup Q (r j 5))
  cycR : cyc = some .R → Twice (fun j => lab cup Q (s j 5)) (fun j => labR cup Q (s j 0))

/-- `Q` contains a configuration of the row. -/
def Conf : Shape → Prop
  | .four w m => Nonempty (ConfFour cup Q w m)
  | .shared w s => Nonempty (ConfShared cup Q w s)
  | .split w k l inc limit tight cyc => Nonempty (ConfSplit cup Q w k l inc limit tight cyc)

end Conf

/-! ### Reading from right to left -/

section Dual

variable {cup : P → P → P → Prop} {Q : Finset P} {F : Finset (Finset P)}

theorem Ambient.ban (A : Ambient cup Q) : Ban cup Q := A.noGon.ban A.rule A.noCap

theorem Ambient.dual (A : Ambient cup Q) : Ambient (P := Pᵒᵈ) (rev cup) Q :=
  ⟨A.rule.dual, fun B hB h => A.noCap B hB (isCap_rev.1 h), A.noGon.dual⟩

theorem starts_dual : starts (P := Pᵒᵈ) F = ends F :=
  Finset.ext (α := P) fun x => Iff.trans (mem_starts (P := Pᵒᵈ) (F := F) (x := x)) (mem_ends (F := F) (p := x)).symm

theorem ends_dual : ends (P := Pᵒᵈ) F = starts F :=
  Finset.ext (α := P) fun x => Iff.trans (mem_ends (P := Pᵒᵈ) (F := F) (p := x)) (mem_starts (F := F) (x := x)).symm

theorem pts_dual : pts (P := Pᵒᵈ) F = pts F :=
  Finset.ext (α := P) fun x => Iff.trans (mem_pts (P := Pᵒᵈ) (F := F) (d := x)) (mem_pts (F := F) (d := x)).symm

theorem mem_left {H : P} {D : Finset P} : D ∈ left F H ↔ D ∈ F ∧ ∀ d ∈ D, d < H := mem_filter

theorem mem_right {H : P} {D : Finset P} : D ∈ right F H ↔ D ∈ F ∧ ∀ d ∈ D, H < d := mem_filter

theorem left_dual {H : P} : left (P := Pᵒᵈ) F H = right F H :=
  Finset.ext (α := Finset P) fun D =>
    Iff.trans (mem_left (P := Pᵒᵈ) (F := F) (H := H) (D := D)) (mem_right (F := F) (H := H) (D := D)).symm

theorem right_dual {H : P} : right (P := Pᵒᵈ) F H = left F H :=
  Finset.ext (α := Finset P) fun D =>
    Iff.trans (mem_right (P := Pᵒᵈ) (F := F) (H := H) (D := D)) (mem_left (F := F) (H := H) (D := D)).symm

theorem SixIn.dual {r : Fin 6 → P} (h : SixIn cup F r) : SixIn (P := Pᵒᵈ) (rev cup) F fun i => r i.rev where
  mono := fun _ _ hij => h.mono (Fin.rev_lt_rev.2 hij)
  isCup := fun _ _ _ hij hjk => h.isCup _ _ _ (Fin.rev_lt_rev.2 hjk) (Fin.rev_lt_rev.2 hij)
  live := fun i => by rw [pts_dual]; exact h.live _
  start := by rw [starts_dual]; exact h.last
  last := by rw [ends_dual]; exact h.start

variable [∀ a b c, Decidable (cup a b c)]

theorem lab_dual (x : P) : lab (P := Pᵒᵈ) (rev cup) Q x = labR cup Q x := rfl

theorem labR_dual (x : P) : labR (P := Pᵒᵈ) (rev cup) Q x = lab cup Q x := rfl

omit [∀ a b c, Decidable (cup a b c)] in
theorem SixCups.dual (h : SixCups cup Q F) : SixCups (P := Pᵒᵈ) (rev cup) Q F :=
  fun D hD => ⟨(h D hD).1, isCup_rev.2 (h D hD).2.1, (h D hD).2.2⟩

theorem Stuck.dual (h : Stuck cup Q F) : Stuck (P := Pᵒᵈ) (rev cup) Q F := by
  refine ⟨h.1, fun x hx => ?_, fun x hx => ?_⟩
  · rw [starts_dual] at hx ⊢
    exact h.2.2 x hx
  · rw [ends_dual] at hx ⊢
    exact h.2.1 x hx

theorem Corner.dual {H : P} (h : Corner cup Q F H) : Corner (P := Pᵒᵈ) (rev cup) Q F H where
  six := SixCups.dual h.six
  stuck := Stuck.dual h.stuck
  live := by rw [pts_dual]; exact h.live
  corner := fun d hd e he h1 h2 => by
    rw [pts_dual] at hd he
    exact h.corner e he d hd h2 h1
  left_ne := by rw [left_dual]; exact h.right_ne
  right_ne := by rw [right_dual]; exact h.left_ne

end Dual

end Heptagon.Cover22
