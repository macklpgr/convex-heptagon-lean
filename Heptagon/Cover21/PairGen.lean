/-
Copyright (c) 2026 Wilhelm Klopp. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AI systems (Claude, by Anthropic), directed by Wilhelm Klopp
-/
module

public import Heptagon.Cover21.IsolatedGen

/-!
# The common clauses of ordered.py and special3.py

After "Twenty-one points meet every six-cup, and ES(7) at most 66" (hexagonmath.org/2612.07818); check/details/two.md, check/details/three.md, check/assignment.md.

Both programs have the general part of isolated.py (order, ranks, chains, ties, diagrams) without any filter, for another list of names. The variables and
literals are those of IsolatedFormula.lean; here the general clauses are written for any `Tab` (`gen`), and `gen_ok` proves them for all points that satisfy `Gen`.
`clausesT B G` rewrites a group of clauses to statements about points.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.constructorNameAsVariable false

@[expose] public section

open Finset

namespace Heptagon.Cover21.Py

open Heptagon.Cnf
open Base (Nm Tab Frame isF col)
open Isolated (V L Clause up sig pin tag six6 span4 path4 path5 cl)

/-! ### Literals -/

variable (c : Tab)

def lt (i j : Nm) : L := up (c.lt i j)
def kn (i j : Nm) : Bool := c.kn i j
def ok (i j : Nm) : Bool := c.ok i j
/-- `I` (`true`), `R` (`false`) -/
def inc (u : Bool) (i j : Nm) (r : ℕ) : L := if ok c i j then up (c.inc u i j r) else .ff
/-- `O` (`true`), `W` (`false`) -/
def out (u : Bool) (i j : Nm) (r : ℕ) : L := if ok c i j then up (c.out u i j r) else .ff

/-! ### General clauses: order, ranks, chains, ties -/

def orderC (i k : Nm) : List Clause :=
  [[(lt c i k).not, (lt c k i).not]] ++ if ok c i k then c.F.names.map fun t => [(lt c i k).not, lt c i t, lt c t k] else []

def rankC (i j : Nm) : List Clause :=
  [true, false].flatMap fun u =>
    ([2, 3, 4, 5].flatMap fun r => [[(inc c u i j r).not, inc c u i j (r - 1)], [(out c u i j r).not, out c u i j (r - 1)]]) ++
    [2, 3, 4, 5].flatMap fun r => if r < Base.top u then [[(inc c u i j r).not, (out c u i j (Base.top u + 1 - r)).not]] else []

/-- One turn `i, j, k`. -/
def turnC (i j k : Nm) : List Clause :=
  let e := (lt c i j).not
  let d := (lt c j k).not
  let t := sig i j k
  ([true, false].flatMap fun u =>
    let b := cl u t
    ([1, 2, 3, 4, 5].flatMap fun z => if z < Base.top u then
      [[b.not, (inc c u i j z).not, d, inc c u j k (z + 1)], [b.not, (out c u j k z).not, e, out c u i j (z + 1)],
        [b.not, (inc c u i j z).not, d, inc c u i k z], [b, (inc c u i k z).not, e, d, inc c u i j z],
        [b.not, (out c u j k z).not, e, out c u i k z], [b, (out c u i k z).not, e, d, out c u j k z]] else []) ++
    [[(path4 u i j k).not, span4 u i k], [(path4 u i j k).not, inc c u j k 3], [(path5 u i j k).not, (span4 (!u) i k).not]]) ++
  [[e, d, (six6 i k).not, t], [(path5 true i j k).not, inc c true j k 4]]

/-- Two turns `i, j, k, l`. -/
def packC (i j k l : Nm) : List Clause :=
  let e := (lt c i j).not
  let d := (lt c j k).not
  let u := (lt c k l).not
  let t := sig i j k
  let q := sig j k l
  let y := sig i j l
  let w := sig i k l
  ([true, false].flatMap fun s =>
    [[e, d, u, (cl s t).not, cl s y, (cl s w).not], [e, d, u, (cl s t).not, cl s w, (cl s q).not],
      [e, d, u, (cl s t).not, (cl s q).not, path4 s i k l], [(path4 s i j k).not, u, (cl s q).not, path5 s i k l]]) ++
  [[(path5 true i j k).not, u, q.not, six6 i l]]

def chainC (i j : Nm) : List Clause :=
  if ok c i j then c.F.names.flatMap fun k => if ok c j k && ok c i k then
    turnC c i j k ++ c.F.names.flatMap fun l => if ok c k l && ok c i l && ok c j l then
      packC c i j k l else []
    else [] else []

/-- `same(A,B)` -/
def same (i j : Nm) (A B : L) : List Clause := [[lt c i j, lt c j i, A.not, B], [lt c i j, lt c j i, A, B.not]]

def tieC (i j : Nm) : List Clause :=
  if i.code < j.code ∧ kn c i j = false ∧ kn c j i = false then
    (c.F.names.flatMap fun k =>
      ([true, false].flatMap fun u => [2, 3, 4, 5].flatMap fun z =>
        same c i j (inc c u i k z) (inc c u j k z) ++ same c i j (inc c u k i z) (inc c u k j z) ++
        same c i j (out c u i k z) (out c u j k z) ++ same c i j (out c u k i z) (out c u k j z)) ++
      if k = i ∨ k = j then [] else c.F.names.flatMap fun l => if k.code < l.code ∧ l ≠ i ∧ l ≠ j then
        same c i j (sig i k l) (sig j k l) else []) ++
    [false, true].flatMap fun r => [1, 2, 3, 4, 5].flatMap fun a => [1, 2, 3, 4].flatMap fun d => same c i j (pin r i a d) (pin r j a d)
  else []

/-! ### Diagrams and tags -/

/-- `if mode&256`: one edge. `rev = r`; `x, y` and `c0, d0` as there. -/
def youngC (r : Bool) (i j : Nm) : List Clause :=
  let x := if r then j else i
  let y := if r then i else j
  let c0 := if r then out c true else inc c true
  let d0 := if r then out c false else inc c false
  if ok c i j then
    (if (if r then c.F.en y else c.F.st y) then [[(lt c i j).not, (pin r x 4 3).not]] else []) ++
    ([1, 2, 3, 4, 5].flatMap fun a => [[(c0 i j (a + 1)).not, pin r x a 1]] ++ [1, 2, 3, 4].flatMap fun d =>
      [[(c0 i j a).not, (d0 i j d).not, pin r y a d], [(lt c i j).not, (pin r x a d).not, c0 i j (a + 1), d0 i j (d + 1)]]) ++
    [1, 2, 3, 4].map fun d => [(d0 i j (d + 1)).not, pin r x 1 d]
  else []

def pinC (i : Nm) : List Clause :=
  ([false, true].flatMap fun r => [1, 2, 3, 4, 5].flatMap fun a => [1, 2, 3, 4].flatMap fun d =>
    (if 1 < a then [[(pin r i a d).not, pin r i (a - 1) d]] else []) ++ if 1 < d then [[(pin r i a d).not, pin r i a (d - 1)]] else []) ++
  ([1, 2, 3, 4, 5].flatMap fun a => [1, 2, 3, 4].map fun d => [(pin false i a d).not, (pin true i (6 - a) (5 - d)).not]) ++
  [false, true].flatMap fun r => Base.six.flatMap fun t =>
    [[(tag r i t).not, pin r i 1 t.1], [(tag r i t).not, (pin r i 1 (t.1 + 1)).not], [(tag r i t).not, pin r i 2 t.2],
      [(tag r i t).not, (pin r i 2 (t.2 + 1)).not]]

/-- All clauses for one or two names. -/
def gen : List Clause :=
  c.F.names.flatMap fun i => pinC i ++ c.F.names.flatMap fun j => if i = j then [] else
    orderC c i j ++ rankC c i j ++ chainC c i j ++ tieC c i j ++ youngC c false i j ++ youngC c true i j

/-- All triples of the six points `r 0, …, r 5` are cups. -/
def cupsC (r : ℕ → Nm) : List Clause :=
  (List.range 6).flatMap fun a => (List.range 6).flatMap fun b => if a < b then
    (List.range 6).flatMap fun d => if b < d then [[sig (r a) (r b) (r d)]] else [] else []

/-- `for i in hits`, `for i in other`: the starts `S` and ends `E`. -/
def hitsC (S E : List Nm) : List Clause :=
  (S.map fun i => [(pin false i 1 4).not]) ++ (E.map fun i => [(pin true i 1 4).not]) ++ (E.map fun i => [pin false i 5 1]) ++ S.map fun i => [pin true i 5 1]

/-- One group of equal labels: the starts, or the ends for `r`, of the points `v :: l`, with the labels in `T`. The program's variable `q` is the label of `v`. -/
def labC (r : Bool) (v : Nm) (l : List Nm) (T : List (ℕ × ℕ)) : List Clause :=
  T.map (tag r v) :: T.flatMap fun t => (v :: l).flatMap fun w =>
    [[(tag r v t).not, pin r w 1 t.1], [(tag r v t).not, (pin r w 1 (t.1 + 1)).not], [(tag r v t).not, pin r w 2 t.2],
      [(tag r v t).not, (pin r w 2 (t.2 + 1)).not]]

/-! ### The meaning -/

open FourCap
open Cover22 hiding Nm Tab isF col Tr Good All tr_not tr_pos tr_neg good_nil good_cons good_map all_nil all_cons all_append all_flatMap all_map all_ite all_ite'
  not_unsat Gen val tr_lt tr_inc tr_out tr_tag tr_sg tr_col L Clause
open Base (Tr Good All tr_not tr_pos tr_neg good_nil good_cons good_map all_nil all_cons all_append all_flatMap all_map all_ite all_ite'
  not_unsat Gen Pic good_append)
open Isolated (tr_up)

variable {P : Type*} [LinearOrder P] {cup : P → P → P → Prop} [∀ a b c, Decidable (cup a b c)] {Q : Finset P}

variable (cup Q) in
/-- The meaning in the picture `pt`. -/
def sem (F : Frame) (pt : Nm → P) : V → Prop :=
  Isolated.val (Base.val cup Q F pt fun _ _ _ _ => True) (fun i j l => Ch (neg cup) Q 5 (pt i) (pt j) (pt l)) fun _ => True

section Literals

variable {F : Frame} {pt : Nm → P}

theorem sem_up {l : Lit Base.Var} : Tr (sem cup Q F pt) (up l) ↔ Tr (Base.val cup Q F pt fun _ _ _ _ => True) l := tr_up

theorem tr_lt (G : Gen cup Q F pt) {i j : Nm} : Tr (sem cup Q F pt) (lt F.tab i j) ↔ pt i < pt j := sem_up.trans (Base.tr_lt G)

theorem lt_of_kn (G : Gen cup Q F pt) {i j : Nm} (h : kn F.tab i j = true) : pt i < pt j := F.kn_ok G.forced i j h

theorem not_lt_of_ok (G : Gen cup Q F pt) {i j : Nm} (h : ¬ ok F.tab i j = true) : ¬ pt i < pt j := fun h1 => by
  have h2 := Base.not_isF ((Base.tr_lt (Y := fun _ _ _ _ => True) G).2 h1)
  refine h ?_
  change (!isF (F.tab.lt i j)) = true
  simpa using h2

theorem tr_inc (B : Ban cup Q) (G : Gen cup Q F pt) {u : Bool} {i j : Nm} {r : ℕ} (hr : 1 ≤ r) :
    Tr (sem cup Q F pt) (inc F.tab u i j r) ↔ r ≤ rI cup Q u (pt i) (pt j) := by
  unfold inc
  split_ifs with h
  · exact sem_up.trans (Base.tr_inc B G)
  · refine iff_of_false id fun h1 => not_lt_of_ok G h ?_
    exact (Base.rI_one G u).1 (hr.trans h1)

theorem tr_out (B : Ban cup Q) (G : Gen cup Q F pt) {u : Bool} {i j : Nm} {r : ℕ} (hr : 1 ≤ r) :
    Tr (sem cup Q F pt) (out F.tab u i j r) ↔ r ≤ rX cup Q u (pt i) (pt j) := by
  unfold out
  split_ifs with h
  · exact sem_up.trans (Base.tr_out B G)
  · refine iff_of_false id fun h1 => not_lt_of_ok G h ?_
    exact (Base.rX_one G u).1 (hr.trans h1)

theorem tr_I (B : Ban cup Q) (G : Gen cup Q F pt) {i j : Nm} {r : ℕ} (hr : 1 ≤ r) :
    Tr (sem cup Q F pt) (inc F.tab true i j r) ↔ r ≤ rk cup Q (pt i) (pt j) := tr_inc B G hr

theorem tr_R (B : Ban cup Q) (G : Gen cup Q F pt) {i j : Nm} {r : ℕ} (hr : 1 ≤ r) :
    Tr (sem cup Q F pt) (inc F.tab false i j r) ↔ r ≤ rk (neg cup) Q (pt i) (pt j) := tr_inc B G hr

theorem tr_O (B : Ban cup Q) (G : Gen cup Q F pt) {i j : Nm} {r : ℕ} (hr : 1 ≤ r) :
    Tr (sem cup Q F pt) (out F.tab true i j r) ↔ r ≤ rkO cup Q (pt i) (pt j) := tr_out B G hr

theorem tr_W (B : Ban cup Q) (G : Gen cup Q F pt) {i j : Nm} {r : ℕ} (hr : 1 ≤ r) :
    Tr (sem cup Q F pt) (out F.tab false i j r) ↔ r ≤ rkE cup Q (pt i) (pt j) := tr_out B G hr

theorem tr_sig {i j l : Nm} : Tr (sem cup Q F pt) (sig i j l) ↔ sgn cup (pt i) (pt j) (pt l) := sem_up.trans Base.tr_sg

theorem tr_pin (B : Ban cup Q) {i : Nm} {a d : ℕ} : Tr (sem cup Q F pt) (pin false i a d) ↔ Cell cup Q (pt i) a d := sem_up.trans (Base.tr_cell B)

theorem tr_pin' (B : Ban cup Q) {i : Nm} {a d : ℕ} : Tr (sem cup Q F pt) (pin true i a d) ↔ CellR cup Q (pt i) a d := sem_up.trans (Base.tr_cell B)

theorem tr_tag {i : Nm} {t : ℕ × ℕ} : Tr (sem cup Q F pt) (tag false i t) ↔ lab cup Q (pt i) = t := sem_up.trans Base.tr_tag

theorem tr_tag' {i : Nm} {t : ℕ × ℕ} : Tr (sem cup Q F pt) (tag true i t) ↔ labR cup Q (pt i) = t := sem_up.trans Base.tr_tag

theorem tr_tagb {r : Bool} {i : Nm} {t : ℕ × ℕ} : Tr (sem cup Q F pt) (tag r i t) ↔ lb cup Q r (pt i) = t := sem_up.trans Base.tr_tag

theorem tr_pinb (B : Ban cup Q) {r : Bool} {i : Nm} {a d : ℕ} : Tr (sem cup Q F pt) (pin r i a d) ↔ cel cup Q r (pt i) a d := sem_up.trans (Base.tr_cell B)

theorem tr_six {i j : Nm} : Tr (sem cup Q F pt) (six6 i j) ↔ Cc cup Q 6 (pt i) (pt j) := Iff.rfl

theorem tr_span4 {u : Bool} {i j : Nm} : Tr (sem cup Q F pt) (span4 u i j) ↔ chnTo cup Q u 4 (pt i) (pt j) := Iff.rfl

theorem tr_path4 {u : Bool} {i j l : Nm} : Tr (sem cup Q F pt) (path4 u i j l) ↔ chn cup Q u 4 (pt i) (pt j) (pt l) := Iff.rfl

theorem tr_path5 {u : Bool} {i j l : Nm} : Tr (sem cup Q F pt) (path5 u i j l) ↔ chn cup Q u 5 (pt i) (pt j) (pt l) := by
  cases u <;> exact Iff.rfl

theorem tr_cl {u : Bool} {l : L} : Tr (sem cup Q F pt) (cl u l) ↔ (Tr (sem cup Q F pt) l ↔ u = true) := by
  cases u <;> simp [cl, tr_not]

end Literals

/-- Clauses become statements about points. -/
macro "clausesT" B:term:max G:term:max : tactic => `(tactic|
  simp only [all_append, all_flatMap, all_map, all_ite, all_ite', all_cons, all_nil, good_append, good_cons, good_nil, good_map, tr_not, or_false, false_or, or_assoc,
    and_true, true_and, tr_lt $G, tr_sig, tr_pin $B, tr_pin' $B, tr_tag, tr_tag', tr_I $B $G, tr_R $B $G, tr_O $B $G, tr_W $B $G, tr_six, le_refl,
    Nat.le_add_left, List.mem_range, Nat.reduceLeDiff, Nat.reduceSub, Nat.reduceAdd])

/-- Clauses with leading negated literals become implications. -/
macro "impsT" : tactic => `(tactic| simp only [Isolated.imp_or])

variable {F : Frame} {pt : Nm → P}

theorem order_ok (_B : Ban cup Q) (G : Gen cup Q F pt) (i j : Nm) : All (sem cup Q F pt) (orderC F.tab i j) := by
  unfold orderC
  clausesT _B G
  impsT
  exact ⟨fun h1 h2 => lt_asymm h1 h2, fun _ t _ h => lt_or_ge (pt i) (pt t) |>.imp_right fun h1 => h1.trans_lt h⟩

theorem rank_ok (B : Ban cup Q) (G : Gen cup Q F pt) (i j : Nm) : All (sem cup Q F pt) (rankC F.tab i j) := by
  unfold rankC
  simp only [all_append, all_flatMap, all_ite, all_cons, all_nil, and_true]
  refine fun u _ => ⟨fun r hr => ?_, fun r hr h => ?_⟩
  · have hr : 2 ≤ r := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      omega
    simp only [good_cons, good_nil, tr_not, tr_inc B G (show 1 ≤ r by omega), tr_out B G (show 1 ≤ r by omega), tr_inc B G (show 1 ≤ r - 1 by omega),
      tr_out B G (show 1 ≤ r - 1 by omega), or_false]
    omega
  · have hr : 2 ≤ r := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      omega
    simp only [good_cons, good_nil, tr_not, tr_inc B G (show 1 ≤ r by omega), tr_out B G (show 1 ≤ Base.top u + 1 - r by omega), or_false]
    cases u
    · have := B.caps (pt i) (pt j)
      simp only [rI, rX, Base.top, Bool.false_eq_true, ite_false] at *
      omega
    · have := B.cups (pt i) (pt j)
      simp only [rI, rX, Base.top, ite_true] at *
      omega

theorem turn_ok (A : Ambient cup Q) (G : Gen cup Q F pt) (i j l : Nm) : All (sem cup Q F pt) (turnC F.tab i j l) := by
  have B := A.ban
  have hr := A.rule
  have hi := G.mem i
  have hj := G.mem j
  have hk := G.mem l
  unfold turnC
  simp only [all_append, all_flatMap, all_cons, all_nil, all_ite, and_true]
  refine ⟨fun u _ => ⟨fun z hz htop => ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · have h1 := (mem_five hz).1
    simp only [good_cons, good_nil, tr_not, tr_lt G, tr_cl, tr_sig, tr_inc B G h1, tr_out B G h1, tr_inc B G (show 1 ≤ z + 1 by omega),
      tr_out B G (show 1 ≤ z + 1 by omega), or_false]
    cases u
    · simp only [rI, rX, Bool.false_eq_true, iff_false]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> by_contra! h
      · exact absurd (ranks_cap1 hr hi hj hk h1 h.1 h.2.1 h.2.2.1) (not_le.2 h.2.2.2)
      · exact absurd (ranks_cap2 hr hi hj hk h1 h.1 h.2.1 h.2.2.1) (not_le.2 h.2.2.2)
      · exact absurd (ranks_cap3 hr hi hj hk h1 h.1 h.2.1 h.2.2.1) (not_le.2 h.2.2.2)
      · exact absurd (ranks_cap4 hr hi hj hk h1 h.1 h.2.2.1 h.2.2.2.1 h.2.1) (not_le.2 h.2.2.2.2)
      · exact absurd (ranks_cap5 hr hi hj hk h1 h.1 h.2.1 h.2.2.1) (not_le.2 h.2.2.2)
      · exact absurd (ranks_cap6 hr hi hj hk h1 h.1 h.2.2.1 h.2.2.2.1 h.2.1) (not_le.2 h.2.2.2.2)
    · simp only [rI, rX, iff_true]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> by_contra! h
      · exact absurd (ranks_cup1 hr hi hj hk h1 h.1 h.2.1 h.2.2.1) (not_le.2 h.2.2.2)
      · exact absurd (ranks_cup2 hr hi hj hk h1 h.1 h.2.1 h.2.2.1) (not_le.2 h.2.2.2)
      · exact absurd (ranks_cup3 hr hi hj hk h1 h.1 h.2.1 h.2.2.1) (not_le.2 h.2.2.2)
      · exact absurd (ranks_cup4 hr hi hj hk h1 h.1 h.2.2.1 h.2.2.2.1 h.2.1) (not_le.2 h.2.2.2.2)
      · exact absurd (ranks_cup5 hr hi hj hk h1 h.1 h.2.1 h.2.2.1) (not_le.2 h.2.2.2)
      · exact absurd (ranks_cup6 hr hi hj hk h1 h.1 h.2.2.1 h.2.2.2.1 h.2.1) (not_le.2 h.2.2.2.2)
  · simp only [good_cons, good_nil, tr_not, tr_path4, tr_span4, or_false, Isolated.imp_or]
    cases u <;> exact Ch.toCc
  · simp only [good_cons, good_nil, tr_not, tr_path4, tr_inc B G (show 1 ≤ 3 by norm_num), or_false, Isolated.imp_or]
    cases u <;> exact Ch.rk
  · simp only [good_cons, good_nil, tr_not, tr_path5, tr_span4, or_false, Isolated.imp_or]
    cases u
    · exact fun h h' => no_four_five A.noGon h' (Ch.toCc h)
    · exact fun h h' => no_five_four A.noGon (Ch.toCc h) h'
  · clausesT B G
    impsT
    exact fun h1 h2 h3 => paths_chord B hj h3 h1 h2
  · simp only [good_cons, good_nil, tr_not, tr_path5, tr_I B G (show 1 ≤ 4 by norm_num), or_false, Isolated.imp_or]
    exact Ch.rk

theorem pack_ok (A : Ambient cup Q) (G : Gen cup Q F pt) (i j l m : Nm) : All (sem cup Q F pt) (packC F.tab i j l m) := by
  have hr := A.rule
  have hi := G.mem i
  have hj := G.mem j
  have hk := G.mem l
  have hl := G.mem m
  unfold packC
  simp only [all_append, all_flatMap, all_cons, all_nil, good_cons, good_nil, tr_not, tr_lt G, tr_cl, tr_sig, tr_path4, tr_path5, tr_six, or_false, and_true]
  refine ⟨fun u _ => ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · by_contra! h
    obtain ⟨h1, h2, h3, h4⟩ := h
    have := paths_rule hr h1 h2 h3
    cases u <;> simp only [Bool.false_eq_true, iff_false, iff_true] at h4 <;> tauto
  · by_contra! h
    obtain ⟨h1, h2, h3, h4⟩ := h
    have := paths_rule hr h1 h2 h3
    cases u <;> simp only [Bool.false_eq_true, iff_false, iff_true] at h4 <;> tauto
  · by_contra! h
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
    cases u
    · simp only [Bool.false_eq_true, iff_false] at h4 h5
      exact h6 (paths_A_cap hr hi hj hk hl h1 h2 h3 h4 h5)
    · simp only [iff_true] at h4 h5
      exact h6 (paths_A_cup hr hi hj hk hl h1 h2 h3 h4 h5)
  · by_contra! h
    obtain ⟨h1, h2, h3, h4⟩ := h
    cases u
    · simp only [Bool.false_eq_true, iff_false] at h3
      exact h4 (Ch.extend (neg_rule hr) h1 hl h2 (mt (sg_iff (Ch.lt' h1) h2).2 h3))
    · simp only [iff_true] at h3
      exact h4 (Ch.extend hr h1 hl h2 ((sg_iff (Ch.lt' h1) h2).1 h3))
  · by_contra! h
    exact h.2.2.2 (paths_UV hr hl h.1 h.2.1 h.2.2.1)

theorem chain_ok (A : Ambient cup Q) (G : Gen cup Q F pt) (i j : Nm) : All (sem cup Q F pt) (chainC F.tab i j) := by
  unfold chainC
  simp only [all_ite, all_ite', all_flatMap, all_append]
  exact fun _ l _ _ => ⟨turn_ok A G i j l, fun m _ _ => pack_ok A G i j l m⟩

theorem same_ok (G : Gen cup Q F pt) {i j : Nm} {a d : L} (h : pt i = pt j → (Tr (sem cup Q F pt) a ↔ Tr (sem cup Q F pt) d)) :
    All (sem cup Q F pt) (same F.tab i j a d) := by
  unfold same
  simp only [all_cons, all_nil, good_cons, good_nil, tr_not, tr_lt G, or_false, and_true]
  rcases lt_trichotomy (pt i) (pt j) with h1 | h1 | h1
  · exact ⟨Or.inl h1, Or.inl h1⟩
  · have := h h1
    tauto
  · exact ⟨Or.inr (Or.inl h1), Or.inr (Or.inl h1)⟩

theorem tie_ok (B : Ban cup Q) (G : Gen cup Q F pt) (i j : Nm) : All (sem cup Q F pt) (tieC F.tab i j) := by
  unfold tieC
  simp only [all_ite, all_ite', all_flatMap, all_append]
  refine fun _ => ⟨fun l _ => ⟨fun u _ z hz => ?_, fun _ m _ _ => same_ok G fun h => ?_⟩, fun r _ a _ d _ => same_ok G fun h => ?_⟩
  · have hz : 1 ≤ z := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
      omega
    refine ⟨⟨⟨same_ok G fun h => ?_, same_ok G fun h => ?_⟩, same_ok G fun h => ?_⟩, same_ok G fun h => ?_⟩
    · rw [tr_inc B G hz, tr_inc B G hz, h]
    · rw [tr_inc B G hz, tr_inc B G hz, h]
    · rw [tr_out B G hz, tr_out B G hz, h]
    · rw [tr_out B G hz, tr_out B G hz, h]
  · rw [tr_sig, tr_sig, h]
  · rw [tr_pinb B, tr_pinb B, h]

theorem young_ok (A : Ambient cup Q) (G : Gen cup Q F pt) (r : Bool) {i j : Nm} (hi : i ∈ F.names) (hj : j ∈ F.names) :
    All (sem cup Q F pt) (youngC F.tab r i j) := by
  have B := A.ban
  have hr := A.rule
  have qi := G.mem i
  have qj := G.mem j
  unfold youngC
  cases r
  · simp only [Bool.false_eq_true, ite_false]
    clausesT B G
    impsT
    refine fun _ => ⟨⟨fun h h1 => young_after B (G.st j hj h).1 h1, fun a ha => ⟨?_, fun d hd => ⟨?_, ?_⟩⟩⟩, fun d hd => ?_⟩
    · exact young_drop_cup (mem_five ha).1
    · simp only [tr_I B G (mem_five ha).1, tr_R B G (mem_four hd).1]
      exact fun h1 h2 => young_pin h1 h2
    · exact fun h1 h2 => young_turn hr (mem_five ha).1 qj h1 h2
    · exact young_drop_cap (mem_four hd).1
  · simp only [ite_true]
    clausesT B G
    impsT
    refine fun _ => ⟨⟨fun h h1 => young_before B (G.en i hi h).1 h1, fun a ha => ⟨?_, fun d hd => ⟨?_, ?_⟩⟩⟩, fun d hd => ?_⟩
    · exact young_drop_cupR (mem_five ha).1
    · simp only [tr_O B G (mem_five ha).1, tr_W B G (mem_four hd).1]
      exact fun h1 h2 => young_pinR h1 h2
    · exact fun h1 h2 => young_turnR hr (mem_five ha).1 qi h1 h2
    · exact young_drop_capR (mem_four hd).1

theorem pins_ok (B : Ban cup Q) (i : Nm) : All (sem cup Q F pt) (pinC i) := by
  unfold pinC
  simp only [all_append, all_flatMap, all_map, all_ite, all_cons, all_nil, good_cons, good_nil, tr_not, tr_pinb B, tr_tagb, or_false, and_true, Isolated.imp_or]
  refine ⟨⟨fun r _ a ha d hd => ⟨fun _ => ?_, fun _ => ?_⟩, fun a ha d hd h h' => ?_⟩, fun r _ t ht => ?_⟩
  · cases r
    · exact fun h => h.mono (by omega) le_rfl
    · exact fun h => h.mono (by omega) le_rfl
  · cases r
    · exact fun h => h.mono le_rfl (by omega)
    · exact fun h => h.mono le_rfl (by omega)
  · exact young_opposite B (mem_five ha).1 (mem_five ha).2 (mem_four hd).1 (mem_four hd).2 h h'
  · have key : lb cup Q r (pt i) = t ↔ cel cup Q r (pt i) 1 t.1 ∧ ¬ cel cup Q r (pt i) 1 (t.1 + 1) ∧
        cel cup Q r (pt i) 2 t.2 ∧ ¬ cel cup Q r (pt i) 2 (t.2 + 1) := by
      cases r
      · exact tag_iff (Base.mem_six ht).1 (Base.mem_six ht).2
      · exact tagR_iff (Base.mem_six ht).1 (Base.mem_six ht).2
    tauto

/-- **The general clauses.** -/
theorem gen_ok (A : Ambient cup Q) (G : Gen cup Q F pt) : All (sem cup Q F pt) (gen F.tab) := by
  unfold gen
  simp only [all_append, all_flatMap, all_ite']
  exact fun i hi => ⟨pins_ok A.ban i, fun j hj _ => ⟨⟨⟨⟨⟨order_ok A.ban G i j, rank_ok A.ban G i j⟩, chain_ok A G i j⟩, tie_ok A.ban G i j⟩,
    young_ok A G false hi hj⟩, young_ok A G true hi hj⟩⟩

end Heptagon.Cover21.Py
