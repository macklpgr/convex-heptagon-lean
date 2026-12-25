/-
Copyright (c) 2026 Wilhelm Klopp. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AI systems (Claude, by Anthropic), directed by Wilhelm Klopp
-/
module

public import Heptagon.Cover22.FactsCount
public import Heptagon.Cover22.Formula

/-!
# The meaning of the variables

After "Twenty-two points meet every six-cup, and an upper bound for the convex heptagon problem" (hexagonmath.org/2612.07752).

`pt` maps names to points of `Q`; different names may be the same point. `val cup Q R pt` gives every variable its meaning in
the picture. `All v F`: every clause of `F` has a true literal. `Gen`: what the general clauses need (`SoundGen.lean`): all points lie in
`Q`, the comparisons known from the choice of the names hold, marked starts and ends are starts and ends of 6-cups with positive
second digit.
-/

set_option linter.unusedSectionVars false

@[expose] public section

open Finset

namespace Heptagon.Cover22

open FourCap Heptagon.Cnf

/-! ### Clauses under an assignment of propositions -/

section Logic

/-- Truth of a literal. -/
def Tr (v : Var → Prop) : L → Prop
  | .tt => True
  | .ff => False
  | .pos x => v x
  | .neg x => ¬ v x

/-- Some literal of the clause is true. -/
def Good (v : Var → Prop) (c : Clause) : Prop := ∃ l ∈ c, Tr v l

/-- Every clause has a true literal. -/
def All (v : Var → Prop) (F : List Clause) : Prop := ∀ c ∈ F, Good v c

variable {v : Var → Prop} {α : Type*}

theorem not_unsat {F : List Clause} (h : All v F) : ¬ Unsat F := by
  classical
  refine fun hU => hU ⟨fun x => decide (v x), fun c hc => ?_⟩
  obtain ⟨l, hl, ht⟩ := h c hc
  refine ⟨l, hl, ?_⟩
  cases l with
  | tt => rfl
  | ff => exact ht.elim
  | pos x => exact decide_eq_true ht
  | neg x =>
    have h1 : ¬ v x := ht
    simp [Lit.eval, h1]

theorem tr_not {l : L} : Tr v l.not ↔ ¬ Tr v l := by
  cases l <;> simp [Lit.not, Tr]

theorem tr_pos {x : Var} : Tr v (.pos x) ↔ v x := Iff.rfl

theorem tr_neg {x : Var} : Tr v (.neg x) ↔ ¬ v x := Iff.rfl

theorem tr_col {u : Bool} {l : L} : Tr v (col u l) ↔ (Tr v l ↔ u = true) := by
  cases u <;> simp [col, tr_not]

theorem good_nil : Good v [] ↔ False := by simp [Good]

theorem good_cons {l : L} {c : Clause} : Good v (l :: c) ↔ Tr v l ∨ Good v c := by simp [Good]

theorem good_map {l : List α} {f : α → L} : Good v (l.map f) ↔ ∃ a ∈ l, Tr v (f a) := by simp [Good]

theorem all_nil : All v [] ↔ True := by simp [All]

theorem all_cons {c : Clause} {F : List Clause} : All v (c :: F) ↔ Good v c ∧ All v F := by simp [All]

theorem all_append {F G : List Clause} : All v (F ++ G) ↔ All v F ∧ All v G := by
  simp only [All, List.mem_append, or_imp, forall_and]

theorem all_flatMap {l : List α} {f : α → List Clause} : All v (l.flatMap f) ↔ ∀ a ∈ l, All v (f a) := by
  simp only [All, List.mem_flatMap, forall_exists_index, and_imp]
  exact ⟨fun h a ha c hc => h c a ha hc, fun h c a ha hc => h a ha c hc⟩

theorem all_map {l : List α} {f : α → Clause} : All v (l.map f) ↔ ∀ a ∈ l, Good v (f a) := by
  simp [All]

theorem all_ite {p : Prop} [Decidable p] {F : List Clause} : All v (if p then F else []) ↔ (p → All v F) := by
  split_ifs with h <;> simp [h, all_nil]

theorem all_ite' {p : Prop} [Decidable p] {F : List Clause} : All v (if p then [] else F) ↔ (¬ p → All v F) := by
  split_ifs with h <;> simp [h, all_nil]

end Logic

/-! ### The meaning of the variables -/

section Meaning

variable {P : Type*} [LinearOrder P] (cup : P → P → P → Prop) [∀ a b c, Decidable (cup a b c)] (Q : Finset P)

/-- I and D: the ranks of an edge as last edge, `true` for cups. -/
def rI : Bool → P → P → ℕ
  | true => rk cup Q
  | false => rk (neg cup) Q

/-- O and W: the ranks as first edge. -/
def rX : Bool → P → P → ℕ
  | true => rkO cup Q
  | false => rkE cup Q

def chn : Bool → ℕ → P → P → P → Prop
  | true => Ch cup Q
  | false => Ch (neg cup) Q

def chnTo : Bool → ℕ → P → P → Prop
  | true => Cc cup Q
  | false => Cc (neg cup) Q

/-- Cells of incoming (`false`) and outgoing edges. -/
def cel : Bool → P → ℕ → ℕ → Prop
  | false => Cell cup Q
  | true => CellR cup Q

/-- Start label (`false`) and end label. -/
def lb : Bool → P → ℕ × ℕ
  | false => lab cup Q
  | true => labR cup Q

/-- Before, read from the side `d`. -/
def ltd : Bool → P → P → Prop
  | false => fun x y => x < y
  | true => fun x y => y < x

variable (R : Row) (pt : Nm → P)

/-- The meaning of the variables. -/
def val : Var → Prop
  | .lt i j => pt i < pt j
  | .eq i j => pt i = pt j
  | .sg i j k => sgn cup (pt i) (pt j) (pt k)
  | .inc u i j r => r ≤ rI cup Q u (pt i) (pt j)
  | .out u i j r => r ≤ rX cup Q u (pt i) (pt j)
  | .live _ _ => True
  | .four u i j k => chn cup Q u 4 (pt i) (pt j) (pt k)
  | .fourTo u i k => chnTo cup Q u 4 (pt i) (pt k)
  | .five i j k => Ch cup Q 5 (pt i) (pt j) (pt k)
  | .sixTo i k => Cc cup Q 6 (pt i) (pt k)
  | .before i => ∃ j ∈ R.names, R.en j = true ∧ pt j < pt i
  | .after i => ∃ j ∈ R.names, R.st j = true ∧ pt i < pt j
  | .cell d i r e => cel cup Q d (pt i) r e
  | .tag d i h a => lb cup Q d (pt i) = (h, a)
  | .sel h d c => fiveTags[c]? = some (lb cup Q d (pt (.ev h (if d then .q else .x))))
  | .mark d h a => ∃ i ∈ R.base, R.mark d i = true ∧ lb cup Q d (pt i) = (h, a)
  | .occ d h a => ∃ i ∈ R.base, R.mark d i = true ∧ lb cup Q d (pt i) = (h, a)
  | .act d i j => ∃ h ∈ R.wing d, ltd d (pt h) (pt i) ∧ sgn cup (pt h) (pt i) (pt j)
  | .both d i j h a => lb cup Q d (pt i) = (h, a) ∧ lb cup Q d (pt j) = (h, a)
  | .same d i j => lb cup Q d (pt i) = lb cup Q d (pt j)

/-- What the general clauses need. -/
structure Gen : Prop where
  mem : ∀ i, pt i ∈ Q
  kn : ∀ i j, R.tab.kn i j = true → pt i < pt j
  st : ∀ i ∈ R.names, R.st i = true → IsSt cup Q (pt i) ∧ 1 ≤ sec cup Q (pt i)
  en : ∀ i ∈ R.names, R.en i = true → IsEn cup Q (pt i) ∧ 1 ≤ (labR cup Q (pt i)).2

end Meaning

/-! ### The table of known comparisons -/

section Table

variable {P : Type*} [LinearOrder P] {pt : Nm → P}

theorem foldl_inv {α β : Type*} {I : β → Prop} {f : β → α → β} (l : List α) (b : β) (hb : I b)
    (h : ∀ b, ∀ a ∈ l, I b → I (f b a)) : I (l.foldl f b) := by
  induction l generalizing b with
  | nil => exact hb
  | cons a l ih =>
    exact ih (f b a) (h b a (by simp) hb) fun b a' ha' hb => h b a' (List.mem_cons_of_mem _ ha') hb

/-- The table contains only comparisons that hold, if the comparisons `E` hold. -/
theorem closure_ok (N : List Nm) (E : List (Nm × Nm)) (hE : ∀ e ∈ E, pt e.1 < pt e.2) (i j : Nm)
    (h : (closure N E).contains (i, j) = true) : pt i < pt j := by
  have ins : ∀ (S : Std.HashSet (Nm × Nm)) (e : Nm × Nm), (∀ i j, S.contains (i, j) = true → pt i < pt j) →
      pt e.1 < pt e.2 → ∀ i j, (S.insert e).contains (i, j) = true → pt i < pt j := by
    intro S e hS he i j h
    rw [Std.HashSet.contains_insert, Bool.or_eq_true, beq_iff_eq] at h
    rcases h with rfl | h
    · exact he
    · exact hS i j h
  refine foldl_inv (I := fun S : Std.HashSet (Nm × Nm) => ∀ i j, S.contains (i, j) = true → pt i < pt j) N _ ?_ ?_ i j h
  · refine foldl_inv (I := fun S : Std.HashSet (Nm × Nm) => ∀ i j, S.contains (i, j) = true → pt i < pt j) E _ ?_ ?_
    · intro i j h
      simp at h
    · intro S e he hS
      exact ins S e hS (hE e he)
  · intro S k _ hS
    refine foldl_inv (I := fun S : Std.HashSet (Nm × Nm) => ∀ i j, S.contains (i, j) = true → pt i < pt j) _ S hS ?_
    intro S' a ha hS'
    refine foldl_inv (I := fun S : Std.HashSet (Nm × Nm) => ∀ i j, S.contains (i, j) = true → pt i < pt j) _ S' hS' ?_
    intro S'' b hb hS''
    exact ins S'' (a, b) hS'' ((hS a k (List.mem_filter.1 ha).2).trans (hS k b (List.mem_filter.1 hb).2))

theorem Row.kn_ok (R : Row) (h : ∀ e ∈ R.forced, pt e.1 < pt e.2) (i j : Nm) (hk : R.tab.kn i j = true) : pt i < pt j :=
  closure_ok R.names R.forced h i j hk

end Table

/-! ### The meaning of the literals -/

section Literals

variable {P : Type*} [LinearOrder P] {cup : P → P → P → Prop} [∀ a b c, Decidable (cup a b c)] {Q : Finset P}
  {R : Row} {pt : Nm → P}

theorem tr_lt (G : Gen cup Q R pt) {i j : Nm} : Tr (val cup Q R pt) (R.tab.lt i j) ↔ pt i < pt j := by
  unfold Tab.lt
  split_ifs with h1 h2
  · exact iff_of_true trivial (G.kn i j h1)
  · refine iff_of_false id ?_
    rcases Bool.or_eq_true_iff.1 h2 with h | h
    · exact (G.kn j i h).asymm
    · rw [beq_iff_eq.1 h]
      exact lt_irrefl _
  · exact Iff.rfl

theorem tr_eq (G : Gen cup Q R pt) {i j : Nm} : Tr (val cup Q R pt) (R.tab.eq i j) ↔ pt i = pt j := by
  unfold Tab.eq
  split_ifs with h1 h2 h3
  · exact iff_of_true trivial (h1 ▸ rfl)
  · refine iff_of_false id ?_
    rcases Bool.or_eq_true_iff.1 h2 with h | h
    · exact (G.kn i j h).ne
    · exact (G.kn j i h).ne'
  · exact Iff.rfl
  · exact eq_comm

theorem tr_sg {i j k : Nm} : Tr (val cup Q R pt) (sg i j k) ↔ sgn cup (pt i) (pt j) (pt k) := by
  have s1 := fun a b c : P => sg_swap (cup := cup) a b c
  have s2 := fun a b c : P => sg_swap' (cup := cup) a b c
  unfold sg
  split_ifs <;> simp only [tr_pos, val]
  · rw [s2]
  · rw [s1, s2]
  · rw [s1]
  · rw [s2, s1]
  · rw [s1, s2, s1]

theorem rI_le (B : Ban cup Q) (u : Bool) (x y : P) : rI cup Q u x y < top u := by
  cases u
  · exact Nat.lt_succ_of_le (rkD_le B x y)
  · exact Nat.lt_succ_of_le (rkI_le B x y)

theorem rX_le (B : Ban cup Q) (u : Bool) (x y : P) : rX cup Q u x y < top u := by
  cases u
  · exact Nat.lt_succ_of_le (rkE_le B x y)
  · exact Nat.lt_succ_of_le (rkO_le B x y)

theorem rI_one (G : Gen cup Q R pt) (u : Bool) {i j : Nm} : 1 ≤ rI cup Q u (pt i) (pt j) ↔ pt i < pt j := by
  cases u
  · exact one_le_rk_iff (G.mem i) (G.mem j)
  · exact one_le_rk_iff (G.mem i) (G.mem j)

theorem rX_one (G : Gen cup Q R pt) (u : Bool) {i j : Nm} : 1 ≤ rX cup Q u (pt i) (pt j) ↔ pt i < pt j := by
  cases u
  · exact one_le_rkE_iff (G.mem i) (G.mem j)
  · exact one_le_rkO_iff (G.mem i) (G.mem j)

theorem tr_inc (B : Ban cup Q) (G : Gen cup Q R pt) {u : Bool} {i j : Nm} {r : ℕ} :
    Tr (val cup Q R pt) (R.tab.inc u i j r) ↔ r ≤ rI cup Q u (pt i) (pt j) := by
  unfold Tab.inc
  split_ifs with h1 h2
  · rw [tr_lt G, h1, rI_one G]
  · exact Iff.rfl
  · refine iff_of_false id fun h => ?_
    have := rI_le B u (pt i) (pt j)
    omega

theorem tr_out (B : Ban cup Q) (G : Gen cup Q R pt) {u : Bool} {i j : Nm} {r : ℕ} :
    Tr (val cup Q R pt) (R.tab.out u i j r) ↔ r ≤ rX cup Q u (pt i) (pt j) := by
  unfold Tab.out
  split_ifs with h1 h2
  · rw [tr_lt G, h1, rX_one G]
  · exact Iff.rfl
  · refine iff_of_false id fun h => ?_
    have := rX_le B u (pt i) (pt j)
    omega

theorem tr_cell (B : Ban cup Q) {d : Bool} {i : Nm} {r e : ℕ} :
    Tr (val cup Q R pt) (cell d i r e) ↔ cel cup Q d (pt i) r e := by
  unfold cell
  split_ifs with h
  · refine iff_of_false id fun h1 => ?_
    cases d
    · have := Cell.le B h1
      omega
    · have := CellR.le B h1
      omega
  · exact Iff.rfl

theorem tr_tag {d : Bool} {i : Nm} {t : ℕ × ℕ} :
    Tr (val cup Q R pt) (tag d i t) ↔ lb cup Q d (pt i) = t := Iff.rfl

theorem tr_lt' (G : Gen cup Q R pt) {d : Bool} {i j : Nm} :
    Tr (val cup Q R pt) (R.tab.lt' d i j) ↔ ltd d (pt i) (pt j) := by
  cases d
  · exact tr_lt G
  · exact tr_lt G

/-- The rank of the edge between `i` and `j`, read from the side `d`. -/
def rkd (cup : P → P → P → Prop) [∀ a b c, Decidable (cup a b c)] (Q : Finset P) : Bool → Bool → P → P → ℕ
  | false => rI cup Q
  | true => fun u x y => rX cup Q u y x

theorem tr_rnk (B : Ban cup Q) (G : Gen cup Q R pt) {d u : Bool} {i j : Nm} {r : ℕ} :
    Tr (val cup Q R pt) (R.tab.rnk d u i j r) ↔ r ≤ rkd cup Q d u (pt i) (pt j) := by
  cases d
  · exact tr_inc B G
  · exact tr_out B G

theorem not_isF {v : Var → Prop} {l : L} (h : Tr v l) : ¬ isF l = true := by
  cases l <;> simp_all [isF, Tr]

end Literals

end Heptagon.Cover22
