/-
Copyright (c) 2026 Wilhelm Klopp. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AI systems (Claude, by Anthropic), directed by Wilhelm Klopp
-/
module

public import Heptagon.Cover22.SoundGen
public import Heptagon.Cover21.BaseFormula

/-!
# The general clauses of the 21-point generators hold in the picture

After "Twenty-one points meet every six-cup, and ES(7) at most 66" (hexagonmath.org/2612.07818).

`pt` maps names to points of `Q`; different names may be the same point. `val cup Q F pt Y` gives every variable its meaning in the picture; `Y` is the meaning
of the free variables `Ax.aux`. `All v C`: every clause of `C` has a true literal (for any type of variables, so other clause lists can use it). `Gen`: what the
general clauses need. `general_ok`: then all of them hold. As Cover22/SoundVal.lean and Cover22/SoundGen.lean, for `Frame` instead of `Row`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

@[expose] public section

open Finset

namespace Heptagon.Cover21.Base

open FourCap Heptagon.Cnf Cover22

/-! ### Clauses under an assignment of propositions -/

section Logic

variable {V : Type}

/-- Truth of a literal. -/
def Tr (v : V → Prop) : Lit V → Prop
  | .tt => True
  | .ff => False
  | .pos x => v x
  | .neg x => ¬ v x

/-- Some literal of the clause is true. -/
def Good (v : V → Prop) (c : List (Lit V)) : Prop := ∃ l ∈ c, Tr v l

/-- Every clause has a true literal. -/
def All (v : V → Prop) (F : List (List (Lit V))) : Prop := ∀ c ∈ F, Good v c

variable {v : V → Prop} {α : Type*}

theorem not_unsat {F : List (List (Lit V))} (h : All v F) : ¬ Unsat F := by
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

theorem tr_not {l : Lit V} : Tr v l.not ↔ ¬ Tr v l := by
  cases l <;> simp [Lit.not, Tr]

theorem tr_pos {x : V} : Tr v (.pos x) ↔ v x := Iff.rfl

theorem tr_neg {x : V} : Tr v (.neg x) ↔ ¬ v x := Iff.rfl

theorem good_nil : Good v [] ↔ False := by simp [Good]

theorem good_cons {l : Lit V} {c : List (Lit V)} : Good v (l :: c) ↔ Tr v l ∨ Good v c := by simp [Good]

theorem good_map {l : List α} {f : α → Lit V} : Good v (l.map f) ↔ ∃ a ∈ l, Tr v (f a) := by simp [Good]

theorem all_nil : All v [] ↔ True := by simp [All]

theorem all_cons {c : List (Lit V)} {F : List (List (Lit V))} : All v (c :: F) ↔ Good v c ∧ All v F := by simp [All]

theorem all_append {F G : List (List (Lit V))} : All v (F ++ G) ↔ All v F ∧ All v G := by
  simp only [All, List.mem_append, or_imp, forall_and]

theorem all_flatMap {l : List α} {f : α → List (List (Lit V))} : All v (l.flatMap f) ↔ ∀ a ∈ l, All v (f a) := by
  simp only [All, List.mem_flatMap, forall_exists_index, and_imp]
  exact ⟨fun h a ha c hc => h c a ha hc, fun h c a ha hc => h a ha c hc⟩

theorem all_map {l : List α} {f : α → List (Lit V)} : All v (l.map f) ↔ ∀ a ∈ l, Good v (f a) := by
  simp [All]

theorem all_ite {p : Prop} [Decidable p] {F : List (List (Lit V))} : All v (if p then F else []) ↔ (p → All v F) := by
  split_ifs with h <;> simp [h, all_nil]

theorem all_ite' {p : Prop} [Decidable p] {F : List (List (Lit V))} : All v (if p then [] else F) ↔ (¬ p → All v F) := by
  split_ifs with h <;> simp [h, all_nil]

theorem all_mono {F G : List (List (Lit V))} (h : All v G) (hs : ∀ c ∈ F, c ∈ G) : All v F := fun c hc => h c (hs c hc)

end Logic

section

variable {v : Var → Prop}

theorem tr_col {u : Bool} {l : L} : Tr v (col u l) ↔ (Tr v l ↔ u = true) := by
  cases u <;> simp [col, tr_not]

theorem not_isF {l : L} (h : Tr v l) : ¬ isF l = true := by
  cases l <;> simp_all [isF, Tr]

/-- `both`: the new variable means the conjunction. -/
theorem tr_andL {a b : L} {e : Ax} (h : v (.ax e) ↔ Tr v a ∧ Tr v b) : Tr v (andL a b e) ↔ Tr v a ∧ Tr v b := by
  cases a <;> cases b <;> simp_all [andL, Tr]

theorem andC_ok {a b : L} {e : Ax} (h : v (.ax e) ↔ Tr v a ∧ Tr v b) : All v (andC a b e) := by
  unfold andC
  simp only [all_cons, all_nil, good_cons, good_nil, tr_not, tr_andL h, or_false, and_true]
  tauto

/-- `any`: the new variable means the disjunction. -/
theorem orC_ok {l : List L} {e : Ax} (h : v (.ax e) ↔ ∃ a ∈ l, Tr v a) : All v (orC l e) := by
  unfold orC
  simp only [all_append, all_map, all_cons, all_nil, good_cons, good_nil, tr_not, tr_pos, tr_neg, or_false, and_true, h]
  exact ⟨fun a ha => not_or_of_imp fun h1 => ⟨a, ha, h1⟩, not_or_of_imp id⟩

end

/-! ### The meaning of the variables -/

section Meaning

variable {P : Type*} [LinearOrder P] (cup : P → P → P → Prop) [∀ a b c, Decidable (cup a b c)] (Q : Finset P) (F : Frame) (pt : Nm → P)
  (Y : ℕ → ℕ → ℕ → ℕ → Prop)

/-- The meaning of the defined variables. -/
def axV : Ax → Prop
  | .used d h a => ∃ j < F.K, lb cup Q d (pt (tip d j)) = (h, a)
  | .bt _ d j h a => lb cup Q d (pt (tip d j)) = (h, a) ∧ lb cup Q d (pt (F.root d)) = (h, a)
  | .ag _ d j h a => (lb cup Q d (pt (tip d j)) = (h, a) ∧ lb cup Q d (pt (F.root d)) = (h, a)) ∧ pt (tip d j) ≠ pt (F.root d)
  | .avail n d => ∃ j < F.K, j ≠ n ∧ ∃ t ∈ F.types, (lb cup Q d (pt (tip d j)) = t ∧ lb cup Q d (pt (F.root d)) = t) ∧ pt (tip d j) ≠ pt (F.root d)
  | .mix i j => 3 ≤ rk cup Q (pt (F.root false)) (pt (.w i 0)) ∧ 3 ≤ rkO cup Q (pt (.w j 5)) (pt (F.root true))
  | .aux k a b c => Y k a b c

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
  | .before i => ∃ j ∈ F.names, F.en j = true ∧ pt j < pt i
  | .after i => ∃ j ∈ F.names, F.st j = true ∧ pt i < pt j
  | .cell d i r e => cel cup Q d (pt i) r e
  | .tag d i h a => lb cup Q d (pt i) = (h, a)
  | .ax e => axV cup Q F pt Y e

/-- What the general clauses need: all points lie in `Q`, the comparisons known from the choice of the names hold, marked starts and ends are starts and ends of
6-cups with positive second digit. -/
structure Gen : Prop where
  mem : ∀ i, pt i ∈ Q
  forced : ∀ e ∈ F.forced, pt e.1 < pt e.2
  st : ∀ i ∈ F.names, F.st i = true → IsSt cup Q (pt i) ∧ 1 ≤ sec cup Q (pt i)
  en : ∀ i ∈ F.names, F.en i = true → IsEn cup Q (pt i) ∧ 1 ≤ (labR cup Q (pt i)).2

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

theorem Frame.kn_ok (F : Frame) (h : ∀ e ∈ F.forced, pt e.1 < pt e.2) (i j : Nm) (hk : F.tab.kn i j = true) : pt i < pt j :=
  closure_ok F.names F.forced h i j hk

end Table

/-! ### The meaning of the literals -/

section Literals

variable {P : Type*} [LinearOrder P] {cup : P → P → P → Prop} [∀ a b c, Decidable (cup a b c)] {Q : Finset P}
  {F : Frame} {pt : Nm → P} {Y : ℕ → ℕ → ℕ → ℕ → Prop}

theorem tr_lt (G : Gen cup Q F pt) {i j : Nm} : Tr (val cup Q F pt Y) (F.tab.lt i j) ↔ pt i < pt j := by
  unfold Tab.lt
  split_ifs with h1 h2
  · exact iff_of_true trivial (F.kn_ok G.forced i j h1)
  · refine iff_of_false id ?_
    rcases Bool.or_eq_true_iff.1 h2 with h | h
    · exact (F.kn_ok G.forced j i h).asymm
    · rw [beq_iff_eq.1 h]
      exact lt_irrefl _
  · exact Iff.rfl

theorem tr_eq (G : Gen cup Q F pt) {i j : Nm} : Tr (val cup Q F pt Y) (F.tab.eq i j) ↔ pt i = pt j := by
  unfold Tab.eq
  split_ifs with h1 h2 h3
  · exact iff_of_true trivial (h1 ▸ rfl)
  · refine iff_of_false id ?_
    rcases Bool.or_eq_true_iff.1 h2 with h | h
    · exact (F.kn_ok G.forced i j h).ne
    · exact (F.kn_ok G.forced j i h).ne'
  · exact Iff.rfl
  · exact eq_comm

theorem tr_sg {i j k : Nm} : Tr (val cup Q F pt Y) (sg i j k) ↔ sgn cup (pt i) (pt j) (pt k) := by
  have s1 := fun a b c : P => sg_swap (cup := cup) a b c
  have s2 := fun a b c : P => sg_swap' (cup := cup) a b c
  unfold sg
  split_ifs <;> simp only [tr_pos, val]
  · rw [s2]
  · rw [s1, s2]
  · rw [s1]
  · rw [s2, s1]
  · rw [s1, s2, s1]

theorem rI_le (B : Ban cup Q) (u : Bool) (x y : P) : rI cup Q u x y < top u := Cover22.rI_le B u x y

theorem rX_le (B : Ban cup Q) (u : Bool) (x y : P) : rX cup Q u x y < top u := Cover22.rX_le B u x y

theorem rI_one (G : Gen cup Q F pt) (u : Bool) {i j : Nm} : 1 ≤ rI cup Q u (pt i) (pt j) ↔ pt i < pt j := by
  cases u
  · exact one_le_rk_iff (G.mem i) (G.mem j)
  · exact one_le_rk_iff (G.mem i) (G.mem j)

theorem rX_one (G : Gen cup Q F pt) (u : Bool) {i j : Nm} : 1 ≤ rX cup Q u (pt i) (pt j) ↔ pt i < pt j := by
  cases u
  · exact one_le_rkE_iff (G.mem i) (G.mem j)
  · exact one_le_rkO_iff (G.mem i) (G.mem j)

theorem tr_inc (B : Ban cup Q) (G : Gen cup Q F pt) {u : Bool} {i j : Nm} {r : ℕ} :
    Tr (val cup Q F pt Y) (F.tab.inc u i j r) ↔ r ≤ rI cup Q u (pt i) (pt j) := by
  unfold Tab.inc
  split_ifs with h1 h2
  · rw [tr_lt G, h1, rI_one G]
  · exact Iff.rfl
  · refine iff_of_false id fun h => ?_
    have := rI_le B u (pt i) (pt j)
    omega

theorem tr_out (B : Ban cup Q) (G : Gen cup Q F pt) {u : Bool} {i j : Nm} {r : ℕ} :
    Tr (val cup Q F pt Y) (F.tab.out u i j r) ↔ r ≤ rX cup Q u (pt i) (pt j) := by
  unfold Tab.out
  split_ifs with h1 h2
  · rw [tr_lt G, h1, rX_one G]
  · exact Iff.rfl
  · refine iff_of_false id fun h => ?_
    have := rX_le B u (pt i) (pt j)
    omega

theorem tr_cell (B : Ban cup Q) {d : Bool} {i : Nm} {r e : ℕ} :
    Tr (val cup Q F pt Y) (cell d i r e) ↔ cel cup Q d (pt i) r e := by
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
    Tr (val cup Q F pt Y) (tag d i t) ↔ lb cup Q d (pt i) = t := Iff.rfl

theorem tr_lt' (G : Gen cup Q F pt) {d : Bool} {i j : Nm} :
    Tr (val cup Q F pt Y) (F.tab.lt' d i j) ↔ ltd d (pt i) (pt j) := by
  cases d
  · exact tr_lt G
  · exact tr_lt G

theorem tr_rnk (B : Ban cup Q) (G : Gen cup Q F pt) {d u : Bool} {i j : Nm} {r : ℕ} :
    Tr (val cup Q F pt Y) (F.tab.rnk d u i j r) ↔ r ≤ rkd cup Q d u (pt i) (pt j) := by
  cases d
  · exact tr_inc B G
  · exact tr_out B G

end Literals

/-! ### The general clauses -/

section

variable {P : Type*} [LinearOrder P] {cup : P → P → P → Prop} [∀ a b c, Decidable (cup a b c)] {Q : Finset P}
  {F : Frame} {pt : Nm → P} {Y : ℕ → ℕ → ℕ → ℕ → Prop}

theorem order_ok (G : Gen cup Q F pt) (i j : Nm) : All (val cup Q F pt Y) (F.tab.orderF i j) := by
  unfold Tab.orderF
  simp only [all_ite', all_append, all_ite, all_flatMap, all_cons, all_nil, good_cons, good_nil, tr_not, tr_lt G,
    tr_eq G, tr_sg, or_false, and_true]
  intro hij
  refine ⟨fun _ => ⟨?_, ?_, ?_, ?_⟩, fun k _ _ => ⟨⟨?_, ?_, ?_⟩, fun _ l _ _ => ?_⟩⟩
  · rcases lt_trichotomy (pt i) (pt j) with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inr h)
    · exact Or.inr (Or.inl h)
  · by_contra! h
    exact h.1.asymm h.2
  · by_contra! h
    exact h.1.ne h.2
  · by_contra! h
    exact h.1.ne' h.2
  · by_contra! h
    exact not_lt.2 h.2.2 (h.1.trans h.2.1)
  · by_contra! h
    exact not_lt.2 h.2.2 (h.1 ▸ h.2.1)
  · by_contra! h
    exact not_lt.2 h.2.2 (h.1 ▸ h.2.1)
  · by_contra! h
    exact h.2.2 (h.1 ▸ h.2.1)

theorem rank1_ok (B : Ban cup Q) (G : Gen cup Q F pt) (i j : Nm) : All (val cup Q F pt Y) (F.tab.rank1 i j) := by
  unfold Tab.rank1
  simp only [all_append, all_ite, all_flatMap, all_cons, all_nil, good_cons, good_nil, tr_not, tr_inc B G, tr_out B G,
    or_false, and_true]
  intro u _
  refine ⟨fun r _ => ⟨by omega, by omega⟩, fun r _ hr => ?_⟩
  cases u
  · have := B.caps (pt i) (pt j)
    simp only [rI, rX, top] at *
    simp only [Bool.false_eq_true, ite_false] at *
    omega
  · have := B.cups (pt i) (pt j)
    simp only [rI, rX, top, ite_true] at *
    omega

theorem rank2_ok (B : Ban cup Q) (G : Gen cup Q F pt) {i j : Nm} (hi : i ∈ F.names) (hj : j ∈ F.names) :
    All (val cup Q F pt Y) (F.tab.rank2 i j) := by
  unfold Tab.rank2
  simp only [all_append, all_ite, all_cons, all_nil, good_cons, good_nil, tr_not, tr_inc B G, tr_out B G, tr_lt G, or_false,
    and_true]
  constructor
  · intro h
    have := ranks_st B (G.st j hj h).1 (G.mem i)
    exact ⟨this.1, not_or_of_imp this.2⟩
  · intro h
    have := ranks_en B (G.en i hi h).1 (G.mem j)
    exact ⟨this.1, not_or_of_imp this.2⟩

theorem rank3_ok (A : Ambient cup Q) (G : Gen cup Q F pt) (i j k : Nm) :
    All (val cup Q F pt Y) (F.tab.rank3 i j k) := by
  have B := A.ban
  have hr := A.rule
  have hi := G.mem i
  have hj := G.mem j
  have hk := G.mem k
  unfold Tab.rank3
  simp only [all_append, all_ite, all_flatMap, all_cons, all_nil, good_cons, good_nil, tr_not, tr_inc B G, tr_out B G, tr_lt G,
    tr_col, tr_sg, tr_neg, tr_pos, val, or_false, and_true]
  refine ⟨⟨⟨Or.inr (Or.inr (Or.inr trivial)), ?_⟩, fun u _ => ?_⟩, ?_⟩
  · by_contra! h
    exact h.2.2.2 (paths_chord B hj h.1 h.2.1 h.2.2.1)
  · cases u
    · simp only [rI, rX, chn, chnTo, Bool.false_eq_true, iff_false]
      refine ⟨fun r hr1 _ => ?_, ?_⟩
      · have h1 := (mem_five hr1).1
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> by_contra! h
        · exact absurd (ranks_cap1 hr hi hj hk h1 h.1 h.2.1 h.2.2.1) (not_le.2 h.2.2.2)
        · exact absurd (ranks_cap2 hr hi hj hk h1 h.1 h.2.1 h.2.2.1) (not_le.2 h.2.2.2)
        · exact absurd (ranks_cap3 hr hi hj hk h1 h.1 h.2.1 h.2.2.1) (not_le.2 h.2.2.2)
        · exact absurd (ranks_cap4 hr hi hj hk h1 h.1 h.2.1 h.2.2.1 h.2.2.2.1) (not_le.2 h.2.2.2.2)
        · exact absurd (ranks_cap5 hr hi hj hk h1 h.1 h.2.1 h.2.2.1) (not_le.2 h.2.2.2)
        · exact absurd (ranks_cap6 hr hi hj hk h1 h.1 h.2.1 h.2.2.1 h.2.2.2.1) (not_le.2 h.2.2.2.2)
      · by_cases h : Ch (neg cup) Q 4 (pt i) (pt j) (pt k)
        · obtain ⟨h1, h2, h3, h4⟩ := paths_A h
          exact ⟨Or.inr h1, Or.inr h2, Or.inr (mt (sg_iff h1 h.lt').1 h3), Or.inr h4⟩
        · exact ⟨Or.inl h, Or.inl h, Or.inl h, Or.inl h⟩
    · simp only [rI, rX, chn, chnTo, iff_true]
      refine ⟨fun r hr1 _ => ?_, ?_⟩
      · have h1 := (mem_five hr1).1
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> by_contra! h
        · exact absurd (ranks_cup1 hr hi hj hk h1 h.1 h.2.1 h.2.2.1) (not_le.2 h.2.2.2)
        · exact absurd (ranks_cup2 hr hi hj hk h1 h.1 h.2.1 h.2.2.1) (not_le.2 h.2.2.2)
        · exact absurd (ranks_cup3 hr hi hj hk h1 h.1 h.2.1 h.2.2.1) (not_le.2 h.2.2.2)
        · exact absurd (ranks_cup4 hr hi hj hk h1 h.1 h.2.1 h.2.2.1 h.2.2.2.1) (not_le.2 h.2.2.2.2)
        · exact absurd (ranks_cup5 hr hi hj hk h1 h.1 h.2.1 h.2.2.1) (not_le.2 h.2.2.2)
        · exact absurd (ranks_cup6 hr hi hj hk h1 h.1 h.2.1 h.2.2.1 h.2.2.2.1) (not_le.2 h.2.2.2.2)
      · by_cases h : Ch cup Q 4 (pt i) (pt j) (pt k)
        · obtain ⟨h1, h2, h3, h4⟩ := paths_A h
          exact ⟨Or.inr h1, Or.inr h2, Or.inr ((sg_iff h1 h.lt').2 h3), Or.inr h4⟩
        · exact ⟨Or.inl h, Or.inl h, Or.inl h, Or.inl h⟩
  · by_cases h : Ch cup Q 5 (pt i) (pt j) (pt k)
    · obtain ⟨h1, h2, h3, h4⟩ := paths_U A.noGon h
      exact ⟨Or.inr h1, Or.inr h2, Or.inr ((sg_iff h1 h.lt').2 h3), Or.inr h4⟩
    · exact ⟨Or.inl h, Or.inl h, Or.inl h, Or.inl h⟩

theorem rank4_ok (B : Ban cup Q) (G : Gen cup Q F pt) (i j k : Nm) : All (val cup Q F pt Y) (F.tab.rank4 i j k) := by
  unfold Tab.rank4
  simp only [all_append, all_ite, all_flatMap, all_cons, all_nil, good_cons, good_nil, tr_not, tr_inc B G, tr_out B G, tr_eq G,
    or_false, and_true]
  constructor
  · intro _ u _ r _ _
    by_cases h : pt i = pt k
    · rw [h]
      exact ⟨Or.inr (not_or_of_imp id), Or.inr (not_or_of_imp id)⟩
    · exact ⟨Or.inl h, Or.inl h⟩
  · intro _ u _ r _ _
    by_cases h : pt j = pt k
    · rw [h]
      exact ⟨Or.inr (not_or_of_imp id), Or.inr (not_or_of_imp id)⟩
    · exact ⟨Or.inl h, Or.inl h⟩

theorem ranks_ok (A : Ambient cup Q) (G : Gen cup Q F pt) {i j : Nm} (hi : i ∈ F.names) (hj : j ∈ F.names) :
    All (val cup Q F pt Y) (F.tab.ranksF i j) := by
  unfold Tab.ranksF
  simp only [all_append, all_ite, all_flatMap]
  exact fun _ => ⟨⟨rank1_ok A.ban G i j, rank2_ok A.ban G hi hj⟩,
    fun k _ => ⟨fun _ => rank3_ok A G i j k, rank4_ok A.ban G i j k⟩⟩

theorem edge_ok (B : Ban cup Q) (G : Gen cup Q F pt) {i j : Nm} (hj : j ∈ F.names) :
    All (val cup Q F pt Y) (F.tab.edgeF i j) := by
  unfold Tab.edgeF
  simp only [all_append, all_ite, all_cons, all_nil, good_cons, good_nil, tr_not, tr_inc B G, tr_out B G, tr_lt G, tr_neg, tr_pos,
    val, or_false, and_true]
  refine ⟨⟨fun h => ?_, fun h => ?_⟩, fun _ => ⟨?_, ?_⟩⟩
  · exact not_or_of_imp fun h1 => ⟨j, hj, h, h1⟩
  · exact not_or_of_imp fun h1 => ⟨j, hj, h, h1⟩
  · by_contra! h
    obtain ⟨⟨l, hl, hen, hlt⟩, h1, h2⟩ := h
    exact absurd (edge_before B h1 (G.en l hl hen).1 hlt) (not_le.2 h2)
  · by_contra! h
    obtain ⟨⟨l, hl, hst, hlt⟩, h1, h2⟩ := h
    exact absurd (edge_after B h1 (G.st l hl hst).1 hlt) (not_le.2 h2)

/-- The diagram on one side. -/
theorem young1_ok (B : Ban cup Q) (G : Gen cup Q F pt) (d : Bool) {i : Nm} (hi : i ∈ F.names) :
    All (val cup Q F pt Y) (F.tab.young1 d i) := by
  unfold Tab.young1
  simp only [all_append, all_ite, all_flatMap, all_cons, all_nil, good_cons, good_nil, tr_not, tr_cell B, tr_neg, or_false, and_true]
  cases d
  · simp only [cel, Frame.mark, Bool.false_eq_true, ite_false, Bool.not_false, ite_true, val]
    refine ⟨⟨fun r hr e he => ⟨⟨⟨fun _ => ?_, fun _ => ?_⟩, fun h => ?_⟩, fun h => ?_⟩, fun h => ?_⟩, fun h => ?_⟩
    · exact not_or_of_imp fun h => h.mono (by omega) le_rfl
    · exact not_or_of_imp fun h => h.mono le_rfl (by omega)
    · obtain ⟨h1, rfl⟩ := h
      exact (young_st B (G.st i hi h1).1 (G.st i hi h1).2).1 r
    · obtain ⟨rfl, rfl⟩ := h
      by_contra! h
      obtain ⟨h1, j, hj, hst, hlt⟩ := h
      exact young_after B (G.st j hj hst).1 hlt h1
    · exact (young_st B (G.st i hi h).1 (G.st i hi h).2).2.1
    · exact (young_en B (G.en i hi h).1 (G.en i hi h).2).2.2
  · simp only [cel, Frame.mark, Bool.false_eq_true, ite_false, Bool.not_true, ite_true, val]
    refine ⟨⟨fun r hr e he => ⟨⟨⟨fun _ => ?_, fun _ => ?_⟩, fun h => ?_⟩, fun h => ?_⟩, fun h => ?_⟩, fun h => ?_⟩
    · exact not_or_of_imp fun h => h.mono (by omega) le_rfl
    · exact not_or_of_imp fun h => h.mono le_rfl (by omega)
    · obtain ⟨h1, rfl⟩ := h
      exact (young_en B (G.en i hi h1).1 (G.en i hi h1).2).1 r
    · obtain ⟨rfl, rfl⟩ := h
      by_contra! h
      obtain ⟨h1, j, hj, hst, hlt⟩ := h
      exact young_before B (G.en j hj hst).1 hlt h1
    · exact (young_en B (G.en i hi h).1 (G.en i hi h).2).2.1
    · exact (young_st B (G.st i hi h).1 (G.st i hi h).2).2.2

theorem young2_ok (A : Ambient cup Q) (G : Gen cup Q F pt) (d : Bool) (i j : Nm) :
    All (val cup Q F pt Y) (F.tab.young2 d i j) := by
  have B := A.ban
  have hr := A.rule
  have hj := G.mem j
  unfold Tab.young2
  simp only [all_append, all_ite, all_ite', all_flatMap, all_map, all_cons, all_nil, good_cons, good_nil, tr_not, tr_cell B,
    tr_eq G, tr_lt' G, tr_rnk B G, or_false, and_true]
  refine fun _ => ⟨fun _ r _ e _ => ?_, fun _ r h1 e h2 => ?_⟩
  · by_cases h : pt i = pt j
    · rw [h]
      exact Or.inr (not_or_of_imp id)
    · exact Or.inl h
  · have h1 := (mem_five h1).1
    have h2 := (mem_four h2).1
    cases d
    · simp only [cel, rkd, rI, ltd]
      refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
      · by_contra! h
        exact h.2.2 (young_pin h.1 h.2.1)
      · by_contra! h
        have := young_turn hr h1 hj h.1 h.2.1
        omega
      · rintro rfl
        exact not_or_of_imp (young_drop_cup h1)
      · rintro rfl
        exact not_or_of_imp (young_drop_cap h2)
    · simp only [cel, rkd, rX, ltd]
      refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
      · by_contra! h
        exact h.2.2 (young_pinR h.1 h.2.1)
      · by_contra! h
        have := young_turnR hr h1 hj h.1 h.2.1
        omega
      · rintro rfl
        exact not_or_of_imp (young_drop_cupR h1)
      · rintro rfl
        exact not_or_of_imp (young_drop_capR h2)

theorem young3_ok (B : Ban cup Q) (i : Nm) : All (val cup Q F pt Y) (Tab.young3 i) := by
  unfold Tab.young3
  simp only [all_flatMap, all_map, good_cons, good_nil, tr_not, tr_cell B, or_false, cel]
  intro r h1 e h2
  by_contra! h
  exact young_opposite B (mem_five h1).1 (mem_five h1).2 (mem_four h2).1 (mem_four h2).2 h.1 h.2

theorem mem_six {t : ℕ × ℕ} (h : t ∈ six) : 1 ≤ t.1 ∧ 1 ≤ t.2 := by
  simp only [six, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by norm_num, by norm_num⟩

theorem tagF_ok (B : Ban cup Q) (d : Bool) (i : Nm) : All (val cup Q F pt Y) (Tab.tagF d i) := by
  unfold Tab.tagF
  simp only [all_flatMap, all_cons, all_nil, good_cons, good_nil, tr_not, tr_cell B, tr_tag, or_false, and_true]
  intro t ht
  have key : lb cup Q d (pt i) = t ↔ cel cup Q d (pt i) 1 t.1 ∧ ¬ cel cup Q d (pt i) 1 (t.1 + 1) ∧
      cel cup Q d (pt i) 2 t.2 ∧ ¬ cel cup Q d (pt i) 2 (t.2 + 1) := by
    cases d
    · exact tag_iff (mem_six ht).1 (mem_six ht).2
    · exact tagR_iff (mem_six ht).1 (mem_six ht).2
  tauto

theorem path1_ok (A : Ambient cup Q) (G : Gen cup Q F pt) (i j k l : Nm) :
    All (val cup Q F pt Y) (F.tab.path1 i j k l) := by
  have hr := A.rule
  have hi := G.mem i
  have hj := G.mem j
  have hk := G.mem k
  have hl := G.mem l
  unfold Tab.path1
  simp only [all_append, all_flatMap, all_cons, all_nil, good_cons, good_nil, tr_not, tr_lt G, tr_col, tr_sg, tr_neg, tr_pos, val,
    or_false, and_true]
  refine ⟨fun u _ => ⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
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
      exact paths_AW_cap hr A.noGon hl h1 h2 h3 h4
    · simp only [iff_true] at h3
      exact paths_AW_cup hr A.noGon hl h1 h2 h3 h4
  · by_contra! h
    exact h.2.2.2 (paths_AU hr hl h.1 h.2.1 h.2.2.1)
  · by_contra! h
    exact h.2.2.2 (paths_UV hr hl h.1 h.2.1 h.2.2.1)

theorem paths_ok (A : Ambient cup Q) (G : Gen cup Q F pt) (i j : Nm) : All (val cup Q F pt Y) (F.tab.pathsF i j) := by
  unfold Tab.pathsF
  simp only [all_ite, all_flatMap]
  exact fun _ k _ _ l _ _ => path1_ok A G i j k l

/-- **All clauses of `oneF` and `twoF`.** -/
theorem general_ok (A : Ambient cup Q) (G : Gen cup Q F pt) : All (val cup Q F pt Y)
    (F.names.flatMap F.tab.oneF ++ F.names.flatMap fun i => F.names.flatMap (F.tab.twoF i)) := by
  have B := A.ban
  simp only [all_append, all_flatMap, Tab.oneF, Tab.twoF]
  refine ⟨fun i hi => ?_, fun i hi j hj => ?_⟩
  · exact ⟨⟨⟨⟨young1_ok B G false hi, young1_ok B G true hi⟩, young3_ok B i⟩, tagF_ok B false i⟩, tagF_ok B true i⟩
  · exact ⟨⟨⟨⟨⟨order_ok G i j, ranks_ok A G hi hj⟩, edge_ok B G hj⟩, young2_ok A G false i j⟩, young2_ok A G true i j⟩,
      paths_ok A G i j⟩

end

end Heptagon.Cover21.Base
