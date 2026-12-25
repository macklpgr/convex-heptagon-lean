/-
Copyright (c) 2026 Wilhelm Klopp. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AI systems (Claude, by Anthropic), directed by Wilhelm Klopp
-/
module

public import Heptagon.Cover21.IsolatedFormula
public import Heptagon.Cover21.BaseGroups
public import Heptagon.Cover21.IsoElig

/-!
# The meaning of the variables of isolated.py

After "Twenty-one points meet every six-cup, and ES(7) at most 66" (hexagonmath.org/2612.07818); check/details/isolated.md, check/assignment.md.

`val`: "Every variable constructed by a Boolean connective receives its ordinary truth value." `defL_ok`: the defining clauses hold.
`sem cup Q k pt`: the meaning in the picture `pt : Nm → P`; then `tr_lt`, `tr_I`, … say what the literals mean, with side condition `1 ≤ r` for ranks.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

@[expose] public section

open Finset

namespace Heptagon.Cover21.Isolated

open FourCap Heptagon.Cnf
open Cover22 hiding Nm Tab isF col Tr Good All tr_not tr_pos tr_neg good_nil good_cons good_map all_nil all_cons all_append all_flatMap all_map all_ite all_ite'
  not_unsat Gen val tr_lt tr_inc tr_out tr_tag tr_sg tr_col L Clause
open Base (Nm Tab Frame isF col Tr Good All tr_not tr_pos tr_neg good_nil good_cons good_map all_nil all_cons all_append all_flatMap all_map all_ite all_ite'
  not_unsat Gen Pic)

/-! ### Propositional variables -/

section PropVar

variable (bv : Base.Var → Prop) (c5 : Nm → Nm → Nm → Prop) (la : ℕ → Prop)

/-- The value of a formula, and of a list of formulas as a disjunction. -/
def val2 : V → Prop × Prop
  | .b x => (bv x, False)
  | .cap5 i j k => (c5 i j k, False)
  | .last j => (la j, False)
  | .tt => (True, False)
  | .no a => (¬ (val2 a).1, False)
  | .and a d => ((val2 a).1 ∧ (val2 d).1, False)
  | .any l => ((val2 l).2, False)
  | .nil => (False, False)
  | .cons a l => (False, (val2 a).1 ∨ (val2 l).2)

def val (x : V) : Prop := (val2 bv c5 la x).1

variable {bv c5 la}

theorem tr_up {l : Lit Base.Var} : Tr (val bv c5 la) (up l) ↔ Tr bv l := by
  cases l <;> exact Iff.rfl

theorem val_enc {l : L} : val bv c5 la (enc l) ↔ Tr (val bv c5 la) l := by
  cases l with
  | tt => exact Iff.rfl
  | ff => exact ⟨fun h => h trivial, fun h => h.elim⟩
  | pos x => exact Iff.rfl
  | neg x => exact Iff.rfl

theorem tr_dec {x : V} : Tr (val bv c5 la) (dec x) ↔ val bv c5 la x := by
  induction x with
  | no a ih =>
    rw [dec, tr_not, ih]
    exact Iff.rfl
  | _ => exact Iff.rfl

theorem tr_both {a d : L} : Tr (val bv c5 la) (both a d) ↔ Tr (val bv c5 la) a ∧ Tr (val bv c5 la) d := by
  rw [← val_enc (l := a), ← val_enc (l := d)]
  exact Iff.rfl

theorem tr_any {l : List L} : Tr (val bv c5 la) (any l) ↔ ∃ a ∈ l, Tr (val bv c5 la) a := by
  change (val2 bv c5 la (enl l)).2 ↔ _
  induction l with
  | nil => simp [enl, val2]
  | cons a l ih =>
    simp only [enl, val2, ih, List.mem_cons, exists_eq_or_imp]
    exact or_congr_left val_enc

theorem list_iff {l : V} : (val2 bv c5 la l).2 ↔ ∃ a ∈ l.list, Tr (val bv c5 la) a := by
  induction l with
  | cons a l _ ih =>
    simp only [V.list, val2, ih, List.mem_cons, exists_eq_or_imp]
    exact or_congr_left tr_dec.symm
  | _ => simp [V.list, val2]

theorem defs_ok (x : V) : All (val bv c5 la) x.defs := by
  induction x with
  | no a ih => exact ih
  | and a d ih1 ih2 =>
    simp only [V.defs, all_append, all_cons, all_nil, good_cons, good_nil, tr_not, tr_dec, tr_pos, tr_neg, or_false, and_true]
    refine ⟨⟨?_, ih1⟩, ih2⟩
    have : val bv c5 la (.and a d) ↔ val bv c5 la a ∧ val bv c5 la d := Iff.rfl
    tauto
  | any l ih =>
    simp only [V.defs, all_append, all_cons, all_nil, all_map, good_cons, good_nil, tr_not, tr_pos, tr_neg, or_false, and_true]
    have : val bv c5 la (.any l) ↔ ∃ a ∈ l.list, Tr (val bv c5 la) a := list_iff
    exact ⟨⟨not_or_of_imp fun h => this.1 h, fun a ha => not_or_of_imp fun h => this.2 ⟨a, ha, h⟩⟩, ih⟩
  | cons a l ih1 ih2 => simpa only [V.defs, all_append] using ⟨ih1, ih2⟩
  | _ => simp [V.defs, all_nil]

theorem defL_ok (l : L) : All (val bv c5 la) (defL l) := by
  cases l with
  | pos x => exact defs_ok x
  | neg x => exact defs_ok x
  | _ => exact all_nil.2 trivial

end PropVar

/-! ### The literals -/

variable {P : Type*} [LinearOrder P] {cup : P → P → P → Prop} [∀ a b c, Decidable (cup a b c)] {Q : Finset P}

variable (cup Q) in
/-- The meaning in the picture. -/
def sem (k : Key) (pt : Nm → P) : V → Prop :=
  val (Base.val cup Q k.frame pt fun _ _ _ _ => True) (fun i j l => Ch (neg cup) Q 5 (pt i) (pt j) (pt l)) fun m => ∀ i < k.K, pt (E i) ≤ pt (E m)

section Literals

variable {k : Key} {pt : Nm → P}

theorem sem_up {l : Lit Base.Var} : Tr (sem cup Q k pt) (up l) ↔ Tr (Base.val cup Q k.frame pt fun _ _ _ _ => True) l := tr_up

theorem sem_both {a d : L} : Tr (sem cup Q k pt) (both a d) ↔ Tr (sem cup Q k pt) a ∧ Tr (sem cup Q k pt) d := tr_both

theorem sem_any {l : List L} : Tr (sem cup Q k pt) (any l) ↔ ∃ a ∈ l, Tr (sem cup Q k pt) a := tr_any

theorem def_ok (l : L) : All (sem cup Q k pt) (defL l) := defL_ok l

theorem tr_lt (G : Gen cup Q k.frame pt) {i j : Nm} : Tr (sem cup Q k pt) (k.ctx.lt i j) ↔ pt i < pt j := sem_up.trans (Base.tr_lt G)

theorem lt_of_kn (G : Gen cup Q k.frame pt) {i j : Nm} (h : k.ctx.kn i j = true) : pt i < pt j := k.frame.kn_ok G.forced i j h

theorem not_lt_of_ok (G : Gen cup Q k.frame pt) {i j : Nm} (h : ¬ k.ctx.ok i j = true) : ¬ pt i < pt j := fun h1 => by
  have h2 := Base.not_isF ((Base.tr_lt (Y := fun _ _ _ _ => True) G).2 h1)
  refine h ?_
  change (!isF (k.frame.tab.lt i j)) = true
  simpa using h2

theorem tr_inc (B : Ban cup Q) (G : Gen cup Q k.frame pt) {u : Bool} {i j : Nm} {r : ℕ} (hr : 1 ≤ r) :
    Tr (sem cup Q k pt) (k.ctx.inc u i j r) ↔ r ≤ rI cup Q u (pt i) (pt j) := by
  unfold Ctx.inc
  split_ifs with h
  · exact sem_up.trans (Base.tr_inc B G)
  · refine iff_of_false id fun h1 => not_lt_of_ok G h ?_
    exact (Base.rI_one G u).1 (hr.trans h1)

theorem tr_out (B : Ban cup Q) (G : Gen cup Q k.frame pt) {u : Bool} {i j : Nm} {r : ℕ} (hr : 1 ≤ r) :
    Tr (sem cup Q k pt) (k.ctx.out u i j r) ↔ r ≤ rX cup Q u (pt i) (pt j) := by
  unfold Ctx.out
  split_ifs with h
  · exact sem_up.trans (Base.tr_out B G)
  · refine iff_of_false id fun h1 => not_lt_of_ok G h ?_
    exact (Base.rX_one G u).1 (hr.trans h1)

theorem tr_I (B : Ban cup Q) (G : Gen cup Q k.frame pt) {i j : Nm} {r : ℕ} (hr : 1 ≤ r) :
    Tr (sem cup Q k pt) (k.ctx.inc true i j r) ↔ r ≤ rk cup Q (pt i) (pt j) := tr_inc B G hr

theorem tr_R (B : Ban cup Q) (G : Gen cup Q k.frame pt) {i j : Nm} {r : ℕ} (hr : 1 ≤ r) :
    Tr (sem cup Q k pt) (k.ctx.inc false i j r) ↔ r ≤ rk (neg cup) Q (pt i) (pt j) := tr_inc B G hr

theorem tr_O (B : Ban cup Q) (G : Gen cup Q k.frame pt) {i j : Nm} {r : ℕ} (hr : 1 ≤ r) :
    Tr (sem cup Q k pt) (k.ctx.out true i j r) ↔ r ≤ rkO cup Q (pt i) (pt j) := tr_out B G hr

theorem tr_W (B : Ban cup Q) (G : Gen cup Q k.frame pt) {i j : Nm} {r : ℕ} (hr : 1 ≤ r) :
    Tr (sem cup Q k pt) (k.ctx.out false i j r) ↔ r ≤ rkE cup Q (pt i) (pt j) := tr_out B G hr

theorem tr_sig {i j l : Nm} : Tr (sem cup Q k pt) (sig i j l) ↔ sgn cup (pt i) (pt j) (pt l) := sem_up.trans Base.tr_sg

theorem tr_pin (B : Ban cup Q) {i : Nm} {a d : ℕ} : Tr (sem cup Q k pt) (pin false i a d) ↔ Cell cup Q (pt i) a d := sem_up.trans (Base.tr_cell B)

theorem tr_pin' (B : Ban cup Q) {i : Nm} {a d : ℕ} : Tr (sem cup Q k pt) (pin true i a d) ↔ CellR cup Q (pt i) a d := sem_up.trans (Base.tr_cell B)

theorem tr_tag {i : Nm} {t : ℕ × ℕ} : Tr (sem cup Q k pt) (tag false i t) ↔ lab cup Q (pt i) = t := sem_up.trans Base.tr_tag

theorem tr_tag' {i : Nm} {t : ℕ × ℕ} : Tr (sem cup Q k pt) (tag true i t) ↔ labR cup Q (pt i) = t := sem_up.trans Base.tr_tag

theorem tr_tagb {r : Bool} {i : Nm} {t : ℕ × ℕ} : Tr (sem cup Q k pt) (tag r i t) ↔ lb cup Q r (pt i) = t := sem_up.trans Base.tr_tag

theorem tr_pinb (B : Ban cup Q) {r : Bool} {i : Nm} {a d : ℕ} : Tr (sem cup Q k pt) (pin r i a d) ↔ cel cup Q r (pt i) a d := sem_up.trans (Base.tr_cell B)

theorem tr_six {i j : Nm} : Tr (sem cup Q k pt) (six6 i j) ↔ Cc cup Q 6 (pt i) (pt j) := Iff.rfl

theorem tr_span4 {u : Bool} {i j : Nm} : Tr (sem cup Q k pt) (span4 u i j) ↔ chnTo cup Q u 4 (pt i) (pt j) := Iff.rfl

theorem tr_path4 {u : Bool} {i j l : Nm} : Tr (sem cup Q k pt) (path4 u i j l) ↔ chn cup Q u 4 (pt i) (pt j) (pt l) := Iff.rfl

theorem tr_path5 {u : Bool} {i j l : Nm} : Tr (sem cup Q k pt) (path5 u i j l) ↔ chn cup Q u 5 (pt i) (pt j) (pt l) := by
  cases u <;> exact Iff.rfl

theorem tr_last {m : ℕ} : Tr (sem cup Q k pt) (last m) ↔ ∀ i < k.K, pt (E i) ≤ pt (E m) := Iff.rfl

theorem tr_cl {u : Bool} {l : L} : Tr (sem cup Q k pt) (cl u l) ↔ (Tr (sem cup Q k pt) l ↔ u = true) := by
  cases u <;> simp [cl, tr_not]

theorem tr_before {i : Nm} : Tr (sem cup Q k pt) (Ctx.before i) ↔ ∃ j ∈ k.names, k.frame.en j = true ∧ pt j < pt i := Iff.rfl

theorem tr_after {i : Nm} : Tr (sem cup Q k pt) (Ctx.after i) ↔ ∃ j ∈ k.names, k.frame.st j = true ∧ pt i < pt j := Iff.rfl

theorem mem_rg {a b i : ℕ} : i ∈ rg a b ↔ a ≤ i ∧ i < b := by simp [rg, and_comm]

theorem mem_others {i m : ℕ} : i ∈ k.ctx.others m ↔ i < k.K ∧ i ≠ m := by simp [Ctx.others, Ctx.K, Key.ctx]

/-- Implications instead of clauses. -/
theorem imp_or {a b : Prop} : (¬ a ∨ b) ↔ (a → b) := imp_iff_not_or.symm

end Literals

end Heptagon.Cover21.Isolated
