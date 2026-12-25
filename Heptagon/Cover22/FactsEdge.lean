/-
Copyright (c) 2026 Wilhelm Klopp. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AI systems (Claude, by Anthropic), directed by Wilhelm Klopp
-/
module

public import Heptagon.Cover22.FactsPaths

/-!
# Clause groups `edge`, `young`, `tag`, `exacttag`

After "Twenty-two points meet every six-cup, and an upper bound for the convex heptagon problem" (hexagonmath.org/2612.07752).

`Cell cup Q i r e` is the program's `pin(0,i,r,e)`: one edge of `Q` into `i` has cup rank at least `r` and cap rank at least `e`.
`CellR cup Q i r e` is `pin(1,i,r,e)`: the same for an edge out of `i`.
-/

set_option linter.unusedSectionVars false

@[expose] public section

open Finset

namespace Heptagon.Cover22

open FourCap

variable {P : Type*} [LinearOrder P] {cup : P → P → P → Prop} [∀ a b c, Decidable (cup a b c)] {Q : Finset P}

/-- The second edge of a longest cup that starts with `x, y`. -/
theorem rkO_pred {x y : P} (h : 2 ≤ rkO cup Q x y) :
    ∃ u ∈ Q, y < u ∧ cup x y u ∧ rkO cup Q x y ≤ rkO cup Q y u + 1 := by
  obtain ⟨u, hu, h1, h2, h3⟩ := rk_pred (P := Pᵒᵈ) (c := rev cup) h
  exact ⟨u, hu, h1, h2, h3⟩

/-! ### The edge fact -/

/-- **Edge fact.** `i, j` ends a 5-cup and a 6-cup starts at `y`, strictly after `j`: a 4-cap starts with `i, j`. -/
theorem edge_after (B : Ban cup Q) {i j y : P} (h : 4 ≤ rk cup Q i j) (hy : IsSt cup Q y) (hjy : j < y) :
    3 ≤ rkE cup Q i j := by
  have hr := B.rule
  obtain ⟨hi, hj, hij⟩ := rk_mem (c := cup) (Q := Q) (x := i) (y := j) (by omega)
  obtain ⟨z, hz⟩ := hy
  obtain ⟨hyQ, hzQ, hyz⟩ := rkO_mem (cup := cup) (Q := Q) (x := y) (y := z) (by omega)
  obtain ⟨u, hu, hzu, hc, hle⟩ := rkO_pred (cup := cup) (Q := Q) (x := y) (y := z) (by omega)
  have hjz := hjy.trans hyz
  by_cases h1 : cup i j y
  · have h2 := rk_step hr hi hj hyQ hij hjy h1
    have c1 : ¬ cup i j z := fun h3 => by
      have h4 := rk_step hr hi hj hzQ hij hjz h3
      obtain ⟨D, r, hD, _, hrj⟩ := exists_arc_of_rk B (e := j) (p := z) (by omega)
      exact st_neg B hz (hD.subset hD.mem_start) (hrj.trans hjy) (hD.chord B hyQ (hrj.trans hjy) hyz)
    have c2 : ¬ cup j z u := fun h3 => by
      have h4 := rkO_step hr hj hzQ hu hjz hzu h3
      obtain ⟨D, v, hD, _, hzv⟩ := exists_arc_of_rkO B (x := j) (b := z) (by omega)
      have hyv := hyz.trans hzv
      exact en_neg B (e := j) (p := y) (by omega) (hD.subset hD.mem_end) hyv (hD.chord B hyQ hjy hyv)
    have g1 := rkE_step hr hi hj hzQ hij hjz c1
    have g2 := rkE_step hr hj hzQ hu hjz hzu c2
    have g3 := one_le_rkE (cup := cup) hzQ hu hzu
    omega
  · have g1 := rkE_step hr hi hj hyQ hij hjy h1
    have g2 := rkE_step hr hj hyQ hzQ hjy hyz (st_neg B hz hj hjy)
    have g3 := one_le_rkE (cup := cup) hyQ hzQ hyz
    omega

/-- The edge fact read from right to left: `i, j` starts a 5-cup and a 6-cup ends at `y`, strictly before `i`. -/
theorem edge_before (B : Ban cup Q) {i j y : P} (h : 4 ≤ rkO cup Q i j) (hy : IsEn cup Q y) (hyi : y < i) :
    3 ≤ rk (neg cup) Q i j :=
  edge_after (P := Pᵒᵈ) (cup := rev cup) B.dual (i := j) (j := i) h hy hyi

/-! ### Cells -/

variable (cup Q) in
/-- `pin(0,i,r,e)`: some edge into `i` has cup rank at least `r` and cap rank at least `e`. -/
def Cell (i : P) (r e : ℕ) : Prop := ∃ z, r ≤ rk cup Q z i ∧ e ≤ rk (neg cup) Q z i

variable (cup Q) in
/-- `pin(1,i,r,e)`: some edge out of `i` has cup rank at least `r` and cap rank at least `e`. -/
def CellR (i : P) (r e : ℕ) : Prop := ∃ z, r ≤ rkO cup Q i z ∧ e ≤ rkE cup Q i z

theorem cell_rev {i : P} {r e : ℕ} : Cell (P := Pᵒᵈ) (rev cup) Q i r e ↔ CellR cup Q i r e := Iff.rfl

theorem cellR_rev {i : P} {r e : ℕ} : CellR (P := Pᵒᵈ) (rev cup) Q i r e ↔ Cell cup Q i r e := Iff.rfl

/-- Cells are closed downward (the first two clauses of `young`). -/
theorem Cell.mono {i : P} {r e r' e' : ℕ} (h : Cell cup Q i r e) (h1 : r' ≤ r) (h2 : e' ≤ e) :
    Cell cup Q i r' e' := by
  obtain ⟨z, g1, g2⟩ := h
  exact ⟨z, h1.trans g1, h2.trans g2⟩

theorem CellR.mono {i : P} {r e r' e' : ℕ} (h : CellR cup Q i r e) (h1 : r' ≤ r) (h2 : e' ≤ e) :
    CellR cup Q i r' e' := by
  obtain ⟨z, g1, g2⟩ := h
  exact ⟨z, h1.trans g1, h2.trans g2⟩

/-- Cells outside of the 5 x 4 diagram are empty (`pin` returns false there). -/
theorem Cell.le (B : Ban cup Q) {i : P} {r e : ℕ} (h : Cell cup Q i r e) : r ≤ 5 ∧ e ≤ 4 := by
  obtain ⟨z, g1, g2⟩ := h
  exact ⟨g1.trans (rkI_le B z i), g2.trans (rkD_le B z i)⟩

theorem CellR.le (B : Ban cup Q) {i : P} {r e : ℕ} (h : CellR cup Q i r e) : r ≤ 5 ∧ e ≤ 4 :=
  Cell.le (P := Pᵒᵈ) (cup := rev cup) B.dual h

/-- The first digit: column 1. -/
theorem cell_one {x : P} {h : ℕ} (h1 : 1 ≤ h) : Cell cup Q x 1 h ↔ h ≤ hgt cup Q x := by
  constructor
  · rintro ⟨z, g1, g2⟩
    exact g2.trans (le_hgt (rk_mem (c := neg cup) (h1.trans g2)).1)
  · intro h2
    obtain ⟨u, hu, he⟩ := hgt_spec (c := cup) (Q := Q) (x := x) (h1.trans h2)
    have h3 := rk_mem (c := neg cup) (Q := Q) (x := u) (y := x) (by omega)
    exact ⟨u, one_le_rk h3.1 h3.2.1 h3.2.2, by omega⟩

/-- The second digit: column 2. -/
theorem cell_two {x : P} {a : ℕ} (h1 : 1 ≤ a) : Cell cup Q x 2 a ↔ a ≤ sec cup Q x := by
  constructor
  · rintro ⟨z, g1, g2⟩
    exact g2.trans (le_sec (rk_mem (c := neg cup) (h1.trans g2)).1 g1)
  · intro h2
    obtain ⟨u, hu, hu2, he⟩ := sec_spec (c := cup) (Q := Q) (x := x) (h1.trans h2)
    exact ⟨u, hu2, by omega⟩

theorem cellR_one {x : P} {h : ℕ} (h1 : 1 ≤ h) : CellR cup Q x 1 h ↔ h ≤ (labR cup Q x).1 :=
  cell_one (P := Pᵒᵈ) (cup := rev cup) h1

theorem cellR_two {x : P} {a : ℕ} (h1 : 1 ≤ a) : CellR cup Q x 2 a ↔ a ≤ (labR cup Q x).2 :=
  cell_two (P := Pᵒᵈ) (cup := rev cup) h1

/-- `tag(x,0,ha)`: the label of `x` has the digits `h, a`. -/
theorem tag_iff {x : P} {h a : ℕ} (hh : 1 ≤ h) (ha : 1 ≤ a) : lab cup Q x = (h, a) ↔
    Cell cup Q x 1 h ∧ ¬ Cell cup Q x 1 (h + 1) ∧ Cell cup Q x 2 a ∧ ¬ Cell cup Q x 2 (a + 1) := by
  rw [cell_one hh, cell_one (by omega), cell_two ha, cell_two (by omega), lab, Prod.mk.injEq]
  omega

/-- `tag(x,1,ha)`: the label of `x` as an end. -/
theorem tagR_iff {x : P} {h a : ℕ} (hh : 1 ≤ h) (ha : 1 ≤ a) : labR cup Q x = (h, a) ↔
    CellR cup Q x 1 h ∧ ¬ CellR cup Q x 1 (h + 1) ∧ CellR cup Q x 2 a ∧ ¬ CellR cup Q x 2 (a + 1) :=
  tag_iff (P := Pᵒᵈ) (cup := rev cup) hh ha

/-- Clauses of `young` at a marked start: cell (r,4) is absent; cell (2,1) is present (the second digit is positive);
outgoing cell (5,1) is present. -/
theorem young_st (B : Ban cup Q) {i : P} (h : IsSt cup Q i) (hs : 1 ≤ sec cup Q i) :
    (∀ r, ¬ Cell cup Q i r 4) ∧ Cell cup Q i 2 1 ∧ CellR cup Q i 5 1 := by
  refine ⟨fun r ⟨z, _, g⟩ => ?_, (cell_two le_rfl).2 hs, ?_⟩
  · have := h.rk_le B (i := z)
    omega
  · obtain ⟨b, hb⟩ := h
    have := rkO_mem (cup := cup) (Q := Q) (x := i) (y := b) (by omega)
    exact ⟨b, hb, one_le_rkE this.1 this.2.1 this.2.2⟩

theorem young_en (B : Ban cup Q) {i : P} (h : IsEn cup Q i) (hs : 1 ≤ (labR cup Q i).2) :
    (∀ r, ¬ CellR cup Q i r 4) ∧ CellR cup Q i 2 1 ∧ Cell cup Q i 5 1 :=
  young_st (P := Pᵒᵈ) (cup := rev cup) B.dual h hs

/-- Clause `¬ pin(0,i,4,3) ∨ ¬ after[i]`. -/
theorem young_after (B : Ban cup Q) {i y : P} (hy : IsSt cup Q y) (hiy : i < y) : ¬ Cell cup Q i 4 3 := by
  rintro ⟨z, g1, g2⟩
  have := edge_after B g1 hy hiy
  have := B.caps z i
  omega

/-- Clause `¬ pin(1,i,4,3) ∨ ¬ before[i]`. -/
theorem young_before (B : Ban cup Q) {i y : P} (hy : IsEn cup Q y) (hyi : y < i) : ¬ CellR cup Q i 4 3 :=
  young_after (P := Pᵒᵈ) (cup := rev cup) B.dual hy hyi

/-- Clause `I(i,j,0,r) → I(i,j,1,e) → pin(0,j,r,e)`. -/
theorem young_pin {i j : P} {r e : ℕ} (h1 : r ≤ rk cup Q i j) (h2 : e ≤ rk (neg cup) Q i j) :
    Cell cup Q j r e := ⟨i, h1, h2⟩

theorem young_pinR {i j : P} {r e : ℕ} (h1 : r ≤ rkO cup Q j i) (h2 : e ≤ rkE cup Q j i) :
    CellR cup Q j r e := ⟨i, h1, h2⟩

/-- Clause `L[i][j] → pin(0,i,r,e) → I(i,j,0,r+1) ∨ I(i,j,1,e+1)`. -/
theorem young_turn (hr : FourPointRule cup) {i j : P} {r e : ℕ} (h1 : 1 ≤ r) (hj : j ∈ Q) (hij : i < j)
    (h : Cell cup Q i r e) : r + 1 ≤ rk cup Q i j ∨ e + 1 ≤ rk (neg cup) Q i j := by
  obtain ⟨z, g1, g2⟩ := h
  obtain ⟨hz, hi, hzi⟩ := rk_mem (c := cup) (h1.trans g1)
  by_cases hc : cup z i j
  · have := rk_step hr hz hi hj hzi hij hc
    omega
  · have := rkD_step hr hz hi hj hzi hij hc
    omega

theorem young_turnR (hr : FourPointRule cup) {i j : P} {r e : ℕ} (h1 : 1 ≤ r) (hj : j ∈ Q) (hji : j < i)
    (h : CellR cup Q i r e) : r + 1 ≤ rkO cup Q j i ∨ e + 1 ≤ rkE cup Q j i :=
  young_turn (P := Pᵒᵈ) (cup := rev cup) hr.dual h1 hj hji h

/-- Clause `I(i,j,0,r+1) → pin(0,i,r,1)`. -/
theorem young_drop_cup {i j : P} {r : ℕ} (h1 : 1 ≤ r) (h : r + 1 ≤ rk cup Q i j) : Cell cup Q i r 1 := by
  obtain ⟨u, hu, hui, _, hle⟩ := rk_pred (c := cup) (Q := Q) (x := i) (y := j) (by omega)
  have hi := (rk_mem (c := cup) (Q := Q) (x := i) (y := j) (by omega)).1
  exact ⟨u, by omega, one_le_rk hu hi hui⟩

/-- Clause `I(i,j,1,e+1) → pin(0,i,1,e)`. -/
theorem young_drop_cap {i j : P} {e : ℕ} (h1 : 1 ≤ e) (h : e + 1 ≤ rk (neg cup) Q i j) : Cell cup Q i 1 e := by
  obtain ⟨u, hu, hui, _, hle⟩ := rk_pred (c := neg cup) (Q := Q) (x := i) (y := j) (by omega)
  have hi := (rk_mem (c := neg cup) (Q := Q) (x := i) (y := j) (by omega)).1
  exact ⟨u, one_le_rk hu hi hui, by omega⟩

theorem young_drop_cupR {i j : P} {r : ℕ} (h1 : 1 ≤ r) (h : r + 1 ≤ rkO cup Q j i) : CellR cup Q i r 1 :=
  young_drop_cup (P := Pᵒᵈ) (cup := rev cup) h1 h

theorem young_drop_capR {i j : P} {e : ℕ} (h1 : 1 ≤ e) (h : e + 1 ≤ rkE cup Q j i) : CellR cup Q i 1 e :=
  young_drop_cap (P := Pᵒᵈ) (cup := rev cup) h1 h

/-- Clause `¬ pin(0,i,r,e) ∨ ¬ pin(1,i,6-r,5-e)`. -/
theorem young_opposite (B : Ban cup Q) {i : P} {r e : ℕ} (h1 : 1 ≤ r) (h5 : r ≤ 5) (e1 : 1 ≤ e) (e4 : e ≤ 4)
    (h : Cell cup Q i r e) (h' : CellR cup Q i (6 - r) (5 - e)) : False := by
  obtain ⟨w, g3, g4⟩ := h'
  have hw := rkO_mem (cup := cup) (Q := Q) (x := i) (y := w) (by omega)
  rcases young_turn B.rule h1 hw.2.1 hw.2.2 h with h2 | h2
  · have := B.cups i w
    omega
  · have := B.caps i w
    omega

/-! ### `exacttag` -/

/-- The clauses of `exacttag(v,0,h,a,g)` if `v` has the label `ha`, for every other point `u`. -/
theorem exacttag (hr : FourPointRule cup) {u v : P} {h a : ℕ} (hh : 1 ≤ h) (ha : 1 ≤ a) (hu : u ∈ Q)
    (hv : v ∈ Q) (hg : lab cup Q v = (h, a)) :
    (Cell cup Q v 1 h ∧ ¬ Cell cup Q v 1 (h + 1) ∧ Cell cup Q v 2 a ∧ ¬ Cell cup Q v 2 (a + 1)) ∧
    ¬ h + 1 ≤ rk (neg cup) Q u v ∧ ¬ (2 ≤ rk cup Q u v ∧ a + 1 ≤ rk (neg cup) Q u v) ∧
    ¬ h + 2 ≤ rk (neg cup) Q v u ∧ (v < u → 2 ≤ rk cup Q v u ∨ h + 1 ≤ rk (neg cup) Q v u) ∧
    (v < u → 3 ≤ rk cup Q v u ∨ a + 1 ≤ rk (neg cup) Q v u) := by
  have ht := (tag_iff hh ha).1 hg
  obtain ⟨t1, t2, t3, t4⟩ := ht
  refine ⟨⟨t1, t2, t3, t4⟩, fun h1 => ?_, fun h1 => t4 ⟨u, h1⟩, fun h1 => ?_, fun h1 => ?_, fun h1 => ?_⟩
  · have := (rk_mem (c := neg cup) (Q := Q) (x := u) (y := v) (by omega)).2.2
    exact t2 ⟨u, one_le_rk hu hv this, h1⟩
  · exact t2 (young_drop_cap (by omega) (j := u) h1)
  · exact young_turn hr le_rfl hu h1 t1
  · exact young_turn hr (by norm_num) hu h1 t3

theorem exacttagR (hr : FourPointRule cup) {u v : P} {h a : ℕ} (hh : 1 ≤ h) (ha : 1 ≤ a) (hu : u ∈ Q)
    (hv : v ∈ Q) (hg : labR cup Q v = (h, a)) :
    (CellR cup Q v 1 h ∧ ¬ CellR cup Q v 1 (h + 1) ∧ CellR cup Q v 2 a ∧ ¬ CellR cup Q v 2 (a + 1)) ∧
    ¬ h + 1 ≤ rkE cup Q v u ∧ ¬ (2 ≤ rkO cup Q v u ∧ a + 1 ≤ rkE cup Q v u) ∧
    ¬ h + 2 ≤ rkE cup Q u v ∧ (u < v → 2 ≤ rkO cup Q u v ∨ h + 1 ≤ rkE cup Q u v) ∧
    (u < v → 3 ≤ rkO cup Q u v ∨ a + 1 ≤ rkE cup Q u v) :=
  exacttag (P := Pᵒᵈ) (cup := rev cup) hr.dual hh ha hu hv hg

/-- The digits at a start with positive second digit: `tagbudget`, `same`, `degrees` and `cycle` list all six. -/
theorem lab_mem_six (B : Ban cup Q) {x : P} (h : IsSt cup Q x) (hs : 1 ≤ sec cup Q x) :
    lab cup Q x ∈ [(1, 1), (2, 1), (2, 2), (3, 1), (3, 2), (3, 3)] := by
  have h1 := h.hgt_le B
  have h2 := sec_le_hgt (c := cup) (Q := Q) (x := x)
  simp only [lab, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false]
  omega

theorem labR_mem_six (B : Ban cup Q) {x : P} (h : IsEn cup Q x) (hs : 1 ≤ (labR cup Q x).2) :
    labR cup Q x ∈ [(1, 1), (2, 1), (2, 2), (3, 1), (3, 2), (3, 3)] :=
  lab_mem_six (P := Pᵒᵈ) (cup := rev cup) B.dual h hs

end Heptagon.Cover22
