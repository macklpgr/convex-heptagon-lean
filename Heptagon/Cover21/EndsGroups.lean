/-
Copyright (c) 2026 Wilhelm Klopp. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AI systems (Claude, by Anthropic), directed by Wilhelm Klopp
-/
module

public import Heptagon.Cover21.EndsSem
public import Heptagon.Cover21.Chord

/-!
# The clause groups of ends21.cpp hold in the picture

After "Twenty-one points meet every six-cup, and ES(7) at most 66" (hexagonmath.org/2612.07818); check/details/ends.md.

The groups that ends21.cpp and sand.cpp share are stated for one side `d` with the hypotheses for this side only: `Fan` (or `Barrier`) for the paths as they
are if `d = false`, for the paths read from right to left if `d = true`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

@[expose] public section

open Finset

namespace Heptagon.Cover21.Base

open FourCap Heptagon.Cnf Cover22

variable {P : Type*} [LinearOrder P] {cup : P → P → P → Prop} [∀ a b c, Decidable (cup a b c)] {Q : Finset P}
  {F : Frame} {pt : Nm → P} {Y : ℕ → ℕ → ℕ → ℕ → Prop}

variable (cup Q F pt) in
/-- The paths at their names, read from the side `d`. -/
def FanD (d : Bool) : Prop :=
  if d then Fan (P := Pᵒᵈ) (rev cup) Q F.K fun i h => pt (.w (F.K - 1 - i) (5 - h)) else Fan cup Q F.K fun i h => pt (.w i h)

/-- The sign as a relation on the reversed order. -/
abbrev sgD (cup : P → P → P → Prop) : Pᵒᵈ → Pᵒᵈ → Pᵒᵈ → Prop := fun a b c => @sgn P _ cup a b c

omit [∀ a b c, Decidable (cup a b c)] in
theorem sgR (a b c : Pᵒᵈ) : sgD cup a b c ↔ sgn (P := Pᵒᵈ) (rev cup) a b c := (sg_rev (P := P) (cup := cup)).symm

theorem no11_ok {d : Bool} {l : List ℕ} (h : ∀ i ∈ l, lb cup Q d (pt (tip d i)) ≠ (1, 1)) : All (val cup Q F pt Y) (Tab.no11C d l) := by
  unfold Tab.no11C
  simp only [all_map, good_cons, good_nil, tr_not, tr_tag, or_false]
  exact h

theorem low_ok (B : Ban cup Q) (G : Gen cup Q F pt) (hs : ∀ i < F.K, IsSt cup Q (pt (.w i 0))) : All (val cup Q F pt Y) F.tab.lowC := by
  unfold Tab.lowC
  simp only [all_flatMap, all_map, good_cons, good_nil, tr_not, tr_tag, tr_lt G, or_false, List.mem_range]
  refine fun i hi j _ => not_or_of_imp fun h1 h2 => ?_
  have h3 := not_11 B (hs i hi) (G.mem _) h2
  have h4 : labR cup Q (pt (.w j 5)) = (1, 1) := h1
  rw [h4] at h3
  norm_num at h3

theorem corner_ok (h : ∀ i, 0 < i → i < F.K → ∀ j < 6, ∀ a < 5, pt (.w 0 a) < pt (.w 0 5) ∧ pt (.w 0 5) < pt (.w i j) ∧
    ¬ cup (pt (.w 0 a)) (pt (.w 0 5)) (pt (.w i j))) : All (val cup Q F pt Y) F.tab.cornerC := by
  unfold Tab.cornerC
  simp only [all_flatMap, all_map, good_cons, good_nil, tr_not, tr_sg, or_false, List.mem_range]
  intro i hi j hj a ha hc
  have hi : i < F.K - 1 := hi
  obtain ⟨h1, h2, h3⟩ := h (i + 1) (by omega) (by omega) j (by simp at hj; omega) a (by simp at ha; omega)
  exact h3 ((sg_iff h1 h2).1 hc)

theorem corner_ok' (G : Gen cup Q F pt) (hp : pt (.w (F.K - 1) 5) = pt .p) (h : ∀ i, i + 1 < F.K → ∀ a < 6, ∀ j, 0 < j → j < 6 →
    pt (.w i a) < pt (.w (F.K - 1) 0) ∧ pt (.w (F.K - 1) 0) < pt (.w (F.K - 1) j) ∧
    ¬ cup (pt (.w i a)) (pt (.w (F.K - 1) 0)) (pt (.w (F.K - 1) j))) : All (val cup Q F pt Y) F.tab.cornerC' := by
  unfold Tab.cornerC'
  simp only [all_cons, all_flatMap, all_map, good_cons, good_nil, tr_not, tr_sg, tr_eq G, or_false, List.mem_range]
  refine ⟨hp, fun i hi a ha j hj hc => ?_⟩
  have hi : i < F.K - 1 := hi
  obtain ⟨h1, h2, h3⟩ := h i (by omega) a (by simp at ha; omega) j (by simp at hj; omega) (by simp at hj; omega)
  exact h3 ((sg_iff h1 h2).1 hc)

theorem under_ok (G : Gen cup Q F pt) {n : ℕ} {y : Nm} (h : ∀ i, 0 < i → i ≤ n → ∀ j < 6, pt (.w i j) < pt y →
    pt (.w 0 5) < pt (.w i j) ∧ cup (pt (.w 0 5)) (pt (.w i j)) (pt y)) : All (val cup Q F pt Y) (F.tab.underC n y) := by
  unfold Tab.underC
  simp only [all_flatMap, all_map, good_cons, good_nil, tr_not, tr_sg, tr_lt G, or_false, List.mem_range]
  refine fun i hi j hj => not_or_of_imp fun h1 => ?_
  obtain ⟨h2, h3⟩ := h (i + 1) (by omega) (by omega) j (by simp at hj; omega) h1
  exact (sg_iff h2 h1).2 h3

theorem edgeC_ok {Fam : Finset (Finset P)} (G : Pic cup Q F pt Fam) : All (val cup Q F pt Y) F.tab.edgeC := by
  unfold Tab.edgeC
  simp only [all_flatMap, all_ite, all_map, good_cons, good_nil, tr_not, tr_eq G.gen, or_false, List.mem_range]
  intro i hi j hj hij h hh
  have hh : h < 5 := by simp at hh; omega
  refine not_or_of_imp fun h1 h2 => ?_
  exact G.sel.ang.out_ne (i := ⟨i, hi⟩) (j := ⟨j, hj⟩) (fun e => hij.ne (Fin.mk.inj_iff.1 e)) (a := ⟨h, by omega⟩) (b := ⟨h + 1, by omega⟩) rfl h1 h2

theorem outer_ok (B : Ban cup Q) (G : Gen cup Q F pt) (d : Bool) (V : FanD cup Q F pt d) : All (val cup Q F pt Y) (F.tab.outerC d) := by
  unfold Tab.outerC Tab.outer1
  simp only [all_append, all_flatMap, all_ite, all_map, all_cons, all_nil, good_cons, good_nil, tr_not, tr_tag, tr_sg, tr_lt' G, tr_rnk B G, tr_cell B,
    or_false, and_true, List.mem_range]
  intro i hi
  have hi : i < F.K - 1 := hi
  cases d
  · have V : Fan cup Q F.K fun i h => pt (.w i h) := V
    have h2 := V.outer_sem B (S := sgn cup) (fun _ _ _ => Iff.rfl) (i := i + 1) (by omega) (by omega)
    exact ⟨⟨V.first_sem B (i := i + 1) (by omega) (by omega), fun w _ _ => h2.1 _ (G.mem w)⟩, fun j hj => h2.2 (j + 1) (by omega)
      (by have hj : j < F.K - 1 := hj; omega)⟩
  · have V : Fan (P := Pᵒᵈ) (rev cup) Q F.K fun i h => pt (.w (F.K - 1 - i) (5 - h)) := V
    have h2 := V.outer_sem (P := Pᵒᵈ) B.dual (S := sgD cup) sgR (i := i + 1) (by omega) (by omega)
    exact ⟨⟨V.first_sem (P := Pᵒᵈ) B.dual (i := i + 1) (by omega) (by omega), fun w _ _ => h2.1 _ (G.mem w)⟩, fun j hj => h2.2 (j + 1) (by omega)
      (by have hj : j < F.K - 1 := hj; omega)⟩

theorem trans_ok (B : Ban cup Q) (G : Gen cup Q F pt) (d : Bool) (i j : ℕ) : All (val cup Q F pt Y) (F.tab.transC d i j) := by
  unfold Tab.transC
  simp only [all_flatMap, all_ite, all_cons, all_nil, good_cons, good_nil, tr_not, tr_tag, tr_lt' G, tr_rnk B G, or_false, and_true]
  intro _ h _ g _ hg
  cases d
  · exact trans_sem B.rule (G.mem _) (G.mem _) h g hg
  · exact trans_sem (P := Pᵒᵈ) (cup := rev cup) B.dual.rule (G.mem _) (G.mem _) h g hg

theorem over_ok (B : Ban cup Q) (G : Gen cup Q F pt) (d : Bool) (V : FanD cup Q F pt d) {i j : ℕ} (hi : i < F.K) (hj : j < F.K) :
    All (val cup Q F pt Y) (F.tab.overC d i j) := by
  unfold Tab.overC
  simp only [all_ite, all_cons, all_nil, good_cons, good_nil, tr_not, tr_lt' G, tr_rnk B G, or_false, and_true]
  intro _
  cases d
  · have V : Fan cup Q F.K fun i h => pt (.w i h) := V
    exact V.over_sem B hi hj
  · have V : Fan (P := Pᵒᵈ) (rev cup) Q F.K fun i h => pt (.w (F.K - 1 - i) (5 - h)) := V
    exact V.over_sem (P := Pᵒᵈ) B.dual hi hj

theorem digit_ok (B : Ban cup Q) (G : Gen cup Q F pt) (d : Bool) (V : FanD cup Q F pt d) {i j : ℕ} (hi : i < F.K) (hj : j < F.K) :
    All (val cup Q F pt Y) (F.tab.digitC d i j) := by
  unfold Tab.digitC
  simp only [all_append, all_ite, all_cons, all_nil, good_cons, good_nil, tr_not, tr_sg, tr_lt' G, tr_rnk B G, tr_cell B, or_false, and_true]
  intro _
  cases d
  · have V : Fan cup Q F.K fun i h => pt (.w i h) := V
    exact V.digit_sem B (S := sgn cup) (fun _ _ _ => Iff.rfl) hi hj
  · have V : Fan (P := Pᵒᵈ) (rev cup) Q F.K fun i h => pt (.w (F.K - 1 - i) (5 - h)) := V
    exact V.digit_sem (P := Pᵒᵈ) B.dual (S := sgD cup) sgR hi hj

/-- `sepC` and `deepC` from the left. -/
theorem sep_ok (A : Ambient cup Q) (G : Gen cup Q F pt) {m i : ℕ} {X : Finset P} (h : Barrier cup Q X fun j : Fin 6 => pt (.w m j))
    (hr : Six cup Q fun j : Fin 6 => pt (.w i j)) (hX : ∀ j < 6, pt (.w i j) ∈ X) :
    All (val cup Q F pt Y) (F.tab.sepC false m i) ∧ All (val cup Q F pt Y) (F.tab.deepC false m i) := by
  have B := A.ban
  have key := sep_sem (S := sgn cup) (fun _ _ _ => Iff.rfl) A (A := fun j => pt (.w m j)) (r := fun j => pt (.w i j)) h hr hX
  unfold Tab.sepC Tab.deepC
  simp only [all_append, all_flatMap, all_map, all_ite, all_cons, all_nil, good_cons, good_nil, tr_not, tr_sg, tr_lt' G, tr_rnk B G, or_false, and_true]
  refine ⟨⟨⟨⟨fun j hj => key.1.1.1 j (by simp at hj; omega), fun j hj => key.1.1.2 j (by simp at hj; omega)⟩, key.1.2⟩,
    fun w _ _ => key.2.1 _ (G.mem w)⟩, fun j hj => key.2.2 j (by simp at hj; omega)⟩

/-- `sepC` and `deepC` from the right. -/
theorem sep_ok' (A : Ambient cup Q) (G : Gen cup Q F pt) {m i : ℕ} {X : Finset P}
    (h : Barrier (P := Pᵒᵈ) (rev cup) Q X fun j : Fin 6 => pt (.w (F.K - 1 - m) (5 - j)))
    (hr : Six (P := Pᵒᵈ) (rev cup) Q fun j : Fin 6 => pt (.w (F.K - 1 - i) (5 - j))) (hX : ∀ j < 6, pt (.w (F.K - 1 - i) (5 - j)) ∈ X) :
    All (val cup Q F pt Y) (F.tab.sepC true m i) ∧ All (val cup Q F pt Y) (F.tab.deepC true m i) := by
  have B := A.ban
  have key := sep_sem (P := Pᵒᵈ) (cup := rev cup) (S := sgD cup) sgR A.dual (A := fun j => pt (.w (F.K - 1 - m) (5 - j)))
    (r := fun j => pt (.w (F.K - 1 - i) (5 - j))) h hr hX
  unfold Tab.sepC Tab.deepC
  simp only [all_append, all_flatMap, all_map, all_ite, all_cons, all_nil, good_cons, good_nil, tr_not, tr_sg, tr_lt' G, tr_rnk B G, or_false, and_true]
  refine ⟨⟨⟨⟨fun j hj => key.1.1.1 j (by simp at hj; omega), fun j hj => key.1.1.2 j (by simp at hj; omega)⟩, key.1.2⟩,
    fun w _ _ => key.2.1 _ (G.mem w)⟩, fun j hj => key.2.2 j (by simp at hj; omega)⟩

section Both

variable {X : Finset P} (V : Ends cup Q F.K (fun i h => pt (.w i h)) X)

include V

theorem Ends.fanD (d : Bool) : FanD cup Q F pt d := by
  cases d
  · exact V.fan
  · exact V.fan'

/-- `shore`, one side. -/
theorem shore_ok (A : Ambient cup Q) (G : Gen cup Q F pt) (d : Bool) : All (val cup Q F pt Y) (F.tab.shoreC d) := by
  have B := A.ban
  unfold Tab.shoreC Tab.farC
  simp only [all_flatMap, all_append, all_cons, all_nil, good_cons, good_nil, tr_sg, or_false, and_true, List.mem_range]
  intro i hi
  have hi : i < F.K - 2 := hi
  cases d
  · exact ⟨sep_ok A G V.bar (V.fan.six (i + 1) (by omega)) (V.inner (i + 1) (by omega) (by omega)),
      V.far_sem (S := sgn cup) (fun _ _ _ => Iff.rfl) B (i := i + 1) (by omega) (by omega)⟩
  · have W := V.dual
    exact ⟨sep_ok' A G W.bar (W.fan.six (i + 1) (by omega)) (W.inner (i + 1) (by omega) (by omega)),
      W.far_sem (P := Pᵒᵈ) (S := sgD cup) sgR B.dual (i := i + 1) (by omega) (by omega)⟩

/-- `strengthen`, one side. -/
theorem strong_ok (A : Ambient cup Q) (G : Gen cup Q F pt) (d : Bool) : All (val cup Q F pt Y) (F.tab.strongC d) := by
  have B := A.ban
  unfold Tab.strongC
  rw [all_append]
  constructor
  · unfold Tab.strongA
    simp only [all_append, all_flatMap, all_ite, all_cons, all_nil, good_cons, good_nil, tr_not, tr_rnk B G, tr_cell B, or_false, and_true, List.mem_range]
    intro i hi
    have hi : i < F.K - 1 := hi
    cases d
    · refine ⟨(V.fan.isSt B (i := i + 1) (by omega)).two_le B (G.mem _) (V.fan.after (i + 1) (by omega) (by omega)), fun h => ?_⟩
      exact V.strong_sem B (i := i + 1) (by omega) h
    · have W := V.dual
      refine ⟨(W.fan.isSt (P := Pᵒᵈ) B.dual (i := i + 1) (by omega)).two_le (P := Pᵒᵈ) B.dual (G.mem _) (W.fan.after (i + 1) (by omega) (by omega)), fun h => ?_⟩
      exact W.strong_sem (P := Pᵒᵈ) B.dual (i := i + 1) (by omega) h
  · simp only [all_flatMap, all_append, all_ite', List.mem_range]
    exact fun i hi j hj _ => ⟨⟨trans_ok B G d i j, over_ok B G d (V.fanD d) hi hj⟩, digit_ok B G d (V.fanD d) hi hj⟩

end Both

/-- `predecessor`, for the paths `n, …, K - 1`, `n ≥ 1`. -/
theorem preds_of {Fam : Finset (Finset P)} (G : Pic cup Q F pt Fam) (hroot : F.root = fun d => if d then .p else .w 0 0) {n m : ℕ} (hn : 0 < n)
    (hm : m + n = F.K) (h : ∀ j : Fin F.K, n ≤ j.val → KeepS cup Q (fun (j : Fin F.K) (i : Fin 6) => pt (.w j i)) (pt (.w 0 0)) j →
      KeepE cup Q (fun (j : Fin F.K) (i : Fin 6) => pt (.w j i)) (pt .p) j →
      SharedS cup Q (fun (j : Fin F.K) (i : Fin 6) => pt (.w j i)) j ∧ SharedE cup Q (fun (j : Fin F.K) (i : Fin 6) => pt (.w j i)) j) :
    All (val cup Q F pt Y) ((List.range m).flatMap fun i => F.tab.predC (i + n)) := by
  have r0 : pt (F.root false) = pt (.w 0 0) := by rw [hroot]; rfl
  have r1 : pt (F.root true) = pt .p := by rw [hroot]; rfl
  rw [all_flatMap]
  intro i hi
  have hi := List.mem_range.1 hi
  refine pred_ok G.gen fun h1 h2 d => ?_
  have hS := h2 false
  have hE := h2 true
  rw [r0] at hS
  rw [r1] at hE
  obtain ⟨j, hj, hne, h3, h4⟩ := hS
  obtain ⟨l, hl, hne', h5, h6⟩ := hE
  have g : pt (.w 0 0) < pt (.w (i + n) 0) := G.start_lt (i := 0) (j := i + n) (by omega) (by omega) (by omega)
  have key := h ⟨i + n, by omega⟩ (Nat.le_add_left n i) ⟨g.ne', ⟨j, hj⟩, fun e => hne (Fin.mk.inj_iff.1 e), h4, h3⟩
    ⟨h1, ⟨l, hl⟩, fun e => hne' (Fin.mk.inj_iff.1 e), h6, h5⟩
  cases d
  · obtain ⟨m, hm, h7⟩ := key.1
    exact ⟨m, m.2, fun e => hm (Fin.ext e), h7⟩
  · obtain ⟨m, hm, h7⟩ := key.2
    exact ⟨m, m.2, fun e => hm (Fin.ext e), h7⟩

end Heptagon.Cover21.Base
