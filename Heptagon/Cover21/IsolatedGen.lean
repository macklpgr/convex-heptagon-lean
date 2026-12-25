/-
Copyright (c) 2026 Wilhelm Klopp. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AI systems (Claude, by Anthropic), directed by Wilhelm Klopp
-/
module

public import Heptagon.Cover21.IsolatedVal

/-!
# isolated.py: order, ranks, chains, ties, diagrams

After "Twenty-one points meet every six-cup, and ES(7) at most 66" (hexagonmath.org/2612.07818); check/details/isolated.md, "Shared base", and check/assignment.md.

`clauses B G` rewrites a group of clauses to statements about points. `gen_ok`: the clauses for one or two names of `Ctx.base` hold, for any points
that satisfy `Gen`.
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
  not_unsat Gen Pic good_append)

/-- Clauses become statements about points. -/
macro "clauses" B:term:max G:term:max : tactic => `(tactic|
  simp only [all_append, all_flatMap, all_map, all_ite, all_ite', all_cons, all_nil, good_append, good_cons, good_nil, good_map, tr_not, or_false, false_or, or_assoc,
    and_true, true_and, tr_lt $G, tr_sig, tr_pin $B, tr_pin' $B, tr_tag, tr_tag', tr_I $B $G, tr_R $B $G, tr_O $B $G, tr_W $B $G, tr_six, le_refl,
    Nat.le_add_left, show ∀ k : Key, k.ctx.k = k from fun _ => rfl, show ∀ k : Key, k.ctx.K = k.K from fun _ => rfl,
    show ∀ k : Key, k.ctx.N = k.names from fun _ => rfl, List.mem_range, Nat.reduceLeDiff, Nat.reduceSub, Nat.reduceAdd])

/-- Clauses with leading negated literals become implications. -/
macro "imps" : tactic => `(tactic| simp only [imp_or])

variable {P : Type*} [LinearOrder P] {cup : P → P → P → Prop} [∀ a b c, Decidable (cup a b c)] {Q : Finset P} {k : Key} {pt : Nm → P}

theorem order_ok (_B : Ban cup Q) (G : Gen cup Q k.frame pt) (i j : Nm) : All (sem cup Q k pt) (k.ctx.orderC i j) := by
  unfold Ctx.orderC
  clauses _B G
  imps
  exact ⟨fun h1 h2 => lt_asymm h1 h2, fun _ t _ h => lt_or_ge (pt i) (pt t) |>.imp_right fun h1 => h1.trans_lt h⟩

theorem rank_ok (B : Ban cup Q) (G : Gen cup Q k.frame pt) (i j : Nm) : All (sem cup Q k pt) (k.ctx.rankC i j) := by
  unfold Ctx.rankC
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

theorem turn_ok (A : Ambient cup Q) (G : Gen cup Q k.frame pt) (i j l : Nm) : All (sem cup Q k pt) (k.ctx.turnC i j l) := by
  have B := A.ban
  have hr := A.rule
  have hi := G.mem i
  have hj := G.mem j
  have hk := G.mem l
  unfold Ctx.turnC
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
  · simp only [good_cons, good_nil, tr_not, tr_path4, tr_span4, or_false, imp_or]
    cases u <;> exact Ch.toCc
  · simp only [good_cons, good_nil, tr_not, tr_path4, tr_inc B G (show 1 ≤ 3 by norm_num), or_false, imp_or]
    cases u <;> exact Ch.rk
  · simp only [good_cons, good_nil, tr_not, tr_path5, tr_span4, or_false, imp_or]
    cases u
    · exact fun h h' => no_four_five A.noGon h' (Ch.toCc h)
    · exact fun h h' => no_five_four A.noGon (Ch.toCc h) h'
  · clauses B G
    imps
    exact fun h1 h2 h3 => paths_chord B hj h3 h1 h2
  · simp only [good_cons, good_nil, tr_not, tr_path5, tr_I B G (show 1 ≤ 4 by norm_num), or_false, imp_or]
    exact Ch.rk

theorem pack_ok (A : Ambient cup Q) (G : Gen cup Q k.frame pt) (i j l m : Nm) : All (sem cup Q k pt) (k.ctx.packC i j l m) := by
  have hr := A.rule
  have hi := G.mem i
  have hj := G.mem j
  have hk := G.mem l
  have hl := G.mem m
  unfold Ctx.packC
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

theorem chain_ok (A : Ambient cup Q) (G : Gen cup Q k.frame pt) (i j : Nm) : All (sem cup Q k pt) (k.ctx.chainC i j) := by
  unfold Ctx.chainC
  simp only [all_ite, all_ite', all_flatMap, all_append]
  exact fun _ l _ _ _ => ⟨turn_ok A G i j l, fun m _ _ _ => pack_ok A G i j l m⟩

theorem same_ok (G : Gen cup Q k.frame pt) {i j : Nm} {a d : L} (h : pt i = pt j → (Tr (sem cup Q k pt) a ↔ Tr (sem cup Q k pt) d)) :
    All (sem cup Q k pt) (k.ctx.same i j a d) := by
  unfold Ctx.same
  simp only [all_cons, all_nil, good_cons, good_nil, tr_not, tr_lt G, or_false, and_true]
  rcases lt_trichotomy (pt i) (pt j) with h1 | h1 | h1
  · exact ⟨Or.inl h1, Or.inl h1⟩
  · have := h h1
    tauto
  · exact ⟨Or.inr (Or.inl h1), Or.inr (Or.inl h1)⟩

theorem tie_ok (B : Ban cup Q) (G : Gen cup Q k.frame pt) (i j : Nm) : All (sem cup Q k pt) (k.ctx.tieC i j) := by
  unfold Ctx.tieC
  simp only [all_ite, all_ite', all_flatMap, all_append]
  refine fun _ => ⟨fun l _ => ⟨fun u _ z hz => ?_, fun _ m _ _ _ => same_ok G fun h => ?_⟩, fun r _ a _ d _ => same_ok G fun h => ?_⟩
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

theorem young_ok (A : Ambient cup Q) (G : Gen cup Q k.frame pt) (r : Bool) {i j : Nm} (hi : i ∈ k.names) (hj : j ∈ k.names) :
    All (sem cup Q k pt) (k.ctx.youngC r i j) := by
  have B := A.ban
  have hr := A.rule
  have qi := G.mem i
  have qj := G.mem j
  unfold Ctx.youngC
  cases r
  · simp only [Bool.false_eq_true, ite_false]
    clauses B G
    imps
    refine fun _ => ⟨⟨fun h h1 => young_after B (G.st j hj h).1 h1, fun a ha => ⟨?_, fun d hd => ⟨?_, ?_⟩⟩⟩, fun d hd => ?_⟩
    · exact young_drop_cup (mem_five ha).1
    · simp only [tr_I B G (mem_five ha).1, tr_R B G (mem_four hd).1]
      exact fun h1 h2 => young_pin h1 h2
    · exact fun h1 h2 => young_turn hr (mem_five ha).1 qj h1 h2
    · exact young_drop_cap (mem_four hd).1
  · simp only [ite_true]
    clauses B G
    imps
    refine fun _ => ⟨⟨fun h h1 => young_before B (G.en i hi h).1 h1, fun a ha => ⟨?_, fun d hd => ⟨?_, ?_⟩⟩⟩, fun d hd => ?_⟩
    · exact young_drop_cupR (mem_five ha).1
    · simp only [tr_O B G (mem_five ha).1, tr_W B G (mem_four hd).1]
      exact fun h1 h2 => young_pinR h1 h2
    · exact fun h1 h2 => young_turnR hr (mem_five ha).1 qi h1 h2
    · exact young_drop_capR (mem_four hd).1

theorem pins_ok (B : Ban cup Q) (i : Nm) : All (sem cup Q k pt) (Ctx.pinC i) := by
  unfold Ctx.pinC
  simp only [all_append, all_flatMap, all_map, all_ite, all_cons, all_nil, good_cons, good_nil, tr_not, tr_pinb B, tr_tagb, or_false, and_true, imp_or]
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

theorem gen_ok (A : Ambient cup Q) (G : Gen cup Q k.frame pt) : All (sem cup Q k pt)
    (k.ctx.N.flatMap fun i => Ctx.pinC i ++ k.ctx.N.flatMap fun j => if i = j then [] else
      k.ctx.orderC i j ++ k.ctx.rankC i j ++ k.ctx.chainC i j ++ k.ctx.tieC i j ++ k.ctx.youngC false i j ++ k.ctx.youngC true i j) := by
  simp only [all_append, all_flatMap, all_ite']
  exact fun i hi => ⟨pins_ok A.ban i, fun j hj _ => ⟨⟨⟨⟨⟨order_ok A.ban G i j, rank_ok A.ban G i j⟩, chain_ok A G i j⟩, tie_ok A.ban G i j⟩,
    young_ok A G false hi hj⟩, young_ok A G true hi hj⟩⟩

end Heptagon.Cover21.Isolated
