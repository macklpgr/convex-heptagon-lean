/-
Copyright (c) 2026 Wilhelm Klopp. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AI systems (Claude, by Anthropic), directed by Wilhelm Klopp
-/
module

public import Heptagon.Cover22.SoundVal

/-!
# The general clauses hold in the picture

After "Twenty-two points meet every six-cup, and an upper bound for the convex heptagon problem" (hexagonmath.org/2612.07752).

`order` without the events, `ranks`, `edge`, `young`, the tags, `paths`: the clauses `oneF`, `twoF` of `Formula.lean`, for names that may be the
same point.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

@[expose] public section

open Finset

namespace Heptagon.Cover22

open FourCap Heptagon.Cnf

variable {P : Type*} [LinearOrder P] {cup : P → P → P → Prop} [∀ a b c, Decidable (cup a b c)] {Q : Finset P}
  {R : Row} {pt : Nm → P}

theorem order_ok (G : Gen cup Q R pt) (i j : Nm) : All (val cup Q R pt) (R.tab.orderF i j) := by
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

theorem rank1_ok (B : Ban cup Q) (G : Gen cup Q R pt) (i j : Nm) : All (val cup Q R pt) (R.tab.rank1 i j) := by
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

theorem rank2_ok (B : Ban cup Q) (G : Gen cup Q R pt) {i j : Nm} (hi : i ∈ R.names) (hj : j ∈ R.names) :
    All (val cup Q R pt) (R.tab.rank2 i j) := by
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

theorem mem_five {r : ℕ} (h : r ∈ [1, 2, 3, 4, 5]) : 1 ≤ r ∧ r ≤ 5 := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  omega

theorem mem_four {r : ℕ} (h : r ∈ [1, 2, 3, 4]) : 1 ≤ r ∧ r ≤ 4 := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  omega

theorem rank3_ok (A : Ambient cup Q) (G : Gen cup Q R pt) (i j k : Nm) :
    All (val cup Q R pt) (R.tab.rank3 i j k) := by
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

theorem rank4_ok (B : Ban cup Q) (G : Gen cup Q R pt) (i j k : Nm) : All (val cup Q R pt) (R.tab.rank4 i j k) := by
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

theorem ranks_ok (A : Ambient cup Q) (G : Gen cup Q R pt) {i j : Nm} (hi : i ∈ R.names) (hj : j ∈ R.names) :
    All (val cup Q R pt) (R.tab.ranksF i j) := by
  unfold Tab.ranksF
  simp only [all_append, all_ite, all_flatMap]
  exact fun _ => ⟨⟨rank1_ok A.ban G i j, rank2_ok A.ban G hi hj⟩,
    fun k _ => ⟨fun _ => rank3_ok A G i j k, rank4_ok A.ban G i j k⟩⟩

theorem edge_ok (B : Ban cup Q) (G : Gen cup Q R pt) {i j : Nm} (hj : j ∈ R.names) :
    All (val cup Q R pt) (R.tab.edgeF i j) := by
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
theorem young1_ok (B : Ban cup Q) (G : Gen cup Q R pt) (d : Bool) {i : Nm} (hi : i ∈ R.names) :
    All (val cup Q R pt) (R.tab.young1 d i) := by
  unfold Tab.young1
  simp only [all_append, all_ite, all_flatMap, all_cons, all_nil, good_cons, good_nil, tr_not, tr_cell B, tr_neg, or_false, and_true]
  cases d
  · simp only [cel, Row.mark, Bool.false_eq_true, ite_false, Bool.not_false, ite_true, val]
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
  · simp only [cel, Row.mark, Bool.false_eq_true, ite_false, Bool.not_true, ite_true, val]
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

theorem young2_ok (A : Ambient cup Q) (G : Gen cup Q R pt) (d : Bool) (i j : Nm) :
    All (val cup Q R pt) (R.tab.young2 d i j) := by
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

theorem young3_ok (B : Ban cup Q) (i : Nm) : All (val cup Q R pt) (Tab.young3 i) := by
  unfold Tab.young3
  simp only [all_flatMap, all_map, good_cons, good_nil, tr_not, tr_cell B, or_false, cel]
  intro r h1 e h2
  by_contra! h
  exact young_opposite B (mem_five h1).1 (mem_five h1).2 (mem_four h2).1 (mem_four h2).2 h.1 h.2

theorem mem_six {t : ℕ × ℕ} (h : t ∈ six) : 1 ≤ t.1 ∧ 1 ≤ t.2 := by
  simp only [six, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by norm_num, by norm_num⟩

theorem tagF_ok (B : Ban cup Q) (d : Bool) (i : Nm) : All (val cup Q R pt) (Tab.tagF d i) := by
  unfold Tab.tagF
  simp only [all_flatMap, all_cons, all_nil, good_cons, good_nil, tr_not, tr_cell B, tr_tag, or_false, and_true]
  intro t ht
  have key : lb cup Q d (pt i) = t ↔ cel cup Q d (pt i) 1 t.1 ∧ ¬ cel cup Q d (pt i) 1 (t.1 + 1) ∧
      cel cup Q d (pt i) 2 t.2 ∧ ¬ cel cup Q d (pt i) 2 (t.2 + 1) := by
    cases d
    · exact tag_iff (mem_six ht).1 (mem_six ht).2
    · exact tagR_iff (mem_six ht).1 (mem_six ht).2
  tauto

theorem path1_ok (A : Ambient cup Q) (G : Gen cup Q R pt) (i j k l : Nm) :
    All (val cup Q R pt) (R.tab.path1 i j k l) := by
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

theorem paths_ok (A : Ambient cup Q) (G : Gen cup Q R pt) (i j : Nm) : All (val cup Q R pt) (R.tab.pathsF i j) := by
  unfold Tab.pathsF
  simp only [all_ite, all_flatMap]
  exact fun _ k _ _ l _ _ => path1_ok A G i j k l

/-- **All clauses of `oneF` and `twoF`.** -/
theorem general_ok (A : Ambient cup Q) (G : Gen cup Q R pt) : All (val cup Q R pt)
    (R.tab.N.flatMap R.tab.oneF ++ R.tab.N.flatMap fun i => R.tab.N.flatMap (R.tab.twoF i)) := by
  have B := A.ban
  simp only [all_append, all_flatMap, Tab.oneF, Tab.twoF]
  refine ⟨fun i hi => ?_, fun i hi j hj => ?_⟩
  · exact ⟨⟨⟨⟨young1_ok B G false hi, young1_ok B G true hi⟩, young3_ok B i⟩, tagF_ok B false i⟩, tagF_ok B true i⟩
  · exact ⟨⟨⟨⟨⟨order_ok G i j, ranks_ok A G hi hj⟩, edge_ok B G hj⟩, young2_ok A G false i j⟩, young2_ok A G true i j⟩,
      paths_ok A G i j⟩

end Heptagon.Cover22
