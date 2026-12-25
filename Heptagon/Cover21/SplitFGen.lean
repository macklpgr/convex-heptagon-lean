/-
Copyright (c) 2026 Wilhelm Klopp. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AI systems (Claude, by Anthropic), directed by Wilhelm Klopp
-/
module

public import Heptagon.Cover21.SplitFFormula
public import Heptagon.Cover22.SoundCount

/-!
# The general clauses with more names

After "Twenty-one points meet every six-cup, and ES(7) at most 66" (hexagonmath.org/2612.07818).

`ext R X`: the table of the row `R` with more names `X`, none of them marked (`Marks`). The clauses for given names are those of
Cover22/SoundGen.lean; what runs over all names, or uses that a marked name is a name of the row, is proved again.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

@[expose] public section

open Finset

namespace Heptagon.Cover21.SplitF

open FourCap Heptagon.Cnf Cover22

def ext (R : Row) (X : List Nm) : Tab := ⟨R, R.names ++ X, R.tab.T⟩

/-- The new names are not marked. -/
structure Marks (R : Row) (X : List Nm) : Prop where
  st : ∀ i ∈ (ext R X).N, R.st i = true → i ∈ R.names
  en : ∀ i ∈ (ext R X).N, R.en i = true → i ∈ R.names

variable {P : Type*} [LinearOrder P] {cup : P → P → P → Prop} [∀ a b c, Decidable (cup a b c)] {Q : Finset P}
  {R : Row} {X : List Nm} {pt : Nm → P}

theorem xlt (i j : Nm) : (ext R X).lt i j = R.tab.lt i j := rfl
theorem xeq (i j : Nm) : (ext R X).eq i j = R.tab.eq i j := rfl
theorem xinc (u : Bool) (i j : Nm) (r : ℕ) : (ext R X).inc u i j r = R.tab.inc u i j r := rfl
theorem xout (u : Bool) (i j : Nm) (r : ℕ) : (ext R X).out u i j r = R.tab.out u i j r := rfl
theorem xlt' (d : Bool) (i j : Nm) : (ext R X).lt' d i j = R.tab.lt' d i j := rfl
theorem xrnk (d u : Bool) (i j : Nm) (r : ℕ) : (ext R X).rnk d u i j r = R.tab.rnk d u i j r := rfl
theorem xR : (ext R X).R = R := rfl

theorem order_okX (G : Gen cup Q R pt) (i j : Nm) : All (val cup Q R pt) ((ext R X).orderF i j) := by
  unfold Tab.orderF
  simp only [all_ite', all_append, all_ite, all_flatMap, all_cons, all_nil, good_cons, good_nil, tr_not, or_false, and_true]
  simp only [xlt, xeq, xinc, xout, xlt', xrnk, xR, tr_lt G, tr_eq G, tr_sg]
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

theorem rank2_okX (B : Ban cup Q) (G : Gen cup Q R pt) (M : Marks R X) {i j : Nm} (hi : i ∈ (ext R X).N) (hj : j ∈ (ext R X).N) :
    All (val cup Q R pt) ((ext R X).rank2 i j) := by
  unfold Tab.rank2
  simp only [all_append, all_ite, all_cons, all_nil, good_cons, good_nil, tr_not, or_false, and_true]
  simp only [xlt, xeq, xinc, xout, xlt', xrnk, xR, tr_inc B G, tr_out B G, tr_lt G]
  constructor
  · intro h
    have := ranks_st B (G.st j (M.st j hj h) h).1 (G.mem i)
    exact ⟨this.1, not_or_of_imp this.2⟩
  · intro h
    have := ranks_en B (G.en i (M.en i hi h) h).1 (G.mem j)
    exact ⟨this.1, not_or_of_imp this.2⟩

theorem edge_okX (B : Ban cup Q) (G : Gen cup Q R pt) (M : Marks R X) {i j : Nm} (hj : j ∈ (ext R X).N) :
    All (val cup Q R pt) ((ext R X).edgeF i j) := by
  unfold Tab.edgeF
  simp only [all_append, all_ite, all_cons, all_nil, good_cons, good_nil, tr_not, or_false, and_true]
  simp only [xlt, xeq, xinc, xout, xlt', xrnk, xR, tr_inc B G, tr_out B G, tr_lt G, tr_neg, tr_pos, Cover22.val]
  refine ⟨⟨fun h => ?_, fun h => ?_⟩, fun _ => ⟨?_, ?_⟩⟩
  · exact not_or_of_imp fun h1 => ⟨j, M.en j hj h, h, h1⟩
  · exact not_or_of_imp fun h1 => ⟨j, M.st j hj h, h, h1⟩
  · by_contra! h
    obtain ⟨⟨l, hl, hen, hlt⟩, h1, h2⟩ := h
    exact absurd (edge_before B h1 (G.en l hl hen).1 hlt) (not_le.2 h2)
  · by_contra! h
    obtain ⟨⟨l, hl, hst, hlt⟩, h1, h2⟩ := h
    exact absurd (edge_after B h1 (G.st l hl hst).1 hlt) (not_le.2 h2)

/-- The diagram on one side. -/
theorem young1_okX (B : Ban cup Q) (G : Gen cup Q R pt) (d : Bool) (M : Marks R X) {i : Nm} (hi : i ∈ (ext R X).N) :
    All (val cup Q R pt) ((ext R X).young1 d i) := by
  unfold Tab.young1
  simp only [all_append, all_ite, all_flatMap, all_cons, all_nil, good_cons, good_nil, tr_not, or_false, and_true]
  simp only [xlt, xeq, xinc, xout, xlt', xrnk, xR, tr_cell B, tr_neg]
  cases d
  · simp only [cel, Row.mark, Bool.false_eq_true, ite_false, Bool.not_false, ite_true, Cover22.val]
    refine ⟨⟨fun r hr e he => ⟨⟨⟨fun _ => ?_, fun _ => ?_⟩, fun h => ?_⟩, fun h => ?_⟩, fun h => ?_⟩, fun h => ?_⟩
    · exact not_or_of_imp fun h => h.mono (by omega) le_rfl
    · exact not_or_of_imp fun h => h.mono le_rfl (by omega)
    · obtain ⟨h1, rfl⟩ := h
      exact (young_st B (G.st i (M.st i hi h1) h1).1 (G.st i (M.st i hi h1) h1).2).1 r
    · obtain ⟨rfl, rfl⟩ := h
      by_contra! h
      obtain ⟨h1, j, hj, hst, hlt⟩ := h
      exact young_after B (G.st j hj hst).1 hlt h1
    · exact (young_st B (G.st i (M.st i hi h) h).1 (G.st i (M.st i hi h) h).2).2.1
    · exact (young_en B (G.en i (M.en i hi h) h).1 (G.en i (M.en i hi h) h).2).2.2
  · simp only [cel, Row.mark, Bool.false_eq_true, ite_false, Bool.not_true, ite_true, Cover22.val]
    refine ⟨⟨fun r hr e he => ⟨⟨⟨fun _ => ?_, fun _ => ?_⟩, fun h => ?_⟩, fun h => ?_⟩, fun h => ?_⟩, fun h => ?_⟩
    · exact not_or_of_imp fun h => h.mono (by omega) le_rfl
    · exact not_or_of_imp fun h => h.mono le_rfl (by omega)
    · obtain ⟨h1, rfl⟩ := h
      exact (young_en B (G.en i (M.en i hi h1) h1).1 (G.en i (M.en i hi h1) h1).2).1 r
    · obtain ⟨rfl, rfl⟩ := h
      by_contra! h
      obtain ⟨h1, j, hj, hst, hlt⟩ := h
      exact young_before B (G.en j hj hst).1 hlt h1
    · exact (young_en B (G.en i (M.en i hi h) h).1 (G.en i (M.en i hi h) h).2).2.1
    · exact (young_st B (G.st i (M.st i hi h) h).1 (G.st i (M.st i hi h) h).2).2.2

theorem exactC_okX (A : Ambient cup Q) (G : Gen cup Q R pt) (v : Nm) (d : Bool) {t : ℕ × ℕ} (ht : 1 ≤ t.1 ∧ 1 ≤ t.2) {g : L}
    (hg : Tr (val cup Q R pt) g → lb cup Q d (pt v) = t) : All (val cup Q R pt) ((ext R X).exactC v d t g) := by
  have B := A.ban
  unfold Tab.exactC
  simp only [all_append, all_flatMap, all_ite', all_cons, all_nil, good_cons, good_nil, tr_not, or_false, and_true]
  simp only [xlt, xeq, xinc, xout, xlt', xrnk, xR, tr_cell B, tr_lt' G, tr_rnk B G]
  by_cases h : Tr (val cup Q R pt) g
  · have h := hg h
    cases d
    · have key := fun u : Nm => exacttag A.rule (u := pt u) (v := pt v) ht.1 ht.2 (G.mem u) (G.mem v) h
      have k1 := (key v).1
      refine ⟨⟨Or.inr k1.1, Or.inr k1.2.1, Or.inr k1.2.2.1, Or.inr k1.2.2.2⟩, fun u _ => ?_⟩
      obtain ⟨-, k2, k3, k4, k5, k6⟩ := key u
      exact ⟨fun _ => ⟨Or.inr k2, Or.inr (not_and_or.1 k3)⟩,
        fun _ => ⟨Or.inr k4, Or.inr (not_or_of_imp k5), Or.inr (not_or_of_imp k6)⟩⟩
    · have key := fun u : Nm => exacttagR A.rule (u := pt u) (v := pt v) ht.1 ht.2 (G.mem u) (G.mem v) h
      have k1 := (key v).1
      refine ⟨⟨Or.inr k1.1, Or.inr k1.2.1, Or.inr k1.2.2.1, Or.inr k1.2.2.2⟩, fun u _ => ?_⟩
      obtain ⟨-, k2, k3, k4, k5, k6⟩ := key u
      exact ⟨fun _ => ⟨Or.inr k2, Or.inr (not_and_or.1 k3)⟩,
        fun _ => ⟨Or.inr k4, Or.inr (not_or_of_imp k5), Or.inr (not_or_of_imp k6)⟩⟩
  · exact ⟨⟨Or.inl h, Or.inl h, Or.inl h, Or.inl h⟩, fun u _ => ⟨fun _ => ⟨Or.inl h, Or.inl h⟩,
      fun _ => ⟨Or.inl h, Or.inl h, Or.inl h⟩⟩⟩

/-- `repeated`. `i`, `j` have the same label; `i` is the first name if it is `x` or `q`. -/
theorem repeated_okX {h : ℕ} (A : Ambient cup Q) (G : Gen cup Q R pt) (d hi : Bool) (j : Nm)
    (he : lb cup Q d (pt (.ev h (if d then .q else .x))) = lb cup Q d (pt j))
    (hr : 3 ≤ rI cup Q true (pt (.ev h (if d then .q else .x))) (pt j) ∧ d = false ∨
      3 ≤ rX cup Q true (pt (.ev h (if d then .q else .x))) (pt j) ∧ d = true)
    (hl : lb cup Q d (pt (.ev h (if d then .q else .x))) ∈
      (if hi then [(2, 2), (3, 2), (3, 3)] else [(2, 1), (2, 2), (3, 1), (3, 2), (3, 3)] : List (ℕ × ℕ))) :
    All (val cup Q R pt) ((ext R X).repeatedC h (.ev h (if d then .q else .x)) j d hi) := by
  have B := A.ban
  unfold Tab.repeatedC
  simp only [all_cons, all_flatMap, good_map, good_cons, good_nil, or_false]
  refine ⟨?_, ?_, fun x hx v hv => exactC_okX A G v d (mem_fiveTags (List.fst_mem_of_mem_zipIdx hx)) fun hg => ?_⟩
  · simp only [tr_pos, Cover22.val]
    cases hi
    · simp only [Bool.false_eq_true, ite_false, List.mem_cons, List.not_mem_nil, or_false] at hl ⊢
      rcases hl with h | h | h | h | h <;> rw [h]
      · exact ⟨0, by simp, rfl⟩
      · exact ⟨1, by simp, rfl⟩
      · exact ⟨2, by simp, rfl⟩
      · exact ⟨3, by simp, rfl⟩
      · exact ⟨4, by simp, rfl⟩
    · simp only [ite_true, List.mem_cons, List.not_mem_nil, or_false] at hl ⊢
      rcases hl with h | h | h <;> rw [h]
      · exact ⟨1, by simp, rfl⟩
      · exact ⟨3, by simp, rfl⟩
      · exact ⟨4, by simp, rfl⟩
  · rcases hr with ⟨h1, rfl⟩ | ⟨h1, rfl⟩
    · exact (tr_inc B G).2 h1
    · exact (tr_out B G).2 h1
  · have h1 : fiveTags[x.2]? = some (lb cup Q d (pt (.ev h (if d then .q else .x)))) := hg
    rw [mem_zipIdx_get hx, Option.some.injEq] at h1
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl
    · exact h1.symm
    · exact he.symm.trans h1.symm

theorem rank1X (i j : Nm) : (ext R X).rank1 i j = R.tab.rank1 i j := rfl
theorem rank3X (i j k : Nm) : (ext R X).rank3 i j k = R.tab.rank3 i j k := rfl
theorem rank4X (i j k : Nm) : (ext R X).rank4 i j k = R.tab.rank4 i j k := rfl
theorem young2X (d : Bool) (i j : Nm) : (ext R X).young2 d i j = R.tab.young2 d i j := rfl
theorem path1X (i j k l : Nm) : (ext R X).path1 i j k l = R.tab.path1 i j k l := rfl

/-- **All clauses of `oneF` and `twoF`, for all names.** -/
theorem general_okX (A : Ambient cup Q) (G : Gen cup Q R pt) (M : Marks R X) : All (val cup Q R pt)
    ((ext R X).N.flatMap (ext R X).oneF ++ (ext R X).N.flatMap fun i => (ext R X).N.flatMap ((ext R X).twoF i)) := by
  have B := A.ban
  simp only [all_append, all_flatMap, Tab.oneF, Tab.twoF]
  refine ⟨fun i hi => ?_, fun i hi j hj => ?_⟩
  · exact ⟨⟨⟨⟨young1_okX B G false M hi, young1_okX B G true M hi⟩, young3_ok B i⟩, tagF_ok B false i⟩, tagF_ok B true i⟩
  · refine ⟨⟨⟨⟨⟨order_okX G i j, ?_⟩, edge_okX B G M hj⟩, ?_⟩, ?_⟩, ?_⟩
    · unfold Tab.ranksF
      simp only [all_append, all_ite, all_flatMap]
      refine fun _ => ⟨⟨?_, rank2_okX B G M hi hj⟩, fun k _ => ⟨fun _ => ?_, ?_⟩⟩
      · rw [rank1X]; exact rank1_ok B G i j
      · rw [rank3X]; exact rank3_ok A G i j k
      · rw [rank4X]; exact rank4_ok B G i j k
    · rw [young2X]; exact young2_ok A G false i j
    · rw [young2X]; exact young2_ok A G true i j
    · unfold Tab.pathsF
      simp only [all_ite, all_flatMap]
      intro _ k _ _ l _ _
      rw [path1X]
      exact path1_ok A G i j k l

end Heptagon.Cover21.SplitF
