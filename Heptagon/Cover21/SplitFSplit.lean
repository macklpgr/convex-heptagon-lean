/-
Copyright (c) 2026 Wilhelm Klopp. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AI systems (Claude, by Anthropic), directed by Wilhelm Klopp
-/
module

public import Heptagon.Cover21.SplitFPre

/-!
# The clauses of the split hold in the picture

After "Twenty-one points meet every six-cup, and ES(7) at most 66" (hexagonmath.org/2612.07818).

`SpF`: the names from `H` on are placed at a genuine split (`Cover21.Corner`). The proofs are those of Cover22/SoundSplit.lean and Cover22/SoundCount.lean for this
weaker corner; the facts about single paths are used from there. New: `inc_ok` (`inclusive`) and `act_ok` (`actual`).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

@[expose] public section

open Finset

namespace Heptagon.Cover21.SplitF

open FourCap Heptagon.Cnf Cover22

variable {P : Type*} [LinearOrder P] {cup : P → P → P → Prop} [∀ a b c, Decidable (cup a b c)] {Q : Finset P}
  {R : Row} {pt : Nm → P} {F : Finset (Finset P)} {H : P} {w : List Move} {k l limit : ℕ} {inc : Inc} {tight : Bool}
  {cyc : Option Side}

variable (cup Q R pt) in
/-- The names from `H` on: the sorted paths and the witness through `H`. The right paths are read from right to left. -/
structure SpF (F : Finset (Finset P)) (H : P) : Prop where
  corner : Corner cup Q F H
  sideL : SideFacts cup Q F H
  sideR : SideFacts (P := Pᵒᵈ) (rev cup) Q F H
  pH : pt .H = H
  live : ∀ i ∈ R.base, Live R pt F i
  sub : ∀ d, ∀ i ∈ R.wing d, i ∈ R.base
  lt : ∀ i ∈ R.wing false, pt i < H
  gt : ∀ i ∈ R.wing true, H < pt i
  markL : ∀ i ∈ R.wing false, R.en i = true → pt i ∈ ends (left F H)
  markR : ∀ i ∈ R.wing true, R.st i = true → pt i ∈ starts (right F H)
  pathsL : Paths cup Q F H fun (j : Fin (R.cups false)) (i : Fin 6) => pt (.w false j i)
  pathsR : Paths (P := Pᵒᵈ) (rev cup) Q F H fun (j : Fin (R.cups true)) (i : Fin 6) => pt (.w true j i)
  extL : R.inci = .endsAt → SixIn cup F fun i : Fin 6 => pt (extN i)
  extR : R.inci = .startsAt → SixIn (P := Pᵒᵈ) (rev cup) F fun i : Fin 6 => pt (extN i)

theorem corner_ok (V : SpF cup Q R pt F H) : All (val cup Q R pt) R.tab.cornerC := by
  unfold Tab.cornerC
  simp only [all_flatMap, all_map, good_cons, good_nil, tr_not, tr_sg, or_false, V.pH]
  intro i hi j hj
  rw [sg_iff (V.lt i hi) (V.gt j hj)]
  exact V.corner.corner _ (V.live i (V.sub _ i hi)).pts _ (V.live j (V.sub _ j hj)).pts (V.lt i hi) (V.gt j hj)

theorem high_ok (B : Ban cup Q) (G : Gen cup Q R pt) (V : SpF cup Q R pt F H) (d : Bool) :
    All (val cup Q R pt) (R.tab.highC d) := by
  unfold Tab.highC
  simp only [all_flatMap, all_ite, all_ite', all_cons, all_nil, good_cons, good_nil, tr_not, tr_sg, tr_cell B, tr_lt' G, or_false, and_true,
    V.pH]
  intro i hi hm
  cases d
  · have he : pt i ∈ ends (left F H) := V.markL i hi hm
    refine ⟨(cellR_one (by norm_num)).2 (V.sideL.end_high _ he).ge, fun j hj _ => not_or_of_imp fun h1 => ?_⟩
    have h2 := V.lt j hj
    exact (sg_iff h1 h2).2 (V.sideL.end_turn _ he _ (V.live j (V.sub _ j hj)).pts h1 h2)
  · have he : pt i ∈ starts (right F H) := V.markR i hi hm
    rw [starts_right_dual] at he
    refine ⟨(cell_one (by norm_num)).2 (V.sideR.end_high _ he).ge, fun j hj _ => not_or_of_imp fun h1 => ?_⟩
    have h2 := V.gt j hj
    have h3 : pt j ∈ pts (P := Pᵒᵈ) F := by rw [pts_dual]; exact (V.live j (V.sub _ j hj)).pts
    rw [sg_flip]
    exact (sg_iff h2 h1).2 (V.sideR.end_turn _ he _ h3 h1 h2)

/-- The paths of the side `d` in one statement: the left ones over `P`, the right ones over `Pᵒᵈ`. -/
theorem path_ok (A : Ambient cup Q) (G : Gen cup Q R pt) (V : SpF cup Q R pt F H) (d : Bool) {j k : ℕ}
    (hj : j < R.cups d) (hk : k < R.cups d) (hjk : j ≠ k) : All (val cup Q R pt) (R.tab.pathC d j k) := by
  have B := A.ban
  unfold Tab.pathC Tab.D
  simp only [all_append, all_cons, all_nil, all_map, good_cons, good_nil, tr_not, tr_sg, tr_cell B, tr_lt' G, tr_rnk B G, tr_eq G,
    or_false, and_true, V.pH, List.mem_cons, List.not_mem_nil, forall_eq_or_imp, forall_eq]
  cases d
  · have key := path_sem A V.corner.six V.pathsL (sgn cup) (fun _ _ _ => Iff.rfl) (i := ⟨j, hj⟩) (j := ⟨k, hk⟩)
      (fun e => hjk (Fin.mk.inj_iff.1 e)) fun m => (Side.left_pts ((V.pathsL.six ⟨k, hk⟩).live m)).2
    obtain ⟨k1, k2, k3, k4, k5, k6, k7, k8, k9, k10⟩ := key
    refine ⟨⟨k1, k2, not_or_of_imp k3, not_or_of_imp k4, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
    · exact not_or_of_imp fun h1 => not_or_of_imp fun h2 => not_or_of_imp (k5 h1 h2)
    · exact or_iff_not_imp_left.2 fun h1 => or_iff_not_imp_left.2 (k6 h1)
    · exact not_or_of_imp fun h1 => not_or_of_imp (k7 h1)
    · exact not_or_of_imp fun h1 => not_and_or.1 (k8 h1)
    · exact not_or_of_imp fun h1 => not_and_or.1 (k9 h1)
    · exact not_or_of_imp fun h1 => not_and_or.1 (k10 h1)
  · have key := path_sem (P := Pᵒᵈ) (cup := rev cup) A.dual (SixCups.dual V.corner.six) V.pathsR (sgn (P := P) cup)
      (fun _ _ _ => sg_rev.symm) (i := ⟨j, hj⟩) (j := ⟨k, hk⟩)
      (fun e => hjk (Fin.mk.inj_iff.1 e)) fun m => (Side.left_pts (P := Pᵒᵈ) ((V.pathsR.six ⟨k, hk⟩).live m)).2
    obtain ⟨k1, k2, k3, k4, k5, k6, k7, k8, k9, k10⟩ := key
    refine ⟨⟨k1, k2, not_or_of_imp k3, not_or_of_imp k4, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
    · exact not_or_of_imp fun h1 => not_or_of_imp fun h2 => not_or_of_imp (k5 h1 h2)
    · exact or_iff_not_imp_left.2 fun h1 => or_iff_not_imp_left.2 (k6 h1)
    · exact not_or_of_imp fun h1 => not_or_of_imp (k7 h1)
    · exact not_or_of_imp fun h1 => not_and_or.1 (k8 h1)
    · exact not_or_of_imp fun h1 => not_and_or.1 (k9 h1)
    · exact not_or_of_imp fun h1 => not_and_or.1 (k10 h1)

theorem pathsC_ok (A : Ambient cup Q) (G : Gen cup Q R pt) (V : SpF cup Q R pt F H) (d : Bool) :
    All (val cup Q R pt) (R.tab.pathsC d) := by
  have B := A.ban
  unfold Tab.pathsC
  simp only [all_flatMap, all_cons, all_ite', good_cons, good_nil, tr_not, tr_cell B, or_false, List.mem_range]
  refine fun j hj => ⟨not_or_of_imp fun h => (tr_rnk B G).2 ?_, fun k hk hjk => path_ok A G V d hj hk hjk⟩
  cases d
  · exact high_sem A V.corner.six V.pathsL ⟨j, hj⟩ h
  · exact high_sem (P := Pᵒᵈ) (cup := rev cup) A.dual (SixCups.dual V.corner.six) V.pathsR ⟨j, hj⟩ h

theorem dense1_ok (A : Ambient cup Q) (G : Gen cup Q R pt) (V : SpF cup Q R pt F H) (d : Bool) {j k : ℕ}
    (hj : j < R.cups d) (hk : k < R.cups d) (hjk : j ≠ k) : All (val cup Q R pt) (R.tab.denseC d j k) := by
  have B := A.ban
  have h6 := V.corner.six
  unfold Tab.denseC Tab.D
  simp only [all_append, all_ite', all_cons, all_nil, good_cons, good_nil, tr_not, tr_cell B, tr_lt' G, tr_rnk B G, tr_eq G,
    tr_neg, Cover22.val, or_false, and_true]
  cases d
  · have key := dense_sem A h6 V.pathsL (i := ⟨j, hj⟩) (j := ⟨k, hk⟩) (fun e => hjk (Fin.mk.inj_iff.1 e))
    have hsix := V.pathsL.six ⟨j, hj⟩
    obtain ⟨k1, k2, k3, k4, k5⟩ := key
    refine ⟨⟨k1, not_or_of_imp k2, not_or_of_imp k3⟩, fun _ => ⟨⟨same_ok _ ?_, same_ok _ ?_⟩, ?_, ?_⟩⟩
    · exact Corner.six_st B V.corner (starts_mono left_sub hsix.start)
    · exact Corner.six_en B V.corner (ends_mono left_sub hsix.last)
    · exact not_or_of_imp fun h1 => not_or_of_imp (k4 h1)
    · exact not_or_of_imp fun h1 => not_or_of_imp fun h2 => not_or_of_imp (k5 h1 h2)
  · have key := dense_sem (P := Pᵒᵈ) (cup := rev cup) A.dual (SixCups.dual h6) V.pathsR (i := ⟨j, hj⟩) (j := ⟨k, hk⟩)
      (fun e => hjk (Fin.mk.inj_iff.1 e))
    have hsix := V.pathsR.six ⟨j, hj⟩
    obtain ⟨k1, k2, k3, k4, k5⟩ := key
    refine ⟨⟨k1, not_or_of_imp k2, not_or_of_imp k3⟩, fun _ => ⟨⟨same_ok _ ?_, same_ok _ ?_⟩, ?_, ?_⟩⟩
    · have h1 := starts_mono (P := Pᵒᵈ) (left_sub (P := Pᵒᵈ)) hsix.start
      rw [starts_dual] at h1
      exact Corner.six_en B V.corner h1
    · have h1 := ends_mono (P := Pᵒᵈ) (left_sub (P := Pᵒᵈ)) hsix.last
      rw [ends_dual] at h1
      exact Corner.six_st B V.corner h1
    · exact not_or_of_imp fun h1 => not_or_of_imp (k4 h1)
    · exact not_or_of_imp fun h1 => not_or_of_imp fun h2 => not_or_of_imp (k5 h1 h2)

theorem fans_ok (A : Ambient cup Q) (G : Gen cup Q R pt) (V : SpF cup Q R pt F H) (d : Bool) (h4 : 4 ≤ R.cups (!d)) :
    All (val cup Q R pt) (R.tab.fansC d) := by
  have B := A.ban
  unfold Tab.fansC Tab.D
  simp only [all_flatMap, all_append, all_ite', all_ite, all_cons, all_nil, good_cons, good_nil, tr_not, tr_sg, tr_lt' G, tr_rnk B G,
    tr_pos, tr_neg, Cover22.val, or_false, and_true]
  have hl : ∀ i ∈ R.wing d, pt i ∈ pts F := fun i hi => (V.live i (V.sub d i hi)).pts
  refine fun i hi j hj _ => ⟨fun h hh _ => ?_, fun k hk _ => ?_⟩
  · by_contra! h1
    exact h1.2.2.2 h hh h1.1 h1.2.2.1
  · by_contra! h1
    obtain ⟨⟨x, hx, h2, h3⟩, h4', h5, h6, h7, h8⟩ := h1
    cases d
    · exact fans_sem V.sideL h4 V.pathsR (sgn cup) (fun _ _ _ => Iff.rfl) (hl x hx) (hl i hi) (hl j hj) (hl k hk)
        (V.lt k hk) h2 h3 h4' h5 h6 ⟨h7, h8⟩
    · have hl' : ∀ i ∈ R.wing true, pt i ∈ pts (P := Pᵒᵈ) F := fun i hi => by rw [pts_dual]; exact hl i hi
      exact fans_sem (P := Pᵒᵈ) (cup := rev cup) V.sideR h4 V.pathsL (sgn (P := P) cup) (fun _ _ _ => sg_rev.symm)
        (hl' x hx) (hl' i hi) (hl' j hj) (hl' k hk) (V.gt k hk) h2 h3 h4' h5 h6 ⟨h7, h8⟩

theorem denses_ok (A : Ambient cup Q) (G : Gen cup Q R pt) (V : SpF cup Q R pt F H) (d : Bool) :
    All (val cup Q R pt) (R.tab.densesC d) := by
  unfold Tab.densesC
  simp only [all_append, all_ite, all_ite', all_flatMap, List.mem_range]
  refine ⟨fun h => fans_ok A G V d ?_, fun j hj k hk hjk => dense1_ok A G V d hj hk hjk⟩
  rw [Bool.and_eq_true] at h
  exact Nat.le_of_ble_eq_true h.2

/-- The number of markers that occur is the number of labels of the selection. -/
theorem card_marks (B : Ban cup Q) (V : SpF cup Q R pt F H) (hR : R.shape = .split w k l inc limit tight cyc) :
    #(marks cup Q R pt) = #(labels cup Q pt k l inc false).toFinset + #(labels cup Q pt k l inc true).toFinset := by
  have h1 : marks cup Q R pt = (labels cup Q pt k l inc false).toFinset.image (Prod.mk false) ∪
      (labels cup Q pt k l inc true).toFinset.image (Prod.mk true) := by
    ext ⟨e, a⟩
    rw [mem_marks, mem_union, mem_image, mem_image]
    simp only [List.mem_toFinset, Prod.mk.injEq]
    constructor
    · rintro ⟨_, h2⟩
      have h3 := (mem_labels (cup := cup) (Q := Q) (pt := pt) hR e).2 h2
      cases e
      · exact Or.inl ⟨a, h3, rfl, rfl⟩
      · exact Or.inr ⟨a, h3, rfl, rfl⟩
    · have key : a ∈ labels cup Q pt k l inc e →
          (e, a) ∈ Tab.roles ∧ ∃ i ∈ R.base, R.mark e i = true ∧ lb cup Q e (pt i) = a := by
        intro h2
        have h3 := (mem_labels hR e).1 h2
        refine ⟨mem_roles ?_, h3⟩
        obtain ⟨i, hi, hm, rfl⟩ := h3
        cases e
        · exact Corner.six_st B V.corner ((V.live i hi).st hm)
        · exact Corner.six_en B V.corner ((V.live i hi).en hm)
      rintro (⟨b, hb, rfl, rfl⟩ | ⟨b, hb, rfl, rfl⟩)
      · exact key hb
      · exact key hb
  rw [h1, card_union_of_disjoint, card_image_of_injective _ (Prod.mk_right_injective _),
    card_image_of_injective _ (Prod.mk_right_injective _)]
  rw [disjoint_left]
  intro x hx hy
  obtain ⟨_, _, rfl⟩ := mem_image.1 hx
  obtain ⟨_, _, h2⟩ := mem_image.1 hy
  simp at h2

/-- `tagbudget`. -/
theorem budget_ok (B : Ban cup Q) (V : SpF cup Q R pt F H) (hR : R.shape = .split w k l inc limit tight cyc)
    (few : #(labels cup Q pt k l inc false).toFinset + #(labels cup Q pt k l inc true).toFinset ≤ limit) :
    All (val cup Q R pt) (R.tab.budgetC limit) := by
  unfold Tab.budgetC
  simp only [all_append, all_flatMap, all_map, good_cons, good_nil, good_map, tr_not, tr_tag, tr_pos, tr_neg, Cover22.val, or_false]
  constructor
  · intro t _ i hi
    obtain ⟨h1, h2⟩ := List.mem_filter.1 hi
    exact not_or_of_imp fun h => ⟨i, h1, h2, h⟩
  · intro v hv
    obtain ⟨h1, h2⟩ := sublist_card hv
    rw [← card_marks B V hR] at few
    obtain ⟨m, hm, hn⟩ := budget_clause few h1
    refine ⟨m, List.mem_toFinset.1 hm, fun h => hn (mem_marks.2 ⟨List.mem_toFinset.1 (h2 hm), h⟩)⟩

/-- `degrees`: `many` says that the labels at a droppable path occur twice (`Tight`). -/
theorem degrees_ok (B : Ban cup Q) (V : SpF cup Q R pt F H) (hR : R.shape = .split w k l inc limit tight cyc)
    (hn : R.base.Nodup) (T : Tight cup Q inc (fun (j : Fin k) (i : Fin 6) => pt (.w false j i))
      (fun (j : Fin l) (i : Fin 6) => pt (.w true j i)) (fun i => pt (extN i)) limit) :
    All (val cup Q R pt) (R.tab.degreesC limit) := by
  have hk : R.cups false = k := by simp [Row.cups, hR]
  have hl : R.cups true = l := by simp [Row.cups, hR]
  have full : limit ≤ #(marks cup Q R pt) := by rw [card_marks B V hR]; exact T.full
  have hsub : marks cup Q R pt ⊆ Tab.roles.toFinset := fun t ht => List.mem_toFinset.2 (mem_marks.1 ht).1
  have h12 : limit ≤ 12 := full.trans ((card_le_card hsub).trans card_roles.le)
  unfold Tab.degreesC
  simp only [all_append, all_flatMap, all_map, all_cons, all_nil, good_cons, good_nil, good_map, tr_not, tr_tag, tr_pos, Cover22.val, or_false,
    and_true]
  refine ⟨fun t _ => ⟨⟨fun i hi => ?_, ?_⟩, fun i hi => ?_⟩, fun v hv => ?_⟩
  · obtain ⟨h1, h2⟩ := List.mem_filter.1 hi
    exact not_or_of_imp fun h => ⟨i, h1, h2, h⟩
  · refine not_or_of_imp ?_
    rintro ⟨i, h1, h2, h3⟩
    exact ⟨i, List.mem_filter.2 ⟨h1, h2⟩, h3⟩
  · obtain ⟨hi, hd⟩ := List.mem_filter.1 hi
    by_cases ht : lb cup Q t.1 (pt i) = t.2
    · have h2 : 2 ≤ (labels cup Q pt k l inc t.1).count (lb cup Q t.1 (pt i)) := by
        have h3 := (marked_eq hR t.1).mem_iff.1 hi
        obtain ⟨e, a⟩ := t
        simp only [List.mem_append, List.mem_map, List.mem_range] at h3
        rcases h3 with (⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩) | h3
        · have h4 : k ≠ 1 := by
            rw [← hk]
            simpa [Tab.droppable, Row.tab] using hd
          cases e
          · exact T.left_start (by omega) ⟨j, hj⟩
          · exact T.left_end (by omega) ⟨j, hj⟩
        · have h4 : l ≠ 1 := by
            rw [← hl]
            simpa [Tab.droppable, Row.tab] using hd
          cases e
          · exact T.right_start (by omega) ⟨j, hj⟩
          · exact T.right_end (by omega) ⟨j, hj⟩
        · exfalso
          cases inc <;> cases e <;> simp at h3 <;> subst h3 <;> simp [Tab.droppable] at hd
      rw [← (marked_perm hR t.1).count_eq] at h2
      obtain ⟨j, hj, hne, he⟩ := other_name (hn.filter _) (fun i => lb cup Q t.1 (pt i)) h2
      refine ⟨j, hj, ?_⟩
      rw [ite_eq_right hne]
      exact he.trans ht
    · refine ⟨i, hi, ?_⟩
      rw [ite_eq_left rfl, tr_not]
      exact ht
  · obtain ⟨h1, h2⟩ := sublist_card hv
    obtain ⟨m, hm, hM⟩ := degrees_clause hsub h2 full (by rw [h1, card_roles]; omega)
    exact ⟨m, List.mem_toFinset.1 hm, (mem_marks.1 hM).2⟩

/-- **All clauses of `splitfixed` and `dense`.** -/
theorem split_ok (A : Ambient cup Q) (G : Gen cup Q R pt) (V : SpF cup Q R pt F H)
    (hR : R.shape = .split w k l inc limit tight none) (hn : R.base.Nodup)
    (few : #(labels cup Q pt k l inc false).toFinset + #(labels cup Q pt k l inc true).toFinset ≤ limit)
    (T : tight = true → Tight cup Q inc (fun (j : Fin k) (i : Fin 6) => pt (.w false j i))
      (fun (j : Fin l) (i : Fin 6) => pt (.w true j i)) (fun i => pt (extN i)) limit) :
    All (val cup Q R pt) R.tab.splitC := by
  have hi : R.inci = inc := by simp [Row.inci, hR]
  unfold Tab.splitC
  rw [show R.tab.R.shape = .split w k l inc limit tight none from hR]
  simp only [all_append, all_ite, all_ite']
  refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨corner_ok V, high_ok A.ban G V false⟩, high_ok A.ban G V true⟩, ?_⟩, ?_⟩,
    budget_ok A.ban V hR few⟩, fun hne => ?_⟩, pathsC_ok A G V false⟩, pathsC_ok A G V true⟩,
    fun _ => ⟨⟨fun ht => degrees_ok A.ban V hR hn (T ht), denses_ok A G V false⟩, denses_ok A G V true⟩⟩, fun c hc => by simp at hc⟩
  · unfold Tab.cupsC
    rw [all_flatMap]
    exact fun j hj => cupC_sixIn (V.pathsL.six ⟨j, List.mem_range.1 hj⟩)
  · unfold Tab.cupsC
    rw [all_flatMap]
    exact fun j hj => cupC_sixIn' (V.pathsR.six ⟨j, List.mem_range.1 hj⟩)
  · cases inc
    · exact absurd rfl hne
    · exact cupC_sixIn (V.extL hi)
    · exact cupC_sixIn' (V.extR hi)

/-! ### `inclusive` -/

/-- The clauses for the paths `x`, `y` in this order, on the left side over any order. -/
theorem ord_ok (A : Ambient cup Q) (G : Gen cup Q R pt) (d : Bool) {x y : ℕ → Nm} (hs : lb cup Q d (pt (x 0)) ∈ six)
    (he : lb cup Q (!d) (pt (x 5)) ∈ six)
    (hL : d = false → TwoSem cup Q (fun i : Fin 6 => pt (x i)) fun i => pt (y i))
    (hR : d = true → TwoSem (P := Pᵒᵈ) (rev cup) Q (fun i : Fin 6 => pt (x i)) fun i => pt (y i)) :
    All (val cup Q R pt) (ordC R.tab d x y) := by
  have B := A.ban
  unfold ordC Tab.D
  simp only [all_append, all_ite', all_cons, all_nil, good_cons, good_nil, tr_not, tr_cell B, tr_lt' G, tr_rnk B G, tr_eq G, tr_neg, Cover22.val,
    or_false, and_true]
  cases d
  · obtain ⟨k1, k2, k3, k4, k5, k6⟩ := hL rfl
    exact ⟨⟨⟨not_or_of_imp k1, not_or_of_imp k2, not_or_of_imp fun h1 => not_or_of_imp fun h2 => not_or_of_imp (k3 h1 h2)⟩,
      fun _ => not_or_of_imp k4⟩, fun _ => ⟨⟨same_ok _ hs, same_ok _ he⟩, not_or_of_imp fun h1 => not_or_of_imp (k5 h1),
        not_or_of_imp fun h1 => not_or_of_imp fun h2 => not_or_of_imp (k6 h1 h2)⟩⟩
  · obtain ⟨k1, k2, k3, k4, k5, k6⟩ := hR rfl
    exact ⟨⟨⟨not_or_of_imp k1, not_or_of_imp k2, not_or_of_imp fun h1 => not_or_of_imp fun h2 => not_or_of_imp (k3 h1 h2)⟩,
      fun _ => not_or_of_imp k4⟩, fun _ => ⟨⟨same_ok _ hs, same_ok _ he⟩, not_or_of_imp fun h1 => not_or_of_imp (k5 h1),
        not_or_of_imp fun h1 => not_or_of_imp fun h2 => not_or_of_imp (k6 h1 h2)⟩⟩

/-- **`inclusive`.** -/
theorem inc_ok (A : Ambient cup Q) (G : Gen cup Q R pt) (V : SpF cup Q R pt F H)
    (jL : R.inci = .endsAt → Joint cup Q F (fun (j : Fin (R.cups false)) (i : Fin 6) => pt (.w false j i)) fun i => pt (extN i))
    (jR : R.inci = .startsAt →
      Joint (P := Pᵒᵈ) (rev cup) Q F (fun (j : Fin (R.cups true)) (i : Fin 6) => pt (.w true j i)) fun i => pt (extN i)) :
    All (val cup Q R pt) (incC R.tab) := by
  have B := A.ban
  have C := V.corner
  unfold incC
  simp only [all_flatMap, all_ite, List.mem_range]
  intro d _ hd j hj
  replace hj : j < R.cups d := hj
  replace hd : R.extOn d = true := hd
  rw [Row.extOn, beq_iff_eq] at hd
  unfold incC1
  rw [List.cons_append, all_cons, all_append, all_append]
  cases d
  · have hd : R.inci = .endsAt := hd
    obtain ⟨k1, k2, k3, k4⟩ := joint_sem A C.six (jL hd) ⟨j, hj⟩ (sgn cup) fun _ _ _ => Iff.rfl
    have s1 := V.pathsL.six ⟨j, hj⟩
    have s2 := V.extL hd
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [good_cons, good_nil, tr_not, tr_eq G, or_false]
      exact k1
    · simp only [all_map, good_cons, good_nil, tr_not, tr_eq G, tr_sg, or_false, List.mem_cons, List.not_mem_nil, forall_eq_or_imp, forall_eq,
        and_true]
      exact ⟨not_or_of_imp fun h => not_and_or.1 (k2 0 1 2 rfl rfl h), not_or_of_imp fun h => not_and_or.1 (k2 1 2 3 rfl rfl h),
        not_or_of_imp fun h => not_and_or.1 (k2 2 3 4 rfl rfl h), not_or_of_imp fun h => not_and_or.1 (k2 3 4 5 rfl rfl h)⟩
    · exact ord_ok A G false (Corner.six_st B C (starts_mono left_sub s1.start)) (Corner.six_en B C (ends_mono left_sub s1.last)) (fun _ => k3)
        fun h => by simp at h
    · exact ord_ok A G false (Corner.six_st B C s2.start) (Corner.six_en B C s2.last) (fun _ => k4) fun h => by simp at h
  · have hd : R.inci = .startsAt := hd
    obtain ⟨k1, k2, k3, k4⟩ := joint_sem (P := Pᵒᵈ) A.dual (SixCups.dual C.six) (jR hd) ⟨j, hj⟩ (sgn (P := P) cup) fun _ _ _ => sg_rev.symm
    have s1 := V.pathsR.six ⟨j, hj⟩
    have s2 := V.extR hd
    have e1 := starts_mono (P := Pᵒᵈ) (left_sub (P := Pᵒᵈ)) s1.start
    have e2 := ends_mono (P := Pᵒᵈ) (left_sub (P := Pᵒᵈ)) s1.last
    have e3 := s2.start
    have e4 := s2.last
    rw [starts_dual] at e1 e3
    rw [ends_dual] at e2 e4
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [good_cons, good_nil, tr_not, tr_eq G, or_false]
      exact k1
    · simp only [all_map, good_cons, good_nil, tr_not, tr_eq G, tr_sg, or_false, List.mem_cons, List.not_mem_nil, forall_eq_or_imp, forall_eq,
        and_true]
      exact ⟨not_or_of_imp fun h => not_and_or.1 (k2 0 1 2 rfl rfl h), not_or_of_imp fun h => not_and_or.1 (k2 1 2 3 rfl rfl h),
        not_or_of_imp fun h => not_and_or.1 (k2 2 3 4 rfl rfl h), not_or_of_imp fun h => not_and_or.1 (k2 3 4 5 rfl rfl h)⟩
    · exact ord_ok A G true (Corner.six_en B C e1) (Corner.six_st B C e2) (fun h => by simp at h) fun _ => k3
    · exact ord_ok A G true (Corner.six_en B C e3) (Corner.six_st B C e4) (fun h => by simp at h) fun _ => k4

/-! ### `actual` -/

variable (cup Q) in
/-- `p` is an ambient point for the second digit of `v` in the role `d`. -/
structure Digit (d : Bool) (v p : P) : Prop where
  mem : p ∈ Q
  lt : ltd d p v
  two : 2 ≤ rkd cup Q d true p v
  eq : rkd cup Q d false p v = (lb cup Q d v).2

/-- "possible since the digit is positive. Use the reflected condition for end labels." -/
theorem exists_dig (d : Bool) {v : P} (h : 1 ≤ (lb cup Q d v).2) : ∃ p, Digit cup Q d v p := by
  cases d
  · obtain ⟨p, h1, h2, h3, h4⟩ := exists_digit (cup := cup) (Q := Q) (v := v) h
    exact ⟨p, h1, h2, h3, h4⟩
  · obtain ⟨p, h1, h2, h3, h4⟩ := exists_digit (P := Pᵒᵈ) (cup := rev cup) (Q := Q) (v := v) h
    exact ⟨p, h1, h2, h3, h4⟩

theorem cel_two {d : Bool} {v : P} {a : ℕ} (h1 : 1 ≤ a) : cel cup Q d v 2 a ↔ a ≤ (lb cup Q d v).2 := by
  cases d
  · exact cell_two h1
  · exact cellR_two h1

/-- **`actual`.** -/
theorem act_ok (B : Ban cup Q) (G : Gen cup Q R pt) {X : List Nm} {v p : Nm} {d : Bool} (h : Digit cup Q d (pt v) (pt p)) :
    All (val cup Q R pt) (actC1 (ext R X) v d p) := by
  unfold actC1
  simp only [all_cons, all_nil, good_cons, good_nil, tr_not, or_false, and_true]
  simp only [xlt', xrnk, tr_lt' G, tr_rnk B G, tr_cell B, cel_two (show 1 ≤ 2 by norm_num), cel_two (show 1 ≤ 3 by norm_num), h.eq]
  exact ⟨h.lt, h.two, not_or_of_imp id, not_or_of_imp id⟩

end Heptagon.Cover21.SplitF
