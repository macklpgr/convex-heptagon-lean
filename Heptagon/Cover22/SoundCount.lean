/-
Copyright (c) 2026 Wilhelm Klopp. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AI systems (Claude, by Anthropic), directed by Wilhelm Klopp
-/
module

public import Heptagon.Cover22.SoundSplit

/-!
# The clauses `tagbudget` and `degrees` hold in the picture; all clauses of the split

After "Twenty-two points meet every six-cup, and an upper bound for the convex heptagon problem" (hexagonmath.org/2612.07752).

The marked names from `H` on, with their labels, are up to order the lists `startLabels` and `endLabels` of `Interface.lean`
(`marked_perm`). So the number of markers that occur is `numSel`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

@[expose] public section

open Finset

namespace Heptagon.Cover22

open FourCap Heptagon.Cnf

/-! ### The marked names -/

section Names

variable {R : Row} {w : List Move} {k l limit : ℕ} {inc : Inc} {tight : Bool} {cyc : Option Side}

/-- The marked names of the cups of one side. -/
theorem filter_cups (hS : R.isS = false) (d e : Bool) (n : ℕ) :
    ((List.range n).flatMap fun j => (List.range 6).map fun i => Nm.w d j i).filter (R.mark e ·) =
      (List.range n).map fun j => Nm.w d j (if (d ^^ e) then 5 else 0) := by
  rw [List.filter_flatMap, List.map_eq_flatMap]
  congr 1
  funext j
  cases d <;> cases e <;> simp [List.range_succ, Row.mark, Row.st, Row.en, hS]

/-- The labels of the marked names in the role `e`. -/
def marked (R : Row) (e : Bool) : List Nm := R.base.filter (R.mark e ·)

theorem marked_eq (hR : R.shape = .split w k l inc limit tight cyc) (e : Bool) : (marked R e).Perm
    ((List.range k).map (fun j => Nm.w false j (if e then 5 else 0)) ++
      (List.range l).map (fun j => Nm.w true j (if e then 0 else 5)) ++
      match inc with
      | .none => []
      | .endsAt => [if e then .H else .ext 0]
      | .startsAt => [if e then .ext 0 else .H]) := by
  have hS : R.isS = false := by simp [Row.isS, hR]
  have hi : R.inci = inc := by simp [Row.inci, hR]
  have h1 : R.base = .H :: (R.wing false ++ R.wing true) := by simp [Row.base, hR]
  have hs : R.slots = [] := by simp [Row.slots, hR]
  have hk : R.cups false = k := by simp [Row.cups, hR]
  have hl : R.cups true = l := by simp [Row.cups, hR]
  have w1 : ∀ d, R.wing d = ((List.range (R.cups d)).flatMap fun j => (List.range 6).map fun i => Nm.w d j i) ++
      if R.extOn d then (List.range 5).map .ext else [] := fun d => by simp [Row.wing, hs]
  unfold marked
  rw [h1, w1, w1, List.filter_cons, List.filter_append, List.filter_append, List.filter_append, filter_cups hS, filter_cups hS,
    hk, hl]
  rw [List.perm_iff_count]
  intro a
  cases inc <;> cases e <;>
    simp [Row.extOn, hi, Row.mark, Row.st, Row.en, List.range_succ, List.count_append, List.count_cons] <;> omega

end Names

section Labels

variable {P : Type*} [LinearOrder P] {cup : P → P → P → Prop} [∀ a b c, Decidable (cup a b c)] {Q : Finset P}
  {R : Row} {pt : Nm → P} {F : Finset (Finset P)} {H : P} {w : List Move} {k l limit : ℕ} {inc : Inc} {tight : Bool}
  {cyc : Option Side}

/-- `startLabels` or `endLabels`, for the points of the names. -/
def labels (cup : P → P → P → Prop) [∀ a b c, Decidable (cup a b c)] (Q : Finset P) (pt : Nm → P) (k l : ℕ) (inc : Inc) :
    Bool → List (ℕ × ℕ)
  | false => startLabels cup Q inc (fun (j : Fin k) (i : Fin 6) => pt (.w false j i))
      (fun (j : Fin l) (i : Fin 6) => pt (.w true j i)) fun i => pt (extN i)
  | true => endLabels cup Q inc (fun (j : Fin k) (i : Fin 6) => pt (.w false j i))
      (fun (j : Fin l) (i : Fin 6) => pt (.w true j i)) fun i => pt (extN i)

theorem ofFn_range {α : Type*} (n : ℕ) (f : ℕ → α) : (List.ofFn fun j : Fin n => f j) = (List.range n).map f := by
  refine List.ext_getElem (by simp) fun i h1 h2 => ?_
  simp

theorem marked_perm (hR : R.shape = .split w k l inc limit tight cyc) (e : Bool) :
    ((marked R e).map fun i => lb cup Q e (pt i)).Perm (labels cup Q pt k l inc e) := by
  refine ((marked_eq hR e).map _).trans (List.Perm.of_eq ?_)
  cases e
  · simp only [labels, startLabels, List.map_append, List.map_map, lb]
    congr 1
    · congr 1
      · exact (ofFn_range k fun j => lab cup Q (pt (.w false j 0))).symm
      · exact (ofFn_range l fun j => lab cup Q (pt (.w true j 5))).symm
    · cases inc <;> rfl
  · simp only [labels, endLabels, List.map_append, List.map_map, lb]
    congr 1
    · congr 1
      · exact (ofFn_range k fun j => labR cup Q (pt (.w false j 5))).symm
      · exact (ofFn_range l fun j => labR cup Q (pt (.w true j 0))).symm
    · cases inc <;> rfl

theorem mem_labels (hR : R.shape = .split w k l inc limit tight cyc) (e : Bool) {a : ℕ × ℕ} :
    a ∈ labels cup Q pt k l inc e ↔ ∃ i ∈ R.base, R.mark e i = true ∧ lb cup Q e (pt i) = a := by
  rw [← (marked_perm hR e).mem_iff, List.mem_map]
  simp only [marked, List.mem_filter, and_assoc]

variable (cup Q R pt) in
/-- The markers that occur. -/
noncomputable def marks : Finset (Bool × ℕ × ℕ) := by
  classical
  exact Tab.roles.toFinset.filter fun t => ∃ i ∈ R.base, R.mark t.1 i = true ∧ lb cup Q t.1 (pt i) = t.2

theorem mem_marks {t : Bool × ℕ × ℕ} : t ∈ marks cup Q R pt ↔
    t ∈ Tab.roles ∧ ∃ i ∈ R.base, R.mark t.1 i = true ∧ lb cup Q t.1 (pt i) = t.2 := by
  simp [marks]

theorem mem_roles {e : Bool} {a : ℕ × ℕ} (h : a ∈ six) : (e, a) ∈ Tab.roles := by
  unfold Tab.roles
  cases e
  · exact List.mem_append_left _ (List.mem_map_of_mem h)
  · exact List.mem_append_right _ (List.mem_map_of_mem h)

/-- The number of markers that occur is the number of labels of the selection. -/
theorem card_marks (B : Ban cup Q) (V : SpG cup Q R pt F H) (hR : R.shape = .split w k l inc limit tight cyc) :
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
        · exact six_st B V.corner.six V.corner.stuck ((V.live i hi).st hm)
        · exact six_en B V.corner.six V.corner.stuck ((V.live i hi).en hm)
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

theorem nodup_roles : Tab.roles.Nodup := by decide +kernel

theorem card_roles : #Tab.roles.toFinset = 12 := by decide +kernel

theorem sublist_card {v : List (Bool × ℕ × ℕ)} {n : ℕ} (h : v ∈ Tab.choose n Tab.roles) :
    #v.toFinset = n ∧ v.toFinset ⊆ Tab.roles.toFinset := by
  obtain ⟨h1, h2⟩ := Tab.mem_choose.1 h
  refine ⟨by rw [List.toFinset_card_of_nodup (h1.nodup nodup_roles), h2], fun x hx => ?_⟩
  exact List.mem_toFinset.2 (h1.subset (List.mem_toFinset.1 hx))

/-- `tagbudget`. -/
theorem budget_ok (B : Ban cup Q) (V : SpG cup Q R pt F H) (hR : R.shape = .split w k l inc limit tight cyc)
    (few : #(labels cup Q pt k l inc false).toFinset + #(labels cup Q pt k l inc true).toFinset ≤ limit) :
    All (val cup Q R pt) (R.tab.budgetC limit) := by
  unfold Tab.budgetC
  simp only [all_append, all_flatMap, all_map, good_cons, good_nil, good_map, tr_not, tr_tag, tr_pos, tr_neg, val, or_false]
  constructor
  · intro t _ i hi
    obtain ⟨h1, h2⟩ := List.mem_filter.1 hi
    exact not_or_of_imp fun h => ⟨i, h1, h2, h⟩
  · intro v hv
    obtain ⟨h1, h2⟩ := sublist_card hv
    rw [← card_marks B V hR] at few
    obtain ⟨m, hm, hn⟩ := budget_clause few h1
    refine ⟨m, List.mem_toFinset.1 hm, fun h => hn (mem_marks.2 ⟨List.mem_toFinset.1 (h2 hm), h⟩)⟩

/-- Another name with the same label. -/
theorem other_name {l : List Nm} (hl : l.Nodup) (f : Nm → ℕ × ℕ) {i : Nm} (h : 2 ≤ (l.map f).count (f i)) :
    ∃ j ∈ l, j ≠ i ∧ f j = f i := by
  by_contra! h1
  rw [List.count, List.countP_map] at h
  have h2 : l.countP ((· == f i) ∘ f) ≤ l.countP (· == i) := by
    refine List.countP_mono_left fun x hx hxf => ?_
    by_contra h3
    exact h1 x hx (fun e => h3 (by simp [e])) (by simpa using hxf)
  have h3 : l.count i ≤ 1 := List.nodup_iff_count_le_one.1 hl i
  rw [List.count] at h3
  omega

/-- `degrees`: `many` says that the labels at a droppable path occur twice (`Tight`). -/
theorem degrees_ok (B : Ban cup Q) (V : SpG cup Q R pt F H) (hR : R.shape = .split w k l inc limit tight cyc)
    (hn : R.base.Nodup) (T : Tight cup Q inc (fun (j : Fin k) (i : Fin 6) => pt (.w false j i))
      (fun (j : Fin l) (i : Fin 6) => pt (.w true j i)) (fun i => pt (extN i)) limit) :
    All (val cup Q R pt) (R.tab.degreesC limit) := by
  have hk : R.cups false = k := by simp [Row.cups, hR]
  have hl : R.cups true = l := by simp [Row.cups, hR]
  have full : limit ≤ #(marks cup Q R pt) := by rw [card_marks B V hR]; exact T.full
  have hsub : marks cup Q R pt ⊆ Tab.roles.toFinset := fun t ht => List.mem_toFinset.2 (mem_marks.1 ht).1
  have h12 : limit ≤ 12 := full.trans ((card_le_card hsub).trans card_roles.le)
  unfold Tab.degreesC
  simp only [all_append, all_flatMap, all_map, all_cons, all_nil, good_cons, good_nil, good_map, tr_not, tr_tag, tr_pos, val, or_false,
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

/-- **All clauses of the split, families T, D, C.** -/
theorem split_ok (A : Ambient cup Q) (G : Gen cup Q R pt) (V : SpT cup Q R pt F H)
    (hR : R.shape = .split w k l inc limit tight cyc) (hn : R.base.Nodup)
    (few : #(labels cup Q pt k l inc false).toFinset + #(labels cup Q pt k l inc true).toFinset ≤ limit)
    (T : tight = true → Tight cup Q inc (fun (j : Fin k) (i : Fin 6) => pt (.w false j i))
      (fun (j : Fin l) (i : Fin 6) => pt (.w true j i)) (fun i => pt (extN i)) limit)
    (cycL : cyc = some .L → Twice (fun j : Fin k => lab cup Q (pt (.w false j 0))) fun j : Fin k => labR cup Q (pt (.w false j 5)))
    (cycR : cyc = some .R → Twice (fun j : Fin l => lab cup Q (pt (.w true j 5))) fun j : Fin l => labR cup Q (pt (.w true j 0))) :
    All (val cup Q R pt) R.tab.splitC := by
  have hk : R.cups false = k := by simp [Row.cups, hR]
  have hl : R.cups true = l := by simp [Row.cups, hR]
  have hi : R.inci = inc := by simp [Row.inci, hR]
  unfold Tab.splitC
  rw [show R.tab.R.shape = .split w k l inc limit tight cyc from hR]
  simp only [all_append, all_ite, all_ite']
  refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨corner_ok V.toSpG, high_ok A.ban G V.toSpG false⟩, high_ok A.ban G V.toSpG true⟩, ?_⟩, ?_⟩,
    budget_ok A.ban V.toSpG hR few⟩, fun hne => ?_⟩, pathsC_ok A G V false⟩, pathsC_ok A G V true⟩,
    fun _ => ⟨⟨fun ht => degrees_ok A.ban V.toSpG hR hn (T ht), denses_ok A G V false⟩, denses_ok A G V true⟩⟩, ?_⟩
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
  · rcases cyc with _ | (_ | _)
    · exact fun c hc => by simp at hc
    · refine cycle_ok false ?_
      rw [hk]
      exact cycL rfl
    · refine cycle_ok true ?_
      rw [hl]
      exact ⟨(cycR rfl).2, (cycR rfl).1⟩

end Labels

end Heptagon.Cover22
