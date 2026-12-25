/-
Copyright (c) 2026 Wilhelm Klopp. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AI systems (Claude, by Anthropic), directed by Wilhelm Klopp
-/
module

public import Heptagon.Cover21.BaseSound
public import Heptagon.Cover21.BaseFacts

/-!
# The clauses about the selected paths and about a chord hold in the picture

After "Twenty-one points meet every six-cup, and ES(7) at most 66" (hexagonmath.org/2612.07818); check/details/chord.md and check/assignment.md.

* `Pic cup Q F pt Fam`: the names `w j i` are the points of a selection `Sel` of six-cups on live points of `Fam`. Then `path_ok` (`paircuts`), for any
  number of paths and any list of labels. `end_ok`: `p` is the last end.
* `price_ok`, `pred_ok`: the counts of labels, the repetition of the label of a root, `predecessor`.
* `Below cup Q F pt S`: moreover all path points lie in a set `S` below the chord between the roots (`Span`, BaseFacts.lean). Then `root_ok`, `chord_ok`,
  `mix_ok`, `extra_ok` (bit 64), `ledge_ok` (bit 128).
* `prev_ok`: an isolated earlier cup.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

@[expose] public section

open Finset

namespace Heptagon.Cover21.Base

open FourCap Heptagon.Cnf Cover22

variable {P : Type*} [LinearOrder P] {cup : P → P → P → Prop} [∀ a b c, Decidable (cup a b c)] {Q : Finset P}
  {F : Frame} {pt : Nm → P} {Y : ℕ → ℕ → ℕ → ℕ → Prop} {Fam : Finset (Finset P)}

variable (cup Q F pt) in
/-- The selected paths at their names. -/
structure Pic (Fam : Finset (Finset P)) : Prop where
  amb : Ambient cup Q
  gen : Gen cup Q F pt
  sub : pts Fam ⊆ Q
  sel : Sel cup Q Fam fun (j : Fin F.K) (i : Fin 6) => pt (.w j i)

namespace Pic

variable (G : Pic cup Q F pt Fam)

include G

theorem ban : Ban cup Q := G.amb.ban

theorem six {j : ℕ} (hj : j < F.K) : Six cup Q fun i : Fin 6 => pt (.w j i) := (G.sel.six ⟨j, hj⟩).six G.sub

theorem arc {j : ℕ} (hj : j < F.K) : Arc cup Q (univ.image fun i : Fin 6 => pt (.w j i)) (pt (.w j 0)) (pt (.w j 5)) := (G.six hj).arc

theorem lt {j a b : ℕ} (hj : j < F.K) (hab : a < b) (hb : b < 6) : pt (.w j a) < pt (.w j b) :=
  (G.six hj).mono (a := ⟨a, hab.trans hb⟩) (b := ⟨b, hb⟩) hab

theorem isSt {j : ℕ} (hj : j < F.K) : IsSt cup Q (pt (.w j 0)) := (G.arc hj).isSt

theorem isEn {j : ℕ} (hj : j < F.K) : IsEn cup Q (pt (.w j 5)) := (G.arc hj).isEn

theorem start_lt {i j : ℕ} (hi : i < F.K) (hj : j < F.K) (hij : i < j) : pt (.w i 0) < pt (.w j 0) := G.sel.start_lt ⟨i, hi⟩ ⟨j, hj⟩ hij

theorem rkO1 {j : ℕ} (hj : j < F.K) : 5 ≤ rkO cup Q (pt (.w j 0)) (pt (.w j 1)) := ((G.six hj).rkO G.amb.rule).1

theorem rkO2 {j : ℕ} (hj : j < F.K) : 4 ≤ rkO cup Q (pt (.w j 1)) (pt (.w j 2)) := ((G.six hj).rkO G.amb.rule).2.1

theorem rk4 {j : ℕ} (hj : j < F.K) : 4 ≤ rk cup Q (pt (.w j 3)) (pt (.w j 4)) := ((G.six hj).rk G.amb.rule).2.2.2.1

theorem rk5 {j : ℕ} (hj : j < F.K) : 5 ≤ rk cup Q (pt (.w j 4)) (pt (.w j 5)) := ((G.six hj).rk G.amb.rule).2.2.2.2

/-- High first pairs are sorted. -/
theorem first_lt {i j : ℕ} (hi : i < F.K) (hj : j < F.K) (hij : i < j) (h1 : 4 ≤ rk (neg cup) Q (pt (.w i 0)) (pt (.w i 1)))
    (h2 : 4 ≤ rk (neg cup) Q (pt (.w j 0)) (pt (.w j 1))) : pt (.w i 1) < pt (.w j 1) :=
  G.sel.high_lt ⟨i, hi⟩ ⟨j, hj⟩ (high_of_rk G.ban (G.isSt hi) h1) (high_of_rk G.ban (G.isSt hj) h2) (G.start_lt hi hj hij)

/-- High last pairs are sorted. -/
theorem last_lt {i j : ℕ} (hi : i < F.K) (hj : j < F.K) (h1 : 4 ≤ rkE cup Q (pt (.w i 4)) (pt (.w i 5)))
    (h2 : 4 ≤ rkE cup Q (pt (.w j 4)) (pt (.w j 5))) (h : pt (.w i 5) < pt (.w j 5)) : pt (.w i 4) < pt (.w j 4) :=
  G.sel.high_lt' ⟨i, hi⟩ ⟨j, hj⟩ (high_of_rk (P := Pᵒᵈ) (cup := rev cup) G.ban.dual (G.isEn hi) h1)
    (high_of_rk (P := Pᵒᵈ) (cup := rev cup) G.ban.dual (G.isEn hj) h2) h

/-- A shared inner point. -/
theorem cross {i j : ℕ} (hi : i < F.K) (hj : j < F.K) (hij : i ≠ j) {k : ℕ} (h1 : 1 ≤ k) (h4 : k ≤ 4) (h : pt (.w i k) = pt (.w j k)) :
    ¬ (sgn cup (pt (.w i (k - 1))) (pt (.w i k)) (pt (.w j (k + 1))) ∧ sgn cup (pt (.w j (k - 1))) (pt (.w j k)) (pt (.w i (k + 1)))) := by
  have h0 := G.sel.ang.cross ⟨i, hi⟩ ⟨j, hj⟩ (fun e => hij (Fin.mk.inj_iff.1 e)) ⟨k - 1, by omega⟩ ⟨k, by omega⟩ ⟨k + 1, by omega⟩
    (by simp only; omega) rfl
  refine cross_sg (G.lt hi (by omega) (by omega)) (G.lt hi (by omega) (by omega)) (G.lt hj (by omega) (by omega)) (G.lt hj (by omega) (by omega))
    (fun e => ?_) h
  have h2 := h0 e
  simp only at h2
  rw [← e] at h2
  exact not_and_or.2 h2

end Pic

/-! ### `paircuts` -/

/-- `impose` for names in order. -/
theorem cupC_ok {r : ℕ → Nm} {l : List ℕ} (hl : ∀ i ∈ l, i < 6) (h : Six cup Q fun i : Fin 6 => pt (r i)) :
    All (val cup Q F pt Y) (Tab.cupC l r) := by
  unfold Tab.cupC
  simp only [all_flatMap, all_ite, all_cons, all_nil, good_cons, good_nil, tr_sg, or_false, and_true]
  exact fun i hi j hj k hk hijk => h.sgn (i := ⟨i, hl i hi⟩) (j := ⟨j, hl j hj⟩) (k := ⟨k, hl k hk⟩) hijk.1 hijk.2

theorem pos_lt {F : Frame} : ∀ i ∈ F.pos, i < 6 := by
  unfold Frame.pos
  split_ifs <;> simp

theorem self_ok (G : Pic cup Q F pt Fam) {j : ℕ} (hj : j < F.K) : All (val cup Q F pt Y) (F.tab.selfC j) := by
  have B := G.ban
  unfold Tab.selfC
  simp only [all_append, all_ite, all_cons, all_nil, good_cons, good_nil, tr_inc B G.gen, tr_out B G.gen, tr_pos, val, or_false, and_true]
  exact ⟨⟨(G.arc hj).toCc, cupC_ok pos_lt (G.six hj)⟩, fun _ => ⟨G.rkO1 hj, G.rk5 hj⟩⟩

theorem pair1_ok (G : Pic cup Q F pt Fam) {i j : ℕ} (hi : i < F.K) (hj : j < F.K) :
    All (val cup Q F pt Y) (F.tab.pairC1 i j) := by
  have B := G.ban
  have hr := G.amb.rule
  unfold Tab.pairC1
  simp only [all_append, all_ite, all_flatMap, all_cons, all_nil, good_cons, good_nil, tr_not, tr_tag, tr_inc B G.gen, tr_out B G.gen, tr_lt G.gen,
    or_false, and_true, lb, rI, rX]
  refine ⟨fun t _ => ⟨fun h => ?_, ?_⟩, fun h k hk => ⟨?_, ?_⟩⟩
  · by_contra! h1
    exact absurd (three_le_rk_of_lab hr (G.gen.mem _) (G.gen.mem _) (G.start_lt hi hj h) (h1.1.trans h1.2.1.symm)) (not_le.2 h1.2.2)
  · by_contra! h1
    exact absurd (three_le_rkO_of_labR hr (G.gen.mem _) (G.gen.mem _) h1.2.2.1 (h1.1.trans h1.2.1.symm)) (not_le.2 h1.2.2.2)
  · have hk := mem_five hk
    by_contra! h1
    have := overlap_lt B (G.arc hi) (G.arc hj) h1.2.1 (by omega) (by omega)
    omega
  · have hk := mem_five hk
    by_contra! h1
    have := overlap_gt B (G.arc hi) (G.arc hj) (by omega) (by omega)
    omega

theorem pair2_ok (G : Pic cup Q F pt Fam) {i j : ℕ} (hi : i < F.K) (hj : j < F.K) (hij : i ≠ j) :
    All (val cup Q F pt Y) (F.tab.pairC2 i j) := by
  have B := G.ban
  unfold Tab.pairC2
  simp only [all_append, all_ite, all_map, all_cons, all_nil, good_cons, good_nil, tr_not, tr_inc B G.gen, tr_out B G.gen, tr_lt G.gen, tr_eq G.gen,
    tr_sg, or_false, and_true, rI, rX]
  refine ⟨⟨⟨?_, ?_, ?_, ?_, ?_⟩, fun h => ?_⟩, fun k hk => ?_⟩
  · exact not_or_of_imp fun h => high_ne B (G.isSt hj) h
  · exact not_or_of_imp fun h => high_ne (P := Pᵒᵈ) (cup := rev cup) B.dual (G.isEn hj) h
  · exact not_or_of_imp fun h => not_or_of_imp fun h1 => not_or_of_imp (G.last_lt hi hj h h1)
  · refine not_or_of_imp fun h => not_or_of_imp fun h1 h2 => ?_
    exact high_turn B h (G.rkO2 hj) h1 ((sg_iff h1 (G.lt hj (by norm_num) (by norm_num))).1 h2)
  · refine not_or_of_imp fun h => not_or_of_imp fun h1 h2 => ?_
    exact high_turn (P := Pᵒᵈ) (cup := rev cup) B.dual h (G.rk4 hj) h1 ((sg_iff (G.lt hj (by norm_num) (by norm_num)) h1).1 h2)
  · exact not_or_of_imp fun h1 => not_or_of_imp (G.first_lt hi hj h h1)
  · have hk := mem_four hk
    exact not_or_of_imp fun h => not_and_or.1 (G.cross hi hj hij hk.1 hk.2 h)

/-- **`paircuts`.** -/
theorem path_ok (G : Pic cup Q F pt Fam) : All (val cup Q F pt Y) F.tab.pathC := by
  unfold Tab.pathC
  simp only [all_append, all_ite, all_ite', all_flatMap, List.mem_range]
  exact fun i hi => ⟨self_ok G hi, fun j hj hij => ⟨pair1_ok G hi hj, fun _ => pair2_ok G hi hj hij⟩⟩

/-! ### `prices` -/

/-- `p` is the last end; the ends are different. -/
theorem end_ok (G : Pic cup Q F pt Fam) (h1 : ∀ j < F.K, pt (.w j 5) ≤ pt .p) (h2 : ∃ j < F.K, pt (.w j 5) = pt .p) :
    All (val cup Q F pt Y) F.tab.endC := by
  unfold Tab.endC
  simp only [all_cons, all_ite', all_flatMap, all_nil, good_map, good_cons, good_nil, tr_not, tr_eq G.gen, tr_lt G.gen, or_false, and_true, List.mem_range]
  exact ⟨h2, fun i hi => ⟨not_lt.2 (h1 i hi), fun j hj hij => G.sel.ang.end_ne ⟨i, hi⟩ ⟨j, hj⟩ fun e => hij (Fin.mk.inj_iff.1 e)⟩⟩

section Price

variable (G : Gen cup Q F pt)

include G

theorem tr_btL {n : ℕ} {d : Bool} {j : ℕ} {t : ℕ × ℕ} : Tr (val cup Q F pt Y) (F.tab.btL n d j t) ↔
    lb cup Q d (pt (tip d j)) = t ∧ lb cup Q d (pt (F.root d)) = t := by
  unfold Tab.btL
  rw [tr_andL]
  · exact Iff.rfl
  · exact Iff.rfl

theorem tr_agL {n : ℕ} {d : Bool} {j : ℕ} {t : ℕ × ℕ} : Tr (val cup Q F pt Y) (F.tab.agL n d j t) ↔
    (lb cup Q d (pt (tip d j)) = t ∧ lb cup Q d (pt (F.root d)) = t) ∧ pt (tip d j) ≠ pt (F.root d) := by
  unfold Tab.agL
  rw [tr_andL]
  · rw [tr_btL G, tr_not, tr_eq G]
    exact Iff.rfl
  · rw [tr_btL G, tr_not, tr_eq G]
    exact Iff.rfl

theorem ag_ok (n : ℕ) (d : Bool) (j : ℕ) (t : ℕ × ℕ) : All (val cup Q F pt Y) (F.tab.agC n d j t) := by
  unfold Tab.agC
  rw [all_append]
  refine ⟨andC_ok Iff.rfl, andC_ok ?_⟩
  rw [tr_btL G, tr_not, tr_eq G]
  exact Iff.rfl

end Price

theorem masks_fst {α : Type} : ∀ {l : List α} {m : List (α × Bool)}, m ∈ masks l → m.map (·.1) = l
  | [], m, h => by
    rw [masks, List.mem_singleton] at h
    rw [h]
    rfl
  | a :: l, m, h => by
    simp only [masks, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at h
    obtain ⟨m', h1, rfl | rfl⟩ := h <;> simp [masks_fst h1]

/-- An assignment with a different number of true entries is wrong somewhere. -/
theorem mask_clause {α : Type} {l : List α} (U : α → Prop) [DecidablePred U] {m : List (α × Bool)} (hm : m ∈ masks l)
    (hn : (m.filter (·.2)).length ≠ (l.filter U).length) : ∃ x ∈ m, if x.2 = true then ¬ U x.1 else U x.1 := by
  by_contra! h
  apply hn
  rw [← masks_fst hm, List.filter_map, List.length_map]
  refine congrArg List.length (List.filter_congr fun x hx => ?_)
  have h1 := h x hx
  cases h2 : x.2 <;> simp_all

/-- **`price`**, the counts: the labels of the selected starts (ends) are from the list, and there are exactly `total` of them. The root's label occurs again. -/
theorem price_ok (G : Gen cup Q F pt) (d : Bool) {total : ℕ} (hd : F.types.Nodup) (ht : ∀ j < F.K, lb cup Q d (pt (tip d j)) ∈ F.types)
    (hn : #(univ.image fun j : Fin F.K => lb cup Q d (pt (tip d j))) = total)
    (hr : ∃ j < F.K, pt (tip d j) ≠ pt (F.root d) ∧ lb cup Q d (pt (tip d j)) = lb cup Q d (pt (F.root d))) :
    All (val cup Q F pt Y) (F.tab.priceC d total) := by
  classical
  unfold Tab.priceC
  simp only [all_append, all_flatMap, all_map, all_cons, all_nil, all_ite', and_true, List.mem_range]
  refine ⟨⟨⟨⟨fun t _ j _ => ag_ok G 0 d j t, fun t _ => orC_ok ?_⟩, ?_⟩, fun m hm hne => ?_⟩, fun j hj => ?_⟩
  · simp only [List.mem_map, List.mem_range]
    constructor
    · rintro ⟨j, hj, h⟩
      exact ⟨_, ⟨j, hj, rfl⟩, h⟩
    · rintro ⟨_, ⟨j, hj, rfl⟩, h⟩
      exact ⟨j, hj, h⟩
  · obtain ⟨j, hj, h1, h2⟩ := hr
    exact ⟨F.tab.agL 0 d j _, List.mem_flatMap.2 ⟨_, ht j hj, List.mem_map.2 ⟨j, List.mem_range.2 hj, rfl⟩⟩, (tr_agL G).2 ⟨⟨rfl, h2.symm⟩, h1⟩⟩
  · let U : ℕ × ℕ → Prop := fun t => ∃ j < F.K, lb cup Q d (pt (tip d j)) = t
    have h1 : (F.types.filter U).length = total := by
      rw [← hn, ← List.toFinset_card_of_nodup (hd.filter _)]
      refine congrArg Finset.card (Finset.ext fun t => ?_)
      simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq, Finset.mem_image, Finset.mem_univ, true_and, U]
      constructor
      · rintro ⟨_, j, hj, h⟩
        exact ⟨⟨j, hj⟩, h⟩
      · rintro ⟨j, rfl⟩
        exact ⟨ht j j.2, j, j.2, rfl⟩
    obtain ⟨x, hx, h2⟩ := mask_clause (l := F.types) U hm fun e => hne (e.trans h1)
    refine good_map.2 ⟨x, hx, ?_⟩
    split_ifs at h2 ⊢
    · exact h2
    · exact h2
  · exact good_map.2 ⟨_, ht j hj, rfl⟩

theorem good_append {V : Type} {v : V → Prop} {a b : List (Lit V)} : Good v (a ++ b) ↔ Good v a ∨ Good v b := by
  simp only [Good, List.mem_append, or_and_right, exists_or]

/-- **`predecessor`** for path `i`. -/
theorem pred_ok (G : Gen cup Q F pt) {i : ℕ} (h : pt (.w i 5) ≠ pt .p →
      (∀ d, ∃ j < F.K, j ≠ i ∧ lb cup Q d (pt (tip d j)) = lb cup Q d (pt (F.root d)) ∧ pt (tip d j) ≠ pt (F.root d)) →
      ∀ d, ∃ j < F.K, j ≠ i ∧ lb cup Q d (pt (tip d j)) = lb cup Q d (pt (tip d i))) :
    All (val cup Q F pt Y) (F.tab.predC i) := by
  have hJ : ∀ j, j ∈ (List.range F.tab.F.K).filter (· != i) ↔ j < F.K ∧ j ≠ i := fun j => by
    simp only [List.mem_filter, List.mem_range, bne_iff_ne]
    exact Iff.rfl
  unfold Tab.predC
  simp only [all_append, all_flatMap, all_map, good_append, good_cons, good_nil, good_map, tr_not, tr_neg, tr_tag, tr_eq G, or_false]
  refine ⟨fun d _ => ⟨fun j _ t _ => ag_ok G i d j t, orC_ok ?_⟩, fun d _ t _ => ?_⟩
  · simp only [List.mem_flatMap, List.mem_map, hJ]
    constructor
    · rintro ⟨j, hj, hne, t, ht, h1⟩
      exact ⟨_, ⟨j, ⟨hj, hne⟩, t, ht, rfl⟩, (tr_agL G).2 h1⟩
    · rintro ⟨_, ⟨j, ⟨hj, hne⟩, t, ht, rfl⟩, h1⟩
      exact ⟨j, hj, hne, t, ht, (tr_agL G).1 h1⟩
  · by_contra! h1
    obtain ⟨⟨g1, g2, g3, g4⟩, g5⟩ := h1
    obtain ⟨j, hj, hne, h2⟩ := h g1 (fun d => by
      cases d
      · obtain ⟨j, hj, hne, t, _, h3, h4⟩ := g2
        exact ⟨j, hj, hne, h3.1.trans h3.2.symm, h4⟩
      · obtain ⟨j, hj, hne, t, _, h3, h4⟩ := g3
        exact ⟨j, hj, hne, h3.1.trans h3.2.symm, h4⟩) d
    exact g5 j ((hJ j).2 ⟨hj, hne⟩) (h2.trans g4)

/-! ### Below a chord -/

variable (cup Q F pt) in
/-- All path points lie in `S`, below the chord from the first to the second root. -/
structure Below (S : Finset P) : Prop where
  span : Span cup Q S (pt (F.root false)) (pt (F.root true))
  mem : ∀ j < F.K, ∀ i < 6, pt (.w j i) ∈ S
  /-- the selected endpoints have positive second digit -/
  posS : ∀ j < F.K, 1 ≤ sec cup Q (pt (.w j 0))
  posE : ∀ j < F.K, 1 ≤ (labR cup Q (pt (.w j 5))).2

namespace Below

variable {S : Finset P} (G : Pic cup Q F pt Fam) (V : Below cup Q F pt S)

include G V

theorem lt_p {j i : ℕ} (hj : j < F.K) (hi : i < 5) : pt (.w j i) < pt (F.root true) :=
  (G.lt hj hi (by norm_num)).trans_le (V.span.le _ (V.mem j hj 5 (by norm_num)))

theorem x_lt {j i : ℕ} (hj : j < F.K) (h0 : 0 < i) (hi : i < 6) : pt (F.root false) < pt (.w j i) :=
  (V.span.ge _ (V.mem j hj 0 (by norm_num))).trans_lt (G.lt hj h0 hi)

theorem types (d : Bool) {j : ℕ} (hj : j < F.K) : lb cup Q d (pt (tip d j)) ∈ [(2, 2), (3, 1), (3, 2), (3, 3)] := by
  cases d
  · exact V.span.types G.ban (V.mem j hj 0 (by norm_num)) (G.isSt hj) (V.lt_p G hj (by norm_num)) (V.posS j hj)
  · exact V.span.dual.types (P := Pᵒᵈ) G.ban.dual (V.mem j hj 5 (by norm_num)) (G.isEn hj) (V.x_lt G hj (by norm_num) (by norm_num)) (V.posE j hj)

theorem root_ok (d : Bool) : All (val cup Q F pt Y) (F.tab.rootC d) := by
  unfold Tab.rootC
  simp only [all_cons, all_map, good_cons, good_nil, tr_not, tr_tag, or_false, List.mem_range]
  cases d
  · exact ⟨V.span.root G.ban, fun j hj => not_or_of_imp
      (V.span.root_of_low G.ban (V.mem j hj 0 (by norm_num)) (G.isSt hj) (V.lt_p G hj (by norm_num)))⟩
  · exact ⟨V.span.dual.root (P := Pᵒᵈ) G.ban.dual, fun j hj => not_or_of_imp
      (V.span.dual.root_of_low (P := Pᵒᵈ) G.ban.dual (V.mem j hj 5 (by norm_num)) (G.isEn hj) (V.x_lt G hj (by norm_num) (by norm_num)))⟩

omit G V in
theorem mem_paths {i : Nm} (h : i ∈ F.paths) : ∃ j < F.K, ∃ a < 6, i = .w j a := by
  simp only [Frame.paths, Frame.pathNames, List.mem_flatMap, List.mem_range, List.mem_map] at h
  obtain ⟨j, hj, a, ha, rfl⟩ := h
  refine ⟨j, hj, a, ?_, rfl⟩
  split_ifs at ha <;> simp at ha <;> omega

omit G in
theorem live {i : Nm} (h : i ∈ F.paths) : pt i ∈ S := by
  obtain ⟨j, hj, a, ha, rfl⟩ := mem_paths h
  exact V.mem j hj a ha

/-- "Every live point lies on or below the chord from x to p." -/
theorem chord_ok : All (val cup Q F pt Y) F.tab.chordC := by
  unfold Tab.chordC
  simp only [all_flatMap, all_ite', all_cons, all_nil, good_cons, good_nil, tr_not, tr_sg, tr_lt G.gen, or_false, and_true]
  refine fun i hi _ => not_or_of_imp fun h => ?_
  have hi := V.live hi
  rcases (V.span.ge _ hi).eq_or_lt with h1 | h1
  · rw [show pt (F.tab.F.root false) = pt i from h1]
    exact sg_same _ _
  · exact (sg_iff h1 h).2 (V.span.chord _ hi h1 h)

/-- The rule for the label 31, and the mixed ranks on the chord. -/
theorem mix_ok : All (val cup Q F pt Y) F.tab.mixC := by
  have B := G.ban
  have key : ∀ i j, val cup Q F pt Y (.ax (.mix i j)) ↔ Tr (val cup Q F pt Y) (F.tab.inc true (F.tab.F.root false) (.w i 0) 3) ∧
      Tr (val cup Q F pt Y) (F.tab.out true (.w j 5) (F.tab.F.root true) 3) := fun i j => by
    rw [tr_inc B G.gen, tr_out B G.gen]
    exact Iff.rfl
  unfold Tab.mixC
  simp only [all_append, all_flatMap, all_ite', all_cons, all_nil, good_cons, good_nil, tr_not, tr_tag, tr_sg, tr_lt G.gen, or_false, and_true,
    tr_andL (key _ _), tr_inc B G.gen, tr_out B G.gen, List.mem_range, rI, rX]
  intro i hi j hj
  have ha := V.mem i hi 0 (by norm_num)
  have hb := V.mem j hj 5 (by norm_num)
  have hap := V.lt_p G hi (i := 0) (by norm_num)
  have hxb := V.x_lt G hj (i := 5) (by norm_num) (by norm_num)
  refine ⟨⟨not_or_of_imp fun h => ?_, not_or_of_imp fun h => ?_⟩, fun _ => ⟨andC_ok (key i j), ?_⟩⟩
  · exact V.span.not_after B (G.isSt hi) hap h hb (G.isEn hj) hxb
  · exact V.span.dual.not_after (P := Pᵒᵈ) B.dual (G.isEn hj) hxb h ha (G.isSt hi) hap
  · by_cases h : 3 ≤ rk cup Q (pt (F.root false)) (pt (.w i 0)) ∧ 3 ≤ rkO cup Q (pt (.w j 5)) (pt (F.root true))
    · obtain ⟨h1, h2, h3⟩ := V.span.mix B ha hb hap hxb h.1 h.2
      exact ⟨Or.inr h1, Or.inr ((sg_iff hxb h1).2 h2), Or.inr ((sg_iff h1 hap).2 h3)⟩
    · exact ⟨Or.inl h, Or.inl h, Or.inl h⟩

/-- **Bit 64.** `hx`: the first root is the start of path 0. -/
theorem extra_ok (hst : ∀ i ∈ F.paths, F.st i = true → IsSt cup Q (pt i)) (hen : ∀ i ∈ F.paths, F.en i = true → IsEn cup Q (pt i))
    (hx : ∀ i ∈ F.paths, i ≠ F.root false → pt (F.root false) < pt i) : All (val cup Q F pt Y) F.tab.extraC := by
  have B := G.ban
  unfold Tab.extraC
  simp only [all_append, all_flatMap, all_ite, all_ite', all_cons, all_nil, good_cons, good_nil, tr_not, tr_sg, tr_lt G.gen, or_false, and_true,
    tr_inc B G.gen, tr_out B G.gen, List.mem_filter, bne_iff_ne, rI, rX]
  intro i hi j hj _
  have li := V.live hi.1
  have lj := V.live hj.1
  have xi : pt (F.root false) < pt i := hx i hi.1 hi.2
  have xj : pt (F.root false) < pt j := hx j hj.1 hj.2
  have mp : ∀ {b : Nm}, 3 ≤ rkO cup Q (pt b) (pt (F.root true)) → pt b < pt (F.root true) := fun {b} h =>
    (rkO_mem (cup := cup) (Q := Q) (x := pt b) (y := pt (F.root true)) (by omega)).2.2
  refine ⟨⟨⟨?_, ?_, ?_⟩, fun h => ?_⟩, fun h => ?_⟩
  · by_contra! h
    exact lt_asymm h.1 (V.span.mix B li lj (h.1.trans (mp h.2.2)) xj h.2.1 h.2.2).1
  · refine not_or_of_imp fun h => not_or_of_imp fun h1 => not_or_of_imp fun h2 => ?_
    by_cases hjp : pt j < pt (F.root true)
    · exact (sg_iff xi h).2 (V.span.mix B lj li hjp xi h1 h2).2.1
    · have e : pt j = pt (F.root true) := le_antisymm (V.span.le _ lj) (not_lt.1 hjp)
      rw [e] at h ⊢
      exact (sg_iff xi h).2 (V.span.chord _ li xi h)
  · refine not_or_of_imp fun h => not_or_of_imp fun h1 => not_or_of_imp fun h2 => ?_
    by_cases hjp : pt j < pt (F.root true)
    · exact (sg_iff h hjp).2 (V.span.mix B lj li hjp xi h1 h2).2.2
    · have e : pt j = pt (F.root true) := le_antisymm (V.span.le _ lj) (not_lt.1 hjp)
      rw [e]
      exact sg_same' _ _
  · refine not_or_of_imp fun h1 => or_iff_not_imp_left.2 fun h2 => ?_
    exact (sg_iff xi h1).2 (V.span.turn B (V.span.sub li) (hst j hj.1 h) xi h1 h2)
  · refine not_or_of_imp fun h1 => or_iff_not_imp_left.2 fun h2 => not_or_of_imp fun h3 => ?_
    exact (sg_iff h1 h3).2 (V.span.turn' B (V.span.sub lj) (hen i hi.1 h) h3 h1 h2)

/-- **Bit 128.** -/
theorem ledge_ok : All (val cup Q F pt Y) F.tab.ledgeC := by
  have B := G.ban
  unfold Tab.ledgeC
  simp only [all_append, all_flatMap, all_ite, all_ite', all_cons, all_nil, good_cons, good_nil, tr_not, tr_sg, tr_lt G.gen, or_false, and_true,
    tr_inc B G.gen, tr_out B G.gen, List.mem_range, rI, rX]
  refine fun i hi => ⟨⟨fun j hj _ => ⟨?_, ?_⟩, fun _ => ?_⟩, ?_⟩
  · refine not_or_of_imp fun h => not_or_of_imp fun h1 => or_iff_not_imp_left.2 fun h2 => ?_
    have h3 := V.lt_p G hj (i := 4) (by norm_num)
    exact (sg_iff h h3).2 (V.span.pen B (G.rk4 hi) h1 h h3 h2)
  · refine not_or_of_imp fun h => not_or_of_imp fun h1 => or_iff_not_imp_left.2 fun h2 => ?_
    have h3 := V.x_lt G hj (i := 1) (by norm_num) (by norm_num)
    exact (sg_iff h3 h).2 (V.span.pen' B (G.rkO2 hi) h1 h h3 h2)
  · refine or_iff_not_imp_left.2 fun h1 => or_iff_not_imp_left.2 fun h2 => ?_
    have e0 : ((0 : Fin 6) : ℕ) = 0 := rfl
    have e3 : ((3 : Fin 6) : ℕ) = 3 := rfl
    have e4 : ((4 : Fin 6) : ℕ) = 4 := rfl
    have key := V.span.pre B (G.six hi)
    simp only [e0, e3, e4] at key
    exact key (V.lt_p G hi (i := 4) (by norm_num)) h1 h2
  · refine or_iff_not_imp_left.2 fun h1 => or_iff_not_imp_left.2 fun h2 => ?_
    have e1 : ((1 : Fin 6) : ℕ) = 1 := rfl
    have e2 : ((2 : Fin 6) : ℕ) = 2 := rfl
    have e5 : ((5 : Fin 6) : ℕ) = 5 := rfl
    have key := V.span.pre' B (G.six hi)
    simp only [e1, e2, e5] at key
    exact key (V.x_lt G hi (i := 1) (by norm_num) (by norm_num)) h1 h2

end Below

/-- mode bit 2, the tie. -/
theorem tie_ok (h : TagLe (lab cup Q (pt (F.root false))) (labR cup Q (pt (F.root true)))) (ht : ∀ t ∈ F.types, t.2 < 10) :
    All (val cup Q F pt Y) F.tab.tieC := by
  unfold Tab.tieC
  simp only [all_flatMap, all_ite, all_cons, all_nil, good_cons, good_nil, tr_not, tr_tag, or_false, and_true, lb]
  intro a ha b hb hab
  by_contra! h1
  rw [show lab cup Q (pt (F.root false)) = a from h1.1, show labR cup Q (pt (F.root true)) = b from h1.2] at h
  have h2 := ht a ha
  have h3 := ht b hb
  unfold Tab.num at hab
  unfold TagLe at h
  omega

/-- `previous`, letter b. -/
theorem prev_ok {h : ℕ} {N : List Nm} (h6 : Six cup Q fun i : Fin 6 => pt (.old h i)) (hN : ∀ t ∈ N, pt (.old h 5) < pt t)
    (hc : ∀ j < 5, ∀ t ∈ N, ¬ cup (pt (.old h j)) (pt (.old h 5)) (pt t)) : All (val cup Q F pt Y) (Tab.prevC h N) := by
  unfold Tab.prevC
  simp only [all_append, all_flatMap, all_map, good_cons, good_nil, tr_not, tr_sg, or_false, List.mem_range]
  refine ⟨cupC_ok (by simp) h6, fun t ht j hj => ?_⟩
  exact mt (sg_iff (h6.mono (a := ⟨j, by omega⟩) (b := 5) (Fin.lt_def.2 hj)) (hN t ht)).1 (hc j hj t ht)

end Heptagon.Cover21.Base
