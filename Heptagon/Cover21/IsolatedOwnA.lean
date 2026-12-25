/-
Copyright (c) 2026 Wilhelm Klopp. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AI systems (Claude, by Anthropic), directed by Wilhelm Klopp
-/
module

public import Heptagon.Cover21.IsolatedBase

/-!
# isolated.py: bits 4096 and 8192

After "Twenty-one points meet every six-cup, and ES(7) at most 66" (hexagonmath.org/2612.07818); check/details/isolated.md, "Overlap and earlier witnesses".

`b12_ok`: the edge fact, nonextension at `H` (and `Y`), labels 21, high pairs. `b13_ok`: the predecessor rule, from the fields `pred` and `pred7` of the
configurations. `any_flat`, …: the meaning of the program's `some([...])`.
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

variable {P : Type*} [LinearOrder P] {cup : P → P → P → Prop} [∀ a b c, Decidable (cup a b c)] {Q : Finset P} {k : Key} {pt : Nm → P}
  {Fam : Finset (Finset P)} {p : P}

/-! ### Disjunctions -/

theorem any_flat {α : Type*} {l : List α} {g : α → List L} : Tr (sem cup Q k pt) (any (l.flatMap g)) ↔ ∃ j ∈ l, Tr (sem cup Q k pt) (any (g j)) := by
  simp only [sem_any, List.mem_flatMap]
  exact ⟨fun ⟨a, ⟨j, hj, ha⟩, h⟩ => ⟨j, hj, a, ha, h⟩, fun ⟨j, hj, a, ha, h⟩ => ⟨a, ⟨j, hj, ha⟩, h⟩⟩

theorem any_map {α : Type*} {l : List α} {f : α → L} : Tr (sem cup Q k pt) (any (l.map f)) ↔ ∃ j ∈ l, Tr (sem cup Q k pt) (f j) := by
  simp only [sem_any, List.mem_map]
  exact ⟨fun ⟨a, ⟨j, hj, ha⟩, h⟩ => ⟨j, hj, ha ▸ h⟩, fun ⟨j, hj, h⟩ => ⟨_, ⟨j, hj, rfl⟩, h⟩⟩

theorem any_nil : Tr (sem cup Q k pt) (any []) ↔ False := by simp [sem_any]

theorem any_cons {a : L} {l : List L} : Tr (sem cup Q k pt) (any (a :: l)) ↔ Tr (sem cup Q k pt) a ∨ Tr (sem cup Q k pt) (any l) := by
  simp only [sem_any, List.mem_cons, exists_eq_or_imp]

theorem any_append {l l' : List L} : Tr (sem cup Q k pt) (any (l ++ l')) ↔ Tr (sem cup Q k pt) (any l) ∨ Tr (sem cup Q k pt) (any l') := by
  simp only [sem_any, List.mem_append, or_and_right, exists_or]

theorem any_ite' {q : Prop} [Decidable q] {l : List L} : Tr (sem cup Q k pt) (any (if q then [] else l)) ↔ ¬ q ∧ Tr (sem cup Q k pt) (any l) := by
  split_ifs with h <;> simp [h, any_nil]

theorem any_ite {q : Prop} [Decidable q] {l : List L} : Tr (sem cup Q k pt) (any (if q then l else [])) ↔ q ∧ Tr (sem cup Q k pt) (any l) := by
  split_ifs with h <;> simp [h, any_nil]

/-- Both labels are `t` for some `t`. -/
theorem ex_codes {a b : ℕ × ℕ} (h : a ∈ codes) : (∃ t ∈ codes, a = t ∧ b = t) ↔ b = a :=
  ⟨fun ⟨_, _, h1, h2⟩ => h2.trans h1.symm, fun e => ⟨a, h, rfl, e⟩⟩

variable (V : Pict cup Q k pt Fam p)

include V

/-! ### Bit 4096 -/

theorem Pict.lt_Y (h2 : k.det = 2) {j i : ℕ} (hj : j < k.K - 1) (hi : i < 6) : pt (.w j i) < pt (S (k.K - 1)) := by
  have h3 : pt (E j) < pt (S (k.K - 1)) := V.gen.forced (E j, S (k.K - 1)) (List.mem_append_right _ (by
    rw [ite_eq_left h2]
    exact List.mem_map.2 ⟨j, List.mem_range.2 hj, rfl⟩))
  rcases Nat.lt_or_ge i 5 with h | h
  · exact (V.lt (by omega) h (by norm_num)).trans h3
  · obtain rfl : i = 5 := by omega
    exact h3

/-- "proving B(H)≥2" -/
theorem Pict.BH : CellR cup Q (pt H) 2 2 := by
  have K6 := V.six
  have h1 : pt H < pt (S 1) := V.H_lt (by norm_num) (by omega) (by norm_num)
  rcases V.det with hd | hd
  · have h2 := V.lt_p (j := 1) (i := 0) (by omega) (by norm_num)
    exact Base.corner_two V.ban (V.isSt (by omega)) (V.mem _) V.pQ h1 h2 (V.chord hd _ (V.inP (by omega) (by norm_num)) h1 h2)
  · have h2 := V.lt_Y hd (j := 1) (i := 0) (by omega) (by norm_num)
    exact Base.corner_two V.ban (V.isSt (by omega)) (V.mem _) (V.mem _) h1 h2 ((V.two hd).1.chord _ (V.inP (by omega) (by norm_num)) h1 h2)

/-- "We have D(b,c)≥3 on paths after H." -/
theorem Pict.bc {j : ℕ} (h0 : 0 < j) (hj : j < k.K) : 3 ≤ rk (neg cup) Q (pt (.w j 1)) (pt (.w j 2)) :=
  edge_before V.ban (V.pic.rkO2 hj) V.isH (V.H_lt h0 hj (by norm_num))

theorem b12arc_ok {j : ℕ} (hj : j < k.K) : All (sem cup Q k pt) (k.ctx.b12arc j) := by
  have B := V.ban
  have G := V.gen
  have K6 := V.six
  have hs := V.isSt hj
  have he := V.isEn hj
  unfold Ctx.b12arc
  simp only [all_append]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · clauses B G
    imps
    intro h0
    have h0 : 0 < j := Nat.pos_of_ne_zero h0
    refine ⟨⟨⟨V.isH.two_le B (V.mem _) (V.H_lt h0 hj (by norm_num)), V.bc h0 hj⟩, fun w _ _ h1 h2 => ?_⟩, fun f hf h1 h2 => ?_⟩
    · exact or_iff_not_imp_left.2 fun h => (sg_iff h1 h2).2 (Base.cup_of_low B V.isH (V.mem _) (V.mem _) h1 h2 h)
    · have hf := mem_rg.1 hf
      exact Base.no_21 B V.isH (V.isEn hf.2) (V.mem _) (V.H_lt (by omega) hf.2 (by norm_num)) h2 h1
  · clauses B G
    imps
    intro h
    have hY : IsSt cup Q (pt (S (k.K - 1))) := V.isSt (by omega)
    have hj' : j < k.K - 1 := by omega
    refine ⟨⟨edge_after B (V.pic.rk4 hj) hY (V.lt_Y h.1 hj' (by norm_num)), fun w _ _ h1 h2 => ?_⟩, fun t ht h1 h2 => ?_⟩
    · exact or_iff_not_imp_left.2 fun h => (sg_iff h1 h2).2 (Base.cup_of_low' B hY (V.mem _) (V.mem _) h1 h2 h)
    · exact Base.no_21' B hY (V.isSt (by omega)) (V.mem _) h2 (V.start_lt ht (by omega)) h1
  · clauses B G
    imps
    refine fun i hi hij => ⟨fun h => ?_, fun h => ?_, fun h h1 h2 => ?_, fun h h1 h2 => ?_⟩
    · exact lt_or_gt_of_ne (Base.high_ne B (V.isSt hi) h)
    · exact lt_or_gt_of_ne (Base.high_ne (P := Pᵒᵈ) (cup := rev cup) B.dual (V.isEn hi) h)
    · exact Base.high_turn B h (V.pic.rkO2 hi) h1 ((sg_iff h1 (V.lt hi (by norm_num) (by norm_num))).1 h2)
    · exact Base.high_turn (P := Pᵒᵈ) (cup := rev cup) B.dual h (V.pic.rk4 hi) h1 ((sg_iff (V.lt hi (by norm_num) (by norm_num)) h1).1 h2)

theorem b12_ok : All (sem cup Q k pt) k.ctx.b12 := by
  have B := V.ban
  have G := V.gen
  have K6 := V.six
  unfold Ctx.b12
  simp only [all_append]
  refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
  · rw [all_flatMap]
    exact fun j hj => b12arc_ok V (List.mem_range.1 hj)
  · clauses B G
    exact V.BH
  · clauses B G
    intro hd
    have h1 := V.H_lt (j := 1) (i := 5) (by norm_num) (by omega) (by norm_num)
    have h2 := V.lt_Y hd (j := 1) (i := 5) (by omega) (by norm_num)
    exact Base.corner_two' B (V.isEn (j := 1) (by omega)) (V.mem _) (V.mem _) h1 h2 ((V.two hd).1.chord _ (V.inP (by omega) (by norm_num)) h1 h2)
  · simp only [tr_before, tr_after, all_append, all_flatMap, all_cons, all_nil, good_cons, good_nil, tr_not, tr_lt G, tr_O B G (show 1 ≤ 4 by norm_num),
      tr_R B G (show 1 ≤ 3 by norm_num), tr_I B G (show 1 ≤ 4 by norm_num), tr_W B G (show 1 ≤ 3 by norm_num), or_false, and_true, List.mem_range, imp_or]
    refine fun i _ => ⟨fun j hj => ⟨fun h => ⟨_, Pict.names_w hj (by norm_num), rfl, h⟩, fun h => ⟨_, Pict.names_w hj (by norm_num), rfl, h⟩⟩,
      fun j _ => ⟨fun ⟨l, hl, h1, h2⟩ h3 => ?_, fun ⟨l, hl, h1, h2⟩ h3 => ?_⟩⟩
    · exact edge_before B h3 (G.en l hl h1).1 h2
    · exact edge_after B h3 (G.st l hl h1).1 h2

/-! ### Bit 8192 -/

theorem tr_repX {m : ℕ} : Tr (sem cup Q k pt) (k.ctx.repX m) ↔ ∃ j < k.K, j ≠ m ∧ j ≠ 0 ∧ lab cup Q (pt (S j)) = lab cup Q (pt x) := by
  have h0 : lab cup Q (pt x) ∈ codes := V.labS_mem (by have := V.six; omega)
  unfold Ctx.repX
  simp only [any_flat, any_ite', any_map, sem_both, tr_tag, ex_codes h0, mem_others, and_assoc, ne_eq]

theorem tr_repP {i m : ℕ} (hi : i < k.K) :
    Tr (sem cup Q k pt) (k.ctx.repP i m) ↔ ∃ j < k.K, j ≠ i ∧ j ≠ m ∧ labR cup Q (pt (E j)) = labR cup Q (pt (E i)) := by
  unfold Ctx.repP
  simp only [any_flat, any_ite', any_map, sem_both, tr_tag', ex_codes (V.labE_mem hi), mem_others, and_assoc, ne_eq]

theorem Pict.lb_mem (r : Bool) {j : ℕ} (hj : j < k.K) : lb cup Q r (pt (tip r j)) ∈ codes := by
  cases r
  · exact V.labS_mem hj
  · exact V.labE_mem hj

theorem tr_shared {r : Bool} {m : ℕ} (hm : m < k.K) :
    Tr (sem cup Q k pt) (k.ctx.shared r m) ↔ ∃ j < k.K, j ≠ m ∧ lb cup Q r (pt (tip r j)) = lb cup Q r (pt (tip r m)) := by
  unfold Ctx.shared
  simp only [any_flat, any_map, sem_both, tr_tagb, ex_codes (V.lb_mem r hm), mem_others, and_assoc, ne_eq]

/-- "A removable path": both repetitions survive without path `m`. -/
theorem keep_of {m : ℕ} (h0 : 0 < m) (hm : m < k.K) (h1 : pt (E m) ≠ p) (h2 : Tr (sem cup Q k pt) (k.ctx.repX m))
    (h3 : ∀ i < k.K, i ≠ m → pt (E i) = p → Tr (sem cup Q k pt) (k.ctx.repP i m)) :
    KeepS cup Q (fun (j : Fin k.K) (i : Fin 6) => pt (.w j i)) (pt x) ⟨m, hm⟩ ∧ KeepE cup Q (fun (j : Fin k.K) (i : Fin 6) => pt (.w j i)) p ⟨m, hm⟩ := by
  constructor
  · obtain ⟨j, hj, hne, hj0, e⟩ := (tr_repX V).1 h2
    exact ⟨(V.start_lt h0 hm).ne', ⟨j, hj⟩, fun e => hne (Fin.mk.inj_iff.1 e), (V.start_lt (Nat.pos_of_ne_zero hj0) hj).ne', e⟩
  · obtain ⟨i, hi, hp⟩ := V.p_end
    have him : i ≠ m := fun e => h1 (e ▸ hp)
    obtain ⟨j, hj, hji, hne, e⟩ := (tr_repP V hi).1 (h3 i hi him hp)
    exact ⟨h1, ⟨j, hj⟩, fun e => hne (Fin.mk.inj_iff.1 e), fun e => V.end_ne hj hi hji (e.trans hp.symm), e.trans (by rw [hp])⟩

theorem sharedS_iff {m : ℕ} (hm : m < k.K) : Tr (sem cup Q k pt) (k.ctx.shared false m) ↔
    SharedS cup Q (fun (j : Fin k.K) (i : Fin 6) => pt (.w j i)) ⟨m, hm⟩ := by
  rw [tr_shared V hm]
  exact ⟨fun ⟨j, hj, hne, e⟩ => ⟨⟨j, hj⟩, fun e => hne (Fin.mk.inj_iff.1 e), e⟩, fun ⟨j, hne, e⟩ => ⟨j, j.2, fun e => hne (Fin.ext e), e⟩⟩

theorem sharedE_iff {m : ℕ} (hm : m < k.K) : Tr (sem cup Q k pt) (k.ctx.shared true m) ↔
    SharedE cup Q (fun (j : Fin k.K) (i : Fin 6) => pt (.w j i)) ⟨m, hm⟩ := by
  rw [tr_shared V hm]
  exact ⟨fun ⟨j, hj, hne, e⟩ => ⟨⟨j, hj⟩, fun e => hne (Fin.mk.inj_iff.1 e), e⟩, fun ⟨j, hne, e⟩ => ⟨j, j.2, fun e => hne (Fin.ext e), e⟩⟩

omit V in
/-- The predecessor rule of the configurations. -/
structure PredH (cup : P → P → P → Prop) [∀ a b c, Decidable (cup a b c)] (Q : Finset P) (k : Key) (pt : Nm → P) (p : P) : Prop where
  pred : 8 ≤ k.K → ∀ m (hm : m < k.K), 0 < m → k.ctx.guarded m = false → KeepS cup Q (fun (j : Fin k.K) (i : Fin 6) => pt (.w j i)) (pt x) ⟨m, hm⟩ →
    KeepE cup Q (fun (j : Fin k.K) (i : Fin 6) => pt (.w j i)) p ⟨m, hm⟩ → SharedS cup Q (fun (j : Fin k.K) (i : Fin 6) => pt (.w j i)) ⟨m, hm⟩ ∧
      SharedE cup Q (fun (j : Fin k.K) (i : Fin 6) => pt (.w j i)) ⟨m, hm⟩
  pred7 : k.K = 7 → ∀ m (hm : m < k.K), KeepS cup Q (fun (j : Fin k.K) (i : Fin 6) => pt (.w j i)) (pt x) ⟨m, hm⟩ →
    KeepE cup Q (fun (j : Fin k.K) (i : Fin 6) => pt (.w j i)) p ⟨m, hm⟩ → (SharedS cup Q (fun (j : Fin k.K) (i : Fin 6) => pt (.w j i)) ⟨m, hm⟩ ↔
      SharedE cup Q (fun (j : Fin k.K) (i : Fin 6) => pt (.w j i)) ⟨m, hm⟩)

theorem b13_ok (R : PredH cup Q k pt p) (h7 : 7 ≤ k.K) : All (sem cup Q k pt) k.ctx.b13 := by
  unfold Ctx.b13 Ctx.predC
  simp only [all_flatMap, all_ite', all_append, all_cons, all_nil, and_true]
  intro m hm hg
  have hm := mem_rg.1 hm
  have hmK : m < k.K := hm.2
  refine ⟨⟨⟨⟨def_ok _, fun i _ => def_ok _⟩, def_ok _⟩, def_ok _⟩, ?_⟩
  have key : (∃ l ∈ [last m, (k.ctx.repX m).not] ++ (k.ctx.others m).map fun i => both (last i) (k.ctx.repP i m).not, Tr (sem cup Q k pt) l) ∨
      KeepS cup Q (fun (j : Fin k.K) (i : Fin 6) => pt (.w j i)) (pt x) ⟨m, hmK⟩ ∧ KeepE cup Q (fun (j : Fin k.K) (i : Fin 6) => pt (.w j i)) p ⟨m, hmK⟩ := by
    refine or_iff_not_imp_left.2 fun h => ?_
    push Not at h
    refine keep_of V (by omega) hmK (fun e => ?_) ?_ fun i hi hne hp => ?_
    · exact h (last m) (by simp) ((V.last_iff hmK).2 e)
    · by_contra h1
      exact h (k.ctx.repX m).not (by simp) (tr_not.2 h1)
    · by_contra h1
      exact h (both (last i) (k.ctx.repP i m).not) (List.mem_append_right _ (List.mem_map.2 ⟨i, mem_others.2 ⟨hi, hne⟩, rfl⟩))
        (sem_both.2 ⟨(V.last_iff hi).2 hp, tr_not.2 h1⟩)
  rcases key with ⟨l, hl, ht⟩ | ⟨h1, h2⟩
  · exact ⟨⟨l, List.mem_append_left _ (List.mem_append_left _ hl), ht⟩, ⟨l, List.mem_append_left _ (List.mem_append_left _ hl), ht⟩⟩
  · change Good _ (_ ++ (if k.K = 7 then _ else _)) ∧ Good _ (_ ++ (if k.K = 7 then _ else _))
    split_ifs with h
    · have := R.pred7 h m hmK h1 h2
      rw [← sharedS_iff V hmK, ← sharedE_iff V hmK] at this
      simp only [good_append, good_cons, good_nil, tr_not, or_false]
      tauto
    · have := R.pred (by omega) m hmK (by omega) (by simpa using hg) h1 h2
      rw [← sharedS_iff V hmK, ← sharedE_iff V hmK] at this
      simp only [good_append, good_cons, good_nil, tr_not, or_false]
      tauto

end Heptagon.Cover21.Isolated
