/-
Copyright (c) 2026 Wilhelm Klopp. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AI systems (Claude, by Anthropic), directed by Wilhelm Klopp
-/
module

public import Heptagon.Cover21.PairGen
public import Heptagon.Cover21.IsoRank

/-!
# ordered.py: four ordered six-cups with one start label and one end label

After "Twenty-one points meet every six-cup, and ES(7) at most 66" (hexagonmath.org/2612.07818); check/details/two.md, "Finite exclusion".

The ledger has one row, `ordered 0 36 0 263`: no corner, witnesses at the third start and the second end, all six labels, modes 1, 2, 4 and 256. Names: `w j i` is
the program's point `6 j + i`; `ex 0`, `ex 1` are the program's `12x`, `11x`. The program's variable `q` for the start label `t` is `tag false (w 0 0) t`, for the end label `tag true (w 0 5) t`.

`pairFormula`, `noPair_of_unsat`: the field `pair` of `Rows`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.constructorNameAsVariable false

@[expose] public section

open Finset

namespace Heptagon.Cover21.Py

open Heptagon.Cnf
open Base (Nm Tab Frame isF col)
open Isolated (V L Clause up sig pin tag six6 span4 path4 path5 cl S E)

/-! ### The formula -/

/-- The names and the known comparisons: "The 24 prescribed names are strictly ordered." The witness `ex 0` is before the third start, `ex 1` after the second end. -/
def pairFrame : Frame where
  K := 4
  names := Frame.pathNames 4 true ++ [.ex 0, .ex 1]
  st := fun
    | .w _ 0 => true
    | _ => false
  en := fun
    | .w _ 5 => true
    | _ => false
  forced := ((List.range 4).flatMap fun j => (List.range 5).map fun i => (.w j i, .w j (i + 1))) ++
    ((List.range 3).map fun j => (.w j 5, .w (j + 1) 0)) ++ [(.ex 0, .w 2 0), (.w 1 5, .ex 1)]

/-- The clauses besides the general ones. -/
def pairOwn (c : Tab) : List Clause :=
  ((List.range 4).flatMap fun j => cupsC (.w j)) ++ hitsC ((List.range 4).map S) ((List.range 4).map E) ++
  ((List.range 4).flatMap fun i => (List.range 4).flatMap fun j => if i < j then [[inc c true (S i) (S j) 3], [out c true (E i) (E j) 3]] else []) ++
  labC false (S 0) ((List.range 3).map fun j => S (j + 1)) Base.six ++ labC true (E 0) ((List.range 3).map fun j => E (j + 1)) Base.six ++
  Base.six.flatMap fun t =>
    [[(tag false (S 0) t).not, inc c false (.ex 0) (S 2) t.2], [(tag false (S 0) t).not, inc c true (.ex 0) (S 2) 2],
      [(tag true (E 0) t).not, out c false (E 1) (.ex 1) t.2], [(tag true (E 0) t).not, out c true (E 1) (.ex 1) 2]]

/-- **The formula of the row `ordered 0 36 0 263`.** -/
def pairFormula : List Clause := pairOwn pairFrame.tab ++ gen pairFrame.tab

/-! ### The groups hold -/

open FourCap
open Cover22 hiding Nm Tab isF col Tr Good All tr_not tr_pos tr_neg good_nil good_cons good_map all_nil all_cons all_append all_flatMap all_map all_ite all_ite'
  not_unsat Gen val tr_lt tr_inc tr_out tr_tag tr_sg tr_col L Clause
open Base (Tr Good All tr_not tr_pos tr_neg good_nil good_cons good_map all_nil all_cons all_append all_flatMap all_map all_ite all_ite'
  not_unsat Gen Pic good_append)

variable {P : Type*} [LinearOrder P] {cup : P → P → P → Prop} [∀ a b c, Decidable (cup a b c)] {Q : Finset P} {F : Frame} {pt : Nm → P}

theorem cups_ok {r : ℕ → Nm} (h : Six cup Q fun i : Fin 6 => pt (r i)) : All (sem cup Q F pt) (cupsC r) := by
  unfold cupsC
  simp only [all_flatMap, all_ite, all_cons, all_nil, good_cons, good_nil, tr_sig, or_false, and_true, List.mem_range]
  exact fun a ha b hb hab d hd hbd => h.sgn (i := ⟨a, ha⟩) (j := ⟨b, hb⟩) (k := ⟨d, hd⟩) hab hbd

theorem hits_ok (B : Ban cup Q) {S E : List Nm} (hS : ∀ i ∈ S, IsSt cup Q (pt i) ∧ 1 ≤ sec cup Q (pt i))
    (hE : ∀ i ∈ E, IsEn cup Q (pt i) ∧ 1 ≤ (labR cup Q (pt i)).2) : All (sem cup Q F pt) (hitsC S E) := by
  unfold hitsC
  simp only [all_append, all_map, good_cons, good_nil, tr_not, tr_pin B, tr_pin' B, or_false]
  exact ⟨⟨⟨fun i hi => (young_st B (hS i hi).1 (hS i hi).2).1 1, fun i hi => (young_en B (hE i hi).1 (hE i hi).2).1 1⟩,
    fun i hi => (young_en B (hE i hi).1 (hE i hi).2).2.2⟩, fun i hi => (young_st B (hS i hi).1 (hS i hi).2).2.2⟩

/-- "Labels are exact column heights." -/
theorem lab_ok (B : Ban cup Q) {r : Bool} {v : Nm} {l : List Nm} {T : List (ℕ × ℕ)} (hl : ∀ w ∈ l, lb cup Q r (pt w) = lb cup Q r (pt v))
    (hv : lb cup Q r (pt v) ∈ T) (hT : ∀ t ∈ T, t ∈ Base.six) : All (sem cup Q F pt) (labC r v l T) := by
  unfold labC
  simp only [all_cons, all_flatMap, all_nil, good_map, good_cons, good_nil, tr_not, tr_pinb B, tr_tagb, or_false, and_true]
  refine ⟨⟨_, hv, rfl⟩, fun t ht w hw => ?_⟩
  have hw : lb cup Q r (pt w) = lb cup Q r (pt v) := by
    rcases List.mem_cons.1 hw with rfl | hw
    · rfl
    · exact hl w hw
  have key : lb cup Q r (pt w) = t → cel cup Q r (pt w) 1 t.1 ∧ ¬ cel cup Q r (pt w) 1 (t.1 + 1) ∧ cel cup Q r (pt w) 2 t.2 ∧ ¬ cel cup Q r (pt w) 2 (t.2 + 1) := by
    cases r
    · exact (tag_iff (Base.mem_six (hT t ht)).1 (Base.mem_six (hT t ht)).2).1
    · exact (tagR_iff (Base.mem_six (hT t ht)).1 (Base.mem_six (hT t ht)).2).1
  rw [hw] at key
  tauto

/-- "Equal labels at distinct points have positive second digit." -/
theorem pos_of_eq (B : Ban cup Q) {s t : P} (hs : s ∈ Q) (ht : t ∈ Q) (hst : s < t) (h : lab cup Q s = lab cup Q t) : 1 ≤ sec cup Q t := by
  have h1 := three_le_rk_of_lab B.rule hs ht hst h
  have h2 : 1 ≤ rk (neg cup) Q s t := one_le_rk (c := neg cup) hs ht hst
  exact h2.trans (le_sec (c := cup) (Q := Q) (z := s) (x := t) hs (by omega))

/-! ### The picture -/

/-- The paths `r` and the further names `e`; names that do not occur are placed at `p`. -/
def put {K : ℕ} (r : Fin K → Fin 6 → P) (p : P) (e : ℕ → P) : Nm → P
  | .w j i => if h : j < K ∧ i < 6 then r ⟨j, h.1⟩ ⟨i, h.2⟩ else p
  | .ex n => e n
  | _ => p

theorem put_w {K : ℕ} (r : Fin K → Fin 6 → P) (p : P) (e : ℕ → P) {j i : ℕ} (hj : j < K) (hi : i < 6) :
    put r p e (.w j i) = r ⟨j, hj⟩ ⟨i, hi⟩ := dite_eq_left ⟨hj, hi⟩

theorem put_path {K : ℕ} (r : Fin K → Fin 6 → P) (p : P) (e : ℕ → P) {j : ℕ} (hj : j < K) :
    (fun i : Fin 6 => put r p e (.w j i)) = r ⟨j, hj⟩ := funext fun i => put_w r p e hj i.2

theorem put_mem {S : Finset P} {K : ℕ} {r : Fin K → Fin 6 → P} {p : P} {e : ℕ → P} (h1 : ∀ j i, r j i ∈ S) (h2 : p ∈ S) (h3 : ∀ n, e n ∈ S) (n : Nm) :
    put r p e n ∈ S := by
  cases n with
  | w j i =>
    by_cases h : j < K ∧ i < 6
    · rw [put_w r p e h.1 h.2]
      exact h1 _ _
    · rw [show put r p e (.w j i) = p from dite_eq_right h]
      exact h2
  | p => exact h2
  | old h i => exact h2
  | ex n => exact h3 n

theorem mem_pathNames {K : ℕ} {i : Nm} (h : i ∈ Frame.pathNames K true) : ∃ j < K, ∃ a < 6, i = .w j a := by
  simp only [Frame.pathNames, List.mem_flatMap, List.mem_range, List.mem_map, ite_true] at h
  obtain ⟨j, hj, a, ha, rfl⟩ := h
  refine ⟨j, hj, a, ?_, rfl⟩
  simp at ha
  omega

/-- A six-cup of the picture with a positive second digit at both ends of its class. -/
theorem lab_six (B : Ban cup Q) {x : P} (h : IsSt cup Q x) (hs : 1 ≤ sec cup Q x) : lab cup Q x ∈ Base.six := lab_mem_six B h hs

theorem labR_six (B : Ban cup Q) {x : P} (h : IsEn cup Q x) (hs : 1 ≤ (labR cup Q x).2) : labR cup Q x ∈ Base.six := labR_mem_six B h hs

/-- **The configuration satisfies all clauses.** -/
theorem pair_sound (A : Ambient cup Q) (C : ConfPair cup Q) : ∃ v, All v pairFormula := by
  have B := A.ban
  have h6 : ∀ j, Six cup Q (C.c j) := fun j => ⟨C.mem j, C.mono j, C.isCup j⟩
  have hm : ∀ {j} {a b : Fin 6}, a < b → C.c j a < C.c j b := fun h => C.mono _ h
  have hS : ∀ i j, i < j → C.c i 0 < C.c j 0 := fun i j hij => (hm (by decide)).trans (C.sep i j hij)
  have hE : ∀ i j, i < j → C.c i 5 < C.c j 5 := fun i j hij => (C.sep i j hij).trans (hm (by decide))
  have pS : ∀ j, IsSt cup Q (C.c j 0) ∧ 1 ≤ sec cup Q (C.c j 0) := fun j => ⟨(h6 j).isSt B.rule, by
    have h1 := pos_of_eq B (C.mem 0 0) (C.mem 1 0) (hS 0 1 (by decide)) (C.labS 0 1)
    have h2 : sec cup Q (C.c j 0) = sec cup Q (C.c 1 0) := congrArg Prod.snd (C.labS j 1)
    omega⟩
  have pE : ∀ j, IsEn cup Q (C.c j 5) ∧ 1 ≤ (labR cup Q (C.c j 5)).2 := fun j => ⟨(h6 j).isEn B.rule, by
    have h1 : 1 ≤ (labR cup Q (C.c 0 5)).2 :=
      pos_of_eq (P := Pᵒᵈ) (cup := rev cup) B.dual (C.mem 1 5) (C.mem 0 5) (hE 0 1 (by decide)) (C.labE 1 0)
    rw [C.labE j 0]
    exact h1⟩
  -- "an actual mixed witness x<12 with I(x,12)≥2 and D(x,12)=A, and y>11 with O(11,y)≥2 and W(11,y)=B"
  obtain ⟨u, hu, hu1, hu2⟩ := sec_spec (c := cup) (Q := Q) (x := C.c 2 0) (pS 2).2
  obtain ⟨v, hv, hv1, hv2⟩ := sec_spec (P := Pᵒᵈ) (c := rev cup) (Q := Q) (x := C.c 1 5) (pE 1).2
  have hv1 : 2 ≤ rkO cup Q (C.c 1 5) v := hv1
  have hv2 : rkE cup Q (C.c 1 5) v = (labR cup Q (C.c 1 5)).2 := hv2
  have hu3 := (rk_mem (c := cup) (Q := Q) (x := u) (y := C.c 2 0) (by omega)).2.2
  have hv3 := (rkO_mem (cup := cup) (Q := Q) (x := C.c 1 5) (y := v) (by omega)).2.2
  let e : ℕ → P := fun n => if n = 0 then u else v
  let pt := put C.c u e
  have hw : ∀ {j i : ℕ} (hj : j < 4) (hi : i < 6), pt (.w j i) = C.c ⟨j, hj⟩ ⟨i, hi⟩ := put_w _ _ _
  have G : Gen cup Q pairFrame pt := by
    refine ⟨put_mem C.mem hu fun n => ?_, fun d hd => ?_, fun i hi h => ?_, fun i hi h => ?_⟩
    · by_cases hn : n = 0
      · rw [show e n = u from ite_eq_left hn]
        exact hu
      · rw [show e n = v from ite_eq_right hn]
        exact hv
    · simp only [pairFrame, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_range, List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with (⟨j, hj, i, hi, rfl⟩ | ⟨j, hj, rfl⟩) | rfl | rfl
      · change pt (.w j i) < pt (.w j (i + 1))
        rw [hw hj (by omega), hw hj (by omega)]
        exact hm (Fin.lt_def.2 (Nat.lt_succ_self i))
      · change pt (.w j 5) < pt (.w (j + 1) 0)
        rw [hw (by omega) (by norm_num), hw (by omega) (by norm_num)]
        exact C.sep _ _ (Fin.lt_def.2 (Nat.lt_succ_self j))
      · exact hu3
      · exact hv3
    · rcases List.mem_append.1 hi with hi | hi
      · obtain ⟨j, hj, a, ha, rfl⟩ := mem_pathNames hi
        have e : a = 0 := by
          by_contra hne
          obtain ⟨a', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hne
          exact absurd h (by simp [pairFrame])
        subst e
        rw [hw hj ha]
        exact pS _
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
        rcases hi with rfl | rfl <;> exact absurd h (by simp [pairFrame])
    · rcases List.mem_append.1 hi with hi | hi
      · obtain ⟨j, hj, a, ha, rfl⟩ := mem_pathNames hi
        have e : a = 5 := by
          by_contra hne
          have : pairFrame.en (.w j a) = false := by
            interval_cases a <;> first | rfl | exact absurd rfl hne
          rw [this] at h
          exact absurd h (by simp)
        subst e
        rw [hw hj ha]
        exact pE _
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
        rcases hi with rfl | rfl <;> exact absurd h (by simp [pairFrame])
  refine ⟨sem cup Q pairFrame pt, ?_⟩
  have wS : ∀ {j : ℕ} (hj : j < 4), pt (S j) = C.c ⟨j, hj⟩ 0 := fun hj => hw hj (by norm_num)
  have wE : ∀ {j : ℕ} (hj : j < 4), pt (E j) = C.c ⟨j, hj⟩ 5 := fun hj => hw hj (by norm_num)
  have e0 : pt (.ex 0) = u := rfl
  have e1 : pt (.ex 1) = v := rfl
  unfold pairFormula pairOwn
  rw [all_append]
  refine ⟨?_, gen_ok A G⟩
  simp only [all_append]
  refine ⟨⟨⟨⟨⟨?_, hits_ok B ?_ ?_⟩, ?_⟩, lab_ok B ?_ ?_ fun _ h => h⟩, lab_ok B ?_ ?_ fun _ h => h⟩, ?_⟩
  · rw [all_flatMap]
    intro j hj
    refine cups_ok ?_
    rw [put_path _ _ _ (List.mem_range.1 hj)]
    exact h6 _
  · intro i hi
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hi
    rw [wS (List.mem_range.1 hj)]
    exact pS _
  · intro i hi
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hi
    rw [wE (List.mem_range.1 hj)]
    exact pE _
  · clausesT B G
    intro i hi j hj hij
    rw [wS hi, wS hj, wE hi, wE hj]
    exact ⟨three_le_rk_of_lab B.rule (C.mem _ _) (C.mem _ _) (hS _ _ (Fin.lt_def.2 hij)) (C.labS _ _),
      three_le_rkO_of_labR B.rule (C.mem _ _) (C.mem _ _) (hE _ _ (Fin.lt_def.2 hij)) (C.labE _ _)⟩
  · intro i hi
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hi
    have hj := List.mem_range.1 hj
    rw [wS (show j + 1 < 4 by omega), wS (show 0 < 4 by norm_num)]
    exact C.labS _ _
  · rw [wS (show 0 < 4 by norm_num)]
    exact lab_six B (pS 0).1 (pS 0).2
  · intro i hi
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hi
    have hj := List.mem_range.1 hj
    rw [wE (show j + 1 < 4 by omega), wE (show 0 < 4 by norm_num)]
    exact C.labE _ _
  · rw [wE (show 0 < 4 by norm_num)]
    exact labR_six B (pE 0).1 (pE 0).2
  · rw [all_flatMap]
    intro t ht
    have h2 := (Base.mem_six ht).2
    simp only [all_cons, all_nil, good_cons, good_nil, tr_not, tr_tag, tr_tag', tr_I B G (show 1 ≤ 2 by norm_num), tr_O B G (show 1 ≤ 2 by norm_num),
      tr_R B G h2, tr_W B G h2, or_false, and_true, Isolated.imp_or]
    rw [wS (show 0 < 4 by norm_num), wS (show 2 < 4 by norm_num), wE (show 0 < 4 by norm_num), wE (show 1 < 4 by norm_num), e0, e1]
    refine ⟨fun h => ?_, fun _ => hu1, fun h => ?_, fun _ => hv1⟩
    · have h3 : (lab cup Q (C.c 2 0)).2 = t.2 := by
        rw [C.labS 2 0]
        exact congrArg Prod.snd h
      exact le_of_eq (h3.symm.trans hu2.symm)
    · have h3 : (labR cup Q (C.c 1 5)).2 = t.2 := by
        rw [C.labE 1 0]
        exact congrArg Prod.snd h
      exact le_of_eq (h3.symm.trans hv2.symm)

end Heptagon.Cover21.Py

namespace Heptagon.Cover21

/-- **The row `ordered`.** -/
theorem noPair_of_unsat (h : Cnf.Unsat Py.pairFormula) : NoPair := by
  intro P _ _ cup _ Q A C
  obtain ⟨v, hv⟩ := Py.pair_sound A C
  exact Base.not_unsat hv h

end Heptagon.Cover21
