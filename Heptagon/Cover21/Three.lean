/-
Copyright (c) 2026 Wilhelm Klopp. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AI systems (Claude, by Anthropic), directed by Wilhelm Klopp
-/
module

public import Heptagon.Cover21.Pair
public import Heptagon.Cover21.BaseFacts

/-!
# special3.py: three role labels, an upper corner with cups on one side only

After "Twenty-one points meet every six-cup, and ES(7) at most 66" (hexagonmath.org/2612.07818); check/details/three.md, "Cases 1 to 4" and "Finite checks".

The four rows are `special3 k 0 199495`, k = 1, …, 4: no witnesses; modes 1, 2, 4 (general part), 64 (distinct end labels), 256 (diagrams), 512 (overlaps), 2048
(angular paths that may touch), 65536 and 131072 (labels). `w j i` is the program's point `6 j + i`: paths 0, 1, 2 are the program's A, paths 3, 4 the program's B. The labels are named by the
points `w 0 0` (all starts), `w 0 5` (ends of A), `w 3 5` (ends of B).

`threeFormula k`, `threeRows_of_unsat`: the field `three` of `Rows`.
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

/-- The name of the upper vertex `H`. -/
def hNm (k : Fin 4) : Nm := match k with
  | 0 => .w 0 5
  | 1 => .w 3 5
  | 2 => .w 2 0
  | 3 => .w 4 0

/-- at `H` end the paths `A₀` and `B₀`, and at `H` start the paths `A₂` and `B₁`, the other paths on the other side. -/
def hForced (k : Fin 4) : List (Nm × Nm) := match k with
  | 0 => [1, 2, 3, 4].map fun j => (.w 0 5, S j)
  | 1 => [0, 1, 2, 4].map fun j => (.w 3 5, S j)
  | 2 => [0, 1, 3, 4].map fun j => (E j, .w 2 0)
  | 3 => [0, 1, 2, 3].map fun j => (E j, .w 4 0)

/-- Consecutive paths of one class. -/
def next : List (ℕ × ℕ) := [(0, 1), (1, 2), (3, 4)]

def threeFrame (k : Fin 4) : Frame where
  K := 5
  names := Frame.pathNames 5 true
  st := fun
    | .w _ 0 => true
    | _ => false
  en := fun
    | .w _ 5 => true
    | _ => false
  forced := ((List.range 5).flatMap fun j => (List.range 5).map fun i => (.w j i, .w j (i + 1))) ++
    (next.flatMap fun e => [(.w e.1 4, .w e.2 0), (.w e.1 5, .w e.2 1)]) ++ hForced k

/-- "neither label can be 21", "different from 11" -/
def four4 : List (ℕ × ℕ) := [(2, 2), (3, 1), (3, 2), (3, 3)]
def five5 : List (ℕ × ℕ) := [(2, 1), (2, 2), (3, 1), (3, 2), (3, 3)]

/-- Two paths of different classes. -/
def apart (i j : ℕ) : Bool := decide (i < 3) != decide (j < 3)

/-- The clauses for two paths of different classes. -/
def crossC (c : Tab) (i j : ℕ) : List Clause :=
  (if i < j then [[lt c (S i) (S j), lt c (S j) (S i)], [lt c (E i) (E j), lt c (E j) (E i)]] ++ [1, 2, 3, 4].map fun t =>
    [lt c (.w i t) (.w j t), lt c (.w j t) (.w i t), (sig (.w i (t - 1)) (.w i t) (.w j (t + 1))).not, (sig (.w j (t - 1)) (.w j t) (.w i (t + 1))).not] else []) ++
  [[(lt c (S i) (S j)).not, (lt c (S j) (E i)).not, (out c true (E i) (E j) 3).not],
    [(lt c (S i) (S j)).not, (lt c (S j) (E i)).not, (out c true (E j) (E i) 3).not]]

/-- The clauses besides the general ones. -/
def threeOwn (c : Tab) (k : Fin 4) : List Clause :=
  ((List.range 5).flatMap fun j => cupsC (.w j)) ++ hitsC ((List.range 5).map S) ((List.range 5).map E) ++
  (c.F.names.flatMap fun i => c.F.names.flatMap fun j => if kn c i (hNm k) = true ∧ kn c (hNm k) j = true then [[(sig i (hNm k) j).not]] else []) ++
  ((List.range 5).flatMap fun i => (List.range 5).flatMap fun j => if i = j then [] else [[(lt c (S i) (S j)).not, inc c true (S i) (S j) 3]]) ++
  ([(0, 1), (0, 2), (1, 2), (3, 4)].map fun e => [out c true (E e.1) (E e.2) 3]) ++
  (next.map fun e => [(lt c (S e.2) (E e.1)).not]) ++
  ((List.range 5).flatMap fun i => (List.range 5).flatMap fun j => if apart i j = true then crossC c i j else []) ++
  labC false (S 0) [S 1, S 2, S 3, S 4] four4 ++ labC true (E 0) [E 1, E 2] four4 ++ labC true (E 3) [E 4] five5 ++
  four4.map fun t => [(tag true (E 0) t).not, (tag true (E 3) t).not]

/-- **The formula of the row `special3 (k+1) 0 199495`.** -/
def threeFormula (k : Fin 4) : List Clause := threeOwn (threeFrame k).tab k ++ gen (threeFrame k).tab

/-! ### The picture -/

open FourCap
open Cover22 hiding Nm Tab isF col Tr Good All tr_not tr_pos tr_neg good_nil good_cons good_map all_nil all_cons all_append all_flatMap all_map all_ite all_ite'
  not_unsat Gen val tr_lt tr_inc tr_out tr_tag tr_sg tr_col L Clause
open Base (Tr Good All tr_not tr_pos tr_neg good_nil good_cons good_map all_nil all_cons all_append all_flatMap all_map all_ite all_ite'
  not_unsat Gen Pic good_append)

variable {P : Type*} [LinearOrder P] {cup : P → P → P → Prop} [∀ a b c, Decidable (cup a b c)] {Q : Finset P}

/-- The five paths in one list. -/
abbrev paths {k : Fin 4} (C : ConfThree cup Q k) : Fin 5 → Fin 6 → P := Fin.append C.a C.b

section
variable {k : Fin 4} (C : ConfThree cup Q k)

/-- "Consecutive paths in that order are entirely separated except that an end may equal the next start." -/
theorem sep5 {i j : ℕ} (hi : i < 5) (hj : j < 5) (hij : i < j) (h : apart i j = false) : paths C ⟨i, hi⟩ 5 ≤ paths C ⟨j, hj⟩ 0 := by
  interval_cases j <;> interval_cases i <;> first
    | exact absurd h (by decide)
    | exact C.sepA 0 1 (by decide)
    | exact C.sepA 0 2 (by decide)
    | exact C.sepA 1 2 (by decide)
    | exact C.sepB 0 1 (by decide)

theorem labE5 {i j : ℕ} (hi : i < 5) (hj : j < 5) (h : apart i j = false) : labR cup Q (paths C ⟨i, hi⟩ 5) = labR cup Q (paths C ⟨j, hj⟩ 5) := by
  have ha := fun i j => (C.labA i).trans (C.labA j).symm
  have hb := fun i j => (C.labB i).trans (C.labB j).symm
  rcases lt_or_ge i 3 with h1 | h1 <;> rcases lt_or_ge j 3 with h2 | h2
  · have e1 : paths C ⟨i, hi⟩ = C.a ⟨i, h1⟩ := by interval_cases i <;> rfl
    have e2 : paths C ⟨j, hj⟩ = C.a ⟨j, h2⟩ := by interval_cases j <;> rfl
    rw [e1, e2]
    exact ha _ _
  · simp [apart, h1, not_lt.2 h2] at h
  · simp [apart, h2, not_lt.2 h1] at h
  · have e1 : paths C ⟨i, hi⟩ = C.b ⟨i - 3, by omega⟩ := by interval_cases i <;> rfl
    have e2 : paths C ⟨j, hj⟩ = C.b ⟨j - 3, by omega⟩ := by interval_cases j <;> rfl
    rw [e1, e2]
    exact hb _ _

/-- The corner at its name, and the sides of the paths. -/
theorem corner5 {pt : Nm → P} (hw : ∀ {j i : ℕ} (hj : j < 5) (hi : i < 6), pt (.w j i) = paths C ⟨j, hj⟩ ⟨i, hi⟩) :
    pt (hNm k) = C.H ∧ ∀ e ∈ hForced k, pt e.1 < pt e.2 := by
  have g : ∀ {j : ℕ} (_ : j < 5), pt (S j) = pt (.w j 0) ∧ pt (E j) = pt (.w j 5) := fun _ => ⟨rfl, rfl⟩
  obtain ⟨k, hk⟩ := k
  interval_cases k
  · obtain ⟨h1, h2, h3⟩ := C.pos
    have e : pt (.w 0 5) = C.H := by rw [hw (show 0 < 5 by norm_num) (show 5 < 6 by norm_num)]; exact h1
    refine ⟨e, fun d hd => ?_⟩
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hd
    change pt (.w 0 5) < pt (.w j 0)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl | rfl | rfl <;> rw [e, hw (by norm_num) (by norm_num)]
    · exact h2 1 (by decide) 0
    · exact h2 2 (by decide) 0
    · exact h3 0 0
    · exact h3 1 0
  · obtain ⟨h1, h2, h3⟩ := C.pos
    have e : pt (.w 3 5) = C.H := by rw [hw (show 3 < 5 by norm_num) (show 5 < 6 by norm_num)]; exact h1
    refine ⟨e, fun d hd => ?_⟩
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hd
    change pt (.w 3 5) < pt (.w j 0)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl | rfl | rfl <;> rw [e, hw (by norm_num) (by norm_num)]
    · exact h2 0 0
    · exact h2 1 0
    · exact h2 2 0
    · exact h3 1 (by decide) 0
  · obtain ⟨h1, h2, h3⟩ := C.pos
    have e : pt (.w 2 0) = C.H := by rw [hw (show 2 < 5 by norm_num) (show 0 < 6 by norm_num)]; exact h1
    refine ⟨e, fun d hd => ?_⟩
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hd
    change pt (.w j 5) < pt (.w 2 0)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl | rfl | rfl <;> rw [e, hw (by norm_num) (by norm_num)]
    · exact h2 0 (by decide) 5
    · exact h2 1 (by decide) 5
    · exact h3 0 5
    · exact h3 1 5
  · obtain ⟨h1, h2, h3⟩ := C.pos
    have e : pt (.w 4 0) = C.H := by rw [hw (show 4 < 5 by norm_num) (show 0 < 6 by norm_num)]; exact h1
    refine ⟨e, fun d hd => ?_⟩
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hd
    change pt (.w j 5) < pt (.w 4 0)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl | rfl | rfl <;> rw [e, hw (by norm_num) (by norm_num)]
    · exact h2 0 5
    · exact h2 1 5
    · exact h2 2 5
    · exact h3 0 (by decide) 5

end

/-- The labels that remain: "neither label can be 21", "different from 11". -/
theorem mem_four4 {l : ℕ × ℕ} (h : l ∈ Base.six) (h1 : l ≠ (1, 1)) (h2 : l ≠ (2, 1)) : l ∈ four4 := by
  simp only [Base.six, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact absurd rfl h1 | exact absurd rfl h2 | decide

theorem mem_five5 {l : ℕ × ℕ} (h : l ∈ Base.six) (h1 : l ≠ (1, 1)) : l ∈ five5 := by
  simp only [Base.six, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact absurd rfl h1 | decide

/-- **The configuration satisfies all clauses.** -/
theorem three_sound (A : Ambient cup Q) {k : Fin 4} (C : ConfThree cup Q k) : ∃ v, All v (threeFormula k) := by
  have B := A.ban
  have hQ : pts C.F ⊆ Q := Side.pts_sub C.six
  let r := paths C
  have h6 : ∀ j, Six cup Q (r j) := fun j => (C.ang.six j).six hQ
  have hm : ∀ j i, r j i ∈ pts C.F := fun j i => (C.ang.six j).live i
  have pS : ∀ j, IsSt cup Q (r j 0) ∧ 1 ≤ sec cup Q (r j 0) := fun j => stuck_st B C.six C.stuck (C.ang.six j).start
  have pE : ∀ j, IsEn cup Q (r j 5) ∧ 1 ≤ (labR cup Q (r j 5)).2 := fun j => stuck_en B C.six C.stuck (C.ang.six j).last
  let pt := put r C.H fun _ => C.H
  have hw : ∀ {j i : ℕ} (hj : j < 5) (hi : i < 6), pt (.w j i) = r ⟨j, hj⟩ ⟨i, hi⟩ := put_w _ _ _
  have hl : ∀ i, pt i ∈ pts C.F := put_mem hm C.live fun _ => C.live
  have lt6 : ∀ {j a b : ℕ} (_ : j < 5) (_ : a < b) (_ : b < 6), pt (.w j a) < pt (.w j b) := fun hj hab hb => by
    rw [hw hj (hab.trans hb), hw hj hb]
    exact (h6 _).mono (Fin.lt_def.2 hab)
  have wS : ∀ {j : ℕ} (hj : j < 5), pt (S j) = r ⟨j, hj⟩ 0 := fun hj => hw hj (by norm_num)
  have wE : ∀ {j : ℕ} (hj : j < 5), pt (E j) = r ⟨j, hj⟩ 5 := fun hj => hw hj (by norm_num)
  have sep : ∀ {i j : ℕ}, i < j → j < 5 → apart i j = false → pt (E i) ≤ pt (S j) := fun {i j} hij hj h => by
    rw [wE (hij.trans hj), wS hj]
    exact sep5 C _ _ hij h
  obtain ⟨cH, cF⟩ := corner5 C (pt := pt) hw
  have hn : ∀ e ∈ next, e.1 < e.2 ∧ e.2 < 5 ∧ apart e.1 e.2 = false := by decide
  have G : Gen cup Q (threeFrame k) pt := by
    refine ⟨fun i => hQ (hl i), fun d hd => ?_, fun i hi h => ?_, fun i hi h => ?_⟩
    · rcases List.mem_append.1 hd with hd | hd
      · rcases List.mem_append.1 hd with hd | hd
        · simp only [List.mem_flatMap, List.mem_map, List.mem_range] at hd
          obtain ⟨j, hj, i, hi, rfl⟩ := hd
          exact lt6 hj (Nat.lt_succ_self i) (by omega)
        · obtain ⟨e, he, hd⟩ := List.mem_flatMap.1 hd
          obtain ⟨h1, h2, h3⟩ := hn e he
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
          rcases hd with rfl | rfl
          · exact (lt6 (h1.trans h2) (by norm_num) (by norm_num)).trans_le (sep h1 h2 h3)
          · exact (sep h1 h2 h3).trans_lt (lt6 h2 (by norm_num) (by norm_num))
      · exact cF d hd
    · obtain ⟨j, hj, a, ha, rfl⟩ := mem_pathNames hi
      have e : a = 0 := by
        by_contra hne
        obtain ⟨a', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hne
        exact absurd h (by simp [threeFrame])
      subst e
      rw [hw hj ha]
      exact pS _
    · obtain ⟨j, hj, a, ha, rfl⟩ := mem_pathNames hi
      have e : a = 5 := by
        by_contra hne
        have : (threeFrame k).en (.w j a) = false := by
          interval_cases a <;> first | rfl | exact absurd rfl hne
        rw [this] at h
        exact absurd h (by simp)
      subst e
      rw [hw hj ha]
      exact pE _
  have labS : ∀ {i j : ℕ} (_ : i < 5) (_ : j < 5), lab cup Q (pt (S i)) = lab cup Q (pt (S j)) := fun hi hj => by
    rw [wS hi, wS hj]
    exact (C.labS _).trans (C.labS _).symm
  have labE : ∀ {i j : ℕ} (_ : i < 5) (_ : j < 5), apart i j = false → labR cup Q (pt (E i)) = labR cup Q (pt (E j)) := fun hi hj h => by
    rw [wE hi, wE hj]
    exact labE5 C hi hj h
  have arc : ∀ {j : ℕ} (hj : j < 5), Arc cup Q (univ.image (r ⟨j, hj⟩)) (pt (S j)) (pt (E j)) := fun hj => by
    rw [wS hj, wE hj]
    exact (h6 _).arc
  have rkS : ∀ {i j : ℕ} (_ : i < 5) (_ : j < 5), pt (S i) < pt (S j) → 3 ≤ rk cup Q (pt (S i)) (pt (S j)) := fun hi hj h =>
    three_le_rk_of_lab B.rule (hQ (hl _)) (hQ (hl _)) h (labS hi hj)
  have rkE : ∀ {i j : ℕ}, i < j → j < 5 → apart i j = false → 3 ≤ rkO cup Q (pt (E i)) (pt (E j)) := fun {i j} hij hj h =>
    three_le_rkO_of_labR B.rule (hQ (hl _)) (hQ (hl _)) ((sep hij hj h).trans_lt (lt6 hj (by norm_num) (by norm_num))) (labE (hij.trans hj) hj h)
  refine ⟨sem cup Q (threeFrame k) pt, ?_⟩
  unfold threeFormula threeOwn
  rw [all_append]
  refine ⟨?_, gen_ok A G⟩
  simp only [all_append]
  refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨?_, hits_ok B ?_ ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, lab_ok B ?_ ?_ (by decide)⟩, lab_ok B ?_ ?_ (by decide)⟩, lab_ok B ?_ ?_ (by decide)⟩, ?_⟩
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
    intro i _ j _ ⟨h1, h2⟩ h3
    have h1 : pt i < pt (hNm k) := (threeFrame k).kn_ok G.forced i _ h1
    have h2 : pt (hNm k) < pt j := (threeFrame k).kn_ok G.forced _ j h2
    rw [sg_iff h1 h2] at h3
    rw [cH] at h1 h2 h3
    exact C.corner _ (hl i) _ (hl j) h1 h2 h3
  · clausesT B G
    exact fun i hi j hj _ => not_or_of_imp (rkS hi hj)
  · rw [all_map]
    intro e he
    simp only [good_cons, good_nil, tr_O B G (show 1 ≤ 3 by norm_num), or_false]
    have h : ∀ e ∈ [(0, 1), (0, 2), (1, 2), (3, 4)], e.1 < e.2 ∧ e.2 < 5 ∧ apart e.1 e.2 = false := by decide
    exact rkE (h e he).1 (h e he).2.1 (h e he).2.2
  · rw [all_map]
    intro e he
    simp only [good_cons, good_nil, tr_not, tr_lt G, or_false]
    exact not_lt.2 (sep (hn e he).1 (hn e he).2.1 (hn e he).2.2)
  · simp only [all_flatMap, all_ite, List.mem_range]
    intro i hi j hj hij
    have neE : pt (E i) ≠ pt (E j) := fun h => by
      rw [wE hi, wE hj] at h
      exact C.ang.end_ne _ _ (fun e => by rw [Fin.mk.inj_iff.1 e] at hij; simp [apart] at hij) h
    have neS : pt (S i) ≠ pt (S j) := fun h => by
      rw [wS hi, wS hj] at h
      exact C.ang.start_ne _ _ (fun e => by rw [Fin.mk.inj_iff.1 e] at hij; simp [apart] at hij) h
    unfold crossC
    simp only [all_append, all_ite, all_map, all_cons, all_nil, good_cons, good_nil, tr_not, tr_lt G, tr_sig, tr_O B G (show 1 ≤ 3 by norm_num), or_false, and_true]
    refine ⟨fun _ => ⟨⟨lt_or_gt_of_ne neS, lt_or_gt_of_ne neE⟩, fun t ht => ?_⟩, ?_, ?_⟩
    · have ht := mem_four ht
      rcases lt_trichotomy (pt (.w i t)) (pt (.w j t)) with h | h | h
      · exact Or.inl h
      · refine Or.inr (Or.inr (not_and_or.1 ?_))
        have h0 := C.ang.cross ⟨i, hi⟩ ⟨j, hj⟩ (fun e => by rw [Fin.mk.inj_iff.1 e] at hij; simp [apart] at hij) ⟨t - 1, by omega⟩ ⟨t, by omega⟩ ⟨t + 1, by omega⟩
          (by simp only; omega) rfl
        refine cross_sg (lt6 hi (by omega) (by omega)) (lt6 hi (by omega) (by omega)) (lt6 hj (by omega) (by omega)) (lt6 hj (by omega) (by omega))
          (fun e => ?_) h
        have h2 := h0 (by rw [hw hi (by omega), hw hj (by omega)] at e; exact e)
        rw [hw hi (show t - 1 < 6 by omega), hw hi (show t < 6 by omega), hw hi (show t + 1 < 6 by omega), hw hj (show t - 1 < 6 by omega), hw hj (show t + 1 < 6 by omega)]
        rw [hw hi (by omega), hw hj (by omega)] at e
        have e : paths C ⟨i, hi⟩ ⟨t, by omega⟩ = paths C ⟨j, hj⟩ ⟨t, by omega⟩ := e
        rcases h2 with h2 | h2
        · exact fun h3 => h2 h3.1
        · refine fun h3 => h2 ?_
          have h4 := h3.2
          have e' : r ⟨i, hi⟩ ⟨t, by omega⟩ = r ⟨j, hj⟩ ⟨t, by omega⟩ := e
          rw [e'] at h4
          exact h4
      · exact Or.inr (Or.inl h)
    · refine not_or_of_imp fun h1 => not_or_of_imp fun h2 h3 => ?_
      have := rkS hi hj h1
      have := Base.overlap_lt B (arc hi) (arc hj) h2 (by omega) (by omega)
      omega
    · refine not_or_of_imp fun h1 => not_or_of_imp fun h2 h3 => ?_
      have := rkS hi hj h1
      have := Base.overlap_gt B (arc hi) (arc hj) (by omega) (by omega)
      omega
  · intro w hw'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw'
    rcases hw' with rfl | rfl | rfl | rfl <;> exact labS (by norm_num) (by norm_num)
  · rw [wS (show 0 < 5 by norm_num)]
    exact mem_four4 (lab_six B (pS 0).1 (pS 0).2) C.start_ok.1 C.start_ok.2
  · intro w hw'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw'
    rcases hw' with rfl | rfl <;> exact labE (by norm_num) (by norm_num) rfl
  · rw [wE (show 0 < 5 by norm_num)]
    exact mem_four4 (labR_six B (pE 0).1 (pE 0).2) C.endA_ok.1 C.endA_ok.2
  · intro w hw'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw'
    subst hw'
    exact labE (by norm_num) (by norm_num) rfl
  · rw [wE (show 3 < 5 by norm_num)]
    exact mem_five5 (labR_six B (pE 3).1 (pE 3).2) C.endB_ok
  · rw [all_map]
    intro t _
    simp only [good_cons, good_nil, tr_not, tr_tag', or_false]
    rw [wE (show 0 < 5 by norm_num), wE (show 3 < 5 by norm_num)]
    exact not_and_or.1 fun h => C.labAB (h.1.trans h.2.symm)

end Heptagon.Cover21.Py

namespace Heptagon.Cover21

/-- **The rows `special3`.** -/
theorem noThree_of_unsat {k : Fin 4} (h : Cnf.Unsat (Py.threeFormula k)) : NoThree k := by
  intro P _ _ cup _ Q A C
  obtain ⟨v, hv⟩ := Py.three_sound A C
  exact Base.not_unsat hv h

theorem threeRows_of_unsat (h : ∀ k, Cnf.Unsat (Py.threeFormula k)) : ∀ R ∈ threeRows, NoThree R.2 := fun R _ => noThree_of_unsat (h R.2)

end Heptagon.Cover21
