/-
Copyright (c) 2026 Wilhelm Klopp. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AI systems (Claude, by Anthropic), directed by Wilhelm Klopp
-/
module

public import Heptagon.ThreeViews.MatchFormula
public import Heptagon.ThreeViews.MatchSide

/-!
# The clauses of `two.cpp` and `weak.cpp` hold in the picture

After "Three projections of a set without convex heptagons, and ES(7) at most 67" (hexagonmath.org/2612.07769), the two matching lemmas.

`pt` maps names to points. `val cup Q pt` gives the variables their meaning, with all ranks in `Q`. `Pic`: what the clauses need. `pic_ok`: then
every clause holds.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

@[expose] public section

open Finset

namespace Heptagon.ThreeViews

open Cover22 FourCap Heptagon.Cnf

/-! ### Clauses under an assignment of propositions -/

section Logic

/-- Truth of a literal. -/
def Tru (v : Va → Prop) : Li → Prop
  | .tt => True
  | .ff => False
  | .pos x => v x
  | .neg x => ¬ v x

/-- Some literal of the clause is true. -/
def GoodC (v : Va → Prop) (c : Cl) : Prop := ∃ l ∈ c, Tru v l

/-- Every clause has a true literal. -/
def AllC (v : Va → Prop) (F : List Cl) : Prop := ∀ c ∈ F, GoodC v c

variable {v : Va → Prop} {α : Type*}

theorem not_unsatC {F : List Cl} (h : AllC v F) : ¬ Unsat F := by
  classical
  refine fun hU => hU ⟨fun x => decide (v x), fun c hc => ?_⟩
  obtain ⟨l, hl, ht⟩ := h c hc
  refine ⟨l, hl, ?_⟩
  cases l with
  | tt => rfl
  | ff => exact ht.elim
  | pos x => exact decide_eq_true ht
  | neg x =>
    have h1 : ¬ v x := ht
    simp [Lit.eval, h1]

theorem tru_not {l : Li} : Tru v l.not ↔ ¬ Tru v l := by
  cases l <;> simp [Lit.not, Tru]

theorem tru_pos {x : Va} : Tru v (.pos x) ↔ v x := Iff.rfl

theorem tru_neg {x : Va} : Tru v (.neg x) ↔ ¬ v x := Iff.rfl

theorem tru_col {u : Bool} {l : Li} : Tru v (colL u l) ↔ (Tru v l ↔ u = true) := by
  cases u <;> simp [colL, tru_not]

theorem goodC_nil : GoodC v [] ↔ False := by simp [GoodC]

theorem goodC_cons {l : Li} {c : Cl} : GoodC v (l :: c) ↔ Tru v l ∨ GoodC v c := by simp [GoodC]

theorem allC_nil : AllC v [] ↔ True := by simp [AllC]

theorem allC_cons {c : Cl} {F : List Cl} : AllC v (c :: F) ↔ GoodC v c ∧ AllC v F := by simp [AllC]

theorem allC_append {F G : List Cl} : AllC v (F ++ G) ↔ AllC v F ∧ AllC v G := by
  simp only [AllC, List.mem_append, or_imp, forall_and]

theorem allC_flatMap {l : List α} {f : α → List Cl} : AllC v (l.flatMap f) ↔ ∀ a ∈ l, AllC v (f a) := by
  simp only [AllC, List.mem_flatMap, forall_exists_index, and_imp]
  exact ⟨fun h a ha c hc => h c a ha hc, fun h c a ha hc => h a ha c hc⟩

theorem allC_ite {p : Prop} [Decidable p] {F : List Cl} : AllC v (if p then F else []) ↔ (p → AllC v F) := by
  split_ifs with h <;> simp [h, allC_nil]

end Logic

/-! ### The meaning of the variables -/

variable {P : Type} [LinearOrder P] {cup : P → P → P → Prop} [∀ a b c, Decidable (cup a b c)] {Q : Finset P} {C : Cfg} {pt : Pt → P}
  {Pn En L Gn Sn R : P → Prop}

variable (cup Q pt) in
/-- The meaning of the variables. -/
def val : Va → Prop
  | .lt i j => pt i < pt j
  | .sg i j k => sgn cup (pt i) (pt j) (pt k)
  | .inc u i j r => r ≤ rI cup Q u (pt i) (pt j)
  | .out u i j r => r ≤ rX cup Q u (pt i) (pt j)
  | .four u i j k => chn cup Q u 4 (pt i) (pt j) (pt k)
  | .fourTo u i k => chnTo cup Q u 4 (pt i) (pt k)
  | .five i j k => Ch cup Q 5 (pt i) (pt j) (pt k)
  | .sixTo i k => Cc cup Q 6 (pt i) (pt k)

variable (cup Q C pt Pn En L Gn Sn R) in
/-- What the clauses need. -/
structure Pic : Prop where
  amb : Ambient cup Q
  mem : ∀ i ∈ C.names, pt i ∈ Q
  inj : ∀ i ∈ C.names, ∀ j ∈ C.names, i.code = j.code → i = j
  lt : ∀ i ∈ C.names, ∀ j ∈ C.names, i.code < j.code → i.free j = false → pt i < pt j
  ne : ∀ i ∈ C.names, ∀ j ∈ C.names, i.free j = true → pt i ≠ pt j
  low : ∀ i ∈ C.names, ∀ j ∈ C.names, ∀ h ∈ C.names, i.code < j.code → j.code < h.code → h.lowW = true → sgn cup (pt i) (pt j) (pt h)
  high : ∀ i ∈ C.names, ∀ j ∈ C.names, ∀ h ∈ C.names, i.code < j.code → j.code < h.code → i.highW C.l = true → sgn cup (pt i) (pt j) (pt h)
  corner : ∀ i ∈ C.names, ∀ h ∈ C.names, i.code < Pt.H.code → Pt.H.code < h.code → ¬ cup (pt i) (pt .H) (pt h)
  left : PairSide cup Q (pt .H) Pn En L
  right : PairSide (P := Pᵒᵈ) (rev cup) Q (pt .H) Gn Sn R
  isP : ∀ i ∈ C.names, i.isP = true → Pn (pt i)
  isE : ∀ i ∈ C.names, i.isE = true → En (pt i)
  isG : ∀ i ∈ C.names, i.isG = true → Gn (pt i)
  isS : ∀ i ∈ C.names, i.isS = true → Sn (pt i)
  bef : ∀ i ∈ C.names, i.bef = true → L (pt i)
  aft : ∀ i ∈ C.names, i.aft = true → R (pt i)
  pairL : ∀ i ∈ C.names, ∀ j ∈ C.names, i.pairL j = true → pt i < pt j → ¬ cup (pt i) (pt j) (pt .H)
  pairR : ∀ i ∈ C.names, ∀ j ∈ C.names, i.pairR j = true → pt i < pt j → ¬ cup (pt .H) (pt i) (pt j)
  edgeL : ∀ i ∈ C.names, ∀ j ∈ C.names, (j.bef || (j == .H && !C.one)) = true → 4 ≤ rk cup Q (pt i) (pt j) → 3 ≤ rkE cup Q (pt i) (pt j)
  edgeR : ∀ i ∈ C.names, ∀ j ∈ C.names, (i.aft || i == .H) = true → 4 ≤ rkO cup Q (pt i) (pt j) → 3 ≤ rk (neg cup) Q (pt i) (pt j)

namespace Pic

variable (G : Pic cup Q C pt Pn En L Gn Sn R) {i j h m : Pt} (hi : i ∈ C.names) (hj : j ∈ C.names) (hh : h ∈ C.names) (hm : m ∈ C.names)

include G hi hj

theorem tru_lt : Tru (val cup Q pt) (ltL i j) ↔ pt i < pt j := by
  unfold ltL
  split_ifs with h1 h2 h3
  · exact Iff.rfl
  · exact iff_of_true trivial (G.lt i hi j hj h1 (Bool.eq_false_iff.2 h2))
  · exact ⟨fun h => lt_of_le_of_ne (not_lt.1 h) (G.ne j hj i hi h3).symm, fun h => not_lt.2 h.le⟩
  · refine iff_of_false id fun h => ?_
    rcases (not_lt.1 h1).eq_or_lt with h4 | h4
    · rw [G.inj j hj i hi h4] at h
      exact lt_irrefl _ h
    · exact lt_asymm h (G.lt j hj i hi h4 (Bool.eq_false_iff.2 h3))

theorem ok_of_lt (h : pt i < pt j) : okL i j = true := by
  have h1 := (G.tru_lt hi hj).2 h
  unfold okL
  cases h2 : ltL i j <;> simp_all [isFalse, Tru]

omit hj in
theorem live_of_lt (h : pt i < pt .H) : L (pt i) := by
  have h3 : i.bef = true ∨ i = .H ∨ i.aft = true := by cases i <;> simp [Pt.bef, Pt.aft]
  rcases h3 with h3 | rfl | h3
  · exact G.bef i hi h3
  · exact absurd h (lt_irrefl _)
  · exact absurd (G.right.mem _ (G.aft i hi h3)).2 (lt_asymm h)

omit hi in
theorem live_of_gt (h : pt .H < pt j) : R (pt j) := by
  have h3 : j.bef = true ∨ j = .H ∨ j.aft = true := by cases j <;> simp [Pt.bef, Pt.aft]
  rcases h3 with h3 | rfl | h3
  · exact absurd (G.left.mem _ (G.bef j hj h3)).2 (lt_asymm h)
  · exact absurd h (lt_irrefl _)
  · exact G.aft j hj h3

/-- `mi`. -/
theorem le_maxI (u : Bool) : rI cup Q u (pt i) (pt j) ≤ maxI u i j := by
  have B := G.amb.ban
  unfold maxI
  cases u
  · simp only [Bool.false_eq_true, ite_false, rI, Bool.or_eq_true, Bool.and_eq_true]
    split_ifs with h
    · rcases h with h | ⟨h1, h2⟩
      · exact (G.right.en _ (G.isS j hj h)).2.rk_le (P := Pᵒᵈ) (cup := rev cup) B.dual
      · exact G.right.rkE_le_pn B.dual (G.isG j hj h2) (G.isG i hi h1)
    · exact rkD_le B _ _
  · simp only [ite_true, rI, Bool.or_eq_true, Bool.and_eq_true]
    split_ifs with h
    · rcases h with h | ⟨h1, h2⟩
      · exact G.left.rk_le_pn B (G.isP j hj h)
      · exact G.left.rk_le_en B (G.isE i hi h1) (G.bef j hj h2)
    · exact rkI_le B _ _

/-- `mo`. -/
theorem le_maxO (u : Bool) : rX cup Q u (pt i) (pt j) ≤ maxO u i j := by
  have B := G.amb.ban
  unfold maxO
  cases u
  · simp only [Bool.false_eq_true, ite_false, rX, Bool.or_eq_true, Bool.and_eq_true]
    split_ifs with h
    · rcases h with h | ⟨h1, h2⟩
      · exact (G.left.en _ (G.isE i hi h)).2.rk_le B
      · exact G.left.rkE_le_pn B (G.isP i hi h1) (G.isP j hj h2)
    · exact rkE_le B _ _
  · simp only [ite_true, rX, Bool.or_eq_true, Bool.and_eq_true]
    split_ifs with h
    · rcases h with h | ⟨h1, h2⟩
      · exact G.right.rk_le_pn B.dual (G.isG i hi h)
      · exact G.right.rk_le_en B.dual (G.isS j hj h1) (G.aft i hi h2)
    · exact rkO_le B _ _

theorem one_le_I (u : Bool) : 1 ≤ rI cup Q u (pt i) (pt j) ↔ pt i < pt j := by
  cases u
  · exact one_le_rk_iff (G.mem i hi) (G.mem j hj)
  · exact one_le_rk_iff (G.mem i hi) (G.mem j hj)

theorem one_le_X (u : Bool) : 1 ≤ rX cup Q u (pt i) (pt j) ↔ pt i < pt j := by
  cases u
  · exact one_le_rkE_iff (G.mem i hi) (G.mem j hj)
  · exact one_le_rkO_iff (G.mem i hi) (G.mem j hj)

theorem tru_inc {u : Bool} {r : ℕ} : Tru (val cup Q pt) (incL u i j r) ↔ r ≤ rI cup Q u (pt i) (pt j) := by
  unfold incL
  split_ifs with h0 h1 h2
  · exact iff_of_true trivial (by omega)
  · rw [G.tru_lt hi hj, h1, G.one_le_I hi hj]
  · exact Iff.rfl
  · refine iff_of_false id fun h => h2 ?_
    rw [Bool.and_eq_true]
    exact ⟨G.ok_of_lt hi hj ((G.one_le_I hi hj u).1 (by omega)), Nat.ble_eq_true_of_le (h.trans (G.le_maxI hi hj u))⟩

theorem tru_out {u : Bool} {r : ℕ} : Tru (val cup Q pt) (outL u i j r) ↔ r ≤ rX cup Q u (pt i) (pt j) := by
  unfold outL
  split_ifs with h0 h1 h2
  · exact iff_of_true trivial (by omega)
  · rw [G.tru_lt hi hj, h1, G.one_le_X hi hj]
  · exact Iff.rfl
  · refine iff_of_false id fun h => h2 ?_
    rw [Bool.and_eq_true]
    exact ⟨G.ok_of_lt hi hj ((G.one_le_X hi hj u).1 (by omega)), Nat.ble_eq_true_of_le (h.trans (G.le_maxO hi hj u))⟩

omit G hi hj in
theorem tru_sg {i j k : Pt} : Tru (val cup Q pt) (sgL i j k) ↔ sgn cup (pt i) (pt j) (pt k) := by
  have s1 := fun a b c : P => sg_swap (cup := cup) a b c
  have s2 := fun a b c : P => sg_swap' (cup := cup) a b c
  unfold sgL
  split_ifs <;> simp only [tru_pos, val]
  · rw [s2]
  · rw [s1, s2]
  · rw [s1]
  · rw [s2, s1]
  · rw [s1, s2, s1]

/-! ### The clause groups -/

include hh in
theorem init_ok : AllC (val cup Q pt) (C.initC i j h) := by
  have hH : pt .H ∈ Q := G.left.memH
  unfold Cfg.initC
  simp only [allC_append, allC_ite, allC_cons, allC_nil, goodC_cons, goodC_nil, tru_not, G.tru_lt hi hj, G.tru_lt hj hh, G.tru_lt hi hh, tru_sg,
    or_false, and_true]
  refine ⟨?_, fun hc => ⟨⟨G.low i hi j hj h hh hc.1 hc.2, G.high i hi j hj h hh hc.1 hc.2⟩, ?_⟩⟩
  · by_contra! h1
    exact not_lt.2 h1.2.2 (h1.1.trans h1.2.1)
  · rintro rfl h1
    have f1 : i.free .H = false := by cases i <;> rfl
    have f2 : Pt.H.free h = false := rfl
    exact G.corner i hi h hh hc.1 hc.2 ((sg_iff (G.lt i hi _ hj hc.1 f1) (G.lt _ hj h hh hc.2 f2)).1 h1)

theorem nest_ok : AllC (val cup Q pt) (Cfg.nestC i j) := by
  have B := G.amb.ban
  unfold Cfg.nestC
  simp only [allC_append, allC_flatMap, allC_ite, allC_cons, allC_nil, goodC_cons, goodC_nil, tru_not, G.tru_inc hi hj, G.tru_out hi hj,
    or_false, and_true]
  intro u _ r hr hu
  have h1 := B.caps (pt i) (pt j)
  have h2 := B.cups (pt i) (pt j)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  refine ⟨by omega, by omega, ?_⟩
  cases u <;> simp only [capN, rI, rX, Bool.false_eq_true, ite_false, ite_true] at * <;> omega

theorem role_ok : AllC (val cup Q pt) (Cfg.roleC i j) := by
  have B := G.amb.ban
  have hiQ := G.mem i hi
  have hjQ := G.mem j hj
  unfold Cfg.roleC
  simp only [allC_append, allC_ite, allC_cons, allC_nil, goodC_cons, goodC_nil, tru_not, G.tru_lt hi hj, G.tru_inc hi hj, G.tru_out hi hj,
    or_false, and_true, rI, rX]
  refine ⟨⟨⟨⟨⟨fun h => ?_, fun h => ?_⟩, fun h => ?_⟩, fun h => ?_⟩, fun h => ?_⟩, fun h => ?_⟩ <;> refine not_or_of_imp fun hlt => ?_
  · exact G.left.two_le_rkO B (G.isP j hj h) hiQ hlt
  · exact (G.left.en _ (G.isE i hi h)).2.two_le B hjQ hlt
  · exact G.left.leave_pn B (G.isP i hi h) hjQ hlt
  · exact G.right.two_le_rkO B.dual (G.isG i hi h) hjQ hlt
  · exact IsEn.two_le (P := Pᵒᵈ) (cup := rev cup) B.dual (G.right.en _ (G.isS j hj h)).2 hiQ hlt
  · exact G.right.leave_pn B.dual (G.isG j hj h) hiQ hlt

theorem left_ok : AllC (val cup Q pt) (C.leftC i j) := by
  have B := G.amb.ban
  have hiQ := G.mem i hi
  have hjQ := G.mem j hj
  have S := G.left
  unfold Cfg.leftC
  simp only [allC_append, allC_ite, allC_cons, allC_nil, goodC_cons, goodC_nil, tru_not, G.tru_lt hi hj, G.tru_inc hi hj, G.tru_out hi hj, tru_sg,
    or_false, and_true, rI, rX]
  refine ⟨fun h => ⟨?_, ?_⟩, fun hb => ?_⟩
  · by_contra! h1
    have h2 := G.edgeL i hi j hj h h1.1
    have h3 := B.caps (pt i) (pt j)
    omega
  · exact not_or_of_imp (G.edgeL i hi j hj h)
  have Lj := G.bef j hj hb
  have jH := (S.mem _ Lj).2
  by_cases hlt : pt i < pt j
  · have Li := G.live_of_lt hi (hlt.trans jH)
    simp only [sg_iff hlt jH, hlt, not_true, false_or, Bool.or_eq_true, Bool.and_eq_true]
    refine ⟨⟨⟨⟨?_, ?_⟩, fun h => ⟨?_, ?_⟩⟩, fun h => ?_⟩, fun h => ?_⟩
    · exact or_iff_not_imp_left.2 (S.turn _ _ Li Lj hlt)
    · by_contra! h1
      exact en_neg B h1.2 S.memH jH h1.1
    · exact or_iff_not_imp_left.2 (S.five_le B (h.imp (G.isP i hi) (G.isE i hi)) Lj hlt)
    · exact not_or_of_imp (S.two_le B (h.imp (G.isP i hi) (G.isE i hi)) Lj hlt)
    · exact G.pairL i hi j hj h hlt
    · rcases h with h | h
      · exact S.cup_en B (G.isE i hi h) Lj hlt
      · exact S.cup_pn B (G.isP i hi h.1) (G.isP j hj h.2) hlt
  · simp only [hlt, not_false_iff, true_or, and_true, implies_true]

theorem right_ok : AllC (val cup Q pt) (Cfg.rightC i j) := by
  have B := G.amb.ban
  have hiQ := G.mem i hi
  have hjQ := G.mem j hj
  have S := G.right
  unfold Cfg.rightC
  simp only [allC_append, allC_ite, allC_cons, allC_nil, goodC_cons, goodC_nil, tru_not, G.tru_lt hi hj, G.tru_inc hi hj, G.tru_out hi hj, tru_sg,
    or_false, and_true, rI, rX]
  refine ⟨fun h => ⟨?_, ?_⟩, fun hb => ?_⟩
  · by_contra! h1
    have h2 := G.edgeR i hi j hj h h1.1
    have h3 := B.caps (pt i) (pt j)
    omega
  · exact not_or_of_imp (G.edgeR i hi j hj h)
  have Ri := G.aft i hi hb
  have iH : pt .H < pt i := (S.mem _ Ri).2
  by_cases hlt : pt i < pt j
  · have Rj := G.live_of_gt hj (iH.trans hlt)
    simp only [sg_iff iH hlt, hlt, not_true, false_or, Bool.or_eq_true, Bool.and_eq_true]
    refine ⟨⟨⟨⟨?_, ?_⟩, fun h => ⟨?_, ?_⟩⟩, fun h => ?_⟩, fun h => ?_⟩
    · exact or_iff_not_imp_left.2 (S.turn _ _ Rj Ri hlt)
    · by_contra! h1
      exact st_neg B h1.2 G.left.memH iH h1.1
    · exact or_iff_not_imp_left.2 (S.five_le B.dual (h.symm.imp (G.isG j hj) (G.isS j hj)) Ri hlt)
    · exact not_or_of_imp (S.two_le B.dual (h.symm.imp (G.isG j hj) (G.isS j hj)) Ri hlt)
    · exact G.pairR i hi j hj h hlt
    · rcases h with h | h
      · exact S.cup_en B.dual (G.isS j hj h) Ri hlt
      · exact S.cup_pn B.dual (G.isG j hj h.2) (G.isG i hi h.1) hlt
  · simp only [hlt, not_false_iff, true_or, and_true, implies_true]

include hh in
theorem turn_ok : AllC (val cup Q pt) (Cfg.turnC i j h) := by
  have B := G.amb.ban
  have hr := G.amb.rule
  have qi := G.mem i hi
  have qj := G.mem j hj
  have qh := G.mem h hh
  unfold Cfg.turnC
  simp only [allC_append, allC_ite, allC_flatMap, allC_cons, allC_nil, goodC_cons, goodC_nil, tru_not, G.tru_lt hi hj, G.tru_lt hj hh,
    G.tru_inc hi hj, G.tru_inc hj hh, G.tru_inc hi hh, G.tru_out hi hj, G.tru_out hj hh, G.tru_out hi hh, tru_col, tru_sg, tru_neg, tru_pos, val,
    or_false, and_true]
  refine ⟨⟨?_, fun u _ => ?_⟩, ?_⟩
  · by_contra! h1
    exact h1.2.2.2 (paths_chord B qj h1.1 h1.2.1 h1.2.2.1)
  · cases u
    · simp only [rI, rX, chn, chnTo, Bool.false_eq_true, iff_false]
      refine ⟨fun r hr1 _ => ?_, ?_⟩
      · have h1 := (mem_five hr1).1
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> by_contra! h
        · exact absurd (ranks_cap1 hr qi qj qh h1 h.1 h.2.1 h.2.2.1) (not_le.2 h.2.2.2)
        · exact absurd (ranks_cap2 hr qi qj qh h1 h.1 h.2.1 h.2.2.1) (not_le.2 h.2.2.2)
        · exact absurd (ranks_cap3 hr qi qj qh h1 h.1 h.2.1 h.2.2.1) (not_le.2 h.2.2.2)
        · exact absurd (ranks_cap4 hr qi qj qh h1 h.1 h.2.1 h.2.2.1 h.2.2.2.1) (not_le.2 h.2.2.2.2)
        · exact absurd (ranks_cap5 hr qi qj qh h1 h.1 h.2.1 h.2.2.1) (not_le.2 h.2.2.2)
        · exact absurd (ranks_cap6 hr qi qj qh h1 h.1 h.2.1 h.2.2.1 h.2.2.2.1) (not_le.2 h.2.2.2.2)
      · by_cases h1 : Ch (neg cup) Q 4 (pt i) (pt j) (pt h)
        · obtain ⟨a1, a2, a3, a4⟩ := paths_A h1
          exact ⟨Or.inr a1, Or.inr a2, Or.inr (mt (sg_iff a1 h1.lt').1 a3), Or.inr a4⟩
        · exact ⟨Or.inl h1, Or.inl h1, Or.inl h1, Or.inl h1⟩
    · simp only [rI, rX, chn, chnTo, iff_true]
      refine ⟨fun r hr1 _ => ?_, ?_⟩
      · have h1 := (mem_five hr1).1
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> by_contra! h
        · exact absurd (ranks_cup1 hr qi qj qh h1 h.1 h.2.1 h.2.2.1) (not_le.2 h.2.2.2)
        · exact absurd (ranks_cup2 hr qi qj qh h1 h.1 h.2.1 h.2.2.1) (not_le.2 h.2.2.2)
        · exact absurd (ranks_cup3 hr qi qj qh h1 h.1 h.2.1 h.2.2.1) (not_le.2 h.2.2.2)
        · exact absurd (ranks_cup4 hr qi qj qh h1 h.1 h.2.1 h.2.2.1 h.2.2.2.1) (not_le.2 h.2.2.2.2)
        · exact absurd (ranks_cup5 hr qi qj qh h1 h.1 h.2.1 h.2.2.1) (not_le.2 h.2.2.2)
        · exact absurd (ranks_cup6 hr qi qj qh h1 h.1 h.2.1 h.2.2.1 h.2.2.2.1) (not_le.2 h.2.2.2.2)
      · by_cases h1 : Ch cup Q 4 (pt i) (pt j) (pt h)
        · obtain ⟨a1, a2, a3, a4⟩ := paths_A h1
          exact ⟨Or.inr a1, Or.inr a2, Or.inr ((sg_iff a1 h1.lt').2 a3), Or.inr a4⟩
        · exact ⟨Or.inl h1, Or.inl h1, Or.inl h1, Or.inl h1⟩
  · by_cases h1 : Ch cup Q 5 (pt i) (pt j) (pt h)
    · obtain ⟨a1, a2, a3, a4⟩ := paths_U G.amb.noGon h1
      exact ⟨Or.inr a1, Or.inr a2, Or.inr ((sg_iff a1 h1.lt').2 a3), Or.inr a4⟩
    · exact ⟨Or.inl h1, Or.inl h1, Or.inl h1, Or.inl h1⟩

include hh hm in
theorem path_ok : AllC (val cup Q pt) (Cfg.pathC i j h m) := by
  have hr := G.amb.rule
  have N := G.amb.noGon
  have qi := G.mem i hi
  have qj := G.mem j hj
  have qh := G.mem h hh
  have qm := G.mem m hm
  unfold Cfg.pathC
  simp only [allC_append, allC_flatMap, allC_cons, allC_nil, goodC_cons, goodC_nil, tru_not, G.tru_lt hi hj, G.tru_lt hj hh, G.tru_lt hh hm,
    tru_col, tru_sg, tru_neg, tru_pos, val, or_false, and_true]
  refine ⟨fun u _ => ⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · by_contra! h
    obtain ⟨h1, h2, h3, h4⟩ := h
    have := paths_rule hr h1 h2 h3
    clear G N hr qi qj qh qm h1 h2 h3 hi hj hh hm
    cases u <;> simp only [Bool.false_eq_true, iff_false, iff_true] at h4 <;> tauto
  · by_contra! h
    obtain ⟨h1, h2, h3, h4⟩ := h
    have := paths_rule hr h1 h2 h3
    clear G N hr qi qj qh qm h1 h2 h3 hi hj hh hm
    cases u <;> simp only [Bool.false_eq_true, iff_false, iff_true] at h4 <;> tauto
  · by_contra! h
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
    cases u
    · simp only [Bool.false_eq_true, iff_false] at h4 h5
      exact h6 (paths_A_cap hr qi qj qh qm h1 h2 h3 h4 h5)
    · simp only [iff_true] at h4 h5
      exact h6 (paths_A_cup hr qi qj qh qm h1 h2 h3 h4 h5)
  · by_contra! h
    obtain ⟨h1, h2, h3, h4⟩ := h
    cases u
    · simp only [Bool.false_eq_true, iff_false] at h3
      exact paths_AW_cap hr N qm h1 h2 h3 h4
    · simp only [iff_true] at h3
      exact paths_AW_cup hr N qm h1 h2 h3 h4
  · by_contra! h
    exact h.2.2.2 (paths_AU hr qm h.1 h.2.1 h.2.2.1)
  · by_contra! h
    exact h.2.2.2 (paths_UV hr qm h.1 h.2.1 h.2.2.1)

omit hi hj in
/-- **Every clause holds.** -/
theorem pic_ok : AllC (val cup Q pt) C.clauses := by
  unfold Cfg.clauses Cfg.pairC
  simp only [allC_append, allC_ite, allC_flatMap]
  exact fun i hi j hj => ⟨⟨⟨⟨⟨fun h hh => G.init_ok hi hj hh, G.nest_ok hi hj⟩, G.role_ok hi hj⟩, G.left_ok hi hj⟩, G.right_ok hi hj⟩,
    fun _ h hh _ => ⟨G.turn_ok hi hj hh, fun m hm _ => G.path_ok hi hj hh hm⟩⟩

end Pic

end Heptagon.ThreeViews
