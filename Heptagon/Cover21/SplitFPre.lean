/-
Copyright (c) 2026 Wilhelm Klopp. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AI systems (Claude, by Anthropic), directed by Wilhelm Klopp
-/
module

public import Heptagon.Cover21.SplitFGen
public import Heptagon.Cover21.SplitFSide

/-!
# The earlier isolated cup of a split row

After "Twenty-one points meet every six-cup, and ES(7) at most 66" (hexagonmath.org/2612.07818); check/details/strict.md, "For b choose x→q as the earlier isolated cup".

`PreG`: the names of the move `b` are placed at an isolated cup `x → q` (`Prefix`), a start `y` with `L(y) = L(x)` and an end `p` with
`R(p) = R(q)` of the later family. From this the comparisons and all clauses of the move. In Cover22/SoundMove.lean this was the event `EventB`; here `y`, `p` and
the cups at them come from the family after the deletion, and nothing is said about repeated labels before it.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

@[expose] public section

open Finset

namespace Heptagon.Cover21.SplitF

open FourCap Heptagon.Cnf Cover22

variable {P : Type*} [LinearOrder P] {cup : P → P → P → Prop} [∀ a b c, Decidable (cup a b c)] {Q : Finset P}
  {R : Row} {X : List Nm} {pt : Nm → P} {F : Finset (Finset P)} {H : P}

variable (cup Q pt) in
/-- The names of the move `b` are placed at an earlier isolated cup. -/
structure PreG (F : Finset (Finset P)) : Prop where
  pre : Prefix cup Q F fun i : Fin 6 => pt (midN 0 .b i)
  lab_eq : lab cup Q (pt (.ev 0 .x)) = lab cup Q (pt (.ev 0 .y))
  labR_eq : labR cup Q (pt (.ev 0 .q)) = labR cup Q (pt (.ev 0 .p))
  /-- a cup of the later family that starts at `y`; its second point is `sec` -/
  ff : SixIn cup F fun i : Fin 6 => pt (ffN 0 .b i)
  /-- a cup of the later family that ends at `p`; its last but one point is `pen` -/
  zz : SixIn cup F fun i : Fin 6 => pt (zzN 0 .b i)

namespace PreG

variable (V : PreG cup Q pt F)
include V

theorem six_mid : Six cup Q fun i : Fin 6 => pt (midN 0 .b i) := ⟨V.pre.mem, V.pre.mono, V.pre.isCup⟩

theorem xq : pt (.ev 0 .x) < pt (.ev 0 .q) := V.pre.mono (a := 0) (b := 5) (by decide)

theorem gt {d : P} (hd : d ∈ pts F) : pt (.ev 0 .q) < d := V.pre.gt d hd

theorem qy : pt (.ev 0 .q) < pt (.ev 0 .y) := V.gt (V.ff.live 0)

theorem qp : pt (.ev 0 .q) < pt (.ev 0 .p) := V.gt (V.zz.live 5)

/-- The marked names of the move are starts and ends with positive second digits. -/
theorem roles (hr : FourPointRule cup) (C : Corner cup Q F H) :
    (IsSt cup Q (pt (.ev 0 .x)) ∧ 1 ≤ sec cup Q (pt (.ev 0 .x))) ∧ (IsSt cup Q (pt (.ev 0 .y)) ∧ 1 ≤ sec cup Q (pt (.ev 0 .y))) ∧
    (IsEn cup Q (pt (.ev 0 .q)) ∧ 1 ≤ (labR cup Q (pt (.ev 0 .q))).2) ∧ IsEn cup Q (pt (.ev 0 .p)) ∧ 1 ≤ (labR cup Q (pt (.ev 0 .p))).2 := by
  have hy : pt (.ev 0 .y) ∈ starts F := V.ff.start
  have hp : pt (.ev 0 .p) ∈ ends F := V.zz.last
  have h1 : 1 ≤ (lab cup Q (pt (.ev 0 .y))).2 := C.posS _ hy
  have h2 := C.posE _ hp
  refine ⟨⟨V.six_mid.isSt hr, ?_⟩, ⟨isSt_of C.six hy, h1⟩, ⟨V.six_mid.isEn hr, ?_⟩, isEn_of C.six hp, h2⟩
  · change 1 ≤ (lab cup Q (pt (.ev 0 .x))).2
    rw [V.lab_eq]
    exact h1
  · rw [V.labR_eq]
    exact h2

end PreG

theorem mem_wns_split {R : Row} {s : Wn} (hf : R.full 0 = false) (hs : s ∈ R.wns 0 .b) :
    s ∈ ([.x, .q, .y, .p] : List Wn) ∨ s ∈ ([.mid 1, .mid 2, .mid 3, .mid 4] : List Wn) ∨ s ∈ ([.pen, .sec] : List Wn) := by
  unfold Row.wns at hs
  simp only [List.mem_append, hf, Bool.false_eq_true, ite_false, List.not_mem_nil, or_false] at hs
  rcases hs with (hs | hs) | hs
  · exact Or.inl hs
  · split_ifs at hs
    · exact Or.inr (Or.inl hs)
    · simp at hs
  · split_ifs at hs
    · exact Or.inr (Or.inr hs)
    · simp at hs

/-- `Gen` at the names of the move. -/
theorem PreG.marks (V : PreG cup Q pt F) (hr : FourPointRule cup) (C : Corner cup Q F H) (hf : R.full 0 = false) {i : Nm} (hi : i ∈ R.frame 0 .b) :
    (R.st i = true → IsSt cup Q (pt i) ∧ 1 ≤ sec cup Q (pt i)) ∧ (R.en i = true → IsEn cup Q (pt i) ∧ 1 ≤ (labR cup Q (pt i)).2) := by
  obtain ⟨r1, r2, r3, r4⟩ := V.roles hr C
  obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hi
  rcases mem_wns_split hf hs with hs | hs | hs <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  · rcases hs with rfl | rfl | rfl | rfl
    · exact ⟨fun _ => r1, fun h => by simp [Row.en] at h⟩
    · exact ⟨fun h => by simp [Row.st] at h, fun _ => r3⟩
    · exact ⟨fun _ => r2, fun h => by simp [Row.en] at h⟩
    · exact ⟨fun h => by simp [Row.st] at h, fun _ => r4⟩
  · rcases hs with rfl | rfl | rfl | rfl <;> exact ⟨fun h => by simp [Row.st] at h, fun h => by simp [Row.en] at h⟩
  · rcases hs with rfl | rfl <;> exact ⟨fun h => by simp [Row.st] at h, fun h => by simp [Row.en] at h⟩

/-- A name of the move after `q` is live in the later family. -/
theorem PreG.live_of_gt (V : PreG cup Q pt F) (hf : R.full 0 = false) {i : Nm} (hi : i ∈ R.frame 0 .b) (hlt : pt (.ev 0 .q) < pt i) :
    pt i ∈ pts F := by
  have hM := V.pre.mono
  have hq : ∀ a : Fin 6, a ≤ 5 → ¬ pt (.ev 0 .q) < pt (midN 0 .b a) := fun a ha => not_lt.2 (hM.monotone ha)
  obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hi
  rcases mem_wns_split hf hs with hs | hs | hs <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  · rcases hs with rfl | rfl | rfl | rfl
    · exact absurd hlt (hq 0 (by decide))
    · exact absurd hlt (lt_irrefl _)
    · exact V.ff.live 0
    · exact V.zz.live 5
  · rcases hs with rfl | rfl | rfl | rfl
    · exact absurd hlt (hq 1 (by decide))
    · exact absurd hlt (hq 2 (by decide))
    · exact absurd hlt (hq 3 (by decide))
    · exact absurd hlt (hq 4 (by decide))
  · rcases hs with rfl | rfl
    · exact V.zz.live 4
    · exact V.ff.live 1

/-- The known comparisons of the move. -/
theorem PreG.forced (V : PreG cup Q pt F) (hf : R.full 0 = false) (hl : ∀ j ∈ R.later 0, pt j ∈ pts F) :
    ∀ e ∈ R.forceEv 0 .b, pt e.1 < pt e.2 := by
  have hz4 : pt (zzN 0 .b 4) < pt (zzN 0 .b 5) := V.zz.mono (a := 4) (b := 5) (by decide)
  have hf0 : pt (ffN 0 .b 0) < pt (ffN 0 .b 1) := V.ff.mono (a := 0) (b := 1) (by decide)
  unfold Row.forceEv
  intro e he
  simp only [List.mem_append, hf, Bool.false_eq_true, ite_false, List.not_mem_nil, false_or] at he
  rcases he with he | he
  · split_ifs at he
    · simp only [List.mem_map, List.mem_range] at he
      obtain ⟨j, hj, rfl⟩ := he
      exact V.pre.mono (a := ⟨j, by omega⟩) (b := ⟨j + 1, by omega⟩) (Fin.mk_lt_mk.2 (Nat.lt_succ_self j))
    · simp at he
  · simp only [List.mem_cons, List.mem_map, List.not_mem_nil, or_false] at he
    rcases he with ((rfl | rfl | rfl) | ⟨j, hj, rfl⟩) | he
    · exact V.xq
    · exact V.qy
    · exact V.qp
    · exact V.gt (hl j hj)
    · split_ifs at he
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl
        · exact V.gt (V.zz.live 4)
        · exact hz4
        · exact hf0
      · simp at he

/-- **All clauses of the earlier cup.** -/
theorem PreG.move_ok (V : PreG cup Q pt F) (A : Ambient cup Q) (G : Gen cup Q R pt) (C : Corner cup Q F H) (hf : R.full 0 = false)
    (hl : ∀ j ∈ R.later 0, pt j ∈ pts F) :
    All (val cup Q R pt) ((ext R X).eventF 0 .b ++ (ext R X).fixedF 0 .b ++ (ext R X).pairF 0 .b) := by
  have B := A.ban
  have hr := A.rule
  have hQ : pts F ⊆ Q := Side.pts_sub C.six
  have hz := V.zz.six hQ
  have hg := V.ff.six hQ
  obtain ⟨r1, r2, r3, r4⟩ := V.roles hr C
  rw [all_append, all_append]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · unfold Tab.eventF
    simp only [all_flatMap, all_ite, all_cons, all_nil, good_cons, good_nil, tr_not, or_false, and_true, List.mem_range]
    simp only [xlt, xR, tr_lt G, tr_sg]
    intro i hi j hj _
    replace hi : i < if R.hasMid 0 .b then 5 else 1 := hi
    have hi5 : i < 5 := by split_ifs at hi <;> omega
    have h1 : pt (midN 0 .b i) < pt (.ev 0 .q) := V.pre.mono (a := ⟨i, by omega⟩) (b := 5) (Fin.mk_lt_mk.2 hi5)
    refine not_or_of_imp fun h2 => ?_
    rw [sg_iff h1 h2]
    refine V.pre.corner ⟨i, by omega⟩ (Fin.mk_lt_mk.2 hi5) _ ?_
    rcases List.mem_append.1 hj with hj | hj
    · exact V.live_of_gt hf hj h2
    · exact hl j hj
  · unfold Tab.fixedF
    simp only [all_append, all_ite]
    refine ⟨⟨⟨⟨⟨fun _ => cupC_ok V.pre.mono V.pre.isCup, fun _ => ?_⟩, fun h => ?_⟩, ?_⟩, ?_⟩, ?_⟩
    · simp only [all_cons, all_nil, good_cons, good_nil, or_false, and_true]
      simp only [xout, xinc, tr_inc B G, tr_out B G]
      exact ⟨(hg.rkO hr).1, (hz.rk hr).2.2.2.2⟩
    · exact absurd (hf.symm.trans h) (by simp)
    · refine repeated_okX A G false false (.ev 0 .y) V.lab_eq (Or.inl ⟨?_, rfl⟩) ?_
      · exact (repeated_st B (G.mem _) (G.mem _) (V.xq.trans V.qy) V.lab_eq).1
      · exact move_bc_st B r3.1 r2.1 (G.mem _) V.qy (V.xq.trans V.qy) V.lab_eq
    · refine repeated_okX A G true false (.ev 0 .p) V.labR_eq (Or.inr ⟨?_, rfl⟩) ?_
      · exact (repeated_en B (G.mem _) (G.mem _) V.qp V.labR_eq).1
      · have h := move_bc_en B r3.1 r2.1 (G.mem _) V.qy V.qp V.labR_eq
        rw [← V.labR_eq] at h
        exact h
    · simp only [all_cons, all_nil, good_cons, good_nil, tr_pos, Cover22.val, or_false, and_true]
      exact V.six_mid.arc.toCc
  · intro c hc
    simp [Tab.pairF] at hc

end Heptagon.Cover21.SplitF
