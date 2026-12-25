/-
Copyright (c) 2026 Wilhelm Klopp. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AI systems (Claude, by Anthropic), directed by Wilhelm Klopp
-/
module

public import Heptagon.Cover21.IsolatedOwnB

/-!
# isolated.py: the alternatives L, R, C, E and bits 67108864, 134217728, 268435456

After "Twenty-one points meet every six-cup, and ES(7) at most 66" (hexagonmath.org/2612.07818); check/details/isolated.md, section 7 of check/proof.md.

`Alts`: the facts of the alternatives at the names (from `AltFacts`), and the extra cup of the bit 1073741824. `alt_ok`: the clauses of the kinds; `b26_ok`: no
simultaneous repetitions, the chord `y, p` with both labels repeated (`Base.Span`), separation at the second isolated cup; `b27_ok`: eligible pairs; `b28_ok`: L and R.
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

/-- The first live point after `H` below the chord to `p` (kinds C and E); `y` is the name in the program. -/
structure AltY (cup : P → P → P → Prop) (Fam : Finset (Finset P)) (H y p : P) : Prop where
  start : y ∈ starts Fam
  lt : H < y
  first : ∀ d ∈ pts Fam, H < d → y ≤ d
  chord : ∀ d ∈ pts Fam, y < d → d < p → cup y d p

/-- The live points strictly between `a` and `b`. -/
def between (Fam : Finset (Finset P)) (a b : P) : Finset P := (pts Fam).filter fun d => a < d ∧ d < b

variable (cup Q) in
/-- The four alternatives, at the names. -/
structure Alts (k : Key) (pt : Nm → P) (Fam : Finset (Finset P)) (p : P) : Prop where
  L : k.is .L = true → (∀ d ∈ pts Fam, ∀ e ∈ pts Fam, pt H < d → d < pt (E 1) → pt (E 1) < e → ¬ cup d (pt (E 1)) e) ∧
    ∀ D ∈ Fam, (∀ d ∈ D, ∃ i : Fin 6, pt (.w 0 i) = d) ∨ (∀ d ∈ D, ∃ i : Fin 6, pt (.w 1 i) = d) ∨ ∀ d ∈ D, pt (E 1) < d
  R : k.is .R = true → pt (E (k.K - 1)) = p ∧
    ∀ d ∈ pts Fam, ∀ e ∈ pts Fam, pt H < d → d < pt (S (k.K - 1)) → pt (S (k.K - 1)) < e → ¬ cup d (pt (S (k.K - 1))) e
  Y : k.is .C = true ∨ k.is .E = true → AltY cup Fam (pt H) (pt k.ctx.yy) p
  C : k.is .C = true → lab cup Q (pt (S 1)) = lab cup Q (pt x)
  E : k.is .E = true → lab cup Q (pt (.ex 0)) ≠ lab cup Q (pt x) ∧ labR cup Q p = labR cup Q (pt H) ∧
    lab cup Q (pt (.ex 1)) = lab cup Q (pt (.ex 0))
  /-- "No angular selection ... can retain both prescribed repetitions in the strict paths." -/
  nosim : k.is .C = true ∨ k.is .E = true ∧ pt (S 1) = pt (.ex 0) →
    ¬ ((∃ j, 0 < j ∧ j < k.K ∧ pt (S j) ≠ pt k.ctx.yy ∧ lab cup Q (pt (S j)) = lab cup Q (pt k.ctx.yy)) ∧
      ∃ j, 0 < j ∧ j < k.K ∧ pt (.w j 5) ≠ p ∧ labR cup Q (pt (.w j 5)) = labR cup Q p)
  /-- "Take an actual extra path starting at t in G with L(t)=L(s), requiring t≠s if this label differs from L(x)." -/
  X : k.on 30 = true → k.is .C = true ∧ ∀ m < k.K, pt (.w m 5) = p → lab cup Q (pt (.old 0 0)) = lab cup Q (pt (S m)) ∧
    (lab cup Q (pt (S m)) ≠ lab cup Q (pt x) → pt (.old 0 0) ≠ pt (S m))

variable (V : Pict cup Q k pt Fam p) (hd : k.det = 1) (U : Alts cup Q k pt Fam p)

omit [∀ a b c, Decidable (cup a b c)] in
theorem yy_C (h : k.is .C = true) : k.ctx.yy = S 1 := by
  change (if k.is .C then _ else _) = _
  rw [h]
  rfl

theorem is_ne {a b : Alt} (h : k.is a = true) (hab : a ≠ b) : ¬ k.is b = true := by
  simp only [Key.is, decide_eq_true_eq] at *
  rw [h]
  exact fun e => hab (Option.some.inj e)

theorem yy_E (h : k.is .E = true) : k.ctx.yy = .ex 0 := by
  change (if k.is .C then _ else _) = _
  rw [ite_eq_right (is_ne h (by decide))]

include V

theorem Pict.L_lt (h : k.is .L = true) {j i : ℕ} (h2 : 2 ≤ j) (hj : j < k.K) (hi : i < 6) : pt (E 1) < pt (.w j i) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le h2
  have h1 : pt (E 1) < pt (S (2 + n)) := V.gen.forced (E 1, S (2 + n)) (by
    refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ ?_))))
    rw [ite_eq_left h]
    exact List.mem_map.2 ⟨n, List.mem_range.2 (by omega), by rw [Nat.add_comm]⟩)
  rcases Nat.eq_zero_or_pos i with rfl | h0
  · exact h1
  · exact h1.trans (V.lt hj h0 hi)

theorem Pict.R_lt (h : k.is .R = true) {j i : ℕ} (h0 : 0 < j) (hj : j < k.K - 1) (hi : i < 6) : pt (.w j i) < pt (S (k.K - 1)) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le h0
  have h1 : pt (.w (1 + n) 5) < pt (S (k.K - 1)) := V.gen.forced (.w (1 + n) 5, S (k.K - 1)) (by
    refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ ?_)))
    rw [ite_eq_left h]
    exact List.mem_map.2 ⟨n, List.mem_range.2 (by omega), by rw [Nat.add_comm]⟩)
  rcases Nat.lt_or_ge i 5 with h5 | h5
  · exact (V.lt (by omega) h5 (by norm_num)).trans h1
  · obtain rfl : i = 5 := by omega
    exact h1

theorem Pict.y_lt (h : k.is .E = true) : pt (.ex 0) < pt (.ex 1) := V.gen.forced (.ex 0, .ex 1) (by
  refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ ?_))
  rw [ite_eq_left h]
  simp)

/-! ### The kinds -/

include hd

/-- "In either isolated case the turn H,i,z is positive for all strict points before the second corner z. This follows from the packet H,i,z,p". -/
theorem Pict.corner_chord {z : P} (hz : z ∈ pts Fam) (h1 : pt H < z) (h2 : z < p)
    (hc : ∀ d ∈ pts Fam, ∀ e ∈ pts Fam, pt H < d → d < z → z < e → ¬ cup d z e) {d : P} (h : d ∈ pts Fam) (h3 : pt H < d) (h4 : d < z) :
    cup (pt H) d z :=
  (Base.packet V.rule h3 h4 h2 (V.chord hd z hz h1 h2)).resolve_right (hc d h p V.p_mem h3 h4 h2)

theorem mid_ok {z : Nm} (hzn : z ∈ k.names) (h1 : pt H < pt z) (h2 : pt z < p)
    (hc : ∀ d ∈ pts Fam, ∀ e ∈ pts Fam, pt H < d → d < pt z → pt z < e → ¬ cup d (pt z) e) : All (sem cup Q k pt) (k.ctx.midC z) := by
  have B := V.ban
  have G := V.gen
  unfold Ctx.midC
  clauses B G
  intro i hi h
  rw [Bool.and_eq_true] at h
  have h3 := V.kn_lt h.1
  have h4 := V.kn_lt h.2
  refine ⟨(sg_iff h3 h4).2 (V.corner_chord hd (V.live z hzn) h1 h2 hc (V.live' hi) h3 h4), fun j hj h5 => ?_⟩
  have h5 := V.kn_lt h5
  exact mt (sg_iff h4 h5).1 (hc _ (V.live' hi) _ (V.live' hj) h3 h4 h5)

include U

omit hd in
theorem e_ok (h : k.is .E = true) : All (sem cup Q k pt) k.ctx.eC := by
  have B := V.ban
  have G := V.gen
  have K6 := V.six
  obtain ⟨e1, e2, e3⟩ := U.E h
  have Y := U.Y (Or.inr h)
  rw [yy_E h] at Y
  have hy := V.posS (V.ex h).1
  have hy' := V.posS (V.ex h).2
  have hv : ∀ v ∈ [Nm.ex 0, Nm.ex 1], IsSt cup Q (pt v) ∧ 1 ≤ sec cup Q (pt v) := fun v hv => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl
    · exact hy
    · exact hy'
  unfold Ctx.eC
  simp only [all_append, all_cons, all_nil, and_true]
  refine ⟨⟨⟨⟨?_, ?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · clauses B G
    exact not_lt.2 (Y.first _ (V.inP (by omega) (by norm_num)) (V.H_lt (by norm_num) (by omega) (by norm_num)))
  · clauses B G
    have h1 : lab cup Q (pt (.ex 0)) ∈ codes := lab_mem_six B hy.1 hy.2
    have h2 := Base.not_11' B V.isH (V.mem _) Y.lt
    refine ⟨_, ?_, rfl⟩
    rcases List.mem_cons.1 h1 with h3 | h3
    · rw [h3] at h2
      norm_num at h2
    · exact h3
  · clauses B G
    exact three_le_rk_of_lab B.rule (V.mem _) (V.mem _) (V.y_lt h) e3.symm
  · clauses B G
    imps
    exact fun t _ => ⟨fun h1 h2 => e1 (h2.trans h1.symm), fun h1 => e3.trans h1⟩
  · clauses B G
    imps
    refine fun v h1 => ⟨⟨(young_st B (hv v h1).1 (hv v h1).2).2.2, (young_st B (hv v h1).1 (hv v h1).2).1 1⟩, fun i _ => ⟨?_, ?_⟩⟩
    · exact (hv v h1).1.two_le B (V.mem i)
    · exact young_after B (hv v h1).1
  · clauses B G
    imps
    refine fun m hm t _ h1 h2 => ?_
    rw [(V.last_iff hm).1 h1, e2]
    exact h2

theorem chord_ok (h : k.is .C = true ∨ k.is .E = true) : All (sem cup Q k pt) k.ctx.chordC := by
  have B := V.ban
  have G := V.gen
  have Y := U.Y h
  unfold Ctx.chordC
  simp only [all_flatMap, all_ite', all_append]
  intro m hm i hi hni
  have hm := (mem_rg.1 hm).2
  have hmK : m < k.K := hm
  push Not at hni
  obtain ⟨-, hiE, -⟩ := hni
  constructor
  · clauses B G
    simp only [V.last_iff hmK]
    by_cases hp : pt (E m) = p
    swap
    · simp [hp]
    simp only [hp, not_true, false_or]
    imps
    have hip := V.live_lt hi hmK hp hiE
    refine ⟨fun h1 => (sg_iff h1 hip).2 (Y.chord _ (V.live' hi) h1 hip), fun h1 => ?_⟩
    have h2 := (rk_mem (c := cup) (Q := Q) (x := pt k.ctx.yy) (y := pt i) (le_trans (by norm_num) h1)).2.2
    exact Base.not_both B (V.mem _) (V.mem _) V.pQ h2 hip (Y.chord _ (V.live' hi) h2 hip) h1
  · intro j hj hnj
    push Not at hnj
    obtain ⟨-, -, hjE, -⟩ := hnj
    by_cases hp : pt (E m) = p
    · have hip := V.live_lt hi hmK hp hiE
      have hjp := V.live_lt hj hmK hp hjE
      refine mixC_ok V hmK hip hjp (fun h => Y.chord _ (V.live' hi) h hip) (fun h => Y.chord _ (V.live' hj) h hjp) fun h => ?_
      clauses B G
      exact h
    · unfold Ctx.mixC
      clauses B G
      simp only [V.last_iff hmK]
      simp [hp]

theorem alt_ok : All (sem cup Q k pt) k.ctx.altC := by
  have B := V.ban
  have G := V.gen
  have K6 := V.six
  unfold Ctx.altC
  simp only [all_append, all_ite, Bool.or_eq_true]
  refine ⟨⟨⟨⟨fun h => ?_, fun h => ?_⟩, fun h => ?_⟩, fun h => e_ok V U h⟩, fun h => chord_ok V hd U h⟩
  · exact mid_ok V hd (Pict.names_w (by omega) (by norm_num)) (V.H_lt (by norm_num) (by omega) (by norm_num))
      ((V.L_lt h (j := 2) (i := 0) le_rfl (by omega) (by norm_num)).trans (V.lt_p (by omega) (by norm_num))) (U.L h).1
  · change All _ (k.ctx.midC (S (k.K - 1)))
    exact mid_ok V hd (Pict.names_w (by omega) (by norm_num)) (V.H_lt (by omega) (by omega) (by norm_num)) (V.lt_p (by omega) (by norm_num)) (U.R h).2
  · clauses B G
    imps
    exact fun t _ h1 => (U.C h).trans h1

/-! ### Bit 67108864 -/

omit hd U in
theorem tr_moreP {m : ℕ} (hm : m < k.K) : Tr (sem cup Q k pt) (k.ctx.moreP m) ↔ ∃ j, (1 ≤ j ∧ j < k.K) ∧ j ≠ m ∧
    labR cup Q (pt (E j)) = labR cup Q (pt (E m)) := by
  unfold Ctx.moreP
  simp only [any_flat, any_ite', any_map, sem_both, tr_tag', ex_codes (V.labE_mem hm), mem_rg, ne_eq]
  exact Iff.rfl

omit hd U in
theorem tr_moreY (hy : lab cup Q (pt k.ctx.yy) ∈ codes) : Tr (sem cup Q k pt) k.ctx.moreY ↔ ∃ j, (1 ≤ j ∧ j < k.K) ∧
    lab cup Q (pt (S j)) = lab cup Q (pt k.ctx.yy) ∧ pt k.ctx.yy < pt (S j) := by
  unfold Ctx.moreY
  simp only [any_flat, any_map, sem_both, tr_tag, tr_lt V.gen, mem_rg]
  refine exists_congr fun j => and_congr_right fun _ => ?_
  exact ⟨fun ⟨t, _, h, h1⟩ => ⟨h.2.trans h.1.symm, h1⟩, fun ⟨h, h1⟩ => ⟨_, hy, ⟨rfl, h⟩, h1⟩⟩

omit hd in
theorem Pict.yy_mem (h : k.is .C = true ∨ k.is .E = true) : lab cup Q (pt k.ctx.yy) ∈ codes := by
  have := V.posS (U.Y h).start
  exact lab_mem_six V.ban this.1 this.2

omit hd in
/-- "In E, if R(p) repeats within the strict paths then y and its extra witness y′ guarantee both actual repetitions." -/
theorem Pict.span (h : k.is .E = true) {j : ℕ} (h0 : 1 ≤ j) (hj : j < k.K) (hjp : pt (E j) < p) (e : labR cup Q (pt (E j)) = labR cup Q p) :
    Base.Span cup Q ((pts Fam).filter (pt H < ·)) (pt k.ctx.yy) p := by
  have Y := U.Y (Or.inr h)
  have e3 := (U.E h).2.2
  have hs := fun j (hj : 0 < j) (hK : j < k.K) => Y.first _ (V.inP (i := 0) hK (by norm_num)) (V.H_lt hj hK (by norm_num))
  refine ⟨(filter_subset _ _).trans V.pic.sub, mem_filter.2 ⟨Side.starts_pts Y.start, Y.lt⟩, mem_filter.2 ⟨V.p_mem, V.Hp⟩,
    fun d hd => Y.first d (mem_filter.1 hd).1 (mem_filter.1 hd).2, fun d hd => V.le_last d (mem_filter.1 hd).1,
    fun d hd => Y.chord d (mem_filter.1 hd).1, (V.posS Y.start).1, (V.posE V.p_ends).1, ?_, ?_⟩
  · have h2 := V.y_lt h
    rw [yy_E h] at Y ⊢
    exact ⟨pt (.ex 1), mem_filter.2 ⟨V.live _ (List.mem_append_left _ (List.mem_append_right _ (by rw [ite_eq_left h]; simp))), Y.lt.trans h2⟩,
      (V.posS (V.ex h).2).1, h2, V.st_lt_p (V.ex h).2, e3⟩
  · exact ⟨pt (E j), V.inT h0 hj (by norm_num), V.isEn hj, (hs j h0 hj).trans_lt (V.lt hj (by norm_num) (by norm_num)), hjp, e⟩

omit hd in
theorem b26E_ok (h : k.is .E = true) {m : ℕ} (hm : m < k.K) : All (sem cup Q k pt) (k.ctx.b26E m) := by
  have B := V.ban
  have G := V.gen
  have Y := U.Y (Or.inr h)
  by_cases hp : pt (E m) = p ∧ Tr (sem cup Q k pt) (k.ctx.moreP m)
  swap
  · have : ¬ Tr (sem cup Q k pt) (last m) ∨ ¬ Tr (sem cup Q k pt) (k.ctx.moreP m) := by
      rw [V.last_iff hm]
      tauto
    unfold Ctx.b26E
    simp only [all_append, all_flatMap, all_cons, all_nil, good_append, good_cons, good_nil, tr_not, or_false, and_true]
    rcases this with h1 | h1 <;> simp [h1]
  · obtain ⟨hp, h1⟩ := hp
    obtain ⟨q, ⟨h0, hq⟩, hne, e⟩ := (tr_moreP V hm).1 h1
    rw [hp] at e
    have T := V.span U h h0 hq (lt_of_le_of_ne (V.le_p hq (by norm_num)) fun e => V.end_ne hq hm hne (e.trans hp.symm)) e
    have hyS : ∀ {j}, 1 ≤ j → j < k.K → pt k.ctx.yy ≤ pt (S j) := fun h1 hK => Y.first _ (V.inP hK (by norm_num)) (V.H_lt h1 hK (by norm_num))
    have hyE : ∀ {j}, 1 ≤ j → j < k.K → pt k.ctx.yy < pt (E j) := fun h1 hK => (hyS h1 hK).trans_lt (V.lt hK (by norm_num) (by norm_num))
    have tS : ∀ {j}, 1 ≤ j → j < k.K → lab cup Q (pt (S j)) ∈ [(2, 2), (3, 1), (3, 2), (3, 3)] := fun h1 hK =>
      T.types B (V.inT h1 hK (by norm_num)) (V.isSt hK) (V.lt_p hK (by norm_num)) (V.posS (V.inS hK)).2
    have tE : ∀ {j}, 1 ≤ j → j < k.K → labR cup Q (pt (E j)) ∈ [(2, 2), (3, 1), (3, 2), (3, 3)] := fun h1 hK =>
      T.dual.types (P := Pᵒᵈ) B.dual (V.inT h1 hK (by norm_num)) (V.isEn hK) (hyE h1 hK) (V.posE (V.inE hK)).2
    unfold Ctx.b26E
    clauses B G
    simp only [V.last_iff hm, hp, h1, not_true, false_or]
    imps
    refine ⟨⟨⟨(cell_two (by norm_num)).2 (T.two_le_sec B), (cellR_two (by norm_num)).2 (T.dual.two_le_sec (P := Pᵒᵈ) B.dual)⟩, fun j hj => ?_⟩, fun j hj => ?_⟩
    · have hj := mem_rg.1 hj
      refine ⟨fun e => ?_, fun e => T.root_of_low B (V.inT hj.1 hj.2 (by norm_num)) (V.isSt hj.2) (V.lt_p hj.2 (by norm_num)) e⟩
      have := tS hj.1 hj.2
      rw [e] at this
      simp at this
    · have hj := mem_rg.1 hj
      refine ⟨⟨fun e => ?_, fun e => ?_, fun e => ?_⟩, fun i hi => ⟨fun e => ?_, fun e => ?_⟩⟩
      · have := tE hj.1 hj.2
        rw [e] at this
        simp at this
      · have := tE hj.1 hj.2
        rw [e] at this
        simp at this
      · exact T.dual.root_of_low (P := Pᵒᵈ) B.dual (V.inT hj.1 hj.2 (by norm_num)) (V.isEn hj.2) (hyE hj.1 hj.2) e
      · have hi := mem_rg.1 hi
        exact T.not_after B (V.isSt hi.2) (V.lt_p hi.2 (by norm_num)) e (V.inT hj.1 hj.2 (by norm_num)) (V.isEn hj.2) (hyE hj.1 hj.2)
      · have hi := mem_rg.1 hi
        exact T.dual.not_after (P := Pᵒᵈ) B.dual (V.isEn hj.2) (hyE hj.1 hj.2) e (V.inT hi.1 hi.2 (by norm_num)) (V.isSt hi.2) (V.lt_p hi.2 (by norm_num))

/-- The barrier at the second isolated cup of L. -/
theorem Pict.barrierL (h : k.is .L = true) : Base.Barrier cup Q ((pts Fam).filter (pt (E 1) < ·)) fun i : Fin 6 => pt (.w 1 i) where
  six := V.path 1 (by have := V.six; omega)
  mem := fun v hv => V.pic.sub (mem_filter.1 hv).1
  gt := fun v hv => (mem_filter.1 hv).2
  corner := fun v hv i hi => (U.L h).1 _ (V.inP (by have := V.six; omega) i.2) _ (mem_filter.1 hv).1
    (V.H_lt (by norm_num) (by have := V.six; omega) i.2) (V.lt (by have := V.six; omega) (Fin.lt_def.1 hi) (by norm_num)) (mem_filter.1 hv).2

theorem b26_ok : All (sem cup Q k pt) k.ctx.b26 := by
  have B := V.ban
  have G := V.gen
  have K6 := V.six
  unfold Ctx.b26
  simp only [all_append, all_ite, all_flatMap, Bool.or_eq_true]
  refine ⟨fun h => ⟨def_ok _, fun m hm => ⟨⟨def_ok _, fun hC => ?_⟩, fun hE => ⟨?_, ?_⟩⟩⟩, fun h => ⟨?_, fun j hj => ?_⟩⟩
  · have hm := mem_rg.1 hm
    have hmK : m < k.K := hm.2
    simp only [all_cons, all_nil, good_cons, good_nil, tr_not, or_false, and_true, V.last_iff hmK, tr_moreP V hmK, tr_moreY V (V.yy_mem U h)]
    imps
    rintro hp ⟨i, hi, e1, e2⟩ ⟨j, hj, hne, e3⟩
    rw [hp] at e3
    exact U.nosim (Or.inl hC) ⟨⟨i, hi.1, hi.2, e2.ne', e1⟩, j, hj.1, hj.2, fun e => V.end_ne hj.2 hmK hne (e.trans hp.symm), e3⟩
  · have hm := mem_rg.1 hm
    have hmK : m < k.K := hm.2
    simp only [all_cons, all_nil, good_cons, good_nil, tr_not, or_false, and_true, V.last_iff hmK, tr_moreP V hmK, tr_moreY V (V.yy_mem U h), tr_lt G]
    imps
    rintro hp ⟨i, hi, e1, e2⟩ ⟨j, hj, hne, e3⟩
    rw [hp] at e3
    by_contra h1
    have h2 := (U.Y h).first _ (V.inP (j := 1) (i := 0) (by omega) (by norm_num)) (V.H_lt (by norm_num) (by omega) (by norm_num))
    have h3 := le_antisymm (not_lt.1 h1) h2
    have hE : k.is .E = true := hE
    rw [yy_E hE] at h3
    exact U.nosim (Or.inr ⟨hE, h3⟩) ⟨⟨i, hi.1, hi.2, e2.ne', e1⟩, j, hj.1, hj.2, fun e => V.end_ne hj.2 hmK hne (e.trans hp.symm), e3⟩
  · exact b26E_ok V U hE (mem_rg.1 hm).2
  · exact front_ok B G (V.barrierL hd U h) fun z hz h => mem_filter.2 ⟨V.live' hz, h⟩
  · have hj := mem_rg.1 hj
    exact sep_ok V (V.barrierL hd U h) hj.2 fun i hi => mem_filter.2 ⟨V.inP hj.2 hi, V.L_lt h hj.1 hj.2 hi⟩

/-! ### Bit 134217728 -/

omit hd U

theorem elL_of {j : ℕ} (hj : j < k.K) (h : Tr (sem cup Q k pt) (k.ctx.elL j)) : Elig cup Q (pt (S j)) := by
  have B := V.ban
  have G := V.gen
  unfold Ctx.elL at h
  simp only [any_cons, any_map, sem_both, tr_not, tr_lt G, tr_W B G (show 1 ≤ 3 by norm_num), tr_pin B] at h
  rcases h with h | ⟨i, _, h1, h2⟩
  · have h1 := (cell_one (by norm_num)).1 h
    have h2 := (V.isSt hj).hgt_le B
    exact Or.inl (le_antisymm h2 h1)
  · exact Or.inr ⟨pt i, V.mem i, h1, by omega⟩

theorem elR_of {j : ℕ} (hj : j < k.K) (h : Tr (sem cup Q k pt) (k.ctx.elR j)) : EligR cup Q (pt (E j)) := by
  have B := V.ban
  have G := V.gen
  unfold Ctx.elR at h
  simp only [any_cons, any_map, sem_both, tr_not, tr_lt G, tr_R B G (show 1 ≤ 3 by norm_num), tr_pin' B] at h
  rcases h with h | ⟨i, _, h1, h2⟩
  · have h1 := (cellR_one (by norm_num)).1 h
    have h2 : (labR cup Q (pt (E j))).1 ≤ 3 := IsSt.hgt_le (P := Pᵒᵈ) (cup := rev cup) B.dual (V.isEn hj)
    exact Or.inl (le_antisymm h2 h1)
  · exact Or.inr ⟨pt i, V.mem i, h1, by omega⟩

theorem b27_ok : All (sem cup Q k pt) k.ctx.b27 := by
  have B := V.ban
  have G := V.gen
  unfold Ctx.b27
  rw [all_append]
  constructor
  · simp only [all_flatMap, all_append]
    intro j hj
    have hj : j < k.K := List.mem_range.1 hj
    have key1 := fun h => Base.elig_rkE B (elL_of V hj h) (V.pic.rkO1 hj)
    have key2 := fun h => Base.eligR_rkD B (elR_of V hj h) (V.pic.rk5 hj)
    have key3 := fun h => Base.not_st_of B (key1 h) (V.pic.rkO1 hj)
    have key4 := fun h => Base.not_en_of B (key2 h) (V.pic.rk5 hj)
    refine ⟨⟨⟨def_ok _, def_ok _⟩, ?_⟩, fun i hi => ?_⟩
    · clauses B G
      imps
      refine ⟨key1, key2, fun h h1 => key3 h ?_, fun h h1 => key4 h ?_⟩
      · obtain ⟨v, h2, _⟩ := h1
        exact ⟨v, h2⟩
      · obtain ⟨v, h2, _⟩ := h1
        exact ⟨v, h2⟩
    · have hi := mem_others.1 hi
      clauses B G
      imps
      refine ⟨fun h => ?_, fun h => ?_, fun h h1 h2 => ?_, fun h h1 h2 => ?_⟩
      · exact lt_or_gt_of_ne fun e => key3 h (e ▸ V.isSt hi.1)
      · exact lt_or_gt_of_ne fun e => key4 h (e ▸ V.isEn hi.1)
      · exact Base.no_turn_of B (key3 h) (V.mem _) (V.pic.rkO2 hi.1) h1 ((sg_iff h1 (V.lt hi.1 (by norm_num) (by norm_num))).1 h2)
      · exact Base.no_turn_of' B (key4 h) (V.mem _) (V.pic.rk4 hi.1) h1 ((sg_iff (V.lt hi.1 (by norm_num) (by norm_num)) h1).1 h2)
  · clauses B G
    imps
    refine fun i hi j hj => ⟨fun hij h1 h2 => ?_, fun _ h1 h2 h3 => ?_⟩
    · exact V.pic.sel.first_lt ⟨i, hi⟩ ⟨j, hj⟩ (elL_of V hi h1) (elL_of V hj h2) (V.start_lt hij hj)
    · exact V.pic.sel.last_lt ⟨i, hi⟩ ⟨j, hj⟩ (elR_of V hi h1) (elR_of V hj h2) h3

/-! ### Bit 268435456 -/

include U

omit U in
/-- In L: "all starts after the second separator V follow a strict end V and cannot have label 21." -/
theorem no21L {s : P} (hs : s ∈ Q) (h1 : pt (E 1) < s) : lab cup Q s ≠ (2, 1) := by
  have K6 := V.six
  exact Base.no_21 V.ban V.isH (V.isEn (j := 1) (by omega)) hs (V.H_lt (by norm_num) (by omega) (by norm_num)) h1

/-- "If B has start label 21 then A must bear this label too. Indeed in the original family the role was repeated and V separates B from all later starts." -/
theorem twin (h : k.is .L = true) (h1 : lab cup Q (pt (S 1)) = (2, 1)) : lab cup Q (pt x) = (2, 1) := by
  have K6 := V.six
  have h2 := (V.iso.stuck.2.1 (pt (S 1)) (V.inS (by omega)))
  obtain ⟨s, hs, hne, e⟩ := h2
  rcases V.iso.iso0.start_cases hs with h3 | h3
  · rw [← h1, ← e, h3]
    rfl
  · exfalso
    obtain ⟨D, hD, hsD, hmin⟩ := mem_starts.1 hs
    rcases (U.L h).2 D hD with h4 | h4 | h4
    · obtain ⟨i, hi⟩ := h4 s hsD
      exact absurd h3 (not_lt.2 (hi ▸ V.iso.iso0.le_H i))
    · have e2 := image_eq_of_sub V.iso.six hD (A := fun i : Fin 6 => pt (.w 1 i)) h4
      have h5 : s ≤ pt (S 1) := hmin _ (e2 ▸ mem_image.2 ⟨0, mem_univ _, rfl⟩)
      obtain ⟨i, hi⟩ := h4 s hsD
      have h6 : pt (S 1) ≤ s := hi ▸ (le_of_six (V.path 1 (by omega)).mono i).1
      exact hne (le_antisymm h5 h6)
    · exact no21L V (V.pic.sub (Side.starts_pts hs)) (h4 s hsD) (e.trans h1)

theorem b28L_ok (h : k.is .L = true) : All (sem cup Q k pt) k.ctx.b28L := by
  have B := V.ban
  have G := V.gen
  have K6 := V.six
  have hV := V.isEn (j := 1) (by omega)
  unfold Ctx.b28L
  clauses B G
  imps
  refine ⟨twin V U h, fun j hj => ⟨⟨no21L V (V.mem _) ?_, ?_⟩, fun i _ _ h1 h2 => ?_⟩⟩
  · exact V.L_lt h (mem_rg.1 hj).1 (mem_rg.1 hj).2 (by norm_num)
  · exact hV.two_le B (V.mem _) (V.L_lt h (mem_rg.1 hj).1 (mem_rg.1 hj).2 (by norm_num))
  · exact or_iff_not_imp_left.2 fun h3 => (sg_iff h1 h2).2 (Base.cup_of_low B hV (V.mem _) (V.mem _) h1 h2 h3)

omit V U in
theorem mem_between {a b d : P} : d ∈ between Fam a b ↔ d ∈ pts Fam ∧ a < d ∧ d < b := mem_filter

/-- The barrier from the right at the last cup of R. -/
theorem Pict.barrierR (h : k.is .R = true) : Base.Barrier (P := Pᵒᵈ) (rev cup) Q (@between P _ Fam (pt H) (pt (S (k.K - 1))))
    fun i : Fin 6 => pt (.w (k.K - 1) i.rev) where
  six := (V.path (k.K - 1) (by have := V.six; omega)).dual
  mem := fun v hv => V.pic.sub ((mem_between (P := P)).1 hv).1
  gt := fun v hv => ((mem_between (P := P)).1 hv).2.2
  corner := fun v hv i hi => by
    have K6 := V.six
    have h2 := ((mem_between (P := P)).1 hv).2
    have h3 : pt (S (k.K - 1)) < pt (.w (k.K - 1) i.rev) := V.lt (by omega) (by
      have := Fin.lt_def.1 hi
      have h5 : ((5 : Fin 6) : ℕ) = 5 := rfl
      simp only [Fin.val_rev]
      omega) i.rev.2
    exact (U.R h).2 _ ((mem_between (P := P)).1 hv).1 _ (V.inP (by omega) i.rev.2) h2.1 h2.2 h3

omit U in
/-- Reflection of `Pict.late`: an end before the edge `a, a+1` of a path with `W ≥ 3`. -/
theorem Pict.late' {j f a : ℕ} (hj : j < k.K) (hf : f < k.K) (ha : a < 5) (h : pt (E f) < pt (.w j a))
    (h3 : 3 ≤ rkE cup Q (pt (.w j a)) (pt (.w j (a + 1)))) :
    cup (pt (E f)) (pt (.w j a)) (pt (.w j (a + 1))) ∧ 6 - a ≤ rkO cup Q (pt (E f)) (pt (.w j a)) := by
  have h1 : cup (pt (E f)) (pt (.w j a)) (pt (.w j (a + 1))) := Base.late_turn (P := Pᵒᵈ) (cup := rev cup) V.ban.dual (V.isEn hf) h h3
  have h2 : pt (.w j a) < pt (.w j (a + 1)) := V.lt hj (by omega) (by omega)
  have h4 := rkO_step V.rule (V.mem _) (V.mem _) (V.mem _) h h2 h1
  have h5 : 6 - (a + 1) ≤ rkO cup Q (pt (.w j a)) (pt (.w j (a + 1))) :=
    Base.Six.rkO_all V.rule (V.path j hj) (i := ⟨a, by omega⟩) (j := ⟨a + 1, by omega⟩) (Fin.lt_def.2 (Nat.lt_succ_self a))
  exact ⟨h1, by omega⟩

include hd

theorem b28arc_ok (h : k.is .R = true) {j : ℕ} (hj : j ∈ rg 1 (k.K - 1)) : All (sem cup Q k pt) (k.ctx.b28arc j) := by
  have B := V.ban
  have G := V.gen
  have K6 := V.six
  have hj := mem_rg.1 hj
  have hjK : j < k.K := by omega
  have qK : k.K - 1 < k.K := by omega
  have hU : IsSt cup Q (pt (S (k.K - 1))) := V.isSt qK
  have h6 := V.path j hjK
  have hlt : ∀ {i}, i < 6 → pt (.w j i) < pt (S (k.K - 1)) := fun hi => V.R_lt h hj.1 hj.2 hi
  have hHU := V.H_lt (j := k.K - 1) (i := 0) (by omega) qK (by norm_num)
  have m : ∀ {a b}, a < b → b < 6 → pt (.w j a) < pt (.w j b) := fun h1 h2 => V.lt hjK h1 h2
  have mq : ∀ {a}, 1 ≤ a → a < 6 → pt (S (k.K - 1)) < pt (.w (k.K - 1) a) := fun h1 h2 => V.lt qK h1 h2
  have chU : ∀ d ∈ pts Fam, pt H < d → d < pt (S (k.K - 1)) → cup (pt H) d (pt (S (k.K - 1))) := fun d hd' =>
    V.corner_chord hd (V.inP qK (by norm_num)) hHU (V.lt_p qK (by norm_num)) (U.R h).2 hd'
  have D := V.barrierR U h
  have inR : ∀ {i}, i < 6 → pt (.w j i) ∈ between Fam (pt H) (pt (S (k.K - 1))) := fun hi =>
    mem_between.2 ⟨V.inP hjK hi, V.H_lt hj.1 hjK hi, hlt hi⟩
  have h0 : pt (E j) < pt (S (k.K - 1)) := hlt (by norm_num)
  -- the reflected separation facts
  have r0 : ∀ i : Fin 6, i < 5 → ¬ cup (pt (.w j 3)) (pt (.w j 5)) (pt (.w (k.K - 1) i.rev)) := fun i =>
    D.skip0 (P := Pᵒᵈ) B.dual h6.dual (inR (i := 0) (by norm_num)) h0
  have r1 : ∀ i : Fin 6, i < 5 → ¬ cup (pt (.w j 3)) (pt (.w j 4)) (pt (.w (k.K - 1) i.rev)) := fun i =>
    D.skip1 (P := Pᵒᵈ) B.dual h6.dual (inR (i := 0) (by norm_num)) h0
  have r2 : cup (pt (.w j 2)) (pt (.w j 3)) (pt (.w (k.K - 1) 1)) → ∀ i : Fin 6, i < 4 → ¬ cup (pt (.w j 3)) (pt (.w (k.K - 1) 1)) (pt (.w (k.K - 1) i.rev)) :=
    fun hc i => D.deep (P := Pᵒᵈ) B.dual h6.dual (inR (i := 0) (by norm_num)) h0 hc
  have r3 : ¬ cup (pt (.w j 2)) (pt (.w j 3)) (pt (.w (k.K - 1) 1)) → 3 ≤ rkE cup Q (pt (.w j 2)) (pt (.w j 3)) :=
    D.cap (P := Pᵒᵈ) B.dual h6.dual (inR (i := 3) (by norm_num))
  have r4 : cup (pt (.w j 2)) (pt (.w j 3)) (pt (.w (k.K - 1) 1)) → ∀ w ∈ Q, pt (S j) < w → w < pt (S (k.K - 1)) → cup (pt (S j)) w (pt (S (k.K - 1))) :=
    fun hc w hw h1 h2 => D.under (P := Pᵒᵈ) V.pic.amb.dual h6.dual h0 hc hw h2 h1
  have r6 : ¬ cup (pt (.w 0 4)) (pt (.w j 2)) (pt (.w j 3)) → 3 ≤ rk (neg cup) Q (pt (.w j 2)) (pt (.w j 3)) :=
    V.barrier.cap B h6 (V.inT hj.1 hjK (by norm_num))
  have r5 : cup (pt (.w 0 4)) (pt (.w j 2)) (pt (.w j 3)) ∨ cup (pt (.w j 2)) (pt (.w j 3)) (pt (.w (k.K - 1) 1)) := by
    by_contra! hn
    have g1 := r6 hn.1
    have g2 := r3 hn.2
    have := B.caps (pt (.w j 2)) (pt (.w j 3))
    omega
  have rv : ∀ {a}, 1 ≤ a → a < 6 → ∃ i : Fin 6, i < 5 ∧ ((i.rev : Fin 6) : ℕ) = a := fun {a} h1 h2 =>
    ⟨⟨5 - a, by omega⟩, Fin.lt_def.2 (show 5 - a < 5 by omega), by simp only [Fin.val_rev]; omega⟩
  have rv' : ∀ {a}, 2 ≤ a → a < 6 → ∃ i : Fin 6, i < 4 ∧ ((i.rev : Fin 6) : ℕ) = a := fun {a} h1 h2 =>
    ⟨⟨5 - a, by omega⟩, Fin.lt_def.2 (show 5 - a < 4 by omega), by simp only [Fin.val_rev]; omega⟩
  have s23 : sgn cup (pt (.w j 2)) (pt (.w j 3)) (pt (.w (k.K - 1) 1)) ↔ cup (pt (.w j 2)) (pt (.w j 3)) (pt (.w (k.K - 1) 1)) :=
    sg_iff (m (by norm_num) (by norm_num)) ((hlt (by norm_num)).trans (mq le_rfl (by norm_num)))
  unfold Ctx.b28arc
  simp only [all_append]
  refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · clauses B G
    exact ⟨hU.two_le B (V.mem _) h0, edge_after B (V.pic.rk4 hjK) hU (hlt (by norm_num))⟩
  · clauses B G
    imps
    exact fun i _ _ h1 h2 => or_iff_not_imp_left.2 fun h3 => (sg_iff h1 h2).2 (Base.cup_of_low' B hU (V.mem _) (V.mem _) h1 h2 h3)
  · clauses B G
    imps
    intro t ht h1 h2
    have ht : 1 ≤ t ∧ t < k.K - 1 := mem_rg.1 ht
    exact Base.no_21' B hU (V.isSt (by omega)) (V.mem _) h2 (V.start_lt ht.2 qK) h1
  · clauses B G
    intro a ha
    have ha := mem_rg.1 ha
    obtain ⟨i, hi, e⟩ := rv ha.1 ha.2
    have h1 := mq ha.1 ha.2
    refine ⟨mt (sg_iff (m (by norm_num) (by norm_num)) (h0.trans h1)).1 (en_neg B (V.pic.rk5 hjK) (V.mem _) (h0.trans h1)),
      mt (sg_iff (m (by norm_num) (by norm_num)) (h0.trans h1)).1 (e ▸ r0 i hi),
      mt (sg_iff (m (by norm_num) (by norm_num)) ((hlt (by norm_num)).trans h1)).1 (e ▸ r1 i hi)⟩
  · clauses B G
    intro i hi hc
    have q := V.path (k.K - 1) qK
    have lq : ∀ {a b}, a < b → b < 6 → pt (.w (k.K - 1) a) < pt (.w (k.K - 1) b) := fun h1 h2 => V.lt qK h1 h2
    have iU := hlt hi
    have i1 := iU.trans (mq le_rfl (by norm_num))
    have hc := (sg_iff i1 (lq (by norm_num) (by norm_num))).1 hc
    have c3 := Ch.three B.rule (V.mem _) (V.mem _) (V.mem _) i1 (lq (by norm_num) (by norm_num)) hc
    have c4 := c3.extend B.rule (V.mem (.w (k.K - 1) 3)) (lq (by norm_num) (by norm_num)) (q.turn 1 2 3 (by decide) (by decide))
    have c5 := c4.extend B.rule (V.mem (.w (k.K - 1) 4)) (lq (by norm_num) (by norm_num)) (q.turn 2 3 4 (by decide) (by decide))
    have c6 := c5.extend B.rule (V.mem (.w (k.K - 1) 5)) (lq (by norm_num) (by norm_num)) (q.turn 3 4 5 (by decide) (by decide))
    have U5 := mq (a := 5) (by norm_num) (by norm_num)
    exact (U.R h).2 _ (V.inP hjK hi) _ (V.inP qK (i := 5) (by norm_num)) (V.H_lt hj.1 hjK hi) iU U5
      ((sg_iff iU U5).1 (paths_chord B (V.mem _) c6.toCc iU U5))
  · clauses B G
    have h4 : pt (.w 0 4) < pt H := V.lt (by omega) (by norm_num) (by norm_num)
    rw [s23, sg_iff (h4.trans (V.H_lt hj.1 hjK (by norm_num))) (m (by norm_num) (by norm_num))]
    exact ⟨or_iff_not_imp_left.2 r3, r5⟩
  · clauses B G
    imps
    intro a ha hc
    have ha := mem_rg.1 ha
    obtain ⟨i, hi, e⟩ := rv' ha.1 ha.2
    exact mt (sg_iff ((hlt (by norm_num)).trans (mq le_rfl (by norm_num))) (V.lt qK ha.1 ha.2)).1 (e ▸ r2 (s23.1 hc) i hi)
  · clauses B G
    imps
    exact fun i _ _ hc h1 h2 => (sg_iff h1 h2).2 (r4 (s23.1 hc) _ (V.mem i) h1 h2)
  · clauses B G
    imps
    intro f hf
    have hf : 1 ≤ f ∧ f < k.K - 1 := mem_rg.1 hf
    have hfK : f < k.K := by omega
    have w3 : 3 ≤ rkE cup Q (pt (.w j 3)) (pt (.w j 4)) := edge_after B (V.pic.rk4 hjK) hU (hlt (by norm_num))
    refine ⟨fun h1 h2 => ?_, fun h1 h2 => (V.late' hjK hfK (a := 2) (by norm_num) h1 h2).2, fun h1 => ?_, fun h1 => ?_⟩
    · exact (sg_iff h1 (m (by norm_num) (by norm_num))).2 (V.late' hjK hfK (a := 2) (by norm_num) h1 h2).1
    · exact (sg_iff h1 (m (by norm_num) (by norm_num))).2 (V.late' hjK hfK (a := 3) (by norm_num) h1 w3).1
    · exact (V.late' hjK hfK (a := 3) (by norm_num) h1 w3).2
  · clauses B G
    imps
    intro i hi hn
    push Not at hn
    obtain ⟨-, -, -, h1, h2⟩ := hn
    have h1 := V.kn_lt (by simpa using h1)
    have h2 := V.kn_lt (by simpa using h2)
    have h3 := V.H_lt (i := 0) hj.1 hjK (by norm_num)
    have key := fun g1 g2 => mid B (V.mem H) (V.mem (S (k.K - 1))) (V.mem (S j)) (V.mem i) h3 (hlt (by norm_num)) h1 h2
      (chU _ (V.inP hjK (by norm_num)) h3 (hlt (by norm_num))) (chU _ (V.live' hi) h1 h2) g1 g2
    refine ⟨fun g1 g2 => (key g1 g2).1, fun g1 g2 => ?_, fun g1 g2 => ?_⟩
    · exact (sg_iff h1 (key g1 g2).1).2 (key g1 g2).2.1
    · exact (sg_iff (key g1 g2).1 (hlt (by norm_num))).2 (key g1 g2).2.2
  · clauses B G
    imps
    have h3 := V.H_lt (i := 0) hj.1 hjK (by norm_num)
    exact Base.not_both B (V.mem H) (V.mem _) (V.mem (S (k.K - 1))) h3 (hlt (by norm_num)) (chU _ (V.inP hjK (by norm_num)) h3 (hlt (by norm_num)))

theorem b28_ok : All (sem cup Q k pt) k.ctx.b28 := by
  have B := V.ban
  have G := V.gen
  have K6 := V.six
  unfold Ctx.b28
  simp only [all_append, all_ite, all_flatMap]
  refine ⟨fun h => b28L_ok V U h, fun h => ⟨⟨?_, ?_⟩, fun j hj => b28arc_ok V hd U h hj⟩⟩
  · clauses B G
    have h1 := V.H_lt (j := 1) (i := 5) (by norm_num) (by omega) (by norm_num)
    have h2 := V.R_lt h (j := 1) (i := 5) (by norm_num) (by omega) (by norm_num)
    exact Base.corner_two' B (V.isEn (j := 1) (by omega)) (V.mem _) (V.mem _) h1 h2 (V.corner_chord hd (V.inP (by omega) (by norm_num))
      (V.H_lt (by omega) (by omega) (by norm_num)) (V.lt_p (by omega) (by norm_num)) (U.R h).2 (V.inP (by omega) (by norm_num)) h1 h2)
  · clauses B G
    have hU : IsSt cup Q (pt (S (k.K - 1))) := V.isSt (by omega)
    have key : ∀ j < k.K - 1, labR cup Q (pt (E j)) ≠ (1, 1) := fun j hj e => by
      have h1 : pt (E j) < pt (S (k.K - 1)) := by
        rcases Nat.eq_zero_or_pos j with rfl | h0
        · exact V.H_lt (by omega) (by omega) (by norm_num)
        · exact V.R_lt h h0 hj (by norm_num)
      have := Base.not_11 B hU (V.mem _) h1
      rw [e] at this
      norm_num at this
    intro j hj
    by_cases h1 : j < k.K - 1
    · exact key j h1
    · obtain rfl : j = k.K - 1 := by omega
      obtain ⟨q, hq, hqp, e⟩ := V.repE
      have h2 := (U.R h).1
      rw [h2, ← e]
      exact key q (by
        have : q ≠ k.K - 1 := fun e => hqp.ne (e ▸ h2)
        omega)

end Heptagon.Cover21.Isolated
