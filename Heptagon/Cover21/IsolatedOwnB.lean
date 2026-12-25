/-
Copyright (c) 2026 Wilhelm Klopp. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AI systems (Claude, by Anthropic), directed by Wilhelm Klopp
-/
module

public import Heptagon.Cover21.IsolatedOwnA

/-!
# isolated.py: bits 32768, 131072 and 262144

After "Twenty-one points meet every six-cup, and ES(7) at most 66" (hexagonmath.org/2612.07818); check/details/isolated.md, "A single isolated cup".

`b15_ok`: the mixed calculation on the chord `H, p` and the terminal caps at `p`. `b17_ok`: label transitions, a strict end before a strict start, unique labels.
`b18_ok`: separation at the isolated cup (`Barrier`, IsoSep.lean); `front_ok` and `sep_ok` are stated for any isolated cup, for the use at the second one.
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

/-- Equal labels, equal diagrams in the first two columns. -/
theorem cellR_congr {a b : P} (h : labR cup Q a = labR cup Q b) {n : ℕ} (hn : 1 ≤ n) (h2 : CellR cup Q a 2 n) : CellR cup Q b 2 n :=
  (cellR_two hn).2 (h ▸ (cellR_two hn).1 h2)

theorem cell_congr {a b : P} (h : lab cup Q a = lab cup Q b) {n : ℕ} (hn : 1 ≤ n) (h2 : Cell cup Q a 2 n) : Cell cup Q b 2 n :=
  (cell_two hn).2 (((cell_two hn).1 h2).trans (congrArg Prod.snd h).le)

variable (V : Pict cup Q k pt Fam p)

include V

/-- Every live point strictly between `H` and `p` is below the chord. -/
theorem Pict.below (hd : k.det = 1) {i : Nm} (hi : i ∈ k.names) (h1 : pt H < pt i) (h2 : pt i < p) : cup (pt H) (pt i) p :=
  V.chord hd _ (V.live i hi) h1 h2

theorem Pict.kn_lt {i j : Nm} (h : k.ctx.kn i j = true) : pt i < pt j := lt_of_kn V.gen h

/-- The mixed calculation for the clauses `mixC`. -/
theorem mixC_ok {m : ℕ} (hm : m < k.K) {u i j : Nm} {g : Clause} (hi : pt i < p) (hj : pt j < p) (ci : pt u < pt i → cup (pt u) (pt i) p)
    (cj : pt u < pt j → cup (pt u) (pt j) p) (hg : ¬ pt u < pt j → Good (sem cup Q k pt) g) : All (sem cup Q k pt) (k.ctx.mixC m u i j g) := by
  have B := V.ban
  have G := V.gen
  unfold Ctx.mixC
  clauses B G
  simp only [V.last_iff hm]
  by_cases huj : pt u < pt j
  · by_cases h : pt (E m) = p ∧ 3 ≤ rk cup Q (pt u) (pt i) ∧ 3 ≤ rkO cup Q (pt j) (pt (E m))
    · obtain ⟨hp, h1, h2⟩ := h
      rw [hp] at h2 ⊢
      have hu := (rk_mem (c := cup) (Q := Q) (x := pt u) (y := pt i) (le_trans (by norm_num) h1)).2.2
      obtain ⟨g1, g2, g3⟩ := mid B (V.mem u) V.pQ (V.mem i) (V.mem j) hu hi huj hj (ci hu) (cj huj) h1 h2
      have g2 := (sg_iff huj g1).2 g2
      have g3 := (sg_iff g1 hi).2 g3
      tauto
    · tauto
  · have := hg huj
    tauto

/-! ### Bit 32768 -/

theorem b15_ok (hd : k.det = 1) : All (sem cup Q k pt) k.ctx.b15 := by
  have B := V.ban
  have G := V.gen
  have hr := V.rule
  have K6 := V.six
  unfold Ctx.b15
  rw [all_append]
  constructor
  · clauses B G
    imps
    refine fun t ht v hv _ h1 h2 => or_iff_not_imp_right.2 fun h => ?_
    have ht := mem_rg.1 ht
    have hvp := h2.trans (V.lt_p ht.2 (by norm_num))
    have g1 := rkE_step hr (V.mem H) (V.mem v) (V.mem (S t)) h1 h2 (mt (sg_iff h1 h2).2 h)
    have g2 := (V.isSt ht.2).two_le B (V.mem v) h2
    exact ⟨pt v, Base.two_le_rkO hr (V.mem _) (V.mem _) V.pQ h1 hvp (V.below hd (Pict.mem_live.1 hv).1 h1 hvp), by omega⟩
  · rw [all_flatMap]
    intro m hm
    have hm := mem_rg.1 hm
    have hmK : m < k.K := hm.2
    simp only [all_append]
    constructor
    · simp only [all_flatMap, all_ite', all_append]
      intro i hi hni
      push Not at hni
      obtain ⟨-, hiE, hk⟩ := hni
      have hHi := V.kn_lt (by simpa using hk)
      have hin := (Pict.mem_live.1 hi).1
      refine ⟨⟨fun j hj hnj => ?_, ?_⟩, ?_⟩
      · push Not at hnj
        obtain ⟨-, hjE, -, hk'⟩ := hnj
        have hHj := V.kn_lt (by simpa using hk')
        have hjn := (Pict.mem_live.1 hj).1
        by_cases hp : pt (E m) = p
        · have hip := V.live_lt hi hmK hp hiE
          have hjp := V.live_lt hj hmK hp hjE
          exact mixC_ok V hmK hip hjp (fun h => V.below hd hin h hip) (fun h => V.below hd hjn h hjp) fun h => absurd hHj h
        · unfold Ctx.mixC
          clauses B G
          simp only [V.last_iff hmK]
          simp [hp]
      · clauses B G
        simp only [V.last_iff hmK]
        imps
        intro hp
        rw [hp]
        have hip := V.live_lt hi hmK hp hiE
        exact Base.not_both B (V.mem _) (V.mem _) V.pQ hHi hip (V.below hd hin hHi hip)
      · clauses B G
        simp only [V.last_iff hmK]
        imps
        intro _ hp
        rw [hp]
        have hip := V.live_lt hi hmK hp hiE
        by_cases h : 3 ≤ rkO cup Q (pt i) p
        · exact Or.inl h
        · refine Or.inr fun h2 => ⟨p, one_le_rkO (V.mem _) V.pQ hip, Base.cap_two' B h2 (V.mem _) hip h⟩
    · simp only [all_flatMap, all_append, all_ite']
      intro j hj
      have hj := mem_rg.1 hj
      have hjK : j < k.K := hj.2
      have hHs := V.H_lt (j := j) (i := 0) (by omega) hjK (by norm_num)
      have hsp := V.lt_p (i := 0) hjK (by norm_num)
      have hzp := V.lt_p (i := 4) hjK (by norm_num)
      refine ⟨?_, fun i hi hij => ?_⟩
      · clauses B G
        simp only [V.last_iff hmK]
        by_cases hp : pt (E m) = p
        swap
        · simp [hp]
        simp only [hp, not_true, false_or]
        imps
        refine ⟨fun h => ⟨pt H, by omega, V.isH.two_le B (V.mem _) hHs⟩, fun h => ?_, fun h => ?_⟩
        · obtain ⟨i, hi, h1, h2⟩ := V.repE
          rcases Nat.eq_zero_or_pos i with rfl | h0
          · exact cellR_congr h2 (by norm_num) V.BH
          · have h3 := V.H_lt h0 hi (i := 5) (by norm_num)
            have h4 := (mid_sec B (V.mem H) V.pQ (V.isSt hjK) (V.isEn hi) hHs hsp h3 h1 (V.below hd (Pict.names_w hjK (by norm_num)) hHs hsp)
              (V.below hd (Pict.names_w hi (by norm_num)) h3 h1) h (three_le_rkO_of_labR hr (V.mem _) V.pQ h1 h2)).2
            exact (cellR_two (by norm_num)).2 (h2 ▸ h4)
        · have key := Base.pre_of B h (V.path j hjK) hzp
          exact or_iff_not_imp_left.2 fun h1 => or_iff_not_imp_left.2 fun h2 => key h1 h2
      · have hi := mem_rg.1 hi
        have hiK : i < k.K := hi.2
        have hqp := V.lt_p (i := 4) hiK (by norm_num)
        clauses B G
        simp only [V.last_iff hmK]
        by_cases hp : pt (E m) = p
        swap
        · simp [hp]
        simp only [hp, not_true, false_or]
        imps
        refine fun h h1 => or_iff_not_imp_left.2 fun h2 h3 => ?_
        exact (sg_iff h1 hqp).2 (Base.pen_of B h (V.pic.rk4 hjK) h3 h1 hqp h2)

/-! ### Bit 131072 -/

omit V in
theorem trans_ok (B : Ban cup Q) (G : Gen cup Q k.frame pt) (r : Bool) (i j : Nm) : All (sem cup Q k pt) (k.ctx.transC r i j) := by
  unfold Ctx.transC
  cases r
  · simp only [Bool.false_eq_true, ite_false]
    clauses B G
    imps
    refine fun n _ => ⟨fun h1 h2 => or_iff_not_imp_left.2 fun h3 => ?_, fun h1 h2 => or_iff_not_imp_left.2 fun h3 => ?_⟩
    · exact Base.trans_two B (G.mem _) h1 h2 h3
    · exact Base.trans_three B h1 h2 h3
  · simp only [ite_true]
    clauses B G
    imps
    refine fun n _ => ⟨fun h1 h2 => or_iff_not_imp_left.2 fun h3 => ?_, fun h1 h2 => or_iff_not_imp_left.2 fun h3 => ?_⟩
    · exact Base.trans_two' B (G.mem _) h1 h2 h3
    · exact Base.trans_three' B h1 h2 h3

theorem low_ok (hd : k.det = 1) {i j : ℕ} (hi : i ∈ rg 1 k.K) (hj : j ∈ rg 1 k.K) : All (sem cup Q k pt) (k.ctx.lowC i j) := by
  have B := V.ban
  have G := V.gen
  have hi := mem_rg.1 hi
  have hj := mem_rg.1 hj
  have hs := V.isSt hi.2
  have he := V.isEn hj.2
  have hsp := V.lt_p (i := 0) hi.2 (by norm_num)
  have hHs := V.H_lt (i := 0) hi.1 hi.2 (by norm_num)
  have hHe := V.H_lt (i := 5) hj.1 hj.2 (by norm_num)
  have cs := V.below hd (Pict.names_w hi.2 (by norm_num)) hHs hsp
  unfold Ctx.lowC
  clauses B G
  imps
  refine ⟨⟨⟨fun h => ?_, fun h h1 => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩, fun t ht hti => ⟨⟨fun h => ?_, fun h => ?_⟩, fun u hu hut h => ?_⟩⟩,
    fun f hf _ => ⟨⟨fun h1 h2 => ?_, fun h1 h2 => ?_⟩, fun g hg _ h1 h2 h3 => ?_⟩⟩
  · exact or_iff_not_imp_right.2 fun h2 => Base.low_low B hs he (V.mem _) V.pQ hHe h hsp cs h2
  · have := Base.not_11 B hs (V.mem _) h
    rw [h1] at this
    norm_num at this
  · exact or_iff_not_imp_left.2 fun h2 => (sg_iff hHe h).2 (Base.low_cup B hs (V.mem _) V.pQ hHe h hsp cs h2)
  · exact or_iff_not_imp_left.2 fun h2 => mt (sg_iff hHe h).1 (Base.turn_neg B he (V.mem _) (V.mem _) hHe h h2)
  · have hep := h.trans hsp
    exact or_iff_not_imp_left.2 fun h2 => Base.low_three B hs he (V.mem _) V.pQ hHe h hep (V.below hd (Pict.names_w hj.2 (by norm_num)) hHe hep) h2
  · have ht := mem_rg.1 ht
    exact or_iff_not_imp_left.2 fun h2 => (Base.one_two B he hs (V.isSt ht.2) h (V.start_lt (not_le.1 hti) ht.2) h2).1
  · have ht := mem_rg.1 ht
    exact or_iff_not_imp_left.2 fun h2 => (Base.one_two B he hs (V.isSt ht.2) h (V.start_lt (not_le.1 hti) ht.2) h2).2.1
  · have ht := mem_rg.1 ht
    have hu := mem_rg.1 hu
    have g1 := V.start_lt (not_le.1 hti) ht.2
    have g2 := V.start_lt (not_le.1 hut) hu.2
    exact or_iff_not_imp_left.2 fun h2 => (sg_iff g1 g2).2 (Base.one_three B he hs (V.isSt ht.2) (V.isSt hu.2) h g1 g2 h2)
  · have hf := mem_rg.1 hf
    exact or_iff_not_imp_left.2 fun h3 => (Base.one_two' B hs (V.isEn hf.2) he h2 h1 h3).2.1
  · have hf := mem_rg.1 hf
    exact or_iff_not_imp_left.2 fun h3 => (sg_iff hHe h1).2 (Base.one_corner B V.isH he (V.isEn hf.2) hs hHe h1 h2 h3)
  · have hf := mem_rg.1 hf
    have hg := mem_rg.1 hg
    exact or_iff_not_imp_left.2 fun h4 => (sg_iff h1 h2).2 (Base.one_three' B hs (V.isEn hg.2) (V.isEn hf.2) he h3 h2 h1 h4)

/-- "Outside protected positions a unique end label means the same row supplies the sole required repeat of L(x). A unique start label requires the path ending at p
or a repeat of R(p)." -/
theorem unique_ok (R : PredH cup Q k pt p) (h8 : 8 ≤ k.K) {i : ℕ} (hi : i ∈ rg 1 k.K) (hg : k.ctx.guarded i = false) :
    All (sem cup Q k pt) (k.ctx.uniqueC i) := by
  have hi := mem_rg.1 hi
  have hiK : i < k.K := hi.2
  obtain ⟨l, hl, hp⟩ := V.p_end
  obtain ⟨n, h0, hn, e1⟩ := V.repS
  obtain ⟨q, hq, hqp, e2⟩ := V.repE
  have hql : q ≠ l := fun e => hqp.ne (e ▸ hp)
  unfold Ctx.uniqueC
  simp only [all_append]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [all_flatMap]
    exact fun _ _ => def_ok _
  · rw [all_flatMap]
    exact fun _ _ => def_ok _
  · simp only [all_flatMap, all_cons, all_nil, and_true]
    refine fun t _ => ⟨?_, ?_⟩
    · simp only [good_append, good_cons, good_nil, good_map, or_false, tr_not, tr_tag', tr_tag, sem_both, mem_others, or_assoc]
      by_contra! h
      obtain ⟨g1, g2, g3⟩ := h
      have g3 : lab cup Q (pt (S i)) ≠ lab cup Q (pt x) := fun e => g3 _ (V.labS_mem hiK) rfl e.symm
      have hli : pt (E i) ≠ p := fun e => g2 q ⟨hq, fun e' => hqp.ne (e' ▸ e)⟩ (e2.trans (e ▸ g1))
      have hl' : l ≠ i := fun e => hli (e ▸ hp)
      obtain ⟨k1, k2⟩ := keep_of V hi.1 hiK hli ((tr_repX V).2 ⟨n, hn, fun e => g3 (e ▸ e1), h0.ne', e1⟩) fun j hj hne hj' =>
        (tr_repP V hj).2 ⟨q, hq, fun e => hqp.ne (e ▸ hj'), fun e => g2 l ⟨hl, hl'⟩ ((congrArg _ hp).trans (e2.symm.trans (e ▸ g1))), e2.trans (by rw [hj'])⟩
      obtain ⟨j, hj, e⟩ := (R.pred h8 i hiK hi.1 hg k1 k2).2
      exact g2 j ⟨j.2, fun e => hj (Fin.ext e)⟩ (e.trans g1)
    · simp only [good_append, good_cons, good_nil, good_map, or_false, tr_not, tr_tag', tr_tag, mem_others, or_assoc]
      by_contra! h
      obtain ⟨g1, g2, g3, g4⟩ := h
      have hli : pt (E i) ≠ p := mt (V.last_iff hiK).2 g3
      have hl' : l ≠ i := fun e => hli (e ▸ hp)
      have g5 : labR cup Q (pt (E i)) ≠ labR cup Q p := fun e => by
        refine g4 ⟨both (both (last l) (tag true (E i) (labR cup Q (pt (E i))))) (tag true (E l) (labR cup Q (pt (E i)))), ?_, ?_⟩
        · exact List.mem_flatMap.2 ⟨l, mem_others.2 ⟨hl, hl'⟩, List.mem_map.2 ⟨_, V.labE_mem hiK, rfl⟩⟩
        · rw [sem_both, sem_both, tr_tag', tr_tag', hp]
          exact ⟨⟨(V.last_iff hl).2 hp, rfl⟩, e.symm⟩
      obtain ⟨k1, k2⟩ := keep_of V hi.1 hiK hli ((tr_repX V).2 ⟨n, hn, fun e => g2 0 ⟨by omega, by omega⟩ (e1.symm.trans (e ▸ g1)), h0.ne', e1⟩)
        fun j hj hne hj' => (tr_repP V hj).2 ⟨q, hq, fun e => hqp.ne (e ▸ hj'), fun e => g5 (e ▸ e2), e2.trans (by rw [hj'])⟩
      obtain ⟨j, hj, e⟩ := (R.pred h8 i hiK hi.1 hg k1 k2).1
      exact g2 j ⟨j.2, fun e => hj (Fin.ext e)⟩ (e.trans g1)

theorem b17_ok (hd : k.det = 1) (R : PredH cup Q k pt p) : All (sem cup Q k pt) k.ctx.b17 := by
  unfold Ctx.b17
  simp only [all_append, all_flatMap, all_ite, all_ite']
  refine ⟨⟨fun r _ i _ j _ _ => trans_ok V.ban V.gen r _ _, fun i hi j hj => low_ok V hd hi hj⟩, fun h i hi hg => ?_⟩
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact unique_ok V R h.1 hi (by simpa using hg)

/-! ### Bit 262144 -/

omit V in
/-- The clauses for an isolated cup `h` before the live points of `T`. -/
theorem front_ok (B : Ban cup Q) (G : Gen cup Q k.frame pt) {h : ℕ} {T : Finset P} (D : Base.Barrier cup Q T fun i : Fin 6 => pt (.w h i))
    (hT : ∀ z ∈ k.ctx.live, pt (E h) < pt z → pt z ∈ T) : All (sem cup Q k pt) (k.ctx.frontC h) := by
  unfold Ctx.frontC
  clauses B G
  intro z hz h1
  have h1 := lt_of_kn G h1
  have h2 : pt (.w h 3) < pt (.w h 4) := D.six.mono (a := 3) (b := 4) (by decide)
  have h3 : pt (.w h 4) < pt (.w h 5) := D.six.mono (a := 4) (b := 5) (by decide)
  exact mt (sg_iff h2 (h3.trans h1)).1 (D.pen B (hT z hz h1))

theorem sep_ok {h j : ℕ} {T : Finset P} (D : Base.Barrier cup Q T fun i : Fin 6 => pt (.w h i)) (hj : j < k.K) (hT : ∀ i < 6, pt (.w j i) ∈ T) :
    All (sem cup Q k pt) (k.ctx.sepC h j) := by
  have B := V.ban
  have G := V.gen
  have h6 := V.path j hj
  have h0 : pt (E h) < pt (S j) := D.gt _ (hT 0 (by norm_num))
  have ha : ∀ a < 5, pt (.w h a) < pt (E h) := fun a ha => D.six.mono (a := ⟨a, by omega⟩) (b := 5) (Fin.lt_def.2 ha)
  have h02 : pt (.w j 0) < pt (.w j 2) := V.lt hj (by norm_num) (by norm_num)
  have h12 : pt (.w j 1) < pt (.w j 2) := V.lt hj (by norm_num) (by norm_num)
  have h23 : pt (.w j 2) < pt (.w j 3) := V.lt hj (by norm_num) (by norm_num)
  have h01 : pt (.w j 0) < pt (.w j 1) := V.lt hj (by norm_num) (by norm_num)
  have h4 := (ha 4 (by norm_num)).trans (h0.trans h02)
  unfold Ctx.sepC
  clauses B G
  have e1 : ¬ cup (pt (.w h 4)) (pt (.w j 2)) (pt (.w j 3)) → 3 ≤ rk (neg cup) Q (pt (.w j 2)) (pt (.w j 3)) := D.cap B h6 (hT 2 (by norm_num))
  have e2 : ∀ a : Fin 6, a < 5 → ¬ cup (pt (.w h a)) (pt (.w j 0)) (pt (.w j 2)) := fun a => D.skip0 B h6 (hT 5 (by norm_num)) h0
  have e3 : ∀ a : Fin 6, a < 5 → ¬ cup (pt (.w h a)) (pt (.w j 1)) (pt (.w j 2)) := fun a => D.skip1 B h6 (hT 5 (by norm_num)) h0
  have e4 : cup (pt (.w h 4)) (pt (.w j 2)) (pt (.w j 3)) → ∀ w ∈ Q, pt (E h) < w → w < pt (E j) → cup (pt (E h)) w (pt (E j)) :=
    fun hc w hw h1 h2 => D.under V.pic.amb h6 h0 hc hw h1 h2
  refine ⟨⟨?_, fun a h5 => ⟨?_, ?_⟩⟩, fun i _ _ => ?_⟩
  · rw [sg_iff h4 h23]
    exact or_iff_not_imp_left.2 e1
  · exact mt (sg_iff ((ha a h5).trans h0) h02).1 (e2 ⟨a, by omega⟩ (Fin.lt_def.2 h5))
  · exact mt (sg_iff ((ha a h5).trans (h0.trans h01)) h12).1 (e3 ⟨a, by omega⟩ (Fin.lt_def.2 h5))
  · imps
    exact fun h h1 h2 => (sg_iff h1 h2).2 (e4 ((sg_iff h4 h23).1 h) _ (V.mem i) h1 h2)

/-- The barrier at `H`. -/
theorem Pict.barrier : Base.Barrier cup Q ((pts Fam).filter (pt H < ·)) fun i : Fin 6 => pt (.w 0 i) where
  six := V.path 0 (by have := V.six; omega)
  mem := fun v hv => V.pic.sub (mem_filter.1 hv).1
  gt := fun v hv => (mem_filter.1 hv).2
  corner := fun v hv i hi => V.iso.corner _ (V.inP (by have := V.six; omega) i.2) _ (mem_filter.1 hv).1
    (V.lt (by have := V.six; omega) (Fin.lt_def.1 hi) (by norm_num)) (mem_filter.1 hv).2

theorem Pict.inT {j i : ℕ} (h0 : 0 < j) (hj : j < k.K) (hi : i < 6) : pt (.w j i) ∈ (pts Fam).filter (pt H < ·) :=
  mem_filter.2 ⟨V.inP hj hi, V.H_lt h0 hj hi⟩

/-- "Finally D(c,d)≥3 implies [c,d,t] positive at any later start t ... So I(d,t)≥4. The same argument on b,c". -/
theorem Pict.late {j i a : ℕ} (hj : j < k.K) (hi : i < k.K) (ha : a < 5) (h : pt (.w j (a + 1)) < pt (S i))
    (h3 : 3 ≤ rk (neg cup) Q (pt (.w j a)) (pt (.w j (a + 1)))) :
    cup (pt (.w j a)) (pt (.w j (a + 1))) (pt (S i)) ∧ a + 2 ≤ rk cup Q (pt (.w j (a + 1))) (pt (S i)) := by
  have h1 := Base.late_turn V.ban (V.isSt hi) h h3
  have h2 : pt (.w j a) < pt (.w j (a + 1)) := V.lt hj (by omega) (by omega)
  have h4 := rk_step V.rule (V.mem _) (V.mem _) (V.mem _) h2 h h1
  have h5 : a + 1 ≤ rk cup Q (pt (.w j a)) (pt (.w j (a + 1))) :=
    Base.Six.rk_all V.rule (V.path j hj) (i := ⟨a, by omega⟩) (j := ⟨a + 1, by omega⟩) (Fin.lt_def.2 (Nat.lt_succ_self a))
  exact ⟨h1, by omega⟩

theorem b18arc_ok {j : ℕ} (hj : j ∈ rg 1 k.K) : All (sem cup Q k pt) (k.ctx.b18arc j) := by
  have B := V.ban
  have G := V.gen
  have K6 := V.six
  have hj := mem_rg.1 hj
  have hjK : j < k.K := hj.2
  have h0 := V.H_lt (i := 0) hj.1 hjK (by norm_num)
  have h23 : pt (.w j 2) < pt (.w j 3) := V.lt hjK (by norm_num) (by norm_num)
  have h12 : pt (.w j 1) < pt (.w j 2) := V.lt hjK (by norm_num) (by norm_num)
  unfold Ctx.b18arc
  simp only [all_append]
  refine ⟨⟨⟨sep_ok V V.barrier hjK fun i hi => V.inT hj.1 hjK hi, ?_⟩, ?_⟩, ?_⟩
  · clauses B G
    intro a ha
    have h1 : pt (.w 0 a) < pt H := V.lt (by omega) ha (by norm_num)
    exact mt (sg_iff (h1.trans h0) (V.lt hjK (by norm_num) (by norm_num))).1 (st_neg B (V.pic.rkO1 hjK) (V.mem _) (h1.trans h0))
  · clauses B G
    imps
    refine fun i hi _ => ?_
    have hi := mem_rg.1 hi
    refine ⟨fun h h3 => ?_, fun h h3 => (V.late hjK hi.2 (a := 2) (by norm_num) h h3).2, fun h => ?_, fun h => ?_⟩
    · exact (sg_iff h23 h).2 (V.late hjK hi.2 (a := 2) (by norm_num) h h3).1
    · exact (sg_iff h12 h).2 (V.late hjK hi.2 (a := 1) (by norm_num) h (V.bc hj.1 hjK)).1
    · exact (V.late hjK hi.2 (a := 1) (by norm_num) h (V.bc hj.1 hjK)).2
  · clauses B G
    imps
    refine fun f hf _ t ht h h1 h2 h3 => ?_
    have hf := mem_rg.1 hf
    have ht := mem_rg.1 ht
    have h4 : pt (.w 0 4) < pt H := V.lt (by omega) (by norm_num) (by norm_num)
    have hc := (sg_iff (h4.trans (h0.trans (V.lt hjK (by norm_num) (by norm_num)))) h23).1 h
    have hfe := (rkO_mem (cup := cup) (Q := Q) (x := pt (E f)) (y := pt (E j)) (le_trans (by norm_num) h2)).2.2
    have key := fun w hw1 hw2 => V.barrier.under V.pic.amb (V.path j hjK) h0 hc (V.mem w) hw1 hw2
    have hHt := V.H_lt (i := 0) ht.1 ht.2 (by norm_num)
    have hHf := V.H_lt (i := 5) hf.1 hf.2 (by norm_num)
    exact (mid B (V.mem H) (V.mem (E j)) (V.mem (S t)) (V.mem (E f)) hHt h3 hHf hfe (key _ hHt h3) (key _ hHf hfe) h1 h2).1

theorem b18_ok : All (sem cup Q k pt) k.ctx.b18 := by
  have B := V.ban
  have G := V.gen
  have K6 := V.six
  unfold Ctx.b18
  simp only [all_append]
  refine ⟨⟨front_ok B G V.barrier fun z hz h => mem_filter.2 ⟨V.live' hz, h⟩, ?_⟩, ?_⟩
  · clauses B G
    imps
    refine fun i _ _ j _ _ h1 h2 h3 => ?_
    have h4 : pt (.w 0 4) < pt H := V.lt (by omega) (by norm_num) (by norm_num)
    have h5 := (rkO_mem (cup := cup) (Q := Q) (x := pt i) (y := pt j) (by omega)).2.2
    exact Base.front B (V.pic.rk5 (j := 0) (by change 0 < k.K; omega)) h1 h2 ((sg_iff (h4.trans h1) h5).1 h3)
  · rw [all_flatMap]
    exact fun j hj => b18arc_ok V hj

end Heptagon.Cover21.Isolated
