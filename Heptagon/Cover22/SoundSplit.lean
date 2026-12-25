/-
Copyright (c) 2026 Wilhelm Klopp. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AI systems (Claude, by Anthropic), directed by Wilhelm Klopp
-/
module

public import Heptagon.Cover22.SoundMove

/-!
# The clauses of the split hold in the picture

After "Twenty-two points meet every six-cup, and an upper bound for the convex heptagon problem" (hexagonmath.org/2612.07752).

`SpG`: the names of the split are placed at a genuine split of `F` at `H`. `SpS`: family S. `SpT`: families T, D, C. What concerns one
side is proved for the left side over any order (`path_sem`, `dense_sem`, `fans_sem`) and used over `Pᵒᵈ` for the right side; `S` is the sign
in any form that is equivalent to `sgn cup`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

@[expose] public section

open Finset

namespace Heptagon.Cover22

open FourCap Heptagon.Cnf

/-! ### One side, over any order -/

section Generic

variable {P : Type*} [LinearOrder P] {cup : P → P → P → Prop} [∀ a b c, Decidable (cup a b c)] {Q : Finset P}
  {F : Finset (Finset P)} {H : P}

theorem sg_flip (a b c : P) : sgn cup a b c ↔ sgn cup c b a := by
  rw [sg_swap, sg_swap', sg_swap]

/-- A start with positive second digit has first digit 3 if the cell (1,3) is there. -/
theorem high_iff (B : Ban cup Q) {x : P} (h : IsSt cup Q x) : Cell cup Q x 1 3 ↔ (lab cup Q x).1 = 3 := by
  rw [cell_one (by norm_num)]
  have := h.hgt_le B
  change _ ↔ hgt cup Q x = 3
  omega

theorem paths_six (hF : SixCups cup Q F) {k : ℕ} {r : Fin k → Fin 6 → P} (h : Paths cup Q F H r) (j : Fin k) :
    Six cup Q (r j) := (h.six j).six (Side.pts_sub (Side.six_left hF))

theorem path_sem (A : Ambient cup Q) (hF : SixCups cup Q F) {k : ℕ} {r : Fin k → Fin 6 → P} (h : Paths cup Q F H r)
    (S : P → P → P → Prop) (hS : ∀ a b c, S a b c ↔ sgn cup a b c) {i j : Fin k} (hij : i ≠ j) (hH : ∀ m, r j m < H) :
    r i 4 ≠ r j 4 ∧ r i 5 ≠ r j 5 ∧ (r i 5 < r j 5 → r i 4 < r j 4) ∧ (r i 4 < r j 4 → S (r i 4) (r j 4) H) ∧
    (Cell cup Q (r i 0) 1 3 → Cell cup Q (r j 0) 1 3 → r i 0 < r j 0 → r i 1 < r j 1) ∧
    (¬ 2 ≤ rk (neg cup) Q (r i 2) (r i 3) → ¬ 2 ≤ rk (neg cup) Q (r j 2) (r j 3) → r i 2 ≠ r j 2) ∧
    (2 ≤ rk (neg cup) Q (r i 2) (r i 3) → 2 ≤ rk (neg cup) Q (r j 2) (r j 3) → r i 3 ≠ r j 3) ∧
    (r i 1 = r j 1 → ¬ (S (r i 0) (r i 1) (r j 2) ∧ S (r j 0) (r j 1) (r i 2))) ∧
    (r i 2 = r j 2 → ¬ (S (r i 1) (r i 2) (r j 3) ∧ S (r j 1) (r j 2) (r i 3))) ∧
    (r i 3 = r j 3 → ¬ (S (r i 2) (r i 3) (r j 4) ∧ S (r j 2) (r j 3) (r i 4))) := by
  have B := A.ban
  have hi := (h.six i).mono
  have hj := (h.six j).mono
  have si := (paths_six hF h i).isSt A.rule
  have sj := (paths_six hF h j).isSt A.rule
  simp only [hS]
  refine ⟨h.pen_ne i j hij, h.end_ne i j hij, h.pen_lt i j, fun h1 => (sg_iff h1 (hH 4)).2 (h.pen_turn i j h1),
    fun h1 h2 => h.high_lt i j ((high_iff B si).1 h1) ((high_iff B sj).1 h2),
    fun h1 h2 => h.c_ne i j hij (not_le.1 h1) (not_le.1 h2), h.z_ne i j hij, fun he => ?_, fun he => ?_, fun he => ?_⟩
  · exact cross_sg (hi (by decide)) (hi (by decide)) (hj (by decide)) (hj (by decide))
      (fun e => by
        have h1 := h.cross_b i j hij e
        rw [← e] at h1
        exact not_and_or.2 h1) he
  · exact cross_sg (hi (by decide)) (hi (by decide)) (hj (by decide)) (hj (by decide))
      (fun e => by
        have h1 := h.cross_c i j hij e
        rw [← e] at h1
        exact not_and_or.2 h1) he
  · exact cross_sg (hi (by decide)) (hi (by decide)) (hj (by decide)) (hj (by decide))
      (fun e => by
        have h1 := h.cross_z i j hij e
        rw [← e] at h1
        exact not_and_or.2 h1) he

theorem high_sem (A : Ambient cup Q) (hF : SixCups cup Q F) {k : ℕ} {r : Fin k → Fin 6 → P} (h : Paths cup Q F H r)
    (i : Fin k) (h1 : Cell cup Q (r i 0) 1 3) : 4 ≤ rk (neg cup) Q (r i 0) (r i 1) :=
  h.high_rank i ((high_iff A.ban ((paths_six hF h i).isSt A.rule)).1 h1)

theorem dense_sem (A : Ambient cup Q) (hF : SixCups cup Q F) {k : ℕ} {r : Fin k → Fin 6 → P} (h : Paths cup Q F H r)
    {i j : Fin k} (hij : i ≠ j) :
    r i 4 ≠ r j 5 ∧ (r j 5 < r i 1 → 3 ≤ rk (neg cup) Q (r i 1) (r i 2)) ∧ (Cell cup Q (r i 0) 1 3 → r i 1 ≠ r j 0) ∧
    (lab cup Q (r i 0) = lab cup Q (r j 0) → r i 0 < r j 0 → 3 ≤ rk cup Q (r i 0) (r j 0)) ∧
    (lab cup Q (r i 0) = lab cup Q (r j 0) → labR cup Q (r i 5) = labR cup Q (r j 5) → r i 0 < r j 0 →
      ¬ r j 0 < r i 5) := by
  have B := A.ban
  have hi := paths_six hF h i
  have hj := paths_six hF h j
  refine ⟨h.pen_ne_end i j, fun h1 => dense_before B (hj.isEn A.rule) h1 (hi.rkO A.rule).2.1,
    fun h1 => h.high_ne_start i j ((high_iff B (hi.isSt A.rule)).1 h1),
    fun h1 h2 => three_le_rk_of_lab A.rule (hi.mem 0) (hj.mem 0) h2 h1,
    fun h1 h2 h3 => dense_disjoint B hi.arc hj.arc (h.end_ne i j hij) h1 h2 h3⟩

/-- `fans` on the left side, with the paths of the right side. -/
theorem fans_sem (hs : SideFacts cup Q F H) {m : ℕ} (hm : 4 ≤ m) {s : Fin m → Fin 6 → P}
    (h : Paths (P := Pᵒᵈ) (rev cup) Q F H s) (S : P → P → P → Prop) (hS : ∀ a b c, S a b c ↔ sgn cup a b c)
    {x i j k : P} (h1 : x ∈ pts F) (h2 : i ∈ pts F) (h3 : j ∈ pts F) (h4 : k ∈ pts F) (hkH : k < H)
    (hxi : x < i) (c1 : S x i j) (hij : i < j) (hjk : j < k) (c2 : S i j k) :
    ¬ (3 ≤ rk (neg cup) Q i j ∧ 2 ≤ rk (neg cup) Q j k) := by
  refine fans_clause hs hm (b := fun v => s v 4) (fun v w e => ?_) (fun v => ?_) h1 h2 h3 h4 hxi hij hjk hkH
    ((hS _ _ _).1 c1) ((hS _ _ _).1 c2)
  · by_contra hne
    exact h.pen_ne v w hne e
  · have h5 := SixIn.dual (P := Pᵒᵈ) (cup := rev cup) (h.six v)
    refine ⟨fun t => s v t.rev, ?_, rfl⟩
    have e1 : left (P := Pᵒᵈ) F H = right F H := left_dual
    rw [e1] at h5
    exact h5

end Generic

variable {P : Type*} [LinearOrder P] {cup : P → P → P → Prop} [∀ a b c, Decidable (cup a b c)] {Q : Finset P}
  {R : Row} {pt : Nm → P} {F : Finset (Finset P)} {H : P}

/-! ### Corner and first digits -/

variable (cup Q R pt) in
/-- The names of the split are placed at the genuine split of `F` at `H`. -/
structure SpG (F : Finset (Finset P)) (H : P) : Prop where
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

theorem corner_ok (V : SpG cup Q R pt F H) : All (val cup Q R pt) R.tab.cornerC := by
  unfold Tab.cornerC
  simp only [all_flatMap, all_map, good_cons, good_nil, tr_not, tr_sg, or_false, V.pH]
  intro i hi j hj
  rw [sg_iff (V.lt i hi) (V.gt j hj)]
  exact V.corner.corner _ (V.live i (V.sub _ i hi)).pts _ (V.live j (V.sub _ j hj)).pts (V.lt i hi) (V.gt j hj)

theorem starts_right_dual : starts (right F H) = ends (P := Pᵒᵈ) (left (P := Pᵒᵈ) F H) :=
  (ends_dual (F := right F H)).symm.trans (congrArg (ends (P := Pᵒᵈ)) left_dual.symm)

theorem high_ok (B : Ban cup Q) (G : Gen cup Q R pt) (V : SpG cup Q R pt F H) (d : Bool) :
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

/-- `impose` for six names in reverse order. -/
theorem cupC_ok' {r : ℕ → Nm} (h : StrictAnti fun i : Fin 6 => pt (r i))
    (hc : ∀ i j k : Fin 6, i < j → j < k → cup (pt (r k)) (pt (r j)) (pt (r i))) : All (val cup Q R pt) (cupC r) := by
  unfold cupC
  simp only [all_flatMap, all_ite, all_cons, all_nil, good_cons, good_nil, tr_sg, or_false, and_true, List.mem_range]
  intro i hi j hj k hk hijk
  rw [sg_flip]
  exact (sg_iff (h (a := ⟨j, hj⟩) (b := ⟨k, hk⟩) hijk.2) (h (a := ⟨i, hi⟩) (b := ⟨j, hj⟩) hijk.1)).2
    (hc ⟨i, hi⟩ ⟨j, hj⟩ ⟨k, hk⟩ hijk.1 hijk.2)

theorem cupC_sixIn {F' : Finset (Finset P)} {r : ℕ → Nm} (h : SixIn cup F' fun i : Fin 6 => pt (r i)) :
    All (val cup Q R pt) (cupC r) := cupC_ok h.mono h.isCup

theorem cupC_sixIn' {F' : Finset (Finset Pᵒᵈ)} {r : ℕ → Nm} (h : SixIn (P := Pᵒᵈ) (rev cup) F' fun i : Fin 6 => pt (r i)) :
    All (val cup Q R pt) (cupC r) := cupC_ok' (fun _ _ hij => h.mono hij) h.isCup

/-! ### Family S -/

variable (cup Q R pt) in
/-- Family S: the cups that are written down, and the slots. -/
structure SpS (F : Finset (Finset P)) (H : P) : Prop extends SpG cup Q R pt F H where
  cupsL : ∀ j < R.cups false, SixIn cup (left F H) fun i : Fin 6 => pt (.w false j i)
  cupsR : ∀ j < R.cups true, SixIn cup (right F H) fun i : Fin 6 => pt (.w true j i)
  slot_start : ∀ s ∈ R.slots.zipIdx, s.1 = .start → pt (R.slotEnd false s.2 .start) ∈ starts (left F H) ∧
    pt (R.slotEnd true s.2 .start) ∈ starts (right F H) ∧
    lab cup Q (pt (R.slotEnd false s.2 .start)) = lab cup Q (pt (R.slotEnd true s.2 .start))
  slot_last : ∀ s ∈ R.slots.zipIdx, s.1 = .last → pt (R.slotEnd false s.2 .last) ∈ ends (left F H) ∧
    pt (R.slotEnd true s.2 .last) ∈ ends (right F H) ∧
    labR cup Q (pt (R.slotEnd false s.2 .last)) = labR cup Q (pt (R.slotEnd true s.2 .last))
  slot_ne : ∀ s ∈ R.slots.zipIdx, ∀ e ∈ R.slots.zipIdx, e.2 < s.2 → e.1 = s.1 →
    lb cup Q (s.1 == .last) (pt (R.slotEnd false s.2 s.1)) ≠ lb cup Q (s.1 == .last) (pt (R.slotEnd false e.2 e.1))

theorem left_sub : left F H ⊆ F := filter_subset _ _

theorem right_sub : right F H ⊆ F := filter_subset _ _

theorem slot_ok (A : Ambient cup Q) (G : Gen cup Q R pt) (V : SpS cup Q R pt F H) :
    All (val cup Q R pt) R.tab.slotC := by
  have B := A.ban
  have h6 := V.corner.six
  have hst := V.corner.stuck
  unfold Tab.slotC
  simp only [all_flatMap, all_cons, all_map, good_cons, good_nil, good_map, tr_not, tr_tag, or_false]
  intro s hs
  have hne := V.slot_ne s hs
  obtain ⟨ro, j⟩ := s
  cases ro
  · obtain ⟨h1, h2, h3⟩ := V.slot_start _ hs rfl
    have g1 := (Side.left_pts (Side.starts_pts h1)).2
    have g2 := (Side.right_pts (Side.starts_pts h2)).2
    have hx := stuck_st B h6 hst (starts_mono left_sub h1)
    refine ⟨?_, ?_, fun t _ => ⟨?_, fun e he => ?_⟩⟩
    · exact (tr_inc (u := true) B G).2 (repeated_st B (G.mem _) (G.mem _) (g1.trans g2) h3).1
    · have h4 : (lab cup Q (pt (R.slotEnd false j .start))).1 = 3 := by
        rw [h3]
        rw [starts_right_dual] at h2
        exact V.sideR.end_high _ h2
      exact ⟨_, shared_mem B hx.1 hx.2 ((cell_one (by norm_num)).2 h4.ge), rfl⟩
    · exact not_or_of_imp fun h => h3.symm.trans h
    · obtain ⟨he1, he2⟩ := List.mem_filter.1 he
      have he2 := of_decide_eq_true he2
      by_contra! h
      exact hne e he1 he2.1 he2.2 (h.1.trans h.2.symm)
  · obtain ⟨h1, h2, h3⟩ := V.slot_last _ hs rfl
    have g1 := (Side.left_pts (Side.ends_pts h1)).2
    have g2 := (Side.right_pts (Side.ends_pts h2)).2
    have hx := stuck_en B h6 hst (ends_mono left_sub h1)
    refine ⟨?_, ?_, fun t _ => ⟨?_, fun e he => ?_⟩⟩
    · exact (tr_out (u := true) B G).2 (repeated_en B (G.mem _) (G.mem _) (g1.trans g2) h3).1
    · exact ⟨_, shared_memR B hx.1 hx.2 ((cellR_one (by norm_num)).2 (V.sideL.end_high _ h1).ge), rfl⟩
    · exact not_or_of_imp fun h => h3.symm.trans h
    · obtain ⟨he1, he2⟩ := List.mem_filter.1 he
      have he2 := of_decide_eq_true he2
      by_contra! h
      exact hne e he1 he2.1 he2.2 (h.1.trans h.2.symm)

theorem shared_ok (A : Ambient cup Q) (G : Gen cup Q R pt) (V : SpS cup Q R pt F H) {w : List Move} {s : List Role}
    (hR : R.shape = .shared w s) : All (val cup Q R pt) R.tab.splitC := by
  have e : R.tab.splitC = R.tab.cornerC ++ R.tab.highC false ++ R.tab.highC true ++ R.tab.cupsC false ++ R.tab.cupsC true ++
      R.tab.slotC := by
    unfold Tab.splitC
    rw [show R.tab.R.shape = .shared w s from hR]
  rw [e]
  simp only [all_append]
  refine ⟨⟨⟨⟨⟨corner_ok V.toSpG, high_ok A.ban G V.toSpG false⟩, high_ok A.ban G V.toSpG true⟩, ?_⟩, ?_⟩, slot_ok A G V⟩
  · unfold Tab.cupsC
    rw [all_flatMap]
    exact fun j hj => cupC_sixIn (V.cupsL j (List.mem_range.1 hj))
  · unfold Tab.cupsC
    rw [all_flatMap]
    exact fun j hj => cupC_sixIn (V.cupsR j (List.mem_range.1 hj))

/-! ### Families T, D, C -/

variable (cup Q R pt) in
/-- Families T, D, C: the sorted paths and the witness through `H`. The right paths are read from right to left. -/
structure SpT (F : Finset (Finset P)) (H : P) : Prop extends SpG cup Q R pt F H where
  pathsL : Paths cup Q F H fun (j : Fin (R.cups false)) (i : Fin 6) => pt (.w false j i)
  pathsR : Paths (P := Pᵒᵈ) (rev cup) Q F H fun (j : Fin (R.cups true)) (i : Fin 6) => pt (.w true j i)
  extL : R.inci = .endsAt → SixIn cup F fun i : Fin 6 => pt (extN i)
  extR : R.inci = .startsAt → SixIn (P := Pᵒᵈ) (rev cup) F fun i : Fin 6 => pt (extN i)

/-- The paths of the side `d` in one statement: the left ones over `P`, the right ones over `Pᵒᵈ`. -/
theorem path_ok (A : Ambient cup Q) (G : Gen cup Q R pt) (V : SpT cup Q R pt F H) (d : Bool) {j k : ℕ}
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

theorem pathsC_ok (A : Ambient cup Q) (G : Gen cup Q R pt) (V : SpT cup Q R pt F H) (d : Bool) :
    All (val cup Q R pt) (R.tab.pathsC d) := by
  have B := A.ban
  unfold Tab.pathsC
  simp only [all_flatMap, all_cons, all_ite', good_cons, good_nil, tr_not, tr_cell B, or_false, List.mem_range]
  refine fun j hj => ⟨not_or_of_imp fun h => (tr_rnk B G).2 ?_, fun k hk hjk => path_ok A G V d hj hk hjk⟩
  cases d
  · exact high_sem A V.corner.six V.pathsL ⟨j, hj⟩ h
  · exact high_sem (P := Pᵒᵈ) (cup := rev cup) A.dual (SixCups.dual V.corner.six) V.pathsR ⟨j, hj⟩ h

/-- `same(i,j,d)`. -/
theorem same_ok (d : Bool) {i j : Nm} (h : lb cup Q d (pt i) ∈ six) : All (val cup Q R pt) (Tab.sameC d i j) := by
  unfold Tab.sameC
  simp only [all_append, all_flatMap, all_cons, all_nil, good_cons, good_nil, good_map, tr_not, tr_tag, tr_pos, tr_neg, val, or_false,
    and_true]
  refine ⟨fun t _ => ⟨?_, ?_, ?_, ?_⟩, not_or_of_imp fun h1 => ⟨_, h, rfl, h1.symm⟩⟩
  · exact not_or_of_imp fun h1 => not_or_of_imp fun h2 => ⟨h1, h2⟩
  · exact not_or_of_imp fun h1 => h1.1
  · exact not_or_of_imp fun h1 => h1.2
  · exact not_or_of_imp fun h1 => h1.1.trans h1.2.symm

theorem six_st (B : Ban cup Q) (h6 : SixCups cup Q F) (hs : Stuck cup Q F) {x : P} (hx : x ∈ starts F) :
    lab cup Q x ∈ six := lab_mem_six B (stuck_st B h6 hs hx).1 (stuck_st B h6 hs hx).2

theorem six_en (B : Ban cup Q) (h6 : SixCups cup Q F) (hs : Stuck cup Q F) {x : P} (hx : x ∈ ends F) :
    labR cup Q x ∈ six := labR_mem_six B (stuck_en B h6 hs hx).1 (stuck_en B h6 hs hx).2

theorem dense1_ok (A : Ambient cup Q) (G : Gen cup Q R pt) (V : SpT cup Q R pt F H) (d : Bool) {j k : ℕ}
    (hj : j < R.cups d) (hk : k < R.cups d) (hjk : j ≠ k) : All (val cup Q R pt) (R.tab.denseC d j k) := by
  have B := A.ban
  have h6 := V.corner.six
  have hs := V.corner.stuck
  unfold Tab.denseC Tab.D
  simp only [all_append, all_ite', all_cons, all_nil, good_cons, good_nil, tr_not, tr_cell B, tr_lt' G, tr_rnk B G, tr_eq G,
    tr_neg, val, or_false, and_true]
  cases d
  · have key := dense_sem A h6 V.pathsL (i := ⟨j, hj⟩) (j := ⟨k, hk⟩) (fun e => hjk (Fin.mk.inj_iff.1 e))
    have hsix := V.pathsL.six ⟨j, hj⟩
    obtain ⟨k1, k2, k3, k4, k5⟩ := key
    refine ⟨⟨k1, not_or_of_imp k2, not_or_of_imp k3⟩, fun _ => ⟨⟨same_ok _ ?_, same_ok _ ?_⟩, ?_, ?_⟩⟩
    · exact six_st B h6 hs (starts_mono left_sub hsix.start)
    · exact six_en B h6 hs (ends_mono left_sub hsix.last)
    · exact not_or_of_imp fun h1 => not_or_of_imp (k4 h1)
    · exact not_or_of_imp fun h1 => not_or_of_imp fun h2 => not_or_of_imp (k5 h1 h2)
  · have key := dense_sem (P := Pᵒᵈ) (cup := rev cup) A.dual (SixCups.dual h6) V.pathsR (i := ⟨j, hj⟩) (j := ⟨k, hk⟩)
      (fun e => hjk (Fin.mk.inj_iff.1 e))
    have hsix := V.pathsR.six ⟨j, hj⟩
    obtain ⟨k1, k2, k3, k4, k5⟩ := key
    refine ⟨⟨k1, not_or_of_imp k2, not_or_of_imp k3⟩, fun _ => ⟨⟨same_ok _ ?_, same_ok _ ?_⟩, ?_, ?_⟩⟩
    · have h1 := starts_mono (P := Pᵒᵈ) (left_sub (P := Pᵒᵈ)) hsix.start
      rw [starts_dual] at h1
      exact six_en B h6 hs h1
    · have h1 := ends_mono (P := Pᵒᵈ) (left_sub (P := Pᵒᵈ)) hsix.last
      rw [ends_dual] at h1
      exact six_st B h6 hs h1
    · exact not_or_of_imp fun h1 => not_or_of_imp (k4 h1)
    · exact not_or_of_imp fun h1 => not_or_of_imp fun h2 => not_or_of_imp (k5 h1 h2)

theorem fans_ok (A : Ambient cup Q) (G : Gen cup Q R pt) (V : SpT cup Q R pt F H) (d : Bool) (h4 : 4 ≤ R.cups (!d)) :
    All (val cup Q R pt) (R.tab.fansC d) := by
  have B := A.ban
  unfold Tab.fansC Tab.D
  simp only [all_flatMap, all_append, all_ite', all_ite, all_cons, all_nil, good_cons, good_nil, tr_not, tr_sg, tr_lt' G, tr_rnk B G,
    tr_pos, tr_neg, val, or_false, and_true]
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

theorem denses_ok (A : Ambient cup Q) (G : Gen cup Q R pt) (V : SpT cup Q R pt F H) (d : Bool) :
    All (val cup Q R pt) (R.tab.densesC d) := by
  unfold Tab.densesC
  simp only [all_append, all_ite, all_ite', all_flatMap, List.mem_range]
  refine ⟨fun h => fans_ok A G V d ?_, fun j hj k hk hjk => dense1_ok A G V d hj hk hjk⟩
  rw [Bool.and_eq_true] at h
  exact Nat.le_of_ble_eq_true h.2

/-- `cycle`. -/
theorem cycle_ok (d : Bool)
    (h : Twice (fun j : Fin (R.cups d) => lb cup Q d (pt (.w d j 0))) fun j : Fin (R.cups d) => lb cup Q (!d) (pt (.w d j 5))) :
    All (val cup Q R pt) (R.tab.cycleC d) := by
  have key : ∀ e : Bool, ∀ j : Fin (R.cups d), (List.ofFn fun j : Fin (R.cups d) =>
      lb cup Q (d ^^ e) (pt (.w d j (if e then 5 else 0)))).count (lb cup Q (d ^^ e) (pt (.w d j (if e then 5 else 0)))) = 2 := by
    intro e j
    cases e
    · simpa using h.1 j
    · simpa using h.2 j
  unfold Tab.cycleC
  simp only [all_flatMap, all_append, all_map, all_ite, all_cons, all_nil, good_cons, good_nil, good_map, tr_not, tr_tag, or_false,
    and_true, List.mem_range]
  refine fun e _ t _ => ⟨fun a ha => ?_, fun a ha b hb c hc habc => ?_⟩
  · by_cases h1 : lb cup Q (d ^^ e) (pt (.w d a (if e then 5 else 0))) = t
    · obtain ⟨j, hj, he⟩ := exists_other_ofFn (f := fun j : Fin (R.cups d) => lb cup Q (d ^^ e) (pt (.w d j (if e then 5 else 0))))
        (i := ⟨a, ha⟩) (key e ⟨a, ha⟩).ge
      refine ⟨j, j.2, ?_⟩
      rw [ite_eq_right fun h2 => hj (Fin.ext h2)]
      exact he.trans h1
    · refine ⟨a, ha, ?_⟩
      rw [ite_eq_left rfl, tr_not]
      exact h1
  · by_contra! h1
    exact not_three (f := fun j : Fin (R.cups d) => lb cup Q (d ^^ e) (pt (.w d j (if e then 5 else 0)))) (a := ⟨a, ha⟩)
      (key e ⟨a, ha⟩).le (b := ⟨b, hb⟩) (c := ⟨c, hc⟩) (Fin.ne_of_lt habc.1)
      (Fin.ne_of_lt (habc.1.trans habc.2)) (Fin.ne_of_lt habc.2) (h1.2.1.trans h1.1.symm) (h1.2.2.trans h1.1.symm)

end Heptagon.Cover22
