/-
Copyright (c) 2026 Wilhelm Klopp. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AI systems (Claude, by Anthropic), directed by Wilhelm Klopp
-/
module

public import Heptagon.Cover21.LowerEnd

/-!
# lower.cpp: the picture of a configuration

After "Twenty-one points meet every six-cup, and ES(7) at most 66" (hexagonmath.org/2612.07818); check/details/lower.md.

`lone_of`, `ways_of`: a configuration `ConfOne` gives the facts `Lone` and, in the alternatives L, R, C, E, the facts `Ways` for its points at their names.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

@[expose] public section

open Finset

namespace Heptagon.Cover21.Base

open FourCap Heptagon.Cnf Cover22

variable {P : Type*} [LinearOrder P] {cup : P → P → P → Prop} [∀ a b c, Decidable (cup a b c)] {Q : Finset P}

section Conf

variable {a b : ℕ} {alt : Option Alt} (A : Ambient cup Q) (C : ConfOne cup Q a b alt)

/-- The points of the selected paths. -/
def ConfOne.q (C : ConfOne cup Q a b alt) : ℕ → ℕ → P := fun i h => place C.r C.p (fun _ => C.p) (.w i h)

/-- The live points after `H`. -/
def ConfOne.X (C : ConfOne cup Q a b alt) : Finset P := (pts C.F).filter fun d => C.H < d

theorem ConfOne.q_eq {j i : ℕ} (hj : j < a + b + 2) (hi : i < 6) : ConfOne.q C j i = C.r ⟨j, hj⟩ ⟨i, hi⟩ := place_w _ _ _ hj hi

theorem ConfOne.q_paths : (fun (j : Fin (a + b + 2)) (i : Fin 6) => ConfOne.q C j i) = C.r := place_paths _ _ _

theorem ConfOne.q0 {i : ℕ} (hi : i < 6) : ConfOne.q C 0 i = C.A ⟨i, hi⟩ := (ConfOne.q_eq C (by omega) hi).trans (congrFun (C.fst _ rfl) _)

theorem ConfOne.qH : ConfOne.q C 0 5 = C.H := (ConfOne.q0 C (by norm_num)).trans C.iso.endA

theorem ConfOne.mem_X {d : P} : d ∈ ConfOne.X C ↔ d ∈ pts C.F ∧ C.H < d := mem_filter

include A

theorem ConfOne.after {i : ℕ} (h0 : 0 < i) (hi : i < a + b + 2) {h : ℕ} (hh : h < 6) : C.H < ConfOne.q C i h := by
  rw [ConfOne.q_eq C hi hh]
  refine (C.iso.iso0.cases A.ban (C.sel.six ⟨i, hi⟩)).resolve_left (fun e => ?_) _
  refine C.sel.ang.start_ne ⟨i, hi⟩ ⟨0, by omega⟩ (fun e => ?_) (by rw [e, C.fst ⟨0, by omega⟩ rfl])
  have := congrArg Fin.val e
  simp only at this
  omega

omit A

theorem ConfOne.live {i : ℕ} (hi : i < a + b + 2) {h : ℕ} (hh : h < 6) : ConfOne.q C i h ∈ pts C.F := by
  rw [ConfOne.q_eq C hi hh]
  exact (C.sel.six _).live _

theorem ConfOne.p_end : C.p ∈ ends C.F := by
  obtain ⟨j, h⟩ := C.quota.last
  exact h ▸ (C.sel.six j).last

theorem ConfOne.sub : pts C.F ⊆ Q := Side.pts_sub C.iso.six

theorem ConfOne.six {i : ℕ} (hi : i < a + b + 2) : Six cup Q fun j : Fin 6 => ConfOne.q C i j := by
  have h : (fun j : Fin 6 => ConfOne.q C i j) = C.r ⟨i, hi⟩ := funext fun j => ConfOne.q_eq C hi j.2
  rw [h]
  exact (C.sel.six _).six (ConfOne.sub C)

theorem ConfOne.lt {i : ℕ} (hi : i < a + b + 2) {h g : ℕ} (hg : h < g) (h6 : g < 6) : ConfOne.q C i h < ConfOne.q C i g :=
  (ConfOne.six C hi).mono (a := ⟨h, by omega⟩) (b := ⟨g, h6⟩) (Fin.lt_def.2 hg)

theorem ConfOne.start {i : ℕ} (hi : i < a + b + 2) : ConfOne.q C i 0 ∈ starts C.F := by
  rw [ConfOne.q_eq C hi (by norm_num)]
  exact (C.sel.six _).start

theorem ConfOne.last {i : ℕ} (hi : i < a + b + 2) : ConfOne.q C i 5 ∈ ends C.F := by
  rw [ConfOne.q_eq C hi (by norm_num)]
  exact (C.sel.six _).last

theorem ConfOne.le_p {i : ℕ} (hi : i < a + b + 2) {h : ℕ} (hh : h < 6) : ConfOne.q C i h ≤ C.p := C.le_last _ (ConfOne.live C hi hh)

theorem ConfOne.start_lt {i j : ℕ} (hij : i < j) (hj : j < a + b + 2) : ConfOne.q C i 0 < ConfOne.q C j 0 := by
  rw [ConfOne.q_eq C (by omega) (by norm_num), ConfOne.q_eq C hj (by norm_num)]
  exact C.sel.start_lt _ _ (Fin.lt_def.2 hij)

/-- Every start of the family is `x` or lies after `H`, and is smaller than `p`. -/
theorem ConfOne.start_p {s : P} (hs : s ∈ starts C.F) : s < C.p := by
  obtain ⟨_, _, e, he, hA⟩ := C.iso.six.arc_of_start hs
  exact hA.lt.trans_le (C.le_last _ (Side.ends_pts he))

theorem ConfOne.start_x {s : P} (hs : s ∈ starts C.F) : s = ConfOne.q C 0 0 ∨ C.H < s := by
  rw [ConfOne.q0 C (by norm_num)]
  exact C.iso.iso0.start_cases hs

include A

theorem ConfOne.repE' : ∃ j < a + b + 2, ConfOne.q C j 5 ≠ C.p ∧ labR cup Q (ConfOne.q C j 5) = labR cup Q C.p := by
  obtain ⟨j, h1, h2⟩ := C.quota.repE
  refine ⟨j, j.2, ?_⟩
  rw [ConfOne.q_eq C j.2 (by norm_num)]
  exact ⟨h1, h2⟩

theorem lone_of : Lone cup Q (a + b + 2) (ConfOne.q C) C.p (ConfOne.X C) := by
  have B := A.ban
  have h6 := C.iso.six
  have hs := C.iso.stuck
  have hX : ∀ {d}, d ∈ ConfOne.X C ↔ d ∈ pts C.F ∧ C.H < d := ConfOne.mem_X C
  have hH := ConfOne.qH C
  refine ⟨⟨fun i hi => ConfOne.six C hi, fun i h0 hi => ?_⟩, by omega, hX.2 ⟨Side.ends_pts (ConfOne.p_end C), ?_⟩,
    fun i h0 hi h hh => hX.2 ⟨ConfOne.live C hi hh, ConfOne.after A C h0 hi hh⟩, fun v hv => C.le_last v (hX.1 hv).1,
    ⟨ConfOne.six C (by omega), fun v hv => ConfOne.sub C (hX.1 hv).1, fun v hv => ?_, fun v hv i hi => ?_⟩, fun v hv h => ?_,
    fun i j hij hj => ConfOne.start_lt C hij hj, fun i hi => (stuck_en B h6 hs (ConfOne.last C hi)).2, stuck_en B h6 hs (ConfOne.p_end C), ConfOne.repE' A C⟩
  · rw [hH]
    exact ConfOne.after A C h0 hi (by norm_num)
  · exact (ConfOne.after A C (i := 1) one_pos (by omega) (h := 5) (by norm_num)).trans_le (ConfOne.le_p C (by omega) (by norm_num))
  · change ConfOne.q C 0 5 < v
    rw [hH]
    exact (hX.1 hv).2
  · change ¬ cup (ConfOne.q C 0 i) (ConfOne.q C 0 5) v
    have h1 : ConfOne.q C 0 i < ConfOne.q C 0 5 := ConfOne.lt C (by omega) (Fin.lt_def.1 hi) (by norm_num)
    rw [hH] at h1 ⊢
    exact C.iso.corner _ (ConfOne.live C (by omega) i.2) _ (hX.1 hv).1 h1 (hX.1 hv).2
  · rw [hH]
    exact C.chord v (hX.1 hv).1 (hX.1 hv).2 h

end Conf

section Alt

variable {a b : ℕ} {alt : Alt} (A : Ambient cup Q) (C : ConfOne cup Q a b (some alt))

include A

/-- A start with the label of a selected start that is not `x` or `y`: "If any selected start has label 21 then this label has at least two distinct actual
starts in F." -/
theorem two_known {y : P} (hy : ∀ d ∈ pts C.F, C.H < d → y ≤ d) {i : ℕ} (hi : i < a + b + 2) (h : lab cup Q (ConfOne.q C i 0) = (2, 1)) :
    ∃ s s', s ≠ s' ∧ Known21 cup Q (ConfOne.q C) C.p (ConfOne.X C) y s ∧ Known21 cup Q (ConfOne.q C) C.p (ConfOne.X C) y s' := by
  have key : ∀ s ∈ starts C.F, lab cup Q s = (2, 1) → Known21 cup Q (ConfOne.q C) C.p (ConfOne.X C) y s := fun s hs h1 => by
    refine ⟨h1, ?_⟩
    rcases ConfOne.start_x C hs with h2 | h2
    · exact Or.inl h2
    · rcases (hy s (Side.starts_pts hs) h2).eq_or_lt with h3 | h3
      · exact Or.inr (Or.inl h3.symm)
      · exact Or.inr (Or.inr ⟨isSt_of_starts C.iso.six hs, (ConfOne.mem_X C).2 ⟨Side.starts_pts hs, h2⟩, h3, ConfOne.start_p C hs⟩)
  obtain ⟨s', h1, h2, h3⟩ := C.iso.stuck.2.1 _ (ConfOne.start C hi)
  exact ⟨_, s', h2.symm, key _ (ConfOne.start C hi) h, key s' h1 (h3.trans h)⟩

/-- **The second decision for the points at their names.** -/
theorem ways_of (h1 : 1 < a + b) : ∃ y e, (y ∈ starts C.F ∧ e ∈ ends C.F) ∧ Ways cup Q (a + b + 2) (ConfOne.q C) C.p (ConfOne.X C) alt y e := by
  have B := A.ban
  have h6 := C.iso.six
  have hs := C.iso.stuck
  have I := C.iso.iso0
  have hX : ∀ {d}, d ∈ ConfOne.X C ↔ d ∈ pts C.F ∧ C.H < d := ConfOne.mem_X C
  have hH := ConfOne.qH C
  have hpp : C.p ∈ pts C.F := Side.ends_pts (ConfOne.p_end C)
  have mX : ∀ {i h}, 0 < i → i < a + b + 2 → h < 6 → ConfOne.q C i h ∈ ConfOne.X C := fun h0 hi hh => hX.2 ⟨ConfOne.live C hi hh, ConfOne.after A C h0 hi hh⟩
  have six1 : Cc cup Q 6 (ConfOne.q C 1 0) (ConfOne.q C 1 5) := ((ConfOne.six C (i := 1) (by omega)).arc).toCc
  have st1 : IsSt cup Q (ConfOne.q C 1 0) ∧ 1 ≤ (lab cup Q (ConfOne.q C 1 0)).2 := stuck_st B h6 hs (ConfOne.start C (by omega))
  have le1 : ∀ i, 0 < i → i < a + b + 2 → ConfOne.q C 1 0 ≤ ConfOne.q C i 0 := fun i h0 hi => by
    rcases (Nat.succ_le_of_lt h0).eq_or_lt with h | h
    · rw [← h]
    · exact (ConfOne.start_lt C h hi).le
  have alts := C.alts alt rfl
  -- the rule "no simultaneous repeats"
  have tw : ∀ y : P, ¬ ((∃ j, C.H < C.r j 0 ∧ C.r j 0 ≠ y ∧ lab cup Q (C.r j 0) = lab cup Q y) ∧
      ∃ j, C.H < C.r j 0 ∧ C.r j 5 ≠ C.p ∧ labR cup Q (C.r j 5) = labR cup Q C.p) → y = ConfOne.q C 1 0 →
      ¬ ((∃ i, 1 < i ∧ i < a + b + 2 ∧ lab cup Q (ConfOne.q C i 0) = lab cup Q y) ∧
        ∃ j, 0 < j ∧ j < a + b + 2 ∧ ConfOne.q C j 5 < C.p ∧ labR cup Q (ConfOne.q C j 5) = labR cup Q C.p) := fun y hn hy h => by
    obtain ⟨⟨i, i1, i2, i3⟩, j, j1, j2, j3, j4⟩ := h
    refine hn ⟨⟨⟨i, i2⟩, ?_⟩, ⟨j, j2⟩, ?_⟩
    · have e : C.r ⟨i, i2⟩ 0 = ConfOne.q C i 0 := (ConfOne.q_eq C i2 (by norm_num)).symm
      rw [e]
      exact ⟨ConfOne.after A C (by omega) i2 (by norm_num), hy ▸ (ConfOne.start_lt C i1 i2).ne', i3⟩
    · have e : C.r ⟨j, j2⟩ 0 = ConfOne.q C j 0 := (ConfOne.q_eq C j2 (by norm_num)).symm
      have e' : C.r ⟨j, j2⟩ 5 = ConfOne.q C j 5 := (ConfOne.q_eq C j2 (by norm_num)).symm
      rw [e, e']
      exact ⟨ConfOne.after A C j1 j2 (by norm_num), j3.ne, j4⟩
  cases alt with
  | L =>
    obtain ⟨B', b1, b2, _, b4, b5⟩ := alts
    have e1 : C.r ⟨1, by omega⟩ = B' := b2 _ rfl
    have qB : ∀ {i} (hi : i < 6), ConfOne.q C 1 i = B' ⟨i, hi⟩ := fun hi => (ConfOne.q_eq C (by omega) hi).trans (congrFun e1 _)
    have q5 : ConfOne.q C 1 5 = B' 5 := qB (by norm_num)
    have later : ∀ i, 1 < i → i < a + b + 2 → ∀ h < 6, ConfOne.q C 1 5 < ConfOne.q C i h := fun i i1 i2 h hh => by
      rw [q5, ConfOne.q_eq C i2 hh]
      refine after_second h6 C.sel I.le_H e1 b5 (Fin.lt_def.2 i1) ?_ _
      have := ConfOne.after A C (i := i) (by omega) i2 (h := 0) (by norm_num)
      rwa [ConfOne.q_eq C i2 (by norm_num)] at this
    have hX' : ∀ {d}, d ∈ (pts C.F).filter (fun d => ConfOne.q C 1 5 < d) ↔ d ∈ pts C.F ∧ ConfOne.q C 1 5 < d := mem_filter
    -- starts with the label 21 are x and y
    have cls : ∀ s ∈ starts C.F, lab cup Q s = (2, 1) → s = ConfOne.q C 0 0 ∨ s = ConfOne.q C 1 0 := fun s hs' h => by
      rcases ConfOne.start_x C hs' with h2 | h2
      · exact Or.inl h2
      · obtain ⟨D, hD, m1, m2⟩ := mem_starts.1 hs'
        rcases b5 D hD with h3 | h3 | h3
        · obtain ⟨i, hi⟩ := h3 _ m1
          exact absurd h2 (not_lt.2 (hi ▸ I.le_H i))
        · right
          have h4 := image_eq_of_sub h6 hD h3
          have h5 := m2 (B' 0) (h4 ▸ mem_image_of_mem _ (mem_univ _))
          obtain ⟨i, hi⟩ := h3 _ m1
          rw [qB (by norm_num)]
          exact le_antisymm h5 (hi ▸ (le_of_six b1.mono i).1)
        · exact absurd h (Base.no_21 B I.isEn (b1.isEn (ConfOne.sub C)) (ConfOne.sub C (Side.starts_pts hs'))
            (by rw [← q5]; exact ConfOne.after A C one_pos (by omega) (by norm_num)) (h3 _ m1))
    refine ⟨_, _, ⟨ConfOne.start C (i := 1) (by omega), ConfOne.last C (i := 1) (by omega)⟩, six1, st1, mX one_pos (by omega) (by norm_num), mX one_pos (by omega) (by norm_num), le1, fun _ => ⟨rfl, rfl⟩, fun _ => ⟨_, ?_, hX'.2 ⟨hpp, ?_⟩,
      fun i i1 i2 h hh => hX'.2 ⟨ConfOne.live C i2 hh, later i i1 i2 h hh⟩⟩, fun _ i hi h => ?_, nofun, by simp, by simp, by simp, nofun, nofun⟩
    · refine ⟨ConfOne.six C (by omega), fun v hv => ConfOne.sub C (hX'.1 hv).1, fun v hv => (hX'.1 hv).2, fun v hv i hi => ?_⟩
      have h1 : ConfOne.q C 1 i < ConfOne.q C 1 5 := ConfOne.lt C (by omega) (Fin.lt_def.1 hi) (by norm_num)
      have h2 := b4 _ (ConfOne.live C (i := 1) (by omega) i.2) _ (hX'.1 hv).1 (ConfOne.after A C one_pos (by omega) i.2)
      rw [← q5] at h2
      exact h2 h1 (hX'.1 hv).2
    · exact (later 2 (by norm_num) (by omega) 5 (by norm_num)).trans_le (ConfOne.le_p C (by omega) (by norm_num))
    · obtain ⟨s', g1, g2, g3⟩ := hs.2.1 _ (ConfOne.start C hi)
      have g4 := g3.trans h
      rcases cls _ (ConfOne.start C hi) h with k1 | k1 <;> rcases cls s' g1 g4 with k2 | k2
      · exact absurd (k2.trans k1.symm) g2
      · exact ⟨k1 ▸ h, k2 ▸ g4⟩
      · exact ⟨k2 ▸ g4, k1 ▸ h⟩
      · exact absurd (k2.trans k1.symm) g2
  | R =>
    obtain ⟨C', c1, c2, c3, c4, c5, c6⟩ := alts
    have e1 : C.r ⟨a + b + 1, by omega⟩ = C' := c3 _ rfl
    have qU : ConfOne.q C (a + b + 1) 0 = C' 0 := (ConfOne.q_eq C (by omega) (by norm_num)).trans (congrFun e1 _)
    have q5 : ConfOne.q C (a + b + 1) 5 = C.p := (ConfOne.q_eq C (by omega) (by norm_num)).trans ((congrFun e1 _).trans c2)
    have bef : ∀ i < a + b + 1, ∀ h < 6, ConfOne.q C i h < ConfOne.q C (a + b + 1) 0 := fun i hi h hh => by
      rw [qU, ConfOne.q_eq C (by omega) hh]
      refine before_last h6 C.sel I.le_H c4 e1 (fun j => c2 ▸ C.le_last _ ((C.sel.six j).live 5)) c6 (fun e => ?_) _
      have := congrArg Fin.val e
      simp only at this
      omega
    have hX' : ∀ {d}, d ∈ (pts C.F).filter (fun d => C.H < d ∧ d < ConfOne.q C (a + b + 1) 0) ↔ d ∈ pts C.F ∧ C.H < d ∧ d < ConfOne.q C (a + b + 1) 0 := mem_filter
    have cor : ∀ d ∈ pts C.F, ∀ e ∈ pts C.F, C.H < d → d < ConfOne.q C (a + b + 1) 0 → ConfOne.q C (a + b + 1) 0 < e → ¬ cup d (ConfOne.q C (a + b + 1) 0) e := by
      rw [qU]
      exact c5
    have Up : ConfOne.q C (a + b + 1) 0 < C.p := ConfOne.start_p C (ConfOne.start C (by omega))
    refine ⟨_, _, ⟨ConfOne.start C (i := 1) (by omega), ConfOne.last C (i := 1) (by omega)⟩, six1, st1, mX one_pos (by omega) (by norm_num), mX one_pos (by omega) (by norm_num), le1, fun _ => ⟨rfl, rfl⟩, nofun, nofun,
      fun _ => ⟨(pts C.F).filter fun d => C.H < d ∧ d < ConfOne.q C (a + b + 1) 0, ?_, ?_⟩, by simp, by simp, by simp, nofun, nofun⟩
    · refine ⟨(lone_of A C).fan, ⟨fun i hi => six_rev (ConfOne.six C (i := a + b + 1 - i) (by omega)), fun i h0 hi => bef (a + b + 1 - i) (by omega) 5 (by norm_num)⟩, by omega,
        fun i h0 hi h hh => hX'.2 ⟨ConfOne.live C (by omega) hh, ConfOne.after A C h0 (by omega) hh, bef i (by omega) h hh⟩,
        ⟨ConfOne.six C (by omega), fun v hv => ConfOne.sub C (hX'.1 hv).1, fun v hv => ?_, fun v hv i hi => ?_⟩,
        ⟨six_rev (ConfOne.six C (i := a + b + 1) (by omega)), fun v hv => ConfOne.sub C (hX'.1 hv).1, fun v hv => (hX'.1 hv).2.2, fun v hv i hi => ?_⟩, fun v hv => ?_⟩
      · change ConfOne.q C 0 5 < v
        rw [hH]
        exact (hX'.1 hv).2.1
      · change ¬ cup (ConfOne.q C 0 i) (ConfOne.q C 0 5) v
        have g1 : ConfOne.q C 0 i < ConfOne.q C 0 5 := ConfOne.lt C (by omega) (Fin.lt_def.1 hi) (by norm_num)
        rw [hH] at g1 ⊢
        exact C.iso.corner _ (ConfOne.live C (by omega) i.2) _ (hX'.1 hv).1 g1 (hX'.1 hv).2.1
      · change ¬ cup v (ConfOne.q C (a + b + 1) 0) (ConfOne.q C (a + b + 1) (5 - i))
        have hi : (i : ℕ) < 5 := hi
        exact cor _ (hX'.1 hv).1 _ (ConfOne.live C (by omega) (by omega)) (hX'.1 hv).2.1 (hX'.1 hv).2.2 (ConfOne.lt C (by omega) (by omega) (by omega))
      · -- "the turn [H,e,U] is positive": H, v, U, p
        change cup (ConfOne.q C 0 5) v (ConfOne.q C (a + b + 1) 0)
        rw [hH]
        obtain ⟨g0, g1, g2⟩ := hX'.1 hv
        exact (packet B.rule g1 g2 Up (C.chord _ (ConfOne.live C (by omega) (by norm_num)) (g1.trans g2) Up)).resolve_right (cor _ g0 _ hpp g1 g2 Up)
    · exact q5
  | C =>
    obtain ⟨y, y1, y2, y3, y4, y5, y6, y7⟩ := alts
    have qy : ConfOne.q C 1 0 = y := (ConfOne.q_eq C (by omega) (by norm_num)).trans (y5 _ rfl)
    refine ⟨_, _, ⟨ConfOne.start C (i := 1) (by omega), ConfOne.last C (i := 1) (by omega)⟩, six1, st1, mX one_pos (by omega) (by norm_num), mX one_pos (by omega) (by norm_num), le1, fun _ => ⟨rfl, rfl⟩, nofun, nofun, nofun, fun _ v hv => ?_,
      fun _ i hi h => ?_, fun _ => ?_, fun _ => ?_, nofun⟩
    · rw [qy]
      exact y4 v (hX.1 hv).1
    · rw [qy]
      exact two_known A C y3 hi h
    · refine tw _ ?_
      rw [qy]
      exact y7
    · rw [qy, y6, ConfOne.q0 C (by norm_num)]
      rfl
  | E =>
    obtain ⟨y, y1, y2, y3, y4, y5, y6, y7⟩ := alts
    obtain ⟨r, r1, r2⟩ := Side.exists_sixIn_start h6 y1
    have ylt : ∀ i, y ≤ r i := fun i => r2 ▸ (le_of_six r1.mono i).1
    refine ⟨y, r 5, ⟨y1, r1.last⟩, r2 ▸ (r1.arc (ConfOne.sub C)).toCc, stuck_st B h6 hs y1, hX.2 ⟨Side.starts_pts y1, y2⟩, hX.2 ⟨r1.live 5, y2.trans_le (ylt 5)⟩,
      fun i h0 hi => y3 _ (ConfOne.live C hi (by norm_num)) (ConfOne.after A C h0 hi (by norm_num)), fun h => absurd rfl h, nofun, nofun, nofun,
      fun _ v hv => y4 v (hX.1 hv).1, fun _ i hi h => two_known A C y3 hi h, fun _ hy => tw y (y7 ⟨⟨1, by omega⟩, ?_⟩) hy, nofun, fun _ => ⟨?_, ?_, ?_⟩⟩
    · rw [hy, ConfOne.q_eq C (by omega) (by norm_num)]
      rfl
    · rw [ConfOne.q0 C (by norm_num)]
      exact y5
    · rw [hH]
      exact y6
    · obtain ⟨y', g1, g2, g3⟩ := hs.2.1 y y1
      have g4 : C.H < y' := (I.start_cases g1).resolve_left fun h => y5 (by rw [← g3, h])
      exact ⟨y', hX.2 ⟨Side.starts_pts g1, g4⟩, isSt_of_starts h6 g1, lt_of_le_of_ne (y3 _ (Side.starts_pts g1) g4) g2.symm, ConfOne.start_p C g1, g3⟩

end Alt

end Heptagon.Cover21.Base
