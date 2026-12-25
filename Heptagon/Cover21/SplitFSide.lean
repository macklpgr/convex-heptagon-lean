/-
Copyright (c) 2026 Wilhelm Klopp. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AI systems (Claude, by Anthropic), directed by Wilhelm Klopp
-/
module

public import Heptagon.Cover21.Interface
public import Heptagon.Cover22.SoundCount

/-!
# Split rows: the facts of a strict side

After "Twenty-one points meet every six-cup, and ES(7) at most 66" (hexagonmath.org/2612.07818); check/details/strict.md, check/details/inclusive.md.

`Cover22.Paths` and `Cover22.SideFacts` (the facts that the clauses of the old generator use) follow from a selection `Sel` on a strict side and the
corner `Cover21.Corner`, which has positive second digits in place of `Stuck`. `sat cup F`: `F` with all 6-cups on live points from a live start to a
live end; it has the same live points, starts and ends, and the selected paths are members, so that a path with all points before `H` is a path of
`left (sat cup F) H`. `joint_sem`: the facts of a strict path and the extra path through `H` in one selection.
-/

set_option linter.unusedSectionVars false

@[expose] public section

open Finset

namespace Heptagon.Cover21.SplitF

open FourCap Cover22

variable {P : Type*} [LinearOrder P] {cup : P → P → P → Prop} [∀ a b c, Decidable (cup a b c)] {Q : Finset P} {F G : Finset (Finset P)} {H : P}

theorem corner_dual (h : Corner cup Q F H) : Corner (P := Pᵒᵈ) (rev cup) Q F H where
  six := SixCups.dual h.six
  posS := fun x hx => h.posE x ((mem_starts_dual (P := P)).1 hx)
  posE := fun x hx => h.posS x ((mem_ends_dual (P := P)).1 hx)
  live := (mem_pts_dual (P := P)).2 h.live
  corner := fun d hd e he h1 h2 => h.corner e ((mem_pts_dual (P := P)).1 he) d ((mem_pts_dual (P := P)).1 hd) h2 h1
  left_ne := by rw [left_dual]; exact h.right_ne
  right_ne := by rw [right_dual]; exact h.left_ne

/-! ### All 6-cups on the live points -/

section Sat
omit [∀ a b c, Decidable (cup a b c)]

variable (cup) in
/-- `F` and all 6-cups on live points of `F` from a live start to a live end. -/
noncomputable def sat (F : Finset (Finset P)) : Finset (Finset P) := by
  classical
  exact F ∪ (pts F).powerset.filter fun D => ∃ r, SixIn cup F r ∧ univ.image r = D

theorem mem_sat {D : Finset P} : D ∈ sat cup F ↔ D ∈ F ∨ ∃ r, SixIn cup F r ∧ univ.image r = D := by
  classical
  unfold sat
  rw [mem_union, mem_filter, mem_powerset]
  refine or_congr Iff.rfl ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
  obtain ⟨r, h, rfl⟩ := h
  intro x hx
  obtain ⟨i, _, rfl⟩ := mem_image.1 hx
  exact h.live i

theorem sub_sat : F ⊆ sat cup F := fun _ h => mem_sat.2 (Or.inl h)

theorem pts_sat {d : P} : d ∈ pts (sat cup F) ↔ d ∈ pts F := by
  refine ⟨fun h => ?_, fun h => pts_mono' sub_sat h⟩
  obtain ⟨D, hD, hd⟩ := mem_pts.1 h
  rcases mem_sat.1 hD with g | ⟨r, g, rfl⟩
  · exact mem_pts.2 ⟨D, g, hd⟩
  · obtain ⟨i, _, rfl⟩ := mem_image.1 hd
    exact g.live i

theorem starts_sat {x : P} : x ∈ starts (sat cup F) ↔ x ∈ starts F := by
  refine ⟨fun h => ?_, fun h => starts_mono sub_sat h⟩
  obtain ⟨D, hD, hx, hx'⟩ := mem_starts.1 h
  rcases mem_sat.1 hD with g | ⟨r, g, rfl⟩
  · exact mem_starts.2 ⟨D, g, hx, hx'⟩
  · obtain ⟨i, _, rfl⟩ := mem_image.1 hx
    have e : r i = r 0 := le_antisymm (hx' _ (mem_image_of_mem r (mem_univ 0))) (g.mono.monotone (Fin.zero_le i))
    rw [e]
    exact g.start

theorem ends_sat {x : P} : x ∈ ends (sat cup F) ↔ x ∈ ends F := by
  refine ⟨fun h => ?_, fun h => ends_mono sub_sat h⟩
  obtain ⟨D, hD, hx, hx'⟩ := mem_ends.1 h
  rcases mem_sat.1 hD with g | ⟨r, g, rfl⟩
  · exact mem_ends.2 ⟨D, g, hx, hx'⟩
  · obtain ⟨i, _, rfl⟩ := mem_image.1 hx
    have e : r i = r 5 := le_antisymm (g.mono.monotone (Fin.le_last i)) (hx' _ (mem_image_of_mem r (mem_univ 5)))
    rw [e]
    exact g.last

theorem six_sat (h : SixCups cup Q F) : SixCups cup Q (sat cup F) := by
  intro D hD
  rcases mem_sat.1 hD with h' | ⟨r, h', rfl⟩
  · exact h D h'
  · have a := Side.arc_of_fin (Q := Q) h'.mono h'.isCup fun i => Side.pts_sub h (h'.live i)
    exact ⟨a.subset, a.isCup, a.card⟩

/-- A path all of whose points are before `H`, whose cup is a member. -/
theorem to_left {r : Fin 6 → P} (hG : univ.image r ∈ G) (h : SixIn cup G r) (hH : ∀ i, r i < H) : SixIn cup (left G H) r := by
  have hD : univ.image r ∈ left G H := mem_left.2 ⟨hG, fun d hd => by
    obtain ⟨i, _, rfl⟩ := mem_image.1 hd
    exact hH i⟩
  have hc : #(univ.image r) = 6 := by
    rw [card_image_of_injective _ h.mono.injective, card_univ, Fintype.card_fin]
  obtain ⟨h1, h2⟩ := Side.roles_of_member hD hc h.mono fun i => mem_image_of_mem r (mem_univ i)
  exact ⟨h.mono, h.isCup, fun i => mem_pts.2 ⟨_, hD, mem_image_of_mem r (mem_univ i)⟩, h1, h2⟩

theorem image_mem_sat {r : Fin 6 → P} (h : SixIn cup F r) : univ.image r ∈ sat cup F := mem_sat.2 (Or.inr ⟨r, h, rfl⟩)

theorem to_left_sat {r : Fin 6 → P} (h : SixIn cup F r) (hH : ∀ i, r i < H) : SixIn cup (left (sat cup F) H) r :=
  to_left (image_mem_sat h) (h.mono_fam sub_sat) hH

/-- The same for a path read from right to left. -/
theorem to_right_sat {r : Fin 6 → P} (h : SixIn (P := Pᵒᵈ) (rev cup) F r) (hH : ∀ i, H < r i) :
    SixIn (P := Pᵒᵈ) (rev cup) (left (P := Pᵒᵈ) (sat (P := P) cup F) H) r := by
  have h1 : SixIn cup F fun i => r i.rev := SixIn.dual (P := Pᵒᵈ) (cup := rev cup) h
  have h2 : (univ.image fun i : Fin 6 => r i.rev : Finset P) = univ.image r := by
    ext x
    simp only [mem_image, mem_univ, true_and]
    exact ⟨fun ⟨i, e⟩ => ⟨i.rev, e⟩, fun ⟨i, e⟩ => ⟨i.rev, by rw [Fin.rev_rev]; exact e⟩⟩
  have h3 := image_mem_sat h1
  rw [h2] at h3
  have h4 : F ⊆ sat cup F := sub_sat
  revert h3 h4
  generalize sat cup F = G
  intro h3 h4
  exact to_left (P := Pᵒᵈ) (G := G) h3 (SixIn.mono_fam (P := Pᵒᵈ) h h4) hH

end Sat

theorem corner_sat (h : Corner cup Q F H) : Corner cup Q (sat cup F) H where
  six := six_sat h.six
  posS := fun x hx => h.posS x (starts_sat.1 hx)
  posE := fun x hx => h.posE x (ends_sat.1 hx)
  live := pts_sat.2 h.live
  corner := fun d hd e he => h.corner d (pts_sat.1 hd) e (pts_sat.1 he)
  left_ne := h.left_ne.mono (filter_subset_filter _ sub_sat)
  right_ne := h.right_ne.mono (filter_subset_filter _ sub_sat)

/-! ### Starts and ends -/

theorem isSt_of (h6 : SixCups cup Q F) {x : P} (hx : x ∈ starts F) : IsSt cup Q x := by
  obtain ⟨D, _, p, _, hA⟩ := h6.arc_of_start hx
  exact hA.isSt

theorem isEn_of (h6 : SixCups cup Q F) {x : P} (hx : x ∈ ends F) : IsEn cup Q x := by
  obtain ⟨D, _, p, _, hA⟩ := h6.arc_of_end hx
  exact hA.isEn

theorem Corner.six_st (B : Ban cup Q) (C : Corner cup Q F H) {x : P} (hx : x ∈ starts F) : lab cup Q x ∈ six :=
  lab_mem_six B (isSt_of C.six hx) (C.posS x hx)

theorem Corner.six_en (B : Ban cup Q) (C : Corner cup Q F H) {x : P} (hx : x ∈ ends F) : labR cup Q x ∈ six :=
  labR_mem_six B (isEn_of C.six hx) (C.posE x hx)

/-! ### The strict left side -/

/-- A start after `H` with the negative turns at `H`. -/
theorem Corner.exists_y (C : Corner cup Q F H) : ∃ y, IsSt cup Q y ∧ H < y ∧ ∀ d ∈ pts F, d < H → ¬ cup d H y := by
  obtain ⟨D, hD⟩ := C.right_ne
  obtain ⟨s, hs, _⟩ := Side.exists_sixIn (Side.six_right C.six) hD
  obtain ⟨g1, g2⟩ := Side.right_pts (hs.live 0)
  exact ⟨s 0, isSt_of (Side.six_right C.six) hs.start, g2, fun d hd hdH => C.corner d hd _ g1 hdH g2⟩

section Fan
open Side

/-- "**Lemma.** Suppose there are at least four distinct second vertices on live six-cups strictly right of H. No live four-cup
Y,a,b,c strictly left of H satisfies D(a,b)≥3 and D(b,c)≥2." (`y` is the paper's Y.) -/
theorem no_fan (A : Ambient cup Q) (C : Corner cup Q F H) {S : Finset P} (hS : 4 ≤ #S)
    (hS' : ∀ s ∈ S, ∃ r, SixIn cup (right F H) r ∧ r 1 = s) {y a b c : P} (hy : y ∈ pts F) (ha : a ∈ pts F)
    (hb : b ∈ pts F) (hc : c ∈ pts F) (ya : y < a) (ab : a < b) (bc : b < c) (cH : c < H) (h1 : cup y a b)
    (h2 : cup a b c) (d1 : 3 ≤ rk (neg cup) Q a b) (d2 : 2 ≤ rk (neg cup) Q b c) : False := by
  have B := A.ban
  have hr := B.rule
  have hF := pts_sub C.six
  have hR : pts (right F H) ⊆ Q := pts_sub (six_right C.six)
  have hH := hF C.live
  have bH := bc.trans cH
  have aH := ab.trans bH
  have yH := ya.trans aH
  -- a second vertex `r 1`
  have mem : ∀ {r}, SixIn cup (right F H) r → ∀ i, r i ∈ pts F ∧ H < r i ∧ r i ∈ Q := fun h i =>
    ⟨(right_pts (h.live i)).1, (right_pts (h.live i)).2, hR (h.live i)⟩
  have f1 : ∀ {r}, SixIn cup (right F H) r → ∀ d ∈ pts F, d < H → ¬ cup d H (r 0) := fun h d hd hdH =>
    C.corner d hd _ (mem h 0).1 hdH (mem h 0).2.1
  have f2 : ∀ {r}, SixIn cup (right F H) r → ¬ cup H (r 0) (r 1) := fun h =>
    st_neg B (rkO_six hr h hR).2 hH (mem h 0).2.1
  have l01 : ∀ {r}, SixIn cup (right F H) r → r 0 < r 1 := fun h => h.mono (by decide)
  have l12 : ∀ {r}, SixIn cup (right F H) r → r 1 < r 2 := fun h => h.mono (by decide)
  -- `[b, X, x₁]` is negative
  have g1 : ∀ {r}, SixIn cup (right F H) r → ¬ cup b (r 1) (r 2) := by
    intro r h hc'
    obtain ⟨m1, m2⟩ := all_cups hr (r := ![b, r 1, r 2, r 3, r 4, r 5]) (bH.trans (mem h 1).2.1) (l12 (r := r) h)
      (h.mono (by decide)) (h.mono (by decide)) (h.mono (by decide)) hc' (h.isCup 1 2 3 (by decide) (by decide))
      (h.isCup 2 3 4 (by decide) (by decide)) (h.isCup 3 4 5 (by decide) (by decide))
    have h3 := arc_of_fin (Q := Q) m1 m2 (fun i => by
      fin_cases i
      exacts [hF hb, (mem h 1).2.2, (mem h 2).2.2, (mem h 3).2.2, (mem h 4).2.2, (mem h 5).2.2])
    exact C.corner b hb (r 5) (mem h 5).1 bH (mem h 5).2.1 (h3.chord B hH bH (mem h 5).2.1)
  -- `[a, b, X]` is positive
  have g2 : ∀ {r}, SixIn cup (right F H) r → cup a b (r 1) := by
    intro r h
    by_contra n
    have e1 := rkD_step hr (hF ha) (hF hb) (mem h 1).2.2 ab (bH.trans (mem h 1).2.1) n
    have e2 := rkD_step hr (hF hb) (mem h 1).2.2 (mem h 2).2.2 (bH.trans (mem h 1).2.1) (l12 h) (g1 h)
    have := rkD_le B (r 1) (r 2)
    omega
  -- no second vertex starts a 6-cup of live right points
  have g3 : ∀ {r r'}, SixIn cup (right F H) r → SixIn cup (right F H) r' → r 1 < r' 1 → ¬ cup (r 1) (r' 1) (r' 2) := by
    intro r r' h h' hlt n
    have e1 := rkO_step hr (mem h 1).2.2 (mem h' 1).2.2 (mem h' 2).2.2 hlt (l12 h') n
    have e2 := (rkO_six hr h' hR).1
    have n1 : ¬ cup (r 0) (r 1) (r' 1) := st_neg B (x := r 1) (b := r' 1) (by omega) (mem h 0).2.2 (l01 h)
    exact cup4_cap5 A (hF hy) (hF ha) (hF hb) (mem h' 1).2.2 hH (mem h 0).2.2 (mem h 1).2.2 ya ab
      (bH.trans (mem h' 1).2.1) yH (mem h 0).2.1 (l01 h) hlt h1 (g2 h') (f1 h y hy yH) (f2 h) n1
  have g4 : ∀ {r}, SixIn cup (right F H) r → ¬ cup b c (r 1) := fun {r} h n =>
    cup5_cap4 A (hF hy) (hF ha) (hF hb) (hF hc) (mem h 1).2.2 hH (mem h 0).2.2 ya ab bc (cH.trans (mem h 1).2.1) yH
      (mem h 0).2.1 (l01 h) h1 h2 n (f1 h y hy yH) (f2 h)
  have g5 : ∀ {r r'}, SixIn cup (right F H) r → SixIn cup (right F H) r' → r 1 < r' 1 → ¬ cup b (r 1) (r' 1) :=
    fun {r r'} h h' hlt n =>
      cup5_cap4 A (hF hy) (hF ha) (hF hb) (mem h 1).2.2 (mem h' 1).2.2 hH (mem h' 0).2.2 ya ab (bH.trans (mem h 1).2.1)
        hlt yH (mem h' 0).2.1 (l01 h') h1 (g2 h) n (f1 h' y hy yH) (f2 h')
  obtain ⟨u, hu, ub, n0, _⟩ := rk_pred (c := neg cup) d2
  have g6 : ∀ {r}, SixIn cup (right F H) r → 2 ≤ rk (neg cup) Q b (r 1) := by
    intro r h
    have n1 := ((neg_rule hr).outer ub bc (cH.trans (mem h 1).2.1) n0 (g4 h)).1
    have e1 := rkD_step hr hu (hF hb) (mem h 1).2.2 ub (bH.trans (mem h 1).2.1) n1
    have e2 := one_le_rk (c := neg cup) hu (hF hb) ub
    omega
  -- a 5-cap cannot end with two second vertices
  have g7 : ∀ {r r'}, SixIn cup (right F H) r → SixIn cup (right F H) r' → r 1 < r' 1 →
      ¬ 4 ≤ rk (neg cup) Q (r 1) (r' 1) := fun {r r'} h h' hlt h4 =>
    g3 h h' hlt (turn_out B h4 (mem h' 2).2.2 (l12 h'))
  have g8 : ∀ {r r'}, SixIn cup (right F H) r → SixIn cup (right F H) r' → r 1 < r' 1 → cup c (r 1) (r' 1) := by
    intro r r' h h' hlt
    by_contra n
    have cr := cH.trans (mem h 1).2.1
    have e1 := rkD_step hr (hF hb) (hF hc) (mem h 1).2.2 bc cr (g4 h)
    have e2 := rkD_step hr (hF hc) (mem h 1).2.2 (mem h' 1).2.2 cr hlt n
    exact g7 h h' hlt (by omega)
  have g9 : ∀ {r r' r''}, SixIn cup (right F H) r → SixIn cup (right F H) r' → SixIn cup (right F H) r'' →
      r 1 < r' 1 → r' 1 < r'' 1 → cup (r 1) (r' 1) (r'' 1) := by
    intro r r' r'' h h' h'' hlt hlt'
    by_contra n
    have e1 := g6 h
    have e2 := rkD_step hr (hF hb) (mem h 1).2.2 (mem h' 1).2.2 (bH.trans (mem h 1).2.1) hlt (g5 h h' hlt)
    have e3 := rkD_step hr (mem h 1).2.2 (mem h' 1).2.2 (mem h'' 1).2.2 hlt hlt' n
    exact g7 h' h'' hlt' (by omega)
  -- four second vertices
  obtain ⟨S₀, hS₀, h4⟩ := exists_subset_card_eq hS
  have hm := (S₀.orderEmbOfFin h4).strictMono
  have hex : ∀ i, ∃ r, SixIn cup (right F H) r ∧ r 1 = S₀.orderEmbOfFin h4 i := fun i =>
    hS' _ (hS₀ (S₀.orderEmbOfFin_mem h4 i))
  obtain ⟨r0, k0, e0⟩ := hex 0
  obtain ⟨r1, k1, e1⟩ := hex 1
  obtain ⟨r2, k2, e2⟩ := hex 2
  obtain ⟨r3, k3, e3⟩ := hex 3
  have l0 : r0 1 < r1 1 := by rw [e0, e1]; exact hm (by decide)
  have l1 : r1 1 < r2 1 := by rw [e1, e2]; exact hm (by decide)
  have l2 : r2 1 < r3 1 := by rw [e2, e3]; exact hm (by decide)
  exact cup5_cap4 A (hF hc) (mem k0 1).2.2 (mem k1 1).2.2 (mem k2 1).2.2 (mem k3 1).2.2 hH (mem k3 0).2.2
    (cH.trans (mem k0 1).2.1) l0 l1 l2 cH (mem k3 0).2.1 (l01 k3) (g8 k0 k1 l0) (g9 k0 k1 k2 l0 l1) (g9 k1 k2 k3 l1 l2)
    (f1 k3 c hc cH) (f2 k3)

end Fan

/-- **The facts about the strict left side.** -/
theorem Corner.sideFacts (A : Ambient cup Q) (C : Corner cup Q F H) : SideFacts cup Q F H where
  end_high := fun e he => by
    have B := A.ban
    obtain ⟨y, hy, hHy, c⟩ := Corner.exists_y C
    obtain ⟨h1, h2⟩ := Side.left_pts (Side.ends_pts he)
    have h3 := (cellR_one (by norm_num)).1 (split_digit B (Side.pts_sub C.six h1) (Side.pts_sub C.six C.live) hy h2 hHy (c e h1 h2))
    have h4 : (labR cup Q e).1 ≤ 3 := IsSt.hgt_le (P := Pᵒᵈ) (cup := rev cup) B.dual (isEn_of (Side.six_left C.six) he)
    omega
  end_turn := fun e he i hi h1 h2 => by
    obtain ⟨y, hy, hHy, c⟩ := Corner.exists_y C
    exact (sg_iff h1 h2).1 (split_end_turn A.ban (isEn_of (Side.six_left C.six) he) (Side.pts_sub C.six hi) (Side.pts_sub C.six C.live) hy h1 h2 hHy
      (c i hi h2))
  no_fan := fun _ hS hS' _ hu _ ha _ hb _ hc h1 h2 h3 h4 c1 c2 h => no_fan A C hS hS' hu ha hb hc h1 h2 h3 h4 c1 c2 h.1 h.2

theorem Corner.sideFacts_right (A : Ambient cup Q) (C : Corner cup Q F H) : SideFacts (P := Pᵒᵈ) (rev cup) Q F H :=
  Corner.sideFacts (P := Pᵒᵈ) A.dual (corner_dual C)

/-- **The paths of a selection on the strict left side have all the properties of `Cover22.Paths`.** -/
theorem paths_of_sel (A : Ambient cup Q) (C : Corner cup Q F H) {k : ℕ} {r : Fin k → Fin 6 → P} (h : Sel cup Q F r)
    (hs : ∀ j, SixIn cup (left F H) (r j)) : Paths cup Q F H r := by
  have B := A.ban
  have hr := A.rule
  have hF := Side.pts_sub C.six
  have hH := hF C.live
  have S : ∀ j, Six cup Q (r j) := fun j => (hs j).six (Side.pts_sub (Side.six_left C.six))
  have l : ∀ j {a b : Fin 6}, a < b → r j a < r j b := fun j _ _ hab => (S j).mono hab
  have lH : ∀ j a, r j a < H := fun j a => (Side.left_pts ((hs j).live a)).2
  obtain ⟨y, hy, hHy, c⟩ := Corner.exists_y C
  have cc : ∀ j a, ¬ cup (r j a) H y := fun j a => c _ (Side.left_pts ((hs j).live a)).1 (lH j a)
  have I5 : ∀ j, 5 ≤ rk cup Q (r j 4) (r j 5) := fun j => ((S j).rk hr).2.2.2.2
  have I4 : ∀ j, 4 ≤ rk cup Q (r j 3) (r j 4) := fun j => ((S j).rk hr).2.2.2.1
  have O5 : ∀ j, 5 ≤ rkO cup Q (r j 0) (r j 1) := fun j => ((S j).rkO hr).1
  have hi : ∀ j, (lab cup Q (r j 0)).1 = 3 → Cell cup Q (r j 0) 1 3 := fun j => (high_iff B ((S j).isSt hr)).2
  have cross : ∀ i j, i ≠ j → ∀ a b c : Fin 6, (a : ℕ) + 1 = b → (b : ℕ) + 1 = c → r i b = r j b →
      ¬ (cup (r i a) (r i b) (r j c) ∧ cup (r j a) (r i b) (r i c)) := fun i j hij a b c hab hbc e => by
    have h1 := h.ang.cross i j hij a b c hab hbc e
    rw [← e] at h1
    exact not_and_or.2 h1
  have eH : ∀ j, (labR cup Q (r j 5)).1 = 3 := fun j => (Corner.sideFacts A C).end_high _ (hs j).last
  exact {
    six := hs
    start_lt := h.start_lt
    end_ne := h.ang.end_ne
    pen_ne := fun i j hij => split_pen_ne B (I5 i) (I5 j) hH hy (lH i 5) (lH j 5) hHy (cc i 5) (cc j 5) ((S i).mem 3) ((S j).mem 3)
      (l i (by decide)) (l j (by decide)) (cross i j hij 3 4 5 rfl rfl)
    pen_ne_end := fun i j e => split_pen_not_end B (I5 i) hH hy (lH i 5) hHy (cc i 5) (e ▸ (S j).isEn hr)
    pen_turn := fun i j hlt => (sg_iff hlt (lH j 4)).1 (split_pen_turn B (I4 i) (I5 j) hH hy hlt (lH j 5) hHy (cc j 4) (cc j 5))
    pen_lt := fun i j => h.high_lt' i j (eH i) (eH j)
    high_rank := fun j h3 => high_rk B (O5 j) (hi j h3)
    high_ne_start := fun i j h3 e => high_not_start B (O5 i) (hi i h3) (e ▸ (S j).isSt hr)
    high_lt := h.high_lt
    c_ne := fun i j hij h1 h2 => share_c hr ((S i).mem 1) ((S j).mem 1) ((S i).mem 2) ((S i).mem 3) ((S j).mem 3) (l i (by decide)) (l j (by decide))
      (l i (by decide)) (l j (by decide)) (cross i j hij 1 2 3 rfl rfl) (not_le.2 h1) (not_le.2 h2)
    z_ne := fun i j hij h1 h2 => share_z B hy (I4 i) (I4 j) ((lH i 4).trans hHy) ((lH j 4).trans hHy) (cross i j hij 2 3 4 rfl rfl) h1 h2
    cross_b := fun i j hij => h.ang.cross i j hij 0 1 2 rfl rfl
    cross_c := fun i j hij => h.ang.cross i j hij 1 2 3 rfl rfl
    cross_z := fun i j hij => h.ang.cross i j hij 2 3 4 rfl rfl }

/-! ### The path through `H` in the same selection -/

/-- What `inclusive` uses about two paths of one selection, in the order `x`, `y`. -/
structure TwoSem (cup : P → P → P → Prop) [∀ a b c, Decidable (cup a b c)] (Q : Finset P) (x y : Fin 6 → P) : Prop where
  rank : Cell cup Q (x 0) 1 3 → 4 ≤ rk (neg cup) Q (x 0) (x 1)
  ne_start : Cell cup Q (x 0) 1 3 → x 1 ≠ y 0
  first_lt : Cell cup Q (x 0) 1 3 → Cell cup Q (y 0) 1 3 → x 0 < y 0 → x 1 < y 1
  before : x 5 < y 1 → 3 ≤ rk (neg cup) Q (y 1) (y 2)
  same : lab cup Q (x 0) = lab cup Q (y 0) → x 0 < y 0 → 3 ≤ rk cup Q (x 0) (y 0)
  disj : lab cup Q (x 0) = lab cup Q (y 0) → labR cup Q (x 5) = labR cup Q (y 5) → x 0 < y 0 → ¬ y 0 < x 5

theorem twoSem (A : Ambient cup Q) {x y : Fin 6 → P} (hx : Six cup Q x) (hy : Six cup Q y) (hne : x 5 ≠ y 5)
    (hlt : (lab cup Q (x 0)).1 = 3 → (lab cup Q (y 0)).1 = 3 → x 0 < y 0 → x 1 < y 1) : TwoSem cup Q x y := by
  have B := A.ban
  have hr := A.rule
  refine ⟨fun h => high_rk B (hx.rkO hr).1 h, fun h e => high_not_start B (hx.rkO hr).1 h (e ▸ hy.isSt hr),
    fun h h' => hlt ((high_iff B (hx.isSt hr)).1 h) ((high_iff B (hy.isSt hr)).1 h'), fun h => dense_before B (hx.isEn hr) h (hy.rkO hr).2.1,
    fun h1 h2 => three_le_rk_of_lab hr (hx.mem 0) (hy.mem 0) h2 h1, fun h1 h2 h3 => dense_disjoint B hx.arc hy.arc hne h1 h2 h3⟩

/-- "This was proved above" and "hold for the extra path by the very same arguments". -/
theorem joint_sem (A : Ambient cup Q) (h6 : SixCups cup Q F) {k : ℕ} {r : Fin k → Fin 6 → P} {t : Fin 6 → P} (h : Joint cup Q F r t) (j : Fin k)
    (S : P → P → P → Prop) (hS : ∀ a b c, S a b c ↔ sgn cup a b c) : r j 0 ≠ t 0 ∧
      (∀ a b c : Fin 6, (a : ℕ) + 1 = b → (b : ℕ) + 1 = c → r j b = t b → ¬ (S (r j a) (r j b) (t c) ∧ S (t a) (t b) (r j c))) ∧
      TwoSem cup Q (r j) t ∧ TwoSem cup Q t (r j) := by
  have hQ := Side.pts_sub h6
  have key : ∀ x y : Fin 6 → P, Sel cup Q F ![x, y] → x 0 ≠ y 0 ∧
      (∀ a b c : Fin 6, (a : ℕ) + 1 = b → (b : ℕ) + 1 = c → x b = y b → ¬ (S (x a) (x b) (y c) ∧ S (y a) (y b) (x c))) ∧
      TwoSem cup Q x y ∧ TwoSem cup Q y x := by
    intro x y s
    have hx : SixIn cup F x := s.six 0
    have hy : SixIn cup F y := s.six 1
    have ne : x 5 ≠ y 5 := s.ang.end_ne 0 1 (by decide)
    refine ⟨s.ang.start_ne 0 1 (by decide), fun a b c hab hbc e => ?_, twoSem A (hx.six hQ) (hy.six hQ) ne (s.high_lt 0 1),
      twoSem A (hy.six hQ) (hx.six hQ) ne.symm (s.high_lt 1 0)⟩
    have l1 : a < b := Fin.lt_def.2 (by omega)
    have l2 : b < c := Fin.lt_def.2 (by omega)
    simp only [hS]
    exact cross_sg (hx.mono l1) (hx.mono l2) (hy.mono l1) (hy.mono l2) (fun e => by
      have h1 : ¬ cup (x a) (x b) (y c) ∨ ¬ cup (y a) (y b) (x c) := s.ang.cross 0 1 (by decide) a b c hab hbc e
      rw [← e] at h1
      exact not_and_or.2 h1) e
  rcases h j with s | s
  · exact key _ _ s
  · obtain ⟨h1, h2, h3, h4⟩ := key _ _ s
    exact ⟨h1.symm, fun a b c hab hbc e h => h2 a b c hab hbc e.symm h.symm, h4, h3⟩

/-! ### The witnesses of the second digit -/

/-- "At a start v choose p<v with I(p,v)≥2 and D(p,v)=A(v), possible since the digit is positive." -/
theorem exists_digit {v : P} (h : 1 ≤ (lab cup Q v).2) :
    ∃ p ∈ Q, p < v ∧ 2 ≤ rk cup Q p v ∧ rk (neg cup) Q p v = (lab cup Q v).2 := by
  obtain ⟨p, hp, h1, h2⟩ := sec_spec (c := cup) (Q := Q) (x := v) h
  exact ⟨p, hp, (rk_mem (c := cup) (Q := Q) (x := p) (y := v) (by omega)).2.2, h1, h2⟩

end Heptagon.Cover21.SplitF
