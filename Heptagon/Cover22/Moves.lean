/-
Copyright (c) 2026 Wilhelm Klopp. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AI systems (Claude, by Anthropic), directed by Wilhelm Klopp
-/
module

public import Heptagon.Cover22.Paths

/-!
# Free deletions and the moves a, b, c

After "Twenty-two points meet every six-cup, and an upper bound for the convex heptagon problem" (hexagonmath.org/2612.07752).

`F` is a family of 6-cups of `Q` (the current cups). `num cup Q F` is the paper's `N`: the number of different labels of starts plus
the number of different labels of ends, all labels taken in `Q`.

* `NoFree`: no free deletion is left, i.e. after the deletion of any one point every label is still used in its role.
  `free_or_noFree`: otherwise some deletion is free.
* `roof_or_corner`: the live points lie below the segment from the first to the last one, or there is a corner `H` of
  their upper hull in between: `i, H, j` is a cap for all live `i < H < j`.
* `NoFree.moveA`, `NoFree.moveB`, `NoFree.moveC`: the facts `EventA`, `EventB`, `EventC` of the interface.
* `killR`, `killL`, `NoFree.payA`: the paired deletion when a label is (3,3); the cost of a move a.
-/

@[expose] public section

open Finset

namespace Heptagon.Cover22

open FourCap

variable {P : Type*} [LinearOrder P]

/-! ### Transversals -/

section Cover

set_option linter.unusedSectionVars false

variable {F G : Finset (Finset P)}

/-- Some `t` points meet all members of `F`. -/
def Cov (F : Finset (Finset P)) (t : ℕ) : Prop := ∃ T : Finset P, #T ≤ t ∧ ∀ D ∈ F, ∃ v ∈ D, v ∈ T

theorem Cov.mono {s t : ℕ} (h : Cov F s) (hst : s ≤ t) : Cov F t := by
  obtain ⟨T, h1, h2⟩ := h
  exact ⟨T, h1.trans hst, h2⟩

theorem cov_empty (t : ℕ) : Cov (∅ : Finset (Finset P)) t := ⟨∅, by simp, by simp⟩

theorem Cov.of_del {v : P} {t : ℕ} (h : Cov (del F v) t) : Cov F (t + 1) := by
  obtain ⟨T, h1, h2⟩ := h
  refine ⟨insert v T, (card_insert_le _ _).trans (by omega), fun D hD => ?_⟩
  by_cases hv : v ∈ D
  · exact ⟨v, hv, mem_insert_self _ _⟩
  · obtain ⟨w, h3, h4⟩ := h2 D (mem_del.2 ⟨hD, hv⟩)
    exact ⟨w, h3, mem_insert_of_mem h4⟩

/-- Two families that together contain every member of `F`. -/
theorem Cov.union {A B : Finset (Finset P)} {s t : ℕ} (hA : Cov A s) (hB : Cov B t)
    (h : ∀ D ∈ F, D ∈ A ∨ D ∈ B) : Cov F (s + t) := by
  obtain ⟨S, h1, h2⟩ := hA
  obtain ⟨T, h3, h4⟩ := hB
  refine ⟨S ∪ T, (card_union_le _ _).trans (by omega), fun D hD => ?_⟩
  rcases h D hD with h5 | h5
  · obtain ⟨v, h6, h7⟩ := h2 D h5
    exact ⟨v, h6, mem_union_left _ h7⟩
  · obtain ⟨v, h6, h7⟩ := h4 D h5
    exact ⟨v, h6, mem_union_right _ h7⟩

/-- The transversal number. -/
theorem exists_min_cov (hF : ∀ D ∈ F, D.Nonempty) :
    ∃ k, Cov F k ∧ ∀ T : Finset P, (∀ D ∈ F, ∃ v ∈ D, v ∈ T) → k ≤ #T := by
  classical
  have h : ∃ t, Cov F t := ⟨_, pts F, le_rfl, fun D hD => by
    obtain ⟨v, hv⟩ := hF D hD
    exact ⟨v, hv, mem_pts.2 ⟨D, hD, hv⟩⟩⟩
  exact ⟨Nat.find h, Nat.find_spec h, fun T hT => Nat.find_min' h ⟨T, le_rfl, hT⟩⟩

theorem pts_mono (h : G ⊆ F) : pts G ⊆ pts F := biUnion_subset_biUnion_of_subset_left _ h

theorem del_dual {v : P} : del (P := Pᵒᵈ) F v = del F v := by
  ext D
  exact (mem_del (P := Pᵒᵈ)).trans mem_del.symm

theorem mem_starts_dual {x : P} : x ∈ starts (P := Pᵒᵈ) F ↔ x ∈ ends F :=
  Iff.of_eq (congrArg (fun S : Finset P => x ∈ S) starts_dual)

theorem mem_ends_dual {x : P} : x ∈ ends (P := Pᵒᵈ) F ↔ x ∈ starts F :=
  Iff.of_eq (congrArg (fun S : Finset P => x ∈ S) ends_dual)

theorem mem_pts_dual {x : P} : x ∈ pts (P := Pᵒᵈ) F ↔ x ∈ pts F :=
  Iff.of_eq (congrArg (fun S : Finset P => x ∈ S) pts_dual)

theorem mem_starts_del_dual {v y : P} : y ∈ starts (P := Pᵒᵈ) (del (P := Pᵒᵈ) F v) ↔ y ∈ ends (del F v) :=
  (Iff.of_eq (congrArg (fun G : Finset (Finset Pᵒᵈ) => y ∈ starts (P := Pᵒᵈ) G) del_dual)).trans mem_starts_dual

theorem mem_ends_del_dual {v y : P} : y ∈ ends (P := Pᵒᵈ) (del (P := Pᵒᵈ) F v) ↔ y ∈ starts (del F v) :=
  (Iff.of_eq (congrArg (fun G : Finset (Finset Pᵒᵈ) => y ∈ ends (P := Pᵒᵈ) G) del_dual)).trans mem_ends_dual

theorem mem_ends_del_del_dual {v w y : P} :
    y ∈ ends (P := Pᵒᵈ) (del (P := Pᵒᵈ) (del (P := Pᵒᵈ) F v) w) ↔ y ∈ starts (del (del F v) w) :=
  (Iff.of_eq (congrArg (fun G : Finset (Finset Pᵒᵈ) => y ∈ ends (P := Pᵒᵈ) (del (P := Pᵒᵈ) G w)) del_dual)).trans
    mem_ends_del_dual

theorem del_comm (x p : P) : del (del F x) p = del (del F p) x := by
  ext D
  simp only [mem_del]
  tauto

end Cover

/-! ### The number of labels -/

section Labels

variable {cup : P → P → P → Prop} [∀ a b c, Decidable (cup a b c)] {Q : Finset P}
  {F G : Finset (Finset P)}

variable (cup Q) in
/-- `N`: the number of labels on starts plus the number of labels on ends. -/
def num (F : Finset (Finset P)) : ℕ := numLabels (lab cup Q) (labR cup Q) F

theorem num_mono (h : G ⊆ F) : num cup Q G ≤ num cup Q F := numLabels_mono h

theorem two_le_num (h : SixCups cup Q F) (hne : F.Nonempty) : 2 ≤ num cup Q F := h.two_le_numLabels hne

theorem num_dual : num (P := Pᵒᵈ) (rev cup) Q F = num cup Q F := by
  unfold num numLabels
  rw [starts_dual, ends_dual, Nat.add_comm]
  rfl

omit [LinearOrder P] [∀ a b c, Decidable (cup a b c)] in
theorem card_image_lt [DecidableEq P] {f : P → ℕ × ℕ} {A B : Finset P} (h : A ⊆ B) {x : P} (hx : x ∈ B)
    (hf : ∀ y ∈ A, f y ≠ f x) : #(A.image f) + 1 ≤ #(B.image f) :=
  card_lt_card ((ssubset_iff_of_subset (image_subset_image h)).2 ⟨f x, mem_image_of_mem _ hx, fun h2 => by
    obtain ⟨y, hy, he⟩ := mem_image.1 h2
    exact hf y hy he⟩)

/-- A label that no start uses any more. -/
theorem num_lt_of_start (h : G ⊆ F) {x : P} (hx : x ∈ starts F)
    (hl : ∀ y ∈ starts G, lab cup Q y ≠ lab cup Q x) : num cup Q G + 1 ≤ num cup Q F := by
  have h1 := card_image_lt (starts_mono h) hx hl
  have h2 := card_le_card (image_subset_image (f := labR cup Q) (ends_mono h))
  unfold num numLabels
  omega

theorem num_lt_of_end (h : G ⊆ F) {p : P} (hp : p ∈ ends F)
    (hl : ∀ q ∈ ends G, labR cup Q q ≠ labR cup Q p) : num cup Q G + 1 ≤ num cup Q F := by
  have h1 := card_image_lt (ends_mono h) hp hl
  have h2 := card_le_card (image_subset_image (f := lab cup Q) (starts_mono h))
  unfold num numLabels
  omega

theorem num_lt_of_both (h : G ⊆ F) {x p : P} (hx : x ∈ starts F)
    (hl : ∀ y ∈ starts G, lab cup Q y ≠ lab cup Q x) (hp : p ∈ ends F)
    (hl' : ∀ q ∈ ends G, labR cup Q q ≠ labR cup Q p) : num cup Q G + 2 ≤ num cup Q F := by
  have h1 := card_image_lt (ends_mono h) hp hl'
  have h2 := card_image_lt (starts_mono h) hx hl
  unfold num numLabels
  omega

/-! ### Free deletions -/

variable (cup Q) in
/-- No free deletion is left: whichever point is deleted, every label is still used in its role. -/
structure NoFree (F : Finset (Finset P)) : Prop where
  six : SixCups cup Q F
  nonempty : F.Nonempty
  keepStart : ∀ v, ∀ x ∈ starts F, ∃ y ∈ starts (del F v), lab cup Q y = lab cup Q x
  keepEnd : ∀ v, ∀ p ∈ ends F, ∃ q ∈ ends (del F v), labR cup Q q = labR cup Q p

/-- **Free deletions.** -/
theorem free_or_noFree (h : SixCups cup Q F) (hne : F.Nonempty) :
    NoFree cup Q F ∨ ∃ v, (∃ D ∈ F, v ∈ D) ∧ num cup Q (del F v) + 1 ≤ num cup Q F := by
  by_contra hcon
  rw [not_or, not_exists] at hcon
  have hself : ∀ v, (¬ ∃ D ∈ F, v ∈ D) → del F v = F := fun v hv =>
    filter_true_of_mem fun D hD hvD => hv ⟨D, hD, hvD⟩
  refine hcon.1 ⟨h, hne, fun v x hx => ?_, fun v p hp => ?_⟩
  · by_contra h1
    have hv : ∃ D ∈ F, v ∈ D := by
      by_contra h2
      exact h1 ⟨x, by rwa [hself v h2], rfl⟩
    exact hcon.2 v ⟨hv, num_lt_of_start del_subset hx fun y hy he => h1 ⟨y, hy, he⟩⟩
  · by_contra h1
    have hv : ∃ D ∈ F, v ∈ D := by
      by_contra h2
      exact h1 ⟨p, by rwa [hself v h2], rfl⟩
    exact hcon.2 v ⟨hv, num_lt_of_end del_subset hp fun y hy he => h1 ⟨y, hy, he⟩⟩

theorem NoFree.dual (h : NoFree cup Q F) : NoFree (P := Pᵒᵈ) (rev cup) Q F where
  six := SixCups.dual h.six
  nonempty := h.nonempty
  keepStart := fun v x hx => by
    rw [starts_dual] at hx
    obtain ⟨y, hy, he⟩ := h.keepEnd v x hx
    exact ⟨y, (mem_starts_del_dual (P := P)).2 hy, he⟩
  keepEnd := fun v x hx => by
    rw [ends_dual] at hx
    obtain ⟨y, hy, he⟩ := h.keepStart v x hx
    exact ⟨y, (mem_ends_del_dual (P := P)).2 hy, he⟩

theorem NoFree.del_nonempty (h : NoFree cup Q F) (v : P) : (del F v).Nonempty := by
  obtain ⟨D, hD⟩ := h.nonempty
  obtain ⟨x, _, _, hx, _⟩ := h.six.exists_start hD
  obtain ⟨y, hy, _⟩ := h.keepStart v x hx
  obtain ⟨E, hE, _⟩ := mem_starts.1 hy
  exact ⟨E, hE⟩

theorem NoFree.stuck (h : NoFree cup Q F) : Stuck cup Q F := by
  refine ⟨h.nonempty, fun x hx => ?_, fun p hp => ?_⟩
  · obtain ⟨y, hy, he⟩ := h.keepStart x x hx
    exact ⟨y, starts_mono del_subset hy, fun e => notMem_starts_del (e ▸ hy), he⟩
  · obtain ⟨y, hy, he⟩ := h.keepEnd p p hp
    exact ⟨y, ends_mono del_subset hy, fun e => notMem_ends_del (e ▸ hy), he⟩

/-- Every start of a stuck family has a label with positive second digit. -/
theorem one_le_sec_of_stuck (B : Ban cup Q) (h6 : SixCups cup Q F) (h : Stuck cup Q F) {x : P}
    (hx : x ∈ starts F) : 1 ≤ sec cup Q x := by
  obtain ⟨y, hy, hne, he⟩ := h.2.1 x hx
  exact one_le_sec_of_lab_eq B (Side.pts_sub h6 (Side.starts_pts hx)) (Side.pts_sub h6 (Side.starts_pts hy)) hne.symm he.symm

end Labels

/-! ### Below the chord, or a corner -/

section Hull

variable {cup : P → P → P → Prop} {Q : Finset P} {F : Finset (Finset P)}

/-- Among points to the right of `x` one is highest as seen from `x`. -/
theorem exists_highest (hr : FourPointRule cup) (x : P) (S : Finset P) (hS : ∀ v ∈ S, x < v)
    (hne : S.Nonempty) : ∃ u ∈ S, (∀ v ∈ S, v < u → cup x v u) ∧ ∀ v ∈ S, u < v → ¬ cup x u v := by
  induction S using Finset.induction_on_max with
  | empty => exact absurd hne (by simp)
  | insert w S hw ih =>
    rcases S.eq_empty_or_nonempty with rfl | hne'
    · exact ⟨w, by simp, by simp, by simp⟩
    obtain ⟨u, hu, h1, h2⟩ := ih (fun v hv => hS v (mem_insert_of_mem hv)) hne'
    have hxu := hS u (mem_insert_of_mem hu)
    by_cases hc : cup x u w
    · refine ⟨w, mem_insert_self _ _, fun v hv hvw => ?_, fun v hv hwv => ?_⟩
      · have hv := mem_of_mem_insert_of_ne hv hvw.ne
        have hxv := hS v (mem_insert_of_mem hv)
        rcases lt_trichotomy v u with h | rfl | h
        · by_contra n
          exact (hr x v u w hxv h (hw u hu)).1 ⟨h1 v hv h, n, hc⟩
        · exact hc
        · by_contra n
          exact (hr x u v w hxu h (hw v hv)).2.1 ⟨h2 v hv h, hc, n⟩
      · rcases mem_insert.1 hv with rfl | hv
        · exact absurd hwv (lt_irrefl _)
        · exact absurd hwv (hw v hv).not_gt
    · refine ⟨u, mem_insert_of_mem hu, fun v hv hvu => ?_, fun v hv huv => ?_⟩
      · rcases mem_insert.1 hv with rfl | hv
        · exact absurd hvu (hw u hu).not_gt
        · exact h1 v hv hvu
      · rcases mem_insert.1 hv with rfl | hv
        · exact hc
        · exact h2 v hv huv

/-- **The dichotomy.** Either all live points lie below the segment from the first to the last one, or there is an upper
corner in between. -/
theorem roof_or_corner (hr : FourPointRule cup) {x p : P} (hmin : ∀ v ∈ pts F, x ≤ v) (hmax : ∀ v ∈ pts F, v ≤ p) :
    (∀ d ∈ pts F, x < d → d < p → cup x d p) ∨
      ∃ H ∈ pts F, x < H ∧ (p ∈ pts F → H < p) ∧ ∀ d ∈ pts F, ∀ e ∈ pts F, d < H → H < e → ¬ cup d H e := by
  by_cases h : ∀ d ∈ pts F, x < d → d < p → cup x d p
  · exact Or.inl h
  refine Or.inr ?_
  simp only [not_forall] at h
  obtain ⟨u, hu, hxu, hup, hc⟩ := h
  obtain ⟨H, hH, h1, h2⟩ := exists_highest hr x ((pts F).filter fun v => x < v)
    (fun v hv => (mem_filter.1 hv).2) ⟨u, mem_filter.2 ⟨hu, hxu⟩⟩
  obtain ⟨hHF, hxH⟩ := mem_filter.1 hH
  have hHp : H ≠ p := by
    rintro rfl
    exact hc (h1 u (mem_filter.2 ⟨hu, hxu⟩) hup)
  refine ⟨H, hHF, hxH, fun _ => lt_of_le_of_ne (hmax H hHF) hHp, fun i hi j hj hiH hHj => ?_⟩
  have h3 := h2 j (mem_filter.2 ⟨hj, hxH.trans hHj⟩) hHj
  rcases (hmin i hi).eq_or_lt with rfl | hxi
  · exact h3
  · have h4 := h1 i (mem_filter.2 ⟨hi, hxi⟩) hiH
    exact fun h5 => (hr x i H j hxi hiH hHj).2.2.2.2.1 ⟨h4, h3, h5⟩

/-- No 6-cup straddles a corner. -/
theorem corner_sides (B : Ban cup Q) (hF : SixCups cup Q F) {H : P} (hH : H ∈ pts F)
    (h : ∀ d ∈ pts F, ∀ e ∈ pts F, d < H → H < e → ¬ cup d H e) :
    ∀ D ∈ del F H, D ∈ left F H ∨ D ∈ right F H := by
  intro D hD
  have hDF := (mem_del.1 hD).1
  rcases hull_split B hF (Side.pts_sub hF hH) (fun D hD D' hD' a ha b hb h1 h2 =>
    h a (mem_pts.2 ⟨D, hD, ha⟩) b (mem_pts.2 ⟨D', hD', hb⟩) h1 h2) D hD with h1 | h1
  · exact Or.inl (mem_left.2 ⟨hDF, h1⟩)
  · exact Or.inr (mem_right.2 ⟨hDF, h1⟩)

/-- A 6-cup through a corner ends or starts there. -/
theorem corner_role (hF : SixCups cup Q F) {H : P}
    (h : ∀ d ∈ pts F, ∀ e ∈ pts F, d < H → H < e → ¬ cup d H e) {D : Finset P} (hD : D ∈ F)
    (hHD : H ∈ D) : (H ∈ ends F ∧ ∀ d ∈ D, d ≤ H) ∨ (H ∈ starts F ∧ ∀ d ∈ D, H ≤ d) := by
  obtain ⟨x, p, hA, _, _⟩ := hF.exists_start hD
  rcases (hA.start_le H hHD).eq_or_lt with rfl | h1
  · exact Or.inr ⟨mem_starts.2 ⟨D, hD, hHD, hA.start_le⟩, hA.start_le⟩
  rcases (hA.le_end H hHD).eq_or_lt with rfl | h2
  · exact Or.inl ⟨mem_ends.2 ⟨D, hD, hHD, hA.le_end⟩, hA.le_end⟩
  exact absurd (hA.isCup x hA.mem_start H hHD p hA.mem_end h1 h2)
    (h x (mem_pts.2 ⟨D, hD, hA.mem_start⟩) p (mem_pts.2 ⟨D, hD, hA.mem_end⟩) h1 h2)

end Hull

/-! ### Move a -/

section MoveA

variable {cup : P → P → P → Prop} [∀ a b c, Decidable (cup a b c)] {Q : Finset P}
  {F : Finset (Finset P)}

theorem labA_mem {a : ℕ × ℕ} (h1 : 2 ≤ a.2) (h2 : a.2 ≤ a.1) (h3 : a.1 ≤ 3) :
    a ∈ ({(2, 2), (3, 2), (3, 3)} : Finset (ℕ × ℕ)) := by
  obtain ⟨a, b⟩ := a
  simp only [mem_insert, mem_singleton, Prod.mk.injEq] at *
  omega

theorem labB_mem {a : ℕ × ℕ} (h0 : 2 ≤ a.1) (h1 : 1 ≤ a.2) (h2 : a.2 ≤ a.1) (h3 : a.1 ≤ 3) :
    a ∈ ({(2, 1), (2, 2), (3, 1), (3, 2), (3, 3)} : Finset (ℕ × ℕ)) := by
  obtain ⟨a, b⟩ := a
  simp only [mem_insert, mem_singleton, Prod.mk.injEq] at *
  omega

/-- One half of a move a; the other half is this one read from right to left. -/
theorem moveA_half (B : Ban cup Q) {x q y p : P} (hx : x ∈ Q) (hq : q ∈ Q) (hy : y ∈ Q) (hp : p ∈ Q)
    (hxq : x < q) (hqy : q < y) (hyp : y < p) (c : cup x q p) (h1 : 3 ≤ rk cup Q x y)
    (h2 : 3 ≤ rkO cup Q q p) (h3 : 2 ≤ rk (neg cup) Q q y) (hs : sec cup Q x = sec cup Q y) :
    2 ≤ sec cup Q x ∧ 3 ≤ rk (neg cup) Q x q ∧ 4 ≤ rkO cup Q x q ∧ cup x q y := by
  obtain ⟨g1, g2⟩ := B.fail_left hx hq hy hp hxq hqy hyp c h1 h2 h3 hs
  have g3 := rkO_step B.rule hx hq hp hxq (hqy.trans hyp) c
  refine ⟨g1, by omega, by omega, ?_⟩
  by_contra h
  have h3 := rk_mono' B.rule hx hq hxq hqy h
  have h4 := rk_step B.rule hx hq hp hxq (hqy.trans hyp) c
  have := B.cups q p
  omega

/-- **Move a.** `x`, `p` are the first and the last live point and all live points lie below the segment from `x` to `p`. -/
theorem NoFree.moveA (B : Ban cup Q) (h : NoFree cup Q F) {x p : P} (hx : x ∈ starts F) (hp : p ∈ ends F)
    (hmin : ∀ v ∈ pts F, x ≤ v) (hmax : ∀ v ∈ pts F, v ≤ p) (hc : ∀ d ∈ pts F, x < d → d < p → cup x d p) :
    ∃ q y, ∀ G, EventA cup Q ⟨F, G, x, q, y, p⟩ := by
  obtain ⟨y, hy, hyx, hL⟩ := h.stuck.2.1 x hx
  obtain ⟨q, hq, hqp, hR⟩ := h.stuck.2.2 p hp
  have hroof : Roof cup F x p := fun D hD u hu h1 h2 => hc u (mem_pts.2 ⟨D, hD, hu⟩) h1 h2
  have hd : Double cup Q F x p := ⟨hx, fun y hy => hmin y (Side.starts_pts hy), hp,
    fun q hq => hmax q (Side.ends_pts hq), ⟨y, hy, hyx, hL⟩, ⟨q, hq, hqp, hR⟩⟩
  have f := hd.facts B h.six hroof hy hyx (congrArg Prod.fst hL).le (congrArg Prod.snd hL).le hq hqp hR
  obtain ⟨_, _, _, _, hAx⟩ := h.six.arc_of_start hx
  obtain ⟨_, _, _, _, hAp⟩ := h.six.arc_of_end hp
  obtain ⟨_, _, _, _, hAy⟩ := h.six.arc_of_start hy
  obtain ⟨_, _, _, _, hAq⟩ := h.six.arc_of_end hq
  have xQ := hAx.subset hAx.mem_start
  have pQ := hAp.subset hAp.mem_end
  have yQ := hAy.subset hAy.mem_start
  have qQ := hAq.subset hAq.mem_end
  obtain ⟨g1, g2, g3, g4⟩ := moveA_half B xQ qQ yQ pQ f.lt1 f.lt2 f.lt3 f.signZ f.rankA f.rankZ
    (hAq.two_le_cap B yQ f.lt2) (congrArg Prod.snd hL).symm
  have k := moveA_half (P := Pᵒᵈ) (cup := rev cup) B.dual (x := p) (q := y) (y := q) (p := x) pQ yQ qQ xQ
    f.lt3 f.lt2 f.lt1 f.signA f.rankZ f.rankA (hAy.dual.two_le_cap B.dual qQ f.lt2) (congrArg Prod.snd hR).symm
  have k1 : 2 ≤ (labR cup Q p).2 := k.1
  have k2 : 3 ≤ rkE cup Q y p := k.2.1
  have k3 : 4 ≤ rk cup Q y p := k.2.2.1
  have k4 : cup q y p := k.2.2.2
  have l1 : (labR cup Q p).2 ≤ (labR cup Q p).1 := sec_le_hgt (P := Pᵒᵈ) (c := rev cup) (Q := Q) (x := p)
  have l2 : (labR cup Q p).1 ≤ 3 := hAp.dual.hgt_le B.dual
  exact ⟨q, y, fun G =>
    { six := h.six
      stuck := h.stuck
      x_start := hx
      p_end := hp
      first := hmin
      last := hmax
      chord := hc
      y_start := hy
      q_end := hq
      lab_eq := hL
      labR_eq := hR
      xq := f.lt1
      qy := f.lt2
      yp := f.lt3
      cup_xqy := g4
      cup_qyp := k4
      rank_yp := k3
      rank_xq := g3
      cap_xq := g2
      cap_yp := k2
      lab_x := labA_mem g1 sec_le_hgt (hAx.hgt_le B)
      labR_p := labA_mem k1 l1 l2 }⟩

/-- **The paired deletion.** If `x` has the label (3,3), no end with the label of `p` survives the deletion of
`x` and `p`: So all cups that end at such a `q` start at `x`, and without `x` and `p` the label of `p` is gone. -/
theorem killR (B : Ban cup Q) (h6 : SixCups cup Q F) {x p : P} (hd : Double cup Q F x p) (hroof : Roof cup F x p)
    (h33 : lab cup Q x = (3, 3)) : ∀ t ∈ ends (del (del F x) p), labR cup Q t ≠ labR cup Q p := by
  intro t ht hR
  obtain ⟨D, hD, htD, hmax⟩ := mem_ends.1 ht
  obtain ⟨hD1, hpD⟩ := mem_del.1 hD
  obtain ⟨hDF, hxD⟩ := mem_del.1 hD1
  obtain ⟨s, t', hA, hs, ht'⟩ := h6.exists_start hDF
  have e : t' = t := le_antisymm (hmax t' hA.mem_end) (hA.le_end t htD)
  rw [e] at hA ht'
  have hsx : s ≠ x := fun e => hxD (e ▸ hA.mem_start)
  have htp : t ≠ p := fun e => hpD (e ▸ htD)
  have h1 := hA.hgt_le B
  have h2 := sec_le_hgt (c := cup) (Q := Q) (x := s)
  have h3 : hgt cup Q x = 3 := congrArg Prod.fst h33
  have h4 : sec cup Q x = 3 := congrArg Prod.snd h33
  exact lt_asymm hA.lt (hd.facts B h6 hroof hs hsx (by omega) (by omega) ht' htp hR).lt2

omit [∀ a b c, Decidable (cup a b c)] in
theorem roof_dual {x p : P} (h : Roof cup F x p) : Roof (P := Pᵒᵈ) (rev cup) F p x :=
  fun D hD u hu h1 h2 => h D hD u hu h2 h1

theorem double_dual {x p : P} (h : Double cup Q F x p) : Double (P := Pᵒᵈ) (rev cup) Q F p x where
  start := by rw [starts_dual]; exact h.isEnd
  first := by rw [starts_dual]; exact h.last
  isEnd := by rw [ends_dual]; exact h.start
  last := by rw [ends_dual]; exact h.first
  repStart := by rw [starts_dual]; exact h.repEnd
  repEnd := by rw [ends_dual]; exact h.repStart

/-- The case `R(p) = 33` is the same, read from right to left. -/
theorem killL (B : Ban cup Q) (h6 : SixCups cup Q F) {x p : P} (hd : Double cup Q F x p) (hroof : Roof cup F x p)
    (h33 : labR cup Q p = (3, 3)) : ∀ t ∈ starts (del (del F x) p), lab cup Q t ≠ lab cup Q x := by
  intro t ht
  refine killR (P := Pᵒᵈ) B.dual (SixCups.dual h6) (double_dual hd) (roof_dual hroof) h33 t
    ((mem_ends_del_del_dual (P := P)).2 ?_)
  rw [del_comm]
  exact ht

/-- **The cost of a move a.** Three cases: both extreme labels are (3,3) and the deletion of `x`, `p` removes two labels (or
everything); one is, and the deletion of `x`, `p` removes one label (or everything); neither is, and `x` is deleted. -/
theorem NoFree.payA (B : Ban cup Q) (h : NoFree cup Q F) {x q y p : P} (hE : ∀ G, EventA cup Q ⟨F, G, x, q, y, p⟩) :
    num cup Q (del (del F x) p) + 2 ≤ num cup Q F ∨
    (AfterA cup Q ⟨F, del (del F x) p, x, q, y, p⟩ ∧ num cup Q (del (del F x) p) + 1 ≤ num cup Q F) ∨
    AfterA cup Q ⟨F, del F x, x, q, y, p⟩ := by
  have E := hE ∅
  have hroof : Roof cup F x p := fun D hD u hu h1 h2 => E.chord u (mem_pts.2 ⟨D, hD, hu⟩) h1 h2
  have hd : Double cup Q F x p := ⟨E.x_start, fun y hy => E.first y (Side.starts_pts hy), E.p_end,
    fun q hq => E.last q (Side.ends_pts hq), h.stuck.2.1 x E.x_start, h.stuck.2.2 p E.p_end⟩
  have hsub : del (del F x) p ⊆ F := del_subset.trans del_subset
  have hgt : ∀ d ∈ pts (del F x), x < d := fun d hd => by
    refine lt_of_le_of_ne (E.first d (pts_mono del_subset hd)) ?_
    rintro rfl
    obtain ⟨D, hD, h1⟩ := mem_pts.1 hd
    exact (mem_del.1 hD).2 h1
  have hlt : ∀ d ∈ pts (del (del F x) p), d < p := fun d hd => by
    refine lt_of_le_of_ne (E.last d (pts_mono hsub hd)) ?_
    rintro rfl
    obtain ⟨D, hD, h1⟩ := mem_pts.1 hd
    exact (mem_del.1 hD).2 h1
  by_cases h1 : lab cup Q x = (3, 3)
  · by_cases h2 : labR cup Q p = (3, 3)
    · exact Or.inl (num_lt_of_both hsub E.x_start (killL B h.six hd hroof h2) E.p_end (killR B h.six hd hroof h1))
    · refine Or.inr (Or.inl ⟨⟨hsub, fun d hd => hgt d (pts_mono del_subset hd), fun _ => hlt, fun _ => hlt,
        fun _ => killR B h.six hd hroof h1, fun h3 => absurd h3 h2, fun _ h3 => h2 h3.2⟩,
        num_lt_of_end hsub E.p_end (killR B h.six hd hroof h1)⟩)
  · by_cases h2 : labR cup Q p = (3, 3)
    · refine Or.inr (Or.inl ⟨⟨hsub, fun d hd => hgt d (pts_mono del_subset hd), fun _ => hlt, fun _ => hlt,
        fun h3 => absurd h3 h1, fun _ => killL B h.six hd hroof h2, fun _ h3 => h1 h3.1⟩,
        num_lt_of_start hsub E.x_start (killL B h.six hd hroof h2)⟩)
    · exact Or.inr (Or.inr ⟨del_subset, hgt, fun h3 => absurd h3 h1, fun h3 => absurd h3 h2, fun h3 => absurd h3 h1,
        fun h3 => absurd h3 h2, fun _ h3 => h1 h3.1⟩)

/-- What is known before the deletion of a move a is symmetric. -/
theorem EventA.dual {E : Event P} (h : EventA cup Q E) : EventA (P := Pᵒᵈ) (rev cup) Q E.flip where
  six := SixCups.dual h.six
  stuck := Stuck.dual h.stuck
  x_start := (mem_starts_dual (P := P)).2 h.p_end
  p_end := (mem_ends_dual (P := P)).2 h.x_start
  first := fun d hd => h.last d ((mem_pts_dual (P := P)).1 hd)
  last := fun d hd => h.first d ((mem_pts_dual (P := P)).1 hd)
  chord := fun d hd h1 h2 => h.chord d ((mem_pts_dual (P := P)).1 hd) h2 h1
  y_start := (mem_starts_dual (P := P)).2 h.q_end
  q_end := (mem_ends_dual (P := P)).2 h.y_start
  lab_eq := h.labR_eq
  labR_eq := h.lab_eq
  xq := h.yp
  qy := h.qy
  yp := h.xq
  cup_xqy := h.cup_qyp
  cup_qyp := h.cup_xqy
  rank_yp := h.rank_xq
  rank_xq := h.rank_yp
  cap_xq := h.cap_yp
  cap_yp := h.cap_xq
  lab_x := h.labR_p
  labR_p := h.lab_x

end MoveA

/-! ### Moves b and c -/

section MoveB

variable {cup : P → P → P → Prop} [∀ a b c, Decidable (cup a b c)] {Q : Finset P}
  {F : Finset (Finset P)}

/-- **Move b.** `q` is a corner with a live point to its left, but no live 6-cup lies strictly to its left. -/
theorem NoFree.moveB (B : Ban cup Q) (h : NoFree cup Q F) {q : P} (hq : q ∈ pts F)
    (hc : ∀ d ∈ pts F, ∀ e ∈ pts F, d < q → q < e → ¬ cup d q e) (hl : ∃ v ∈ pts F, v < q)
    (hempty : left F q = ∅) : ∃ x y p, EventB cup Q ⟨F, del F q, x, q, y, p⟩ := by
  have hafter : ∀ v ∈ pts (del F q), q < v := by
    intro v hv
    obtain ⟨D, hD, hvD⟩ := mem_pts.1 hv
    rcases corner_sides B h.six hq hc D hD with h1 | h1
    · rw [hempty] at h1
      exact absurd h1 (notMem_empty _)
    · exact (mem_right.1 h1).2 v hvD
  obtain ⟨v, hv, hvq⟩ := hl
  obtain ⟨D, hD, hvD⟩ := mem_pts.1 hv
  have hqD : q ∈ D := by
    by_contra h1
    exact lt_asymm hvq (hafter v (mem_pts.2 ⟨D, mem_del.2 ⟨hD, h1⟩, hvD⟩))
  have hqe : q ∈ ends F := by
    rcases corner_role h.six hc hD hqD with h1 | h1
    · exact h1.1
    · exact absurd hvq (h1.2 v hvD).not_gt
  obtain ⟨r, hr, hrq⟩ := Side.exists_sixIn_end h.six hqe
  have hQ := Side.pts_sub h.six
  have hA := Side.arc_of_fin (Q := Q) hr.mono hr.isCup fun i => hQ (hr.live i)
  rw [hrq] at hA
  obtain ⟨y, hy, hL⟩ := h.keepStart q (r 0) hr.start
  obtain ⟨p, hp, hR⟩ := h.keepEnd q q hqe
  have hyF := starts_mono del_subset hy
  obtain ⟨_, _, _, _, hAy⟩ := h.six.arc_of_start hyF
  obtain ⟨_, _, _, _, hAq⟩ := h.six.arc_of_end hqe
  have yQ := hQ (Side.starts_pts hyF)
  have qQ := hQ hq
  have qy := hafter y (Side.starts_pts hy)
  have hh1 : 2 ≤ hgt cup Q y := (hA.two_le_cap B yQ qy).trans (le_hgt qQ)
  have hh2 : 2 ≤ hgt (P := Pᵒᵈ) (rev cup) Q q :=
    (hAy.dual.two_le_cap B.dual qQ qy).trans (le_hgt (P := Pᵒᵈ) yQ)
  have hh3 : hgt cup Q y = hgt cup Q (r 0) := congrArg Prod.fst hL
  have l0 : 1 ≤ (labR cup Q q).2 := one_le_sec_of_stuck (P := Pᵒᵈ) B.dual (SixCups.dual h.six) (Stuck.dual h.stuck)
    (by rw [starts_dual]; exact hqe)
  have l1 : (labR cup Q q).2 ≤ (labR cup Q q).1 := sec_le_hgt (P := Pᵒᵈ) (c := rev cup) (Q := Q) (x := q)
  have l2 : (labR cup Q q).1 ≤ 3 := hAq.dual.hgt_le B.dual
  exact ⟨r 0, y, p,
    { six := h.six
      stuck := h.stuck
      corner := hc
      cup_xq := ⟨r, hr, rfl, hrq⟩
      sub := del_subset
      gt := hafter
      y_start := hy
      p_end := hp
      lab_eq := hL
      labR_eq := hR
      lab_x := labB_mem (hh1.trans_eq hh3) (one_le_sec_of_stuck B h.six h.stuck hr.start) sec_le_hgt (hA.hgt_le B)
      labR_q := labB_mem hh2 l0 l1 l2 }⟩

/-- **Move c.** `y` is a corner with a live point to its right, but no live 6-cup lies strictly to its right. -/
theorem NoFree.moveC (B : Ban cup Q) (h : NoFree cup Q F) {y : P} (hy : y ∈ pts F)
    (hc : ∀ d ∈ pts F, ∀ e ∈ pts F, d < y → y < e → ¬ cup d y e) (hl : ∃ v ∈ pts F, y < v)
    (hempty : right F y = ∅) : ∃ x q p, EventC cup Q ⟨F, del F y, x, q, y, p⟩ := by
  obtain ⟨p, q, x, h1⟩ := NoFree.moveB (P := Pᵒᵈ) B.dual h.dual (q := y) (by rw [pts_dual]; exact hy)
    (by rw [pts_dual]; exact fun d hd e he h1 h2 => hc e he d hd h2 h1) (by rw [pts_dual]; exact hl)
    (by rw [left_dual]; exact hempty)
  rw [del_dual] at h1
  exact ⟨x, q, p, h1⟩

end MoveB

end Heptagon.Cover22

