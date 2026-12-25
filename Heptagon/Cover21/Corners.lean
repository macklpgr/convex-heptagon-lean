/-
Copyright (c) 2026 Wilhelm Klopp. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AI systems (Claude, by Anthropic), directed by Wilhelm Klopp
-/
module

public import Heptagon.Cover21.Split
public import Heptagon.Cover21.Two
public import Heptagon.Cover21.One
public import Heptagon.Cover21.Small

/-!
# The case distinction

After "Twenty-one points meet every six-cup, and ES(7) at most 66" (hexagonmath.org/2612.07818); sections 5 to 7 of check/proof.md, check/details/three.md.

* `Min.no_corner_both`: the original family has no genuine split.
* `Min.three_left`, `Min.three_right`: N = 3 with one start label.
* `Min.isolated`: one isolated cup on the left; "This gives exactly two forms." The second decision of section 7 is in `Min.one_big`.
* `no_min`: there is no minimal family.
-/

@[expose] public section

open Finset

namespace Heptagon.Cover21

open FourCap Cover22

section Iso

variable {P : Type*} [LinearOrder P] {cup : P → P → P → Prop} [∀ a b c, Decidable (cup a b c)] {Q : Finset P} {F X : Finset (Finset P)} {H : P}
  {A : Fin 6 → P}

omit [∀ a b c, Decidable (cup a b c)] in
/-- `isolate` from right to left. -/
theorem isolate_right (B : Ban cup Q) (h6 : SixCups cup Q X) {t : ℕ} (bad : ¬ Cov X (t + 1)) (crit : ∀ G ⊂ X, Cov G (t + 1)) {V : P}
    (hc : ∀ d ∈ pts X, ∀ e ∈ pts X, d < V → V < e → ¬ cup d V e) (hV : V ∈ pts X) (hl : ∃ v ∈ pts X, V < v) (hempty : right X V = ∅) :
    ∃ A, SixIn cup X A ∧ A 0 = V ∧ (∀ D ∈ X, (∀ d ∈ D, ∃ i, A i = d) ∨ ∀ d ∈ D, d < V) ∧ ¬ Cov (left X V) t := by
  obtain ⟨v, hv, hvV⟩ := hl
  obtain ⟨A, h1, h2, -, h3, h4⟩ := isolate (P := Pᵒᵈ) (cup := rev cup) B.dual (SixCups.dual h6) (t := t) bad crit (V := V)
    (fun d hd e he a1 a2 => hc e ((mem_pts_dual (P := P)).1 he) d ((mem_pts_dual (P := P)).1 hd) a2 a1) ((mem_pts_dual (P := P)).2 hV)
    ⟨v, (mem_pts_dual (P := P)).2 hv, hvV⟩ (by rw [left_dual]; exact hempty)
  rw [right_dual] at h4
  refine ⟨fun i => A i.rev, ⟨fun i j hij => h1.mono (Fin.rev_lt_rev.2 hij), fun i j k hij hjk => h1.isCup _ _ _ (Fin.rev_lt_rev.2 hjk) (Fin.rev_lt_rev.2 hij),
    fun i => (mem_pts_dual (P := P)).1 (h1.live _), (mem_ends_dual (P := P)).1 h1.last, (mem_starts_dual (P := P)).1 h1.start⟩, h2,
    fun D hD => (h3 D hD).imp (fun h d hd => ?_) id, h4⟩
  obtain ⟨i, hi⟩ := h d hd
  exact ⟨i.rev, (congrArg A (Fin.rev_rev i)).trans hi⟩

theorem right_subF {V : P} : right X V ⊆ X := filter_subset _ _

/-- "The remaining family G ... loses no labels by repetition." -/
theorem Iso.num_right (I : Iso cup Q F H A) : (starts (right F H)).image (lab cup Q) = (starts F).image (lab cup Q) ∧
    (ends (right F H)).image (labR cup Q) = (ends F).image (labR cup Q) := by
  have I0 := I.iso0
  constructor
  · refine Subset.antisymm (image_subset_image (starts_mono (filter_subset _ _))) fun l hl => ?_
    obtain ⟨s, hs, rfl⟩ := mem_image.1 hl
    rcases I0.start_cases hs with rfl | h
    · obtain ⟨y, h1, h2, h3⟩ := I.stuck.2.1 _ hs
      exact mem_image.2 ⟨y, I0.starts_right h1 ((I0.start_cases h1).resolve_left h2), h3⟩
    · exact mem_image_of_mem _ (I0.starts_right hs h)
  · refine Subset.antisymm (image_subset_image (ends_mono (filter_subset _ _))) fun l hl => ?_
    obtain ⟨s, hs, rfl⟩ := mem_image.1 hl
    rcases I0.end_cases hs with rfl | h
    · obtain ⟨y, h1, h2, h3⟩ := I.stuck.2.2 _ hs
      exact mem_image.2 ⟨y, I0.ends_right h1 ((I0.end_cases h1).resolve_left h2), h3⟩
    · exact mem_image_of_mem _ (I0.ends_right hs h)

theorem Iso.num_eq (I : Iso cup Q F H A) : num cup Q (right F H) = num cup Q F := by
  unfold num numLabels
  rw [I.num_right.1, I.num_right.2]

/-- The discarded cup as the prefix b: "For m=1 the discarded cup and surviving occurrences of L(x) and R(q) give the three cups of the witness
called b." -/
theorem Iso.pre (I : Iso cup Q F H A) : Prefix cup Q (right F H) A := by
  have I0 := I.iso0
  refine ⟨I.cupA.mono, I.cupA.isCup, fun i => Side.pts_sub I.six (I.cupA.live i), fun d hd => ?_, fun i hi e he => ?_, ?_, ?_⟩
  · rw [I.endA]
    exact (Side.right_pts hd).2
  · rw [I.endA]
    exact I.corner _ (I.cupA.live i) _ (Side.right_pts he).1 (I.endA ▸ I.cupA.mono hi) (Side.right_pts he).2
  · obtain ⟨y, h1, h2, h3⟩ := I.stuck.2.1 _ I.cupA.start
    exact ⟨y, I0.starts_right h1 ((I0.start_cases h1).resolve_left h2), h3⟩
  · obtain ⟨y, h1, h2, h3⟩ := I.stuck.2.2 _ I.cupA.last
    exact ⟨y, I0.ends_right h1 ((I0.end_cases h1).resolve_left fun e => h2 (e.trans I.endA.symm)), h3⟩

omit [∀ a b c, Decidable (cup a b c)] in
/-- The first and the last live point. -/
theorem exists_ext (h6 : SixCups cup Q X) (hne : X.Nonempty) :
    ∃ x ∈ starts X, ∃ p ∈ ends X, (∀ v ∈ pts X, x ≤ v) ∧ ∀ v ∈ pts X, v ≤ p := by
  obtain ⟨x, hx, p, hp, _, _, hall⟩ := h6.exists_extremes hne
  refine ⟨x, hx, p, hp, fun v hv => ?_, fun v hv => ?_⟩ <;> obtain ⟨D, hD, h⟩ := mem_pts.1 hv
  · exact (hall D hD v h).1
  · exact (hall D hD v h).2

omit [∀ a b c, Decidable (cup a b c)] in
theorem cov_of_sides (B : Ban cup Q) (h6 : SixCups cup Q X) (hH : H ∈ pts X) (hc : ∀ d ∈ pts X, ∀ e ∈ pts X, d < H → H < e → ¬ cup d H e)
    (hl : left X H = ∅) (hr : right X H = ∅) : Cov X 1 := by
  refine Cov.of_del (v := H) (t := 0) ⟨∅, by simp, fun D hD => ?_⟩
  rcases corner_sides B h6 hH hc D hD with h | h
  · rw [hl] at h
    exact absurd h (notMem_empty _)
  · rw [hr] at h
    exact absurd h (notMem_empty _)

end Iso

section Main

variable {P : Type} [LinearOrder P] [Fintype P] {cup : P → P → P → Prop} [∀ a b c, Decidable (cup a b c)] {Q : Finset P} {F : Finset (Finset P)}
  {H p : P} {A : Fin 6 → P}

/-- No genuine split in the original family (m = 0). -/
theorem Min.no_corner_both (rows : Rows) (fl : Flows) (Am : Ambient cup Q) (h : Min cup Q F) (hH : H ∈ pts F)
    (hc : ∀ d ∈ pts F, ∀ e ∈ pts F, d < H → H < e → ¬ cup d H e) (hl : (left F H).Nonempty) (hr : (right F H).Nonempty) : False :=
  no_split rows fl Am (m := false) ⟨h.six, posS_of_stuck Am.ban h.six h.stuck, posE_of_stuck Am.ban h.six h.stuck, hH, hc, hl, hr⟩ nofun h.bad

omit [Fintype P] in
theorem Min.crit (h : Min cup Q F) : ∀ G ⊂ F, Cov G (num cup Q F + 1) := fun G hG =>
  (h.small G hG).mono (Nat.add_le_add_right (num_mono hG.subset) 1)

omit [Fintype P] in
theorem Min.iso (h : Min cup Q F) (Am : Ambient cup Q) (hH : H ∈ pts F) (hc : ∀ d ∈ pts F, ∀ e ∈ pts F, d < H → H < e → ¬ cup d H e)
    (hl : ∃ v ∈ pts F, v < H) (hempty : left F H = ∅) : ∃ A, Iso cup Q F H A ∧ univ.image A ∈ F ∧ ¬ Cov (right F H) (num cup Q F) := by
  obtain ⟨A, h1, h2, h3, h4, h5⟩ := isolate Am.ban h.six h.bad h.crit hc hH hl hempty
  exact ⟨A, ⟨h.six, h.stuck, h1, h2, hc, h4⟩, h3, h5⟩

/-! ### Three labels -/

omit [Fintype P] in
/-- One start label, two end labels: names of the classes such that the first needs three hits. -/
theorem Min.classes (h : Min cup Q F) (hN : num cup Q F = 3) (hE : #((ends F).image (labR cup Q)) = 2) :
    ∃ α β : ℕ × ℕ, α ≠ β ∧ (∀ x ∈ ends F, labR cup Q x = α ∨ labR cup Q x = β) ∧ (∃ x ∈ ends F, labR cup Q x = β) ∧
      ¬ Cov (cls cup Q F α) 2 := by
  obtain ⟨α, β, hne, he⟩ := card_eq_two.1 hE
  have h1 : ∀ x ∈ ends F, labR cup Q x = α ∨ labR cup Q x = β := fun x hx => by
    have := mem_image_of_mem (labR cup Q) hx
    rw [he] at this
    simpa using this
  have h2 : ∀ γ ∈ ({α, β} : Finset (ℕ × ℕ)), ∃ x ∈ ends F, labR cup Q x = γ := fun γ hγ => mem_image.1 (he ▸ hγ)
  by_cases h3 : Cov (cls cup Q F α) 2
  · refine ⟨β, α, hne.symm, fun x hx => (h1 x hx).symm, h2 α (by simp), fun h4 => h.bad ((h3.union h4 fun D hD => ?_).mono (by omega))⟩
    obtain ⟨_, e, hA, _, he'⟩ := h.six.exists_start hD
    exact (h1 e he').imp (fun h5 => mem_cls.2 ⟨hD, e, hA.mem_end, hA.le_end, h5⟩) fun h5 => mem_cls.2 ⟨hD, e, hA.mem_end, hA.le_end, h5⟩
  · exact ⟨α, β, hne, h1, h2 β (by simp), h3⟩

omit [Fintype P] in
theorem ThreeSel.sep (B : Ban cup Q) (h6 : SixCups cup Q F) {a : Fin 3 → Fin 6 → P} {b : Fin 2 → Fin 6 → P} (T : ThreeSel cup Q F a b) :
    (∀ i j, i < j → a i 5 ≤ a j 0) ∧ ∀ i j, i < j → b i 5 ≤ b j 0 := by
  have hQ := Side.pts_sub h6
  have sa : ∀ i, SixIn cup F (a i) := fun i => by
    have := T.ang.six (Fin.castAdd 2 i)
    rwa [Fin.append_left] at this
  have sb : ∀ i, SixIn cup F (b i) := fun i => by
    have := T.ang.six (Fin.natAdd 3 i)
    rwa [Fin.append_right] at this
  have la : ∀ i, lab cup Q (a i 0) = lab cup Q (a 0 0) := fun i => by
    have := T.labS (Fin.castAdd 2 i)
    rwa [Fin.append_left] at this
  have lb : ∀ i, lab cup Q (b i 0) = lab cup Q (a 0 0) := fun i => by
    have := T.labS (Fin.natAdd 3 i)
    rwa [Fin.append_right] at this
  constructor
  · intro i j hij
    refine arcs_disjoint B ((sa i).arc hQ) ((sa j).arc hQ) ((la i).trans (la j).symm) ((T.labA i).trans (T.labA j).symm) (T.ltA i j hij) ?_
    have := T.ang.end_ne (Fin.castAdd 2 i) (Fin.castAdd 2 j) fun e => hij.ne (Fin.castAdd_injective 3 2 e)
    rwa [Fin.append_left, Fin.append_left] at this
  · intro i j hij
    refine arcs_disjoint B ((sb i).arc hQ) ((sb j).arc hQ) ((lb i).trans (lb j).symm) ((T.labB i).trans (T.labB j).symm) (T.ltB i j hij) ?_
    have := T.ang.end_ne (Fin.natAdd 3 i) (Fin.natAdd 3 j) fun e => hij.ne (Fin.natAdd_injective 2 3 e)
    rwa [Fin.append_right, Fin.append_right] at this

/-- The row `special3 k`. -/
theorem three_row (rows : Rows) (Am : Ambient cup Q) (h : Min cup Q F) (hH : H ∈ pts F)
    (hc : ∀ d ∈ pts F, ∀ e ∈ pts F, d < H → H < e → ¬ cup d H e) {a : Fin 3 → Fin 6 → P} {b : Fin 2 → Fin 6 → P} (T : ThreeSel cup Q F a b)
    (k : Fin 4) (pos : match k with
      | 0 => a 0 5 = H ∧ (∀ j, j ≠ 0 → ∀ i, H < a j i) ∧ ∀ j i, H < b j i
      | 1 => b 0 5 = H ∧ (∀ j i, H < a j i) ∧ ∀ j, j ≠ 0 → ∀ i, H < b j i
      | 2 => a 2 0 = H ∧ (∀ j, j ≠ 2 → ∀ i, a j i < H) ∧ ∀ j i, b j i < H
      | 3 => b 1 0 = H ∧ (∀ j i, a j i < H) ∧ ∀ j, j ≠ 1 → ∀ i, b j i < H) : False := by
  have hk : NoThree k := by
    have h1 : ∀ k : Fin 4, k ∈ threeRows.map Prod.snd := by decide
    obtain ⟨R, hR, he⟩ := List.mem_map.1 (h1 k)
    exact he ▸ rows.three R hR
  have hs := T.sep Am.ban h.six
  exact hk P cup Q Am ⟨F, H, h.six, h.stuck, hH, hc, a, b, T.ang, T.labS, T.labA, T.labB, T.labAB, hs.1, hs.2, T.start_ok, T.endA_ok, T.endB_ok, pos⟩

/-- **N = 3, the isolated cup on the left.** -/
theorem Min.three_left (rows : Rows) (fl : Flows) (Am : Ambient cup Q) (h : Min cup Q F) (hN : num cup Q F = 3)
    (hS : #((starts F).image (lab cup Q)) = 1) (hE : #((ends F).image (labR cup Q)) = 2) (hH : H ∈ pts F)
    (hc : ∀ d ∈ pts F, ∀ e ∈ pts F, d < H → H < e → ¬ cup d H e) (hl : ∃ v ∈ pts F, v < H) (hempty : left F H = ∅) : False := by
  obtain ⟨A, I, hAF, hG⟩ := h.iso Am hH hc hl hempty
  obtain ⟨α, β, hαβ, lE, hβ, h3⟩ := h.classes hN hE
  have lS : ∀ x ∈ starts F, ∀ y ∈ starts F, lab cup Q x = lab cup Q y := fun x hx y hy =>
    card_le_one.1 hS.le _ (mem_image_of_mem _ hx) _ (mem_image_of_mem _ hy)
  have I0 := I.iso0
  have hG' : ∀ d ∈ pts (right F H), H < d := fun d hd => (Side.right_pts hd).2
  obtain ⟨a, b, T, ha, hb, hAB⟩ := three_sel fl Am h lS hαβ lE hβ h3 I.cupA (G := right F H) right_subF
    (fun D hD => (I.rest D hD).imp (image_eq_of_sub h.six hD) fun h1 => mem_right.2 ⟨hD, h1⟩) (by rw [← hN]; exact hG)
    fun d hd i e => absurd (hG' d hd) (not_lt.2 (e ▸ I0.le_H i))
  have ha' : ∀ j, a j = A ∨ ∀ i, H < a j i := fun j => (ha j).imp id fun h1 i => hG' _ (h1 i)
  have hb' : ∀ j, b j = A ∨ ∀ i, H < b j i := fun j => (hb j).imp id fun h1 i => hG' _ (h1 i)
  have nab : ∀ i j, a i = A → b j = A → False := fun i j e1 e2 => T.labAB (by rw [← T.labA i, ← T.labB j, e1, e2])
  rcases hAB with ⟨j, hj⟩ | ⟨j, hj⟩
  · have h0 : ∀ i, a i = A → i = 0 := by
      intro i hi
      by_contra hne
      have h1 := T.ltA 0 i (Fin.pos_of_ne_zero hne)
      rcases ha' 0 with h2 | h2
      · rw [hi, h2] at h1
        exact lt_irrefl _ h1
      · rw [hi] at h1
        exact lt_asymm h1 (I0.start_lt.trans (h2 0))
    obtain rfl := h0 j hj
    exact three_row rows Am h hH hc T 0 ⟨by rw [hj]; exact I.endA, fun i hi => (ha' i).resolve_left fun e => hi (h0 i e),
      fun i => (hb' i).resolve_left fun e => nab _ _ hj e⟩
  · have h0 : ∀ i, b i = A → i = 0 := by
      intro i hi
      by_contra hne
      have h1 := T.ltB 0 i (Fin.pos_of_ne_zero hne)
      rcases hb' 0 with h2 | h2
      · rw [hi, h2] at h1
        exact lt_irrefl _ h1
      · rw [hi] at h1
        exact lt_asymm h1 (I0.start_lt.trans (h2 0))
    obtain rfl := h0 j hj
    exact three_row rows Am h hH hc T 1 ⟨by rw [hj]; exact I.endA, fun i => (ha' i).resolve_left fun e => nab _ _ e hj,
      fun i hi => (hb' i).resolve_left fun e => hi (h0 i e)⟩

/-- **N = 3, the isolated cup on the right.** -/
theorem Min.three_right (rows : Rows) (fl : Flows) (Am : Ambient cup Q) (h : Min cup Q F) (hN : num cup Q F = 3)
    (hS : #((starts F).image (lab cup Q)) = 1) (hE : #((ends F).image (labR cup Q)) = 2) (hH : H ∈ pts F)
    (hc : ∀ d ∈ pts F, ∀ e ∈ pts F, d < H → H < e → ¬ cup d H e) (hl : ∃ v ∈ pts F, H < v) (hempty : right F H = ∅) : False := by
  obtain ⟨A, hA, hA0, hrest, hG⟩ := isolate_right Am.ban h.six h.bad h.crit hc hH hl hempty
  obtain ⟨α, β, hαβ, lE, hβ, h3⟩ := h.classes hN hE
  have lS : ∀ x ∈ starts F, ∀ y ∈ starts F, lab cup Q x = lab cup Q y := fun x hx y hy =>
    card_le_one.1 hS.le _ (mem_image_of_mem _ hx) _ (mem_image_of_mem _ hy)
  have hG' : ∀ d ∈ pts (left F H), d < H := fun d hd => (Side.left_pts hd).2
  obtain ⟨a, b, T, ha, hb, hAB⟩ := three_sel fl Am h lS hαβ lE hβ h3 hA (G := left F H) left_subF
    (fun D hD => (hrest D hD).imp (image_eq_of_sub h.six hD) fun h1 => mem_left.2 ⟨hD, h1⟩) (by rw [← hN]; exact hG)
    fun d hd i e => absurd (hG' d hd) (not_lt.2 (e ▸ hA0 ▸ (le_of_six hA.mono i).1))
  have ha' : ∀ j, a j = A ∨ ∀ i, a j i < H := fun j => (ha j).imp id fun h1 i => hG' _ (h1 i)
  have hb' : ∀ j, b j = A ∨ ∀ i, b j i < H := fun j => (hb j).imp id fun h1 i => hG' _ (h1 i)
  have nab : ∀ i j, a i = A → b j = A → False := fun i j e1 e2 => T.labAB (by rw [← T.labA i, ← T.labB j, e1, e2])
  rcases hAB with ⟨j, hj⟩ | ⟨j, hj⟩
  · have h0 : ∀ i, a i = A → i = 2 := by
      intro i hi
      by_contra hne
      have h1 := T.ltA i 2 (lt_of_le_of_ne (Fin.le_last i) hne)
      rcases ha' 2 with h2 | h2
      · rw [hi, h2] at h1
        exact lt_irrefl _ h1
      · rw [hi, hA0] at h1
        exact lt_asymm h1 (h2 0)
    obtain rfl := h0 j hj
    exact three_row rows Am h hH hc T 2 ⟨by rw [hj]; exact hA0, fun i hi => (ha' i).resolve_left fun e => hi (h0 i e),
      fun i => (hb' i).resolve_left fun e => nab _ _ hj e⟩
  · have h0 : ∀ i, b i = A → i = 1 := by
      intro i hi
      by_contra hne
      have h1 := T.ltB i 1 (lt_of_le_of_ne (Fin.le_last i) hne)
      rcases hb' 1 with h2 | h2
      · rw [hi, h2] at h1
        exact lt_irrefl _ h1
      · rw [hi, hA0] at h1
        exact lt_asymm h1 (h2 0)
    obtain rfl := h0 j hj
    exact three_row rows Am h hH hc T 3 ⟨by rw [hj]; exact hA0, fun i => (ha' i).resolve_left fun e => nab _ _ e hj,
      fun i hi => (hb' i).resolve_left fun e => hi (h0 i e)⟩

/-! ### Four or more labels, an isolated cup on the left -/

/-- The whole selection of section 3 with its counts of labels. -/
theorem Min.full (fl : Flows) (Am : Ambient cup Q) (h : Min cup Q F) {x p : P} (hx : x ∈ starts F) (hp : p ∈ ends F) :
    ∃ r : Fin (num cup Q F + 2) → Fin 6 → P, Sel cup Q F r ∧ Reps cup Q r x p ∧ sLabs cup Q r = (starts F).image (lab cup Q) ∧
      eLabs cup Q r = (ends F).image (labR cup Q) := by
  obtain ⟨r, h1, h2, h3, h4, h5, h6, h7⟩ := fl.full P cup Q F Am h.hits x hx p hp
  exact ⟨r, h1, ⟨rfl, rfl, h2, h3, h6, h7⟩, h4, h5⟩

/-- "If there is another upper vertex Y it is after H and the same argument isolates a last cup Y→p." -/
theorem Min.two (rows : Rows) (fl : Flows) (Am : Ambient cup Q) (h : Min cup Q F) (I : Iso cup Q F H A) (h4 : 4 ≤ num cup Q F) {Y : P}
    (hY : Y ∈ pts F) (hHY : H < Y) (hc : ∀ d ∈ pts F, ∀ e ∈ pts F, d < Y → Y < e → ¬ cup d Y e) (hl : ∃ v ∈ pts F, Y < v)
    (chord : ∀ d ∈ pts F, H < d → d < Y → cup H d Y) (hAF : univ.image A ∈ F) : False := by
  have B := Am.ban
  have I0 := I.iso0
  have hL : (left F Y).Nonempty := ⟨_, mem_left.2 ⟨hAF, fun d hd => by
    obtain ⟨i, _, rfl⟩ := mem_image.1 hd
    exact (I0.le_H i).trans_lt hHY⟩⟩
  rcases (right F Y).eq_empty_or_nonempty with hr | hr
  · obtain ⟨C, c1, c2, c3, -⟩ := isolate_right B h.six h.bad h.crit hc hY hl hr
    have T : Two cup Q F H A Y C := ⟨I, c1, c2, hHY, hc, chord, c3⟩
    obtain ⟨r, r1, r2, r3, r4⟩ := h.full fl Am I.cupA.start c1.last
    refine no_two rows Am T (num cup Q F) h4 _ r r1 ?_ ?_ r2 (by rw [r3, r4]; rfl) le_rfl
    · obtain ⟨j, hj⟩ := r2.start
      exact ⟨j, I0.unique B (r1.six j) (by rw [hj]; exact I0.start_lt)⟩
    · obtain ⟨j, hj⟩ := r2.last
      refine ⟨j, (T.cases_C B (r1.six j)).resolve_right fun h1 => ?_⟩
      have h2 := h1 5
      rw [hj, ← c2] at h2
      exact lt_asymm h2 (c1.mono (by decide))
  · exact h.no_corner_both rows fl Am hY hc hL hr

/-- **The second decision** (section 7): L, R, C or E. -/
theorem Min.one_big (rows : Rows) (fl : Flows) (Am : Ambient cup Q) (h : Min cup Q F) (O : One cup Q F H A p) (h6 : 6 ≤ num cup Q F)
    (hp : p ∈ ends F) (hAF : univ.image A ∈ F) (hG : ¬ Cov (right F H) (num cup Q F)) : False := by
  have B := Am.ban
  have I := O.iso
  have I0 := I.iso0
  have h6G : SixCups cup Q (right F H) := Side.six_right h.six
  have hsub : right F H ⊆ F := right_subF
  have hne : (right F H).Nonempty := by
    by_contra h1
    rw [not_nonempty_iff_eq_empty] at h1
    exact hG (h1 ▸ cov_empty _)
  -- "To see minimality here, reattach A to any proposed reduction of G preserving its hitting number."
  have crit : ∀ G ⊂ right F H, Cov G (num cup Q F) := by
    intro G hGss
    have hdis : ∀ D ∈ G, ∀ d ∈ D, H < d := fun D hD => (mem_right.1 (hGss.subset hD)).2
    have hAG : univ.image A ∉ right F H := fun h1 => absurd ((mem_right.1 h1).2 _ (mem_image_of_mem A (mem_univ 0))) (not_lt.2 (I0.le_H 0))
    have hss : insert (univ.image A) G ⊂ F := by
      obtain ⟨D, hD, hDG⟩ := (ssubset_iff_of_subset hGss.subset).1 hGss
      refine (ssubset_iff_of_subset (insert_subset hAF (hGss.subset.trans hsub))).2 ⟨D, hsub hD, fun h1 => ?_⟩
      rcases mem_insert.1 h1 with rfl | h1
      · exact hAG hD
      · exact hDG h1
    obtain ⟨T, t1, t2⟩ := h.crit _ hss
    obtain ⟨v, hv, hvT⟩ := t2 _ (mem_insert_self _ _)
    obtain ⟨i, _, rfl⟩ := mem_image.1 hv
    refine ⟨T.erase (A i), by rw [card_erase_of_mem hvT]; omega, fun D hD => ?_⟩
    obtain ⟨u, hu, huT⟩ := t2 D (mem_insert_of_mem hD)
    exact ⟨u, hu, mem_erase.2 ⟨fun e => absurd (hdis D hD u hu) (not_lt.2 (e ▸ I0.le_H i)), huT⟩⟩
  obtain ⟨t, ht⟩ : ∃ t, num cup Q F = t + 1 := ⟨num cup Q F - 1, by omega⟩
  rw [ht] at crit
  obtain ⟨y, hy, p', hp', hmin, hmax⟩ := exists_ext h6G hne
  have hyF := starts_mono hsub hy
  have hHy : H < y := (Side.right_pts (Side.starts_pts hy)).2
  have hpH : H < p := hHy.trans (O.start_lt hyF)
  have hpG := I0.ends_right hp hpH
  obtain rfl : p' = p := le_antisymm (O.le_last _ (Side.ends_pts (ends_mono hsub hp'))) (hmax _ (Side.ends_pts hpG))
  have first : ∀ d ∈ pts F, H < d → y ≤ d := fun d hd hlt => hmin d (I0.pts_right hd hlt)
  have hasA : ∀ {k : ℕ} {r : Fin k → Fin 6 → P}, Sel cup Q F r → (∃ j, r j 0 = A 0) → ∃ j, r j = A := by
    rintro k r hr ⟨j, hj⟩
    exact ⟨j, I0.unique B (hr.six j) (by rw [hj]; exact I0.start_lt)⟩
  rcases roof_or_corner B.rule hmin hmax with hch | ⟨V, hV, hyV, hVp, hcV⟩
  · -- the upper chord y,p
    have chord : ∀ d ∈ pts F, y < d → d < p' → cup y d p' := fun d hd h1 h2 => hch d (I0.pts_right hd (hHy.trans h1)) h1 h2
    obtain ⟨w, hw, rfl⟩ := Side.exists_sixIn_start h.six hyF
    obtain ⟨r, r1, r2, r3, r4, r5, r6', r7, r8⟩ := fl.two P cup Q F Am h.hits _ hAF (A 0) (mem_image_of_mem _ (mem_univ _))
      (fun d hd => by
        obtain ⟨i, _, rfl⟩ := mem_image.1 hd
        exact (le_of_six I.cupA.mono i).1)
      (fun D hD hne' => by
        have h1 := (I.rest D hD).resolve_left fun h2 => hne' (image_eq_of_sub h.six hD h2)
        refine disjoint_left.2 fun d hd hd' => ?_
        obtain ⟨i, _, rfl⟩ := mem_image.1 hd'
        exact absurd (h1 _ hd) (not_lt.2 (I0.le_H i))) (w 0) hyF (I0.start_lt.trans hHy).ne' p' hp
    have hn : #(sLabs cup Q r) + #(eLabs cup Q r) = num cup Q F := by rw [r5, r6']; rfl
    by_cases hL : lab cup Q (w 0) = lab cup Q (A 0)
    · -- C
      refine no_one rows Am O (m := .C) (w := w) ⟨hyF, hHy, first, chord, hL⟩ _ h6 _ r r1 (hasA r1 r2) ⟨rfl, rfl, r2, r4, ?_, r8⟩ (fun _ => r3) hn le_rfl
      obtain ⟨j, hj⟩ := r3
      exact ⟨j, by rw [hj]; exact (I0.start_lt.trans hHy).ne', by rw [hj, hL]⟩
    · -- E
      have hR : labR cup Q p' = labR cup Q H := by
        by_contra hR
        obtain ⟨iA, hiA⟩ := hasA r1 r2
        obtain ⟨iy, hiy⟩ := r3
        refine O.chain rows Am r1 hiA hHy first chord hiy r4 (by omega) (by omega) ⟨?_, ?_⟩
        · obtain ⟨j, j1, j2⟩ := r7
          exact ⟨j, (I0.start_cases (r1.six j).start).resolve_left fun e => hL (by rw [← j2, e]), j1, j2⟩
        · obtain ⟨j, j1, j2⟩ := r8
          exact ⟨j, strict_of_end B O r1.six (fun e => hR (by rw [← j2, e])) 0, j1, j2⟩
      obtain ⟨s, s1, s2, s3, s4⟩ := h.full fl Am I.cupA.start hp
      exact no_one rows Am O (m := .E) (w := w) ⟨hyF, hHy, first, chord, hL, hR⟩ _ h6 _ s s1 (hasA s1 s2.start) s2 (by rintro (h | h) <;> cases h)
        (by rw [s3, s4]; rfl) le_rfl
  · -- another upper vertex
    have hVp := hVp (Side.ends_pts hpG)
    have hVF := (Side.right_pts hV).1
    have hcF : ∀ d ∈ pts F, ∀ e ∈ pts F, H < d → d < V → V < e → ¬ cup d V e := fun d hd e he h1 h2 h3 =>
      hcV d (I0.pts_right hd h1) e (I0.pts_right he (h1.trans (h2.trans h3))) h2 h3
    obtain ⟨s, s1, s2, s3, s4⟩ := h.full fl Am I.cupA.start hp
    have hn : #(sLabs cup Q s) + #(eLabs cup Q s) = num cup Q F := by rw [s3, s4]; rfl
    rcases (left (right F H) V).eq_empty_or_nonempty with hl | hl <;> rcases (right (right F H) V).eq_empty_or_nonempty with hr | hr
    · exact hG ((cov_of_sides B h6G hV hcV hl hr).mono (by omega))
    · -- L
      obtain ⟨w, w1, w2, -, w3, -⟩ := isolate B h6G (t := t) (by rw [← ht]; exact hG) crit hcV hV ⟨y, Side.starts_pts hy, hyV⟩ hl
      have hw0 : H < w 0 := (Side.right_pts (w1.live 0)).2
      have hm : AltCtx cup Q F H A p' w .L := by
        refine ⟨w1.mono_fam hsub, hw0, by rw [w2]; exact hcF, fun D hD => (I.rest D hD).imp id fun h1 => ?_⟩
        rw [w2]
        exact w3 D (mem_right.2 ⟨hD, h1⟩)
      -- "In L, if absent, add it."
      by_cases hB : ∃ j, s j 0 = w 0
      · exact no_one rows Am O hm _ h6 _ s s1 (hasA s1 s2.start) s2 (fun _ => hB) hn le_rfl
      · have IG := O.iso_L hm
        obtain ⟨s', u1, ⟨jB, u2⟩, u3⟩ := s1.insert hm.1 fun j => by
          rcases I0.cases B (s1.six j) with e | e
          · exact Or.inl fun i i' => by
              rw [e]
              exact (I0.le_H i).trans_lt (hw0.trans_le (le_of_six w1.mono i').1)
          · rcases IG.cases B (I0.sixIn_right (s1.six j) e) with e' | e'
            · exact absurd ⟨j, by rw [e']⟩ hB
            · exact Or.inr fun i i' => (le_of_six w1.mono i').2.trans_lt (e' i)
        have lS : sLabs cup Q s' = sLabs cup Q s := by
          refine Subset.antisymm (fun l hl => ?_) fun l hl => ?_
          · obtain ⟨j, rfl⟩ := mem_sLabs.1 hl
            rw [s3]
            exact mem_image_of_mem _ (u1.six j).start
          · obtain ⟨j, rfl⟩ := mem_sLabs.1 hl
            obtain ⟨j', hj'⟩ := u3 j
            exact mem_sLabs.2 ⟨j', by rw [hj']⟩
        have lE : eLabs cup Q s' = eLabs cup Q s := by
          refine Subset.antisymm (fun l hl => ?_) fun l hl => ?_
          · obtain ⟨j, rfl⟩ := mem_eLabs.1 hl
            rw [s4]
            exact mem_image_of_mem _ (u1.six j).last
          · obtain ⟨j, rfl⟩ := mem_eLabs.1 hl
            obtain ⟨j', hj'⟩ := u3 j
            exact mem_eLabs.2 ⟨j', by rw [hj']⟩
        have tr : ∀ {q : (Fin 6 → P) → Prop}, (∃ j, q (s j)) → ∃ j, q (s' j) := by
          rintro q ⟨j, hj⟩
          obtain ⟨j', hj'⟩ := u3 j
          exact ⟨j', by rw [hj']; exact hj⟩
        exact no_one rows Am O hm _ h6 _ s' u1 (tr (q := fun r => r = A) (hasA s1 s2.start))
          ⟨rfl, rfl, tr (q := fun r => r 0 = A 0) s2.start, tr (q := fun r => r 5 = p') s2.last,
            tr (q := fun r => r 0 ≠ A 0 ∧ lab cup Q (r 0) = lab cup Q (A 0)) s2.repS,
            tr (q := fun r => r 5 ≠ p' ∧ labR cup Q (r 5) = labR cup Q p') s2.repE⟩ (fun _ => ⟨jB, by rw [u2]⟩)
          (by rw [lS, lE]; exact hn) (by omega)
    · -- R
      obtain ⟨w, w1, w2, w3, -⟩ := isolate_right B h6G (t := t) (by rw [← ht]; exact hG) crit hcV hV ⟨p', Side.ends_pts hpG, hVp⟩ hr
      have w5 : w 5 = p' := by
        obtain ⟨D, hD, hd⟩ := mem_pts.1 (Side.ends_pts hpG)
        rcases w3 D hD with h1 | h1
        · obtain ⟨i, hi⟩ := h1 _ hd
          exact le_antisymm (hmax _ (w1.live 5)) (hi ▸ (le_of_six w1.mono i).2)
        · exact absurd (h1 _ hd) (not_lt.2 hVp.le)
      have hm : AltCtx cup Q F H A p' w .R := by
        refine ⟨w1.mono_fam hsub, w5, (Side.right_pts (w1.live 0)).2, by rw [w2]; exact hcF, fun D hD => (I.rest D hD).imp id fun h1 => ?_⟩
        rw [w2]
        exact w3 D (mem_right.2 ⟨hD, h1⟩)
      exact no_one rows Am O hm _ h6 _ s s1 (hasA s1 s2.start) s2 (by rintro (h | h) <;> cases h) hn le_rfl
    · -- "A genuine split is impossible by section 4 with m=1."
      have hS := posS_of_stuck B h.six h.stuck
      have hE := posE_of_stuck B h.six h.stuck
      exact no_split rows fl Am (F := right F H) (H := V) (m := true) ⟨h6G, fun x hx => hS x (starts_mono hsub hx), fun x hx => hE x (ends_mono hsub hx),
        hV, hcV, hl, hr⟩ (fun _ => ⟨A, I.pre⟩) (by rw [I.num_eq]; exact hG)

/-- **An isolated cup on the left, N ≥ 4.** -/
theorem Min.isolated (rows : Rows) (fl : Flows) (Am : Ambient cup Q) (h : Min cup Q F) (h4 : 4 ≤ num cup Q F) (hH : H ∈ pts F)
    (hc : ∀ d ∈ pts F, ∀ e ∈ pts F, d < H → H < e → ¬ cup d H e) (hl : ∃ v ∈ pts F, v < H) (hempty : left F H = ∅) : False := by
  have B := Am.ban
  have hr := B.rule
  obtain ⟨A, I, hAF, hG⟩ := h.iso Am hH hc hl hempty
  have I0 := I.iso0
  obtain ⟨x, hx, p, hp, hmin, hmax⟩ := exists_ext h.six h.nonempty
  have hHp : H < p := by
    obtain ⟨s, s1, s2, _⟩ := I.stuck.2.1 _ I.cupA.start
    have h1 := (I0.start_cases s1).resolve_left s2
    exact h1.trans_le (hmax s (Side.starts_pts s1))
  have hpF := Side.ends_pts hp
  -- the highest live point seen from `H`
  obtain ⟨Y, hY, y1, y2⟩ := exists_highest hr H ((pts F).filter fun v => H < v) (fun v hv => (mem_filter.1 hv).2) ⟨p, mem_filter.2 ⟨hpF, hHp⟩⟩
  obtain ⟨hYF, hHY⟩ := mem_filter.1 hY
  by_cases hYp : Y = p
  · subst hYp
    have O : One cup Q F H A Y := ⟨I, hmax, fun d hd h1 h2 => y1 d (mem_filter.2 ⟨hd, h1⟩) h2⟩
    by_cases h6 : 6 ≤ num cup Q F
    · exact h.one_big rows fl Am O h6 hp hAF hG
    · obtain ⟨s, s1, s2, s3, s4⟩ := h.full fl Am I.cupA.start hp
      refine no_one_small rows Am O (num cup Q F) (by omega) _ s s1 ?_ s2 (by rw [s3, s4]; rfl) le_rfl
      obtain ⟨j, hj⟩ := s2.start
      exact ⟨j, I0.unique B (s1.six j) (by rw [hj]; exact I0.start_lt)⟩
  · refine h.two rows fl Am I h4 hYF hHY (fun d hd e he h1 h2 h3 => ?_) ⟨p, hpF, lt_of_le_of_ne (hmax Y hYF) hYp⟩
      (fun d hd h1 h2 => y1 d (mem_filter.2 ⟨hd, h1⟩) h2) hAF
    have h4 := y2 e (mem_filter.2 ⟨he, hHY.trans h2⟩) h2
    rcases lt_trichotomy d H with h5 | rfl | h5
    · exact ((neg_rule hr).outer h5 hHY h2 (hc d hd Y hYF h5 hHY) h4).2 h3 |> fun h => h
    · exact h4 h3
    · exact (hr H d Y e h5 h1 h2).2.2.2.2.1 ⟨y1 d (mem_filter.2 ⟨hd, h5⟩) h1, h4, h3⟩

/-- A corner with nothing strictly to its left. -/
theorem Min.no_left (rows : Rows) (fl : Flows) (Am : Ambient cup Q) (h : Min cup Q F) (hH : H ∈ pts F)
    (hc : ∀ d ∈ pts F, ∀ e ∈ pts F, d < H → H < e → ¬ cup d H e) (hl : ∃ v ∈ pts F, v < H) (hempty : left F H = ∅) : False := by
  by_cases h4 : 4 ≤ num cup Q F
  · exact h.isolated rows fl Am h4 hH hc hl hempty
  have hs : 1 ≤ #((starts F).image (lab cup Q)) := by
    obtain ⟨x, hx, _⟩ := exists_ext h.six h.nonempty
    exact card_pos.2 ⟨_, mem_image_of_mem _ hx⟩
  have he : 1 ≤ #((ends F).image (labR cup Q)) := by
    obtain ⟨_, _, p, hp, _⟩ := exists_ext h.six h.nonempty
    exact card_pos.2 ⟨_, mem_image_of_mem _ hp⟩
  have hn : num cup Q F = #((starts F).image (lab cup Q)) + #((ends F).image (labR cup Q)) := rfl
  by_cases h2 : num cup Q F = 2
  · exact no_two_labels rows Am h (by omega) (by omega)
  by_cases h3 : #((starts F).image (lab cup Q)) = 1
  · exact h.three_left rows fl Am (by omega) h3 (by omega) hH hc hl hempty
  · -- two start labels, one end label: read from right to left
    have e1 : #((starts (P := Pᵒᵈ) F).image (lab (P := Pᵒᵈ) (rev cup) Q)) = #((ends F).image (labR cup Q)) :=
      congrArg (fun S : Finset P => #(S.image (labR cup Q))) starts_dual
    have e2 : #((ends (P := Pᵒᵈ) F).image (labR (P := Pᵒᵈ) (rev cup) Q)) = #((starts F).image (lab cup Q)) :=
      congrArg (fun S : Finset P => #(S.image (lab cup Q))) ends_dual
    obtain ⟨v, hv, hvH⟩ := hl
    refine Min.three_right (P := Pᵒᵈ) (H := H) rows fl Am.dual h.dual (by rw [num_dual]; omega) (by rw [e1]; omega) (by rw [e2]; omega)
      ((mem_pts_dual (P := P)).2 hH) (fun d hd e he h1 h2 => hc e ((mem_pts_dual (P := P)).1 he) d ((mem_pts_dual (P := P)).1 hd) h2 h1)
      ⟨v, (mem_pts_dual (P := P)).2 hv, hvH⟩ (by rw [right_dual]; exact hempty)

/-- **There is no minimal family.** -/
theorem no_min (rows : Rows) (fl : Flows) (Am : Ambient cup Q) (h : Min cup Q F) : False := by
  have B := Am.ban
  obtain ⟨x, hx, p, hp, hmin, hmax⟩ := exists_ext h.six h.nonempty
  rcases roof_or_corner B.rule hmin hmax with hch | ⟨H, hH, hxH, hHp, hc⟩
  · obtain ⟨r, r1, r2, r3, r4⟩ := h.full fl Am hx hp
    exact no_chord rows Am ⟨h.six, h.stuck, hx, hp, hmin, hmax, hch⟩ (num cup Q F) _ r r1 r2 (by rw [r3, r4]; rfl) le_rfl
  · have hHp := hHp (Side.ends_pts hp)
    rcases (left F H).eq_empty_or_nonempty with hl | hl
    · exact h.no_left rows fl Am hH hc ⟨x, Side.starts_pts hx, hxH⟩ hl
    rcases (right F H).eq_empty_or_nonempty with hr | hr
    · exact Min.no_left (P := Pᵒᵈ) (H := H) rows fl Am.dual h.dual ((mem_pts_dual (P := P)).2 hH)
        (fun d hd e he h1 h2 => hc e ((mem_pts_dual (P := P)).1 he) d ((mem_pts_dual (P := P)).1 hd) h2 h1)
        ⟨p, (mem_pts_dual (P := P)).2 (Side.ends_pts hp), hHp⟩ (by rw [left_dual]; exact hr)
    · exact h.no_corner_both rows fl Am hH hc hl hr

end Main

end Heptagon.Cover21
