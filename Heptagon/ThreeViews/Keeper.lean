/-
Copyright (c) 2026 Wilhelm Klopp. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AI systems (Claude, by Anthropic), directed by Wilhelm Klopp
-/
module

public import Heptagon.ThreeViews.Order

/-!
# One view: labels, zeros, minimum covers, the first keeper

After "Three projections of a set without convex heptagons, and ES(7) at most 67" (hexagonmath.org/2612.07769).

For a view with `64 + c` points and the family theorem `Family c`: every cover of the 6-cups has at least `20 + c` points
(`View.le_cover`), all twenty labels occur (`View.exists_start`), a cover of that size contains the eight zeros
(`View.exists_minCover`), and the first point `k` outside such a cover is the same for all of them (`View.exists_first`): it is low, of
height 4, everything before it is a fixed hit, and the triples from its predecessor through `k` are cups. The other end is the
same statement for the reversed order. `noCorner`: a view has no interior upper corner.
-/

@[expose] public section

open Finset

namespace Heptagon.ThreeViews

open Cover22 FourCap

section
variable {P : Type} [LinearOrder P] [Fintype P] {c : ℕ} {cup : P → P → P → Prop}

/-- `M` meets every 6-cup. -/
def Covers (cup : P → P → P → Prop) (M : Finset P) : Prop := ∀ D : Finset P, IsCup cup D → #D = 6 → ∃ v ∈ D, v ∈ M

/-- A set of points outside a cover has no 6-cup and so at most 44 points. -/
theorem View.le_cover (h : View c cup) {M : Finset P} (hM : Covers cup M) : 20 + c ≤ #M := by
  have h1 := h.big Mᶜ fun D hD hc h6 => by
    obtain ⟨v, hv, hvM⟩ := hM D hc h6
    exact mem_compl.1 (hD hv) hvM
  have h2 := card_add_card_compl M
  rw [h.card] at h2
  omega

theorem View.dual (h : View c cup) : View (P := Pᵒᵈ) c (rev cup) where
  amb := h.amb.dual
  card := h.card
  big := fun K hK => h.big K fun D hD hc => hK D hD (isCup_rev.2 hc)

omit [Fintype P] in
theorem Covers.dual {M : Finset P} (h : Covers cup M) : Covers (P := Pᵒᵈ) (rev cup) M :=
  fun D hD h6 => h D (isCup_rev.1 hD) h6

variable [∀ a b d, Decidable (cup a b d)]

theorem sixCups_six : SixCups cup univ (six cup) := sixCups_allSix

theorem covers_iff {M : Finset P} : Covers cup M ↔ ∀ D ∈ six cup, ∃ v ∈ D, v ∈ M :=
  ⟨fun h D hD => h D (mem_six.1 hD).1 (mem_six.1 hD).2, fun h D hD h6 => h D (mem_six.2 ⟨hD, h6⟩)⟩

theorem six_dual : six (P := Pᵒᵈ) (rev cup) = six cup := by
  ext D
  exact (mem_six (P := Pᵒᵈ) (cup := rev cup)).trans ((and_congr_left' isCup_rev).trans mem_six.symm)

theorem mem_starts_six_dual {x : P} : x ∈ starts (P := Pᵒᵈ) (six (P := Pᵒᵈ) (rev cup)) ↔ x ∈ ends (six cup) :=
  (Iff.of_eq (congrArg (fun F : Finset (Finset Pᵒᵈ) => x ∈ starts (P := Pᵒᵈ) F) six_dual)).trans mem_starts_dual

theorem mem_ends_six_dual {x : P} : x ∈ ends (P := Pᵒᵈ) (six (P := Pᵒᵈ) (rev cup)) ↔ x ∈ starts (six cup) :=
  (Iff.of_eq (congrArg (fun F : Finset (Finset Pᵒᵈ) => x ∈ ends (P := Pᵒᵈ) F) six_dual)).trans mem_ends_dual

/-! ### Labels -/

theorem start_lab (A : Ambient cup univ) {x : P} (hx : x ∈ starts (six cup)) : lab cup univ x ∈ ten := by
  obtain ⟨_, _, _, _, hA⟩ := sixCups_six.arc_of_start hx
  exact hA.lab_mem_ten A.ban

theorem end_labR (A : Ambient cup univ) {x : P} (hx : x ∈ ends (six cup)) : labR cup univ x ∈ ten := by
  obtain ⟨_, _, _, _, hA⟩ := sixCups_six.arc_of_end hx
  exact hA.labR_mem_ten A.ban

/-- The 6-cups that avoid `S`. -/
def avoid (cup : P → P → P → Prop) [∀ a b d, Decidable (cup a b d)] (S : Finset P) : Finset (Finset P) :=
  (six cup).filter fun D => ∀ d ∈ D, d ∉ S

theorem sixCups_avoid {S : Finset P} : SixCups cup univ (avoid cup S) := sixCups_six.mono (filter_subset _ _)

/-- A cover of the cups that avoid `S`, together with `S`. -/
theorem covers_union {S T : Finset P} (h : ∀ D ∈ avoid cup S, ∃ v ∈ D, v ∈ T) : Covers cup (S ∪ T) := by
  intro D hD h6
  by_cases hd : ∀ d ∈ D, d ∉ S
  · obtain ⟨v, hv, hvT⟩ := h D (mem_filter.2 ⟨mem_six.2 ⟨hD, h6⟩, hd⟩)
    exact ⟨v, hv, mem_union_right _ hvT⟩
  · simp only [not_forall, not_not] at hd
    obtain ⟨v, hv, hvS⟩ := hd
    exact ⟨v, hv, mem_union_left _ hvS⟩

/-- Without `t` points, fewer than `T`, at most `t` labels go out of use. -/
theorem View.twenty_le (h : View c cup) (hF : Family c) (S : Finset P) : 20 ≤ num cup univ (avoid cup S) + #S := by
  obtain ⟨T, hT, hm⟩ := hF P cup univ h.amb (avoid cup S) sixCups_avoid
  have h1 := h.le_cover (covers_union hm)
  have h2 := card_union_le S T
  omega

/-- "All twenty labels occur." -/
theorem View.labels (h : View c cup) (hF : Family c) :
    (starts (six cup)).image (lab cup univ) = ten ∧ (ends (six cup)).image (labR cup univ) = ten := by
  have h1 : (starts (six cup)).image (lab cup univ) ⊆ ten := image_subset_iff.2 fun x hx => start_lab h.amb hx
  have h2 : (ends (six cup)).image (labR cup univ) ⊆ ten := image_subset_iff.2 fun x hx => end_labR h.amb hx
  have h3 := h.twenty_le hF ∅
  have h4 : avoid cup (∅ : Finset P) = six cup := by simp [avoid]
  rw [h4, card_empty] at h3
  unfold num numLabels at h3
  have h5 := card_le_card h1
  have h6 := card_le_card h2
  have h7 := card_ten
  exact ⟨eq_of_subset_of_card_le h1 (by omega), eq_of_subset_of_card_le h2 (by omega)⟩

theorem View.exists_start (h : View c cup) (hF : Family c) {i : ℕ} (hi : i < 4) :
    ∃ s ∈ starts (six cup), lab cup univ s = (i, 0) := by
  have h1 : ((i, 0) : ℕ × ℕ) ∈ ten := by
    simp only [ten, mem_filter, mem_product, mem_range]
    omega
  rw [← (h.labels hF).1] at h1
  exact mem_image.1 h1

theorem low_of_lab (hr : FourPointRule cup) {s : P} (h : (lab cup univ s).2 = 0) : Low cup s := (low_iff_sec hr).2 h

/-! ### The zeros -/

theorem mem_zeros {x : P} : x ∈ zeros cup ↔ (x ∈ starts (six cup) ∧ (lab cup univ x).2 = 0) ∨
    (x ∈ ends (six cup) ∧ (labR cup univ x).2 = 0) := by
  simp only [zeros, mem_union, mem_filter]

theorem card_zero_starts (A : Ambient cup univ) : #((starts (six cup)).filter fun x => (lab cup univ x).2 = 0) ≤ 4 := by
  rw [← card_range 4]
  refine card_le_card_of_injOn (hgt cup univ) (fun x hx => ?_) fun x hx y hy he => ?_
  · obtain ⟨_, _, _, _, hA⟩ := sixCups_six.arc_of_start (mem_filter.1 (mem_coe.1 hx)).1
    exact mem_coe.2 (mem_range.2 (Nat.lt_succ_of_le (hA.hgt_le A.ban)))
  · exact (low_of_lab A.rule (mem_filter.1 (mem_coe.1 hx)).2).eq_of_hgt A.rule
      (low_of_lab A.rule (mem_filter.1 (mem_coe.1 hy)).2) he

theorem card_zero_ends (A : Ambient cup univ) : #((ends (six cup)).filter fun x => (labR cup univ x).2 = 0) ≤ 4 := by
  refine le_trans (card_le_card (α := P) fun x hx => ?_) (card_zero_starts (P := Pᵒᵈ) (cup := rev cup) A.dual)
  obtain ⟨h1, h2⟩ := mem_filter.1 hx
  exact (mem_filter (α := Pᵒᵈ)).2 ⟨(mem_starts_six_dual (P := P) (cup := cup)).2 h1, h2⟩

theorem card_zeros (A : Ambient cup univ) : #(zeros cup) ≤ 8 :=
  (card_union_le _ _).trans (Nat.add_le_add (card_zero_starts A) (card_zero_ends A))

theorem zeros_dual : zeros (P := Pᵒᵈ) (rev cup) = zeros cup := by
  ext x
  refine (mem_zeros (P := Pᵒᵈ) (cup := rev cup)).trans (Iff.trans ?_ (mem_zeros (cup := cup) (x := x)).symm)
  exact Iff.trans (or_congr (and_congr_left' (mem_starts_six_dual (P := P) (cup := cup))) (and_congr_left' (mem_ends_six_dual (P := P) (cup := cup)))) or_comm

/-! ### Minimum covers -/

theorem MinCover.covers {M : Finset P} (h : MinCover c cup M) : Covers cup M := covers_iff.2 h.meets

/-- A cover that contains the zeros and is not too large. -/
theorem View.minCover (h : View c cup) {M : Finset P} (hM : Covers cup M) (hc : #M ≤ 20 + c) (hz : zeros cup ⊆ M) :
    MinCover c cup M := ⟨covers_iff.1 hM, le_antisymm hc (h.le_cover hM), hz⟩

/-- The family bound for the rest completes them to a smallest cover `M`. -/
theorem View.exists_minCover (h : View c cup) (hF : Family c) : ∃ M, MinCover c cup M := by
  obtain ⟨T, hT, hm⟩ := hF P cup univ h.amb (avoid cup (zeros cup)) sixCups_avoid
  have key : ∀ D ∈ avoid cup (zeros cup), ∀ x ∈ D, x ∉ zeros cup := fun D hD => (mem_filter.1 hD).2
  have h1 : #((starts (avoid cup (zeros cup))).image (lab cup univ)) ≤ 6 := by
    refine (card_le_card (t := ten.filter fun t => t.2 ≠ 0) (image_subset_iff.2 fun x hx => ?_)).trans (by decide)
    have hx' := starts_mono (filter_subset _ _) hx
    obtain ⟨D, hD, hxD, _⟩ := mem_starts.1 hx
    exact mem_filter.2 ⟨start_lab h.amb hx', fun h0 => key D hD x hxD (mem_zeros.2 (Or.inl ⟨hx', h0⟩))⟩
  have h2 : #((ends (avoid cup (zeros cup))).image (labR cup univ)) ≤ 6 := by
    refine (card_le_card (t := ten.filter fun t => t.2 ≠ 0) (image_subset_iff.2 fun x hx => ?_)).trans (by decide)
    have hx' := ends_mono (filter_subset _ _) hx
    obtain ⟨D, hD, hxD, _⟩ := mem_ends.1 hx
    exact mem_filter.2 ⟨end_labR h.amb hx', fun h0 => key D hD x hxD (mem_zeros.2 (Or.inr ⟨hx', h0⟩))⟩
  have h3 := card_zeros h.amb
  have h4 := card_union_le (zeros cup) T
  unfold num numLabels at hT
  exact ⟨zeros cup ∪ T, h.minCover (covers_union hm) (by omega) subset_union_left⟩

theorem MinCover.dual {M : Finset P} (h : MinCover c cup M) : MinCover (P := Pᵒᵈ) c (rev cup) M where
  meets := (covers_iff (P := Pᵒᵈ) (cup := rev cup)).1 h.covers.dual
  card := h.card
  zeros := fun x hx => h.zeros ((Iff.of_eq (congrArg (fun S : Finset P => x ∈ S) zeros_dual)).1 hx)

theorem MinCover.of_dual {M : Finset P} (h : MinCover (P := Pᵒᵈ) c (rev cup) M) : MinCover c cup M where
  meets := covers_iff.1 fun D hD h6 => (covers_iff (P := Pᵒᵈ) (cup := rev cup)).2 h.meets D (isCup_rev.2 hD) h6
  card := h.card
  zeros := fun x hx => h.zeros ((Iff.of_eq (congrArg (fun S : Finset P => x ∈ S) zeros_dual)).2 hx)

theorem Hit.of_dual {x : P} (h : Hit (P := Pᵒᵈ) c (rev cup) x) : Hit c cup x := fun M hM => h M hM.dual

/-- For every point of `M` there is a 6-cup that meets `M` only there. -/
theorem View.exists_private (h : View c cup) {M : Finset P} (hM : MinCover c cup M) {r : P} (hr : r ∈ M) :
    ∃ D ∈ six cup, r ∈ D ∧ ∀ d ∈ D, d ∈ M → d = r := by
  obtain ⟨D, h1, h2, h3, h4⟩ := private_of_card_le hM.covers (fun T hT => hM.card.trans_le (h.le_cover hT)) r hr
  exact ⟨D, mem_six.2 ⟨h1, h2⟩, h3, h4⟩

/-! ### The first keeper -/

/-- so `k` is the only low point of height four: what is known about the first keeper `k`. -/
structure First (c : ℕ) (cup : P → P → P → Prop) [∀ a b d, Decidable (cup a b d)] (k : P) : Prop where
  low : Low cup k
  height : hgt cup univ k = 4
  /-- the points before `k` belong to every smallest cover with the zeros -/
  hit : ∀ x < k, Hit c cup x
  keep : ∀ M, MinCover c cup M → k ∉ M
  /-- the four zero starts lie before `k` -/
  lows : ∀ i < 4, ∃ s < k, s ∈ starts (six cup) ∧ lab cup univ s = (i, 0)
  /-- `x` is the point just before `k`, and `x, k, z` is a cup for all `z > k`. -/
  turn : ∀ x z, x < k → k < z → (∀ y < k, y ≤ x) → cup x k z

theorem hgt_le_four (A : Ambient cup univ) (x : P) : hgt cup univ x ≤ 4 := by
  by_contra h
  obtain ⟨u, _, hu⟩ := hgt_spec (c := cup) (Q := univ) (x := x) (by omega)
  obtain ⟨_, _, hux⟩ := rk_mem (c := neg cup) (Q := univ) (x := u) (y := x) (by omega)
  have h1 := A.ban.caps u x
  have h2 : 1 ≤ rkE cup univ u x := one_le_rk (P := Pᵒᵈ) (mem_univ (α := P) x) (mem_univ (α := P) u) hux
  omega

/-- The first keeper of one minimum cover. -/
theorem View.first_of (h : View c cup) (hF : Family c) {M : Finset P} (hM : MinCover c cup M) :
    ∃ k, k ∉ M ∧ (∀ r < k, r ∈ M) ∧ Low cup k ∧ hgt cup univ k = 4 := by
  have h1 := card_add_card_compl M
  rw [h.card, hM.card] at h1
  obtain ⟨k, hk, hmin⟩ := exists_first (card_pos.1 (by omega : 0 < #(Mᶜ)))
  have hkM := mem_compl.1 hk
  have hlt : ∀ r < k, r ∈ M := fun r hr => by
    by_contra hrM
    exact absurd hr (not_lt.2 (hmin r (mem_compl.2 hrM)))
  have hlow : Low cup k := firstKeeper_low h.amb hM.covers
    (private_of_card_le hM.covers fun T hT => hM.card.trans_le (h.le_cover hT)) hkM hlt
  refine ⟨k, hkM, hlt, hlow, le_antisymm (hgt_le_four h.amb k) ?_⟩
  by_contra h4
  obtain ⟨s, hs, hl⟩ := h.exists_start hF (not_le.1 h4)
  have hs0 : (lab cup univ s).2 = 0 := by rw [hl]
  have he : s = k := (low_of_lab h.amb.rule hs0).eq_of_hgt h.amb.rule hlow (congrArg Prod.fst hl)
  exact hkM (he ▸ hM.zeros (mem_zeros.2 (Or.inl ⟨hs, hs0⟩)))

theorem View.exists_first (h : View c cup) (hF : Family c) : ∃ k, First c cup k := by
  have hr := h.amb.rule
  obtain ⟨M, hM⟩ := h.exists_minCover hF
  obtain ⟨k, hkM, hlt, hlow, h4⟩ := h.first_of hF hM
  have key : ∀ M', MinCover c cup M' → k ∉ M' ∧ ∀ r < k, r ∈ M' := fun M' hM' => by
    obtain ⟨k', h1, h2, h3, h5⟩ := h.first_of hF hM'
    obtain rfl := h3.eq_of_hgt hr hlow (h5.trans h4.symm)
    exact ⟨h1, h2⟩
  have hlows : ∀ i < 4, ∃ s < k, s ∈ starts (six cup) ∧ lab cup univ s = (i, 0) := fun i hi => by
    obtain ⟨s, hs, hl⟩ := h.exists_start hF hi
    have hsl : Low cup s := low_of_lab hr (by rw [hl])
    have hsi : hgt cup univ s = i := congrArg Prod.fst hl
    refine ⟨s, ?_, hs, hl⟩
    rcases lt_trichotomy s k with h1 | h1 | h1
    · exact h1
    · rw [h1] at hsi
      omega
    · have := hsl.hgt_lt hr h1
      omega
  refine ⟨k, hlow, h4, fun x hx M' hM' => (key M' hM').2 x hx, fun M' hM' => (key M' hM').1, hlows, fun x z hxk hkz hx => ?_⟩
  obtain ⟨q, hqk, _, hl⟩ := hlows 3 (by norm_num)
  have hq3 : hgt cup univ q = 3 := congrArg Prod.fst hl
  obtain ⟨u, _, hu⟩ := hgt_spec (c := cup) (Q := univ) (x := q) (by omega)
  obtain ⟨_, _, huq⟩ := rk_mem (c := neg cup) (Q := univ) (x := u) (y := q) (by omega)
  have h5 := rk_step (neg_rule hr) (mem_univ u) (mem_univ q) (mem_univ k) huq hqk (hlow u q huq hqk)
  have hqz : cup q k z := by
    by_contra hn
    have h6 := rk_step (neg_rule hr) (mem_univ q) (mem_univ k) (mem_univ z) hqk hkz hn
    have h7 := le_hgt (c := cup) (Q := univ) (x := z) (mem_univ k)
    have h8 := hgt_le_four h.amb z
    omega
  rcases (hx q hqk).eq_or_lt with rfl | hqx
  · exact hqz
  · by_contra hn
    exact (hr q x k z hqx hxk hkz).2.2.2.2.2.1 ⟨hlow q x hqx hxk, hqz, hn⟩

theorem First.zero_lt (A : Ambient cup univ) {k s : P} (h : First c cup k) (hs : s ∈ starts (six cup))
    (h0 : (lab cup univ s).2 = 0) : s < k := by
  have hsl := low_of_lab A.rule h0
  obtain ⟨_, _, _, _, hA⟩ := sixCups_six.arc_of_start hs
  have h3 := hA.hgt_le A.ban
  have h4 := h.height
  rcases lt_trichotomy s k with h1 | h1 | h1
  · exact h1
  · rw [h1] at h3
    omega
  · have := hsl.hgt_lt A.rule h1
    omega

/-- At least four points come before the first keeper. -/
theorem First.four_le {k : P} (h : First c cup k) : 4 ≤ #(univ.filter (· < k)) := by
  rw [← card_range 4]
  refine card_le_card_of_surjOn (hgt cup univ) fun i hi => ?_
  obtain ⟨s, hs, _, hl⟩ := h.lows i (mem_range.1 (mem_coe.1 hi))
  exact ⟨s, mem_coe.2 (mem_filter.2 ⟨mem_univ s, hs⟩), congrArg Prod.fst hl⟩

/-- The first point of the view is a hit: it is the start with label 00. -/
theorem First.bot_mem (A : Ambient cup univ) {k b : P} (h : First c cup k) (hb : ∀ y, b ≤ y) : b ∈ zeros cup := by
  obtain ⟨s, _, hs, hl⟩ := h.lows 0 (by norm_num)
  have h0 : (lab cup univ s).2 = 0 := by rw [hl]
  have h1 : hgt cup univ s = 0 := congrArg Prod.fst hl
  rcases (hb s).eq_or_lt with rfl | hbs
  · exact mem_zeros.2 (Or.inl ⟨hs, h0⟩)
  · have := (low_of_lab A.rule h0).hgt_lt A.rule hbs
    omega

/-! ### No interior upper corner -/

theorem mem_cupsBefore {X D : Finset P} {H : P} : D ∈ cupsBefore cup X H ↔ (D ⊆ X ∧ IsCup cup D ∧ #D = 6) ∧ ∀ d ∈ D, d < H := by
  rw [cupsBefore, mem_filter, mem_allSix]

theorem mem_cupsAfter {X D : Finset P} {H : P} : D ∈ cupsAfter cup X H ↔ (D ⊆ X ∧ IsCup cup D ∧ #D = 6) ∧ ∀ d ∈ D, H < d := by
  rw [cupsAfter, mem_filter, mem_allSix]

omit [∀ a b d, Decidable (cup a b d)] in
/-- A 6-cup with points on both sides of `H` would have a point above its chord. -/
theorem Upper.sides (A : Ambient cup univ) {X : Finset P} {H : P} (hH : Upper cup X H) {D : Finset P} (hDX : D ⊆ X)
    (hD : IsCup cup D) (h6 : #D = 6) : (∀ d ∈ D, d ≤ H) ∨ ∀ d ∈ D, H ≤ d := by
  obtain ⟨s, hs, hs'⟩ := exists_first (card_pos.1 (by omega : 0 < #D))
  obtain ⟨e, he, he'⟩ := exists_last (card_pos.1 (by omega : 0 < #D))
  by_contra hn
  rw [not_or] at hn
  simp only [not_forall, not_le] at hn
  obtain ⟨⟨a, ha, haH⟩, b, hb, hbH⟩ := hn
  have h1 : s < H := (hs' b hb).trans_lt hbH
  have h2 : H < e := haH.trans_le (he' a ha)
  exact hH s (hDX hs) e (hDX he) h1 h2
    (Arc.chord A.ban ⟨subset_univ D, hD, h6, hs, hs', he, he'⟩ (mem_univ H) h1 h2)

theorem cupsBefore_dual {X : Finset P} {H : P} : cupsBefore (P := Pᵒᵈ) (rev cup) X H = cupsAfter cup X H := by
  ext D
  refine (mem_cupsBefore (P := Pᵒᵈ) (cup := rev cup)).trans (Iff.trans ?_ mem_cupsAfter.symm)
  exact and_congr_left' (and_congr_right' (and_congr_left' isCup_rev))

theorem cupsAfter_dual {X : Finset P} {H : P} : cupsAfter (P := Pᵒᵈ) (rev cup) X H = cupsBefore cup X H := by
  ext D
  refine (mem_cupsAfter (P := Pᵒᵈ) (cup := rev cup)).trans (Iff.trans ?_ mem_cupsBefore.symm)
  exact and_congr_left' (and_congr_right' (and_congr_left' isCup_rev))

/-- The corner and covers of its two strict sides. -/
theorem Upper.covers (A : Ambient cup univ) {H : P} (hH : Upper cup univ H) {S T : Finset P}
    (hS : ∀ D ∈ cupsBefore cup univ H, ∃ v ∈ D, v ∈ S) (hT : ∀ D ∈ cupsAfter cup univ H, ∃ v ∈ D, v ∈ T) :
    Covers cup (insert H (S ∪ T)) := by
  intro D hD h6
  by_cases hHD : H ∈ D
  · exact ⟨H, hHD, mem_insert_self _ _⟩
  rcases hH.sides A (subset_univ D) hD h6 with h | h
  · obtain ⟨v, hv, hvS⟩ := hS D (mem_cupsBefore.2 ⟨⟨subset_univ D, hD, h6⟩, fun d hd =>
      lt_of_le_of_ne (h d hd) fun e => hHD (e ▸ hd)⟩)
    exact ⟨v, hv, mem_insert_of_mem (mem_union_left _ hvS)⟩
  · obtain ⟨v, hv, hvT⟩ := hT D (mem_cupsAfter.2 ⟨⟨subset_univ D, hD, h6⟩, fun d hd =>
      lt_of_le_of_ne (h d hd) fun e => hHD (e ▸ hd)⟩)
    exact ⟨v, hv, mem_insert_of_mem (mem_union_right _ hvT)⟩

/-- If 6-cups are left only on the right, the labels 00, 10 and 11 of starts are gone with `H`, because `i, H, j` is a cap and so `h(j) ≥ 2`. -/
theorem View.corner_right (h : View c cup) (hF : Family c) {i H : P} (hiH : i < H) (hH : Upper cup univ H)
    (h0 : cupsBefore cup univ H = ∅) : False := by
  have hr := h.amb.rule
  have hsix : SixCups cup univ (cupsAfter cup univ H) := fun D hD => (mem_cupsAfter.1 hD).1
  obtain ⟨T, hT, hm⟩ := hF P cup univ h.amb _ hsix
  have h1 : #((starts (cupsAfter cup univ H)).image (lab cup univ)) ≤ 7 := by
    refine (card_le_card (t := ten.filter fun t => 2 ≤ t.1) (image_subset_iff.2 fun x hx => ?_)).trans (by decide)
    obtain ⟨D, hD, _, _, hA⟩ := hsix.arc_of_start hx
    have hHx := (mem_cupsAfter.1 hD).2 x hA.mem_start
    have h2 := rk_step (neg_rule hr) (mem_univ i) (mem_univ H) (mem_univ x) hiH hHx (hH i (mem_univ i) x (mem_univ x) hiH hHx)
    have h3 := one_le_rk (c := neg cup) (mem_univ i) (mem_univ H) hiH
    have h4 := le_hgt (c := cup) (Q := univ) (x := x) (mem_univ H)
    exact mem_filter.2 ⟨hA.lab_mem_ten h.amb.ban, show 2 ≤ hgt cup univ x by omega⟩
  have h2 : #((ends (cupsAfter cup univ H)).image (labR cup univ)) ≤ 10 := by
    rw [← card_ten]
    refine card_le_card (image_subset_iff.2 fun x hx => ?_)
    obtain ⟨_, _, _, _, hA⟩ := hsix.arc_of_end hx
    exact hA.labR_mem_ten h.amb.ban
  have h3 := h.le_cover (hH.covers h.amb (S := ∅) (by simp [h0]) hm)
  rw [empty_union] at h3
  have h4 := card_insert_le H T
  unfold num numLabels at hT
  omega

end

/-- If `H` is a vertex of the upper hull and not one of its ends, `i, H, j` is a cap for `i < H < j`; as there is none, the convex hull of all points is a triangle. -/
theorem noCorner {c : ℕ} (hF : Family c) (hT : TwoSided) : NoCorner c := by
  intro P _ _ cup _ h i H j hiH hHj hH
  rcases (cupsBefore cup univ H).eq_empty_or_nonempty with h0 | h0
  · exact h.corner_right hF hiH hH h0
  rcases (cupsAfter cup univ H).eq_empty_or_nonempty with h1 | h1
  · exact h.dual.corner_right hF (i := OrderDual.toDual j) (H := OrderDual.toDual H) hHj
      (fun a _ b _ hab hbc => hH b (mem_univ (α := P) b) a (mem_univ (α := P) a) hbc hab) (cupsBefore_dual.trans h1)
  obtain ⟨⟨S, hS, hS'⟩, ⟨T, hT, hT'⟩, -⟩ := hT P cup univ univ H h.amb (subset_univ _) (mem_univ H) hH h0 h1
  have h3 := h.le_cover (hH.covers h.amb hS' hT')
  have h4 := card_insert_le H (S ∪ T)
  have h5 := card_union_le S T
  omega

end Heptagon.ThreeViews
