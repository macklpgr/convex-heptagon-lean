/-
Copyright (c) 2026 Wilhelm Klopp. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AI systems (Claude, by Anthropic), directed by Wilhelm Klopp
-/
module

public import Heptagon.ThreeViews.Keeper

/-!
# The shortest split, seen in one view

After "Three projections of a set without convex heptagons, and ES(7) at most 67" (hexagonmath.org/2612.07769).

`Side`: a view with the last common point's successor `U`, the first point `V` of the other view behind the common prefix, and the
first and last keepers `k`, `l`. `Side.before_empty`: no 6-cup behind the prefix ends before `V` (so `a = 0`).
`Side.start_or`: `U` is the start with label 30 or the first keeper. `Side.back`: what follows if `V` is the first keeper of the
other view. `Side.triples`: all triples that end at `V` are positive for the triples that are not inside the prefix.
-/

@[expose] public section

open Finset

namespace Heptagon.ThreeViews

open Cover22 FourCap

section
variable {P : Type} [LinearOrder P] [Fintype P] {c : ℕ} {cup : P → P → P → Prop}

omit [Fintype P] in
theorem card_two {A B M : Finset P} (hA : A ⊆ M) (hB : B ⊆ M) (h : ∀ x ∈ A, x ∉ B) : #A + #B ≤ #M := by
  rw [← card_union_of_disjoint (disjoint_left.2 fun x hx => h x hx)]
  exact card_le_card (union_subset hA hB)

variable [∀ a b d, Decidable (cup a b d)]

/-- A 6-cup in `X` contains the corner or lies on one strict side. -/
theorem Upper.cases (A : Ambient cup univ) {X : Finset P} {H : P} (hH : Upper cup X H) {D : Finset P} (hDX : D ⊆ X)
    (hD : IsCup cup D) (h6 : #D = 6) : H ∈ D ∨ D ∈ cupsBefore cup X H ∨ D ∈ cupsAfter cup X H := by
  by_cases hHD : H ∈ D
  · exact Or.inl hHD
  rcases hH.sides A hDX hD h6 with h | h
  · exact Or.inr (Or.inl (mem_cupsBefore.2 ⟨⟨hDX, hD, h6⟩, fun d hd => lt_of_le_of_ne (h d hd) fun e => hHD (e ▸ hd)⟩))
  · exact Or.inr (Or.inr (mem_cupsAfter.2 ⟨⟨hDX, hD, h6⟩, fun d hd => lt_of_le_of_ne (h d hd) fun e => hHD (e ▸ hd)⟩))

/-- **Exchange.** If `V` can replace all hits in `[w, V)` and `x` is a fixed hit there, then `x` is a zero and the only hit there: the exchange gives a cover that contains the zeros but not all fixed hits. -/
theorem View.exchange (h : View c cup) {M : Finset P} (hM : MinCover c cup M) {w x V : P} (hwx : w ≤ x) (hxV : x < V)
    (hx : Hit c cup x) (hcov : ∀ D : Finset P, IsCup cup D → #D = 6 → (∀ d ∈ D, d ∈ M → w ≤ d ∧ d < V) → V ∈ D) :
    x ∈ zeros cup ∧ ∀ y ∈ M, w ≤ y → y < V → y = x := by
  have hxM := hx M hM
  have hc : Covers cup (insert V (M.filter fun d => ¬ (w ≤ d ∧ d < V))) := fun D hD h6 => by
    by_cases h1 : ∀ d ∈ D, d ∈ M → w ≤ d ∧ d < V
    · exact ⟨V, hcov D hD h6 h1, mem_insert_self _ _⟩
    · simp only [not_forall] at h1
      obtain ⟨d, hd, hdM, h2⟩ := h1
      exact ⟨d, hd, mem_insert_of_mem (mem_filter.2 ⟨hdM, h2⟩)⟩
  have h1 := h.le_cover hc
  have h2 := card_insert_le V (M.filter fun d => ¬ (w ≤ d ∧ d < V))
  have hcard := hM.card
  have huniq : ∀ y ∈ M, w ≤ y → y < V → y = x := fun y hy hwy hyV => by
    by_contra hne
    have h3 : #(M.filter fun d => ¬ (w ≤ d ∧ d < V)) + #({y, x} : Finset P) ≤ #M :=
      card_two (filter_subset _ _) (insert_subset hy (singleton_subset_iff.2 hxM)) fun z hz hz' => by
        rcases mem_insert.1 hz' with rfl | hz'
        · exact (mem_filter.1 hz).2 ⟨hwy, hyV⟩
        · rw [mem_singleton] at hz'
          subst hz'
          exact (mem_filter.1 hz).2 ⟨hwx, hxV⟩
    rw [card_pair hne] at h3
    omega
  refine ⟨?_, huniq⟩
  by_contra hz
  have h3 : #(M.filter fun d => ¬ (w ≤ d ∧ d < V)) + #({x} : Finset P) ≤ #M :=
    card_two (filter_subset _ _) (singleton_subset_iff.2 hxM) fun z hf hz' => by
      rw [mem_singleton] at hz'
      subst hz'
      exact (mem_filter.1 hf).2 ⟨hwx, hxV⟩
  rw [card_singleton] at h3
  have h4 := h.minCover hc (by omega) fun z hz' => mem_insert_of_mem (mem_filter.2 ⟨hM.zeros hz', fun h5 =>
    hz (huniq z (hM.zeros hz') h5.1 h5.2 ▸ hz')⟩)
  rcases mem_insert.1 (hx _ h4) with h5 | h5
  · exact hxV.ne h5
  · exact (mem_filter.1 h5).2 ⟨hwx, hxV⟩

theorem First.exists_four {k : P} (h : First c cup k) : ∃ A : Finset P, 4 ≤ #A ∧ ∀ x ∈ A, x < k :=
  ⟨_, h.four_le, fun _ hx => (mem_filter.1 hx).2⟩

/-- The common prefix consists of the points before `U`; `k` is the first keeper, `l` the last one. -/
structure Side (c : ℕ) (cup : P → P → P → Prop) [∀ a b d, Decidable (cup a b d)] (U V k l : P) : Prop where
  view : View c cup
  fst : First c cup k
  lst : First (P := Pᵒᵈ) c (rev cup) l
  Uk : U ≤ k
  UV : U < V
  top : ∃ t, V < t
  /-- without the common beginning, `V` is a vertex of the upper hull and not one of its ends -/
  up : ∀ i j, U ≤ i → i < V → V < j → ¬ cup i V j
  /-- `r` is the number of points after `l`; it is at least `m` and at least 4. -/
  m_le : #(univ.filter (· < U)) ≤ #(univ.filter (l < ·))

/-- The points behind the prefix. -/
def live (U : P) : Finset P := univ.filter (U ≤ ·)

namespace Side

variable {U V k l : P}

theorem hitD (S : Side c cup U V k l) {x : P} (hx : x < U) : Hit c cup x := S.fst.hit x (hx.trans_le S.Uk)

theorem hitR (S : Side c cup U V k l) {x : P} (hx : l < x) : Hit c cup x := (S.lst.hit x hx).of_dual

theorem between (S : Side c cup U V k l) {M : Finset P} (hM : MinCover c cup M) {x : P} (hx : x ∉ M) : k ≤ x ∧ x ≤ l :=
  ⟨not_lt.1 fun h => hx (S.fst.hit x h M hM), not_lt.1 fun h => hx (S.hitR h M hM)⟩

theorem four_le (S : Side c cup U V k l) : 4 ≤ #(univ.filter (l < ·)) := by
  obtain ⟨A, h4, hA⟩ := S.lst.exists_four
  exact h4.trans (card_le_card (α := P) fun x hx => mem_filter.2 ⟨mem_univ x, hA x hx⟩)

theorem upper (S : Side c cup U V k l) : Upper cup (live U) V :=
  fun i hi j _ hiV hVj => S.up i j (mem_filter.1 hi).2 hiV hVj

theorem kV (S : Side c cup U V k l) {M : Finset P} (hM : MinCover c cup M) : k < V := by
  by_contra hVk
  rw [not_lt] at hVk
  obtain ⟨D, hD, hUD, hpr⟩ := S.view.exists_private hM (S.fst.hit U (S.UV.trans_le hVk) M hM)
  have hge : ∀ d ∈ D, d ≠ U → k ≤ d := fun d hd hne => (S.between hM fun h => hne (hpr d hd h)).1
  obtain ⟨s, e, hA, _, _⟩ := sixCups_six.exists_start hD
  have hs : s = U := by
    by_contra hne
    exact absurd (hA.start_le U hUD) (not_le.2 (S.UV.trans_le (hVk.trans (hge s hA.mem_start hne))))
  subst hs
  obtain ⟨b, hb, c', _, d', _, e', _, h1, h2, h3, h4, h5⟩ := hA.points
  have hVe : V < e := (hVk.trans (hge b hb h1.ne')).trans_lt (h2.trans (h3.trans (h4.trans h5)))
  exact S.up s e le_rfl S.UV hVe (hA.chord S.view.amb.ban (mem_univ V) S.UV hVe)

/-- The last point of the view is a hit. -/
theorem top_mem (S : Side c cup U V k l) {t : P} (ht : ∀ y, y ≤ t) : t ∈ zeros cup :=
  (Iff.of_eq (congrArg (fun A : Finset P => t ∈ A) zeros_dual)).1 (S.lst.bot_mem S.view.amb.dual (b := t) ht)

theorem exists_top (S : Side c cup U V k l) : ∃ t, V < t ∧ ∀ y, y ≤ t := by
  obtain ⟨t, _, ht⟩ := exists_last (D := (univ : Finset P)) ⟨U, mem_univ U⟩
  obtain ⟨t', h⟩ := S.top
  exact ⟨t, h.trans_le (ht t' (mem_univ _)), fun y => ht y (mem_univ y)⟩

theorem Vl (S : Side c cup U V k l) {M : Finset P} (hM : MinCover c cup M) : V < l := by
  by_contra hlV
  rw [not_lt] at hlV
  obtain ⟨t, hVt, ht⟩ := S.exists_top
  obtain ⟨D, hD, htD, hpr⟩ := S.view.exists_private hM (hM.zeros (S.top_mem ht))
  obtain ⟨s, e, hA, _, _⟩ := sixCups_six.exists_start hD
  obtain rfl : e = t := le_antisymm (ht e) (hA.le_end t htD)
  obtain ⟨b, _, c', _, d', _, e', he', h1, h2, h3, h4, h5⟩ := hA.points
  have hse : s < e' := h1.trans (h2.trans (h3.trans h4))
  have h6 := (S.between hM fun h => h5.ne (hpr e' he' h)).2
  have h7 := (S.between hM fun h => (hse.trans h5).ne (hpr s hA.mem_start h)).1
  have hsV : s < V := hse.trans_le (h6.trans hlV)
  exact S.up s e (S.Uk.trans h7) hsV hVt (hA.chord S.view.amb.ban (mem_univ V) hsV hVt)

/-- the common beginning, `V` and covers of the two strict sides together meet all 6-cups. -/
theorem le_sides (S : Side c cup U V k l) {A B : Finset P} (hA : ∀ D ∈ cupsBefore cup (live U) V, ∃ v ∈ D, v ∈ A)
    (hB : ∀ D ∈ cupsAfter cup (live U) V, ∃ v ∈ D, v ∈ B) : 20 + c ≤ #(univ.filter (· < U)) + 1 + #A + #B := by
  have h1 : Covers cup (univ.filter (· < U) ∪ insert V (A ∪ B)) := fun D hD h6 => by
    by_cases h : ∀ d ∈ D, U ≤ d
    · rcases S.upper.cases S.view.amb (fun d hd => mem_filter.2 ⟨mem_univ d, h d hd⟩) hD h6 with h1 | h1 | h1
      · exact ⟨V, h1, mem_union_right _ (mem_insert_self _ _)⟩
      · obtain ⟨v, hv, hv'⟩ := hA D h1
        exact ⟨v, hv, mem_union_right _ (mem_insert_of_mem (mem_union_left _ hv'))⟩
      · obtain ⟨v, hv, hv'⟩ := hB D h1
        exact ⟨v, hv, mem_union_right _ (mem_insert_of_mem (mem_union_right _ hv'))⟩
    · simp only [not_forall, not_le] at h
      obtain ⟨d, hd, hdU⟩ := h
      exact ⟨d, hd, mem_union_left _ (mem_filter.2 ⟨mem_univ d, hdU⟩)⟩
  have h2 := S.view.le_cover h1
  have h3 := card_union_le (univ.filter (· < U)) (insert V (A ∪ B))
  have h4 := card_insert_le V (A ∪ B)
  have h5 := card_union_le A B
  omega

/-- `V` and `b` points can take the place of the `r` last hits, so `b ≥ r - 1`. -/
theorem r_le (S : Side c cup U V k l) {M B : Finset P} (hM : MinCover c cup M)
    (hB : ∀ D ∈ cupsAfter cup (live U) V, ∃ v ∈ D, v ∈ B) : #(univ.filter (l < ·)) ≤ #B + 1 := by
  have hVl := S.Vl hM
  have h1 : Covers cup (M.filter (· ≤ l) ∪ insert V B) := fun D hD h6 => by
    by_cases h : ∀ d ∈ D, d ∈ M → l < d
    · have hU : ∀ d ∈ D, U ≤ d := fun d hd => not_lt.1 fun hdU =>
        absurd (h d hd (S.hitD hdU M hM)) (not_lt.2 (hdU.trans (S.UV.trans hVl)).le)
      rcases S.upper.cases S.view.amb (fun d hd => mem_filter.2 ⟨mem_univ d, hU d hd⟩) hD h6 with h1 | h1 | h1
      · exact ⟨V, h1, mem_union_right _ (mem_insert_self _ _)⟩
      · obtain ⟨v, hv, hvM⟩ := hM.covers D hD h6
        exact absurd (((mem_cupsBefore.1 h1).2 v hv).trans hVl) (lt_asymm (h v hv hvM))
      · obtain ⟨v, hv, hv'⟩ := hB D h1
        exact ⟨v, hv, mem_union_right _ (mem_insert_of_mem hv')⟩
    · simp only [not_forall, not_lt] at h
      obtain ⟨d, hd, hdM, hdl⟩ := h
      exact ⟨d, hd, mem_union_left _ (mem_filter.2 ⟨hdM, hdl⟩)⟩
  have h2 := S.view.le_cover h1
  have h3 := card_union_le (M.filter (· ≤ l)) (insert V B)
  have h4 := card_insert_le V B
  have h5 : #(M.filter (· ≤ l)) + #(univ.filter (l < ·)) ≤ #M := card_two (filter_subset _ _)
    (fun x hx => S.hitR (mem_filter.1 hx).2 M hM) fun x hx hx' => absurd (mem_filter.1 hx').2 (not_lt.2 (mem_filter.1 hx).2)
  have h6 := hM.card
  omega

/-- so `a = 0`. -/
theorem before_empty (S : Side c cup U V k l) (hc : 1 ≤ c) (hT : TwoSided) {M : Finset P} (hM : MinCover c cup M) :
    cupsBefore cup (live U) V = ∅ := by
  by_contra h0
  have h4 := S.four_le
  have hm := S.m_le
  have h1 : (cupsAfter cup (live U) V).Nonempty := by
    by_contra h1
    rw [not_nonempty_iff_eq_empty] at h1
    have := S.r_le hM (B := ∅) (by simp [h1])
    rw [card_empty] at this
    omega
  obtain ⟨-, ⟨B, hB, hB'⟩, h62, h26⟩ := hT P cup univ (live U) V S.view.amb (subset_univ _)
    (mem_filter.2 ⟨mem_univ V, S.UV.le⟩) S.upper (ne_empty_iff_nonempty.1 h0) h1
  have r8 := S.r_le hM hB'
  rcases h26 with ⟨A, hA, hA'⟩ | ⟨B6, hB6, hB6'⟩
  · have := S.le_sides hA' hB'
    omega
  · have r6 := S.r_le hM hB6'
    rcases h62 with ⟨A, hA, hA'⟩ | ⟨B2, hB2, hB2'⟩
    · have := S.le_sides hA' hB6'
      omega
    · have := S.r_le hM hB2'
      omega

/-- So a 6-cup without points of the common beginning that has a point in `[U,V)` contains `V`. -/
theorem mem_V (S : Side c cup U V k l) (hc : 1 ≤ c) (hT : TwoSided) {M : Finset P} (hM : MinCover c cup M) {D : Finset P}
    (hD : IsCup cup D) (h6 : #D = 6) (hU : ∀ d ∈ D, U ≤ d) (hV : ∃ d ∈ D, d < V) : V ∈ D := by
  rcases S.upper.cases S.view.amb (fun d hd => mem_filter.2 ⟨mem_univ d, hU d hd⟩) hD h6 with h1 | h1 | h1
  · exact h1
  · rw [S.before_empty hc hT hM] at h1
    exact absurd h1 (notMem_empty D)
  · obtain ⟨d, hd, hdV⟩ := hV
    exact absurd ((mem_cupsAfter.1 h1).2 d hd) (lt_asymm hdV)

/-- A zero before `V` is a zero start, so it is low. -/
theorem zero_start (S : Side c cup U V k l) {M : Finset P} (hM : MinCover c cup M) {x : P} (hx : x ∈ zeros cup) (hxV : x < V) :
    x ∈ starts (six cup) ∧ (lab cup univ x).2 = 0 := by
  rcases mem_zeros.1 hx with h | ⟨h1, h2⟩
  · exact h
  · have h3 : l < x := S.lst.zero_lt S.view.amb.dual (s := x) ((mem_starts_six_dual (P := P) (cup := cup)).2 h1) h2
    exact absurd (h3.trans hxV) (lt_asymm (S.Vl hM))

/-- If `U` belongs to the cover, it is a start with second digit 0, and then its label is 30; otherwise `U = k`. -/
theorem start_or (S : Side c cup U V k l) (hc : 1 ≤ c) (hT : TwoSided) {M : Finset P} (hM : MinCover c cup M) :
    U = k ∨ (lab cup univ U = (3, 0) ∧ ∀ i < 3, ∃ d < U, d ∈ starts (six cup) ∧ lab cup univ d = (i, 0)) := by
  rcases S.Uk.eq_or_lt with h | hUk
  · exact Or.inl h
  refine Or.inr ?_
  have hr := S.view.amb.rule
  have hkV := S.kV hM
  obtain ⟨hz, huniq⟩ := S.view.exchange hM le_rfl S.UV (S.fst.hit U hUk) fun D hD h6 h => by
    obtain ⟨v, hv, hvM⟩ := hM.covers D hD h6
    exact S.mem_V hc hT hM hD h6 (fun d hd => not_lt.1 fun hdU => absurd (h d hd (S.hitD hdU M hM)).1 (not_le.2 hdU))
      ⟨v, hv, (h v hv hvM).2⟩
  obtain ⟨hUs, hU0⟩ := S.zero_start hM hz S.UV
  have hlow := low_of_lab hr hU0
  obtain ⟨_, _, _, _, hA⟩ := sixCups_six.arc_of_start hUs
  have h3 := hA.hgt_le S.view.amb.ban
  have hback : ∀ d < k, U ≤ d → d = U := fun d hd hUd => huniq d (S.fst.hit d hd M hM) hUd (hd.trans hkV)
  have hl : lab cup univ U = (3, 0) := by
    obtain ⟨q, hqk, _, hql⟩ := S.fst.lows 3 (by norm_num)
    rcases lt_or_ge q U with h1 | h1
    · have h4 := hlow.hgt_lt hr h1
      have h5 : hgt cup univ q = 3 := congrArg Prod.fst hql
      omega
    · rw [← hback q hqk h1, hql]
  refine ⟨hl, fun i hi => ?_⟩
  obtain ⟨d, hdk, hds, hdl⟩ := S.fst.lows i (by omega)
  refine ⟨d, not_le.1 fun h1 => ?_, hds, hdl⟩
  rw [hback d hdk h1, hl] at hdl
  have := congrArg Prod.fst hdl
  simp only at this
  omega

/-- neither of the two points after the common beginning is a keeper: `x` is the last common point; if `V` is the first keeper of the other view, `[x,V,z]` is negative for every
`z > V` except the last point. Then `U = k`, and `x` is a zero start. -/
theorem back (S : Side c cup U V k l) (hc : 1 ≤ c) (hT : TwoSided) {M : Finset P} (hM : MinCover c cup M) {x : P} (hxU : x < U)
    (hx : ∀ y < U, y ≤ x) (hxz : ∀ z, V < z → (∃ t, z < t) → ¬ cup x V z) : U = k ∧ Low cup x := by
  obtain ⟨t, hVt, ht⟩ := S.exists_top
  have htM := hM.zeros (S.top_mem ht)
  have hxV := hxU.trans S.UV
  have hVl := S.Vl hM
  let X : Finset P := univ.filter fun i => x ≤ i ∧ i ≠ t
  have hup : Upper cup X V := fun i hi j hj hiV hVj => by
    obtain ⟨hxi, _⟩ := (mem_filter.1 hi).2
    obtain ⟨_, hjt⟩ := (mem_filter.1 hj).2
    rcases lt_or_ge i U with h1 | h1
    · obtain rfl := le_antisymm (hx i h1) hxi
      exact hxz j hVj ⟨t, lt_of_le_of_ne (ht j) hjt⟩
    · exact S.up i j h1 hiV hVj
  -- the 6-cups strictly after V need at least 20 + c - m - 2 points
  have hright : ∀ B : Finset P, (∀ D ∈ cupsAfter cup X V, ∃ v ∈ D, v ∈ B) → 20 + c ≤ #(univ.filter (· < U)) + 2 + #B := fun B hB => by
    have h1 : Covers cup (univ.filter (· < U) ∪ insert V (insert t B)) := fun D hD h6 => by
      by_cases h : ∀ d ∈ D, U ≤ d
      · by_cases hV : V ∈ D
        · exact ⟨V, hV, mem_union_right _ (mem_insert_self _ _)⟩
        by_cases htD : t ∈ D
        · exact ⟨t, htD, mem_union_right _ (mem_insert_of_mem (mem_insert_self _ _))⟩
        have h7 : ∀ d ∈ D, V < d := fun d hd => by
          rcases lt_trichotomy d V with h8 | h8 | h8
          · exact absurd (S.mem_V hc hT hM hD h6 h ⟨d, hd, h8⟩) hV
          · exact absurd (h8 ▸ hd) hV
          · exact h8
        obtain ⟨v, hv, hvB⟩ := hB D (mem_cupsAfter.2 ⟨⟨fun d hd => mem_filter.2 ⟨mem_univ d, hxU.le.trans (h d hd),
          fun e => htD (e ▸ hd)⟩, hD, h6⟩, h7⟩)
        exact ⟨v, hv, mem_union_right _ (mem_insert_of_mem (mem_insert_of_mem hvB))⟩
      · simp only [not_forall, not_le] at h
        obtain ⟨d, hd, hdU⟩ := h
        exact ⟨d, hd, mem_union_left _ (mem_filter.2 ⟨mem_univ d, hdU⟩)⟩
    have h2 := S.view.le_cover h1
    have h3 := card_union_le (univ.filter (· < U)) (insert V (insert t B))
    have h4 := card_insert_le V (insert t B)
    have h5 := card_insert_le t B
    omega
  -- "as 2m≤T"
  have h2m : #(univ.filter (· < U)) + #(univ.filter (l < ·)) ≤ #M := card_two (fun y hy => S.hitD (mem_filter.1 hy).2 M hM)
    (fun y hy => S.hitR (mem_filter.1 hy).2 M hM) fun y hy hy' =>
      absurd (((mem_filter.1 hy).2.trans S.UV).trans hVl) (lt_asymm (mem_filter.1 hy').2)
  have hcard := hM.card
  have hm := S.m_le
  -- so by the two-sided matching bound there is no 6-cup strictly before V
  have hleft : cupsBefore cup X V = ∅ := by
    by_contra h0
    have h1 : (cupsAfter cup X V).Nonempty := by
      by_contra h1
      rw [not_nonempty_iff_eq_empty] at h1
      have := hright ∅ (by simp [h1])
      rw [card_empty] at this
      omega
    obtain ⟨-, ⟨B, hB, hB'⟩, -⟩ := hT P cup univ X V S.view.amb (subset_univ _)
      (mem_filter.2 ⟨mem_univ V, hxV.le, hVt.ne⟩) hup (ne_empty_iff_nonempty.1 h0) h1
    have := hright B hB'
    omega
  -- so V can take the place of all points of the cover in [x,V)
  obtain ⟨hz, huniq⟩ := S.view.exchange hM le_rfl hxV (S.hitD hxU) fun D hD h6 h => by
    have hDX : D ⊆ X := fun d hd => mem_filter.2 ⟨mem_univ d,
      not_lt.1 fun hdx => absurd (h d hd (S.hitD (hdx.trans hxU) M hM)).1 (not_le.2 hdx),
      fun e => absurd (h d hd (e ▸ htM)).2 (not_lt.2 (e ▸ hVt.le))⟩
    rcases hup.cases S.view.amb hDX hD h6 with h1 | h1 | h1
    · exact h1
    · rw [hleft] at h1
      exact absurd h1 (notMem_empty D)
    · obtain ⟨v, hv, hvM⟩ := hM.covers D hD h6
      exact absurd ((mem_cupsAfter.1 h1).2 v hv) (lt_asymm (h v hv hvM).2)
  refine ⟨S.Uk.eq_or_lt.resolve_right fun hUk => hxU.ne' (huniq U (S.fst.hit U hUk M hM) hxU.le S.UV), ?_⟩
  exact low_of_lab S.view.amb.rule (S.zero_start hM hz hxV).2

/-- A 6-cup that meets the cover only in `U` ends at `V`. -/
theorem V_end (S : Side c cup U V k l) (hc : 1 ≤ c) (hT : TwoSided) {M : Finset P} (hM : MinCover c cup M) (hUk : U ≠ k) :
    V ∈ ends (six cup) := by
  have hUk := lt_of_le_of_ne S.Uk hUk
  obtain ⟨D, hD, hUD, hpr⟩ := S.view.exists_private hM (S.fst.hit U hUk M hM)
  have hU : ∀ d ∈ D, U ≤ d := fun d hd => by
    by_cases h : d = U
    · exact h.ge
    · exact S.Uk.trans (S.between hM fun h' => h (hpr d hd h')).1
  obtain ⟨hDc, h6⟩ := mem_six.1 hD
  refine mem_ends.2 ⟨D, hD, S.mem_V hc hT hM hDc h6 hU ⟨U, hUD, S.UV⟩, ?_⟩
  exact (S.upper.sides S.view.amb (fun d hd => mem_filter.2 ⟨mem_univ d, hU d hd⟩) hDc h6).resolve_right fun h =>
    absurd (h U hUD) (not_le.2 S.UV)

omit [Fintype P] [∀ a b d, Decidable (cup a b d)] in
/-- Three consecutive negative triples give a five-cap. -/
theorem five_cap (hr : FourPointRule cup) {i j v a b : P} (hij : i < j) (hjv : j < v) (hva : v < a) (hab : a < b)
    (h1 : ¬ cup i j v) (h2 : ¬ cup j v a) (h3 : ¬ cup v a b) : ∃ B : Finset P, IsCap cup B ∧ #B = 5 ∧ Tail B a b := by
  obtain ⟨c1, n1, t1⟩ := (tail_pair hij).extend (neg_rule hr) isCup_pair hjv h1
  obtain ⟨c2, n2, t2⟩ := t1.extend (neg_rule hr) c1 hva h2
  obtain ⟨c3, n3, t3⟩ := t2.extend (neg_rule hr) c2 hab h3
  exact ⟨_, c3, by rw [n3, n2, n1, card_pair hij.ne], t3⟩

/-- so all triples that end at `V` are positive in the first view, for the triples that do not lie in D. -/
theorem triples (S : Side c cup U V k l) (hc : 1 ≤ c) (hT : TwoSided) (hO : OneSided) {M : Finset P} (hM : MinCover c cup M)
    (hUk : U ≠ k) (h6 : #(univ.filter (· < U)) ≤ 6) {i j : P} (hij : i < j) (hjV : j < V) (hUj : U ≤ j) : cup i j V := by
  by_contra hn
  have h1 : Cov (cupsBefore (P := Pᵒᵈ) (rev cup) univ V) 13 := by
    refine hO Pᵒᵈ (rev cup) univ V S.view.amb.dual ((mem_starts_six_dual (P := P) (cup := cup)).2 (S.V_end hc hT hM hUk)) ?_
    intro b _ a _ hba haV hc'
    obtain ⟨B, hB, h5, h7, h8, _, h9⟩ := five_cap S.view.amb.rule hij hjV (show @LT.lt P _ V a from haV) (show @LT.lt P _ a b from hba)
      hn (S.up j a hUj hjV haV) hc'
    exact ⟨B, subset_univ (α := P) B, isCap_rev.2 hB, h5, h8, h7, h9⟩
  obtain ⟨T, hT', hm⟩ := (Iff.of_eq (congrArg (fun F : Finset (Finset P) => Cov F 13) cupsBefore_dual)).1 h1
  have h2 := S.le_sides (A := ∅) (B := T) (by simp [S.before_empty hc hT hM]) fun D hD => by
    obtain ⟨⟨_, h3, h4⟩, h5⟩ := mem_cupsAfter.1 hD
    exact hm D (mem_cupsAfter.2 ⟨⟨subset_univ D, h3, h4⟩, h5⟩)
  rw [card_empty] at h2
  omega

end Side

/-- the common beginning has no 4-cap, because the next low point would prolong it -/
theorem no_four_cap (hr : FourPointRule cup) {U : P} (hU : Low cup U) (h3 : hgt cup univ U = 3) {B : Finset P}
    (hB : ∀ b ∈ B, b < U) (hcap : IsCap cup B) : #B ≠ 4 := by
  intro h4
  obtain ⟨u, y, hT⟩ := exists_tail (A := B) (by omega)
  have h5 : HasT (neg cup) univ 4 u y := ⟨B, subset_univ B, hcap, h4, hT⟩
  have h6 := le_rk (h5.extend (neg_rule hr) (mem_univ U) (hB y hT.2.1) (hU u y hT.2.2.1 (hB y hT.2.1)))
  have h7 := le_hgt (c := cup) (Q := univ) (x := U) (mem_univ y)
  omega

end

end Heptagon.ThreeViews
