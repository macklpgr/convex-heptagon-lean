/-
Copyright (c) 2026 Wilhelm Klopp. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AI systems (Claude, by Anthropic), directed by Wilhelm Klopp
-/
module

public import Heptagon.Cover22.Interface
public import Heptagon.Cover22.FactsBase

/-!
# The strict sides of a genuine split: facts about single 6-cups

After "Twenty-two points meet every six-cup, and an upper bound for the convex heptagon problem" (hexagonmath.org/2612.07752).

The section on the paths at a split and the lemma behind flag f (check/assignment.md in convex-heptagon-68). Everything is
stated for the strict left side and proved with ranks; the right side is the same over `Pᵒᵈ`, `rev cup`.
The result is `Corner.sideFacts`. The lemmas of the namespace `Side` are used again in `Sorting.lean`.
-/

@[expose] public section

open Finset

namespace Heptagon.Cover22

open FourCap

variable {P : Type*} [LinearOrder P] {cup : P → P → P → Prop} {Q : Finset P} {F G : Finset (Finset P)} {H : P}

namespace Side

/-! ### Six points in order -/

/-- Six points whose consecutive triples are cups. -/
theorem all_cups (hr : FourPointRule cup) {r : Fin 6 → P} (h01 : r 0 < r 1) (h12 : r 1 < r 2) (h23 : r 2 < r 3)
    (h34 : r 3 < r 4) (h45 : r 4 < r 5) (c0 : cup (r 0) (r 1) (r 2)) (c1 : cup (r 1) (r 2) (r 3))
    (c2 : cup (r 2) (r 3) (r 4)) (c3 : cup (r 3) (r 4) (r 5)) :
    StrictMono r ∧ ∀ i j k : Fin 6, i < j → j < k → cup (r i) (r j) (r k) := by
  have hm : StrictMono r := by
    refine Fin.strictMono_iff_lt_succ.2 fun i => ?_
    fin_cases i
    exacts [h01, h12, h23, h34, h45]
  obtain ⟨d1, _, t1⟩ := (tail_pair h01).extend hr isCup_pair h12 c0
  obtain ⟨d2, _, t2⟩ := t1.extend hr d1 h23 c1
  obtain ⟨d3, _, t3⟩ := t2.extend hr d2 h34 c2
  obtain ⟨d4, _, _⟩ := t3.extend hr d3 h45 c3
  have hmem : ∀ i, r i ∈ insert (r 5) (insert (r 4) (insert (r 3) (insert (r 2) ({r 0, r 1} : Finset P)))) := by
    intro i
    fin_cases i <;> simp
  exact ⟨hm, fun i j k hij hjk => d4 _ (hmem i) _ (hmem j) _ (hmem k) (hm hij) (hm hjk)⟩

theorem arc_of_fin {r : Fin 6 → P} (hm : StrictMono r) (hc : ∀ i j k : Fin 6, i < j → j < k → cup (r i) (r j) (r k))
    (hQ : ∀ i, r i ∈ Q) : Arc cup Q (univ.image r) (r 0) (r 5) where
  subset := fun x hx => by
    obtain ⟨i, _, rfl⟩ := mem_image.1 hx
    exact hQ i
  isCup := by
    intro a ha b hb c hc' hab hbc
    obtain ⟨i, _, rfl⟩ := mem_image.1 ha
    obtain ⟨j, _, rfl⟩ := mem_image.1 hb
    obtain ⟨k, _, rfl⟩ := mem_image.1 hc'
    exact hc i j k (hm.lt_iff_lt.1 hab) (hm.lt_iff_lt.1 hbc)
  card := by rw [card_image_of_injective _ hm.injective, card_univ, Fintype.card_fin]
  mem_start := mem_image_of_mem r (mem_univ _)
  start_le := fun d hd => by
    obtain ⟨i, _, rfl⟩ := mem_image.1 hd
    exact hm.monotone (Fin.zero_le i)
  mem_end := mem_image_of_mem r (mem_univ _)
  le_end := fun d hd => by
    obtain ⟨i, _, rfl⟩ := mem_image.1 hd
    exact hm.monotone (Fin.le_last i)

/-- Six points of a member in order: the first is a start, the last an end. -/
theorem roles_of_member {D : Finset P} (hD : D ∈ G) (h6 : #D = 6) {r : Fin 6 → P} (hm : StrictMono r)
    (hr : ∀ i, r i ∈ D) : r 0 ∈ starts G ∧ r 5 ∈ ends G := by
  have h1 : univ.image r = D := by
    refine eq_of_subset_of_card_le (fun x hx => ?_) ?_
    · obtain ⟨i, _, rfl⟩ := mem_image.1 hx
      exact hr i
    · rw [card_image_of_injective _ hm.injective, card_univ, Fintype.card_fin, h6]
  have h2 : ∀ d ∈ D, ∃ i, r i = d := fun d hd => by
    rw [← h1] at hd
    obtain ⟨i, _, h⟩ := mem_image.1 hd
    exact ⟨i, h⟩
  refine ⟨mem_starts.2 ⟨D, hD, hr 0, fun d hd => ?_⟩, mem_ends.2 ⟨D, hD, hr 5, fun d hd => ?_⟩⟩
  · obtain ⟨i, rfl⟩ := h2 d hd
    exact hm.monotone (Fin.zero_le i)
  · obtain ⟨i, rfl⟩ := h2 d hd
    exact hm.monotone (Fin.le_last i)

/-- The points of a member in order. -/
theorem exists_sixIn (hG : SixCups cup Q G) {D : Finset P} (hD : D ∈ G) : ∃ r, SixIn cup G r ∧ ∀ i, r i ∈ D := by
  obtain ⟨_, hc, h6⟩ := hG D hD
  have hm := (D.orderEmbOfFin h6).strictMono
  have hr : ∀ i, D.orderEmbOfFin h6 i ∈ D := fun i => D.orderEmbOfFin_mem h6 i
  obtain ⟨h1, h2⟩ := roles_of_member hD h6 hm hr
  exact ⟨D.orderEmbOfFin h6, ⟨hm, fun i j k hij hjk => hc _ (hr i) _ (hr j) _ (hr k) (hm hij) (hm hjk),
    fun i => mem_pts.2 ⟨D, hD, hr i⟩, h1, h2⟩, hr⟩

theorem exists_sixIn_start (hG : SixCups cup Q G) {x : P} (hx : x ∈ starts G) : ∃ r, SixIn cup G r ∧ r 0 = x := by
  obtain ⟨D, hD, hxD, hx'⟩ := mem_starts.1 hx
  obtain ⟨r, hr, hrD⟩ := exists_sixIn hG hD
  have h1 := arc_of_fin (Q := pts G) hr.mono hr.isCup hr.live
  have h2 : univ.image r = D := eq_of_subset_of_card_le (fun y hy => by
    obtain ⟨i, _, rfl⟩ := mem_image.1 hy
    exact hrD i) (by rw [h1.card, (hG D hD).2.2])
  exact ⟨r, hr, le_antisymm (h1.start_le x (h2 ▸ hxD)) (hx' _ (hrD 0))⟩

theorem exists_sixIn_end (hG : SixCups cup Q G) {x : P} (hx : x ∈ ends G) : ∃ r, SixIn cup G r ∧ r 5 = x := by
  obtain ⟨D, hD, hxD, hx'⟩ := mem_ends.1 hx
  obtain ⟨r, hr, hrD⟩ := exists_sixIn hG hD
  have h1 := arc_of_fin (Q := pts G) hr.mono hr.isCup hr.live
  have h2 : univ.image r = D := eq_of_subset_of_card_le (fun y hy => by
    obtain ⟨i, _, rfl⟩ := mem_image.1 hy
    exact hrD i) (by rw [h1.card, (hG D hD).2.2])
  exact ⟨r, hr, le_antisymm (hx' _ (hrD 5)) (h1.le_end x (h2 ▸ hxD))⟩

theorem pts_sub (hG : SixCups cup Q G) : pts G ⊆ Q := fun d hd => by
  obtain ⟨D, hD, h⟩ := mem_pts.1 hd
  exact (hG D hD).1 h

theorem starts_pts {x : P} (h : x ∈ starts G) : x ∈ pts G := by
  obtain ⟨D, hD, h, _⟩ := mem_starts.1 h
  exact mem_pts.2 ⟨D, hD, h⟩

theorem ends_pts {x : P} (h : x ∈ ends G) : x ∈ pts G := by
  obtain ⟨D, hD, h, _⟩ := mem_ends.1 h
  exact mem_pts.2 ⟨D, hD, h⟩

theorem left_pts {d : P} (hd : d ∈ pts (left F H)) : d ∈ pts F ∧ d < H := by
  obtain ⟨D, hD, h⟩ := mem_pts.1 hd
  exact ⟨mem_pts.2 ⟨D, (mem_left.1 hD).1, h⟩, (mem_left.1 hD).2 d h⟩

theorem right_pts {d : P} (hd : d ∈ pts (right F H)) : d ∈ pts F ∧ H < d := by
  obtain ⟨D, hD, h⟩ := mem_pts.1 hd
  exact ⟨mem_pts.2 ⟨D, (mem_right.1 hD).1, h⟩, (mem_right.1 hD).2 d h⟩

theorem six_left (h : SixCups cup Q F) : SixCups cup Q (left F H) := h.mono (filter_subset _ _)

theorem six_right (h : SixCups cup Q F) : SixCups cup Q (right F H) := h.mono (filter_subset _ _)

/-! ### Ranks -/

variable [∀ a b c, Decidable (cup a b c)]

/-- Incoming cup ranks along a 6-cup. -/
theorem rk_six (hr : FourPointRule cup) {r : Fin 6 → P} (h : SixIn cup G r) (hQ : pts G ⊆ Q) :
    4 ≤ rk cup Q (r 3) (r 4) ∧ 5 ≤ rk cup Q (r 4) (r 5) := by
  have m : ∀ i, r i ∈ Q := fun i => hQ (h.live i)
  have l : ∀ {i j : Fin 6}, i < j → r i < r j := fun hij => h.mono hij
  have h1 := one_le_rk (c := cup) (m 0) (m 1) (l (by decide))
  have h2 := rk_step hr (m 0) (m 1) (m 2) (l (by decide)) (l (by decide)) (h.isCup 0 1 2 (by decide) (by decide))
  have h3 := rk_step hr (m 1) (m 2) (m 3) (l (by decide)) (l (by decide)) (h.isCup 1 2 3 (by decide) (by decide))
  have h4 := rk_step hr (m 2) (m 3) (m 4) (l (by decide)) (l (by decide)) (h.isCup 2 3 4 (by decide) (by decide))
  have h5 := rk_step hr (m 3) (m 4) (m 5) (l (by decide)) (l (by decide)) (h.isCup 3 4 5 (by decide) (by decide))
  omega

/-- Outgoing cup ranks along a 6-cup. -/
theorem rkO_six (hr : FourPointRule cup) {r : Fin 6 → P} (h : SixIn cup G r) (hQ : pts G ⊆ Q) :
    4 ≤ rkO cup Q (r 1) (r 2) ∧ 5 ≤ rkO cup Q (r 0) (r 1) := by
  have m : ∀ i, r i ∈ Q := fun i => hQ (h.live i)
  have l : ∀ {i j : Fin 6}, i < j → r i < r j := fun hij => h.mono hij
  have h1 := one_le_rkO (cup := cup) (m 4) (m 5) (l (by decide))
  have h2 := rkO_step hr (m 3) (m 4) (m 5) (l (by decide)) (l (by decide)) (h.isCup 3 4 5 (by decide) (by decide))
  have h3 := rkO_step hr (m 2) (m 3) (m 4) (l (by decide)) (l (by decide)) (h.isCup 2 3 4 (by decide) (by decide))
  have h4 := rkO_step hr (m 1) (m 2) (m 3) (l (by decide)) (l (by decide)) (h.isCup 1 2 3 (by decide) (by decide))
  have h5 := rkO_step hr (m 0) (m 1) (m 2) (l (by decide)) (l (by decide)) (h.isCup 0 1 2 (by decide) (by decide))
  omega

/-- An edge that starts a 5-cap: every turn into it is positive. -/
theorem turn_into (B : Ban cup Q) {x p e : P} (h : 4 ≤ rkE cup Q p e) (hx : x ∈ Q) (hxp : x < p) : cup x p e := by
  by_contra hc
  obtain ⟨hp, he, hpe⟩ := rkE_mem (cup := cup) (Q := Q) (x := p) (y := e) (by omega)
  have h1 := rkD_step B.rule hx hp he hxp hpe hc
  have h2 := one_le_rk (c := neg cup) hx hp hxp
  have := B.caps p e
  omega

/-- An edge that ends a 5-cap: every turn out of it is positive. -/
theorem turn_out (B : Ban cup Q) {a b t : P} (h : 4 ≤ rk (neg cup) Q a b) (ht : t ∈ Q) (hbt : b < t) : cup a b t := by
  by_contra hc
  obtain ⟨ha, hb, hab⟩ := rk_mem (c := neg cup) (Q := Q) (x := a) (y := b) (by omega)
  have h1 := rkE_step B.rule ha hb ht hab hbt hc
  have h2 := one_le_rkE (cup := cup) hb ht hbt
  have := B.caps a b
  omega

/-- A 6-cup with last edge `x, y`. -/
theorem arc_of_rk (B : Ban cup Q) {x y : P} (h : 5 ≤ rk cup Q x y) : ∃ D s, Arc cup Q D s y ∧ s ≤ x := by
  obtain ⟨A, hA, hc, hn, hT⟩ := rk_spec (c := cup) (Q := Q) (x := x) (y := y) (by omega)
  have := rkI_le B x y
  obtain ⟨s, hs, hs'⟩ := exists_first ⟨x, hT.1⟩
  exact ⟨A, s, ⟨hA, hc, by omega, hs, hs', hT.2.1, hT.le⟩, hs' x hT.1⟩

/-- A 6-cup with first edge `x, y`. -/
theorem arc_of_rkO (B : Ban cup Q) {x y : P} (h : 5 ≤ rkO cup Q x y) : ∃ D s, Arc cup Q D x s ∧ y ≤ s := by
  obtain ⟨D, s, h1, h2⟩ := arc_of_rk (P := Pᵒᵈ) (cup := rev cup) B.dual h
  exact ⟨D, s, ⟨h1.subset, isCup_rev.1 h1.isCup, h1.card, h1.mem_end, h1.le_end, h1.mem_start, h1.start_le⟩, h2⟩

/-- **The edge fact.** If a 5-cup ends with `i, j` and a 6-cup starts after `j`, then `W(i,j) ≥ 3`. -/
theorem edge_fact (B : Ban cup Q) {i j : P} (h : 4 ≤ rk cup Q i j) {s : Fin 6 → P} (hs : SixIn cup G s)
    (hQ : pts G ⊆ Q) (hj : j < s 0) : 3 ≤ rkE cup Q i j := by
  obtain ⟨hi, hjQ, hij⟩ := rk_mem (c := cup) (Q := Q) (x := i) (y := j) (by omega)
  have m : ∀ i, s i ∈ Q := fun i => hQ (hs.live i)
  have h01 : s 0 < s 1 := hs.mono (by decide)
  have h12 : s 1 < s 2 := hs.mono (by decide)
  obtain ⟨o1, o2⟩ := rkO_six B.rule hs hQ
  have n1 : ¬ cup j (s 0) (s 1) := st_neg B o2 hjQ hj
  have w1 := rkE_step B.rule hjQ (m 0) (m 1) hj h01 n1
  have w0 := one_le_rkE (cup := cup) (m 0) (m 1) h01
  by_cases c : cup i j (s 0)
  · have e1 := rk_step B.rule hi hjQ (m 0) hij hj c
    have hj1 := hj.trans h01
    have n2 : ¬ cup i j (s 1) := fun c2 => by
      have e2 := rk_step B.rule hi hjQ (m 1) hij hj1 c2
      obtain ⟨D, x, hD, hx⟩ := arc_of_rk B (x := j) (y := s 1) (by omega)
      have hx0 := hx.trans_lt hj
      exact st_neg B o2 (hD.subset hD.mem_start) hx0 (hD.chord B (m 0) hx0 h01)
    have n3 : ¬ cup j (s 1) (s 2) := fun c3 => by
      have e2 := rkO_step B.rule hjQ (m 1) (m 2) hj1 h12 c3
      obtain ⟨D, v, hD, hv⟩ := arc_of_rkO B (x := j) (y := s 1) (by omega)
      have h0v := h01.trans_le hv
      exact en_neg B (e := j) (p := s 0) (by omega) (hD.subset hD.mem_end) h0v (hD.chord B (m 0) hj h0v)
    have w2 := rkE_step B.rule hjQ (m 1) (m 2) hj1 h12 n3
    have w3 := one_le_rkE (cup := cup) (m 1) (m 2) h12
    have w4 := rkE_step B.rule hi hjQ (m 1) hij hj1 n2
    omega
  · have w2 := rkE_step B.rule hi hjQ (m 0) hij hj c
    omega

/-- A start with first digit 3: "the edge a,b ends a five-cap". -/
theorem high_edge (B : Ban cup Q) {x b : P} (h : hgt cup Q x = 3) (h5 : 5 ≤ rkO cup Q x b) :
    4 ≤ rk (neg cup) Q x b := by
  obtain ⟨hx, hb, hxb⟩ := rkO_mem (cup := cup) (Q := Q) (x := x) (y := b) (by omega)
  obtain ⟨u, hu, he⟩ := hgt_spec (c := cup) (Q := Q) (x := x) (by omega)
  have hux := (rk_mem (c := neg cup) (Q := Q) (x := u) (y := x) (by omega)).2.2
  have := rkD_step B.rule hu hx hb hux hxb (st_neg B h5 hu hux)
  omega

/-! ### The split -/

variable (A : Ambient cup Q) (C : Corner cup Q F H)

include A C

/-- "If y,u begin a right path then p,e,H,y,u is a five-cap": from any live point `d` before `H` a 4-cap starts with `d, H`. -/
theorem three_le_H {d : P} (hd : d ∈ pts F) (hdH : d < H) : 3 ≤ rkE cup Q d H := by
  have hF := pts_sub C.six
  obtain ⟨D, hD⟩ := C.right_ne
  obtain ⟨s, hs, _⟩ := exists_sixIn (six_right C.six) hD
  have hQ : pts (right F H) ⊆ Q := pts_sub (six_right C.six)
  have hr := A.ban.rule
  have h01 : s 0 < s 1 := hs.mono (by decide)
  obtain ⟨g1, g2⟩ := right_pts (hs.live 0)
  have h1 := rkE_step hr (hF C.live) (hQ (hs.live 0)) (hQ (hs.live 1)) g2 h01
    (st_neg A.ban (rkO_six hr hs hQ).2 (hF C.live) g2)
  have h2 := rkE_step hr (hF hd) (hF C.live) (hF g1) hdH g2 (C.corner d hd _ g1 hdH g2)
  have h3 := one_le_rkE (cup := cup) (hQ (hs.live 0)) (hQ (hs.live 1)) h01
  omega

/-- An edge `p, e` with a negative turn to `H` starts a 5-cap. -/
theorem four_le_of_turn {p e : P} (hp : p ∈ Q) (he : e ∈ pts F) (hpe : p < e) (heH : e < H) (hc : ¬ cup p e H) :
    4 ≤ rkE cup Q p e := by
  have hF := pts_sub C.six
  have h1 := three_le_H A C he heH
  have h2 := rkE_step A.ban.rule hp (hF he) (hF C.live) hpe heH hc
  omega

variable {r r' : Fin 6 → P} (h : SixIn cup (left F H) r) (h' : SixIn cup (left F H) r')

omit A in
theorem left_mem (h : SixIn cup (left F H) r) (i : Fin 6) : r i ∈ pts F ∧ r i < H ∧ r i ∈ Q :=
  ⟨(left_pts (h.live i)).1, (left_pts (h.live i)).2, pts_sub C.six (left_pts (h.live i)).1⟩

include h

/-- The last edge of a strict left 6-cup turns down to `H`. -/
theorem last_turn : ¬ cup (r 4) (r 5) H :=
  en_neg A.ban (rk_six A.ban.rule h (pts_sub (six_left C.six))).2 (pts_sub C.six C.live) (left_mem C h 5).2.1

/-- "All [x,p,e] are positive for x<p." -/
theorem into_last {x : P} (hx : x ∈ Q) (hxp : x < r 4) : cup x (r 4) (r 5) :=
  turn_into A.ban (four_le_of_turn A C (left_mem C h 4).2.2 (left_mem C h 5).1 (h.mono (by decide))
    (left_mem C h 5).2.1 (last_turn A C h)) hx hxp

/-- "Also [e,i,H] is positive whenever e<i<H is live, or p,e,i,H,y,u would be a six-cap." -/
theorem end_turn {i : P} (hi : i ∈ pts F) (h1 : r 5 < i) (h2 : i < H) : cup (r 5) i H := by
  by_contra hc
  have h3 := four_le_of_turn A C (left_mem C h 5).2.2 hi h1 h2 hc
  have h4 : ¬ cup (r 4) (r 5) i := en_neg A.ban (rk_six A.ban.rule h (pts_sub (six_left C.six))).2 (pts_sub C.six hi) h1
  have h5 := rkE_step A.ban.rule (left_mem C h 4).2.2 (left_mem C h 5).2.2 (pts_sub C.six hi) (h.mono (by decide)) h1 h4
  have := rkE_le A.ban (r 4) (r 5)
  omega

include h'

/-- "... and cannot be any end, since no six-cup end can start a five-cap." -/
theorem pen_ne_end : r 4 ≠ r' 5 := by
  intro e
  have h1 : r 4 < r 5 := h.mono (by decide)
  have h2 : r' 4 < r' 5 := h'.mono (by decide)
  have h3 := into_last A C h (left_mem C h' 4).2.2 (by rw [e]; exact h2)
  rw [e] at h1 h3
  exact en_neg A.ban (rk_six A.ban.rule h' (pts_sub (six_left C.six))).2 (left_mem C h 5).2.2 h1 h3

/-- "For penultimates p<p′ the turn [p,p′,H] is positive." -/
theorem pen_turn (hlt : r 4 < r' 4) : cup (r 4) (r' 4) H := by
  by_contra hc
  have h1 := four_le_of_turn A C (left_mem C h 4).2.2 (left_mem C h' 4).1 hlt (left_mem C h' 4).2.1 hc
  have h34 : r 3 < r 4 := h.mono (by decide)
  have h2 := turn_into A.ban h1 (left_mem C h 3).2.2 h34
  have h3 := rk_step A.ban.rule (left_mem C h 3).2.2 (left_mem C h 4).2.2 (left_mem C h' 4).2.2 h34 hlt h2
  have h4 := (rk_six A.ban.rule h (pts_sub (six_left C.six))).1
  exact en_neg A.ban (e := r 4) (p := r' 4) (by omega) (left_mem C h' 5).2.2 (h'.mono (by decide))
    (into_last A C h' (left_mem C h 4).2.2 hlt)

omit h'

/-- The edge fact at the edge `z, p` of a strict left 6-cup. -/
theorem pen_edge : 3 ≤ rkE cup Q (r 3) (r 4) := by
  obtain ⟨D, hD⟩ := C.right_ne
  obtain ⟨s, hs, _⟩ := exists_sixIn (six_right C.six) hD
  exact edge_fact A.ban (rk_six A.ban.rule h (pts_sub (six_left C.six))).1 hs (pts_sub (six_right C.six))
    ((left_mem C h 4).2.1.trans (right_pts (hs.live 0)).2)

omit h

/-- "In particular every strict left end has first digit 3 in R." -/
theorem end_high {e : P} (he : e ∈ ends (left F H)) : (labR cup Q e).1 = 3 := by
  obtain ⟨r, h, rfl⟩ := exists_sixIn_end (six_left C.six) he
  have h1 := three_le_H A C (left_mem C h 5).1 (left_mem C h 5).2.1
  have h2 : rkE cup Q (r 5) H ≤ (labR cup Q (r 5)).1 :=
    le_hgt (P := Pᵒᵈ) (c := rev cup) (x := r 5) (pts_sub C.six C.live)
  have h3 : (labR cup Q (r 5)).1 ≤ 3 := IsSt.hgt_le (P := Pᵒᵈ) (cup := rev cup) A.ban.dual
    ⟨r 4, (rk_six A.ban.rule h (pts_sub (six_left C.six))).2⟩
  omega

omit A C

/-! ### Convex 7-gons from a few triples -/

omit [∀ a b c, Decidable (cup a b c)] in
theorem chain4 {c : P → P → P → Prop} (hr : FourPointRule c) {x y z w : P} (hx : x ∈ Q) (hy : y ∈ Q) (hz : z ∈ Q)
    (hw : w ∈ Q) (xy : x < y) (yz : y < z) (zw : z < w) (h1 : c x y z) (h2 : c y z w) :
    ∃ D ⊆ Q, IsCup c D ∧ #D = 4 ∧ x ∈ D ∧ Tail D z w ∧ ∀ v ∈ D, x ≤ v := by
  obtain ⟨d1, n1, t1⟩ := (tail_pair xy).extend hr isCup_pair yz h1
  obtain ⟨d2, n2, t2⟩ := t1.extend hr d1 zw h2
  refine ⟨_, ?_, d2, by rw [n2, n1, card_pair xy.ne], by simp, t2, fun v hv => ?_⟩
  · exact insert_subset hw (insert_subset hz (insert_subset hx (singleton_subset_iff.2 hy)))
  · simp only [mem_insert, mem_singleton] at hv
    rcases hv with rfl | rfl | rfl | rfl
    exacts [(xy.trans (yz.trans zw)).le, (xy.trans yz).le, le_rfl, xy.le]

omit [∀ a b c, Decidable (cup a b c)] in
theorem chain5 {c : P → P → P → Prop} (hr : FourPointRule c) {x y z w u : P} (hx : x ∈ Q) (hy : y ∈ Q) (hz : z ∈ Q)
    (hw : w ∈ Q) (hu : u ∈ Q) (xy : x < y) (yz : y < z) (zw : z < w) (wu : w < u) (h1 : c x y z) (h2 : c y z w)
    (h3 : c z w u) : ∃ D ⊆ Q, IsCup c D ∧ #D = 5 ∧ x ∈ D ∧ Tail D w u ∧ ∀ v ∈ D, x ≤ v := by
  obtain ⟨D, hD, d, n, m, t, l⟩ := chain4 hr hx hy hz hw xy yz zw h1 h2
  obtain ⟨d', n', t'⟩ := t.extend hr d wu h3
  refine ⟨_, insert_subset hu hD, d', by rw [n', n], mem_insert_of_mem m, t', fun v hv => ?_⟩
  rcases mem_insert.1 hv with rfl | hv
  · exact (xy.trans (yz.trans (zw.trans wu))).le
  · exact l v hv

omit [∀ a b c, Decidable (cup a b c)] in
/-- A 5-cup and a 4-cap with common ends. -/
theorem cup5_cap4 (A : Ambient cup Q) {a b c d e x y : P} (ha : a ∈ Q) (hb : b ∈ Q) (hc : c ∈ Q) (hd : d ∈ Q)
    (he : e ∈ Q) (hx : x ∈ Q) (hy : y ∈ Q) (ab : a < b) (bc : b < c) (cd : c < d) (de : d < e) (ax : a < x) (xy : x < y)
    (ye : y < e) (h1 : cup a b c) (h2 : cup b c d) (h3 : cup c d e) (g1 : ¬ cup a x y) (g2 : ¬ cup x y e) : False := by
  obtain ⟨D, hD, d1, n1, m1, t1, l1⟩ := chain5 A.rule ha hb hc hd he ab bc cd de h1 h2 h3
  obtain ⟨E, hE, d2, n2, m2, t2, l2⟩ := chain4 (neg_rule A.rule) ha hx hy he ax xy ye g1 g2
  have := A.noGon D hD E hE d1 (isCap_of_isCup_neg d2) a e (ax.trans (xy.trans ye)) m1 t1.2.1 m2 t2.2.1
    (fun v hv => ⟨l1 v hv, t1.le v hv⟩) fun v hv => ⟨l2 v hv, t2.le v hv⟩
  omega

omit [∀ a b c, Decidable (cup a b c)] in
/-- A 4-cup and a 5-cap with common ends. -/
theorem cup4_cap5 (A : Ambient cup Q) {a b c e x y w : P} (ha : a ∈ Q) (hb : b ∈ Q) (hc : c ∈ Q) (he : e ∈ Q)
    (hx : x ∈ Q) (hy : y ∈ Q) (hw : w ∈ Q) (ab : a < b) (bc : b < c) (ce : c < e) (ax : a < x) (xy : x < y) (yw : y < w)
    (we : w < e) (h1 : cup a b c) (h2 : cup b c e) (g1 : ¬ cup a x y) (g2 : ¬ cup x y w) (g3 : ¬ cup y w e) : False := by
  obtain ⟨D, hD, d1, n1, m1, t1, l1⟩ := chain4 A.rule ha hb hc he ab bc ce h1 h2
  obtain ⟨E, hE, d2, n2, m2, t2, l2⟩ := chain5 (neg_rule A.rule) ha hx hy hw he ax xy yw we g1 g2 g3
  have := A.noGon D hD E hE d1 (isCap_of_isCup_neg d2) a e (ab.trans (bc.trans ce)) m1 t1.2.1 m2 t2.2.1
    (fun v hv => ⟨l1 v hv, t1.le v hv⟩) fun v hv => ⟨l2 v hv, t2.le v hv⟩
  omega

/-! ### The lemma behind flag f -/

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

end Side

variable [∀ a b c, Decidable (cup a b c)]

/-- **The facts about the strict left side of a genuine split.** For the right side apply it to `A.dual`, `C.dual`. -/
theorem Corner.sideFacts (A : Ambient cup Q) (C : Corner cup Q F H) : SideFacts cup Q F H where
  end_high := fun _ he => Side.end_high A C he
  end_turn := fun _ he _ hi h1 h2 => by
    obtain ⟨r, h, rfl⟩ := Side.exists_sixIn_end (Side.six_left C.six) he
    exact Side.end_turn A C h hi h1 h2
  no_fan := fun _ hS hS' _ hu _ ha _ hb _ hc h1 h2 h3 h4 c1 c2 h =>
    Side.no_fan A C hS hS' hu ha hb hc h1 h2 h3 h4 c1 c2 h.1 h.2

/-- The same for the strict right side. -/
theorem Corner.sideFacts_right (A : Ambient cup Q) (C : Corner cup Q F H) :
    SideFacts (P := Pᵒᵈ) (rev cup) Q F H :=
  Corner.sideFacts (P := Pᵒᵈ) A.dual (Corner.dual C)

end Heptagon.Cover22
