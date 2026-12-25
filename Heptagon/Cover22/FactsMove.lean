/-
Copyright (c) 2026 Wilhelm Klopp. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AI systems (Claude, by Anthropic), directed by Wilhelm Klopp
-/
module

public import Heptagon.Cover22.FactsEdge

/-!
# Clause groups `fixed`, `repeated` and `pairpay`: the facts at the moves a, b, c

After "Twenty-two points meet every six-cup, and an upper bound for the convex heptagon problem" (hexagonmath.org/2612.07752).

`x, y` are starts and `q, p` ends of 6-cups with `L(x) = L(y)` and `R(q) = R(p)`. Names may coincide where nothing else is said.
-/

set_option linter.unusedSectionVars false

@[expose] public section

open Finset

namespace Heptagon.Cover22

open FourCap

variable {P : Type*} [LinearOrder P] {cup : P → P → P → Prop} [∀ a b c, Decidable (cup a b c)] {Q : Finset P}

/-! ### Six points in order that form a cup -/

variable (cup Q) in
/-- Six points of `Q` in order, all triples cups (`impose`, `mid`, `zz`, `ff`). -/
structure Six (r : Fin 6 → P) : Prop where
  mem : ∀ i, r i ∈ Q
  mono : StrictMono r
  turn : ∀ i j k, i < j → j < k → cup (r i) (r j) (r k)

theorem Six.dual {r : Fin 6 → P} (h : Six cup Q r) :
    Six (P := Pᵒᵈ) (rev cup) Q (fun i => OrderDual.toDual (r i.rev)) where
  mem _ := h.mem _
  mono _ _ hij := h.mono (Fin.rev_lt_rev.2 hij)
  turn _ _ _ hij hjk := h.turn _ _ _ (Fin.rev_lt_rev.2 hjk) (Fin.rev_lt_rev.2 hij)

omit [∀ a b c, Decidable (cup a b c)] in
theorem Six.sgn {r : Fin 6 → P} (h : Six cup Q r) {i j k : Fin 6} (hij : i < j) (hjk : j < k) :
    sgn cup (r i) (r j) (r k) :=
  (sg_iff (h.mono hij) (h.mono hjk)).2 (h.turn _ _ _ hij hjk)

omit [∀ a b c, Decidable (cup a b c)] in
theorem Six.arc {r : Fin 6 → P} (h : Six cup Q r) : Arc cup Q (univ.image r) (r 0) (r 5) where
  subset a ha := by
    obtain ⟨i, _, rfl⟩ := mem_image.1 ha
    exact h.mem i
  isCup a ha b hb c hc hab hbc := by
    obtain ⟨i, _, rfl⟩ := mem_image.1 ha
    obtain ⟨j, _, rfl⟩ := mem_image.1 hb
    obtain ⟨k, _, rfl⟩ := mem_image.1 hc
    exact h.turn i j k (h.mono.lt_iff_lt.1 hab) (h.mono.lt_iff_lt.1 hbc)
  card := by rw [card_image_of_injective _ h.mono.injective]; simp
  mem_start := mem_image_of_mem _ (mem_univ _)
  start_le a ha := by
    obtain ⟨i, _, rfl⟩ := mem_image.1 ha
    exact h.mono.monotone (Fin.zero_le i)
  mem_end := mem_image_of_mem _ (mem_univ _)
  le_end a ha := by
    obtain ⟨i, _, rfl⟩ := mem_image.1 ha
    exact h.mono.monotone (Fin.le_last i)

/-- The cup ranks along a 6-cup. -/
theorem Six.rk (hr : FourPointRule cup) {r : Fin 6 → P} (h : Six cup Q r) :
    1 ≤ rk cup Q (r 0) (r 1) ∧ 2 ≤ rk cup Q (r 1) (r 2) ∧ 3 ≤ rk cup Q (r 2) (r 3) ∧
    4 ≤ rk cup Q (r 3) (r 4) ∧ 5 ≤ rk cup Q (r 4) (r 5) := by
  have m1 := one_le_rk (c := cup) (h.mem 0) (h.mem 1) (h.mono (by decide))
  have m2 := rk_step hr (h.mem 0) (h.mem 1) (h.mem 2) (h.mono (by decide)) (h.mono (by decide))
    (h.turn 0 1 2 (by decide) (by decide))
  have m3 := rk_step hr (h.mem 1) (h.mem 2) (h.mem 3) (h.mono (by decide)) (h.mono (by decide))
    (h.turn 1 2 3 (by decide) (by decide))
  have m4 := rk_step hr (h.mem 2) (h.mem 3) (h.mem 4) (h.mono (by decide)) (h.mono (by decide))
    (h.turn 2 3 4 (by decide) (by decide))
  have m5 := rk_step hr (h.mem 3) (h.mem 4) (h.mem 5) (h.mono (by decide)) (h.mono (by decide))
    (h.turn 3 4 5 (by decide) (by decide))
  omega

theorem Six.rkO (hr : FourPointRule cup) {r : Fin 6 → P} (h : Six cup Q r) :
    5 ≤ rkO cup Q (r 0) (r 1) ∧ 4 ≤ rkO cup Q (r 1) (r 2) ∧ 3 ≤ rkO cup Q (r 2) (r 3) ∧
    2 ≤ rkO cup Q (r 3) (r 4) ∧ 1 ≤ rkO cup Q (r 4) (r 5) := by
  have := Six.rk (P := Pᵒᵈ) (cup := rev cup) hr.dual h.dual
  exact ⟨this.2.2.2.2, this.2.2.2.1, this.2.2.1, this.2.1, this.1⟩

theorem Six.isSt (hr : FourPointRule cup) {r : Fin 6 → P} (h : Six cup Q r) : IsSt cup Q (r 0) :=
  ⟨_, (h.rkO hr).1⟩

theorem Six.isEn (hr : FourPointRule cup) {r : Fin 6 → P} (h : Six cup Q r) : IsEn cup Q (r 5) :=
  ⟨_, (h.rk hr).2.2.2.2⟩

omit [∀ a b c, Decidable (cup a b c)] in
/-- Every 6-cup can be listed in order. -/
theorem _root_.Heptagon.Arc.six {D : Finset P} {x p : P} (h : Arc cup Q D x p) :
    ∃ r : Fin 6 → P, Six cup Q r ∧ r 0 = x ∧ r 5 = p ∧ ∀ i, r i ∈ D := by
  have hm : ∀ i, D.orderEmbOfFin h.card i ∈ D := fun i => D.orderEmbOfFin_mem h.card i
  refine ⟨D.orderEmbOfFin h.card, ⟨fun i => h.subset (hm i), (D.orderEmbOfFin h.card).strictMono,
    fun i j k hij hjk => h.isCup _ (hm i) _ (hm j) _ (hm k) ((D.orderEmbOfFin h.card).strictMono hij)
      ((D.orderEmbOfFin h.card).strictMono hjk)⟩, ?_, ?_, hm⟩
  · have hx : x ∈ Set.range (D.orderEmbOfFin h.card) := by rw [range_orderEmbOfFin]; exact h.mem_start
    obtain ⟨i, hi⟩ := hx
    refine le_antisymm ?_ (h.start_le _ (hm 0))
    exact ((D.orderEmbOfFin h.card).monotone (Fin.zero_le i)).trans hi.le
  · have hx : p ∈ Set.range (D.orderEmbOfFin h.card) := by rw [range_orderEmbOfFin]; exact h.mem_end
    obtain ⟨i, hi⟩ := hx
    refine le_antisymm (h.le_end _ (hm 5)) ?_
    exact hi.ge.trans ((D.orderEmbOfFin h.card).monotone (Fin.le_last i))

/-! ### Labels of a repeated pair -/

/-- `repeated`: two starts with the same label. The second digit is positive, the later one ends a 4-cup. -/
theorem repeated_st (B : Ban cup Q) {x y : P} (hx : x ∈ Q) (hy : y ∈ Q) (hxy : x < y)
    (hL : lab cup Q x = lab cup Q y) : 3 ≤ rk cup Q x y ∧ 1 ≤ sec cup Q x :=
  ⟨three_le_rk_of_lab B.rule hx hy hxy hL, one_le_sec_of_lab_eq B hx hy hxy.ne hL⟩

theorem repeated_en (B : Ban cup Q) {q p : P} (hq : q ∈ Q) (hp : p ∈ Q) (hqp : q < p)
    (hR : labR cup Q q = labR cup Q p) : 3 ≤ rkO cup Q q p ∧ 1 ≤ (labR cup Q q).2 :=
  ⟨three_le_rkO_of_labR B.rule hq hp hqp hR,
    one_le_sec_of_lab_eq (P := Pᵒᵈ) (cup := rev cup) B.dual hq hp hqp.ne hR⟩

/-- **Moves b, c** (`repeated` with five selectors). `q` is an end before the start `y`; `x < y` has the label of
`y`. The label is one of 21, 22, 31, 32, 33. -/
theorem move_bc_st (B : Ban cup Q) {x q y : P} (hq : IsEn cup Q q) (hy : IsSt cup Q y) (hx : x ∈ Q)
    (hqy : q < y) (hxy : x < y) (hL : lab cup Q x = lab cup Q y) :
    lab cup Q x ∈ [(2, 1), (2, 2), (3, 1), (3, 2), (3, 3)] := by
  have h1 := (repeated_st B hx hy.mem hxy hL).2
  have h2 := hy.hgt_le B
  have h3 := sec_le_hgt (c := cup) (Q := Q) (x := x)
  have h4 := hq.two_le B hy.mem hqy
  have h5 := le_hgt (c := cup) (Q := Q) (x := y) hq.mem
  have h6 : hgt cup Q x = hgt cup Q y := congrArg Prod.fst hL
  simp only [lab, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false]
  omega

theorem move_bc_en (B : Ban cup Q) {q y p : P} (hq : IsEn cup Q q) (hy : IsSt cup Q y) (hp : p ∈ Q)
    (hqy : q < y) (hqp : q < p) (hR : labR cup Q q = labR cup Q p) :
    labR cup Q p ∈ [(2, 1), (2, 2), (3, 1), (3, 2), (3, 3)] :=
  move_bc_st (P := Pᵒᵈ) (cup := rev cup) B.dual (x := p) (q := y) (y := q) hy hq hp hqy hqp hR.symm

/-! ### Move a -/

/-- **Move a, order**: `x < q < y < p`. -/
theorem move_a_lt (B : Ban cup Q) {x q y p : P} (hx : x ∈ Q) (hq : q ∈ Q) (hy : y ∈ Q) (hp : p ∈ Q)
    (hxy : x < y) (hqp : q < p) (c1 : cup x q p) (c2 : cup x y p)
    (h1 : 3 ≤ rk cup Q x y) (h2 : 3 ≤ rkO cup Q q p) : q < y :=
  not_le.1 fun hle => B.no_missed hx hy hq hp hxy hle hqp c2 c1 h1 h2

/-- **Move a.** All facts that `fixed` and `repeated` use: the two turns, the four ranks, the labels 22, 32, 33. -/
theorem move_a (B : Ban cup Q) {x q y p : P} (hq : IsEn cup Q q) (hy : IsSt cup Q y) (hx : x ∈ Q) (hp : p ∈ Q)
    (hxq : x < q) (hxy : x < y) (hqp : q < p) (hyp : y < p) (c1 : cup x q p) (c2 : cup x y p)
    (hL : lab cup Q x = lab cup Q y) (hR : labR cup Q q = labR cup Q p) :
    q < y ∧ sgn cup x q y ∧ sgn cup q y p ∧ 3 ≤ rk (neg cup) Q x q ∧ 3 ≤ rkE cup Q y p ∧
    4 ≤ rkO cup Q x q ∧ 4 ≤ rk cup Q y p ∧ 3 ≤ rk cup Q x y ∧ 3 ≤ rkO cup Q q p ∧
    lab cup Q x ∈ [(2, 2), (3, 2), (3, 3)] ∧ labR cup Q p ∈ [(2, 2), (3, 2), (3, 3)] := by
  have hr := B.rule
  have h1 := three_le_rk_of_lab hr hx hy.mem hxy hL
  have h2 := three_le_rkO_of_labR hr hq.mem hp hqp hR
  have hqy := move_a_lt B hx hq.mem hy.mem hp hxy hqp c1 c2 h1 h2
  have g1 := rk_step hr hx hy.mem hp hxy hyp c2
  have g2 := rkO_step hr hx hq.mem hp hxq hqp c1
  have t1 : cup x q y := by
    by_contra h
    have h3 := rk_mono' hr hx hq.mem hxq hqy h
    have h4 := rk_step hr hx hq.mem hp hxq hqp c1
    have := B.cups q p
    omega
  have t2 : cup q y p := by
    by_contra h
    have h3 := rkO_mono' hr hy.mem hp hqy hyp h
    have := B.cups y p
    omega
  have f1 := B.fail_left hx hq.mem hy.mem hp hxq hqy hyp c1 h1 h2 (hq.two_le B hy.mem hqy)
    (congrArg Prod.snd hL)
  have f2 := B.dual.fail_left (P := Pᵒᵈ) (x := p) (z := y) (y := q) (p := x) hp hy.mem hq.mem hx
    hyp hqy hxq c2 h2 h1 (hy.two_le B hq.mem hqy) (congrArg Prod.snd hR).symm
  have f3 : 2 ≤ (labR cup Q p).2 ∧ (labR cup Q p).2 + 1 ≤ rkE cup Q y p := f2
  have l1 := hy.hgt_le B
  have l2 : hgt cup Q x = hgt cup Q y := congrArg Prod.fst hL
  have l3 := sec_le_hgt (c := cup) (Q := Q) (x := x)
  have m1 : (labR cup Q q).1 ≤ 3 := IsSt.hgt_le (P := Pᵒᵈ) (cup := rev cup) B.dual hq
  have m2 : (labR cup Q q).1 = (labR cup Q p).1 := congrArg Prod.fst hR
  have m3 : (labR cup Q p).2 ≤ (labR cup Q p).1 := sec_le_hgt (P := Pᵒᵈ) (c := rev cup) (Q := Q) (x := p)
  refine ⟨hqy, (sg_iff hxq hqy).2 t1, (sg_iff hqy hyp).2 t2, by omega, by omega, by omega, by omega, h1, h2, ?_, ?_⟩
  · simp only [lab, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false]
    omega
  · simp only [List.mem_cons, Prod.ext_iff, List.not_mem_nil, or_false]
    omega

/-! ### The pair at 33 (`pairpay`) -/

/-- If `x` has the label 33 then every end `q` with the label of `p` lies before every other live start `t`. So
only `x` starts live 6-cups that end at such a `q`, and deleting `x` and `p` removes the label of `p`. -/
theorem pair33 (B : Ban cup Q) {x q t p : P} (hx : x ∈ Q) (hq : q ∈ Q) (hp : p ∈ Q) (ht : IsSt cup Q t)
    (h33 : lab cup Q x = (3, 3)) (hxt : x < t) (hqp : q < p) (c1 : cup x q p) (c2 : cup x t p)
    (hR : labR cup Q q = labR cup Q p) : q < t := by
  have h1 := ht.hgt_le B
  have h2 := sec_le_hgt (c := cup) (Q := Q) (x := t)
  have h3 : hgt cup Q x = 3 := congrArg Prod.fst h33
  have h4 : sec cup Q x = 3 := congrArg Prod.snd h33
  exact move_a_lt B hx hq ht.mem hp hxt hqp c1 c2
    (three_le_rk B.rule hx ht.mem hxt (by omega) (by omega)) (three_le_rkO_of_labR B.rule hq hp hqp hR)

/-- The same if `p` has the label 33. -/
theorem pair33' (B : Ban cup Q) {x t y p : P} (hx : x ∈ Q) (hy : y ∈ Q) (hp : p ∈ Q) (ht : IsEn cup Q t)
    (h33 : labR cup Q p = (3, 3)) (htp : t < p) (hxy : x < y) (c1 : cup x y p) (c2 : cup x t p)
    (hL : lab cup Q x = lab cup Q y) : t < y :=
  pair33 (P := Pᵒᵈ) (cup := rev cup) B.dual (x := p) (q := y) (t := t) (p := x) hp hy hx ht h33 htp hxy c1 c2
    hL.symm

/-! ### Shared labels (`prefixfixed`) -/

/-- A shared label is 31, 32 or 33 if the first digit is 3. -/
theorem shared_mem (B : Ban cup Q) {x : P} (h : IsSt cup Q x) (hs : 1 ≤ sec cup Q x) (h3 : Cell cup Q x 1 3) :
    lab cup Q x ∈ [(3, 1), (3, 2), (3, 3)] := by
  have h1 := h.hgt_le B
  have h2 := (cell_one (by norm_num)).1 h3
  have h4 := sec_le_hgt (c := cup) (Q := Q) (x := x)
  simp only [lab, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false]
  omega

theorem shared_memR (B : Ban cup Q) {x : P} (h : IsEn cup Q x) (hs : 1 ≤ (labR cup Q x).2)
    (h3 : CellR cup Q x 1 3) : labR cup Q x ∈ [(3, 1), (3, 2), (3, 3)] :=
  shared_mem (P := Pᵒᵈ) (cup := rev cup) B.dual h hs h3

end Heptagon.Cover22
