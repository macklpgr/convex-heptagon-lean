/-
Copyright (c) 2026 Wilhelm Klopp. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AI systems (Claude, by Anthropic), directed by Wilhelm Klopp
-/
module

public import Heptagon.Peel

/-!
# Clause groups `order` (signs) and `ranks`

After "Twenty-two points meet every six-cup, and an upper bound for the convex heptagon problem" (hexagonmath.org/2612.07752).

Points of an ordered set with signs; they may coincide. `sgn cup a b c` is the program's sign of a triple: it does not depend on
the order of the arguments and is true if two of the points coincide. `rk cup Q`, `rk (neg cup) Q`, `rkO cup Q`, `rkE cup Q` are the program's
I, D, O, W. `IsSt cup Q x`: a 6-cup of `Q` starts at `x`; `IsEn cup Q p`: a 6-cup of `Q` ends at `p`.
-/

set_option linter.unusedSectionVars false

@[expose] public section

open Finset

namespace Heptagon.Cover22

open FourCap

variable {P : Type*} [LinearOrder P] {cup : P → P → P → Prop}

/-! ### The sign of a triple -/

/-- The sign of three points in any order, true if two of them coincide. -/
def sgn (cup : P → P → P → Prop) (a b c : P) : Prop := IsCup cup {a, b, c}

instance [∀ a b c, Decidable (cup a b c)] (a b c : P) : Decidable (sgn cup a b c) := by
  unfold sgn; infer_instance

theorem sg_swap (a b c : P) : sgn cup a b c ↔ sgn cup b a c := by
  unfold sgn; rw [insert_comm]

theorem sg_swap' (a b c : P) : sgn cup a b c ↔ sgn cup a c b := by
  unfold sgn; rw [pair_comm]

theorem sg_same (a c : P) : sgn cup a a c := by
  unfold sgn
  rw [insert_eq_of_mem (mem_insert_self a {c})]
  exact isCup_pair

theorem sg_same' (a c : P) : sgn cup a c c := by
  rw [sg_swap, sg_swap']
  exact sg_same c a

theorem sg_same'' (a c : P) : sgn cup a c a := (sg_swap' a a c).1 (sg_same a c)

/-- For three points in order it is the sign. -/
theorem sg_iff {a b c : P} (hab : a < b) (hbc : b < c) : sgn cup a b c ↔ cup a b c := by
  refine ⟨fun h => h a (by simp) b (by simp) c (by simp) hab hbc, fun h => ?_⟩
  intro x hx y hy z hz hxy hyz
  simp only [mem_insert, mem_singleton] at hx hy hz
  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;> rcases hz with rfl | rfl | rfl <;>
    first
      | exact h
      | exact absurd hxy (lt_irrefl _)
      | exact absurd hyz (lt_irrefl _)
      | exact absurd hxy (not_lt.2 (by order))

theorem sg_def {a b c : P} : sgn cup a b c ↔ ∀ x y z : P, (x = a ∨ x = b ∨ x = c) → (y = a ∨ y = b ∨ y = c) →
    (z = a ∨ z = b ∨ z = c) → x < y → y < z → cup x y z := by
  simp only [sgn, IsCup, mem_insert, mem_singleton]
  exact ⟨fun h x y z hx hy hz => h x hx y hy z hz, fun h x hx y hy z hz => h x y z hx hy hz⟩

/-- The sign read from right to left is the same. -/
theorem sg_rev {a b c : P} : sgn (P := Pᵒᵈ) (rev cup) a b c ↔ sgn cup a b c :=
  ((sg_def (P := Pᵒᵈ) (cup := rev cup)).trans
    ⟨fun h x y z hx hy hz hxy hyz => h z y x hz hy hx hyz hxy,
      fun h x y z hx hy hz hxy hyz => h z y x hz hy hx hyz hxy⟩).trans (sg_def (cup := cup)).symm

/-- Clause `eq[i][j] → s[i][k][l] → s[j][k][l]`. -/
theorem sg_congr {i j : P} (h : i = j) (k l : P) (hs : sgn cup i k l) : sgn cup j k l := h ▸ hs

/-! ### Rules for the ranks that `Labels.lean` does not state -/

variable [∀ a b c, Decidable (cup a b c)] {Q : Finset P}

theorem one_le_rkE {x y : P} (hx : x ∈ Q) (hy : y ∈ Q) (hxy : x < y) : 1 ≤ rkE cup Q x y :=
  one_le_rkO (cup := neg cup) hx hy hxy

theorem rkE_step (hr : FourPointRule cup) {x y z : P} (hx : x ∈ Q) (hy : y ∈ Q) (hz : z ∈ Q)
    (hxy : x < y) (hyz : y < z) (h : ¬ cup x y z) : rkE cup Q y z + 1 ≤ rkE cup Q x y :=
  rkO_step (cup := neg cup) (neg_rule hr) hx hy hz hxy hyz h

theorem rkD_step (hr : FourPointRule cup) {u x y : P} (hu : u ∈ Q) (hx : x ∈ Q) (hy : y ∈ Q)
    (hux : u < x) (hxy : x < y) (h : ¬ cup u x y) : rk (neg cup) Q u x + 1 ≤ rk (neg cup) Q x y :=
  rk_step (neg_rule hr) hu hx hy hux hxy h

theorem rkO_mem {x y : P} (h : 1 ≤ rkO cup Q x y) : x ∈ Q ∧ y ∈ Q ∧ x < y := by
  have := rk_mem (P := Pᵒᵈ) h
  exact ⟨this.2.1, this.1, this.2.2⟩

theorem rkE_mem {x y : P} (h : 1 ≤ rkE cup Q x y) : x ∈ Q ∧ y ∈ Q ∧ x < y :=
  rkO_mem (cup := neg cup) h

/-- If `x, z, p` is a cap, every cup that starts with `x, p` may start with `z, p`. -/
theorem rkO_mono' (hr : FourPointRule cup) {x z p : P} (hz : z ∈ Q) (hp : p ∈ Q) (hxz : x < z)
    (hzp : z < p) (h : ¬ cup x z p) : rkO cup Q x p ≤ rkO cup Q z p :=
  rk_mono' (P := Pᵒᵈ) (c := rev cup) (rev_rule hr) hp hz hzp hxz h

theorem rkE_mono (hr : FourPointRule cup) {x z p : P} (hx : x ∈ Q) (hp : p ∈ Q) (hxz : x < z)
    (hzp : z < p) (h : ¬ cup x z p) : rkE cup Q z p ≤ rkE cup Q x p :=
  rkO_mono (cup := neg cup) (neg_rule hr) hx hp hxz hzp h

theorem rkE_mono' (hr : FourPointRule cup) {x z p : P} (hz : z ∈ Q) (hp : p ∈ Q) (hxz : x < z)
    (hzp : z < p) (h : cup x z p) : rkE cup Q x p ≤ rkE cup Q z p :=
  rkO_mono' (cup := neg cup) (neg_rule hr) hz hp hxz hzp (not_not_intro h)

/-! ### Clause group `ranks`: thresholds -/

/-- Threshold 1 is the order literal. -/
theorem one_le_rk_iff {c : P → P → P → Prop} [∀ a b d, Decidable (c a b d)] {x y : P} (hx : x ∈ Q)
    (hy : y ∈ Q) : 1 ≤ rk c Q x y ↔ x < y :=
  ⟨fun h => (rk_mem h).2.2, one_le_rk hx hy⟩

theorem one_le_rkO_iff {x y : P} (hx : x ∈ Q) (hy : y ∈ Q) : 1 ≤ rkO cup Q x y ↔ x < y :=
  ⟨fun h => (rkO_mem h).2.2, one_le_rkO hx hy⟩

theorem one_le_rkE_iff {x y : P} (hx : x ∈ Q) (hy : y ∈ Q) : 1 ≤ rkE cup Q x y ↔ x < y :=
  one_le_rkO_iff (cup := neg cup) hx hy

/-- Threshold 6 (cups) and 5 (caps) are false. -/
theorem rkI_le (B : Ban cup Q) (x y : P) : rk cup Q x y ≤ 5 := by
  by_contra h
  obtain ⟨hx, hy, hxy⟩ := rk_mem (c := cup) (Q := Q) (x := x) (y := y) (by omega)
  have := one_le_rkO (cup := cup) hx hy hxy
  have := B.cups x y
  omega

theorem rkD_le (B : Ban cup Q) (x y : P) : rk (neg cup) Q x y ≤ 4 := by
  by_contra h
  obtain ⟨hx, hy, hxy⟩ := rk_mem (c := neg cup) (Q := Q) (x := x) (y := y) (by omega)
  have := one_le_rkE (cup := cup) hx hy hxy
  have := B.caps x y
  omega

theorem rkO_le (B : Ban cup Q) (x y : P) : rkO cup Q x y ≤ 5 := rkI_le (P := Pᵒᵈ) B.dual y x

theorem rkE_le (B : Ban cup Q) (x y : P) : rkE cup Q x y ≤ 4 := rkD_le (P := Pᵒᵈ) B.dual y x

/-- Clause `¬ I(i,j,c,r) ∨ ¬ O(i,j,c,cap+1-r)`, cups. -/
theorem ranks_sum_cup (B : Ban cup Q) {i j : P} {r : ℕ} (hr : r ≤ 6) (h1 : r ≤ rk cup Q i j)
    (h2 : 6 + 1 - r ≤ rkO cup Q i j) : False := by
  have := B.cups i j
  omega

/-- The same for caps. -/
theorem ranks_sum_cap (B : Ban cup Q) {i j : P} {r : ℕ} (hr : r ≤ 5) (h1 : r ≤ rk (neg cup) Q i j)
    (h2 : 5 + 1 - r ≤ rkE cup Q i j) : False := by
  have := B.caps i j
  omega

/-! ### The six rank clauses of a triple, for each colour

`p` is the literal the triple is of colour `c`: `sgn cup i j k` for cups, `¬ sgn cup i j k` for caps. -/

section Triple

variable (hr : FourPointRule cup) {i j k : P} (hi : i ∈ Q) (hj : j ∈ Q) (hk : k ∈ Q) {r : ℕ} (h1 : 1 ≤ r)

include hr hi hj hk h1

theorem ranks_cup1 (p : sgn cup i j k) (h : r ≤ rk cup Q i j) (hjk : j < k) : r + 1 ≤ rk cup Q j k := by
  have hij := (rk_mem (h1.trans h)).2.2
  have := rk_step hr hi hj hk hij hjk ((sg_iff hij hjk).1 p)
  omega

theorem ranks_cup2 (p : sgn cup i j k) (h : r ≤ rkO cup Q j k) (hij : i < j) : r + 1 ≤ rkO cup Q i j := by
  have hjk := (rkO_mem (h1.trans h)).2.2
  have := rkO_step hr hi hj hk hij hjk ((sg_iff hij hjk).1 p)
  omega

theorem ranks_cup3 (p : sgn cup i j k) (h : r ≤ rk cup Q i j) (hjk : j < k) : r ≤ rk cup Q i k := by
  have hij := (rk_mem (h1.trans h)).2.2
  exact h.trans (rk_mono hr hi hk hij hjk ((sg_iff hij hjk).1 p))

theorem ranks_cup4 (p : ¬ sgn cup i j k) (hij : i < j) (hjk : j < k) (h : r ≤ rk cup Q i k) :
    r ≤ rk cup Q i j :=
  h.trans (rk_mono' hr hi hj hij hjk (mt (sg_iff hij hjk).2 p))

theorem ranks_cup5 (p : sgn cup i j k) (h : r ≤ rkO cup Q j k) (hij : i < j) : r ≤ rkO cup Q i k := by
  have hjk := (rkO_mem (h1.trans h)).2.2
  exact h.trans (rkO_mono hr hi hk hij hjk ((sg_iff hij hjk).1 p))

theorem ranks_cup6 (p : ¬ sgn cup i j k) (hij : i < j) (hjk : j < k) (h : r ≤ rkO cup Q i k) :
    r ≤ rkO cup Q j k :=
  h.trans (rkO_mono' hr hj hk hij hjk (mt (sg_iff hij hjk).2 p))

theorem ranks_cap1 (p : ¬ sgn cup i j k) (h : r ≤ rk (neg cup) Q i j) (hjk : j < k) :
    r + 1 ≤ rk (neg cup) Q j k := by
  have hij := (rk_mem (h1.trans h)).2.2
  have := rkD_step hr hi hj hk hij hjk (mt (sg_iff hij hjk).2 p)
  omega

theorem ranks_cap2 (p : ¬ sgn cup i j k) (h : r ≤ rkE cup Q j k) (hij : i < j) : r + 1 ≤ rkE cup Q i j := by
  have hjk := (rkE_mem (h1.trans h)).2.2
  have := rkE_step hr hi hj hk hij hjk (mt (sg_iff hij hjk).2 p)
  omega

theorem ranks_cap3 (p : ¬ sgn cup i j k) (h : r ≤ rk (neg cup) Q i j) (hjk : j < k) :
    r ≤ rk (neg cup) Q i k := by
  have hij := (rk_mem (h1.trans h)).2.2
  exact h.trans (rk_mono (neg_rule hr) hi hk hij hjk (mt (sg_iff hij hjk).2 p))

theorem ranks_cap4 (p : sgn cup i j k) (hij : i < j) (hjk : j < k) (h : r ≤ rk (neg cup) Q i k) :
    r ≤ rk (neg cup) Q i j :=
  h.trans (rk_mono' (neg_rule hr) hi hj hij hjk (not_not_intro ((sg_iff hij hjk).1 p)))

theorem ranks_cap5 (p : ¬ sgn cup i j k) (h : r ≤ rkE cup Q j k) (hij : i < j) : r ≤ rkE cup Q i k := by
  have hjk := (rkE_mem (h1.trans h)).2.2
  exact h.trans (rkE_mono hr hi hk hij hjk (mt (sg_iff hij hjk).2 p))

theorem ranks_cap6 (p : sgn cup i j k) (hij : i < j) (hjk : j < k) (h : r ≤ rkE cup Q i k) :
    r ≤ rkE cup Q j k :=
  h.trans (rkE_mono' hr hj hk hij hjk ((sg_iff hij hjk).1 p))

end Triple

/-! ### Starts and ends of 6-cups -/

variable (cup Q) in
/-- Some 6-cup of `Q` starts at `x`. -/
def IsSt (x : P) : Prop := ∃ b, 5 ≤ rkO cup Q x b

variable (cup Q) in
/-- Some 6-cup of `Q` ends at `p`. -/
def IsEn (p : P) : Prop := ∃ e, 5 ≤ rk cup Q e p

theorem isSt_rev {x : P} : IsSt (P := Pᵒᵈ) (rev cup) Q x ↔ IsEn cup Q x := Iff.rfl

theorem isEn_rev {x : P} : IsEn (P := Pᵒᵈ) (rev cup) Q x ↔ IsSt cup Q x := Iff.rfl

theorem _root_.Heptagon.Arc.isSt {D : Finset P} {x p : P} (h : Arc cup Q D x p) : IsSt cup Q x := by
  obtain ⟨b, _, _, _, h5⟩ := h.exists_first_edge
  exact ⟨b, h5⟩

theorem _root_.Heptagon.Arc.isEn {D : Finset P} {x p : P} (h : Arc cup Q D x p) : IsEn cup Q p := by
  obtain ⟨b, _, _, _, h5⟩ := h.exists_last_edge
  exact ⟨b, h5⟩

theorem IsSt.mem {x : P} (h : IsSt cup Q x) : x ∈ Q := by
  obtain ⟨b, hb⟩ := h
  exact (rkO_mem (cup := cup) (Q := Q) (x := x) (y := b) (by omega)).1

theorem IsEn.mem {x : P} (h : IsEn cup Q x) : x ∈ Q := by
  obtain ⟨b, hb⟩ := h
  exact (rk_mem (c := cup) (Q := Q) (x := b) (y := x) (by omega)).2.1

/-- **Nonextension** at the end `p` of a 6-cup with last edge `e, p`. -/
theorem en_neg (B : Ban cup Q) {e p v : P} (h : 5 ≤ rk cup Q e p) (hv : v ∈ Q) (hpv : p < v) :
    ¬ cup e p v := fun hc => by
  obtain ⟨he, hp, hep⟩ := rk_mem (c := cup) (Q := Q) (x := e) (y := p) (by omega)
  have h1 := rk_step B.rule he hp hv hep hpv hc
  have := rkI_le B p v
  omega

/-- **Nonextension** at the start `x` of a 6-cup with first edge `x, b`. -/
theorem st_neg (B : Ban cup Q) {x b v : P} (h : 5 ≤ rkO cup Q x b) (hv : v ∈ Q) (hvx : v < x) :
    ¬ cup v x b :=
  en_neg (P := Pᵒᵈ) (cup := rev cup) B.dual h hv hvx

/-- A point `y` after the end `z` of a 6-cup: a 3-cap ends with `z, y`. -/
theorem IsEn.two_le (B : Ban cup Q) {z y : P} (h : IsEn cup Q z) (hy : y ∈ Q) (hzy : z < y) :
    2 ≤ rk (neg cup) Q z y := by
  obtain ⟨e, he⟩ := h
  obtain ⟨heQ, hz, hez⟩ := rk_mem (c := cup) (Q := Q) (x := e) (y := z) (by omega)
  have h1 := rkD_step B.rule heQ hz hy hez hzy (en_neg B he hy hzy)
  have h2 := one_le_rk (c := neg cup) heQ hz hez
  omega

/-- A point `i` before the start `j` of a 6-cup: a 3-cap starts with `i, j`. -/
theorem IsSt.two_le (B : Ban cup Q) {i j : P} (h : IsSt cup Q j) (hi : i ∈ Q) (hij : i < j) :
    2 ≤ rkE cup Q i j :=
  IsEn.two_le (P := Pᵒᵈ) (cup := rev cup) B.dual h hi hij

/-- A cap that ends at the start of a 6-cup has at most three edges. -/
theorem IsSt.rk_le (B : Ban cup Q) {i j : P} (h : IsSt cup Q j) : rk (neg cup) Q i j ≤ 3 := by
  by_contra h1
  obtain ⟨hi, hj, hij⟩ := rk_mem (c := neg cup) (Q := Q) (x := i) (y := j) (by omega)
  have := h.two_le B hi hij
  have := B.caps i j
  omega

theorem IsEn.rk_le (B : Ban cup Q) {i j : P} (h : IsEn cup Q i) : rkE cup Q i j ≤ 3 :=
  IsSt.rk_le (P := Pᵒᵈ) (cup := rev cup) B.dual h

theorem IsSt.hgt_le (B : Ban cup Q) {j : P} (h : IsSt cup Q j) : hgt cup Q j ≤ 3 :=
  Finset.sup_le fun _ _ => h.rk_le B

/-- Clauses at a start `j`: `¬ I(i,j,1,4)`; `L[i][j] → O(i,j,1,2)`. -/
theorem ranks_st (B : Ban cup Q) {i j : P} (h : IsSt cup Q j) (hi : i ∈ Q) :
    ¬ 4 ≤ rk (neg cup) Q i j ∧ (i < j → 2 ≤ rkE cup Q i j) :=
  ⟨fun h1 => by have := h.rk_le B (i := i); omega, h.two_le B hi⟩

/-- Clauses at an end `i`: `¬ O(i,j,1,4)`; `L[i][j] → I(i,j,1,2)`. -/
theorem ranks_en (B : Ban cup Q) {i j : P} (h : IsEn cup Q i) (hj : j ∈ Q) :
    ¬ 4 ≤ rkE cup Q i j ∧ (i < j → 2 ≤ rk (neg cup) Q i j) :=
  ⟨fun h1 => by have := h.rk_le B (j := j); omega, h.two_le B hj⟩

end Heptagon.Cover22
