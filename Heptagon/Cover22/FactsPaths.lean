/-
Copyright (c) 2026 Wilhelm Klopp. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AI systems (Claude, by Anthropic), directed by Wilhelm Klopp
-/
module

public import Heptagon.Cover22.FactsBase

/-!
# Clause group `paths` and the chain flags A, W, U, V

After "Twenty-two points meet every six-cup, and an upper bound for the convex heptagon problem" (hexagonmath.org/2612.07752).

`Ch c Q n i j k`: a chain of `n` points of `Q` of colour `c` has first point `i` and last two points `j, k`.
`Cc c Q n i k`: a chain of `n` points of `Q` of colour `c` has first point `i` and last point `k`. The program's flags:

* `A[i][j][k][c]` = `Ch c Q 4 i j k`, `W[i][k][c]` = `Cc c Q 4 i k`,
* `U[i][j][k]` = `Ch cup Q 5 i j k`, `V[i][k]` = `Cc cup Q 6 i k`.
-/

set_option linter.unusedSectionVars false

@[expose] public section

open Finset

namespace Heptagon.Cover22

open FourCap

variable {P : Type*} [LinearOrder P]

section Chains

variable (c : P → P → P → Prop) (Q : Finset P)

/-- A chain of `n` points of colour `c` from `i` with last two points `j, k`. -/
def Ch (n : ℕ) (i j k : P) : Prop :=
  ∃ A ⊆ Q, IsCup c A ∧ #A = n ∧ Tail A j k ∧ i ∈ A ∧ ∀ a ∈ A, i ≤ a

/-- A chain of `n` points of colour `c` from `i` to `k`. -/
def Cc (n : ℕ) (i k : P) : Prop :=
  ∃ A ⊆ Q, IsCup c A ∧ #A = n ∧ i ∈ A ∧ k ∈ A ∧ ∀ a ∈ A, i ≤ a ∧ a ≤ k

end Chains

variable {c : P → P → P → Prop} {Q : Finset P} {n : ℕ} {i j k l : P}

theorem Ch.toCc (h : Ch c Q n i j k) : Cc c Q n i k := by
  obtain ⟨A, hA, hc, hn, hT, hi, hi'⟩ := h
  exact ⟨A, hA, hc, hn, hi, hT.2.1, fun a ha => ⟨hi' a ha, hT.le a ha⟩⟩

theorem Ch.lt' (h : Ch c Q n i j k) : j < k := by
  obtain ⟨A, hA, hc, hn, hT, hi, hi'⟩ := h
  exact hT.2.2.1

/-- `A → e`, `U → e`: the first point is before the last two if there are at least three points. -/
theorem Ch.lt (h : Ch c Q n i j k) (h3 : 3 ≤ n) : i < j := by
  obtain ⟨A, hA, hc, hn, hT, hi, hi'⟩ := h
  refine lt_of_le_of_ne (hi' j hT.1) fun e => ?_
  have h1 : A ⊆ {j, k} := fun a ha => by
    rcases hT.2.2.2 a ha with h | h
    · simp [h]
    · simp [le_antisymm h (e ▸ hi' a ha)]
  have h2 := card_le_card h1
  have h3 := card_le_two (a := j) (b := k)
  omega

theorem Ch.rk [∀ a b d, Decidable (c a b d)] (h : Ch c Q (n + 1) i j k) : n ≤ rk c Q j k := by
  obtain ⟨A, hA, hc, hn, hT, hi, hi'⟩ := h
  exact le_rk ⟨A, hA, hc, hn, hT⟩

/-- `A → p`, `U → t`. -/
theorem Ch.sign (h : Ch c Q n i j k) (h3 : 3 ≤ n) : c i j k := by
  have h1 := h.lt h3
  obtain ⟨A, hA, hc, hn, hT, hi, hi'⟩ := h
  exact hc i hi j hT.1 k hT.2.1 h1 hT.2.2.1

theorem Cc.lt (h : Cc c Q n i k) (h2 : 2 ≤ n) : i < k := by
  obtain ⟨A, hA, hc, hn, hi, hk, h'⟩ := h
  refine lt_of_le_of_ne (h' i hi).2 fun e => ?_
  have h1 : A ⊆ {i} := fun a ha => by
    rw [mem_singleton]
    exact le_antisymm (e ▸ (h' a ha).2) (h' a ha).1
  have h2 := card_le_card h1
  rw [card_singleton] at h2
  omega

theorem Ch.three (hr : FourPointRule c) (hi : i ∈ Q) (hj : j ∈ Q) (hk : k ∈ Q) (hij : i < j) (hjk : j < k)
    (h : c i j k) : Ch c Q 3 i j k := by
  obtain ⟨c1, n1, t1⟩ := (tail_pair hij).extend hr isCup_pair hjk h
  refine ⟨_, ?_, c1, by rw [n1, card_pair hij.ne], t1, by simp, fun a ha => ?_⟩
  · exact insert_subset hk (insert_subset hi (singleton_subset_iff.2 hj))
  · simp only [mem_insert, mem_singleton] at ha
    rcases ha with rfl | rfl | rfl
    · exact (hij.trans hjk).le
    · exact le_rfl
    · exact hij.le

theorem Ch.extend (hr : FourPointRule c) (h : Ch c Q n i j k) (hl : l ∈ Q) (hkl : k < l) (hc : c j k l) :
    Ch c Q (n + 1) i k l := by
  obtain ⟨A, hA, hcup, hn, hT, hi, hi'⟩ := h
  obtain ⟨c1, n1, t1⟩ := hT.extend hr hcup hkl hc
  refine ⟨_, insert_subset hl hA, c1, by rw [n1, hn], t1, mem_insert_of_mem hi, fun a ha => ?_⟩
  rcases mem_insert.1 ha with rfl | ha
  · exact (hT.le i hi).trans hkl.le
  · exact hi' a ha

theorem Ch.four (hr : FourPointRule c) (hi : i ∈ Q) (hj : j ∈ Q) (hk : k ∈ Q) (hl : l ∈ Q) (hij : i < j)
    (hjk : j < k) (hkl : k < l) (h1 : c i j k) (h2 : c j k l) : Ch c Q 4 i k l :=
  (Ch.three hr hi hj hk hij hjk h1).extend hr hl hkl h2

theorem _root_.Heptagon.Arc.toCc {cup : P → P → P → Prop} {D : Finset P} {x p : P} (h : Arc cup Q D x p) :
    Cc cup Q 6 x p :=
  ⟨D, h.subset, h.isCup, h.card, h.mem_start, h.mem_end, fun a ha => ⟨h.start_le a ha, h.le_end a ha⟩⟩

theorem Cc.arc {cup : P → P → P → Prop} {x p : P} (h : Cc cup Q 6 x p) : ∃ D, Arc cup Q D x p := by
  obtain ⟨A, hA, hc, hn, hi, hk, h'⟩ := h
  exact ⟨A, hA, hc, hn, hi, fun a ha => (h' a ha).1, hk, fun a ha => (h' a ha).2⟩

theorem card_le_two_of {A : Finset P} {x b : P} (h : ∀ d ∈ A, d = x ∨ b ≤ d) (h' : ∀ d ∈ A, d ≤ b) : #A ≤ 2 := by
  have h1 : A ⊆ {x, b} := fun a ha => by
    rcases h a ha with h | h
    · simp [h]
    · simp [le_antisymm (h' a ha) h]
  exact (card_le_card h1).trans card_le_two

/-- A six-cup with first edge `x, b`. -/
theorem exists_arc_of_rkO {cup : P → P → P → Prop} [∀ a b c, Decidable (cup a b c)] (B : Ban cup Q) {x b : P}
    (h : 5 ≤ rkO cup Q x b) : ∃ D p, Arc cup Q D x p ∧ b ∈ D ∧ b < p := by
  have h5 : rkO cup Q x b = 5 := le_antisymm (rkO_le B x b) h
  obtain ⟨A, hA, hc, hn, hT⟩ := rk_spec (P := Pᵒᵈ) (c := rev cup) (Q := Q) (x := b) (y := x)
    (show 1 ≤ rkO cup Q x b by omega)
  replace hn : Finset.card (α := P) A = rkO cup Q x b + 1 := hn
  have hne : Finset.Nonempty (α := P) A := ⟨x, hT.2.1⟩
  obtain ⟨p, hp, hp'⟩ := exists_last (P := P) hne
  refine ⟨A, p, ⟨hA, isCup_rev.1 hc, by omega, hT.2.1, fun d hd => hT.le d hd, hp, hp'⟩, hT.1, ?_⟩
  refine lt_of_le_of_ne (hp' b hT.1) fun e => ?_
  have h1 : Finset.card (α := P) A ≤ 2 :=
    card_le_two_of (x := x) (b := b) (fun a ha => hT.2.2.2 a ha) fun a ha => e ▸ hp' a ha
  omega

theorem exists_arc_of_rk {cup : P → P → P → Prop} [∀ a b c, Decidable (cup a b c)] (B : Ban cup Q) {e p : P}
    (h : 5 ≤ rk cup Q e p) : ∃ D x, Arc cup Q D x p ∧ e ∈ D ∧ x < e := by
  obtain ⟨D, x, hD, he, hx⟩ := exists_arc_of_rkO (P := Pᵒᵈ) (cup := rev cup) B.dual (x := p) (b := e) h
  exact ⟨D, x, hD.dual, he, hx⟩

theorem IsSt.arc {cup : P → P → P → Prop} [∀ a b c, Decidable (cup a b c)] (B : Ban cup Q) {x : P}
    (h : IsSt cup Q x) : ∃ D p, Arc cup Q D x p := by
  obtain ⟨b, hb⟩ := h
  obtain ⟨D, p, hD, _⟩ := exists_arc_of_rkO B hb
  exact ⟨D, p, hD⟩

/-! ### The clauses -/

variable {cup : P → P → P → Prop}

/-- Clause `¬ V[i][k] ∨ ¬ e ∨ ¬ L[j][k] ∨ t`: the chord of a 6-cup. -/
theorem paths_chord (B : Ban cup Q) (hj : j ∈ Q) (h : Cc cup Q 6 i k) (hij : i < j) (hjk : j < k) :
    sgn cup i j k := by
  obtain ⟨D, hD⟩ := h.arc
  exact (sg_iff hij hjk).2 (hD.chord B hj hij hjk)

/-- The clauses of `A[i][j][k][c]`: `e`, `I(j,k,c,3)`, `p`, `W[i][k][c]` (cups; for caps with `neg cup`). -/
theorem paths_A [∀ a b d, Decidable (c a b d)] (h : Ch c Q 4 i j k) :
    i < j ∧ 3 ≤ rk c Q j k ∧ c i j k ∧ Cc c Q 4 i k :=
  ⟨h.lt (by norm_num), h.rk, h.sign (by norm_num), h.toCc⟩

/-- No 5-cup opposite a 4-cap. -/
theorem no_five_four (H : NoGon cup Q) (h1 : Cc cup Q 5 i k) (h2 : Cc (neg cup) Q 4 i k) : False := by
  have hik := h1.lt (by norm_num)
  obtain ⟨A, hA, hc, hn, hi, hk, h'⟩ := h1
  obtain ⟨A', hA', hc', hn', hi', hk', h''⟩ := h2
  have := H A hA A' hA' hc (isCap_of_isCup_neg hc') i k hik hi hk hi' hk' h' h''
  omega

/-- No 5-cap opposite a 4-cup. -/
theorem no_four_five (H : NoGon cup Q) (h1 : Cc cup Q 4 i k) (h2 : Cc (neg cup) Q 5 i k) : False := by
  have hik := h1.lt (by norm_num)
  obtain ⟨A, hA, hc, hn, hi, hk, h'⟩ := h1
  obtain ⟨A', hA', hc', hn', hi', hk', h''⟩ := h2
  have := H A hA A' hA' hc (isCap_of_isCup_neg hc') i k hik hi hk hi' hk' h' h''
  omega

/-- The clauses of `U[i][j][k]`: `e`, `I(j,k,0,4)`, `t`, `¬ W[i][k][1]`. -/
theorem paths_U [∀ a b c, Decidable (cup a b c)] (H : NoGon cup Q) (h : Ch cup Q 5 i j k) :
    i < j ∧ 4 ≤ rk cup Q j k ∧ cup i j k ∧ ¬ Cc (neg cup) Q 4 i k :=
  ⟨h.lt (by norm_num), h.rk, h.sign (by norm_num), no_five_four H h.toCc⟩

/-- The four-sign rule, clauses `{-u x, u y, -u z}` and `{-u x, u z, -u w}` for both colours. -/
theorem paths_rule (hr : FourPointRule cup) (hij : i < j) (hjk : j < k) (hkl : k < l) :
    ¬ (sgn cup i j k ∧ ¬ sgn cup i j l ∧ sgn cup i k l) ∧ ¬ (¬ sgn cup i j k ∧ sgn cup i j l ∧ ¬ sgn cup i k l) ∧
    ¬ (sgn cup i j k ∧ ¬ sgn cup i k l ∧ sgn cup j k l) ∧ ¬ (¬ sgn cup i j k ∧ sgn cup i k l ∧ ¬ sgn cup j k l) := by
  obtain ⟨g1, g2, _, _, g5, g6, _, _⟩ := hr i j k l hij hjk hkl
  rw [sg_iff hij hjk, sg_iff hij (hjk.trans hkl), sg_iff (hij.trans hjk) hkl, sg_iff hjk hkl]
  exact ⟨g1, g2, g5, g6⟩

/-- Clause `… → A[i][k][l][0]`. -/
theorem paths_A_cup (hr : FourPointRule cup) (hi : i ∈ Q) (hj : j ∈ Q) (hk : k ∈ Q) (hl : l ∈ Q)
    (hij : i < j) (hjk : j < k) (hkl : k < l) (x : sgn cup i j k) (w : sgn cup j k l) : Ch cup Q 4 i k l :=
  Ch.four hr hi hj hk hl hij hjk hkl ((sg_iff hij hjk).1 x) ((sg_iff hjk hkl).1 w)

/-- Clause `… → A[i][k][l][1]`. -/
theorem paths_A_cap (hr : FourPointRule cup) (hi : i ∈ Q) (hj : j ∈ Q) (hk : k ∈ Q) (hl : l ∈ Q)
    (hij : i < j) (hjk : j < k) (hkl : k < l) (x : ¬ sgn cup i j k) (w : ¬ sgn cup j k l) :
    Ch (neg cup) Q 4 i k l :=
  Ch.four (neg_rule hr) hi hj hk hl hij hjk hkl (mt (sg_iff hij hjk).2 x) (mt (sg_iff hjk hkl).2 w)

/-- Clause `A[i][j][k][0] → L[k][l] → w → ¬ W[i][l][1]`. -/
theorem paths_AW_cup (hr : FourPointRule cup) (H : NoGon cup Q) (hl : l ∈ Q) (h : Ch cup Q 4 i j k)
    (hkl : k < l) (w : sgn cup j k l) : ¬ Cc (neg cup) Q 4 i l :=
  no_five_four H (h.extend hr hl hkl ((sg_iff h.lt' hkl).1 w)).toCc

/-- Clause `A[i][j][k][1] → L[k][l] → ¬ w → ¬ W[i][l][0]`. -/
theorem paths_AW_cap (hr : FourPointRule cup) (H : NoGon cup Q) (hl : l ∈ Q) (h : Ch (neg cup) Q 4 i j k)
    (hkl : k < l) (w : ¬ sgn cup j k l) : ¬ Cc cup Q 4 i l := fun h' =>
  no_four_five H h' (h.extend (neg_rule hr) hl hkl (mt (sg_iff h.lt' hkl).2 w)).toCc

/-- Clause `A[i][j][k][0] → L[k][l] → w → U[i][k][l]`. -/
theorem paths_AU (hr : FourPointRule cup) (hl : l ∈ Q) (h : Ch cup Q 4 i j k) (hkl : k < l)
    (w : sgn cup j k l) : Ch cup Q 5 i k l :=
  h.extend hr hl hkl ((sg_iff h.lt' hkl).1 w)

/-- Clause `U[i][j][k] → L[k][l] → w → V[i][l]`. -/
theorem paths_UV (hr : FourPointRule cup) (hl : l ∈ Q) (h : Ch cup Q 5 i j k) (hkl : k < l)
    (w : sgn cup j k l) : Cc cup Q 6 i l :=
  (h.extend hr hl hkl ((sg_iff h.lt' hkl).1 w)).toCc

end Heptagon.Cover22
