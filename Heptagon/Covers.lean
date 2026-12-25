/-
Copyright (c) 2026 Wilhelm Klopp. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AI systems (Claude, by Anthropic), directed by Wilhelm Klopp
-/
module

public import Heptagon.Heads
public import Heptagon.Exchange

/-!
# Caps, and reading from right to left

`NoCap cup s S`: no cap of `s` points in `S`. `rev cup`: the signs read from right to left; cups stay cups and caps stay caps.
-/

@[expose] public section

open Finset

namespace Heptagon

variable {P : Type*} [LinearOrder P] {cup : P → P → P → Prop}

/-- No cap of `s` points in `S`. -/
def NoCap (cup : P → P → P → Prop) (s : ℕ) (S : Finset P) : Prop :=
  ∀ A ⊆ S, IsCap cup A → #A ≠ s

/-! ### Reading from right to left -/

/-- The signs read from right to left. -/
def rev (cup : P → P → P → Prop) : Pᵒᵈ → Pᵒᵈ → Pᵒᵈ → Prop :=
  fun a b c => cup c.ofDual b.ofDual a.ofDual

theorem isCup_rev {A : Finset P} : IsCup (P := Pᵒᵈ) (rev cup) A ↔ IsCup cup A :=
  ⟨fun h a ha b hb c hc hab hbc => h c hc b hb a ha hbc hab,
    fun h a ha b hb c hc hab hbc => h c hc b hb a ha hbc hab⟩

theorem isCap_rev {A : Finset P} : IsCap (P := Pᵒᵈ) (rev cup) A ↔ IsCap cup A :=
  ⟨fun h a ha b hb c hc hab hbc => h c hc b hb a ha hbc hab,
    fun h a ha b hb c hc hab hbc => h c hc b hb a ha hbc hab⟩

/-! ### Extending a cup at its end -/

theorem exists_last {D : Finset P} (h : D.Nonempty) : ∃ y ∈ D, ∀ d ∈ D, d ≤ y :=
  ⟨D.max' h, D.max'_mem h, fun d hd => D.le_max' d hd⟩

/-- No convex polygon made of a cup of `k` points and one point above the segment from its first to
its last point. Such a polygon has `k + 1` vertices. -/
def NoCupPlusOne (cup : P → P → P → Prop) (k : ℕ) (Q : Finset P) : Prop :=
  ∀ D ⊆ Q, IsCup cup D → #D = k → ∀ a ∈ D, ∀ y ∈ D, (∀ d ∈ D, a ≤ d) → (∀ d ∈ D, d ≤ y) →
    ∀ z ∈ Q, a < z → z < y → cup a z y

/-- A point `z` goes behind a cup `D` if it forms a cup with the last two points `p < y`. -/
theorem IsCup.insert_back (hr : FourPointRule cup) {D : Finset P} (hD : IsCup cup D) {p y z : P}
    (hp : p ∈ D) (hy : y ∈ D) (hpy : p < y) (hyz : y < z) (hlast : ∀ d ∈ D, d = y ∨ d ≤ p)
    (h : cup p y z) : IsCup cup (insert z D) :=
  isCup_rev.1 (IsCup.insert_front (P := Pᵒᵈ) (cup := rev cup) hr.dual (isCup_rev.2 hD)
    (p := z) (y := y) (z := p) hy hp hpy hyz hlast h)

end Heptagon
