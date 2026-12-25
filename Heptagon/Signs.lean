/-
Copyright (c) 2026 Wilhelm Klopp. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AI systems (Claude, by Anthropic), directed by Wilhelm Klopp
-/
module

public import Mathlib

/-!
# Abstract signs: cups

`P` is the set of points, ordered from left to right. `cup a b c`, for `a < b < c`, says that the
triple is a cup; otherwise it is a cap. The only geometric input is the four-point rule: among the
triples `abc, abd, acd, bcd` of four points `a < b < c < d` the sign changes at most once.
-/

@[expose] public section

open Finset

namespace Heptagon

variable {P : Type*} [LinearOrder P]

/-- The four-point rule: the signs of `abc, abd, acd, bcd` change at most once. -/
def FourPointRule (cup : P → P → P → Prop) : Prop :=
  ∀ a b c d, a < b → b < c → c < d →
    ¬ (cup a b c ∧ ¬ cup a b d ∧ cup a c d) ∧ ¬ (¬ cup a b c ∧ cup a b d ∧ ¬ cup a c d) ∧
    ¬ (cup a b c ∧ ¬ cup a b d ∧ cup b c d) ∧ ¬ (¬ cup a b c ∧ cup a b d ∧ ¬ cup b c d) ∧
    ¬ (cup a b c ∧ ¬ cup a c d ∧ cup b c d) ∧ ¬ (¬ cup a b c ∧ cup a c d ∧ ¬ cup b c d) ∧
    ¬ (cup a b d ∧ ¬ cup a c d ∧ cup b c d) ∧ ¬ (¬ cup a b d ∧ cup a c d ∧ ¬ cup b c d)

/-- `A` is a cup: all its triples are cups. -/
def IsCup (cup : P → P → P → Prop) (A : Finset P) : Prop :=
  ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, a < b → b < c → cup a b c

/-- No cup of `s` points in `S`. -/
def NoCup (cup : P → P → P → Prop) (s : ℕ) (S : Finset P) : Prop :=
  ∀ A ⊆ S, IsCup cup A → #A ≠ s

variable {cup : P → P → P → Prop}

theorem IsCup.mono {A B : Finset P} (h : IsCup cup B) (hAB : A ⊆ B) : IsCup cup A :=
  fun a ha b hb c hc => h a (hAB ha) b (hAB hb) c (hAB hc)

/-- If the outer triples `abc` and `bcd` are cups, so are the other two. -/
theorem FourPointRule.outer (hr : FourPointRule cup) {a b c d : P} (hab : a < b) (hbc : b < c)
    (hcd : c < d) (h1 : cup a b c) (h2 : cup b c d) : cup a b d ∧ cup a c d := by
  obtain ⟨_, _, g3, _, g5, _, _, _⟩ := hr a b c d hab hbc hcd
  exact ⟨by_contra fun n => g3 ⟨h1, n, h2⟩, by_contra fun n => g5 ⟨h1, n, h2⟩⟩

/-- If `acd` is a cup and `bcd` is a cap, then `abc` is a cup. -/
theorem FourPointRule.first (hr : FourPointRule cup) {a b c d : P} (hab : a < b) (hbc : b < c)
    (hcd : c < d) (h1 : cup a c d) (h2 : ¬ cup b c d) : cup a b c := by
  obtain ⟨_, _, _, _, _, g6, _, _⟩ := hr a b c d hab hbc hcd
  exact by_contra fun n => g6 ⟨n, h1, h2⟩

/-- A point `p` goes in front of a cup `D` if it forms a cup with the first two points `y < z`. -/
theorem IsCup.insert_front (hr : FourPointRule cup) {D : Finset P} (hD : IsCup cup D) {p y z : P}
    (hy : y ∈ D) (hz : z ∈ D) (hyz : y < z) (hpy : p < y) (hfirst : ∀ d ∈ D, d = y ∨ z ≤ d)
    (h : cup p y z) : IsCup cup (insert p D) := by
  have hpD : ∀ d ∈ D, p < d := fun d hd => by
    rcases hfirst d hd with rfl | h1
    · exact hpy
    · exact hpy.trans (hyz.trans_le h1)
  -- all triples `p, y, c`
  have h1 : ∀ c ∈ D, y < c → cup p y c := by
    intro c hc hyc
    rcases (hfirst c hc).resolve_left hyc.ne' |>.eq_or_lt with rfl | hzc
    · exact h
    · exact (hr.outer hpy hyz hzc h (hD y hy z hz c hc hyz hzc)).1
  have h2 : ∀ b ∈ D, ∀ c ∈ D, b < c → cup p b c := by
    intro b hb c hc hbc
    rcases hfirst b hb with rfl | hzb
    · exact h1 c hc hbc
    · have hyb : y < b := hyz.trans_le hzb
      exact (hr.outer hpy hyb hbc (h1 b hb hyb) (hD y hy b hb c hc hyb hbc)).2
  intro a ha b hb c hc hab hbc
  rcases mem_insert.1 ha with rfl | ha
  · have hb' : b ∈ D := (mem_insert.1 hb).resolve_left hab.ne'
    have hc' : c ∈ D := (mem_insert.1 hc).resolve_left (hab.trans hbc).ne'
    exact h2 b hb' c hc' hbc
  · have hpa := hpD a ha
    have hb' : b ∈ D := (mem_insert.1 hb).resolve_left (hpa.trans hab).ne'
    have hc' : c ∈ D := (mem_insert.1 hc).resolve_left (hpa.trans (hab.trans hbc)).ne'
    exact hD a ha b hb' c hc' hab hbc

/-- The first element of a nonempty set, with its property. -/
theorem exists_first {D : Finset P} (h : D.Nonempty) : ∃ y ∈ D, ∀ d ∈ D, y ≤ d :=
  ⟨D.min' h, D.min'_mem h, fun d hd => D.min'_le d hd⟩

end Heptagon
