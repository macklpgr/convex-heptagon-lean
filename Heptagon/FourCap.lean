/-
Copyright (c) 2026 Wilhelm Klopp. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AI systems (Claude, by Anthropic), directed by Wilhelm Klopp
-/
module

public import Heptagon.Covers

/-!
# The last two points of a cup

`Tail A p y`: `p < y` are the last two points of `A`. `HasT c S n y x`: a cup of `n` points of `S` ends with `y, x`.
-/

@[expose] public section

open Finset

namespace Heptagon

variable {P : Type*} [LinearOrder P] {cup : P → P → P → Prop}

namespace FourCap

/-! ### Last two points, caps as cups of the opposite signs -/

/-- `p < y` are the last two points of `A`. -/
def Tail (A : Finset P) (p y : P) : Prop :=
  p ∈ A ∧ y ∈ A ∧ p < y ∧ ∀ d ∈ A, d = y ∨ d ≤ p

theorem Tail.le {A : Finset P} {p y : P} (h : Tail A p y) : ∀ d ∈ A, d ≤ y := fun d hd => by
  rcases h.2.2.2 d hd with h1 | h1
  · exact h1.le
  · exact h1.trans h.2.2.1.le

theorem exists_tail {A : Finset P} (h : 2 ≤ #A) : ∃ p y, Tail A p y := by
  obtain ⟨y, hy, hymax⟩ := exists_last (card_pos.1 (by omega : 0 < #A))
  have hc := card_erase_of_mem hy
  obtain ⟨p, hp, hpmax⟩ := exists_last (card_pos.1 (by omega : 0 < #(A.erase y)))
  refine ⟨p, y, mem_of_mem_erase hp, hy,
    lt_of_le_of_ne (hymax p (mem_of_mem_erase hp)) (ne_of_mem_erase hp), fun d hd => ?_⟩
  by_cases h1 : d = y
  · exact Or.inl h1
  · exact Or.inr (hpmax d (mem_erase.2 ⟨h1, hd⟩))

/-- The point before the last two. -/
theorem Tail.prev {A : Finset P} {p e : P} (h : Tail A p e) (hc : 3 ≤ #A) :
    ∃ d, Tail (A.erase e) d p := by
  obtain ⟨d, p', h'⟩ := exists_tail (A := A.erase e) (by rw [card_erase_of_mem h.2.1]; omega)
  have h1 : p' = p := le_antisymm
    ((h.2.2.2 p' (mem_of_mem_erase h'.2.1)).resolve_left (ne_of_mem_erase h'.2.1))
    (h'.le p (mem_erase.2 ⟨h.2.2.1.ne, h.1⟩))
  rw [h1] at h'
  exact ⟨d, h'⟩

/-- A cup with last two points `p < y` is extended by `z` if `p, y, z` is a cup. -/
theorem Tail.extend (hr : FourPointRule cup) {D : Finset P} {p y z : P} (hT : Tail D p y)
    (hD : IsCup cup D) (hyz : y < z) (h : cup p y z) :
    IsCup cup (insert z D) ∧ #(insert z D) = #D + 1 ∧ Tail (insert z D) y z := by
  have hzD : z ∉ D := fun h1 => absurd hyz (not_lt.2 (hT.le z h1))
  refine ⟨hD.insert_back hr hT.1 hT.2.1 hT.2.2.1 hyz hT.2.2.2 h, card_insert_of_notMem hzD,
    mem_insert_of_mem hT.2.1, mem_insert_self _ _, hyz, fun d hd => ?_⟩
  rcases mem_insert.1 hd with h1 | h1
  · exact Or.inl h1
  · exact Or.inr (hT.le d h1)

theorem isCup_pair {a b : P} : IsCup cup {a, b} := by
  intro x hx y hy z hz hxy hyz
  simp only [mem_insert, mem_singleton] at hx hy hz
  exfalso
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> rcases hz with rfl | rfl <;>
    first
      | exact lt_irrefl _ hxy
      | exact lt_irrefl _ hyz
      | exact lt_asymm hxy hyz

theorem tail_pair {a b : P} (h : a < b) : Tail {a, b} a b := by
  refine ⟨by simp, by simp, h, fun d hd => ?_⟩
  rcases mem_insert.1 hd with h1 | h1
  · exact Or.inr h1.le
  · exact Or.inl (mem_singleton.1 h1)

/-- The opposite signs: a cap is a cup for `neg cup`. -/
abbrev neg (cup : P → P → P → Prop) : P → P → P → Prop := fun a b c => ¬ cup a b c

theorem neg_rule (hr : FourPointRule cup) : FourPointRule (neg cup) := by
  intro a b c d hab hbc hcd
  obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8⟩ := hr a b c d hab hbc hcd
  simp only [neg, not_not]
  exact ⟨g2, g1, g4, g3, g6, g5, g8, g7⟩

end FourCap

open FourCap

namespace FourCap

/-! ### Cups with given last two points -/

/-- A cup of `n` points of `S` has last two points `y < x`. -/
def HasT (c : P → P → P → Prop) (S : Finset P) (n : ℕ) (y x : P) : Prop :=
  ∃ A ⊆ S, IsCup c A ∧ #A = n ∧ Tail A y x

theorem hasT_two {c : P → P → P → Prop} {S : Finset P} {y x : P} (hy : y ∈ S) (hx : x ∈ S)
    (h : y < x) : HasT c S 2 y x :=
  ⟨{y, x}, insert_subset hy (singleton_subset_iff.2 hx), isCup_pair, card_pair h.ne, tail_pair h⟩

theorem HasT.extend {c : P → P → P → Prop} (hr : FourPointRule c) {S : Finset P} {n : ℕ} {u y x : P}
    (h : HasT c S n u y) (hx : x ∈ S) (hyx : y < x) (hc : c u y x) : HasT c S (n + 1) y x := by
  obtain ⟨A, hA, hcup, hn, hT⟩ := h
  obtain ⟨c1, n1, t1⟩ := hT.extend hr hcup hyx hc
  exact ⟨_, insert_subset hx hA, c1, by rw [n1, hn], t1⟩

end FourCap

end Heptagon
