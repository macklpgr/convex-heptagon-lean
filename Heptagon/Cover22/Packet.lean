/-
Copyright (c) 2026 Wilhelm Klopp. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AI systems (Claude, by Anthropic), directed by Wilhelm Klopp
-/
module

public import Heptagon.Cover22.SoundMain

/-!
# The 22-point theorem for abstract orders

After "Twenty-two points meet every six-cup, and an upper bound for the convex heptagon problem" (hexagonmath.org/2612.07752); for the slopes of an abstract order: hexagonmath.org/2612.07769.

`slopes_of_rule`: signs with the four-point rule on any finite linear order come from formal slopes; no points of the plane are needed.
Hence `family_22`: the bound "number of labels in use, plus 2" holds for every family of 6-cups in every finite linear order with
the four-point rule, without 6-caps, and without a cup and a cap with common ends and 9 points together (common ends counted twice).
-/

@[expose] public section

open Finset

namespace Heptagon.Cover22

section
variable {P : Type*} [LinearOrder P] {cup : P → P → P → Prop}

/-- `i` comes before `j` in the order of the slopes to the last point `a`. -/
def Before (cup : P → P → P → Prop) (a i j : P) : Prop := (i < j ∧ cup i j a) ∨ (j < i ∧ ¬ cup j i a)

theorem Before.trans (hr : FourPointRule cup) {a i j k : P} (hi : i < a) (hj : j < a) (hk : k < a)
    (h1 : Before cup a i j) (h2 : Before cup a j k) : Before cup a i k := by
  rcases h1 with ⟨a1, b1⟩ | ⟨a1, b1⟩ <;> rcases h2 with ⟨a2, b2⟩ | ⟨a2, b2⟩
  · obtain ⟨-, -, -, -, -, -, r7, -⟩ := hr i j k a a1 a2 hk
    exact Or.inl ⟨a1.trans a2, by_contra fun hc => r7 ⟨b1, hc, b2⟩⟩
  · rcases lt_trichotomy i k with h | rfl | h
    · obtain ⟨-, -, -, -, -, -, -, r8⟩ := hr i k j a h a2 hj
      exact Or.inl ⟨h, by_contra fun hc => r8 ⟨hc, b1, b2⟩⟩
    · exact absurd b1 b2
    · obtain ⟨-, -, -, -, -, -, r7, -⟩ := hr k i j a h a1 hj
      exact Or.inr ⟨h, fun hc => r7 ⟨hc, b2, b1⟩⟩
  · rcases lt_trichotomy i k with h | rfl | h
    · obtain ⟨-, -, -, -, -, -, -, r8⟩ := hr j i k a a1 h hk
      exact Or.inl ⟨h, by_contra fun hc => r8 ⟨b1, b2, hc⟩⟩
    · exact absurd b2 b1
    · obtain ⟨-, -, -, -, -, -, r7, -⟩ := hr j k i a a2 h hi
      exact Or.inr ⟨h, fun hc => r7 ⟨b2, b1, hc⟩⟩
  · obtain ⟨-, -, -, -, -, -, -, r8⟩ := hr k j i a a2 a1 hi
    exact Or.inr ⟨a2.trans a1, fun hc => r8 ⟨b2, hc, b1⟩⟩

/-- Compatible slopes, built by adding the points from left to right. -/
theorem slopes_on (hr : FourPointRule cup) (S : Finset P) :
    ∃ σ : P → P → ℝ, (∀ x y, 0 < σ x y ∧ σ x y < 1) ∧ ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, x < y → y < z →
      (cup x y z → σ x y < σ x z ∧ σ x z < σ y z) ∧ (¬ cup x y z → σ x z < σ x y ∧ σ y z < σ x z) := by
  classical
  induction S using Finset.induction_on_max with
  | empty => exact ⟨fun _ _ => 1 / 2, fun _ _ => by norm_num, by simp⟩
  | insert a s ha ih =>
    obtain ⟨σ, hσ, h⟩ := ih
    let r : P → ℕ := fun i => #(s.filter fun h => Before cup a h i)
    have hrs : ∀ i, (r i : ℝ) ≤ #s := fun i => by exact_mod_cast card_filter_le _ _
    have hlt : ∀ {i j}, i ∈ s → j ∈ s → Before cup a i j → (r i : ℝ) < r j := by
      intro i j hi hj hij
      refine Nat.cast_lt.2 (card_lt_card ⟨fun v hv => ?_, fun hsub => ?_⟩)
      · obtain ⟨h1, h2⟩ := mem_filter.1 hv
        exact mem_filter.2 ⟨h1, h2.trans hr (ha v h1) (ha i hi) (ha j hj) hij⟩
      · rcases (mem_filter.1 (hsub (mem_filter.2 ⟨hi, hij⟩))).2 with h | h <;> exact lt_irrefl i h.1
    let u : P → ℝ := fun i => (r i + 1) / (#s + 2)
    have hs : (0 : ℝ) < #s + 2 := by positivity
    have hu : ∀ i, 0 < u i ∧ u i < 1 := fun i => ⟨by positivity, by
      rw [div_lt_one hs]
      linarith [hrs i]⟩
    have hul : ∀ {i j}, i ∈ s → j ∈ s → Before cup a i j → u i < u j := fun hi hj hij =>
      (div_lt_div_iff_of_pos_right hs).2 (by linarith [hlt hi hj hij])
    refine ⟨fun x y => if y = a then 1 / 3 + u x / 3 else if cup x y a then σ x y / 3 else 2 / 3 + σ x y / 3, fun x y => ?_, ?_⟩
    · have h1 := hσ x y
      have h2 := hu x
      dsimp only
      split_ifs <;> constructor <;> linarith
    intro x hx y hy z hz hxy hyz
    have le : ∀ {v}, v ∈ insert a s → v ≤ a := fun hv => (mem_insert.1 hv).elim (fun h => h.le) fun h => (ha _ h).le
    have ya : y < a := hyz.trans_le (le hz)
    have xa : x < a := hxy.trans ya
    have hxs := (mem_insert.1 hx).resolve_left xa.ne
    have hys := (mem_insert.1 hy).resolve_left ya.ne
    have s1 := hσ x y
    have s2 := hσ x z
    have s3 := hσ y z
    rcases mem_insert.1 hz with rfl | hzs
    · have u1 := hu x
      have u2 := hu y
      simp only [ya.ne, ite_false, ite_true]
      constructor <;> intro hc
      · have := hul hxs hys (Or.inl ⟨hxy, hc⟩)
        simp only [hc, ite_true]
        constructor <;> linarith
      · have := hul hys hxs (Or.inr ⟨hxy, hc⟩)
        simp only [hc, ite_false]
        constructor <;> linarith
    · have za := ha z hzs
      obtain ⟨r1, r2, r3, r4, r5, r6, -, -⟩ := hr x y z a hxy hyz za
      have h0 := h x hxs y hys z hzs hxy hyz
      simp only [ya.ne, za.ne, ite_false]
      constructor <;> intro hc
      · have h1 := h0.1 hc
        by_cases k1 : cup x y a <;> by_cases k2 : cup x z a <;> by_cases k3 : cup y z a <;>
          simp only [k1, k2, k3, ite_true, ite_false] <;>
          first | exact (r1 ⟨hc, k1, k2⟩).elim | exact (r3 ⟨hc, k1, k3⟩).elim | exact (r5 ⟨hc, k2, k3⟩).elim | (constructor <;> linarith)
      · have h1 := h0.2 hc
        by_cases k1 : cup x y a <;> by_cases k2 : cup x z a <;> by_cases k3 : cup y z a <;>
          simp only [k1, k2, k3, ite_true, ite_false] <;>
          first | exact (r2 ⟨hc, k1, k2⟩).elim | exact (r4 ⟨hc, k1, k3⟩).elim | exact (r6 ⟨hc, k2, k3⟩).elim | (constructor <;> linarith)

/-- Signs with the four-point rule on a finite order come from slopes. -/
theorem slopes_of_rule [Fintype P] (hr : FourPointRule cup) : Slopes cup := by
  obtain ⟨σ, _, h⟩ := slopes_on hr univ
  refine ⟨σ, fun x y z hxy hyz => ⟨fun hc => ?_, fun hl => ?_⟩⟩
  · have := (h x (mem_univ _) y (mem_univ _) z (mem_univ _) hxy hyz).1 hc
    exact this.1.trans this.2
  · by_contra hc
    have := (h x (mem_univ _) y (mem_univ _) z (mem_univ _) hxy hyz).2 hc
    exact lt_asymm hl (this.2.trans this.1)

end

section
variable {P : Type} [LinearOrder P] [Fintype P] {cup : P → P → P → Prop} [∀ a b c, Decidable (cup a b c)]
  {Q : Finset P}

/-- **The 22-point theorem with labels, for abstract orders**, provided that the 153 formulas are unsatisfiable. `P` is any finite linear order;
`F` is any family of 6-cups of `Q`; `num cup Q F` counts the labels of its starts and of its ends, with ranks taken in `Q`. -/
theorem family_22 (h : ∀ R ∈ rows, Cnf.Unsat (formula R)) (hr : FourPointRule cup) (h6 : NoCap cup 6 Q) (h7 : NoSeven cup Q)
    (F : Finset (Finset P)) (hF : ∀ D ∈ F, D ⊆ Q ∧ IsCup cup D ∧ #D = 6) :
    ∃ T : Finset P, #T ≤ num cup Q F + 2 ∧ ∀ D ∈ F, ∃ v ∈ D, v ∈ T := by
  classical
  have A : Ambient cup Q := ⟨hr, h6, h7⟩
  rcases F.eq_empty_or_nonempty with rfl | hne
  · exact ⟨∅, by simp, by simp⟩
  have h2 := two_le_num hF hne
  have hg := game (excluded_of_rows fun R hR => excluded_of_unsat hR (h R hR)) A (slopes_of_rule hr) F [] (by simp) hF (Past.nil _)
  exact hg.mono (by simp only [List.length_nil]; omega)

/-- At most 20 labels are in use. -/
theorem num_le_20 (hr : FourPointRule cup) (h6 : NoCap cup 6 Q) (h7 : NoSeven cup Q) (F : Finset (Finset P))
    (hF : ∀ D ∈ F, D ⊆ Q ∧ IsCup cup D ∧ #D = 6) : num cup Q F ≤ 20 :=
  (show SixCups cup Q F from hF).numLabels_le (Ambient.ban ⟨hr, h6, h7⟩)

end

end Heptagon.Cover22
