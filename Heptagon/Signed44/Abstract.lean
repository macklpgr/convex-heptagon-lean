/-
Copyright (c) 2026 Wilhelm Klopp. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AI systems (Claude, by Anthropic), directed by Wilhelm Klopp
-/
module

public import Heptagon.Signed44.Published
public import Heptagon.Formulas
public import Heptagon.Covers

/-!
# At most 44 points, for abstract signs

`kept44_abstract`: a finite set `K` in a linear order, signs with the four-point rule, no 6-cup, no 6-cap, and no cup and
cap with common ends and 9 points together (the two common points counted twice). If the 62 formulas `kept` are unsatisfiable, `K` has at most 44 points. The
formulas are the same terms as in the theorems for points of the plane. The proof is the one of the published Lean code
(A. Uyar; C. Rey Gonzalez), on `ES7A.Pattern` instead of point sets; here `K` is moved into the real numbers.
-/

@[expose] public section

open Finset

namespace Heptagon

/-- The copies of the formula structures follow from the originals: they are the same formulas. -/
theorem Signed44.same23 (h : ES7.Same23Unsat) : ES7A.Same23Unsat := ⟨h.s, h.y⟩

theorem Signed44.formulas69 (h : ES7.Formulas69) : ES7A.Formulas69 where
  marks := h.marks
  vm := h.vm
  f := h.f
  m23 := h.m23
  s20 := h.s20
  ab := h.ab
  d11 := h.d11
  d12 := h.d12

namespace Signed44

variable {P : Type*} [LinearOrder P] (cup : P → P → P → Prop) (K : Finset P)

/-- The place of a point: the number of points of `K` before it. -/
noncomputable def place (a : P) : ℝ := (#(K.filter (· < a)) : ℝ)

variable {K}

theorem place_lt {a b : P} (ha : a ∈ K) (h : a < b) : place K a < place K b := by
  refine Nat.cast_lt.2 (card_lt_card ⟨fun x hx => ?_, fun hs => ?_⟩)
  · exact mem_filter.2 ⟨(mem_filter.1 hx).1, (mem_filter.1 hx).2.trans h⟩
  · exact lt_irrefl a (mem_filter.1 (hs (mem_filter.2 ⟨ha, h⟩))).2

theorem lt_of_place {a b : P} (hb : b ∈ K) (h : place K a < place K b) : a < b := by
  rcases lt_trichotomy a b with h' | rfl | h'
  · exact h'
  · exact absurd h (lt_irrefl _)
  · exact absurd (place_lt hb h') h.not_gt

theorem place_inj {a b : P} (ha : a ∈ K) (hb : b ∈ K) (h : place K a = place K b) : a = b := by
  rcases lt_trichotomy a b with h' | h' | h'
  · exact absurd h (place_lt ha h').ne
  · exact h'
  · exact absurd h (place_lt hb h').ne'

variable (K) in
/-- The signs on the places. -/
def sign (x y z : ℝ) : Prop :=
  ∃ a ∈ K, ∃ b ∈ K, ∃ c ∈ K, place K a = x ∧ place K b = y ∧ place K c = z ∧ cup a b c

theorem sign_iff {a b c : P} (ha : a ∈ K) (hb : b ∈ K) (hc : c ∈ K) :
    sign cup K (place K a) (place K b) (place K c) ↔ cup a b c := by
  constructor
  · rintro ⟨a', ha', b', hb', c', hc', h1, h2, h3, h⟩
    rwa [place_inj ha' ha h1, place_inj hb' hb h2, place_inj hc' hc h3] at h
  · exact fun h => ⟨a, ha, b, hb, c, hc, rfl, rfl, rfl, h⟩

variable (K) in
/-- `K` as a pattern. -/
noncomputable def pattern (hr : FourPointRule cup) : ES7A.Pattern where
  Q := K.image (place K)
  cup := sign cup K
  rule := by
    intro a' ha' b' hb' c' hc' d' hd' ab bc cd
    obtain ⟨a, ha, rfl⟩ := mem_image.1 ha'
    obtain ⟨b, hb, rfl⟩ := mem_image.1 hb'
    obtain ⟨c, hc, rfl⟩ := mem_image.1 hc'
    obtain ⟨d, hd, rfl⟩ := mem_image.1 hd'
    rw [sign_iff cup ha hb hc, sign_iff cup ha hb hd, sign_iff cup ha hc hd, sign_iff cup hb hc hd]
    exact hr a b c d (lt_of_place hb ab) (lt_of_place hc bc) (lt_of_place hd cd)

/-- A set of places comes from a set of points of `K`. -/
theorem exists_points {T : Finset ℝ} (h : T ⊆ K.image (place K)) :
    ∃ A ⊆ K, T = A.image (place K) ∧ #T = #A := by
  obtain ⟨A, hA, rfl⟩ := subset_image_iff.1 h
  exact ⟨A, hA, rfl, card_image_of_injOn fun a ha b hb => place_inj (hA ha) (hA hb)⟩

variable {cup}

theorem isCup_of_sign {A : Finset P} (hA : A ⊆ K) (h : IsCup (sign cup K) (A.image (place K))) : IsCup cup A :=
  fun a ha b hb c hc ab bc => (sign_iff cup (hA ha) (hA hb) (hA hc)).1
    (h _ (mem_image_of_mem _ ha) _ (mem_image_of_mem _ hb) _ (mem_image_of_mem _ hc)
      (place_lt (hA ha) ab) (place_lt (hA hb) bc))

theorem isCap_of_sign {A : Finset P} (hA : A ⊆ K) (h : IsCap (sign cup K) (A.image (place K))) : IsCap cup A :=
  fun a ha b hb c hc ab bc n => h _ (mem_image_of_mem _ ha) _ (mem_image_of_mem _ hb) _ (mem_image_of_mem _ hc)
    (place_lt (hA ha) ab) (place_lt (hA hb) bc) ((sign_iff cup (hA ha) (hA hb) (hA hc)).2 n)

theorem le_of_place {a b : P} (_ : a ∈ K) (hb : b ∈ K) (h : place K a ≤ place K b) : a ≤ b :=
  le_of_not_gt fun h' => h.not_gt (place_lt hb h')

theorem avoid (hr : FourPointRule cup) (h6' : NoCap cup 6 K) (h7 : NoSeven cup K) :
    ¬ ES7A.HasHeptagon (pattern cup K hr) := by
  rintro (⟨T, hT, h, hc⟩ | ⟨T, hT, U, hU, a, b, ab, hc, hd, aT, bT, aU, bU, h1, h2, h9⟩)
  · obtain ⟨A, hA, rfl, hn⟩ := exists_points hT
    exact h6' A hA (isCap_of_sign hA hc) (hn.symm.trans h)
  · obtain ⟨A, hA, rfl, hn⟩ := exists_points hT
    obtain ⟨B, hB, rfl, hm⟩ := exists_points hU
    obtain ⟨a, haA, rfl⟩ := mem_image.1 aT
    obtain ⟨b, hbA, rfl⟩ := mem_image.1 bT
    obtain ⟨a', ha', ea⟩ := mem_image.1 aU
    obtain ⟨b', hb', eb⟩ := mem_image.1 bU
    obtain rfl := place_inj (hB ha') (hA haA) ea
    obtain rfl := place_inj (hB hb') (hA hbA) eb
    have := h7 A hA B hB (isCup_of_sign hA hc) (isCap_of_sign hB hd) _ _ (lt_of_place (hA hbA) ab) haA hbA ha' hb'
      (fun v hv => ⟨le_of_place (hA haA) (hA hv) (h1 _ (mem_image_of_mem _ hv)).1,
        le_of_place (hA hv) (hA hbA) (h1 _ (mem_image_of_mem _ hv)).2⟩)
      (fun v hv => ⟨le_of_place (hA haA) (hB hv) (h2 _ (mem_image_of_mem _ hv)).1,
        le_of_place (hB hv) (hA hbA) (h2 _ (mem_image_of_mem _ hv)).2⟩)
    omega

theorem balanced (hr : FourPointRule cup) (h6 : NoCup cup 6 K) (h6' : NoCap cup 6 K) :
    (⟨⟩ : ES7A.Frame (pattern cup K hr)).Balanced (K.image (place K)) := by
  refine ⟨Subset.rfl, fun c => ?_⟩
  rintro ⟨T, hT, h, hc⟩
  obtain ⟨A, hA, rfl, hn⟩ := exists_points hT
  cases c
  · exact h6' A hA (isCap_of_sign hA (ES7A.Frame.chain_false.1 hc)) (hn.symm.trans h)
  · exact h6 A hA (isCup_of_sign hA (ES7A.Frame.chain_true.1 hc)) (hn.symm.trans h)

end Signed44

/-- **At most 44 points, for abstract signs.** `cup` is a relation on the triples of a linear order with the four-point
rule. `K` has no 6-cup, no 6-cap, and no cup and cap with common ends and 9 points together (the two common points counted twice). If the 62 formulas are
unsatisfiable, `K` has at most 44 points. -/
theorem kept44_abstract {P : Type*} [LinearOrder P] {cup : P → P → P → Prop} (hr : FourPointRule cup) {K : Finset P}
    (h6 : NoCup cup 6 K) (h6' : NoCap cup 6 K) (h7 : NoSeven cup K) (hk : ∀ x ∈ kept, x.IsUnsat) : #K ≤ 44 := by
  have h := ES7A.Published.kept44_of_formulas (t24_of_kept hk) (Signed44.same23 (s23_of_kept hk))
    (Signed44.formulas69 (f69_of_kept hk)) ⟨⟩ trivial (Signed44.avoid hr h6' h7) (Signed44.balanced hr h6 h6')
  rwa [card_image_of_injOn fun a ha b hb => Signed44.place_inj ha hb] at h

end Heptagon
