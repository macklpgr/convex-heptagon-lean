/-
Copyright (c) 2026 Wilhelm Klopp. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AI systems (Claude, by Anthropic), directed by Wilhelm Klopp
-/
module

public import Heptagon.Mirror
public import Heptagon.Ballot
public import Published

/-!
# From a frame of real points to the signs of `Heptagon`

`F : ES7.Frame S` is the projective order of a point set `S`, seen from one of its points; `F.Q` are the places (real
numbers) of the other points. Here the points of `F.Q` themselves become a linear order `↥F.Q` with the signs
`cupOf F x y z := F.turn true x y z`, and every notion of the two published projects (`ES7`) is translated into the
notion of the same name in `Heptagon`. No formula occurs in this part.

The last section: the statements of the two published projects (published/) follow from their formulas.
-/

@[expose] public section

open Finset

namespace Heptagon.Bridge

open ES7 (Frame Point)

variable {S : Finset Point} {F : Frame S}

/-- The signs of the points of a frame. -/
def cupOf (F : Frame S) : ↥F.Q → ↥F.Q → ↥F.Q → Prop := fun x y z => F.turn true x y z

/-- A set of points of the frame as a set of real numbers. -/
def up (X : Finset ↥F.Q) : Finset ℝ := X.map (Function.Embedding.subtype _)

theorem mem_up {X : Finset ↥F.Q} {i : ℝ} : i ∈ up X ↔ ∃ h : i ∈ F.Q, (⟨i, h⟩ : ↥F.Q) ∈ X := by
  simp [up]

theorem coe_mem_up {X : Finset ↥F.Q} {v : ↥F.Q} : (v : ℝ) ∈ up X ↔ v ∈ X := by simp [up]

theorem card_up (X : Finset ↥F.Q) : #(up X) = #X := card_map _

theorem up_sub (X : Finset ↥F.Q) : up X ⊆ F.Q := fun _ h => (mem_up.1 h).1

theorem up_mono {X Y : Finset ↥F.Q} (h : X ⊆ Y) : up X ⊆ up Y := map_subset_map.2 h

theorem exists_up {X : Finset ↥F.Q} {U : Finset ℝ} (h : U ⊆ up X) : ∃ A ⊆ X, U = up A := subset_map_iff.1 h

theorem col_iff (gp : ES7.GeneralPosition S) (c : Bool) {x y z : ↥F.Q} (xy : x < y) (yz : y < z) :
    col (cupOf F) c x y z ↔ F.turn c x y z := by
  cases c
  · have h := Frame.turn_cases (F := F) gp true x.2 y.2 z.2 xy yz
    simp only [col, cupOf, Bool.false_eq_true, iff_false]
    exact ⟨fun n => h.resolve_left n, fun h' => h'.flip⟩
  · simp [col, cupOf]

theorem chain_iff (gp : ES7.GeneralPosition S) {c : Bool} {A : Finset ↥F.Q} :
    IsCup (col (cupOf F) c) A ↔ F.chain c (up A) := by
  constructor
  · intro h x hx y hy z hz xy yz
    obtain ⟨hx, hx'⟩ := mem_up.1 hx
    obtain ⟨hy, hy'⟩ := mem_up.1 hy
    obtain ⟨hz, hz'⟩ := mem_up.1 hz
    exact (col_iff gp c (x := ⟨x, hx⟩) (y := ⟨y, hy⟩) (z := ⟨z, hz⟩) xy yz).1 (h _ hx' _ hy' _ hz' xy yz)
  · intro h x hx y hy z hz xy yz
    exact (col_iff gp c xy yz).2 (h x (coe_mem_up.2 hx) y (coe_mem_up.2 hy) z (coe_mem_up.2 hz) xy yz)

theorem noCup_iff (gp : ES7.GeneralPosition S) {c : Bool} {s : ℕ} {X : Finset ↥F.Q} :
    NoCup (col (cupOf F) c) s X ↔ ¬ F.Has c (up X) s := by
  constructor
  · rintro h ⟨U, h1, h2, h3⟩
    obtain ⟨A, hA, rfl⟩ := exists_up h1
    exact h A hA ((chain_iff gp).2 h3) ((card_up A).symm.trans h2)
  · intro h A hA hc hs
    exact h ⟨up A, up_mono hA, (card_up A).trans hs, (chain_iff gp).1 hc⟩

theorem balanced_iff (gp : ES7.GeneralPosition S) {X : Finset ↥F.Q} :
    F.Balanced (up X) ↔ ∀ c, NoCup (col (cupOf F) c) 6 X :=
  ⟨fun h c => (noCup_iff gp).2 (h.2 c), fun h => ⟨up_sub X, fun c => (noCup_iff gp).1 (h c)⟩⟩

/-! ### The geometry: four-point rule, no 6-cap, no convex 7-gon -/

theorem fourPointRule (gp : ES7.GeneralPosition S) : FourPointRule (cupOf F) := by
  intro a b d e ab bd de
  have ad := ab.trans bd
  have be := bd.trans de
  have ae := ab.trans be
  have f : ∀ {x y z : ↥F.Q}, x < y → y < z → (¬ cupOf F x y z ↔ F.turn false x y z) := fun h h' => by
    rw [← col_iff gp false h h']; simp [col]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨h1, h2, h3⟩
    exact h2 (Frame.skip_right a.2 b.2 d.2 e.2 ab bd de h1 h3)
  · rintro ⟨h1, h2, h3⟩
    exact (f ab be).2 (Frame.skip_right a.2 b.2 d.2 e.2 ab bd de ((f ab bd).1 h1) ((f ad de).1 h3)) h2
  · rintro ⟨h1, h2, h3⟩
    exact h2 (Frame.join a.2 b.2 d.2 e.2 ab bd de h1 h3).1
  · rintro ⟨h1, h2, h3⟩
    exact (f ab be).2 (Frame.join a.2 b.2 d.2 e.2 ab bd de ((f ab bd).1 h1) ((f bd de).1 h3)).1 h2
  · rintro ⟨h1, h2, h3⟩
    exact h2 (Frame.join a.2 b.2 d.2 e.2 ab bd de h1 h3).2
  · rintro ⟨h1, h2, h3⟩
    exact (f ad de).2 (Frame.join a.2 b.2 d.2 e.2 ab bd de ((f ab bd).1 h1) ((f bd de).1 h3)).2 h2
  · rintro ⟨h1, h2, h3⟩
    exact h2 (Frame.skip_left a.2 b.2 d.2 e.2 ab bd de h1 h3)
  · rintro ⟨h1, h2, h3⟩
    exact (f ad de).2 (Frame.skip_left a.2 b.2 d.2 e.2 ab bd de ((f ab be).1 h1) ((f bd de).1 h3)) h2

theorem noCap (gp : ES7.GeneralPosition S) (avoid : ¬ ES7.HasHeptagon S) (X : Finset ↥F.Q) :
    NoCup (col (cupOf F) false) 6 X :=
  (noCup_iff gp).2 (Frame.no_six_cap avoid (up_sub X))

theorem noSeven (gp : ES7.GeneralPosition S) (avoid : ¬ ES7.HasHeptagon S) (X : Finset ↥F.Q) :
    NoSeven (cupOf F) X := by
  intro A _ B _ hA hB a z haz haA hzA haB hzB hAl hBl
  have b : ∀ {C : Finset ↥F.Q}, a ∈ C → z ∈ C → (∀ v ∈ C, a ≤ v ∧ v ≤ z) → Frame.Between (up C) (a : ℝ) z :=
    fun h1 h2 h3 => ⟨coe_mem_up.2 h1, coe_mem_up.2 h2, fun x hx => by
      obtain ⟨hx, hx'⟩ := mem_up.1 hx
      exact h3 _ hx'⟩
  have := Frame.polygon_bound avoid (up_sub A) (up_sub B) (b haA hzA hAl) (b haB hzB hBl)
    ((chain_iff gp).1 (isCup_true.2 hA)) ((chain_iff gp (c := false)).1 (isCap_col.2 hB)) haz
  rwa [card_up, card_up] at this

/-! ### The published facts for a balanced set -/

/-- The statements of C. Rey González, "Sixty-Nine Points Force a Convex Heptagon", about a balanced set `K` of a frame, in the words of
his Lean code (`ES7`); numbers as in that preprint, T24 is from A. Uyar. -/
structure FrameFacts (F : Frame S) (K : Finset ℝ) : Prop where
  /-- Theorem 1.3. -/
  bound44 : #K ≤ 44
  /-- T24. -/
  terminal : ∀ T ⊆ K, ∀ c : Bool, ¬ F.Has (!c) T 5 → ∀ x ∈ T, (∀ y ∈ T, y ≤ x) → F.Starts c K 5 x → #T ≤ 23
  /-- Lemma 4.1. -/
  same : ∀ T ⊆ K, ∀ c : Bool, ¬ F.Has c T 5 → ∀ x ∈ T, (∀ y ∈ T, y ≤ x) → F.Starts c K 5 x → #T ≤ 22
  /-- Proposition 5.5(B). -/
  marks : ∀ (c : Bool) (p m : ℕ), 4 ≤ m → p ≤ 11 → (7 ≤ m ∨ p ≤ m + 1) → ¬ F.MarksCfg K c p m
  /-- Proposition 5.5(C). -/
  vmarks : ∀ (c : Bool) (p : ℕ), p ≤ 4 → ¬ F.VMarksCfg K c p 4
  /-- Proposition 5.5(D). -/
  blocks : ¬ F.ABCfg K
  /-- Proposition 5.5(E). -/
  pass : ∀ c : Bool, #(F.PP K c) < 11 ∨ #(F.PP K (!c)) < 12

/-! ### General position -/

/-- Points of the plane `ℝ × ℝ` whose determinant vanishes lie on a line. -/
theorem collinear_of_det {a b c : Point} (hab : a ≠ b) (h : ES7.det a b c = 0) : Collinear ℝ {a, b, c} := by
  rw [collinear_iff_of_mem (p₀ := a) (by simp)]
  unfold ES7.det at h
  refine ⟨b - a, ?_⟩
  have key : ∃ t : ℝ, c.1 = t * (b.1 - a.1) + a.1 ∧ c.2 = t * (b.2 - a.2) + a.2 := by
    by_cases h1 : b.1 - a.1 = 0
    · have h2 : b.2 - a.2 ≠ 0 := fun h2 => hab (Prod.ext (sub_eq_zero.1 h1).symm (sub_eq_zero.1 h2).symm)
      have h3 : c.1 - a.1 = 0 := by
        rw [h1, zero_mul, zero_sub, neg_eq_zero] at h
        exact (mul_eq_zero.1 h).resolve_left h2
      exact ⟨(c.2 - a.2) / (b.2 - a.2), by rw [h1]; linarith, by field_simp; ring⟩
    · refine ⟨(c.1 - a.1) / (b.1 - a.1), by field_simp; ring, ?_⟩
      field_simp
      linear_combination h
  obtain ⟨t, h1, h2⟩ := key
  intro p hp
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
  rcases hp with rfl | rfl | rfl
  · exact ⟨0, by simp⟩
  · exact ⟨1, by simp⟩
  · exact ⟨t, Prod.ext (by simpa using h1) (by simpa using h2)⟩

theorem generalPosition_of {S : Finset (ℝ × ℝ)}
    (h : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a ≠ b → a ≠ c → b ≠ c → ¬ Collinear ℝ {a, b, c}) : ES7.GeneralPosition S :=
  fun a ha b hb c hc ab ac bc hd => h a ha b hb c hc ab ac bc (collinear_of_det ab hd)

/-! ### From the formulas -/

/-- The statements of `FrameFacts` follow from its formulas (`Published.lean`). -/
theorem frameFacts_of_formulas (t24 : ES7.T24Unsat) (s23 : ES7.Same23Unsat) (f69 : ES7.Formulas69)
    {S : Finset Point} (F : Frame S) (gp : ES7.GeneralPosition S) (avoid : ¬ ES7.HasHeptagon S) (K : Finset ℝ)
    (bal : F.Balanced K) : FrameFacts F K where
  bound44 := ES7.Published.kept44_of_formulas t24 s23 f69 F gp avoid bal
  terminal T sub c no x hx last st :=
    ES7.terminal_of_formula t24 F gp avoid K bal T sub c no x hx (Or.inl ⟨last, st⟩)
  same _ sub _ no _ hx last st := ES7.terminal_same22 s23 gp avoid bal sub no hx (Or.inl ⟨last, st⟩)
  marks := ES7.Published.noMarks_of_formulas t24 s23 f69 F gp avoid bal
  vmarks := ES7.Published.noVMarks_of_formulas t24 s23 f69 F gp avoid bal
  blocks := ES7.Published.noBlocks_of_formulas t24 s23 f69 F gp avoid bal
  pass := ES7.Published.noPass_of_formulas t24 s23 f69 F gp avoid bal

end Heptagon.Bridge
