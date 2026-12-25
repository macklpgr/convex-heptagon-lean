/-
Copyright (c) 2026 Wilhelm Klopp. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AI systems (Claude, by Anthropic), directed by Wilhelm Klopp
-/
module

public import Heptagon.Formulas

/-!
# 68 points from a transversal of the 6-cups

If in every set of points without a 6-cap and without a convex 7-gon at most 22 points meet
all 6-cups, then 68 points contain a convex 7-gon, provided that the 62 formulas for the kept points are unsatisfiable. Take
the 67 points seen from a corner of the hull, remove the 22: what is left has no 6-cup and no 6-cap, so at most 44 points.

The statement about 22 points is a hypothesis here (`transversal`). Nothing of its proof is checked in this file.
-/

@[expose] public section

open Finset

namespace Heptagon

namespace Bridge

open ES7 (Frame Point)

/-- A point of `ℝ × ℝ` with the coordinates exchanged, in the plane of `Plane.lean`. -/
noncomputable def flipPt (a : Point) : Plane := !₂[a.2, a.1]

theorem dt_flipPt (a b c : Point) : dt (flipPt a) (flipPt b) (flipPt c) = - ES7.det a b c := by
  simp only [dt, flipPt, ES7.det, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

/-- The signs of the points of a frame, numbered from left to right, are signs of points of the plane. -/
theorem planar_frame {S : Finset Point} {F : Frame S} (gp : ES7.GeneralPosition S) {n : ℕ} (e : Fin n ≃o ↥F.Q) :
    Planar (pull e (cupOf F)) := by
  have h := planar_of_fan (v := flipPt F.o) (p := fun i => flipPt (F.pt (e i)))
    (fun i j hij => by
      rw [dt_flipPt]
      exact neg_pos.2 (F.left _ (e i).2 _ (e j).2 (e.lt_iff_lt.2 hij)))
    (fun i j k hij hjk => by
      rw [dt_flipPt]
      refine neg_ne_zero.2 (gp _ (F.mem _ (e i).2) _ (F.mem _ (e j).2) _ (F.mem _ (e k).2) ?_ ?_ ?_)
      · exact fun h => (e.lt_iff_lt.2 hij).ne (Subtype.ext (F.inj (e i).2 (e j).2 h))
      · exact fun h => (e.lt_iff_lt.2 (hij.trans hjk)).ne (Subtype.ext (F.inj (e i).2 (e k).2 h))
      · exact fun h => (e.lt_iff_lt.2 hjk).ne (Subtype.ext (F.inj (e j).2 (e k).2 h)))
  convert h using 4 with i j k
  rw [dt_flipPt, neg_lt_zero]
  simp [pull, cupOf, Frame.turn, ES7.side]

end Bridge

/-- **68 points from a transversal.** Every set of at least 68 points of the plane, no three on a line, contains seven points in
convex position, provided that
* `transversal`: for 67 points of the plane with different abscissae, no three on a line, numbered from left to right,
  without a 6-cap and without a cup and a cap with common ends that have 9 points together (that is, without a convex 7-gon),
  there are at most 22 points such that every 6-cup contains one of them;
* `hk`: the 62 formulas of the list `kept` are unsatisfiable. -/
theorem sixtyEight_from_transversal
    (transversal : ∀ cup : Fin 67 → Fin 67 → Fin 67 → Prop, Planar cup →
      NoCup (col cup false) 6 univ → NoSeven cup univ →
      ∃ T : Finset (Fin 67), #T ≤ 22 ∧ ∀ A : Finset (Fin 67), IsCup cup A → #A = 6 → ∃ t ∈ A, t ∈ T)
    (hk : ∀ x ∈ kept, x.IsUnsat) :
    ∀ S : Finset (ℝ × ℝ), 68 ≤ #S →
      (∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a ≠ b → a ≠ c → b ≠ c → ¬ Collinear ℝ {a, b, c}) →
      ∃ T ⊆ S, #T = 7 ∧ ConvexIndependent ℝ ((↑) : T → ℝ × ℝ) := by
  classical
  intro S₀ h68 hS
  by_contra! hno
  obtain ⟨S, hSS, hc⟩ := exists_subset_card_eq h68
  have gp : ES7.GeneralPosition S := Bridge.generalPosition_of fun a ha b hb c hc => hS a (hSS ha) b (hSS hb) c (hSS hc)
  have avoid : ¬ ES7.HasHeptagon S := fun ⟨T, h1, h2, h3⟩ => hno T (h1.trans hSS) h2 h3
  obtain ⟨F⟩ := ES7.makeFrame gp (card_pos.1 (by omega))
  have hQ : #F.Q = 67 := by have := F.size; omega
  let e : Fin 67 ≃o ↥F.Q := F.Q.orderIsoOfFin hQ
  have hu : (univ : Finset (Fin 67)).map e.toEquiv.toEmbedding = univ := by ext v; simp
  obtain ⟨T, hT, hA⟩ := transversal (pull e (Bridge.cupOf F)) (Bridge.planar_frame gp e)
    ((noCup_pull e (cup := col (Bridge.cupOf F) false)).2 (by rw [hu]; exact Bridge.noCap gp avoid univ))
    (by
      intro A _ B _ hAc hBc a z haz haA hzA haB hzB hAl hBl
      have h := Bridge.noSeven gp avoid univ (A.map e.toEquiv.toEmbedding) (subset_univ _)
        (B.map e.toEquiv.toEmbedding) (subset_univ _) ((isCup_pull e).1 hAc) ?_ (e a) (e z) (e.lt_iff_lt.2 haz)
        (mem_map_of_mem _ haA) (mem_map_of_mem _ hzA) (mem_map_of_mem _ haB) (mem_map_of_mem _ hzB) ?_ ?_
      · rwa [card_map, card_map] at h
      · intro x hx y hy w hw hxy hyw
        obtain ⟨x, hx', rfl⟩ := mem_map.1 hx
        obtain ⟨y, hy', rfl⟩ := mem_map.1 hy
        obtain ⟨w, hw', rfl⟩ := mem_map.1 hw
        exact hBc x hx' y hy' w hw' (e.lt_iff_lt.1 hxy) (e.lt_iff_lt.1 hyw)
      · intro v hv
        obtain ⟨v, hv', rfl⟩ := mem_map.1 hv
        exact ⟨e.le_iff_le.2 (hAl v hv').1, e.le_iff_le.2 (hAl v hv').2⟩
      · intro v hv
        obtain ⟨v, hv', rfl⟩ := mem_map.1 hv
        exact ⟨e.le_iff_le.2 (hBl v hv').1, e.le_iff_le.2 (hBl v hv').2⟩)
  -- the points outside the transversal
  let K : Finset ↥F.Q := (Tᶜ).map e.toEquiv.toEmbedding
  have hK : ∀ c, NoCup (col (Bridge.cupOf F) c) 6 K := by
    intro c
    cases c with
    | false => exact (Bridge.noCap gp avoid univ).subset (subset_univ _)
    | true =>
      refine noCup_true.2 ((noCup_pull e).1 fun A hAT hAc h6 => ?_)
      obtain ⟨t, htA, htT⟩ := hA A hAc h6
      exact (mem_compl.1 (hAT htA)) htT
  have h44 : #K ≤ 44 := (Bridge.card_up K).symm.trans_le
    (Bridge.frameFacts_of_formulas (t24_of_kept hk) (s23_of_kept hk) (f69_of_kept hk) F gp avoid _
      ((Bridge.balanced_iff gp).2 hK)).bound44
  have h1 : #K = 67 - #T := by rw [card_map, card_compl, Fintype.card_fin]
  omega

end Heptagon
