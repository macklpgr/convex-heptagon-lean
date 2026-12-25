/-
Copyright (c) 2026 Wilhelm Klopp. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AI systems (Claude, by Anthropic), directed by Wilhelm Klopp
-/
module

public import Heptagon.Cover22.SoundMain
public import Heptagon.Cover22.Convex

/-!
# The 22-point theorem in plain words, and 68 points

After "Twenty-two points meet every six-cup, and an upper bound for the convex heptagon problem" (hexagonmath.org/2612.07752).

`exists_transversal_22`: a finite set of points of the plane with different abscissae, no three on a line, without 7 points in
convex position and without a 6-cap has at most 22 points that meet all its 6-cups. `Heptagon.sixtyEight`: every 68 points, no
three on a line, contain 7 points in convex position. The only hypotheses are that propositional formulas are unsatisfiable: the
153 formulas of the list `rows`, and for the second theorem the 62 formulas of the list `kept`.
-/

@[expose] public section

open Finset

namespace Heptagon.Cover22

/-- The points of a finite set with different abscissae, numbered from left to right. -/
theorem exists_numbering (Q : Finset (ℝ × ℝ)) (hx : ∀ a ∈ Q, ∀ b ∈ Q, a ≠ b → a.1 ≠ b.1) :
    ∃ p : Fin #Q → ℝ × ℝ, (StrictMono fun i => (p i).1) ∧ (∀ i, p i ∈ Q) ∧ ∀ q ∈ Q, ∃ i, p i = q := by
  classical
  have hinj : Set.InjOn Prod.fst (Q : Set (ℝ × ℝ)) := fun a ha b hb h => by
    by_contra hne
    exact hx a ha b hb hne h
  have hc : #(Q.image Prod.fst) = #Q := card_image_of_injOn hinj
  let e := (Q.image Prod.fst).orderIsoOfFin hc
  have he : ∀ i, ∃ q ∈ Q, q.1 = (e i : ℝ) := fun i => mem_image.1 (e i).2
  choose p hp hpe using he
  refine ⟨p, fun i j hij => ?_, hp, fun q hq => ?_⟩
  · simp only [hpe]
    exact e.strictMono hij
  · obtain ⟨i, hi⟩ := e.surjective ⟨q.1, mem_image_of_mem _ hq⟩
    exact ⟨i, hinj (hp i) hq (by rw [hpe, hi])⟩

/-- **The 22-point theorem.** At most 22 points meet all 6-cups, provided that the 153 formulas are unsatisfiable. -/
theorem exists_transversal_22 (h : ∀ R ∈ rows, Cnf.Unsat (formula R)) (Q : Finset (ℝ × ℝ))
    (hx : ∀ a ∈ Q, ∀ b ∈ Q, a ≠ b → a.1 ≠ b.1)
    (hl : ∀ a ∈ Q, ∀ b ∈ Q, ∀ c ∈ Q, a ≠ b → a ≠ c → b ≠ c → ¬ Collinear ℝ {a, b, c})
    (h7 : ¬ ∃ T ⊆ Q, #T = 7 ∧ ConvexIndependent ℝ ((↑) : T → ℝ × ℝ))
    (h6 : ¬ ∃ C ⊆ Q, #C = 6 ∧ CapPts C) :
    ∃ T ⊆ Q, #T ≤ 22 ∧ ∀ A ⊆ Q, #A = 6 → CupPts A → ∃ t ∈ A, t ∈ T := by
  classical
  obtain ⟨p, hmono, hpQ, hpS⟩ := exists_numbering Q hx
  have hinj : Function.Injective p := fun i j hij => hmono.injective (by simp only [hij])
  have gp : ∀ i j k, i < j → j < k → ¬ Collinear ℝ {p i, p j, p k} := fun i j k hij hjk =>
    hl _ (hpQ i) _ (hpQ j) _ (hpQ k) (hinj.ne hij.ne) (hinj.ne (hij.trans hjk).ne) (hinj.ne hjk.ne)
  have hlt : ∀ {i j}, (p i).1 < (p j).1 ↔ i < j := fun {i j} => hmono.lt_iff_lt
  -- subsets of the numbers and subsets of the points
  have himg : ∀ B : Finset (Fin #Q), B.image p ⊆ Q := fun B x hB => by
    obtain ⟨i, _, rfl⟩ := mem_image.1 hB
    exact hpQ i
  have hcard : ∀ B : Finset (Fin #Q), #(B.image p) = #B := fun B => card_image_of_injective _ hinj
  have hS : NoSeven (signs p) univ := (noSeven_iff hmono gp).2 fun ⟨T, hT, h1, h2⟩ => h7 ⟨T, fun x hxT => by
    obtain ⟨i, rfl⟩ := hT hxT
    exact hpQ i, h1, h2⟩
  have hC : NoCup (Heptagon.col (signs p) false) 6 univ := fun B _ hB hc => h6 ⟨B.image p, himg B, by rw [hcard, hc], by
    intro a ha b hb c hc hab hbc
    obtain ⟨i, hi, rfl⟩ := mem_image.1 ha
    obtain ⟨j, hj, rfl⟩ := mem_image.1 hb
    obtain ⟨k, hk, rfl⟩ := mem_image.1 hc
    have h1 := isCap_col.1 hB i hi j hj k hk (hlt.1 hab) (hlt.1 hbc)
    have h2 := mt (ptCup_iff hab hbc).2 h1
    refine lt_of_le_of_ne (not_lt.1 h2) fun h3 => gp i j k (hlt.1 hab) (hlt.1 hbc) (Bridge.collinear_of_det
      (hinj.ne (hlt.1 hab).ne) ?_)
    rw [div_eq_div_iff (sub_pos.2 hbc).ne' (sub_pos.2 hab).ne'] at h3
    simp only [ES7.det]
    linear_combination h3⟩
  obtain ⟨T, hT, hA⟩ := transversal_22_of_unsat h (signs p) (planar_signs hmono gp) hC hS
  refine ⟨T.image p, himg T, by rw [hcard]; exact hT, fun A hAQ h6A hcA => ?_⟩
  obtain ⟨t, htA, htT⟩ := hA (univ.filter fun i => p i ∈ A) (fun i hi j hj k hk hij hjk =>
    (ptCup_iff (hlt.2 hij) (hlt.2 hjk)).2 (hcA _ (mem_filter.1 hi).2 _ (mem_filter.1 hj).2 _ (mem_filter.1 hk).2
      (hlt.2 hij) (hlt.2 hjk))) (by
    rw [← h6A, ← hcard]
    congr 1
    ext x
    constructor
    · intro hx'
      obtain ⟨i, hi, rfl⟩ := mem_image.1 hx'
      exact (mem_filter.1 hi).2
    · intro hx'
      obtain ⟨i, rfl⟩ := hpS x (hAQ hx')
      exact mem_image_of_mem _ (mem_filter.2 ⟨mem_univ _, hx'⟩))
  exact ⟨p t, (mem_filter.1 htA).2, mem_image_of_mem _ htT⟩

end Heptagon.Cover22

namespace Heptagon

/-- **68 points, from unsatisfiable formulas only.** Every set of at least 68 points of the plane, no three on a line,
contains seven points in convex position, provided that the 153 formulas of the list `Cover22.rows` and the 62 formulas of the list
`kept` are unsatisfiable. -/
theorem sixtyEight (h153 : ∀ R ∈ Cover22.rows, Cnf.Unsat (Cover22.formula R)) (h62 : ∀ x ∈ kept, x.IsUnsat) :
    ∀ S : Finset (ℝ × ℝ), 68 ≤ #S →
      (∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a ≠ b → a ≠ c → b ≠ c → ¬ Collinear ℝ {a, b, c}) →
      ∃ T ⊆ S, #T = 7 ∧ ConvexIndependent ℝ ((↑) : T → ℝ × ℝ) :=
  sixtyEight_from_transversal' (Cover22.exists_transversal_22 h153) h62

end Heptagon
