/-
Copyright (c) 2026 Wilhelm Klopp. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AI systems (Claude, by Anthropic), directed by Wilhelm Klopp
-/
module

public import Heptagon.Plane
public import Heptagon.Glue
public import Heptagon.FourCap
public import Heptagon.KeptFacts
public import Heptagon.Ballot

/-!
# Signs moved along an order isomorphism
-/

@[expose] public section

open Finset

namespace Heptagon

section Iso

variable {P P' : Type*} [LinearOrder P] [LinearOrder P'] (e : P ≃o P') {cup : P' → P' → P' → Prop}

/-- The signs moved along an order isomorphism. -/
def pull (cup : P' → P' → P' → Prop) : P → P → P → Prop := fun a b c => cup (e a) (e b) (e c)

theorem isCup_pull {A : Finset P} : IsCup (pull e cup) A ↔ IsCup cup (A.map e.toEquiv.toEmbedding) := by
  constructor
  · intro h a ha b hb c hc hab hbc
    obtain ⟨a, ha', rfl⟩ := mem_map.1 ha
    obtain ⟨b, hb', rfl⟩ := mem_map.1 hb
    obtain ⟨c, hc', rfl⟩ := mem_map.1 hc
    exact h a ha' b hb' c hc' (e.lt_iff_lt.1 hab) (e.lt_iff_lt.1 hbc)
  · intro h a ha b hb c hc hab hbc
    exact h _ (mem_map_of_mem _ ha) _ (mem_map_of_mem _ hb) _ (mem_map_of_mem _ hc) (e.lt_iff_lt.2 hab)
      (e.lt_iff_lt.2 hbc)

/-- Every subset of an image is an image. -/
theorem exists_map {X : Finset P} {A : Finset P'} (h : A ⊆ X.map e.toEquiv.toEmbedding) :
    ∃ B ⊆ X, A = B.map e.toEquiv.toEmbedding := subset_map_iff.1 h

theorem noCup_pull {s : ℕ} {X : Finset P} : NoCup (pull e cup) s X ↔ NoCup cup s (X.map e.toEquiv.toEmbedding) := by
  constructor
  · intro h A hA hc
    obtain ⟨B, hB, rfl⟩ := exists_map e hA
    rw [card_map]
    exact h B hB ((isCup_pull e).2 hc)
  · intro h A hA hc
    rw [← card_map e.toEquiv.toEmbedding]
    exact h _ (map_subset_map.2 hA) ((isCup_pull e).1 hc)

end Iso

end Heptagon
