/-
Copyright (c) 2026 Wilhelm Klopp. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AI systems (Claude, by Anthropic), directed by Wilhelm Klopp
-/
module

public import Heptagon.Cover22.FactsSplit
public import Heptagon.Cover22.Interface

/-!
# Clause groups `tagbudget`, `degrees`, `cycle`, `fans`

After "Twenty-two points meet every six-cup, and an upper bound for the convex heptagon problem" (hexagonmath.org/2612.07752).

Counting of labels, independent of names of variables: `M` is the set of the markers (role, label) that occur, `U` the set of all
twelve markers.
-/

set_option linter.unusedSectionVars false

@[expose] public section

open Finset

namespace Heptagon.Cover22

section Count

variable {β : Type*} [DecidableEq β]

/-- `tagbudget`: among `limit + 1` markers one does not occur. -/
theorem budget_clause {M S : Finset β} {limit : ℕ} (hM : #M ≤ limit) (hS : #S = limit + 1) : ∃ m ∈ S, m ∉ M := by
  by_contra! h
  have := card_le_card (show S ⊆ M from h)
  omega

/-- `degrees`, last clauses: among `#U - budget + 1` markers one occurs. -/
theorem degrees_clause {M S U : Finset β} {budget : ℕ} (hMU : M ⊆ U) (hSU : S ⊆ U) (hM : budget ≤ #M)
    (hS : #S = #U - budget + 1) : ∃ m ∈ S, m ∈ M := by
  by_contra! h
  have h1 : Disjoint S M := disjoint_left.2 h
  have h2 := card_le_card (union_subset hSU hMU)
  rw [card_union_of_disjoint h1] at h2
  have := card_le_card hMU
  omega

/-- The number of entries `a` in a list is the number of places with `a`. -/
theorem count_ofFn {k : ℕ} (f : Fin k → β) (a : β) : (List.ofFn f).count a = #(univ.filter fun i => a = f i) := by
  rw [← Multiset.coe_count, ← Fin.univ_val_map, Multiset.count_map]
  rfl

theorem count_get (l : List β) (a : β) : l.count a = #(univ.filter fun i => a = l.get i) := by
  conv_lhs => rw [← List.ofFn_get l]
  exact count_ofFn _ a

/-- `degrees` and `cycle`: an entry that occurs at least twice occurs at another place. -/
theorem exists_other {l : List β} {i : Fin l.length} (h : 2 ≤ l.count (l.get i)) : ∃ j, j ≠ i ∧ l.get j = l.get i := by
  rw [count_get] at h
  obtain ⟨j, hj, hne⟩ := exists_mem_ne (lt_of_lt_of_le one_lt_two h) i
  exact ⟨j, hne, (mem_filter.1 hj).2.symm⟩

theorem exists_other_ofFn {k : ℕ} {f : Fin k → β} {i : Fin k} (h : 2 ≤ (List.ofFn f).count (f i)) :
    ∃ j, j ≠ i ∧ f j = f i := by
  rw [count_ofFn] at h
  obtain ⟨j, hj, hne⟩ := exists_mem_ne (lt_of_lt_of_le one_lt_two h) i
  exact ⟨j, hne, (mem_filter.1 hj).2.symm⟩

/-- `cycle`: no label occurs three times. -/
theorem not_three {k : ℕ} {f : Fin k → β} {a b c : Fin k} (h : (List.ofFn f).count (f a) ≤ 2) (hab : a ≠ b)
    (hac : a ≠ c) (hbc : b ≠ c) (h1 : f b = f a) (h2 : f c = f a) : False := by
  rw [count_ofFn] at h
  have h3 : ({a, b, c} : Finset (Fin k)) ⊆ univ.filter fun i => f a = f i := fun i hi => by
    simp only [mem_insert, mem_singleton] at hi
    rw [mem_filter]
    rcases hi with rfl | rfl | rfl
    · exact ⟨mem_univ _, rfl⟩
    · exact ⟨mem_univ _, h1.symm⟩
    · exact ⟨mem_univ _, h2.symm⟩
  have h4 := card_le_card h3
  rw [card_eq_three.2 ⟨a, b, c, hab, hac, hbc, rfl⟩] at h4
  omega

end Count

section Fans

variable {P : Type*} [LinearOrder P] {cup : P → P → P → Prop} [∀ a b c, Decidable (cup a b c)] {Q : Finset P}

/-- **`fans`.** `active i j`: some named live point `h` before `i` gives a cup `h, i, j`. With four different second vertices on
the other side the clause `¬ active ∨ ¬ s[i][j][k] ∨ ¬ D(i,j,3) ∨ ¬ D(j,k,2)` holds. -/
theorem fans_clause {F : Finset (Finset P)} {H : P} (hs : SideFacts cup Q F H) {m : ℕ} (hm : 4 ≤ m)
    {b : Fin m → P} (hb : Function.Injective b) (hb' : ∀ v, ∃ r, SixIn cup (right F H) r ∧ r 1 = b v)
    {h i j k : P} (h1 : h ∈ pts F) (h2 : i ∈ pts F) (h3 : j ∈ pts F) (h4 : k ∈ pts F) (hhi : h < i) (hij : i < j)
    (hjk : j < k) (hkH : k < H) (c1 : sgn cup h i j) (c2 : sgn cup i j k) :
    ¬ (3 ≤ rk (FourCap.neg cup) Q i j ∧ 2 ≤ rk (FourCap.neg cup) Q j k) :=
  hs.no_fan (univ.image b) (by rwa [card_image_of_injective _ hb, card_univ, Fintype.card_fin])
    (fun s hs => by
      obtain ⟨v, _, rfl⟩ := mem_image.1 hs
      exact hb' v)
    h h1 i h2 j h3 k h4 hhi hij hjk hkH ((sg_iff hhi hij).1 c1) ((sg_iff hij hjk).1 c2)

end Fans

end Heptagon.Cover22
