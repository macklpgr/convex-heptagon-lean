/-
Copyright (c) 2026 Wilhelm Klopp. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AI systems (Claude, by Anthropic), directed by Wilhelm Klopp
-/
module

public import Heptagon.Cover21.Minimal
public import Heptagon.Cover21.Select

/-!
# The hypothesis `Flows` holds

After "Twenty-one points meet every six-cup, and ES(7) at most 66" (hexagonmath.org/2612.07818).

`flows : Flows`: the selections used in the reduction, from the slope network with quotas and the sorting (`Select.lean`).
-/

@[expose] public section

open Finset

namespace Heptagon.Cover21

open FourCap Cover22

section
variable {P : Type*} [LinearOrder P] {cup : P → P → P → Prop} [∀ a b c, Decidable (cup a b c)] {Q : Finset P} {F : Finset (Finset P)}

theorem Hits.need (h : Hits cup Q F) : Need cup Q F where
  six := h.six
  all := h.all
  startB := fun S hS hne T hT => h.start S hS hne T fun D hD ⟨x, h1, h2, h3⟩ => hT D (mem_withS.2 ⟨hD, x, ⟨h1, h2⟩, h3⟩)
  endB := fun S hS hne T hT => h.last S hS hne T fun D hD ⟨x, h1, h2, h3⟩ => hT D (mem_withE.2 ⟨hD, x, ⟨h1, h2⟩, h3⟩)

variable {k : ℕ} {r : Fin k → Fin 6 → P}

theorem sLabs_eq (h : Sel cup Q F r) (hc : ∀ c ∈ (starts F).image (lab cup Q), ∃ i, lab cup Q (r i 0) = c) :
    sLabs cup Q r = (starts F).image (lab cup Q) := by
  ext c
  refine ⟨fun h1 => ?_, fun h1 => mem_sLabs.2 (hc c h1)⟩
  obtain ⟨j, rfl⟩ := mem_sLabs.1 h1
  exact mem_image_of_mem _ (h.six j).start

theorem eLabs_eq (h : Sel cup Q F r) (hc : ∀ c ∈ (ends F).image (labR cup Q), ∃ i, labR cup Q (r i 5) = c) :
    eLabs cup Q r = (ends F).image (labR cup Q) := by
  ext c
  refine ⟨fun h1 => ?_, fun h1 => mem_eLabs.2 (hc c h1)⟩
  obtain ⟨j, rfl⟩ := mem_eLabs.1 h1
  exact mem_image_of_mem _ (h.six j).last

/-- Two paths with the label of `x`: one of them does not begin at `x`. -/
theorem Sel.rep_start (h : Sel cup Q F r) {x : P} (hx : ∃ i j, i ≠ j ∧ lab cup Q (r i 0) = lab cup Q x ∧ lab cup Q (r j 0) = lab cup Q x) :
    ∃ j, r j 0 ≠ x ∧ lab cup Q (r j 0) = lab cup Q x := by
  obtain ⟨i, j, hij, h1, h2⟩ := hx
  by_cases e : r i 0 = x
  · exact ⟨j, fun e' => h.ang.start_ne i j hij (e.trans e'.symm), h2⟩
  · exact ⟨i, e, h1⟩

theorem Sel.rep_end (h : Sel cup Q F r) {x : P} (hx : ∃ i j, i ≠ j ∧ labR cup Q (r i 5) = labR cup Q x ∧ labR cup Q (r j 5) = labR cup Q x) :
    ∃ j, r j 5 ≠ x ∧ labR cup Q (r j 5) = labR cup Q x := by
  obtain ⟨i, j, hij, h1, h2⟩ := hx
  by_cases e : r i 5 = x
  · exact ⟨j, fun e' => h.ang.end_ne i j hij (e.trans e'.symm), h2⟩
  · exact ⟨i, e, h1⟩

end

/-- **The selections of the slope network.** -/
theorem flows : Flows where
  plain := fun P _ _ cup _ Q F A hF k hk => exists_sel A hF hk
  full := fun P _ _ cup _ Q F A h x hx p hp => by
    obtain ⟨r, h1, h2, h3, h4, h5, h6, h7⟩ := h.need.exists_sel A hx hp
    exact ⟨r, h1, h2, h3, sLabs_eq h1 h4, eLabs_eq h1 h5, h1.rep_start h6, h1.rep_end h7⟩
  two := fun P _ _ cup _ Q F A h D₀ hD₀ x hx hx' hdis y hy hyx p hp => by
    obtain ⟨r, h1, h2, h2', h3, h4, h5, h6, h7⟩ := h.need.exists_sel_two A hD₀ hdis ⟨hx, hx'⟩ hy hyx hp
    exact ⟨r, h1, h2, h2', h3, sLabs_eq h1 h4, eLabs_eq h1 h5, h1.rep_start h6, h1.rep_end h7⟩
  quota := fun P _ _ cup _ Q F A hF α β hαβ hlab qa qb ha hb hab => by
    classical
    let q : ℕ × ℕ → ℕ := fun c => (if c = α then qa else 0) + if c = β then qb else 0
    have hsum : ∀ B : Finset (ℕ × ℕ), ∑ c ∈ B, q c = (if α ∈ B then qa else 0) + if β ∈ B then qb else 0 := fun B => by
      rw [sum_add_distrib, sum_ite_eq', sum_ite_eq']
    have hqα : q α = qa := by simp [q, hαβ]
    have hqβ : q β = qb := by simp [q, hαβ.symm]
    -- a class without members has quota 0
    have za : α ∉ (ends F).image (labR cup Q) → qa = 0 := fun h => by
      have := ha ∅ fun D hD ⟨x, h1, h2, h3⟩ => absurd (mem_image.2 ⟨x, mem_ends.2 ⟨D, hD, h1, h2⟩, h3⟩) h
      simpa using this
    have zb : β ∉ (ends F).image (labR cup Q) → qb = 0 := fun h => by
      have := hb ∅ fun D hD ⟨x, h1, h2, h3⟩ => absurd (mem_image.2 ⟨x, mem_ends.2 ⟨D, hD, h1, h2⟩, h3⟩) h
      simpa using this
    obtain ⟨r, h1, h2⟩ := exists_sel_ends A hF q (k := qa + qb) (by
      rw [hsum]
      split_ifs with c1 c2 c2
      · rfl
      · rw [zb c2]
      · rw [za c1]
      · rw [za c1, zb c2]) (by
      intro B _ T hT
      rw [hsum]
      have hT' : ∀ D ∈ F, ∀ x ∈ D, (∀ d ∈ D, d ≤ x) → labR cup Q x ∈ B → ∃ v ∈ D, v ∈ T := fun D hD x h1 h2 h3 =>
        hT D (mem_withE.2 ⟨hD, x, ⟨h1, h2⟩, h3⟩)
      split_ifs with c1 c2 c2
      · refine hab T fun D hD => ?_
        obtain ⟨r, -, -, -, h5⟩ := exists_seq hF hD
        refine hT' D hD _ h5.1 h5.2 ?_
        rcases hlab _ (ends_of_isLast hD h5) with e | e <;> rw [e] <;> assumption
      · exact ha T fun D hD ⟨x, h1, h2, h3⟩ => hT' D hD x h1 h2 (h3 ▸ c1)
      · rw [zero_add]
        exact hb T fun D hD ⟨x, h1, h2, h3⟩ => hT' D hD x h1 h2 (h3 ▸ c2)
      · exact Nat.zero_le _)
    have none : ∀ c, c ∉ (ends F).image (labR cup Q) → #(univ.filter fun j => labR cup Q (r j 5) = c) = 0 := fun c hc =>
      card_eq_zero.2 (filter_eq_empty_iff.2 fun j _ e => hc (e ▸ mem_image_of_mem _ (h1.six j).last))
    refine ⟨r, h1, ?_, ?_⟩
    · by_cases c : α ∈ (ends F).image (labR cup Q)
      · rw [h2 α c, hqα]
      · rw [none α c, za c]
    · by_cases c : β ∈ (ends F).image (labR cup Q)
      · rw [h2 β c, hqβ]
      · rw [none β c, zb c]

end Heptagon.Cover21
