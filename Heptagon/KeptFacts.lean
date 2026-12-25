/-
Copyright (c) 2026 Wilhelm Klopp. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AI systems (Claude, by Anthropic), directed by Wilhelm Klopp
-/
module

public import Heptagon.Glue
public import Heptagon.FourCap

/-!
# The theorem of Erdős and Szekeres for cups and caps

Without cups of `k + 2` and caps of `l + 2` points there are at most `(k + l).choose k` points, for signs with the four-point rule.
-/

@[expose] public section

open Finset

namespace Heptagon

variable {P : Type*} [LinearOrder P]

variable {cup : P → P → P → Prop}

/-! ### The cup and cap theorem -/

/-- A cup `B` and a cap `D` (or the other way round) with the last point of `B` equal to the first of `D`:
one of them can be prolonged by a point of the other. -/
theorem prolong (hr : FourPointRule cup) {c : Bool} {B D : Finset P} {v : P}
    (hB : IsCup (col cup c) B) (hvB : v ∈ B) (hBv : ∀ b ∈ B, b ≤ v) (hB2 : 2 ≤ #B)
    (hD : IsCup (col cup (!c)) D) (hvD : v ∈ D) (hDv : ∀ d ∈ D, v ≤ d) (hD2 : 2 ≤ #D) :
    (∃ b ∈ D, b ∉ B ∧ IsCup (col cup c) (insert b B)) ∨
      ∃ p ∈ B, p ∉ D ∧ IsCup (col cup (!c)) (insert p D) := by
  have ha1 := card_erase_of_mem hvB
  have hb1 := card_erase_of_mem hvD
  obtain ⟨p, hpE, hplast⟩ := exists_last (card_pos.1 (by omega : 0 < #(B.erase v)))
  obtain ⟨b, hbE, hbfirst⟩ := exists_first (card_pos.1 (by omega : 0 < #(D.erase v)))
  have hpB := mem_of_mem_erase hpE
  have hbD := mem_of_mem_erase hbE
  have hpv : p < v := lt_of_le_of_ne (hBv p hpB) (ne_of_mem_erase hpE)
  have hvb : v < b := lt_of_le_of_ne (hDv b hbD) (ne_of_mem_erase hbE).symm
  by_cases h : col cup c p v b
  · refine Or.inl ⟨b, hbD, fun h' => absurd (hBv b h') (not_le.2 hvb), ?_⟩
    refine hB.insert_back (hr.col c) hpB hvB hpv hvb (fun d hd => ?_) h
    by_cases h' : d = v
    · exact Or.inl h'
    · exact Or.inr (hplast d (mem_erase.2 ⟨h', hd⟩))
  · have h' : col cup (!c) p v b := by
      revert h
      cases c <;> simp [col]
    refine Or.inr ⟨p, hpB, fun h' => absurd (hDv p h') (not_le.2 hpv), ?_⟩
    refine hD.insert_front (hr.col (!c)) hvD hbD hvb hpv (fun d hd => ?_) h'
    by_cases h' : d = v
    · exact Or.inl h'
    · exact Or.inr (hbfirst d (mem_erase.2 ⟨h', hd⟩))

theorem NoCup.subset {cup : P → P → P → Prop} {s : ℕ} {S T : Finset P} (h : NoCup cup s T) (hST : S ⊆ T) :
    NoCup cup s S := fun A hA => h A (hA.trans hST)

theorem card_le_one_of_noCup_two {cup : P → P → P → Prop} {X : Finset P} (h : NoCup cup 2 X) : #X ≤ 1 := by
  by_contra hc
  obtain ⟨a, ha, b, hb, hab⟩ := one_lt_card.1 (not_le.1 hc)
  exact h {a, b} (insert_subset ha (singleton_subset_iff.2 hb)) FourCap.isCup_pair (card_pair hab)

/-- **Erdős–Szekeres.** Without cups of `k + 2` and caps of `l + 2` points there are at most
`(k + l).choose k` points. -/
theorem card_le_of_noCup_noCap (hr : FourPointRule cup) (k : ℕ) : ∀ (l : ℕ) (X : Finset P),
    NoCup (col cup true) (k + 2) X → NoCup (col cup false) (l + 2) X → #X ≤ (k + l).choose k := by
  classical
  induction k with
  | zero => intro l X h1 _; simpa using card_le_one_of_noCup_two h1
  | succ k ihk =>
    intro l
    induction l with
    | zero => intro X _ h2; simpa using card_le_one_of_noCup_two h2
    | succ l ihl =>
      intro X h1 h2
      set A := X.filter fun v => ∃ B ⊆ X, IsCup (col cup true) B ∧ #B = k + 2 ∧ v ∈ B ∧ ∀ b ∈ B, b ≤ v
        with hA
      have hAX : A ⊆ X := filter_subset _ _
      have c1 : #(X \ A) ≤ (k + (l + 1)).choose k := by
        refine ihk (l + 1) _ (fun B hB hBc hBk => ?_) (h2.subset sdiff_subset)
        obtain ⟨v, hv, hlast⟩ := exists_last (card_pos.1 (by omega : 0 < #B))
        exact (mem_sdiff.1 (hB hv)).2 (mem_filter.2
          ⟨(mem_sdiff.1 (hB hv)).1, B, hB.trans sdiff_subset, hBc, hBk, hv, hlast⟩)
      have c2 : #A ≤ (k + 1 + l).choose (k + 1) := by
        refine ihl A (h1.subset hAX) fun D hD hDc hDl => ?_
        obtain ⟨v, hv, hfirst⟩ := exists_first (card_pos.1 (by omega : 0 < #D))
        obtain ⟨_, B, hBX, hBc, hBk, hvB, hBv⟩ := mem_filter.1 (hD hv)
        rcases prolong hr hBc hvB hBv (by omega) hDc hv hfirst (by omega) with
          ⟨b, hb, hbB, h⟩ | ⟨p, hp, hpD, h⟩
        · exact h1 _ (insert_subset (hAX (hD hb)) hBX) h (by rw [card_insert_of_notMem hbB]; omega)
        · exact h2 _ (insert_subset (hBX hp) (hD.trans hAX)) h
            (by rw [card_insert_of_notMem hpD]; omega)
      have h3 := card_sdiff_add_card_eq_card hAX
      have h4 : (k + 1 + (l + 1)).choose (k + 1)
          = (k + (l + 1)).choose k + (k + 1 + l).choose (k + 1) := by
        rw [show k + 1 + (l + 1) = (k + l + 1) + 1 by omega, Nat.choose_succ_succ,
          show k + (l + 1) = k + l + 1 by omega, show k + 1 + l = k + l + 1 by omega]
      omega

end Heptagon
