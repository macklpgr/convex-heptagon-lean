/-
Copyright (c) 2026 Wilhelm Klopp. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AI systems (Claude, by Anthropic), directed by Wilhelm Klopp
-/
module

public import Heptagon.Cover21.Interface

/-!
# Dropping paths of a selection

After "Twenty-one points meet every six-cup, and ES(7) at most 66" (hexagonmath.org/2612.07818); section 7 of check/proof.md, "Deletion and sorting".

`trim`: from `n + 1` or more paths with `n` labels one can keep any number `m ≥ n + 1` of them, with all labels, both prescribed paths, a repeat of
each of the two prescribed labels, and one more prescribed path. (The text has `n + 2` here and gets `n + 1` in check/details/stage.md by a
second count. The bound `n + 1` holds in general, because the first prescribed path can also be the representative of its end label.)

`Quota.sub`: the selection on a set of indices. `count_double`: "At K=8 this would require ≥2b−1=9 paths."
-/

@[expose] public section

open Finset

namespace Heptagon.Cover21

open FourCap Cover22

/-! ### Representatives -/

section Reps

variable {ι : Type*} [DecidableEq ι]

/-- Representatives of all values of `f` on `I` that contain `W`: at most `#W` more than the values not in use on `W`. -/
theorem exists_reps (f : ι → ℕ × ℕ) {I W : Finset ι} (hW : W ⊆ I) :
    ∃ S, W ⊆ S ∧ S ⊆ I ∧ S.image f = I.image f ∧ #S + #(W.image f) ≤ #W + #(I.image f) := by
  have h : ∀ t : {t // t ∈ I.image f \ W.image f}, ∃ i ∈ I, f i = t := fun t => mem_image.1 (mem_sdiff.1 t.2).1
  choose g hg hg' using h
  refine ⟨W ∪ (I.image f \ W.image f).attach.image g, subset_union_left, union_subset hW fun i hi => ?_, ?_, ?_⟩
  · obtain ⟨t, _, rfl⟩ := mem_image.1 hi
    exact hg t
  · refine Subset.antisymm (image_subset_image (union_subset hW fun i hi => ?_)) fun t ht => ?_
    · obtain ⟨t, _, rfl⟩ := mem_image.1 hi
      exact hg t
    · by_cases h1 : t ∈ W.image f
      · exact image_subset_image subset_union_left h1
      · have h2 := mem_sdiff.2 ⟨ht, h1⟩
        exact mem_image.2 ⟨g ⟨t, h2⟩, mem_union_right _ (mem_image_of_mem _ (mem_attach _ _)), hg' _⟩
  · have h1 := card_union_le W ((I.image f \ W.image f).attach.image g)
    have h2 := card_image_le (s := (I.image f \ W.image f).attach) (f := g)
    rw [card_attach, card_sdiff_of_subset (image_subset_image hW)] at h2
    have h3 := card_le_card (image_subset_image (f := f) hW)
    omega

/-- One role: the prescribed element `x`, another one with its value, and one more prescribed element `b`; one more than the number of values. -/
theorem exists_reps_two (f : ι → ℕ × ℕ) {I : Finset ι} {x x' b : ι} (hx : x ∈ I) (hx' : x' ∈ I) (hb : b ∈ I) (hne : x' ≠ x)
    (he : f x' = f x) : ∃ S ⊆ I, x ∈ S ∧ b ∈ S ∧ (∃ i ∈ S, i ≠ x ∧ f i = f x) ∧ S.image f = I.image f ∧ #S ≤ #(I.image f) + 1 := by
  by_cases h1 : b = x
  · obtain ⟨S, h2, h3, h4, h5⟩ := exists_reps f (I := I) (W := {x, x'}) (by simp [insert_subset_iff, hx, hx'])
    refine ⟨S, h3, h2 (by simp), h1 ▸ h2 (by simp), ⟨x', h2 (by simp), hne, he⟩, h4, ?_⟩
    rw [image_insert, image_singleton, he, pair_eq_singleton, card_singleton, card_pair hne.symm] at h5
    omega
  by_cases h2 : f b = f x
  · obtain ⟨S, h3, h4, h5, h6⟩ := exists_reps f (I := I) (W := {x, b}) (by simp [insert_subset_iff, hx, hb])
    refine ⟨S, h4, h3 (by simp), h3 (by simp), ⟨b, h3 (by simp), h1, h2⟩, h5, ?_⟩
    rw [image_insert, image_singleton, h2, pair_eq_singleton, card_singleton, card_pair (Ne.symm h1)] at h6
    omega
  · obtain ⟨S, h3, h4, h5, h6⟩ := exists_reps f (I := I) (W := {x, x', b}) (by simp [insert_subset_iff, hx, hx', hb])
    refine ⟨S, h4, h3 (by simp), h3 (by simp), ⟨x', h3 (by simp), hne, he⟩, h5, ?_⟩
    have h7 : ({x, x', b} : Finset ι).image f = {f x, f b} := by
      rw [image_insert, image_insert, image_singleton, he, insert_eq_of_mem (mem_insert_self _ _)]
    rw [h7, card_pair (Ne.symm h2)] at h6
    have h8 : #({x, x', b} : Finset ι) ≤ 3 := card_le_three
    omega

/-- **Trimming.** `x`, `x'` carry the first prescribed label, `p`, `p'` the second one, `b` is one more path to be kept. -/
theorem trim (f g : ι → ℕ × ℕ) {I : Finset ι} {x x' p p' b : ι} (hx : x ∈ I) (hx' : x' ∈ I) (hp : p ∈ I) (hp' : p' ∈ I) (hb : b ∈ I)
    (hxx : x' ≠ x) (hf : f x' = f x) (hpp : p' ≠ p) (hg : g p' = g p) {m : ℕ} (hm : #(I.image f) + #(I.image g) + 1 ≤ m) (hmI : m ≤ #I) :
    ∃ T ⊆ I, #T = m ∧ T.image f = I.image f ∧ T.image g = I.image g ∧ x ∈ T ∧ p ∈ T ∧ b ∈ T ∧ (∃ i ∈ T, i ≠ x ∧ f i = f x) ∧
      ∃ i ∈ T, i ≠ p ∧ g i = g p := by
  obtain ⟨S, a1, a2, a3, a4, a5, a6⟩ := exists_reps_two f hx hx' hb hxx hf
  obtain ⟨S', b1, b2, b3, b4, b5, b6⟩ := exists_reps_two g hp hp' hx hpp hg
  have h1 : #(S ∪ S') ≤ m := by
    have h2 := card_union_add_card_inter S S'
    have h3 : 0 < #(S ∩ S') := card_pos.2 ⟨x, mem_inter.2 ⟨a2, b3⟩⟩
    omega
  obtain ⟨T, c1, c2, c3⟩ := exists_subsuperset_card_eq (union_subset a1 b1) h1 hmI
  have hS := subset_union_left.trans c1
  have hS' := subset_union_right.trans c1
  obtain ⟨i, i1, i2, i3⟩ := a4
  obtain ⟨j, j1, j2, j3⟩ := b4
  exact ⟨T, c2, c3, Subset.antisymm (image_subset_image c2) (a5 ▸ image_subset_image hS),
    Subset.antisymm (image_subset_image c2) (b5 ▸ image_subset_image hS'), hS a2, hS' b2, hS a3, ⟨i, hS i1, i2, i3⟩, ⟨j, hS' j1, j2, j3⟩⟩

/-- If every element outside `E` shares its value with another one, there are at least `2 #values - #E` elements. -/
theorem count_double (f : ι → ℕ × ℕ) {I E : Finset ι} (hE : E ⊆ I) (h : ∀ i ∈ I, i ∉ E → ∃ j ∈ I, j ≠ i ∧ f j = f i) :
    2 * #(I.image f) ≤ #I + #E := by
  have h1 : #I = ∑ t ∈ I.image f, #(I.filter fun i => f i = t) := card_eq_sum_card_image f I
  have h2 : #E = ∑ t ∈ I.image f, #(E.filter fun i => f i = t) :=
    card_eq_sum_card_fiberwise fun i hi => mem_coe.2 (mem_image_of_mem f (hE hi))
  rw [h1, h2, ← sum_add_distrib, mul_comm, ← smul_eq_mul, ← sum_const]
  refine sum_le_sum fun t ht => ?_
  obtain ⟨i, hi, rfl⟩ := mem_image.1 ht
  by_cases hiE : i ∈ E
  · have h3 : 0 < #(I.filter fun j => f j = f i) := card_pos.2 ⟨i, mem_filter.2 ⟨hi, rfl⟩⟩
    have h4 : 0 < #(E.filter fun j => f j = f i) := card_pos.2 ⟨i, mem_filter.2 ⟨hiE, rfl⟩⟩
    omega
  · obtain ⟨j, hj, hne, he⟩ := h i hi hiE
    have h3 : 1 < #(I.filter fun j => f j = f i) := one_lt_card.2 ⟨i, mem_filter.2 ⟨hi, rfl⟩, j, mem_filter.2 ⟨hj, he⟩, hne.symm⟩
    omega

end Reps

/-! ### Selections on a set of indices -/

section Sub

variable {P : Type*} [LinearOrder P] {cup : P → P → P → Prop} [∀ a b c, Decidable (cup a b c)] {Q : Finset P} {F : Finset (Finset P)}
  {k m : ℕ} {r : Fin k → Fin 6 → P}

/-- The paths with indices in `T`, in the same order. -/
def sub (r : Fin k → Fin 6 → P) (T : Finset (Fin k)) (h : #T = m) : Fin m → Fin 6 → P := fun j => r (T.orderEmbOfFin h j)

omit [LinearOrder P] in
theorem sub_mem {T : Finset (Fin k)} (h : #T = m) (j : Fin m) : ∃ i ∈ T, sub r T h j = r i := ⟨_, T.orderEmbOfFin_mem h j, rfl⟩

omit [LinearOrder P] in
theorem exists_sub {T : Finset (Fin k)} (h : #T = m) {i : Fin k} (hi : i ∈ T) : ∃ j, sub r T h j = r i := by
  have h1 : i ∈ Set.range (T.orderEmbOfFin h) := by rw [range_orderEmbOfFin]; exact hi
  obtain ⟨j, hj⟩ := h1
  exact ⟨j, congrArg r hj⟩

theorem _root_.Heptagon.Cover21.Sel.sub (h : Sel cup Q F r) {T : Finset (Fin k)} (hT : #T = m) : Sel cup Q F (sub r T hT) :=
  h.comp (T.orderEmbOfFin hT).strictMono

theorem sLabs_sub {T : Finset (Fin k)} (hT : #T = m) : sLabs cup Q (sub r T hT) = T.image fun j => lab cup Q (r j 0) := by
  ext t
  rw [mem_sLabs, mem_image]
  constructor
  · rintro ⟨j, rfl⟩
    exact ⟨_, T.orderEmbOfFin_mem hT j, rfl⟩
  · rintro ⟨i, hi, rfl⟩
    obtain ⟨j, hj⟩ := exists_sub (r := r) hT hi
    exact ⟨j, by rw [hj]⟩

theorem eLabs_sub {T : Finset (Fin k)} (hT : #T = m) : eLabs cup Q (sub r T hT) = T.image fun j => labR cup Q (r j 5) := by
  ext t
  rw [mem_eLabs, mem_image]
  constructor
  · rintro ⟨j, rfl⟩
    exact ⟨_, T.orderEmbOfFin_mem hT j, rfl⟩
  · rintro ⟨i, hi, rfl⟩
    obtain ⟨j, hj⟩ := exists_sub (r := r) hT hi
    exact ⟨j, by rw [hj]⟩

/-- `Quota` with the numbers of labels of the selection itself. -/
def Reps (cup : P → P → P → Prop) [∀ a b c, Decidable (cup a b c)] (Q : Finset P) (r : Fin k → Fin 6 → P) (x p : P) : Prop :=
  Quota cup Q r x p #(sLabs cup Q r) #(eLabs cup Q r)

/-- **Trimming a selection**: from the paths with indices in `I`, which contain `x`, `p` in their roles and repeats of both labels, one may keep any number `m`
of paths that is at least the number of labels plus one. `b` is a path to be kept. -/
theorem trim_sel (h : Sel cup Q F r) {x p : P} {I : Finset (Fin k)} {i₀ i₁ j₀ j₁ b : Fin k} (hi₀ : i₀ ∈ I) (hi₁ : i₁ ∈ I) (hj₀ : j₀ ∈ I)
    (hj₁ : j₁ ∈ I) (hb : b ∈ I) (e₀ : r i₀ 0 = x) (e₁ : r i₁ 0 ≠ x) (l₁ : lab cup Q (r i₁ 0) = lab cup Q x) (f₀ : r j₀ 5 = p)
    (f₁ : r j₁ 5 ≠ p) (m₁ : labR cup Q (r j₁ 5) = labR cup Q p) {m : ℕ}
    (hm : #(I.image fun j => lab cup Q (r j 0)) + #(I.image fun j => labR cup Q (r j 5)) + 1 ≤ m) (hmI : m ≤ #I) :
    ∃ T ⊆ I, ∃ hT : #T = m, b ∈ T ∧ i₀ ∈ T ∧ j₀ ∈ T ∧ Sel cup Q F (sub r T hT) ∧ Reps cup Q (sub r T hT) x p ∧
      sLabs cup Q (sub r T hT) = (I.image fun j => lab cup Q (r j 0)) ∧ eLabs cup Q (sub r T hT) = I.image fun j => labR cup Q (r j 5) := by
  obtain ⟨T, t1, t2, t3, t4, t5, t6, t7, ⟨i, i1, i2, i3⟩, ⟨j, j1, j2, j3⟩⟩ := trim (fun j => lab cup Q (r j 0)) (fun j => labR cup Q (r j 5))
    hi₀ hi₁ hj₀ hj₁ hb (fun e => e₁ (e ▸ e₀)) (by rw [l₁, e₀]) (fun e => f₁ (e ▸ f₀)) (by rw [m₁, f₀]) hm hmI
  obtain ⟨a, ha⟩ := exists_sub (r := r) t2 t5
  obtain ⟨c, hc⟩ := exists_sub (r := r) t2 t6
  obtain ⟨a', ha'⟩ := exists_sub (r := r) t2 i1
  obtain ⟨c', hc'⟩ := exists_sub (r := r) t2 j1
  refine ⟨T, t1, t2, t7, t5, t6, h.sub t2, ⟨rfl, rfl, ⟨a, by rw [ha, e₀]⟩, ⟨c, by rw [hc, f₀]⟩, ⟨a', ?_, ?_⟩, ⟨c', ?_, ?_⟩⟩, ?_, ?_⟩
  · rw [ha', ← e₀]
    exact h.ang.start_ne _ _ i2
  · rw [ha', ← e₀]
    exact i3
  · rw [hc', ← f₀]
    exact h.ang.end_ne _ _ j2
  · rw [hc', ← f₀]
    exact j3
  · rw [sLabs_sub, t3]
  · rw [eLabs_sub, t4]

/-- What remains of a droppable path. -/
theorem erase_labs {f : Fin k → ℕ × ℕ} {j : Fin k} (h : ∃ i, i ≠ j ∧ f i = f j) : (univ.erase j).image f = univ.image f := by
  obtain ⟨i, hi, he⟩ := h
  refine Subset.antisymm (image_subset_image (erase_subset _ _)) fun t ht => ?_
  obtain ⟨a, _, rfl⟩ := mem_image.1 ht
  by_cases ha : a = j
  · exact mem_image.2 ⟨i, mem_erase.2 ⟨hi, mem_univ _⟩, by rw [he, ha]⟩
  · exact mem_image_of_mem _ (mem_erase.2 ⟨ha, mem_univ _⟩)

theorem erase_labs' {f : Fin k → ℕ × ℕ} {j : Fin k} (h : ¬ ∃ i, i ≠ j ∧ f i = f j) : #((univ.erase j).image f) + 1 = #(univ.image f) := by
  have h1 : univ.image f = insert (f j) ((univ.erase j).image f) := by
    rw [← image_insert, insert_erase (mem_univ j)]
  rw [h1, card_insert_of_notMem fun h2 => ?_]
  obtain ⟨i, hi, he⟩ := mem_image.1 h2
  exact h ⟨i, (mem_erase.1 hi).1, he⟩

/-- The number of start labels after one path is dropped. -/
theorem erase_S (r : Fin k → Fin 6 → P) (j : Fin k) :
    (SharedS cup Q r j ∧ #((univ.erase j).image fun j => lab cup Q (r j 0)) = #(sLabs cup Q r)) ∨
      (¬ SharedS cup Q r j ∧ #((univ.erase j).image fun j => lab cup Q (r j 0)) + 1 = #(sLabs cup Q r)) := by
  by_cases h : SharedS cup Q r j
  · exact Or.inl ⟨h, congrArg card (erase_labs (f := fun j => lab cup Q (r j 0)) h)⟩
  · exact Or.inr ⟨h, erase_labs' (f := fun j => lab cup Q (r j 0)) h⟩

theorem erase_E (r : Fin k → Fin 6 → P) (j : Fin k) :
    (SharedE cup Q r j ∧ #((univ.erase j).image fun j => labR cup Q (r j 5)) = #(eLabs cup Q r)) ∨
      (¬ SharedE cup Q r j ∧ #((univ.erase j).image fun j => labR cup Q (r j 5)) + 1 = #(eLabs cup Q r)) := by
  by_cases h : SharedE cup Q r j
  · exact Or.inl ⟨h, congrArg card (erase_labs (f := fun j => labR cup Q (r j 5)) h)⟩
  · exact Or.inr ⟨h, erase_labs' (f := fun j => labR cup Q (r j 5)) h⟩

/-- Trimming all paths. -/
theorem Reps.trim (h : Sel cup Q F r) {x p : P} (q : Reps cup Q r x p) (b : Fin k) {m : ℕ}
    (hm : #(sLabs cup Q r) + #(eLabs cup Q r) + 1 ≤ m) (hmk : m ≤ k) :
    ∃ r' : Fin m → Fin 6 → P, Sel cup Q F r' ∧ Reps cup Q r' x p ∧ sLabs cup Q r' = sLabs cup Q r ∧ eLabs cup Q r' = eLabs cup Q r ∧
      (∀ j, ∃ i, r' j = r i) ∧ ∃ j, r' j = r b := by
  obtain ⟨-, -, ⟨i₀, a₀⟩, ⟨j₀, b₀⟩, ⟨i₁, a₁, a₂⟩, ⟨j₁, b₁, b₂⟩⟩ := q
  obtain ⟨T, _, hT, t1, _, _, t2, t3, t4, t5⟩ := trim_sel h (I := univ) (b := b) (mem_univ i₀) (mem_univ i₁) (mem_univ j₀) (mem_univ j₁) (mem_univ _)
    a₀ a₁ a₂ b₀ b₁ b₂ (m := m) hm (by simpa using hmk)
  exact ⟨sub r T hT, t2, t3, t4, t5, fun j => (sub_mem hT j).imp fun _ h => h.2, exists_sub hT t1⟩

/-- Dropping path `j`, and more paths if there are too many: `b` is kept. -/
theorem Reps.drop (h : Sel cup Q F r) {x p : P} (q : Reps cup Q r x p) {j b : Fin k} (hb : b ≠ j) (hS : KeepS cup Q r x j) (hE : KeepE cup Q r p j)
    {m : ℕ} (hm : #((univ.erase j).image fun j => lab cup Q (r j 0)) + #((univ.erase j).image fun j => labR cup Q (r j 5)) + 1 ≤ m)
    (hmk : m + 1 ≤ k) :
    ∃ r' : Fin m → Fin 6 → P, Sel cup Q F r' ∧ Reps cup Q r' x p ∧
      #(sLabs cup Q r') = #((univ.erase j).image fun j => lab cup Q (r j 0)) ∧
      #(eLabs cup Q r') = #((univ.erase j).image fun j => labR cup Q (r j 5)) ∧ (∀ j, ∃ i, r' j = r i) ∧ ∃ j, r' j = r b := by
  obtain ⟨-, -, ⟨i₀, a₀⟩, ⟨j₀, b₀⟩, -, -⟩ := q
  obtain ⟨c1, i₁, c2, c3, c4⟩ := hS
  obtain ⟨d1, j₁, d2, d3, d4⟩ := hE
  have me : ∀ {i}, i ≠ j → i ∈ univ.erase j := fun h => mem_erase.2 ⟨h, mem_univ _⟩
  obtain ⟨T, _, hT, t1, _, _, t2, t3, t4, t5⟩ := trim_sel h (I := univ.erase j) (b := b) (me fun e => c1 (e ▸ a₀)) (me c2) (me fun e => d1 (e ▸ b₀))
    (me d2) (me hb) a₀ c3 c4 b₀ d3 d4 (m := m) hm (by rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]; omega)
  exact ⟨sub r T hT, t2, t3, congrArg card t4, congrArg card t5, fun j => (sub_mem hT j).imp fun _ h => h.2, exists_sub hT t1⟩

/-! ### Selections read from right to left -/

section Dual

variable {ρ : Equiv.Perm (Fin k)}

theorem sLabs_dual : sLabs (P := Pᵒᵈ) (rev cup) Q (fun j i => r (ρ j) i.rev) = eLabs cup Q r := by
  ext t
  refine (mem_sLabs (P := Pᵒᵈ)).trans (Iff.trans ⟨?_, ?_⟩ mem_eLabs.symm)
  · rintro ⟨j, h⟩
    exact ⟨ρ j, h⟩
  · rintro ⟨j, h⟩
    refine ⟨ρ.symm j, ?_⟩
    show labR cup Q (r (ρ (ρ.symm j)) 5) = t
    rw [ρ.apply_symm_apply]
    exact h

theorem eLabs_dual : eLabs (P := Pᵒᵈ) (rev cup) Q (fun j i => r (ρ j) i.rev) = sLabs cup Q r := by
  ext t
  refine (mem_eLabs (P := Pᵒᵈ)).trans (Iff.trans ⟨?_, ?_⟩ mem_sLabs.symm)
  · rintro ⟨j, h⟩
    exact ⟨ρ j, h⟩
  · rintro ⟨j, h⟩
    refine ⟨ρ.symm j, ?_⟩
    show lab cup Q (r (ρ (ρ.symm j)) 0) = t
    rw [ρ.apply_symm_apply]
    exact h

theorem Quota.dual {x p : P} {a b : ℕ} (q : Quota cup Q r x p a b) :
    Quota (P := Pᵒᵈ) (rev cup) Q (fun j i => r (ρ j) i.rev) p x b a where
  numS := by rw [sLabs_dual]; exact q.numE
  numE := by rw [eLabs_dual]; exact q.numS
  start := by
    obtain ⟨j, h⟩ := q.last
    exact ⟨ρ.symm j, by show r (ρ (ρ.symm j)) 5 = p; rw [ρ.apply_symm_apply]; exact h⟩
  last := by
    obtain ⟨j, h⟩ := q.start
    exact ⟨ρ.symm j, by show r (ρ (ρ.symm j)) 0 = x; rw [ρ.apply_symm_apply]; exact h⟩
  repS := by
    obtain ⟨j, h⟩ := q.repE
    exact ⟨ρ.symm j, by
      show r (ρ (ρ.symm j)) 5 ≠ p ∧ labR cup Q (r (ρ (ρ.symm j)) 5) = labR cup Q p
      rw [ρ.apply_symm_apply]; exact h⟩
  repE := by
    obtain ⟨j, h⟩ := q.repS
    exact ⟨ρ.symm j, by
      show r (ρ (ρ.symm j)) 0 ≠ x ∧ lab cup Q (r (ρ (ρ.symm j)) 0) = lab cup Q x
      rw [ρ.apply_symm_apply]; exact h⟩

theorem keepS_dual {p : P} {j : Fin k} (h : KeepS (P := Pᵒᵈ) (rev cup) Q (fun j i => r (ρ j) i.rev) p j) : KeepE cup Q r p (ρ j) := by
  obtain ⟨h1, i, h2, h3, h4⟩ := h
  exact ⟨h1, ρ i, ρ.injective.ne h2, h3, h4⟩

theorem keepE_dual {x : P} {j : Fin k} (h : KeepE (P := Pᵒᵈ) (rev cup) Q (fun j i => r (ρ j) i.rev) x j) : KeepS cup Q r x (ρ j) := by
  obtain ⟨h1, i, h2, h3, h4⟩ := h
  exact ⟨h1, ρ i, ρ.injective.ne h2, h3, h4⟩

theorem sharedS_dual {j : Fin k} : SharedS (P := Pᵒᵈ) (rev cup) Q (fun j i => r (ρ j) i.rev) j ↔ SharedE cup Q r (ρ j) := by
  constructor
  · rintro ⟨i, h1, h2⟩
    exact ⟨ρ i, ρ.injective.ne h1, h2⟩
  · rintro ⟨i, h1, h2⟩
    refine ⟨ρ.symm i, fun e => h1 (by rw [← e, ρ.apply_symm_apply]), ?_⟩
    show labR cup Q (r (ρ (ρ.symm i)) 5) = labR cup Q (r (ρ j) 5)
    rw [ρ.apply_symm_apply]
    exact h2

theorem sharedE_dual {j : Fin k} : SharedE (P := Pᵒᵈ) (rev cup) Q (fun j i => r (ρ j) i.rev) j ↔ SharedS cup Q r (ρ j) := by
  constructor
  · rintro ⟨i, h1, h2⟩
    exact ⟨ρ i, ρ.injective.ne h1, h2⟩
  · rintro ⟨i, h1, h2⟩
    refine ⟨ρ.symm i, fun e => h1 (by rw [← e, ρ.apply_symm_apply]), ?_⟩
    show lab cup Q (r (ρ (ρ.symm i)) 0) = lab cup Q (r (ρ j) 0)
    rw [ρ.apply_symm_apply]
    exact h2

end Dual

theorem tagLe_total (s t : ℕ × ℕ) : TagLe s t ∨ TagLe t s := by unfold TagLe; omega

end Sub

end Heptagon.Cover21
