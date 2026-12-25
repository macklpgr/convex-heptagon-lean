/-
Copyright (c) 2026 Wilhelm Klopp. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AI systems (Claude, by Anthropic), directed by Wilhelm Klopp
-/
module

public import Heptagon.Transversal

/-!
# Convex 7-gons, cups and caps

After "Twenty-two points meet every six-cup, and an upper bound for the convex heptagon problem" (hexagonmath.org/2612.07752).

For finitely many points of `ℝ × ℝ` with different abscissae, no three on a line, numbered from left to right:
seven of them are in convex position (Mathlib's `ConvexIndependent`) if and only if some cup and some cap with
common ends have at least 9 points together (`noSeven_iff`).

With it the theorem `sixtyEight_from_transversal'`: the same as `sixtyEight_from_transversal`, but its hypothesis
speaks about finite sets of points of the plane only, not about signs.
-/

@[expose] public section

open Finset

namespace Heptagon.Cover22

/-- The slopes of the points of `A` increase from left to right. -/
def CupPts (A : Finset (ℝ × ℝ)) : Prop :=
  ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, a.1 < b.1 → b.1 < c.1 → (b.2 - a.2) / (b.1 - a.1) < (c.2 - b.2) / (c.1 - b.1)

/-- The slopes of the points of `A` decrease from left to right. -/
def CapPts (A : Finset (ℝ × ℝ)) : Prop :=
  ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, a.1 < b.1 → b.1 < c.1 → (c.2 - b.2) / (c.1 - b.1) < (b.2 - a.2) / (b.1 - a.1)

/-- The point `b` lies below the line through `a` and `c` (for `a.1 < b.1 < c.1`). -/
def PtCup (a b c : ℝ × ℝ) : Prop := (b.2 - a.2) * (c.1 - b.1) < (c.2 - b.2) * (b.1 - a.1)

/-- The signs of the points `p i`. -/
def signs {n : ℕ} (p : Fin n → ℝ × ℝ) : Fin n → Fin n → Fin n → Prop := fun i j k => PtCup (p i) (p j) (p k)

theorem ptCup_iff {a b c : ℝ × ℝ} (h1 : a.1 < b.1) (h2 : b.1 < c.1) :
    PtCup a b c ↔ (b.2 - a.2) / (b.1 - a.1) < (c.2 - b.2) / (c.1 - b.1) :=
  (div_lt_div_iff₀ (sub_pos.2 h1) (sub_pos.2 h2)).symm

/-! ### Collinear points -/

theorem det_of_collinear {a b c : ℝ × ℝ} (h : Collinear ℝ {a, b, c}) : ES7.det a b c = 0 := by
  obtain ⟨v, hv⟩ := (collinear_iff_of_mem (p₀ := a) (by simp)).1 h
  obtain ⟨r, hr⟩ := hv b (by simp)
  obtain ⟨s, hs⟩ := hv c (by simp)
  rw [hr, hs]
  simp only [ES7.det, vadd_eq_add, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

theorem det_eq (a b c : ℝ × ℝ) :
    ES7.det a b c = (c.2 - b.2) * (b.1 - a.1) - (b.2 - a.2) * (c.1 - b.1) := by
  unfold ES7.det; ring

section Points

variable {n : ℕ} {p : Fin n → ℝ × ℝ}

theorem det_ne (hx : StrictMono fun i => (p i).1)
    (gp : ∀ i j k, i < j → j < k → ¬ Collinear ℝ {p i, p j, p k}) {i j k : Fin n} (hij : i < j) (hjk : j < k) :
    ES7.det (p i) (p j) (p k) ≠ 0 := fun h =>
  gp i j k hij hjk (Bridge.collinear_of_det (fun e => (hx hij).ne (congrArg Prod.fst e)) h)

/-- The signs of points of the plane are planar signs. -/
theorem planar_signs (hx : StrictMono fun i => (p i).1)
    (gp : ∀ i j k, i < j → j < k → ¬ Collinear ℝ {p i, p j, p k}) : Planar (signs p) :=
  ⟨fun i => (p i).1, fun i => (p i).2, hx, fun i j k hij hjk =>
    ⟨fun h => det_ne hx gp hij hjk (by rw [det_eq, h, sub_self]), Iff.rfl⟩⟩

/-! ### A cup and a cap with common ends give a convex polygon -/

/-- The point with the ordinate reversed, in the plane of `Plane.lean`. -/
noncomputable def turnPt : ℝ × ℝ →ₗ[ℝ] Plane where
  toFun a := !₂[a.1, -a.2]
  map_add' a b := by ext i; fin_cases i <;> simp; ring
  map_smul' r a := by ext i; fin_cases i <;> simp

theorem turnPt_zero (a : ℝ × ℝ) : turnPt a 0 = a.1 := rfl

theorem turnPt_one (a : ℝ × ℝ) : turnPt a 1 = -a.2 := rfl

theorem dt_turnPt (a b c : ℝ × ℝ) : dt (turnPt a) (turnPt b) (turnPt c) = - ES7.det a b c := by
  simp only [dt, turnPt_zero, turnPt_one, ES7.det]
  ring

/-- From a point far above, the points are seen from right to left. -/
theorem exists_far (hx : StrictMono fun i => (p i).1) :
    ∃ v : Plane, ∀ i j, i < j → 0 < dt v (turnPt (p i)) (turnPt (p j)) := by
  obtain ⟨M, hM⟩ := (Set.finite_range fun q : Fin n × Fin n =>
    ((p q.1).1 * (p q.2).2 - (p q.1).2 * (p q.2).1) / ((p q.2).1 - (p q.1).1)).bddAbove
  refine ⟨!₂[0, M + 1], fun i j hij => ?_⟩
  have h1 : ((p i).1 * (p j).2 - (p i).2 * (p j).1) / ((p j).1 - (p i).1) ≤ M := hM ⟨(i, j), rfl⟩
  have h2 : 0 < (p j).1 - (p i).1 := sub_pos.2 (hx hij)
  rw [div_le_iff₀ h2] at h1
  simp only [dt, turnPt_zero, turnPt_one, Matrix.cons_val_zero, Matrix.cons_val_one]
  nlinarith

theorem convexIndependent_of_turnPt {T : Finset (ℝ × ℝ)} {U : Finset Plane} (hU : ∀ a ∈ T, turnPt a ∈ U)
    (h : ConvexIndependent ℝ ((↑) : U → Plane)) (hi : Set.InjOn turnPt (T : Set (ℝ × ℝ))) :
    ConvexIndependent ℝ ((↑) : T → ℝ × ℝ) := by
  intro s x hs
  have h1 := Set.mem_image_of_mem turnPt hs
  rw [LinearMap.image_convexHull, Set.image_image] at h1
  have h2 := h ((fun a : T => (⟨turnPt a, hU a a.2⟩ : U)) '' s) ⟨turnPt x, hU x x.2⟩ (by
    rw [Set.image_image]; exact h1)
  obtain ⟨y, hy, e⟩ := h2
  have := hi y.2 x.2 (congrArg Subtype.val e)
  rwa [← Subtype.ext this]

/-- A cup and a cap with common ends and at least `k` points together: `k` points in convex position. -/
theorem exists_convex (hx : StrictMono fun i => (p i).1)
    (gp : ∀ i j k, i < j → j < k → ¬ Collinear ℝ {p i, p j, p k}) {A B : Finset (Fin n)}
    (hA : IsCup (signs p) A) (hB : IsCap (signs p) B) {a z : Fin n} (haz : a < z) (haA : a ∈ A) (hzA : z ∈ A)
    (haB : a ∈ B) (hzB : z ∈ B) (hAl : ∀ v ∈ A, a ≤ v ∧ v ≤ z) (hBl : ∀ v ∈ B, a ≤ v ∧ v ≤ z) {k : ℕ}
    (hk : k ≤ #(A ∪ B)) :
    ∃ T : Finset (ℝ × ℝ), (T : Set (ℝ × ℝ)) ⊆ Set.range p ∧ #T = k ∧ ConvexIndependent ℝ ((↑) : T → ℝ × ℝ) := by
  classical
  obtain ⟨v, hv⟩ := exists_far hx
  have hinj : Function.Injective p := fun i j h => hx.injective (congrArg Prod.fst h)
  have hs : Separated ((A ∪ B).image fun i => turnPt (p i)) := by
    refine separated_cup_cap (p := fun i => turnPt (p i)) hv (fun i hi j hj k hk hij hjk => ?_)
      (fun i hi j hj k hk hij hjk => ?_) haz haA hzA haB hzB hAl hBl
    · have h1 : PtCup (p i) (p j) (p k) := hA i hi j hj k hk hij hjk
      unfold PtCup at h1
      rw [dt_turnPt, det_eq]; linarith
    · have h1 : ¬ PtCup (p i) (p j) (p k) := hB i hi j hj k hk hij hjk
      have h2 := det_ne hx gp hij hjk
      rw [det_eq] at h2
      unfold PtCup at h1
      rw [dt_turnPt, det_eq]
      have h3 := lt_of_le_of_ne (sub_nonpos.2 (not_lt.1 h1)) h2
      linarith
  obtain ⟨C, hC, hCk⟩ := exists_subset_card_eq hk
  have hti : Function.Injective turnPt := fun a b h => Prod.ext
    (by simpa [turnPt_zero] using congrArg (fun q : Plane => q 0) h)
    (by simpa [turnPt_one] using congrArg (fun q : Plane => q 1) h)
  refine ⟨C.image p, fun x hx => ?_, by rw [card_image_of_injective _ hinj, hCk], ?_⟩
  · obtain ⟨i, _, rfl⟩ := mem_image.1 (mem_coe.1 hx)
    exact ⟨i, rfl⟩
  · refine convexIndependent_of_turnPt (fun x hx => ?_) hs.convexIndependent hti.injOn
    obtain ⟨i, hi, rfl⟩ := mem_image.1 hx
    exact mem_image.2 ⟨i, hC hi, rfl⟩

/-! ### Points in convex position give a cup and a cap -/

/-- The point of the line `i, k` above or below `j`. -/
theorem exists_on_line {i j k : ℝ × ℝ} (h1 : i.1 < j.1) (h2 : j.1 < k.1) :
    ∃ u ∈ segment ℝ i k, u.1 = j.1 ∧ (PtCup i j k → j.2 ≤ u.2) ∧ (¬ PtCup i j k → u.2 ≤ j.2) := by
  have h3 : 0 < k.1 - i.1 := by linarith
  have e : (j.1 - i.1) / (k.1 - i.1) * (k.1 - i.1) = j.1 - i.1 := div_mul_cancel₀ _ h3.ne'
  have e' : (k.1 - j.1) / (k.1 - i.1) * (k.1 - i.1) = k.1 - j.1 := div_mul_cancel₀ _ h3.ne'
  have key : ((k.1 - j.1) / (k.1 - i.1) * i.2 + (j.1 - i.1) / (k.1 - i.1) * k.2 - j.2) * (k.1 - i.1)
      = (k.2 - j.2) * (j.1 - i.1) - (j.2 - i.2) * (k.1 - j.1) := by
    linear_combination i.2 * e' + k.2 * e
  refine ⟨((k.1 - j.1) / (k.1 - i.1)) • i + ((j.1 - i.1) / (k.1 - i.1)) • k,
    ⟨_, _, div_nonneg (by linarith) h3.le, div_nonneg (by linarith) h3.le, ?_, rfl⟩, ?_, fun h => ?_, fun h => ?_⟩
  · rw [← add_div, div_eq_one_iff_eq h3.ne']; ring
  · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
    refine mul_right_cancel₀ h3.ne' ?_
    linear_combination i.1 * e' + k.1 * e
  · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
    unfold PtCup at h
    have := pos_of_mul_pos_left (a := (k.1 - j.1) / (k.1 - i.1) * i.2 + (j.1 - i.1) / (k.1 - i.1) * k.2 - j.2)
      (by rw [key]; linarith) h3.le
    linarith
  · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
    unfold PtCup at h
    by_contra hc
    have := mul_pos (sub_pos.2 (not_le.1 hc)) h3
    rw [key] at this
    linarith

/-- A point on a vertical line between two points of it. -/
theorem mem_segment_vertical {u w q : ℝ × ℝ} (h1 : u.1 = q.1) (h2 : w.1 = q.1) (h3 : u.2 ≤ q.2) (h4 : q.2 ≤ w.2) :
    q ∈ segment ℝ u w := by
  have h5 : q.2 ∈ segment ℝ u.2 w.2 := by rw [segment_eq_Icc (h3.trans h4)]; exact ⟨h3, h4⟩
  obtain ⟨r, s, hr, hs, hrs, e⟩ := h5
  refine ⟨r, s, hr, hs, hrs, Prod.ext ?_ e⟩
  simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, h1, h2]
  rw [← add_mul, hrs, one_mul]

/-- If `j` lies below one of the lines `i, k` and `a, z` and not below the other, it is in the convex hull of the four
points. -/
theorem mem_hull {a i j k z : ℝ × ℝ} (hai : a.1 ≤ i.1) (hij : i.1 < j.1) (hjk : j.1 < k.1) (hkz : k.1 ≤ z.1)
    (h : PtCup i j k ∧ ¬ PtCup a j z ∨ ¬ PtCup i j k ∧ PtCup a j z) :
    j ∈ convexHull ℝ ({a, i, k, z} : Set (ℝ × ℝ)) := by
  obtain ⟨u, hu, u1, u2, u3⟩ := exists_on_line hij hjk
  obtain ⟨w, hw, w1, w2, w3⟩ := exists_on_line (hai.trans_lt hij) (hjk.trans_le hkz)
  have hc := convex_convexHull ℝ ({a, i, k, z} : Set (ℝ × ℝ))
  have hsub := subset_convexHull ℝ ({a, i, k, z} : Set (ℝ × ℝ))
  have hu' := hc.segment_subset (hsub (by simp)) (hsub (by simp)) hu
  have hw' := hc.segment_subset (hsub (by simp)) (hsub (by simp)) hw
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact hc.segment_subset hw' hu' (mem_segment_vertical w1 u1 (w3 h2) (u2 h1))
  · exact hc.segment_subset hu' hw' (mem_segment_vertical u1 w1 (u3 h1) (w2 h2))

/-- Points in convex position: the ones below the line from the first to the last form a cup with these two, the
others a cap. -/
theorem exists_cup_cap (hx : StrictMono fun i => (p i).1) {T : Finset (ℝ × ℝ)}
    (hT : (T : Set (ℝ × ℝ)) ⊆ Set.range p) (h2 : 2 ≤ #T) (hc : ConvexIndependent ℝ ((↑) : T → ℝ × ℝ)) :
    ∃ A B : Finset (Fin n), IsCup (signs p) A ∧ IsCap (signs p) B ∧ #A + #B = #T + 2 ∧ ∃ a z, a < z ∧ a ∈ A ∧ z ∈ A ∧
      a ∈ B ∧ z ∈ B ∧ (∀ v ∈ A, a ≤ v ∧ v ≤ z) ∧ ∀ v ∈ B, a ≤ v ∧ v ≤ z := by
  classical
  have hinj : Function.Injective p := fun i j h => hx.injective (congrArg Prod.fst h)
  set C : Finset (Fin n) := univ.filter fun i => p i ∈ T with hC
  have hCT : C.image p = T := by
    ext x
    rw [mem_image]
    constructor
    · rintro ⟨i, hi, rfl⟩; exact (mem_filter.1 hi).2
    · intro hxT
      obtain ⟨i, rfl⟩ := hT hxT
      exact ⟨i, mem_filter.2 ⟨mem_univ _, hxT⟩, rfl⟩
  have hcard : #C = #T := by rw [← hCT, card_image_of_injective _ hinj]
  have hne : C.Nonempty := card_pos.1 (by omega)
  obtain ⟨a, ha, hal⟩ : ∃ a ∈ C, ∀ v ∈ C, a ≤ v := ⟨_, C.min'_mem hne, fun v hv => C.min'_le v hv⟩
  obtain ⟨z, hz, hzl⟩ : ∃ z ∈ C, ∀ v ∈ C, v ≤ z := ⟨_, C.max'_mem hne, fun v hv => C.le_max' v hv⟩
  have haz : a < z := by
    refine lt_of_le_of_ne (hal z hz) fun e => ?_
    have : #C ≤ 1 := card_le_one.2 fun u hu v hv => by
      rw [le_antisymm (hzl u hu) (e ▸ hal u hu), le_antisymm (hzl v hv) (e ▸ hal v hv)]
    omega
  -- no point is in the convex hull of four others
  have key : ∀ i ∈ C, ∀ j ∈ C, ∀ k ∈ C, i < j → j < k →
      ¬ (signs p i j k ∧ ¬ signs p a j z ∨ ¬ signs p i j k ∧ signs p a j z) := by
    intro i hi j hj k hk hij hjk h
    have h1 := mem_hull (hx.monotone (hal i hi)) (hx hij) (hx hjk) (hx.monotone (hzl k hk)) h
    have mT : ∀ {i}, i ∈ C → p i ∈ T := fun h => (mem_filter.1 h).2
    have h3 := hc {x | (x : ℝ × ℝ) ∈ ({p a, p i, p k, p z} : Set (ℝ × ℝ))} ⟨p j, mT hj⟩ (by
      refine convexHull_mono (fun x hx => ?_) h1
      have hxT : x ∈ T := by
        rcases hx with rfl | rfl | rfl | rfl
        exacts [mT ha, mT hi, mT hk, mT hz]
      exact ⟨⟨x, hxT⟩, hx, rfl⟩)
    rcases h3 with h3 | h3 | h3 | h3
    · exact ((hal i hi).trans_lt hij).ne' (hinj h3)
    · exact hij.ne' (hinj h3)
    · exact hjk.ne (hinj h3)
    · exact (hjk.trans_le (hzl k hk)).ne (hinj h3)
  let A := C.filter fun i => i = a ∨ i = z ∨ signs p a i z
  let B := C.filter fun i => i = a ∨ i = z ∨ ¬ signs p a i z
  have hU : A ∪ B = C := by
    rw [← filter_or, filter_true_of_mem fun i _ => ?_]
    by_cases h : signs p a i z
    · exact Or.inl (Or.inr (Or.inr h))
    · exact Or.inr (Or.inr (Or.inr h))
  have hI : A ∩ B = {a, z} := by
    ext i
    rw [mem_insert, mem_singleton]
    constructor
    · intro h
      obtain ⟨h1, h2⟩ := mem_inter.1 h
      have h1 := (mem_filter.1 h1).2
      have h2 := (mem_filter.1 h2).2
      tauto
    · rintro (rfl | rfl)
      · exact mem_inter.2 ⟨mem_filter.2 ⟨ha, Or.inl rfl⟩, mem_filter.2 ⟨ha, Or.inl rfl⟩⟩
      · exact mem_inter.2 ⟨mem_filter.2 ⟨hz, Or.inr (Or.inl rfl)⟩, mem_filter.2 ⟨hz, Or.inr (Or.inl rfl)⟩⟩
  refine ⟨A, B, ?_, ?_, ?_, a, z, haz, mem_filter.2 ⟨ha, Or.inl rfl⟩, mem_filter.2 ⟨hz, Or.inr (Or.inl rfl)⟩,
    mem_filter.2 ⟨ha, Or.inl rfl⟩, mem_filter.2 ⟨hz, Or.inr (Or.inl rfl)⟩,
    fun v hv => ⟨hal v (mem_filter.1 hv).1, hzl v (mem_filter.1 hv).1⟩,
    fun v hv => ⟨hal v (mem_filter.1 hv).1, hzl v (mem_filter.1 hv).1⟩⟩
  · intro i hi j hj k hk hij hjk
    obtain ⟨hi, _⟩ := mem_filter.1 hi
    obtain ⟨hj, hj'⟩ := mem_filter.1 hj
    obtain ⟨hk, _⟩ := mem_filter.1 hk
    have h1 := (hj'.resolve_left ((hal i hi).trans_lt hij).ne').resolve_left (hjk.trans_le (hzl k hk)).ne
    by_contra h
    exact key i hi j hj k hk hij hjk (Or.inr ⟨h, h1⟩)
  · intro i hi j hj k hk hij hjk h
    obtain ⟨hi, _⟩ := mem_filter.1 hi
    obtain ⟨hj, hj'⟩ := mem_filter.1 hj
    obtain ⟨hk, _⟩ := mem_filter.1 hk
    have h1 := (hj'.resolve_left ((hal i hi).trans_lt hij).ne').resolve_left (hjk.trans_le (hzl k hk)).ne
    exact key i hi j hj k hk hij hjk (Or.inl ⟨h, h1⟩)
  · rw [← card_union_add_card_inter, hU, hI, card_pair haz.ne, hcard]

/-- **Convex 7-gons are cups and caps with common ends.** `p` are points of the plane with different abscissae, no
three on a line, numbered from left to right. No seven of them are in convex position if and only if a cup and a cap
with the same first and last point never have more than 8 points together, these two counted twice. -/
theorem noSeven_iff (hx : StrictMono fun i => (p i).1)
    (gp : ∀ i j k, i < j → j < k → ¬ Collinear ℝ {p i, p j, p k}) :
    NoSeven (signs p) univ ↔ ¬ ∃ T : Finset (ℝ × ℝ), (T : Set (ℝ × ℝ)) ⊆ Set.range p ∧ #T = 7 ∧
      ConvexIndependent ℝ ((↑) : T → ℝ × ℝ) := by
  classical
  constructor
  · rintro h ⟨T, hT, h7, hc⟩
    obtain ⟨A, B, hA, hB, hAB, a, z, haz, haA, hzA, haB, hzB, hAl, hBl⟩ := exists_cup_cap hx hT (by omega) hc
    have := h A (subset_univ _) B (subset_univ _) hA hB a z haz haA hzA haB hzB hAl hBl
    omega
  · intro h A _ B _ hA hB a z haz haA hzA haB hzB hAl hBl
    by_contra hcon
    refine h (exists_convex hx gp hA hB haz haA hzA haB hzB hAl hBl ?_)
    have h2 : A ∩ B ⊆ {a, z} := by
      intro q hq
      obtain ⟨hqA, hqB⟩ := mem_inter.1 hq
      rw [mem_insert, mem_singleton]
      by_contra hne
      rw [not_or] at hne
      have h3 := lt_of_le_of_ne (hAl q hqA).1 (Ne.symm hne.1)
      have h4 := lt_of_le_of_ne (hAl q hqA).2 hne.2
      exact hB a haB q hqB z hzB h3 h4 (hA a haA q hqA z hzA h3 h4)
    have h3 := card_le_card h2
    rw [card_pair haz.ne] at h3
    have h4 := card_union_add_card_inter A B
    omega

end Points

/-! ### The theorem -/

/-- From 22 points for sets of points of the plane to 22 points for planar signs. -/
theorem transversal_of_points {m n : ℕ}
    (transversal : ∀ Q : Finset (ℝ × ℝ), #Q = n →
      (∀ a ∈ Q, ∀ b ∈ Q, a ≠ b → a.1 ≠ b.1) →
      (∀ a ∈ Q, ∀ b ∈ Q, ∀ c ∈ Q, a ≠ b → a ≠ c → b ≠ c → ¬ Collinear ℝ {a, b, c}) →
      (¬ ∃ T ⊆ Q, #T = 7 ∧ ConvexIndependent ℝ ((↑) : T → ℝ × ℝ)) →
      (¬ ∃ C ⊆ Q, #C = 6 ∧ CapPts C) →
      ∃ T ⊆ Q, #T ≤ m ∧ ∀ A ⊆ Q, #A = 6 → CupPts A → ∃ t ∈ A, t ∈ T)
    {cup : Fin n → Fin n → Fin n → Prop} (hp : Planar cup) (h6 : NoCup (col cup false) 6 univ)
    (h7 : NoSeven cup univ) :
    ∃ T : Finset (Fin n), #T ≤ m ∧ ∀ A : Finset (Fin n), IsCup cup A → #A = 6 → ∃ t ∈ A, t ∈ T := by
  classical
  obtain ⟨t, h, ht, hs⟩ := hp
  let p : Fin n → ℝ × ℝ := fun i => (t i, h i)
  have hx : StrictMono fun i => (p i).1 := ht
  have hinj : Function.Injective p := fun i j h => hx.injective (congrArg Prod.fst h)
  have hcup : ∀ {i j k}, i < j → j < k → (cup i j k ↔ signs p i j k) := fun hij hjk => (hs _ _ _ hij hjk).2
  have hd : ∀ i j k, i < j → j < k → ES7.det (p i) (p j) (p k) ≠ 0 := fun i j k hij hjk h => by
    rw [det_eq] at h
    exact (hs i j k hij hjk).1 (sub_eq_zero.1 h).symm
  have hgp : ∀ i j k, i < j → j < k → ¬ Collinear ℝ {p i, p j, p k} := fun i j k hij hjk hc =>
    hd i j k hij hjk (det_of_collinear hc)
  have hd' : ∀ i j k, i ≠ j → i ≠ k → j ≠ k → ES7.det (p i) (p j) (p k) ≠ 0 := by
    intro i j k hij hik hjk h0
    have c1 := ES7.cyclic (p i) (p j) (p k)
    have c2 := ES7.cyclic (p j) (p k) (p i)
    have s1 := ES7.swap (p i) (p j) (p k)
    have c3 := ES7.cyclic (p i) (p k) (p j)
    have c4 := ES7.cyclic (p k) (p j) (p i)
    rcases lt_or_gt_of_ne hij with a1 | a1 <;> rcases lt_or_gt_of_ne hik with a2 | a2 <;>
      rcases lt_or_gt_of_ne hjk with a3 | a3
    · exact hd i j k a1 a3 h0
    · exact hd i k j a2 a3 (by linarith)
    · exact absurd (a1.trans a3) (lt_asymm a2)
    · exact hd k i j a2 a1 (by linarith)
    · exact hd j i k a1 a2 (by linarith)
    · exact absurd (a2.trans a3) (lt_asymm a1)
    · exact hd j k i a3 a2 (by linarith)
    · exact hd k j i a3 a1 (by linarith)
  let Q : Finset (ℝ × ℝ) := univ.image p
  have hQ : (Q : Set (ℝ × ℝ)) = Set.range p := by simp [Q]
  have back : ∀ C ⊆ Q, ∃ D : Finset (Fin n), D.image p = C := fun C hC => by
    refine ⟨univ.filter fun i => p i ∈ C, ?_⟩
    ext x
    rw [mem_image]
    constructor
    · rintro ⟨i, hi, rfl⟩; exact (mem_filter.1 hi).2
    · intro hxC
      obtain ⟨i, _, rfl⟩ := mem_image.1 (hC hxC)
      exact ⟨i, mem_filter.2 ⟨mem_univ _, hxC⟩, rfl⟩
  obtain ⟨T, _, hT, hA⟩ := transversal Q (by rw [card_image_of_injective _ hinj, card_univ, Fintype.card_fin])
    (fun a ha b hb hab => by
      obtain ⟨i, _, rfl⟩ := mem_image.1 ha
      obtain ⟨j, _, rfl⟩ := mem_image.1 hb
      exact fun e => hab (congrArg p (hx.injective e)))
    (fun a ha b hb c hc hab hac hbc => by
      obtain ⟨i, _, rfl⟩ := mem_image.1 ha
      obtain ⟨j, _, rfl⟩ := mem_image.1 hb
      obtain ⟨k, _, rfl⟩ := mem_image.1 hc
      exact fun h => hd' i j k (ne_of_apply_ne p hab) (ne_of_apply_ne p hac) (ne_of_apply_ne p hbc)
        (det_of_collinear h))
    (by
      rintro ⟨T, hT, h1, h2⟩
      refine (noSeven_iff hx hgp).1 ?_ ⟨T, by rw [← hQ]; exact_mod_cast hT, h1, h2⟩
      intro A hA B hB hAc hBc
      exact h7 A hA B hB (fun a ha b hb c hc hab hbc => (hcup hab hbc).2 (hAc a ha b hb c hc hab hbc))
        fun a ha b hb c hc hab hbc => fun h => hBc a ha b hb c hc hab hbc ((hcup hab hbc).1 h))
    (by
      rintro ⟨C, hC, h1, h2⟩
      obtain ⟨D, rfl⟩ := back C hC
      rw [card_image_of_injective _ hinj] at h1
      refine h6 D (subset_univ _) (isCap_col.2 fun a ha b hb c hc hab hbc => fun h => ?_) h1
      have h3 := h2 _ (mem_image_of_mem p ha) _ (mem_image_of_mem p hb) _ (mem_image_of_mem p hc) (hx hab) (hx hbc)
      exact lt_asymm h3 ((ptCup_iff (hx hab) (hx hbc)).1 ((hcup hab hbc).1 h)))
  refine ⟨univ.filter fun i => p i ∈ T, ?_, fun A hAc h => ?_⟩
  · refine le_trans ?_ hT
    rw [← card_image_of_injective _ hinj]
    refine card_le_card fun x hx => ?_
    obtain ⟨i, hi, rfl⟩ := mem_image.1 hx
    exact (mem_filter.1 hi).2
  · obtain ⟨x, hxA, hxT⟩ := hA (A.image p) (image_subset_image (subset_univ _))
      (by rw [card_image_of_injective _ hinj, h]) (by
        intro a ha b hb c hc hab hbc
        obtain ⟨i, hi, rfl⟩ := mem_image.1 ha
        obtain ⟨j, hj, rfl⟩ := mem_image.1 hb
        obtain ⟨k, hk, rfl⟩ := mem_image.1 hc
        have hij := hx.lt_iff_lt.1 hab
        have hjk := hx.lt_iff_lt.1 hbc
        exact (ptCup_iff hab hbc).1 ((hcup hij hjk).1 (hAc i hi j hj k hk hij hjk)))
    obtain ⟨i, hi, rfl⟩ := mem_image.1 hxA
    exact ⟨i, hi, mem_filter.2 ⟨mem_univ _, hxT⟩⟩

end Heptagon.Cover22

namespace Heptagon

open Cover22

/-- **68 points from a transversal, for points of the plane.** Every set of at least 68 points of the plane, no three on a
line, contains seven points in convex position, provided that
* `transversal`: if `Q` is a finite set of points of the plane with different abscissae, no three on a line, no seven in
  convex position, and without a 6-cap (six points whose slopes decrease from left to right), then there are at most 22
  points of `Q` such that every 6-cup of `Q` (six points whose slopes increase) contains one of them;
* `hk`: the 62 formulas of the list `kept` are unsatisfiable. -/
theorem sixtyEight_from_transversal'
    (transversal : ∀ Q : Finset (ℝ × ℝ),
      (∀ a ∈ Q, ∀ b ∈ Q, a ≠ b → a.1 ≠ b.1) →
      (∀ a ∈ Q, ∀ b ∈ Q, ∀ c ∈ Q, a ≠ b → a ≠ c → b ≠ c → ¬ Collinear ℝ {a, b, c}) →
      (¬ ∃ T ⊆ Q, #T = 7 ∧ ConvexIndependent ℝ ((↑) : T → ℝ × ℝ)) →
      (¬ ∃ C ⊆ Q, #C = 6 ∧ CapPts C) →
      ∃ T ⊆ Q, #T ≤ 22 ∧ ∀ A ⊆ Q, #A = 6 → CupPts A → ∃ t ∈ A, t ∈ T)
    (hk : ∀ x ∈ kept, x.IsUnsat) :
    ∀ S : Finset (ℝ × ℝ), 68 ≤ #S →
      (∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a ≠ b → a ≠ c → b ≠ c → ¬ Collinear ℝ {a, b, c}) →
      ∃ T ⊆ S, #T = 7 ∧ ConvexIndependent ℝ ((↑) : T → ℝ × ℝ) :=
  sixtyEight_from_transversal
    (fun _ hp h6 h7 => transversal_of_points (fun Q _ h1 h2 h3 h4 => transversal Q h1 h2 h3 h4) hp h6 h7) hk

end Heptagon
