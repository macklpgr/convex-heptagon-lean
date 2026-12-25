/-
Copyright (c) 2026 Wilhelm Klopp. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AI systems (Claude, by Anthropic), directed by Wilhelm Klopp
-/
module

public import Heptagon.ThreeViews.Interface
public import Heptagon.Transversal

/-!
# Three corners, three views, and the final count

After "Three projections of a set without convex heptagons, and ES(7) at most 67" (hexagonmath.org/2612.07769).

`exists_tri`: if no view of the points has an interior upper corner, all points lie in the triangle of three of them. `Tri.numbering`: the order
of the points seen from a corner of the triangle. `Tri.twoViews`: the two views that begin at the same corner. `points_of`: `65 + c` points
contain a convex 7-gon, from the parts of `Interface.lean` and the 62 formulas for the kept points.
-/

@[expose] public section

open Finset

namespace Heptagon.ThreeViews

open Cover22
open ES7 (Point Frame)

/-! ### Transport of a view -/

section Pull
variable {P P' : Type} [LinearOrder P] [LinearOrder P'] [Fintype P] [Fintype P'] {c : ℕ} {cup : P' → P' → P' → Prop}

omit [Fintype P] [Fintype P'] in
theorem isCap_pull (e : P ≃o P') {B : Finset P} : IsCap (pull e cup) B ↔ IsCap cup (B.map e.toEquiv.toEmbedding) := by
  constructor
  · intro h x hx y hy z hz hxy hyz
    obtain ⟨x, hx', rfl⟩ := mem_map.1 hx
    obtain ⟨y, hy', rfl⟩ := mem_map.1 hy
    obtain ⟨z, hz', rfl⟩ := mem_map.1 hz
    exact h x hx' y hy' z hz' (e.lt_iff_lt.1 hxy) (e.lt_iff_lt.1 hyz)
  · intro h x hx y hy z hz hxy hyz
    exact h (e x) (mem_map_of_mem _ hx) (e y) (mem_map_of_mem _ hy) (e z) (mem_map_of_mem _ hz) (e.lt_iff_lt.2 hxy) (e.lt_iff_lt.2 hyz)

theorem View.pull (h : View c cup) (e : P ≃o P') : View c (pull e cup) where
  amb :=
    { rule := fun a b d f hab hbd hdf => h.amb.rule (e a) (e b) (e d) (e f) (e.lt_iff_lt.2 hab) (e.lt_iff_lt.2 hbd) (e.lt_iff_lt.2 hdf)
      noCap := fun B _ hB hc => h.amb.noCap _ (subset_univ _) ((isCap_pull e).1 hB) (by rw [card_map]; exact hc)
      noGon := by
        intro A _ B _ hA hB a z haz haA hzA haB hzB hAl hBl
        have := h.amb.noGon _ (subset_univ _) _ (subset_univ _) ((isCup_pull e).1 hA) ((isCap_pull e).1 hB) (e a) (e z)
          (e.lt_iff_lt.2 haz) (mem_map_of_mem _ haA) (mem_map_of_mem _ hzA) (mem_map_of_mem _ haB) (mem_map_of_mem _ hzB) ?_ ?_
        · rwa [card_map, card_map] at this
        · intro v hv
          obtain ⟨v, hv', rfl⟩ := mem_map.1 hv
          exact ⟨e.le_iff_le.2 (hAl v hv').1, e.le_iff_le.2 (hAl v hv').2⟩
        · intro v hv
          obtain ⟨v, hv', rfl⟩ := mem_map.1 hv
          exact ⟨e.le_iff_le.2 (hBl v hv').1, e.le_iff_le.2 (hBl v hv').2⟩ }
  card := (Fintype.card_congr e.toEquiv).trans h.card
  big := fun K hK => by
    rw [← card_map e.toEquiv.toEmbedding]
    exact h.big _ ((noCup_pull e).1 hK)

theorem View.reversed (h : View c cup) : View c (P := P'ᵒᵈ) (rev cup) where
  amb := h.amb.dual
  card := h.card
  big := fun K hK => h.big K fun A hA hc => hK A hA (isCup_rev.2 hc)

end Pull

/-- The numbers read backwards. -/
def revIso (n : ℕ) : Fin n ≃o (Fin n)ᵒᵈ where
  toFun i := OrderDual.toDual (Fin.rev i)
  invFun i := Fin.rev (OrderDual.ofDual i)
  left_inv i := by simp
  right_inv i := by simp
  map_rel_iff' {i j} := by
    show Fin.rev j ≤ Fin.rev i ↔ i ≤ j
    exact Fin.rev_le_rev

/-! ### A view without interior upper corners -/

/-- All points between the first and the last lie below the line through them. -/
theorem under_chord {P : Type} [LinearOrder P] [Fintype P] {cup : P → P → P → Prop} (hr : FourPointRule cup)
    (hno : ∀ i H j : P, i < H → H < j → ¬ Upper cup univ H) {f l : P} (hf : ∀ x, f ≤ x) (hl : ∀ x, x ≤ l) {i : P} (h1 : f < i)
    (h2 : i < l) : cup f i l := by
  classical
  obtain ⟨σ, _, hσ⟩ := slopes_on hr univ
  obtain ⟨H, hH, hmax⟩ := (univ.filter fun x => f < x).exists_max_image (σ f) ⟨i, by simp [h1]⟩
  have hfH : f < H := (mem_filter.1 hH).2
  have hm : ∀ {x}, f < x → σ f x ≤ σ f H := fun hx => hmax _ (by simp [hx])
  rcases (hl H).eq_or_lt with rfl | hHl
  · by_contra hc
    exact absurd ((hσ f (mem_univ _) i (mem_univ _) H (mem_univ _) h1 h2).2 hc).1 (not_lt.2 (hm h1))
  · exfalso
    refine hno f H l hfH hHl fun a _ j _ haH hHj => ?_
    have h3 : ¬ cup f H j := fun hc =>
      absurd ((hσ f (mem_univ _) H (mem_univ _) j (mem_univ _) hfH hHj).1 hc).1 (not_lt.2 (hm (hfH.trans hHj)))
    rcases (hf a).eq_or_lt with rfl | hfa
    · exact h3
    · have h4 : cup f a H := by
        by_contra hc
        exact absurd ((hσ f (mem_univ _) a (mem_univ _) H (mem_univ _) hfa haH).2 hc).1 (not_lt.2 (hm hfa))
      obtain ⟨-, -, -, -, r5, -, -, -⟩ := hr f a H j hfa haH hHj
      exact fun hc => r5 ⟨h4, h3, hc⟩

/-! ### Names and their orientations -/

section Geometry
variable {S : Finset Point}

/-- The orientation of three points: counterclockwise. -/
def pos (S : Finset Point) (x y z : ↥S) : Prop := 0 < ES7.det (x : Point) y z

theorem pos_rot (x y z : ↥S) : pos S x y z ↔ pos S y z x := by unfold pos; rw [ES7.cyclic]

theorem det_swap (a b c : Point) : ES7.det a b c = - ES7.det c b a := by unfold ES7.det; ring

theorem det_neg_iff (gp : ES7.GeneralPosition S) {x y z : ↥S} (h1 : x ≠ y) (h2 : y ≠ z) (h3 : x ≠ z) :
    ¬ pos S x y z ↔ ES7.det (x : Point) y z < 0 := by
  have h := gp x x.2 y y.2 z z.2 (Subtype.coe_ne_coe.2 h1) (Subtype.coe_ne_coe.2 h3) (Subtype.coe_ne_coe.2 h2)
  exact not_lt.trans ⟨fun h' => lt_of_le_of_ne h' h, le_of_lt⟩

theorem pos_swap (gp : ES7.GeneralPosition S) {x y z : ↥S} (h1 : x ≠ y) (h2 : y ≠ z) (h3 : x ≠ z) :
    pos S x y z ↔ ¬ pos S z y x := by
  rw [det_neg_iff gp h2.symm h1.symm h3.symm, pos, det_swap]
  exact neg_pos

/-- A numbering of all points but `A`, in the order in which they are seen from `A`. -/
structure Numbering (S : Finset Point) (n : ℕ) (A : ↥S) (p : Fin n → ↥S) : Prop where
  inj : Function.Injective p
  range : ∀ x, (∃ i, p i = x) ↔ x ≠ A
  order : ∀ i j, i < j → ES7.det (A : Point) (p i) (p j) < 0

/-- A numbering gives a frame in the sense of the published code, with the same signs. -/
theorem Numbering.exists_frame {n : ℕ} (hS : #S = n + 1) {A : ↥S} {p : Fin n → ↥S} (h : Numbering S n A p) :
    ∃ (F : Frame S) (e : Fin n ≃o ↥F.Q), pull e (Bridge.cupOf F) = fun i j k => pos S (p i) (p j) (p k) := by
  classical
  let v : Fin n → ℝ := fun i => (i : ℕ)
  have hv : Function.Injective v := fun i j h => Fin.ext (Nat.cast_injective h)
  have hvm : StrictMono v := fun i j h => Nat.cast_lt.2 h
  let Q : Finset ℝ := univ.image v
  let pt : ℝ → Point := fun x => if h : ∃ i, v i = x then (p h.choose : Point) else A
  have hpt : ∀ i, pt (v i) = p i := fun i => by
    have h' : ∃ j, v j = v i := ⟨i, rfl⟩
    simp only [pt, dite_eq_left h']
    rw [hv h'.choose_spec]
  have hQ : ∀ {x}, x ∈ Q → ∃ i, v i = x := fun hx => by simpa [Q] using hx
  let F : Frame S :=
    { o := A
      Q := Q
      pt := pt
      root := A.2
      mem := fun x hx => by
        obtain ⟨i, rfl⟩ := hQ hx
        rw [hpt]
        exact (p i).2
      different := fun x hx => by
        obtain ⟨i, rfl⟩ := hQ hx
        rw [hpt]
        exact Subtype.coe_ne_coe.2 ((h.range _).1 ⟨i, rfl⟩)
      inj := fun x hx y hy hxy => by
        obtain ⟨i, rfl⟩ := hQ hx
        obtain ⟨j, rfl⟩ := hQ hy
        rw [hpt, hpt] at hxy
        rw [h.inj (Subtype.ext hxy)]
      left := fun x hx y hy hxy => by
        obtain ⟨i, rfl⟩ := hQ hx
        obtain ⟨j, rfl⟩ := hQ hy
        rw [hpt, hpt]
        exact h.order i j (hvm.lt_iff_lt.1 hxy)
      size := by
        rw [card_image_of_injective _ hv, card_univ, Fintype.card_fin, hS] }
  have hmem : ∀ i, v i ∈ F.Q := fun i => mem_image_of_mem _ (mem_univ _)
  let e : Fin n ≃o ↥F.Q := StrictMono.orderIsoOfSurjective (fun i => (⟨v i, hmem i⟩ : ↥F.Q)) (fun i j h => hvm h) fun x => by
    obtain ⟨i, hi⟩ := hQ x.2
    exact ⟨i, Subtype.ext hi⟩
  refine ⟨F, e, ?_⟩
  funext i j k
  show (0 < ES7.side true * ES7.det (pt (v i)) (pt (v j)) (pt (v k))) = _
  rw [hpt, hpt, hpt]
  simp [ES7.side, pos]

/-- **The view of a numbering**, with the bound 44 from the 62 formulas. -/
theorem Numbering.view (hk : ∀ x ∈ kept, x.IsUnsat) (gp : ES7.GeneralPosition S) (avoid : ¬ ES7.HasHeptagon S) {c : ℕ}
    (hS : #S = 64 + c + 1) {A : ↥S} {p : Fin (64 + c) → ↥S} (h : Numbering S (64 + c) A p) :
    View c fun i j k => pos S (p i) (p j) (p k) := by
  obtain ⟨F, e, he⟩ := h.exists_frame hS
  rw [← he]
  refine View.pull ⟨⟨Bridge.fourPointRule gp, fun B hB hc => ?_, Bridge.noSeven gp avoid univ⟩, ?_, fun K hK => ?_⟩ e
  · exact Bridge.noCap gp avoid univ B hB (isCap_col.2 hc)
  · have := F.size
    rw [Fintype.card_coe]
    omega
  · have hK' : ∀ b, NoCup (col (Bridge.cupOf F) b) 6 K := by
      intro b
      cases b with
      | false => exact (Bridge.noCap gp avoid univ).subset (subset_univ _)
      | true => exact noCup_true.2 hK
    exact (Bridge.card_up K).symm.trans_le
      (Bridge.frameFacts_of_formulas (t24_of_kept hk) (s23_of_kept hk) (f69_of_kept hk) F gp avoid _
        ((Bridge.balanced_iff gp).2 hK')).bound44

/-- Some point has a numbering of the others. -/
theorem exists_numbering' {n : ℕ} (gp : ES7.GeneralPosition S) (hS : #S = n + 1) : ∃ A p, Numbering S n A p := by
  obtain ⟨F⟩ := ES7.makeFrame gp (card_pos.1 (by omega))
  have hQ : #F.Q = n := by have := F.size; omega
  let e : Fin n ≃o ↥F.Q := F.Q.orderIsoOfFin hQ
  let p : Fin n → ↥S := fun i => ⟨F.pt (e i), F.mem _ (e i).2⟩
  have hinj : Function.Injective p := fun i j h =>
    e.injective (Subtype.ext (F.inj (e i).2 (e j).2 (congrArg Subtype.val h)))
  have hne : ∀ i, p i ≠ ⟨F.o, F.root⟩ := fun i h => F.different _ (e i).2 (congrArg Subtype.val h)
  refine ⟨⟨F.o, F.root⟩, p, hinj, fun x => ⟨fun ⟨i, hi⟩ => hi ▸ hne i, fun hx => ?_⟩, fun i j hij =>
    F.left _ (e i).2 _ (e j).2 (e.lt_iff_lt.2 hij)⟩
  classical
  by_contra! hcon
  have h1 : (univ.image p) ⊆ (univ.erase x).erase ⟨F.o, F.root⟩ := fun y hy => by
    obtain ⟨i, _, rfl⟩ := mem_image.1 hy
    exact mem_erase.2 ⟨hne i, mem_erase.2 ⟨hcon i, mem_univ _⟩⟩
  have h2 := card_le_card h1
  rw [card_image_of_injective _ hinj, card_univ, Fintype.card_fin, card_erase_of_mem (mem_erase.2 ⟨hx.symm, mem_univ _⟩),
    card_erase_of_mem (mem_univ _), card_univ, Fintype.card_coe, hS] at h2
  have h3 : 1 < #S := one_lt_card.2 ⟨x, x.2, F.o, F.root, fun e => hx (Subtype.ext e)⟩
  omega

/-! ### The triangle -/

/-- All points lie in the triangle `A, B, C`, in clockwise order. -/
structure Tri (S : Finset Point) (A B C : ↥S) : Prop where
  abc : ES7.det (A : Point) B C < 0
  ab : ∀ x, x ≠ A → x ≠ B → ES7.det (A : Point) B x < 0
  bc : ∀ x, x ≠ B → x ≠ C → ES7.det (B : Point) C x < 0
  ca : ∀ x, x ≠ C → x ≠ A → ES7.det (C : Point) A x < 0

theorem Tri.rotate {A B C : ↥S} (h : Tri S A B C) : Tri S B C A :=
  ⟨by rw [← ES7.cyclic]; exact h.abc, h.bc, h.ca, h.ab⟩

theorem det_self₁ (a b : Point) : ES7.det a a b = 0 := by unfold ES7.det; ring
theorem det_self₂ (a b : Point) : ES7.det a b b = 0 := by unfold ES7.det; ring
theorem det_self₃ (a b : Point) : ES7.det a b a = 0 := by unfold ES7.det; ring

theorem Tri.ne {A B C : ↥S} (h : Tri S A B C) : A ≠ B ∧ B ≠ C ∧ A ≠ C := by
  have := h.abc
  refine ⟨?_, ?_, ?_⟩ <;> rintro rfl
  · rw [det_self₁] at this; exact lt_irrefl _ this
  · rw [det_self₂] at this; exact lt_irrefl _ this
  · rw [det_self₃] at this; exact lt_irrefl _ this

theorem exists_tri {n : ℕ} (hn : 3 ≤ n) (gp : ES7.GeneralPosition S) (hS : #S = n + 1)
    (hno : ∀ A p, Numbering S n A p → FourPointRule (fun i j k => pos S (p i) (p j) (p k)) ∧
      ∀ i H j : Fin n, i < H → H < j → ¬ Upper (fun i j k => pos S (p i) (p j) (p k)) univ H) :
    ∃ A B C, Tri S A B C := by
  obtain ⟨A, p, h⟩ := exists_numbering' gp hS
  obtain ⟨hr, hu⟩ := hno A p h
  let f : Fin n := ⟨0, by omega⟩
  let l : Fin n := ⟨n - 1, by omega⟩
  have hf : ∀ x, f ≤ x := fun x => Fin.le_def.2 (Nat.zero_le _)
  have hl : ∀ x, x ≤ l := fun x => Fin.le_def.2 (by have := x.2; show x.val ≤ n - 1; omega)
  have hfl : f < l := Fin.lt_def.2 (by show 0 < n - 1; omega)
  have hA : ∀ i, p i ≠ A := fun i => (h.range _).1 ⟨i, rfl⟩
  refine ⟨A, p f, p l, h.order _ _ hfl, fun x h1 h2 => ?_, fun x h1 h2 => ?_, fun x h1 h2 => ?_⟩
  · obtain ⟨i, rfl⟩ := (h.range x).2 h1
    exact h.order _ _ ((hf i).lt_of_ne fun e => h2 (by rw [e]))
  · by_cases hx : x = A
    · subst hx
      rw [← ES7.cyclic]
      exact h.order _ _ hfl
    · obtain ⟨i, rfl⟩ := (h.range x).2 hx
      have h3 : f < i := (hf i).lt_of_ne fun e => h1 (by rw [e])
      have h4 : i < l := (hl i).lt_of_ne fun e => h2 (by rw [e])
      have := under_chord hr hu hf hl h3 h4
      have h5 : 0 < ES7.det (p f : Point) (p i) (p l) := this
      have h6 : ES7.det (p f : Point) (p l) (p i) = - ES7.det (p f : Point) (p i) (p l) := by unfold ES7.det; ring
      rw [h6]
      exact neg_neg_of_pos h5
  · obtain ⟨i, rfl⟩ := (h.range x).2 h2
    have := h.order i l ((hl i).lt_of_ne fun e => h1 (by rw [e]))
    have h6 : ES7.det (p l : Point) A (p i) = ES7.det (A : Point) (p i) (p l) := by unfold ES7.det; ring
    rw [h6]
    exact this

/-- The order seen from a corner of the triangle. -/
theorem Tri.numbering {n : ℕ} (gp : ES7.GeneralPosition S) (hS : #S = n + 1) {A B C : ↥S} (h : Tri S A B C) :
    ∃ p, Numbering S n A p := by
  classical
  let X := {x : ↥S // x ≠ A}
  let r : X → X → Prop := fun x y => ES7.det (A : Point) (x : ↥S) (y : ↥S) < 0
  have key : ∀ b x y z : Point, ES7.det (A : Point) b x * ES7.det (A : Point) y z + ES7.det (A : Point) b z * ES7.det (A : Point) x y
      = ES7.det (A : Point) b y * ES7.det (A : Point) x z := fun b x y z => by unfold ES7.det; ring
  have hneg : ∀ {x : X}, (x : ↥S) ≠ B → ES7.det (A : Point) B (x : ↥S) < 0 := fun {x} hx => h.ab _ x.2 hx
  have hB : ∀ {x y : X}, r x y → (y : ↥S) ≠ B := by
    intro x y hxy hy
    have h1 : ES7.det (A : Point) (x : ↥S) (y : ↥S) < 0 := hxy
    by_cases hx : (x : ↥S) = B
    · rw [hx, hy, det_self₂] at h1
      exact lt_irrefl _ h1
    · have h2 := hneg hx
      rw [hy] at h1
      have h3 : ES7.det (A : Point) (x : ↥S) B = - ES7.det (A : Point) B (x : ↥S) := by unfold ES7.det; ring
      linarith
  have trans : ∀ x y z, r x y → r y z → r x z := by
    intro x y z hxy hyz
    have h1 : ES7.det (A : Point) (x : ↥S) (y : ↥S) < 0 := hxy
    have h2 : ES7.det (A : Point) (y : ↥S) (z : ↥S) < 0 := hyz
    have h3 := hneg (hB hxy)
    have h4 := hneg (hB hyz)
    show ES7.det (A : Point) (x : ↥S) (z : ↥S) < 0
    by_cases hx : (x : ↥S) = B
    · rw [hx]; exact h4
    · have h5 := hneg hx
      have h6 := key B (x : ↥S) (y : ↥S) (z : ↥S)
      by_contra h7
      have h8 := mul_pos_of_neg_of_neg h5 h2
      have h9 := mul_pos_of_neg_of_neg h4 h1
      have h10 := mul_nonpos_of_nonpos_of_nonneg h3.le (not_lt.1 h7)
      linarith
  have irrefl : ∀ x, ¬ r x x := fun x hx => by
    have : ES7.det (A : Point) (x : ↥S) (x : ↥S) < 0 := hx
    rw [det_self₂] at this
    exact lt_irrefl _ this
  have tri : ∀ x y, r x y ∨ x = y ∨ r y x := by
    intro x y
    by_cases hxy : x = y
    · exact Or.inr (Or.inl hxy)
    · have h1 := gp A A.2 (x : ↥S) (x : ↥S).2 (y : ↥S) (y : ↥S).2 (Subtype.coe_ne_coe.2 x.2.symm) (Subtype.coe_ne_coe.2 y.2.symm)
        (Subtype.coe_ne_coe.2 (Subtype.coe_ne_coe.2 hxy))
      rcases lt_or_gt_of_ne h1 with h | h
      · exact Or.inl h
      · refine Or.inr (Or.inr ?_)
        have h3 : ES7.det (A : Point) (y : ↥S) (x : ↥S) = - ES7.det (A : Point) (x : ↥S) (y : ↥S) := by unfold ES7.det; ring
        show ES7.det (A : Point) (y : ↥S) (x : ↥S) < 0
        rw [h3]
        exact neg_neg_of_pos h
  have hc : Fintype.card X = n := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, Fintype.card_coe, hS]
    omega
  -- number the points by how many come before
  let R : X → Fin n := fun x => ⟨#(univ.filter fun y => r y x), by
    rw [← hc, ← card_univ]
    exact card_lt_card ⟨subset_univ _, fun h' => irrefl x (mem_filter.1 (h' (mem_univ x))).2⟩⟩
  have hR : ∀ {x y}, r x y → R x < R y := fun {x y} hxy => Fin.lt_def.2 (card_lt_card ⟨fun v hv =>
    mem_filter.2 ⟨mem_univ _, trans _ _ _ (mem_filter.1 hv).2 hxy⟩, fun h' =>
      irrefl x (mem_filter.1 (h' (mem_filter.2 ⟨mem_univ _, hxy⟩))).2⟩)
  have hRi : Function.Injective R := fun x y hxy => by
    rcases tri x y with h' | h' | h'
    · exact absurd hxy (hR h').ne
    · exact h'
    · exact absurd hxy (hR h').ne'
  let e : X ≃ Fin n := Equiv.ofBijective R ((Fintype.bijective_iff_injective_and_card R).2 ⟨hRi, by rw [hc, Fintype.card_fin]⟩)
  refine ⟨fun i => (e.symm i : ↥S), Subtype.val_injective.comp e.symm.injective, fun x => ⟨fun ⟨i, hi⟩ => hi ▸ (e.symm i).2,
    fun hx => ⟨e ⟨x, hx⟩, by simp⟩⟩, fun i j hij => ?_⟩
  have h1 : R (e.symm i) = i := e.apply_symm_apply i
  have h2 : R (e.symm j) = j := e.apply_symm_apply j
  rcases tri (e.symm i) (e.symm j) with h' | h' | h'
  · exact h'
  · exact absurd (e.symm.injective h') hij.ne
  · have := hR h'
    rw [h1, h2] at this
    exact absurd this (not_lt.2 hij.le)

theorem Tri.first {n : ℕ} {A B C : ↥S} (h : Tri S A B C) {p : Fin n → ↥S} (hp : Numbering S n A p) {i : Fin n} (hi : i.val = 0) :
    p i = B := by
  obtain ⟨j, hj⟩ := (hp.range B).2 h.ne.1.symm
  by_contra hne
  have hij : i < j := by
    refine lt_of_le_of_ne (Fin.le_def.2 (by omega)) ?_
    rintro rfl
    exact hne hj
  have h1 := hp.order i j hij
  have h2 := h.ab (p i) ((hp.range _).1 ⟨i, rfl⟩) hne
  rw [hj] at h1
  have h3 : ES7.det (A : Point) (p i) B = - ES7.det (A : Point) B (p i) := by unfold ES7.det; ring
  linarith

theorem Tri.last {n : ℕ} {A B C : ↥S} (h : Tri S A B C) {p : Fin n → ↥S} (hp : Numbering S n A p) {i : Fin n} (hi : i.val + 1 = n) :
    p i = C := by
  obtain ⟨j, hj⟩ := (hp.range C).2 h.ne.2.2.symm
  by_contra hne
  have hij : j < i := by
    refine lt_of_le_of_ne (Fin.le_def.2 (by have := j.2; omega)) ?_
    rintro rfl
    exact hne hj
  have h1 := hp.order j i hij
  have h2 := h.ca (p i) hne ((hp.range _).1 ⟨i, rfl⟩)
  rw [hj] at h1
  have h3 : ES7.det (C : Point) A (p i) = - ES7.det (A : Point) C (p i) := by unfold ES7.det; ring
  linarith

/-- The two views that begin at the corner `B`: from `A`, and from `C` read backwards. -/
theorem Tri.twoViews (hk : ∀ x ∈ kept, x.IsUnsat) (gp : ES7.GeneralPosition S) (avoid : ¬ ES7.HasHeptagon S) {c : ℕ}
    (hS : #S = 64 + c + 1) {A B C : ↥S} (h : Tri S A B C) {p r : Fin (64 + c) → ↥S} (hp : Numbering S (64 + c) A p)
    (hr : Numbering S (64 + c) C r) : TwoViews (pos S) p (r ∘ Fin.rev) c A C where
  rot x y z _ _ _ := pos_rot x y z
  swap' x y z h1 h2 h3 := pos_swap gp h1 h2 h3
  view₁ := hp.view hk gp avoid hS
  view₂ := ((hr.view hk gp avoid hS).reversed).pull (revIso _)
  inj₁ := hp.inj
  inj₂ := hr.inj.comp Fin.rev_injective
  range₁ := hp.range
  range₂ x := by
    rw [← hr.range x]
    exact ⟨fun ⟨i, hi⟩ => ⟨Fin.rev i, hi⟩, fun ⟨i, hi⟩ => ⟨Fin.rev i, by simpa using hi⟩⟩
  order₁ i j hij := not_lt.2 (hp.order i j hij).le
  order₂ i j hij := by
    have h1 := hr.order (Fin.rev j) (Fin.rev i) (Fin.rev_lt_rev.2 hij)
    have h3 : ES7.det (C : Point) (r (Fin.rev i)) (r (Fin.rev j)) = - ES7.det (C : Point) (r (Fin.rev j)) (r (Fin.rev i)) := by
      unfold ES7.det; ring
    show 0 < ES7.det (C : Point) (r (Fin.rev i)) (r (Fin.rev j))
    linarith
  first i j hi hj := (h.first hp hi).trans (h.rotate.rotate.last hr (by simp only [Fin.val_rev]; omega)).symm
  last₁ i hi := h.last hp hi
  last₂ i hi := h.rotate.rotate.first hr (by simp only [Fin.val_rev]; omega)

/-! ### The final count -/

theorem exists_prefix {N : Type} {n : ℕ} {p q : Fin n → N} (h : ∃ i, p i ≠ q i) : ∃ m, Prefix p q m := by
  classical
  have h' : ∃ m, ∃ i : Fin n, i.val = m ∧ p i ≠ q i := by
    obtain ⟨i, hi⟩ := h
    exact ⟨i, i, rfl, hi⟩
  refine ⟨Nat.find h', fun i hi => ?_, Nat.find_spec h'⟩
  by_contra hne
  exact Nat.find_min h' hi ⟨i, rfl, hne⟩

theorem Tri.false_of_le (hk : ∀ x ∈ kept, x.IsUnsat) (gp : ES7.GeneralPosition S) (avoid : ¬ ES7.HasHeptagon S) {c : ℕ}
    (hS : #S = 64 + c + 1) (hpre : PrefixHit c) (hsplit : Split c) {A B C : ↥S} (h : Tri S A B C) {a b d : Fin (64 + c) → ↥S}
    (ha : Numbering S (64 + c) A a) (hb : Numbering S (64 + c) B b) (hd : Numbering S (64 + c) C d) {m m₁ m₂ : ℕ}
    (h0 : Prefix a (d ∘ Fin.rev) m) (h1 : Prefix b (a ∘ Fin.rev) m₁) (h2 : Prefix d (b ∘ Fin.rev) m₂) (hm₁ : m ≤ m₁) (hm₂ : m ≤ m₂) :
    False := by
  classical
  have t0 := h.twoViews hk gp avoid hS ha hd
  have t1 := h.rotate.twoViews hk gp avoid hS hb ha
  have t2 := h.rotate.rotate.twoViews hk gp avoid hS hd hb
  refine hsplit ↥S (pos S) a (d ∘ Fin.rev) A C m t0 h0 (fun i hi => ?_) fun i hi => ?_
  · exact (hpre ↥S (pos S) _ _ _ _ t1 i fun j hj => h1.1 j (by have := Fin.le_def.1 hj; omega)).2
  · have := (hpre ↥S (pos S) _ _ _ _ t2 i fun j hj => h2.1 j (by have := Fin.le_def.1 hj; omega)).1
    have e : (d ∘ Fin.rev) ∘ Fin.rev = d := by funext j; simp
    rw [e]
    exact this

end Geometry

/-- **`65 + c` points**, from the parts and the 62 formulas for the kept points. -/
theorem points_of {c : ℕ} (hno : NoCorner c) (hpre : PrefixHit c) (hsplit : Split c) (hk : ∀ x ∈ kept, x.IsUnsat) :
    ∀ S : Finset (ℝ × ℝ), 65 + c ≤ #S →
      (∀ a ∈ S, ∀ b ∈ S, ∀ d ∈ S, a ≠ b → a ≠ d → b ≠ d → ¬ Collinear ℝ {a, b, d}) →
      ∃ T ⊆ S, #T = 7 ∧ ConvexIndependent ℝ ((↑) : T → ℝ × ℝ) := by
  classical
  intro S₀ h65 hS₀
  by_contra! hcon
  obtain ⟨S, hSS, hc⟩ := exists_subset_card_eq h65
  have gp : ES7.GeneralPosition S := Bridge.generalPosition_of fun a ha b hb d hd => hS₀ a (hSS ha) b (hSS hb) d (hSS hd)
  have avoid : ¬ ES7.HasHeptagon S := fun ⟨T, h1, h2, h3⟩ => hcon T (h1.trans hSS) h2 h3
  have hS : #S = 64 + c + 1 := by omega
  obtain ⟨A, B, C, h⟩ := exists_tri (n := 64 + c) (by omega) gp hS fun A p hp => by
    have v := hp.view hk gp avoid hS
    exact ⟨v.amb.rule, hno _ _ v⟩
  obtain ⟨a, ha⟩ := h.numbering gp hS
  obtain ⟨b, hb⟩ := h.rotate.numbering gp hS
  obtain ⟨d, hd⟩ := h.rotate.rotate.numbering gp hS
  let z : Fin (64 + c) := ⟨63 + c, by omega⟩
  have hz : z.val + 1 = 64 + c := by show 63 + c + 1 = 64 + c; omega
  have hz' : (Fin.rev z).val = 0 := by simp only [Fin.val_rev]; omega
  obtain ⟨m, hm⟩ := exists_prefix (p := a) (q := d ∘ Fin.rev) ⟨z, by
    rw [h.last ha hz, Function.comp, h.rotate.rotate.first hd hz']
    exact h.ne.2.2.symm⟩
  obtain ⟨m₁, hm₁⟩ := exists_prefix (p := b) (q := a ∘ Fin.rev) ⟨z, by
    rw [h.rotate.last hb hz, Function.comp, h.first ha hz']
    exact h.ne.1⟩
  obtain ⟨m₂, hm₂⟩ := exists_prefix (p := d) (q := b ∘ Fin.rev) ⟨z, by
    rw [h.rotate.rotate.last hd hz, Function.comp, h.rotate.first hb hz']
    exact h.ne.2.1⟩
  rcases le_total m m₁ with h1 | h1 <;> rcases le_total m m₂ with h2 | h2 <;> rcases le_total m₁ m₂ with h3 | h3
  · exact h.false_of_le hk gp avoid hS hpre hsplit ha hb hd hm hm₁ hm₂ h1 h2
  · exact h.false_of_le hk gp avoid hS hpre hsplit ha hb hd hm hm₁ hm₂ h1 h2
  · exact h.rotate.rotate.false_of_le hk gp avoid hS hpre hsplit hd ha hb hm₂ hm hm₁ h2 (h2.trans h1)
  · exact h.rotate.rotate.false_of_le hk gp avoid hS hpre hsplit hd ha hb hm₂ hm hm₁ h2 h3
  · exact h.rotate.false_of_le hk gp avoid hS hpre hsplit hb hd ha hm₁ hm₂ hm h3 h1
  · exact h.rotate.false_of_le hk gp avoid hS hpre hsplit hb hd ha hm₁ hm₂ hm (h1.trans h2) h1
  · exact h.rotate.false_of_le hk gp avoid hS hpre hsplit hb hd ha hm₁ hm₂ hm h3 h1
  · exact h.rotate.rotate.false_of_le hk gp avoid hS hpre hsplit hd ha hb hm₂ hm hm₁ h2 h3

end Heptagon.ThreeViews
