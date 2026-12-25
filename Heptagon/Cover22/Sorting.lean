/-
Copyright (c) 2026 Wilhelm Klopp. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AI systems (Claude, by Anthropic), directed by Wilhelm Klopp
-/
module

public import Heptagon.Cover22.Menger
public import Heptagon.Cover22.Paths
public import Heptagon.Plane

/-!
# The paths of a strict side, sorted

After "Twenty-two points meet every six-cup, and an upper bound for the convex heptagon problem" (hexagonmath.org/2612.07752).

The section on the paths at a split. `Side.exists_raw`: `k` paths from the slope-interval
network, `k` the size of a smallest transversal. `uncross`: removing inversions, once for all; instead of single swaps take,
among all admissible assignments, one with the largest sum of products of positions. It is used twice, for the ends and for
the starts of first digit 3; the middle parts of the paths never change. The result is `Corner.exists_paths` (left
side) and `Corner.exists_paths_right`.
-/

@[expose] public section

open Finset

namespace Heptagon.Cover22

open FourCap

variable {P : Type*} [LinearOrder P] {cup : P → P → P → Prop} {Q : Finset P} {F G : Finset (Finset P)} {H : P}

/-- The signs come from slopes: `x < y < z` is a cup if the slope from `x` to `y` is smaller than that from `y` to `z`. -/
def Slopes (cup : P → P → P → Prop) : Prop :=
  ∃ σ : P → P → ℝ, ∀ x y z, x < y → y < z → (cup x y z ↔ σ x y < σ y z)

omit [LinearOrder P] in
theorem slopes_of_planar {n : ℕ} {cup : Fin n → Fin n → Fin n → Prop} (h : Planar cup) : Slopes cup := by
  obtain ⟨t, y, ht, h⟩ := h
  refine ⟨fun i j => (y j - y i) / (t j - t i), fun i j k hij hjk => ?_⟩
  rw [div_lt_div_iff₀ (sub_pos.2 (ht hij)) (sub_pos.2 (ht hjk))]
  exact (h i j k hij hjk).2

theorem Slopes.dual (h : Slopes cup) : Slopes (P := Pᵒᵈ) (rev cup) := by
  obtain ⟨σ, h⟩ := h
  exact ⟨fun x y => - σ y.ofDual x.ofDual, fun x y z hxy hyz =>
    (h z.ofDual y.ofDual x.ofDual hyz hxy).trans neg_lt_neg_iff.symm⟩

/-- Finitely many slopes can be numbered. -/
theorem Slopes.ranks [Fintype P] (h : Slopes cup) :
    ∃ σ : P → P → ℕ, ∀ x y z, x < y → y < z → (cup x y z ↔ σ x y < σ y z) := by
  classical
  obtain ⟨σ, h⟩ := h
  let S : Finset ℝ := univ.image fun q : P × P => σ q.1 q.2
  have key : ∀ {a b : ℝ}, a ∈ S → (a < b ↔ #(S.filter (· < a)) < #(S.filter (· < b))) := by
    intro a b ha
    constructor
    · intro hab
      refine card_lt_card ⟨fun v hv => ?_, fun hsub => ?_⟩
      · obtain ⟨h1, h2⟩ := mem_filter.1 hv
        exact mem_filter.2 ⟨h1, h2.trans hab⟩
      · exact lt_irrefl a (mem_filter.1 (hsub (mem_filter.2 ⟨ha, hab⟩))).2
    · intro hlt
      by_contra hab
      refine absurd hlt (not_lt.2 (card_le_card fun v hv => ?_))
      obtain ⟨h1, h2⟩ := mem_filter.1 hv
      exact mem_filter.2 ⟨h1, h2.trans_le (not_lt.1 hab)⟩
  exact ⟨fun x y => #(S.filter (· < σ x y)), fun x y z hxy hyz =>
    (h x y z hxy hyz).trans (key (mem_image.2 ⟨(x, y), mem_univ _, rfl⟩))⟩

/-! ### Removing inversions -/

/-- **Sorting.** Items `i` with places `b i` get objects `a (σ i)`; `V i x` says that `x` may be given to `i`. If any two high
objects at an inversion may be exchanged, there is an admissible assignment in which the high objects are in the order of
their places. -/
theorem uncross [Fintype P] {k : ℕ} (b a : Fin k → P) (hi : P → Prop) (V : Fin k → P → Prop) (hV : ∀ i, V i (a i))
    (ex : ∀ i j x y, hi x → hi y → V i x → V j y → b i < b j → y < x → V i y ∧ V j x)
    (hb : ∀ i j x y, i ≠ j → hi x → hi y → V i x → V j y → b i ≠ b j) :
    ∃ σ : Equiv.Perm (Fin k), (∀ i, V i (a (σ i))) ∧
      ∀ i j, hi (a (σ i)) → hi (a (σ j)) → a (σ i) < a (σ j) → b i < b j := by
  classical
  let φ : P → ℤ := fun x => (#(univ.filter (· < x)) : ℤ)
  have hφ : ∀ {x y}, x < y → φ x < φ y := fun {x y} h => by
    refine Nat.cast_lt.2 (card_lt_card ⟨fun v hv => ?_, fun hsub => ?_⟩)
    · exact mem_filter.2 ⟨mem_univ _, (mem_filter.1 hv).2.trans h⟩
    · exact lt_irrefl x (mem_filter.1 (hsub (mem_filter.2 ⟨mem_univ _, h⟩))).2
  obtain ⟨σ, hσ, hmax⟩ := exists_max_image (univ.filter fun σ : Equiv.Perm (Fin k) => ∀ i, V i (a (σ i)))
    (fun σ => ∑ i, φ (b i) * φ (a (σ i))) ⟨1, mem_filter.2 ⟨mem_univ _, hV⟩⟩
  have hσ := (mem_filter.1 hσ).2
  refine ⟨σ, hσ, fun i j h1 h2 hlt => ?_⟩
  have hij : i ≠ j := fun e => by rw [e] at hlt; exact lt_irrefl _ hlt
  refine lt_of_le_of_ne (not_lt.1 fun hji => ?_) (hb i j _ _ hij h1 h2 (hσ i) (hσ j))
  obtain ⟨g1, g2⟩ := ex j i _ _ h2 h1 (hσ j) (hσ i) hji hlt
  let τ : Equiv.Perm (Fin k) := (Equiv.swap i j).trans σ
  have ti : τ i = σ j := by simp [τ]
  have tj : τ j = σ i := by simp [τ]
  have tl : ∀ l, l ≠ i → l ≠ j → τ l = σ l := fun l h h' => by simp [τ, Equiv.swap_apply_of_ne_of_ne h h']
  have hτ : ∀ l, V l (a (τ l)) := fun l => by
    by_cases h : l = i
    · rw [h, ti]; exact g2
    · by_cases h' : l = j
      · rw [h', tj]; exact g1
      · rw [tl l h h']; exact hσ l
  have h3 := hmax τ (mem_filter.2 ⟨mem_univ _, hτ⟩)
  have h4 : ∑ l, (φ (b l) * φ (a (τ l)) - φ (b l) * φ (a (σ l)))
      = (φ (b i) * φ (a (τ i)) - φ (b i) * φ (a (σ i))) + (φ (b j) * φ (a (τ j)) - φ (b j) * φ (a (σ j))) :=
    Fintype.sum_eq_add i j hij fun l hl => by rw [tl l hl.1 hl.2, sub_self]
  rw [sum_sub_distrib, ti, tj] at h4
  have h5 := mul_pos (sub_pos.2 (hφ hji)) (sub_pos.2 (hφ hlt))
  nlinarith

/-! ### The paths of the network -/

/-- If two paths have the same point `v` at the same inner position, with neighbours `i, j` and `s, t`, then `i, v, t` or `s, v, j` is a cap. -/
def Cross (cup : P → P → P → Prop) (r r' : Fin 6 → P) (a b c : Fin 6) : Prop :=
  r b = r' b → ¬ cup (r a) (r b) (r' c) ∨ ¬ cup (r' a) (r' b) (r c)

/-- **`k` paths.** If every transversal of the family `G` of 6-cups has at least `k` points, there are `k` 6-cups made of
segments of members, each at its position, with different starts, different ends, and a negative cross turn at every shared
inner position. -/
theorem Side.exists_raw [Fintype P] (hr : FourPointRule cup) (hs : Slopes cup) (hG : SixCups cup Q G) {k : ℕ}
    (hk : ∀ T : Finset P, (∀ D ∈ G, ∃ v ∈ D, v ∈ T) → k ≤ #T) :
    ∃ r : Fin k → Fin 6 → P, (∀ j, SixIn cup G (r j)) ∧ ∀ i j, i ≠ j → r i 0 ≠ r j 0 ∧ r i 5 ≠ r j 5 ∧
      Cross cup (r i) (r j) 0 1 2 ∧ Cross cup (r i) (r j) 1 2 3 ∧ Cross cup (r i) (r j) 2 3 4 ∧
      Cross cup (r i) (r j) 3 4 5 := by
  classical
  obtain ⟨σ, hσ⟩ := hs.ranks
  let E : Set (ℕ → P) := {e | ∃ D ∈ G, (∀ s < 5, e s < e (s + 1)) ∧ ∀ s ≤ 5, e s ∈ D}
  obtain ⟨d, d1, d2, d3⟩ := exists_paths σ (L := 5) (by norm_num) E
    (by
      rintro e ⟨D, hD, e1, e2⟩ s hs
      have l1 := e1 s (by omega)
      have l2 := e1 (s + 1) (by omega)
      exact (hσ _ _ _ l1 l2).1 ((hG D hD).2.1 _ (e2 s (by omega)) _ (e2 (s + 1) (by omega)) _ (e2 (s + 2) hs) l1 l2))
    (k := k) (by
      intro T hT
      refine hk T fun D hD => ?_
      obtain ⟨r, h, hrD⟩ := Side.exists_sixIn hG hD
      let e : ℕ → P := fun s => if h : s < 6 then r ⟨s, h⟩ else r 0
      have he : ∀ s (h : s < 6), e s = r ⟨s, h⟩ := fun s h => dite_eq_left h
      obtain ⟨s, hs, hsT⟩ := hT e ⟨D, hD, fun s hs => by
        rw [he s (by omega), he (s + 1) (by omega)]
        exact h.mono (Nat.lt_succ_self s), fun s hs => by rw [he s (by omega)]; exact hrD _⟩
      exact ⟨e s, by rw [he s (by omega)]; exact hrD _, hsT⟩)
  let r : Fin k → Fin 6 → P := fun i t => d i t
  -- the segments
  have seg : ∀ i, ∀ s < 5, d i s < d i (s + 1) ∧ d i s ∈ pts G ∧ d i (s + 1) ∈ pts G := by
    intro i s hs
    obtain ⟨e, ⟨D, hD, e1, e2⟩, a1, a2⟩ := d1 i s hs
    rw [← a1, ← a2]
    exact ⟨e1 s hs, mem_pts.2 ⟨D, hD, e2 s (by omega)⟩, mem_pts.2 ⟨D, hD, e2 (s + 1) (by omega)⟩⟩
  have trn : ∀ i, ∀ s, s + 2 ≤ 5 → cup (d i s) (d i (s + 1)) (d i (s + 2)) := fun i s hs =>
    (hσ _ _ _ (seg i s (by omega)).1 (seg i (s + 1) (by omega)).1).2 (d2 i s hs)
  have roles : ∀ e ∈ E, e 0 ∈ starts G ∧ e 5 ∈ ends G := by
    rintro e ⟨D, hD, e1, e2⟩
    have hm : StrictMono fun t : Fin 6 => e t := Fin.strictMono_iff_lt_succ.2 fun t => e1 t t.isLt
    exact Side.roles_of_member hD (hG D hD).2.2 hm fun t => e2 t (by have := t.isLt; omega)
  have six : ∀ i, SixIn cup G (r i) := by
    intro i
    obtain ⟨m1, m2⟩ := Side.all_cups hr (r := r i) (seg i 0 (by omega)).1 (seg i 1 (by omega)).1 (seg i 2 (by omega)).1
      (seg i 3 (by omega)).1 (seg i 4 (by omega)).1 (trn i 0 (by omega)) (trn i 1 (by omega)) (trn i 2 (by omega))
      (trn i 3 (by omega))
    refine ⟨m1, m2, fun t => ?_, ?_, ?_⟩
    · show d i (t : ℕ) ∈ pts G
      by_cases ht : (t : ℕ) < 5
      · exact (seg i t ht).2.1
      · have h5 : (t : ℕ) = 4 + 1 := by have := t.isLt; omega
        rw [h5]
        exact (seg i 4 (by omega)).2.2
    · obtain ⟨e, he, a1, _⟩ := d1 i 0 (by omega)
      have h0 := (roles e he).1
      rw [a1] at h0
      exact h0
    · obtain ⟨e, he, _, a2⟩ := d1 i 4 (by omega)
      have h5 := (roles e he).2
      rw [show e 5 = d i 5 from a2] at h5
      exact h5
  -- disjoint intervals give a negative cross turn
  have crs : ∀ i j, i ≠ j → ∀ s, s + 2 ≤ 5 → d i (s + 1) = d j (s + 1) →
      ¬ cup (d i s) (d i (s + 1)) (d j (s + 2)) ∨ ¬ cup (d j s) (d j (s + 1)) (d i (s + 2)) := by
    intro i j hij s hs e
    have a1 := (seg i s (by omega)).1
    have a2 : d i (s + 1) < d i (s + 2) := (seg i (s + 1) (by omega)).1
    have b1 := (seg j s (by omega)).1
    have b2 : d j (s + 1) < d j (s + 2) := (seg j (s + 1) (by omega)).1
    rcases (d3 i j hij).2.2 s hs e with h | h
    · right
      rw [← e] at b1 ⊢
      rw [hσ _ _ _ b1 a2]
      rw [← e] at h
      omega
    · left
      rw [e] at a1 ⊢
      rw [hσ _ _ _ a1 b2]
      rw [e] at h
      omega
  exact ⟨r, six, fun i j hij => ⟨(d3 i j hij).1, (d3 i j hij).2.1, crs i j hij 0 (by omega), crs i j hij 1 (by omega),
    crs i j hij 2 (by omega), crs i j hij 3 (by omega)⟩⟩

/-! ### The sorted paths -/

variable [∀ a b c, Decidable (cup a b c)]

/-- A selection of sorted paths, in the same order, is sorted. -/
theorem Paths.comp {k l : ℕ} {r : Fin k → Fin 6 → P} (h : Paths cup Q F H r) {f : Fin l → Fin k} (hf : StrictMono f) :
    Paths cup Q F H fun j => r (f j) where
  six := fun _ => h.six _
  start_lt := fun _ _ hij => h.start_lt _ _ (hf hij)
  end_ne := fun _ _ hij => h.end_ne _ _ (hf.injective.ne hij)
  pen_ne := fun _ _ hij => h.pen_ne _ _ (hf.injective.ne hij)
  pen_ne_end := fun _ _ => h.pen_ne_end _ _
  pen_turn := fun _ _ => h.pen_turn _ _
  pen_lt := fun _ _ => h.pen_lt _ _
  high_rank := fun _ => h.high_rank _
  high_ne_start := fun _ _ => h.high_ne_start _ _
  high_lt := fun _ _ => h.high_lt _ _
  c_ne := fun _ _ hij => h.c_ne _ _ (hf.injective.ne hij)
  z_ne := fun _ _ hij => h.z_ne _ _ (hf.injective.ne hij)
  cross_b := fun _ _ hij => h.cross_b _ _ (hf.injective.ne hij)
  cross_c := fun _ _ hij => h.cross_c _ _ (hf.injective.ne hij)
  cross_z := fun _ _ hij => h.cross_z _ _ (hf.injective.ne hij)

/-- **The paths at a genuine split, left side.** If every transversal of the strict left family has at least `k` points, there
are `k` paths with all the properties `Paths`. -/
theorem Corner.exists_paths [Fintype P] (A : Ambient cup Q) (C : Corner cup Q F H) (hs : Slopes cup) {k : ℕ}
    (hk : ∀ T : Finset P, (∀ D ∈ left F H, ∃ v ∈ D, v ∈ T) → k ≤ #T) :
    ∃ r : Fin k → Fin 6 → P, Paths cup Q F H r := by
  classical
  have B := A.ban
  have hr := B.rule
  have hL := Side.six_left C.six (H := H)
  have hLQ : pts (left F H) ⊆ Q := Side.pts_sub hL
  have hF := Side.pts_sub C.six
  have hH := hF C.live
  obtain ⟨r, six, raw⟩ := Side.exists_raw hr hs hL hk
  have mem : ∀ i t, r i t ∈ Q := fun i t => hLQ ((six i).live t)
  have lt : ∀ i {s t : Fin 6}, s < t → r i s < r i t := fun i _ _ h => (six i).mono h
  -- the ends
  let VE : Fin k → P → Prop := fun i x => x ∈ ends (left F H) ∧ r i 4 < x ∧ ¬ cup (r i 4) x H
  have penNe : ∀ i j, i ≠ j → r i 4 ≠ r j 4 := by
    intro i j hij e
    rcases (raw i j hij).2.2.2.2.2 e with h | h
    · refine h ?_
      rw [e]
      exact Side.into_last A C (six j) (mem i 3) (by rw [← e]; exact lt i (by decide))
    · refine h ?_
      rw [← e]
      exact Side.into_last A C (six i) (mem j 3) (by rw [e]; exact lt j (by decide))
  obtain ⟨τ, hτ, hτs⟩ := uncross (fun i => r i 4) (fun i => r i 5) (fun _ => True) VE
    (fun i => ⟨(six i).last, lt i (by decide), Side.last_turn A C (six i)⟩)
    (by
      rintro i j x y - - ⟨x1, x2, x3⟩ ⟨y1, y2, y3⟩ hb hyx
      obtain ⟨r', h', rfl⟩ := Side.exists_sixIn_end hL y1
      have hxF := Side.left_pts (Side.ends_pts x1)
      have t1 := Side.end_turn A C h' hxF.1 hyx hxF.2
      have t2 := Side.pen_turn A C (six i) (six j) hb
      refine ⟨⟨y1, hb.trans y2, fun h => ?_⟩, ⟨x1, y2.trans hyx, fun h => ?_⟩⟩
      · exact (hr _ _ _ _ (hb.trans y2) hyx hxF.2).2.2.2.2.2.2.1 ⟨h, x3, t1⟩
      · exact (hr _ _ _ _ hb (y2.trans hyx) hxF.2).2.2.2.2.2.2.1 ⟨t2, x3, h⟩)
    (fun i j _ _ hij _ _ _ _ => penNe i j hij)
  have intoE : ∀ i, cup (r i 3) (r i 4) (r (τ i) 5) := fun i => by
    obtain ⟨x1, x2, x3⟩ := hτ i
    have hx := Side.left_pts (Side.ends_pts x1)
    exact Side.turn_into B (Side.four_le_of_turn A C (mem i 4) hx.1 x2 hx.2 x3) (mem i 3) (lt i (by decide))
  -- the starts
  let hi : P → Prop := fun x => hgt cup Q x = 3
  let VS : Fin k → P → Prop := fun i x =>
    x ∈ starts (left F H) ∧ x < r i 1 ∧ cup x (r i 1) (r i 2) ∧ (hi x ∧ hi (r i 0) ∨ x = r i 0)
  have rank5 : ∀ i x, VS i x → 5 ≤ rkO cup Q x (r i 1) := by
    rintro i x ⟨x1, x2, x3, -⟩
    have h1 := rkO_step hr (hLQ (Side.starts_pts x1)) (mem i 1) (mem i 2) x2 (lt i (by decide)) x3
    have h2 := (Side.rkO_six hr (six i) hLQ).1
    omega
  have rank4 : ∀ i x, hi x → VS i x → 4 ≤ rk (neg cup) Q x (r i 1) := fun i x h1 h2 =>
    Side.high_edge B h1 (rank5 i x h2)
  have VS0 : ∀ i, VS i (r i 0) := fun i =>
    ⟨(six i).start, lt i (by decide), (six i).isCup 0 1 2 (by decide) (by decide), Or.inr rfl⟩
  have hi0 : ∀ i x, hi x → VS i x → hi (r i 0) := by
    rintro i x hx ⟨-, -, -, h | h⟩
    · exact h.2
    · exact h ▸ hx
  have secNe : ∀ i j, i ≠ j → hi (r i 0) → hi (r j 0) → r i 1 ≠ r j 1 := by
    intro i j hij h1 h2 e
    rcases (raw i j hij).2.2.1 e with h | h
    · exact h (Side.turn_out B (rank4 i _ h1 (VS0 i)) (mem j 2) (by rw [e]; exact lt j (by decide)))
    · exact h (Side.turn_out B (rank4 j _ h2 (VS0 j)) (mem i 2) (by rw [← e]; exact lt i (by decide)))
  obtain ⟨σ, hσ, hσs⟩ := uncross (fun i => r i 1) (fun i => r i 0) hi VS VS0
    (by
      intro i j x y hx hy vx vy hb hyx
      have x5 := rank5 i x vx
      have x4 := rank4 i x hx vx
      have y4 := rank4 j y hy vy
      have xi := hi0 i x hx vx
      have yj := hi0 j y hy vy
      obtain ⟨x1, x2, x3, -⟩ := vx
      obtain ⟨y1, y2, y3, -⟩ := vy
      have hxQ := hLQ (Side.starts_pts x1)
      have hyQ := hLQ (Side.starts_pts y1)
      have ybi := hyx.trans x2
      have jc : r j 1 < r j 2 := lt j (by decide)
      -- otherwise `r i 1` would start a 6-cup
      have s1 : cup y (r i 1) (r j 1) := by
        by_contra n
        have c1 : cup (r i 1) (r j 1) (r j 2) := by
          by_contra n'
          exact (hr _ _ _ _ ybi hb jc).2.2.2.2.2.1 ⟨n, y3, n'⟩
        have o1 := rkO_step hr (mem i 1) (mem j 1) (mem j 2) hb jc c1
        have o2 := (Side.rkO_six hr (six j) hLQ).1
        have o3 := rkO_step hr hxQ (mem i 1) (mem j 1) x2 hb (Side.turn_out B x4 (mem j 1) hb)
        have := rkO_le B x (r i 1)
        omega
      have s2 := rk_mono' (neg_rule hr) hyQ (mem i 1) ybi hb (not_not_intro s1)
      have s3 : ¬ cup y x (r j 1) := fun h => by
        have h1 := rk_mono' (neg_rule hr) hyQ hxQ hyx (x2.trans hb) (not_not_intro h)
        have h2 := IsSt.rk_le B (i := y) (j := x) ⟨_, x5⟩
        omega
      refine ⟨⟨y1, ybi, Side.turn_out B (y4.trans s2) (mem i 2) (lt i (by decide)), Or.inl ⟨hy, xi⟩⟩,
        ⟨x1, x2.trans hb, ?_, Or.inl ⟨hx, yj⟩⟩⟩
      by_contra n
      exact (hr _ _ _ _ hyx (x2.trans hb) jc).2.2.2.2.2.1 ⟨s3, y3, n⟩)
    (fun i j x y hij hx hy vx vy => secNe i j hij (hi0 i x hx vx) (hi0 j y hy vy))
  -- the paths
  let q : Fin k → Fin 6 → P := fun i => ![r (σ i) 0, r i 1, r i 2, r i 3, r i 4, r (τ i) 5]
  have qsix : ∀ i, SixIn cup (left F H) (q i) := by
    intro i
    obtain ⟨x1, x2, x3, -⟩ := hσ i
    obtain ⟨y1, y2, -⟩ := hτ i
    obtain ⟨m1, m2⟩ := Side.all_cups hr (r := q i) x2 (lt i (by decide)) (lt i (by decide)) (lt i (by decide)) y2 x3
      ((six i).isCup 1 2 3 (by decide) (by decide)) ((six i).isCup 2 3 4 (by decide) (by decide)) (intoE i)
    refine ⟨m1, m2, fun t => ?_, x1, y1⟩
    fin_cases t
    exacts [Side.starts_pts x1, (six i).live 1, (six i).live 2, (six i).live 3, (six i).live 4, Side.ends_pts y1]
  have qhi : ∀ i, hi (r (σ i) 0) → 4 ≤ rk (neg cup) Q (r (σ i) 0) (r i 1) := fun i h => rank4 i _ h (hσ i)
  have hsinj : Function.Injective fun i => r (σ i) 0 := fun i j e => by
    by_contra hij
    exact (raw _ _ (σ.injective.ne hij)).1 e
  let ρ : Equiv.Perm (Fin k) := Tuple.sort fun i => r (σ i) 0
  have hρ : StrictMono fun i => r (σ (ρ i)) 0 :=
    (Tuple.monotone_sort fun i => r (σ i) 0).strictMono_of_injective (hsinj.comp ρ.injective)
  have ne : ∀ {i j}, i ≠ j → ρ i ≠ ρ j := fun h => ρ.injective.ne h
  refine ⟨fun i => q (ρ i), ⟨fun i => qsix _, fun i j hij => hρ hij, fun i j hij => ?_, fun i j hij => ?_, fun i j => ?_,
    fun i j => ?_, fun i j => ?_, fun i h => ?_, fun i j h => ?_, fun i j h1 h2 h3 => ?_, fun i j hij h1 h2 => ?_,
    fun i j hij h1 h2 => ?_, fun i j hij e => ?_, fun i j hij => ?_, fun i j hij => ?_⟩⟩
  · exact (raw _ _ (τ.injective.ne (ne hij))).2.1
  · exact penNe _ _ (ne hij)
  · exact Side.pen_ne_end A C (qsix _) (qsix _)
  · exact Side.pen_turn A C (qsix _) (qsix _)
  · exact hτs _ _ trivial trivial
  · exact qhi _ h
  · -- the second vertex of a high start is no start
    intro e
    have e : r (ρ i) 1 = r (σ (ρ j)) 0 := e
    have h1 := qhi _ h
    have h2 := (Side.rkO_six hr (qsix (ρ j)) hLQ).2
    have h3 : r (σ (ρ i)) 0 < r (ρ i) 1 := (hσ (ρ i)).2.1
    have h4 : r (σ (ρ j)) 0 < r (ρ j) 1 := (hσ (ρ j)).2.1
    rw [e] at h1 h3
    exact st_neg B h2 (mem _ 0) h3 (Side.turn_out B h1 (mem _ 1) h4)
  · exact hσs _ _ h1 h2 h3
  · -- `D(c,z) = 1` twice
    intro e
    have e : r (ρ i) 2 = r (ρ j) 2 := e
    have h1 : rk (neg cup) Q (r (ρ i) 2) (r (ρ i) 3) < 2 := h1
    have h2 : rk (neg cup) Q (r (ρ j) 2) (r (ρ j) 3) < 2 := h2
    rcases (raw _ _ (ne hij)).2.2.2.1 e with h | h
    · have l1 := lt (ρ i) (s := 1) (t := 2) (by decide)
      have h3 := rkD_step hr (mem _ 1) (mem _ 2) (mem (ρ j) 3) l1 (by rw [e]; exact lt _ (by decide)) h
      have h4 := one_le_rk (c := neg cup) (mem _ 1) (mem _ 2) l1
      rw [e] at h3 h4
      omega
    · have l1 := lt (ρ j) (s := 1) (t := 2) (by decide)
      have h3 := rkD_step hr (mem _ 1) (mem _ 2) (mem (ρ i) 3) l1 (by rw [← e]; exact lt _ (by decide)) h
      have h4 := one_le_rk (c := neg cup) (mem _ 1) (mem _ 2) l1
      rw [← e] at h3 h4
      omega
  · -- `D(c,z) ≥ 2` twice
    intro e
    have e : r (ρ i) 3 = r (ρ j) 3 := e
    have h1 : 2 ≤ rk (neg cup) Q (r (ρ i) 2) (r (ρ i) 3) := h1
    have h2 : 2 ≤ rk (neg cup) Q (r (ρ j) 2) (r (ρ j) 3) := h2
    rcases (raw _ _ (ne hij)).2.2.2.2.1 e with h | h
    · have h3 := rkD_step hr (mem _ 2) (mem _ 3) (mem (ρ j) 4) (lt _ (by decide)) (by rw [e]; exact lt _ (by decide)) h
      have h4 := Side.pen_edge A C (six (ρ j))
      have h5 := B.caps (r (ρ j) 3) (r (ρ j) 4)
      rw [e] at h3 h1
      omega
    · have h3 := rkD_step hr (mem _ 2) (mem _ 3) (mem (ρ i) 4) (lt _ (by decide)) (by rw [← e]; exact lt _ (by decide)) h
      have h4 := Side.pen_edge A C (six (ρ i))
      have h5 := B.caps (r (ρ i) 3) (r (ρ i) 4)
      rw [← e] at h3 h2
      omega
  · -- a shared `b`
    have e : r (ρ i) 1 = r (ρ j) 1 := e
    show ¬ cup (r (σ (ρ i)) 0) (r (ρ i) 1) (r (ρ j) 2) ∨ ¬ cup (r (σ (ρ j)) 0) (r (ρ j) 1) (r (ρ i) 2)
    have li : r (ρ j) 1 < r (ρ i) 2 := by rw [← e]; exact lt _ (by decide)
    have lj : r (ρ i) 1 < r (ρ j) 2 := by rw [e]; exact lt _ (by decide)
    -- the original starts
    have h0 := (raw _ _ (ne hij)).2.2.1 e
    rcases (hσ (ρ i)).2.2.2 with ⟨-, hi1⟩ | e1
    · have h0 := h0.resolve_left (not_not_intro (Side.turn_out B (rank4 _ _ hi1 (VS0 _)) (mem _ 2) lj))
      rcases (hσ (ρ j)).2.2.2 with ⟨-, hj1⟩ | e2
      · exact absurd e (secNe _ _ (ne hij) hi1 hj1)
      · rw [e2]; exact Or.inr h0
    · rcases (hσ (ρ j)).2.2.2 with ⟨-, hj1⟩ | e2
      · have h0 := h0.resolve_right (not_not_intro (Side.turn_out B (rank4 _ _ hj1 (VS0 _)) (mem _ 2) li))
        rw [e1]; exact Or.inl h0
      · rw [e1, e2]; exact h0
  · exact (raw _ _ (ne hij)).2.2.2.1
  · exact (raw _ _ (ne hij)).2.2.2.2.1

/-- **The paths at a genuine split, right side**: read from right to left. -/
theorem Corner.exists_paths_right [Fintype P] (A : Ambient cup Q) (C : Corner cup Q F H) (hs : Slopes cup) {l : ℕ}
    (hl : ∀ T : Finset P, (∀ D ∈ right F H, ∃ v ∈ D, v ∈ T) → l ≤ #T) :
    ∃ s : Fin l → Fin 6 → P, Paths (P := Pᵒᵈ) (rev cup) Q F H s :=
  Corner.exists_paths (P := Pᵒᵈ) A.dual (Corner.dual C) hs.dual fun T hT => hl T fun D hD =>
    hT D (by rw [left_dual]; exact hD)

end Heptagon.Cover22
