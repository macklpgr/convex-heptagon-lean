/-
Copyright (c) 2026 Wilhelm Klopp. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AI systems (Claude, by Anthropic), directed by Wilhelm Klopp
-/
module

public import Heptagon.FourCap

/-!
# Labels of points: ranks of edges in cups and caps

`rk c Q x y` is the number of edges of a longest cup of `Q` (for the signs `c`) whose last two points
are `x < y`; it is 0 if there is none. With the signs reversed (`neg cup`) it counts caps, and read from
right to left (`rev cup`) it counts chains that start with an edge. The label of `x` is
`lab cup Q x = (hgt, sec)`:

* `hgt` = edges of a longest cap of `Q` that ends at `x` (0 if there is none),
* `sec` = edges of a longest cap of `Q` that ends with an edge `z, x` such that a 3-cup of `Q` ends with
  `z, x` too (0 if there is none).

The label of an end `p` is the label of `p` read from right to left, `labR cup Q p`. Everything is a
finite maximum over subsets of `Q`.
-/

@[expose] public section

open Finset

namespace Heptagon

open FourCap

variable {P : Type*} [LinearOrder P]

instance (A : Finset P) (c : P → P → P → Prop) [∀ a b d, Decidable (c a b d)] :
    Decidable (IsCup c A) := by unfold IsCup; infer_instance

instance (A : Finset P) (x y : P) : Decidable (Tail A x y) := by unfold Tail; infer_instance

instance (c : P → P → P → Prop) [h : ∀ a b d, Decidable (c a b d)] (a b d : Pᵒᵈ) :
    Decidable (rev c a b d) := h d.ofDual b.ofDual a.ofDual

section Defs

variable (c : P → P → P → Prop) [∀ a b d, Decidable (c a b d)] (Q : Finset P)

/-- Edges of a longest cup of `Q` with last two points `x < y` (0 if there is none). -/
def rk (x y : P) : ℕ :=
  (Q.powerset.filter fun A => IsCup c A ∧ Tail A x y).sup fun A => #A - 1

/-- Edges of a longest cap of `Q` that ends at `x`. -/
def hgt (x : P) : ℕ := Q.sup fun u => rk (neg c) Q u x

/-- Edges of a longest cap of `Q` that ends with an edge `z, x` which also ends a cup of at least two
edges. -/
def sec (x : P) : ℕ := (Q.filter fun z => 2 ≤ rk c Q z x).sup fun z => rk (neg c) Q z x

/-- The label of a start. -/
def lab (x : P) : ℕ × ℕ := (hgt c Q x, sec c Q x)

/-- The label of an end: the same, read from right to left. -/
def labR (p : P) : ℕ × ℕ := lab (P := Pᵒᵈ) (rev c) Q p

end Defs

/-! ### The rules for the rank -/

section Rank

variable {c : P → P → P → Prop} [∀ a b d, Decidable (c a b d)] {Q : Finset P}

theorem le_rk {n : ℕ} {x y : P} (h : HasT c Q (n + 1) x y) : n ≤ rk c Q x y := by
  obtain ⟨A, hA, hc, hn, hT⟩ := h
  have := le_sup (f := fun A : Finset P => #A - 1)
    (mem_filter.2 ⟨mem_powerset.2 hA, hc, hT⟩ :
      A ∈ Q.powerset.filter fun A => IsCup c A ∧ Tail A x y)
  simp only [hn] at this
  exact this

theorem rk_spec {x y : P} (h : 1 ≤ rk c Q x y) : HasT c Q (rk c Q x y + 1) x y := by
  have hne : (Q.powerset.filter fun A => IsCup c A ∧ Tail A x y).Nonempty := by
    by_contra h0
    rw [not_nonempty_iff_eq_empty] at h0
    rw [rk, h0, sup_empty] at h
    exact absurd h (by simp)
  obtain ⟨A, hA, he⟩ := exists_mem_eq_sup _ hne fun A : Finset P => #A - 1
  obtain ⟨hA1, hA2, hA3⟩ := mem_filter.1 hA
  have h2 : 2 ≤ #A := by
    rw [← card_pair hA3.2.2.1.ne]
    exact card_le_card (insert_subset hA3.1 (singleton_subset_iff.2 hA3.2.1))
  refine ⟨A, mem_powerset.1 hA1, hA2, ?_, hA3⟩
  rw [rk, he]
  omega

theorem rk_mem {x y : P} (h : 1 ≤ rk c Q x y) : x ∈ Q ∧ y ∈ Q ∧ x < y := by
  obtain ⟨A, hA, _, _, hT⟩ := rk_spec h
  exact ⟨hA hT.1, hA hT.2.1, hT.2.2.1⟩

theorem one_le_rk {x y : P} (hx : x ∈ Q) (hy : y ∈ Q) (hxy : x < y) : 1 ≤ rk c Q x y :=
  le_rk (hasT_two hx hy hxy)

/-- One more edge. -/
theorem rk_step (hr : FourPointRule c) {u x y : P} (hu : u ∈ Q) (hx : x ∈ Q) (hy : y ∈ Q)
    (hux : u < x) (hxy : x < y) (h : c u x y) : rk c Q u x + 1 ≤ rk c Q x y :=
  le_rk ((rk_spec (one_le_rk hu hx hux)).extend hr hy hxy h)

/-- The last but one edge of a longest cup. -/
theorem rk_pred {x y : P} (h : 2 ≤ rk c Q x y) :
    ∃ u ∈ Q, u < x ∧ c u x y ∧ rk c Q x y ≤ rk c Q u x + 1 := by
  obtain ⟨A, hA, hc, hn, hT⟩ := rk_spec (c := c) (Q := Q) (x := x) (y := y) (by omega)
  obtain ⟨u, hu⟩ := hT.prev (by omega)
  have huA := mem_of_mem_erase hu.1
  refine ⟨u, hA huA, hu.2.2.1, hc u huA x hT.1 y hT.2.1 hu.2.2.1 hT.2.2.1, ?_⟩
  have : HasT c Q (rk c Q x y - 1 + 1) u x :=
    ⟨A.erase y, (erase_subset _ _).trans hA, hc.mono (erase_subset _ _),
      by rw [card_erase_of_mem hT.2.1]; omega, hu⟩
  have := le_rk this
  omega

/-- Slope order: if `x, y, p` is a cup, every cup that ends with `x, y` may end with `x, p`. -/
theorem rk_mono (hr : FourPointRule c) {x y p : P} (hx : x ∈ Q) (hp : p ∈ Q) (hxy : x < y)
    (hyp : y < p) (h : c x y p) : rk c Q x y ≤ rk c Q x p := by
  by_cases h2 : 2 ≤ rk c Q x y
  · obtain ⟨u, hu, hux, hc, hle⟩ := rk_pred h2
    have := rk_step hr hu hx hp hux (hxy.trans hyp) (hr.outer hux hxy hyp hc h).1
    omega
  · have := one_le_rk (c := c) hx hp (hxy.trans hyp)
    omega

/-- Slope order the other way: if `x, z, y` is a cap, every cup that ends with `x, y` may end with
`x, z`. -/
theorem rk_mono' (hr : FourPointRule c) {x z y : P} (hx : x ∈ Q) (hz : z ∈ Q) (hxz : x < z)
    (hzy : z < y) (h : ¬ c x z y) : rk c Q x y ≤ rk c Q x z := by
  by_cases h2 : 2 ≤ rk c Q x y
  · obtain ⟨u, hu, hux, hc, hle⟩ := rk_pred h2
    have h3 : c u x z := by_contra fun n => (hr u x z y hux hxz hzy).2.2.2.1 ⟨n, hc, h⟩
    have := rk_step hr hu hx hz hux hxz h3
    omega
  · have := one_le_rk (c := c) hx hz hxz
    omega

theorem le_hgt {u x : P} (hu : u ∈ Q) : rk (neg c) Q u x ≤ hgt c Q x :=
  le_sup (f := fun u => rk (neg c) Q u x) hu

theorem le_sec {z x : P} (hz : z ∈ Q) (h : 2 ≤ rk c Q z x) : rk (neg c) Q z x ≤ sec c Q x :=
  le_sup (f := fun z => rk (neg c) Q z x) (mem_filter.2 ⟨hz, h⟩)

theorem sec_le_hgt {x : P} : sec c Q x ≤ hgt c Q x :=
  Finset.sup_mono (filter_subset _ _)

theorem hgt_spec {x : P} (h : 1 ≤ hgt c Q x) : ∃ u ∈ Q, rk (neg c) Q u x = hgt c Q x := by
  have hne : Q.Nonempty := by
    by_contra h0
    rw [not_nonempty_iff_eq_empty] at h0
    rw [hgt, h0, sup_empty] at h
    exact absurd h (by simp)
  obtain ⟨u, hu, he⟩ := exists_mem_eq_sup _ hne fun u => rk (neg c) Q u x
  exact ⟨u, hu, he.symm⟩

theorem sec_spec {x : P} (h : 1 ≤ sec c Q x) :
    ∃ z ∈ Q, 2 ≤ rk c Q z x ∧ rk (neg c) Q z x = sec c Q x := by
  have hne : (Q.filter fun z => 2 ≤ rk c Q z x).Nonempty := by
    by_contra h0
    rw [not_nonempty_iff_eq_empty] at h0
    rw [sec, h0, sup_empty] at h
    exact absurd h (by simp)
  obtain ⟨z, hz, he⟩ := exists_mem_eq_sup _ hne fun z => rk (neg c) Q z x
  exact ⟨z, (mem_filter.1 hz).1, (mem_filter.1 hz).2, he.symm⟩

/-- An edge `x, y` with cup rank 1 raises `hgt`. -/
theorem two_le_rk_of_hgt (hr : FourPointRule c) {x y : P} (hx : x ∈ Q) (hy : y ∈ Q) (hxy : x < y)
    (h : hgt c Q y ≤ hgt c Q x) : 2 ≤ rk c Q x y := by
  by_contra hlt
  have h1 := one_le_rk (c := neg c) hx hy hxy
  have h2 := le_hgt (c := c) (x := y) hx
  obtain ⟨u, hu, he⟩ := hgt_spec (c := c) (Q := Q) (x := x) (by omega)
  have hux := (rk_mem (c := neg c) (Q := Q) (x := u) (y := x) (by omega)).2.2
  by_cases hc : c u x y
  · have := rk_step hr hu hx hy hux hxy hc
    have := one_le_rk (c := c) hu hx hux
    omega
  · have := rk_step (neg_rule hr) hu hx hy hux hxy hc
    omega

/-- **Same label.** If `x < y` and neither part of the label grows, some cup with three edges ends with
`x, y`. -/
theorem three_le_rk (hr : FourPointRule c) {x y : P} (hx : x ∈ Q) (hy : y ∈ Q) (hxy : x < y)
    (h : hgt c Q y ≤ hgt c Q x) (h' : sec c Q y ≤ sec c Q x) : 3 ≤ rk c Q x y := by
  have h2 := two_le_rk_of_hgt hr hx hy hxy h
  by_contra hlt
  have h1 := one_le_rk (c := neg c) hx hy hxy
  have h3 := le_sec (c := c) hx h2
  obtain ⟨u, hu, hu2, he⟩ := sec_spec (c := c) (Q := Q) (x := x) (by omega)
  have hux := (rk_mem (c := c) (Q := Q) (x := u) (y := x) (by omega)).2.2
  by_cases hc : c u x y
  · have := rk_step hr hu hx hy hux hxy hc
    omega
  · have := rk_step (neg_rule hr) hu hx hy hux hxy hc
    omega

theorem three_le_rk_of_lab (hr : FourPointRule c) {x y : P} (hx : x ∈ Q) (hy : y ∈ Q) (hxy : x < y)
    (h : lab c Q x = lab c Q y) : 3 ≤ rk c Q x y := by
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  exact three_le_rk hr hx hy hxy h1.ge h2.ge

end Rank

/-! ### The four ranks of an edge -/

section Four

variable (cup : P → P → P → Prop) [∀ a b c, Decidable (cup a b c)] (Q : Finset P)

/-- Edges of a longest cup that starts with the edge `x, y`. -/
def rkO (x y : P) : ℕ := rk (P := Pᵒᵈ) (rev cup) Q y x

/-- Edges of a longest cap that starts with the edge `x, y`. -/
def rkE (x y : P) : ℕ := rk (P := Pᵒᵈ) (neg (rev cup)) Q y x

variable {cup Q}

omit [∀ a b c, Decidable (cup a b c)] in
theorem rev_rule (hr : FourPointRule cup) : FourPointRule (P := Pᵒᵈ) (rev cup) := hr.dual

theorem one_le_rkO {x y : P} (hx : x ∈ Q) (hy : y ∈ Q) (hxy : x < y) : 1 ≤ rkO cup Q x y :=
  one_le_rk (P := Pᵒᵈ) hy hx hxy

theorem rkO_step (hr : FourPointRule cup) {x y z : P} (hx : x ∈ Q) (hy : y ∈ Q) (hz : z ∈ Q)
    (hxy : x < y) (hyz : y < z) (h : cup x y z) : rkO cup Q y z + 1 ≤ rkO cup Q x y :=
  rk_step (P := Pᵒᵈ) (c := rev cup) (rev_rule hr) hz hy hx hyz hxy h

/-- If `x, z, p` is a cup, every cup that starts with `z, p` may start with `x, p`. -/
theorem rkO_mono (hr : FourPointRule cup) {x z p : P} (hx : x ∈ Q) (hp : p ∈ Q) (hxz : x < z)
    (hzp : z < p) (h : cup x z p) : rkO cup Q z p ≤ rkO cup Q x p :=
  rk_mono (P := Pᵒᵈ) (c := rev cup) (rev_rule hr) hp hx hzp hxz h

theorem three_le_rkO_of_labR (hr : FourPointRule cup) {z p : P} (hz : z ∈ Q) (hp : p ∈ Q)
    (hzp : z < p) (h : labR cup Q z = labR cup Q p) : 3 ≤ rkO cup Q z p :=
  three_le_rk_of_lab (P := Pᵒᵈ) (rev_rule hr) hp hz hzp h.symm

/-- Cups with `n` and `m` edges that share the edge `x, y` give a cup with `n + m - 1` edges. If no cup
of `Q` has `k + 1` points, there are at most `k` edges with the shared one counted twice. -/
theorem rk_add_rkO_le (hr : FourPointRule cup) {k : ℕ} (hk : 1 ≤ k) (hQ : NoCup cup (k + 1) Q)
    (x y : P) : rk cup Q x y + rkO cup Q x y ≤ k := by
  -- the case of rank 1: a single cup
  have base : ∀ x y : P, rkO cup Q x y < k := by
    intro x y
    by_contra h
    rw [not_lt] at h
    obtain ⟨A, hA, hc, hn, _⟩ := rk_spec (P := Pᵒᵈ) (c := rev cup) (Q := Q) (x := y) (y := x)
      (hk.trans h)
    change #A = rkO cup Q x y + 1 at hn
    obtain ⟨B, hBA, hB⟩ := exists_subset_card_eq (s := A) (n := k + 1) (by omega)
    exact hQ B (hBA.trans hA) (isCup_rev.1 (hc.mono hBA)) hB
  have key : ∀ n, ∀ x y : P, rk cup Q x y ≤ n → rk cup Q x y + rkO cup Q x y ≤ k := by
    intro n
    induction n with
    | zero => intro x y h; have := base x y; omega
    | succ n ih =>
      intro x y h
      by_cases h2 : 2 ≤ rk cup Q x y
      · obtain ⟨hx, hy, hxy⟩ := rk_mem (c := cup) (Q := Q) (x := x) (y := y) (by omega)
        obtain ⟨u, hu, hux, hc, hle⟩ := rk_pred h2
        have h3 := rkO_step hr hu hx hy hux hxy hc
        by_cases h4 : rk cup Q u x ≤ n
        · have := ih u x h4
          omega
        · have h5 := rk_step hr hu hx hy hux hxy hc
          omega
      · have := base x y
        omega
  exact key _ x y le_rfl

end Four

/-! ### Sanity checks

Five points in convex position below (`cup` always true), and a sign table with both signs: the labels
are not vacuous. -/

section Examples

/-- All triples are cups. -/
example : lab (fun _ _ _ : Fin 5 => True) univ 4 = (1, 1) := by decide +kernel
example : lab (fun _ _ _ : Fin 5 => True) univ 1 = (1, 0) := by decide +kernel
example : lab (fun _ _ _ : Fin 5 => True) univ 0 = (0, 0) := by decide +kernel
example : rk (fun _ _ _ : Fin 5 => True) univ 3 4 = 4 := by decide +kernel
/-- All triples are caps. -/
example : lab (fun _ _ _ : Fin 5 => False) univ 4 = (4, 0) := by decide +kernel
/-- The label of an end counts to the right. -/
example : labR (fun _ _ _ : Fin 5 => True) univ 4 = (0, 0) := by decide +kernel
example : labR (fun _ _ _ : Fin 5 => True) univ 2 = (1, 1) := by decide +kernel

/-- Eight points of the plane, `(i, exHeight i)`, with the true signs. The labels were computed
independently by brute force outside Lean. -/
def exHeight (i : Fin 8) : ℤ := [37, 4, 38, 0, 30, 16, 35, 14].getD i 0

def exCup (a b c : Fin 8) : Prop :=
  (exHeight b - exHeight a) * ((c : ℤ) - b) < (exHeight c - exHeight b) * ((b : ℤ) - a)

instance (a b c : Fin 8) : Decidable (exCup a b c) := by unfold exCup; infer_instance

example : (List.finRange 8).map (lab exCup univ) =
    [(0, 0), (1, 0), (1, 1), (2, 1), (2, 1), (3, 1), (2, 2), (3, 2)] := by decide +kernel

example : (List.finRange 8).map (labR exCup univ) =
    [(3, 2), (3, 2), (2, 2), (3, 2), (2, 1), (2, 0), (1, 0), (0, 0)] := by decide +kernel

end Examples

end Heptagon
