/-
Copyright (c) 2026 Wilhelm Klopp. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AI systems (Claude, by Anthropic), directed by Wilhelm Klopp
-/
module

public import Heptagon.Cover22.Packet

/-!
# The three projections: notions and the statements of the parts

After "Three projections of a set without convex heptagons, and ES(7) at most 67" (hexagonmath.org/2612.07769): `65 + c` points contain a convex 7-gon if every family of 6-cups has a cover of
`N + c` points (`c = 1` or `2`; `Cover22.family_22` is `c = 2`). The parts are stated here as propositions, so that they can be proved
independently: `TwoSided`, `OneSided` (three formulas), `Rotation` (the change of order), `Split` (the main argument at one
corner). No proofs in this file.
-/

@[expose] public section

open Finset

namespace Heptagon.ThreeViews

open Cover22

/-- The family theorem with labels: `N + c` points are enough: in every finite linear order, for every family of 6-cups, with ranks in `Q`. -/
def Family (c : ℕ) : Prop :=
  ∀ (P : Type) [LinearOrder P] [Fintype P] (cup : P → P → P → Prop) [∀ a b d, Decidable (cup a b d)] (Q : Finset P),
    Ambient cup Q → ∀ F : Finset (Finset P), SixCups cup Q F → Cov F (num cup Q F + c)

theorem family_two (h : ∀ R ∈ rows, Cnf.Unsat (formula R)) : Family 2 :=
  fun _ _ _ _ _ _ A F hF => family_22 h A.rule A.noCap A.noGon F hF

/-! ### The matching bounds (the two matching lemmas) -/

section
variable {P : Type} [LinearOrder P] [Fintype P] (cup : P → P → P → Prop) [∀ a b c, Decidable (cup a b c)]

/-- The 6-cups in `X` strictly before `H`. -/
def cupsBefore (X : Finset P) (H : P) : Finset (Finset P) := (allSix cup X).filter fun D => ∀ d ∈ D, d < H

/-- The 6-cups in `X` strictly after `H`. -/
def cupsAfter (X : Finset P) (H : P) : Finset (Finset P) := (allSix cup X).filter fun D => ∀ d ∈ D, H < d

/-- `H` is an upper corner of `X` (the ends of `X` are not excluded here). -/
def Upper (X : Finset P) (H : P) : Prop := ∀ i ∈ X, ∀ j ∈ X, i < H → H < j → ¬ cup i H j
end

/-- If there are 6-cups strictly before and strictly after `H`, each side is met by at most 8 points; and it cannot happen that one side needs 7 and the other one 3. The live set is `X`; the ranks in the proof are those of `Q`. -/
def TwoSided : Prop :=
  ∀ (P : Type) [LinearOrder P] [Fintype P] (cup : P → P → P → Prop) [∀ a b d, Decidable (cup a b d)] (Q X : Finset P) (H : P),
    Ambient cup Q → X ⊆ Q → H ∈ X → Upper cup X H → (cupsBefore cup X H).Nonempty → (cupsAfter cup X H).Nonempty →
    Cov (cupsBefore cup X H) 8 ∧ Cov (cupsAfter cup X H) 8 ∧
    (Cov (cupsBefore cup X H) 6 ∨ Cov (cupsAfter cup X H) 2) ∧ (Cov (cupsBefore cup X H) 2 ∨ Cov (cupsAfter cup X H) 6)

/-- `H` is the start of a 6-cup, and every cap `i, j, H` belongs to a 5-cap that starts with `i, j`. Then 13 points meet all 6-cups before `H`. -/
def OneSided : Prop :=
  ∀ (P : Type) [LinearOrder P] [Fintype P] (cup : P → P → P → Prop) [∀ a b d, Decidable (cup a b d)] (Q : Finset P) (H : P),
    Ambient cup Q → H ∈ starts (allSix cup Q) →
    (∀ i ∈ Q, ∀ j ∈ Q, i < j → j < H → ¬ cup i j H →
      ∃ B ⊆ Q, IsCap cup B ∧ #B = 5 ∧ i ∈ B ∧ j ∈ B ∧ ∀ v ∈ B, v = i ∨ j ≤ v) →
    Cov (cupsBefore cup Q H) 13

/-! ### One view -/

section
variable {P : Type} [LinearOrder P] [Fintype P] (c : ℕ) (cup : P → P → P → Prop)

/-- One view of a counterexample with `65 + c` points from a corner of its hull: `64 + c` points without 6-caps and convex
7-gons, and sets without 6-cups have at most 44 points. -/
structure View : Prop where
  amb : Ambient cup univ
  card : Fintype.card P = 64 + c
  big : ∀ K : Finset P, NoCup cup 6 K → #K ≤ 44

variable [∀ a b d, Decidable (cup a b d)]

/-- All 6-cups. -/
def six : Finset (Finset P) := allSix cup univ

/-- The starts and ends of 6-cups whose label has second digit 0: four starts and four ends. -/
def zeros : Finset P :=
  ((starts (six cup)).filter fun x => (lab cup univ x).2 = 0) ∪ (ends (six cup)).filter fun x => (labR cup univ x).2 = 0

/-- A cover of all 6-cups of the smallest size, `20 + c`, that contains the zeros: a cover `M` with the smallest number of points containing Z. -/
structure MinCover (M : Finset P) : Prop where
  meets : ∀ D ∈ six cup, ∃ v ∈ D, v ∈ M
  card : #M = 20 + c
  zeros : zeros cup ⊆ M

/-- The point lies in every smallest cover that contains the zeros. -/
def Hit (x : P) : Prop := ∀ M, MinCover c cup M → x ∈ M
end

/-! ### Two views that begin at the same corner -/

section
variable {N : Type} (pos : N → N → N → Prop) {n : ℕ} (p q : Fin n → N)

/-- The signs of the first view: positive triples of names are cups. -/
def cup₁ : Fin n → Fin n → Fin n → Prop := fun i j k => pos (p i) (p j) (p k)

/-- The signs of the second, reflected view. In the second view the order is reversed, so the sign of three names in their new order is the reversed one; for alternating signs `pos z y x` is the opposite of `pos x y z`. -/
def cup₂ : Fin n → Fin n → Fin n → Prop := fun i j k => pos (q k) (q j) (q i)

instance [∀ x y z, Decidable (pos x y z)] : ∀ i j k, Decidable (cup₁ pos p i j k) := fun _ _ _ => inferInstanceAs (Decidable (pos _ _ _))
instance [∀ x y z, Decidable (pos x y z)] : ∀ i j k, Decidable (cup₂ pos q i j k) := fun _ _ _ => inferInstanceAs (Decidable (pos _ _ _))

/-- The view `Q_A` (numbering `p`, from the corner `B` to the corner `C`) and the reflected view `Q_C` (numbering `q`, from the corner `B` to
the corner `A`) of the same named points. Symmetric in the exchange `p ↔ q`, `A ↔ C`, `pos x y z ↔ pos z y x` (`TwoViews.swap`). -/
structure TwoViews (c : ℕ) (A C : N) : Prop where
  /-- the signs of names alternate -/
  rot : ∀ x y z, x ≠ y → y ≠ z → x ≠ z → (pos x y z ↔ pos y z x)
  swap' : ∀ x y z, x ≠ y → y ≠ z → x ≠ z → (pos x y z ↔ ¬ pos z y x)
  view₁ : View c (cup₁ pos p)
  view₂ : View c (cup₂ pos q)
  inj₁ : Function.Injective p
  inj₂ : Function.Injective q
  range₁ : ∀ x, (∃ i, p i = x) ↔ x ≠ A
  range₂ : ∀ x, (∃ i, q i = x) ↔ x ≠ C
  /-- the first view is the order seen from `A`: for `i < j` the triple `A, i, j` is negative -/
  order₁ : ∀ i j, i < j → ¬ pos A (p i) (p j)
  /-- the second is the reflected order seen from `C` -/
  order₂ : ∀ i j, i < j → pos C (q i) (q j)
  /-- both begin at the same corner; the first ends at `C`, the second at `A` -/
  first : ∀ i j : Fin n, i.val = 0 → j.val = 0 → p i = q j
  last₁ : ∀ i : Fin n, i.val + 1 = n → p i = C
  last₂ : ∀ i : Fin n, i.val + 1 = n → q i = A

end

/-- `m` is the length of the maximal common initial list of `p` and `q`. -/
def Prefix {N : Type} {n : ℕ} (p q : Fin n → N) (m : ℕ) : Prop :=
  (∀ i : Fin n, i.val < m → p i = q i) ∧ ∃ i : Fin n, i.val = m ∧ p i ≠ q i

/-! ### The parts of the main argument -/

/-- All points of the common beginning are hits in both views. (Stated for the first view; the second follows by exchange.) -/
def PrefixHit (c : ℕ) : Prop :=
  ∀ (N : Type) (pos : N → N → N → Prop) [∀ x y z, Decidable (pos x y z)] (p q : Fin (64 + c) → N) (A C : N),
    TwoViews pos p q c A C → ∀ i : Fin (64 + c), (∀ j ≤ i, p j = q j) → Hit c (cup₁ pos p) i ∧ Hit c (cup₂ pos q) i

/-- "An interior upper vertex H ..." costs too little: there is none in the whole view. -/
def NoCorner (c : ℕ) : Prop :=
  ∀ (P : Type) [LinearOrder P] [Fintype P] (cup : P → P → P → Prop) [∀ a b d, Decidable (cup a b d)],
    View c cup → ∀ i H j : P, i < H → H < j → ¬ Upper cup univ H

/-- the change of the order and the last cover: `V` jumps to the place immediately before `U`. All hypotheses are about one view. -/
def Rotation (c : ℕ) : Prop :=
  ∀ (P : Type) [LinearOrder P] [Fintype P] (cup : P → P → P → Prop) [∀ a b d, Decidable (cup a b d)] (U V : P),
    Ambient cup univ → (∀ T : Finset P, (∀ D ∈ six cup, ∃ v ∈ D, v ∈ T) → 20 + c ≤ #T) →
    U < V →
    -- all triples that end at `V` are positive
    (∀ i j, i < j → j < V → cup i j V) →
    -- V is an upper corner behind D
    (∀ j a, U ≤ j → j < V → V < a → ¬ cup j V a) →
    -- a 6-cup without points before U that has a point in [U,V) contains V
    (∀ D ∈ six cup, (∀ d ∈ D, U ≤ d) → (∃ d ∈ D, d < V) → V ∈ D) →
    -- U is the start with label 30, the starts with labels 00, 10, 20 lie before it
    lab cup univ U = (3, 0) → (∀ h < 3, ∃ d < U, d ∈ starts (six cup) ∧ lab cup univ d = (h, 0)) →
    False

/-- the corner with the shortest common beginning, neither of the two points after the common beginning is a keeper, all triples that end at `V` are positive: the main argument at the corner with the
shortest common prefix, of length `m`. The last two hypotheses say that at the other ends of both views, too, at least `m` points are
fixed hits; they come from `PrefixHit` at the other two corners (the reversed views have the signs `cup₂ pos (p ∘ Fin.rev)` and
`cup₁ pos (q ∘ Fin.rev)`). -/
def Split (c : ℕ) : Prop :=
  ∀ (N : Type) (pos : N → N → N → Prop) [∀ x y z, Decidable (pos x y z)] (p q : Fin (64 + c) → N) (A C : N) (m : ℕ),
    TwoViews pos p q c A C → Prefix p q m →
    (∀ i : Fin (64 + c), i.val < m → Hit c (cup₂ pos (p ∘ Fin.rev)) i) →
    (∀ i : Fin (64 + c), i.val < m → Hit c (cup₁ pos (q ∘ Fin.rev)) i) →
    False

end Heptagon.ThreeViews
