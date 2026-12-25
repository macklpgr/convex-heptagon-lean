/-
Copyright (c) 2026 Wilhelm Klopp. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AI systems (Claude, by Anthropic), directed by Wilhelm Klopp
-/
module

public import Heptagon.ThreeViews.Order

/-!
# The rotation and the final cover

After "Three projections of a set without convex heptagons, and ES(7) at most 67" (hexagonmath.org/2612.07769).

`Moved U V`: the same points in the order in which `V` stands immediately before `U` (`Mlt` is this order in terms of the old
one). `mc cup V`: the signs of the same named triples in the new order; they differ from the old ones only for a triple of `V` and
points of `[U, V)`: `V, b, c` with `b < V` is a cup, `a, V, c` with `c < V` is a cap.

The new order obeys the four-point rule, has no 6-cap and no convex 7-gon (`Moving.ambient`). The last point is proved by comparing chains
in both orders, without an intermediate notion of convex position. Then `rotation`: in the new order no start of a 6-cup at or after
the place of `V` is low, and the low points before `U` are at most three; charge these three. At most 16 labels are left, so `19 + c` points
cover all new 6-cups, and with `V` they cover all old ones. This cover is minimal and does not contain `V`; its first keeper is low, and
is neither `V` (two points before it make a cup with it) nor before `U` (all low points there are charged). Contradiction. Compared with the text the
height of `U` in the new order is not needed.
-/

@[expose] public section

open Finset

namespace Heptagon.ThreeViews

open Cover22 FourCap

section
variable {P : Type} [LinearOrder P]

/-- The points in the new order. -/
def Moved (_U _V : P) : Type := P

/-- `V` gets the place immediately before `U`. -/
def mkey (U V x : P) : P ×ₗ ℕ := toLex (if x = V then U else x, if x = V then 0 else 1)

theorem mkey_injective (U V : P) : Function.Injective (mkey U V) := by
  intro x y h
  have h1 := congrArg (fun z => (ofLex z).1) h
  have h2 := congrArg (fun z => (ofLex z).2) h
  simp only [mkey, ofLex_toLex] at h1 h2
  by_cases hx : x = V <;> by_cases hy : y = V <;> simp_all

instance (U V : P) : LinearOrder (Moved U V) :=
  (LinearOrder.lift' (mkey U V) (mkey_injective U V) : LinearOrder P)

instance [Fintype P] (U V : P) : Fintype (Moved U V) := inferInstanceAs (Fintype P)

/-- The new order in terms of the old one. -/
def Mlt (U V a b : P) : Prop := (a = V ∧ b ≠ V ∧ U ≤ b) ∨ (a ≠ V ∧ b = V ∧ a < U) ∨ (a ≠ V ∧ b ≠ V ∧ a < b)

theorem mkey_lt {U V a b : P} : mkey U V a < mkey U V b ↔ Mlt U V a b := by
  unfold mkey Mlt
  rw [Prod.Lex.toLex_lt_toLex]
  by_cases ha : a = V <;> by_cases hb : b = V <;> simp [ha, hb, le_iff_lt_or_eq]

theorem moved_lt {U V : P} {a b : Moved U V} : a < b ↔ Mlt U V a b := mkey_lt

theorem moved_le {U V : P} {a b : Moved U V} : a ≤ b ↔ a = b ∨ Mlt U V a b := by
  rw [le_iff_eq_or_lt, moved_lt]

/-- The signs in the new order. -/
def mc (cup : P → P → P → Prop) (V a b c : P) : Prop :=
  (a = V ∧ b < V) ∨ (¬ (b = V ∧ c < V) ∧ cup a b c)

/-- The same on the new type. -/
def mcup (cup : P → P → P → Prop) (U V : P) : Moved U V → Moved U V → Moved U V → Prop := fun a b c => mc cup V a b c

instance decMc (cup : P → P → P → Prop) [∀ a b c, Decidable (cup a b c)] (V a b c : P) : Decidable (mc cup V a b c) := by
  unfold mc; infer_instance

instance (cup : P → P → P → Prop) [∀ a b c, Decidable (cup a b c)] (U V : P) (a b c : Moved U V) :
    Decidable (mcup cup U V a b c) := decMc cup V a b c

variable {cup : P → P → P → Prop} {U V : P}

theorem mc_left {b c : P} (h : b < V) : mc cup V V b c := Or.inl ⟨rfl, h⟩

theorem mc_mid {a c : P} (ha : a ≠ V) (h : c < V) : ¬ mc cup V a V c := fun hc =>
  hc.elim (fun h1 => ha h1.1) fun h1 => h1.1 ⟨rfl, h⟩

/-- Triples that keep their order keep their sign. -/
theorem mc_old {a b c : P} (hab : a < b) (hbc : b < c) : mc cup V a b c ↔ cup a b c :=
  ⟨fun h => h.elim (fun h1 => absurd h1.2 (not_lt.2 (h1.1 ▸ hab.le))) fun h1 => h1.2,
    fun h => Or.inr ⟨fun h1 => absurd h1.2 (not_lt.2 (h1.1 ▸ hbc.le)), h⟩⟩

theorem Mlt.from {b : P} (h : Mlt U V V b) : b ≠ V ∧ U ≤ b := by
  rcases h with h | h | h
  · exact h.2
  · exact absurd rfl h.1
  · exact absurd rfl h.1

theorem Mlt.into {a : P} (h : Mlt U V a V) : a ≠ V ∧ a < U := by
  rcases h with h | h | h
  · exact absurd rfl h.2.1
  · exact ⟨h.1, h.2.2⟩
  · exact absurd rfl h.2.1

theorem Mlt.ne_of_from {b c : P} (h : Mlt U V V b) (h' : Mlt U V b c) : c ≠ V := by
  rintro rfl
  exact absurd h'.into.2 (not_lt.2 h.from.2)

theorem Mlt.old {a b : P} (h : Mlt U V a b) (ha : a ≠ V) (hb : b ≠ V) : a < b := by
  rcases h with h | h | h
  · exact absurd h.1 ha
  · exact absurd h.2.1 hb
  · exact h.2.2

/-! ### Sets on which the two orders agree -/

/-- `S` does not contain `V`, or has no point in `[U, V)`. -/
def Tame (U V : P) (S : Finset P) : Prop := V ∉ S ∨ ∀ s ∈ S, s < U ∨ V ≤ s

theorem Tame.lt_iff {S : Finset P} (h : Tame U V S) (hUV : U < V) {a b : P} (ha : a ∈ S) (hb : b ∈ S) :
    Mlt U V a b ↔ a < b := by
  unfold Mlt
  rcases h with h | h
  · have h1 : a ≠ V := fun e => h (e ▸ ha)
    have h2 : b ≠ V := fun e => h (e ▸ hb)
    simp [h1, h2]
  · have h1 := h a ha
    have h2 := h b hb
    by_cases ha : a = V <;> by_cases hb : b = V
    · simp [ha, hb]
    · subst ha
      simp only [ne_eq, hb, not_false_eq_true, true_and, not_true_eq_false, false_and, or_false]
      exact ⟨fun h3 => (h2.resolve_left (not_lt.2 h3)).lt_of_ne (Ne.symm hb), fun h3 => hUV.le.trans h3.le⟩
    · subst hb
      simp only [ne_eq, ha, not_false_eq_true, true_and, not_true_eq_false, false_and, or_false, false_or]
      exact ⟨fun h3 => h3.trans hUV, fun h3 => h1.resolve_right (not_le.2 h3)⟩
    · simp [ha, hb]

theorem Tame.isCup_iff {S : Finset P} (h : Tame U V S) (hUV : U < V) :
    IsCup (P := Moved U V) (mcup cup U V) S ↔ IsCup cup S := by
  constructor
  · intro H a ha b hb c hc hab hbc
    exact (mc_old hab hbc).1 (H a ha b hb c hc (moved_lt.2 ((h.lt_iff hUV ha hb).2 hab)) (moved_lt.2 ((h.lt_iff hUV hb hc).2 hbc)))
  · intro H a ha b hb c hc hab hbc
    have h1 := (h.lt_iff hUV ha hb).1 (moved_lt.1 hab)
    have h2 := (h.lt_iff hUV hb hc).1 (moved_lt.1 hbc)
    exact (mc_old h1 h2).2 (H a ha b hb c hc h1 h2)

theorem Tame.isCap {S : Finset P} (h : Tame U V S) (hUV : U < V) (H : IsCap (P := Moved U V) (mcup cup U V) S) : IsCap cup S := by
  intro a ha b hb c hc hab hbc h1
  exact H a ha b hb c hc (moved_lt.2 ((h.lt_iff hUV ha hb).2 hab)) (moved_lt.2 ((h.lt_iff hUV hb hc).2 hbc)) ((mc_old hab hbc).2 h1)

/-! ### The new order is an ambient order -/

/-- The hypotheses on `U`, `V` that are used for the change of order. -/
structure Moving (cup : P → P → P → Prop) (U V : P) : Prop where
  lt : U < V
  /-- all triples that end at `V` are positive -/
  into : ∀ i j, i < j → j < V → cup i j V
  /-- `V` is an upper corner behind `D` -/
  corner : ∀ j a, U ≤ j → j < V → V < a → ¬ cup j V a

/-- The signs of the four triples change at most once. -/
abbrev Pat (p q r s : Prop) : Prop :=
  ¬ (p ∧ ¬ q ∧ r) ∧ ¬ (¬ p ∧ q ∧ ¬ r) ∧ ¬ (p ∧ ¬ q ∧ s) ∧ ¬ (¬ p ∧ q ∧ ¬ s) ∧
    ¬ (p ∧ ¬ r ∧ s) ∧ ¬ (¬ p ∧ r ∧ ¬ s) ∧ ¬ (q ∧ ¬ r ∧ s) ∧ ¬ (¬ q ∧ r ∧ ¬ s)

theorem pat_first {p q r s : Prop} (hp : p) (hq : q) (h : s → r) : Pat p q r s :=
  ⟨fun g => g.2.1 hq, fun g => g.1 hp, fun g => g.2.1 hq, fun g => g.1 hp, fun g => g.2.1 (h g.2.2), fun g => g.1 hp,
    fun g => g.2.1 (h g.2.2), fun g => g.1 hq⟩

theorem pat_second {p q r s : Prop} (hp : ¬ p) (hs : s) (h : q → r) : Pat p q r s :=
  ⟨fun g => hp g.1, fun g => g.2.2 (h g.2.1), fun g => hp g.1, fun g => g.2.2 hs, fun g => hp g.1, fun g => g.2.2 hs,
    fun g => g.2.1 (h g.1), fun g => g.2.2 hs⟩

theorem pat_third {p q r s : Prop} (hp : p) (hr : ¬ r) (hs : ¬ s) : Pat p q r s :=
  ⟨fun g => hr g.2.2, fun g => g.1 hp, fun g => hs g.2.2, fun g => g.1 hp, fun g => hs g.2.2, fun g => g.1 hp,
    fun g => hs g.2.2, fun g => hr g.2.1⟩

/-- The four-point rule still holds. -/
theorem Moving.rule (M : Moving cup U V) (hr : FourPointRule cup) : FourPointRule (P := Moved U V) (mcup cup U V) := by
  have hUV := M.lt
  have same : ∀ {a b c d : P}, a < b → b < c → c < d → Pat (mc cup V a b c) (mc cup V a b d) (mc cup V a c d) (mc cup V b c d) := by
    intro a b c d hab hbc hcd
    simp only [mc_old hab hbc, mc_old hab (hbc.trans hcd), mc_old (hab.trans hbc) hcd, mc_old hbc hcd]
    exact hr a b c d hab hbc hcd
  have key : ∀ a b c d : P, Mlt U V a b → Mlt U V b c → Mlt U V c d →
      Pat (mc cup V a b c) (mc cup V a b d) (mc cup V a c d) (mc cup V b c d) := by
    intro a b c d hab hbc hcd
    by_cases ha : a = V
    · subst ha
      obtain ⟨hb, hUb⟩ := hab.from
      have hc := hab.ne_of_from hbc
      have hbc' := hbc.old hb hc
      have hac : Mlt U a a c := Or.inl ⟨rfl, hc, hUb.trans hbc'.le⟩
      have hcd' := hcd.old hc (hac.ne_of_from hcd)
      rcases lt_or_gt_of_ne hb with hb | hb
      · refine pat_first (mc_left hb) (mc_left hb) fun h => ?_
        rcases lt_or_gt_of_ne hc with hc | hc
        · exact mc_left hc
        · exact (mc_old hc hcd').2 (by_contra fun n => (hr b a c d hb hc hcd').2.2.2.2.2.2.2
            ⟨M.corner b d hUb hb (hc.trans hcd'), (mc_old hbc' hcd').1 h, n⟩)
      · exact same hb hbc' hcd'
    by_cases hb : b = V
    · subst hb
      have haU := hab.into.2
      obtain ⟨hc, hUc⟩ := hbc.from
      have hd := hbc.ne_of_from hcd
      have hcd' := hcd.old hc hd
      have hab' := haU.trans hUV
      rcases lt_or_gt_of_ne hc with hc | hc
      · refine pat_second (mc_mid ha hc) (mc_left hc) fun h => ?_
        rcases lt_or_gt_of_ne hd with hd | hd
        · exact absurd h (mc_mid ha hd)
        · have hac := haU.trans_le hUc
          exact (mc_old hac hcd').2 (by_contra fun n => (hr a c b d hac hc hd).1 ⟨M.into a c hac hc, n, (mc_old hab' hd).1 h⟩)
      · exact same hab' hc hcd'
    have hab' := hab.old ha hb
    by_cases hc : c = V
    · subst hc
      have hbc' := hbc.into.2.trans hUV
      obtain ⟨hd, hUd⟩ := hcd.from
      rcases lt_or_gt_of_ne hd with hd | hd
      · exact pat_third ((mc_old hab' hbc').2 (M.into a b hab' hbc')) (mc_mid ha hd) (mc_mid hb hd)
      · exact same hab' hbc' hd
    have hbc' := hbc.old hb hc
    refine same hab' hbc' ?_
    by_cases hd : d = V
    · subst hd
      exact hcd.into.2.trans hUV
    · exact hcd.old hc hd
  exact fun a b c d hab hbc hcd => key a b c d (moved_lt.1 hab) (moved_lt.1 hbc) (moved_lt.1 hcd)

/-- After the change `V, j, z` is a cup, so a new 6-cap would end with `V, j`; but no 3-cap ends at `V`. -/
theorem Moving.noCap [Fintype P] (M : Moving cup U V) (h6 : NoCap cup 6 univ) : NoCap (P := Moved U V) (mcup cup U V) 6 univ := by
  suffices key : ∀ B : Finset P, IsCap (P := Moved U V) (mcup cup U V) B → #B ≠ 6 from fun B _ hB => key B hB
  intro B hB hcard
  by_cases hT : Tame U V B
  · exact h6 B (subset_univ _) (hT.isCap M.lt hB) hcard
  have hB' : ∀ a ∈ B, ∀ b ∈ B, ∀ c ∈ B, Mlt U V a b → Mlt U V b c → ¬ mc cup V a b c :=
    fun a ha b hb c hc h1 h2 => hB a ha b hb c hc (moved_lt.2 h1) (moved_lt.2 h2)
  simp only [Tame, not_or, not_not, not_forall, not_lt, not_le] at hT
  obtain ⟨hV, j, hj, hUj, hjV⟩ := hT
  have h1 : (B.filter fun x : P => x < U).card ≤ 1 := by
    have key : ∀ x ∈ B, ∀ y ∈ B, x < U → y < U → ¬ x < y := fun x hx y hyB h1 h2 h3 => by
      have hy : y < V := h2.trans M.lt
      exact hB' x hx y hyB V hV (Or.inr (Or.inr ⟨(h3.trans hy).ne, hy.ne, h3⟩)) (Or.inr (Or.inl ⟨hy.ne, rfl, h2⟩))
        ((mc_old h3 hy).2 (M.into x y h3 hy))
    refine card_le_one.2 fun x hx y hy => ?_
    obtain ⟨hx, hx'⟩ := mem_filter.1 hx
    obtain ⟨hy, hy'⟩ := mem_filter.1 hy
    exact le_antisymm (not_lt.1 (key y hy x hx hy' hx')) (not_lt.1 (key x hx y hy hx' hy'))
  have h2 : B ⊆ insert V (insert j (B.filter fun x : P => x < U)) := by
    intro x hx
    by_contra hcon
    simp only [mem_insert, mem_filter, not_or, not_and, not_lt] at hcon
    obtain ⟨hxV, hxj, hxU⟩ := hcon
    have hUx := hxU hx
    rcases lt_or_gt_of_ne hxj with h | h
    · exact hB' V hV x hx j hj (Or.inl ⟨rfl, hxV, hUx⟩) (Or.inr (Or.inr ⟨hxV, hjV.ne, h⟩)) (mc_left (h.trans hjV))
    · exact hB' V hV j hj x hx (Or.inl ⟨rfl, hjV.ne, hUj⟩) (Or.inr (Or.inr ⟨hjV.ne, hxV, h⟩)) (mc_left hjV)
  have h3 := card_le_card h2
  have h4 := card_insert_le V (insert j (B.filter fun x : P => x < U))
  have h5 := card_insert_le j (B.filter fun x : P => x < U)
  omega

/-- No convex 7-gon in the new order. -/
theorem Moving.noGon [Fintype P] (M : Moving cup U V) (A₀ : Ambient cup univ) : NoGon (P := Moved U V) (mcup cup U V) univ := by
  suffices key : ∀ (A B : Finset P), IsCup (P := Moved U V) (mcup cup U V) A → IsCap (P := Moved U V) (mcup cup U V) B →
      ∀ a z : P, Mlt U V a z → a ∈ A → z ∈ A → a ∈ B → z ∈ B → (∀ v ∈ A, a = v ∨ Mlt U V a v) → (∀ v ∈ A, v = z ∨ Mlt U V v z) →
      (∀ v ∈ B, a = v ∨ Mlt U V a v) → (∀ v ∈ B, v = z ∨ Mlt U V v z) → #A + #B ≤ 8 from
    fun A _ B _ hA hB a z haz haA hzA haB hzB hAl hBl => key A B hA hB a z (moved_lt.1 haz) haA hzA haB hzB
      (fun v hv => moved_le.1 (hAl v hv).1) (fun v hv => moved_le.1 (hAl v hv).2)
      (fun v hv => moved_le.1 (hBl v hv).1) fun v hv => moved_le.1 (hBl v hv).2
  intro A B hA hB a z haz haA hzA haB hzB hA1 hA2 hB1 hB2
  have hUV := M.lt
  have hr := A₀.rule
  have H := A₀.noGon
  have hA' : ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, Mlt U V a b → Mlt U V b c → mc cup V a b c :=
    fun a ha b hb c hc h1 h2 => hA a ha b hb c hc (moved_lt.2 h1) (moved_lt.2 h2)
  have hB' : ∀ a ∈ B, ∀ b ∈ B, ∀ c ∈ B, Mlt U V a b → Mlt U V b c → ¬ mc cup V a b c :=
    fun a ha b hb c hc h1 h2 => hB a ha b hb c hc (moved_lt.2 h1) (moved_lt.2 h2)
  -- the two orders agree on both chains
  have tame : Tame U V A → Tame U V B → #A + #B ≤ 8 := fun TA TB =>
    H A (subset_univ _) B (subset_univ _) ((TA.isCup_iff hUV).1 hA) (TB.isCap hUV hB) a z ((TA.lt_iff hUV haA hzA).1 haz) haA hzA haB hzB
      (fun v hv => ⟨(hA1 v hv).elim (fun e => e.le) fun h => ((TA.lt_iff hUV haA hv).1 h).le,
        (hA2 v hv).elim (fun e => e.le) fun h => ((TA.lt_iff hUV hv hzA).1 h).le⟩)
      (fun v hv => ⟨(hB1 v hv).elim (fun e => e.le) fun h => ((TB.lt_iff hUV haB hv).1 h).le,
        (hB2 v hv).elim (fun e => e.le) fun h => ((TB.lt_iff hUV hv hzB).1 h).le⟩)
  have six : ∀ S : Finset P, IsCup cup S → #S ≤ 6 := fun S hS => by
    by_contra h
    obtain ⟨T, hT, h7⟩ := exists_subset_card_eq (s := S) (n := 7) (by omega)
    exact A₀.ban.noCup T (subset_univ _) (hS.mono hT) h7
  by_cases haV : a = V
  · subst haV
    obtain ⟨hzV, hUz⟩ := haz.from
    -- interior points of `B` lie behind `V`
    have hBin : ∀ b ∈ B, b ≠ a → b ≠ z → a < b := fun b hb h1 h2 => by
      by_contra h3
      exact hB' a haB b hb z hzB ((hB1 b hb).resolve_left (Ne.symm h1)) ((hB2 b hb).resolve_left h2)
        (mc_left (lt_of_le_of_ne (not_lt.1 h3) h1))
    rcases lt_or_gt_of_ne hzV with hz | hz
    · -- `z < V`: `B` is the pair, and `A` with `V` at its end is an old cup
      have hB2' : #B ≤ 2 := by
        refine (card_le_card (t := {a, z}) fun b hb => ?_).trans card_le_two
        by_contra hcon
        simp only [mem_insert, mem_singleton, not_or] at hcon
        have h1 := hBin b hb hcon.1 hcon.2
        have h2 := ((hB2 b hb).resolve_left hcon.2).old hcon.1 hz.ne
        exact lt_asymm h1 (h2.trans hz)
      have hAle : ∀ x ∈ A, x ≤ a := fun x hx => by
        by_cases h1 : x = a
        · exact h1.le
        rcases hA2 x hx with rfl | h
        · exact hz.le
        · exact ((h.old h1 hz.ne).trans hz).le
      have hAc : IsCup cup A := fun x hx y hy w hw hxy hyw => by
        have hya := hyw.trans_le (hAle w hw)
        by_cases h1 : w = a
        · subst h1
          exact M.into x y hxy hya
        · have hxa := hxy.trans hya
          exact (mc_old hxy hyw).1 (hA' x hx y hy w hw (Or.inr (Or.inr ⟨hxa.ne, hya.ne, hxy⟩)) (Or.inr (Or.inr ⟨hya.ne, h1, hyw⟩)))
      have := six A hAc
      omega
    · -- `V < z`
      have hBge : ∀ b ∈ B, a ≤ b := fun b hb => by
        by_cases h1 : b = a
        · exact h1.ge
        by_cases h2 : b = z
        · exact h2 ▸ hz.le
        · exact (hBin b hb h1 h2).le
      have TB : Tame U a B := Or.inr fun b hb => Or.inr (hBge b hb)
      by_cases TA : Tame U a A
      · exact tame TA TB
      simp only [Tame, not_or, not_not, not_forall, not_lt, not_le] at TA
      obtain ⟨_, j, hj, hUj, hjV⟩ := TA
      have hAe : IsCup cup (A.erase a) := (Tame.isCup_iff (Or.inl (notMem_erase a A)) hUV).1 (IsCup.mono (P := Moved U a) hA (erase_subset _ _))
      have hBc : IsCap cup B := TB.isCap hUV hB
      obtain ⟨j₀, hj₀, hmin⟩ := exists_first (D := A.erase a) ⟨j, mem_erase.2 ⟨hjV.ne, hj⟩⟩
      have hjV₀ : j₀ < a := (hmin j (mem_erase.2 ⟨hjV.ne, hj⟩)).trans_lt hjV
      have hUj₀ : U ≤ j₀ := (((hA1 j₀ (mem_of_mem_erase hj₀)).resolve_left hjV₀.ne').from).2
      have hjB : j₀ ∉ B := fun h => absurd hjV₀ (not_lt.2 (hBge j₀ h))
      -- `j₀` goes in front of the cap
      have hBi : IsCap cup (insert j₀ B) := by
        have key : ∀ b ∈ B, ∀ b' ∈ B, b < b' → ¬ cup j₀ b b' := fun b hb b' hb' hbb hc => by
          rcases (hBge b hb).eq_or_lt with rfl | h1
          · exact M.corner j₀ b' hUj₀ hjV₀ hbb hc
          · exact (hr j₀ a b b' hjV₀ h1 hbb).2.2.2.2.2.2.2 ⟨M.corner j₀ b' hUj₀ hjV₀ (h1.trans hbb), hc, hBc a haB b hb b' hb' h1 hbb⟩
        intro x hx y hy w hw hxy hyw
        have hlt : ∀ b ∈ B, j₀ < b := fun b hb => hjV₀.trans_le (hBge b hb)
        rcases mem_insert.1 hx with rfl | hx
        · exact key y ((mem_insert.1 hy).resolve_left hxy.ne') w ((mem_insert.1 hw).resolve_left (hxy.trans hyw).ne') hyw
        · have h1 := (hlt x hx).trans hxy
          exact hBc x hx y ((mem_insert.1 hy).resolve_left h1.ne') w ((mem_insert.1 hw).resolve_left (h1.trans hyw).ne') hxy hyw
      have hzA' : z ∈ A.erase a := mem_erase.2 ⟨hzV, hzA⟩
      have hle : ∀ v ∈ A.erase a, v ≤ z := fun v hv => by
        rcases hA2 v (mem_of_mem_erase hv) with h | h
        · exact h.le
        · exact (h.old (ne_of_mem_erase hv) hzV).le
      have := H (A.erase a) (subset_univ _) (insert j₀ B) (subset_univ _) hAe hBi j₀ z (hjV₀.trans hz) hj₀ hzA' (mem_insert_self _ _)
        (mem_insert_of_mem hzB) (fun v hv => ⟨hmin v hv, hle v hv⟩) fun v hv => by
          rcases mem_insert.1 hv with rfl | hv
          · exact ⟨le_rfl, (hjV₀.trans hz).le⟩
          · refine ⟨hjV₀.le.trans (hBge v hv), ?_⟩
            rcases hB2 v hv with h | h
            · exact h.le
            · exact ((TB.lt_iff hUV hv hzB).1 h).le
      rw [card_insert_of_notMem hjB, card_erase_of_mem haA] at this
      omega
  by_cases hzV : z = V
  · subst hzV
    have low : ∀ S : Finset P, (∀ v ∈ S, v = z ∨ Mlt U z v z) → Tame U z S := fun S hS => Or.inr fun s hs =>
      (hS s hs).elim (fun e => Or.inr e.ge) fun h => Or.inl h.into.2
    exact tame (low A hA2) (low B hB2)
  have haz' := haz.old haV hzV
  by_cases hVA : V ∈ A
  · -- `V` inside the cup
    have h1 := (hA1 V hVA).resolve_left haV
    have h2 := (hA2 V hVA).resolve_left (Ne.symm hzV)
    have haU := h1.into.2
    refine tame (Or.inr fun x hx => ?_) (Or.inl fun hVB => hB' a haB V hVB z hzB h1 h2 (hA' a haA V hVA z hzA h1 h2))
    by_contra hcon
    simp only [not_or, not_lt, not_le] at hcon
    exact mc_mid haV hcon.2 (hA' a haA V hVA x hx h1 (Or.inl ⟨rfl, hcon.2.ne, hcon.1⟩))
  by_cases hVB : V ∈ B
  · -- `V` inside the cap
    have h1 := (hB1 V hVB).resolve_left haV
    have h2 := (hB2 V hVB).resolve_left (Ne.symm hzV)
    have haU := h1.into.2
    have hafter : ∀ b ∈ B, b ≠ z → U ≤ b → V ≤ b := fun b hb hbz hUb => by
      by_contra h3
      have h3 := not_le.1 h3
      exact hB' V hVB b hb z hzB (Or.inl ⟨rfl, h3.ne, hUb⟩) ((hB2 b hb).resolve_left hbz) (mc_left h3)
    rcases lt_or_gt_of_ne hzV with hz | hz
    · have hB3 : #B ≤ 3 := by
        refine (card_le_card (t := {a, V, z}) fun b hb => ?_).trans card_le_three
        by_contra hcon
        simp only [mem_insert, mem_singleton, not_or] at hcon
        obtain ⟨g1, g2, g3⟩ := hcon
        have h3 := ((hB2 b hb).resolve_left g3).old g2 hzV
        rcases lt_or_ge b U with h4 | h4
        · have h5 := ((hB1 b hb).resolve_left (Ne.symm g1)).old haV g2
          have h6 := h4.trans hUV
          exact hB' a haB b hb V hVB (Or.inr (Or.inr ⟨haV, g2, h5⟩)) (Or.inr (Or.inl ⟨g2, rfl, h4⟩))
            ((mc_old h5 h6).2 (M.into a b h5 h6))
        · exact absurd (h3.trans hz) (not_lt.2 (hafter b hb g3 h4))
      have hAc := (Tame.isCup_iff (cup := cup) (Or.inl hVA) hUV).1 hA
      have hlt : ∀ x ∈ A, x < V := fun x hx => by
        rcases hA2 x hx with rfl | h
        · exact hz
        · exact (h.old (fun e => hVA (e ▸ hx)) hzV).trans hz
      have hAi : IsCup cup (insert V A) := fun x hx y hy w hw hxy hyw => by
        have hy' : y ∈ A := (mem_insert.1 hy).resolve_left fun e => by
          subst e
          rcases mem_insert.1 hw with rfl | hw
          · exact lt_irrefl _ hyw
          · exact lt_asymm hyw (hlt w hw)
        have hx' : x ∈ A := (mem_insert.1 hx).resolve_left fun e => by
          subst e
          exact lt_asymm hxy (hlt y hy')
        rcases mem_insert.1 hw with rfl | hw
        · exact M.into x y hxy hyw
        · exact hAc x hx' y hy' w hw hxy hyw
      have h7 := six _ hAi
      rw [card_insert_of_notMem hVA] at h7
      omega
    · refine tame (Or.inl hVA) (Or.inr fun b hb => ?_)
      by_cases hbz : b = z
      · exact Or.inr (hbz ▸ hz.le)
      · exact (lt_or_ge b U).imp_right (hafter b hb hbz)
  exact tame (Or.inl hVA) (Or.inl hVB)

theorem Moving.ambient [Fintype P] (M : Moving cup U V) (A : Ambient cup univ) : Ambient (P := Moved U V) (mcup cup U V) univ :=
  ⟨M.rule A.rule, M.noCap A.noCap, M.noGon A⟩

end

/-! ### The final cover -/

/-- **the change of the order and the last cover.** -/
theorem rotation {c : ℕ} (_hc : 1 ≤ c) (hfam : Family c) : Rotation c := by
  intro P _ _ cup _ U V A hmin hUV hinto hcorner hthrough hU hzero
  have hr := A.rule
  have M : Moving cup U V := ⟨hUV, hinto, hcorner⟩
  have A' := M.ambient A
  -- the low points before `U`
  let Z : Finset P := univ.filter fun x => x < U ∧ sec cup univ x = 0
  have hZ : ∀ x, x < U → Low cup x → x ∈ Z := fun x h1 h2 => mem_filter.2 ⟨mem_univ _, h1, (low_iff_sec hr).1 h2⟩
  have hUlow : Low cup U := (low_iff_sec hr).2 (congrArg Prod.snd hU)
  have hUh : hgt cup univ U = 3 := congrArg Prod.fst hU
  have hZ3 : #Z ≤ 3 := by
    have h1 : #(Z.image (hgt cup univ)) = #Z := card_image_of_injOn fun x hx y hy h =>
      ((low_iff_sec hr).2 (mem_filter.1 hx).2.2).eq_of_hgt hr ((low_iff_sec hr).2 (mem_filter.1 hy).2.2) h
    have h2 : Z.image (hgt cup univ) ⊆ range 3 := fun h hh => by
      obtain ⟨x, hx, rfl⟩ := mem_image.1 hh
      exact mem_range.2 (hUh ▸ hUlow.hgt_lt hr (mem_filter.1 hx).2.1)
    have h3 := card_le_card h2
    rw [card_range] at h3
    omega
  -- signs before `U` are unchanged
  have hlow : ∀ x : P, x < U → Low (P := Moved U V) (mcup cup U V) x → Low cup x := fun x hx h i r hir hrx => by
    have h1 := hx.trans hUV
    have h2 := hrx.trans h1
    exact fun hcup => h i r (moved_lt.2 (Or.inr (Or.inr ⟨(hir.trans h2).ne, h2.ne, hir⟩))) (moved_lt.2 (Or.inr (Or.inr ⟨h2.ne, h1.ne, hrx⟩)))
      ((mc_old hir hrx).2 hcup)
  -- the new family after the deletion of `Z`
  let Z' : Finset (Moved U V) := Z
  let F : Finset (Finset (Moved U V)) := (six (P := Moved U V) (mcup cup U V)).filter fun D => ∀ d ∈ D, d ∉ Z'
  have hF : SixCups (P := Moved U V) (mcup cup U V) univ F := fun D hD =>
    ⟨subset_univ _, mem_six.1 (mem_filter.1 hD).1⟩
  have hs : ∀ s ∈ starts F, sec (mcup cup U V) univ s ≠ 0 := by
    intro s hs h0
    have hl : Low (mcup cup U V) s := (low_iff_sec A'.rule).2 h0
    obtain ⟨D, hD, hsD, hfirst⟩ := mem_starts.1 hs
    obtain ⟨hD6, hDZ⟩ := mem_filter.1 hD
    obtain ⟨hDc, hDn⟩ := mem_six.1 hD6
    change P at s
    change Finset P at D
    rcases lt_or_ge s U with h1 | h1
    · exact hDZ s hsD (hZ s h1 (hlow s h1 hl))
    by_cases hsV : s = V
    · subst hsV
      obtain ⟨d, hd, _, hd'⟩ := hzero 0 (by norm_num)
      obtain ⟨e, he, _, he'⟩ := hzero 1 (by norm_num)
      have key : ∀ x y : P, x < y → y < U → False := fun x y hxy hy => by
        have h2 := hy.trans hUV
        exact hl x y (moved_lt.2 (Or.inr (Or.inr ⟨(hxy.trans h2).ne, h2.ne, hxy⟩))) (moved_lt.2 (Or.inr (Or.inl ⟨h2.ne, rfl, hy⟩)))
          ((mc_old hxy h2).2 (hinto x y hxy h2))
      rcases lt_trichotomy d e with h2 | h2 | h2
      · exact key d e h2 he
      · rw [h2, he'] at hd'
        simp at hd'
      · exact key e d h2 hd
    -- `V` comes before `s` now
    have hVs : Mlt U V V s := Or.inl ⟨rfl, hsV, h1⟩
    have hVD : V ∉ D := fun h => absurd (hfirst V h) (not_le.2 (moved_lt.2 hVs))
    have hge : ∀ d ∈ D, s ≤ d := fun d hd => by
      rcases moved_le.1 (hfirst d hd) with h | h
      · exact (show @Eq P s d from h).le
      · exact (h.old hsV fun e => hVD (e ▸ hd)).le
    have hDold : D ∈ six cup := mem_six.2 ⟨(Tame.isCup_iff (Or.inl hVD) hUV).1 hDc, hDn⟩
    rcases lt_or_gt_of_ne hsV with h2 | h2
    · exact hVD (hthrough D hDold (fun d hd => h1.trans (hge d hd)) ⟨s, hsD, h2⟩)
    · exact hl V U (moved_lt.2 (Or.inl ⟨rfl, hUV.ne, le_rfl⟩)) (moved_lt.2 (Or.inr (Or.inr ⟨hUV.ne, hsV, hUV.trans h2⟩))) (mc_left hUV)
  have hnum : num (mcup cup U V) univ F ≤ 16 := by
    have h1 : (starts F).image (lab (mcup cup U V) univ) ⊆ ten.filter fun t => t.2 ≠ 0 := fun l hl => by
      obtain ⟨x, hx, rfl⟩ := mem_image.1 hl
      obtain ⟨_, _, _, _, hA⟩ := hF.arc_of_start hx
      exact mem_filter.2 ⟨hA.lab_mem_ten A'.ban, hs x hx⟩
    have h2 : (ends F).image (labR (mcup cup U V) univ) ⊆ ten := fun l hl => by
      obtain ⟨x, hx, rfl⟩ := mem_image.1 hl
      obtain ⟨_, _, _, _, hA⟩ := hF.arc_of_end hx
      exact hA.labR_mem_ten A'.ban
    have h3 := card_le_card h1
    have h4 := card_le_card h2
    have h5 : #(ten.filter fun t => t.2 ≠ 0) = 6 := by decide
    rw [h5] at h3
    rw [card_ten] at h4
    unfold num numLabels
    omega
  obtain ⟨T, hT, hTF⟩ := hfam (Moved U V) (mcup cup U V) univ A' F hF
  change Finset P at T
  -- the resulting cover `M'` of all new 6-cups
  let M' : Finset P := T ∪ Z
  have hM'card : #M' ≤ 19 + c := by
    have h1 := card_union_le T Z
    have h2 : #T ≤ num (mcup cup U V) univ F + c := hT
    change #(T ∪ Z) ≤ _
    omega
  have hM' : ∀ D : Finset (Moved U V), IsCup (mcup cup U V) D → #D = 6 → ∃ v ∈ D, v ∈ (M' : Finset (Moved U V)) := by
    intro D hD h6
    by_cases h : ∀ d ∈ D, d ∉ Z'
    · obtain ⟨v, hv, hvT⟩ := hTF D (mem_filter.2 ⟨mem_six.2 ⟨hD, h6⟩, h⟩)
      exact ⟨v, hv, mem_union_left (α := P) _ hvT⟩
    · simp only [not_forall, not_not] at h
      obtain ⟨v, hv, hvZ⟩ := h
      exact ⟨v, hv, mem_union_right (α := P) _ hvZ⟩
  -- a cover of the new 6-cups covers the old ones after adding `V`
  have hback : ∀ S : Finset P, (∀ D : Finset (Moved U V), IsCup (mcup cup U V) D → #D = 6 → ∃ v ∈ D, v ∈ (S : Finset (Moved U V))) →
      20 + c ≤ #(insert V S) := fun S hS => hmin _ fun D hD => by
    obtain ⟨h1, h2⟩ := mem_six.1 hD
    by_cases hVD : V ∈ D
    · exact ⟨V, hVD, mem_insert_self _ _⟩
    · obtain ⟨v, hv, hvS⟩ := hS D ((Tame.isCup_iff (Or.inl hVD) hUV).2 h1) h2
      exact ⟨v, hv, mem_insert_of_mem (α := P) hvS⟩
  have hVM : V ∉ M' := fun h => by
    have h1 := hback M' hM'
    rw [insert_eq_of_mem h] at h1
    omega
  have hpriv := private_of_card_le (P := Moved U V) (cup := mcup cup U V) (M := M') hM' fun S hS => by
    have h1 := hback S hS
    have h2 := card_insert_le (α := P) V S
    change #M' ≤ Finset.card (α := P) S
    omega
  -- the first keeper
  let M'' : Finset (Moved U V) := M'
  obtain ⟨k, hk, hkmin⟩ := exists_first (P := Moved U V) (D := univ.filter fun x => x ∉ M'')
    ⟨V, mem_filter.2 ⟨mem_univ _, hVM⟩⟩
  have hkM := (mem_filter.1 hk).2
  have hkl : Low (mcup cup U V) k := firstKeeper_low A' hM' hpriv hkM fun i hi => by
    by_contra h
    exact absurd hi (not_lt.2 (hkmin i (mem_filter.2 ⟨mem_univ _, h⟩)))
  have hkV := moved_le.1 (hkmin V (mem_filter.2 ⟨mem_univ _, hVM⟩))
  change P at k
  rcases hkV with rfl | hkV
  · obtain ⟨d, hd, _, hd'⟩ := hzero 0 (by norm_num)
    obtain ⟨e, he, _, he'⟩ := hzero 1 (by norm_num)
    have key : ∀ x y : P, x < y → y < U → False := fun x y hxy hy => by
      have h2 := hy.trans hUV
      exact hkl x y (moved_lt.2 (Or.inr (Or.inr ⟨(hxy.trans h2).ne, h2.ne, hxy⟩))) (moved_lt.2 (Or.inr (Or.inl ⟨h2.ne, rfl, hy⟩)))
        ((mc_old hxy h2).2 (hinto x y hxy h2))
    rcases lt_trichotomy d e with h2 | h2 | h2
    · exact key d e h2 he
    · rw [h2, he'] at hd'
      simp at hd'
    · exact key e d h2 hd
  · exact hkM (mem_union_right (α := P) _ (hZ k hkV.into.2 (hlow k hkV.into.2 hkl)))

end Heptagon.ThreeViews
