/-
Copyright (c) 2026 Wilhelm Klopp. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AI systems (Claude, by Anthropic), directed by Wilhelm Klopp
-/
module

public import Heptagon.Cover21.IsoSep
public import Heptagon.Cover21.EndsFormula
public import Heptagon.Cover21.BaseGroups

/-!
# The geometry behind the clauses of ends21.cpp

After "Twenty-one points meet every six-cup, and ES(7) at most 66" (hexagonmath.org/2612.07818); check/details/ends.md.

Points only: `q i h` is point `h` of path `i`. `Fan cup Q K q`: `K` six-cups, all others after the end `H = q 0 5` of the first.
`Ends cup Q K q`: moreover the last one is isolated too, at its start `Y = q (K-1) 0`; the notion is symmetric (`Ends.dual`).
The theorems `…_sem` have the shape of the translated clauses; `S` is the sign of a triple, a parameter since `sgn` is equivalent, not equal, to its reflection.
-/

set_option linter.unusedSectionVars false

@[expose] public section

open Finset

namespace Heptagon.Cover21.Base

open FourCap Cover22

variable {P : Type*} [LinearOrder P] {cup : P → P → P → Prop} [∀ a b c, Decidable (cup a b c)] {Q : Finset P}

variable (cup Q) in
/-- `K` six-cups, the first one ends before all others start. -/
structure Fan (K : ℕ) (q : ℕ → ℕ → P) : Prop where
  six : ∀ i < K, Six cup Q fun j : Fin 6 => q i j
  after : ∀ i, 0 < i → i < K → q 0 5 < q i 0

/-- `transC` -/
theorem trans_sem (hr : FourPointRule cup) {s t : P} (hs : s ∈ Q) (ht : t ∈ Q) (h g : ℕ × ℕ) (hg : g.1 ≤ h.1) :
    ¬ s < t ∨ ¬ lab cup Q s = h ∨ ¬ lab cup Q t = g ∨ (if g.2 ≤ h.2 then 3 else 2) ≤ rk cup Q s t := by
  refine not_or_of_imp fun h1 => not_or_of_imp fun h2 => not_or_of_imp fun h3 => ?_
  subst h2 h3
  exact trans_rk hr hs ht h1 hg

namespace Fan

variable {K : ℕ} {q : ℕ → ℕ → P} (V : Fan cup Q K q) (B : Ban cup Q)

include V

theorem mem {i h : ℕ} (hi : i < K) (hh : h < 6) : q i h ∈ Q := (V.six i hi).mem ⟨h, hh⟩

theorem lt {i a b : ℕ} (hi : i < K) (hab : a < b) (hb : b < 6) : q i a < q i b := (V.six i hi).mono (a := ⟨a, hab.trans hb⟩) (b := ⟨b, hb⟩) hab

theorem gt {i h : ℕ} (h0 : 0 < i) (hi : i < K) (hh : h < 6) : q 0 5 < q i h := by
  rcases Nat.eq_zero_or_pos h with rfl | h1
  · exact V.after i h0 hi
  · exact (V.after i h0 hi).trans (V.lt hi h1 hh)

include B

theorem isSt {i : ℕ} (hi : i < K) : IsSt cup Q (q i 0) := (V.six i hi).isSt B.rule

theorem isEn {i : ℕ} (hi : i < K) : IsEn cup Q (q i 5) := (V.six i hi).isEn B.rule

theorem rkO1 {i : ℕ} (hi : i < K) : 5 ≤ rkO cup Q (q i 0) (q i 1) := ((V.six i hi).rkO B.rule).1

theorem rkO2 {i : ℕ} (hi : i < K) : 4 ≤ rkO cup Q (q i 1) (q i 2) := ((V.six i hi).rkO B.rule).2.1

/-- "Every start s after H gives D(H,s)≥2 ... giving D(b,c)≥3." -/
theorem first_sem {i : ℕ} (h0 : 0 < i) (hi : i < K) : 2 ≤ rk (neg cup) Q (q 0 5) (q i 0) ∧ 3 ≤ rk (neg cup) Q (q i 1) (q i 2) := by
  have hK : 0 < K := by omega
  exact ⟨(V.isEn B hK).two_le B (V.mem hi (by norm_num)) (V.after i h0 hi),
    edge_before B (V.rkO2 B hi) (V.isEn B hK) (V.gt h0 hi (by norm_num))⟩

/-- `outer1` -/
theorem outer_sem {S : P → P → P → Prop} (hS : ∀ a b c, S a b c ↔ sgn cup a b c) {i : ℕ} (h0 : 0 < i) (hi : i < K) :
    (∀ w ∈ Q, ¬ q 0 5 < w ∨ ¬ w < q i 0 ∨ Cell cup Q (q i 0) 1 3 ∨ S (q 0 5) w (q i 0)) ∧
    ∀ j, 0 < j → j < K → ¬ lab cup Q (q i 0) = (2, 1) ∨ ¬ q j 5 < q i 0 := by
  have hK : 0 < K := by omega
  have ha := V.mem hi (h := 0) (by norm_num)
  refine ⟨fun w hw => not_or_of_imp fun h1 => not_or_of_imp fun h2 => or_iff_not_imp_left.2 fun h3 => ?_, fun j hj hjK => not_or_of_imp fun h1 h2 => ?_⟩
  · exact (hS _ _ _).2 ((sg_iff h1 h2).2 (cup_of_low B (V.isEn B hK) hw ha h1 h2 h3))
  · exact no_21 B (V.isEn B hK) (V.isEn B hjK) ha (V.gt hj hjK (by norm_num)) h2 h1

/-- `digitC` -/
theorem digit_sem {S : P → P → P → Prop} (hS : ∀ a b c, S a b c ↔ sgn cup a b c) {i j : ℕ} (hi : i < K) (hj : j < K) :
    ((¬ q i 5 < q j 0 ∨ Cell cup Q (q j 0) 2 2 ∨ ¬ 2 ≤ rk cup Q (q i 5) (q j 0)) ∧
      (¬ q i 5 < q j 0 ∨ Cell cup Q (q j 0) 2 2 ∨ ¬ Cell cup Q (q i 5) 1 3)) ∧
    (0 < i → ¬ q i 5 < q j 0 ∨ Cell cup Q (q j 0) 2 2 ∨ ¬ S (q 0 5) (q i 5) (q j 0)) := by
  have hK : 0 < K := by omega
  have ht := V.isSt B hj
  have he := V.isEn B hi
  refine ⟨⟨not_or_of_imp fun h1 => or_iff_not_imp_left.2 fun h2 h3 => ?_, not_or_of_imp fun h1 => or_iff_not_imp_left.2 fun h2 => ?_⟩,
    fun h0 => not_or_of_imp fun h1 => or_iff_not_imp_left.2 fun h2 h3 => ?_⟩
  · have := rk_one B he ht.mem h1 h2
    omega
  · exact hgt_end B he ht h1 h2
  · have h4 := V.gt h0 hi (h := 5) (by norm_num)
    exact turn_neg B he (V.isEn B hK).mem ht.mem h4 h1 h2 ((sg_iff h4 h1).1 ((hS _ _ _).1 h3))

/-- `overC` -/
theorem over_sem {i j : ℕ} (hi : i < K) (hj : j < K) :
    (¬ q i 0 < q j 0 ∨ ¬ q j 0 < q i 5 ∨ ¬ 3 ≤ rk cup Q (q i 0) (q j 0) ∨ ¬ q i 5 < q j 5 ∨ ¬ 2 ≤ rkO cup Q (q i 5) (q j 5)) ∧
    (¬ q i 0 < q j 0 ∨ ¬ q j 0 < q i 5 ∨ ¬ 3 ≤ rk cup Q (q i 0) (q j 0) ∨ ¬ q j 5 < q i 5 ∨ ¬ 3 ≤ rkO cup Q (q j 5) (q i 5)) := by
  constructor
  · refine not_or_of_imp fun _ => not_or_of_imp fun h2 => not_or_of_imp fun h3 => not_or_of_imp fun _ h5 => ?_
    have := overlap_lt B (V.six i hi).arc (V.six j hj).arc h2 (by exact le_trans (by norm_num) h3) (by exact le_trans (by norm_num) h5)
    have h3 : 3 ≤ rk cup Q (q i (0 : Fin 6)) (q j (0 : Fin 6)) := h3
    have h5 : 2 ≤ rkO cup Q (q i (5 : Fin 6)) (q j (5 : Fin 6)) := h5
    omega
  · refine not_or_of_imp fun _ => not_or_of_imp fun h2 => not_or_of_imp fun h3 => not_or_of_imp fun _ h5 => ?_
    have := overlap_gt B (V.six i hi).arc (V.six j hj).arc (by exact le_trans (by norm_num) h3) (by exact le_trans (by norm_num) h5)
    have h3 : 3 ≤ rk cup Q (q i (0 : Fin 6)) (q j (0 : Fin 6)) := h3
    have h5 : 3 ≤ rkO cup Q (q j (5 : Fin 6)) (q i (5 : Fin 6)) := h5
    omega

end Fan

/-- `sepC`, `deepC` for the isolated cup `A` and the path `r`, both with the points `0, …, 5`. -/
theorem sep_sem {S : P → P → P → Prop} (hS : ∀ a b c, S a b c ↔ sgn cup a b c) (A' : Ambient cup Q) {X : Finset P} {A r : ℕ → P}
    (h : Barrier cup Q X fun i : Fin 6 => A i) (hr : Six cup Q fun i : Fin 6 => r i) (hX : ∀ j < 6, r j ∈ X) :
    (((∀ j < 6, ¬ S (A 3) (A 4) (r j)) ∧ ∀ j < 5, ¬ S (A j) (r 0) (r 2) ∧ ¬ S (A j) (r 1) (r 2)) ∧
      (S (A 4) (r 2) (r 3) ∨ 3 ≤ rk (neg cup) Q (r 2) (r 3))) ∧
    (∀ w ∈ Q, ¬ S (A 4) (r 2) (r 3) ∨ ¬ A 5 < w ∨ ¬ w < r 5 ∨ S (A 5) w (r 5)) ∧
    ∀ j < 4, ¬ S (A 4) (r 2) (r 3) ∨ ¬ S (A j) (A 4) (r 2) := by
  have B := A'.ban
  have mA : ∀ {i j : ℕ}, i < j → j < 6 → A i < A j := fun {i j} hij hj => h.six.mono (a := ⟨i, hij.trans hj⟩) (b := ⟨j, hj⟩) hij
  have mr : ∀ {i j : ℕ}, i < j → j < 6 → r i < r j := fun {i j} hij hj => hr.mono (a := ⟨i, hij.trans hj⟩) (b := ⟨j, hj⟩) hij
  have g : ∀ j < 6, A 5 < r j := fun j hj => h.gt _ (hX j hj)
  have g0 : A 5 < r 0 := g 0 (by norm_num)
  have e5 : r 5 ∈ X := hX 5 (by norm_num)
  have ge : ∀ {i j : ℕ}, i < 5 → j < 6 → A i < r j := fun hi hj => (mA hi (by norm_num)).trans (g _ hj)
  have k1 : ∀ v ∈ X, ¬ cup (A 3) (A 4) v := fun v hv => h.pen B hv
  have k2 : ∀ i : Fin 6, i < 5 → ¬ cup (A i) (r 0) (r 2) := fun i hi => h.skip0 B hr e5 g0 hi
  have k3 : ∀ i : Fin 6, i < 5 → ¬ cup (A i) (r 1) (r 2) := fun i hi => h.skip1 B hr e5 g0 hi
  have k4 : ¬ cup (A 4) (r 2) (r 3) → 3 ≤ rk (neg cup) Q (r 2) (r 3) := h.cap B hr (hX 2 (by norm_num))
  have k5 : cup (A 4) (r 2) (r 3) → ∀ w ∈ Q, A 5 < w → w < r 5 → cup (A 5) w (r 5) := fun hc w hw => h.under A' hr g0 hc hw
  have k6 : cup (A 4) (r 2) (r 3) → ∀ i : Fin 6, i < 4 → ¬ cup (A i) (A 4) (r 2) := fun hc i hi => h.deep B hr e5 g0 hc hi
  have s0 : S (A 4) (r 2) (r 3) ↔ cup (A 4) (r 2) (r 3) := (hS _ _ _).trans (sg_iff (ge (by norm_num) (by norm_num)) (mr (by norm_num) (by norm_num)))
  rw [s0]
  refine ⟨⟨⟨fun j hj hc => ?_, fun j hj => ⟨fun hc => ?_, fun hc => ?_⟩⟩, or_iff_not_imp_left.2 k4⟩, fun w hw => not_or_of_imp fun hc =>
    not_or_of_imp fun h1 => not_or_of_imp fun h2 => ?_, fun j hj => not_or_of_imp fun hc hc' => ?_⟩
  · exact k1 _ (hX j hj) ((sg_iff (mA (by norm_num) (by norm_num)) (ge (by norm_num) hj)).1 ((hS _ _ _).1 hc))
  · exact k2 ⟨j, by omega⟩ (Fin.lt_def.2 hj) ((sg_iff (ge hj (by norm_num)) (mr (by norm_num) (by norm_num))).1 ((hS _ _ _).1 hc))
  · exact k3 ⟨j, by omega⟩ (Fin.lt_def.2 hj) ((sg_iff (ge hj (by norm_num)) (mr (by norm_num) (by norm_num))).1 ((hS _ _ _).1 hc))
  · exact (hS _ _ _).2 ((sg_iff h1 h2).2 (k5 hc w hw h1 h2))
  · exact k6 hc ⟨j, by omega⟩ (Fin.lt_def.2 hj) ((sg_iff (mA hj (by norm_num)) (ge (by norm_num) (by norm_num))).1 ((hS _ _ _).1 hc'))

variable (cup Q) in
/-- Both outer cups are isolated; `X` contains the paths between them. -/
structure Ends (K : ℕ) (q : ℕ → ℕ → P) (X : Finset P) : Prop where
  fan : Fan cup Q K q
  fan' : Fan (P := Pᵒᵈ) (rev cup) Q K fun i h => q (K - 1 - i) (5 - h)
  pos : 0 < K
  inner : ∀ i, 0 < i → i + 1 < K → ∀ h < 6, q i h ∈ X
  bar : Barrier cup Q X fun i : Fin 6 => q 0 i
  bar' : Barrier (P := Pᵒᵈ) (rev cup) Q X fun i : Fin 6 => q (K - 1) (5 - i)
  /-- "All live H<i<Y give positive [H,i,Y]." -/
  chord : ∀ v ∈ X, cup (q 0 5) v (q (K - 1) 0)

namespace Ends

variable {K : ℕ} {q : ℕ → ℕ → P} {X : Finset P} (V : Ends cup Q K q X)

include V

theorem dual : Ends (P := Pᵒᵈ) (rev cup) Q K (fun i h => q (K - 1 - i) (5 - h)) X := by
  have hK := V.pos
  have e : ∀ i < K, K - 1 - (K - 1 - i) = i := fun i hi => by omega
  have e' : ∀ h < 6, 5 - (5 - h) = h := fun h hh => by omega
  refine ⟨V.fan', ?_, hK, fun i h0 hi h hh => V.inner _ (by omega) (by omega) _ (by omega), ?_, ?_, fun v hv => ?_⟩
  · refine ⟨fun i hi => ?_, fun i h0 hi => ?_⟩
    · have := V.fan.six i hi
      have h2 : (fun j : Fin 6 => q i j) = fun j : Fin 6 => q (K - 1 - (K - 1 - i)) (5 - (5 - (j : ℕ))) := by
        funext j
        rw [e i hi, e' j j.2]
      rw [h2] at this
      exact this
    · have := V.fan.after i h0 hi
      change q (K - 1 - (K - 1 - 0)) (5 - (5 - 5)) < q (K - 1 - (K - 1 - i)) (5 - (5 - 0))
      rwa [e i hi, e 0 hK, e' 5 (by norm_num), e' 0 (by norm_num)]
  · have := V.bar'
    rw [show (fun i : Fin 6 => q (K - 1) (5 - (i : ℕ))) = fun i : Fin 6 => q (K - 1 - 0) (5 - (i : ℕ)) from rfl] at this
    exact this
  · have h1 := V.bar
    have h2 : (fun j : Fin 6 => q 0 j) = fun j : Fin 6 => q (K - 1 - (K - 1)) (5 - (5 - (j : ℕ))) := by
      funext j
      rw [show K - 1 - (K - 1) = 0 by omega, e' j j.2]
    rw [h2] at h1
    exact h1
  · have := V.chord v hv
    change cup (q (K - 1 - (K - 1)) (5 - 0)) v (q (K - 1 - 0) (5 - 5))
    rwa [show K - 1 - (K - 1) = 0 by omega]

/-- `farC` -/
theorem far_sem {S : P → P → P → Prop} (hS : ∀ a b c, S a b c ↔ sgn cup a b c) (B : Ban cup Q) {i : ℕ} (h0 : 0 < i) (hi : i + 1 < K) :
    S (q 0 4) (q i 2) (q i 3) ∨ S (q i 2) (q i 3) (q (K - 1) 1) := by
  have hr := V.fan.six i (by omega)
  have h2 := V.inner i h0 hi 2 (by norm_num)
  have h3 := V.inner i h0 hi 3 (by norm_num)
  have m : q i 2 < q i 3 := V.fan.lt (by omega) (by norm_num) (by norm_num)
  have m1 : q 0 4 < q i 2 := (V.fan.lt (by omega) (by norm_num) (by norm_num)).trans (V.bar.gt _ h2)
  have m2 : q i 3 < q (K - 1) 1 := lt_trans (V.bar'.gt _ h3) (V.fan.lt (by omega) (by norm_num) (by norm_num))
  have hb : Barrier (P := Pᵒᵈ) (rev cup) Q X fun i : Fin 6 => (fun j : Fin 6 => q (K - 1) (j : ℕ)) i.rev := by
    have e : (fun i : Fin 6 => q (K - 1) ((i.rev : Fin 6) : ℕ)) = fun i : Fin 6 => q (K - 1) (5 - (i : ℕ)) := by
      funext i
      rw [Fin.val_rev, show 6 - ((i : ℕ) + 1) = 5 - (i : ℕ) by omega]
    change Barrier (P := Pᵒᵈ) (rev cup) Q X fun i : Fin 6 => q (K - 1) ((i.rev : Fin 6) : ℕ)
    rw [e]
    exact V.bar'
  have key : cup (q 0 4) (q i 2) (q i 3) ∨ cup (q i 2) (q i 3) (q (K - 1) 1) :=
    V.bar.one_side B (C := fun j : Fin 6 => q (K - 1) (j : ℕ)) hb hr h2 h3
  rcases key with h | h
  · exact Or.inl ((hS _ _ _).2 ((sg_iff m1 m).2 h))
  · exact Or.inr ((hS _ _ _).2 ((sg_iff m m2).2 h))

/-- `strongA`, for the path `i` between the isolated cups. -/
theorem strong_sem (B : Ban cup Q) {i : ℕ} (h0 : 0 < i) (hi : i + 1 < K) :
    2 ≤ rkO cup Q (q 0 5) (q i 0) ∧ (CellR cup Q (q 0 5) 2 3 ∨ ¬ 2 ≤ rkE cup Q (q i 0) (q i 1)) := by
  have hK := V.pos
  have hv := V.inner i h0 hi 0 (by norm_num)
  have h1 := V.fan.after i h0 (by omega)
  have h2 : q i 0 < q (K - 1) 0 := V.bar'.gt _ hv
  have hH := V.fan.mem hK (h := 5) (by norm_num)
  have g := two_le_rkO B.rule hH (V.bar.mem _ hv) (V.fan.mem (i := K - 1) (by omega) (by norm_num)) h1 h2 (V.chord _ hv)
  exact ⟨g, or_iff_not_imp_left.2 fun h => first_rkE B hH h1 g (V.fan.rkO1 B (by omega)) h⟩

/-- "so B(H)≥2" -/
theorem two_two (B : Ban cup Q) (h3 : 3 ≤ K) : CellR cup Q (q 0 5) 2 2 := by
  have hv := V.inner 1 (by norm_num) (by omega) 0 (by norm_num)
  exact corner_two B (V.fan.isSt B (i := 1) (by omega)) (V.fan.mem V.pos (by norm_num)) (V.fan.mem (i := K - 1) (by omega) (h := 0) (by norm_num)) (V.bar.gt _ hv) (V.bar'.gt _ hv)
    (V.chord _ hv)

end Ends

end Heptagon.Cover21.Base
