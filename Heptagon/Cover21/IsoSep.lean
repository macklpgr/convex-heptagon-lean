/-
Copyright (c) 2026 Wilhelm Klopp. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AI systems (Claude, by Anthropic), directed by Wilhelm Klopp
-/
module

public import Heptagon.Cover21.IsoRank

/-!
# Separation at an isolated cup

After "Twenty-one points meet every six-cup, and ES(7) at most 66" (hexagonmath.org/2612.07818); check/details/ends.md (`shore`) and check/details/isolated.md (bit 262144).

`Barrier cup Q S A`: `A` is a six-cup of `Q`, all points of `S` lie after its end `H = A 5` and see a negative turn at `H` from every other point of `A`.
No six-cup leads from `A i`, `i < 5`, to a point of `S` (`no_six`). For a six-cup `r = (s,b,c,d,z,e)` after `H` with `e` in `S`:

* `pen`: `[A₃,A₄,v]` is negative for every `v` in `S`; `skip0`, `skip1`: `[Aᵢ,s,c]`, `[Aᵢ,b,c]` are negative.
* `deep`: if `[A₄,c,d]` is positive, `[Aᵢ,A₄,c]` is negative for `i < 4`, and `[H,w,e]` is positive for every point `w` of `Q` between (`under`).
* `cap`: if `[A₄,c,d]` is negative, `D(c,d) ≥ 3`. `one_side`: with a second barrier from the right, `[A₄,c,d]` or `[c,d,p₁]` is positive.

The reflection: `Barrier (P := Pᵒᵈ) (rev cup) Q S fun i => C i.rev` for a cup `C` that starts after all points of `S`.
-/

@[expose] public section

open Finset

namespace Heptagon.Cover21.Base

open FourCap Cover22

variable {P : Type*} [LinearOrder P] {cup : P → P → P → Prop} [∀ a b c, Decidable (cup a b c)] {Q : Finset P}

variable (cup Q) in
/-- An isolated cup before the points `S`. -/
structure Barrier (S : Finset P) (A : Fin 6 → P) : Prop where
  six : Six cup Q A
  mem : ∀ v ∈ S, v ∈ Q
  gt : ∀ v ∈ S, A 5 < v
  corner : ∀ v ∈ S, ∀ i, i < 5 → ¬ cup (A i) (A 5) v

namespace Barrier

variable {S : Finset P} {A r : Fin 6 → P}

/-- "Otherwise ... is a six-cup opposed by the cap" -/
theorem no_six (B : Ban cup Q) (h : Barrier cup Q S A) {i : Fin 6} (hi : i < 5) {v : P} (hv : v ∈ S) : ¬ Cc cup Q 6 (A i) v := fun hc => by
  have h1 := h.six.mono hi
  have h2 := h.gt v hv
  exact h.corner v hv i hi ((sg_iff h1 h2).1 (paths_chord B (h.six.mem 5) hc h1 h2))

/-- "[a₃,a₄,v] is negative. Otherwise a₀,…,a₄,v is a six-cup opposed by the cap a₀,H,v." -/
theorem pen (B : Ban cup Q) (h : Barrier cup Q S A) {v : P} (hv : v ∈ S) : ¬ cup (A 3) (A 4) v := fun hc => by
  have m : ∀ {i j : Fin 6}, i < j → A i < A j := fun g => h.six.mono g
  have t := h.six.turn
  have hm := h.six.mem
  have c3 := Ch.three B.rule (hm 0) (hm 1) (hm 2) (m (by decide)) (m (by decide)) (t 0 1 2 (by decide) (by decide))
  have c4 := c3.extend B.rule (hm 3) (m (by decide)) (t 1 2 3 (by decide) (by decide))
  have c5 := c4.extend B.rule (hm 4) (m (by decide)) (t 2 3 4 (by decide) (by decide))
  exact h.no_six B (i := 0) (by decide) hv (c5.extend B.rule (h.mem v hv) ((m (by decide)).trans (h.gt v hv)) hc).toCc

/-- A five-cup `y,c,d,z,e` after `H`: "no aᵢ with i<5 can prepend" it. -/
theorem skip (B : Ban cup Q) (h : Barrier cup Q S A) (hr : Six cup Q r) (he : r 5 ∈ S) {y : P} (hy : y ∈ Q) (hHy : A 5 < y) (hy2 : y < r 2)
    (hc : cup y (r 2) (r 3)) {i : Fin 6} (hi : i < 5) : ¬ cup (A i) y (r 2) := fun h1 => by
  have m : ∀ {i j : Fin 6}, i < j → r i < r j := fun g => hr.mono g
  have c3 := Ch.three B.rule (h.six.mem i) hy (hr.mem 2) ((h.six.mono hi).trans hHy) hy2 h1
  have c4 := c3.extend B.rule (hr.mem 3) (m (by decide)) hc
  have c5 := c4.extend B.rule (hr.mem 4) (m (by decide)) (hr.turn 2 3 4 (by decide) (by decide))
  exact h.no_six B hi he (c5.extend B.rule (hr.mem 5) (m (by decide)) (hr.turn 3 4 5 (by decide) (by decide))).toCc

/-- `s,c,d,z,e` -/
theorem skip0 (B : Ban cup Q) (h : Barrier cup Q S A) (hr : Six cup Q r) (he : r 5 ∈ S) (h0 : A 5 < r 0) {i : Fin 6} (hi : i < 5) :
    ¬ cup (A i) (r 0) (r 2) :=
  h.skip B hr he (hr.mem 0) h0 (hr.mono (by decide)) (hr.turn 0 2 3 (by decide) (by decide)) hi

/-- `b,c,d,z,e` -/
theorem skip1 (B : Ban cup Q) (h : Barrier cup Q S A) (hr : Six cup Q r) (he : r 5 ∈ S) (h0 : A 5 < r 0) {i : Fin 6} (hi : i < 5) :
    ¬ cup (A i) (r 1) (r 2) :=
  h.skip B hr he (hr.mem 1) (h0.trans (hr.mono (by decide))) (hr.mono (by decide)) (hr.turn 1 2 3 (by decide) (by decide)) hi

/-- "If it is positive then a₄,c,d,z,e is a five-cup. No aᵢ with i<4 may prepend this across H." -/
theorem deep (B : Ban cup Q) (h : Barrier cup Q S A) (hr : Six cup Q r) (he : r 5 ∈ S) (h0 : A 5 < r 0) (hc : cup (A 4) (r 2) (r 3)) {i : Fin 6}
    (hi : i < 4) : ¬ cup (A i) (A 4) (r 2) := fun h1 => by
  have m : ∀ {i j : Fin 6}, i < j → r i < r j := fun g => hr.mono g
  have h2 : A 4 < r 2 := ((h.six.mono (by decide)).trans h0).trans (m (by decide))
  have c3 := Ch.three B.rule (h.six.mem i) (h.six.mem 4) (hr.mem 2) (h.six.mono hi) h2 h1
  have c4 := c3.extend B.rule (hr.mem 3) (m (by decide)) hc
  have c5 := c4.extend B.rule (hr.mem 4) (m (by decide)) (hr.turn 2 3 4 (by decide) (by decide))
  exact h.no_six B (hi.trans (by decide)) he (c5.extend B.rule (hr.mem 5) (m (by decide)) (hr.turn 3 4 5 (by decide) (by decide))).toCc

/-- "Also every H<w<e gives [H,w,e] positive, even for ambient w. Otherwise a₄,H,w,e is an opposing four-cap since [a₄,H,w] is negative by nonextension." -/
theorem under (A' : Ambient cup Q) (h : Barrier cup Q S A) (hr : Six cup Q r) (h0 : A 5 < r 0) (hc : cup (A 4) (r 2) (r 3)) {w : P} (hw : w ∈ Q)
    (h1 : A 5 < w) (h2 : w < r 5) : cup (A 5) w (r 5) := by
  have B := A'.ban
  by_contra hn
  have m : ∀ {i j : Fin 6}, i < j → r i < r j := fun g => hr.mono g
  have h3 : A 4 < r 2 := ((h.six.mono (by decide)).trans h0).trans (m (by decide))
  have c3 := Ch.three B.rule (h.six.mem 4) (hr.mem 2) (hr.mem 3) h3 (m (by decide)) hc
  have c4 := c3.extend B.rule (hr.mem 4) (m (by decide)) (hr.turn 2 3 4 (by decide) (by decide))
  have c5 := c4.extend B.rule (hr.mem 5) (m (by decide)) (hr.turn 3 4 5 (by decide) (by decide))
  have h5 : 5 ≤ rk cup Q (A 4) (A 5) := (h.six.rk B.rule).2.2.2.2
  have h4 : ¬ cup (A 4) (A 5) w := en_neg B h5 hw h1
  have m4 : A 4 < A 5 := h.six.mono (by decide)
  have k4 : Ch (neg cup) Q 4 (A 4) w (r 5) := Ch.four (neg_rule B.rule) (h.six.mem 4) (h.six.mem 5) hw (hr.mem 5) m4 h1 h2 h4 hn
  exact no_five_four A'.noGon c5.toCc k4.toCc

/-- "If [a₄,c,d] is negative then D(c,d)≥3 via a₃,a₄,c,d." -/
theorem cap (B : Ban cup Q) (h : Barrier cup Q S A) (hr : Six cup Q r) (h2 : r 2 ∈ S) (hc : ¬ cup (A 4) (r 2) (r 3)) :
    3 ≤ rk (neg cup) Q (r 2) (r 3) := by
  have m5 : A 4 < A 5 := h.six.mono (by decide)
  have h3 : A 4 < r 2 := m5.trans (h.gt _ h2)
  have m : A 3 < A 4 := h.six.mono (by decide)
  have m' : r 2 < r 3 := hr.mono (by decide)
  have hn : ¬ cup (A 3) (A 4) (r 2) := h.pen B h2
  have g1 : 1 ≤ rk (neg cup) Q (A 3) (A 4) := one_le_rk (h.six.mem 3) (h.six.mem 4) m
  have g2 := rkD_step B.rule (h.six.mem 3) (h.six.mem 4) (hr.mem 2) m h3 hn
  have g3 := rkD_step B.rule (h.six.mem 4) (hr.mem 2) (hr.mem 3) h3 m' hc
  omega

/-- "at least one of [a₄,c,d] and [c,d,p₁] is positive ... Two negatives would give D(c,d),W(c,d)≥3, impossible." -/
theorem one_side (B : Ban cup Q) (h : Barrier cup Q S A) {S' : Finset P} {C : Fin 6 → P} (h' : Barrier (P := Pᵒᵈ) (rev cup) Q S' fun i => C i.rev)
    (hr : Six cup Q r) (h2 : r 2 ∈ S) (h3 : r 3 ∈ S') : cup (A 4) (r 2) (r 3) ∨ cup (r 2) (r 3) (C 1) := by
  by_contra! hn
  have g1 := h.cap B hr h2 hn.1
  have e2 : Fin.rev (2 : Fin 6) = 3 := rfl
  have e3 : Fin.rev (3 : Fin 6) = 2 := rfl
  have e4 : Fin.rev (4 : Fin 6) = 1 := rfl
  have key := Barrier.cap (P := Pᵒᵈ) (cup := rev cup) B.dual h' hr.dual
  simp only [e2, e3, e4] at key
  have g2 : 3 ≤ rkE cup Q (r 2) (r 3) := key h3 hn.2
  have := B.caps (r 2) (r 3)
  omega

end Barrier

end Heptagon.Cover21.Base
