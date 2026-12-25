/-
Copyright (c) 2026 Wilhelm Klopp. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AI systems (Claude, by Anthropic), directed by Wilhelm Klopp
-/
module

public import Heptagon.Cover21.IsoSep

/-!
# Eligible pairs, and more facts at an isolated cup

After "Twenty-one points meet every six-cup, and ES(7) at most 66" (hexagonmath.org/2612.07818); check/details/isolated.md, check/details/wide.md, check/details/chord.md.

Points only, no formulas; the notation is that of IsoRank.lean.

* `Elig.rkE`, `not_st_of`, `Elig.turn`: "In both cases W(s,b)=1 for its first follower b. ... Consequently b cannot start a six-cup or prepend any other
  path's last five vertices." With a prime: ends.
* `trans_two`, `trans_three`: the direct label transitions of bit 131072.
* `cap_two`, `turn_two`, `not_after_two`: the chord restrictions with the guard `A(x) ≥ 2` instead of a repeated label.
* `low_rk_two`: low ends with the guard `B(p) ≥ 2` (bit 34359738368).
* `front`: "In fact A₄ may not prepend any ambient five-cup starting after H".
* `first_cap`, `early`: bit 17179869184, the turns `[A₀,A₁,s]` and `[A₂,A₃,s]`.
* `Six.rk_all`, `Six.rkO_all`: "Its edge from position i to j has I≥i+1 and O≥6−j."
-/

set_option linter.unusedSectionVars false

@[expose] public section

open Finset

namespace Heptagon.Cover21.Base

open FourCap Cover22

variable {P : Type*} [LinearOrder P] {cup : P → P → P → Prop} [∀ a b c, Decidable (cup a b c)] {Q : Finset P}

/-! ### Edges of a path -/

theorem Six.rk_all (hr : FourPointRule cup) {r : Fin 6 → P} (h : Six cup Q r) {i j : Fin 6} (hij : i < j) : (i : ℕ) + 1 ≤ rk cup Q (r i) (r j) := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := h.rk hr
  have key : ∀ m : Fin 6, i < m → m ≤ j → (i : ℕ) + 1 ≤ rk cup Q (r i) (r m) → (i : ℕ) + 1 ≤ rk cup Q (r i) (r j) := by
    intro m him hmj g
    rcases hmj.eq_or_lt with rfl | hlt
    · exact g
    · exact g.trans (rk_mono hr (h.mem i) (h.mem j) (h.mono him) (h.mono hlt) (h.turn i m j him hlt))
  have hv := Fin.lt_def.1 hij
  fin_cases i
  · exact key 1 (by decide) (Fin.le_def.2 hv) h0
  · exact key 2 (by decide) (Fin.le_def.2 hv) h1
  · exact key 3 (by decide) (Fin.le_def.2 hv) h2
  · exact key 4 (by decide) (Fin.le_def.2 hv) h3
  · exact key 5 (by decide) (Fin.le_def.2 hv) h4
  · exact absurd hv (by have := j.isLt; simp only; omega)

theorem Six.rkO_all (hr : FourPointRule cup) {r : Fin 6 → P} (h : Six cup Q r) {i j : Fin 6} (hij : i < j) : 6 - (j : ℕ) ≤ rkO cup Q (r i) (r j) := by
  have key := Six.rk_all (P := Pᵒᵈ) (cup := rev cup) hr.dual h.dual (i := j.rev) (j := i.rev) (Fin.rev_lt_rev.2 hij)
  simp only [Fin.rev_rev, Fin.val_rev] at key
  have key : 6 - ((j : ℕ) + 1) + 1 ≤ rkO cup Q (r i) (r j) := key
  have := j.isLt
  omega

/-! ### Eligible pairs -/

/-- "In both cases W(s,b)=1 for its first follower b." -/
theorem elig_rkE (B : Ban cup Q) {s b : P} (h : Elig cup Q s) (hb : 5 ≤ rkO cup Q s b) : ¬ 2 ≤ rkE cup Q s b := by
  intro h2
  rcases h with h | ⟨u, hu, hus, h1⟩
  · have := Cover22.high_rk B hb ((cell_one (by norm_num)).2 h.ge)
    have := B.caps s b
    omega
  · obtain ⟨hs, hbQ, hsb⟩ := rkO_mem (cup := cup) (Q := Q) (x := s) (y := b) (by omega)
    have := rkE_step B.rule hu hs hbQ hus hsb (st_neg B hb hu hus)
    omega

/-- "Consequently b cannot start a six-cup ..." -/
theorem not_st_of (B : Ban cup Q) {s b : P} (h : ¬ 2 ≤ rkE cup Q s b) (hb : 5 ≤ rkO cup Q s b) : ¬ IsSt cup Q b := by
  rintro ⟨v, hv⟩
  obtain ⟨hs, hbQ, hsb⟩ := rkO_mem (cup := cup) (Q := Q) (x := s) (y := b) (by omega)
  obtain ⟨_, hvQ, hbv⟩ := rkO_mem (cup := cup) (Q := Q) (x := b) (y := v) (by omega)
  have := rkE_step B.rule hs hbQ hvQ hsb hbv (st_neg B hv hs hsb)
  have := one_le_rkE (cup := cup) hbQ hvQ hbv
  omega

/-- "... or prepend any other path's last five vertices." -/
theorem no_turn_of (B : Ban cup Q) {b u v : P} (hb : ¬ IsSt cup Q b) (hbQ : b ∈ Q) (hu : 4 ≤ rkO cup Q u v) (hbu : b < u) : ¬ cup b u v := by
  intro hc
  obtain ⟨huQ, hv, huv⟩ := rkO_mem (cup := cup) (Q := Q) (x := u) (y := v) (by omega)
  have := rkO_step B.rule hbQ huQ hv hbu huv hc
  exact hb ⟨u, by omega⟩

theorem eligR_rkD (B : Ban cup Q) {z e : P} (h : EligR cup Q e) (hb : 5 ≤ rk cup Q z e) : ¬ 2 ≤ rk (neg cup) Q z e :=
  elig_rkE (P := Pᵒᵈ) (cup := rev cup) B.dual (elig_dual.2 h) hb

theorem not_en_of (B : Ban cup Q) {z e : P} (h : ¬ 2 ≤ rk (neg cup) Q z e) (hb : 5 ≤ rk cup Q z e) : ¬ IsEn cup Q z :=
  not_st_of (P := Pᵒᵈ) (cup := rev cup) B.dual h hb

theorem no_turn_of' (B : Ban cup Q) {w q z : P} (hb : ¬ IsEn cup Q z) (hbQ : z ∈ Q) (hu : 4 ≤ rk cup Q w q) (hbu : q < z) : ¬ cup w q z :=
  no_turn_of (P := Pᵒᵈ) (cup := rev cup) B.dual hb hbQ hu hbu

/-- "If B(H)≤2 then W(H,s)≤2 on every strict start ... Thus all these starts are eligible". -/
theorem elig_of_corner {H s : P} (hH : H ∈ Q) (h1 : H < s) (h2 : 2 ≤ rkO cup Q H s) (h : ¬ CellR cup Q H 2 3) :
    Elig cup Q s := by
  refine Or.inr ⟨H, hH, h1, ?_⟩
  by_contra h3
  exact h ⟨s, h2, by omega⟩

/-! ### Label transitions -/

/-- "For starts s<t, if h(s)≥k and h(t)≤k then I(s,t)≥2." -/
theorem trans_two (B : Ban cup Q) {s t : P} {k : ℕ} (ht : t ∈ Q) (hst : s < t) (h : Cell cup Q s 1 k) (h' : ¬ Cell cup Q t 1 (k + 1)) : 2 ≤ rk cup Q s t := by
  obtain ⟨z, g1, g2⟩ := id h
  have hs := (rk_mem (c := cup) g1).2.1
  exact (young_turn B.rule le_rfl ht hst h).resolve_right fun h1 => h' ⟨s, one_le_rk hs ht hst, h1⟩

/-- "A(s)≥k and A(t)≤k with I(s,t)≥2 force I(s,t)≥3." -/
theorem trans_three (B : Ban cup Q) {s t : P} {k : ℕ} (h2 : 2 ≤ rk cup Q s t) (h : Cell cup Q s 2 k) (h' : ¬ Cell cup Q t 2 (k + 1)) :
    3 ≤ rk cup Q s t := by
  obtain ⟨hs, ht, hst⟩ := rk_mem (c := cup) (Q := Q) (x := s) (y := t) (by omega)
  exact (young_turn B.rule (by norm_num) ht hst h).resolve_right fun h1 => h' ⟨s, h2, h1⟩

theorem trans_two' (B : Ban cup Q) {e f : P} {k : ℕ} (he : e ∈ Q) (hef : e < f) (h : CellR cup Q f 1 k) (h' : ¬ CellR cup Q e 1 (k + 1)) :
    2 ≤ rkO cup Q e f := trans_two (P := Pᵒᵈ) (cup := rev cup) B.dual he hef h h'

theorem trans_three' (B : Ban cup Q) {e f : P} {k : ℕ} (h2 : 2 ≤ rkO cup Q e f) (h : CellR cup Q f 2 k) (h' : ¬ CellR cup Q e 2 (k + 1)) :
    3 ≤ rkO cup Q e f := trans_three (P := Pᵒᵈ) (cup := rev cup) B.dual h2 h h'

/-- "a later six-cup start cannot end a five-cap": `D(a,b) > h(a)` for the first edge of a path. -/
theorem first_cap (B : Ban cup Q) {a b : P} {n : ℕ} (h : Cell cup Q a 1 n) (hb : 5 ≤ rkO cup Q a b) : n + 1 ≤ rk (neg cup) Q a b := by
  obtain ⟨w, g1, g2⟩ := h
  obtain ⟨ha, hbQ, hab⟩ := rkO_mem (cup := cup) (Q := Q) (x := a) (y := b) (by omega)
  obtain ⟨hw, _, hwa⟩ := rk_mem (c := cup) (Q := Q) (x := w) (y := a) g1
  have := rkD_step B.rule hw ha hbQ hwa hab (st_neg B hb hw hwa)
  omega

/-! ### The chord restrictions with guards -/

/-- "I(y,i)≤2 with A(y)≥2 forces D(y,i)≥3 by appending i to the mixed witness." -/
theorem cap_two (B : Ban cup Q) {y t : P} (h : Cell cup Q y 2 2) (ht : t ∈ Q) (hyt : y < t) (h1 : ¬ 3 ≤ rk cup Q y t) : 3 ≤ rk (neg cup) Q y t :=
  (young_turn B.rule (by norm_num) ht hyt h).resolve_left h1

/-- "A later start t then has [y,i,t] positive." -/
theorem turn_two (B : Ban cup Q) {y i j : P} (h : Cell cup Q y 2 2) (hi : i ∈ Q) (hj : IsSt cup Q j) (hyi : y < i) (hij : i < j)
    (h1 : ¬ 3 ≤ rk cup Q y i) : cup y i j := late_turn B hj hij (cap_two B h hi hyi h1)

theorem cap_two' (B : Ban cup Q) {t p : P} (h : CellR cup Q p 2 2) (ht : t ∈ Q) (htp : t < p) (h1 : ¬ 3 ≤ rkO cup Q t p) : 3 ≤ rkE cup Q t p :=
  cap_two (P := Pᵒᵈ) (cup := rev cup) B.dual h ht htp h1

theorem turn_two' (B : Ban cup Q) {i j p : P} (h : CellR cup Q p 2 2) (hj : j ∈ Q) (hi : IsEn cup Q i) (hjp : j < p) (hij : i < j)
    (h1 : ¬ 3 ≤ rkO cup Q j p) : cup i j p := turn_two (P := Pᵒᵈ) (cup := rev cup) B.dual h hj hi hjp hij h1

/-- "Thus a is no later than every end": a start with second digit 1, if `A(x) ≥ 2` and `O(q,p) ≥ 3` for some end `q`. -/
theorem not_after_two (B : Ban cup Q) {x p s e q : P} (hA : Cell cup Q x 2 2) (hx : x ∈ Q) (hp : p ∈ Q) (hs : IsSt cup Q s) (h : ¬ Cell cup Q s 2 2)
    (he : IsEn cup Q e) (hq : IsEn cup Q q) (xe : x < e) (es : e < s) (sp : s < p) (xq : x < q) (qp : q < p) (ce : cup x e p) (cq : cup x q p)
    (h3 : 3 ≤ rkO cup Q q p) : False := by
  have key : ∀ e, IsEn cup Q e → x < e → e < s → ¬ 3 ≤ rk cup Q x e → False := by
    intro e he xe es h1
    have h4 := rkD_step B.rule hx he.mem hs.mem xe es (turn_neg B he hx hs.mem xe es h)
    have := cap_two B hA he.mem xe h1
    have := hs.rk_le B (i := e)
    omega
  by_cases h1 : 3 ≤ rk cup Q x e
  · have h4 := (mid B hx hp he.mem hq.mem xe (es.trans sp) xq qp ce cq h1 h3).1
    refine key q hq xq (h4.trans es) fun h5 => ?_
    have := rk_step B.rule hx hq.mem hp xq qp cq
    have := B.cups q p
    omega
  · exact key e he xe es h1

theorem not_after_two' (B : Ban cup Q) {x p s e q : P} (hB : CellR cup Q p 2 2) (hx : x ∈ Q) (hp : p ∈ Q) (he : IsEn cup Q e) (h : ¬ CellR cup Q e 2 2)
    (hs : IsSt cup Q s) (hq : IsSt cup Q q) (sp : s < p) (es : e < s) (xe : x < e) (qp : q < p) (xq : x < q) (cs : cup x s p) (cq : cup x q p)
    (h3 : 3 ≤ rk cup Q x q) : False :=
  not_after_two (P := Pᵒᵈ) (cup := rev cup) B.dual hB hp hx he h hs hq sp es xe qp xq cs cq h3

/-- "Suppose lowq and B(p)≥2. For any six-cup s→p and later start t, one has I(s,t)≤2." -/
theorem low_rk_two (B : Ban cup Q) {D : Finset P} {s t e f : P} (h : Arc cup Q D s f) (ht : IsSt cup Q t) (he : IsEn cup Q e) (st : s < t) (tf : t < f)
    (ef : e < f) (h2 : ¬ CellR cup Q e 2 2) (hf2 : CellR cup Q f 2 2) (h3 : 3 ≤ rkO cup Q e f) : ¬ 3 ≤ rk cup Q s t := by
  have hs := h.subset h.mem_start
  have hf := h.subset h.mem_end
  have ct := h.chord B ht.mem st tf
  rcases lt_or_ge s e with se | es
  · exact low_mid B hs hf ht he st tf se ef ct (h.chord B he.mem se ef) h2 h3
  · intro h4
    have g1 := rk_step B.rule hs ht.mem hf st tf ct
    have g2 := B.cups t f
    have g3 := cap_two' B hf2 ht.mem tf (by omega)
    have et := es.trans_lt st
    have g4 := rkE_step B.rule he.mem ht.mem hf et tf (turn_neg' B ht he.mem hf et tf h2)
    have := he.rk_le B (j := t)
    omega

/-- The mixed calculation for one point: `I(u,i) ≥ 3` and `O(i,p) ≥ 3` exclude each other below a chord. -/
theorem not_both (B : Ban cup Q) {u i p : P} (hu : u ∈ Q) (hi : i ∈ Q) (hp : p ∈ Q) (ui : u < i) (ip : i < p) (c : cup u i p) (h1 : 3 ≤ rk cup Q u i) :
    ¬ 3 ≤ rkO cup Q i p := by
  have := rk_step B.rule hu hi hp ui ip c
  have := B.cups i p
  omega

/-! ### The isolated cup and later points -/

/-- "In fact A₄ may not prepend any ambient five-cup starting after H, because [A₄,H,v] is negative even for any ambient v>H, by nonextension at H." -/
theorem front (B : Ban cup Q) {a H i j : P} (ha : 5 ≤ rk cup Q a H) (hHi : H < i) (h : 4 ≤ rkO cup Q i j) : ¬ cup a i j := by
  intro hc
  obtain ⟨hi, hj, hij⟩ := rkO_mem (cup := cup) (Q := Q) (x := i) (y := j) (by omega)
  obtain ⟨haQ, hH, haH⟩ := rk_mem (c := cup) (Q := Q) (x := a) (y := H) (by omega)
  have := rkO_step B.rule haQ hi hj (haH.trans hHi) hij hc
  obtain ⟨D, p, hD, _, hip⟩ := exists_arc_of_rkO B (x := a) (b := i) (by omega)
  exact en_neg B ha (hD.subset hD.mem_end) (hHi.trans hip) (hD.chord B hH haH (hHi.trans hip))

/-- "If a later start t has label 21, [H,s,t] is positive since h(t)=2, hence I(s,t)≥2 and D(s,t)=1 since A(t)=1. So [A₃,s,t] is positive. This forces
[A₂,A₃,s] negative, or A₀,…,A₃,s,t is a six-cup opposing A₀,H,t." -/
theorem early (B : Ban cup Q) {S : Finset P} {A : Fin 6 → P} (h : Barrier cup Q S A) (hH : IsEn cup Q (A 5)) {s t : P} (hs : s ∈ Q) (ht : t ∈ S)
    (hHs : A 5 < s) (hst : s < t) (h1 : ¬ Cell cup Q t 1 3) (h2 : ¬ Cell cup Q t 2 2) : ¬ 2 ≤ rk (neg cup) Q s t ∧ ¬ cup (A 2) (A 3) s := by
  have htQ := h.mem t ht
  have g1 := rk_step B.rule hH.mem hs htQ hHs hst (cup_of_low B hH hs htQ hHs hst h1)
  have g2 := one_le_rk (c := cup) hH.mem hs hHs
  have g3 : ¬ 2 ≤ rk (neg cup) Q s t := fun h3 => h2 ⟨s, by omega, h3⟩
  refine ⟨g3, fun hc => ?_⟩
  have m : ∀ {i j : Fin 6}, i < j → A i < A j := fun g => h.six.mono g
  have hm := h.six.mem
  have m3 : A 3 < s := (m (by decide)).trans hHs
  have g4 : cup (A 3) s t := by
    by_contra h4
    have := rkD_step B.rule (hm 3) hs htQ m3 hst h4
    have := one_le_rk (c := neg cup) (hm 3) hs m3
    omega
  have c3 := Ch.three B.rule (hm 0) (hm 1) (hm 2) (m (by decide)) (m (by decide)) (h.six.turn 0 1 2 (by decide) (by decide))
  have c4 := c3.extend B.rule (hm 3) (m (by decide)) (h.six.turn 1 2 3 (by decide) (by decide))
  have c5 := c4.extend B.rule hs m3 hc
  exact h.no_six B (i := 0) (by decide) ht (c5.extend B.rule htQ hst g4).toCc

end Heptagon.Cover21.Base
