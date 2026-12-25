/-
Copyright (c) 2026 Wilhelm Klopp. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AI systems (Claude, by Anthropic), directed by Wilhelm Klopp
-/
module

public import Heptagon.Cover21.Minimal
public import Heptagon.Cover22.SoundSplit

/-!
# Points below a chord whose two labels are repeated, and two six-cups that overlap

After "Twenty-one points meet every six-cup, and ES(7) at most 66" (hexagonmath.org/2612.07818); check/details/chord.md, "Chord restrictions" and "Suffix 451".

`Span cup Q S x p`: all points of `S` lie between `x` and `p` and below the chord; the start label of `x` and the end label of `p` occur at a second
start and a second end in `S`. Reading from right to left exchanges `x` and `p` (`Span.dual`).

* `Span.root`: `L(x)` is 22, 32 or 33. `Span.types`: a start label is 22, 31, 32 or 33. `Span.root_of_low`: a start with 31 needs `L(x) = 22`.
  `Span.not_after`: no end is before a start with 31.
* `Span.turn`: if `I(x,i) ≤ 2`, then `x, i, j` is a cup for a later start `j` (bit 64).
* `Span.pen`, `Span.pre`: the terminal four-cap at `p` (bit 128).
* `overlap_lt`, `overlap_gt`: `I(a,l) + O(e,f) ≤ 4`, `I(a,l) + O(f,e) ≤ 5`.
* `high_*`: consequences of `D(a,b) = 4` for the first edge of a six-cup.
-/

set_option linter.unusedSectionVars false

@[expose] public section

open Finset

namespace Heptagon.Cover21.Base

open FourCap Cover22

variable {P : Type*} [LinearOrder P] {cup : P → P → P → Prop} [∀ a b c, Decidable (cup a b c)] {Q : Finset P}

variable (cup Q) in
/-- The live points `S` below the chord from `x` to `p`, with both labels repeated. -/
structure Span (S : Finset P) (x p : P) : Prop where
  sub : S ⊆ Q
  first : x ∈ S
  last : p ∈ S
  ge : ∀ d ∈ S, x ≤ d
  le : ∀ d ∈ S, d ≤ p
  chord : ∀ d ∈ S, x < d → d < p → cup x d p
  st : IsSt cup Q x
  en : IsEn cup Q p
  repS : ∃ y ∈ S, IsSt cup Q y ∧ x < y ∧ y < p ∧ lab cup Q y = lab cup Q x
  repE : ∃ q ∈ S, IsEn cup Q q ∧ x < q ∧ q < p ∧ labR cup Q q = labR cup Q p

namespace Span

variable {S : Finset P} {x p : P}

theorem dual (V : Span cup Q S x p) : Span (P := Pᵒᵈ) (rev cup) Q S p x where
  sub := V.sub
  first := V.last
  last := V.first
  ge := V.le
  le := V.ge
  chord := fun d hd h1 h2 => V.chord d hd h2 h1
  st := V.en
  en := V.st
  repS := by
    obtain ⟨q, h1, h2, h3, h4, h5⟩ := V.repE
    exact ⟨q, h1, h2, h4, h3, h5⟩
  repE := by
    obtain ⟨q, h1, h2, h3, h4, h5⟩ := V.repS
    exact ⟨q, h1, h2, h4, h3, h5⟩

theorem lt (V : Span cup Q S x p) : x < p := by
  obtain ⟨y, _, _, h1, h2, _⟩ := V.repS
  exact h1.trans h2

theorem memx (V : Span cup Q S x p) : x ∈ Q := V.sub V.first
theorem memp (V : Span cup Q S x p) : p ∈ Q := V.sub V.last

/-- "Choose any earlier end q with R(q)=R(p)": then `O(q,p) ≥ 3`. -/
theorem exists_end (V : Span cup Q S x p) (B : Ban cup Q) : ∃ q ∈ S, IsEn cup Q q ∧ x < q ∧ q < p ∧ 3 ≤ rkO cup Q q p := by
  obtain ⟨q, h1, h2, h3, h4, h5⟩ := V.repE
  exact ⟨q, h1, h2, h3, h4, three_le_rkO_of_labR B.rule (V.sub h1) V.memp h4 h5⟩

/-- A start `s` with `I(x,s) ≥ 3` has second digit at least 2. -/
theorem sec_of_rk (V : Span cup Q S x p) (B : Ban cup Q) {s : P} (hs : s ∈ S) (hst : IsSt cup Q s) (hxs : x < s) (hsp : s < p)
    (h : 3 ≤ rk cup Q x s) : 2 ≤ sec cup Q s := by
  obtain ⟨q, h1, h2, h3, h4, h5⟩ := V.exists_end B
  exact (mid_sec B V.memx V.memp hst h2 hxs hsp h3 h4 (V.chord s hs hxs hsp) (V.chord q h1 h3 h4) h h5).1

/-- "Apply this first to repeated points y,q, obtaining A(x),B(p)≥2." -/
theorem two_le_sec (V : Span cup Q S x p) (B : Ban cup Q) : 2 ≤ sec cup Q x := by
  obtain ⟨y, h1, h2, h3, h4, h5⟩ := V.repS
  have h6 := V.sec_of_rk B h1 h2 h3 h4 (three_le_rk_of_lab B.rule V.memx (V.sub h1) h3 h5.symm)
  have h7 : sec cup Q y = sec cup Q x := congrArg Prod.snd h5
  omega

/-- The label of `x` is 22, 32 or 33. -/
theorem root (V : Span cup Q S x p) (B : Ban cup Q) : lab cup Q x = (2, 2) ∨ lab cup Q x = (3, 2) ∨ lab cup Q x = (3, 3) := by
  have h1 := V.two_le_sec B
  have h2 := V.st.hgt_le B
  have h3 := sec_le_hgt (c := cup) (Q := Q) (x := x)
  simp only [lab, Prod.mk.injEq]
  omega

/-- "Apply it next to all starts whose labels are bounded by L(x)." -/
theorem low (V : Span cup Q S x p) (B : Ban cup Q) {s : P} (hs : s ∈ S) (hst : IsSt cup Q s) (hsp : s < p) (h : sec cup Q s ≤ 1) :
    hgt cup Q x < hgt cup Q s := by
  by_contra h1
  have h2 := V.two_le_sec B
  rcases (V.ge s hs).eq_or_lt with rfl | h3
  · omega
  · have := V.sec_of_rk B hs hst h3 hsp (three_le_rk B.rule V.memx (V.sub hs) h3 (by omega) (by omega))
    omega

/-- "The only possible labels in either role are now 22,31,32,33." -/
theorem types (V : Span cup Q S x p) (B : Ban cup Q) {s : P} (hs : s ∈ S) (hst : IsSt cup Q s) (hsp : s < p) (h : 1 ≤ sec cup Q s) :
    lab cup Q s ∈ [(2, 2), (3, 1), (3, 2), (3, 3)] := by
  have h2 := hst.hgt_le B
  have h3 := sec_le_hgt (c := cup) (Q := Q) (x := s)
  have h4 := V.two_le_sec B
  have h5 := sec_le_hgt (c := cup) (Q := Q) (x := x)
  have h6 := V.low B hs hst hsp
  simp only [lab, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false]
  omega

/-- "In particular a 31 start requires L(x)=22." -/
theorem root_of_low (V : Span cup Q S x p) (B : Ban cup Q) {s : P} (hs : s ∈ S) (hst : IsSt cup Q s) (hsp : s < p)
    (h : lab cup Q s = (3, 1)) : lab cup Q x = (2, 2) := by
  have h1 : hgt cup Q s = 3 := congrArg Prod.fst h
  have h2 : sec cup Q s = 1 := congrArg Prod.snd h
  have h3 := V.low B hs hst hsp h2.le
  have h4 : ∀ a b, lab cup Q x = (a, b) → hgt cup Q x = a := fun a b h => congrArg Prod.fst h
  rcases V.root B with h5 | h5 | h5
  · exact h5
  · have := h4 _ _ h5
    omega
  · have := h4 _ _ h5
    omega

/-- `A(x) ≥ 2`: if `I(x,t) ≤ 2`, a cap that ends at `x` and has the length `h(x)` can be prolonged by `t`, so `D(x,t) ≥ 3`. -/
theorem cap_of (V : Span cup Q S x p) (B : Ban cup Q) {t : P} (ht : t ∈ Q) (hxt : x < t) (h : ¬ 3 ≤ rk cup Q x t) :
    3 ≤ rk (neg cup) Q x t := by
  have h2 := V.two_le_sec B
  obtain ⟨z, hz, h3, h4⟩ := sec_spec (c := cup) (Q := Q) (x := x) (by omega)
  have hzx := (rk_mem (c := cup) (Q := Q) (x := z) (y := x) (by omega)).2.2
  by_cases hc : cup z x t
  · have := rk_step B.rule hz V.memx ht hzx hxt hc
    omega
  · have := rkD_step B.rule hz V.memx ht hzx hxt hc
    omega

/-- **Bit 64.** "If x<i<j with j a start and I(x,i)≤2, then D(x,i)≥3 by extending a witness for A(x). Thus [x,i,j] is positive, since a five-cap cannot
end at j." -/
theorem turn (V : Span cup Q S x p) (B : Ban cup Q) {i j : P} (hi : i ∈ Q) (hj : IsSt cup Q j) (hxi : x < i) (hij : i < j)
    (h : ¬ 3 ≤ rk cup Q x i) : cup x i j := by
  by_contra hc
  have h1 := V.cap_of B hi hxi h
  have h2 := rkD_step B.rule V.memx hi hj.mem hxi hij hc
  have := hj.rk_le B (i := i)
  omega

/-- "Thus a is no later than every end": a start with the label 31. -/
theorem not_after (V : Span cup Q S x p) (B : Ban cup Q) {s e : P} (hst : IsSt cup Q s) (hsp : s < p) (h : lab cup Q s = (3, 1))
    (he : e ∈ S) (hen : IsEn cup Q e) (hxe : x < e) : ¬ e < s := by
  have h2 : sec cup Q s = 1 := congrArg Prod.snd h
  have key : ∀ e ∈ S, IsEn cup Q e → x < e → e < s → ¬ 3 ≤ rk cup Q x e → False := by
    intro e he hen hxe hes h1
    have h3 := V.cap_of B hen.mem hxe h1
    have h4 := hen.two_le B hst.mem hes
    have h5 : ¬ cup x e s := fun hc => by
      have h6 := rk_step B.rule V.memx hen.mem hst.mem hxe hes hc
      have h7 := one_le_rk (c := cup) V.memx hen.mem hxe
      have := le_sec (c := cup) (Q := Q) (z := e) (x := s) hen.mem (by omega)
      omega
    have h6 := rkD_step B.rule V.memx hen.mem hst.mem hxe hes h5
    have := hst.rk_le B (i := e)
    omega
  intro hes
  by_cases h1 : 3 ≤ rk cup Q x e
  · obtain ⟨q, g1, g2, g3, g4, g5⟩ := V.exists_end B
    have hep := hes.trans hsp
    have g6 := (mid B V.memx V.memp hen.mem g2.mem hxe hep g3 g4 (V.chord e he hxe hep) (V.chord q g1 g3 g4) h1 g5).1
    refine key q g1 g2 g3 (g6.trans hes) fun g7 => ?_
    have := rk_step B.rule V.memx g2.mem V.memp g3 g4 (V.chord q g1 g3 g4)
    have := B.cups q p
    omega
  · exact key e he hen hxe hes h1

/-- "For any interior live names a,b with I(x,a)≥3 and O(b,p)≥3 we have x<b<a<p and these four form a cup." -/
theorem mix (V : Span cup Q S x p) (B : Ban cup Q) {a b : P} (ha : a ∈ S) (hb : b ∈ S) (hap : a < p) (hxb : x < b)
    (h1 : 3 ≤ rk cup Q x a) (h2 : 3 ≤ rkO cup Q b p) : b < a ∧ cup x b a ∧ cup b a p := by
  have hxa := (rk_mem (c := cup) (Q := Q) (x := x) (y := a) (by omega)).2.2
  have hbp := (rkO_mem (cup := cup) (Q := Q) (x := b) (y := p) (by omega)).2.2
  exact mid B V.memx V.memp (V.sub ha) (V.sub hb) hxa hap hxb hbp (V.chord a ha hxa hap) (V.chord b hb hxb hbp) h1 h2

/-- The cap `p, u, …` that shows `B(p) ≥ 2`: "Every t<p satisfying O(t,p)≤2 gives [t,p,u] negative". -/
theorem cap_after (V : Span cup Q S x p) (B : Ban cup Q) : ∃ u ∈ Q, p < u ∧ 2 ≤ rkE cup Q p u ∧
    ∀ t ∈ Q, t < p → ¬ 3 ≤ rkO cup Q t p → ¬ cup t p u := by
  have h2 : 2 ≤ sec (P := Pᵒᵈ) (rev cup) Q p := V.dual.two_le_sec B.dual
  obtain ⟨u, hu, h3, h4⟩ := sec_spec (P := Pᵒᵈ) (c := rev cup) (Q := Q) (x := p) (by omega)
  have h3 : 2 ≤ rkO cup Q p u := h3
  have h4 : 2 ≤ rkE cup Q p u := h2.trans h4.ge
  have hpu := (rkO_mem (cup := cup) (Q := Q) (x := p) (y := u) (by omega)).2.2
  refine ⟨u, hu, hpu, h4, fun t ht htp h5 hc => ?_⟩
  have := rkO_step B.rule ht V.memp hu htp hpu hc
  omega

/-- **Bit 128, first part.** "If d<q are penultimates with q starting a five-cap and O(q,p)≤2, then [d,q,p] must be positive." -/
theorem pen (V : Span cup Q S x p) (B : Ban cup Q) {z d q f : P} (hz : 4 ≤ rk cup Q z d) (hq : 4 ≤ rkE cup Q q f) (hdq : d < q) (hqp : q < p)
    (h : ¬ 3 ≤ rkO cup Q q p) : cup d q p := by
  by_contra hc
  obtain ⟨u, hu, hpu, h1, h2⟩ := V.cap_after B
  obtain ⟨hzQ, hd, hzd⟩ := rk_mem (c := cup) (Q := Q) (x := z) (y := d) (by omega)
  have hqQ := (rkE_mem (cup := cup) (Q := Q) (x := q) (y := f) (by omega)).1
  have h3 := rkE_step B.rule hqQ V.memp hu hqp hpu (h2 q hqQ hqp h)
  have h4 := rkE_step B.rule hd hqQ V.memp hdq hqp hc
  have h5 : cup z d q := by
    by_contra h5
    have h6 := rkD_step B.rule hzQ hd hqQ hzd hdq h5
    have h7 := one_le_rk (c := neg cup) hzQ hd hzd
    have := B.caps d q
    omega
  have h6 := rk_step B.rule hzQ hd hqQ hzd hdq h5
  have h7 : IsEn cup Q q := ⟨d, by omega⟩
  have := h7.rk_le B (j := f)
  omega

/-- **Bit 128, second part.** "For a path a,b,c,z,d,e with O(a,p),O(d,p)≤2 the turn [z,d,u] is negative. Otherwise a,b,c,z,d,u would be a six-cup opposite
a,p,u. Also [d,u,v] is negative by the four-cap. Thus z,d,u,v is a four-cap and D(z,d)≤2." -/
theorem pre (V : Span cup Q S x p) (B : Ban cup Q) {r : Fin 6 → P} (hr : Six cup Q r) (hp : r 4 < p) (h1 : ¬ 3 ≤ rkO cup Q (r 0) p)
    (h2 : ¬ 3 ≤ rkO cup Q (r 4) p) : ¬ 3 ≤ rk (neg cup) Q (r 3) (r 4) := by
  intro h3
  obtain ⟨u, hu, hpu, h4, h5⟩ := V.cap_after B
  have m : ∀ {i j : Fin 6}, i < j → r i < r j := fun h => hr.mono h
  have h0p : r 0 < p := (m (by decide)).trans hp
  have h6 : ¬ cup (r 3) (r 4) u := fun hc => by
    have c3 := Ch.three B.rule (hr.mem 0) (hr.mem 1) (hr.mem 2) (m (by decide)) (m (by decide)) (hr.turn 0 1 2 (by decide) (by decide))
    have c4 := c3.extend B.rule (hr.mem 3) (m (by decide)) (hr.turn 1 2 3 (by decide) (by decide))
    have c5 := c4.extend B.rule (hr.mem 4) (m (by decide)) (hr.turn 2 3 4 (by decide) (by decide))
    have c6 := (c5.extend B.rule hu (hp.trans hpu) hc).toCc
    exact h5 _ (hr.mem 0) h0p h1 ((sg_iff h0p hpu).1 (paths_chord B V.memp c6 h0p hpu))
  have h7 := rkE_mono B.rule (hr.mem 4) hu hp hpu (h5 _ (hr.mem 4) hp h2)
  have h8 := rkE_step B.rule (hr.mem 3) (hr.mem 4) hu (m (by decide)) (hp.trans hpu) h6
  have := B.caps (r 3) (r 4)
  omega

/-- "Reflect at x to obtain W(b,c)≤2 when I(x,e),I(x,b)≤2." -/
theorem pre' (V : Span cup Q S x p) (B : Ban cup Q) {r : Fin 6 → P} (hr : Six cup Q r) (hx : x < r 1) (h1 : ¬ 3 ≤ rk cup Q x (r 5))
    (h2 : ¬ 3 ≤ rk cup Q x (r 1)) : ¬ 3 ≤ rkE cup Q (r 1) (r 2) := by
  have e0 : Fin.rev (0 : Fin 6) = 5 := rfl
  have e3 : Fin.rev (3 : Fin 6) = 2 := rfl
  have e4 : Fin.rev (4 : Fin 6) = 1 := rfl
  have key := V.dual.pre (P := Pᵒᵈ) B.dual hr.dual
  simp only [e0, e3, e4] at key
  exact key hx h1 h2

/-- "Reflect at x": `u<b` are second vertices, `u` ends a five-cap, `I(x,u) ≤ 2`. -/
theorem pen' (V : Span cup Q S x p) (B : Ban cup Q) {b c a u : P} (hb : 4 ≤ rkO cup Q b c) (hu : 4 ≤ rk (neg cup) Q a u) (hub : u < b) (hxu : x < u)
    (h : ¬ 3 ≤ rk cup Q x u) : cup x u b := V.dual.pen (P := Pᵒᵈ) B.dual hb hu hub hxu h

/-- "Reflect at p" for bit 64. -/
theorem turn' (V : Span cup Q S x p) (B : Ban cup Q) {i j : P} (hj : j ∈ Q) (hi : IsEn cup Q i) (hjp : j < p) (hij : i < j)
    (h : ¬ 3 ≤ rkO cup Q j p) : cup i j p := V.dual.turn (P := Pᵒᵈ) B.dual hj hi hjp hij h

end Span

/-! ### Two six-cups that overlap -/

section Overlap

variable {D D' : Finset P} {a e l f : P}

/-- "If l<e<f then [a,l,e] and [l,e,f] are positive by the two chords. Hence I(a,l)+O(e,f)≤4." -/
theorem overlap_lt (B : Ban cup Q) (h : Arc cup Q D a e) (h' : Arc cup Q D' l f) (hle : l < e) (h1 : 1 ≤ rk cup Q a l) (h2 : 1 ≤ rkO cup Q e f) :
    rk cup Q a l + rkO cup Q e f ≤ 4 := by
  obtain ⟨ha, hl, hal⟩ := rk_mem h1
  obtain ⟨he, hf, hef⟩ := rkO_mem h2
  have g1 := rk_step B.rule ha hl he hal hle (h.chord B hl hal hle)
  have g2 := rkO_step B.rule hl he hf hle hef (h'.chord B he hle hef)
  have := B.cups l e
  omega

/-- "If f<e then l<f<e ... Thus I(a,l)+O(f,e)≤5." -/
theorem overlap_gt (B : Ban cup Q) (h : Arc cup Q D a e) (h' : Arc cup Q D' l f) (h1 : 1 ≤ rk cup Q a l) (h2 : 1 ≤ rkO cup Q f e) :
    rk cup Q a l + rkO cup Q f e ≤ 5 := by
  obtain ⟨ha, hl, hal⟩ := rk_mem h1
  obtain ⟨hf, he, hfe⟩ := rkO_mem h2
  have hlf := h'.lt
  have c1 := h.chord B hl hal (hlf.trans hfe)
  have c2 := h.chord B hf (hal.trans hlf) hfe
  by_cases hc : cup a l f
  · have g1 := rk_mono B.rule ha hf hal hlf hc
    have g2 := rk_step B.rule ha hf he (hal.trans hlf) hfe c2
    have := B.cups f e
    omega
  · have hc' : cup l f e := by
      by_contra hc'
      exact (B.rule a l f e hal hlf hfe).2.2.2.2.2.1 ⟨hc, c2, hc'⟩
    have g1 := rkO_mono B.rule hl he hlf hfe hc'
    have g2 := rk_step B.rule ha hl he hal (hlf.trans hfe) c1
    have := B.cups l e
    omega

end Overlap

/-! ### High first pairs -/

/-- `D(a,b) = 4` for the first edge of a six-cup: "exactly when h(a)=3". -/
theorem high_of_rk (B : Ban cup Q) {a b : P} (ha : IsSt cup Q a) (h : 4 ≤ rk (neg cup) Q a b) : (lab cup Q a).1 = 3 := by
  have h1 := (cell_one (by norm_num)).1 (young_drop_cap (e := 3) (by norm_num) h)
  have := ha.hgt_le B
  change hgt cup Q a = 3
  omega

/-- "Such a high second b cannot be any start, since it ends a five-cap." -/
theorem high_ne (B : Ban cup Q) {a b l : P} (hl : IsSt cup Q l) (h : 4 ≤ rk (neg cup) Q a b) : b ≠ l := by
  rintro rfl
  have := hl.rk_le B (i := a)
  omega

/-- "If b is high and b<u and u,c′ starts a five-cup, then [b,u,c′] must be negative or b would start a six-cup." -/
theorem high_turn (B : Ban cup Q) {a b u c : P} (h : 4 ≤ rk (neg cup) Q a b) (hu : 4 ≤ rkO cup Q u c) (hbu : b < u) : ¬ cup b u c := by
  intro hc
  obtain ⟨huQ, hcQ, huc⟩ := rkO_mem (cup := cup) (Q := Q) (x := u) (y := c) (by omega)
  have hb := (rk_mem (c := neg cup) (Q := Q) (x := a) (y := b) (by omega)).2.1
  have := rkO_step B.rule hb huQ hcQ hbu huc hc
  exact high_ne B ⟨u, by omega⟩ h rfl

end Heptagon.Cover21.Base
