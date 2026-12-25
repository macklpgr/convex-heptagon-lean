/-
Copyright (c) 2026 Wilhelm Klopp. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AI systems (Claude, by Anthropic), directed by Wilhelm Klopp
-/
module

public import Heptagon.Cover21.Interface

/-!
# A minimal family

After "Twenty-one points meet every six-cup, and ES(7) at most 66" (hexagonmath.org/2612.07818); sections 1, 2 and 6 of check/proof.md, and check/details/two.md.

* `Flows`: the selections that the slope network of section 3 supplies, as one hypothesis (proved in Select.lean).
* `Min cup Q F`: an inclusion-minimal family that cannot be met by `N + 1` points. `Min.hits`: "the members of F using a label in P need at least
  |P|+1 points". `Min.stuck`: "every label occurs on at least two different points in its role".
* `isolate`: a corner with nothing strictly to its left isolates one cup ("By minimality it is the whole family").
* `arcs_disjoint`, `chain`: two cups with equal start labels and equal end labels have disjoint open intervals; if such a family cannot be met by
  `m` points, it has `m + 1` separated members. (The text uses a forest and König's theorem; here one point at a time is removed at the first end.)
* `mid`: the calculation at the beginning of section 5.
-/

@[expose] public section

open Finset

namespace Heptagon.Cover21

open FourCap Cover22

/-! ### What the slope network supplies -/

section
variable {P : Type*} [LinearOrder P] (cup : P → P → P → Prop) [∀ a b c, Decidable (cup a b c)] (Q : Finset P)

/-- `T` meets every member of `F`. -/
def Met (T : Finset P) (F : Finset (Finset P)) : Prop := ∀ D ∈ F, ∃ v ∈ D, v ∈ T

/-- To meet a part of the family that uses `k` labels, at least `k` points are needed. -/
structure Hits (F : Finset (Finset P)) : Prop where
  six : SixCups cup Q F
  all : ∀ T, Met T F → num cup Q F + 2 ≤ #T
  start : ∀ S ⊆ (starts F).image (lab cup Q), S.Nonempty → ∀ T : Finset P,
    (∀ D ∈ F, (∃ x ∈ D, (∀ d ∈ D, x ≤ d) ∧ lab cup Q x ∈ S) → ∃ v ∈ D, v ∈ T) → #S + 1 ≤ #T
  last : ∀ S ⊆ (ends F).image (labR cup Q), S.Nonempty → ∀ T : Finset P,
    (∀ D ∈ F, (∃ x ∈ D, (∀ d ∈ D, d ≤ x) ∧ labR cup Q x ∈ S) → ∃ v ∈ D, v ∈ T) → #S + 1 ≤ #T
end

/-- The selections of section 3 (`plain`, `full`), of section 7 (`two`: "prescribe x and y as well as p, repeating L(y),R(p)") and of
check/details/three.md (`quota`). -/
structure Flows : Prop where
  plain : ∀ (P : Type) [LinearOrder P] [Fintype P] (cup : P → P → P → Prop) [∀ a b c, Decidable (cup a b c)] (Q : Finset P)
    (F : Finset (Finset P)), Ambient cup Q → SixCups cup Q F → ∀ k, (∀ T, Met T F → k ≤ #T) →
      ∃ r : Fin k → Fin 6 → P, Sel cup Q F r
  full : ∀ (P : Type) [LinearOrder P] [Fintype P] (cup : P → P → P → Prop) [∀ a b c, Decidable (cup a b c)] (Q : Finset P)
    (F : Finset (Finset P)), Ambient cup Q → Hits cup Q F → ∀ x ∈ starts F, ∀ p ∈ ends F,
      ∃ r : Fin (num cup Q F + 2) → Fin 6 → P, Sel cup Q F r ∧ (∃ j, r j 0 = x) ∧ (∃ j, r j 5 = p) ∧
        sLabs cup Q r = (starts F).image (lab cup Q) ∧ eLabs cup Q r = (ends F).image (labR cup Q) ∧
        (∃ j, r j 0 ≠ x ∧ lab cup Q (r j 0) = lab cup Q x) ∧ ∃ j, r j 5 ≠ p ∧ labR cup Q (r j 5) = labR cup Q p
  two : ∀ (P : Type) [LinearOrder P] [Fintype P] (cup : P → P → P → Prop) [∀ a b c, Decidable (cup a b c)] (Q : Finset P)
    (F : Finset (Finset P)), Ambient cup Q → Hits cup Q F → ∀ D₀ ∈ F, ∀ x ∈ D₀, (∀ d ∈ D₀, x ≤ d) → (∀ D ∈ F, D ≠ D₀ → Disjoint D D₀) →
      ∀ y ∈ starts F, y ≠ x → ∀ p ∈ ends F,
      ∃ r : Fin (num cup Q F + 2) → Fin 6 → P, Sel cup Q F r ∧ (∃ j, r j 0 = x) ∧ (∃ j, r j 0 = y) ∧ (∃ j, r j 5 = p) ∧
        sLabs cup Q r = (starts F).image (lab cup Q) ∧ eLabs cup Q r = (ends F).image (labR cup Q) ∧
        (∃ j, r j 0 ≠ y ∧ lab cup Q (r j 0) = lab cup Q y) ∧ ∃ j, r j 5 ≠ p ∧ labR cup Q (r j 5) = labR cup Q p
  quota : ∀ (P : Type) [LinearOrder P] [Fintype P] (cup : P → P → P → Prop) [∀ a b c, Decidable (cup a b c)] (Q : Finset P)
    (F : Finset (Finset P)), Ambient cup Q → SixCups cup Q F → ∀ (α β : ℕ × ℕ), α ≠ β →
      (∀ e ∈ ends F, labR cup Q e = α ∨ labR cup Q e = β) → ∀ qa qb : ℕ,
      (∀ T : Finset P, (∀ D ∈ F, (∃ x ∈ D, (∀ d ∈ D, d ≤ x) ∧ labR cup Q x = α) → ∃ v ∈ D, v ∈ T) → qa ≤ #T) →
      (∀ T : Finset P, (∀ D ∈ F, (∃ x ∈ D, (∀ d ∈ D, d ≤ x) ∧ labR cup Q x = β) → ∃ v ∈ D, v ∈ T) → qb ≤ #T) →
      (∀ T, Met T F → qa + qb ≤ #T) →
      ∃ r : Fin (qa + qb) → Fin 6 → P, Sel cup Q F r ∧ #(univ.filter fun j => labR cup Q (r j 5) = α) = qa ∧
        #(univ.filter fun j => labR cup Q (r j 5) = β) = qb

variable {P : Type*} [LinearOrder P] {cup : P → P → P → Prop} {Q : Finset P} {F G X : Finset (Finset P)}

/-! ### Members and paths -/

theorem six_card {r : Fin 6 → P} (h : StrictMono r) : #(univ.image r) = 6 := by
  rw [card_image_of_injective _ h.injective, card_univ, Fintype.card_fin]

/-- The points of a member in order. -/
theorem exists_six (h6 : SixCups cup Q X) {D : Finset P} (hD : D ∈ X) : ∃ r, SixIn cup X r ∧ univ.image r = D := by
  obtain ⟨r, hr, hrD⟩ := Side.exists_sixIn h6 hD
  refine ⟨r, hr, eq_of_subset_of_card_le (fun y hy => ?_) ?_⟩
  · obtain ⟨i, _, rfl⟩ := mem_image.1 hy
    exact hrD i
  · rw [six_card hr.mono, (h6 D hD).2.2]

theorem le_of_six {r : Fin 6 → P} (h : StrictMono r) (i : Fin 6) : r 0 ≤ r i ∧ r i ≤ r 5 :=
  ⟨h.monotone (Fin.zero_le i), h.monotone (Fin.le_last i)⟩

theorem _root_.Heptagon.Cover22.SixIn.arc {r : Fin 6 → P} (h : SixIn cup X r) (hQ : pts X ⊆ Q) : Arc cup Q (univ.image r) (r 0) (r 5) :=
  Side.arc_of_fin h.mono h.isCup fun i => hQ (h.live i)

theorem image_eq_of_sub (h6 : SixCups cup Q X) {D : Finset P} (hD : D ∈ X) {A : Fin 6 → P} (h : ∀ d ∈ D, ∃ i, A i = d) :
    D = univ.image A := by
  refine eq_of_subset_of_card_le (fun d hd => ?_) ?_
  · obtain ⟨i, hi⟩ := h d hd
    exact mem_image.2 ⟨i, mem_univ _, hi⟩
  · rw [(h6 D hD).2.2]
    exact card_image_le.trans (by simp)

/-! ### Two cups with the same labels -/

section Arcs
variable [∀ a b c, Decidable (cup a b c)]

/-- "Two arcs s→e, t→f with s<t, e≠f have disjoint open intervals." -/
theorem arcs_disjoint (B : Ban cup Q) {D D' : Finset P} {s e t f : P} (h : Arc cup Q D s e) (h' : Arc cup Q D' t f)
    (hs : lab cup Q s = lab cup Q t) (he : labR cup Q e = labR cup Q f) (hst : s < t) (hef : e ≠ f) : e ≤ t := by
  by_contra hte
  rw [not_le] at hte
  have sQ := h.subset h.mem_start
  have eQ := h.subset h.mem_end
  have tQ := h'.subset h'.mem_start
  have fQ := h'.subset h'.mem_end
  have h3 := three_le_rk_of_lab B.rule sQ tQ hst hs
  have c1 := h.chord B tQ hst hte
  rcases lt_or_gt_of_ne hef with hef | hef
  · have o3 := three_le_rkO_of_labR B.rule eQ fQ hef he
    have c2 := h'.chord B eQ hte hef
    have g1 := rk_step B.rule sQ tQ eQ hst hte c1
    have g2 := rkO_step B.rule tQ eQ fQ hte hef c2
    have := B.cups t e
    omega
  · have o3 := three_le_rkO_of_labR B.rule fQ eQ hef he.symm
    exact B.no_missed sQ tQ fQ eQ hst h'.lt.le hef c1 (h.chord B fQ (hst.trans h'.lt) hef) h3 o3

/-- "The triangle a,b,c has [a,b,c] positive by the chord a,c. Now I(a,b)≥3 and O(b,c)≥3 join to make a seven-cup." -/
theorem no_triangle (B : Ban cup Q) {D D' : Finset P} {s e f : P} (h : Arc cup Q D s f) (h' : Arc cup Q D' e f) (hse : s < e)
    (hs : lab cup Q s = lab cup Q e) (he : labR cup Q e = labR cup Q f) : False := by
  have sQ := h.subset h.mem_start
  have eQ := h'.subset h'.mem_start
  have fQ := h'.subset h'.mem_end
  have h3 := three_le_rk_of_lab B.rule sQ eQ hse hs
  have o3 := three_le_rkO_of_labR B.rule eQ fQ h'.lt he
  have g1 := rk_step B.rule sQ eQ fQ hse h'.lt (h.chord B eQ hse h'.lt)
  have := B.cups e f
  omega

/-- "Four necessary hits would imply four ordered, disjoint six-cups": `m + 1` separated members if `m` points do not meet the family. -/
theorem chain (B : Ban cup Q) (m : ℕ) : ∀ X : Finset (Finset P), SixCups cup Q X →
    (∀ x ∈ starts X, ∀ y ∈ starts X, lab cup Q x = lab cup Q y) → (∀ x ∈ ends X, ∀ y ∈ ends X, labR cup Q x = labR cup Q y) →
    ¬ Cov X m → ∃ r : ℕ → Fin 6 → P, (∀ i ≤ m, SixIn cup X (r i)) ∧ ∀ i j, i < j → j ≤ m → r i 5 < r j 0 := by
  induction m with
  | zero =>
    intro X h6 _ _ hc
    have hne : X.Nonempty := by
      by_contra h
      rw [not_nonempty_iff_eq_empty] at h
      exact hc (h ▸ cov_empty 0)
    obtain ⟨D, hD⟩ := hne
    obtain ⟨r, hr, _⟩ := exists_six h6 hD
    exact ⟨fun _ => r, fun _ _ => hr, fun i j h1 h2 => by omega⟩
  | succ m ih =>
    intro X h6 hS hE hc
    have hQ := Side.pts_sub h6
    have hne : X.Nonempty := by
      by_contra h
      rw [not_nonempty_iff_eq_empty] at h
      exact hc (h ▸ cov_empty _)
    obtain ⟨D₀, hD₀⟩ := hne
    obtain ⟨r₀, hr₀, _⟩ := exists_six h6 hD₀
    obtain ⟨e, he, hemin⟩ := exists_first ⟨r₀ 5, hr₀.last⟩
    obtain ⟨a, ha, rfl⟩ := Side.exists_sixIn_end h6 he
    have hA := ha.arc hQ
    -- the point that is removed: the end, or the start of the first cup
    have key : ∃ v, ∀ D ∈ del X v, ∀ d ∈ D, a 5 < d := by
      by_cases h : (∃ b, SixIn cup X b ∧ b 5 = a 5 ∧ b 0 ≠ a 0) ∨ a 5 ∈ starts X
      · refine ⟨a 5, fun D hD d hd => ?_⟩
        obtain ⟨hDX, hn⟩ := mem_del.1 hD
        obtain ⟨c, hc, rfl⟩ := exists_six h6 hDX
        have hC := hc.arc hQ
        have hcn : ∀ i, c i ≠ a 5 := fun i e => hn (e ▸ mem_image_of_mem _ (mem_univ i))
        have h1 : a 5 < c 5 := lt_of_le_of_ne (hemin _ hc.last) (hcn 5).symm
        suffices a 5 < c 0 from this.trans_le (hC.start_le d hd)
        by_contra h2
        have h2 := lt_of_le_of_ne (not_lt.1 h2) (hcn 0)
        have sl := hS _ ha.start _ hc.start
        have el := hE _ ha.last _ hc.last
        rcases lt_trichotomy (a 0) (c 0) with h3 | h3 | h3
        · exact absurd (arcs_disjoint B hA hC sl el h3 h1.ne) (not_le.2 h2)
        · rcases h with ⟨b, hb, hb5, hb0⟩ | h
          · have hBarc := hb.arc hQ
            have hlt : b 0 < a 5 := by rw [← hb5]; exact hb.mono (by decide)
            rcases lt_or_gt_of_ne hb0 with h4 | h4
            · have h5 := arcs_disjoint B hBarc hC (hS _ hb.start _ hc.start) (hE _ hb.last _ hc.last) (h3 ▸ h4) (by rw [hb5]; exact h1.ne)
              rw [hb5, ← h3] at h5
              exact absurd hA.lt (not_lt.2 h5)
            · have h5 := arcs_disjoint B hC hBarc (hS _ hc.start _ hb.start) (hE _ hc.last _ hb.last) (h3 ▸ h4) (by rw [hb5]; exact h1.ne')
              exact absurd (h1.trans_le h5) (not_lt.2 hlt.le)
          · obtain ⟨b, hb, hb0⟩ := Side.exists_sixIn_start h6 h
            have hBarc := hb.arc hQ
            have hlt : c 0 < b 0 := by rw [hb0]; exact h2
            by_cases h5 : c 5 = b 5
            · rw [← h5] at hBarc
              refine no_triangle B hC hBarc hlt (hS _ hc.start _ hb.start) ?_
              rw [hb0]
              exact el
            · have h6 := arcs_disjoint B hC hBarc (hS _ hc.start _ hb.start) (hE _ hc.last _ hb.last) hlt h5
              rw [hb0] at h6
              exact absurd h1 (not_lt.2 h6)
        · have h4 := arcs_disjoint B hC hA sl.symm el.symm h3 h1.ne'
          exact absurd (h1.trans_le h4) (not_lt.2 hA.lt.le)
      · rw [not_or, not_exists] at h
        obtain ⟨h7, h8⟩ := h
        refine ⟨a 0, fun D hD d hd => ?_⟩
        obtain ⟨hDX, hn⟩ := mem_del.1 hD
        obtain ⟨c, hc, rfl⟩ := exists_six h6 hDX
        have hC := hc.arc hQ
        have hcn : ∀ i, c i ≠ a 0 := fun i e => hn (e ▸ mem_image_of_mem _ (mem_univ i))
        have h1 : a 5 < c 5 := lt_of_le_of_ne (hemin _ hc.last) fun e => h7 c ⟨hc, e.symm, hcn 0⟩
        suffices a 5 < c 0 from this.trans_le (hC.start_le d hd)
        refine lt_of_le_of_ne ?_ fun e => h8 (e ▸ hc.start)
        have sl := hS _ ha.start _ hc.start
        have el := hE _ ha.last _ hc.last
        rcases lt_or_gt_of_ne (hcn 0) with h3 | h3
        · have h4 := arcs_disjoint B hC hA sl.symm el.symm h3 h1.ne'
          exact absurd (h1.trans_le h4) (not_lt.2 hA.lt.le)
        · exact arcs_disjoint B hA hC sl el h3 h1.ne
    obtain ⟨v, hv⟩ := key
    obtain ⟨r, h1, h2⟩ := ih (del X v) (h6.mono del_subset) (fun x hx y hy => hS x (starts_mono del_subset hx) y (starts_mono del_subset hy))
      (fun x hx y hy => hE x (ends_mono del_subset hx) y (ends_mono del_subset hy)) fun h => hc h.of_del
    refine ⟨fun i => if i = 0 then a else r (i - 1), fun i hi => ?_, fun i j hij hj => ?_⟩
    · by_cases h0 : i = 0
      · simp only [h0, ite_true]; exact ha
      · simp only [h0, ite_false]; exact (h1 (i - 1) (by omega)).mono_fam del_subset
    · have hj0 : j ≠ 0 := by omega
      by_cases h0 : i = 0
      · simp only [h0, hj0, ite_true, ite_false]
        obtain ⟨D, hD, hd⟩ := mem_pts.1 ((h1 (j - 1) (by omega)).live 0)
        exact hv D hD _ hd
      · simp only [h0, hj0, ite_false]
        exact h2 _ _ (by omega) (by omega)

/-- "For any interior live names a,b with I(x,a)≥3 and O(b,p)≥3 we have x<b<a<p and these four form a cup." -/
theorem mid (B : Ban cup Q) {u p t e : P} (hu : u ∈ Q) (hp : p ∈ Q) (ht : t ∈ Q) (he : e ∈ Q) (ut : u < t) (tp : t < p) (ue : u < e)
    (ep : e < p) (ct : cup u t p) (ce : cup u e p) (h1 : 3 ≤ rk cup Q u t) (h2 : 3 ≤ rkO cup Q e p) :
    e < t ∧ cup u e t ∧ cup e t p := by
  have het : e < t := not_le.1 fun hle => B.no_missed hu ht he hp ut hle ep ct ce h1 h2
  refine ⟨het, ?_, ?_⟩
  · by_contra h
    have g1 := rk_mono' B.rule hu he ue het h
    have g2 := rk_step B.rule hu he hp ue ep ce
    have := B.cups e p
    omega
  · by_contra h
    have g1 := rkO_mono' B.rule ht hp het tp h
    have g2 := rkO_step B.rule hu ht hp ut tp ct
    have := B.cups u t
    omega

/-- "When a is a start and b an end, nonextension on their six-cups gives D(b,a),W(b,a)≥2. The cup turns give I(b,a),O(b,a)≥2. Thus
A(a),B(b)≥2." -/
theorem mid_sec (B : Ban cup Q) {u p t e : P} (hu : u ∈ Q) (hp : p ∈ Q) (hst : IsSt cup Q t) (hen : IsEn cup Q e) (ut : u < t) (tp : t < p)
    (ue : u < e) (ep : e < p) (ct : cup u t p) (ce : cup u e p) (h1 : 3 ≤ rk cup Q u t) (h2 : 3 ≤ rkO cup Q e p) :
    2 ≤ (lab cup Q t).2 ∧ 2 ≤ (labR cup Q e).2 := by
  have ht := hst.mem
  have he := hen.mem
  obtain ⟨het, c1, c2⟩ := mid B hu hp ht he ut tp ue ep ct ce h1 h2
  constructor
  · have g1 := rk_step B.rule hu he ht ue het c1
    have g2 := one_le_rk (c := cup) hu he ue
    exact (hen.two_le B ht het).trans (le_sec (c := cup) he (by omega))
  · have g1 := rkO_step B.rule he ht hp het tp c2
    have g2 := one_le_rkO (cup := cup) ht hp tp
    exact (hst.two_le B he het).trans (le_sec (P := Pᵒᵈ) (c := rev cup) (x := e) (z := t) ht (show 2 ≤ rkO cup Q e t by omega))

/-- "More generally this follows whenever L(y)≤L(x) coordinatewise. Reflect." -/
theorem three_le_rkO (hr : FourPointRule cup) {e p : P} (he : e ∈ Q) (hp : p ∈ Q) (hep : e < p) (h1 : (labR cup Q e).1 ≤ (labR cup Q p).1)
    (h2 : (labR cup Q e).2 ≤ (labR cup Q p).2) : 3 ≤ rkO cup Q e p :=
  three_le_rk (P := Pᵒᵈ) (c := rev cup) (rev_rule hr) hp he hep h1 h2

theorem _root_.Heptagon.Cover22.SixIn.isSt {r : Fin 6 → P} (h : SixIn cup X r) (hQ : pts X ⊆ Q) : IsSt cup Q (r 0) := (h.arc hQ).isSt

theorem _root_.Heptagon.Cover22.SixIn.isEn {r : Fin 6 → P} (h : SixIn cup X r) (hQ : pts X ⊆ Q) : IsEn cup Q (r 5) := (h.arc hQ).isEn

theorem isSt_of_starts (h6 : SixCups cup Q X) {x : P} (hx : x ∈ starts X) : IsSt cup Q x := by
  obtain ⟨_, _, _, _, hA⟩ := h6.arc_of_start hx
  exact hA.isSt

theorem isEn_of_ends (h6 : SixCups cup Q X) {x : P} (hx : x ∈ ends X) : IsEn cup Q x := by
  obtain ⟨_, _, _, _, hA⟩ := h6.arc_of_end hx
  exact hA.isEn

end Arcs

/-! ### The minimal family -/

section Minimal
variable [∀ a b c, Decidable (cup a b c)]

variable (cup Q) in
/-- "Take an inclusion-minimal counterexample F in Q." -/
structure Min (F : Finset (Finset P)) : Prop where
  six : SixCups cup Q F
  bad : ¬ Cov F (num cup Q F + 1)
  small : ∀ G ⊂ F, Cov G (num cup Q G + 1)

theorem exists_min (F : Finset (Finset P)) : SixCups cup Q F → ¬ Cov F (num cup Q F + 1) → ∃ G, Min cup Q G := by
  induction F using Finset.strongInduction with
  | H F ih =>
    intro h6 hc
    by_cases h : ∀ G ⊂ F, Cov G (num cup Q G + 1)
    · exact ⟨F, h6, hc, h⟩
    · push Not at h
      obtain ⟨G, hG, h1⟩ := h
      exact ih G hG (h6.mono hG.subset) h1

omit [LinearOrder P] [∀ a b c, Decidable (cup a b c)] in
theorem cov_iff {t : ℕ} : Cov F t ↔ ∃ T : Finset P, #T ≤ t ∧ Met T F := Iff.rfl

omit [LinearOrder P] [∀ a b c, Decidable (cup a b c)] in
theorem not_cov {t : ℕ} (h : ¬ Cov F t) (T : Finset P) (hT : Met T F) : t + 1 ≤ #T := by
  by_contra h1
  exact h ⟨T, by omega, hT⟩

theorem cov_num_dual : Cov (P := Pᵒᵈ) F (num (P := Pᵒᵈ) (rev cup) Q F + 1) ↔ Cov F (num cup Q F + 1) :=
  Iff.of_eq (congrArg (fun n => Cov F (n + 1)) num_dual)

theorem Min.dual (h : Min cup Q F) : Min (P := Pᵒᵈ) (rev cup) Q F where
  six := SixCups.dual h.six
  bad := fun h1 => h.bad ((cov_num_dual (P := P) (cup := cup) (Q := Q) (F := F)).1 h1)
  small := fun G hG => (cov_num_dual (P := P) (cup := cup) (Q := Q) (F := G)).2 (h.small G hG)

theorem Min.nonempty (h : Min cup Q F) : F.Nonempty := by
  by_contra h1
  rw [not_nonempty_iff_eq_empty] at h1
  exact h.bad (h1 ▸ cov_empty _)

theorem Min.hits_start (h : Min cup Q F) : ∀ S ⊆ (starts F).image (lab cup Q), S.Nonempty → ∀ T : Finset P,
    (∀ D ∈ F, (∃ x ∈ D, (∀ d ∈ D, x ≤ d) ∧ lab cup Q x ∈ S) → ∃ v ∈ D, v ∈ T) → #S + 1 ≤ #T := by
  intro S hS hne T hT
  by_contra hlt
  let G := F.filter fun D => ¬ ∃ x ∈ D, (∀ d ∈ D, x ≤ d) ∧ lab cup Q x ∈ S
  have hGF : G ⊆ F := filter_subset _ _
  obtain ⟨l, hl⟩ := hne
  obtain ⟨x, hx, rfl⟩ := mem_image.1 (hS hl)
  obtain ⟨D, hD, hxD, hmin⟩ := mem_starts.1 hx
  have hss : G ⊂ F := (ssubset_iff_of_subset hGF).2 ⟨D, hD, fun h1 => (mem_filter.1 h1).2 ⟨x, hxD, hmin, hl⟩⟩
  have h1 : (starts G).image (lab cup Q) ⊆ (starts F).image (lab cup Q) \ S := by
    intro t ht
    obtain ⟨y, hy, rfl⟩ := mem_image.1 ht
    refine mem_sdiff.2 ⟨mem_image_of_mem _ (starts_mono hGF hy), fun h2 => ?_⟩
    obtain ⟨E, hE, hyE, hy'⟩ := mem_starts.1 hy
    exact (mem_filter.1 hE).2 ⟨y, hyE, hy', h2⟩
  have h2 := card_le_card h1
  rw [card_sdiff_of_subset hS] at h2
  have h3 := card_le_card hS
  have h4 := card_le_card (image_subset_image (f := labR cup Q) (ends_mono hGF))
  have h5 : num cup Q G + #S ≤ num cup Q F := by
    unfold num numLabels
    omega
  obtain ⟨T', h6, h7⟩ := h.small G hss
  refine h.bad ⟨T ∪ T', (card_union_le _ _).trans (by omega), fun E hE => ?_⟩
  by_cases h8 : ∃ x ∈ E, (∀ d ∈ E, x ≤ d) ∧ lab cup Q x ∈ S
  · obtain ⟨v, hv, hvT⟩ := hT E hE h8
    exact ⟨v, hv, mem_union_left _ hvT⟩
  · obtain ⟨v, hv, hvT⟩ := h7 E (mem_filter.2 ⟨hE, h8⟩)
    exact ⟨v, hv, mem_union_right _ hvT⟩

theorem Min.hits_end (h : Min cup Q F) : ∀ S ⊆ (ends F).image (labR cup Q), S.Nonempty → ∀ T : Finset P,
    (∀ D ∈ F, (∃ x ∈ D, (∀ d ∈ D, d ≤ x) ∧ labR cup Q x ∈ S) → ∃ v ∈ D, v ∈ T) → #S + 1 ≤ #T := by
  intro S hS hne T hT
  refine Min.hits_start (P := Pᵒᵈ) h.dual S (fun l hl => ?_) hne T hT
  obtain ⟨x, hx, rfl⟩ := mem_image.1 (hS hl)
  exact mem_image.2 ⟨x, (mem_starts_dual (P := P)).2 hx, rfl⟩

/-- "In detail, deleting one cup leaves at most N+1 necessary hits ... For any nonempty proper subset P of the N labels, the members of F using a
label in P need at least |P|+1 points." -/
theorem Min.hits (h : Min cup Q F) : Hits cup Q F := ⟨h.six, fun T hT => not_cov h.bad T hT, h.hits_start, h.hits_end⟩

/-- "In particular every label occurs on at least two different points in its role." -/
theorem Min.stuck (h : Min cup Q F) : Stuck cup Q F := by
  refine ⟨h.nonempty, fun x hx => ?_, fun p hp => ?_⟩
  · by_contra h1
    have := h.hits_start {lab cup Q x} (singleton_subset_iff.2 (mem_image_of_mem _ hx)) (singleton_nonempty _) {x} fun D hD ⟨y, hy, hm, hl⟩ => by
      refine ⟨y, hy, mem_singleton.2 (by_contra fun hne => h1 ⟨y, mem_starts.2 ⟨D, hD, hy, hm⟩, hne, mem_singleton.1 hl⟩)⟩
    simp at this
  · by_contra h1
    have := h.hits_end {labR cup Q p} (singleton_subset_iff.2 (mem_image_of_mem _ hp)) (singleton_nonempty _) {p} fun D hD ⟨y, hy, hm, hl⟩ => by
      refine ⟨y, hy, mem_singleton.2 (by_contra fun hne => h1 ⟨y, mem_ends.2 ⟨D, hD, hy, hm⟩, hne, mem_singleton.1 hl⟩)⟩
    simp at this

theorem posS_of_stuck (B : Ban cup Q) (h6 : SixCups cup Q F) (h : Stuck cup Q F) : ∀ x ∈ starts F, 1 ≤ (lab cup Q x).2 :=
  fun _ hx => one_le_sec_of_stuck B h6 h hx

theorem posE_of_stuck (B : Ban cup Q) (h6 : SixCups cup Q F) (h : Stuck cup Q F) : ∀ x ∈ ends F, 1 ≤ (labR cup Q x).2 :=
  fun x hx => one_le_sec_of_stuck (P := Pᵒᵈ) B.dual (SixCups.dual h6) (Stuck.dual h) (x := x) ((mem_starts_dual (P := P)).2 hx)

end Minimal

/-! ### A corner that isolates one cup -/

section Isolate

/-- "Keep one such cup and every strictly right cup. Deletion of H shows the latter need at least τ−1 hits. The kept cup is disjoint from them, so this
smaller family still needs τ ... By minimality it is the whole family." -/
theorem isolate (B : Ban cup Q) (h6 : SixCups cup Q X) {t : ℕ} (bad : ¬ Cov X (t + 1)) (crit : ∀ G ⊂ X, Cov G (t + 1)) {V : P}
    (hc : ∀ d ∈ pts X, ∀ e ∈ pts X, d < V → V < e → ¬ cup d V e) (hV : V ∈ pts X) (hl : ∃ v ∈ pts X, v < V) (hempty : left X V = ∅) :
    ∃ A, SixIn cup X A ∧ A 5 = V ∧ univ.image A ∈ X ∧ (∀ D ∈ X, (∀ d ∈ D, ∃ i, A i = d) ∨ ∀ d ∈ D, V < d) ∧ ¬ Cov (right X V) t := by
  have hside : ∀ D ∈ X, V ∈ D ∨ ∀ d ∈ D, V < d := fun D hD => by
    by_cases h : V ∈ D
    · exact Or.inl h
    · rcases corner_sides B h6 hV hc D (mem_del.2 ⟨hD, h⟩) with h1 | h1
      · rw [hempty] at h1
        exact absurd h1 (notMem_empty _)
      · exact Or.inr (mem_right.1 h1).2
  obtain ⟨v, hv, hvV⟩ := hl
  obtain ⟨D, hD, hvD⟩ := mem_pts.1 hv
  have hVD : V ∈ D := (hside D hD).resolve_right fun h => lt_asymm hvV (h v hvD)
  have hle : ∀ d ∈ D, d ≤ V := by
    rcases corner_role h6 hc hD hVD with h1 | h1
    · exact h1.2
    · exact absurd hvV (h1.2 v hvD).not_gt
  obtain ⟨A, hA, rfl⟩ := exists_six h6 hD
  have h5 : A 5 = V := by
    obtain ⟨i, _, hi⟩ := mem_image.1 hVD
    exact le_antisymm (hle _ (mem_image_of_mem _ (mem_univ _))) (hi ▸ (le_of_six hA.mono i).2)
  have hR : ¬ Cov (right X V) t := by
    rintro ⟨T, h1, h2⟩
    refine bad ⟨insert V T, (card_insert_le _ _).trans (by omega), fun E hE => ?_⟩
    rcases hside E hE with h3 | h3
    · exact ⟨V, h3, mem_insert_self _ _⟩
    · obtain ⟨w, h4, h5⟩ := h2 E (mem_right.2 ⟨hE, h3⟩)
      exact ⟨w, h4, mem_insert_of_mem h5⟩
  have hsub : insert (univ.image A) (right X V) ⊆ X := insert_subset hD (filter_subset _ _)
  have heq : insert (univ.image A) (right X V) = X := by
    by_contra hne
    obtain ⟨T, h1, h2⟩ := crit _ (lt_of_le_of_ne hsub hne)
    obtain ⟨w, hw, hwT⟩ := h2 _ (mem_insert_self _ _)
    refine hR ⟨T.erase w, by rw [card_erase_of_mem hwT]; omega, fun E hE => ?_⟩
    obtain ⟨u, hu, huT⟩ := h2 E (mem_insert_of_mem hE)
    refine ⟨u, hu, mem_erase.2 ⟨fun e => ?_, huT⟩⟩
    exact absurd ((mem_right.1 hE).2 u hu) (not_lt.2 (e ▸ hle w hw))
  refine ⟨A, hA, h5, hD, fun E hE => ?_, hR⟩
  rw [← heq] at hE
  rcases mem_insert.1 hE with rfl | hE
  · refine Or.inl fun d hd => ?_
    obtain ⟨i, _, hi⟩ := mem_image.1 hd
    exact ⟨i, hi⟩
  · exact Or.inr (mem_right.1 hE).2

end Isolate

end Heptagon.Cover21
