/-
Copyright (c) 2026 Wilhelm Klopp. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AI systems (Claude, by Anthropic), directed by Wilhelm Klopp
-/
module

public import Heptagon.ThreeViews.Side

/-!
# Two views from the same corner: the common prefix, the shortest split

After "Three projections of a set without convex heptagons, and ES(7) at most 67" (hexagonmath.org/2612.07769).

`TwoViews.swap`: the exchange of the two views. `prefixHit`: all points of the common beginning are hits in both views. `split`: the main argument at the
corner with the shortest common prefix, up to the change of order (`Rotation`).
-/

@[expose] public section

open Finset

namespace Heptagon.ThreeViews

open Cover22 FourCap

/-! ### The reversed numbering -/

section Reverse
variable {n : ℕ} {cup cup' : Fin n → Fin n → Fin n → Prop}

theorem rule_rev (h : ∀ i j k, cup' i j k ↔ cup k.rev j.rev i.rev) (hr : FourPointRule cup) : FourPointRule cup' := by
  intro a b c d hab hbc hcd
  obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8⟩ :=
    hr d.rev c.rev b.rev a.rev (Fin.rev_lt_rev.2 hcd) (Fin.rev_lt_rev.2 hbc) (Fin.rev_lt_rev.2 hab)
  simp only [h]
  exact ⟨fun h => g7 ⟨h.2.2, h.2.1, h.1⟩, fun h => g8 ⟨h.2.2, h.2.1, h.1⟩,
    fun h => g5 ⟨h.2.2, h.2.1, h.1⟩, fun h => g6 ⟨h.2.2, h.2.1, h.1⟩,
    fun h => g3 ⟨h.2.2, h.2.1, h.1⟩, fun h => g4 ⟨h.2.2, h.2.1, h.1⟩,
    fun h => g1 ⟨h.2.2, h.2.1, h.1⟩, fun h => g2 ⟨h.2.2, h.2.1, h.1⟩⟩

/-- The mirror image of a set of numbers. -/
def mir (D : Finset (Fin n)) : Finset (Fin n) := D.map Fin.revPerm.toEmbedding

theorem mem_mir {D : Finset (Fin n)} {i : Fin n} : i ∈ mir D ↔ i.rev ∈ D := by
  rw [mir, mem_map_equiv, Fin.revPerm_symm, Fin.revPerm_apply]

theorem card_mir {D : Finset (Fin n)} : #(mir D) = #D := card_map _

theorem isCup_mir (h : ∀ i j k, cup' i j k ↔ cup k.rev j.rev i.rev) {D : Finset (Fin n)} (hD : IsCup cup' D) : IsCup cup (mir D) := by
  intro a ha b hb d hd hab hbd
  have := (h _ _ _).1 (hD d.rev (mem_mir.1 hd) b.rev (mem_mir.1 hb) a.rev (mem_mir.1 ha) (Fin.rev_lt_rev.2 hbd) (Fin.rev_lt_rev.2 hab))
  rwa [Fin.rev_rev, Fin.rev_rev, Fin.rev_rev] at this

variable [∀ i j k, Decidable (cup i j k)] [∀ i j k, Decidable (cup' i j k)]

theorem start_mir (h : ∀ i j k, cup' i j k ↔ cup k.rev j.rev i.rev) {x : Fin n} (hx : x ∈ starts (six cup')) :
    x.rev ∈ ends (six cup) := by
  obtain ⟨D, hD, hxD, hle⟩ := mem_starts.1 hx
  obtain ⟨h1, h2⟩ := mem_six.1 hD
  refine mem_ends.2 ⟨mir D, mem_six.2 ⟨isCup_mir h h1, card_mir.trans h2⟩, mem_mir.2 (by rwa [Fin.rev_rev]), fun d hd => ?_⟩
  exact Fin.le_rev_iff.2 (hle _ (mem_mir.1 hd))

theorem end_mir (h : ∀ i j k, cup' i j k ↔ cup k.rev j.rev i.rev) {x : Fin n} (hx : x ∈ ends (six cup')) :
    x.rev ∈ starts (six cup) := by
  obtain ⟨D, hD, hxD, hle⟩ := mem_ends.1 hx
  obtain ⟨h1, h2⟩ := mem_six.1 hD
  refine mem_starts.2 ⟨mir D, mem_six.2 ⟨isCup_mir h h1, card_mir.trans h2⟩, mem_mir.2 (by rwa [Fin.rev_rev]), fun d hd => ?_⟩
  exact Fin.rev_le_iff.2 (hle _ (mem_mir.1 hd))

/-- Fixed hits of the reversed numbering. -/
theorem hit_rev {c : ℕ} (h : ∀ i j k, cup' i j k ↔ cup k.rev j.rev i.rev) (hr : FourPointRule cup) {i : Fin n}
    (hi : Hit c cup' i) : Hit c cup i.rev := by
  intro M hM
  refine mem_mir.1 (hi (mir M) ⟨fun D hD => ?_, card_mir.trans hM.card, fun x hx => mem_mir.2 (hM.zeros ?_)⟩)
  · obtain ⟨h1, h2⟩ := mem_six.1 hD
    obtain ⟨v, hv, hvM⟩ := hM.covers (mir D) (isCup_mir h h1) (card_mir.trans h2)
    exact ⟨v.rev, mem_mir.1 hv, mem_mir.2 (by rwa [Fin.rev_rev])⟩
  · have hr' := rule_rev h hr
    rcases mem_zeros.1 hx with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · refine mem_zeros.2 (Or.inr ⟨start_mir h h1, (low_iff_sec (P := (Fin n)ᵒᵈ) (cup := rev cup) hr.dual).1 ?_⟩)
      have h3 : Low cup' x := (low_iff_sec hr').2 h2
      have key : ∀ a b : Fin n, b < a → x.rev < b → ¬ cup x.rev b a := fun a b hab hbx hc =>
        h3 (Fin.rev a) (Fin.rev b) (Fin.rev_lt_rev.2 hab) (Fin.rev_lt_iff.1 hbx) ((h _ _ _).2 (by rwa [Fin.rev_rev, Fin.rev_rev]))
      exact fun a b hab hbx hc => key a b hab hbx hc
    · refine mem_zeros.2 (Or.inl ⟨end_mir h h1, (low_iff_sec hr).1 ?_⟩)
      intro a b hab hbx hc
      have h3 : Low (P := (Fin n)ᵒᵈ) (rev cup') x := (low_iff_sec (P := (Fin n)ᵒᵈ) (cup := rev cup') hr'.dual).2 h2
      refine h3 (Fin.rev a) (Fin.rev b) (show @LT.lt (Fin n) _ (Fin.rev b) (Fin.rev a) from Fin.rev_lt_rev.2 hab)
        (show @LT.lt (Fin n) _ x (Fin.rev b) from Fin.lt_rev_iff.1 hbx) ((h _ _ _).2 ?_)
      show cup (Fin.rev (Fin.rev a)) (Fin.rev (Fin.rev b)) (Fin.rev x)
      rw [Fin.rev_rev, Fin.rev_rev]
      exact hc

end Reverse

/-! ### Two views -/

section
variable {N : Type}

/-- The opposite signs of names. -/
def opp (pos : N → N → N → Prop) : N → N → N → Prop := fun x y z => pos z y x

instance (pos : N → N → N → Prop) [h : ∀ x y z, Decidable (pos x y z)] : ∀ x y z, Decidable (opp pos x y z) := fun x y z => h z y x

variable {pos : N → N → N → Prop} {c : ℕ} {p q : Fin (64 + c) → N} {A C : N}

theorem TwoViews.neC (T : TwoViews pos p q c A C) (i : Fin (64 + c)) : q i ≠ C := (T.range₂ _).1 ⟨i, rfl⟩

theorem TwoViews.neA (T : TwoViews pos p q c A C) (i : Fin (64 + c)) : p i ≠ A := (T.range₁ _).1 ⟨i, rfl⟩

/-- The exchange of the two views. -/
theorem TwoViews.swap (T : TwoViews pos p q c A C) : TwoViews (opp pos) q p c C A where
  rot := fun x y z h1 h2 h3 => by
    show pos z y x ↔ pos x z y
    rw [T.rot z y x h2.symm h1.symm h3.symm, T.rot y x z h1.symm h3 h2]
  swap' := fun x y z h1 h2 h3 => T.swap' z y x h2.symm h1.symm h3.symm
  view₁ := T.view₂
  view₂ := T.view₁
  inj₁ := T.inj₂
  inj₂ := T.inj₁
  range₁ := T.range₂
  range₂ := T.range₁
  order₁ := fun i j hij => (T.swap' C (q i) (q j) (T.neC i).symm (T.inj₂.ne hij.ne) (T.neC j).symm).1 (T.order₂ i j hij)
  order₂ := fun i j hij => by
    by_contra h
    exact T.order₁ i j hij ((T.swap' A (p i) (p j) (T.neA i).symm (T.inj₁.ne hij.ne) (T.neA j).symm).2 h)
  first := fun i j hi hj => (T.first j i hj hi).symm
  last₁ := T.last₂
  last₂ := T.last₁

/-- on the common beginning the two views have opposite signs -/
theorem TwoViews.opposite (T : TwoViews pos p q c A C) {a b d : Fin (64 + c)} (hab : a < b) (hbd : b < d) (ha : p a = q a)
    (hb : p b = q b) (hd : p d = q d) : cup₁ pos p a b d ↔ ¬ cup₂ pos q a b d := by
  show pos (p a) (p b) (p d) ↔ ¬ pos (q d) (q b) (q a)
  rw [← ha, ← hb, ← hd]
  exact T.swap' _ _ _ (T.inj₁.ne hab.ne) (T.inj₁.ne hbd.ne) (T.inj₁.ne (hab.trans hbd).ne)

/-- No common point with two points before it is low in both views. -/
theorem TwoViews.not_low (T : TwoViews pos p q c A C) {i : Fin (64 + c)} (h2 : 2 ≤ i.val) (hi : ∀ j ≤ i, p j = q j)
    (h₁ : Low (cup₁ pos p) i) (h₂ : Low (cup₂ pos q) i) : False := by
  have ha : (⟨0, by omega⟩ : Fin (64 + c)) < ⟨1, by omega⟩ := Fin.mk_lt_mk.2 (by norm_num)
  have hb : (⟨1, by omega⟩ : Fin (64 + c)) < i := Fin.lt_def.2 h2
  exact h₁ _ _ ha hb ((T.opposite ha hb (hi _ (ha.trans hb).le) (hi _ hb.le) (hi _ le_rfl)).2 (h₂ _ _ ha hb))

variable [∀ x y z, Decidable (pos x y z)]

theorem First.val_ge {n : ℕ} {cup : Fin n → Fin n → Fin n → Prop} [∀ a b d, Decidable (cup a b d)] {k : Fin n}
    (h : First c cup k) : 4 ≤ k.val := by
  have h1 := h.four_le
  have h2 : univ.filter (· < k) = Iio k := by ext; simp
  rwa [h2, Fin.card_Iio] at h1

/-- The last point of a view is a hit. -/
theorem last_hit {n : ℕ} {cup : Fin n → Fin n → Fin n → Prop} [∀ a b d, Decidable (cup a b d)] (h : View c cup) (hF : Family c)
    {t : Fin n} (ht : t.val + 1 = n) : t ∈ zeros cup := by
  obtain ⟨l, hl⟩ := h.dual.exists_first hF
  refine (Iff.of_eq (congrArg (fun A : Finset (Fin n) => t ∈ A) zeros_dual)).1 (hl.bot_mem h.amb.dual (b := t) fun y => ?_)
  show @LE.le (Fin n) _ y t
  exact Fin.le_def.2 (by have := (OrderDual.ofDual y).isLt; exact Nat.le_of_lt_succ (by omega))

/-- The common beginning ends before the first keeper of either view. Here the first keeper `k₁` of the first view is met first. -/
theorem TwoViews.not_first (T : TwoViews pos p q c A C) (hF : Family c) {k₁ k₂ : Fin (64 + c)} (h₁ : First c (cup₁ pos p) k₁)
    (h₂ : First c (cup₂ pos q) k₂) (hk : k₁ ≤ k₂) (hp : ∀ j ≤ k₁, p j = q j) : False := by
  have h4 := h₁.val_ge
  rcases hk.eq_or_lt with rfl | hk
  · exact T.not_low (by omega) hp h₁.low h₂.low
  -- the predecessor `x` of `k₁`
  obtain ⟨x, hxv⟩ : ∃ x : Fin (64 + c), x.val + 1 = k₁.val := ⟨⟨k₁.val - 1, by omega⟩, by simp only; omega⟩
  have hx : x < k₁ := Fin.lt_def.2 (by omega)
  obtain ⟨M, hM⟩ := T.view₂.exists_minCover hF
  obtain ⟨D, hD, hxD, hpr⟩ := T.view₂.exists_private hM (h₂.hit x (hx.trans hk) M hM)
  have hge : ∀ d ∈ D, d ≠ x → k₂ ≤ d := fun d hd hne => not_lt.1 fun h => hne (hpr d hd (h₂.hit d h M hM))
  obtain ⟨s, e, hA, _, _⟩ := sixCups_six.exists_start hD
  obtain rfl : s = x := by
    by_contra hne
    exact absurd (hA.start_le x hxD) (not_le.2 ((hx.trans hk).trans_le (hge s hA.mem_start hne)))
  have hke : k₂ ≤ e := hge e hA.mem_end hA.lt.ne'
  have heM : e ∉ M := fun h => hA.lt.ne' (hpr e hA.mem_end h)
  -- the end e is not the last point A of the view, because A is in the cover
  have heA : q e ≠ A := fun h => by
    have hl := T.last₂ ⟨64 + c - 1, by omega⟩ (by simp only; omega)
    have he : e = ⟨64 + c - 1, by omega⟩ := T.inj₂ (h.trans hl.symm)
    exact heM (hM.zeros (last_hit T.view₂ hF (by rw [he]; simp only; omega)))
  obtain ⟨e', he'⟩ := (T.range₁ (q e)).2 heA
  have hke' : k₁ < e' := by
    by_contra hn
    rw [not_lt] at hn
    have h5 : e' = e := T.inj₂ ((hp e' hn).symm.trans he')
    exact absurd (hk.trans_le hke) (not_lt.2 (h5 ▸ hn))
  have c1 : pos (p s) (p k₁) (p e') := h₁.turn s e' hx hke' fun y hy => Fin.le_def.2 (by have := Fin.lt_def.1 hy; omega)
  have c2 : pos (q e) (q k₁) (q s) := hA.chord T.view₂.amb.ban (mem_univ k₁) hx (hk.trans_le hke)
  rw [he', hp s hx.le, hp k₁ le_rfl] at c1
  exact (T.swap' _ _ _ (T.inj₂.ne hx.ne) (T.inj₂.ne (hk.trans_le hke).ne) (T.inj₂.ne hA.lt.ne)).1 c1 c2

theorem TwoViews.lt_first (T : TwoViews pos p q c A C) (hF : Family c) {k₁ k₂ : Fin (64 + c)} (h₁ : First c (cup₁ pos p) k₁)
    (h₂ : First c (cup₂ pos q) k₂) {i : Fin (64 + c)} (hp : ∀ j ≤ i, p j = q j) : i < k₁ ∧ i < k₂ := by
  rcases le_total k₁ k₂ with h | h
  · have h3 : i < k₁ := not_le.1 fun hk => T.not_first hF h₁ h₂ h fun j hj => hp j (hj.trans hk)
    exact ⟨h3, h3.trans_le h⟩
  · have h3 : i < k₂ := not_le.1 fun hk => T.swap.not_first hF (k₁ := k₂) (k₂ := k₁) h₂ h₁ h fun j hj => (hp j (hj.trans hk)).symm
    exact ⟨h3.trans_le h, h3⟩

end

/-- All points of the common beginning are hits in both views. -/
theorem prefixHit {c : ℕ} (hF : Family c) : PrefixHit c := by
  intro N pos _ p q A C T i hp
  obtain ⟨k₁, h₁⟩ := T.view₁.exists_first hF
  obtain ⟨k₂, h₂⟩ := T.view₂.exists_first hF
  obtain ⟨h3, h4⟩ := T.lt_first hF h₁ h₂ hp
  exact ⟨h₁.hit i h3, h₂.hit i h4⟩

/-! ### The shortest split -/

section
variable {N : Type} {pos : N → N → N → Prop} {c : ℕ} {p q : Fin (64 + c) → N} {A C : N}

/-- The points of the first view behind the prefix, other than `V` and the last one, come after `V` in the second view. -/
theorem TwoViews.behind (T : TwoViews pos p q c A C) {U V i : Fin (64 + c)} (hp : ∀ j < U, p j = q j) (hV : p V = q U)
    (hi : U ≤ i) (hiV : i ≠ V) (hiC : ∃ t, i < t) : ∃ z, q z = p i ∧ U < z := by
  have h1 : p i ≠ C := fun h => by
    obtain ⟨t, ht⟩ := hiC
    have hl := T.last₁ ⟨64 + c - 1, by omega⟩ (by simp only; omega)
    have he : i = ⟨64 + c - 1, by omega⟩ := T.inj₁ (h.trans hl.symm)
    have h2 := Fin.lt_def.1 ht
    have h3 := t.isLt
    rw [he] at h2
    simp only at h2
    omega
  obtain ⟨z, hz⟩ := (T.range₂ (p i)).2 h1
  refine ⟨z, hz, ?_⟩
  rcases lt_trichotomy z U with h | h | h
  · have h2 : z = i := T.inj₁ ((hp z h).trans hz)
    exact absurd (h2 ▸ h) (not_lt.2 hi)
  · rw [h] at hz
    exact absurd (T.inj₁ (hz.symm.trans hV.symm)) hiV
  · exact h

variable [∀ x y z, Decidable (pos x y z)]

theorem TwoViews.side (T : TwoViews pos p q c A C) (hF : Family c) {U V k l : Fin (64 + c)} (hp : ∀ j < U, p j = q j)
    (hne : p U ≠ q U) (hV : p V = q U) (h₁ : First c (cup₁ pos p) k)
    (hl : First (P := (Fin (64 + c))ᵒᵈ) c (rev (cup₁ pos p)) l) (hUk : U ≤ k)
    (hE : ∀ i : Fin (64 + c), i.val < U.val → Hit c (cup₁ pos p) i.rev) : Side c (cup₁ pos p) U V k l := by
  have hUV : U < V := by
    rcases lt_trichotomy U V with h | h | h
    · exact h
    · subst h
      exact absurd hV hne
    · exact absurd (T.inj₂ ((hp V h).symm.trans hV)) h.ne
  have hlast : ¬ V.val + 1 = 64 + c := fun h => T.neC U (hV.symm.trans (T.last₁ V h))
  have hVlt := V.isLt
  let t : Fin (64 + c) := ⟨64 + c - 1, by omega⟩
  have htC : p t = C := T.last₁ t (by simp only [t]; omega)
  have hVt : V < t := Fin.lt_def.2 (by simp only [t]; omega)
  have ht : ∀ y, y ≤ t := fun y => Fin.le_def.2 (by have := y.isLt; simp only [t]; omega)
  refine ⟨T.view₁, h₁, hl, hUk, hUV, ⟨t, hVt⟩, ?_, ?_⟩
  · -- without the common beginning, `V` is a vertex of the upper hull and not one of its ends
    have e1 : ∀ i, U ≤ i → i < V → ¬ cup₁ pos p i V t := fun i hi hiV => by
      obtain ⟨z, hz, hUz⟩ := T.behind hp hV hi hiV.ne ⟨V, hiV⟩
      have h3 := T.order₂ U z hUz
      rw [hz, ← hV, ← htC] at h3
      exact (T.swap' _ _ _ (T.inj₁.ne hVt.ne') (T.inj₁.ne hiV.ne') (T.inj₁.ne (hiV.trans hVt).ne')).1 h3
    intro i j hi hiV hVj
    rcases (ht j).eq_or_lt with rfl | hjt
    · exact e1 i hi hiV
    obtain ⟨z, hz, hUz⟩ := T.behind hp hV (hUV.trans hVj).le hVj.ne' ⟨t, hjt⟩
    have h3 := T.order₂ U z hUz
    rw [hz, ← hV, ← htC, T.rot _ _ _ (T.inj₁.ne hVt.ne') (T.inj₁.ne hVj.ne) (T.inj₁.ne hjt.ne')] at h3
    exact fun h4 => (T.view₁.amb.rule i V j t hiV hVj hjt).2.2.1 ⟨h4, e1 i hi hiV, h3⟩
  · obtain ⟨M, hM⟩ := T.view₁.exists_minCover hF
    have hlM : l ∉ M := hl.keep M hM.dual
    have h5 : l.val + U.val < 64 + c := by
      by_contra h5
      have hlt := l.isLt
      have h6 := hE (Fin.rev l) (by rw [Fin.val_rev]; omega) M hM
      rw [Fin.rev_rev] at h6
      exact hlM h6
    have h6 : univ.filter (· < U) = Iio U := by ext; simp
    have h7 : univ.filter (l < ·) = Ioi l := by ext; simp
    rw [h6, h7, Fin.card_Iio, Fin.card_Ioi]
    omega

/-- neither of the two points after the common beginning is a keeper, one direction: if `V` is the first keeper of the second view, then `U` is the first keeper of the first view,
and the last common point is low there. -/
theorem TwoViews.back (T : TwoViews pos p q c A C) (hc : 1 ≤ c) (hF : Family c) (hT : TwoSided) {U V k l k₂ x : Fin (64 + c)}
    (hp : ∀ j < U, p j = q j) (hV : p V = q U) (S : Side c (cup₁ pos p) U V k l) (h₂ : First c (cup₂ pos q) k₂)
    (hx : x.val + 1 = U.val) (h : U = k₂) : U = k ∧ Low (cup₁ pos p) x := by
  subst h
  obtain ⟨M, hM⟩ := T.view₁.exists_minCover hF
  have hxU : x < U := Fin.lt_def.2 (by omega)
  have hpred : ∀ y < U, y ≤ x := fun y hy => Fin.le_def.2 (by have := Fin.lt_def.1 hy; omega)
  refine S.back hc hT hM hxU hpred fun z hVz hz hcz => ?_
  obtain ⟨w, hw, hUw⟩ := T.behind hp hV (S.UV.trans hVz).le hVz.ne' hz
  have h3 : pos (q w) (q U) (q x) := h₂.turn x w hxU hUw hpred
  rw [hw, ← hV, ← hp x hxU] at h3
  exact (T.swap' _ _ _ (T.inj₁.ne (hxU.trans S.UV).ne) (T.inj₁.ne hVz.ne) (T.inj₁.ne ((hxU.trans S.UV).trans hVz).ne)).1 hcz h3

end

/-- **The main argument at the corner with the shortest common prefix**, up to the change of order. -/
theorem split {c : ℕ} (hc : 1 ≤ c) (hF : Family c) (hT : TwoSided) (hO : OneSided) (hR : Rotation c) : Split c := by
  intro N pos _ p q A C m T hm hE₁ hE₂
  obtain ⟨hp', U, hUm, hne⟩ := hm
  have hp : ∀ j < U, p j = q j := fun j hj => hp' j (by have := Fin.lt_def.1 hj; omega)
  obtain ⟨k₁, h₁⟩ := T.view₁.exists_first hF
  obtain ⟨k₂, h₂⟩ := T.view₂.exists_first hF
  obtain ⟨l₁, hl₁⟩ := T.view₁.dual.exists_first hF
  obtain ⟨l₂, hl₂⟩ := T.view₂.dual.exists_first hF
  obtain ⟨M₁, hM₁⟩ := T.view₁.exists_minCover hF
  obtain ⟨M₂, hM₂⟩ := T.view₂.exists_minCover hF
  -- the prefix ends before the first keepers
  have hUk₁ : U ≤ k₁ := not_lt.1 fun h => lt_irrefl _ (T.lt_first hF h₁ h₂ (i := k₁) fun j hj => hp j (hj.trans_lt h)).1
  have hUk₂ : U ≤ k₂ := not_lt.1 fun h => lt_irrefl _ (T.lt_first hF h₁ h₂ (i := k₂) fun j hj => hp j (hj.trans_lt h)).2
  -- the next points are interior
  have hUlast : ¬ U.val + 1 = 64 + c := fun h => by
    have h3 : k₁ = U := le_antisymm (Fin.le_def.2 (by have := k₁.isLt; omega)) hUk₁
    exact h₁.keep M₁ hM₁ (hM₁.zeros (last_hit T.view₁ hF (by rw [h3]; exact h)))
  have hUlt := U.isLt
  obtain ⟨V₁, hV₁⟩ := (T.range₁ (q U)).2 fun h => by
    have h3 : U = ⟨64 + c - 1, by omega⟩ := T.inj₂ (h.trans (T.last₂ ⟨64 + c - 1, by omega⟩ (by simp only; omega)).symm)
    exact hUlast (by rw [h3]; simp only; omega)
  obtain ⟨V₂, hV₂⟩ := (T.range₂ (p U)).2 fun h => by
    have h3 : U = ⟨64 + c - 1, by omega⟩ := T.inj₁ (h.trans (T.last₁ ⟨64 + c - 1, by omega⟩ (by simp only; omega)).symm)
    exact hUlast (by rw [h3]; simp only; omega)
  have S₁ : Side c (cup₁ pos p) U V₁ k₁ l₁ := T.side hF hp hne hV₁ h₁ hl₁ hUk₁ fun i hi =>
    hit_rev (cup := cup₁ pos p) (cup' := cup₂ pos (p ∘ Fin.rev)) (fun _ _ _ => Iff.rfl) T.view₁.amb.rule (hE₁ i (by omega))
  have S₂ : Side c (cup₂ pos q) U V₂ k₂ l₂ := T.swap.side hF (fun j hj => (hp j hj).symm) hne.symm hV₂ h₂ hl₂ hUk₂ fun i hi =>
    hit_rev (cup := cup₂ pos q) (cup' := cup₁ pos (q ∘ Fin.rev)) (fun _ _ _ => Iff.rfl) T.view₂.amb.rule (hE₂ i (by omega))
  -- the last common point
  have hU0 : U.val ≠ 0 := fun h => hne (T.first U U h h)
  obtain ⟨x, hx⟩ : ∃ x : Fin (64 + c), x.val + 1 = U.val := ⟨⟨U.val - 1, by omega⟩, by simp only; omega⟩
  have b₁ : U = k₂ → U = k₁ ∧ Low (cup₁ pos p) x := T.back hc hF hT hp hV₁ S₁ h₂ hx
  have b₂ : U = k₁ → U = k₂ ∧ Low (cup₂ pos q) x := T.swap.back hc hF hT (fun j hj => (hp j hj).symm) hV₂ S₂ h₁ hx
  have hno : ¬ (U = k₁ ∧ U = k₂) := fun ⟨e1, e2⟩ => by
    have h4 := h₁.val_ge
    rw [← e1] at h4
    exact T.not_low (i := x) (by omega) (fun j hj => hp j (Fin.lt_def.2 (by have := Fin.le_def.1 hj; omega))) (b₁ e2).2 (b₂ e1).2
  have hU₁ : U ≠ k₁ := fun e => hno ⟨e, (b₂ e).1⟩
  have hU₂ : U ≠ k₂ := fun e => hno ⟨(b₁ e).1, e⟩
  -- in both views the point after the common beginning is the start with label 30
  obtain ⟨L₁, hlows⟩ := (S₁.start_or hc hT hM₁).resolve_left hU₁
  obtain ⟨L₂, _⟩ := (S₂.start_or hc hT hM₂).resolve_left hU₂
  have low₁ : Low (cup₁ pos p) U := low_of_lab T.view₁.amb.rule (by rw [L₁])
  have low₂ : Low (cup₂ pos q) U := low_of_lab T.view₂.amb.rule (by rw [L₂])
  -- the common beginning has no 4-cup and no 4-cap, so at most 6 points (Erdős and Szekeres)
  have h6 : #(univ.filter (· < U)) ≤ 6 := by
    refine (card_le_of_noCup_noCap T.view₁.amb.rule 2 2 _ (fun B hB hcup => ?_) fun B hB hcap => ?_).trans (by decide)
    · refine no_four_cap T.view₂.amb.rule low₂ (congrArg Prod.fst L₂) (fun b hb => (mem_filter.1 (hB hb)).2) ?_
      intro a ha b hb d hd hab hbd
      exact (T.opposite hab hbd (hp a (mem_filter.1 (hB ha)).2) (hp b (mem_filter.1 (hB hb)).2) (hp d (mem_filter.1 (hB hd)).2)).1
        ((hcup a ha b hb d hd hab hbd).2 rfl)
    · refine no_four_cap T.view₁.amb.rule low₁ (congrArg Prod.fst L₁) (fun b hb => (mem_filter.1 (hB hb)).2) ?_
      intro a ha b hb d hd hab hbd h
      exact Bool.false_ne_true ((hcap a ha b hb d hd hab hbd).1 h)
  -- all triples that end at V are positive in the first view
  have hpos : ∀ i j, i < j → j < V₁ → cup₁ pos p i j V₁ := fun i j hij hjV => by
    rcases lt_or_ge j U with hj | hj
    · have h7 : ¬ pos (q U) (q j) (q i) := low₂ i j hij hj
      rw [← hV₁, ← hp j hj, ← hp i (hij.trans hj)] at h7
      exact (T.swap' _ _ _ (T.inj₁.ne hij.ne) (T.inj₁.ne hjV.ne) (T.inj₁.ne (hij.trans hjV).ne)).2 h7
    · exact S₁.triples hc hT hO hM₁ hU₁ h6 hij hjV hj
  exact hR (Fin (64 + c)) (cup₁ pos p) U V₁ T.view₁.amb (fun B hB => T.view₁.le_cover (covers_iff.2 hB)) S₁.UV hpos S₁.up
    (fun D hD h7 h8 => S₁.mem_V hc hT hM₁ (mem_six.1 hD).1 (mem_six.1 hD).2 h7 h8) L₁ hlows

end Heptagon.ThreeViews
