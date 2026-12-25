/-
Copyright (c) 2026 Wilhelm Klopp. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AI systems (Claude, by Anthropic), directed by Wilhelm Klopp
-/
module

public import Heptagon.Cover21.Iso

/-!
# Two and three labels

After "Twenty-one points meet every six-cup, and ES(7) at most 66" (hexagonmath.org/2612.07818); check/details/two.md, check/details/three.md.

* `Ang.cons_disj`, `Sel.insert`: a path that lies on one side of every other path may be added ("Restoring the extra cup gives five paths with those same
  properties"; section 7: "In L, if absent, add it").
* `no_two_labels`: N = 2, from the row `ordered`.
* `Min.three`: N = 3 with one start label and two end labels, with an isolated cup on either side; from the rows `special3`.
-/

@[expose] public section

open Finset

namespace Heptagon.Cover21

open FourCap Cover22

section Insert

variable {P : Type*} [LinearOrder P] {cup : P → P → P → Prop} {Q : Finset P} {F : Finset (Finset P)} {k : ℕ} {r : Fin k → Fin 6 → P}
  {A : Fin 6 → P}

theorem Ang.cons_disj (h : Ang cup F r) (hA : SixIn cup F A) (hd : ∀ j i i', A i ≠ r j i') : Ang cup F (Fin.cons A r : Fin (k + 1) → Fin 6 → P) where
  six := Fin.cases hA h.six
  start_ne := by
    refine Fin.cases (Fin.cases (fun h => absurd rfl h) fun j _ => hd j 0 0) fun i => Fin.cases (fun _ => (hd i 0 0).symm) fun j hij => ?_
    exact h.start_ne i j fun e => hij (by rw [e])
  end_ne := by
    refine Fin.cases (Fin.cases (fun h => absurd rfl h) fun j _ => hd j 5 5) fun i => Fin.cases (fun _ => (hd i 5 5).symm) fun j hij => ?_
    exact h.end_ne i j fun e => hij (by rw [e])
  cross := by
    refine Fin.cases (Fin.cases (fun h => absurd rfl h) fun j _ a b c _ _ e => absurd e (hd j b b)) fun i =>
      Fin.cases (fun _ a b c _ _ e => absurd e (hd i b b).symm) fun j hij => ?_
    exact h.cross i j fun e => hij (by rw [e])

variable [∀ a b c, Decidable (cup a b c)]

/-- "It has no common points with any other selected path ... Then sort. The new isolated cup remains isolated." -/
theorem Sel.insert (h : Sel cup Q F r) (hA : SixIn cup F A) (hd : ∀ j, (∀ i i', r j i < A i') ∨ ∀ i i', A i' < r j i) :
    ∃ r' : Fin (k + 1) → Fin 6 → P, Sel cup Q F r' ∧ (∃ j, r' j = A) ∧ ∀ j, ∃ j', r' j' = r j := by
  have g := h.ang.cons_disj hA fun j i i' => (hd j).elim (fun h => (h i' i).ne') fun h => (h i' i).ne
  obtain ⟨ρ, hρ⟩ := g.exists_perm
  have get : ∀ x, ∃ j, (Fin.cons A r : Fin (k + 1) → Fin 6 → P) (ρ j) = (Fin.cons A r : Fin (k + 1) → Fin 6 → P) x := fun x =>
    ⟨ρ.symm x, by rw [ρ.apply_symm_apply]⟩
  refine ⟨fun j => (Fin.cons A r : Fin (k + 1) → Fin 6 → P) (ρ j), ⟨g.comp ρ.injective, hρ, fun i j => ?_, fun i j => ?_⟩, get 0,
    fun j => get j.succ⟩
  · generalize ρ i = i
    generalize ρ j = j
    revert i j
    refine Fin.cases (Fin.cases (fun _ _ h1 => absurd h1 (lt_irrefl _)) fun j _ _ h1 => ?_) fun i => Fin.cases (fun _ _ h1 => ?_) fun j => ?_
    · exact ((hd j).resolve_left fun h2 => lt_asymm h1 (h2 0 0)) 1 1
    · exact ((hd i).resolve_right fun h2 => lt_asymm h1 (h2 0 0)) 1 1
    · exact h.first_lt i j
  · generalize ρ i = i
    generalize ρ j = j
    revert i j
    refine Fin.cases (Fin.cases (fun _ _ h1 => absurd h1 (lt_irrefl _)) fun j _ _ h1 => ?_) fun i => Fin.cases (fun _ _ h1 => ?_) fun j => ?_
    · exact ((hd j).resolve_left fun h2 => lt_asymm h1 (h2 5 5)) 4 4
    · exact ((hd i).resolve_right fun h2 => lt_asymm h1 (h2 5 5)) 4 4
    · exact h.last_lt i j

end Insert

/-! ### One pair of labels -/

section Pair

variable {P : Type} [LinearOrder P] [Fintype P] {cup : P → P → P → Prop} [∀ a b c, Decidable (cup a b c)] {Q : Finset P} {F : Finset (Finset P)}

/-- **N = 2**: "Three points suffice to meet this entire family." -/
theorem no_two_labels (rows : Rows) (Am : Ambient cup Q) (h : Min cup Q F) (hS : #((starts F).image (lab cup Q)) ≤ 1)
    (hE : #((ends F).image (labR cup Q)) ≤ 1) : False := by
  have lS : ∀ x ∈ starts F, ∀ y ∈ starts F, lab cup Q x = lab cup Q y := fun x hx y hy =>
    card_le_one.1 hS _ (mem_image_of_mem _ hx) _ (mem_image_of_mem _ hy)
  have lE : ∀ x ∈ ends F, ∀ y ∈ ends F, labR cup Q x = labR cup Q y := fun x hx y hy =>
    card_le_one.1 hE _ (mem_image_of_mem _ hx) _ (mem_image_of_mem _ hy)
  obtain ⟨r, h1, h2⟩ := chain Am.ban 3 F h.six lS lE fun hc => h.bad (hc.mono (by
    have := two_le_num h.six h.nonempty
    omega))
  have hQ := Side.pts_sub h.six
  exact rows.pair P cup Q Am ⟨fun i => r i, fun i => (h1 i (by omega)).mono, fun i => (h1 i (by omega)).isCup,
    fun i j => hQ ((h1 i (by omega)).live j), fun i j hij => h2 i j hij (by omega), fun i j => lS _ (h1 i (by omega)).start _ (h1 j (by omega)).start,
    fun i j => lE _ (h1 i (by omega)).last _ (h1 j (by omega)).last⟩

end Pair

/-! ### Three labels -/

section LabelsOk

variable {P : Type*} [LinearOrder P] {cup : P → P → P → Prop} [∀ a b c, Decidable (cup a b c)] {Q : Finset P}

/-- "In a class needing three hits, neither label can be 21. Now e is before two later starts t<u. If R(e)=21, then W(e,t)≥2 forces O(e,t)=1. Thus [e,t,u]
is negative and W(t,u)≥2 gives W(e,t)≥3." -/
theorem label_ok (B : Ban cup Q) {e s t : P} (he : e ∈ Q) (hs : IsSt cup Q s) (ht : IsSt cup Q t) (hes : e < s) (hst : s < t) :
    labR cup Q e ≠ (1, 1) ∧ labR cup Q e ≠ (2, 1) := by
  have key : 2 ≤ (labR cup Q e).2 ∨ 3 ≤ (labR cup Q e).1 := by
    by_contra h
    have h1 := hs.two_le B he hes
    have h2 : ¬ 2 ≤ rkO cup Q e s := fun h2 => by
      have h3 : rkE cup Q e s ≤ (labR cup Q e).2 := le_sec (P := Pᵒᵈ) (c := rev cup) (x := e) (z := s) hs.mem h2
      omega
    have h3 : ¬ cup e s t := fun h3 => by
      have h4 := rkO_step B.rule he hs.mem ht.mem hes hst h3
      have h5 := one_le_rkO (cup := cup) hs.mem ht.mem hst
      omega
    have h4 := rkE_step B.rule he hs.mem ht.mem hes hst h3
    have h5 := ht.two_le B hs.mem hst
    have h6 : rkE cup Q e s ≤ (labR cup Q e).1 := le_hgt (P := Pᵒᵈ) (c := rev cup) (x := e) hs.mem
    omega
  constructor <;> intro h <;> rw [h] at key <;> exact absurd key (by decide)

theorem label_ok' (B : Ban cup Q) {t s e : P} (ht : t ∈ Q) (hs : IsEn cup Q s) (he : IsEn cup Q e) (hst : s < t) (hes : e < s) :
    lab cup Q t ≠ (1, 1) ∧ lab cup Q t ≠ (2, 1) :=
  label_ok (P := Pᵒᵈ) (cup := rev cup) B.dual ht hs he hst hes

variable {F : Finset (Finset P)}

/-- "In particular each class ..." The members with one end label. -/
def cls (cup : P → P → P → Prop) [∀ a b c, Decidable (cup a b c)] (Q : Finset P) (F : Finset (Finset P)) (α : ℕ × ℕ) : Finset (Finset P) :=
  F.filter fun D => ∃ x ∈ D, (∀ d ∈ D, d ≤ x) ∧ labR cup Q x = α

theorem mem_cls {α : ℕ × ℕ} {D : Finset P} : D ∈ cls cup Q F α ↔ D ∈ F ∧ ∃ x ∈ D, (∀ d ∈ D, d ≤ x) ∧ labR cup Q x = α := mem_filter

theorem cls_sub {α : ℕ × ℕ} : cls cup Q F α ⊆ F := filter_subset _ _

theorem ends_cls {α : ℕ × ℕ} {e : P} (h : e ∈ ends (cls cup Q F α)) : labR cup Q e = α := by
  obtain ⟨D, hD, h1, h2⟩ := mem_ends.1 h
  obtain ⟨_, x, hx, h3, h4⟩ := mem_cls.1 hD
  rw [← h4, le_antisymm (h3 e h1) (h2 x hx)]

end LabelsOk

section Three

variable {P : Type} [LinearOrder P] [Fintype P] {cup : P → P → P → Prop} [∀ a b c, Decidable (cup a b c)] {Q : Finset P} {F G : Finset (Finset P)}
  {H : P} {A : Fin 6 → P}

/-- What the rows `special3` say about the paths, without the position of the isolated cup. -/
structure ThreeSel (cup : P → P → P → Prop) [∀ a b c, Decidable (cup a b c)] (Q : Finset P) (F : Finset (Finset P)) (a : Fin 3 → Fin 6 → P)
    (b : Fin 2 → Fin 6 → P) : Prop where
  ang : Ang cup F (Fin.append a b)
  labS : ∀ j, lab cup Q (Fin.append a b j 0) = lab cup Q (a 0 0)
  labA : ∀ j, labR cup Q (a j 5) = labR cup Q (a 0 5)
  labB : ∀ j, labR cup Q (b j 5) = labR cup Q (b 0 5)
  labAB : labR cup Q (a 0 5) ≠ labR cup Q (b 0 5)
  ltA : ∀ i j, i < j → a i 0 < a j 0
  ltB : ∀ i j, i < j → b i 0 < b j 0
  start_ok : lab cup Q (a 0 0) ≠ (1, 1) ∧ lab cup Q (a 0 0) ≠ (2, 1)
  endA_ok : labR cup Q (a 0 5) ≠ (1, 1) ∧ labR cup Q (a 0 5) ≠ (2, 1)
  endB_ok : labR cup Q (b 0 5) ≠ (1, 1)

/-- The five paths: "The desired path counts are three and two. Subtract one in the class of the extra cup to obtain quotas on the strict family." `A` is the
isolated cup, `G` the strict family; `α` is the class that needs three hits. -/
theorem three_sel (fl : Flows) (Am : Ambient cup Q) (h : Min cup Q F) (lS : ∀ x ∈ starts F, ∀ y ∈ starts F, lab cup Q x = lab cup Q y)
    {α β : ℕ × ℕ} (hαβ : α ≠ β) (lE : ∀ x ∈ ends F, labR cup Q x = α ∨ labR cup Q x = β) (hβ : ∃ x ∈ ends F, labR cup Q x = β)
    (h3 : ¬ Cov (cls cup Q F α) 2) (hA : SixIn cup F A) (hGF : G ⊆ F) (hF : ∀ D ∈ F, D = univ.image A ∨ D ∈ G) (hG : ¬ Cov G 3)
    (hd : ∀ d ∈ pts G, ∀ i, A i ≠ d) :
    ∃ a b, ThreeSel cup Q F a b ∧ (∀ j, a j = A ∨ ∀ i, a j i ∈ pts G) ∧ (∀ j, b j = A ∨ ∀ i, b j i ∈ pts G) ∧ ((∃ j, a j = A) ∨ ∃ j, b j = A) := by
  have B := Am.ban
  have hQ := Side.pts_sub h.six
  have h6G := h.six.mono hGF
  -- the second class needs two hits
  have h2 : ¬ Cov (cls cup Q F β) 1 := by
    rintro ⟨T, t1, t2⟩
    obtain ⟨x, hx, hxβ⟩ := hβ
    have := h.hits_end {β} (singleton_subset_iff.2 (hxβ ▸ mem_image_of_mem _ hx)) (singleton_nonempty _) T fun D hD ⟨y, y1, y2, y3⟩ =>
      t2 D (mem_cls.2 ⟨hD, y, y1, y2, mem_singleton.1 y3⟩)
    rw [card_singleton] at this
    omega
  -- hits in the strict family
  have hits : ∀ {γ : ℕ × ℕ} {m : ℕ}, ¬ Cov (cls cup Q F γ) m → ∀ T : Finset P,
      (∀ D ∈ G, (∃ x ∈ D, (∀ d ∈ D, d ≤ x) ∧ labR cup Q x = γ) → ∃ v ∈ D, v ∈ T) → m + 1 ≤ #T + if labR cup Q (A 5) = γ then 1 else 0 := by
    intro γ m hc T hT
    by_contra hlt
    refine hc ⟨if labR cup Q (A 5) = γ then insert (A 5) T else T, ?_, fun D hD => ?_⟩
    · split_ifs at hlt ⊢
      · exact (card_insert_le _ _).trans (by omega)
      · omega
    · obtain ⟨hDF, hx⟩ := mem_cls.1 hD
      rcases hF D hDF with rfl | hDG
      · obtain ⟨x, x1, x2, x3⟩ := hx
        obtain ⟨i, _, rfl⟩ := mem_image.1 x1
        have e : A i = A 5 := le_antisymm (le_of_six hA.mono i).2 (x2 _ (mem_image_of_mem _ (mem_univ _)))
        rw [e] at x3
        rw [ite_eq_left x3]
        exact ⟨A 5, mem_image_of_mem _ (mem_univ _), mem_insert_self _ _⟩
      · obtain ⟨v, v1, v2⟩ := hT D hDG hx
        refine ⟨v, v1, ?_⟩
        split_ifs
        · exact mem_insert_of_mem v2
        · exact v2
  -- the selection on the strict family, with the isolated cup
  obtain ⟨R, hR, hRA, hR0, nα, nβ⟩ : ∃ R : Fin 5 → Fin 6 → P, Ang cup F R ∧ (∀ j, R j = A ∨ ∀ i, R j i ∈ pts G) ∧ (∃ j, R j = A) ∧
      #(univ.filter fun j => labR cup Q (R j 5) = α) = 3 ∧ #(univ.filter fun j => labR cup Q (R j 5) = β) = 2 := by
    have mk : ∀ r : Fin 4 → Fin 6 → P, Sel cup Q G r → Ang cup F (Fin.cons A r : Fin 5 → Fin 6 → P) ∧
        (∀ j, (Fin.cons A r : Fin 5 → Fin 6 → P) j = A ∨ ∀ i, (Fin.cons A r : Fin 5 → Fin 6 → P) j i ∈ pts G) ∧
        (∃ j, (Fin.cons A r : Fin 5 → Fin 6 → P) j = A) := fun r hr =>
      ⟨(hr.ang.mono hGF).cons_disj hA fun j i i' => hd _ ((hr.six j).live i') i, Fin.cases (Or.inl rfl) fun j => Or.inr (hr.six j).live, 0, rfl⟩
    have h4 : ∀ T, Met T G → 4 ≤ #T := fun T hT => not_cov hG T hT
    have lEG : ∀ e ∈ ends G, labR cup Q e = α ∨ labR cup Q e = β := fun e he => lE e (ends_mono hGF he)
    rcases lE _ hA.last with e | e
    · have e' : labR cup Q (A 5) ≠ β := fun h => hαβ (e.symm.trans h)
      obtain ⟨r, hr, n1, n2⟩ := fl.quota P cup Q G Am h6G α β hαβ lEG 2 2 (fun T hT => by
          have := hits h3 T hT
          rw [ite_eq_left e] at this
          omega) (fun T hT => by
          have := hits h2 T hT
          rw [ite_eq_right e'] at this
          omega) h4
      obtain ⟨g1, g2, g3⟩ := mk r hr
      refine ⟨_, g1, g2, g3, ?_, ?_⟩
      · rw [Fin.card_filter_univ_succ]
        simp only [Fin.cons_zero, Fin.cons_succ, e, ite_true]
        exact congrArg (· + 1) n1
      · rw [Fin.card_filter_univ_succ]
        simp only [Fin.cons_zero, Fin.cons_succ, e', ite_false]
        exact n2
    · have e' : labR cup Q (A 5) ≠ α := fun h => hαβ (h.symm.trans e)
      obtain ⟨r, hr, n1, n2⟩ := fl.quota P cup Q G Am h6G α β hαβ lEG 3 1 (fun T hT => by
          have := hits h3 T hT
          rw [ite_eq_right e'] at this
          omega) (fun T hT => by
          have := hits h2 T hT
          rw [ite_eq_left e] at this
          omega) h4
      obtain ⟨g1, g2, g3⟩ := mk r hr
      refine ⟨_, g1, g2, g3, ?_, ?_⟩
      · rw [Fin.card_filter_univ_succ]
        simp only [Fin.cons_zero, Fin.cons_succ, e', ite_false]
        exact n1
      · rw [Fin.card_filter_univ_succ]
        simp only [Fin.cons_zero, Fin.cons_succ, e, ite_true]
        exact congrArg (· + 1) n2
  -- the two classes, sorted by their starts
  obtain ⟨ρ, hρ⟩ := hR.exists_perm
  have cnt : ∀ {γ : ℕ × ℕ}, #(univ.filter fun j => labR cup Q (R (ρ j) 5) = γ) = #(univ.filter fun j => labR cup Q (R j 5) = γ) := fun {γ} =>
    card_bij (fun j _ => ρ j) (fun j hj => mem_filter.2 ⟨mem_univ _, (mem_filter.1 hj).2⟩) (fun _ _ _ _ h => ρ.injective h) fun j hj =>
      ⟨ρ.symm j, mem_filter.2 ⟨mem_univ _, by rw [ρ.apply_symm_apply]; exact (mem_filter.1 hj).2⟩, ρ.apply_symm_apply j⟩
  let Iα := univ.filter fun j => labR cup Q (R (ρ j) 5) = α
  let Iβ := univ.filter fun j => labR cup Q (R (ρ j) 5) = β
  have cα : #Iα = 3 := cnt.trans nα
  have cβ : #Iβ = 2 := cnt.trans nβ
  let fa := Iα.orderEmbOfFin cα
  let fb := Iβ.orderEmbOfFin cβ
  have mα : ∀ j, labR cup Q (R (ρ (fa j)) 5) = α := fun j => (mem_filter.1 (Iα.orderEmbOfFin_mem cα j)).2
  have mβ : ∀ j, labR cup Q (R (ρ (fb j)) 5) = β := fun j => (mem_filter.1 (Iβ.orderEmbOfFin_mem cβ j)).2
  have app : (Fin.append (fun j => R (ρ (fa j))) fun j => R (ρ (fb j)) : Fin (3 + 2) → Fin 6 → P) = fun j => R (ρ (Fin.append fa fb j)) := by
    funext j
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · rw [Fin.append_left, Fin.append_left]
    · rw [Fin.append_right, Fin.append_right]
  have inj : Function.Injective (Fin.append fa fb : Fin (3 + 2) → Fin 5) := by
    refine Fin.append_injective_iff.2 ⟨fa.injective, fb.injective, fun i j e => hαβ ?_⟩
    rw [← mα i, ← mβ j, e]
  -- the exclusions, from disjoint members of the two classes
  have sixα : ∀ {r}, SixIn cup (cls cup Q F α) r → SixIn cup F r := fun h => h.mono_fam cls_sub
  have sixβ : ∀ {r}, SixIn cup (cls cup Q F β) r → SixIn cup F r := fun h => h.mono_fam cls_sub
  obtain ⟨c, c1, c2⟩ := chain B 2 (cls cup Q F α) (h.six.mono cls_sub)
    (fun x hx y hy => lS x (starts_mono cls_sub hx) y (starts_mono cls_sub hy))
    (fun x hx y hy => (ends_cls hx).trans (ends_cls hy).symm) h3
  obtain ⟨c', c1', c2'⟩ := chain B 1 (cls cup Q F β) (h.six.mono cls_sub)
    (fun x hx y hy => lS x (starts_mono cls_sub hx) y (starts_mono cls_sub hy))
    (fun x hx y hy => (ends_cls hx).trans (ends_cls hy).symm) h2
  have lt05 : ∀ i ≤ 2, c i 0 < c i 5 := fun i hi => (c1 i hi).mono (by decide)
  have ok1 := label_ok B (hQ ((sixα (c1 0 (by omega))).live 5)) ((sixα (c1 1 (by omega))).isSt hQ) ((sixα (c1 2 le_rfl)).isSt hQ)
    (c2 0 1 (by omega) (by omega)) ((lt05 1 (by omega)).trans (c2 1 2 (by omega) le_rfl))
  have ok2 := label_ok' B (hQ ((sixα (c1 2 le_rfl)).live 0)) ((sixα (c1 1 (by omega))).isEn hQ) ((sixα (c1 0 (by omega))).isEn hQ)
    (c2 1 2 (by omega) le_rfl) ((c2 0 1 (by omega) (by omega)).trans (lt05 1 (by omega)))
  rw [ends_cls (c1 0 (by omega)).last] at ok1
  rw [lS _ (sixα (c1 2 le_rfl)).start _ (hR.six (ρ (fa 0))).start] at ok2
  have ok3 : β ≠ (1, 1) := by
    intro e
    have hst := (sixβ (c1' 1 le_rfl)).isSt hQ
    have he := hQ ((sixβ (c1' 0 (by omega))).live 5)
    have h5 := hst.two_le B he (c2' 0 1 (by omega) le_rfl)
    have h7 : rkE cup Q (c' 0 5) (c' 1 0) ≤ (labR cup Q (c' 0 5)).1 := le_hgt (P := Pᵒᵈ) (c := rev cup) (x := c' 0 5) hst.mem
    rw [ends_cls (c1' 0 (by omega)).last, e] at h7
    exact absurd (h5.trans h7) (by decide)
  refine ⟨fun j => R (ρ (fa j)), fun j => R (ρ (fb j)), ⟨?_, fun j => ?_, fun j => (mα j).trans (mα 0).symm, fun j => (mβ j).trans (mβ 0).symm, ?_,
    fun i j hij => hρ _ _ (fa.strictMono hij), fun i j hij => hρ _ _ (fb.strictMono hij), ok2, by rw [mα]; exact ok1, by rw [mβ]; exact ok3⟩,
    fun j => hRA _, fun j => hRA _, ?_⟩
  · rw [app]
    exact hR.comp (ρ.injective.comp inj)
  · rw [app]
    exact lS _ (hR.six _).start _ (hR.six _).start
  · rw [mα, mβ]
    exact hαβ
  · obtain ⟨j, hj⟩ := hR0
    have hj' : R (ρ (ρ.symm j)) = A := by rw [ρ.apply_symm_apply]; exact hj
    rcases lE _ hA.last with e | e
    · have h1 : ρ.symm j ∈ Set.range fa := by
        rw [Finset.range_orderEmbOfFin]
        exact mem_filter.2 ⟨mem_univ _, by rw [hj']; exact e⟩
      obtain ⟨i, hi⟩ := h1
      exact Or.inl ⟨i, by show R (ρ (fa i)) = A; rw [hi]; exact hj'⟩
    · have h1 : ρ.symm j ∈ Set.range fb := by
        rw [Finset.range_orderEmbOfFin]
        exact mem_filter.2 ⟨mem_univ _, by rw [hj']; exact e⟩
      obtain ⟨i, hi⟩ := h1
      exact Or.inr ⟨i, by show R (ρ (fb i)) = A; rw [hi]; exact hj'⟩

end Three

end Heptagon.Cover21
