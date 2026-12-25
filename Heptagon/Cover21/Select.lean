/-
Copyright (c) 2026 Wilhelm Klopp. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AI systems (Claude, by Anthropic), directed by Wilhelm Klopp
-/
module

public import Heptagon.Cover22.Packet
public import Heptagon.Cover21.Network
public import Heptagon.Cover21.Sorted

/-!
# The selections

After "Twenty-one points meet every six-cup, and ES(7) at most 66" (hexagonmath.org/2612.07818); check/proof.md, sections 3 and 7, and check/details/three.md.

`exists_ang_quota` is the slope network of section 3 with bounds at its ends, for a family of six-cups in any finite order with the four-point
rule. Its uses, each with the result sorted (`Sel`):
* `exists_sel`: `k` paths if every set that meets the family has at least `k` points;
* `Need.exists_sel`: `N + 2` paths for a whole minimal family, with every label, `x` and `p` as endpoints, `L(x)` and `R(p)` twice;
* `Need.exists_sel_two`: the same with one more prescribed start `x`, the start of an isolated cup, while the label of `y` is repeated;
* `exists_sel_ends`: the numbers of paths for every end label prescribed (check/details/three.md).
`Ang.cons` adds a cup without common points, `Sel.restrict` drops paths.
-/

@[expose] public section

open Finset

namespace Heptagon.Cover21

open FourCap Cover22

variable {P : Type*} [LinearOrder P] {cup : P → P → P → Prop} {Q : Finset P} {F : Finset (Finset P)}

/-- `T` is a transversal of `F`: "a set meeting every member". -/
def Meets (T : Finset P) (F : Finset (Finset P)) : Prop := ∀ D ∈ F, ∃ v ∈ D, v ∈ T

/-- `x` is the first point of `D`. -/
def IsFirst (D : Finset P) (x : P) : Prop := x ∈ D ∧ ∀ d ∈ D, x ≤ d

/-- `y` is the last point of `D`. -/
def IsLast (D : Finset P) (y : P) : Prop := y ∈ D ∧ ∀ d ∈ D, d ≤ y

theorem starts_of_isFirst {D : Finset P} (hD : D ∈ F) {x : P} (h : IsFirst D x) : x ∈ starts F := mem_starts.2 ⟨D, hD, h⟩

theorem ends_of_isLast {D : Finset P} (hD : D ∈ F) {x : P} (h : IsLast D x) : x ∈ ends F := mem_ends.2 ⟨D, hD, h⟩

theorem IsFirst.unique {D : Finset P} {x y : P} (h : IsFirst D x) (h' : IsFirst D y) : x = y := le_antisymm (h.2 y h'.1) (h'.2 x h.1)

theorem IsLast.unique {D : Finset P} {x y : P} (h : IsLast D x) (h' : IsLast D y) : x = y := le_antisymm (h'.2 x h.1) (h.2 y h'.1)

/-- The points of a member in order, with its first and last point. -/
theorem exists_seq (hF : SixCups cup Q F) {D : Finset P} (hD : D ∈ F) :
    ∃ r, SixIn cup F r ∧ (∀ i, r i ∈ D) ∧ IsFirst D (r 0) ∧ IsLast D (r 5) := by
  obtain ⟨r, hr, hrD⟩ := Side.exists_sixIn hF hD
  have h1 := Side.arc_of_fin (Q := pts F) hr.mono hr.isCup hr.live
  have h2 : univ.image r = D := eq_of_subset_of_card_le (fun y hy => by
    obtain ⟨i, _, rfl⟩ := mem_image.1 hy
    exact hrD i) (by rw [h1.card, (hF D hD).2.2])
  exact ⟨r, hr, hrD, ⟨hrD 0, fun d hd => h1.start_le d (h2 ▸ hd)⟩, ⟨hrD 5, fun d hd => h1.le_end d (h2 ▸ hd)⟩⟩

/-! ### The network of a family -/

/-- **The slope network of section 3 with quotas.** `α`, `β` are the classes of starts and ends, `lo`, `hi` (`lo'`, `hi'`) the bounds for the
number of paths in a class, `a x ≥ 1` (`b p ≥ 1`) prescribes `x` as a start (`p` as an end), `K` is the number of paths. A cut is given by the
starts `X`, the ends `Y`, the classes `Ps`, `Pe` inside; `T` meets every member that begins in `X` and does not end in `Y`. -/
theorem exists_ang_quota [Fintype P] (hr : FourPointRule cup) (hF : SixCups cup Q F) {Λ Λ' : Type*} [DecidableEq Λ] [DecidableEq Λ']
    (α : P → Λ) (β : P → Λ') (a b : P → ℕ) (lo hi : Λ → ℕ) (lo' hi' : Λ' → ℕ) (hlo : ∀ c, lo c ≤ hi c) (hlo' : ∀ c, lo' c ≤ hi' c) (K : ℕ)
    (hcut : ∀ X ⊆ starts F, ∀ Y ⊆ ends F, ∀ Ps ⊆ (starts F).image α, ∀ Pe ⊆ (ends F).image β,
      (∀ x ∈ starts F, α x ∈ Ps → x ∈ X) → (∀ y ∈ Y, β y ∈ Pe) →
      ∀ T : Finset P, (∀ D ∈ F, ∀ x y, IsFirst D x → IsLast D y → x ∈ X → y ∉ Y → ∃ v ∈ D, v ∈ T) →
      ∀ d, d = ∑ x ∈ X.filter (fun x => α x ∉ Ps), a x + ∑ y ∈ (ends F).filter (fun y => y ∉ Y ∧ β y ∈ Pe), b y →
      ∑ c ∈ Ps, lo c + d ≤ #T + ∑ c ∈ Pe, hi' c ∧
      d + ∑ c ∈ (ends F).image β \ Pe, lo' c ≤ #T + ∑ c ∈ (starts F).image α \ Ps, hi c ∧
      K + d ≤ #T + ∑ c ∈ (starts F).image α \ Ps, hi c + ∑ c ∈ Pe, hi' c ∧
      ∑ c ∈ Ps, lo c + d + ∑ c ∈ (ends F).image β \ Pe, lo' c ≤ #T + K) :
    ∃ r : Fin K → Fin 6 → P, Ang cup F r ∧ (∀ x ∈ starts F, 1 ≤ a x → ∃ i, r i 0 = x) ∧ (∀ x ∈ ends F, 1 ≤ b x → ∃ i, r i 5 = x) ∧
      (∀ c ∈ (starts F).image α, lo c ≤ #(univ.filter fun i => α (r i 0) = c) ∧ #(univ.filter fun i => α (r i 0) = c) ≤ hi c) ∧
      ∀ c ∈ (ends F).image β, lo' c ≤ #(univ.filter fun i => β (r i 5) = c) ∧ #(univ.filter fun i => β (r i 5) = c) ≤ hi' c := by
  classical
  obtain ⟨σ, hσ⟩ := (slopes_of_rule hr).ranks
  let E : Set (ℕ → P) := {e | ∃ D ∈ F, (∀ s < 5, e s < e (s + 1)) ∧ ∀ s ≤ 5, e s ∈ D}
  have roles : ∀ e ∈ E, e 0 ∈ starts F ∧ e 5 ∈ ends F := by
    rintro e ⟨D, hD, e1, e2⟩
    have hm : StrictMono fun t : Fin 6 => e t := Fin.strictMono_iff_lt_succ.2 fun t => e1 t t.isLt
    exact Side.roles_of_member hD (hF D hD).2.2 hm fun t => e2 t (by have := t.isLt; omega)
  have seq : ∀ D ∈ F, ∃ e ∈ E, (∀ s ≤ 5, e s ∈ D) ∧ IsFirst D (e 0) ∧ IsLast D (e 5) := by
    intro D hD
    obtain ⟨r, h, hrD, h0, h5⟩ := exists_seq hF hD
    let e : ℕ → P := fun s => if h : s < 6 then r ⟨s, h⟩ else r 0
    have he : ∀ s (h : s < 6), e s = r ⟨s, h⟩ := fun s h => dite_eq_left h
    have h3 : ∀ s ≤ 5, e s ∈ D := fun s hs => by rw [he s (by omega)]; exact hrD _
    refine ⟨e, ⟨D, hD, fun s hs => ?_, h3⟩, h3, ?_, ?_⟩
    · rw [he s (by omega), he (s + 1) (by omega)]
      exact h.mono (Nat.lt_succ_self s)
    · rw [he 0 (by omega)]; exact h0
    · rw [he 5 (by omega)]; exact h5
  obtain ⟨d, d1, d2, d3, d4, d5, d6, d7⟩ := exists_paths_quota σ (L := 5) (by norm_num) E
    (by
      rintro e ⟨D, hD, e1, e2⟩ s hs
      have l1 := e1 s (by omega)
      have l2 := e1 (s + 1) (by omega)
      exact (hσ _ _ _ l1 l2).1 ((hF D hD).2.1 _ (e2 s (by omega)) _ (e2 (s + 1) (by omega)) _ (e2 (s + 2) hs) l1 l2))
    α β ((starts F).image α) ((ends F).image β) (fun e he => mem_image_of_mem _ (roles e he).1)
    (fun e he => mem_image_of_mem _ (roles e he).2) (starts F) (ends F)
    (fun x => by
      refine ⟨fun hx => ?_, fun ⟨e, he, h⟩ => h ▸ (roles e he).1⟩
      obtain ⟨D, hD, h1⟩ := mem_starts.1 hx
      obtain ⟨e, he, -, h0, -⟩ := seq D hD
      exact ⟨e, he, h0.unique h1⟩)
    (fun x => by
      refine ⟨fun hx => ?_, fun ⟨e, he, h⟩ => h ▸ (roles e he).2⟩
      obtain ⟨D, hD, h1⟩ := mem_ends.1 hx
      obtain ⟨e, he, -, -, h0⟩ := seq D hD
      exact ⟨e, he, h0.unique h1⟩)
    a b lo hi lo' hi' hlo hlo' K
    (fun X hX Y hY Ps hPs Pe hPe c1 c2 T hT => hcut X hX Y hY Ps hPs Pe hPe c1 c2 T fun D hD x y hx hy hxX hyY => by
      obtain ⟨e, he, h3, h0, h5⟩ := seq D hD
      obtain ⟨s, hs, hsT⟩ := hT e he (h0.unique hx ▸ hxX) (h5.unique hy ▸ hyY)
      exact ⟨e s, h3 s hs, hsT⟩)
  let r : Fin K → Fin 6 → P := fun i t => d i t
  have seg : ∀ i, ∀ s < 5, d i s < d i (s + 1) ∧ d i s ∈ pts F ∧ d i (s + 1) ∈ pts F := by
    intro i s hs
    obtain ⟨e, ⟨D, hD, e1, e2⟩, a1, a2⟩ := d1 i s hs
    rw [← a1, ← a2]
    exact ⟨e1 s hs, mem_pts.2 ⟨D, hD, e2 s (by omega)⟩, mem_pts.2 ⟨D, hD, e2 (s + 1) (by omega)⟩⟩
  have trn : ∀ i, ∀ s, s + 2 ≤ 5 → cup (d i s) (d i (s + 1)) (d i (s + 2)) := fun i s hs =>
    (hσ _ _ _ (seg i s (by omega)).1 (seg i (s + 1) (by omega)).1).2 (d2 i s hs)
  have six : ∀ i, SixIn cup F (r i) := by
    intro i
    obtain ⟨m1, m2⟩ := Side.all_cups hr (r := r i) (seg i 0 (by omega)).1 (seg i 1 (by omega)).1 (seg i 2 (by omega)).1
      (seg i 3 (by omega)).1 (seg i 4 (by omega)).1 (trn i 0 (by omega)) (trn i 1 (by omega)) (trn i 2 (by omega))
      (trn i 3 (by omega))
    refine ⟨m1, m2, fun t => ?_, ?_, ?_⟩
    · show d i (t : ℕ) ∈ pts F
      by_cases ht : (t : ℕ) < 5
      · exact (seg i t ht).2.1
      · have h5 : (t : ℕ) = 4 + 1 := by have := t.isLt; omega
        rw [h5]
        exact (seg i 4 (by omega)).2.2
    · obtain ⟨e, he, a1, _⟩ := d1 i 0 (by omega)
      have h0 := (roles e he).1
      rw [a1] at h0
      exact h0
    · obtain ⟨e, he, _, a2⟩ := d1 i 4 (by omega)
      have h5 := (roles e he).2
      rw [show e 5 = d i 5 from a2] at h5
      exact h5
  refine ⟨r, ⟨six, fun i j hij => (d3 i j hij).1, fun i j hij => (d3 i j hij).2.1, fun i j hij s t c hst htc e => ?_⟩, d4, d5, d6, d7⟩
  -- disjoint intervals give a negative cross turn
  have hs : (s : ℕ) + 2 ≤ 5 := by have := c.isLt; omega
  have e : d i (s + 1) = d j (s + 1) := by rw [hst]; exact e
  have a1 := (seg i s (by omega)).1
  have a2 : d i (s + 1) < d i (s + 2) := (seg i (s + 1) (by omega)).1
  have b1 := (seg j s (by omega)).1
  have b2 : d j (s + 1) < d j (s + 2) := (seg j (s + 1) (by omega)).1
  show ¬ cup (d i s) (d i t) (d j c) ∨ ¬ cup (d j s) (d j t) (d i c)
  rw [← htc, ← hst]
  rcases (d3 i j hij).2.2 s hs e with h | h
  · right
    rw [← e] at b1 ⊢
    rw [hσ _ _ _ b1 a2]
    rw [← e] at h
    omega
  · left
    rw [e] at a1 ⊢
    rw [hσ _ _ _ a1 b2]
    rw [e] at h
    omega

/-! ### Adding and dropping paths -/

/-- "Restoring the extra cup gives five paths with those same properties": a six-cup without common points with the paths can be added. -/
theorem Ang.cons {k : ℕ} {r : Fin k → Fin 6 → P} (h : Ang cup F r) {s : Fin 6 → P} (hs : SixIn cup F s) (hd : ∀ i t t', r i t ≠ s t') :
    Ang cup F (Fin.cons s r : Fin (k + 1) → Fin 6 → P) := by
  refine ⟨fun j => ?_, fun i j => ?_, fun i j => ?_, fun i j => ?_⟩
  · refine Fin.cases ?_ (fun j => ?_) j
    · exact hs
    · exact h.six j
  · refine Fin.cases (Fin.cases (fun h => absurd rfl h) fun j _ => ?_) (fun i => Fin.cases (fun _ => ?_) fun j hij => ?_) i j
    · exact (hd j 0 0).symm
    · exact hd i 0 0
    · exact h.start_ne i j fun e => hij (e ▸ rfl)
  · refine Fin.cases (Fin.cases (fun h => absurd rfl h) fun j _ => ?_) (fun i => Fin.cases (fun _ => ?_) fun j hij => ?_) i j
    · exact (hd j 5 5).symm
    · exact hd i 5 5
    · exact h.end_ne i j fun e => hij (e ▸ rfl)
  · refine Fin.cases (Fin.cases (fun h => absurd rfl h) fun j _ => ?_) (fun i => Fin.cases (fun _ => ?_) fun j hij => ?_) i j
    · exact fun _ b _ _ _ e => absurd e.symm (hd j b b)
    · exact fun _ b _ _ _ e => absurd e (hd i b b)
    · exact h.cross i j fun e => hij (e ▸ rfl)

variable [∀ a b c, Decidable (cup a b c)]

/-- Dropping all paths outside `T`. -/
theorem Sel.restrict {k l : ℕ} {r : Fin k → Fin 6 → P} (h : Sel cup Q F r) (T : Finset (Fin k)) (hT : #T = l) :
    Sel cup Q F fun j => r (T.orderEmbOfFin hT j) := h.comp (T.orderEmbOfFin hT).strictMono

/-! ### The hitting bounds of a minimal family -/

section
variable (cup) (Q) (F)

/-- The members whose start label is in `A`. -/
noncomputable def withS (A : Finset (ℕ × ℕ)) : Finset (Finset P) := by
  classical exact F.filter fun D => ∃ x, IsFirst D x ∧ lab cup Q x ∈ A

/-- The members whose end label is in `A`. -/
noncomputable def withE (A : Finset (ℕ × ℕ)) : Finset (Finset P) := by
  classical exact F.filter fun D => ∃ y, IsLast D y ∧ labR cup Q y ∈ A

/-- What section 2 gives for a minimal family: "deleting one cup leaves at most N+1 necessary hits ..." and "For any nonempty proper subset P
of the N labels, the members of F using a label in P need at least |P|+1 points." Only sets of labels of one role are used. -/
structure Need : Prop where
  six : SixCups cup Q F
  all : ∀ T, Meets T F → num cup Q F + 2 ≤ #T
  startB : ∀ A ⊆ (starts F).image (lab cup Q), A.Nonempty → ∀ T, Meets T (withS cup Q F A) → #A + 1 ≤ #T
  endB : ∀ A ⊆ (ends F).image (labR cup Q), A.Nonempty → ∀ T, Meets T (withE cup Q F A) → #A + 1 ≤ #T

end

theorem mem_withS {A : Finset (ℕ × ℕ)} {D : Finset P} : D ∈ withS cup Q F A ↔ D ∈ F ∧ ∃ x, IsFirst D x ∧ lab cup Q x ∈ A := by
  classical
  simp [withS]

theorem mem_withE {A : Finset (ℕ × ℕ)} {D : Finset P} : D ∈ withE cup Q F A ↔ D ∈ F ∧ ∃ y, IsLast D y ∧ labR cup Q y ∈ A := by
  classical
  simp [withE]

/-! ### The selections -/

variable [Fintype P]

/-- **`k` paths** for any family of six-cups that needs `k` points. "Apply this construction also to subfamilies." -/
theorem exists_sel (A : Ambient cup Q) (hF : SixCups cup Q F) {k : ℕ} (hk : ∀ T, Meets T F → k ≤ #T) :
    ∃ r : Fin k → Fin 6 → P, Sel cup Q F r := by
  classical
  obtain ⟨r, h, -⟩ := exists_ang_quota A.rule hF (fun _ => ()) (fun _ => ()) (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => k) (fun _ => 0)
    (fun _ => k) (fun _ => Nat.zero_le _) (fun _ => Nat.zero_le _) k (by
      intro X hX Y hY Ps hPs Pe hPe c1 c2 T hT d hd
      simp only [sum_const_zero, add_zero] at hd
      subst hd
      simp only [sum_const_zero, add_zero, sum_const, smul_eq_mul]
      refine ⟨Nat.zero_le _, Nat.zero_le _, ?_, Nat.zero_le _⟩
      rcases Nat.eq_zero_or_pos #((starts F).image (fun _ => ()) \ Ps) with h1 | h1
      · rcases Pe.eq_empty_or_nonempty with rfl | h2
        · refine (hk T fun D hD => ?_).trans (by omega)
          obtain ⟨r, -, -, h0, h5⟩ := exists_seq hF hD
          have hs := starts_of_isFirst hD h0
          exact hT D hD _ _ h0 h5 (c1 _ hs (sdiff_eq_empty_iff_subset.1 (card_eq_zero.1 h1) (mem_image_of_mem _ hs)))
            fun h => notMem_empty _ (c2 _ h)
        · have := Nat.le_mul_of_pos_left k (card_pos.2 h2)
          omega
      · have := Nat.le_mul_of_pos_left k h1
        omega)
  obtain ⟨r', h', -⟩ := h.exists_sel A hF
  exact ⟨r', h'⟩

/-- The common proof of the two selections from a minimal family: `Z` is empty or consists of the start `x` of an isolated cup. -/
theorem Need.exists_sel_aux (A : Ambient cup Q) (h : Need cup Q F) {y p : P} (hy : y ∈ starts F) (hp : p ∈ ends F) (Z : Finset P)
    (hZ : #Z ≤ 1) (hyZ : y ∉ Z) (hZs : ∀ z ∈ Z, ∃ D₀ ∈ F, IsFirst D₀ z ∧ ∀ D ∈ F, D ≠ D₀ → Disjoint D D₀) :
    ∃ r : Fin (num cup Q F + 2) → Fin 6 → P, Sel cup Q F r ∧ (∀ z ∈ Z, ∃ i, r i 0 = z) ∧ (∃ i, r i 0 = y) ∧ (∃ i, r i 5 = p) ∧
      (∀ c ∈ (starts F).image (lab cup Q), ∃ i, lab cup Q (r i 0) = c) ∧ (∀ c ∈ (ends F).image (labR cup Q), ∃ i, labR cup Q (r i 5) = c) ∧
      (∃ i j, i ≠ j ∧ lab cup Q (r i 0) = lab cup Q y ∧ lab cup Q (r j 0) = lab cup Q y) ∧
      ∃ i j, i ≠ j ∧ labR cup Q (r i 5) = labR cup Q p ∧ labR cup Q (r j 5) = labR cup Q p := by
  classical
  set Ls := (starts F).image (lab cup Q) with hLs
  set Le := (ends F).image (labR cup Q) with hLe
  have hN : num cup Q F = #Ls + #Le := rfl
  set K := num cup Q F + 2 with hK
  have yL : lab cup Q y ∈ Ls := mem_image_of_mem _ hy
  have pL : labR cup Q p ∈ Le := mem_image_of_mem _ hp
  have cs : 1 ≤ #Ls := card_pos.2 ⟨_, yL⟩
  have ce : 1 ≤ #Le := card_pos.2 ⟨_, pL⟩
  have hZF : Z ⊆ starts F := fun z hz => by
    obtain ⟨D₀, h1, h2, -⟩ := hZs z hz
    exact starts_of_isFirst h1 h2
  -- the sums of the lower bounds
  have two : ∀ (S : Finset (ℕ × ℕ)) (t : ℕ × ℕ), ∑ c ∈ S, (if c = t then 2 else 1) = #S + if t ∈ S then 1 else 0 := by
    intro S t
    have : ∀ c ∈ S, (if c = t then 2 else 1) = 1 + if c = t then 1 else 0 := fun c _ => by split_ifs <;> rfl
    rw [sum_congr rfl this, sum_add_distrib, card_eq_sum_ones, sum_ite_eq']
  obtain ⟨r, h1, h2, h3, h4, h5⟩ := exists_ang_quota A.rule h.six (lab cup Q) (labR cup Q) (fun x => if x = y ∨ x ∈ Z then 1 else 0)
    (fun x => if x = p then 1 else 0) (fun c => if c = lab cup Q y then 2 else 1) (fun _ => 2 * K)
    (fun c => if c = labR cup Q p then 2 else 1) (fun _ => 2 * K) (fun _ => by split_ifs <;> omega) (fun _ => by split_ifs <;> omega) K (by
      intro X hX Y hY Ps hPs Pe hPe c1 c2 T hT d hd
      -- the demands at the prescribed points
      set dZ := #((X.filter fun x => lab cup Q x ∉ Ps) ∩ Z) with hdZ
      set dy := (if y ∈ X ∧ lab cup Q y ∉ Ps then 1 else 0) with hdy
      set dp := (if p ∉ Y ∧ labR cup Q p ∈ Pe then 1 else 0) with hdp
      have hd' : d = dy + dZ + dp := by
        rw [hd]
        congr 1
        · have : ∀ x ∈ X.filter (fun x => lab cup Q x ∉ Ps), (if x = y ∨ x ∈ Z then 1 else 0)
              = (if x = y then 1 else 0) + if x ∈ Z then 1 else 0 := fun x _ => by
            by_cases e : x = y
            · subst e; simp [hyZ]
            · simp [e]
          rw [sum_congr rfl this, sum_add_distrib, sum_ite_eq', hdy, hdZ, sum_ite_mem, ← card_eq_sum_ones]
          simp only [mem_filter]
        · rw [sum_ite_eq', hdp]
          simp only [mem_filter, hp, true_and]
      clear hd
      subst hd'
      have dZ1 : dZ ≤ 1 := (card_le_card inter_subset_right).trans hZ
      have dy1 : dy + (if lab cup Q y ∈ Ps then 1 else 0) ≤ 1 := by
        rw [hdy]
        by_cases c : lab cup Q y ∈ Ps <;> simp [c]
        split_ifs <;> omega
      have dp1 : dp + (if labR cup Q p ∈ Le \ Pe then 1 else 0) ≤ 1 := by
        rw [hdp]
        by_cases c : labR cup Q p ∈ Pe <;> simp [c]
        all_goals split_ifs <;> omega
      have cPs := card_le_card hPs
      have cPe : #(Le \ Pe) + #Pe = #Le := card_sdiff_add_card_eq_card hPe
      have cPs' : #(Ls \ Ps) + #Ps = #Ls := card_sdiff_add_card_eq_card hPs
      -- a demand at `x` requires its label outside
      have dZ2 : dZ + #Ps ≤ #Ls := by
        rcases Nat.eq_zero_or_pos dZ with h0 | h0
        · omega
        · obtain ⟨z, hz⟩ := card_pos.1 h0
          have hz' := mem_filter.1 (mem_inter.1 hz).1
          have : 0 < #(Ls \ Ps) := card_pos.2 ⟨_, mem_sdiff.2 ⟨mem_image_of_mem _ (hX hz'.1), hz'.2⟩⟩
          omega
      -- nothing inside at one side
      have Pe0 : Pe = ∅ → Y = ∅ ∧ dp = 0 := by
        rintro rfl
        exact ⟨eq_empty_of_forall_notMem fun v hv => notMem_empty _ (c2 v hv), by simp [hdp]⟩
      have Ps0 : #(Ls \ Ps) = 0 → (∀ x ∈ starts F, x ∈ X) ∧ dy = 0 ∧ dZ = 0 := by
        intro h0
        have hs : Ls ⊆ Ps := sdiff_eq_empty_iff_subset.1 (card_eq_zero.1 h0)
        refine ⟨fun x hx => c1 x hx (hs (mem_image_of_mem _ hx)), ?_, ?_⟩
        · rw [hdy, ite_eq_right fun h => h.2 (hs yL)]
        · by_contra hne
          obtain ⟨z, hz⟩ := card_pos.1 (Nat.pos_of_ne_zero hne)
          have hz' := mem_filter.1 (mem_inter.1 hz).1
          exact hz'.2 (hs (mem_image_of_mem _ (hX hz'.1)))
      rw [← hLs, ← hLe]
      simp only [sum_const, smul_eq_mul]
      rw [two, two]
      have m1 : ∀ n, 0 < n → 2 * K ≤ n * (2 * K) := fun n hn => Nat.le_mul_of_pos_left _ hn
      have i1 : (if lab cup Q y ∈ Ps then 1 else 0) ≤ 1 := by split_ifs <;> omega
      refine ⟨?_, ?_, ?_, ?_⟩
      · -- "with neither terminal inside"
        rcases Nat.eq_zero_or_pos #Pe with h0 | h0
        · obtain ⟨hY0, hp0⟩ := Pe0 (card_eq_zero.1 h0)
          have hT' : ∀ D ∈ F, ∀ x, IsFirst D x → x ∈ X → ∃ v ∈ D, v ∈ T := fun D hD x hx hxX => by
            obtain ⟨r, -, -, -, h5⟩ := exists_seq h.six hD
            exact hT D hD x _ hx h5 hxX (by rw [hY0]; exact notMem_empty _)
          suffices #Ps + (if lab cup Q y ∈ Ps then 1 else 0) + (dy + dZ) ≤ #T by omega
          rcases Nat.eq_zero_or_pos dZ with hZ0 | hZ0
          · rcases Ps.eq_empty_or_nonempty with rfl | hne
            · have hT0 : dy ≤ #T := by
                by_cases c : y ∈ X
                · obtain ⟨D, hD, hDy⟩ := mem_starts.1 hy
                  obtain ⟨v, -, hv⟩ := hT' D hD y hDy c
                  have := card_pos.2 ⟨v, hv⟩
                  omega
                · simp [hdy, c]
              simp only [card_empty, notMem_empty, ite_false]
              omega
            · have := h.startB Ps hPs hne T fun D hD => by
                obtain ⟨hD, x, hx, hxP⟩ := mem_withS.1 hD
                exact hT' D hD x hx (c1 x (starts_of_isFirst hD hx) hxP)
              omega
          · -- "A supplies an extra crossing disjoint from all paths whose start labels lie inside"
            obtain ⟨z, hz⟩ := card_pos.1 hZ0
            obtain ⟨hz1, hzZ⟩ := mem_inter.1 hz
            obtain ⟨hzX, hzP⟩ := mem_filter.1 hz1
            obtain ⟨D₀, hD₀, hD₀z, hdis⟩ := hZs z hzZ
            obtain ⟨v₀, hv₀, hv₀T⟩ := hT' D₀ hD₀ z hD₀z hzX
            have hlt : #(T \ D₀) + 1 ≤ #T := by
              have h6 := card_sdiff_add_card_inter T D₀
              have h7 : 0 < #(T ∩ D₀) := card_pos.2 ⟨v₀, mem_inter.2 ⟨hv₀T, hv₀⟩⟩
              omega
            have hoff : ∀ D ∈ F, ∀ x, IsFirst D x → x ∈ X → D ≠ D₀ → ∃ v ∈ D, v ∈ T \ D₀ := fun D hD x hx hxX hne => by
              obtain ⟨v, hv, hvT⟩ := hT' D hD x hx hxX
              exact ⟨v, hv, mem_sdiff.2 ⟨hvT, disjoint_left.1 (hdis D hD hne) hv⟩⟩
            rcases Ps.eq_empty_or_nonempty with rfl | hne
            · have hT0 : dy ≤ #(T \ D₀) := by
                by_cases c : y ∈ X
                · obtain ⟨D, hD, hDy⟩ := mem_starts.1 hy
                  obtain ⟨v, -, hv⟩ := hoff D hD y hDy c fun e => hyZ (by
                    rw [e] at hDy
                    rw [IsFirst.unique hDy hD₀z]
                    exact hzZ)
                  have := card_pos.2 ⟨v, hv⟩
                  omega
                · simp [hdy, c]
              simp only [card_empty, notMem_empty, ite_false]
              omega
            · have := h.startB Ps hPs hne (T \ D₀) fun D hD => by
                obtain ⟨hD, x, hx, hxP⟩ := mem_withS.1 hD
                refine hoff D hD x hx (c1 x (starts_of_isFirst hD hx) hxP) fun e => hzP ?_
                rw [e] at hx
                rw [hD₀z.unique hx]
                exact hxP
              omega
        · have := m1 _ h0
          omega
      · -- "Reflect on the complement for both terminals inside."
        rcases Nat.eq_zero_or_pos #(Ls \ Ps) with h0 | h0
        · obtain ⟨hX0, hy0, hZ0⟩ := Ps0 h0
          have hT' : ∀ D ∈ F, ∀ x, IsLast D x → x ∉ Y → ∃ v ∈ D, v ∈ T := fun D hD x hx hxY => by
            obtain ⟨r, -, -, h0, -⟩ := exists_seq h.six hD
            exact hT D hD _ x h0 hx (hX0 _ (starts_of_isFirst hD h0)) hxY
          suffices dp + (#(Le \ Pe) + if labR cup Q p ∈ Le \ Pe then 1 else 0) ≤ #T by omega
          rcases (Le \ Pe).eq_empty_or_nonempty with he | hne
          · have hT0 : dp ≤ #T := by
              by_cases c : p ∈ Y
              · simp [hdp, c]
              · obtain ⟨D, hD, hDp⟩ := mem_ends.1 hp
                obtain ⟨v, -, hv⟩ := hT' D hD p hDp c
                have := card_pos.2 ⟨v, hv⟩
                omega
            simp only [he, card_empty, notMem_empty, ite_false]
            omega
          · have := h.endB (Le \ Pe) sdiff_subset hne T fun D hD => by
              obtain ⟨hD, x, hx, hxP⟩ := mem_withE.1 hD
              exact hT' D hD x hx fun hY => (mem_sdiff.1 hxP).2 (c2 x hY)
            omega
        · have := m1 _ h0
          have : #(Le \ Pe) ≤ #Le := by omega
          omega
      · -- "With only the source inside ... The full τ bound covers the return demand."
        rcases Nat.eq_zero_or_pos #(Ls \ Ps) with h0 | h0
        · rcases Nat.eq_zero_or_pos #Pe with h0' | h0'
          · obtain ⟨hX0, hy0, hZ0⟩ := Ps0 h0
            obtain ⟨hY0, hp0⟩ := Pe0 (card_eq_zero.1 h0')
            have := h.all T fun D hD => by
              obtain ⟨r, -, -, h0, h5⟩ := exists_seq h.six hD
              exact hT D hD _ _ h0 h5 (hX0 _ (starts_of_isFirst hD h0)) (by rw [hY0]; exact notMem_empty _)
            omega
          · have := m1 _ h0'
            omega
        · have := m1 _ h0
          omega
      · -- "With only the sink inside ... The return arc alone suffices."
        omega)
  obtain ⟨r', h', σ, ρ, τ, e⟩ := h1.exists_sel A h.six
  have s0 : ∀ i, r' (σ.symm i) 0 = r i 0 := fun i => by rw [(e _).1, Equiv.apply_symm_apply]
  have s5 : ∀ i, r' (τ.symm i) 5 = r i 5 := fun i => by rw [(e _).2.1, Equiv.apply_symm_apply]
  refine ⟨r', h', fun z hz => ?_, ?_, ?_, fun c hc => ?_, fun c hc => ?_, ?_, ?_⟩
  · obtain ⟨i, hi⟩ := h2 z (hZF hz) (by rw [ite_eq_left (Or.inr hz)])
    exact ⟨_, (s0 i).trans hi⟩
  · obtain ⟨i, hi⟩ := h2 y hy (by rw [ite_eq_left (Or.inl rfl)])
    exact ⟨_, (s0 i).trans hi⟩
  · obtain ⟨i, hi⟩ := h3 p hp (by rw [ite_eq_left rfl])
    exact ⟨_, (s5 i).trans hi⟩
  · have h6 := (h4 c hc).1
    have h7 : 1 ≤ (if c = lab cup Q y then 2 else 1) := by split_ifs <;> omega
    obtain ⟨i, hi⟩ := card_pos.1 (h7.trans h6)
    exact ⟨_, by rw [s0 i]; exact (mem_filter.1 hi).2⟩
  · have h6 := (h5 c hc).1
    have h7 : 1 ≤ (if c = labR cup Q p then 2 else 1) := by split_ifs <;> omega
    obtain ⟨i, hi⟩ := card_pos.1 (h7.trans h6)
    exact ⟨_, by rw [s5 i]; exact (mem_filter.1 hi).2⟩
  · have h6 := (h4 _ yL).1
    rw [ite_eq_left rfl] at h6
    obtain ⟨i, hi, j, hj, hij⟩ := one_lt_card.1 h6
    exact ⟨_, _, σ.symm.injective.ne hij, by rw [s0 i]; exact (mem_filter.1 hi).2, by rw [s0 j]; exact (mem_filter.1 hj).2⟩
  · have h6 := (h5 _ pL).1
    rw [ite_eq_left rfl] at h6
    obtain ⟨i, hi, j, hj, hij⟩ := one_lt_card.1 h6
    exact ⟨_, _, τ.symm.injective.ne hij, by rw [s5 i]; exact (mem_filter.1 hi).2, by rw [s5 j]; exact (mem_filter.1 hj).2⟩

/-- **The selection of section 3.** "For the whole minimal F we may require K=N+2 paths with every role label represented, the labels L(x),R(p)
represented at least twice, and x,p themselves used." `x` can be any start and `p` any end. -/
theorem Need.exists_sel (A : Ambient cup Q) (h : Need cup Q F) {x p : P} (hx : x ∈ starts F) (hp : p ∈ ends F) :
    ∃ r : Fin (num cup Q F + 2) → Fin 6 → P, Sel cup Q F r ∧ (∃ i, r i 0 = x) ∧ (∃ i, r i 5 = p) ∧
      (∀ c ∈ (starts F).image (lab cup Q), ∃ i, lab cup Q (r i 0) = c) ∧ (∀ c ∈ (ends F).image (labR cup Q), ∃ i, labR cup Q (r i 5) = c) ∧
      (∃ i j, i ≠ j ∧ lab cup Q (r i 0) = lab cup Q x ∧ lab cup Q (r j 0) = lab cup Q x) ∧
      ∃ i j, i ≠ j ∧ labR cup Q (r i 5) = labR cup Q p ∧ labR cup Q (r j 5) = labR cup Q p := by
  obtain ⟨r, h1, -, h2⟩ := h.exists_sel_aux A hx hp ∅ (by simp) (notMem_empty _) (by simp)
  exact ⟨r, h1, h2⟩

/-- **The selection of section 7** with one more prescribed start. `D₀` is an isolated cup (no point in common with another member) with first
point `x`; prescribed are `x`, `y`, `p` and a repetition of `L(y)` and `R(p)`. For the chord `y,p` take `D₀ = A`; to have the isolated cup `B`
in a selection that repeats `L(x)` take `D₀ = B` and exchange the names. -/
theorem Need.exists_sel_two (A : Ambient cup Q) (h : Need cup Q F) {D₀ : Finset P} (hD₀ : D₀ ∈ F)
    (hdis : ∀ D ∈ F, D ≠ D₀ → Disjoint D D₀) {x y p : P} (hx : IsFirst D₀ x) (hy : y ∈ starts F) (hyx : y ≠ x) (hp : p ∈ ends F) :
    ∃ r : Fin (num cup Q F + 2) → Fin 6 → P, Sel cup Q F r ∧ (∃ i, r i 0 = x) ∧ (∃ i, r i 0 = y) ∧ (∃ i, r i 5 = p) ∧
      (∀ c ∈ (starts F).image (lab cup Q), ∃ i, lab cup Q (r i 0) = c) ∧ (∀ c ∈ (ends F).image (labR cup Q), ∃ i, labR cup Q (r i 5) = c) ∧
      (∃ i j, i ≠ j ∧ lab cup Q (r i 0) = lab cup Q y ∧ lab cup Q (r j 0) = lab cup Q y) ∧
      ∃ i j, i ≠ j ∧ labR cup Q (r i 5) = labR cup Q p ∧ labR cup Q (r j 5) = labR cup Q p := by
  obtain ⟨r, h1, h2, h3⟩ := h.exists_sel_aux A hy hp {x} (by simp) (by simpa using hyx) (by
    intro z hz
    rw [mem_singleton.1 hz]
    exact ⟨D₀, hD₀, hx, hdis⟩)
  exact ⟨r, h1, h2 x (mem_singleton_self x), h3⟩

/-- **The selection of check/details/three.md** with the number of paths prescribed for every end label: "A cut without a large link pays the quotas of class
vertices on the source side. Its unit gaps must cover all original cups of the classes on the sink side." -/
theorem exists_sel_ends (A : Ambient cup Q) (hF : SixCups cup Q F) (q : ℕ × ℕ → ℕ) {k : ℕ} (hk : ∑ c ∈ (ends F).image (labR cup Q), q c = k)
    (hq : ∀ B ⊆ (ends F).image (labR cup Q), ∀ T, Meets T (withE cup Q F B) → ∑ c ∈ B, q c ≤ #T) :
    ∃ r : Fin k → Fin 6 → P, Sel cup Q F r ∧ ∀ c ∈ (ends F).image (labR cup Q), #(univ.filter fun i => labR cup Q (r i 5) = c) = q c := by
  classical
  obtain ⟨r, h1, -, -, -, h5⟩ := exists_ang_quota A.rule hF (fun _ => ()) (labR cup Q) (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => k)
    q q (fun _ => Nat.zero_le _) (fun _ => le_rfl) k (by
      intro X hX Y hY Ps hPs Pe hPe c1 c2 T hT d hd
      simp only [sum_const_zero, add_zero] at hd
      subst hd
      have hs : ∑ c ∈ (ends F).image (labR cup Q) \ Pe, q c + ∑ c ∈ Pe, q c = k := by rw [← hk]; exact sum_sdiff hPe
      have key : ∑ c ∈ (ends F).image (labR cup Q) \ Pe, q c ≤ #T + ∑ _c ∈ (starts F).image (fun _ => ()) \ Ps, k := by
        rw [sum_const, smul_eq_mul]
        rcases Nat.eq_zero_or_pos #((starts F).image (fun _ => ()) \ Ps) with h1 | h1
        · refine (hq _ sdiff_subset T fun D hD => ?_).trans (Nat.le_add_right _ _)
          obtain ⟨hD, y, hy, hyP⟩ := mem_withE.1 hD
          obtain ⟨r, -, -, h0, -⟩ := exists_seq hF hD
          have hs := starts_of_isFirst hD h0
          exact hT D hD _ y h0 hy (c1 _ hs (sdiff_eq_empty_iff_subset.1 (card_eq_zero.1 h1) (mem_image_of_mem _ hs)))
            fun h => (mem_sdiff.1 hyP).2 (c2 _ h)
        · have := Nat.le_mul_of_pos_left k h1
          omega
      simp only [sum_const_zero, add_zero, zero_add]
      refine ⟨Nat.zero_le _, key, by omega, by omega⟩)
  obtain ⟨r', h', σ, ρ, τ, e⟩ := h1.exists_sel A hF
  refine ⟨r', h', fun c hc => ?_⟩
  rw [← le_antisymm (h5 c hc).2 (h5 c hc).1]
  refine card_bij (fun i _ => τ i) (fun i hi => ?_) (fun i _ j _ h => τ.injective h) fun i hi => ⟨τ.symm i, ?_, by simp⟩
  · refine mem_filter.2 ⟨mem_univ _, ?_⟩
    rw [← (e i).2.1]
    exact (mem_filter.1 hi).2
  · refine mem_filter.2 ⟨mem_univ _, ?_⟩
    rw [(e _).2.1, Equiv.apply_symm_apply]
    exact (mem_filter.1 hi).2

end Heptagon.Cover21
