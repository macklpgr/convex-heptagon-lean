/-
Copyright (c) 2026 Wilhelm Klopp. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AI systems (Claude, by Anthropic), directed by Wilhelm Klopp
-/
module

public import Heptagon.Cover22.Menger

/-!
# Circulations, and disjoint paths with quotas at the ends

After "Twenty-one points meet every six-cup, and ES(7) at most 66" (hexagonmath.org/2612.07818); section 3 of check/proof.md, "Here is the circulation argument in full."

* `circulation`: Hoffman's theorem for finite directed graphs (arcs numbered by a finite type, multiple arcs allowed) with integer lower and
  upper bounds. The proof tightens the bounds one unit at a time; if neither bound of an arc can be tightened, two tight cuts cross at this
  arc, against submodularity.
* `linkage`: vertex-disjoint paths in a finite directed graph from `A` to `B`, exactly `K` of them, with lower and upper bounds for the number of
  paths that begin (end) in each class, and with prescribed first (last) vertices.
-/

@[expose] public section

open Finset

namespace Heptagon.Cover21

section Circulation

variable {V E : Type*} [Fintype E] [DecidableEq E]

/-- Upper bounds out of `U` minus lower bounds into `U`; the arc `e` goes from `s e` to `t e`. -/
def slack (s t : E → V) (l u : E → ℤ) (U : V → Bool) : ℤ :=
  ∑ e, ((if U (s e) = true ∧ U (t e) = false then u e else 0) - if U (s e) = false ∧ U (t e) = true then l e else 0)

omit [DecidableEq E] in
/-- Submodularity, with the arc `e₀` between `U \ W` and `W \ U`. -/
theorem slack_union_inter {s t : E → V} {l u : E → ℤ} (h : ∀ e, l e ≤ u e) {U W : V → Bool} {e₀ : E} (h1 : U (s e₀) = false)
    (h2 : U (t e₀) = true) (h3 : W (s e₀) = true) (h4 : W (t e₀) = false) :
    slack s t l u (fun v => U v || W v) + slack s t l u (fun v => U v && W v) + (u e₀ - l e₀) ≤ slack s t l u U + slack s t l u W := by
  classical
  have e1 : (u e₀ - l e₀) = ∑ e, if e = e₀ then u e - l e else 0 := by simp
  rw [e1]
  unfold slack
  rw [← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_le_sum fun e _ => ?_
  have hq := h e
  by_cases e1 : e = e₀
  · subst e1
    simp [h1, h2, h3, h4]
  · simp only [e1, ite_false]
    rcases Bool.eq_false_or_eq_true (U (s e)) with c1 | c1 <;> rcases Bool.eq_false_or_eq_true (U (t e)) with c2 | c2 <;>
      rcases Bool.eq_false_or_eq_true (W (s e)) with c3 | c3 <;> rcases Bool.eq_false_or_eq_true (W (t e)) with c4 | c4 <;>
      simp [c1, c2, c3, c4] <;> linarith

/-- **Hoffman's circulation theorem.** If for every set `U` of vertices the lower bounds into `U` are at most the upper bounds out of `U`,
there is an integer circulation between the bounds. -/
theorem circulation [DecidableEq V] (s t : E → V) (l u : E → ℤ) (h : ∀ e, l e ≤ u e) (hU : ∀ U, 0 ≤ slack s t l u U) :
    ∃ f : E → ℤ, (∀ e, l e ≤ f e ∧ f e ≤ u e) ∧ ∀ v, (∑ e, if s e = v then f e else 0) = ∑ e, if t e = v then f e else 0 := by
  induction hn : (∑ e, (u e - l e)).toNat using Nat.strong_induction_on generalizing l u with
  | _ n ih =>
    subst hn
    by_cases heq : ∀ e, l e = u e
    · -- the bounds agree
      refine ⟨l, fun e => ⟨le_rfl, h e⟩, fun v => ?_⟩
      have key : ∀ U : V → Bool, slack s t l u U = (∑ e, if U (s e) = true then l e else 0) - ∑ e, if U (t e) = true then l e else 0 := by
        intro U
        unfold slack
        rw [← sum_sub_distrib]
        refine sum_congr rfl fun e _ => ?_
        rw [← heq e]
        cases c1 : U (s e) <;> cases c2 : U (t e) <;> simp
      have g1 := hU fun w => decide (w = v)
      have g2 := hU fun w => !decide (w = v)
      rw [key] at g1 g2
      have t1 : ∀ g : E → V, (∑ e, if g e = v then l e else 0) + (∑ e, if (!decide (g e = v)) = true then l e else 0) = ∑ e, l e := by
        intro g
        rw [← sum_add_distrib]
        refine sum_congr rfl fun e _ => ?_
        by_cases c : g e = v <;> simp [c]
      have t2 := t1 s
      have t3 := t1 t
      simp only [decide_eq_true_eq] at g1
      linarith
    · push Not at heq
      obtain ⟨a, hab⟩ := heq
      have hlt : l a < u a := lt_of_le_of_ne (h a) hab
      -- raise the lower bound of `a`, or lower the upper one
      let l' : E → ℤ := fun e => if e = a then l e + 1 else l e
      let u' : E → ℤ := fun e => if e = a then u e - 1 else u e
      have la : l' a = l a + 1 := by simp [l']
      have ua : u' a = u a - 1 := by simp [u']
      have hl' : ∀ e, l e ≤ l' e ∧ l' e ≤ u e := fun e => by
        by_cases c : e = a
        · subst c; omega
        · simp only [l', c, ite_false]; exact ⟨le_rfl, h e⟩
      have hu' : ∀ e, l e ≤ u' e ∧ u' e ≤ u e := fun e => by
        by_cases c : e = a
        · subst c; omega
        · simp only [u', c, ite_false]; exact ⟨h e, le_rfl⟩
      have less : ∀ {l₁ u₁ : E → ℤ}, (∀ e, l₁ e ≤ u₁ e) → (∀ e, u₁ e - l₁ e ≤ u e - l e) → u₁ a - l₁ a < u a - l a →
          (∑ e, (u₁ e - l₁ e)).toNat < (∑ e, (u e - l e)).toNat := by
        intro l₁ u₁ h₁ h₂ h₃
        have := sum_lt_sum (s := univ) (fun e _ => h₂ e) ⟨a, mem_univ _, h₃⟩
        have : 0 ≤ ∑ e, (u₁ e - l₁ e) := sum_nonneg fun e _ => sub_nonneg.2 (h₁ e)
        omega
      by_cases c1 : ∀ U, 0 ≤ slack s t l' u U
      · obtain ⟨f, f1, f2⟩ := ih _ (less (fun e => (hl' e).2) (fun e => by linarith [(hl' e).1]) (by omega)) l' u
          (fun e => (hl' e).2) c1 rfl
        exact ⟨f, fun e => ⟨(hl' e).1.trans (f1 e).1, (f1 e).2⟩, f2⟩
      by_cases c2 : ∀ U, 0 ≤ slack s t l u' U
      · obtain ⟨f, f1, f2⟩ := ih _ (less (fun e => (hu' e).1) (fun e => by linarith [(hu' e).2]) (by omega)) l u'
          (fun e => (hu' e).1) c2 rfl
        exact ⟨f, fun e => ⟨(f1 e).1, (f1 e).2.trans (hu' e).2⟩, f2⟩
      exfalso
      push Not at c1 c2
      obtain ⟨U, hU1⟩ := c1
      obtain ⟨W, hW1⟩ := c2
      have sl : slack s t l' u U = slack s t l u U - if U (s a) = false ∧ U (t a) = true then 1 else 0 := by
        have h1 : (if U (s a) = false ∧ U (t a) = true then (1 : ℤ) else 0)
            = ∑ e, if e = a then (if U (s a) = false ∧ U (t a) = true then 1 else 0) else 0 := by simp
        rw [h1]
        unfold slack
        rw [← sum_sub_distrib]
        refine sum_congr rfl fun e _ => ?_
        by_cases e1 : e = a
        · subst e1
          rw [la]
          simp only [ite_true]
          split_ifs <;> ring
        · simp only [l', e1, ite_false, sub_zero]
      have su : slack s t l u' W = slack s t l u W - if W (s a) = true ∧ W (t a) = false then 1 else 0 := by
        have h1 : (if W (s a) = true ∧ W (t a) = false then (1 : ℤ) else 0)
            = ∑ e, if e = a then (if W (s a) = true ∧ W (t a) = false then 1 else 0) else 0 := by simp
        rw [h1]
        unfold slack
        rw [← sum_sub_distrib]
        refine sum_congr rfl fun e _ => ?_
        by_cases e1 : e = a
        · subst e1
          rw [ua]
          simp only [ite_true]
          split_ifs <;> ring
        · simp only [u', e1, ite_false, sub_zero]
      have h1 := hU U
      have h2 := hU W
      by_cases k1 : U (s a) = false ∧ U (t a) = true
      · by_cases k2 : W (s a) = true ∧ W (t a) = false
        · rw [sl, ite_eq_left k1] at hU1
          rw [su, ite_eq_left k2] at hW1
          have := slack_union_inter h k1.1 k1.2 k2.1 k2.2
          have := hU (fun v => U v || W v)
          have := hU (fun v => U v && W v)
          omega
        · rw [su, ite_eq_right k2] at hW1
          omega
      · rw [sl, ite_eq_right k1] at hU1
        omega

end Circulation

/-! ### Disjoint paths with quotas -/

section Linkage

/-- The vertices of the network: every vertex of the graph twice (`i`, `o`), the classes of the first vertices (`s`) and of the last ones
(`t`), source and sink. -/
inductive Node (V Λ Λ' : Type*)
  | i (v : V) | o (v : V) | s (a : Λ) | t (a : Λ') | S | T
  deriving DecidableEq

variable {V Λ Λ' : Type*} [Fintype V] [DecidableEq V] [DecidableEq Λ] [DecidableEq Λ']

/-- What a flow with the bounds of the network gives: `x` on the vertices, `g` on the arcs, `p` into the first and `e` out of the last vertices. -/
theorem paths_of_flow {K : ℕ} (x p e : V → ℤ) (g : V → V → ℤ) (hx : ∀ v, x v ≤ 1) (hp : ∀ v, 0 ≤ p v) (he : ∀ v, 0 ≤ e v)
    (hg : ∀ v w, 0 ≤ g v w) (h1 : ∀ v, x v = p v + ∑ w, g w v) (h2 : ∀ v, x v = ∑ w, g v w + e v) (hpK : ∑ v, p v = K)
    (heK : ∑ v, e v = K) (hpe : ∀ v, p v = 0 ∨ e v = 0) :
    ∃ (q : Fin K → ℕ → V) (len : Fin K → ℕ), (∀ i, ∀ m < len i, 1 ≤ g (q i m) (q i (m + 1))) ∧
      (∀ i j, ∀ m ≤ len i, ∀ m' ≤ len j, q i m = q j m' → i = j) ∧ (∀ i, p (q i 0) = 1) ∧ (∀ i, e (q i (len i)) = 1) ∧
      (∀ v, p v = 1 → ∃ i, q i 0 = v) ∧ ∀ v, e v = 1 → ∃ i, q i (len i) = v := by
  classical
  have px : ∀ v, p v ≤ x v := fun v => by have := h1 v; have := sum_nonneg fun w (_ : w ∈ univ) => hg w v; omega
  have ex : ∀ v, e v ≤ x v := fun v => by have := h2 v; have := sum_nonneg fun w (_ : w ∈ univ) => hg v w; omega
  have gx : ∀ v w, g v w ≤ x w := fun v w => by
    have := h1 w
    have := single_le_sum (fun v _ => hg v w) (mem_univ v)
    have := hp w
    omega
  have gx' : ∀ v w, g v w ≤ x v := fun v w => by
    have := h2 v
    have := single_le_sum (fun w _ => hg v w) (mem_univ w)
    have := he v
    omega
  let N := univ.filter fun v => x v = 1
  let A := univ.filter fun v => p v = 1
  let B := univ.filter fun v => e v = 1
  have card01 : ∀ (y : V → ℤ) (X : Finset V), (∀ v, 0 ≤ y v) → (∀ v, y v ≤ 1) → ∑ v ∈ X, y v = #(X.filter fun v => y v = 1) := by
    intro y X y0 y1
    rw [card_filter, Nat.cast_sum]
    refine sum_congr rfl fun v _ => ?_
    have := y0 v
    have := y1 v
    split_ifs with c <;> simp <;> omega
  have hAK : #A = K := by
    have := card01 p univ hp fun v => (px v).trans (hx v)
    rw [hpK] at this
    exact_mod_cast this.symm
  have hBK : #B = K := by
    have := card01 e univ he fun v => (ex v).trans (hx v)
    rw [heK] at this
    exact_mod_cast this.symm
  have mA : ∀ v, v ∈ A ↔ p v = 1 := fun v => by simp [A]
  have mB : ∀ v, v ∈ B ↔ e v = 1 := fun v => by simp [B]
  have mN : ∀ v, v ∈ N ↔ x v = 1 := fun v => by simp [N]
  obtain ⟨A', hA', hcard, f, len, hf⟩ := Cover22.menger (fun v w => 1 ≤ g v w) (N := N) (A := A) (B := B) (k := K)
    (fun v hv => (mN v).2 (by have := px v; have := hx v; have := (mA v).1 hv; omega))
    (disjoint_left.2 fun v h3 h4 => by have := (mA v).1 h3; have := (mB v).1 h4; have := hpe v; omega)
    (by
      intro X hXN hXB
      set Y := N.filter fun w => w ∉ X ∧ ∃ v ∈ X, 1 ≤ g v w with hY
      have c1 : (#X : ℤ) = ∑ v ∈ X, ∑ w, g v w := by
        rw [card_eq_sum_ones, Nat.cast_sum]
        refine sum_congr rfl fun v hv => ?_
        have := (mN v).1 (hXN hv)
        have := h2 v
        have h3 : e v ≠ 1 := fun h => disjoint_left.1 hXB hv ((mB v).2 h)
        have := he v
        have := ex v
        push_cast
        omega
      have c2 : (#X : ℤ) = ∑ v ∈ X, p v + ∑ v ∈ X, ∑ w, g w v := by
        rw [card_eq_sum_ones, Nat.cast_sum, ← sum_add_distrib]
        refine sum_congr rfl fun v hv => ?_
        have := (mN v).1 (hXN hv)
        have := h1 v
        push_cast
        omega
      have split : ∀ y : V → ℤ, ∑ w, y w = ∑ w ∈ X, y w + ∑ w ∈ Xᶜ, y w := fun y => (sum_add_sum_compl X y).symm
      have c3 : ∑ v ∈ X, ∑ w, g v w = ∑ v ∈ X, ∑ w ∈ X, g v w + ∑ w ∈ Xᶜ, ∑ v ∈ X, g v w := by
        rw [sum_comm (s := Xᶜ), ← sum_add_distrib]
        exact sum_congr rfl fun v _ => split _
      have c4 : ∑ v ∈ X, ∑ w ∈ X, g v w ≤ ∑ v ∈ X, ∑ w, g w v := by
        rw [sum_comm]
        exact sum_le_sum fun v _ => sum_le_sum_of_subset_of_nonneg (subset_univ _) fun w _ _ => hg w v
      have c5 : ∑ w ∈ Xᶜ, ∑ v ∈ X, g v w ≤ #Y := by
        have : (#Y : ℤ) = ∑ w ∈ Xᶜ, if w ∈ Y then 1 else 0 := by
          rw [sum_ite_mem, sum_const, nsmul_eq_mul, mul_one, inter_eq_right.2 fun w hw => mem_compl.2 (mem_filter.1 hw).2.1]
        rw [this]
        refine sum_le_sum fun w hw => ?_
        have h3 : ∑ v ∈ X, g v w ≤ ∑ v, g v w := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun v _ _ => hg v w
        split_ifs with c
        · have := h1 w
          have := hp w
          have := hx w
          omega
        · refine (sum_eq_zero fun v hv => ?_).le
          by_contra hne
          have hge : 1 ≤ g v w := by have := hg v w; omega
          exact c (mem_filter.2 ⟨(mN w).2 (by have := gx v w; have := hx w; omega), mem_compl.1 hw, v, hv, hge⟩)
      have c6 : ∑ v ∈ X, p v = #(A ∩ X) := by
        rw [card01 p X hp fun v => (px v).trans (hx v)]
        congr 2
        ext v
        simp only [mem_filter, mem_inter, mA, and_comm]
      have c7 : #(A ∩ X) ≤ #Y := by
        have : (#(A ∩ X) : ℤ) ≤ #Y := by omega
        exact_mod_cast this
      have c8 : #(A ∩ X) + #(A \ X) = #A := card_inter_add_card_sdiff A X
      have c9 : Disjoint (A \ X) (Y.filter fun w => w ∉ A) := disjoint_left.2 fun w h3 h4 => (mem_filter.1 h4).2 (mem_sdiff.1 h3).1
      -- no arc of the flow enters a vertex of `A`
      have c10 : Y.filter (fun w => w ∉ A) = Y := filter_true_of_mem fun w hw hwA => by
        obtain ⟨_, _, v, _, hv⟩ := mem_filter.1 hw
        have := h1 w
        have := single_le_sum (fun v _ => hg v w) (mem_univ v)
        have := (mA w).1 hwA
        have := hx w
        omega
      rw [c10] at c9
      rw [card_union_of_disjoint c9]
      omega)
  obtain rfl : A' = A := eq_of_subset_of_card_le hA' (by omega)
  have hBs : ∀ v ∈ B, ∃ a ∈ A, f^[len a] a = v := by
    have hinj : Set.InjOn (fun a => f^[len a] a) A := fun a ha b hb e => (hf a ha).2.2 b hb _ le_rfl _ le_rfl e
    have himg : A.image (fun a => f^[len a] a) = B := by
      refine eq_of_subset_of_card_le (fun v hv => ?_) ?_
      · obtain ⟨a, ha, rfl⟩ := mem_image.1 hv
        exact (hf a ha).2.1
      · rw [card_image_of_injOn hinj]
        omega
    intro v hv
    rw [← himg] at hv
    exact mem_image.1 hv
  let ε := A.equivFin.trans (finCongr hAK)
  have hmem : ∀ i, (ε.symm i).1 ∈ A := fun i => (ε.symm i).2
  refine ⟨fun i m => f^[m] (ε.symm i).1, fun i => len (ε.symm i).1, fun i => (hf _ (hmem i)).1, fun i j m hm m' hm' e => ?_,
    fun i => (mA _).1 (hmem i), fun i => (mB _).1 (hf _ (hmem i)).2.1, fun v hv => ?_, fun v hv => ?_⟩
  · exact ε.symm.injective (Subtype.ext ((hf _ (hmem i)).2.2 _ (hmem j) m hm m' hm' e))
  · exact ⟨ε ⟨v, (mA v).2 hv⟩, by simp⟩
  · obtain ⟨a, ha, e⟩ := hBs v ((mB v).2 hv)
    exact ⟨ε ⟨a, ha⟩, by simpa using e⟩

/-- The arcs of the network: through a vertex, along the graph, from the source to a class, from a class to a first vertex, from a last
vertex to its class, from a class to the sink, and the return arc. -/
abbrev Arc (V : Type*) {Λ Λ' : Type*} (M : Finset Λ) (M' : Finset Λ') := V ⊕ (V × V) ⊕ ↥M ⊕ V ⊕ V ⊕ ↥M' ⊕ Unit

/-- Data on the arcs of the network. -/
def onArc {V Λ Λ' X : Type*} (M : Finset Λ) (M' : Finset Λ') (x : V → X) (g : V → V → X) (y : Λ → X) (p e : V → X) (z : Λ' → X) (k : X) :
    Arc V M M' → X
  | .inl v => x v
  | .inr (.inl q) => g q.1 q.2
  | .inr (.inr (.inl c)) => y c.1
  | .inr (.inr (.inr (.inl v))) => p v
  | .inr (.inr (.inr (.inr (.inl v)))) => e v
  | .inr (.inr (.inr (.inr (.inr (.inl c))))) => z c.1
  | .inr (.inr (.inr (.inr (.inr (.inr _))))) => k

/-- The tail of an arc. -/
def src (α : V → Λ) (M : Finset Λ) (M' : Finset Λ') : Arc V M M' → Node V Λ Λ' :=
  onArc M M' .i (fun v _ => .o v) (fun _ => .S) (fun v => .s (α v)) .o .t .T

/-- The head of an arc. -/
def tgt (β : V → Λ') (M : Finset Λ) (M' : Finset Λ') : Arc V M M' → Node V Λ Λ' :=
  onArc M M' .o (fun _ w => .i w) .s .i (fun v => .t (β v)) (fun _ => .T) .S

omit [DecidableEq V] [DecidableEq Λ] [DecidableEq Λ'] in
theorem sum_arc {M : Finset Λ} {M' : Finset Λ'} (φ : Arc V M M' → ℤ) : ∑ e, φ e = ∑ v, φ (.inl v) + ∑ q, φ (.inr (.inl q))
    + ∑ c, φ (.inr (.inr (.inl c))) + ∑ v, φ (.inr (.inr (.inr (.inl v)))) + ∑ v, φ (.inr (.inr (.inr (.inr (.inl v)))))
    + ∑ c, φ (.inr (.inr (.inr (.inr (.inr (.inl c)))))) + φ (.inr (.inr (.inr (.inr (.inr (.inr ())))))) := by
  simp only [Fintype.sum_sum_type, univ_unique, sum_singleton, add_assoc]

/-- Conservation at the six kinds of nodes. -/
theorem conserve {α : V → Λ} {β : V → Λ'} {M : Finset Λ} {M' : Finset Λ'} {f : Arc V M M' → ℤ}
    (h : ∀ n, (∑ e, if src α M M' e = n then f e else 0) = ∑ e, if tgt β M M' e = n then f e else 0) :
    (∀ v, f (.inl v) = f (.inr (.inr (.inr (.inl v)))) + ∑ w, f (.inr (.inl (w, v)))) ∧
    (∀ v, f (.inl v) = ∑ w, f (.inr (.inl (v, w))) + f (.inr (.inr (.inr (.inr (.inl v)))))) ∧
    (∀ c : ↥M, f (.inr (.inr (.inl c))) = ∑ v, if α v = c.1 then f (.inr (.inr (.inr (.inl v)))) else 0) ∧
    (∀ c : ↥M', f (.inr (.inr (.inr (.inr (.inr (.inl c)))))) = ∑ v, if β v = c.1 then f (.inr (.inr (.inr (.inr (.inl v))))) else 0) ∧
    (∑ c, f (.inr (.inr (.inl c))) = f (.inr (.inr (.inr (.inr (.inr (.inr ()))))))) ∧
    ∑ c, f (.inr (.inr (.inr (.inr (.inr (.inl c)))))) = f (.inr (.inr (.inr (.inr (.inr (.inr ())))))) := by
  have key : ∀ n, _ := fun n => (sum_arc _).symm.trans ((h n).trans (sum_arc _))
  simp only [src, tgt, onArc] at key
  refine ⟨fun v => ?_, fun v => ?_, fun c => ?_, fun c => ?_, ?_, ?_⟩
  · have h1 := key (.i v)
    simp only [Node.i.injEq, reduceCtorEq, ite_false, sum_const_zero, Fintype.sum_prod_type, sum_ite_eq', mem_univ, ite_true, add_zero,
      zero_add] at h1
    omega
  · have h1 := key (.o v)
    simp only [Node.o.injEq, reduceCtorEq, ite_false, sum_const_zero, Fintype.sum_prod_type_right, sum_ite_eq', mem_univ, ite_true, add_zero,
      zero_add] at h1
    omega
  · have h1 := key (.s c.1)
    simp only [Node.s.injEq, reduceCtorEq, ite_false, sum_const_zero, ← Subtype.ext_iff, sum_ite_eq', mem_univ, ite_true, add_zero,
      zero_add] at h1
    exact h1.symm
  · have h1 := key (.t c.1)
    simp only [Node.t.injEq, reduceCtorEq, ite_false, sum_const_zero, ← Subtype.ext_iff, sum_ite_eq', mem_univ, ite_true, add_zero,
      zero_add] at h1
    exact h1
  · have h1 := key .S
    simpa only [reduceCtorEq, ite_false, sum_const_zero, ite_true, add_zero, zero_add] using h1
  · have h1 := key .T
    simpa only [reduceCtorEq, ite_false, sum_const_zero, ite_true, add_zero, zero_add] using h1.symm

omit [Fintype V] [DecidableEq V] [DecidableEq Λ'] in
theorem cut_classes {M : Finset Λ} (y z : Λ → ℕ) (W : Λ → Bool) (S : Bool) :
    (∑ c : ↥M, ((if S = true ∧ W c.1 = false then (y c.1 : ℤ) else 0) - if S = false ∧ W c.1 = true then (z c.1 : ℤ) else 0))
      = if S = true then ∑ c ∈ M \ M.filter (fun c => W c = true), (y c : ℤ) else - ∑ c ∈ M.filter (fun c => W c = true), (z c : ℤ) := by
  rw [sum_coe_sort M fun c => ((if S = true ∧ W c = false then (y c : ℤ) else 0) - if S = false ∧ W c = true then (z c : ℤ) else 0)]
  rcases Bool.eq_false_or_eq_true S with h | h
  · rw [← filter_not]
    simp [h, sum_filter]
  · simp [h, sum_filter]

omit [DecidableEq Λ] [DecidableEq Λ'] in
/-- The links from the classes to the first vertices (and, with the signs exchanged, from the last vertices to their classes). -/
theorem cut_links {A : Finset V} (C : ℤ) (a : V → ℕ) (W W' : V → Bool) (h : ∀ v ∈ A, W v = true → W' v = true) :
    (∑ v, ((if W v = true ∧ W' v = false then (if v ∈ A then C else 0) else 0)
      - if W v = false ∧ W' v = true then (if v ∈ A then (a v : ℤ) else 0) else 0))
      = - ∑ v ∈ A.filter fun v => W v = false ∧ W' v = true, (a v : ℤ) := by
  have h1 : ∑ v ∈ A.filter (fun v => W v = false ∧ W' v = true), (a v : ℤ)
      = ∑ v, if v ∈ A then (if W v = false ∧ W' v = true then (a v : ℤ) else 0) else 0 := by
    rw [sum_filter, sum_ite_mem, univ_inter]
  rw [h1, ← sum_neg_distrib]
  refine sum_congr rfl fun v _ => ?_
  by_cases hv : v ∈ A
  · have := h v hv
    rcases Bool.eq_false_or_eq_true (W v) with c1 | c1
    · simp [hv, c1, this c1]
    · simp [hv, c1]
  · simp [hv]

/-- **Disjoint paths with quotas.** `A`, `B`: possible first and last vertices, in classes `α`, `β` out of `M`, `M'`. A cut is given by two sets
`Xi`, `Xo` of vertices ("inside" with their first, their second copy) and the sets `Ps`, `Pe` of classes inside, such that no unlimited arc
goes out; its vertices are those of `Xi \ Xo`. The four conditions are the four positions of source and sink. -/
theorem linkage (R : V → V → Prop) (A B : Finset V) (hAB : Disjoint A B) (α : V → Λ) (β : V → Λ') (M : Finset Λ) (M' : Finset Λ')
    (hα : ∀ v ∈ A, α v ∈ M) (hβ : ∀ v ∈ B, β v ∈ M') (a b : V → ℕ) (lo hi : Λ → ℕ) (lo' hi' : Λ' → ℕ) (hlo : ∀ c, lo c ≤ hi c)
    (hlo' : ∀ c, lo' c ≤ hi' c) (K : ℕ)
    (hcut : ∀ (Xi Xo : Finset V) (Ps : Finset Λ) (Pe : Finset Λ'), Ps ⊆ M → Pe ⊆ M' → (∀ v ∈ Xo, ∀ w, R v w → w ∈ Xi) →
      (∀ v ∈ A, α v ∈ Ps → v ∈ Xi) → (∀ v ∈ B, v ∈ Xo → β v ∈ Pe) → ∀ d, d = (∑ v ∈ A.filter fun v => v ∈ Xi ∧ α v ∉ Ps, a v)
        + ∑ v ∈ B.filter fun v => v ∉ Xo ∧ β v ∈ Pe, b v →
      ∑ c ∈ Ps, lo c + d ≤ #(Xi \ Xo) + ∑ c ∈ Pe, hi' c ∧
      d + ∑ c ∈ M' \ Pe, lo' c ≤ #(Xi \ Xo) + ∑ c ∈ M \ Ps, hi c ∧
      K + d ≤ #(Xi \ Xo) + ∑ c ∈ M \ Ps, hi c + ∑ c ∈ Pe, hi' c ∧
      ∑ c ∈ Ps, lo c + d + ∑ c ∈ M' \ Pe, lo' c ≤ #(Xi \ Xo) + K) :
    ∃ (q : Fin K → ℕ → V) (len : Fin K → ℕ), (∀ i, ∀ m < len i, R (q i m) (q i (m + 1))) ∧
      (∀ i j, ∀ m ≤ len i, ∀ m' ≤ len j, q i m = q j m' → i = j) ∧ (∀ i, q i 0 ∈ A) ∧ (∀ i, q i (len i) ∈ B) ∧
      (∀ v ∈ A, 1 ≤ a v → ∃ i, q i 0 = v) ∧ (∀ v ∈ B, 1 ≤ b v → ∃ i, q i (len i) = v) ∧
      (∀ c ∈ M, lo c ≤ #(univ.filter fun i => α (q i 0) = c) ∧ #(univ.filter fun i => α (q i 0) = c) ≤ hi c) ∧
      ∀ c ∈ M', lo' c ≤ #(univ.filter fun i => β (q i (len i)) = c) ∧ #(univ.filter fun i => β (q i (len i)) = c) ≤ hi' c := by
  classical
  -- "All links have capacity exceeding ..."
  let C : ℤ := (∑ c ∈ M, (lo c : ℤ)) + (∑ v, (a v : ℤ)) + (∑ v, (b v : ℤ)) + (∑ c ∈ M', (lo' c : ℤ)) + K
  let l : Arc V M M' → ℤ := onArc M M' (fun _ => 0) (fun _ _ => 0) (fun c => (lo c : ℤ)) (fun v => if v ∈ A then (a v : ℤ) else 0)
    (fun v => if v ∈ B then (b v : ℤ) else 0) (fun c => (lo' c : ℤ)) K
  let u : Arc V M M' → ℤ := onArc M M' (fun _ => 1) (fun v w => if R v w then C else 0) (fun c => (hi c : ℤ)) (fun v => if v ∈ A then C else 0)
    (fun v => if v ∈ B then C else 0) (fun c => (hi' c : ℤ)) K
  have n1 : 0 ≤ ∑ c ∈ M, (lo c : ℤ) := sum_nonneg fun _ _ => by positivity
  have n2 : 0 ≤ ∑ v, (a v : ℤ) := sum_nonneg fun _ _ => by positivity
  have n3 : 0 ≤ ∑ v, (b v : ℤ) := sum_nonneg fun _ _ => by positivity
  have n4 : 0 ≤ ∑ c ∈ M', (lo' c : ℤ) := sum_nonneg fun _ _ => by positivity
  have eC : C = (∑ c ∈ M, (lo c : ℤ)) + (∑ v, (a v : ℤ)) + (∑ v, (b v : ℤ)) + (∑ c ∈ M', (lo' c : ℤ)) + K := rfl
  clear_value C
  have hC : 0 ≤ C := by omega
  have aC : ∀ v, (a v : ℤ) ≤ C := fun v => by
    have h : (a v : ℤ) ≤ ∑ v, (a v : ℤ) := single_le_sum (f := fun v => (a v : ℤ)) (fun _ _ => by positivity) (mem_univ v)
    omega
  have bC : ∀ v, (b v : ℤ) ≤ C := fun v => by
    have h : (b v : ℤ) ≤ ∑ v, (b v : ℤ) := single_le_sum (f := fun v => (b v : ℤ)) (fun _ _ => by positivity) (mem_univ v)
    omega
  have hlu : ∀ e, l e ≤ u e := by
    rintro (v | ⟨v, w⟩ | c | v | v | c | _)
    · exact zero_le_one
    · show (0 : ℤ) ≤ if R v w then C else 0
      split_ifs <;> omega
    · exact Nat.cast_le.2 (hlo c.1)
    · show (if v ∈ A then (a v : ℤ) else 0) ≤ if v ∈ A then C else 0
      split_ifs <;> [exact aC v; exact le_rfl]
    · show (if v ∈ B then (b v : ℤ) else 0) ≤ if v ∈ B then C else 0
      split_ifs <;> [exact bC v; exact le_rfl]
    · exact Nat.cast_le.2 (hlo' c.1)
    · exact le_rfl
  have l0 : ∀ e, 0 ≤ l e := by
    rintro (v | ⟨v, w⟩ | c | v | v | c | _)
    · exact le_rfl
    · exact le_rfl
    · exact Nat.cast_nonneg _
    · show (0 : ℤ) ≤ if v ∈ A then (a v : ℤ) else 0
      split_ifs <;> positivity
    · show (0 : ℤ) ≤ if v ∈ B then (b v : ℤ) else 0
      split_ifs <;> positivity
    · exact Nat.cast_nonneg _
    · exact Nat.cast_nonneg _
  have u0 : ∀ e, 0 ≤ u e := fun e => (l0 e).trans (hlu e)
  have ltot : ∑ e, l e ≤ C := by
    rw [sum_arc]
    simp only [l, onArc, sum_const_zero, zero_add]
    rw [sum_coe_sort M fun c => (lo c : ℤ), sum_coe_sort M' fun c => (lo' c : ℤ)]
    have h1 : ∑ v, (if v ∈ A then (a v : ℤ) else 0) ≤ ∑ v, (a v : ℤ) := sum_le_sum fun v _ => by split_ifs <;> [exact le_rfl; positivity]
    have h2 : ∑ v, (if v ∈ B then (b v : ℤ) else 0) ≤ ∑ v, (b v : ℤ) := sum_le_sum fun v _ => by split_ifs <;> [exact le_rfl; positivity]
    omega
  obtain ⟨f, f1, f2⟩ := circulation (src α M M') (tgt β M M') l u hlu (by
    intro U
    -- "An outbound large link suffices whenever present."
    have big : ∀ e, U (src α M M' e) = true → U (tgt β M M' e) = false → u e = C → 0 ≤ slack (src α M M') (tgt β M M') l u U := by
      intro e e1 e2 e3
      unfold slack
      rw [sum_sub_distrib]
      have h1 : (if U (src α M M' e) = true ∧ U (tgt β M M' e) = false then u e else 0)
          ≤ ∑ e, if U (src α M M' e) = true ∧ U (tgt β M M' e) = false then u e else 0 :=
        single_le_sum (f := fun e => if U (src α M M' e) = true ∧ U (tgt β M M' e) = false then u e else 0)
          (fun e _ => by split_ifs <;> [exact u0 e; exact le_rfl]) (mem_univ e)
      rw [ite_eq_left ⟨e1, e2⟩] at h1
      have h2 : (∑ e, if U (src α M M' e) = false ∧ U (tgt β M M' e) = true then l e else 0) ≤ ∑ e, l e :=
        sum_le_sum fun e _ => by split_ifs <;> [exact le_rfl; exact l0 e]
      omega
    by_cases b1 : ∃ v w, R v w ∧ U (.o v) = true ∧ U (.i w) = false
    · obtain ⟨v, w, h1, h2, h3⟩ := b1
      exact big (.inr (.inl (v, w))) h2 h3 (ite_eq_left h1)
    by_cases b2 : ∃ v ∈ A, U (.s (α v)) = true ∧ U (.i v) = false
    · obtain ⟨v, h1, h2, h3⟩ := b2
      exact big (.inr (.inr (.inr (.inl v)))) h2 h3 (ite_eq_left h1)
    by_cases b3 : ∃ v ∈ B, U (.o v) = true ∧ U (.t (β v)) = false
    · obtain ⟨v, h1, h2, h3⟩ := b3
      exact big (.inr (.inr (.inr (.inr (.inl v))))) h2 h3 (ite_eq_left h1)
    push Not at b1 b2 b3
    simp only [ne_eq, Bool.not_eq_false] at b1 b2 b3
    have cut := hcut (univ.filter fun v => U (.i v) = true) (univ.filter fun v => U (.o v) = true) (M.filter fun c => U (.s c) = true)
      (M'.filter fun c => U (.t c) = true) (filter_subset _ _) (filter_subset _ _)
      (fun v hv w hw => mem_filter.2 ⟨mem_univ _, b1 v w hw (mem_filter.1 hv).2⟩)
      (fun v hv hv' => mem_filter.2 ⟨mem_univ _, b2 v hv (mem_filter.1 hv').2⟩)
      (fun v hv hv' => mem_filter.2 ⟨hβ v hv, b3 v hv (mem_filter.1 hv').2⟩) _ rfl
    -- the kinds of arcs
    have s1 : (∑ v, ((if U (.i v) = true ∧ U (.o v) = false then (1 : ℤ) else 0) - if U (.i v) = false ∧ U (.o v) = true then 0 else 0))
        = #((univ.filter fun v => U (.i v) = true) \ univ.filter fun v => U (.o v) = true) := by
      have : (univ.filter fun v => U (.i v) = true) \ univ.filter (fun v => U (.o v) = true)
          = univ.filter fun v => U (.i v) = true ∧ U (.o v) = false := by ext v; simp
      rw [this, card_filter, Nat.cast_sum]
      refine sum_congr rfl fun v _ => ?_
      rw [ite_self, sub_zero]
      split_ifs <;> rfl
    have s2 : (∑ q : V × V, ((if U (.o q.1) = true ∧ U (.i q.2) = false then (if R q.1 q.2 then C else 0) else 0)
        - if U (.o q.1) = false ∧ U (.i q.2) = true then 0 else 0)) = 0 := by
      refine sum_eq_zero fun q _ => ?_
      rw [ite_self, sub_zero]
      split_ifs with h1 h2
      · exact absurd (b1 _ _ h2 h1.1) (by rw [h1.2]; exact Bool.false_ne_true)
      · rfl
      · rfl
    have s4 := cut_links (A := A) C a (fun v => U (.s (α v))) (fun v => U (.i v)) b2
    have s5 := cut_links (A := B) C b (fun v => U (.o v)) (fun v => U (.t (β v))) b3
    have s3 := cut_classes (M := M) hi lo (fun c => U (.s c)) (U .S)
    have s6 : (∑ c : ↥M', ((if U (.t c.1) = true ∧ U .T = false then (hi' c.1 : ℤ) else 0)
        - if U (.t c.1) = false ∧ U .T = true then (lo' c.1 : ℤ) else 0)) =
        - ∑ c : ↥M', ((if U .T = true ∧ U (.t c.1) = false then (lo' c.1 : ℤ) else 0)
        - if U .T = false ∧ U (.t c.1) = true then (hi' c.1 : ℤ) else 0) := by
      rw [← sum_neg_distrib]
      refine sum_congr rfl fun c _ => ?_
      rw [neg_sub]
      simp only [and_comm]
    rw [cut_classes (M := M') lo' hi' (fun c => U (.t c)) (U .T)] at s6
    have d1 : (A.filter fun v => v ∈ univ.filter (fun v => U (.i v) = true) ∧ α v ∉ M.filter fun c => U (.s c) = true)
        = A.filter fun v => U (.s (α v)) = false ∧ U (.i v) = true := by
      refine filter_congr fun v hv => ?_
      simp [hα v hv, and_comm]
    have d2 : (B.filter fun v => v ∉ univ.filter (fun v => U (.o v) = true) ∧ β v ∈ M'.filter fun c => U (.t c) = true)
        = B.filter fun v => U (.o v) = false ∧ U (.t (β v)) = true := by
      refine filter_congr fun v hv => ?_
      simp [hβ v hv]
    rw [d1, d2] at cut
    unfold slack
    rw [sum_arc]
    simp only [src, tgt, l, u, onArc]
    rw [s1, s2, s3, s4, s5, s6]
    obtain ⟨k1, k2, k3, k4⟩ := cut
    zify at k1 k2 k3 k4
    rcases Bool.eq_false_or_eq_true (U .S) with c1 | c1 <;> rcases Bool.eq_false_or_eq_true (U .T) with c2 | c2 <;>
      simp only [c1, c2, ite_true, ite_false, Bool.false_eq_true, Bool.true_eq_false, and_true, and_false] <;> linarith)
  obtain ⟨ci, co, cs, ct, cS, cT⟩ := conserve f2
  -- the flow
  have κ : f (.inr (.inr (.inr (.inr (.inr (.inr ())))))) = K := le_antisymm (f1 (.inr (.inr (.inr (.inr (.inr (.inr ()))))))).2
    (f1 (.inr (.inr (.inr (.inr (.inr (.inr ()))))))).1
  rw [κ] at cS cT
  have bg : ∀ v w, 0 ≤ f (.inr (.inl (v, w))) ∧ (1 ≤ f (.inr (.inl (v, w))) → R v w) := fun v w => by
    have h1 := f1 (.inr (.inl (v, w)))
    refine ⟨h1.1, fun h2 => ?_⟩
    by_contra hR
    have h3 : u (.inr (.inl (v, w))) = 0 := ite_eq_right hR
    omega
  have bp : ∀ v, 0 ≤ f (.inr (.inr (.inr (.inl v)))) ∧ (1 ≤ f (.inr (.inr (.inr (.inl v)))) → v ∈ A) ∧
      (v ∈ A → (a v : ℤ) ≤ f (.inr (.inr (.inr (.inl v))))) := fun v => by
    have h1 := f1 (.inr (.inr (.inr (.inl v))))
    refine ⟨(l0 _).trans h1.1, fun h2 => ?_, fun hv => ?_⟩
    · by_contra hR
      have h3 : u (.inr (.inr (.inr (.inl v)))) = 0 := ite_eq_right hR
      omega
    · have h3 : l (.inr (.inr (.inr (.inl v)))) = a v := ite_eq_left hv
      omega
  have be : ∀ v, 0 ≤ f (.inr (.inr (.inr (.inr (.inl v))))) ∧ (1 ≤ f (.inr (.inr (.inr (.inr (.inl v))))) → v ∈ B) ∧
      (v ∈ B → (b v : ℤ) ≤ f (.inr (.inr (.inr (.inr (.inl v)))))) := fun v => by
    have h1 := f1 (.inr (.inr (.inr (.inr (.inl v)))))
    refine ⟨(l0 _).trans h1.1, fun h2 => ?_, fun hv => ?_⟩
    · by_contra hR
      have h3 : u (.inr (.inr (.inr (.inr (.inl v))))) = 0 := ite_eq_right hR
      omega
    · have h3 : l (.inr (.inr (.inr (.inr (.inl v))))) = b v := ite_eq_left hv
      omega
  have hx : ∀ v, f (.inl v) ≤ 1 := fun v => (f1 (.inl v)).2
  have ls := fun c : ↥M => f1 (.inr (.inr (.inl c)))
  have lt := fun c : ↥M' => f1 (.inr (.inr (.inr (.inr (.inr (.inl c))))))
  have ls : ∀ c : ↥M, (lo c.1 : ℤ) ≤ f (.inr (.inr (.inl c))) ∧ f (.inr (.inr (.inl c))) ≤ hi c.1 := ls
  have lt : ∀ c : ↥M', (lo' c.1 : ℤ) ≤ f (.inr (.inr (.inr (.inr (.inr (.inl c)))))) ∧
      f (.inr (.inr (.inr (.inr (.inr (.inl c)))))) ≤ hi' c.1 := lt
  generalize hx' : (fun v => f (.inl v)) = x at *
  generalize hg' : (fun v w => f (.inr (.inl (v, w)))) = g at *
  generalize hp' : (fun v => f (.inr (.inr (.inr (.inl v))))) = p at *
  generalize he' : (fun v => f (.inr (.inr (.inr (.inr (.inl v)))))) = e at *
  replace hx' : ∀ v, f (.inl v) = x v := fun v => congrFun hx' v
  replace hg' : ∀ v w, f (.inr (.inl (v, w))) = g v w := fun v w => congrFun (congrFun hg' v) w
  replace hp' : ∀ v, f (.inr (.inr (.inr (.inl v)))) = p v := fun v => congrFun hp' v
  replace he' : ∀ v, f (.inr (.inr (.inr (.inr (.inl v))))) = e v := fun v => congrFun he' v
  simp only [hx', hg', hp', he'] at ci co cs ct bg bp be hx
  have hpK : ∑ v, p v = K := by
    rw [← cS, sum_congr rfl fun c _ => cs c, sum_comm]
    refine sum_congr rfl fun v _ => ?_
    rw [sum_coe_sort M fun c => if α v = c then p v else 0, sum_ite_eq]
    split_ifs with c
    · rfl
    · by_contra hne
      exact c (hα v ((bp v).2.1 (by have := (bp v).1; omega)))
  have heK : ∑ v, e v = K := by
    rw [← cT, sum_congr rfl fun c _ => ct c, sum_comm]
    refine sum_congr rfl fun v _ => ?_
    rw [sum_coe_sort M' fun c => if β v = c then e v else 0, sum_ite_eq]
    split_ifs with c
    · rfl
    · by_contra hne
      exact c (hβ v ((be v).2.1 (by have := (be v).1; omega)))
  obtain ⟨q, len, q1, q2, q3, q4, q5, q6⟩ := paths_of_flow x p e g hx (fun v => (bp v).1) (fun v => (be v).1) (fun v w => (bg v w).1) ci co
    hpK heK fun v => by
      by_contra! hne
      exact disjoint_left.1 hAB ((bp v).2.1 (by have := (bp v).1; omega)) ((be v).2.1 (by have := (be v).1; omega))
  have p1 : ∀ v, p v ≤ 1 := fun v => by
    have := ci v; have := hx v; have := sum_nonneg fun w (_ : w ∈ univ) => (bg w v).1; omega
  have e1 : ∀ v, e v ≤ 1 := fun v => by
    have := co v; have := hx v; have := sum_nonneg fun w (_ : w ∈ univ) => (bg v w).1; omega
  have cnt : ∀ (y : V → ℤ) (z : Fin K → V) (D : V → Prop) [DecidablePred D], Function.Injective z → (∀ i, y (z i) = 1) →
      (∀ v, y v = 0 ∨ ∃ i, z i = v) → (#(univ.filter fun i => D (z i)) : ℤ) = ∑ v, if D v then y v else 0 := by
    intro y z D _ hz h1 h2
    rw [card_eq_sum_ones, Nat.cast_sum, sum_filter, ← sum_subset (subset_univ (univ.image z)) fun v _ hv => ?_, sum_image fun _ _ _ _ h => hz h]
    · exact sum_congr rfl fun i _ => by rw [h1 i]; simp
    · rcases h2 v with h | ⟨i, rfl⟩
      · simp [h]
      · exact absurd (mem_image_of_mem z (mem_univ i)) hv
  refine ⟨q, len, fun i m hm => (bg _ _).2 (q1 i m hm), q2, fun i => (bp _).2.1 (q3 i).ge, fun i => (be _).2.1 (q4 i).ge, fun v hv h => ?_,
    fun v hv h => ?_, fun c hc => ?_, fun c hc => ?_⟩
  · exact q5 v (by have := (bp v).2.2 hv; have := p1 v; omega)
  · exact q6 v (by have := (be v).2.2 hv; have := e1 v; omega)
  · have h1 := cnt p (fun i => q i 0) (fun v => α v = c) (fun i j h => q2 i j 0 (Nat.zero_le _) 0 (Nat.zero_le _) h) q3 fun v => by
      rcases (show p v = 0 ∨ p v = 1 by have := (bp v).1; have := p1 v; omega) with h | h
      · exact Or.inl h
      · exact Or.inr (q5 v h)
    rw [← cs ⟨c, hc⟩] at h1
    have h2 := ls ⟨c, hc⟩
    constructor
    · exact_mod_cast h2.1.trans h1.ge
    · exact_mod_cast h1.le.trans h2.2
  · have h1 := cnt e (fun i => q i (len i)) (fun v => β v = c) (fun i j h => q2 i j _ le_rfl _ le_rfl h) q4 fun v => by
      rcases (show e v = 0 ∨ e v = 1 by have := (be v).1; have := e1 v; omega) with h | h
      · exact Or.inl h
      · exact Or.inr (q6 v h)
    rw [← ct ⟨c, hc⟩] at h1
    have h2 := lt ⟨c, hc⟩
    constructor
    · exact_mod_cast h2.1.trans h1.ge
    · exact_mod_cast h1.le.trans h2.2

end Linkage

end Heptagon.Cover21
