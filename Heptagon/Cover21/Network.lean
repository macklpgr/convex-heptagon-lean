/-
Copyright (c) 2026 Wilhelm Klopp. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AI systems (Claude, by Anthropic), directed by Wilhelm Klopp
-/
module

public import Heptagon.Cover21.Flow

/-!
# The slope network with quotas

After "Twenty-one points meet every six-cup, and ES(7) at most 66" (hexagonmath.org/2612.07818); section 3 of check/proof.md.

`exists_paths_quota` is `Cover22.exists_paths` (the network without any geometry) with prescribed bounds at its ends: `F` is a set of sequences
`e 0, …, e L` of points along which the numbers `r (e s) (e (s+1))` increase; their first (last) points are in classes `α` (`β`). There are
exactly `K` paths, for every class the number of paths that begin (end) in it lies between two bounds, and every point `x` with `1 ≤ a x`
(`1 ≤ b x`) is the first (last) point of a path. The assumption is the cut condition: `X` are the first points "inside", `Y` the last points
"inside", `Ps`, `Pe` the classes "inside", and `T` is any set of points that meets all members of `F` that begin in `X` and end outside `Y`.
-/

@[expose] public section

open Finset

namespace Heptagon.Cover21

open Cover22

variable {P Λ Λ' : Type*} [Fintype P] [DecidableEq P] [DecidableEq Λ] [DecidableEq Λ']

theorem exists_paths_quota (r : P → P → ℕ) {L : ℕ} (hL : L ≠ 0) (F : Set (ℕ → P))
    (hF : ∀ e ∈ F, ∀ s, s + 2 ≤ L → r (e s) (e (s + 1)) < r (e (s + 1)) (e (s + 2)))
    (α : P → Λ) (β : P → Λ') (M : Finset Λ) (M' : Finset Λ') (hα : ∀ e ∈ F, α (e 0) ∈ M) (hβ : ∀ e ∈ F, β (e L) ∈ M')
    (S S' : Finset P) (hS : ∀ x, x ∈ S ↔ ∃ e ∈ F, e 0 = x) (hS' : ∀ x, x ∈ S' ↔ ∃ e ∈ F, e L = x)
    (a b : P → ℕ) (lo hi : Λ → ℕ) (lo' hi' : Λ' → ℕ) (hlo : ∀ c, lo c ≤ hi c) (hlo' : ∀ c, lo' c ≤ hi' c) (K : ℕ)
    (hcut : ∀ X ⊆ S, ∀ Y ⊆ S', ∀ Ps ⊆ M, ∀ Pe ⊆ M', (∀ x ∈ S, α x ∈ Ps → x ∈ X) → (∀ y ∈ Y, β y ∈ Pe) →
      ∀ T : Finset P, (∀ e ∈ F, e 0 ∈ X → e L ∉ Y → ∃ s ≤ L, e s ∈ T) →
      ∀ d, d = ∑ x ∈ X.filter (fun x => α x ∉ Ps), a x + ∑ y ∈ S'.filter (fun y => y ∉ Y ∧ β y ∈ Pe), b y →
      ∑ c ∈ Ps, lo c + d ≤ #T + ∑ c ∈ Pe, hi' c ∧
      d + ∑ c ∈ M' \ Pe, lo' c ≤ #T + ∑ c ∈ M \ Ps, hi c ∧
      K + d ≤ #T + ∑ c ∈ M \ Ps, hi c + ∑ c ∈ Pe, hi' c ∧
      ∑ c ∈ Ps, lo c + d + ∑ c ∈ M' \ Pe, lo' c ≤ #T + K) :
    ∃ d : Fin K → ℕ → P,
      (∀ i, ∀ s < L, ∃ e ∈ F, e s = d i s ∧ e (s + 1) = d i (s + 1)) ∧
      (∀ i, ∀ s, s + 2 ≤ L → r (d i s) (d i (s + 1)) < r (d i (s + 1)) (d i (s + 2))) ∧
      (∀ i j, i ≠ j → d i 0 ≠ d j 0 ∧ d i L ≠ d j L ∧ ∀ s, s + 2 ≤ L → d i (s + 1) = d j (s + 1) →
        r (d i (s + 1)) (d i (s + 2)) ≤ r (d j s) (d j (s + 1)) ∨
        r (d j (s + 1)) (d j (s + 2)) ≤ r (d i s) (d i (s + 1))) ∧
      (∀ x ∈ S, 1 ≤ a x → ∃ i, d i 0 = x) ∧ (∀ x ∈ S', 1 ≤ b x → ∃ i, d i L = x) ∧
      (∀ c ∈ M, lo c ≤ #(univ.filter fun i => α (d i 0) = c) ∧ #(univ.filter fun i => α (d i 0) = c) ≤ hi c) ∧
      ∀ c ∈ M', lo' c ≤ #(univ.filter fun i => β (d i L) = c) ∧ #(univ.filter fun i => β (d i L) = c) ≤ hi' c := by
  classical
  obtain ⟨m, hm⟩ : ∃ m, ∀ v w, r v w < m :=
    ⟨(univ.sup fun q : P × P => r q.1 q.2) + 1, fun v w =>
      Nat.lt_succ_of_le (le_sup (f := fun q : P × P => r q.1 q.2) (mem_univ (v, w)))⟩
  let U : ℕ → P → P → Prop := fun s v w => s < L ∧ ∃ e ∈ F, e s = v ∧ e (s + 1) = w
  let V := Fin (L + 1) × P × Fin (m + 1)
  let co : V → ℕ × P × ℕ := fun v => (v.1, v.2.1, v.2.2)
  let st : P → V := fun x => (0, x, 0)
  let en : P → V := fun x => (Fin.last L, x, Fin.last m)
  have st_inj : Function.Injective st := fun x y h => congrArg (fun v : V => v.2.1) h
  have en_inj : Function.Injective en := fun x y h => congrArg (fun v : V => v.2.1) h
  let A : Finset V := S.map ⟨st, st_inj⟩
  let B : Finset V := S'.map ⟨en, en_inj⟩
  have hA : ∀ v, v ∈ A ↔ ∃ x ∈ S, st x = v := fun v => by simp [A]
  have hB : ∀ v, v ∈ B ↔ ∃ x ∈ S', en x = v := fun v => by simp [B]
  obtain ⟨q, len, q1, q2, q3, q4, q5, q6, q7, q8⟩ := linkage (fun v w => Arrow r U m (co v) (co w)) A B
    (disjoint_left.2 fun v h1 h2 => by
      obtain ⟨x, _, rfl⟩ := (hA v).1 h1
      obtain ⟨y, _, h⟩ := (hB _).1 h2
      have h3 : L = 0 := congrArg (fun v : V => (v.1 : ℕ)) h
      exact hL h3)
    (fun v => α v.2.1) (fun v => β v.2.1) M M'
    (fun v hv => by
      obtain ⟨x, hx, rfl⟩ := (hA v).1 hv
      obtain ⟨e, he, rfl⟩ := (hS x).1 hx
      exact hα e he)
    (fun v hv => by
      obtain ⟨x, hx, rfl⟩ := (hB v).1 hv
      obtain ⟨e, he, rfl⟩ := (hS' x).1 hx
      exact hβ e he)
    (fun v => a v.2.1) (fun v => b v.2.1) lo hi lo' hi' hlo hlo' K (by
      intro Xi Xo Ps Pe hPs hPe c1 c2 c3 d hd
      let X := S.filter fun x => st x ∈ Xi
      let Y := S'.filter fun x => en x ∈ Xo
      have hT : #((Xi \ Xo).image fun v => v.2.1) ≤ #(Xi \ Xo) := card_image_le
      obtain ⟨k1, k2, k3, k4⟩ := hcut X (filter_subset _ _) Y (filter_subset _ _) Ps hPs Pe hPe
        (fun x hx hxP => mem_filter.2 ⟨hx, c2 _ ((hA _).2 ⟨x, hx, rfl⟩) hxP⟩)
        (fun y hy => c3 _ ((hB _).2 ⟨y, (mem_filter.1 hy).1, rfl⟩) (mem_filter.1 hy).2)
        ((Xi \ Xo).image fun v => v.2.1) (by
          intro e he h0 hLY
          by_contra! hno
          have pass : ∀ s (hs : s ≤ L) g (hg : g ≤ m), ((⟨s, by omega⟩, e s, ⟨g, by omega⟩) : V) ∈ Xi →
              ((⟨s, by omega⟩, e s, ⟨g, by omega⟩) : V) ∈ Xo := by
            intro s hs g hg h
            by_contra h'
            exact hno s hs (mem_image.2 ⟨_, mem_sdiff.2 ⟨h, h'⟩, rfl⟩)
          have up : ∀ s (hs : s ≤ L) g n (hg : g + n ≤ m), ((⟨s, by omega⟩, e s, ⟨g, by omega⟩) : V) ∈ Xi →
              ((⟨s, by omega⟩, e s, ⟨g + n, by omega⟩) : V) ∈ Xi := by
            intro s hs g n
            induction n with
            | zero => exact fun _ h => h
            | succ n ih =>
              intro hg h
              exact c1 _ (pass s hs _ (by omega) (ih (by omega) h)) _ (Or.inl ⟨rfl, rfl, rfl, by simp only [co]; omega⟩)
          have all : ∀ s (hs : s ≤ L), ∃ hg : ent r e s ≤ m, ((⟨s, by omega⟩, e s, ⟨ent r e s, by omega⟩) : V) ∈ Xi := by
            intro s
            induction s with
            | zero => exact fun _ => ⟨Nat.zero_le _, (mem_filter.1 h0).2⟩
            | succ s ih =>
              intro hs
              obtain ⟨hg, h⟩ := ih (by omega)
              have h1 : ent r e s ≤ r (e s) (e (s + 1)) := by
                cases s with
                | zero => exact Nat.zero_le _
                | succ s => exact hF e he s (by omega)
              have h2 := hm (e s) (e (s + 1))
              have h3 := up s (by omega) _ (r (e s) (e (s + 1)) - ent r e s) (by omega) h
              refine ⟨by rw [ent]; omega, ?_⟩
              exact c1 _ (pass s (by omega) _ (by omega) h3) _
                (Or.inr ⟨rfl, ⟨by simp only [co]; omega, e, he, rfl, rfl⟩, Nat.add_sub_cancel' h1, rfl⟩)
          obtain ⟨hg, h⟩ := all L le_rfl
          have h3 := pass L le_rfl _ (by omega) (up L le_rfl _ (m - ent r e L) (by omega) h)
          refine hLY (mem_filter.2 ⟨(hS' _).2 ⟨e, he, rfl⟩, ?_⟩)
          have h4 : en (e L) = ((⟨L, by omega⟩, e L, ⟨ent r e L + (m - ent r e L), by omega⟩) : V) :=
            Prod.ext rfl (Prod.ext rfl (Fin.ext (Nat.add_sub_cancel' hg).symm))
          rw [h4]
          exact h3) d (by
          rw [hd]
          congr 1
          · simp only [A, sum_filter, sum_map, Function.Embedding.coeFn_mk, X]
            refine sum_congr rfl fun x _ => ?_
            by_cases h1 : st x ∈ Xi <;> by_cases h2 : α x ∈ Ps <;> simp [h1, h2, st]
          · simp only [B, sum_filter, sum_map, Function.Embedding.coeFn_mk, Y]
            refine sum_congr rfl fun x hx => ?_
            by_cases h1 : en x ∈ Xo <;> by_cases h2 : β x ∈ Pe <;> simp [h1, h2, hx, en])
      refine ⟨?_, ?_, ?_, ?_⟩ <;> omega)
  -- the sequences of the paths
  have hread : ∀ i, ∃ d : ℕ → P,
      (∀ s < L, U s (d s) (d (s + 1)) ∧ ent r d s ≤ r (d s) (d (s + 1)) ∧
        ∀ h, ent r d s ≤ h → h ≤ r (d s) (d (s + 1)) → ∃ j ≤ len i, co (q i j) = (s, d s, h)) ∧
      q i 0 = st (d 0) ∧ q i (len i) = en (d L) := by
    intro i
    obtain ⟨x, hx, ex⟩ := (hA _).1 (q3 i)
    obtain ⟨y, hy, ey⟩ := (hB _).1 (q4 i)
    have h0 : co (q i 0) = (0, x, 0) := by rw [← ex]; rfl
    have hl : co (q i (len i)) = (L, y, m) := by rw [← ey]; rfl
    obtain ⟨d, d1, d2, -, -⟩ := read_path (q := fun j => co (q i j)) (by simp only [h0]) (by simp only [h0]) (q1 i) (len i) le_rfl
    simp only [hl] at d1 d2
    refine ⟨d, d2, ?_, by rw [d1, ey]⟩
    obtain ⟨j, hj, e⟩ := (d2 0 (by omega)).2.2 0 le_rfl (Nat.zero_le _)
    rcases j with _ | j
    · rw [h0] at e
      have : x = d 0 := congrArg (fun v => v.2.1) e
      rw [← this, ex]
    · exfalso
      have e : co (q i (j + 1)) = (0, d 0, 0) := e
      rcases q1 i j (by omega) with ⟨-, -, h, -⟩ | ⟨h, -⟩
      · rw [e] at h; simp only at h; omega
      · rw [e] at h; simp only at h; omega
  choose D hD1 hD2 hD3 using hread
  have co_inj : Function.Injective co := fun v w h => by
    have h1 : (v.1 : ℕ) = w.1 := congrArg (fun v => v.1) h
    have h2 : v.2.1 = w.2.1 := congrArg (fun v => v.2.1) h
    have h3 : (v.2.2 : ℕ) = w.2.2 := congrArg (fun v => v.2.2) h
    exact Prod.ext (Fin.ext h1) (Prod.ext h2 (Fin.ext h3))
  have e0 : ∀ i, (q i 0).2.1 = D i 0 := fun i => by rw [hD2]
  have eL : ∀ i, (q i (len i)).2.1 = D i L := fun i => by rw [hD3]
  refine ⟨D, fun i s hs => (hD1 i s hs).1.2, fun i s hs => (hD1 i (s + 1) (by omega)).2.1, fun i j hij => ⟨?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · intro e
    exact hij (q2 i j 0 (Nat.zero_le _) 0 (Nat.zero_le _) (by rw [hD2, hD2, e]))
  · intro e
    exact hij (q2 i j _ le_rfl _ le_rfl (by rw [hD3, hD3, e]))
  · intro s hs e
    obtain ⟨_, a2, a3⟩ := hD1 i (s + 1) (by omega)
    obtain ⟨_, b2, b3⟩ := hD1 j (s + 1) (by omega)
    by_contra! hno
    rw [show s + 2 = s + 1 + 1 from rfl] at hno
    rw [ent] at a2 a3 b2 b3
    -- a common gap
    obtain ⟨n, hn, en⟩ := a3 (max (r (D i s) (D i (s + 1))) (r (D j s) (D j (s + 1))) + 1) (by omega) (by omega)
    obtain ⟨n', hn', en'⟩ := b3 (max (r (D i s) (D i (s + 1))) (r (D j s) (D j (s + 1))) + 1) (by omega) (by omega)
    exact hij (q2 i j n hn n' hn' (co_inj (by rw [en, en', e])))
  · intro x hx hax
    obtain ⟨i, hi⟩ := q5 (st x) ((hA _).2 ⟨x, hx, rfl⟩) hax
    exact ⟨i, by rw [← e0, hi]⟩
  · intro x hx hbx
    obtain ⟨i, hi⟩ := q6 (en x) ((hB _).2 ⟨x, hx, rfl⟩) hbx
    exact ⟨i, by rw [← eL, hi]⟩
  · intro c hc
    have := q7 c hc
    simpa only [e0] using this
  · intro c hc
    have := q8 c hc
    simpa only [eL] using this

end Heptagon.Cover21
