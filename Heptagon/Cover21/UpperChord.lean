/-
Copyright (c) 2026 Wilhelm Klopp. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AI systems (Claude, by Anthropic), directed by Wilhelm Klopp
-/
module

public import Heptagon.Cover21.Minimal
public import Heptagon.Cover21.Drop

/-!
# The upper chord

After "Twenty-one points meet every six-cup, and ES(7) at most 66" (hexagonmath.org/2612.07818); section 5 of check/proof.md, check/details/chord.md, check/details/stage.md.

* `Win.four`: "The only possible labels in either role are now 22,31,32,33."
* `no_chord`: no selection of `n + 2` or more paths with `n` labels below the chord from the first to the last live point.
* `no_stage`: after an isolated cup already `n + 1` paths with `n ≥ 4` labels are impossible.
-/

@[expose] public section

open Finset

namespace Heptagon.Cover21

open FourCap Cover22

/-- The four labels below a chord with repeats at both ends. -/
def four : Finset (ℕ × ℕ) := {(2, 2), (3, 1), (3, 2), (3, 3)}

section Labels

variable {P : Type*} [LinearOrder P] {cup : P → P → P → Prop} [∀ a b c, Decidable (cup a b c)] {Q : Finset P} {F : Finset (Finset P)}

/-- "Apply this first to repeated points y,q, obtaining A(x),B(p)≥2. Apply it next to all starts whose labels are bounded by L(x)." -/
theorem four_start (B : Ban cup Q) {x t e s p : P} (hx : x ∈ Q) (hp : p ∈ Q) (ht : IsSt cup Q t) (he : IsEn cup Q e) (hs : IsSt cup Q s)
    (xt : x < t) (tp : t < p) (xe : x < e) (ep : e < p) (ct : cup x t p) (ce : cup x e p) (lt : lab cup Q t = lab cup Q x)
    (le : labR cup Q e = labR cup Q p) (h : s = x ∨ x < s ∧ s < p ∧ cup x s p) (h1 : 1 ≤ (lab cup Q s).2) : lab cup Q s ∈ four := by
  have o3 := three_le_rkO_of_labR B.rule he.mem hp ep le
  have h2 := (mid_sec B hx hp ht he xt tp xe ep ct ce (three_le_rk_of_lab B.rule hx ht.mem xt lt.symm) o3).1
  rw [lt] at h2
  have h3 : (lab cup Q s).2 ≤ (lab cup Q s).1 := sec_le_hgt
  have h4 : (lab cup Q s).1 ≤ 3 := hs.hgt_le B
  have h5 : (lab cup Q x).2 ≤ (lab cup Q x).1 := sec_le_hgt
  have h6 : 2 ≤ (lab cup Q s).2 ∨ (lab cup Q s).1 = 3 := by
    by_contra h7
    rcases h with rfl | ⟨xs, sp, cs⟩
    · omega
    · have g1 := three_le_rk B.rule hx hs.mem xs (show (lab cup Q s).1 ≤ (lab cup Q x).1 by omega) (show (lab cup Q s).2 ≤ (lab cup Q x).2 by omega)
      have := (mid_sec B hx hp hs he xs sp xe ep cs ce g1 o3).1
      omega
  generalize lab cup Q s = l at *
  obtain ⟨a, b⟩ := l
  simp only [four, mem_insert, mem_singleton, Prod.mk.injEq] at *
  omega

variable {k : ℕ} {r : Fin k → Fin 6 → P} {x p : P}

variable (cup Q F) in
/-- The live points from `x` on lie on or below the chord from `x` to `p`. -/
structure Win (x p : P) : Prop where
  six : SixCups cup Q F
  posS : ∀ s ∈ starts F, 1 ≤ (lab cup Q s).2
  posE : ∀ s ∈ ends F, 1 ≤ (labR cup Q s).2
  mem : x ∈ pts F
  mem' : p ∈ pts F
  chord : ∀ d ∈ pts F, x < d → d < p → cup x d p

theorem Win.dual (W : Win cup Q F x p) : Win (P := Pᵒᵈ) (rev cup) Q F p x where
  six := SixCups.dual W.six
  posS := fun s hs => W.posE s ((mem_starts_dual (P := P)).1 hs)
  posE := fun s hs => W.posS s ((mem_ends_dual (P := P)).1 hs)
  mem := (mem_pts_dual (P := P)).2 W.mem'
  mem' := (mem_pts_dual (P := P)).2 W.mem
  chord := fun d hd h1 h2 => W.chord d ((mem_pts_dual (P := P)).1 hd) h2 h1

theorem Win.four_S (B : Ban cup Q) (W : Win cup Q F x p) (h : ∀ j, SixIn cup F (r j)) (ge : ∀ j i, x ≤ r j i) (le : ∀ j i, r j i ≤ p)
    (hS : ∃ j, r j 0 ≠ x ∧ lab cup Q (r j 0) = lab cup Q x) (hE : ∃ j, r j 5 ≠ p ∧ labR cup Q (r j 5) = labR cup Q p) :
    #(sLabs cup Q r) ≤ 4 := by
  have hQ := Side.pts_sub W.six
  obtain ⟨i, i1, i2⟩ := hS
  obtain ⟨j, j1, j2⟩ := hE
  have lt05 : ∀ j, r j 0 < r j 5 := fun j => (h j).mono (by decide)
  have a1 : x < r i 0 := lt_of_le_of_ne (ge i 0) i1.symm
  have a2 : r i 0 < p := (lt05 i).trans_le (le i 5)
  have b1 : r j 5 < p := lt_of_le_of_ne (le j 5) j1
  have b2 : x < r j 5 := (ge j 0).trans_lt (lt05 j)
  have h1 : sLabs cup Q r ⊆ four := by
    intro l hl
    obtain ⟨a, rfl⟩ := mem_sLabs.1 hl
    refine four_start B (hQ W.mem) (hQ W.mem') ((h i).isSt hQ) ((h j).isEn hQ) ((h a).isSt hQ) a1 a2 b2 b1 (W.chord _ ((h i).live 0) a1 a2)
      (W.chord _ ((h j).live 5) b2 b1) i2 j2 ?_ (W.posS _ (h a).start)
    rcases (ge a 0).eq_or_lt with h2 | h2
    · exact Or.inl h2.symm
    · have h3 : r a 0 < p := (lt05 a).trans_le (le a 5)
      exact Or.inr ⟨h2, h3, W.chord _ ((h a).live 0) h2 h3⟩
  exact (card_le_card h1).trans (by decide)

/-- "Thus there are ten possible pairs 1≤t≤u≤4." -/
theorem Win.four (B : Ban cup Q) (W : Win cup Q F x p) (h : Sel cup Q F r) (ge : ∀ j i, x ≤ r j i) (le : ∀ j i, r j i ≤ p)
    (q : Reps cup Q r x p) : #(sLabs cup Q r) ≤ 4 ∧ #(eLabs cup Q r) ≤ 4 := by
  refine ⟨W.four_S B h.six ge le q.repS q.repE, ?_⟩
  obtain ⟨ρ, hρ⟩ := h.dual
  have h1 := Win.four_S (P := Pᵒᵈ) B.dual W.dual hρ.six (fun j i => le _ _) (fun j i => ge _ _) q.dual.repS q.dual.repE
  rwa [sLabs_dual] at h1

theorem Reps.pos (q : Reps cup Q r x p) : 1 ≤ #(sLabs cup Q r) ∧ 1 ≤ #(eLabs cup Q r) := by
  obtain ⟨j, _⟩ := q.start
  exact ⟨card_pos.2 ⟨_, mem_sLabs.2 ⟨j, rfl⟩⟩, card_pos.2 ⟨_, mem_eLabs.2 ⟨j, rfl⟩⟩⟩

end Labels

/-! ### The rows `chord` -/

section ChordRows

variable {P : Type} [LinearOrder P] [Fintype P] {cup : P → P → P → Prop} [∀ a b c, Decidable (cup a b c)] {Q : Finset P} {F : Finset (Finset P)}
  {x p : P}

omit [Fintype P] in
theorem Chord.dual (C : Chord cup Q F x p) : Chord (P := Pᵒᵈ) (rev cup) Q F p x where
  six := SixCups.dual C.six
  stuck := Stuck.dual C.stuck
  start := (mem_starts_dual (P := P)).2 C.last
  last := (mem_ends_dual (P := P)).2 C.start
  first_le := fun d hd => C.le_last d ((mem_pts_dual (P := P)).1 hd)
  le_last := fun d hd => C.first_le d ((mem_pts_dual (P := P)).1 hd)
  chord := fun d hd h1 h2 => C.chord d ((mem_pts_dual (P := P)).1 hd) h2 h1

omit [Fintype P] in
theorem Chord.win (B : Ban cup Q) (C : Chord cup Q F x p) : Win cup Q F x p :=
  ⟨C.six, posS_of_stuck B C.six C.stuck, posE_of_stuck B C.six C.stuck, Side.starts_pts C.start, Side.ends_pts C.last, C.chord⟩

/-- A row `chord`, with the number of paths as a variable. -/
theorem chord_row {a b : ℕ} (h : NoChord a b) (A : Ambient cup Q) (C : Chord cup Q F x p) {k : ℕ} (hk : k = a + b + 2)
    {r : Fin k → Fin 6 → P} (sel : Sel cup Q F r) (q : Quota cup Q r x p a b)
    (pred : ∀ j, KeepS cup Q r x j → KeepE cup Q r p j → SharedS cup Q r j ∧ SharedE cup Q r j)
    (tie : a = b → TagLe (lab cup Q x) (labR cup Q p)) : False := by
  subst hk
  exact h P cup Q A ⟨F, x, p, C, r, sel, q, pred, tie⟩

theorem chord_mem : ∀ a ∈ List.range 5, ∀ b ∈ List.range 5, 1 ≤ a → a ≤ b → (a, b) ∈ chordRows.map Prod.snd := by decide +kernel

/-- **The chord proof.** -/
theorem no_chord (rows : Rows) (A : Ambient cup Q) (C : Chord cup Q F x p) (n : ℕ) : ∀ (k : ℕ) (r : Fin k → Fin 6 → P), Sel cup Q F r →
    Reps cup Q r x p → #(sLabs cup Q r) + #(eLabs cup Q r) = n → n + 2 ≤ k → False := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro k r₀ sel₀ q₀ hn hk
    obtain ⟨b₀, _⟩ := q₀.start
    obtain ⟨r, sel, q, e1, e2, -, -⟩ := q₀.trim sel₀ b₀ (m := n + 2) (by omega) hk
    rw [← e1, ← e2] at hn
    have pred : ∀ j, KeepS cup Q r x j → KeepE cup Q r p j → SharedS cup Q r j ∧ SharedE cup Q r j := by
      intro j hS hE
      by_contra hcon
      obtain ⟨i, hi, _⟩ := id hS.2
      have hlt : #((univ.erase j).image fun j => lab cup Q (r j 0)) + #((univ.erase j).image fun j => labR cup Q (r j 5)) + 1 ≤ n := by
        rcases erase_S (cup := cup) (Q := Q) r j with ⟨a1, a2⟩ | ⟨a1, a2⟩ <;> rcases erase_E (cup := cup) (Q := Q) r j with ⟨a3, a4⟩ | ⟨a3, a4⟩
        · exact absurd ⟨a1, a3⟩ hcon
        all_goals omega
      obtain ⟨r', s', q', f1, f2, -, -⟩ := q.drop sel (b := i) hi hS hE (m := n + 1) (by omega) (by omega)
      exact ih _ (by omega) (n + 1) r' s' q' rfl (by omega)
    have W := C.win A.ban
    have hle : ∀ j i, r j i ≤ p := fun j i => C.le_last _ ((sel.six j).live i)
    have hge : ∀ j i, x ≤ r j i := fun j i => C.first_le _ ((sel.six j).live i)
    obtain ⟨a4, b4⟩ := W.four A.ban sel hge hle q
    obtain ⟨a1, b1⟩ := q.pos
    have row : ∀ {a b : ℕ}, 1 ≤ a → a ≤ b → b ≤ 4 → NoChord a b := fun {a b} h1 h2 h3 => by
      obtain ⟨R, hR, he⟩ := List.mem_map.1 (chord_mem a (List.mem_range.2 (by omega)) b (List.mem_range.2 (by omega)) h1 h2)
      have := rows.chord R hR
      rwa [he] at this
    have go : #(sLabs cup Q r) ≤ #(eLabs cup Q r) → (#(sLabs cup Q r) = #(eLabs cup Q r) → TagLe (lab cup Q x) (labR cup Q p)) → False :=
      fun h1 h2 => chord_row (row a1 h1 b4) A C (by omega) sel q pred h2
    have back : #(eLabs cup Q r) ≤ #(sLabs cup Q r) → (#(eLabs cup Q r) = #(sLabs cup Q r) → TagLe (labR cup Q p) (lab cup Q x)) → False := by
      intro h1 h2
      obtain ⟨ρ, hρ⟩ := sel.dual
      refine chord_row (P := Pᵒᵈ) (row b1 h1 a4) A.dual C.dual (k := n + 2) (by omega) hρ q.dual (fun j h3 h4 => ?_) h2
      have h5 := pred (ρ j) (keepE_dual h4) (keepS_dual h3)
      exact ⟨sharedS_dual.2 h5.2, sharedE_dual.2 h5.1⟩
    rcases lt_trichotomy #(sLabs cup Q r) #(eLabs cup Q r) with h | h | h
    · exact go h.le fun e => absurd e h.ne
    · rcases tagLe_total (lab cup Q x) (labR cup Q p) with h1 | h1
      · exact go h.le fun _ => h1
      · exact back h.ge fun _ => h1
    · exact back h.le fun e => absurd e h.ne

end ChordRows

/-! ### The rows `stage` -/

section StageRows

variable {P : Type} [LinearOrder P] [Fintype P] {cup : P → P → P → Prop} [∀ a b c, Decidable (cup a b c)] {Q : Finset P} {F : Finset (Finset P)}
  {H y p : P} {A' : Fin 6 → P}

theorem stage_mem : ∀ a ∈ List.range 5, ∀ b ∈ List.range 5, 1 ≤ a → 1 ≤ b → 4 ≤ a + b → (a, b) ∈ stageRows.map Prod.snd := by decide +kernel

/-- A row `stage`, with the number of paths as a variable. -/
theorem stage_row {a b : ℕ} (h : NoStage a b) (A : Ambient cup Q) (I : Iso cup Q F H A') (first_le : ∀ d ∈ pts F, H < d → y ≤ d)
    (le_last : ∀ d ∈ pts F, d ≤ p) (chord : ∀ d ∈ pts F, y < d → d < p → cup y d p) {k : ℕ} (hk : k = a + b + 1)
    {r : Fin k → Fin 6 → P} (sel : Sel cup Q F r) (str : ∀ j i, H < r j i) (q : Quota cup Q r y p a b)
    (pred : 6 ≤ a + b → ∀ j, KeepS cup Q r y j → KeepE cup Q r p j → SharedS cup Q r j ∧ SharedE cup Q r j) : False := by
  subst hk
  exact h P cup Q A ⟨F, H, A', I, y, p, first_le, le_last, chord, r, sel, str, q, pred⟩

/-- **After one isolated cup**: "we have the earlier isolated cup to the left, then t+u+1 angular paths". -/
theorem no_stage (rows : Rows) (A : Ambient cup Q) (I : Iso cup Q F H A') (first_le : ∀ d ∈ pts F, H < d → y ≤ d) (le_last : ∀ d ∈ pts F, d ≤ p)
    (chord : ∀ d ∈ pts F, y < d → d < p → cup y d p) (n : ℕ) : 4 ≤ n → ∀ (k : ℕ) (r : Fin k → Fin 6 → P), Sel cup Q F r →
    (∀ j i, H < r j i) → Reps cup Q r y p → #(sLabs cup Q r) + #(eLabs cup Q r) = n → n + 1 ≤ k → False := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn4 k r₀ sel₀ str₀ q₀ hn hk
    obtain ⟨b₀, _⟩ := q₀.start
    obtain ⟨r, sel, q, e1, e2, al, -⟩ := q₀.trim sel₀ b₀ (m := n + 1) (by omega) hk
    rw [← e1, ← e2] at hn
    have str : ∀ j i, H < r j i := fun j i => by
      obtain ⟨a, ha⟩ := al j
      rw [ha]
      exact str₀ a i
    have pred : 6 ≤ n → ∀ j, KeepS cup Q r y j → KeepE cup Q r p j → SharedS cup Q r j ∧ SharedE cup Q r j := by
      intro h6 j hS hE
      by_contra hcon
      obtain ⟨i, hi, _⟩ := id hS.2
      have hlt : #((univ.erase j).image fun j => lab cup Q (r j 0)) + #((univ.erase j).image fun j => labR cup Q (r j 5)) + 1 ≤ n ∧
          4 ≤ #((univ.erase j).image fun j => lab cup Q (r j 0)) + #((univ.erase j).image fun j => labR cup Q (r j 5)) := by
        rcases erase_S (cup := cup) (Q := Q) r j with ⟨a1, a2⟩ | ⟨a1, a2⟩ <;> rcases erase_E (cup := cup) (Q := Q) r j with ⟨a3, a4⟩ | ⟨a3, a4⟩
        · exact absurd ⟨a1, a3⟩ hcon
        all_goals omega
      obtain ⟨r', s', q', f1, f2, f3, -⟩ := q.drop sel (b := i) hi hS hE (m := n) (by omega) (by omega)
      refine ih _ (by omega) (by omega) n r' s' (fun j i => ?_) q' rfl (by omega)
      obtain ⟨a, ha⟩ := f3 j
      rw [ha]
      exact str a i
    have B := A.ban
    have hp : p ∈ pts F := by
      obtain ⟨j, hj⟩ := q.last
      exact hj ▸ (sel.six j).live 5
    have hy : y ∈ pts F := by
      obtain ⟨j, hj⟩ := q.start
      exact hj ▸ (sel.six j).live 0
    have W : Win cup Q F y p := ⟨I.six, posS_of_stuck B I.six I.stuck, posE_of_stuck B I.six I.stuck, hy, hp, chord⟩
    obtain ⟨a4, b4⟩ := W.four B sel (fun j i => first_le _ ((sel.six j).live i) (str j i)) (fun j i => le_last _ ((sel.six j).live i)) q
    obtain ⟨a1, b1⟩ := q.pos
    obtain ⟨R, hR, he⟩ := List.mem_map.1 (stage_mem _ (List.mem_range.2 (Nat.lt_succ_of_le a4)) _ (List.mem_range.2 (Nat.lt_succ_of_le b4)) a1 b1
      (by omega))
    have row := rows.stage R hR
    rw [he] at row
    exact stage_row row A I first_le le_last chord (by omega) sel str q fun h => pred (by omega)

end StageRows

end Heptagon.Cover21
