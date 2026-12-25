/-
Copyright (c) 2026 Wilhelm Klopp. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AI systems (Claude, by Anthropic), directed by Wilhelm Klopp
-/
module

public import Heptagon.Cover21.Minimal
public import Heptagon.Cover21.Drop

/-!
# Genuine splits

After "Twenty-one points meet every six-cup, and ES(7) at most 66" (hexagonmath.org/2612.07818); section 4 of check/proof.md, check/details/strict.md, check/details/inclusive.md.

`no_split`: "This rules out any genuine split in either situation": in the original family (`m = 0`) and after an isolated cup was discarded
(`m = 1`). The first input is `bound_strict`, `N ≥ k + l + m - 1`, for all selections on the two strict sides; the second is `bound_joint`,
`N ≥ k + l + m`, for selections with one more path on one side that ends or starts at `H`.
-/

@[expose] public section

open Finset

namespace Heptagon.Cover21

open FourCap Cover22

section Basic

variable {P : Type*} [LinearOrder P] {cup : P → P → P → Prop} [∀ a b c, Decidable (cup a b c)] {Q : Finset P} {F : Finset (Finset P)} {H : P}

theorem Corner.dual (h : Corner cup Q F H) : Corner (P := Pᵒᵈ) (rev cup) Q F H where
  six := SixCups.dual h.six
  posS := fun x hx => h.posE x ((mem_starts_dual (P := P)).1 hx)
  posE := fun x hx => h.posS x ((mem_ends_dual (P := P)).1 hx)
  live := (mem_pts_dual (P := P)).2 h.live
  corner := fun d hd e he h1 h2 => h.corner e ((mem_pts_dual (P := P)).1 he) d ((mem_pts_dual (P := P)).1 hd) h2 h1
  left_ne := by rw [left_dual]; exact h.right_ne
  right_ne := by rw [right_dual]; exact h.left_ne

/-- A selection at a split: strict paths on both sides and possibly a path through `H`. -/
structure SplitSel (cup : P → P → P → Prop) [∀ a b c, Decidable (cup a b c)] (Q : Finset P) (F : Finset (Finset P)) (H : P) {k l : ℕ}
    (inc : Inc) (joint : Bool) (r : Fin k → Fin 6 → P) (s : Fin l → Fin 6 → P) (t : Fin 6 → P) : Prop where
  selL : Sel cup Q F r
  selR : Sel (P := Pᵒᵈ) (rev cup) Q F s
  strictL : ∀ j i, r j i < H
  strictR : ∀ j i, H < s j i
  witL : inc = .endsAt → Wit cup F H t
  witR : inc = .startsAt → Wit (P := Pᵒᵈ) (rev cup) F H t
  jointL : joint = true → inc = .endsAt → Joint cup Q F r t
  jointR : joint = true → inc = .startsAt → Joint (P := Pᵒᵈ) (rev cup) Q F s t

variable {k l : ℕ} {inc : Inc} {joint : Bool} {r : Fin k → Fin 6 → P} {s : Fin l → Fin 6 → P} {t : Fin 6 → P}

theorem SplitSel.dual (h : SplitSel cup Q F H inc joint r s t) : SplitSel (P := Pᵒᵈ) (rev cup) Q F H inc.flip joint s r t where
  selL := h.selR
  selR := h.selL
  strictL := h.strictR
  strictR := h.strictL
  witL := fun e => h.witR (by cases inc <;> first | rfl | cases e)
  witR := fun e => h.witL (by cases inc <;> first | rfl | cases e)
  jointL := fun j e => h.jointR j (by cases inc <;> first | rfl | cases e)
  jointR := fun j e => h.jointL j (by cases inc <;> first | rfl | cases e)

theorem SplitSel.compL {k' : ℕ} (h : SplitSel cup Q F H inc joint r s t) {f : Fin k' → Fin k} (hf : StrictMono f) :
    SplitSel cup Q F H inc joint (fun j => r (f j)) s t where
  selL := h.selL.comp hf
  selR := h.selR
  strictL := fun _ => h.strictL _
  strictR := h.strictR
  witL := h.witL
  witR := h.witR
  jointL := fun a b _ => h.jointL a b _
  jointR := h.jointR

theorem SplitSel.compR {l' : ℕ} (h : SplitSel cup Q F H inc joint r s t) {f : Fin l' → Fin l} (hf : StrictMono f) :
    SplitSel cup Q F H inc joint r (fun j => s (f j)) t where
  selL := h.selL
  selR := Sel.comp (P := Pᵒᵈ) h.selR hf
  strictL := h.strictL
  strictR := fun _ => h.strictR _
  witL := h.witL
  witR := h.witR
  jointL := h.jointL
  jointR := fun a b _ => h.jointR a b _

/-- The labels of selected ends are labels of the live family. -/
theorem SplitSel.numSel_le (h : SplitSel cup Q F H inc joint r s t) : numSel cup Q inc r s t ≤ num cup Q F := by
  refine Nat.add_le_add (card_le_card fun x hx => ?_) (card_le_card fun x hx => ?_)
  · rw [List.mem_toFinset, startLabels.eq_def, List.mem_append, List.mem_append, List.mem_ofFn, List.mem_ofFn] at hx
    rcases hx with (⟨j, rfl⟩ | ⟨j, rfl⟩) | hx
    · exact mem_image_of_mem _ (h.selL.six j).start
    · exact mem_image_of_mem _ ((mem_ends_dual (P := P)).1 (Sel.six (P := Pᵒᵈ) h.selR j).last)
    · cases inc with
      | none => simp at hx
      | endsAt =>
        rw [List.mem_singleton.1 hx]
        exact mem_image_of_mem _ (h.witL rfl).six.start
      | startsAt =>
        rw [List.mem_singleton.1 hx]
        exact mem_image_of_mem _ ((mem_ends_dual (P := P)).1 (h.witR rfl).six.last)
  · rw [List.mem_toFinset, endLabels.eq_def, List.mem_append, List.mem_append, List.mem_ofFn, List.mem_ofFn] at hx
    rcases hx with (⟨j, rfl⟩ | ⟨j, rfl⟩) | hx
    · exact mem_image_of_mem _ (h.selL.six j).last
    · exact mem_image_of_mem _ ((mem_starts_dual (P := P)).1 (Sel.six (P := Pᵒᵈ) h.selR j).start)
    · cases inc with
      | none => simp at hx
      | endsAt =>
        rw [List.mem_singleton.1 hx]
        exact mem_image_of_mem _ (h.witL rfl).six.last
      | startsAt =>
        rw [List.mem_singleton.1 hx]
        exact mem_image_of_mem _ ((mem_starts_dual (P := P)).1 (h.witR rfl).six.start)

/-- "By liveness, either starting or ending there." -/
theorem Corner.exists_wit (C : Corner cup Q F H) : (∃ t, Wit cup F H t) ∨ ∃ t, Wit (P := Pᵒᵈ) (rev cup) F H t := by
  obtain ⟨D, hD, hHD⟩ := mem_pts.1 C.live
  rcases corner_role C.six C.corner hD hHD with h | h
  · obtain ⟨t, ht, h5⟩ := Side.exists_sixIn_end C.six h.1
    exact Or.inl ⟨t, ht, h5⟩
  · obtain ⟨t, ht, h5⟩ := Side.exists_sixIn_end (P := Pᵒᵈ) (SixCups.dual C.six) (x := H) (by rw [ends_dual]; exact h.1)
    exact Or.inr ⟨t, ht, h5⟩

end Basic

/-! ### The table -/

/-- At every split (after an isolated cup if `pre`), every selection with these numbers of paths has at least `n` labels. "The requirement applies to
any such selections regardless of the minimum cut sizes." -/
def LB (pre : Bool) (k l : ℕ) (inc : Inc) (joint : Bool) (n : ℕ) : Prop :=
  ∀ (P : Type) [LinearOrder P] [Fintype P] (cup : P → P → P → Prop) [∀ a b c, Decidable (cup a b c)] (Q : Finset P)
    (F : Finset (Finset P)) (H : P), Ambient cup Q → Corner cup Q F H → (pre = true → ∃ A, Prefix cup Q F A) →
    ∀ (r : Fin k → Fin 6 → P) (s : Fin l → Fin 6 → P) (t : Fin 6 → P), SplitSel cup Q F H inc joint r s t → n ≤ numSel cup Q inc r s t

theorem LB.trivial {pre joint : Bool} {k l : ℕ} {inc : Inc} (hk : 0 < k) : LB pre k l inc joint 2 :=
  fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => two_le_numSel hk

theorem LB.of_row {pre joint : Bool} {k l n : ℕ} {inc : Inc} (e : NoSplit ⟨pre, k, l, inc, n, false, joint⟩) :
    LB pre k l inc joint (n + 1) := by
  intro P _ _ cup _ Q F H A C hp r s t h
  by_contra hlt
  exact e P cup Q A { F := F, H := H, corner := C, pre := hp, r := r, s := s, t := t, selL := h.selL, selR := h.selR, strictL := h.strictL
                      strictR := h.strictR, witL := h.witL, witR := h.witR, jointL := h.jointL, jointR := h.jointR
                      few := by show numSel cup Q inc r s t ≤ n; omega
                      isTight := nofun }

/-- "For the D rows marked d we use induction on k+l in this table ... Drop one path on any side with at least two." -/
theorem LB.of_row_tight {pre joint : Bool} {k l n : ℕ} {inc : Inc} (e : NoSplit ⟨pre, k, l, inc, n, true, joint⟩)
    (hkl : 2 ≤ k ∨ 2 ≤ l) (hL : 2 ≤ k → LB pre (k - 1) l inc joint n) (hR : 2 ≤ l → LB pre k (l - 1) inc joint n) :
    LB pre k l inc joint (n + 1) := by
  intro P _ _ cup _ Q F H A C hp r s t h
  by_contra hlt
  have few : numSel cup Q inc r s t ≤ n := by omega
  have dl : 2 ≤ k → ∀ j, n ≤ numSel cup Q inc r s t ∧ 2 ≤ (startLabels cup Q inc r s t).count (lab cup Q (r j 0)) ∧
      2 ≤ (endLabels cup Q inc r s t).count (labR cup Q (r j 5)) := by
    intro hk j
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    have h3 := drop_left j (hL hk P cup Q F H A C hp _ s t (h.compL (Fin.strictMono_succAbove j)))
    exact ⟨h3.1, h3.2 few⟩
  have dr : 2 ≤ l → ∀ j, n ≤ numSel cup Q inc r s t ∧ 2 ≤ (startLabels cup Q inc r s t).count (lab cup Q (s j 5)) ∧
      2 ≤ (endLabels cup Q inc r s t).count (labR cup Q (s j 0)) := by
    intro hl j
    obtain ⟨l, rfl⟩ : ∃ l', l = l' + 1 := ⟨l - 1, by omega⟩
    have h3 := drop_right j (hR hl P cup Q F H A C hp r _ t (h.compR (Fin.strictMono_succAbove j)))
    exact ⟨h3.1, h3.2 few⟩
  have full : n ≤ numSel cup Q inc r s t := by
    rcases hkl with hk | hl
    · exact (dl hk ⟨0, by omega⟩).1
    · exact (dr hl ⟨0, by omega⟩).1
  exact e P cup Q A { F := F, H := H, corner := C, pre := hp, r := r, s := s, t := t, selL := h.selL, selR := h.selR, strictL := h.strictL
                      strictR := h.strictR, witL := h.witL, witR := h.witR, jointL := h.jointL, jointR := h.jointR
                      few := few
                      isTight := fun _ => ⟨full, fun hk j => (dl hk j).2.1, fun hk j => (dl hk j).2.2,
                        fun hl j => (dr hl j).2.1, fun hl j => (dr hl j).2.2⟩ }

/-- "Reflect only with m=0." -/
theorem LB.mirror {joint : Bool} {k l n : ℕ} {inc : Inc} (h : LB false k l inc joint n) : LB false l k inc.flip joint n := by
  intro P _ _ cup _ Q F H A C _ r s t hs
  have h1 := hs.dual
  have h5 : inc.flip.flip = inc := by cases inc <;> rfl
  rw [h5] at h1
  have h3 := h Pᵒᵈ (rev cup) Q F H A.dual C.dual nofun s r t h1
  have h4 := numSel_dual (cup := cup) (Q := Q) (inc := inc.flip) (r := r) (s := s) (t := t)
  rw [h5] at h4
  rwa [h4] at h3

section Table

variable (rows : Rows)

include rows

theorem rowS (S : SShape) (h : S ∈ splitRows.map Prod.snd) : NoSplit S := by
  obtain ⟨R, hR, rfl⟩ := List.mem_map.1 h
  exact rows.split R hR

/-- "Row D 0510F+ excludes five such paths on one side against one on the other. Its label budget is inactive." -/
theorem le_four {P : Type} [LinearOrder P] [Fintype P] {cup : P → P → P → Prop} [∀ a b c, Decidable (cup a b c)] {Q : Finset P}
    {F : Finset (Finset P)} {H : P} {k l : ℕ} {r : Fin k → Fin 6 → P} {s : Fin l → Fin 6 → P} {t : Fin 6 → P} (A : Ambient cup Q)
    (C : Corner cup Q F H) (h : SplitSel cup Q F H .none false r s t) (hl1 : 1 ≤ l) : k ≤ 4 := by
  by_contra hk
  have h1 := (LB.of_row (rowS rows ⟨false, 5, 1, .none, 22, false, false⟩ (by decide +kernel))) P cup Q F H A C nofun _ _ t
    ((h.compL (Fin.strictMono_castLE (show 5 ≤ k by omega))).compR (Fin.strictMono_castLE hl1))
  have h2 : numSel cup Q .none (fun j => r (Fin.castLE (show 5 ≤ k by omega) j)) (fun j => s (Fin.castLE hl1 j)) t ≤ 12 := by
    have g1 := List.toFinset_card_le (startLabels cup Q .none (fun j => r (Fin.castLE (show 5 ≤ k by omega) j)) (fun j => s (Fin.castLE hl1 j)) t)
    have g2 := List.toFinset_card_le (endLabels cup Q .none (fun j => r (Fin.castLE (show 5 ≤ k by omega) j)) (fun j => s (Fin.castLE hl1 j)) t)
    simp only [startLabels, endLabels, List.length_append, List.length_ofFn, List.length_nil] at g1 g2
    unfold numSel
    simp only [startLabels, endLabels]
    omega
  omega

/-- `N ≥ k + l + m - 1` for strict selections. -/
def Bs (pre : Bool) (k l : ℕ) : Prop :=
  ∀ (P : Type) [LinearOrder P] [Fintype P] (cup : P → P → P → Prop) [∀ a b c, Decidable (cup a b c)] (Q : Finset P)
    (F : Finset (Finset P)) (H : P), Ambient cup Q → Corner cup Q F H → (pre = true → ∃ A, Prefix cup Q F A) →
    ∀ (r : Fin k → Fin 6 → P) (s : Fin l → Fin 6 → P) (t : Fin 6 → P), SplitSel cup Q F H .none false r s t →
      k + l + pre.toNat ≤ num cup Q F + 1

omit rows in
theorem LB.bs {pre : Bool} {k l n : ℕ} (h : LB pre k l .none false n) (hn : k + l + pre.toNat ≤ n + 1) : Bs pre k l := by
  intro P _ _ cup _ Q F H A C hp r s t hs
  have h1 := h P cup Q F H A C hp r s t hs
  have h2 := hs.numSel_le
  omega

omit rows in
theorem LB.bs_wit {pre : Bool} {k l n : ℕ} (h : LB pre k l .endsAt false n) (h' : LB pre k l .startsAt false n)
    (hn : k + l + pre.toNat ≤ n + 1) : Bs pre k l := by
  intro P _ _ cup _ Q F H A C hp r s _ hs
  rcases C.exists_wit with ⟨t, ht⟩ | ⟨t, ht⟩
  · have hs' : SplitSel cup Q F H .endsAt false r s t :=
      ⟨hs.selL, hs.selR, hs.strictL, hs.strictR, fun _ => ht, nofun, nofun, nofun⟩
    have h1 := h P cup Q F H A C hp r s t hs'
    have h2 := hs'.numSel_le
    omega
  · have hs' : SplitSel cup Q F H .startsAt false r s t :=
      ⟨hs.selL, hs.selR, hs.strictL, hs.strictR, nofun, fun _ => ht, nofun, nofun⟩
    have h1 := h' P cup Q F H A C hp r s t hs'
    have h2 := hs'.numSel_le
    omega

omit rows in
theorem Bs.mirror {k l : ℕ} (h : Bs false k l) : Bs false l k := by
  intro P _ _ cup _ Q F H A C _ r s t hs
  have h3 := h Pᵒᵈ (rev cup) Q F H A.dual C.dual nofun s r t hs.dual
  rw [num_dual] at h3
  omega

/-- The rows with an empty prefix and `k ≥ l`. -/
theorem bs_nil_ge {k l : ℕ} (hl : 1 ≤ l) (hlk : l ≤ k) (hk : k ≤ 4) : Bs false k l := by
  have t31 : LB false 3 1 .none false 3 := .of_row (rowS rows _ (by decide +kernel))
  have t22 : LB false 2 2 .endsAt false 3 := .of_row (rowS rows _ (by decide +kernel))
  have t41 : LB false 4 1 .none false 4 := .of_row (rowS rows _ (by decide +kernel))
  have t32 : LB false 3 2 .none false 4 := .of_row (rowS rows _ (by decide +kernel))
  have t33 : LB false 3 3 .none false 5 := .of_row (rowS rows _ (by decide +kernel))
  have t42 : LB false 4 2 .none false 5 := .of_row (rowS rows _ (by decide +kernel))
  have d43 : LB false 4 3 .none false 6 :=
    .of_row_tight (rowS rows _ (by decide +kernel)) (Or.inl (by decide)) (fun _ => t33) fun _ => t42
  have d34 : LB false 3 4 .none false 6 := d43.mirror
  have d44 : LB false 4 4 .none false 7 :=
    .of_row_tight (rowS rows _ (by decide +kernel)) (Or.inl (by decide)) (fun _ => d34) fun _ => d43
  have hl4 : l ≤ 4 := hlk.trans hk
  interval_cases k <;> interval_cases l <;> first
    | exact (LB.trivial (by decide)).bs (by decide)
    | exact t22.bs_wit t22.mirror (by decide)
    | exact t31.bs (by decide)
    | exact t41.bs (by decide)
    | exact t32.bs (by decide)
    | exact t33.bs (by decide)
    | exact t42.bs (by decide)
    | exact d43.bs (by decide)
    | exact d44.bs (by decide)

/-- The rows after one isolated cup. -/
theorem bs_b {k l : ℕ} (hk1 : 1 ≤ k) (hl1 : 1 ≤ l) (hk : k ≤ 4) (hl : l ≤ 4) : Bs true k l := by
  have no1 : ∀ {p : Prop}, 2 ≤ 1 → p := fun h => absurd h (by decide)
  have d12 : LB true 1 2 .endsAt false 3 :=
    .of_row_tight (rowS rows _ (by decide +kernel)) (Or.inr (by decide)) no1 fun _ => .trivial (by decide)
  have d12' : LB true 1 2 .startsAt false 3 :=
    .of_row_tight (rowS rows _ (by decide +kernel)) (Or.inr (by decide)) no1 fun _ => .trivial (by decide)
  have d21 : LB true 2 1 .endsAt false 3 :=
    .of_row_tight (rowS rows _ (by decide +kernel)) (Or.inl (by decide)) (fun _ => .trivial (by decide)) no1
  have d21' : LB true 2 1 .startsAt false 3 :=
    .of_row_tight (rowS rows _ (by decide +kernel)) (Or.inl (by decide)) (fun _ => .trivial (by decide)) no1
  have d13 : LB true 1 3 .none false 4 := .of_row (rowS rows _ (by decide +kernel))
  have d22 : LB true 2 2 .none false 4 := .of_row (rowS rows _ (by decide +kernel))
  have d31 : LB true 3 1 .none false 4 := .of_row (rowS rows _ (by decide +kernel))
  have d14 : LB true 1 4 .none false 5 :=
    .of_row_tight (rowS rows _ (by decide +kernel)) (Or.inr (by decide)) no1 fun _ => d13
  have d23 : LB true 2 3 .none false 5 :=
    .of_row_tight (rowS rows _ (by decide +kernel)) (Or.inl (by decide)) (fun _ => d13) fun _ => d22
  have d32 : LB true 3 2 .none false 5 :=
    .of_row_tight (rowS rows _ (by decide +kernel)) (Or.inl (by decide)) (fun _ => d22) fun _ => d31
  have d41 : LB true 4 1 .none false 5 :=
    .of_row_tight (rowS rows _ (by decide +kernel)) (Or.inl (by decide)) (fun _ => d31) no1
  have d24 : LB true 2 4 .none false 6 :=
    .of_row_tight (rowS rows _ (by decide +kernel)) (Or.inl (by decide)) (fun _ => d14) fun _ => d23
  have d33 : LB true 3 3 .none false 6 :=
    .of_row_tight (rowS rows _ (by decide +kernel)) (Or.inl (by decide)) (fun _ => d23) fun _ => d32
  have d42 : LB true 4 2 .none false 6 :=
    .of_row_tight (rowS rows _ (by decide +kernel)) (Or.inl (by decide)) (fun _ => d32) fun _ => d41
  have d34 : LB true 3 4 .none false 7 :=
    .of_row_tight (rowS rows _ (by decide +kernel)) (Or.inl (by decide)) (fun _ => d24) fun _ => d33
  have d43 : LB true 4 3 .none false 7 :=
    .of_row_tight (rowS rows _ (by decide +kernel)) (Or.inl (by decide)) (fun _ => d33) fun _ => d42
  have d44 : LB true 4 4 .none false 8 :=
    .of_row_tight (rowS rows _ (by decide +kernel)) (Or.inl (by decide)) (fun _ => d34) fun _ => d43
  interval_cases k <;> interval_cases l
  · exact (LB.trivial (by decide)).bs (by decide)
  · exact d12.bs_wit d12' (by decide)
  · exact d13.bs (by decide)
  · exact d14.bs (by decide)
  · exact d21.bs_wit d21' (by decide)
  · exact d22.bs (by decide)
  · exact d23.bs (by decide)
  · exact d24.bs (by decide)
  · exact d31.bs (by decide)
  · exact d32.bs (by decide)
  · exact d33.bs (by decide)
  · exact d34.bs (by decide)
  · exact d41.bs (by decide)
  · exact d42.bs (by decide)
  · exact d43.bs (by decide)
  · exact d44.bs (by decide)

/-- **The first input**: "The selected roles require at least k+l+m−1 labels." -/
theorem bound_strict {P : Type} [LinearOrder P] [Fintype P] {cup : P → P → P → Prop} [∀ a b c, Decidable (cup a b c)] {Q : Finset P}
    {F : Finset (Finset P)} {H : P} {k l : ℕ} {r : Fin k → Fin 6 → P} {s : Fin l → Fin 6 → P} {t : Fin 6 → P} (A : Ambient cup Q)
    (C : Corner cup Q F H) {m : Bool} (hp : m = true → ∃ A, Prefix cup Q F A) (h : SplitSel cup Q F H .none false r s t) (hk1 : 1 ≤ k)
    (hl1 : 1 ≤ l) : k ≤ 4 ∧ l ≤ 4 ∧ k + l + m.toNat ≤ num cup Q F + 1 := by
  have hk := le_four rows A C h hl1
  have hl := le_four (P := Pᵒᵈ) rows A.dual C.dual h.dual hk1
  refine ⟨hk, hl, ?_⟩
  cases m
  · rcases Nat.le_total l k with h1 | h1
    · exact bs_nil_ge rows hl1 h1 hk P cup Q F H A C hp r s t h
    · exact (bs_nil_ge rows hk1 h1 hl).mirror P cup Q F H A C hp r s t h
  · exact bs_b rows hk1 hl1 hk hl P cup Q F H A C hp r s t h

/-- The inclusive rows with an empty prefix: "Both roles if k≠l, ending if equal", `k ≥ l`. -/
theorem lb_nil_ge {k l : ℕ} (hl : 1 ≤ l) (hlk : l ≤ k) (hk : k ≤ 4) :
    LB false k l .endsAt true (k + l) ∧ LB false k l .startsAt true (k + l) := by
  have a21 : LB false 2 1 .endsAt true 3 := .of_row (rowS rows _ (by decide +kernel))
  have b21 : LB false 2 1 .startsAt true 3 := .of_row (rowS rows _ (by decide +kernel))
  have a22 : LB false 2 2 .endsAt true 4 := .of_row (rowS rows _ (by decide +kernel))
  have a31 : LB false 3 1 .endsAt true 4 := .of_row (rowS rows _ (by decide +kernel))
  have b31 : LB false 3 1 .startsAt true 4 := .of_row (rowS rows _ (by decide +kernel))
  have a32 : LB false 3 2 .endsAt true 5 := .of_row (rowS rows _ (by decide +kernel))
  have b32 : LB false 3 2 .startsAt true 5 := .of_row (rowS rows _ (by decide +kernel))
  have a41 : LB false 4 1 .endsAt true 5 :=
    .of_row_tight (rowS rows _ (by decide +kernel)) (Or.inl (by decide)) (fun _ => a31) fun h => absurd h (by decide)
  have b41 : LB false 4 1 .startsAt true 5 := .of_row (rowS rows _ (by decide +kernel))
  have a33 : LB false 3 3 .endsAt true 6 := .of_row (rowS rows _ (by decide +kernel))
  have b33 : LB false 3 3 .startsAt true 6 := a33.mirror
  have a42 : LB false 4 2 .endsAt true 6 :=
    .of_row_tight (rowS rows _ (by decide +kernel)) (Or.inl (by decide)) (fun _ => a32) fun _ => a41
  have b42 : LB false 4 2 .startsAt true 6 := .of_row (rowS rows _ (by decide +kernel))
  have a43 : LB false 4 3 .endsAt true 7 :=
    .of_row_tight (rowS rows _ (by decide +kernel)) (Or.inl (by decide)) (fun _ => a33) fun _ => a42
  have b43 : LB false 4 3 .startsAt true 7 :=
    .of_row_tight (rowS rows _ (by decide +kernel)) (Or.inl (by decide)) (fun _ => b33) fun _ => b42
  have a34 : LB false 3 4 .endsAt true 7 := b43.mirror
  have a44 : LB false 4 4 .endsAt true 8 :=
    .of_row_tight (rowS rows _ (by decide +kernel)) (Or.inl (by decide)) (fun _ => a34) fun _ => a43
  have hl4 : l ≤ 4 := hlk.trans hk
  interval_cases k <;> interval_cases l
  · exact ⟨.trivial (by decide), .trivial (by decide)⟩
  · exact ⟨a21, b21⟩
  · exact ⟨a22, a22.mirror⟩
  · exact ⟨a31, b31⟩
  · exact ⟨a32, b32⟩
  · exact ⟨a33, b33⟩
  · exact ⟨a41, b41⟩
  · exact ⟨a42, b42⟩
  · exact ⟨a43, b43⟩
  · exact ⟨a44, a44.mirror⟩

/-- The inclusive rows after one isolated cup: "All ordered pairs 1≤k,l≤4, both roles". -/
theorem lb_b {inc : Inc} (hi : inc ≠ .none) {k l : ℕ} (hk1 : 1 ≤ k) (hl1 : 1 ≤ l) (hk : k ≤ 4) (hl : l ≤ 4) :
    LB true k l inc true (k + l + 1) := by
  have no1 : ∀ {p : Prop}, 2 ≤ 1 → p := fun h => absurd h (by decide)
  have row : ∀ {k l n : ℕ} {tight : Bool}, (⟨true, k, l, inc, n, tight, true⟩ : SShape) ∈ splitRows.map Prod.snd →
      NoSplit ⟨true, k, l, inc, n, tight, true⟩ := fun h => rowS rows _ h
  have hm : (∀ x ∈ [(1, 1), (1, 2), (2, 1), (1, 3), (2, 2), (3, 1)], (⟨true, x.1, x.2, inc, x.1 + x.2, false, true⟩ : SShape) ∈
      splitRows.map Prod.snd) ∧ ∀ x ∈ [(1, 4), (2, 3), (3, 2), (4, 1), (2, 4), (3, 3), (4, 2), (3, 4), (4, 3), (4, 4)],
      (⟨true, x.1, x.2, inc, x.1 + x.2, true, true⟩ : SShape) ∈ splitRows.map Prod.snd := by
    cases inc
    · exact absurd rfl hi
    · decide +kernel
    · decide +kernel
  have a11 : LB true 1 1 inc true 3 := .of_row (row (hm.1 (1, 1) (by decide)))
  have a12 : LB true 1 2 inc true 4 := .of_row (row (hm.1 (1, 2) (by decide)))
  have a21 : LB true 2 1 inc true 4 := .of_row (row (hm.1 (2, 1) (by decide)))
  have a13 : LB true 1 3 inc true 5 := .of_row (row (hm.1 (1, 3) (by decide)))
  have a22 : LB true 2 2 inc true 5 := .of_row (row (hm.1 (2, 2) (by decide)))
  have a31 : LB true 3 1 inc true 5 := .of_row (row (hm.1 (3, 1) (by decide)))
  have a14 : LB true 1 4 inc true 6 := .of_row_tight (row (hm.2 (1, 4) (by decide))) (Or.inr (by decide)) no1 fun _ => a13
  have a23 : LB true 2 3 inc true 6 := .of_row_tight (row (hm.2 (2, 3) (by decide))) (Or.inl (by decide)) (fun _ => a13) fun _ => a22
  have a32 : LB true 3 2 inc true 6 := .of_row_tight (row (hm.2 (3, 2) (by decide))) (Or.inl (by decide)) (fun _ => a22) fun _ => a31
  have a41 : LB true 4 1 inc true 6 := .of_row_tight (row (hm.2 (4, 1) (by decide))) (Or.inl (by decide)) (fun _ => a31) no1
  have a24 : LB true 2 4 inc true 7 := .of_row_tight (row (hm.2 (2, 4) (by decide))) (Or.inl (by decide)) (fun _ => a14) fun _ => a23
  have a33 : LB true 3 3 inc true 7 := .of_row_tight (row (hm.2 (3, 3) (by decide))) (Or.inl (by decide)) (fun _ => a23) fun _ => a32
  have a42 : LB true 4 2 inc true 7 := .of_row_tight (row (hm.2 (4, 2) (by decide))) (Or.inl (by decide)) (fun _ => a32) fun _ => a41
  have a34 : LB true 3 4 inc true 8 := .of_row_tight (row (hm.2 (3, 4) (by decide))) (Or.inl (by decide)) (fun _ => a24) fun _ => a33
  have a43 : LB true 4 3 inc true 8 := .of_row_tight (row (hm.2 (4, 3) (by decide))) (Or.inl (by decide)) (fun _ => a33) fun _ => a42
  have a44 : LB true 4 4 inc true 9 := .of_row_tight (row (hm.2 (4, 4) (by decide))) (Or.inl (by decide)) (fun _ => a34) fun _ => a43
  interval_cases k <;> interval_cases l <;> assumption

/-- **The second input**: "the joint selection needs at least k+l+m labels." -/
theorem bound_joint {P : Type} [LinearOrder P] [Fintype P] {cup : P → P → P → Prop} [∀ a b c, Decidable (cup a b c)] {Q : Finset P}
    {F : Finset (Finset P)} {H : P} {k l : ℕ} {r : Fin k → Fin 6 → P} {s : Fin l → Fin 6 → P} {t : Fin 6 → P} (A : Ambient cup Q)
    (C : Corner cup Q F H) {m : Bool} (hp : m = true → ∃ A, Prefix cup Q F A) {inc : Inc} (hi : inc ≠ .none)
    (h : SplitSel cup Q F H inc true r s t) (hk1 : 1 ≤ k) (hl1 : 1 ≤ l) (hk : k ≤ 4) (hl : l ≤ 4) :
    k + l + m.toNat ≤ num cup Q F := by
  refine le_trans ?_ h.numSel_le
  cases m
  · rcases Nat.le_total l k with h1 | h1
    · have h2 := lb_nil_ge rows hl1 h1 hk
      cases inc
      · exact absurd rfl hi
      · exact h2.1 P cup Q F H A C hp r s t h
      · exact h2.2 P cup Q F H A C hp r s t h
    · have h2 := lb_nil_ge rows hk1 h1 hl
      rw [Nat.add_comm k l]
      cases inc
      · exact absurd rfl hi
      · exact h2.2.mirror P cup Q F H A C hp r s t h
      · exact h2.1.mirror P cup Q F H A C hp r s t h
  · exact lb_b rows hi hk1 hl1 hk hl P cup Q F H A C hp r s t h

end Table

/-! ### No genuine split -/

section NoSplit

variable {P : Type} [LinearOrder P] {cup : P → P → P → Prop} [∀ a b c, Decidable (cup a b c)] {Q : Finset P} {F : Finset (Finset P)} {H : P}

/-- "At most one left path ends at H." The strict paths and the extra one. -/
theorem split_off {k : ℕ} {r : Fin (k + 1) → Fin 6 → P} (h : Sel cup Q F r) (hle : ∀ j i, r j i ≤ H) :
    (∀ j i, r j i < H) ∨ ∃ (r' : Fin k → Fin 6 → P) (t : Fin 6 → P), Sel cup Q F r' ∧ (∀ j i, r' j i < H) ∧ Wit cup F H t ∧ Joint cup Q F r' t := by
  by_cases h1 : ∃ m, r m 5 = H
  · obtain ⟨m, hm⟩ := h1
    refine Or.inr ⟨fun j => r (m.succAbove j), r m, h.comp (Fin.strictMono_succAbove m), fun j i => ?_, ⟨h.six m, hm⟩, fun j => ?_⟩
    · refine ((le_of_six (h.six _).mono i).2).trans_lt (lt_of_le_of_ne (hle _ 5) fun e => ?_)
      exact h.ang.end_ne _ _ (Fin.succAbove_ne m j) (e.trans hm.symm)
    · have two : ∀ {a b : Fin (k + 1)}, a < b → Sel cup Q F ![r a, r b] := fun {a b} hab => by
        have h2 := h.comp (f := ![a, b]) fun x y hxy => by
          fin_cases x <;> fin_cases y <;> first | exact hab | exact absurd hxy (by decide)
        have e : (fun j => r (![a, b] j)) = ![r a, r b] := by
          funext j
          fin_cases j <;> rfl
        rwa [e] at h2
      rcases lt_or_gt_of_ne (Fin.succAbove_ne m j) with h3 | h3
      · exact Or.inl (two h3)
      · exact Or.inr (two h3)
  · refine Or.inl fun j i => ((le_of_six (h.six _).mono i).2).trans_lt (lt_of_le_of_ne (hle _ 5) fun e => h1 ⟨j, e⟩)

/-- The members at most / at least `H`: a strict side "with its H incidences included". -/
def leftI (F : Finset (Finset P)) (H : P) : Finset (Finset P) := F.filter fun D => ∀ d ∈ D, d ≤ H

def rightI (F : Finset (Finset P)) (H : P) : Finset (Finset P) := F.filter fun D => ∀ d ∈ D, H ≤ d

theorem mem_leftI {D : Finset P} : D ∈ leftI F H ↔ D ∈ F ∧ ∀ d ∈ D, d ≤ H := mem_filter

theorem mem_rightI {D : Finset P} : D ∈ rightI F H ↔ D ∈ F ∧ ∀ d ∈ D, H ≤ d := mem_filter

theorem leftI_dual : leftI (P := Pᵒᵈ) F H = rightI F H :=
  Finset.ext (α := Finset P) fun D =>
    Iff.trans (mem_leftI (P := Pᵒᵈ) (F := F) (H := H) (D := D)) (mem_rightI (F := F) (H := H) (D := D)).symm

theorem left_subF : left F H ⊆ F := filter_subset _ _

theorem leftI_subF : leftI F H ⊆ F := filter_subset _ _

/-- A selection from the strict left side. -/
theorem sel_lt [Fintype P] (fl : Flows) (A : Ambient cup Q) (h6 : SixCups cup Q F) {k : ℕ}
    (hk : ∀ T : Finset P, (∀ D ∈ left F H, ∃ v ∈ D, v ∈ T) → k ≤ #T) : ∃ r : Fin k → Fin 6 → P, Sel cup Q F r ∧ ∀ j i, r j i < H := by
  obtain ⟨r, hr⟩ := fl.plain P cup Q (left F H) A (h6.mono left_subF) k hk
  exact ⟨r, hr.mono left_subF, fun j i => (Side.left_pts ((hr.six j).live i)).2⟩

/-- A selection from the left side with its cups that end at `H`. -/
theorem sel_le [Fintype P] (fl : Flows) (A : Ambient cup Q) (h6 : SixCups cup Q F) {k : ℕ}
    (hk : ∀ T : Finset P, (∀ D ∈ leftI F H, ∃ v ∈ D, v ∈ T) → k ≤ #T) : ∃ r : Fin k → Fin 6 → P, Sel cup Q F r ∧ ∀ j i, r j i ≤ H := by
  obtain ⟨r, hr⟩ := fl.plain P cup Q (leftI F H) A (h6.mono leftI_subF) k hk
  refine ⟨r, hr.mono leftI_subF, fun j i => ?_⟩
  obtain ⟨D, hD, hd⟩ := mem_pts.1 ((hr.six j).live i)
  exact (mem_leftI.1 hD).2 _ hd

/-- **No genuine split**, neither in the original situation nor after one isolated cup: "The number of hits required is then N+2−m". -/
theorem no_split [Fintype P] (rows : Rows) (fl : Flows) (A : Ambient cup Q) (C : Corner cup Q F H) {m : Bool}
    (hp : m = true → ∃ A, Prefix cup Q F A) (bad : ¬ Cov F (num cup Q F + 1 - m.toNat)) : False := by
  have B := A.ban
  have h6 := C.six
  have hD : ∀ D ∈ F, D.Nonempty := fun D hD => card_pos.1 (by rw [(h6 D hD).2.2]; norm_num)
  obtain ⟨k, hk, hk'⟩ := exists_min_cov (F := left F H) fun D h => hD D (mem_left.1 h).1
  obtain ⟨l, hl, hl'⟩ := exists_min_cov (F := right F H) fun D h => hD D (mem_right.1 h).1
  have pos : ∀ {G : Finset (Finset P)} {j : ℕ}, G.Nonempty → Cov G j → 1 ≤ j := by
    rintro G j ⟨D, hD⟩ ⟨T, h1, h2⟩
    obtain ⟨v, _, hv⟩ := h2 D hD
    exact (card_pos.2 ⟨v, hv⟩).trans_le h1
  have hk1 := pos C.left_ne hk
  have hl1 := pos C.right_ne hl
  -- "H and both strict transversals together suffice"
  have hc : Cov F (k + l + 1) := Cov.of_del (v := H) (hk.union hl (corner_sides B h6 C.live C.corner))
  have h1 : num cup Q F + 1 - m.toNat < k + l + 1 := by
    by_contra h
    exact bad (hc.mono (by omega))
  have hm1 : m.toNat ≤ 1 := by cases m <;> decide
  obtain ⟨r, hr, hrH⟩ := sel_lt (H := H) fl A h6 hk'
  obtain ⟨s, hs, hsH⟩ := sel_lt (P := Pᵒᵈ) (H := H) (k := l) fl A.dual (SixCups.dual h6) fun T hT => hl' T fun D hD =>
    hT D (by rw [left_dual]; exact hD)
  have sel : SplitSel cup Q F H .none false r s fun _ => H := ⟨hr, hs, hrH, hsH, nofun, nofun, nofun, nofun⟩
  obtain ⟨hk4, hl4, h2⟩ := bound_strict rows A C hp sel hk1 hl1
  -- "at least one side with its H incidences included takes one more hit"
  by_cases hL : Cov (leftI F H) k
  · by_cases hR : Cov (rightI F H) l
    · refine bad ((hL.union hR fun D hDF => ?_).mono (by omega))
      by_cases hHD : H ∈ D
      · rcases corner_role h6 C.corner hDF hHD with h3 | h3
        · exact Or.inl (mem_leftI.2 ⟨hDF, h3.2⟩)
        · exact Or.inr (mem_rightI.2 ⟨hDF, h3.2⟩)
      · rcases corner_sides B h6 C.live C.corner D (mem_del.2 ⟨hDF, hHD⟩) with h3 | h3
        · exact Or.inl (mem_leftI.2 ⟨hDF, fun d hd => ((mem_left.1 h3).2 d hd).le⟩)
        · exact Or.inr (mem_rightI.2 ⟨hDF, fun d hd => ((mem_right.1 h3).2 d hd).le⟩)
    · obtain ⟨s', hs', hsH'⟩ := sel_le (P := Pᵒᵈ) (H := H) (k := l + 1) fl A.dual (SixCups.dual h6) fun T hT =>
        not_cov (P := P) hR T fun D hD => hT D (by rw [leftI_dual]; exact hD)
      rcases split_off (P := Pᵒᵈ) (H := H) hs' hsH' with h3 | ⟨s₀, t, h3, h4, h5, h7⟩
      · have := (bound_strict rows A C (t := fun _ => H) hp ⟨hr, hs', hrH, h3, nofun, nofun, nofun, nofun⟩ hk1 (by omega)).2.2
        omega
      · have := bound_joint (P := P) rows A C (t := t) (inc := .startsAt) hp (by decide) ⟨hr, h3, hrH, h4, nofun, fun _ => h5, nofun, fun _ _ => h7⟩
          hk1 hl1 hk4 hl4
        omega
  · obtain ⟨r', hr', hrH'⟩ := sel_le (H := H) fl A h6 (k := k + 1) fun T hT => not_cov hL T hT
    rcases split_off hr' hrH' with h3 | ⟨r₀, t, h3, h4, h5, h7⟩
    · have := (bound_strict rows A C (t := fun _ => H) hp ⟨hr', hs, h3, hsH, nofun, nofun, nofun, nofun⟩ (by omega) hl1).2.2
      omega
    · have := bound_joint rows A C (t := t) (inc := .endsAt) hp (by decide) ⟨h3, hs, h4, hsH, fun _ => h5, nofun, fun _ _ => h7, nofun⟩
        hk1 hl1 hk4 hl4
      omega

end NoSplit

end Heptagon.Cover21
