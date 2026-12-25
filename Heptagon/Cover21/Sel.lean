/-
Copyright (c) 2026 Wilhelm Klopp. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AI systems (Claude, by Anthropic), directed by Wilhelm Klopp
-/
module

public import Heptagon.Cover22.Sorting

/-!
# Selected paths

After "Twenty-one points meet every six-cup, and ES(7) at most 66" (hexagonmath.org/2612.07818).

`Ang cup F r`: an angular system, `k` six-cups `r j 0 < … < r j 5` on the live points of `F` with different starts, different ends and a
negative cross turn wherever two of them have the same point at the same inner position (sections 3 and 7 of check/proof.md). The numbering of the
paths is arbitrary, so the notion is symmetric under reflection (`Ang.dual`) and is kept by every choice of paths (`Ang.comp`).
Different incoming and different outgoing neighbours at a shared position follow (`Ang.in_ne`, `Ang.out_ne`).

`Elig cup Q s`, `EligR cup Q e`: the eligible starts and ends of section 7, with ranks in `Q`. High starts (first digit 3) are eligible.

`Sel cup Q F r`: the paths of an angular system numbered by their starts, with all eligible first pairs and all eligible last pairs sorted.
The sorting of high pairs in section 3 is the special case `Sel.high_lt`, `Sel.high_lt'`. A choice of some of the paths in the same order is
again a `Sel` (`Sel.comp`), a `Sel` read from right to left is one after renumbering (`Sel.dual`).
-/

@[expose] public section

open Finset

namespace Heptagon.Cover21

open FourCap Cover22

variable {P : Type*} [LinearOrder P] {cup : P → P → P → Prop} {Q : Finset P} {F G : Finset (Finset P)}

/-! ### Angular systems -/

/-- `k` paths of the slope network of section 3, in any numbering. -/
structure Ang (cup : P → P → P → Prop) (F : Finset (Finset P)) {k : ℕ} (r : Fin k → Fin 6 → P) : Prop where
  /-- "Each path represents a six-cup ... Its endpoints occur in the corresponding roles in the family, although the whole path may be
  new." -/
  six : ∀ j, SixIn cup F (r j)
  /-- "Starts are distinct, ..." -/
  start_ne : ∀ i j, i ≠ j → r i 0 ≠ r j 0
  /-- "... ends are distinct, ..." -/
  end_ne : ∀ i j, i ≠ j → r i 5 ≠ r j 5
  /-- "... and at each shared position the paths use disjoint slope intervals ... At least one of their two cross turns must be negative."
  Here `a`, `b`, `c` are three consecutive positions. -/
  cross : ∀ i j, i ≠ j → ∀ a b c : Fin 6, (a : ℕ) + 1 = b → (b : ℕ) + 1 = c → Cross cup (r i) (r j) a b c

theorem _root_.Heptagon.Cover22.SixIn.mono_fam {r : Fin 6 → P} (h : SixIn cup F r) (hFG : F ⊆ G) : SixIn cup G r where
  mono := h.mono
  isCup := h.isCup
  live := fun i => by
    obtain ⟨D, hD, hd⟩ := mem_pts.1 (h.live i)
    exact mem_pts.2 ⟨D, hFG hD, hd⟩
  start := starts_mono hFG h.start
  last := ends_mono hFG h.last

namespace Ang

variable {k l : ℕ} {r : Fin k → Fin 6 → P}

/-- "They cannot share the same incoming ... edge there." -/
theorem in_ne (h : Ang cup F r) {i j : Fin k} (hij : i ≠ j) {a b : Fin 6} (hab : (a : ℕ) + 1 = b) (e : r i b = r j b) : r i a ≠ r j a := by
  intro e'
  by_cases hb : (b : ℕ) = 5
  · obtain rfl : b = 5 := Fin.ext hb
    exact h.end_ne i j hij e
  · obtain ⟨c, hc⟩ : ∃ c : Fin 6, (b : ℕ) + 1 = c := ⟨⟨b + 1, by omega⟩, rfl⟩
    have h1 : a < b := Fin.lt_def.2 (by omega)
    have h2 : b < c := Fin.lt_def.2 (by omega)
    rcases h.cross i j hij a b c hab hc e with n | n
    · exact n (by rw [e, e']; exact (h.six j).isCup a b c h1 h2)
    · exact n (by rw [← e, ← e']; exact (h.six i).isCup a b c h1 h2)

/-- "They cannot share the same ... outgoing edge there." -/
theorem out_ne (h : Ang cup F r) {i j : Fin k} (hij : i ≠ j) {a b : Fin 6} (hab : (a : ℕ) + 1 = b) (e : r i a = r j a) : r i b ≠ r j b :=
  fun e' => h.in_ne hij hab e' e

theorem comp (h : Ang cup F r) {f : Fin l → Fin k} (hf : Function.Injective f) : Ang cup F fun j => r (f j) where
  six := fun _ => h.six _
  start_ne := fun _ _ hij => h.start_ne _ _ (hf.ne hij)
  end_ne := fun _ _ hij => h.end_ne _ _ (hf.ne hij)
  cross := fun _ _ hij => h.cross _ _ (hf.ne hij)

theorem mono (h : Ang cup F r) (hFG : F ⊆ G) : Ang cup G r :=
  ⟨fun j => (h.six j).mono_fam hFG, h.start_ne, h.end_ne, h.cross⟩

/-- Reading from right to left: position `i` becomes position `5 - i`, the numbering of the paths stays. -/
theorem dual (h : Ang cup F r) : Ang (P := Pᵒᵈ) (rev cup) F fun j i => r j i.rev where
  six := fun j => (h.six j).dual
  start_ne := fun i j hij => h.end_ne i j hij
  end_ne := fun i j hij => h.start_ne i j hij
  cross := fun i j hij a b c hab hbc e => by
    have h1 := h.cross i j hij c.rev b.rev a.rev (by simp only [Fin.val_rev]; omega) (by simp only [Fin.val_rev]; omega) e
    refine h1.symm.imp (fun n => ?_) fun n => ?_
    · intro hc
      refine n ?_
      have hc : cup (r j c.rev) (r i b.rev) (r i a.rev) := hc
      rwa [show r i b.rev = r j b.rev from e] at hc
    · intro hc
      refine n ?_
      have hc : cup (r i c.rev) (r j b.rev) (r j a.rev) := hc
      rwa [← show r i b.rev = r j b.rev from e] at hc

/-- Numbering by the starts. -/
theorem exists_perm (h : Ang cup F r) : ∃ ρ : Equiv.Perm (Fin k), ∀ i j, i < j → r (ρ i) 0 < r (ρ j) 0 := by
  have hinj : Function.Injective fun i => r i 0 := fun i j e => by
    by_contra hij
    exact h.start_ne i j hij e
  exact ⟨Tuple.sort fun i => r i 0,
    fun i j hij => (Tuple.monotone_sort fun i => r i 0).strictMono_of_injective (hinj.comp (Tuple.sort _).injective) hij⟩

end Ang

/-! ### Eligible pairs -/

section
variable (cup) [∀ a b c, Decidable (cup a b c)] (Q)

/-- "Call a start s eligible when h(s)=3 or some earlier point u of Q has W(u,s)≤2." -/
def Elig (s : P) : Prop := (lab cup Q s).1 = 3 ∨ ∃ u ∈ Q, u < s ∧ rkE cup Q u s ≤ 2

/-- The reflection: `g(e) = 3` or some later point `u` of `Q` has `D(e,u) ≤ 2`. -/
def EligR (e : P) : Prop := (labR cup Q e).1 = 3 ∨ ∃ u ∈ Q, e < u ∧ rk (neg cup) Q e u ≤ 2

/-- **The selected paths.** Everything the texts say about a selection as such; the counts of labels and the prescribed endpoints are
extra data of the single configurations. -/
structure Sel (F : Finset (Finset P)) {k : ℕ} (r : Fin k → Fin 6 → P) : Prop where
  ang : Ang cup F r
  /-- "Index the paths by their distinct starts in increasing order." -/
  start_lt : ∀ i j, i < j → r i 0 < r j 0
  /-- "Sort all eligible starts and their seconds together by exchanges." -/
  first_lt : ∀ i j, Elig cup Q (r i 0) → Elig cup Q (r j 0) → r i 0 < r j 0 → r i 1 < r j 1
  /-- "Reflect to sort additional last pairs." -/
  last_lt : ∀ i j, EligR cup Q (r i 5) → EligR cup Q (r j 5) → r i 5 < r j 5 → r i 4 < r j 4

/-- The start labels in use in a selection. -/
def sLabs {k : ℕ} (r : Fin k → Fin 6 → P) : Finset (ℕ × ℕ) := univ.image fun j => lab cup Q (r j 0)

/-- The end labels in use in a selection. -/
def eLabs {k : ℕ} (r : Fin k → Fin 6 → P) : Finset (ℕ × ℕ) := univ.image fun j => labR cup Q (r j 5)

end

section
variable [∀ a b c, Decidable (cup a b c)] {k l : ℕ} {r : Fin k → Fin 6 → P}

theorem Elig.of_high {s : P} (h : (lab cup Q s).1 = 3) : Elig cup Q s := Or.inl h

theorem EligR.of_high {s : P} (h : (labR cup Q s).1 = 3) : EligR cup Q s := Or.inl h

theorem elig_dual {e : P} : Elig (P := Pᵒᵈ) (rev cup) Q e ↔ EligR cup Q e := Iff.rfl

theorem eligR_dual {e : P} : EligR (P := Pᵒᵈ) (rev cup) Q e ↔ Elig cup Q e := Iff.rfl

theorem mem_sLabs {t : ℕ × ℕ} : t ∈ sLabs cup Q r ↔ ∃ j, lab cup Q (r j 0) = t := by simp [sLabs]

theorem mem_eLabs {t : ℕ × ℕ} : t ∈ eLabs cup Q r ↔ ∃ j, labR cup Q (r j 5) = t := by simp [eLabs]

namespace Sel

theorem six (h : Sel cup Q F r) (j : Fin k) : SixIn cup F (r j) := h.ang.six j

/-- "Sort them in the same order as their associated starts": the high first pairs. -/
theorem high_lt (h : Sel cup Q F r) (i j : Fin k) (hi : (lab cup Q (r i 0)).1 = 3) (hj : (lab cup Q (r j 0)).1 = 3)
    (hij : r i 0 < r j 0) : r i 1 < r j 1 := h.first_lt i j (.of_high hi) (.of_high hj) hij

/-- "The same operation sorts high final pairs." -/
theorem high_lt' (h : Sel cup Q F r) (i j : Fin k) (hi : (labR cup Q (r i 5)).1 = 3) (hj : (labR cup Q (r j 5)).1 = 3)
    (hij : r i 5 < r j 5) : r i 4 < r j 4 := h.last_lt i j (.of_high hi) (.of_high hj) hij

/-- Eligible pairs have distinct second points. -/
theorem first_ne (h : Sel cup Q F r) {i j : Fin k} (hij : i ≠ j) (hi : Elig cup Q (r i 0)) (hj : Elig cup Q (r j 0)) :
    r i 1 ≠ r j 1 := by
  rcases lt_or_gt_of_ne (h.ang.start_ne i j hij) with hl | hl
  · exact (h.first_lt i j hi hj hl).ne
  · exact (h.first_lt j i hj hi hl).ne'

theorem last_ne (h : Sel cup Q F r) {i j : Fin k} (hij : i ≠ j) (hi : EligR cup Q (r i 5)) (hj : EligR cup Q (r j 5)) :
    r i 4 ≠ r j 4 := by
  rcases lt_or_gt_of_ne (h.ang.end_ne i j hij) with hl | hl
  · exact (h.last_lt i j hi hj hl).ne
  · exact (h.last_lt j i hj hi hl).ne'

/-- "Sorting persists after dropping any paths." -/
theorem comp (h : Sel cup Q F r) {f : Fin l → Fin k} (hf : StrictMono f) : Sel cup Q F fun j => r (f j) where
  ang := h.ang.comp hf.injective
  start_lt := fun _ _ hij => h.start_lt _ _ (hf hij)
  first_lt := fun _ _ => h.first_lt _ _
  last_lt := fun _ _ => h.last_lt _ _

theorem mono (h : Sel cup Q F r) (hFG : F ⊆ G) : Sel cup Q G r := ⟨h.ang.mono hFG, h.start_lt, h.first_lt, h.last_lt⟩

/-- A selection read from right to left; the paths are numbered anew by their ends. -/
theorem dual (h : Sel cup Q F r) :
    ∃ ρ : Equiv.Perm (Fin k), Sel (P := Pᵒᵈ) (rev cup) Q F fun j i => r (ρ j) i.rev := by
  obtain ⟨ρ, hρ⟩ := h.ang.dual.exists_perm
  exact ⟨ρ, h.ang.dual.comp ρ.injective, hρ, fun i j hi hj hij => h.last_lt (ρ j) (ρ i) hj hi hij,
    fun i j hi hj hij => h.first_lt (ρ j) (ρ i) hj hi hij⟩

end Sel

end

end Heptagon.Cover21
