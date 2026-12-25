/- Origin: after A. Uyar and C. Rey Gonzalez (MIT), published/Published.lean; abstract version (signs with the four-point rule instead of points of the plane). -/
module

public import Heptagon.Signed44.Refs69
public import Heptagon.Signed44.TerminalSame22
public import Heptagon.Signed44.TRead

/-!
# The facts of the preprint from unsatisfiable formulas only

For a frame `F` of a finite plane set `S` in general position without a convex 7-gon and a balanced set `K`
(no 6-cup, no 6-cap), the bound of 44 points and the fields of `Heptagon.PublishedFacts`, in the words of
`ES7A`. The only other hypotheses are that 62 propositional formulas are unsatisfiable:

* `T24Unsat` : the formula of T24 (Uyar), `GenT.blocks`;
* `Same23Unsat` : the 10 formulas S23_3 to S23_11 and Y12;
* `Formulas69` : the other 51 formulas of the preprint for kept points.

`terminal_any_of_23` and `Frame.Ctx.make` are copied without change from `Final69.lean` of Rey González (MIT);
the rest of that file is about rejected points and is not needed here.
-/

@[expose] public section

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical
namespace ES7A
open Finset Frame

/-- El caso del mismo color se deduce de la cota más fuerte para 23.
El caso del color opuesto sigue usando la hipótesis terminal de Uyar. -/
theorem terminal_any_of_23 {S : Pattern} {F : Frame S} (u : Same23Unsat)
    (gp : GeneralPosition S) (avoid : ¬ HasHeptagon S)
    (term : F.Terminal) : F.TerminalAny := by
  intro K bal T sub c no x hx h
  have other : ∀ d, d ≠ c → ¬ F.Has (!d) T 5 := fun d ne => by
    rwa [show (!d) = c from (Bool.eq_not.mpr ne.symm).symm]
  rcases h with ⟨mx,d,st⟩ | ⟨mn,d,en⟩
  · by_cases dc : d = c
    · subst d
      have := terminal_same22 u gp avoid bal sub no hx (.inl ⟨mx,st⟩)
      omega
    have := term K bal T sub d (other d dc) x hx (.inl ⟨mx,st⟩)
    omega
  by_cases dc : d = c
  · subst d
    have := terminal_same22 u gp avoid bal sub no hx (.inr ⟨mn,en⟩)
    omega
  have := term K bal T sub d (other d dc) x hx (.inr ⟨mn,en⟩)
  omega

/-- El contexto de `kept44` para un conjunto equilibrado. -/
theorem Frame.Ctx.make {S : Pattern} {F : Frame S} {K : Finset ℝ} (gp : GeneralPosition S)
    (avoid : ¬ HasHeptagon S) (term : F.Terminal) (u' : Same23Unsat)
    (bal : F.Balanced K) : Ctx F K where
  gp := gp
  avoid := avoid
  bal := bal
  anyK := fun T sub c no x hx h => terminal_any_of_23 u' gp avoid term K bal T sub c no x hx h
  same := fun _ sub _ no _ hx h => terminal_same22 u' gp avoid bal sub no hx h

namespace Published
variable {S : Pattern} {K : Finset ℝ}

/-- The context of the preprint, from formulas. -/
theorem ctx (t24 : T24Unsat) (s23 : Same23Unsat) (F : Frame S) (gp : GeneralPosition S)
    (avoid : ¬ HasHeptagon S) (bal : F.Balanced K) : Ctx F K :=
  Ctx.make gp avoid (terminal_of_formula t24 F gp avoid) s23 bal

/-- **Theorem 1.3.** A balanced set has at most 44 points. -/
theorem kept44_of_formulas (t24 : T24Unsat) (s23 : Same23Unsat) (f69 : Formulas69)
    (F : Frame S) (gp : GeneralPosition S) (avoid : ¬ HasHeptagon S) (bal : F.Balanced K) :
    K.card ≤ 44 :=
  (ctx t24 s23 F gp avoid bal).kept44 f69.refs

/-- Field `terminal` (T24): a set without five-chains of colour `c` whose last point starts one of the other colour. -/
theorem terminal_of_formulas (t24 : T24Unsat)
    (F : Frame S) (gp : GeneralPosition S) (avoid : ¬ HasHeptagon S) (bal : F.Balanced K)
    (c : Bool) (X : Finset ℝ) (sub : X ⊆ K) (y : ℝ) (hy : y ∈ X) (last : ∀ v ∈ X, v ≤ y)
    (no : ∀ v ∈ X, ¬ F.Ends c X 5 v) (st : F.Starts (!c) K 5 y) : X.card ≤ 23 :=
  terminal_of_formula t24 F gp avoid K bal X sub (!c)
    (fun h => by obtain ⟨v,hv,e⟩ := h.ends (by decide); exact no v hv (by simpa using e)) y hy (.inl ⟨last,st⟩)

/-- Field `same` (Lemma 4.1): the last point starts a five-chain of the missing colour. -/
theorem same_of_formulas (s23 : Same23Unsat)
    (F : Frame S) (gp : GeneralPosition S) (avoid : ¬ HasHeptagon S) (bal : F.Balanced K)
    (c : Bool) (X : Finset ℝ) (sub : X ⊆ K) (y : ℝ) (hy : y ∈ X) (last : ∀ v ∈ X, v ≤ y)
    (no : ∀ v ∈ X, ¬ F.Ends c X 5 v) (st : F.Starts c K 5 y) : X.card ≤ 22 :=
  terminal_same22 s23 gp avoid bal sub
    (fun h => by obtain ⟨v,hv,e⟩ := h.ends (by decide); exact no v hv e) hy (.inl ⟨last,st⟩)

/-- Proposition 5.5(B) in the preprint's words. -/
theorem noMarks_of_formulas (t24 : T24Unsat) (s23 : Same23Unsat) (f69 : Formulas69)
    (F : Frame S) (gp : GeneralPosition S) (avoid : ¬ HasHeptagon S) (bal : F.Balanced K)
    (c : Bool) (p m : ℕ) (m4 : 4 ≤ m) (p11 : p ≤ 11) (h : 7 ≤ m ∨ p ≤ m + 1) : ¬ MarksCfg F K c p m :=
  f69.noMarks (ctx t24 s23 F gp avoid bal) c p m m4 p11 h

/-- Field `marks` (Proposition 5.5(B), KR). -/
theorem marks_of_formulas (t24 : T24Unsat) (s23 : Same23Unsat) (f69 : Formulas69)
    (F : Frame S) (gp : GeneralPosition S) (avoid : ¬ HasHeptagon S) (bal : F.Balanced K)
    (c : Bool) (C : Finset ℝ) (hC : C ⊆ K) (M : Finset ℝ) (hM : M ⊆ K) (y : ℝ) (hy : y ∈ C)
    (h23 : C.card = 23) (last : ∀ v ∈ C, v ≤ y) (st : F.Starts c K 5 y)
    (no : ∀ v ∈ C, ¬ F.Ends (!c) K 5 v) (pass : ∀ v ∈ C, F.Ends c K 5 v → F.Starts c K 5 v)
    (h11 : (C.filter (F.Ends c K 5)).card ≤ 11) (m4 : 4 ≤ M.card)
    (mk : ∀ v ∈ M, v < y ∧ F.Ends (!c) (insert v C) 5 v ∧ F.Starts (!c) K 5 v) :
    M.card + 2 ≤ (C.filter (F.Ends c K 5)).card := by
  by_contra h
  exact noMarks_of_formulas t24 s23 f69 F gp avoid bal c _ _ m4 h11 (.inr (by omega))
    ⟨C,M,y,hC,hM,h23,rfl,hy,last,st,no,pass,le_rfl,mk⟩

/-- Proposition 5.5(C) in the preprint's words. -/
theorem noVMarks_of_formulas (t24 : T24Unsat) (s23 : Same23Unsat) (f69 : Formulas69)
    (F : Frame S) (gp : GeneralPosition S) (avoid : ¬ HasHeptagon S) (bal : F.Balanced K)
    (c : Bool) (p : ℕ) (p4 : p ≤ 4) : ¬ VMarksCfg F K c p 4 :=
  f69.noVMarks (ctx t24 s23 F gp avoid bal) c p p4

/-- Field `vmarks` (Proposition 5.5(C), V). -/
theorem vmarks_of_formulas (t24 : T24Unsat) (s23 : Same23Unsat) (f69 : Formulas69)
    (F : Frame S) (gp : GeneralPosition S) (avoid : ¬ HasHeptagon S) (bal : F.Balanced K)
    (c : Bool) (C : Finset ℝ) (hC : C ⊆ K) (M : Finset ℝ) (hM : M ⊆ K) (y : ℝ) (hy : y ∈ C)
    (h23 : C.card = 23) (last : ∀ v ∈ C, v ≤ y) (st : F.Starts c K 5 y)
    (no : ∀ v ∈ C, ¬ F.Ends (!c) K 5 v) (pass : ∀ v ∈ C, F.Ends c K 5 v → F.Starts c K 5 v)
    (h4 : (C.filter (F.Ends c K 5)).card ≤ 4) (m4 : M.card = 4) :
    ¬ ∀ v ∈ M, v < y ∧ F.Ends (!c) (insert v C) 5 v := fun mk =>
  noVMarks_of_formulas t24 s23 f69 F gp avoid bal c _ h4
    ⟨C,M,y,hC,hM,h23,m4,hy,last,st,no,pass,le_rfl,mk⟩

/-- Proposition 5.5(D) in the preprint's words. -/
theorem noBlocks_of_formulas (t24 : T24Unsat) (s23 : Same23Unsat) (f69 : Formulas69)
    (F : Frame S) (gp : GeneralPosition S) (avoid : ¬ HasHeptagon S) (bal : F.Balanced K) :
    ¬ ABCfg F K :=
  f69.noBlocks (ctx t24 s23 F gp avoid bal)

/-- Field `blocks` (Proposition 5.5(D), AB). -/
theorem blocks_of_formulas (t24 : T24Unsat) (s23 : Same23Unsat) (f69 : Formulas69)
    (F : Frame S) (gp : GeneralPosition S) (avoid : ¬ HasHeptagon S) (bal : F.Balanced K)
    (A : Finset ℝ) (hA : A ⊆ K) (B : Finset ℝ) (hB : B ⊆ K) (lt : ∀ a ∈ A, ∀ b ∈ B, a < b)
    (noEnd : ∀ a ∈ A, ∀ d, ¬ F.Ends d K 5 a) (noStart : ∀ b ∈ B, ∀ d, ¬ F.Starts d K 5 b)
    (h19 : 19 ≤ A.card) : ¬ 10 ≤ B.card := fun h10 =>
  noBlocks_of_formulas t24 s23 f69 F gp avoid bal ⟨A,B,hA,hB,lt,noEnd,noStart,h19,h10⟩

/-- Proposition 5.5(E) in the preprint's words. -/
theorem noPass_of_formulas (t24 : T24Unsat) (s23 : Same23Unsat) (f69 : Formulas69)
    (F : Frame S) (gp : GeneralPosition S) (avoid : ¬ HasHeptagon S) (bal : F.Balanced K) (c : Bool) :
    (PP F K c).card < 11 ∨ (PP F K (!c)).card < 12 :=
  f69.noPass (ctx t24 s23 F gp avoid bal) c

/-- Field `pass` (Proposition 5.5(E), D). -/
theorem pass_of_formulas (t24 : T24Unsat) (s23 : Same23Unsat) (f69 : Formulas69)
    (F : Frame S) (gp : GeneralPosition S) (avoid : ¬ HasHeptagon S) (bal : F.Balanced K) (c : Bool) :
    ¬ (11 ≤ (K.filter fun v => F.Ends c K 5 v ∧ F.Starts c K 5 v).card ∧
      12 ≤ (K.filter fun v => F.Ends (!c) K 5 v ∧ F.Starts (!c) K 5 v).card) := by
  have := noPass_of_formulas t24 s23 f69 F gp avoid bal c
  unfold PP at this
  omega

end Published
end ES7A
