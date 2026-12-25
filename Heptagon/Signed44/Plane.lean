/- Origin: A. Uyar (MIT), published/ES7/Plane.lean; abstract version (signs with the four-point rule instead of points of the plane). -/
module

public import Heptagon.Ballot

/-!
# Abstract version of `ES7.Plane`

A `Pattern` replaces the finite set of points of the plane together with its projective order: finitely many places (real
numbers, used only as a linear order) and a sign for every triple, with the four-point rule on these places. No
coordinates, no determinants, no convexity. The names are those of the original, so that the other files are unchanged:

* `GeneralPosition S` has no content here (every triple is a cup or a cap by definition);
* `HasHeptagon S` means: a 6-cap, or a cup and a cap with common ends and at least 9 points together.
-/

@[expose] public section
noncomputable section
namespace ES7A
open Finset

/-- Places on the line with the signs of their triples. -/
structure Pattern where
  Q : Finset ℝ
  cup : ℝ → ℝ → ℝ → Prop
  rule : ∀ a ∈ Q, ∀ b ∈ Q, ∀ c ∈ Q, ∀ d ∈ Q, a < b → b < c → c < d →
    ¬ (cup a b c ∧ ¬ cup a b d ∧ cup a c d) ∧ ¬ (¬ cup a b c ∧ cup a b d ∧ ¬ cup a c d) ∧
    ¬ (cup a b c ∧ ¬ cup a b d ∧ cup b c d) ∧ ¬ (¬ cup a b c ∧ cup a b d ∧ ¬ cup b c d) ∧
    ¬ (cup a b c ∧ ¬ cup a c d ∧ cup b c d) ∧ ¬ (¬ cup a b c ∧ cup a c d ∧ ¬ cup b c d) ∧
    ¬ (cup a b d ∧ ¬ cup a c d ∧ cup b c d) ∧ ¬ (¬ cup a b d ∧ cup a c d ∧ ¬ cup b c d)

/-- No content: a triple is a cup or a cap. Kept so that the other files do not change. -/
def GeneralPosition (_ : Pattern) : Prop := True

/-- A 6-cap, or a cup and a cap with common ends and at least 9 points together. -/
def HasHeptagon (S : Pattern) : Prop :=
  (∃ T ⊆ S.Q, T.card = 6 ∧ Heptagon.IsCap S.cup T) ∨
  ∃ T ⊆ S.Q, ∃ U ⊆ S.Q, ∃ a b, a < b ∧ Heptagon.IsCup S.cup T ∧ Heptagon.IsCap S.cup U ∧
    a ∈ T ∧ b ∈ T ∧ a ∈ U ∧ b ∈ U ∧ (∀ x ∈ T, a ≤ x ∧ x ≤ b) ∧ (∀ x ∈ U, a ≤ x ∧ x ≤ b) ∧ 9 ≤ T.card + U.card

/-- No content: the order is part of the pattern. -/
structure Frame (S : Pattern) where

def Frame.Q {S : Pattern} (_ : Frame S) : Finset ℝ := S.Q

end ES7A
