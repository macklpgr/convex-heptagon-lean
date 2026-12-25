/-
Copyright (c) 2026 Wilhelm Klopp. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AI systems (Claude, by Anthropic), directed by Wilhelm Klopp
-/
module

public import Heptagon.Cover21.Sel
public import Heptagon.Cover22.Count

/-!
# The configurations of the 168 rows

After "Twenty-one points meet every six-cup, and ES(7) at most 66" (hexagonmath.org/2612.07818).

A row of the ledger (check/ledger.tsv in github.com/macklpgr/convex-heptagon-66) says that some configuration does not exist. The configurations are stated here without any formula:
a selection of 6-cups (`Sel`, Sel.lean), its numbers of labels, and those facts about the live points that cannot be derived from the rest.
All ranks and labels are those of the whole of `Q`. `F` is always a family of 6-cups that only serves to say which points are live and which
of them are starts and ends of members; no configuration says anything about the number of points that meet `F`.

What the assignment texts prove from these facts (nonextension, edge fact, exclusion of the labels 11 and 21, overlap sums, separation at
an isolated cup, terminal caps, low ends, the extra cups `y → e`, `y'`, `t → f`) is NOT a field: it follows from the fields by lemmas on `Q`.
Where a text takes a point or a cup of the given family, it comes from `Stuck cup Q F` (each label belongs to at least two points) and `F`.

| group of the ledger | rows | configuration | statement |
|---|---|---|---|
| split (cover22, split21) | 26 + 47 | `ConfSplit` | `NoSplit S`, `S` in `splitRows` |
| chord | 10 | `ConfChord` | `NoChord a b`, `chordRows` |
| stage | 13 | `ConfStage` | `NoStage a b`, `stageRows` |
| small (ordered) | 1 | `ConfPair` | `NoPair` |
| small (special3) | 4 | `ConfThree` | `NoThree k`, `threeRows` |
| isolated, d = 1 | 7 | `ConfOne`, no alternative | `NoOne a b none`, `oneRows` |
| isolated, d = 2 | 4 | `ConfTwo` | `NoTwo a b`, `twoRows` |
| ends | 9 | `ConfTwo` | `NoTwo a b`, `endsRows` |
| single_lower | 11 | `ConfOne` | `NoOne a b alt`, `lowerRows` |
| single_upper | 36 | `ConfOne` | `NoOne a b (some alt)`, `upperRows` |

`Rows` is the conjunction of all of them. The lists contain the ledger keys as strings.
-/

@[expose] public section

open Finset

namespace Heptagon.Cover21

open FourCap Cover22

variable {P : Type*} [LinearOrder P]

section Conf

variable (cup : P → P → P → Prop) [∀ a b c, Decidable (cup a b c)] (Q : Finset P)

/-! ### Paths that may be dropped -/

section Keep
variable {k : ℕ} (r : Fin k → Fin 6 → P)

/-- Without path `j` the start `x` and a repeat of its label remain: "preserves x ... and both designated label repetitions". -/
def KeepS (x : P) (j : Fin k) : Prop := r j 0 ≠ x ∧ ∃ i, i ≠ j ∧ r i 0 ≠ x ∧ lab cup Q (r i 0) = lab cup Q x

/-- The same for the end `p`. -/
def KeepE (p : P) (j : Fin k) : Prop := r j 5 ≠ p ∧ ∃ i, i ≠ j ∧ r i 5 ≠ p ∧ labR cup Q (r i 5) = labR cup Q p

/-- The start label of path `j` occurs on another path. -/
def SharedS (j : Fin k) : Prop := ∃ i, i ≠ j ∧ lab cup Q (r i 0) = lab cup Q (r j 0)

/-- The end label of path `j` occurs on another path. -/
def SharedE (j : Fin k) : Prop := ∃ i, i ≠ j ∧ labR cup Q (r i 5) = labR cup Q (r j 5)

/-- What all selections of sections 5 to 7 have in common: "exactly a distinct start labels and b distinct end labels in the selection", the
extreme points `x`, `p` are used in their roles and "each of L(x), R(p) occurs at least twice in its role". -/
structure Quota (x p : P) (a b : ℕ) : Prop where
  numS : #(sLabs cup Q r) = a
  numE : #(eLabs cup Q r) = b
  start : ∃ j, r j 0 = x
  last : ∃ j, r j 5 = p
  repS : ∃ j, r j 0 ≠ x ∧ lab cup Q (r j 0) = lab cup Q x
  repE : ∃ j, r j 5 ≠ p ∧ labR cup Q (r j 5) = labR cup Q p

end Keep

/-- "L(x)≤R(p) as two-digit numbers." -/
def TagLe (s t : ℕ × ℕ) : Prop := s.1 < t.1 ∨ s.1 = t.1 ∧ s.2 ≤ t.2

/-! ### Genuine splits (check/details/strict.md, check/details/inclusive.md) -/

/-- A genuine split at `H`. As `Cover22.Corner`, but in place of the repetition of all labels (`Stuck`) only "all selected endpoints have positive
second digit even when an earlier isolated cup has been discarded". -/
structure Corner (F : Finset (Finset P)) (H : P) : Prop where
  six : SixCups cup Q F
  /-- "Only the positivity of both endpoint digits is needed in the new family." -/
  posS : ∀ x ∈ starts F, 1 ≤ (lab cup Q x).2
  posE : ∀ p ∈ ends F, 1 ≤ (labR cup Q p).2
  live : H ∈ pts F
  /-- "An interior upper vertex H has [i,H,j] negative for all live i<H<j." -/
  corner : ∀ d ∈ pts F, ∀ e ∈ pts F, d < H → H < e → ¬ cup d H e
  /-- "A genuine split is an H with some member strictly before H and another strictly after it." -/
  left_ne : (left F H).Nonempty
  right_ne : (right F H).Nonempty

/-- The letter b of a key: "choose x→q as the earlier isolated cup and choose a surviving cup from a start y of label L(x) and a surviving
cup to an end p of label R(q)." Here `x = A 0`, `q = A 5`, and `F` is the family without `A`. -/
structure Prefix (F : Finset (Finset P)) (A : Fin 6 → P) : Prop where
  mono : StrictMono A
  isCup : ∀ i j k : Fin 6, i < j → j < k → cup (A i) (A j) (A k)
  mem : ∀ i, A i ∈ Q
  /-- "All later witnesses, including both strict sides and H, were live then, hence strictly after q." -/
  gt : ∀ d ∈ pts F, A 5 < d
  /-- "The upper negatives through q apply to those live names." -/
  corner : ∀ i : Fin 6, i < 5 → ∀ e ∈ pts F, ¬ cup (A i) (A 5) e
  /-- "These exist by repetition in the original family." -/
  y : ∃ y ∈ starts F, lab cup Q y = lab cup Q (A 0)
  p : ∃ p ∈ ends F, labR cup Q p = labR cup Q (A 5)

/-- The shape of a split row: earlier cup (b), numbers of strict paths, witness through `H`, upper budget, flag d, and whether the witness lies in
the same angular selection as the strict paths of its side (families I and U of split21; the rows D there have it too and do not use it). -/
structure SShape where
  pre : Bool
  k : ℕ
  l : ℕ
  inc : Inc
  limit : ℕ
  tight : Bool
  joint : Bool
  deriving DecidableEq, Repr

/-- "At most one selected path ends at H": the extra path `t` together with the strict paths `r`. All properties of `Sel` concern two paths at a time, so
this says that `r` and `t` together form a `Sel`: "The high first-pair sort includes the extra path." -/
def Joint (F : Finset (Finset P)) {k : ℕ} (r : Fin k → Fin 6 → P) (t : Fin 6 → P) : Prop :=
  ∀ j, Sel cup Q F ![r j, t] ∨ Sel cup Q F ![t, r j]

/-- The configuration of a split row. Left paths are read from left to right, right paths from right to left (`s j 0` is the END, `s j 5` the
START, numbered by their ends from right to left), as in `Cover22.ConfSplit`: "For T,D the right paths are indexed in reverse chronological order." The witness `t` ends
at `H` (`inc = endsAt`), or it starts there and is read from right to left, so that `t 5 = H` in both cases.
That strict ends and penultimates are sorted together is part of `Sel`: strict ends have first digit 3. -/
structure ConfSplit (S : SShape) where
  F : Finset (Finset P)
  H : P
  corner : Corner cup Q F H
  pre : S.pre = true → ∃ A, Prefix cup Q F A
  r : Fin S.k → Fin 6 → P
  s : Fin S.l → Fin 6 → P
  /-- arbitrary if `inc = none` -/
  t : Fin 6 → P
  selL : Sel cup Q F r
  selR : Sel (P := Pᵒᵈ) (rev cup) Q F s
  strictL : ∀ j i, r j i < H
  strictR : ∀ j i, H < s j i
  witL : S.inc = .endsAt → Wit cup F H t
  witR : S.inc = .startsAt → Wit (P := Pᵒᵈ) (rev cup) F H t
  jointL : S.joint = true → S.inc = .endsAt → Joint cup Q F r t
  jointR : S.joint = true → S.inc = .startsAt → Joint (P := Pᵒᵈ) (rev cup) Q F s t
  /-- An upper bound for the labels on the selected paths, the additional path included; labels of earlier moves count only if a selected end has them. -/
  few : numSel cup Q S.inc r s t ≤ S.limit
  /-- "Thus on a proposed failure the budget is reached exactly and neither label of a droppable path can disappear on removing it." -/
  isTight : S.tight = true → Tight cup Q S.inc r s t S.limit

/-! ### The upper chord (check/details/chord.md, check/details/stage.md) -/

/-- "No interior upper vertex exists, all live i between x,p satisfy [x,i,p] positive." -/
structure Chord (F : Finset (Finset P)) (x p : P) : Prop where
  six : SixCups cup Q F
  /-- "Every label occurs on at least two different points in its role." -/
  stuck : Stuck cup Q F
  start : x ∈ starts F
  last : p ∈ ends F
  first_le : ∀ d ∈ pts F, x ≤ d
  le_last : ∀ d ∈ pts F, d ≤ p
  chord : ∀ d ∈ pts F, x < d → d < p → cup x d p

/-- The rows `chord`: "k=t+u+2, where t,u are the counts of labels actually represented in each role". -/
structure ConfChord (a b : ℕ) where
  F : Finset (Finset P)
  x : P
  p : P
  chord : Chord cup Q F x p
  r : Fin (a + b + 2) → Fin 6 → P
  sel : Sel cup Q F r
  quota : Quota cup Q r x p a b
  /-- "Suppose dropping one path preserves x,p and both designated label repetitions. Then it loses no label." -/
  pred : ∀ j, KeepS cup Q r x j → KeepE cup Q r p j → SharedS cup Q r j ∧ SharedE cup Q r j
  /-- "Reflect to arrange t≤u and, when t=u, L(x)≤R(p) numerically." -/
  tie : a = b → TagLe (lab cup Q x) (labR cup Q p)

/-- "There remains at least one upper vertex H, with no genuine split ... The kept cup is disjoint from them ... By minimality it is the whole family. The
isolated cup must start at x. Nothing else uses any point at or before H." -/
structure Iso (F : Finset (Finset P)) (H : P) (A : Fin 6 → P) : Prop where
  six : SixCups cup Q F
  stuck : Stuck cup Q F
  cupA : SixIn cup F A
  endA : A 5 = H
  corner : ∀ d ∈ pts F, ∀ e ∈ pts F, d < H → H < e → ¬ cup d H e
  rest : ∀ D ∈ F, (∀ d ∈ D, ∃ i, A i = d) ∨ ∀ d ∈ D, H < d

/-- The rows `stage`: "We have the earlier isolated cup to the left, then t+u+1 angular paths on live points, with the first start x and last end p
repeated in their respective labels. The strict points all lie on or below the chord x,p." The first start is `y` here. -/
structure ConfStage (a b : ℕ) where
  F : Finset (Finset P)
  H : P
  A : Fin 6 → P
  iso : Iso cup Q F H A
  y : P
  p : P
  first_le : ∀ d ∈ pts F, H < d → y ≤ d
  le_last : ∀ d ∈ pts F, d ≤ p
  chord : ∀ d ∈ pts F, y < d → d < p → cup y d p
  r : Fin (a + b + 1) → Fin 6 → P
  sel : Sel cup Q F r
  strict : ∀ j i, H < r j i
  quota : Quota cup Q r y p a b
  /-- "Drop any path other than the one starting x or the one ending p while keeping at least one further representative for each extreme label. Neither
  of its labels can disappear." Used in the rows (3,4) and (4,4). -/
  pred : 6 ≤ a + b → ∀ j, KeepS cup Q r y j → KeepE cup Q r p j → SharedS cup Q r j ∧ SharedE cup Q r j

/-! ### Two or three labels (check/details/two.md, check/details/three.md) -/

/-- The row `ordered`: "Four necessary hits would imply four ordered, disjoint six-cups", all starts with one label, all ends with one label. -/
structure ConfPair where
  c : Fin 4 → Fin 6 → P
  mono : ∀ i, StrictMono (c i)
  isCup : ∀ n, ∀ i j k : Fin 6, i < j → j < k → cup (c n i) (c n j) (c n k)
  mem : ∀ n i, c n i ∈ Q
  /-- "The 24 prescribed names are strictly ordered." -/
  sep : ∀ i j, i < j → c i 5 < c j 0
  labS : ∀ i j, lab cup Q (c i 0) = lab cup Q (c j 0)
  labE : ∀ i j, labR cup Q (c i 5) = labR cup Q (c j 5)

/-- The rows `special3`, cases 1 to 4: A₀ ends at H, B₀ ends at H, A₂ starts at H, B₁ starts at H. Three paths `a` with one end label, two paths `b` with
another one, all with the same start label. -/
structure ConfThree (kind : Fin 4) where
  F : Finset (Finset P)
  H : P
  six : SixCups cup Q F
  stuck : Stuck cup Q F
  live : H ∈ pts F
  corner : ∀ d ∈ pts F, ∀ e ∈ pts F, d < H → H < e → ¬ cup d H e
  a : Fin 3 → Fin 6 → P
  b : Fin 2 → Fin 6 → P
  /-- "Restoring the extra cup gives five paths with those same properties." -/
  ang : Ang cup F (Fin.append a b)
  labS : ∀ j, lab cup Q (Fin.append a b j 0) = lab cup Q (a 0 0)
  labA : ∀ j, labR cup Q (a j 5) = labR cup Q (a 0 5)
  labB : ∀ j, labR cup Q (b j 5) = labR cup Q (b 0 5)
  labAB : labR cup Q (a 0 5) ≠ labR cup Q (b 0 5)
  /-- "Consecutive paths in that order are entirely separated except that an end may equal the next start." -/
  sepA : ∀ i j, i < j → a i 5 ≤ a j 0
  sepB : ∀ i j, i < j → b i 5 ≤ b j 0
  /-- "In a class needing three hits, neither label can be 21", "each class has both labels different from 11": facts on the family, not on the
  selection. -/
  start_ok : lab cup Q (a 0 0) ≠ (1, 1) ∧ lab cup Q (a 0 0) ≠ (2, 1)
  endA_ok : labR cup Q (a 0 5) ≠ (1, 1) ∧ labR cup Q (a 0 5) ≠ (2, 1)
  endB_ok : labR cup Q (b 0 5) ≠ (1, 1)
  /-- The isolated cup and the side of the other four. -/
  pos : match kind with
    | 0 => a 0 5 = H ∧ (∀ j, j ≠ 0 → ∀ i, H < a j i) ∧ ∀ j i, H < b j i
    | 1 => b 0 5 = H ∧ (∀ j i, H < a j i) ∧ ∀ j, j ≠ 0 → ∀ i, H < b j i
    | 2 => a 2 0 = H ∧ (∀ j, j ≠ 2 → ∀ i, a j i < H) ∧ ∀ j i, b j i < H
    | 3 => b 1 0 = H ∧ (∀ j i, a j i < H) ∧ ∀ j, j ≠ 1 → ∀ i, b j i < H

/-! ### Two isolated cups (check/details/isolated.md, check/details/ends.md) -/

/-- The rows with d = 2: "The outer two cups x→H and Y→p are before and after all other cups respectively. Every live i<H<j or i<Y<j gives a
negative triple through that vertex. All live H<i<Y give positive [H,i,Y]." -/
structure ConfTwo (a b : ℕ) where
  F : Finset (Finset P)
  H : P
  A : Fin 6 → P
  iso : Iso cup Q F H A
  Y : P
  C : Fin 6 → P
  cupC : SixIn cup F C
  startC : C 0 = Y
  lt : H < Y
  cornerY : ∀ d ∈ pts F, ∀ e ∈ pts F, d < Y → Y < e → ¬ cup d Y e
  chord : ∀ d ∈ pts F, H < d → d < Y → cup H d Y
  restC : ∀ D ∈ F, (∀ d ∈ D, ∃ i, C i = d) ∨ ∀ d ∈ D, d < Y
  r : Fin (a + b + 2) → Fin 6 → P
  sel : Sel cup Q F r
  /-- "Each isolated cup is retained in full." -/
  fst : ∀ j, j.val = 0 → r j = A
  lst : ∀ j, j.val = a + b + 1 → r j = C
  quota : Quota cup Q r (A 0) (C 5) a b
  /-- "For K≥8 ... an interior path can lose a label only if there is no surviving duplicate in at least one of the prescribed roles." -/
  pred : 6 ≤ a + b → ∀ j, KeepS cup Q r (A 0) j → KeepE cup Q r (C 5) j → SharedS cup Q r j ∧ SharedE cup Q r j
  /-- "At K=7 it forbids losing exactly one." -/
  pred7 : a + b = 5 → ∀ j, KeepS cup Q r (A 0) j → KeepE cup Q r (C 5) j → (SharedS cup Q r j ↔ SharedE cup Q r j)
  /-- "Reverse the order, keeping the same colors, to put a≤b. When a=b we may also arrange L(x)≤R(p) as two-digit numbers." -/
  tie : a = b → TagLe (lab cup Q (A 0)) (labR cup Q (C 5))

/-! ### One isolated cup (sections 6 and 7, check/details/isolated.md, check/details/lower.md, check/details/wide.md) -/

/-- The second decision of section 7: "either the first cup B of the strict selection is isolated on its left (L), the last cup is isolated on its
right (R), or y,p span an upper chord", with L(y)=L(x) (C) or R(p)=R(H) (E). -/
inductive Alt
  | L | R | C | E
  deriving DecidableEq, Repr

/-- The facts of the alternatives, for a selection `r` with `r 0 = A` that contains the end `p`. -/
def AltFacts (F : Finset (Finset P)) (H : P) (A : Fin 6 → P) (p : P) {k : ℕ} (r : Fin k → Fin 6 → P) : Alt → Prop
  /- "In L or R the new isolated cup must be present." `B` is the second path, `V = B 5`; `B` begins at the first live point after `H`. -/
  | .L => ∃ B : Fin 6 → P, SixIn cup F B ∧ (∀ j, j.val = 1 → r j = B) ∧ H < B 0 ∧
      (∀ d ∈ pts F, ∀ e ∈ pts F, H < d → d < B 5 → B 5 < e → ¬ cup d (B 5) e) ∧
      ∀ D ∈ F, (∀ d ∈ D, ∃ i, A i = d) ∨ (∀ d ∈ D, ∃ i, B i = d) ∨ ∀ d ∈ D, B 5 < d
  /- "For R this is automatic since p is prescribed." The last path `C` starts at `U` and ends at `p`. -/
  | .R => ∃ C : Fin 6 → P, SixIn cup F C ∧ C 5 = p ∧ (∀ j, j.val + 1 = k → r j = C) ∧ H < C 0 ∧
      (∀ d ∈ pts F, ∀ e ∈ pts F, H < d → d < C 0 → C 0 < e → ¬ cup d (C 0) e) ∧
      ∀ D ∈ F, (∀ d ∈ D, ∃ i, A i = d) ∨ (∀ d ∈ D, ∃ i, C i = d) ∨ ∀ d ∈ D, d < C 0
  /- "When the first equality holds, keep the modified selection, with y starting B (case C)." -/
  | .C => ∃ y ∈ starts F, H < y ∧ (∀ d ∈ pts F, H < d → y ≤ d) ∧ (∀ d ∈ pts F, y < d → d < p → cup y d p) ∧
      (∀ j, j.val = 1 → r j 0 = y) ∧ lab cup Q y = lab cup Q (A 0) ∧
      -- "No angular selection ... can retain both prescribed repetitions in the strict paths."
      ¬ ((∃ j, H < r j 0 ∧ r j 0 ≠ y ∧ lab cup Q (r j 0) = lab cup Q y) ∧
        ∃ j, H < r j 0 ∧ r j 5 ≠ p ∧ labR cup Q (r j 5) = labR cup Q p)
  /- "When it fails, return to the original selection, retaining y separately and adding an actual repeated start y′>y bearing L(y) (case E)." The point
  `y'` exists by `Stuck cup Q F`. -/
  | .E => ∃ y ∈ starts F, H < y ∧ (∀ d ∈ pts F, H < d → y ≤ d) ∧ (∀ d ∈ pts F, y < d → d < p → cup y d p) ∧
      lab cup Q y ≠ lab cup Q (A 0) ∧ labR cup Q p = labR cup Q H ∧
      -- "The no-simultaneous-repeats rule applies if y coincides with the first selected strict start in E too."
      ((∃ j, r j 0 = y) → ¬ ((∃ j, H < r j 0 ∧ r j 0 ≠ y ∧ lab cup Q (r j 0) = lab cup Q y) ∧
        ∃ j, H < r j 0 ∧ r j 5 ≠ p ∧ labR cup Q (r j 5) = labR cup Q p))

/-- "For d=1 and K≥9 protect B in L,C as well. The extra names of E stay as outside witnesses." -/
def Guard (alt : Option Alt) (a b : ℕ) {k : ℕ} (j : Fin k) : Prop := 7 ≤ a + b → (alt = some .L ∨ alt = some .C) → j.val ≠ 1

/-- The rows with d = 1. -/
structure ConfOne (a b : ℕ) (alt : Option Alt) where
  F : Finset (Finset P)
  H : P
  A : Fin 6 → P
  iso : Iso cup Q F H A
  p : P
  le_last : ∀ d ∈ pts F, d ≤ p
  /-- "[H,i,p] positive for H<i<p." -/
  chord : ∀ d ∈ pts F, H < d → d < p → cup H d p
  r : Fin (a + b + 2) → Fin 6 → P
  sel : Sel cup Q F r
  fst : ∀ j, j.val = 0 → r j = A
  quota : Quota cup Q r (A 0) p a b
  /-- "Such a drop cannot lose exactly one label ... For K≥8 it cannot lose two labels either." -/
  pred : 6 ≤ a + b → ∀ j, Guard alt a b j → KeepS cup Q r (A 0) j → KeepE cup Q r p j → SharedS cup Q r j ∧ SharedE cup Q r j
  /-- "At K=7 the two-label loss is allowed." -/
  pred7 : a + b = 5 → ∀ j, KeepS cup Q r (A 0) j → KeepE cup Q r p j → (SharedS cup Q r j ↔ SharedE cup Q r j)
  alts : ∀ m, alt = some m → AltFacts cup Q F H A p r m

end Conf

/-! ### No configuration -/

/-- A statement about all sets of points: no configuration `C cup Q` exists. -/
def Never (C : ∀ (P : Type) [LinearOrder P] (cup : P → P → P → Prop) [∀ a b c, Decidable (cup a b c)] (_ : Finset P), Type) : Prop :=
  ∀ (P : Type) [LinearOrder P] [Fintype P] (cup : P → P → P → Prop) [∀ a b c, Decidable (cup a b c)] (Q : Finset P),
    Ambient cup Q → C P cup Q → False

def NoSplit (S : SShape) : Prop := Never fun _ _ cup _ Q => ConfSplit cup Q S
def NoChord (a b : ℕ) : Prop := Never fun _ _ cup _ Q => ConfChord cup Q a b
def NoStage (a b : ℕ) : Prop := Never fun _ _ cup _ Q => ConfStage cup Q a b
def NoPair : Prop := Never fun _ _ cup _ Q => ConfPair cup Q
def NoThree (k : Fin 4) : Prop := Never fun _ _ cup _ Q => ConfThree cup Q k
def NoTwo (a b : ℕ) : Prop := Never fun _ _ cup _ Q => ConfTwo cup Q a b
def NoOne (a b : ℕ) (alt : Option Alt) : Prop := Never fun _ _ cup _ Q => ConfOne cup Q a b alt

/-! ### The table of keys -/

/-- Group `split`: 26 rows of cover22 (strict paths, `joint = false`), 47 rows of split21 (one more path through the separator). -/
def splitRows : List (String × SShape) := [
  ("D 0510F+", ⟨false, 5, 1, .none, 22, false, false⟩),
  ("T 03102", ⟨false, 3, 1, .none, 2, false, false⟩),
  ("T 02212", ⟨false, 2, 2, .endsAt, 2, false, false⟩),
  ("T 04103", ⟨false, 4, 1, .none, 3, false, false⟩),
  ("T 03203", ⟨false, 3, 2, .none, 3, false, false⟩),
  ("T 03304", ⟨false, 3, 3, .none, 4, false, false⟩),
  ("T 04204", ⟨false, 4, 2, .none, 4, false, false⟩),
  ("D 04305+df", ⟨false, 4, 3, .none, 5, true, false⟩),
  ("D 04406+df", ⟨false, 4, 4, .none, 6, true, false⟩),
  ("D 21212b+df", ⟨true, 1, 2, .endsAt, 2, true, false⟩),
  ("D 21222b+df", ⟨true, 1, 2, .startsAt, 2, true, false⟩),
  ("D 02112b+df", ⟨true, 2, 1, .endsAt, 2, true, false⟩),
  ("D 32122b+df", ⟨true, 2, 1, .startsAt, 2, true, false⟩),
  ("D 21303b+f", ⟨true, 1, 3, .none, 3, false, false⟩),
  ("D 22203b+f", ⟨true, 2, 2, .none, 3, false, false⟩),
  ("D 23103b+f", ⟨true, 3, 1, .none, 3, false, false⟩),
  ("D 01404b+df", ⟨true, 1, 4, .none, 4, true, false⟩),
  ("D 02304b+df", ⟨true, 2, 3, .none, 4, true, false⟩),
  ("D 03204b+df", ⟨true, 3, 2, .none, 4, true, false⟩),
  ("D 04104b+df", ⟨true, 4, 1, .none, 4, true, false⟩),
  ("D 02405b+df", ⟨true, 2, 4, .none, 5, true, false⟩),
  ("D 03305b+df", ⟨true, 3, 3, .none, 5, true, false⟩),
  ("D 04205b+df", ⟨true, 4, 2, .none, 5, true, false⟩),
  ("D 03406b+df", ⟨true, 3, 4, .none, 6, true, false⟩),
  ("D 04306b+df", ⟨true, 4, 3, .none, 6, true, false⟩),
  ("D 04407b+df", ⟨true, 4, 4, .none, 7, true, false⟩),
  ("U 02112+fgGuU", ⟨false, 2, 1, .endsAt, 2, false, true⟩),
  ("U 02122+fgGuU", ⟨false, 2, 1, .startsAt, 2, false, true⟩),
  ("U 02213+fgGuU", ⟨false, 2, 2, .endsAt, 3, false, true⟩),
  ("D 03113+f", ⟨false, 3, 1, .endsAt, 3, false, true⟩),
  ("U 03123+fgGuU", ⟨false, 3, 1, .startsAt, 3, false, true⟩),
  ("D 03214+f", ⟨false, 3, 2, .endsAt, 4, false, true⟩),
  ("I 03224+f", ⟨false, 3, 2, .startsAt, 4, false, true⟩),
  ("D 04114+df", ⟨false, 4, 1, .endsAt, 4, true, true⟩),
  ("I 04124+f", ⟨false, 4, 1, .startsAt, 4, false, true⟩),
  ("D 03315+f", ⟨false, 3, 3, .endsAt, 5, false, true⟩),
  ("D 04215+df", ⟨false, 4, 2, .endsAt, 5, true, true⟩),
  ("D 04225+f", ⟨false, 4, 2, .startsAt, 5, false, true⟩),
  ("D 04316+df", ⟨false, 4, 3, .endsAt, 6, true, true⟩),
  ("D 04326+df", ⟨false, 4, 3, .startsAt, 6, true, true⟩),
  ("D 04417+df", ⟨false, 4, 4, .endsAt, 7, true, true⟩),
  ("I 21112b+f", ⟨true, 1, 1, .endsAt, 2, false, true⟩),
  ("U 21122b+fgGuUv", ⟨true, 1, 1, .startsAt, 2, false, true⟩),
  ("U 21213b+fgGuUv", ⟨true, 1, 2, .endsAt, 3, false, true⟩),
  ("I 21223b+f", ⟨true, 1, 2, .startsAt, 3, false, true⟩),
  ("I 22113b+f", ⟨true, 2, 1, .endsAt, 3, false, true⟩),
  ("I 22123b+f", ⟨true, 2, 1, .startsAt, 3, false, true⟩),
  ("I 21314b+f", ⟨true, 1, 3, .endsAt, 4, false, true⟩),
  ("I 21324b+f", ⟨true, 1, 3, .startsAt, 4, false, true⟩),
  ("I 02214b+f", ⟨true, 2, 2, .endsAt, 4, false, true⟩),
  ("I 22224b+f", ⟨true, 2, 2, .startsAt, 4, false, true⟩),
  ("I 03114b+f", ⟨true, 3, 1, .endsAt, 4, false, true⟩),
  ("I 03124b+f", ⟨true, 3, 1, .startsAt, 4, false, true⟩),
  ("I 21415b+df", ⟨true, 1, 4, .endsAt, 5, true, true⟩),
  ("I 21425b+df", ⟨true, 1, 4, .startsAt, 5, true, true⟩),
  ("I 22315b+df", ⟨true, 2, 3, .endsAt, 5, true, true⟩),
  ("I 22325b+df", ⟨true, 2, 3, .startsAt, 5, true, true⟩),
  ("I 23215b+df", ⟨true, 3, 2, .endsAt, 5, true, true⟩),
  ("I 23225b+df", ⟨true, 3, 2, .startsAt, 5, true, true⟩),
  ("I 24115b+df", ⟨true, 4, 1, .endsAt, 5, true, true⟩),
  ("I 24125b+df", ⟨true, 4, 1, .startsAt, 5, true, true⟩),
  ("I 22416b+df", ⟨true, 2, 4, .endsAt, 6, true, true⟩),
  ("I 22426b+df", ⟨true, 2, 4, .startsAt, 6, true, true⟩),
  ("I 23316b+df", ⟨true, 3, 3, .endsAt, 6, true, true⟩),
  ("I 23326b+df", ⟨true, 3, 3, .startsAt, 6, true, true⟩),
  ("I 24216b+df", ⟨true, 4, 2, .endsAt, 6, true, true⟩),
  ("I 24226b+df", ⟨true, 4, 2, .startsAt, 6, true, true⟩),
  ("I 23417b+df", ⟨true, 3, 4, .endsAt, 7, true, true⟩),
  ("I 23427b+df", ⟨true, 3, 4, .startsAt, 7, true, true⟩),
  ("I 24317b+df", ⟨true, 4, 3, .endsAt, 7, true, true⟩),
  ("I 24327b+df", ⟨true, 4, 3, .startsAt, 7, true, true⟩),
  ("I 24418b+df", ⟨true, 4, 4, .endsAt, 8, true, true⟩),
  ("I 24428b+df", ⟨true, 4, 4, .startsAt, 8, true, true⟩)]

/-- Group `chord`: The key starts with the two numbers `t`, `u` and the width. -/
def chordRows : List (String × ℕ × ℕ) := [
  ("1123", 1, 1), ("1263", 1, 2), ("1363", 1, 3), ("2263", 2, 2), ("1463", 1, 4), ("2363", 2, 3), ("2463", 2, 4),
  ("336451", 3, 3), ("346451", 3, 4), ("446451", 4, 4)]

/-- Group `stage`: "thirteen ordered pairs". -/
def stageRows : List (String × ℕ × ℕ) := [
  ("b1361", 1, 3), ("b2261", 2, 2), ("b3161", 3, 1), ("b1461", 1, 4), ("b2361", 2, 3), ("b3261", 3, 2), ("b4161", 4, 1),
  ("b2461", 2, 4), ("b3361", 3, 3), ("b4261", 4, 2), ("b346257", 3, 4), ("b4361", 4, 3), ("b446257", 4, 4)]

/-- Group `small`, `special3 k 0 199495` for k = 1, …, 4. The fifth row of the group, `ordered 0 36 0 263`, is `NoPair`. -/
def threeRows : List (String × Fin 4) := [
  ("special3 1 0 199495", 0), ("special3 2 0 199495", 1), ("special3 3 0 199495", 2), ("special3 4 0 199495", 3)]

/-- Group `isolated`, d = 1. -/
def oneRows : List (String × ℕ × ℕ) := [
  ("isolated 1 0 1 3 447", 1, 3), ("isolated 1 0 2 2 447", 2, 2), ("isolated 1 0 3 1 447", 3, 1),
  ("isolated 1 0 1 4 15807", 1, 4), ("isolated 1 0 2 3 12735", 2, 3), ("isolated 1 0 3 2 12735", 3, 2), ("isolated 1 0 4 1 15807", 4, 1)]

/-- Group `isolated`, d = 2. -/
def twoRows : List (String × ℕ × ℕ) := [
  ("isolated 2 0 1 3 447", 1, 3), ("isolated 2 0 2 2 447", 2, 2), ("isolated 2 0 1 4 15807", 1, 4), ("isolated 2 0 2 3 15807", 2, 3)]

/-- Group `ends`. -/
def endsRows : List (String × ℕ × ℕ) := [
  ("B D1564353", 1, 5), ("S D24612545", 2, 4), ("S D33612673", 3, 3), ("W D25612545", 2, 5), ("W D34612545", 3, 4),
  ("W D35612545", 3, 5), ("W D44612673", 4, 4), ("W D45612545", 4, 5), ("W D55612673", 5, 5)]

/-- Group `single_lower`: "Use one combined row or all four branches at each pair." The list of alternatives that a row covers: the row (4,2) uses none, the
rows (5,2) and (5,3) contain the four alternatives as a disjunction. -/
def lowerRows : List (String × ℕ × ℕ × List (Option Alt)) := [
  ("426481", 4, 2, [none]),
  ("5261040865", 5, 2, [some .L, some .R, some .C, some .E]),
  ("43614672353", 4, 3, [some .L]), ("43623060961", 4, 3, [some .R]), ("43631449569", 4, 3, [some .C]), ("43639838177", 4, 3, [some .E]),
  ("5362089441", 5, 3, [some .L, some .R, some .C, some .E]),
  ("54614672353", 5, 4, [some .L]), ("546962585057", 5, 4, [some .R]), ("54631449569", 5, 4, [some .C]), ("54639838177", 5, 4, [some .E])]

/-- Group `single_upper`: isolated.py with second argument 1, 2, 3, 4 for L, R, C, E, and sand.cpp with mask 41217, 73985, 8449 for L, R, C. -/
def upperRows : List (String × ℕ × ℕ × Alt) := [
  ("isolated 1 1 2 4 179647", 2, 4, .L), ("isolated 1 2 2 4 179647", 2, 4, .R),
  ("isolated 1 3 2 4 201768383", 2, 4, .C), ("isolated 1 4 2 4 201768383", 2, 4, .E),
  ("isolated 1 1 3 3 179647", 3, 3, .L), ("isolated 1 2 3 3 403094975", 3, 3, .R),
  ("isolated 1 3 3 3 1812381119", 3, 3, .C), ("isolated 1 4 3 3 67288511", 3, 3, .E),
  ("sand L25641217", 2, 5, .L), ("sand L25673985", 2, 5, .R), ("sand L2568449", 2, 5, .C),
  ("isolated 1 1 3 4 470203839", 3, 4, .L), ("isolated 1 2 3 4 403094975", 3, 4, .R),
  ("isolated 1 3 3 4 67310632383", 3, 4, .C), ("isolated 1 4 3 4 738639295", 3, 4, .E),
  ("sand L26641217", 2, 6, .L), ("sand L2668449", 2, 6, .C),
  ("isolated 1 1 3 5 470203839", 3, 5, .L), ("sand L35673985", 3, 5, .R), ("isolated 1 3 3 5 67310632383", 3, 5, .C),
  ("isolated 1 1 4 4 67042196927", 4, 4, .L), ("isolated 1 2 4 4 403094975", 4, 4, .R),
  ("isolated 1 3 4 4 67310632383", 4, 4, .C), ("isolated 1 4 4 4 67310632383", 4, 4, .E),
  ("sand L36641217", 3, 6, .L), ("sand L3668449", 3, 6, .C),
  ("isolated 1 1 4 5 67042196927", 4, 5, .L), ("sand L45673985", 4, 5, .R), ("isolated 1 3 4 5 67310632383", 4, 5, .C),
  ("sand L46641217", 4, 6, .L), ("isolated 1 3 4 6 67310632383", 4, 6, .C),
  ("isolated 1 1 5 5 67042196927", 5, 5, .L), ("sand L55673985", 5, 5, .R), ("isolated 1 3 5 5 67310632383", 5, 5, .C),
  ("sand L56641217", 5, 6, .L), ("isolated 1 3 5 6 67310632383", 5, 6, .C)]

/-- the 168 formulas -/
theorem rows_length : splitRows.length + chordRows.length + stageRows.length + 1 + threeRows.length + oneRows.length + twoRows.length +
    endsRows.length + lowerRows.length + upperRows.length = 168 := by decide +kernel

/-- **No configuration of any row exists.** -/
structure Rows : Prop where
  split : ∀ R ∈ splitRows, NoSplit R.2
  chord : ∀ R ∈ chordRows, NoChord R.2.1 R.2.2
  stage : ∀ R ∈ stageRows, NoStage R.2.1 R.2.2
  pair : NoPair
  three : ∀ R ∈ threeRows, NoThree R.2
  one : ∀ R ∈ oneRows, NoOne R.2.1 R.2.2 none
  two : ∀ R ∈ twoRows, NoTwo R.2.1 R.2.2
  ends : ∀ R ∈ endsRows, NoTwo R.2.1 R.2.2
  lower : ∀ R ∈ lowerRows, ∀ alt ∈ R.2.2.2, NoOne R.2.1 R.2.2.1 alt
  upper : ∀ R ∈ upperRows, NoOne R.2.1 R.2.2.1 (some R.2.2.2)

end Heptagon.Cover21
