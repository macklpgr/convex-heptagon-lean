# Lean proofs for 68, 67 and 66 points

These files prove in Lean 4 with Mathlib the main theorems of three papers about the convex heptagon problem, under the assumption that the papers' formulas are unsatisfiable.
Some steps differ from the papers (see below).

- [2612.07752](https://hexagonmath.org/2612.07752): in a set without a six-cap and without a convex heptagon, 22 points meet every six-cup; 68 points contain a convex heptagon
- [2612.07769](https://hexagonmath.org/2612.07769): 67 points contain a convex heptagon
- [2612.07818](https://hexagonmath.org/2612.07818): in such a set, 21 points meet every six-cup; 66 points contain a convex heptagon

**What still rests on computer runs outside Lean:** each theorem assumes that a finite list of propositional formulas is unsatisfiable. The formulas are written out in the Lean text. That they
are unsatisfiable was found by a SAT solver, and separate programs replayed the certificates. Lean does not check this part.
Lean also does not check that the files given to the solver are the formulas written here; a separate program compared them (see "The formulas").

The Lean text was written by AI systems. **No person has checked it in detail.**

## Build it

Install [elan](https://github.com/leanprover/elan). Then, in this folder:

```sh
lake exe cache get              # Mathlib v4.37.1, prebuilt
lake build                      # about 180 files
lake env lean CheckAxioms.lean  # prints the axioms of each theorem below
```

Every theorem uses only `propext`, `Classical.choice` and `Quot.sound`, the standard three. There is no `sorry`, no added axiom and no `native_decide`.

## What the theorems say

A *six-cup* is six points on the graph of a convex function, a *six-cap* six points on the graph of a concave one. `Cnf.Unsat F` says that no assignment of truth values satisfies the list of
clauses `F`.

| theorem | statement | formulas assumed unsatisfiable |
|---|---|---|
| `Heptagon.Cover22.exists_transversal_22` | A finite set of points of the plane with different abscissae, no three on a line, no 7 points in convex position and no six-cap has at most 22 points that meet all its six-cups. | the 153 of `Cover22.rows` |
| `Heptagon.sixtyEight` | Every 68 points of the plane, no three on a line, contain 7 points in convex position. | the 153 and the 62 of `kept` |
| `Heptagon.sixtySeven` | The same for 67 points. | the 153, the 62, and `two 9 1`, `two 7 3`, `weak 14` |
| `Heptagon.Cover21.family_21` | In every finite linear order with signs on triples that satisfy the four-point rule, without a six-cap and without a convex heptagon, every family of six-cups whose first and last points have N labels is met by N + 1 points. N is at most 20 (`SixCups.numLabels_le`), so that is at most 21 points. | the 168 of `Cover21.Formulas21` |
| `Heptagon.sixtySix` | The same as `sixtySeven` for 66 points. | the 168, the 62, and `two 9 1`, `two 7 3`, `weak 14` |

"No three on a line" is Mathlib's `Collinear`, "convex position" is Mathlib's `ConvexIndependent`, and points are elements of `ℝ × ℝ`.

Two more statements separate the hand arguments from the new formulas. `Heptagon.Cover21.family_one_of_rows` assumes that none of 168 configurations of points exists (`Rows`, in Heptagon/Cover21/Interface.lean).
`Heptagon.ThreeViews.points_of_family` is the count with three projections: it assumes the family theorem with N + c points, two bounds for six-cups on the two sides of a point, and the 62 formulas, and gives 65 + c
points for c ≥ 1.

## The formulas

- The 153, the 3 and the 168 are those of the three papers. Their programs are in the `check` folders of [convex-heptagon-68](https://github.com/macklpgr/convex-heptagon-68),
  [-67](https://github.com/macklpgr/convex-heptagon-67) and [-66](https://github.com/macklpgr/convex-heptagon-66), with the hash value of every formula.
- From the 62 it follows (proved in Lean, `published/`) that a set without six-cups, six-caps and convex heptagons has at most 44 points. One is from Ali Uyar (T24), 61 are from
  Carlos Rey González, partly with Uyar's generators.

State of 25 December 2026: a solver refuted all 386 formulas, and every certificate was replayed. For the 153, the 168 and the three, a comparison program also checked that every clause of the solver's
file is a clause of the Lean formula, up to the names of the variables. For the 62 the files were written by the Lean definitions themselves. The comparison program is not part of this folder.

## Where the Lean proof takes another way than the texts

- 67 points: the bubble sort of the matching is replaced by counting (`ThreeViews/MatchSide.lean`).
- 21 points, two labels: a short induction instead of the forest and Kőnig's theorem (`Cover21/Small.lean`, `Cover21/Minimal.lean`).
- 21 points, three labels: the labels 11 and 21 are excluded by separated members of the family, not by the selected paths (`Cover21/Small.lean`).
- 21 points, paths next to an isolated cup: n + 1 protected paths are always enough (`Cover21/Drop.lean`).
- 21 points, sorting of eligible pairs: the triple s, t, v has to be a cap as well; that follows since a longest cap cannot be prolonged at t (`Cover21/Sorted.lean`).

## Folders

- `Heptagon/`: signs, labels of points, points of the plane, and the bound 44 from its formulas
- `Heptagon/Cover22/`: the 22-point theorem; 68 points
- `Heptagon/ThreeViews/`: the count with three projections, the two matching lemmas; 67 points
- `Heptagon/Cover21/`: the 21-point theorem; 66 points
- `published/`: the Lean code of Ali Uyar and Carlos Rey González for the bound 44, moved to this Lean version without a change in any
  statement. `GenT`, `ES7/TRead` and `Published` are new, and `ES7/LowCatalogue` is shortened; see published/NOTICE.

## Licence

Apache License 2.0, copyright 2026 Wilhelm Klopp. `published/`, the programs and texts that the formulas come from, and most of `Heptagon/Plane.lean`
(also in convex-heptagon-68) are under the MIT License. See [NOTICE](NOTICE).
