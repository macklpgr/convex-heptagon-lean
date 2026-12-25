/-
Copyright (c) 2026 Wilhelm Klopp. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AI systems (Claude, by Anthropic), directed by Wilhelm Klopp
-/
module

public import Heptagon.Cover22.Interface

/-!
# The 153 rows as shapes

After "Twenty-two points meet every six-cup, and an upper bound for the convex heptagon problem" (hexagonmath.org/2612.07752).

Generated from the ledger. The mode digit of a key and the flag f are left out: they only choose which names
and clauses are written down. The 153 keys give 153 different shapes.
-/

@[expose] public section

namespace Heptagon.Cover22

/- P: 69 -/
/- S3: 23 -/
/- S2: 21 -/
/- S1: 4 -/
/- D: 20 -/
/- C: 10 -/
/- T: 6 -/
def shapesP : List Shape := [
  .four [.a, .a, .a] .a,
  .four [.a, .a, .a] .b,
  .four [.a, .a, .a] .c,
  .four [.a, .a, .b] .a,
  .four [.a, .a, .b] .b,
  .four [.a, .a, .b] .c,
  .four [.a, .a, .c] .a,
  .four [.a, .a, .c] .b,
  .four [.a, .a, .c] .c,
  .four [.a, .b, .a] .a,
  .four [.a, .b, .a] .b,
  .four [.a, .b, .a] .c,
  .four [.a, .b, .b] .a,
  .four [.a, .b, .b] .b,
  .four [.a, .b, .b] .c,
  .four [.a, .b, .c] .a,
  .four [.a, .b, .c] .b,
  .four [.a, .b, .c] .c,
  .four [.a, .c, .a] .a,
  .four [.a, .c, .a] .b,
  .four [.a, .c, .a] .c,
  .four [.a, .c, .b] .a,
  .four [.a, .c, .b] .b,
  .four [.a, .c, .b] .c,
  .four [.a, .c, .c] .a,
  .four [.a, .c, .c] .b,
  .four [.a, .c, .c] .c,
  .four [.b, .a, .a] .a,
  .four [.b, .a, .a] .b,
  .four [.b, .a, .a] .c,
  .four [.b, .a, .b] .a,
  .four [.b, .a, .b] .b,
  .four [.b, .a, .b] .c,
  .four [.b, .a, .c] .a,
  .four [.b, .a, .c] .b,
  .four [.b, .a, .c] .c,
  .four [.b, .b, .a] .a,
  .four [.b, .b, .a] .b,
  .four [.b, .b, .a] .c,
  .four [.b, .b, .b] .a,
  .four [.b, .b, .b] .b,
  .four [.b, .b, .b] .c,
  .four [.b, .b, .c] .a,
  .four [.b, .b, .c] .b,
  .four [.b, .b, .c] .c,
  .four [.b, .c, .a] .a,
  .four [.b, .c, .a] .b,
  .four [.b, .c, .a] .c,
  .four [.b, .c, .b] .a,
  .four [.b, .c, .b] .b,
  .four [.b, .c, .b] .c,
  .four [.b, .c, .c] .a,
  .four [.b, .c, .c] .b,
  .four [.b, .c, .c] .c,
  .four [.c, .a, .a] .a,
  .four [.c, .a, .a] .b,
  .four [.c, .a, .a] .c,
  .four [.c, .a, .b] .a,
  .four [.c, .a, .b] .b,
  .four [.c, .a, .b] .c,
  .four [.c, .a, .c] .a,
  .four [.c, .a, .c] .b,
  .four [.c, .a, .c] .c,
  .four [.c, .b, .a] .a,
  .four [.c, .b, .a] .b,
  .four [.c, .b, .a] .c,
  .four [.c, .c, .a] .a,
  .four [.c, .c, .a] .b,
  .four [.c, .c, .a] .c]

def shapesS3 : List Shape := [
  .shared [.a, .a, .a] [],
  .shared [.a, .a, .b] [],
  .shared [.a, .a, .c] [],
  .shared [.a, .b, .a] [],
  .shared [.a, .b, .b] [],
  .shared [.a, .b, .c] [],
  .shared [.a, .c, .a] [],
  .shared [.a, .c, .b] [],
  .shared [.a, .c, .c] [],
  .shared [.b, .a, .a] [],
  .shared [.b, .a, .b] [],
  .shared [.b, .a, .c] [],
  .shared [.b, .b, .a] [],
  .shared [.b, .b, .b] [],
  .shared [.b, .b, .c] [],
  .shared [.b, .c, .a] [],
  .shared [.b, .c, .b] [],
  .shared [.b, .c, .c] [],
  .shared [.c, .a, .a] [],
  .shared [.c, .a, .b] [],
  .shared [.c, .a, .c] [],
  .shared [.c, .b, .a] [],
  .shared [.c, .c, .a] []]

def shapesS2 : List Shape := [
  .shared [.a, .a] [.start, .start],
  .shared [.a, .a] [.start, .last],
  .shared [.a, .a] [.last, .last],
  .shared [.a, .b] [.start, .start],
  .shared [.a, .b] [.start, .last],
  .shared [.a, .b] [.last, .last],
  .shared [.a, .c] [.start, .start],
  .shared [.a, .c] [.start, .last],
  .shared [.a, .c] [.last, .last],
  .shared [.b, .a] [.start, .start],
  .shared [.b, .a] [.start, .last],
  .shared [.b, .a] [.last, .last],
  .shared [.b, .b] [.start, .start],
  .shared [.b, .b] [.start, .last],
  .shared [.b, .b] [.last, .last],
  .shared [.b, .c] [.start, .start],
  .shared [.b, .c] [.start, .last],
  .shared [.b, .c] [.last, .last],
  .shared [.c, .a] [.start, .start],
  .shared [.c, .a] [.start, .last],
  .shared [.c, .a] [.last, .last]]

def shapesS1 : List Shape := [
  .shared [.a] [.start, .start, .start],
  .shared [.a] [.start, .start, .last],
  .shared [.a] [.start, .last, .last],
  .shared [.a] [.last, .last, .last]]

def shapesD : List Shape := [
  .split [] 5 1 .none 22 false none,
  .split [] 4 3 .none 5 true none,
  .split [] 4 4 .none 6 true none,
  .split [.b] 1 2 .endsAt 2 true none,
  .split [.b] 1 2 .startsAt 2 true none,
  .split [.b] 2 1 .endsAt 2 true none,
  .split [.b] 2 1 .startsAt 2 true none,
  .split [.b] 1 3 .none 3 false none,
  .split [.b] 2 2 .none 3 false none,
  .split [.b] 3 1 .none 3 false none,
  .split [.b] 1 4 .none 4 true none,
  .split [.b] 2 3 .none 4 true none,
  .split [.b] 3 2 .none 4 true none,
  .split [.b] 4 1 .none 4 true none,
  .split [.b] 2 4 .none 5 true none,
  .split [.b] 3 3 .none 5 true none,
  .split [.b] 4 2 .none 5 true none,
  .split [.b] 3 4 .none 6 true none,
  .split [.b] 4 3 .none 6 true none,
  .split [.b] 4 4 .none 7 true none]

def shapesC : List Shape := [
  .split [.a] 2 1 .none 9 false (some .L),
  .split [.a] 1 2 .none 9 false (some .R),
  .split [.a] 4 1 .none 9 false (some .L),
  .split [.a] 1 4 .none 9 false (some .R),
  .split [.b] 4 1 .none 9 false (some .L),
  .split [.c] 4 1 .none 9 false (some .L),
  .split [.b, .b] 2 1 .none 9 false (some .L),
  .split [.b, .c] 2 1 .none 9 false (some .L),
  .split [.c, .b] 2 1 .none 9 false (some .L),
  .split [.c, .c] 2 1 .none 9 false (some .L)]

def shapesT : List Shape := [
  .split [] 3 1 .none 2 false none,
  .split [] 2 2 .endsAt 2 false none,
  .split [] 4 1 .none 3 false none,
  .split [] 3 2 .none 3 false none,
  .split [] 3 3 .none 4 false none,
  .split [] 4 2 .none 4 false none]

/-- All 153 rows. -/
def shapes : List Shape := shapesP ++ shapesS3 ++ shapesS2 ++ shapesS1 ++ shapesD ++ shapesC ++ shapesT

theorem shapes_length : shapes.length = 153 := by decide +kernel

theorem shapes_nodup : shapes.Nodup := by decide +kernel

end Heptagon.Cover22
