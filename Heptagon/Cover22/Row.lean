/-
Copyright (c) 2026 Wilhelm Klopp. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AI systems (Claude, by Anthropic), directed by Wilhelm Klopp
-/
module

public import Heptagon.Cover22.Formula

/-!
# The 153 rows

After "Twenty-two points meet every six-cup, and an upper bound for the convex heptagon problem" (hexagonmath.org/2612.07752).

The rows of the ledger (check/ledger.tsv in github.com/macklpgr/convex-heptagon-68) with their keys. The
comparison program runs the generator with the key and `formula` with the row. `F` in place of a bound is 22 here: there are only twelve
role labels, so it forbids nothing.
-/

@[expose] public section

namespace Heptagon.Cover22

/-- Family P (69 rows): four charged moves in succession. -/
def rowsP : List (String × Row) :=
  [("0aaaa", { shape := .four [.a, .a, .a] .a }),
   ("3aaab", { shape := .four [.a, .a, .a] .b, ps := true, mids := true }),
   ("3aaac", { shape := .four [.a, .a, .a] .c, ps := true, mids := true }),
   ("0aaba", { shape := .four [.a, .a, .b] .a }),
   ("3aabb", { shape := .four [.a, .a, .b] .b, ps := true, mids := true }),
   ("0aabc", { shape := .four [.a, .a, .b] .c }),
   ("2aaca", { shape := .four [.a, .a, .c] .a, mids := true }),
   ("2aacb", { shape := .four [.a, .a, .c] .b, mids := true }),
   ("2aacc", { shape := .four [.a, .a, .c] .c, mids := true }),
   ("2abaa", { shape := .four [.a, .b, .a] .a, mids := true }),
   ("3abab", { shape := .four [.a, .b, .a] .b, ps := true, mids := true }),
   ("7abac", { shape := .four [.a, .b, .a] .c, ps := true, mids := true, big := true }),
   ("2abba", { shape := .four [.a, .b, .b] .a, mids := true }),
   ("2abbb", { shape := .four [.a, .b, .b] .b, mids := true }),
   ("2abbc", { shape := .four [.a, .b, .b] .c, mids := true }),
   ("2abca", { shape := .four [.a, .b, .c] .a, mids := true }),
   ("2abcb", { shape := .four [.a, .b, .c] .b, mids := true }),
   ("2abcc", { shape := .four [.a, .b, .c] .c, mids := true }),
   ("2acaa", { shape := .four [.a, .c, .a] .a, mids := true }),
   ("2acab", { shape := .four [.a, .c, .a] .b, mids := true }),
   ("2acac", { shape := .four [.a, .c, .a] .c, mids := true }),
   ("2acba", { shape := .four [.a, .c, .b] .a, mids := true }),
   ("2acbb", { shape := .four [.a, .c, .b] .b, mids := true }),
   ("2acbc", { shape := .four [.a, .c, .b] .c, mids := true }),
   ("2acca", { shape := .four [.a, .c, .c] .a, mids := true }),
   ("2accb", { shape := .four [.a, .c, .c] .b, mids := true }),
   ("2accc", { shape := .four [.a, .c, .c] .c, mids := true }),
   ("3baaa", { shape := .four [.b, .a, .a] .a, ps := true, mids := true }),
   ("3baab", { shape := .four [.b, .a, .a] .b, ps := true, mids := true }),
   ("7baac", { shape := .four [.b, .a, .a] .c, ps := true, mids := true, big := true }),
   ("2baba", { shape := .four [.b, .a, .b] .a, mids := true }),
   ("2babb", { shape := .four [.b, .a, .b] .b, mids := true }),
   ("2babc", { shape := .four [.b, .a, .b] .c, mids := true }),
   ("2baca", { shape := .four [.b, .a, .c] .a, mids := true }),
   ("2bacb", { shape := .four [.b, .a, .c] .b, mids := true }),
   ("2bacc", { shape := .four [.b, .a, .c] .c, mids := true }),
   ("2bbaa", { shape := .four [.b, .b, .a] .a, mids := true }),
   ("2bbab", { shape := .four [.b, .b, .a] .b, mids := true }),
   ("2bbac", { shape := .four [.b, .b, .a] .c, mids := true }),
   ("2bbba", { shape := .four [.b, .b, .b] .a, mids := true }),
   ("2bbbb", { shape := .four [.b, .b, .b] .b, mids := true }),
   ("2bbbc", { shape := .four [.b, .b, .b] .c, mids := true }),
   ("2bbca", { shape := .four [.b, .b, .c] .a, mids := true }),
   ("2bbcb", { shape := .four [.b, .b, .c] .b, mids := true }),
   ("2bbcc", { shape := .four [.b, .b, .c] .c, mids := true }),
   ("2bcaa", { shape := .four [.b, .c, .a] .a, mids := true }),
   ("2bcab", { shape := .four [.b, .c, .a] .b, mids := true }),
   ("2bcac", { shape := .four [.b, .c, .a] .c, mids := true }),
   ("2bcba", { shape := .four [.b, .c, .b] .a, mids := true }),
   ("2bcbb", { shape := .four [.b, .c, .b] .b, mids := true }),
   ("2bcbc", { shape := .four [.b, .c, .b] .c, mids := true }),
   ("2bcca", { shape := .four [.b, .c, .c] .a, mids := true }),
   ("2bccb", { shape := .four [.b, .c, .c] .b, mids := true }),
   ("2bccc", { shape := .four [.b, .c, .c] .c, mids := true }),
   ("3caaa", { shape := .four [.c, .a, .a] .a, ps := true, mids := true }),
   ("2caab", { shape := .four [.c, .a, .a] .b, mids := true }),
   ("2caac", { shape := .four [.c, .a, .a] .c, mids := true }),
   ("2caba", { shape := .four [.c, .a, .b] .a, mids := true }),
   ("2cabb", { shape := .four [.c, .a, .b] .b, mids := true }),
   ("2cabc", { shape := .four [.c, .a, .b] .c, mids := true }),
   ("2caca", { shape := .four [.c, .a, .c] .a, mids := true }),
   ("2cacb", { shape := .four [.c, .a, .c] .b, mids := true }),
   ("2cacc", { shape := .four [.c, .a, .c] .c, mids := true }),
   ("2cbaa", { shape := .four [.c, .b, .a] .a, mids := true }),
   ("2cbab", { shape := .four [.c, .b, .a] .b, mids := true }),
   ("2cbac", { shape := .four [.c, .b, .a] .c, mids := true }),
   ("2ccaa", { shape := .four [.c, .c, .a] .a, mids := true }),
   ("2ccab", { shape := .four [.c, .c, .a] .b, mids := true }),
   ("2ccac", { shape := .four [.c, .c, .a] .c, mids := true })]

/-- Family S (48 rows): a genuine split after charged moves, with labels in common. -/
def rowsS : List (String × Row) :=
  [("0aaa___", { shape := .shared [.a, .a, .a] [] }),
   ("0aab___", { shape := .shared [.a, .a, .b] [] }),
   ("0aac___", { shape := .shared [.a, .a, .c] [] }),
   ("0aba___", { shape := .shared [.a, .b, .a] [] }),
   ("2abb___", { shape := .shared [.a, .b, .b] [], mids := true }),
   ("0abc___", { shape := .shared [.a, .b, .c] [] }),
   ("0aca___", { shape := .shared [.a, .c, .a] [] }),
   ("0acb___", { shape := .shared [.a, .c, .b] [] }),
   ("0acc___", { shape := .shared [.a, .c, .c] [] }),
   ("0baa___", { shape := .shared [.b, .a, .a] [] }),
   ("2bab___", { shape := .shared [.b, .a, .b] [], mids := true }),
   ("0bac___", { shape := .shared [.b, .a, .c] [] }),
   ("0bba___", { shape := .shared [.b, .b, .a] [] }),
   ("2bbb___", { shape := .shared [.b, .b, .b] [], mids := true }),
   ("2bbc___", { shape := .shared [.b, .b, .c] [], mids := true }),
   ("0bca___", { shape := .shared [.b, .c, .a] [] }),
   ("2bcb___", { shape := .shared [.b, .c, .b] [], mids := true }),
   ("2bcc___", { shape := .shared [.b, .c, .c] [], mids := true }),
   ("0caa___", { shape := .shared [.c, .a, .a] [] }),
   ("0cab___", { shape := .shared [.c, .a, .b] [] }),
   ("0cac___", { shape := .shared [.c, .a, .c] [] }),
   ("0cba___", { shape := .shared [.c, .b, .a] [] }),
   ("0cca___", { shape := .shared [.c, .c, .a] [] }),
   ("0aa_ll__", { shape := .shared [.a, .a] [.start, .start] }),
   ("0aa_lr__", { shape := .shared [.a, .a] [.start, .last] }),
   ("0aa_rr__", { shape := .shared [.a, .a] [.last, .last] }),
   ("0ab_ll__", { shape := .shared [.a, .b] [.start, .start] }),
   ("7ab_lr__", { shape := .shared [.a, .b] [.start, .last], ps := true, mids := true, big := true }),
   ("0ab_rr__", { shape := .shared [.a, .b] [.last, .last] }),
   ("0ac_ll__", { shape := .shared [.a, .c] [.start, .start] }),
   ("0ac_lr__", { shape := .shared [.a, .c] [.start, .last] }),
   ("0ac_rr__", { shape := .shared [.a, .c] [.last, .last] }),
   ("0ba_ll__", { shape := .shared [.b, .a] [.start, .start] }),
   ("3ba_lr__", { shape := .shared [.b, .a] [.start, .last], ps := true, mids := true }),
   ("0ba_rr__", { shape := .shared [.b, .a] [.last, .last] }),
   ("2bb_ll__", { shape := .shared [.b, .b] [.start, .start], mids := true }),
   ("2bb_lr__", { shape := .shared [.b, .b] [.start, .last], mids := true }),
   ("2bb_rr__", { shape := .shared [.b, .b] [.last, .last], mids := true }),
   ("2bc_ll__", { shape := .shared [.b, .c] [.start, .start], mids := true }),
   ("2bc_lr__", { shape := .shared [.b, .c] [.start, .last], mids := true }),
   ("2bc_rr__", { shape := .shared [.b, .c] [.last, .last], mids := true }),
   ("0ca_ll__", { shape := .shared [.c, .a] [.start, .start] }),
   ("0ca_lr__", { shape := .shared [.c, .a] [.start, .last] }),
   ("0ca_rr__", { shape := .shared [.c, .a] [.last, .last] }),
   ("0a_lll__", { shape := .shared [.a] [.start, .start, .start] }),
   ("0a_llr__", { shape := .shared [.a] [.start, .start, .last] }),
   ("0a_lrr__", { shape := .shared [.a] [.start, .last, .last] }),
   ("0a_rrr__", { shape := .shared [.a] [.last, .last, .last] })]

/-- Family T (6 rows): few labels on selected paths, no move before. -/
def rowsT : List (String × Row) :=
  [("03102", { shape := .split [] 3 1 .none 2 false (none) }),
   ("02212", { shape := .split [] 2 2 .endsAt 2 false (none) }),
   ("04103", { shape := .split [] 4 1 .none 3 false (none) }),
   ("03203", { shape := .split [] 3 2 .none 3 false (none) }),
   ("03304", { shape := .split [] 3 3 .none 4 false (none) }),
   ("04204", { shape := .split [] 4 2 .none 4 false (none) })]

/-- Family D (20 rows): few labels or many paths, with the clauses `dense`. -/
def rowsD : List (String × Row) :=
  [("0510F+", { shape := .split [] 5 1 .none 22 false (none), dense := true }),
   ("04305+df", { shape := .split [] 4 3 .none 5 true (none), dense := true, fan := true }),
   ("04406+df", { shape := .split [] 4 4 .none 6 true (none), dense := true, fan := true }),
   ("21212b+df", { shape := .split [.b] 1 2 .endsAt 2 true (none), mids := true, dense := true, fan := true }),
   ("21222b+df", { shape := .split [.b] 1 2 .startsAt 2 true (none), mids := true, dense := true, fan := true }),
   ("02112b+df", { shape := .split [.b] 2 1 .endsAt 2 true (none), dense := true, fan := true }),
   ("32122b+df", { shape := .split [.b] 2 1 .startsAt 2 true (none), ps := true, mids := true, dense := true, fan := true }),
   ("21303b+f", { shape := .split [.b] 1 3 .none 3 false (none), mids := true, dense := true, fan := true }),
   ("22203b+f", { shape := .split [.b] 2 2 .none 3 false (none), mids := true, dense := true, fan := true }),
   ("23103b+f", { shape := .split [.b] 3 1 .none 3 false (none), mids := true, dense := true, fan := true }),
   ("01404b+df", { shape := .split [.b] 1 4 .none 4 true (none), dense := true, fan := true }),
   ("02304b+df", { shape := .split [.b] 2 3 .none 4 true (none), dense := true, fan := true }),
   ("03204b+df", { shape := .split [.b] 3 2 .none 4 true (none), dense := true, fan := true }),
   ("04104b+df", { shape := .split [.b] 4 1 .none 4 true (none), dense := true, fan := true }),
   ("02405b+df", { shape := .split [.b] 2 4 .none 5 true (none), dense := true, fan := true }),
   ("03305b+df", { shape := .split [.b] 3 3 .none 5 true (none), dense := true, fan := true }),
   ("04205b+df", { shape := .split [.b] 4 2 .none 5 true (none), dense := true, fan := true }),
   ("03406b+df", { shape := .split [.b] 3 4 .none 6 true (none), dense := true, fan := true }),
   ("04306b+df", { shape := .split [.b] 4 3 .none 6 true (none), dense := true, fan := true }),
   ("04407b+df", { shape := .split [.b] 4 4 .none 7 true (none), dense := true, fan := true })]

/-- Family C (10 rows): a cycle of labels on one side. -/
def rowsC : List (String × Row) :=
  [("02109a+L", { shape := .split [.a] 2 1 .none 9 false (some .L), dense := true }),
   ("01209a+R", { shape := .split [.a] 1 2 .none 9 false (some .R), dense := true }),
   ("04109a+L", { shape := .split [.a] 4 1 .none 9 false (some .L), dense := true }),
   ("01409a+R", { shape := .split [.a] 1 4 .none 9 false (some .R), dense := true }),
   ("04109b+L", { shape := .split [.b] 4 1 .none 9 false (some .L), dense := true }),
   ("04109c+L", { shape := .split [.c] 4 1 .none 9 false (some .L), dense := true }),
   ("22109bb+L", { shape := .split [.b, .b] 2 1 .none 9 false (some .L), mids := true, dense := true }),
   ("22109bc+L", { shape := .split [.b, .c] 2 1 .none 9 false (some .L), mids := true, dense := true }),
   ("22109cb+L", { shape := .split [.c, .b] 2 1 .none 9 false (some .L), mids := true, dense := true }),
   ("22109cc+L", { shape := .split [.c, .c] 2 1 .none 9 false (some .L), mids := true, dense := true })]

/-- All rows with family and key. -/
def named : List (String × String × Row) :=
  rowsP.map (("P", ·)) ++ rowsS.map (("S", ·)) ++ rowsT.map (("T", ·)) ++ rowsD.map (("D", ·)) ++ rowsC.map (("C", ·))

/-- **The 153 rows.** -/
def rows : List Row := named.map fun x => x.2.2

theorem length_rows : rows.length = 153 := by decide +kernel

theorem nodup_rows : rows.Nodup := by decide +kernel

end Heptagon.Cover22
