/-
Every program of the 60-bit puzzle has at least 17 instructions.
The imported pieces are made by run_search.py: each one is an answer of the compiled search for
9 helpers, as a theorem of its own, for example `run 4 1 48 0 = false`.
-/
import S09_000
import S09_001
import S09_002
import S09_003
import S09_004
import S09_005
import S09_006
import S09_007
import S09_008
import S09_009
import S09_010
import S09_011
import S09_012
import S09_013
import S09_014
import S09_015
import S09_016
import S09_017
import S09_018
import S09_019
import S09_020
import S09_021
import S09_022
import S09_023
import S09_024
import S09_025
import S09_026
import S09_027
import S09_028
import S09_029
import S09_030
import S09_031
import S09_032
import S09_033
import S09_034
import S09_035
import S09_036
import S09_037
import S09_038
import S09_039
import S09_040
import S09_041
import S09_042
import S09_043
import S09_044
import S09_045
import S09_046
import S09_047

namespace Search18
open DoubleLilyPad

/-- All 48 parts say "no". -/
theorem all_parts_9 : Upto 4 1 48 48 := by
  have h0 : Upto 4 1 48 0 := no_part _ _ _
  have h1 : Upto 4 1 48 1 := one_more h0 S09_000
  have h2 : Upto 4 1 48 2 := one_more h1 S09_001
  have h3 : Upto 4 1 48 3 := one_more h2 S09_002
  have h4 : Upto 4 1 48 4 := one_more h3 S09_003
  have h5 : Upto 4 1 48 5 := one_more h4 S09_004
  have h6 : Upto 4 1 48 6 := one_more h5 S09_005
  have h7 : Upto 4 1 48 7 := one_more h6 S09_006
  have h8 : Upto 4 1 48 8 := one_more h7 S09_007
  have h9 : Upto 4 1 48 9 := one_more h8 S09_008
  have h10 : Upto 4 1 48 10 := one_more h9 S09_009
  have h11 : Upto 4 1 48 11 := one_more h10 S09_010
  have h12 : Upto 4 1 48 12 := one_more h11 S09_011
  have h13 : Upto 4 1 48 13 := one_more h12 S09_012
  have h14 : Upto 4 1 48 14 := one_more h13 S09_013
  have h15 : Upto 4 1 48 15 := one_more h14 S09_014
  have h16 : Upto 4 1 48 16 := one_more h15 S09_015
  have h17 : Upto 4 1 48 17 := one_more h16 S09_016
  have h18 : Upto 4 1 48 18 := one_more h17 S09_017
  have h19 : Upto 4 1 48 19 := one_more h18 S09_018
  have h20 : Upto 4 1 48 20 := one_more h19 S09_019
  have h21 : Upto 4 1 48 21 := one_more h20 S09_020
  have h22 : Upto 4 1 48 22 := one_more h21 S09_021
  have h23 : Upto 4 1 48 23 := one_more h22 S09_022
  have h24 : Upto 4 1 48 24 := one_more h23 S09_023
  have h25 : Upto 4 1 48 25 := one_more h24 S09_024
  have h26 : Upto 4 1 48 26 := one_more h25 S09_025
  have h27 : Upto 4 1 48 27 := one_more h26 S09_026
  have h28 : Upto 4 1 48 28 := one_more h27 S09_027
  have h29 : Upto 4 1 48 29 := one_more h28 S09_028
  have h30 : Upto 4 1 48 30 := one_more h29 S09_029
  have h31 : Upto 4 1 48 31 := one_more h30 S09_030
  have h32 : Upto 4 1 48 32 := one_more h31 S09_031
  have h33 : Upto 4 1 48 33 := one_more h32 S09_032
  have h34 : Upto 4 1 48 34 := one_more h33 S09_033
  have h35 : Upto 4 1 48 35 := one_more h34 S09_034
  have h36 : Upto 4 1 48 36 := one_more h35 S09_035
  have h37 : Upto 4 1 48 37 := one_more h36 S09_036
  have h38 : Upto 4 1 48 38 := one_more h37 S09_037
  have h39 : Upto 4 1 48 39 := one_more h38 S09_038
  have h40 : Upto 4 1 48 40 := one_more h39 S09_039
  have h41 : Upto 4 1 48 41 := one_more h40 S09_040
  have h42 : Upto 4 1 48 42 := one_more h41 S09_041
  have h43 : Upto 4 1 48 43 := one_more h42 S09_042
  have h44 : Upto 4 1 48 44 := one_more h43 S09_043
  have h45 : Upto 4 1 48 45 := one_more h44 S09_044
  have h46 : Upto 4 1 48 46 := one_more h45 S09_045
  have h47 : Upto 4 1 48 47 := one_more h46 S09_046
  have h48 : Upto 4 1 48 48 := one_more h47 S09_047
  exact h48

/-- **Every program of the real 6-register puzzle (start values 3 and 5, one number per instruction,
values up to 10^18) that makes all seven targets has at least 17 instructions.** -/
theorem at_least_17 {R : Regs} {seen : VSet} {m : Nat} (hm : Machine lim60 regs60 R seen m)
    (hall : ∀ t, T60 t → seen t) : 17 ≤ m :=
  bound_of_runs (j := 4) (k := 1) (n := 48) (by decide) all_parts_9 hm hall

#print axioms at_least_17

end Search18
