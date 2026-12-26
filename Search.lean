/-
The search behind "17 <= L_min" of the 60-bit puzzle, written in Lean 4.
This file is only the program.  `Proof.lean` proves that it skips nothing.

A set of available values is a list of numbers.  Every test below may say "maybe" too often (then
a slower test decides), but it may never say "no" wrongly: that is what `Proof.lean` proves.
-/
import DoubleLilyPad
import Std.Data.HashSet
import Std.Data.HashMap

namespace Search17
open DoubleLilyPad Std

abbrev Key := List Nat

/-- The limit 10^18.  (`noinline`: the compiled program then loads the number instead of reading it
from text at every use.) -/
@[noinline] def lim : Nat := 1000000000000000000

/-! ## Targets, in three groups -/

@[noinline] def t1 : Nat := 1000000007
@[noinline] def t2 : Nat := 1000000012
@[noinline] def t3 : Nat := 2000000014
@[noinline] def t4 : Nat := 1000000000039
@[noinline] def t5 : Nat := 1000000000044
@[noinline] def t6 : Nat := 288230376151711743
@[noinline] def t7 : Nat := 288230376151711746

/-- Between the second and the third group. -/
@[noinline] def mid : Nat := 2000000000000

def Ts : List Nat := [t1, t2, t3, t4, t5, t6, t7]

/-- Is `v` a target? -/
@[inline] def isT (v : Nat) : Bool :=
  Nat.ble t1 v && (v == t1 || v == t2 || v == t3 || v == t4 || v == t5 || v == t6 || v == t7)

/-- The number of the group (0, 1, 2) of a target. -/
@[inline] def grp (t : Nat) : Nat :=
  if t < 3000000000 then 0 else if t < mid then 1 else 2

/-- The targets of a group. -/
def gl : Nat → List Nat
  | 0 => [t1, t2, t3]
  | 1 => [t4, t5]
  | _ => [t6, t7]

/-- Halves of targets, by group. -/
def half : Nat → List Nat
  | 0 => [500000006, 1000000007]
  | 1 => [500000000022]
  | _ => [144115188075855873]

/-! ## One instruction with two values -/

/-- All values up to the limit that one instruction makes from `a` and `b` (in either order). -/
def resL (a b : Nat) : List Nat :=
  (if a + b ≤ lim then [a + b] else []) ++
  ((if a ≤ lim / b then [a * b] else []) ++
   (if a < b then (b - a) :: (if b % a = 0 then [b / a] else [])
    else if b < a then (a - b) :: (if a % b = 0 then [a / b] else [])
    else [1]))

/-- Does one of them satisfy `p`?  (The same as `(resL a b).any p`, without building the list.) -/
@[inline] def anyRes (a b : Nat) (p : Nat → Bool) : Bool :=
  (if a + b ≤ lim then p (a + b) else false) ||
  ((if a ≤ lim / b then p (a * b) else false) ||
   (if a < b then p (b - a) || (if b % a = 0 then p (b / a) else false)
    else if b < a then p (a - b) || (if a % b = 0 then p (a / b) else false)
    else p 1))

/-- Run `f` over all of them.  (The same as `(resL a b).foldl f s`.) -/
@[inline] def foldRes {σ : Type} (a b : Nat) (f : σ → Nat → σ) (s : σ) : σ :=
  let s := if a + b ≤ lim then f s (a + b) else s
  let s := if a ≤ lim / b then f s (a * b) else s
  if a < b then
    let s := f s (b - a)
    if b % a = 0 then f s (b / a) else s
  else if b < a then
    let s := f s (a - b)
    if a % b = 0 then f s (a / b) else s
  else f s 1

/-- Does some result of two values of the list (or of one value twice) satisfy `p`? -/
@[specialize] def anyPair (p : Nat → Bool) : List Nat → Bool
  | [] => false
  | x :: xs => (x :: xs).any (fun y => anyRes x y p) || anyPair p xs

/-- Run `f` over all results of two values of the list. -/
@[specialize] def foldPair {σ : Type} (f : σ → Nat → σ) : List Nat → σ → σ
  | [], s => s
  | x :: xs, s => foldPair f xs ((x :: xs).foldl (fun s y => foldRes x y f s) s)

/-! ## Sets as lists -/

/-- Is `v` in the list? -/
def memb (v : Nat) : List Nat → Bool
  | [] => false
  | x :: xs => if v = x then true else memb v xs

/-- Put `h` into a sorted list. -/
def ins (h : Nat) : List Nat → List Nat
  | [] => [h]
  | x :: xs => if h < x then h :: x :: xs else x :: ins h xs

def norm (K : List Nat) : List Nat := K.foldr ins []

/-- The largest value. -/
def maxL (K : List Nat) : Nat := K.foldl max 0

/-- The smallest value, if it is below `m`; otherwise `m`. -/
def minL (K : List Nat) (m : Nat) : Nat := K.foldl min m

/-- Does `K` hold all targets? -/
def hasAll (K : Key) : Bool := Ts.all fun t => memb t K

/-- Does `K` hold no target? -/
def noT (K : Key) : Bool := K.all fun x => !isT x

/-- `next(K)`: the new values, one instruction away, that are no targets. -/
def nextS (K : Key) : HashSet Nat :=
  foldPair (fun s v => if memb v K || isT v then s else s.insert v) K
    (HashSet.emptyWithCapacity 128)

/-- `close(K)`: nothing to do unless a new target is one instruction away. -/
def closeQ (K : Key) : Key :=
  if anyPair (fun v => isT v && !memb v K) K then norm (closeL lim60 targets60 K) else K

/-- `close(K + h)`. -/
def child (K : Key) (h : Nat) : Key := closeQ (ins h K)

/-- S1: the largest value a set without targets needs when `r` helpers are left. -/
def thr : Nat → Nat
  | 1 => 660562
  | 2 => 813
  | 3 => 29
  | 4 => 6
  | _ => 0

/-- S1 says that `K` cannot be finished with `r` helpers. -/
def drop (r : Nat) (K : Key) : Bool :=
  let m := maxL K
  Nat.ble 2 m && Nat.blt m (thr r) && noT K

/-! ## The slow, plain tests for one and two helpers -/

def last1 (Y : Key) : Bool :=
  if drop 1 Y then false
  else
    let o := anyPair (fun v => isT v && !memb v Y) Y
    hasAll Y || (nextS Y).any fun h =>
      let Z := h :: Y
      (o || Z.any fun y => anyRes h y fun v => isT v && !memb v Z) &&
        hasAll (closeL lim60 targets60 Z)

def slow2 (X : Key) : Bool :=
  if drop 2 X then false
  else hasAll X || (nextS X).any fun h => last1 (child X h)

/-! ## Fixed tables (they do not depend on the set) -/

/-- What a target of group `i` and a target outside the group give. -/
def sl (i : Nat) : List Nat :=
  (gl i).flatMap fun t => (Ts.filter fun a => grp a != i).flatMap fun a => resL t a

/-- In two of these lists. -/
def ssl : List Nat :=
  (sl 0).filter (fun z => memb z (sl 1) || memb z (sl 2)) ++ (sl 1).filter fun z => memb z (sl 2)

/-- One instruction from there and a target. -/
def hsl : List Nat := ssl.flatMap fun z => Ts.flatMap fun t => resL t z

/-- Members of a pair that gives two targets of two different groups. -/
def ppl : List Nat :=
  Ts.flatMap fun t => Ts.flatMap fun u =>
    if u < t ∧ grp t ≠ grp u ∧ (t + u) % 2 = 0 then [(t + u) / 2, (t - u) / 2] else []

def fixL : List Nat := ppl ++ (hsl ++ (sl 0 ++ (sl 1 ++ sl 2)))
def fixS : HashSet Nat := HashSet.ofList fixL
def fixMin : Nat := minL fixL lim

def so0 : HashSet Nat := HashSet.ofList (sl 1 ++ sl 2)
def so1 : HashSet Nat := HashSet.ofList (sl 0 ++ sl 2)
def so2 : HashSet Nat := HashSet.ofList (sl 0 ++ sl 1)

/-- The lists `sl j` of the two other groups. -/
@[inline] def soHas (i z : Nat) : Bool :=
  if i = 0 then so0.contains z else if i = 1 then so1.contains z else so2.contains z

/-! ## The quick test for three helpers -/

/-- What the targets of group `i` and the values of `K` give, and the halves. -/
def dl (K : Key) (i : Nat) : List Nat :=
  half i ++ (gl i).flatMap fun t => K.flatMap fun a => resL t a

/-- Put `z` with its group into the table; the flag says that `z` belongs to two groups. -/
@[inline] def addD (i : Nat) (s : HashMap Nat Nat × Bool) (z : Nat) : HashMap Nat Nat × Bool :=
  let (m, c) := s
  if soHas i z then (m, true)
  else match m[z]? with
    | some j => if j = i then (m, c) else (m, true)
    | none => (m.insert z i, c)

def buildD (d0 d1 d2 : List Nat) : HashMap Nat Nat × Bool :=
  d2.foldl (addD 2) (d1.foldl (addD 1) (d0.foldl (addD 0) (HashMap.emptyWithCapacity 256, false)))

/-- The conditions of the quick test: values in range, no target, none one instruction away, and
all three groups forcing. -/
def pre (K : Key) : Bool :=
  Nat.ble 2 (maxL K) && (K.all fun x => Nat.blt 0 x && Nat.ble x lim) && noT K &&
    !anyPair isT K && K.all fun x => Ts.all fun y => !anyRes x y fun v => isT v && grp v != grp y

/-- Two helpers left.  One of them must raise an alarm: it lies in one of the tables and can be made
first.  So only such helpers are tried.  If a value belongs to two groups, or the conditions are not
met, the plain test decides. -/
def two (X : Key) : Bool :=
  if drop 2 X then false
  else if pre X then
    let b := buildD (dl X 0) (dl X 1) (dl X 2)
    if b.2 then slow2 X
    else (nextS X).any fun h => (b.1.contains h || fixS.contains h) && last1 (child X h)
  else slow2 X

/-- Three helpers left, without the short cut of `fast`. -/
def slow3 (K : Key) : Bool :=
  hasAll K || (nextS K).any fun h => two (child K h)

/-- The values that the targets and `h` give. -/
def eh (h : Nat) : List Nat := Ts.foldl (fun l t => foldRes t h (fun l z => z :: l) l) []

/-- Does anything speak for a completion of `K + h` with two more helpers?
(`lo`: no value in the tables is smaller; that saves most of the look-ups.) -/
def loud (K : Key) (nx : HashSet Nat) (dm : HashMap Nat Nat) (lo h : Nat) : Bool :=
  let e := eh h
  let lo := minL e lo
  ((h :: K).any fun x => anyRes h x fun v =>
    Nat.ble lo v && (dm.contains v || (fixS.contains v || memb v e))) ||
  Ts.any fun t => anyRes t h fun z =>
    nx.contains z || (soHas (grp t) z || match dm[z]? with
      | some j => j != grp t
      | none => false)

/-- `false` means: `K` cannot be finished with three helpers. -/
def fast (K : Key) : Bool :=
  if pre K then
    let nx := nextS K
    let d0 := dl K 0
    let d1 := dl K 1
    let d2 := dl K 2
    let b := buildD d0 d1 d2
    if b.2 || nx.any (fun h => b.1.contains h || fixS.contains h) then slow3 K
    else
      let low := Nat.blt (maxL K) 813
      let lo := minL d0 (minL d1 (minL d2 fixMin))
      nx.any fun h => !(low && Nat.blt h 813) && (loud K nx b.1 lo h && two (h :: K))
  else slow3 K

/-! ## Levels -/

/-- All sets one helper further, with `r` helpers left, for the pairs that `sel` picks. -/
def gather (sel : Key → Nat → Bool) (r : Nat) (L : List Key) : HashSet Key :=
  L.foldl (fun s P => (nextS P).fold (fun s h =>
    if sel P h then
      let K := child P h
      if drop r K then s else s.insert K
    else s) s) ∅

def expand (r : Nat) (L : List Key) : List Key := (gather (fun _ _ => true) r L).toList

/-- The sets after `d` helpers, when `nh` helpers are allowed in all. -/
def alive (nh : Nat) : Nat → List Key
  | 0 => [[3, 5]]
  | d + 1 => expand (nh - (d + 1)) (alive nh d)

@[inline] def mix (x : Nat) : UInt64 :=
  let y := x.toUInt64 * 0x9E3779B97F4A7C15
  y ^^^ (y >>> 29)

/-- The number of the part (of `n`) in which the set `P + h` is looked at. -/
def cls (n : Nat) (P : Key) (h : Nat) : Nat :=
  ((P.foldl (fun s x => s + mix x) (mix h)) >>> 7).toNat % n

/-- Part `i` of `n` of the last stored level: `true` means "maybe". -/
def part (n i : Nat) (L : List Key) : Bool :=
  (gather (fun P h => cls n P h == i) 3 L).any fast

end Search17
