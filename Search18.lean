/-
The search for 10 helpers, depth first.

`Search.lean` stores every set of a level.  Here nothing is stored: the helpers of a set may only be
added in one order, always the smallest one that is possible at that moment.  So every set is looked
at once, and one process needs only a few megabytes.  This file is only the program; `Proof18.lean`
proves that it skips nothing.
-/
import Search

namespace Search18
open DoubleLilyPad Std Search17

/-- The helpers that may come after `h`: those that were allowed before and are larger than `h`, and
those that became possible through `h`.  (`nx`, `nx'`: the next values before and after `h`.) -/
def allow (nx nx' : HashSet Nat) (A : List Nat) (h : Nat) : List Nat :=
  nx'.fold (fun l v => if nx.contains v then l else v :: l) (A.filter fun x => Nat.blt h x)

/-! ## A filter

One byte for every slot.  0: no marked value lies there.  1, 2, 3: only values that belong to group
0, 1, 2.  4: other values, or values of two kinds.  The filter may only say "maybe" too often. -/

@[inline] def slot (z : Nat) : Nat := ((z.toUInt64 * 0x9E3779B97F4A7C15) >>> 51).toNat

/-- The mark of group `i`. -/
@[inline] def gm (i : Nat) : UInt8 := if i = 0 then 1 else if i = 1 then 2 else 3

@[inline] def mark (a : UInt8) (F : ByteArray) (z : Nat) : ByteArray :=
  let i := slot z
  let b := F.get! i
  if b == 0 then F.set! i a else if b == a then F else F.set! i 4

/-- The empty filter. -/
def F0 : ByteArray := ⟨Array.replicate 8192 0⟩

/-- The filter with the fixed table. -/
def F1 : ByteArray := fixL.foldl (mark 4) F0

/-! ## Fast versions of the one-instruction loops -/

/-- A target, the largest number it can be multiplied with, and the mark of its group. -/
structure Tg where
  t : Nat
  q : Nat
  g : UInt8

def TL : List Tg := Ts.map fun t => ⟨t, lim / t, gm (grp t)⟩

/-- `a * b`, if that is below 2^64. -/
@[inline] def mulS (a b : Nat) : Nat := (a.toUInt64 * b.toUInt64).toNat

/-- `anyRes v t p`, with `q = lim / t` known; if `v` divides `t`, `d` is asked, too. -/
@[inline] def anyResT (v t q : Nat) (p : Nat → Bool) (d : Unit → Bool) : Bool :=
  (if v + t ≤ lim then p (v + t) else false) ||
  ((if v ≤ q then p (mulS v t) else false) ||
   (if v < t then p (t - v) || (if t % v = 0 then p (t / v) || d () else false)
    else if t < v then p (v - t) || (if v % t = 0 then p (v / t) else false)
    else p 1))

/-- `lo` is never larger than this. -/
@[noinline] def loMax : Nat := 1000000002

/-- Does a result of `v` and `x` that is not below `lo` satisfy `p`? -/
@[inline] def anyUp (lo v x : Nat) (p : Nat → Bool) : Bool :=
  if v < lo ∧ x < lo then
    (let s := v + x
     Nat.ble lo s && p s) ||
    (let m := mulS v x
     Nat.ble lo m && (Nat.ble m lim && p m))
  else anyRes v x fun w => Nat.ble lo w && p w

/-- The smallest of `lo` and the values that the targets and `h` give. -/
def low (h lo : Nat) : Nat :=
  Ts.foldl (fun m t => foldRes t h (fun m z => if z < m then z else m) m) lo

/-! ## The quick test -/

/-- Values `h` that give, with a target, a value which a target of a third group and another target
give, too. -/
def hbL : List Nat :=
  Ts.flatMap fun t =>
    (if grp t = 0 then sl 1 ++ sl 2 else if grp t = 1 then sl 0 ++ sl 2 else sl 0 ++ sl 1).flatMap
      fun z => resL t z
def hbS : HashSet Nat := HashSet.ofList hbL
def hbMin : Nat := minL hbL lim

/-- The table `dm` gives `z` to another group than `i`. -/
@[inline] def other (dm : HashMap Nat Nat) (z i : Nat) : Bool :=
  match dm[z]? with
  | some j => j != i
  | none => false

/-- Does a target of another group than `i` give `z` together with `h`?  That is the same as: do `z`
and `h` give such a target? -/
@[inline] def eOther (h z i : Nat) : Bool := anyRes z h fun t => isT t && grp t != i

/-- Does a target give `w` together with `h`? -/
@[inline] def eAny (h w : Nat) : Bool := anyRes w h isT

/-- What the quick test needs to know about a set `K` that raises no alarm.  `h` is one of its
values.  What belongs to `K` and a target is in the table `dm` or comes from `h` and a target; the
next values are in `nx` or in `new`; all of them are marked in the filter `F`, none that belongs to
a target is below `lo`. -/
structure Ctx where
  K : Key
  h : Nat
  nx : HashSet Nat
  new : List Nat
  dm : HashMap Nat Nat
  F : ByteArray
  lo : Nat
  big : Bool

/-- Below this number, `v` and `x` cannot give a value that `v` and a target give, unless `v` divides
the target. -/
@[noinline] def small : Nat := 300000000

def hitT (c : Ctx) (z i : Nat) : Bool :=
  c.nx.contains z || (memb z c.new || (other c.dm z i || eOther c.h z i))

def hitK (c : Ctx) (w : Nat) : Bool :=
  c.dm.contains w || (fixS.contains w || eAny c.h w)

/-- `v` and a value of `K` (or `v` itself) give a value that `v` and a target give, too. -/
def loudD (K : Key) (v : Nat) : Bool := (v :: K).any fun x => anyRes v x (eAny v)

/-- A target and `v` give a next value of `K`, or a value that belongs to another group. -/
@[inline] def loudT (c : Ctx) (v : Nat) : Bool :=
  TL.any fun e => anyResT v e.t e.q (fun z =>
    let b := c.F.get! (slot z)
    !(b == 0 || b == e.g) && hitT c z (grp e.t)) fun _ => loudD c.K v

/-- `v` and a value of `K` (or `v` itself) give a value that belongs to `K` and a target, or one of
the fixed table. -/
@[inline] def loudK (c : Ctx) (v : Nat) : Bool :=
  (v :: c.K).any fun x => anyUp c.lo v x fun w => c.F.get! (slot w) != 0 && hitK c w

/-- The same as `loudD`, for a `v` that divides no target. -/
@[inline] def loudE (c : Ctx) (v : Nat) : Bool :=
  let b := !Nat.blt v small
  (b || c.big) && (v :: c.K).any fun x => (b || !Nat.blt x small) && anyRes v x (eAny v)

/-- Does anything speak for a completion of `K + v` with two more helpers? -/
def loud (c : Ctx) (v : Nat) : Bool :=
  (Nat.ble hbMin v && hbS.contains v) || (loudT c v || (loudK c v || loudE c v))

/-! ## Exact tests for one and two helpers -/

/-- The targets that are one step away from `K` and not in `K`. -/
def newT (K : Key) : List Nat :=
  foldPair (fun l v => if isT v && !(memb v K || memb v l) then v :: l else l) K []

/-- `close(K)`; every round adds a target. -/
def closeF : Nat → Key → Key
  | 0, K => closeL lim60 targets60 K
  | n + 1, K => match newT K with
    | [] => K
    | t :: l => closeF n (t :: l ++ K)

/-- `close(K + h)` -/
def childF (K : Key) (h : Nat) : Key := closeF 7 (h :: K)

/-- One helper left. -/
def last1F (Y : Key) : Bool :=
  if drop 1 Y then false
  else
    let o := anyPair (fun v => isT v && !memb v Y) Y
    hasAll Y || (nextS Y).any fun h =>
      let Z := h :: Y
      (o || Z.any fun y => anyRes h y fun v => isT v && !memb v Z) && hasAll (closeF 7 Z)

/-- Two helpers left: `two` of `Search.lean` with the functions above. -/
def twoF (X : Key) : Bool :=
  if drop 2 X then false
  else if pre X then
    let b := buildD (dl X 0) (dl X 1) (dl X 2)
    if b.2 then hasAll X || (nextS X).any fun h => last1F (childF X h)
    else (nextS X).any fun h => (b.1.contains h || fixS.contains h) && last1F (childF X h)
  else hasAll X || (nextS X).any fun h => last1F (childF X h)

/-! ## The last three helpers -/

/-- The values that `h` and the values of `K` give and that are new. -/
def fresh (K : Key) (nx : HashSet Nat) (h : Nat) : List Nat :=
  (h :: K).foldl (fun l x => foldRes h x (fun l v =>
    if nx.contains v || (isT v || (memb v (h :: K) || memb v l)) then l else v :: l) l) []

/-- What the quick test needs for `K + h`. -/
def step (c : Ctx) (h : Nat) : Ctx :=
  let new := fresh c.K c.nx h
  { K := h :: c.K, h := h, nx := c.nx, new := new, dm := c.dm,
    F := new.foldl (mark 4) (Ts.foldl (fun F t => foldRes t h (mark (gm (grp t))) F) c.F),
    lo := low h c.lo, big := c.big || !Nat.blt h small }

/-- Three helpers left.  `c.K` and `c.K + h` raise no alarm; `A`: the helpers allowed for `c.K`. -/
def three (c : Ctx) (mx : Nat) (A : List Nat) (h : Nat) : Bool :=
  let m := max mx h
  if Nat.blt m 29 then false
  else
    let d := step c h
    let s1 := Nat.blt m 813
    let test := fun v => !(s1 && Nat.blt v 813) && (loud d v && twoF (v :: d.K))
    A.any (fun v => Nat.blt h v && test v) || d.new.any test

/-- The same without any short cut. -/
def slow3F (P : Key) (nx : HashSet Nat) (A : List Nat) (h : Nat) : Bool :=
  let K := childF P h
  !drop 3 K && (hasAll K || (allow nx (nextS K) A h).any fun v => twoF (childF K v))

/-- What the quick test needs for a set with four helpers left; `none`: it raises an alarm. -/
def start (P : Key) (nx : HashSet Nat) : Option Ctx :=
  if pre P then
    let d0 := dl P 0
    let d1 := dl P 1
    let d2 := dl P 2
    let b := buildD d0 d1 d2
    if b.2 || nx.any (fun h => b.1.contains h || fixS.contains h) then none
    else some {
      K := P, h := P.headD 3, nx := nx, new := [], dm := b.1,
      F := nx.fold (mark 4) (d2.foldl (mark 3) (d1.foldl (mark 2) (d0.foldl (mark 1) F1))),
      lo := minL d0 (minL d1 (minL d2 fixMin)), big := P.any fun x => !Nat.blt x small }
  else none

/-- Four helpers left; `A`: the helpers that may come next. -/
def four (P : Key) (nx : HashSet Nat) (A : List Nat) : Bool :=
  match start P nx with
  | none => hasAll P || A.any fun h => slow3F P nx A h
  | some c =>
    let mx := maxL P
    A.any fun h => if loud c h then slow3F P nx A h else three c mx A h

/-! ## The levels -/

/-- `k + 4` helpers left. -/
def walk : Nat → Key → HashSet Nat → List Nat → Bool
  | 0, K, nx, A => four K nx A
  | k + 1, K, nx, A => hasAll K || A.any fun h =>
      let K' := child K h
      let nx' := nextS K'
      walk k K' nx' (allow nx nx' A h)

/-- The number of the part (of `n`) in which the set is looked at. -/
def cls (n : Nat) (K : Key) : Nat := ((K.foldl (fun s x => s + mix x) 0) >>> 7).toNat % n

/-- Part `i` of `n`: after `j` helpers only the sets of this part are followed, with `k + 4` helpers
left. -/
def walkPart (n i k : Nat) : Nat → Key → HashSet Nat → List Nat → Bool
  | 0, K, nx, A => walk k K nx A
  | j + 1, K, nx, A => hasAll K || A.any fun h =>
      let K' := child K h
      (j != 0 || cls n K' == i) && (let nx' := nextS K'; walkPart n i k j K' nx' (allow nx nx' A h))

/-- Part `i` of `n` of the search with `j + k + 4` helpers, divided after `j` helpers. -/
def run (j k n i : Nat) : Bool :=
  let nx := nextS [3, 5]
  walkPart n i k j [3, 5] nx nx.toList

end Search18
