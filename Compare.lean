/-
Counts and test cases for `compare.py`.  Nothing here is part of the proof.

  compare tally J K N I     part I of N of the search with J + K + 4 helpers: how many sets, how
                            many does the rule S1 drop, how many need the exact test, ...
  compare levels J K N I    the same part, only the number of sets with four helpers left
  compare sets FILE N I     every N-th line of FILE, starting with line I: a number K and a set with
                            K + 4 helpers left; what does the search say about it, "maybe" (true)
                            or "no" (false)?  And does it get by without the slow way?
-/
import Search18

open DoubleLilyPad Std Search17 Search18

structure Tally where
  four : Nat := 0       -- sets with four helpers left
  three : Nat := 0      -- sets with three helpers left, without those that S1 drops
  drop3 : Nat := 0      -- dropped by S1
  two : Nat := 0        -- sets with two helpers left, without those that S1 drops
  drop2 : Nat := 0      -- dropped by S1
  exact : Nat := 0      -- of the sets with two left: exact test needed
  yes : Nat := 0        -- "maybe" in the end

/-- What `three` does, counted. -/
def threeC (c : Ctx) (mx : Nat) (A : List Nat) (s : Tally) (h : Nat) : Tally :=
  let m := max mx h
  if Nat.blt m 29 then { s with drop3 := s.drop3 + 1 }
  else
    let d := step c h
    let s1 := Nat.blt m 813
    let test := fun (s : Tally) (v : Nat) =>
      if s1 && Nat.blt v 813 then { s with drop2 := s.drop2 + 1 }
      else if loud d v then
        { s with two := s.two + 1, exact := s.exact + 1, yes := s.yes + (twoF (v :: d.K)).toNat }
      else { s with two := s.two + 1 }
    let s := A.foldl (fun s v => if Nat.blt h v then test s v else s) s
    d.new.foldl test { s with three := s.three + 1 }

/-- What `four` does, counted. -/
def fourC (P : Key) (nx : HashSet Nat) (A : List Nat) (s : Tally) : Tally :=
  let s := { s with four := s.four + 1 }
  let slow := fun (s : Tally) (h : Nat) =>
    if drop 3 (childF P h) then { s with drop3 := s.drop3 + 1 }
    else { s with three := s.three + 1, yes := s.yes + (slow3F P nx A h).toNat }
  match start P nx with
  | none => A.foldl slow s
  | some c =>
    let mx := maxL P
    A.foldl (fun s h => if loud c h then slow s h else threeC c mx A s h) s

/-- `walk`, with `f` for the sets with four helpers left. -/
def walkC (f : Key → HashSet Nat → List Nat → Tally → Tally) :
    Nat → Key → HashSet Nat → List Nat → Tally → Tally
  | 0, K, nx, A, s => f K nx A s
  | k + 1, K, nx, A, s => A.foldl (fun s h =>
      let K' := child K h
      let nx' := nextS K'
      walkC f k K' nx' (allow nx nx' A h) s) s

/-- `walkPart`, with `f` for the sets with four helpers left. -/
def walkPartC (f : Key → HashSet Nat → List Nat → Tally → Tally) (n i k : Nat) :
    Nat → Key → HashSet Nat → List Nat → Tally → Tally
  | 0, K, nx, A, s => walkC f k K nx A s
  | j + 1, K, nx, A, s => A.foldl (fun s h =>
      let K' := child K h
      if j != 0 || Search18.cls n K' == i then
        let nx' := nextS K'
        walkPartC f n i k j K' nx' (allow nx nx' A h) s
      else s) s

def main (args : List String) : IO UInt32 := do
  match args with
  | ["sets", file, n, i] =>
    let lines ← IO.FS.lines file
    let mut m := i.toNat!
    while m < lines.size do
      match lines[m]!.splitOn " " with
      | kind :: k :: ks =>
        let K := norm (ks.map String.toNat!)
        let nx := nextS K
        IO.println s!"set {kind} {walk k.toNat! K nx nx.toList} {(start K nx).isSome}"
      | _ => pure ()
      m := m + n.toNat!
    return 0
  | [what, j, k, n, i] =>
    let nx := nextS [3, 5]
    let f := if what == "levels" then fun _ _ _ s => { s with four := s.four + 1 } else fourC
    let s := walkPartC f n.toNat! i.toNat! k.toNat! j.toNat! [3, 5] nx nx.toList {}
    IO.println s!"tally {s.four} {s.three} {s.drop3} {s.two} {s.drop2} {s.exact} {s.yes}"
    return 0
  | _ => IO.println "compare tally J K N I | compare levels J K N I | compare sets FILE N I"; return 1
