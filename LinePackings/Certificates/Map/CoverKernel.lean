module

public import LinePackings.Certificates.Map.Kernel

/-!
# The lists of the rules cover a table: the test

Each certificate family lists the indices it handles in the census table.
The check `coverB n ls` verifies that the lists partition the indices
below `n`. The number with those indices as set bits must equal
`2 ^ n - 1`, and the list lengths must sum to `n`.

The recursion over a list returns a number, so that every step computes with values (`Nat.lor` of a number with
one bit and of the number of the rest of the list).
-/

@[expose] public section

namespace LinePackings.Certificates.Map

/-- The number whose bits are the entries of a list. -/
noncomputable def maskL (l : List Nat) : Nat :=
  List.rec (motive := fun _ => Nat) 0 (fun i _ ih => Nat.lor (Nat.shiftLeft 1 i) ih) l

/-- The number whose bits are the entries of the lists of a list. -/
noncomputable def maskLL (ls : List (List Nat)) : Nat :=
  List.rec (motive := fun _ => Nat) 0 (fun l _ ih => Nat.lor (maskL l) ih) ls

/-- The length of a list. -/
noncomputable def lenL (l : List Nat) : Nat :=
  List.rec (motive := fun _ => Nat) 0 (fun _ _ ih => Nat.succ ih) l

/-- The sum of the lengths of the lists of a list. -/
noncomputable def lenLL (ls : List (List Nat)) : Nat :=
  List.rec (motive := fun _ => Nat) 0 (fun l _ ih => Nat.add (lenL l) ih) ls

/-- The lists `ls` contain the numbers below `n`, each of them once, and nothing else. -/
noncomputable def coverB (n : Nat) (ls : List (List Nat)) : Bool :=
  band (Nat.beq (maskLL ls) (Nat.sub (Nat.shiftLeft 1 n) 1)) (Nat.beq (lenLL ls) n)

end LinePackings.Certificates.Map
