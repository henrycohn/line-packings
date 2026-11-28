module

public import Init

/-!
# The lists of the rules cover a table: the statement

The certificate families have lists of indices in the census table.
The predicate `Covers n ls` says that the lists partition the indices
below `n`, the number of maps in the table.

With this statement every map of the table has the property of one of the rules, or it is a terminal map; and
the lengths of the lists are the numbers of the maps that the rules settle.
-/

@[expose] public section

namespace LinePackings.Certificates.Map

/-- The lists `ls` contain the numbers below `n`, each of them once, and nothing else. -/
def Covers (n : Nat) (ls : List (List Nat)) : Prop :=
  (∀ i, i < n ↔ ∃ l ∈ ls, i ∈ l) ∧ ls.flatten.Nodup

end LinePackings.Certificates.Map
