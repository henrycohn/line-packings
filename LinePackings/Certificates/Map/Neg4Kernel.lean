module

public import LinePackings.Certificates.Map.Kernel

/-!
# A negative cycle of four edges for the maps of a list: the test

The eleven-line angle system uses separate parameters for a map with a
closed walk of four edges having an odd number of negative edges.
For the indicated maps, `neg4Chunk` checks such a walk with `neg4B`.
Its certificate encodes the four darts in nine bits each.
-/

@[expose] public section

namespace LinePackings.Certificates.Map

/-- The test of a negative cycle of four edges for the maps with the indices `is` of a table, with their hints
`hs`. -/
noncomputable def neg4Chunk (tab is hs : List Nat) : Bool :=
  all2 (fun i h => neg4B (LinePackings.Census.PackedDisk.entry tab i) (Nat.land h 511) (Nat.land (Nat.shiftRight h 9) 511)
    (Nat.land (Nat.shiftRight h 18) 511) (Nat.land (Nat.shiftRight h 27) 511)) is hs

end LinePackings.Certificates.Map
