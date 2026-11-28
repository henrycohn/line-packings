module

public import LinePackings.Certificates.Map.Neg4Kernel
public import LinePackings.Certificates.Map.Sound

/-!
# A negative cycle of four edges for the maps of a list: the soundness

If the kernel accepts `neg4Chunk` for a list of maps of a table, every map of the list has a closed walk of four
edges with an odd number of negative edges (`NegCycle4`, `LinePackings.Certificates.Map.Statement`).
-/

public section

namespace LinePackings.Certificates.Map

theorem neg4Chunk_sound {tab is hs : List Nat} (h : neg4Chunk tab is hs = true) :
    ∀ i ∈ is, NegCycle4 (LinePackings.Census.PackedDisk.entry tab i) := by
  intro i hi
  obtain ⟨x, hx⟩ := all2_true (p := fun i h => neg4B (LinePackings.Census.PackedDisk.entry tab i) (Nat.land h 511)
    (Nat.land (Nat.shiftRight h 9) 511) (Nat.land (Nat.shiftRight h 18) 511)
    (Nat.land (Nat.shiftRight h 27) 511)) h i hi
  exact neg4B_true hx

end LinePackings.Certificates.Map
