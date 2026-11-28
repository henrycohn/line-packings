module

public import LinePackings.Certificates.Map.GramPlaceSound
public import LinePackings.Certificates.Cases.Order11.NoPlaceFourCycleBatch0
public import LinePackings.Certificates.Cases.Order11.NoPlaceFourCycleBatch1

/-! # Checked NoPlaceFourCycle certificates for 11 lines

-/

@[expose] public section

namespace LinePackings.Certificates.Map
open LinePackings.Census.PackedDisk LinePackings.Certificates.Cases.Order11 LinePackings

namespace NoPlaceFourCycleRows11

def rows0 : List Nat :=
  NoPlaceFourCycleBatch0.idx0

theorem sound0 : ∀ i ∈ rows0, GramNoPlace gpar11c 11 (entry tab11 i) :=
  (gramQXChunk_sound NoPlaceFourCycleBatch0.ok0)

def rows1 : List Nat :=
  NoPlaceFourCycleBatch1.idx0

theorem sound1 : ∀ i ∈ rows1, GramNoPlace gpar11c 11 (entry tab11 i) :=
  (gramQXChunk_sound NoPlaceFourCycleBatch1.ok0)

end NoPlaceFourCycleRows11

def noplacecIdx11 : List Nat :=
  (NoPlaceFourCycleRows11.rows0 ++ NoPlaceFourCycleRows11.rows1)

theorem noplacec11 : ∀ i ∈ noplacecIdx11, GramNoPlace gpar11c 11 (entry tab11 i) :=
  (forall_append NoPlaceFourCycleRows11.sound0
    NoPlaceFourCycleRows11.sound1)

end LinePackings.Certificates.Map
