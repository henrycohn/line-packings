module

public import LinePackings.Certificates.Map.GramPairSound
public import LinePackings.Certificates.Cases.Order11.GramPairFourCycleBatch0
public import LinePackings.Certificates.Cases.Order11.GramPairFourCycleBatch1
public import LinePackings.Certificates.Cases.Order11.GramPairFourCycleBatch2
public import LinePackings.Certificates.Cases.Order11.GramPairFourCycleBatch3

/-! # Checked GramPairFourCycle certificates for 11 lines

-/

@[expose] public section

namespace LinePackings.Certificates.Map
open LinePackings.Census.PackedDisk LinePackings.Certificates.Cases.Order11 LinePackings

namespace GramPairFourCycleRows11

def rows0 : List Nat :=
  GramPairFourCycleBatch0.idx0

theorem sound0 : ∀ i ∈ rows0, GramOrientInfeasible gpar11c (entry tab11 i) :=
  (gramPChunk_sound GramPairFourCycleBatch0.ok0)

def rows1 : List Nat :=
  GramPairFourCycleBatch1.idx0

theorem sound1 : ∀ i ∈ rows1, GramOrientInfeasible gpar11c (entry tab11 i) :=
  (gramPChunk_sound GramPairFourCycleBatch1.ok0)

def rows2 : List Nat :=
  GramPairFourCycleBatch2.idx0

theorem sound2 : ∀ i ∈ rows2, GramOrientInfeasible gpar11c (entry tab11 i) :=
  (gramPChunk_sound GramPairFourCycleBatch2.ok0)

def rows3 : List Nat :=
  GramPairFourCycleBatch3.idx0

theorem sound3 : ∀ i ∈ rows3, GramOrientInfeasible gpar11c (entry tab11 i) :=
  (gramPChunk_sound GramPairFourCycleBatch3.ok0)

end GramPairFourCycleRows11

def grampcIdx11 : List Nat :=
  ((GramPairFourCycleRows11.rows0 ++ GramPairFourCycleRows11.rows1) ++ (GramPairFourCycleRows11.rows2 ++ GramPairFourCycleRows11.rows3))

theorem grampc11 : ∀ i ∈ grampcIdx11, GramOrientInfeasible gpar11c (entry tab11 i) :=
  (forall_append (forall_append GramPairFourCycleRows11.sound0
    GramPairFourCycleRows11.sound1)
    (forall_append GramPairFourCycleRows11.sound2
    GramPairFourCycleRows11.sound3))

end LinePackings.Certificates.Map
