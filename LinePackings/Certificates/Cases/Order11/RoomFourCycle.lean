module

public import LinePackings.Certificates.Map.GramRoomSound
public import LinePackings.Certificates.Cases.Order11.RoomFourCycleBatch0
public import LinePackings.Certificates.Cases.Order11.RoomFourCycleBatch1

/-! # Checked RoomFourCycle certificates for 11 lines

-/

@[expose] public section

namespace LinePackings.Certificates.Map
open LinePackings.Census.PackedDisk LinePackings.Certificates.Cases.Order11 LinePackings

namespace RoomFourCycleRows11

def rows0 : List Nat :=
  RoomFourCycleBatch0.idx0

theorem sound0 : ∀ i ∈ rows0, GramNoRoom gpar11c (entry tab11 i) :=
  (gramRChunk_sound RoomFourCycleBatch0.ok0)

def rows1 : List Nat :=
  RoomFourCycleBatch1.idx0

theorem sound1 : ∀ i ∈ rows1, GramNoRoom gpar11c (entry tab11 i) :=
  (gramRChunk_sound RoomFourCycleBatch1.ok0)

end RoomFourCycleRows11

def roomcIdx11 : List Nat :=
  (RoomFourCycleRows11.rows0 ++ RoomFourCycleRows11.rows1)

theorem roomc11 : ∀ i ∈ roomcIdx11, GramNoRoom gpar11c (entry tab11 i) :=
  (forall_append RoomFourCycleRows11.sound0
    RoomFourCycleRows11.sound1)

theorem roomc11_missing : ∀ i ∈ roomcIdx11, nv (entry tab11 i) < 11 := by
  have h : roomcIdx11.all (fun i => decide (nv (entry tab11 i) < 11)) = true := by decide +kernel
  exact fun i hi => of_decide_eq_true (List.all_eq_true.mp h i hi)

end LinePackings.Certificates.Map
