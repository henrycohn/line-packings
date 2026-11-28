module

public import LinePackings.Certificates.Map.GramRoomSound
public import LinePackings.Certificates.Cases.Order10.RoomBatch0
public import LinePackings.Certificates.Cases.Order10.RoomBatch1
public import LinePackings.Certificates.Cases.Order10.RoomBatch2
public import LinePackings.Certificates.Cases.Order10.RoomBatch3
public import LinePackings.Certificates.Cases.Order10.RoomBatch4

/-! # Checked Room certificates for 10 lines

-/

@[expose] public section

namespace LinePackings.Certificates.Map
open LinePackings.Census.PackedDisk LinePackings.Certificates.Cases.Order10 LinePackings

namespace RoomRows10

def rows0 : List Nat :=
  (RoomBatch0.idx0 ++ RoomBatch0.idx1)

theorem sound0 : ∀ i ∈ rows0, GramNoRoom gpar10 (entry tab10 i) :=
  (forall_append (gramRChunk_sound RoomBatch0.ok0)
    (gramRChunk_sound RoomBatch0.ok1))

def rows1 : List Nat :=
  (RoomBatch1.idx0 ++ RoomBatch1.idx1)

theorem sound1 : ∀ i ∈ rows1, GramNoRoom gpar10 (entry tab10 i) :=
  (forall_append (gramRChunk_sound RoomBatch1.ok0)
    (gramRChunk_sound RoomBatch1.ok1))

def rows2 : List Nat :=
  (RoomBatch2.idx0 ++ RoomBatch2.idx1)

theorem sound2 : ∀ i ∈ rows2, GramNoRoom gpar10 (entry tab10 i) :=
  (forall_append (gramRChunk_sound RoomBatch2.ok0)
    (gramRChunk_sound RoomBatch2.ok1))

def rows3 : List Nat :=
  (RoomBatch3.idx0 ++ RoomBatch3.idx1)

theorem sound3 : ∀ i ∈ rows3, GramNoRoom gpar10 (entry tab10 i) :=
  (forall_append (gramRChunk_sound RoomBatch3.ok0)
    (gramRChunk_sound RoomBatch3.ok1))

def rows4 : List Nat :=
  RoomBatch4.idx0

theorem sound4 : ∀ i ∈ rows4, GramNoRoom gpar10 (entry tab10 i) :=
  (gramRChunk_sound RoomBatch4.ok0)

end RoomRows10

def roomIdx10 : List Nat :=
  ((RoomRows10.rows0 ++ RoomRows10.rows1) ++ (RoomRows10.rows2 ++ (RoomRows10.rows3 ++ RoomRows10.rows4)))

theorem room10 : ∀ i ∈ roomIdx10, GramNoRoom gpar10 (entry tab10 i) :=
  (forall_append (forall_append RoomRows10.sound0
    RoomRows10.sound1)
    (forall_append RoomRows10.sound2
    (forall_append RoomRows10.sound3
    RoomRows10.sound4)))

theorem room10_missing : ∀ i ∈ roomIdx10, nv (entry tab10 i) < 10 := by
  have h : roomIdx10.all (fun i => decide (nv (entry tab10 i) < 10)) = true := by decide +kernel
  exact fun i hi => of_decide_eq_true (List.all_eq_true.mp h i hi)

end LinePackings.Certificates.Map
