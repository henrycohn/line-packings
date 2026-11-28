module

public import LinePackings.Certificates.Map.Sound
public import LinePackings.Certificates.Cases.Order10.PerimeterBatch0
public import LinePackings.Certificates.Cases.Order10.PerimeterBatch1

/-! # Checked Perimeter certificates for 10 lines

-/

@[expose] public section

namespace LinePackings.Certificates.Map
open LinePackings.Census.PackedDisk LinePackings.Certificates.Cases.Order10 LinePackings

namespace PerimeterRows10

def rows0 : List Nat :=
  ((PerimeterBatch0.idx0 ++ (PerimeterBatch0.idx1 ++ PerimeterBatch0.idx2)) ++ (PerimeterBatch0.idx3 ++ (PerimeterBatch0.idx4 ++ PerimeterBatch0.idx5)))

theorem sound0 : ∀ i ∈ rows0, Perimeter 10 (entry tab10 i) :=
  (forall_append (forall_append (perimChunk_sound PerimeterBatch0.ok0)
    (forall_append (perimChunk_sound PerimeterBatch0.ok1)
    (perimChunk_sound PerimeterBatch0.ok2)))
    (forall_append (perimChunk_sound PerimeterBatch0.ok3)
    (forall_append (perimChunk_sound PerimeterBatch0.ok4)
    (perimChunk_sound PerimeterBatch0.ok5))))

def rows1 : List Nat :=
  ((PerimeterBatch1.idx0 ++ PerimeterBatch1.idx1) ++ (PerimeterBatch1.idx2 ++ (PerimeterBatch1.idx3 ++ PerimeterBatch1.idx4)))

theorem sound1 : ∀ i ∈ rows1, Perimeter 10 (entry tab10 i) :=
  (forall_append (forall_append (perimChunk_sound PerimeterBatch1.ok0)
    (perimChunk_sound PerimeterBatch1.ok1))
    (forall_append (perimChunk_sound PerimeterBatch1.ok2)
    (forall_append (perimChunk_sound PerimeterBatch1.ok3)
    (perimChunk_sound PerimeterBatch1.ok4))))

end PerimeterRows10

def perimIdx10 : List Nat :=
  (PerimeterRows10.rows0 ++ PerimeterRows10.rows1)

theorem perim10 : ∀ i ∈ perimIdx10, Perimeter 10 (entry tab10 i) :=
  (forall_append PerimeterRows10.sound0
    PerimeterRows10.sound1)

end LinePackings.Certificates.Map
