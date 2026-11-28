module

public import LinePackings.Certificates.Map.OrientSound
public import LinePackings.Certificates.Cases.Order10.OrientationBatch0
public import LinePackings.Certificates.Cases.Order10.OrientationBatch1
public import LinePackings.Certificates.Cases.Order10.OrientationBatch2

/-! # Checked Orientation certificates for 10 lines

-/

@[expose] public section

namespace LinePackings.Certificates.Map
open LinePackings.Census.PackedDisk LinePackings.Certificates.Cases.Order10 LinePackings

namespace OrientationRows10

def rows0 : List Nat :=
  (((OrientationBatch0.idx0 ++ (OrientationBatch0.idx1 ++ OrientationBatch0.idx2)) ++ ((OrientationBatch0.idx3 ++ OrientationBatch0.idx4) ++ (OrientationBatch0.idx5 ++ OrientationBatch0.idx6))) ++ (((OrientationBatch0.idx7 ++ OrientationBatch0.idx8) ++ (OrientationBatch0.idx9 ++ OrientationBatch0.idx10)) ++ ((OrientationBatch0.idx11 ++ OrientationBatch0.idx12) ++ (OrientationBatch0.idx13 ++ OrientationBatch0.idx14))))

theorem sound0 : ∀ i ∈ rows0, Conflict true (entry tab10 i) :=
  (forall_append (forall_append (forall_append (orientChunk_sound OrientationBatch0.ok0)
    (forall_append (orientChunk_sound OrientationBatch0.ok1)
    (orientChunk_sound OrientationBatch0.ok2)))
    (forall_append (forall_append (orientChunk_sound OrientationBatch0.ok3)
    (orientChunk_sound OrientationBatch0.ok4))
    (forall_append (orientChunk_sound OrientationBatch0.ok5)
    (orientChunk_sound OrientationBatch0.ok6))))
    (forall_append (forall_append (forall_append (orientChunk_sound OrientationBatch0.ok7)
    (orientChunk_sound OrientationBatch0.ok8))
    (forall_append (orientChunk_sound OrientationBatch0.ok9)
    (orientChunk_sound OrientationBatch0.ok10)))
    (forall_append (forall_append (orientChunk_sound OrientationBatch0.ok11)
    (orientChunk_sound OrientationBatch0.ok12))
    (forall_append (orientChunk_sound OrientationBatch0.ok13)
    (orientChunk_sound OrientationBatch0.ok14)))))

def rows1 : List Nat :=
  (((OrientationBatch1.idx0 ++ (OrientationBatch1.idx1 ++ OrientationBatch1.idx2)) ++ ((OrientationBatch1.idx3 ++ OrientationBatch1.idx4) ++ (OrientationBatch1.idx5 ++ OrientationBatch1.idx6))) ++ (((OrientationBatch1.idx7 ++ OrientationBatch1.idx8) ++ (OrientationBatch1.idx9 ++ OrientationBatch1.idx10)) ++ ((OrientationBatch1.idx11 ++ OrientationBatch1.idx12) ++ (OrientationBatch1.idx13 ++ OrientationBatch1.idx14))))

theorem sound1 : ∀ i ∈ rows1, Conflict true (entry tab10 i) :=
  (forall_append (forall_append (forall_append (orientChunk_sound OrientationBatch1.ok0)
    (forall_append (orientChunk_sound OrientationBatch1.ok1)
    (orientChunk_sound OrientationBatch1.ok2)))
    (forall_append (forall_append (orientChunk_sound OrientationBatch1.ok3)
    (orientChunk_sound OrientationBatch1.ok4))
    (forall_append (orientChunk_sound OrientationBatch1.ok5)
    (orientChunk_sound OrientationBatch1.ok6))))
    (forall_append (forall_append (forall_append (orientChunk_sound OrientationBatch1.ok7)
    (orientChunk_sound OrientationBatch1.ok8))
    (forall_append (orientChunk_sound OrientationBatch1.ok9)
    (orientChunk_sound OrientationBatch1.ok10)))
    (forall_append (forall_append (orientChunk_sound OrientationBatch1.ok11)
    (orientChunk_sound OrientationBatch1.ok12))
    (forall_append (orientChunk_sound OrientationBatch1.ok13)
    (orientChunk_sound OrientationBatch1.ok14)))))

def rows2 : List Nat :=
  ((OrientationBatch2.idx0 ++ OrientationBatch2.idx1) ++ (OrientationBatch2.idx2 ++ (OrientationBatch2.idx3 ++ OrientationBatch2.idx4)))

theorem sound2 : ∀ i ∈ rows2, Conflict true (entry tab10 i) :=
  (forall_append (forall_append (orientChunk_sound OrientationBatch2.ok0)
    (orientChunk_sound OrientationBatch2.ok1))
    (forall_append (orientChunk_sound OrientationBatch2.ok2)
    (forall_append (orientChunk_sound OrientationBatch2.ok3)
    (orientChunk_sound OrientationBatch2.ok4))))

end OrientationRows10

def orientIdx10 : List Nat :=
  (OrientationRows10.rows0 ++ (OrientationRows10.rows1 ++ OrientationRows10.rows2))

theorem orient10 : ∀ i ∈ orientIdx10, Conflict true (entry tab10 i) :=
  (forall_append OrientationRows10.sound0
    (forall_append OrientationRows10.sound1
    OrientationRows10.sound2))

end LinePackings.Certificates.Map
