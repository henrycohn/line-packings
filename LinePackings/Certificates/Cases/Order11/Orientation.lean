module

public import LinePackings.Certificates.Map.OrientSound
public import LinePackings.Certificates.Cases.Order11.OrientationBatch0
public import LinePackings.Certificates.Cases.Order11.OrientationBatch1

/-! # Checked Orientation certificates for 11 lines

-/

@[expose] public section

namespace LinePackings.Certificates.Map
open LinePackings.Census.PackedDisk LinePackings.Certificates.Cases.Order11 LinePackings

namespace OrientationRows11

def rows0 : List Nat :=
  (((OrientationBatch0.idx0 ++ (OrientationBatch0.idx1 ++ OrientationBatch0.idx2)) ++ ((OrientationBatch0.idx3 ++ OrientationBatch0.idx4) ++ (OrientationBatch0.idx5 ++ OrientationBatch0.idx6))) ++ (((OrientationBatch0.idx7 ++ OrientationBatch0.idx8) ++ (OrientationBatch0.idx9 ++ OrientationBatch0.idx10)) ++ ((OrientationBatch0.idx11 ++ OrientationBatch0.idx12) ++ (OrientationBatch0.idx13 ++ OrientationBatch0.idx14))))

theorem sound0 : ∀ i ∈ rows0, Conflict true (entry tab11 i) :=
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
  (((OrientationBatch1.idx0 ++ (OrientationBatch1.idx1 ++ OrientationBatch1.idx2)) ++ ((OrientationBatch1.idx3 ++ OrientationBatch1.idx4) ++ (OrientationBatch1.idx5 ++ OrientationBatch1.idx6))) ++ ((OrientationBatch1.idx7 ++ (OrientationBatch1.idx8 ++ OrientationBatch1.idx9)) ++ ((OrientationBatch1.idx10 ++ OrientationBatch1.idx11) ++ (OrientationBatch1.idx12 ++ OrientationBatch1.idx13))))

theorem sound1 : ∀ i ∈ rows1, Conflict true (entry tab11 i) :=
  (forall_append (forall_append (forall_append (orientChunk_sound OrientationBatch1.ok0)
    (forall_append (orientChunk_sound OrientationBatch1.ok1)
    (orientChunk_sound OrientationBatch1.ok2)))
    (forall_append (forall_append (orientChunk_sound OrientationBatch1.ok3)
    (orientChunk_sound OrientationBatch1.ok4))
    (forall_append (orientChunk_sound OrientationBatch1.ok5)
    (orientChunk_sound OrientationBatch1.ok6))))
    (forall_append (forall_append (orientChunk_sound OrientationBatch1.ok7)
    (forall_append (orientChunk_sound OrientationBatch1.ok8)
    (orientChunk_sound OrientationBatch1.ok9)))
    (forall_append (forall_append (orientChunk_sound OrientationBatch1.ok10)
    (orientChunk_sound OrientationBatch1.ok11))
    (forall_append (orientChunk_sound OrientationBatch1.ok12)
    (orientChunk_sound OrientationBatch1.ok13)))))

end OrientationRows11

def orientIdx11 : List Nat :=
  (OrientationRows11.rows0 ++ OrientationRows11.rows1)

theorem orient11 : ∀ i ∈ orientIdx11, Conflict true (entry tab11 i) :=
  (forall_append OrientationRows11.sound0
    OrientationRows11.sound1)

end LinePackings.Certificates.Map
