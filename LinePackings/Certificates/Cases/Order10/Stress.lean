module

public import LinePackings.Certificates.Map.Sound
public import LinePackings.Certificates.Cases.Order10.StressBatch0
public import LinePackings.Certificates.Cases.Order10.StressBatch1

/-! # Checked Stress certificates for 10 lines

-/

@[expose] public section

namespace LinePackings.Certificates.Map
open LinePackings.Census.PackedDisk LinePackings.Certificates.Cases.Order10 LinePackings

namespace StressRows10

def rows0 : List Nat :=
  (((StressBatch0.idx0 ++ (StressBatch0.idx1 ++ StressBatch0.idx2)) ++ ((StressBatch0.idx3 ++ StressBatch0.idx4) ++ (StressBatch0.idx5 ++ StressBatch0.idx6))) ++ (((StressBatch0.idx7 ++ StressBatch0.idx8) ++ (StressBatch0.idx9 ++ StressBatch0.idx10)) ++ ((StressBatch0.idx11 ++ StressBatch0.idx12) ++ (StressBatch0.idx13 ++ StressBatch0.idx14))))

theorem sound0 : ∀ i ∈ rows0, PosStress (entry tab10 i) :=
  (forall_append (forall_append (forall_append (stress1Chunk_sound StressBatch0.ok0)
    (forall_append (stress1Chunk_sound StressBatch0.ok1)
    (stress1Chunk_sound StressBatch0.ok2)))
    (forall_append (forall_append (stress1Chunk_sound StressBatch0.ok3)
    (stress1Chunk_sound StressBatch0.ok4))
    (forall_append (stress1Chunk_sound StressBatch0.ok5)
    (stress1Chunk_sound StressBatch0.ok6))))
    (forall_append (forall_append (forall_append (stress1Chunk_sound StressBatch0.ok7)
    (stress1Chunk_sound StressBatch0.ok8))
    (forall_append (stress1Chunk_sound StressBatch0.ok9)
    (stress1Chunk_sound StressBatch0.ok10)))
    (forall_append (forall_append (stress1Chunk_sound StressBatch0.ok11)
    (stress1Chunk_sound StressBatch0.ok12))
    (forall_append (stress1Chunk_sound StressBatch0.ok13)
    (stress1Chunk_sound StressBatch0.ok14)))))

def rows1 : List Nat :=
  (StressBatch1.idx0 ++ (StressBatch1.idx1 ++ StressBatch1.idx2))

theorem sound1 : ∀ i ∈ rows1, PosStress (entry tab10 i) :=
  (forall_append (stress1Chunk_sound StressBatch1.ok0)
    (forall_append (stress1Chunk_sound StressBatch1.ok1)
    (stress1Chunk_sound StressBatch1.ok2)))

end StressRows10

def stressIdx10 : List Nat :=
  (StressRows10.rows0 ++ StressRows10.rows1)

theorem stress10 : ∀ i ∈ stressIdx10, PosStress (entry tab10 i) :=
  (forall_append StressRows10.sound0
    StressRows10.sound1)

end LinePackings.Certificates.Map
