module

public import LinePackings.Certificates.Map.Sound
public import LinePackings.Certificates.Cases.Order11.StressBatch0
public import LinePackings.Certificates.Cases.Order11.StressBatch1
public import LinePackings.Certificates.Cases.Order11.StressBatch2

/-! # Checked Stress certificates for 11 lines

-/

@[expose] public section

namespace LinePackings.Certificates.Map
open LinePackings.Census.PackedDisk LinePackings.Certificates.Cases.Order11 LinePackings

namespace StressRows11

def rows0 : List Nat :=
  (((StressBatch0.idx0 ++ (StressBatch0.idx1 ++ StressBatch0.idx2)) ++ ((StressBatch0.idx3 ++ StressBatch0.idx4) ++ (StressBatch0.idx5 ++ StressBatch0.idx6))) ++ (((StressBatch0.idx7 ++ StressBatch0.idx8) ++ (StressBatch0.idx9 ++ StressBatch0.idx10)) ++ ((StressBatch0.idx11 ++ StressBatch0.idx12) ++ (StressBatch0.idx13 ++ StressBatch0.idx14))))

theorem sound0 : ∀ i ∈ rows0, PosStress (entry tab11 i) :=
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
  (((StressBatch1.idx0 ++ (StressBatch1.idx1 ++ StressBatch1.idx2)) ++ ((StressBatch1.idx3 ++ StressBatch1.idx4) ++ (StressBatch1.idx5 ++ StressBatch1.idx6))) ++ (((StressBatch1.idx7 ++ StressBatch1.idx8) ++ (StressBatch1.idx9 ++ StressBatch1.idx10)) ++ ((StressBatch1.idx11 ++ StressBatch1.idx12) ++ (StressBatch1.idx13 ++ StressBatch1.idx14))))

theorem sound1 : ∀ i ∈ rows1, PosStress (entry tab11 i) :=
  (forall_append (forall_append (forall_append (stress1Chunk_sound StressBatch1.ok0)
    (forall_append (stress1Chunk_sound StressBatch1.ok1)
    (stress1Chunk_sound StressBatch1.ok2)))
    (forall_append (forall_append (stress1Chunk_sound StressBatch1.ok3)
    (stress1Chunk_sound StressBatch1.ok4))
    (forall_append (stress1Chunk_sound StressBatch1.ok5)
    (stress1Chunk_sound StressBatch1.ok6))))
    (forall_append (forall_append (forall_append (stress1Chunk_sound StressBatch1.ok7)
    (stress1Chunk_sound StressBatch1.ok8))
    (forall_append (stress1Chunk_sound StressBatch1.ok9)
    (stress1Chunk_sound StressBatch1.ok10)))
    (forall_append (forall_append (stress1Chunk_sound StressBatch1.ok11)
    (stress1Chunk_sound StressBatch1.ok12))
    (forall_append (stress1Chunk_sound StressBatch1.ok13)
    (stress1Chunk_sound StressBatch1.ok14)))))

def rows2 : List Nat :=
  (((StressBatch2.idx0 ++ StressBatch2.idx1) ++ (StressBatch2.idx2 ++ StressBatch2.idx3)) ++ ((StressBatch2.idx4 ++ StressBatch2.idx5) ++ (StressBatch2.idx6 ++ (StressBatch2.idx7 ++ StressBatch2.idx8))))

theorem sound2 : ∀ i ∈ rows2, PosStress (entry tab11 i) :=
  (forall_append (forall_append (forall_append (stress1Chunk_sound StressBatch2.ok0)
    (stress1Chunk_sound StressBatch2.ok1))
    (forall_append (stress1Chunk_sound StressBatch2.ok2)
    (stress1Chunk_sound StressBatch2.ok3)))
    (forall_append (forall_append (stress1Chunk_sound StressBatch2.ok4)
    (stress1Chunk_sound StressBatch2.ok5))
    (forall_append (stress1Chunk_sound StressBatch2.ok6)
    (forall_append (stress1Chunk_sound StressBatch2.ok7)
    (stress1Chunk_sound StressBatch2.ok8)))))

end StressRows11

def stressIdx11 : List Nat :=
  (StressRows11.rows0 ++ (StressRows11.rows1 ++ StressRows11.rows2))

theorem stress11 : ∀ i ∈ stressIdx11, PosStress (entry tab11 i) :=
  (forall_append StressRows11.sound0
    (forall_append StressRows11.sound1
    StressRows11.sound2))

end LinePackings.Certificates.Map
