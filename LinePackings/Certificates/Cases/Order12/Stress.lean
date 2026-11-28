module

public import LinePackings.Certificates.Map.Sound
public import LinePackings.Certificates.Cases.Order12.StressBatch0
public import LinePackings.Certificates.Cases.Order12.StressBatch1
public import LinePackings.Certificates.Cases.Order12.StressBatch2
public import LinePackings.Certificates.Cases.Order12.StressBatch3

/-! # Checked Stress certificates for 12 lines

-/

@[expose] public section

namespace LinePackings.Certificates.Map
open LinePackings.Census.PackedDisk LinePackings.Certificates.Cases.Order12 LinePackings

namespace StressRows12

def rows0 : List Nat :=
  (((StressBatch0.idx0 ++ (StressBatch0.idx1 ++ StressBatch0.idx2)) ++ ((StressBatch0.idx3 ++ StressBatch0.idx4) ++ (StressBatch0.idx5 ++ StressBatch0.idx6))) ++ (((StressBatch0.idx7 ++ StressBatch0.idx8) ++ (StressBatch0.idx9 ++ StressBatch0.idx10)) ++ ((StressBatch0.idx11 ++ StressBatch0.idx12) ++ (StressBatch0.idx13 ++ StressBatch0.idx14))))

theorem sound0 : ∀ i ∈ rows0, PosStress (entry tab12 i) :=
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

theorem sound1 : ∀ i ∈ rows1, PosStress (entry tab12 i) :=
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
  (((StressBatch2.idx0 ++ (StressBatch2.idx1 ++ StressBatch2.idx2)) ++ ((StressBatch2.idx3 ++ StressBatch2.idx4) ++ (StressBatch2.idx5 ++ StressBatch2.idx6))) ++ (((StressBatch2.idx7 ++ StressBatch2.idx8) ++ (StressBatch2.idx9 ++ StressBatch2.idx10)) ++ ((StressBatch2.idx11 ++ StressBatch2.idx12) ++ (StressBatch2.idx13 ++ StressBatch2.idx14))))

theorem sound2 : ∀ i ∈ rows2, PosStress (entry tab12 i) :=
  (forall_append (forall_append (forall_append (stress1Chunk_sound StressBatch2.ok0)
    (forall_append (stress1Chunk_sound StressBatch2.ok1)
    (stress1Chunk_sound StressBatch2.ok2)))
    (forall_append (forall_append (stress1Chunk_sound StressBatch2.ok3)
    (stress1Chunk_sound StressBatch2.ok4))
    (forall_append (stress1Chunk_sound StressBatch2.ok5)
    (stress1Chunk_sound StressBatch2.ok6))))
    (forall_append (forall_append (forall_append (stress1Chunk_sound StressBatch2.ok7)
    (stress1Chunk_sound StressBatch2.ok8))
    (forall_append (stress1Chunk_sound StressBatch2.ok9)
    (stress1Chunk_sound StressBatch2.ok10)))
    (forall_append (forall_append (stress1Chunk_sound StressBatch2.ok11)
    (stress1Chunk_sound StressBatch2.ok12))
    (forall_append (stress1Chunk_sound StressBatch2.ok13)
    (stress1Chunk_sound StressBatch2.ok14)))))

def rows3 : List Nat :=
  StressBatch3.idx0

theorem sound3 : ∀ i ∈ rows3, PosStress (entry tab12 i) :=
  (stress1Chunk_sound StressBatch3.ok0)

end StressRows12

def stressIdx12 : List Nat :=
  ((StressRows12.rows0 ++ StressRows12.rows1) ++ (StressRows12.rows2 ++ StressRows12.rows3))

theorem stress12 : ∀ i ∈ stressIdx12, PosStress (entry tab12 i) :=
  (forall_append (forall_append StressRows12.sound0
    StressRows12.sound1)
    (forall_append StressRows12.sound2
    StressRows12.sound3))

end LinePackings.Certificates.Map
