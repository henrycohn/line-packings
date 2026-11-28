module

public import LinePackings.Certificates.Map.GramVecSound
public import LinePackings.Certificates.Cases.Order12.GramOrientBatch0
public import LinePackings.Certificates.Cases.Order12.GramOrientBatch1
public import LinePackings.Certificates.Cases.Order12.GramOrientBatch2
public import LinePackings.Certificates.Cases.Order12.GramOrientBatch3
public import LinePackings.Certificates.Cases.Order12.GramOrientBatch4

/-! # Checked GramOrient certificates for 12 lines

-/

@[expose] public section

namespace LinePackings.Certificates.Map
open LinePackings.Census.PackedDisk LinePackings.Certificates.Cases.Order12 LinePackings

namespace GramOrientRows12

def rows0 : List Nat :=
  ((GramOrientBatch0.idx0 ++ GramOrientBatch0.idx1) ++ (GramOrientBatch0.idx2 ++ GramOrientBatch0.idx3))

theorem sound0 : ∀ i ∈ rows0, GramOrientInfeasible gpar12 (entry tab12 i) :=
  (forall_append (forall_append (gramOChunk_sound GramOrientBatch0.ok0)
    (gramOChunk_sound GramOrientBatch0.ok1))
    (forall_append (gramOChunk_sound GramOrientBatch0.ok2)
    (gramOChunk_sound GramOrientBatch0.ok3)))

def rows1 : List Nat :=
  (GramOrientBatch1.idx0 ++ GramOrientBatch1.idx1)

theorem sound1 : ∀ i ∈ rows1, GramOrientInfeasible gpar12 (entry tab12 i) :=
  (forall_append (gramOChunk_sound GramOrientBatch1.ok0)
    (gramOChunk_sound GramOrientBatch1.ok1))

def rows2 : List Nat :=
  GramOrientBatch2.idx0

theorem sound2 : ∀ i ∈ rows2, GramOrientInfeasible gpar12 (entry tab12 i) :=
  (gramOChunk_sound GramOrientBatch2.ok0)

def rows3 : List Nat :=
  (GramOrientBatch3.idx0 ++ GramOrientBatch3.idx1)

theorem sound3 : ∀ i ∈ rows3, GramOrientInfeasible gpar12 (entry tab12 i) :=
  (forall_append (gramOChunk_sound GramOrientBatch3.ok0)
    (gramOChunk_sound GramOrientBatch3.ok1))

def rows4 : List Nat :=
  (GramOrientBatch4.idx0 ++ GramOrientBatch4.idx1)

theorem sound4 : ∀ i ∈ rows4, GramOrientInfeasible gpar12 (entry tab12 i) :=
  (forall_append (gramOChunk_sound GramOrientBatch4.ok0)
    (gramOChunk_sound GramOrientBatch4.ok1))

end GramOrientRows12

def gramoIdx12 : List Nat :=
  ((GramOrientRows12.rows0 ++ GramOrientRows12.rows1) ++ (GramOrientRows12.rows2 ++ (GramOrientRows12.rows3 ++ GramOrientRows12.rows4)))

theorem gramo12 : ∀ i ∈ gramoIdx12, GramOrientInfeasible gpar12 (entry tab12 i) :=
  (forall_append (forall_append GramOrientRows12.sound0
    GramOrientRows12.sound1)
    (forall_append GramOrientRows12.sound2
    (forall_append GramOrientRows12.sound3
    GramOrientRows12.sound4)))

end LinePackings.Certificates.Map
