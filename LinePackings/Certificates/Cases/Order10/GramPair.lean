module

public import LinePackings.Certificates.Map.GramPairSound
public import LinePackings.Certificates.Cases.Order10.GramPairBatch0
public import LinePackings.Certificates.Cases.Order10.GramPairBatch1
public import LinePackings.Certificates.Cases.Order10.GramPairBatch2
public import LinePackings.Certificates.Cases.Order10.GramPairBatch3
public import LinePackings.Certificates.Cases.Order10.GramPairBatch4
public import LinePackings.Certificates.Cases.Order10.GramPairBatch5

/-! # Checked GramPair certificates for 10 lines

-/

@[expose] public section

namespace LinePackings.Certificates.Map
open LinePackings.Census.PackedDisk LinePackings.Certificates.Cases.Order10 LinePackings

namespace GramPairRows10

def rows0 : List Nat :=
  (GramPairBatch0.idx0 ++ GramPairBatch0.idx1)

theorem sound0 : ∀ i ∈ rows0, GramOrientInfeasible gpar10 (entry tab10 i) :=
  (forall_append (gramPChunk_sound GramPairBatch0.ok0)
    (gramPChunk_sound GramPairBatch0.ok1))

def rows1 : List Nat :=
  GramPairBatch1.idx0

theorem sound1 : ∀ i ∈ rows1, GramOrientInfeasible gpar10 (entry tab10 i) :=
  (gramPChunk_sound GramPairBatch1.ok0)

def rows2 : List Nat :=
  GramPairBatch2.idx0

theorem sound2 : ∀ i ∈ rows2, GramOrientInfeasible gpar10 (entry tab10 i) :=
  (gramPChunk_sound GramPairBatch2.ok0)

def rows3 : List Nat :=
  GramPairBatch3.idx0

theorem sound3 : ∀ i ∈ rows3, GramOrientInfeasible gpar10 (entry tab10 i) :=
  (gramPChunk_sound GramPairBatch3.ok0)

def rows4 : List Nat :=
  GramPairBatch4.idx0

theorem sound4 : ∀ i ∈ rows4, GramOrientInfeasible gpar10 (entry tab10 i) :=
  (gramPChunk_sound GramPairBatch4.ok0)

def rows5 : List Nat :=
  GramPairBatch5.idx0

theorem sound5 : ∀ i ∈ rows5, GramOrientInfeasible gpar10 (entry tab10 i) :=
  (gramPChunk_sound GramPairBatch5.ok0)

end GramPairRows10

def grampIdx10 : List Nat :=
  ((GramPairRows10.rows0 ++ (GramPairRows10.rows1 ++ GramPairRows10.rows2)) ++ (GramPairRows10.rows3 ++ (GramPairRows10.rows4 ++ GramPairRows10.rows5)))

theorem gramp10 : ∀ i ∈ grampIdx10, GramOrientInfeasible gpar10 (entry tab10 i) :=
  (forall_append (forall_append GramPairRows10.sound0
    (forall_append GramPairRows10.sound1
    GramPairRows10.sound2))
    (forall_append GramPairRows10.sound3
    (forall_append GramPairRows10.sound4
    GramPairRows10.sound5)))

end LinePackings.Certificates.Map
