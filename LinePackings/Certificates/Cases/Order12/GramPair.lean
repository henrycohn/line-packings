module

public import LinePackings.Certificates.Map.GramPairSound
public import LinePackings.Certificates.Cases.Order12.GramPairBatch0
public import LinePackings.Certificates.Cases.Order12.GramPairBatch1
public import LinePackings.Certificates.Cases.Order12.GramPairBatch2
public import LinePackings.Certificates.Cases.Order12.GramPairBatch3
public import LinePackings.Certificates.Cases.Order12.GramPairBatch4
public import LinePackings.Certificates.Cases.Order12.GramPairBatch5
public import LinePackings.Certificates.Cases.Order12.GramPairBatch6
public import LinePackings.Certificates.Cases.Order12.GramPairBatch7
public import LinePackings.Certificates.Cases.Order12.GramPairBatch8
public import LinePackings.Certificates.Cases.Order12.GramPairBatch9
public import LinePackings.Certificates.Cases.Order12.GramPairBatch10
public import LinePackings.Certificates.Cases.Order12.GramPairBatch11
public import LinePackings.Certificates.Cases.Order12.GramPairBatch12

/-! # Checked GramPair certificates for 12 lines

-/

@[expose] public section

namespace LinePackings.Certificates.Map
open LinePackings.Census.PackedDisk LinePackings.Certificates.Cases.Order12 LinePackings

namespace GramPairRows12

def rows0 : List Nat :=
  (GramPairBatch0.idx0 ++ GramPairBatch0.idx1)

theorem sound0 : ∀ i ∈ rows0, GramOrientInfeasible gpar12 (entry tab12 i) :=
  (forall_append (gramPChunk_sound GramPairBatch0.ok0)
    (gramPChunk_sound GramPairBatch0.ok1))

def rows1 : List Nat :=
  GramPairBatch1.idx0

theorem sound1 : ∀ i ∈ rows1, GramOrientInfeasible gpar12 (entry tab12 i) :=
  (gramPChunk_sound GramPairBatch1.ok0)

def rows2 : List Nat :=
  GramPairBatch2.idx0

theorem sound2 : ∀ i ∈ rows2, GramOrientInfeasible gpar12 (entry tab12 i) :=
  (gramPChunk_sound GramPairBatch2.ok0)

def rows3 : List Nat :=
  GramPairBatch3.idx0

theorem sound3 : ∀ i ∈ rows3, GramOrientInfeasible gpar12 (entry tab12 i) :=
  (gramPChunk_sound GramPairBatch3.ok0)

def rows4 : List Nat :=
  GramPairBatch4.idx0

theorem sound4 : ∀ i ∈ rows4, GramOrientInfeasible gpar12 (entry tab12 i) :=
  (gramPChunk_sound GramPairBatch4.ok0)

def rows5 : List Nat :=
  GramPairBatch5.idx0

theorem sound5 : ∀ i ∈ rows5, GramOrientInfeasible gpar12 (entry tab12 i) :=
  (gramPChunk_sound GramPairBatch5.ok0)

def rows6 : List Nat :=
  GramPairBatch6.idx0

theorem sound6 : ∀ i ∈ rows6, GramOrientInfeasible gpar12 (entry tab12 i) :=
  (gramPChunk_sound GramPairBatch6.ok0)

def rows7 : List Nat :=
  GramPairBatch7.idx0

theorem sound7 : ∀ i ∈ rows7, GramOrientInfeasible gpar12 (entry tab12 i) :=
  (gramPChunk_sound GramPairBatch7.ok0)

def rows8 : List Nat :=
  GramPairBatch8.idx0

theorem sound8 : ∀ i ∈ rows8, GramOrientInfeasible gpar12 (entry tab12 i) :=
  (gramPChunk_sound GramPairBatch8.ok0)

def rows9 : List Nat :=
  GramPairBatch9.idx0

theorem sound9 : ∀ i ∈ rows9, GramOrientInfeasible gpar12 (entry tab12 i) :=
  (gramPChunk_sound GramPairBatch9.ok0)

def rows10 : List Nat :=
  GramPairBatch10.idx0

theorem sound10 : ∀ i ∈ rows10, GramOrientInfeasible gpar12 (entry tab12 i) :=
  (gramPChunk_sound GramPairBatch10.ok0)

def rows11 : List Nat :=
  GramPairBatch11.idx0

theorem sound11 : ∀ i ∈ rows11, GramOrientInfeasible gpar12 (entry tab12 i) :=
  (gramPChunk_sound GramPairBatch11.ok0)

def rows12 : List Nat :=
  GramPairBatch12.idx0

theorem sound12 : ∀ i ∈ rows12, GramOrientInfeasible gpar12 (entry tab12 i) :=
  (gramPChunk_sound GramPairBatch12.ok0)

end GramPairRows12

def grampIdx12 : List Nat :=
  (((GramPairRows12.rows0 ++ (GramPairRows12.rows1 ++ GramPairRows12.rows2)) ++ (GramPairRows12.rows3 ++ (GramPairRows12.rows4 ++ GramPairRows12.rows5))) ++ ((GramPairRows12.rows6 ++ (GramPairRows12.rows7 ++ GramPairRows12.rows8)) ++ ((GramPairRows12.rows9 ++ GramPairRows12.rows10) ++ (GramPairRows12.rows11 ++ GramPairRows12.rows12))))

theorem gramp12 : ∀ i ∈ grampIdx12, GramOrientInfeasible gpar12 (entry tab12 i) :=
  (forall_append (forall_append (forall_append GramPairRows12.sound0
    (forall_append GramPairRows12.sound1
    GramPairRows12.sound2))
    (forall_append GramPairRows12.sound3
    (forall_append GramPairRows12.sound4
    GramPairRows12.sound5)))
    (forall_append (forall_append GramPairRows12.sound6
    (forall_append GramPairRows12.sound7
    GramPairRows12.sound8))
    (forall_append (forall_append GramPairRows12.sound9
    GramPairRows12.sound10)
    (forall_append GramPairRows12.sound11
    GramPairRows12.sound12))))

end LinePackings.Certificates.Map
