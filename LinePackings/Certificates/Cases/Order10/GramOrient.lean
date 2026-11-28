module

public import LinePackings.Certificates.Map.GramVecSound
public import LinePackings.Certificates.Cases.Order10.GramOrientBatch0
public import LinePackings.Certificates.Cases.Order10.GramOrientBatch1
public import LinePackings.Certificates.Cases.Order10.GramOrientBatch2
public import LinePackings.Certificates.Cases.Order10.GramOrientBatch3
public import LinePackings.Certificates.Cases.Order10.GramOrientBatch4

/-! # Checked GramOrient certificates for 10 lines

-/

@[expose] public section

namespace LinePackings.Certificates.Map
open LinePackings.Census.PackedDisk LinePackings.Certificates.Cases.Order10 LinePackings

namespace GramOrientRows10

def rows0 : List Nat :=
  (((GramOrientBatch0.idx0 ++ GramOrientBatch0.idx1) ++ (GramOrientBatch0.idx2 ++ GramOrientBatch0.idx3)) ++ ((GramOrientBatch0.idx4 ++ GramOrientBatch0.idx5) ++ (GramOrientBatch0.idx6 ++ (GramOrientBatch0.idx7 ++ GramOrientBatch0.idx8))))

theorem sound0 : ∀ i ∈ rows0, GramOrientInfeasible gpar10 (entry tab10 i) :=
  (forall_append (forall_append (forall_append (gramOChunk_sound GramOrientBatch0.ok0)
    (gramOChunk_sound GramOrientBatch0.ok1))
    (forall_append (gramOChunk_sound GramOrientBatch0.ok2)
    (gramOChunk_sound GramOrientBatch0.ok3)))
    (forall_append (forall_append (gramOChunk_sound GramOrientBatch0.ok4)
    (gramOChunk_sound GramOrientBatch0.ok5))
    (forall_append (gramOChunk_sound GramOrientBatch0.ok6)
    (forall_append (gramOChunk_sound GramOrientBatch0.ok7)
    (gramOChunk_sound GramOrientBatch0.ok8)))))

def rows1 : List Nat :=
  (((GramOrientBatch1.idx0 ++ (GramOrientBatch1.idx1 ++ GramOrientBatch1.idx2)) ++ (GramOrientBatch1.idx3 ++ (GramOrientBatch1.idx4 ++ GramOrientBatch1.idx5))) ++ ((GramOrientBatch1.idx6 ++ (GramOrientBatch1.idx7 ++ GramOrientBatch1.idx8)) ++ (GramOrientBatch1.idx9 ++ (GramOrientBatch1.idx10 ++ GramOrientBatch1.idx11))))

theorem sound1 : ∀ i ∈ rows1, GramOrientInfeasible gpar10 (entry tab10 i) :=
  (forall_append (forall_append (forall_append (gramOChunk_sound GramOrientBatch1.ok0)
    (forall_append (gramOChunk_sound GramOrientBatch1.ok1)
    (gramOChunk_sound GramOrientBatch1.ok2)))
    (forall_append (gramOChunk_sound GramOrientBatch1.ok3)
    (forall_append (gramOChunk_sound GramOrientBatch1.ok4)
    (gramOChunk_sound GramOrientBatch1.ok5))))
    (forall_append (forall_append (gramOChunk_sound GramOrientBatch1.ok6)
    (forall_append (gramOChunk_sound GramOrientBatch1.ok7)
    (gramOChunk_sound GramOrientBatch1.ok8)))
    (forall_append (gramOChunk_sound GramOrientBatch1.ok9)
    (forall_append (gramOChunk_sound GramOrientBatch1.ok10)
    (gramOChunk_sound GramOrientBatch1.ok11)))))

def rows2 : List Nat :=
  (((GramOrientBatch2.idx0 ++ GramOrientBatch2.idx1) ++ (GramOrientBatch2.idx2 ++ GramOrientBatch2.idx3)) ++ ((GramOrientBatch2.idx4 ++ GramOrientBatch2.idx5) ++ (GramOrientBatch2.idx6 ++ (GramOrientBatch2.idx7 ++ GramOrientBatch2.idx8))))

theorem sound2 : ∀ i ∈ rows2, GramOrientInfeasible gpar10 (entry tab10 i) :=
  (forall_append (forall_append (forall_append (gramOChunk_sound GramOrientBatch2.ok0)
    (gramOChunk_sound GramOrientBatch2.ok1))
    (forall_append (gramOChunk_sound GramOrientBatch2.ok2)
    (gramOChunk_sound GramOrientBatch2.ok3)))
    (forall_append (forall_append (gramOChunk_sound GramOrientBatch2.ok4)
    (gramOChunk_sound GramOrientBatch2.ok5))
    (forall_append (gramOChunk_sound GramOrientBatch2.ok6)
    (forall_append (gramOChunk_sound GramOrientBatch2.ok7)
    (gramOChunk_sound GramOrientBatch2.ok8)))))

def rows3 : List Nat :=
  ((((GramOrientBatch3.idx0 ++ GramOrientBatch3.idx1) ++ (GramOrientBatch3.idx2 ++ GramOrientBatch3.idx3)) ++ ((GramOrientBatch3.idx4 ++ GramOrientBatch3.idx5) ++ (GramOrientBatch3.idx6 ++ (GramOrientBatch3.idx7 ++ GramOrientBatch3.idx8)))) ++ (((GramOrientBatch3.idx9 ++ GramOrientBatch3.idx10) ++ (GramOrientBatch3.idx11 ++ GramOrientBatch3.idx12)) ++ ((GramOrientBatch3.idx13 ++ GramOrientBatch3.idx14) ++ (GramOrientBatch3.idx15 ++ (GramOrientBatch3.idx16 ++ GramOrientBatch3.idx17)))))

theorem sound3 : ∀ i ∈ rows3, GramOrientInfeasible gpar10 (entry tab10 i) :=
  (forall_append (forall_append (forall_append (forall_append (gramOChunk_sound GramOrientBatch3.ok0)
    (gramOChunk_sound GramOrientBatch3.ok1))
    (forall_append (gramOChunk_sound GramOrientBatch3.ok2)
    (gramOChunk_sound GramOrientBatch3.ok3)))
    (forall_append (forall_append (gramOChunk_sound GramOrientBatch3.ok4)
    (gramOChunk_sound GramOrientBatch3.ok5))
    (forall_append (gramOChunk_sound GramOrientBatch3.ok6)
    (forall_append (gramOChunk_sound GramOrientBatch3.ok7)
    (gramOChunk_sound GramOrientBatch3.ok8)))))
    (forall_append (forall_append (forall_append (gramOChunk_sound GramOrientBatch3.ok9)
    (gramOChunk_sound GramOrientBatch3.ok10))
    (forall_append (gramOChunk_sound GramOrientBatch3.ok11)
    (gramOChunk_sound GramOrientBatch3.ok12)))
    (forall_append (forall_append (gramOChunk_sound GramOrientBatch3.ok13)
    (gramOChunk_sound GramOrientBatch3.ok14))
    (forall_append (gramOChunk_sound GramOrientBatch3.ok15)
    (forall_append (gramOChunk_sound GramOrientBatch3.ok16)
    (gramOChunk_sound GramOrientBatch3.ok17))))))

def rows4 : List Nat :=
  ((GramOrientBatch4.idx0 ++ (GramOrientBatch4.idx1 ++ GramOrientBatch4.idx2)) ++ ((GramOrientBatch4.idx3 ++ GramOrientBatch4.idx4) ++ (GramOrientBatch4.idx5 ++ GramOrientBatch4.idx6)))

theorem sound4 : ∀ i ∈ rows4, GramOrientInfeasible gpar10 (entry tab10 i) :=
  (forall_append (forall_append (gramOChunk_sound GramOrientBatch4.ok0)
    (forall_append (gramOChunk_sound GramOrientBatch4.ok1)
    (gramOChunk_sound GramOrientBatch4.ok2)))
    (forall_append (forall_append (gramOChunk_sound GramOrientBatch4.ok3)
    (gramOChunk_sound GramOrientBatch4.ok4))
    (forall_append (gramOChunk_sound GramOrientBatch4.ok5)
    (gramOChunk_sound GramOrientBatch4.ok6))))

end GramOrientRows10

def gramoIdx10 : List Nat :=
  ((GramOrientRows10.rows0 ++ GramOrientRows10.rows1) ++ (GramOrientRows10.rows2 ++ (GramOrientRows10.rows3 ++ GramOrientRows10.rows4)))

theorem gramo10 : ∀ i ∈ gramoIdx10, GramOrientInfeasible gpar10 (entry tab10 i) :=
  (forall_append (forall_append GramOrientRows10.sound0
    GramOrientRows10.sound1)
    (forall_append GramOrientRows10.sound2
    (forall_append GramOrientRows10.sound3
    GramOrientRows10.sound4)))

end LinePackings.Certificates.Map
