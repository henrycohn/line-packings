module

public import LinePackings.Certificates.Map.GramVecSound
public import LinePackings.Certificates.Cases.Order10.GramVectorsBatch0
public import LinePackings.Certificates.Cases.Order10.GramVectorsBatch1
public import LinePackings.Certificates.Cases.Order10.GramVectorsBatch2
public import LinePackings.Certificates.Cases.Order10.GramVectorsBatch3
public import LinePackings.Certificates.Cases.Order10.GramVectorsBatch4
public import LinePackings.Certificates.Cases.Order10.GramVectorsBatch5
public import LinePackings.Certificates.Cases.Order10.GramVectorsBatch6
public import LinePackings.Certificates.Cases.Order10.GramVectorsBatch7

/-! # Checked GramVectors certificates for 10 lines

-/

@[expose] public section

namespace LinePackings.Certificates.Map
open LinePackings.Census.PackedDisk LinePackings.Certificates.Cases.Order10 LinePackings

namespace GramVectorsRows10

def rows0 : List Nat :=
  ((GramVectorsBatch0.idx0 ++ (GramVectorsBatch0.idx1 ++ GramVectorsBatch0.idx2)) ++ ((GramVectorsBatch0.idx3 ++ GramVectorsBatch0.idx4) ++ (GramVectorsBatch0.idx5 ++ GramVectorsBatch0.idx6)))

theorem sound0 : ∀ i ∈ rows0, GramVecInfeasible gpar10 (entry tab10 i) :=
  (forall_append (forall_append (gramVChunk_sound GramVectorsBatch0.ok0)
    (forall_append (gramVChunk_sound GramVectorsBatch0.ok1)
    (gramVChunk_sound GramVectorsBatch0.ok2)))
    (forall_append (forall_append (gramVChunk_sound GramVectorsBatch0.ok3)
    (gramVChunk_sound GramVectorsBatch0.ok4))
    (forall_append (gramVChunk_sound GramVectorsBatch0.ok5)
    (gramVChunk_sound GramVectorsBatch0.ok6))))

def rows1 : List Nat :=
  (((GramVectorsBatch1.idx0 ++ GramVectorsBatch1.idx1) ++ (GramVectorsBatch1.idx2 ++ GramVectorsBatch1.idx3)) ++ ((GramVectorsBatch1.idx4 ++ GramVectorsBatch1.idx5) ++ (GramVectorsBatch1.idx6 ++ GramVectorsBatch1.idx7)))

theorem sound1 : ∀ i ∈ rows1, GramVecInfeasible gpar10 (entry tab10 i) :=
  (forall_append (forall_append (forall_append (gramVChunk_sound GramVectorsBatch1.ok0)
    (gramVChunk_sound GramVectorsBatch1.ok1))
    (forall_append (gramVChunk_sound GramVectorsBatch1.ok2)
    (gramVChunk_sound GramVectorsBatch1.ok3)))
    (forall_append (forall_append (gramVChunk_sound GramVectorsBatch1.ok4)
    (gramVChunk_sound GramVectorsBatch1.ok5))
    (forall_append (gramVChunk_sound GramVectorsBatch1.ok6)
    (gramVChunk_sound GramVectorsBatch1.ok7))))

def rows2 : List Nat :=
  (((GramVectorsBatch2.idx0 ++ GramVectorsBatch2.idx1) ++ (GramVectorsBatch2.idx2 ++ (GramVectorsBatch2.idx3 ++ GramVectorsBatch2.idx4))) ++ ((GramVectorsBatch2.idx5 ++ GramVectorsBatch2.idx6) ++ (GramVectorsBatch2.idx7 ++ (GramVectorsBatch2.idx8 ++ GramVectorsBatch2.idx9))))

theorem sound2 : ∀ i ∈ rows2, GramVecInfeasible gpar10 (entry tab10 i) :=
  (forall_append (forall_append (forall_append (gramVChunk_sound GramVectorsBatch2.ok0)
    (gramVChunk_sound GramVectorsBatch2.ok1))
    (forall_append (gramVChunk_sound GramVectorsBatch2.ok2)
    (forall_append (gramVChunk_sound GramVectorsBatch2.ok3)
    (gramVChunk_sound GramVectorsBatch2.ok4))))
    (forall_append (forall_append (gramVChunk_sound GramVectorsBatch2.ok5)
    (gramVChunk_sound GramVectorsBatch2.ok6))
    (forall_append (gramVChunk_sound GramVectorsBatch2.ok7)
    (forall_append (gramVChunk_sound GramVectorsBatch2.ok8)
    (gramVChunk_sound GramVectorsBatch2.ok9)))))

def rows3 : List Nat :=
  (((GramVectorsBatch3.idx0 ++ (GramVectorsBatch3.idx1 ++ GramVectorsBatch3.idx2)) ++ ((GramVectorsBatch3.idx3 ++ GramVectorsBatch3.idx4) ++ (GramVectorsBatch3.idx5 ++ GramVectorsBatch3.idx6))) ++ ((GramVectorsBatch3.idx7 ++ (GramVectorsBatch3.idx8 ++ GramVectorsBatch3.idx9)) ++ ((GramVectorsBatch3.idx10 ++ GramVectorsBatch3.idx11) ++ (GramVectorsBatch3.idx12 ++ GramVectorsBatch3.idx13))))

theorem sound3 : ∀ i ∈ rows3, GramVecInfeasible gpar10 (entry tab10 i) :=
  (forall_append (forall_append (forall_append (gramVChunk_sound GramVectorsBatch3.ok0)
    (forall_append (gramVChunk_sound GramVectorsBatch3.ok1)
    (gramVChunk_sound GramVectorsBatch3.ok2)))
    (forall_append (forall_append (gramVChunk_sound GramVectorsBatch3.ok3)
    (gramVChunk_sound GramVectorsBatch3.ok4))
    (forall_append (gramVChunk_sound GramVectorsBatch3.ok5)
    (gramVChunk_sound GramVectorsBatch3.ok6))))
    (forall_append (forall_append (gramVChunk_sound GramVectorsBatch3.ok7)
    (forall_append (gramVChunk_sound GramVectorsBatch3.ok8)
    (gramVChunk_sound GramVectorsBatch3.ok9)))
    (forall_append (forall_append (gramVChunk_sound GramVectorsBatch3.ok10)
    (gramVChunk_sound GramVectorsBatch3.ok11))
    (forall_append (gramVChunk_sound GramVectorsBatch3.ok12)
    (gramVChunk_sound GramVectorsBatch3.ok13)))))

def rows4 : List Nat :=
  (((GramVectorsBatch4.idx0 ++ GramVectorsBatch4.idx1) ++ (GramVectorsBatch4.idx2 ++ (GramVectorsBatch4.idx3 ++ GramVectorsBatch4.idx4))) ++ ((GramVectorsBatch4.idx5 ++ (GramVectorsBatch4.idx6 ++ GramVectorsBatch4.idx7)) ++ (GramVectorsBatch4.idx8 ++ (GramVectorsBatch4.idx9 ++ GramVectorsBatch4.idx10))))

theorem sound4 : ∀ i ∈ rows4, GramVecInfeasible gpar10 (entry tab10 i) :=
  (forall_append (forall_append (forall_append (gramVChunk_sound GramVectorsBatch4.ok0)
    (gramVChunk_sound GramVectorsBatch4.ok1))
    (forall_append (gramVChunk_sound GramVectorsBatch4.ok2)
    (forall_append (gramVChunk_sound GramVectorsBatch4.ok3)
    (gramVChunk_sound GramVectorsBatch4.ok4))))
    (forall_append (forall_append (gramVChunk_sound GramVectorsBatch4.ok5)
    (forall_append (gramVChunk_sound GramVectorsBatch4.ok6)
    (gramVChunk_sound GramVectorsBatch4.ok7)))
    (forall_append (gramVChunk_sound GramVectorsBatch4.ok8)
    (forall_append (gramVChunk_sound GramVectorsBatch4.ok9)
    (gramVChunk_sound GramVectorsBatch4.ok10)))))

def rows5 : List Nat :=
  ((GramVectorsBatch5.idx0 ++ (GramVectorsBatch5.idx1 ++ GramVectorsBatch5.idx2)) ++ (GramVectorsBatch5.idx3 ++ (GramVectorsBatch5.idx4 ++ GramVectorsBatch5.idx5)))

theorem sound5 : ∀ i ∈ rows5, GramVecInfeasible gpar10 (entry tab10 i) :=
  (forall_append (forall_append (gramVChunk_sound GramVectorsBatch5.ok0)
    (forall_append (gramVChunk_sound GramVectorsBatch5.ok1)
    (gramVChunk_sound GramVectorsBatch5.ok2)))
    (forall_append (gramVChunk_sound GramVectorsBatch5.ok3)
    (forall_append (gramVChunk_sound GramVectorsBatch5.ok4)
    (gramVChunk_sound GramVectorsBatch5.ok5))))

def rows6 : List Nat :=
  (((GramVectorsBatch6.idx0 ++ (GramVectorsBatch6.idx1 ++ GramVectorsBatch6.idx2)) ++ (GramVectorsBatch6.idx3 ++ (GramVectorsBatch6.idx4 ++ GramVectorsBatch6.idx5))) ++ ((GramVectorsBatch6.idx6 ++ (GramVectorsBatch6.idx7 ++ GramVectorsBatch6.idx8)) ++ ((GramVectorsBatch6.idx9 ++ GramVectorsBatch6.idx10) ++ (GramVectorsBatch6.idx11 ++ GramVectorsBatch6.idx12))))

theorem sound6 : ∀ i ∈ rows6, GramVecInfeasible gpar10 (entry tab10 i) :=
  (forall_append (forall_append (forall_append (gramVChunk_sound GramVectorsBatch6.ok0)
    (forall_append (gramVChunk_sound GramVectorsBatch6.ok1)
    (gramVChunk_sound GramVectorsBatch6.ok2)))
    (forall_append (gramVChunk_sound GramVectorsBatch6.ok3)
    (forall_append (gramVChunk_sound GramVectorsBatch6.ok4)
    (gramVChunk_sound GramVectorsBatch6.ok5))))
    (forall_append (forall_append (gramVChunk_sound GramVectorsBatch6.ok6)
    (forall_append (gramVChunk_sound GramVectorsBatch6.ok7)
    (gramVChunk_sound GramVectorsBatch6.ok8)))
    (forall_append (forall_append (gramVChunk_sound GramVectorsBatch6.ok9)
    (gramVChunk_sound GramVectorsBatch6.ok10))
    (forall_append (gramVChunk_sound GramVectorsBatch6.ok11)
    (gramVChunk_sound GramVectorsBatch6.ok12)))))

def rows7 : List Nat :=
  (((GramVectorsBatch7.idx0 ++ (GramVectorsBatch7.idx1 ++ GramVectorsBatch7.idx2)) ++ (GramVectorsBatch7.idx3 ++ (GramVectorsBatch7.idx4 ++ GramVectorsBatch7.idx5))) ++ ((GramVectorsBatch7.idx6 ++ (GramVectorsBatch7.idx7 ++ GramVectorsBatch7.idx8)) ++ ((GramVectorsBatch7.idx9 ++ GramVectorsBatch7.idx10) ++ (GramVectorsBatch7.idx11 ++ GramVectorsBatch7.idx12))))

theorem sound7 : ∀ i ∈ rows7, GramVecInfeasible gpar10 (entry tab10 i) :=
  (forall_append (forall_append (forall_append (gramVChunk_sound GramVectorsBatch7.ok0)
    (forall_append (gramVChunk_sound GramVectorsBatch7.ok1)
    (gramVChunk_sound GramVectorsBatch7.ok2)))
    (forall_append (gramVChunk_sound GramVectorsBatch7.ok3)
    (forall_append (gramVChunk_sound GramVectorsBatch7.ok4)
    (gramVChunk_sound GramVectorsBatch7.ok5))))
    (forall_append (forall_append (gramVChunk_sound GramVectorsBatch7.ok6)
    (forall_append (gramVChunk_sound GramVectorsBatch7.ok7)
    (gramVChunk_sound GramVectorsBatch7.ok8)))
    (forall_append (forall_append (gramVChunk_sound GramVectorsBatch7.ok9)
    (gramVChunk_sound GramVectorsBatch7.ok10))
    (forall_append (gramVChunk_sound GramVectorsBatch7.ok11)
    (gramVChunk_sound GramVectorsBatch7.ok12)))))

end GramVectorsRows10

def gramvIdx10 : List Nat :=
  (((GramVectorsRows10.rows0 ++ GramVectorsRows10.rows1) ++ (GramVectorsRows10.rows2 ++ GramVectorsRows10.rows3)) ++ ((GramVectorsRows10.rows4 ++ GramVectorsRows10.rows5) ++ (GramVectorsRows10.rows6 ++ GramVectorsRows10.rows7)))

theorem gramv10 : ∀ i ∈ gramvIdx10, GramVecInfeasible gpar10 (entry tab10 i) :=
  (forall_append (forall_append (forall_append GramVectorsRows10.sound0
    GramVectorsRows10.sound1)
    (forall_append GramVectorsRows10.sound2
    GramVectorsRows10.sound3))
    (forall_append (forall_append GramVectorsRows10.sound4
    GramVectorsRows10.sound5)
    (forall_append GramVectorsRows10.sound6
    GramVectorsRows10.sound7)))

end LinePackings.Certificates.Map
