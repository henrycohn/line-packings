module

public import LinePackings.Certificates.Map.AngleSound
public import LinePackings.Certificates.Cases.Order12.AnglesBatch0
public import LinePackings.Certificates.Cases.Order12.AnglesBatch1
public import LinePackings.Certificates.Cases.Order12.AnglesBatch2
public import LinePackings.Certificates.Cases.Order12.AnglesBatch3
public import LinePackings.Certificates.Cases.Order12.AnglesBatch4
public import LinePackings.Certificates.Cases.Order12.AnglesBatch5
public import LinePackings.Certificates.Cases.Order12.AnglesBatch6
public import LinePackings.Certificates.Cases.Order12.AnglesBatch7
public import LinePackings.Certificates.Cases.Order12.AnglesBatch8
public import LinePackings.Certificates.Cases.Order12.AnglesBatch9
public import LinePackings.Certificates.Cases.Order12.AnglesBatch10
public import LinePackings.Certificates.Cases.Order12.AnglesBatch11
public import LinePackings.Certificates.Cases.Order12.AnglesBatch12
public import LinePackings.Certificates.Cases.Order12.AnglesBatch13
public import LinePackings.Certificates.Cases.Order12.AnglesBatch14
public import LinePackings.Certificates.Cases.Order12.AnglesBatch15
public import LinePackings.Certificates.Cases.Order12.AnglesBatch16
public import LinePackings.Certificates.Cases.Order12.AnglesBatch17
public import LinePackings.Certificates.Cases.Order12.AnglesBatch18
public import LinePackings.Certificates.Cases.Order12.AnglesBatch19
public import LinePackings.Certificates.Cases.Order12.AnglesBatch20

/-! # Checked Angles certificates for 12 lines

-/

@[expose] public section

namespace LinePackings.Certificates.Map
open LinePackings.Census.PackedDisk LinePackings.Certificates.Cases.Order12 LinePackings

namespace AnglesRows12

def rows0 : List Nat :=
  (((AnglesBatch0.idx0 ++ (AnglesBatch0.idx1 ++ AnglesBatch0.idx2)) ++ ((AnglesBatch0.idx3 ++ AnglesBatch0.idx4) ++ (AnglesBatch0.idx5 ++ AnglesBatch0.idx6))) ++ (((AnglesBatch0.idx7 ++ AnglesBatch0.idx8) ++ (AnglesBatch0.idx9 ++ AnglesBatch0.idx10)) ++ ((AnglesBatch0.idx11 ++ AnglesBatch0.idx12) ++ (AnglesBatch0.idx13 ++ AnglesBatch0.idx14))))

theorem sound0 : ∀ i ∈ rows0, Infeasible par12 (entry tab12 i) :=
  (forall_append (forall_append (forall_append (angleChunk_sound AnglesBatch0.ok0)
    (forall_append (angleChunk_sound AnglesBatch0.ok1)
    (angleChunk_sound AnglesBatch0.ok2)))
    (forall_append (forall_append (angleChunk_sound AnglesBatch0.ok3)
    (angleChunk_sound AnglesBatch0.ok4))
    (forall_append (angleChunk_sound AnglesBatch0.ok5)
    (angleChunk_sound AnglesBatch0.ok6))))
    (forall_append (forall_append (forall_append (angleChunk_sound AnglesBatch0.ok7)
    (angleChunk_sound AnglesBatch0.ok8))
    (forall_append (angleChunk_sound AnglesBatch0.ok9)
    (angleChunk_sound AnglesBatch0.ok10)))
    (forall_append (forall_append (angleChunk_sound AnglesBatch0.ok11)
    (angleChunk_sound AnglesBatch0.ok12))
    (forall_append (angleChunk_sound AnglesBatch0.ok13)
    (angleChunk_sound AnglesBatch0.ok14)))))

def rows1 : List Nat :=
  (((AnglesBatch1.idx0 ++ (AnglesBatch1.idx1 ++ AnglesBatch1.idx2)) ++ ((AnglesBatch1.idx3 ++ AnglesBatch1.idx4) ++ (AnglesBatch1.idx5 ++ AnglesBatch1.idx6))) ++ (((AnglesBatch1.idx7 ++ AnglesBatch1.idx8) ++ (AnglesBatch1.idx9 ++ AnglesBatch1.idx10)) ++ ((AnglesBatch1.idx11 ++ AnglesBatch1.idx12) ++ (AnglesBatch1.idx13 ++ AnglesBatch1.idx14))))

theorem sound1 : ∀ i ∈ rows1, Infeasible par12 (entry tab12 i) :=
  (forall_append (forall_append (forall_append (angleChunk_sound AnglesBatch1.ok0)
    (forall_append (angleChunk_sound AnglesBatch1.ok1)
    (angleChunk_sound AnglesBatch1.ok2)))
    (forall_append (forall_append (angleChunk_sound AnglesBatch1.ok3)
    (angleChunk_sound AnglesBatch1.ok4))
    (forall_append (angleChunk_sound AnglesBatch1.ok5)
    (angleChunk_sound AnglesBatch1.ok6))))
    (forall_append (forall_append (forall_append (angleChunk_sound AnglesBatch1.ok7)
    (angleChunk_sound AnglesBatch1.ok8))
    (forall_append (angleChunk_sound AnglesBatch1.ok9)
    (angleChunk_sound AnglesBatch1.ok10)))
    (forall_append (forall_append (angleChunk_sound AnglesBatch1.ok11)
    (angleChunk_sound AnglesBatch1.ok12))
    (forall_append (angleChunk_sound AnglesBatch1.ok13)
    (angleChunk_sound AnglesBatch1.ok14)))))

def rows2 : List Nat :=
  (((AnglesBatch2.idx0 ++ (AnglesBatch2.idx1 ++ AnglesBatch2.idx2)) ++ ((AnglesBatch2.idx3 ++ AnglesBatch2.idx4) ++ (AnglesBatch2.idx5 ++ AnglesBatch2.idx6))) ++ (((AnglesBatch2.idx7 ++ AnglesBatch2.idx8) ++ (AnglesBatch2.idx9 ++ AnglesBatch2.idx10)) ++ ((AnglesBatch2.idx11 ++ AnglesBatch2.idx12) ++ (AnglesBatch2.idx13 ++ AnglesBatch2.idx14))))

theorem sound2 : ∀ i ∈ rows2, Infeasible par12 (entry tab12 i) :=
  (forall_append (forall_append (forall_append (angleChunk_sound AnglesBatch2.ok0)
    (forall_append (angleChunk_sound AnglesBatch2.ok1)
    (angleChunk_sound AnglesBatch2.ok2)))
    (forall_append (forall_append (angleChunk_sound AnglesBatch2.ok3)
    (angleChunk_sound AnglesBatch2.ok4))
    (forall_append (angleChunk_sound AnglesBatch2.ok5)
    (angleChunk_sound AnglesBatch2.ok6))))
    (forall_append (forall_append (forall_append (angleChunk_sound AnglesBatch2.ok7)
    (angleChunk_sound AnglesBatch2.ok8))
    (forall_append (angleChunk_sound AnglesBatch2.ok9)
    (angleChunk_sound AnglesBatch2.ok10)))
    (forall_append (forall_append (angleChunk_sound AnglesBatch2.ok11)
    (angleChunk_sound AnglesBatch2.ok12))
    (forall_append (angleChunk_sound AnglesBatch2.ok13)
    (angleChunk_sound AnglesBatch2.ok14)))))

def rows3 : List Nat :=
  (((AnglesBatch3.idx0 ++ (AnglesBatch3.idx1 ++ AnglesBatch3.idx2)) ++ ((AnglesBatch3.idx3 ++ AnglesBatch3.idx4) ++ (AnglesBatch3.idx5 ++ AnglesBatch3.idx6))) ++ (((AnglesBatch3.idx7 ++ AnglesBatch3.idx8) ++ (AnglesBatch3.idx9 ++ AnglesBatch3.idx10)) ++ ((AnglesBatch3.idx11 ++ AnglesBatch3.idx12) ++ (AnglesBatch3.idx13 ++ AnglesBatch3.idx14))))

theorem sound3 : ∀ i ∈ rows3, Infeasible par12 (entry tab12 i) :=
  (forall_append (forall_append (forall_append (angleChunk_sound AnglesBatch3.ok0)
    (forall_append (angleChunk_sound AnglesBatch3.ok1)
    (angleChunk_sound AnglesBatch3.ok2)))
    (forall_append (forall_append (angleChunk_sound AnglesBatch3.ok3)
    (angleChunk_sound AnglesBatch3.ok4))
    (forall_append (angleChunk_sound AnglesBatch3.ok5)
    (angleChunk_sound AnglesBatch3.ok6))))
    (forall_append (forall_append (forall_append (angleChunk_sound AnglesBatch3.ok7)
    (angleChunk_sound AnglesBatch3.ok8))
    (forall_append (angleChunk_sound AnglesBatch3.ok9)
    (angleChunk_sound AnglesBatch3.ok10)))
    (forall_append (forall_append (angleChunk_sound AnglesBatch3.ok11)
    (angleChunk_sound AnglesBatch3.ok12))
    (forall_append (angleChunk_sound AnglesBatch3.ok13)
    (angleChunk_sound AnglesBatch3.ok14)))))

def rows4 : List Nat :=
  (((AnglesBatch4.idx0 ++ (AnglesBatch4.idx1 ++ AnglesBatch4.idx2)) ++ ((AnglesBatch4.idx3 ++ AnglesBatch4.idx4) ++ (AnglesBatch4.idx5 ++ AnglesBatch4.idx6))) ++ (((AnglesBatch4.idx7 ++ AnglesBatch4.idx8) ++ (AnglesBatch4.idx9 ++ AnglesBatch4.idx10)) ++ ((AnglesBatch4.idx11 ++ AnglesBatch4.idx12) ++ (AnglesBatch4.idx13 ++ AnglesBatch4.idx14))))

theorem sound4 : ∀ i ∈ rows4, Infeasible par12 (entry tab12 i) :=
  (forall_append (forall_append (forall_append (angleChunk_sound AnglesBatch4.ok0)
    (forall_append (angleChunk_sound AnglesBatch4.ok1)
    (angleChunk_sound AnglesBatch4.ok2)))
    (forall_append (forall_append (angleChunk_sound AnglesBatch4.ok3)
    (angleChunk_sound AnglesBatch4.ok4))
    (forall_append (angleChunk_sound AnglesBatch4.ok5)
    (angleChunk_sound AnglesBatch4.ok6))))
    (forall_append (forall_append (forall_append (angleChunk_sound AnglesBatch4.ok7)
    (angleChunk_sound AnglesBatch4.ok8))
    (forall_append (angleChunk_sound AnglesBatch4.ok9)
    (angleChunk_sound AnglesBatch4.ok10)))
    (forall_append (forall_append (angleChunk_sound AnglesBatch4.ok11)
    (angleChunk_sound AnglesBatch4.ok12))
    (forall_append (angleChunk_sound AnglesBatch4.ok13)
    (angleChunk_sound AnglesBatch4.ok14)))))

def rows5 : List Nat :=
  (((AnglesBatch5.idx0 ++ (AnglesBatch5.idx1 ++ AnglesBatch5.idx2)) ++ ((AnglesBatch5.idx3 ++ AnglesBatch5.idx4) ++ (AnglesBatch5.idx5 ++ AnglesBatch5.idx6))) ++ (((AnglesBatch5.idx7 ++ AnglesBatch5.idx8) ++ (AnglesBatch5.idx9 ++ AnglesBatch5.idx10)) ++ ((AnglesBatch5.idx11 ++ AnglesBatch5.idx12) ++ (AnglesBatch5.idx13 ++ AnglesBatch5.idx14))))

theorem sound5 : ∀ i ∈ rows5, Infeasible par12 (entry tab12 i) :=
  (forall_append (forall_append (forall_append (angleChunk_sound AnglesBatch5.ok0)
    (forall_append (angleChunk_sound AnglesBatch5.ok1)
    (angleChunk_sound AnglesBatch5.ok2)))
    (forall_append (forall_append (angleChunk_sound AnglesBatch5.ok3)
    (angleChunk_sound AnglesBatch5.ok4))
    (forall_append (angleChunk_sound AnglesBatch5.ok5)
    (angleChunk_sound AnglesBatch5.ok6))))
    (forall_append (forall_append (forall_append (angleChunk_sound AnglesBatch5.ok7)
    (angleChunk_sound AnglesBatch5.ok8))
    (forall_append (angleChunk_sound AnglesBatch5.ok9)
    (angleChunk_sound AnglesBatch5.ok10)))
    (forall_append (forall_append (angleChunk_sound AnglesBatch5.ok11)
    (angleChunk_sound AnglesBatch5.ok12))
    (forall_append (angleChunk_sound AnglesBatch5.ok13)
    (angleChunk_sound AnglesBatch5.ok14)))))

def rows6 : List Nat :=
  (((AnglesBatch6.idx0 ++ (AnglesBatch6.idx1 ++ AnglesBatch6.idx2)) ++ ((AnglesBatch6.idx3 ++ AnglesBatch6.idx4) ++ (AnglesBatch6.idx5 ++ AnglesBatch6.idx6))) ++ (((AnglesBatch6.idx7 ++ AnglesBatch6.idx8) ++ (AnglesBatch6.idx9 ++ AnglesBatch6.idx10)) ++ ((AnglesBatch6.idx11 ++ AnglesBatch6.idx12) ++ (AnglesBatch6.idx13 ++ AnglesBatch6.idx14))))

theorem sound6 : ∀ i ∈ rows6, Infeasible par12 (entry tab12 i) :=
  (forall_append (forall_append (forall_append (angleChunk_sound AnglesBatch6.ok0)
    (forall_append (angleChunk_sound AnglesBatch6.ok1)
    (angleChunk_sound AnglesBatch6.ok2)))
    (forall_append (forall_append (angleChunk_sound AnglesBatch6.ok3)
    (angleChunk_sound AnglesBatch6.ok4))
    (forall_append (angleChunk_sound AnglesBatch6.ok5)
    (angleChunk_sound AnglesBatch6.ok6))))
    (forall_append (forall_append (forall_append (angleChunk_sound AnglesBatch6.ok7)
    (angleChunk_sound AnglesBatch6.ok8))
    (forall_append (angleChunk_sound AnglesBatch6.ok9)
    (angleChunk_sound AnglesBatch6.ok10)))
    (forall_append (forall_append (angleChunk_sound AnglesBatch6.ok11)
    (angleChunk_sound AnglesBatch6.ok12))
    (forall_append (angleChunk_sound AnglesBatch6.ok13)
    (angleChunk_sound AnglesBatch6.ok14)))))

def rows7 : List Nat :=
  (((AnglesBatch7.idx0 ++ (AnglesBatch7.idx1 ++ AnglesBatch7.idx2)) ++ ((AnglesBatch7.idx3 ++ AnglesBatch7.idx4) ++ (AnglesBatch7.idx5 ++ AnglesBatch7.idx6))) ++ (((AnglesBatch7.idx7 ++ AnglesBatch7.idx8) ++ (AnglesBatch7.idx9 ++ AnglesBatch7.idx10)) ++ ((AnglesBatch7.idx11 ++ AnglesBatch7.idx12) ++ (AnglesBatch7.idx13 ++ AnglesBatch7.idx14))))

theorem sound7 : ∀ i ∈ rows7, Infeasible par12 (entry tab12 i) :=
  (forall_append (forall_append (forall_append (angleChunk_sound AnglesBatch7.ok0)
    (forall_append (angleChunk_sound AnglesBatch7.ok1)
    (angleChunk_sound AnglesBatch7.ok2)))
    (forall_append (forall_append (angleChunk_sound AnglesBatch7.ok3)
    (angleChunk_sound AnglesBatch7.ok4))
    (forall_append (angleChunk_sound AnglesBatch7.ok5)
    (angleChunk_sound AnglesBatch7.ok6))))
    (forall_append (forall_append (forall_append (angleChunk_sound AnglesBatch7.ok7)
    (angleChunk_sound AnglesBatch7.ok8))
    (forall_append (angleChunk_sound AnglesBatch7.ok9)
    (angleChunk_sound AnglesBatch7.ok10)))
    (forall_append (forall_append (angleChunk_sound AnglesBatch7.ok11)
    (angleChunk_sound AnglesBatch7.ok12))
    (forall_append (angleChunk_sound AnglesBatch7.ok13)
    (angleChunk_sound AnglesBatch7.ok14)))))

def rows8 : List Nat :=
  (((AnglesBatch8.idx0 ++ (AnglesBatch8.idx1 ++ AnglesBatch8.idx2)) ++ ((AnglesBatch8.idx3 ++ AnglesBatch8.idx4) ++ (AnglesBatch8.idx5 ++ AnglesBatch8.idx6))) ++ (((AnglesBatch8.idx7 ++ AnglesBatch8.idx8) ++ (AnglesBatch8.idx9 ++ AnglesBatch8.idx10)) ++ ((AnglesBatch8.idx11 ++ AnglesBatch8.idx12) ++ (AnglesBatch8.idx13 ++ AnglesBatch8.idx14))))

theorem sound8 : ∀ i ∈ rows8, Infeasible par12 (entry tab12 i) :=
  (forall_append (forall_append (forall_append (angleChunk_sound AnglesBatch8.ok0)
    (forall_append (angleChunk_sound AnglesBatch8.ok1)
    (angleChunk_sound AnglesBatch8.ok2)))
    (forall_append (forall_append (angleChunk_sound AnglesBatch8.ok3)
    (angleChunk_sound AnglesBatch8.ok4))
    (forall_append (angleChunk_sound AnglesBatch8.ok5)
    (angleChunk_sound AnglesBatch8.ok6))))
    (forall_append (forall_append (forall_append (angleChunk_sound AnglesBatch8.ok7)
    (angleChunk_sound AnglesBatch8.ok8))
    (forall_append (angleChunk_sound AnglesBatch8.ok9)
    (angleChunk_sound AnglesBatch8.ok10)))
    (forall_append (forall_append (angleChunk_sound AnglesBatch8.ok11)
    (angleChunk_sound AnglesBatch8.ok12))
    (forall_append (angleChunk_sound AnglesBatch8.ok13)
    (angleChunk_sound AnglesBatch8.ok14)))))

def rows9 : List Nat :=
  (((AnglesBatch9.idx0 ++ (AnglesBatch9.idx1 ++ AnglesBatch9.idx2)) ++ ((AnglesBatch9.idx3 ++ AnglesBatch9.idx4) ++ (AnglesBatch9.idx5 ++ AnglesBatch9.idx6))) ++ (((AnglesBatch9.idx7 ++ AnglesBatch9.idx8) ++ (AnglesBatch9.idx9 ++ AnglesBatch9.idx10)) ++ ((AnglesBatch9.idx11 ++ AnglesBatch9.idx12) ++ (AnglesBatch9.idx13 ++ AnglesBatch9.idx14))))

theorem sound9 : ∀ i ∈ rows9, Infeasible par12 (entry tab12 i) :=
  (forall_append (forall_append (forall_append (angleChunk_sound AnglesBatch9.ok0)
    (forall_append (angleChunk_sound AnglesBatch9.ok1)
    (angleChunk_sound AnglesBatch9.ok2)))
    (forall_append (forall_append (angleChunk_sound AnglesBatch9.ok3)
    (angleChunk_sound AnglesBatch9.ok4))
    (forall_append (angleChunk_sound AnglesBatch9.ok5)
    (angleChunk_sound AnglesBatch9.ok6))))
    (forall_append (forall_append (forall_append (angleChunk_sound AnglesBatch9.ok7)
    (angleChunk_sound AnglesBatch9.ok8))
    (forall_append (angleChunk_sound AnglesBatch9.ok9)
    (angleChunk_sound AnglesBatch9.ok10)))
    (forall_append (forall_append (angleChunk_sound AnglesBatch9.ok11)
    (angleChunk_sound AnglesBatch9.ok12))
    (forall_append (angleChunk_sound AnglesBatch9.ok13)
    (angleChunk_sound AnglesBatch9.ok14)))))

def rows10 : List Nat :=
  (((AnglesBatch10.idx0 ++ (AnglesBatch10.idx1 ++ AnglesBatch10.idx2)) ++ ((AnglesBatch10.idx3 ++ AnglesBatch10.idx4) ++ (AnglesBatch10.idx5 ++ AnglesBatch10.idx6))) ++ (((AnglesBatch10.idx7 ++ AnglesBatch10.idx8) ++ (AnglesBatch10.idx9 ++ AnglesBatch10.idx10)) ++ ((AnglesBatch10.idx11 ++ AnglesBatch10.idx12) ++ (AnglesBatch10.idx13 ++ AnglesBatch10.idx14))))

theorem sound10 : ∀ i ∈ rows10, Infeasible par12 (entry tab12 i) :=
  (forall_append (forall_append (forall_append (angleChunk_sound AnglesBatch10.ok0)
    (forall_append (angleChunk_sound AnglesBatch10.ok1)
    (angleChunk_sound AnglesBatch10.ok2)))
    (forall_append (forall_append (angleChunk_sound AnglesBatch10.ok3)
    (angleChunk_sound AnglesBatch10.ok4))
    (forall_append (angleChunk_sound AnglesBatch10.ok5)
    (angleChunk_sound AnglesBatch10.ok6))))
    (forall_append (forall_append (forall_append (angleChunk_sound AnglesBatch10.ok7)
    (angleChunk_sound AnglesBatch10.ok8))
    (forall_append (angleChunk_sound AnglesBatch10.ok9)
    (angleChunk_sound AnglesBatch10.ok10)))
    (forall_append (forall_append (angleChunk_sound AnglesBatch10.ok11)
    (angleChunk_sound AnglesBatch10.ok12))
    (forall_append (angleChunk_sound AnglesBatch10.ok13)
    (angleChunk_sound AnglesBatch10.ok14)))))

def rows11 : List Nat :=
  (((AnglesBatch11.idx0 ++ (AnglesBatch11.idx1 ++ AnglesBatch11.idx2)) ++ ((AnglesBatch11.idx3 ++ AnglesBatch11.idx4) ++ (AnglesBatch11.idx5 ++ AnglesBatch11.idx6))) ++ (((AnglesBatch11.idx7 ++ AnglesBatch11.idx8) ++ (AnglesBatch11.idx9 ++ AnglesBatch11.idx10)) ++ ((AnglesBatch11.idx11 ++ AnglesBatch11.idx12) ++ (AnglesBatch11.idx13 ++ AnglesBatch11.idx14))))

theorem sound11 : ∀ i ∈ rows11, Infeasible par12 (entry tab12 i) :=
  (forall_append (forall_append (forall_append (angleChunk_sound AnglesBatch11.ok0)
    (forall_append (angleChunk_sound AnglesBatch11.ok1)
    (angleChunk_sound AnglesBatch11.ok2)))
    (forall_append (forall_append (angleChunk_sound AnglesBatch11.ok3)
    (angleChunk_sound AnglesBatch11.ok4))
    (forall_append (angleChunk_sound AnglesBatch11.ok5)
    (angleChunk_sound AnglesBatch11.ok6))))
    (forall_append (forall_append (forall_append (angleChunk_sound AnglesBatch11.ok7)
    (angleChunk_sound AnglesBatch11.ok8))
    (forall_append (angleChunk_sound AnglesBatch11.ok9)
    (angleChunk_sound AnglesBatch11.ok10)))
    (forall_append (forall_append (angleChunk_sound AnglesBatch11.ok11)
    (angleChunk_sound AnglesBatch11.ok12))
    (forall_append (angleChunk_sound AnglesBatch11.ok13)
    (angleChunk_sound AnglesBatch11.ok14)))))

def rows12 : List Nat :=
  (((AnglesBatch12.idx0 ++ (AnglesBatch12.idx1 ++ AnglesBatch12.idx2)) ++ ((AnglesBatch12.idx3 ++ AnglesBatch12.idx4) ++ (AnglesBatch12.idx5 ++ AnglesBatch12.idx6))) ++ (((AnglesBatch12.idx7 ++ AnglesBatch12.idx8) ++ (AnglesBatch12.idx9 ++ AnglesBatch12.idx10)) ++ ((AnglesBatch12.idx11 ++ AnglesBatch12.idx12) ++ (AnglesBatch12.idx13 ++ AnglesBatch12.idx14))))

theorem sound12 : ∀ i ∈ rows12, Infeasible par12 (entry tab12 i) :=
  (forall_append (forall_append (forall_append (angleChunk_sound AnglesBatch12.ok0)
    (forall_append (angleChunk_sound AnglesBatch12.ok1)
    (angleChunk_sound AnglesBatch12.ok2)))
    (forall_append (forall_append (angleChunk_sound AnglesBatch12.ok3)
    (angleChunk_sound AnglesBatch12.ok4))
    (forall_append (angleChunk_sound AnglesBatch12.ok5)
    (angleChunk_sound AnglesBatch12.ok6))))
    (forall_append (forall_append (forall_append (angleChunk_sound AnglesBatch12.ok7)
    (angleChunk_sound AnglesBatch12.ok8))
    (forall_append (angleChunk_sound AnglesBatch12.ok9)
    (angleChunk_sound AnglesBatch12.ok10)))
    (forall_append (forall_append (angleChunk_sound AnglesBatch12.ok11)
    (angleChunk_sound AnglesBatch12.ok12))
    (forall_append (angleChunk_sound AnglesBatch12.ok13)
    (angleChunk_sound AnglesBatch12.ok14)))))

def rows13 : List Nat :=
  (((AnglesBatch13.idx0 ++ (AnglesBatch13.idx1 ++ AnglesBatch13.idx2)) ++ ((AnglesBatch13.idx3 ++ AnglesBatch13.idx4) ++ (AnglesBatch13.idx5 ++ AnglesBatch13.idx6))) ++ (((AnglesBatch13.idx7 ++ AnglesBatch13.idx8) ++ (AnglesBatch13.idx9 ++ AnglesBatch13.idx10)) ++ ((AnglesBatch13.idx11 ++ AnglesBatch13.idx12) ++ (AnglesBatch13.idx13 ++ AnglesBatch13.idx14))))

theorem sound13 : ∀ i ∈ rows13, Infeasible par12 (entry tab12 i) :=
  (forall_append (forall_append (forall_append (angleChunk_sound AnglesBatch13.ok0)
    (forall_append (angleChunk_sound AnglesBatch13.ok1)
    (angleChunk_sound AnglesBatch13.ok2)))
    (forall_append (forall_append (angleChunk_sound AnglesBatch13.ok3)
    (angleChunk_sound AnglesBatch13.ok4))
    (forall_append (angleChunk_sound AnglesBatch13.ok5)
    (angleChunk_sound AnglesBatch13.ok6))))
    (forall_append (forall_append (forall_append (angleChunk_sound AnglesBatch13.ok7)
    (angleChunk_sound AnglesBatch13.ok8))
    (forall_append (angleChunk_sound AnglesBatch13.ok9)
    (angleChunk_sound AnglesBatch13.ok10)))
    (forall_append (forall_append (angleChunk_sound AnglesBatch13.ok11)
    (angleChunk_sound AnglesBatch13.ok12))
    (forall_append (angleChunk_sound AnglesBatch13.ok13)
    (angleChunk_sound AnglesBatch13.ok14)))))

def rows14 : List Nat :=
  (((AnglesBatch14.idx0 ++ (AnglesBatch14.idx1 ++ AnglesBatch14.idx2)) ++ ((AnglesBatch14.idx3 ++ AnglesBatch14.idx4) ++ (AnglesBatch14.idx5 ++ AnglesBatch14.idx6))) ++ (((AnglesBatch14.idx7 ++ AnglesBatch14.idx8) ++ (AnglesBatch14.idx9 ++ AnglesBatch14.idx10)) ++ ((AnglesBatch14.idx11 ++ AnglesBatch14.idx12) ++ (AnglesBatch14.idx13 ++ AnglesBatch14.idx14))))

theorem sound14 : ∀ i ∈ rows14, Infeasible par12 (entry tab12 i) :=
  (forall_append (forall_append (forall_append (angleChunk_sound AnglesBatch14.ok0)
    (forall_append (angleChunk_sound AnglesBatch14.ok1)
    (angleChunk_sound AnglesBatch14.ok2)))
    (forall_append (forall_append (angleChunk_sound AnglesBatch14.ok3)
    (angleChunk_sound AnglesBatch14.ok4))
    (forall_append (angleChunk_sound AnglesBatch14.ok5)
    (angleChunk_sound AnglesBatch14.ok6))))
    (forall_append (forall_append (forall_append (angleChunk_sound AnglesBatch14.ok7)
    (angleChunk_sound AnglesBatch14.ok8))
    (forall_append (angleChunk_sound AnglesBatch14.ok9)
    (angleChunk_sound AnglesBatch14.ok10)))
    (forall_append (forall_append (angleChunk_sound AnglesBatch14.ok11)
    (angleChunk_sound AnglesBatch14.ok12))
    (forall_append (angleChunk_sound AnglesBatch14.ok13)
    (angleChunk_sound AnglesBatch14.ok14)))))

def rows15 : List Nat :=
  (((AnglesBatch15.idx0 ++ (AnglesBatch15.idx1 ++ AnglesBatch15.idx2)) ++ ((AnglesBatch15.idx3 ++ AnglesBatch15.idx4) ++ (AnglesBatch15.idx5 ++ AnglesBatch15.idx6))) ++ (((AnglesBatch15.idx7 ++ AnglesBatch15.idx8) ++ (AnglesBatch15.idx9 ++ AnglesBatch15.idx10)) ++ ((AnglesBatch15.idx11 ++ AnglesBatch15.idx12) ++ (AnglesBatch15.idx13 ++ AnglesBatch15.idx14))))

theorem sound15 : ∀ i ∈ rows15, Infeasible par12 (entry tab12 i) :=
  (forall_append (forall_append (forall_append (angleChunk_sound AnglesBatch15.ok0)
    (forall_append (angleChunk_sound AnglesBatch15.ok1)
    (angleChunk_sound AnglesBatch15.ok2)))
    (forall_append (forall_append (angleChunk_sound AnglesBatch15.ok3)
    (angleChunk_sound AnglesBatch15.ok4))
    (forall_append (angleChunk_sound AnglesBatch15.ok5)
    (angleChunk_sound AnglesBatch15.ok6))))
    (forall_append (forall_append (forall_append (angleChunk_sound AnglesBatch15.ok7)
    (angleChunk_sound AnglesBatch15.ok8))
    (forall_append (angleChunk_sound AnglesBatch15.ok9)
    (angleChunk_sound AnglesBatch15.ok10)))
    (forall_append (forall_append (angleChunk_sound AnglesBatch15.ok11)
    (angleChunk_sound AnglesBatch15.ok12))
    (forall_append (angleChunk_sound AnglesBatch15.ok13)
    (angleChunk_sound AnglesBatch15.ok14)))))

def rows16 : List Nat :=
  (((AnglesBatch16.idx0 ++ (AnglesBatch16.idx1 ++ AnglesBatch16.idx2)) ++ ((AnglesBatch16.idx3 ++ AnglesBatch16.idx4) ++ (AnglesBatch16.idx5 ++ AnglesBatch16.idx6))) ++ (((AnglesBatch16.idx7 ++ AnglesBatch16.idx8) ++ (AnglesBatch16.idx9 ++ AnglesBatch16.idx10)) ++ ((AnglesBatch16.idx11 ++ AnglesBatch16.idx12) ++ (AnglesBatch16.idx13 ++ AnglesBatch16.idx14))))

theorem sound16 : ∀ i ∈ rows16, Infeasible par12 (entry tab12 i) :=
  (forall_append (forall_append (forall_append (angleChunk_sound AnglesBatch16.ok0)
    (forall_append (angleChunk_sound AnglesBatch16.ok1)
    (angleChunk_sound AnglesBatch16.ok2)))
    (forall_append (forall_append (angleChunk_sound AnglesBatch16.ok3)
    (angleChunk_sound AnglesBatch16.ok4))
    (forall_append (angleChunk_sound AnglesBatch16.ok5)
    (angleChunk_sound AnglesBatch16.ok6))))
    (forall_append (forall_append (forall_append (angleChunk_sound AnglesBatch16.ok7)
    (angleChunk_sound AnglesBatch16.ok8))
    (forall_append (angleChunk_sound AnglesBatch16.ok9)
    (angleChunk_sound AnglesBatch16.ok10)))
    (forall_append (forall_append (angleChunk_sound AnglesBatch16.ok11)
    (angleChunk_sound AnglesBatch16.ok12))
    (forall_append (angleChunk_sound AnglesBatch16.ok13)
    (angleChunk_sound AnglesBatch16.ok14)))))

def rows17 : List Nat :=
  (((AnglesBatch17.idx0 ++ (AnglesBatch17.idx1 ++ AnglesBatch17.idx2)) ++ ((AnglesBatch17.idx3 ++ AnglesBatch17.idx4) ++ (AnglesBatch17.idx5 ++ AnglesBatch17.idx6))) ++ (((AnglesBatch17.idx7 ++ AnglesBatch17.idx8) ++ (AnglesBatch17.idx9 ++ AnglesBatch17.idx10)) ++ ((AnglesBatch17.idx11 ++ AnglesBatch17.idx12) ++ (AnglesBatch17.idx13 ++ AnglesBatch17.idx14))))

theorem sound17 : ∀ i ∈ rows17, Infeasible par12 (entry tab12 i) :=
  (forall_append (forall_append (forall_append (angleChunk_sound AnglesBatch17.ok0)
    (forall_append (angleChunk_sound AnglesBatch17.ok1)
    (angleChunk_sound AnglesBatch17.ok2)))
    (forall_append (forall_append (angleChunk_sound AnglesBatch17.ok3)
    (angleChunk_sound AnglesBatch17.ok4))
    (forall_append (angleChunk_sound AnglesBatch17.ok5)
    (angleChunk_sound AnglesBatch17.ok6))))
    (forall_append (forall_append (forall_append (angleChunk_sound AnglesBatch17.ok7)
    (angleChunk_sound AnglesBatch17.ok8))
    (forall_append (angleChunk_sound AnglesBatch17.ok9)
    (angleChunk_sound AnglesBatch17.ok10)))
    (forall_append (forall_append (angleChunk_sound AnglesBatch17.ok11)
    (angleChunk_sound AnglesBatch17.ok12))
    (forall_append (angleChunk_sound AnglesBatch17.ok13)
    (angleChunk_sound AnglesBatch17.ok14)))))

def rows18 : List Nat :=
  (((AnglesBatch18.idx0 ++ (AnglesBatch18.idx1 ++ AnglesBatch18.idx2)) ++ ((AnglesBatch18.idx3 ++ AnglesBatch18.idx4) ++ (AnglesBatch18.idx5 ++ AnglesBatch18.idx6))) ++ (((AnglesBatch18.idx7 ++ AnglesBatch18.idx8) ++ (AnglesBatch18.idx9 ++ AnglesBatch18.idx10)) ++ ((AnglesBatch18.idx11 ++ AnglesBatch18.idx12) ++ (AnglesBatch18.idx13 ++ AnglesBatch18.idx14))))

theorem sound18 : ∀ i ∈ rows18, Infeasible par12 (entry tab12 i) :=
  (forall_append (forall_append (forall_append (angleChunk_sound AnglesBatch18.ok0)
    (forall_append (angleChunk_sound AnglesBatch18.ok1)
    (angleChunk_sound AnglesBatch18.ok2)))
    (forall_append (forall_append (angleChunk_sound AnglesBatch18.ok3)
    (angleChunk_sound AnglesBatch18.ok4))
    (forall_append (angleChunk_sound AnglesBatch18.ok5)
    (angleChunk_sound AnglesBatch18.ok6))))
    (forall_append (forall_append (forall_append (angleChunk_sound AnglesBatch18.ok7)
    (angleChunk_sound AnglesBatch18.ok8))
    (forall_append (angleChunk_sound AnglesBatch18.ok9)
    (angleChunk_sound AnglesBatch18.ok10)))
    (forall_append (forall_append (angleChunk_sound AnglesBatch18.ok11)
    (angleChunk_sound AnglesBatch18.ok12))
    (forall_append (angleChunk_sound AnglesBatch18.ok13)
    (angleChunk_sound AnglesBatch18.ok14)))))

def rows19 : List Nat :=
  (((AnglesBatch19.idx0 ++ (AnglesBatch19.idx1 ++ AnglesBatch19.idx2)) ++ ((AnglesBatch19.idx3 ++ AnglesBatch19.idx4) ++ (AnglesBatch19.idx5 ++ AnglesBatch19.idx6))) ++ (((AnglesBatch19.idx7 ++ AnglesBatch19.idx8) ++ (AnglesBatch19.idx9 ++ AnglesBatch19.idx10)) ++ ((AnglesBatch19.idx11 ++ AnglesBatch19.idx12) ++ (AnglesBatch19.idx13 ++ AnglesBatch19.idx14))))

theorem sound19 : ∀ i ∈ rows19, Infeasible par12 (entry tab12 i) :=
  (forall_append (forall_append (forall_append (angleChunk_sound AnglesBatch19.ok0)
    (forall_append (angleChunk_sound AnglesBatch19.ok1)
    (angleChunk_sound AnglesBatch19.ok2)))
    (forall_append (forall_append (angleChunk_sound AnglesBatch19.ok3)
    (angleChunk_sound AnglesBatch19.ok4))
    (forall_append (angleChunk_sound AnglesBatch19.ok5)
    (angleChunk_sound AnglesBatch19.ok6))))
    (forall_append (forall_append (forall_append (angleChunk_sound AnglesBatch19.ok7)
    (angleChunk_sound AnglesBatch19.ok8))
    (forall_append (angleChunk_sound AnglesBatch19.ok9)
    (angleChunk_sound AnglesBatch19.ok10)))
    (forall_append (forall_append (angleChunk_sound AnglesBatch19.ok11)
    (angleChunk_sound AnglesBatch19.ok12))
    (forall_append (angleChunk_sound AnglesBatch19.ok13)
    (angleChunk_sound AnglesBatch19.ok14)))))

def rows20 : List Nat :=
  (AnglesBatch20.idx0 ++ AnglesBatch20.idx1)

theorem sound20 : ∀ i ∈ rows20, Infeasible par12 (entry tab12 i) :=
  (forall_append (angleChunk_sound AnglesBatch20.ok0)
    (angleChunk_sound AnglesBatch20.ok1))

end AnglesRows12

def angleIdx12 : List Nat :=
  ((((AnglesRows12.rows0 ++ AnglesRows12.rows1) ++ (AnglesRows12.rows2 ++ (AnglesRows12.rows3 ++ AnglesRows12.rows4))) ++ ((AnglesRows12.rows5 ++ AnglesRows12.rows6) ++ (AnglesRows12.rows7 ++ (AnglesRows12.rows8 ++ AnglesRows12.rows9)))) ++ (((AnglesRows12.rows10 ++ AnglesRows12.rows11) ++ (AnglesRows12.rows12 ++ (AnglesRows12.rows13 ++ AnglesRows12.rows14))) ++ ((AnglesRows12.rows15 ++ (AnglesRows12.rows16 ++ AnglesRows12.rows17)) ++ (AnglesRows12.rows18 ++ (AnglesRows12.rows19 ++ AnglesRows12.rows20)))))

theorem angle12 : ∀ i ∈ angleIdx12, Infeasible par12 (entry tab12 i) :=
  (forall_append (forall_append (forall_append (forall_append AnglesRows12.sound0
    AnglesRows12.sound1)
    (forall_append AnglesRows12.sound2
    (forall_append AnglesRows12.sound3
    AnglesRows12.sound4)))
    (forall_append (forall_append AnglesRows12.sound5
    AnglesRows12.sound6)
    (forall_append AnglesRows12.sound7
    (forall_append AnglesRows12.sound8
    AnglesRows12.sound9))))
    (forall_append (forall_append (forall_append AnglesRows12.sound10
    AnglesRows12.sound11)
    (forall_append AnglesRows12.sound12
    (forall_append AnglesRows12.sound13
    AnglesRows12.sound14)))
    (forall_append (forall_append AnglesRows12.sound15
    (forall_append AnglesRows12.sound16
    AnglesRows12.sound17))
    (forall_append AnglesRows12.sound18
    (forall_append AnglesRows12.sound19
    AnglesRows12.sound20)))))

end LinePackings.Certificates.Map
