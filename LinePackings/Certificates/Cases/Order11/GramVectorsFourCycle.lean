module

public import LinePackings.Certificates.Map.GramVecSound
public import LinePackings.Certificates.Cases.Order11.GramVectorsFourCycleBatch0
public import LinePackings.Certificates.Cases.Order11.GramVectorsFourCycleBatch1
public import LinePackings.Certificates.Cases.Order11.GramVectorsFourCycleBatch2
public import LinePackings.Certificates.Cases.Order11.GramVectorsFourCycleBatch3
public import LinePackings.Certificates.Cases.Order11.GramVectorsFourCycleBatch4
public import LinePackings.Certificates.Cases.Order11.GramVectorsFourCycleBatch5
public import LinePackings.Certificates.Cases.Order11.GramVectorsFourCycleBatch6
public import LinePackings.Certificates.Cases.Order11.GramVectorsFourCycleBatch7
public import LinePackings.Certificates.Cases.Order11.GramVectorsFourCycleBatch8
public import LinePackings.Certificates.Cases.Order11.GramVectorsFourCycleBatch9
public import LinePackings.Certificates.Cases.Order11.GramVectorsFourCycleBatch10
public import LinePackings.Certificates.Cases.Order11.GramVectorsFourCycleBatch11
public import LinePackings.Certificates.Cases.Order11.GramVectorsFourCycleBatch12
public import LinePackings.Certificates.Cases.Order11.GramVectorsFourCycleBatch13

/-! # Checked GramVectorsFourCycle certificates for 11 lines

-/

@[expose] public section

namespace LinePackings.Certificates.Map
open LinePackings.Census.PackedDisk LinePackings.Certificates.Cases.Order11 LinePackings

namespace GramVectorsFourCycleRows11

def rows0 : List Nat :=
  (((GramVectorsFourCycleBatch0.idx0 ++ (GramVectorsFourCycleBatch0.idx1 ++ GramVectorsFourCycleBatch0.idx2)) ++ ((GramVectorsFourCycleBatch0.idx3 ++ GramVectorsFourCycleBatch0.idx4) ++ (GramVectorsFourCycleBatch0.idx5 ++ GramVectorsFourCycleBatch0.idx6))) ++ ((GramVectorsFourCycleBatch0.idx7 ++ (GramVectorsFourCycleBatch0.idx8 ++ GramVectorsFourCycleBatch0.idx9)) ++ ((GramVectorsFourCycleBatch0.idx10 ++ GramVectorsFourCycleBatch0.idx11) ++ (GramVectorsFourCycleBatch0.idx12 ++ GramVectorsFourCycleBatch0.idx13))))

theorem sound0 : ∀ i ∈ rows0, GramVecInfeasible gpar11c (entry tab11 i) :=
  (forall_append (forall_append (forall_append (gramVChunk_sound GramVectorsFourCycleBatch0.ok0)
    (forall_append (gramVChunk_sound GramVectorsFourCycleBatch0.ok1)
    (gramVChunk_sound GramVectorsFourCycleBatch0.ok2)))
    (forall_append (forall_append (gramVChunk_sound GramVectorsFourCycleBatch0.ok3)
    (gramVChunk_sound GramVectorsFourCycleBatch0.ok4))
    (forall_append (gramVChunk_sound GramVectorsFourCycleBatch0.ok5)
    (gramVChunk_sound GramVectorsFourCycleBatch0.ok6))))
    (forall_append (forall_append (gramVChunk_sound GramVectorsFourCycleBatch0.ok7)
    (forall_append (gramVChunk_sound GramVectorsFourCycleBatch0.ok8)
    (gramVChunk_sound GramVectorsFourCycleBatch0.ok9)))
    (forall_append (forall_append (gramVChunk_sound GramVectorsFourCycleBatch0.ok10)
    (gramVChunk_sound GramVectorsFourCycleBatch0.ok11))
    (forall_append (gramVChunk_sound GramVectorsFourCycleBatch0.ok12)
    (gramVChunk_sound GramVectorsFourCycleBatch0.ok13)))))

def rows1 : List Nat :=
  ((((GramVectorsFourCycleBatch1.idx0 ++ GramVectorsFourCycleBatch1.idx1) ++ (GramVectorsFourCycleBatch1.idx2 ++ GramVectorsFourCycleBatch1.idx3)) ++ ((GramVectorsFourCycleBatch1.idx4 ++ GramVectorsFourCycleBatch1.idx5) ++ (GramVectorsFourCycleBatch1.idx6 ++ (GramVectorsFourCycleBatch1.idx7 ++ GramVectorsFourCycleBatch1.idx8)))) ++ (((GramVectorsFourCycleBatch1.idx9 ++ GramVectorsFourCycleBatch1.idx10) ++ (GramVectorsFourCycleBatch1.idx11 ++ GramVectorsFourCycleBatch1.idx12)) ++ ((GramVectorsFourCycleBatch1.idx13 ++ GramVectorsFourCycleBatch1.idx14) ++ (GramVectorsFourCycleBatch1.idx15 ++ (GramVectorsFourCycleBatch1.idx16 ++ GramVectorsFourCycleBatch1.idx17)))))

theorem sound1 : ∀ i ∈ rows1, GramVecInfeasible gpar11c (entry tab11 i) :=
  (forall_append (forall_append (forall_append (forall_append (gramVChunk_sound GramVectorsFourCycleBatch1.ok0)
    (gramVChunk_sound GramVectorsFourCycleBatch1.ok1))
    (forall_append (gramVChunk_sound GramVectorsFourCycleBatch1.ok2)
    (gramVChunk_sound GramVectorsFourCycleBatch1.ok3)))
    (forall_append (forall_append (gramVChunk_sound GramVectorsFourCycleBatch1.ok4)
    (gramVChunk_sound GramVectorsFourCycleBatch1.ok5))
    (forall_append (gramVChunk_sound GramVectorsFourCycleBatch1.ok6)
    (forall_append (gramVChunk_sound GramVectorsFourCycleBatch1.ok7)
    (gramVChunk_sound GramVectorsFourCycleBatch1.ok8)))))
    (forall_append (forall_append (forall_append (gramVChunk_sound GramVectorsFourCycleBatch1.ok9)
    (gramVChunk_sound GramVectorsFourCycleBatch1.ok10))
    (forall_append (gramVChunk_sound GramVectorsFourCycleBatch1.ok11)
    (gramVChunk_sound GramVectorsFourCycleBatch1.ok12)))
    (forall_append (forall_append (gramVChunk_sound GramVectorsFourCycleBatch1.ok13)
    (gramVChunk_sound GramVectorsFourCycleBatch1.ok14))
    (forall_append (gramVChunk_sound GramVectorsFourCycleBatch1.ok15)
    (forall_append (gramVChunk_sound GramVectorsFourCycleBatch1.ok16)
    (gramVChunk_sound GramVectorsFourCycleBatch1.ok17))))))

def rows2 : List Nat :=
  ((((GramVectorsFourCycleBatch2.idx0 ++ (GramVectorsFourCycleBatch2.idx1 ++ GramVectorsFourCycleBatch2.idx2)) ++ ((GramVectorsFourCycleBatch2.idx3 ++ GramVectorsFourCycleBatch2.idx4) ++ (GramVectorsFourCycleBatch2.idx5 ++ GramVectorsFourCycleBatch2.idx6))) ++ (((GramVectorsFourCycleBatch2.idx7 ++ GramVectorsFourCycleBatch2.idx8) ++ (GramVectorsFourCycleBatch2.idx9 ++ GramVectorsFourCycleBatch2.idx10)) ++ ((GramVectorsFourCycleBatch2.idx11 ++ GramVectorsFourCycleBatch2.idx12) ++ (GramVectorsFourCycleBatch2.idx13 ++ GramVectorsFourCycleBatch2.idx14)))) ++ (((GramVectorsFourCycleBatch2.idx15 ++ (GramVectorsFourCycleBatch2.idx16 ++ GramVectorsFourCycleBatch2.idx17)) ++ ((GramVectorsFourCycleBatch2.idx18 ++ GramVectorsFourCycleBatch2.idx19) ++ (GramVectorsFourCycleBatch2.idx20 ++ GramVectorsFourCycleBatch2.idx21))) ++ (((GramVectorsFourCycleBatch2.idx22 ++ GramVectorsFourCycleBatch2.idx23) ++ (GramVectorsFourCycleBatch2.idx24 ++ GramVectorsFourCycleBatch2.idx25)) ++ ((GramVectorsFourCycleBatch2.idx26 ++ GramVectorsFourCycleBatch2.idx27) ++ (GramVectorsFourCycleBatch2.idx28 ++ GramVectorsFourCycleBatch2.idx29)))))

theorem sound2 : ∀ i ∈ rows2, GramVecInfeasible gpar11c (entry tab11 i) :=
  (forall_append (forall_append (forall_append (forall_append (gramVChunk_sound GramVectorsFourCycleBatch2.ok0)
    (forall_append (gramVChunk_sound GramVectorsFourCycleBatch2.ok1)
    (gramVChunk_sound GramVectorsFourCycleBatch2.ok2)))
    (forall_append (forall_append (gramVChunk_sound GramVectorsFourCycleBatch2.ok3)
    (gramVChunk_sound GramVectorsFourCycleBatch2.ok4))
    (forall_append (gramVChunk_sound GramVectorsFourCycleBatch2.ok5)
    (gramVChunk_sound GramVectorsFourCycleBatch2.ok6))))
    (forall_append (forall_append (forall_append (gramVChunk_sound GramVectorsFourCycleBatch2.ok7)
    (gramVChunk_sound GramVectorsFourCycleBatch2.ok8))
    (forall_append (gramVChunk_sound GramVectorsFourCycleBatch2.ok9)
    (gramVChunk_sound GramVectorsFourCycleBatch2.ok10)))
    (forall_append (forall_append (gramVChunk_sound GramVectorsFourCycleBatch2.ok11)
    (gramVChunk_sound GramVectorsFourCycleBatch2.ok12))
    (forall_append (gramVChunk_sound GramVectorsFourCycleBatch2.ok13)
    (gramVChunk_sound GramVectorsFourCycleBatch2.ok14)))))
    (forall_append (forall_append (forall_append (gramVChunk_sound GramVectorsFourCycleBatch2.ok15)
    (forall_append (gramVChunk_sound GramVectorsFourCycleBatch2.ok16)
    (gramVChunk_sound GramVectorsFourCycleBatch2.ok17)))
    (forall_append (forall_append (gramVChunk_sound GramVectorsFourCycleBatch2.ok18)
    (gramVChunk_sound GramVectorsFourCycleBatch2.ok19))
    (forall_append (gramVChunk_sound GramVectorsFourCycleBatch2.ok20)
    (gramVChunk_sound GramVectorsFourCycleBatch2.ok21))))
    (forall_append (forall_append (forall_append (gramVChunk_sound GramVectorsFourCycleBatch2.ok22)
    (gramVChunk_sound GramVectorsFourCycleBatch2.ok23))
    (forall_append (gramVChunk_sound GramVectorsFourCycleBatch2.ok24)
    (gramVChunk_sound GramVectorsFourCycleBatch2.ok25)))
    (forall_append (forall_append (gramVChunk_sound GramVectorsFourCycleBatch2.ok26)
    (gramVChunk_sound GramVectorsFourCycleBatch2.ok27))
    (forall_append (gramVChunk_sound GramVectorsFourCycleBatch2.ok28)
    (gramVChunk_sound GramVectorsFourCycleBatch2.ok29))))))

def rows3 : List Nat :=
  ((((GramVectorsFourCycleBatch3.idx0 ++ GramVectorsFourCycleBatch3.idx1) ++ (GramVectorsFourCycleBatch3.idx2 ++ (GramVectorsFourCycleBatch3.idx3 ++ GramVectorsFourCycleBatch3.idx4))) ++ ((GramVectorsFourCycleBatch3.idx5 ++ GramVectorsFourCycleBatch3.idx6) ++ (GramVectorsFourCycleBatch3.idx7 ++ (GramVectorsFourCycleBatch3.idx8 ++ GramVectorsFourCycleBatch3.idx9)))) ++ (((GramVectorsFourCycleBatch3.idx10 ++ GramVectorsFourCycleBatch3.idx11) ++ (GramVectorsFourCycleBatch3.idx12 ++ (GramVectorsFourCycleBatch3.idx13 ++ GramVectorsFourCycleBatch3.idx14))) ++ ((GramVectorsFourCycleBatch3.idx15 ++ (GramVectorsFourCycleBatch3.idx16 ++ GramVectorsFourCycleBatch3.idx17)) ++ (GramVectorsFourCycleBatch3.idx18 ++ (GramVectorsFourCycleBatch3.idx19 ++ GramVectorsFourCycleBatch3.idx20)))))

theorem sound3 : ∀ i ∈ rows3, GramVecInfeasible gpar11c (entry tab11 i) :=
  (forall_append (forall_append (forall_append (forall_append (gramVChunk_sound GramVectorsFourCycleBatch3.ok0)
    (gramVChunk_sound GramVectorsFourCycleBatch3.ok1))
    (forall_append (gramVChunk_sound GramVectorsFourCycleBatch3.ok2)
    (forall_append (gramVChunk_sound GramVectorsFourCycleBatch3.ok3)
    (gramVChunk_sound GramVectorsFourCycleBatch3.ok4))))
    (forall_append (forall_append (gramVChunk_sound GramVectorsFourCycleBatch3.ok5)
    (gramVChunk_sound GramVectorsFourCycleBatch3.ok6))
    (forall_append (gramVChunk_sound GramVectorsFourCycleBatch3.ok7)
    (forall_append (gramVChunk_sound GramVectorsFourCycleBatch3.ok8)
    (gramVChunk_sound GramVectorsFourCycleBatch3.ok9)))))
    (forall_append (forall_append (forall_append (gramVChunk_sound GramVectorsFourCycleBatch3.ok10)
    (gramVChunk_sound GramVectorsFourCycleBatch3.ok11))
    (forall_append (gramVChunk_sound GramVectorsFourCycleBatch3.ok12)
    (forall_append (gramVChunk_sound GramVectorsFourCycleBatch3.ok13)
    (gramVChunk_sound GramVectorsFourCycleBatch3.ok14))))
    (forall_append (forall_append (gramVChunk_sound GramVectorsFourCycleBatch3.ok15)
    (forall_append (gramVChunk_sound GramVectorsFourCycleBatch3.ok16)
    (gramVChunk_sound GramVectorsFourCycleBatch3.ok17)))
    (forall_append (gramVChunk_sound GramVectorsFourCycleBatch3.ok18)
    (forall_append (gramVChunk_sound GramVectorsFourCycleBatch3.ok19)
    (gramVChunk_sound GramVectorsFourCycleBatch3.ok20))))))

def rows4 : List Nat :=
  ((((GramVectorsFourCycleBatch4.idx0 ++ GramVectorsFourCycleBatch4.idx1) ++ (GramVectorsFourCycleBatch4.idx2 ++ GramVectorsFourCycleBatch4.idx3)) ++ ((GramVectorsFourCycleBatch4.idx4 ++ GramVectorsFourCycleBatch4.idx5) ++ (GramVectorsFourCycleBatch4.idx6 ++ GramVectorsFourCycleBatch4.idx7))) ++ (((GramVectorsFourCycleBatch4.idx8 ++ GramVectorsFourCycleBatch4.idx9) ++ (GramVectorsFourCycleBatch4.idx10 ++ GramVectorsFourCycleBatch4.idx11)) ++ ((GramVectorsFourCycleBatch4.idx12 ++ GramVectorsFourCycleBatch4.idx13) ++ (GramVectorsFourCycleBatch4.idx14 ++ GramVectorsFourCycleBatch4.idx15))))

theorem sound4 : ∀ i ∈ rows4, GramVecInfeasible gpar11c (entry tab11 i) :=
  (forall_append (forall_append (forall_append (forall_append (gramVChunk_sound GramVectorsFourCycleBatch4.ok0)
    (gramVChunk_sound GramVectorsFourCycleBatch4.ok1))
    (forall_append (gramVChunk_sound GramVectorsFourCycleBatch4.ok2)
    (gramVChunk_sound GramVectorsFourCycleBatch4.ok3)))
    (forall_append (forall_append (gramVChunk_sound GramVectorsFourCycleBatch4.ok4)
    (gramVChunk_sound GramVectorsFourCycleBatch4.ok5))
    (forall_append (gramVChunk_sound GramVectorsFourCycleBatch4.ok6)
    (gramVChunk_sound GramVectorsFourCycleBatch4.ok7))))
    (forall_append (forall_append (forall_append (gramVChunk_sound GramVectorsFourCycleBatch4.ok8)
    (gramVChunk_sound GramVectorsFourCycleBatch4.ok9))
    (forall_append (gramVChunk_sound GramVectorsFourCycleBatch4.ok10)
    (gramVChunk_sound GramVectorsFourCycleBatch4.ok11)))
    (forall_append (forall_append (gramVChunk_sound GramVectorsFourCycleBatch4.ok12)
    (gramVChunk_sound GramVectorsFourCycleBatch4.ok13))
    (forall_append (gramVChunk_sound GramVectorsFourCycleBatch4.ok14)
    (gramVChunk_sound GramVectorsFourCycleBatch4.ok15)))))

def rows5 : List Nat :=
  ((((GramVectorsFourCycleBatch5.idx0 ++ (GramVectorsFourCycleBatch5.idx1 ++ GramVectorsFourCycleBatch5.idx2)) ++ ((GramVectorsFourCycleBatch5.idx3 ++ GramVectorsFourCycleBatch5.idx4) ++ (GramVectorsFourCycleBatch5.idx5 ++ GramVectorsFourCycleBatch5.idx6))) ++ ((GramVectorsFourCycleBatch5.idx7 ++ (GramVectorsFourCycleBatch5.idx8 ++ GramVectorsFourCycleBatch5.idx9)) ++ ((GramVectorsFourCycleBatch5.idx10 ++ GramVectorsFourCycleBatch5.idx11) ++ (GramVectorsFourCycleBatch5.idx12 ++ GramVectorsFourCycleBatch5.idx13)))) ++ (((GramVectorsFourCycleBatch5.idx14 ++ (GramVectorsFourCycleBatch5.idx15 ++ GramVectorsFourCycleBatch5.idx16)) ++ ((GramVectorsFourCycleBatch5.idx17 ++ GramVectorsFourCycleBatch5.idx18) ++ (GramVectorsFourCycleBatch5.idx19 ++ GramVectorsFourCycleBatch5.idx20))) ++ (((GramVectorsFourCycleBatch5.idx21 ++ GramVectorsFourCycleBatch5.idx22) ++ (GramVectorsFourCycleBatch5.idx23 ++ GramVectorsFourCycleBatch5.idx24)) ++ ((GramVectorsFourCycleBatch5.idx25 ++ GramVectorsFourCycleBatch5.idx26) ++ (GramVectorsFourCycleBatch5.idx27 ++ GramVectorsFourCycleBatch5.idx28)))))

theorem sound5 : ∀ i ∈ rows5, GramVecInfeasible gpar11c (entry tab11 i) :=
  (forall_append (forall_append (forall_append (forall_append (gramVChunk_sound GramVectorsFourCycleBatch5.ok0)
    (forall_append (gramVChunk_sound GramVectorsFourCycleBatch5.ok1)
    (gramVChunk_sound GramVectorsFourCycleBatch5.ok2)))
    (forall_append (forall_append (gramVChunk_sound GramVectorsFourCycleBatch5.ok3)
    (gramVChunk_sound GramVectorsFourCycleBatch5.ok4))
    (forall_append (gramVChunk_sound GramVectorsFourCycleBatch5.ok5)
    (gramVChunk_sound GramVectorsFourCycleBatch5.ok6))))
    (forall_append (forall_append (gramVChunk_sound GramVectorsFourCycleBatch5.ok7)
    (forall_append (gramVChunk_sound GramVectorsFourCycleBatch5.ok8)
    (gramVChunk_sound GramVectorsFourCycleBatch5.ok9)))
    (forall_append (forall_append (gramVChunk_sound GramVectorsFourCycleBatch5.ok10)
    (gramVChunk_sound GramVectorsFourCycleBatch5.ok11))
    (forall_append (gramVChunk_sound GramVectorsFourCycleBatch5.ok12)
    (gramVChunk_sound GramVectorsFourCycleBatch5.ok13)))))
    (forall_append (forall_append (forall_append (gramVChunk_sound GramVectorsFourCycleBatch5.ok14)
    (forall_append (gramVChunk_sound GramVectorsFourCycleBatch5.ok15)
    (gramVChunk_sound GramVectorsFourCycleBatch5.ok16)))
    (forall_append (forall_append (gramVChunk_sound GramVectorsFourCycleBatch5.ok17)
    (gramVChunk_sound GramVectorsFourCycleBatch5.ok18))
    (forall_append (gramVChunk_sound GramVectorsFourCycleBatch5.ok19)
    (gramVChunk_sound GramVectorsFourCycleBatch5.ok20))))
    (forall_append (forall_append (forall_append (gramVChunk_sound GramVectorsFourCycleBatch5.ok21)
    (gramVChunk_sound GramVectorsFourCycleBatch5.ok22))
    (forall_append (gramVChunk_sound GramVectorsFourCycleBatch5.ok23)
    (gramVChunk_sound GramVectorsFourCycleBatch5.ok24)))
    (forall_append (forall_append (gramVChunk_sound GramVectorsFourCycleBatch5.ok25)
    (gramVChunk_sound GramVectorsFourCycleBatch5.ok26))
    (forall_append (gramVChunk_sound GramVectorsFourCycleBatch5.ok27)
    (gramVChunk_sound GramVectorsFourCycleBatch5.ok28))))))

def rows6 : List Nat :=
  ((((GramVectorsFourCycleBatch6.idx0 ++ (GramVectorsFourCycleBatch6.idx1 ++ GramVectorsFourCycleBatch6.idx2)) ++ (GramVectorsFourCycleBatch6.idx3 ++ (GramVectorsFourCycleBatch6.idx4 ++ GramVectorsFourCycleBatch6.idx5))) ++ ((GramVectorsFourCycleBatch6.idx6 ++ (GramVectorsFourCycleBatch6.idx7 ++ GramVectorsFourCycleBatch6.idx8)) ++ ((GramVectorsFourCycleBatch6.idx9 ++ GramVectorsFourCycleBatch6.idx10) ++ (GramVectorsFourCycleBatch6.idx11 ++ GramVectorsFourCycleBatch6.idx12)))) ++ (((GramVectorsFourCycleBatch6.idx13 ++ (GramVectorsFourCycleBatch6.idx14 ++ GramVectorsFourCycleBatch6.idx15)) ++ ((GramVectorsFourCycleBatch6.idx16 ++ GramVectorsFourCycleBatch6.idx17) ++ (GramVectorsFourCycleBatch6.idx18 ++ GramVectorsFourCycleBatch6.idx19))) ++ ((GramVectorsFourCycleBatch6.idx20 ++ (GramVectorsFourCycleBatch6.idx21 ++ GramVectorsFourCycleBatch6.idx22)) ++ ((GramVectorsFourCycleBatch6.idx23 ++ GramVectorsFourCycleBatch6.idx24) ++ (GramVectorsFourCycleBatch6.idx25 ++ GramVectorsFourCycleBatch6.idx26)))))

theorem sound6 : ∀ i ∈ rows6, GramVecInfeasible gpar11c (entry tab11 i) :=
  (forall_append (forall_append (forall_append (forall_append (gramVChunk_sound GramVectorsFourCycleBatch6.ok0)
    (forall_append (gramVChunk_sound GramVectorsFourCycleBatch6.ok1)
    (gramVChunk_sound GramVectorsFourCycleBatch6.ok2)))
    (forall_append (gramVChunk_sound GramVectorsFourCycleBatch6.ok3)
    (forall_append (gramVChunk_sound GramVectorsFourCycleBatch6.ok4)
    (gramVChunk_sound GramVectorsFourCycleBatch6.ok5))))
    (forall_append (forall_append (gramVChunk_sound GramVectorsFourCycleBatch6.ok6)
    (forall_append (gramVChunk_sound GramVectorsFourCycleBatch6.ok7)
    (gramVChunk_sound GramVectorsFourCycleBatch6.ok8)))
    (forall_append (forall_append (gramVChunk_sound GramVectorsFourCycleBatch6.ok9)
    (gramVChunk_sound GramVectorsFourCycleBatch6.ok10))
    (forall_append (gramVChunk_sound GramVectorsFourCycleBatch6.ok11)
    (gramVChunk_sound GramVectorsFourCycleBatch6.ok12)))))
    (forall_append (forall_append (forall_append (gramVChunk_sound GramVectorsFourCycleBatch6.ok13)
    (forall_append (gramVChunk_sound GramVectorsFourCycleBatch6.ok14)
    (gramVChunk_sound GramVectorsFourCycleBatch6.ok15)))
    (forall_append (forall_append (gramVChunk_sound GramVectorsFourCycleBatch6.ok16)
    (gramVChunk_sound GramVectorsFourCycleBatch6.ok17))
    (forall_append (gramVChunk_sound GramVectorsFourCycleBatch6.ok18)
    (gramVChunk_sound GramVectorsFourCycleBatch6.ok19))))
    (forall_append (forall_append (gramVChunk_sound GramVectorsFourCycleBatch6.ok20)
    (forall_append (gramVChunk_sound GramVectorsFourCycleBatch6.ok21)
    (gramVChunk_sound GramVectorsFourCycleBatch6.ok22)))
    (forall_append (forall_append (gramVChunk_sound GramVectorsFourCycleBatch6.ok23)
    (gramVChunk_sound GramVectorsFourCycleBatch6.ok24))
    (forall_append (gramVChunk_sound GramVectorsFourCycleBatch6.ok25)
    (gramVChunk_sound GramVectorsFourCycleBatch6.ok26))))))

def rows7 : List Nat :=
  ((((GramVectorsFourCycleBatch7.idx0 ++ (GramVectorsFourCycleBatch7.idx1 ++ GramVectorsFourCycleBatch7.idx2)) ++ (GramVectorsFourCycleBatch7.idx3 ++ (GramVectorsFourCycleBatch7.idx4 ++ GramVectorsFourCycleBatch7.idx5))) ++ ((GramVectorsFourCycleBatch7.idx6 ++ (GramVectorsFourCycleBatch7.idx7 ++ GramVectorsFourCycleBatch7.idx8)) ++ (GramVectorsFourCycleBatch7.idx9 ++ (GramVectorsFourCycleBatch7.idx10 ++ GramVectorsFourCycleBatch7.idx11)))) ++ (((GramVectorsFourCycleBatch7.idx12 ++ (GramVectorsFourCycleBatch7.idx13 ++ GramVectorsFourCycleBatch7.idx14)) ++ (GramVectorsFourCycleBatch7.idx15 ++ (GramVectorsFourCycleBatch7.idx16 ++ GramVectorsFourCycleBatch7.idx17))) ++ ((GramVectorsFourCycleBatch7.idx18 ++ (GramVectorsFourCycleBatch7.idx19 ++ GramVectorsFourCycleBatch7.idx20)) ++ ((GramVectorsFourCycleBatch7.idx21 ++ GramVectorsFourCycleBatch7.idx22) ++ (GramVectorsFourCycleBatch7.idx23 ++ GramVectorsFourCycleBatch7.idx24)))))

theorem sound7 : ∀ i ∈ rows7, GramVecInfeasible gpar11c (entry tab11 i) :=
  (forall_append (forall_append (forall_append (forall_append (gramVChunk_sound GramVectorsFourCycleBatch7.ok0)
    (forall_append (gramVChunk_sound GramVectorsFourCycleBatch7.ok1)
    (gramVChunk_sound GramVectorsFourCycleBatch7.ok2)))
    (forall_append (gramVChunk_sound GramVectorsFourCycleBatch7.ok3)
    (forall_append (gramVChunk_sound GramVectorsFourCycleBatch7.ok4)
    (gramVChunk_sound GramVectorsFourCycleBatch7.ok5))))
    (forall_append (forall_append (gramVChunk_sound GramVectorsFourCycleBatch7.ok6)
    (forall_append (gramVChunk_sound GramVectorsFourCycleBatch7.ok7)
    (gramVChunk_sound GramVectorsFourCycleBatch7.ok8)))
    (forall_append (gramVChunk_sound GramVectorsFourCycleBatch7.ok9)
    (forall_append (gramVChunk_sound GramVectorsFourCycleBatch7.ok10)
    (gramVChunk_sound GramVectorsFourCycleBatch7.ok11)))))
    (forall_append (forall_append (forall_append (gramVChunk_sound GramVectorsFourCycleBatch7.ok12)
    (forall_append (gramVChunk_sound GramVectorsFourCycleBatch7.ok13)
    (gramVChunk_sound GramVectorsFourCycleBatch7.ok14)))
    (forall_append (gramVChunk_sound GramVectorsFourCycleBatch7.ok15)
    (forall_append (gramVChunk_sound GramVectorsFourCycleBatch7.ok16)
    (gramVChunk_sound GramVectorsFourCycleBatch7.ok17))))
    (forall_append (forall_append (gramVChunk_sound GramVectorsFourCycleBatch7.ok18)
    (forall_append (gramVChunk_sound GramVectorsFourCycleBatch7.ok19)
    (gramVChunk_sound GramVectorsFourCycleBatch7.ok20)))
    (forall_append (forall_append (gramVChunk_sound GramVectorsFourCycleBatch7.ok21)
    (gramVChunk_sound GramVectorsFourCycleBatch7.ok22))
    (forall_append (gramVChunk_sound GramVectorsFourCycleBatch7.ok23)
    (gramVChunk_sound GramVectorsFourCycleBatch7.ok24))))))

def rows8 : List Nat :=
  ((((GramVectorsFourCycleBatch8.idx0 ++ GramVectorsFourCycleBatch8.idx1) ++ (GramVectorsFourCycleBatch8.idx2 ++ (GramVectorsFourCycleBatch8.idx3 ++ GramVectorsFourCycleBatch8.idx4))) ++ ((GramVectorsFourCycleBatch8.idx5 ++ (GramVectorsFourCycleBatch8.idx6 ++ GramVectorsFourCycleBatch8.idx7)) ++ (GramVectorsFourCycleBatch8.idx8 ++ (GramVectorsFourCycleBatch8.idx9 ++ GramVectorsFourCycleBatch8.idx10)))) ++ (((GramVectorsFourCycleBatch8.idx11 ++ GramVectorsFourCycleBatch8.idx12) ++ (GramVectorsFourCycleBatch8.idx13 ++ (GramVectorsFourCycleBatch8.idx14 ++ GramVectorsFourCycleBatch8.idx15))) ++ ((GramVectorsFourCycleBatch8.idx16 ++ (GramVectorsFourCycleBatch8.idx17 ++ GramVectorsFourCycleBatch8.idx18)) ++ (GramVectorsFourCycleBatch8.idx19 ++ (GramVectorsFourCycleBatch8.idx20 ++ GramVectorsFourCycleBatch8.idx21)))))

theorem sound8 : ∀ i ∈ rows8, GramVecInfeasible gpar11c (entry tab11 i) :=
  (forall_append (forall_append (forall_append (forall_append (gramVChunk_sound GramVectorsFourCycleBatch8.ok0)
    (gramVChunk_sound GramVectorsFourCycleBatch8.ok1))
    (forall_append (gramVChunk_sound GramVectorsFourCycleBatch8.ok2)
    (forall_append (gramVChunk_sound GramVectorsFourCycleBatch8.ok3)
    (gramVChunk_sound GramVectorsFourCycleBatch8.ok4))))
    (forall_append (forall_append (gramVChunk_sound GramVectorsFourCycleBatch8.ok5)
    (forall_append (gramVChunk_sound GramVectorsFourCycleBatch8.ok6)
    (gramVChunk_sound GramVectorsFourCycleBatch8.ok7)))
    (forall_append (gramVChunk_sound GramVectorsFourCycleBatch8.ok8)
    (forall_append (gramVChunk_sound GramVectorsFourCycleBatch8.ok9)
    (gramVChunk_sound GramVectorsFourCycleBatch8.ok10)))))
    (forall_append (forall_append (forall_append (gramVChunk_sound GramVectorsFourCycleBatch8.ok11)
    (gramVChunk_sound GramVectorsFourCycleBatch8.ok12))
    (forall_append (gramVChunk_sound GramVectorsFourCycleBatch8.ok13)
    (forall_append (gramVChunk_sound GramVectorsFourCycleBatch8.ok14)
    (gramVChunk_sound GramVectorsFourCycleBatch8.ok15))))
    (forall_append (forall_append (gramVChunk_sound GramVectorsFourCycleBatch8.ok16)
    (forall_append (gramVChunk_sound GramVectorsFourCycleBatch8.ok17)
    (gramVChunk_sound GramVectorsFourCycleBatch8.ok18)))
    (forall_append (gramVChunk_sound GramVectorsFourCycleBatch8.ok19)
    (forall_append (gramVChunk_sound GramVectorsFourCycleBatch8.ok20)
    (gramVChunk_sound GramVectorsFourCycleBatch8.ok21))))))

def rows9 : List Nat :=
  ((((GramVectorsFourCycleBatch9.idx0 ++ (GramVectorsFourCycleBatch9.idx1 ++ GramVectorsFourCycleBatch9.idx2)) ++ (GramVectorsFourCycleBatch9.idx3 ++ (GramVectorsFourCycleBatch9.idx4 ++ GramVectorsFourCycleBatch9.idx5))) ++ ((GramVectorsFourCycleBatch9.idx6 ++ (GramVectorsFourCycleBatch9.idx7 ++ GramVectorsFourCycleBatch9.idx8)) ++ (GramVectorsFourCycleBatch9.idx9 ++ (GramVectorsFourCycleBatch9.idx10 ++ GramVectorsFourCycleBatch9.idx11)))) ++ (((GramVectorsFourCycleBatch9.idx12 ++ (GramVectorsFourCycleBatch9.idx13 ++ GramVectorsFourCycleBatch9.idx14)) ++ (GramVectorsFourCycleBatch9.idx15 ++ (GramVectorsFourCycleBatch9.idx16 ++ GramVectorsFourCycleBatch9.idx17))) ++ ((GramVectorsFourCycleBatch9.idx18 ++ (GramVectorsFourCycleBatch9.idx19 ++ GramVectorsFourCycleBatch9.idx20)) ++ (GramVectorsFourCycleBatch9.idx21 ++ (GramVectorsFourCycleBatch9.idx22 ++ GramVectorsFourCycleBatch9.idx23)))))

theorem sound9 : ∀ i ∈ rows9, GramVecInfeasible gpar11c (entry tab11 i) :=
  (forall_append (forall_append (forall_append (forall_append (gramVChunk_sound GramVectorsFourCycleBatch9.ok0)
    (forall_append (gramVChunk_sound GramVectorsFourCycleBatch9.ok1)
    (gramVChunk_sound GramVectorsFourCycleBatch9.ok2)))
    (forall_append (gramVChunk_sound GramVectorsFourCycleBatch9.ok3)
    (forall_append (gramVChunk_sound GramVectorsFourCycleBatch9.ok4)
    (gramVChunk_sound GramVectorsFourCycleBatch9.ok5))))
    (forall_append (forall_append (gramVChunk_sound GramVectorsFourCycleBatch9.ok6)
    (forall_append (gramVChunk_sound GramVectorsFourCycleBatch9.ok7)
    (gramVChunk_sound GramVectorsFourCycleBatch9.ok8)))
    (forall_append (gramVChunk_sound GramVectorsFourCycleBatch9.ok9)
    (forall_append (gramVChunk_sound GramVectorsFourCycleBatch9.ok10)
    (gramVChunk_sound GramVectorsFourCycleBatch9.ok11)))))
    (forall_append (forall_append (forall_append (gramVChunk_sound GramVectorsFourCycleBatch9.ok12)
    (forall_append (gramVChunk_sound GramVectorsFourCycleBatch9.ok13)
    (gramVChunk_sound GramVectorsFourCycleBatch9.ok14)))
    (forall_append (gramVChunk_sound GramVectorsFourCycleBatch9.ok15)
    (forall_append (gramVChunk_sound GramVectorsFourCycleBatch9.ok16)
    (gramVChunk_sound GramVectorsFourCycleBatch9.ok17))))
    (forall_append (forall_append (gramVChunk_sound GramVectorsFourCycleBatch9.ok18)
    (forall_append (gramVChunk_sound GramVectorsFourCycleBatch9.ok19)
    (gramVChunk_sound GramVectorsFourCycleBatch9.ok20)))
    (forall_append (gramVChunk_sound GramVectorsFourCycleBatch9.ok21)
    (forall_append (gramVChunk_sound GramVectorsFourCycleBatch9.ok22)
    (gramVChunk_sound GramVectorsFourCycleBatch9.ok23))))))

def rows10 : List Nat :=
  ((((GramVectorsFourCycleBatch10.idx0 ++ GramVectorsFourCycleBatch10.idx1) ++ (GramVectorsFourCycleBatch10.idx2 ++ GramVectorsFourCycleBatch10.idx3)) ++ ((GramVectorsFourCycleBatch10.idx4 ++ GramVectorsFourCycleBatch10.idx5) ++ (GramVectorsFourCycleBatch10.idx6 ++ (GramVectorsFourCycleBatch10.idx7 ++ GramVectorsFourCycleBatch10.idx8)))) ++ (((GramVectorsFourCycleBatch10.idx9 ++ GramVectorsFourCycleBatch10.idx10) ++ (GramVectorsFourCycleBatch10.idx11 ++ GramVectorsFourCycleBatch10.idx12)) ++ ((GramVectorsFourCycleBatch10.idx13 ++ GramVectorsFourCycleBatch10.idx14) ++ (GramVectorsFourCycleBatch10.idx15 ++ (GramVectorsFourCycleBatch10.idx16 ++ GramVectorsFourCycleBatch10.idx17)))))

theorem sound10 : ∀ i ∈ rows10, GramVecInfeasible gpar11c (entry tab11 i) :=
  (forall_append (forall_append (forall_append (forall_append (gramVChunk_sound GramVectorsFourCycleBatch10.ok0)
    (gramVChunk_sound GramVectorsFourCycleBatch10.ok1))
    (forall_append (gramVChunk_sound GramVectorsFourCycleBatch10.ok2)
    (gramVChunk_sound GramVectorsFourCycleBatch10.ok3)))
    (forall_append (forall_append (gramVChunk_sound GramVectorsFourCycleBatch10.ok4)
    (gramVChunk_sound GramVectorsFourCycleBatch10.ok5))
    (forall_append (gramVChunk_sound GramVectorsFourCycleBatch10.ok6)
    (forall_append (gramVChunk_sound GramVectorsFourCycleBatch10.ok7)
    (gramVChunk_sound GramVectorsFourCycleBatch10.ok8)))))
    (forall_append (forall_append (forall_append (gramVChunk_sound GramVectorsFourCycleBatch10.ok9)
    (gramVChunk_sound GramVectorsFourCycleBatch10.ok10))
    (forall_append (gramVChunk_sound GramVectorsFourCycleBatch10.ok11)
    (gramVChunk_sound GramVectorsFourCycleBatch10.ok12)))
    (forall_append (forall_append (gramVChunk_sound GramVectorsFourCycleBatch10.ok13)
    (gramVChunk_sound GramVectorsFourCycleBatch10.ok14))
    (forall_append (gramVChunk_sound GramVectorsFourCycleBatch10.ok15)
    (forall_append (gramVChunk_sound GramVectorsFourCycleBatch10.ok16)
    (gramVChunk_sound GramVectorsFourCycleBatch10.ok17))))))

def rows11 : List Nat :=
  ((((GramVectorsFourCycleBatch11.idx0 ++ GramVectorsFourCycleBatch11.idx1) ++ (GramVectorsFourCycleBatch11.idx2 ++ GramVectorsFourCycleBatch11.idx3)) ++ ((GramVectorsFourCycleBatch11.idx4 ++ GramVectorsFourCycleBatch11.idx5) ++ (GramVectorsFourCycleBatch11.idx6 ++ (GramVectorsFourCycleBatch11.idx7 ++ GramVectorsFourCycleBatch11.idx8)))) ++ (((GramVectorsFourCycleBatch11.idx9 ++ GramVectorsFourCycleBatch11.idx10) ++ (GramVectorsFourCycleBatch11.idx11 ++ GramVectorsFourCycleBatch11.idx12)) ++ ((GramVectorsFourCycleBatch11.idx13 ++ GramVectorsFourCycleBatch11.idx14) ++ (GramVectorsFourCycleBatch11.idx15 ++ (GramVectorsFourCycleBatch11.idx16 ++ GramVectorsFourCycleBatch11.idx17)))))

theorem sound11 : ∀ i ∈ rows11, GramVecInfeasible gpar11c (entry tab11 i) :=
  (forall_append (forall_append (forall_append (forall_append (gramVChunk_sound GramVectorsFourCycleBatch11.ok0)
    (gramVChunk_sound GramVectorsFourCycleBatch11.ok1))
    (forall_append (gramVChunk_sound GramVectorsFourCycleBatch11.ok2)
    (gramVChunk_sound GramVectorsFourCycleBatch11.ok3)))
    (forall_append (forall_append (gramVChunk_sound GramVectorsFourCycleBatch11.ok4)
    (gramVChunk_sound GramVectorsFourCycleBatch11.ok5))
    (forall_append (gramVChunk_sound GramVectorsFourCycleBatch11.ok6)
    (forall_append (gramVChunk_sound GramVectorsFourCycleBatch11.ok7)
    (gramVChunk_sound GramVectorsFourCycleBatch11.ok8)))))
    (forall_append (forall_append (forall_append (gramVChunk_sound GramVectorsFourCycleBatch11.ok9)
    (gramVChunk_sound GramVectorsFourCycleBatch11.ok10))
    (forall_append (gramVChunk_sound GramVectorsFourCycleBatch11.ok11)
    (gramVChunk_sound GramVectorsFourCycleBatch11.ok12)))
    (forall_append (forall_append (gramVChunk_sound GramVectorsFourCycleBatch11.ok13)
    (gramVChunk_sound GramVectorsFourCycleBatch11.ok14))
    (forall_append (gramVChunk_sound GramVectorsFourCycleBatch11.ok15)
    (forall_append (gramVChunk_sound GramVectorsFourCycleBatch11.ok16)
    (gramVChunk_sound GramVectorsFourCycleBatch11.ok17))))))

def rows12 : List Nat :=
  (((GramVectorsFourCycleBatch12.idx0 ++ GramVectorsFourCycleBatch12.idx1) ++ (GramVectorsFourCycleBatch12.idx2 ++ (GramVectorsFourCycleBatch12.idx3 ++ GramVectorsFourCycleBatch12.idx4))) ++ ((GramVectorsFourCycleBatch12.idx5 ++ (GramVectorsFourCycleBatch12.idx6 ++ GramVectorsFourCycleBatch12.idx7)) ++ (GramVectorsFourCycleBatch12.idx8 ++ (GramVectorsFourCycleBatch12.idx9 ++ GramVectorsFourCycleBatch12.idx10))))

theorem sound12 : ∀ i ∈ rows12, GramVecInfeasible gpar11c (entry tab11 i) :=
  (forall_append (forall_append (forall_append (gramVChunk_sound GramVectorsFourCycleBatch12.ok0)
    (gramVChunk_sound GramVectorsFourCycleBatch12.ok1))
    (forall_append (gramVChunk_sound GramVectorsFourCycleBatch12.ok2)
    (forall_append (gramVChunk_sound GramVectorsFourCycleBatch12.ok3)
    (gramVChunk_sound GramVectorsFourCycleBatch12.ok4))))
    (forall_append (forall_append (gramVChunk_sound GramVectorsFourCycleBatch12.ok5)
    (forall_append (gramVChunk_sound GramVectorsFourCycleBatch12.ok6)
    (gramVChunk_sound GramVectorsFourCycleBatch12.ok7)))
    (forall_append (gramVChunk_sound GramVectorsFourCycleBatch12.ok8)
    (forall_append (gramVChunk_sound GramVectorsFourCycleBatch12.ok9)
    (gramVChunk_sound GramVectorsFourCycleBatch12.ok10)))))

def rows13 : List Nat :=
  (((GramVectorsFourCycleBatch13.idx0 ++ GramVectorsFourCycleBatch13.idx1) ++ (GramVectorsFourCycleBatch13.idx2 ++ (GramVectorsFourCycleBatch13.idx3 ++ GramVectorsFourCycleBatch13.idx4))) ++ ((GramVectorsFourCycleBatch13.idx5 ++ (GramVectorsFourCycleBatch13.idx6 ++ GramVectorsFourCycleBatch13.idx7)) ++ (GramVectorsFourCycleBatch13.idx8 ++ (GramVectorsFourCycleBatch13.idx9 ++ GramVectorsFourCycleBatch13.idx10))))

theorem sound13 : ∀ i ∈ rows13, GramVecInfeasible gpar11c (entry tab11 i) :=
  (forall_append (forall_append (forall_append (gramVChunk_sound GramVectorsFourCycleBatch13.ok0)
    (gramVChunk_sound GramVectorsFourCycleBatch13.ok1))
    (forall_append (gramVChunk_sound GramVectorsFourCycleBatch13.ok2)
    (forall_append (gramVChunk_sound GramVectorsFourCycleBatch13.ok3)
    (gramVChunk_sound GramVectorsFourCycleBatch13.ok4))))
    (forall_append (forall_append (gramVChunk_sound GramVectorsFourCycleBatch13.ok5)
    (forall_append (gramVChunk_sound GramVectorsFourCycleBatch13.ok6)
    (gramVChunk_sound GramVectorsFourCycleBatch13.ok7)))
    (forall_append (gramVChunk_sound GramVectorsFourCycleBatch13.ok8)
    (forall_append (gramVChunk_sound GramVectorsFourCycleBatch13.ok9)
    (gramVChunk_sound GramVectorsFourCycleBatch13.ok10)))))

end GramVectorsFourCycleRows11

def gramvcIdx11 : List Nat :=
  (((GramVectorsFourCycleRows11.rows0 ++ (GramVectorsFourCycleRows11.rows1 ++ GramVectorsFourCycleRows11.rows2)) ++ ((GramVectorsFourCycleRows11.rows3 ++ GramVectorsFourCycleRows11.rows4) ++ (GramVectorsFourCycleRows11.rows5 ++ GramVectorsFourCycleRows11.rows6))) ++ ((GramVectorsFourCycleRows11.rows7 ++ (GramVectorsFourCycleRows11.rows8 ++ GramVectorsFourCycleRows11.rows9)) ++ ((GramVectorsFourCycleRows11.rows10 ++ GramVectorsFourCycleRows11.rows11) ++ (GramVectorsFourCycleRows11.rows12 ++ GramVectorsFourCycleRows11.rows13))))

theorem gramvc11 : ∀ i ∈ gramvcIdx11, GramVecInfeasible gpar11c (entry tab11 i) :=
  (forall_append (forall_append (forall_append GramVectorsFourCycleRows11.sound0
    (forall_append GramVectorsFourCycleRows11.sound1
    GramVectorsFourCycleRows11.sound2))
    (forall_append (forall_append GramVectorsFourCycleRows11.sound3
    GramVectorsFourCycleRows11.sound4)
    (forall_append GramVectorsFourCycleRows11.sound5
    GramVectorsFourCycleRows11.sound6)))
    (forall_append (forall_append GramVectorsFourCycleRows11.sound7
    (forall_append GramVectorsFourCycleRows11.sound8
    GramVectorsFourCycleRows11.sound9))
    (forall_append (forall_append GramVectorsFourCycleRows11.sound10
    GramVectorsFourCycleRows11.sound11)
    (forall_append GramVectorsFourCycleRows11.sound12
    GramVectorsFourCycleRows11.sound13))))

end LinePackings.Certificates.Map
