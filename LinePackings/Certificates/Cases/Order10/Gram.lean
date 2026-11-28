module

public import LinePackings.Certificates.Map.GramSound
public import LinePackings.Certificates.Cases.Order10.GramBatch0
public import LinePackings.Certificates.Cases.Order10.GramBatch1
public import LinePackings.Certificates.Cases.Order10.GramBatch2
public import LinePackings.Certificates.Cases.Order10.GramBatch3
public import LinePackings.Certificates.Cases.Order10.GramBatch4
public import LinePackings.Certificates.Cases.Order10.GramBatch5
public import LinePackings.Certificates.Cases.Order10.GramBatch6
public import LinePackings.Certificates.Cases.Order10.GramBatch7

/-! # Checked Gram certificates for 10 lines

-/

@[expose] public section

namespace LinePackings.Certificates.Map
open LinePackings.Census.PackedDisk LinePackings.Certificates.Cases.Order10 LinePackings

namespace GramRows10

def rows0 : List Nat :=
  ((((GramBatch0.idx0 ++ (GramBatch0.idx1 ++ GramBatch0.idx2)) ++ ((GramBatch0.idx3 ++ GramBatch0.idx4) ++ (GramBatch0.idx5 ++ GramBatch0.idx6))) ++ (((GramBatch0.idx7 ++ GramBatch0.idx8) ++ (GramBatch0.idx9 ++ GramBatch0.idx10)) ++ ((GramBatch0.idx11 ++ GramBatch0.idx12) ++ (GramBatch0.idx13 ++ GramBatch0.idx14)))) ++ (((GramBatch0.idx15 ++ (GramBatch0.idx16 ++ GramBatch0.idx17)) ++ ((GramBatch0.idx18 ++ GramBatch0.idx19) ++ (GramBatch0.idx20 ++ GramBatch0.idx21))) ++ (((GramBatch0.idx22 ++ GramBatch0.idx23) ++ (GramBatch0.idx24 ++ GramBatch0.idx25)) ++ ((GramBatch0.idx26 ++ GramBatch0.idx27) ++ (GramBatch0.idx28 ++ GramBatch0.idx29)))))

theorem sound0 : ∀ i ∈ rows0, GramInfeasible gpar10 (entry tab10 i) :=
  (forall_append (forall_append (forall_append (forall_append (gramChunk_sound GramBatch0.ok0)
    (forall_append (gramChunk_sound GramBatch0.ok1)
    (gramChunk_sound GramBatch0.ok2)))
    (forall_append (forall_append (gramChunk_sound GramBatch0.ok3)
    (gramChunk_sound GramBatch0.ok4))
    (forall_append (gramChunk_sound GramBatch0.ok5)
    (gramChunk_sound GramBatch0.ok6))))
    (forall_append (forall_append (forall_append (gramChunk_sound GramBatch0.ok7)
    (gramChunk_sound GramBatch0.ok8))
    (forall_append (gramChunk_sound GramBatch0.ok9)
    (gramChunk_sound GramBatch0.ok10)))
    (forall_append (forall_append (gramChunk_sound GramBatch0.ok11)
    (gramChunk_sound GramBatch0.ok12))
    (forall_append (gramChunk_sound GramBatch0.ok13)
    (gramChunk_sound GramBatch0.ok14)))))
    (forall_append (forall_append (forall_append (gramChunk_sound GramBatch0.ok15)
    (forall_append (gramChunk_sound GramBatch0.ok16)
    (gramChunk_sound GramBatch0.ok17)))
    (forall_append (forall_append (gramChunk_sound GramBatch0.ok18)
    (gramChunk_sound GramBatch0.ok19))
    (forall_append (gramChunk_sound GramBatch0.ok20)
    (gramChunk_sound GramBatch0.ok21))))
    (forall_append (forall_append (forall_append (gramChunk_sound GramBatch0.ok22)
    (gramChunk_sound GramBatch0.ok23))
    (forall_append (gramChunk_sound GramBatch0.ok24)
    (gramChunk_sound GramBatch0.ok25)))
    (forall_append (forall_append (gramChunk_sound GramBatch0.ok26)
    (gramChunk_sound GramBatch0.ok27))
    (forall_append (gramChunk_sound GramBatch0.ok28)
    (gramChunk_sound GramBatch0.ok29))))))

def rows1 : List Nat :=
  ((((GramBatch1.idx0 ++ (GramBatch1.idx1 ++ GramBatch1.idx2)) ++ ((GramBatch1.idx3 ++ GramBatch1.idx4) ++ (GramBatch1.idx5 ++ GramBatch1.idx6))) ++ ((GramBatch1.idx7 ++ (GramBatch1.idx8 ++ GramBatch1.idx9)) ++ ((GramBatch1.idx10 ++ GramBatch1.idx11) ++ (GramBatch1.idx12 ++ GramBatch1.idx13)))) ++ (((GramBatch1.idx14 ++ (GramBatch1.idx15 ++ GramBatch1.idx16)) ++ ((GramBatch1.idx17 ++ GramBatch1.idx18) ++ (GramBatch1.idx19 ++ GramBatch1.idx20))) ++ ((GramBatch1.idx21 ++ (GramBatch1.idx22 ++ GramBatch1.idx23)) ++ ((GramBatch1.idx24 ++ GramBatch1.idx25) ++ (GramBatch1.idx26 ++ GramBatch1.idx27)))))

theorem sound1 : ∀ i ∈ rows1, GramInfeasible gpar10 (entry tab10 i) :=
  (forall_append (forall_append (forall_append (forall_append (gramChunk_sound GramBatch1.ok0)
    (forall_append (gramChunk_sound GramBatch1.ok1)
    (gramChunk_sound GramBatch1.ok2)))
    (forall_append (forall_append (gramChunk_sound GramBatch1.ok3)
    (gramChunk_sound GramBatch1.ok4))
    (forall_append (gramChunk_sound GramBatch1.ok5)
    (gramChunk_sound GramBatch1.ok6))))
    (forall_append (forall_append (gramChunk_sound GramBatch1.ok7)
    (forall_append (gramChunk_sound GramBatch1.ok8)
    (gramChunk_sound GramBatch1.ok9)))
    (forall_append (forall_append (gramChunk_sound GramBatch1.ok10)
    (gramChunk_sound GramBatch1.ok11))
    (forall_append (gramChunk_sound GramBatch1.ok12)
    (gramChunk_sound GramBatch1.ok13)))))
    (forall_append (forall_append (forall_append (gramChunk_sound GramBatch1.ok14)
    (forall_append (gramChunk_sound GramBatch1.ok15)
    (gramChunk_sound GramBatch1.ok16)))
    (forall_append (forall_append (gramChunk_sound GramBatch1.ok17)
    (gramChunk_sound GramBatch1.ok18))
    (forall_append (gramChunk_sound GramBatch1.ok19)
    (gramChunk_sound GramBatch1.ok20))))
    (forall_append (forall_append (gramChunk_sound GramBatch1.ok21)
    (forall_append (gramChunk_sound GramBatch1.ok22)
    (gramChunk_sound GramBatch1.ok23)))
    (forall_append (forall_append (gramChunk_sound GramBatch1.ok24)
    (gramChunk_sound GramBatch1.ok25))
    (forall_append (gramChunk_sound GramBatch1.ok26)
    (gramChunk_sound GramBatch1.ok27))))))

def rows2 : List Nat :=
  ((((GramBatch2.idx0 ++ (GramBatch2.idx1 ++ GramBatch2.idx2)) ++ ((GramBatch2.idx3 ++ GramBatch2.idx4) ++ (GramBatch2.idx5 ++ GramBatch2.idx6))) ++ ((GramBatch2.idx7 ++ (GramBatch2.idx8 ++ GramBatch2.idx9)) ++ ((GramBatch2.idx10 ++ GramBatch2.idx11) ++ (GramBatch2.idx12 ++ GramBatch2.idx13)))) ++ (((GramBatch2.idx14 ++ (GramBatch2.idx15 ++ GramBatch2.idx16)) ++ ((GramBatch2.idx17 ++ GramBatch2.idx18) ++ (GramBatch2.idx19 ++ GramBatch2.idx20))) ++ (((GramBatch2.idx21 ++ GramBatch2.idx22) ++ (GramBatch2.idx23 ++ GramBatch2.idx24)) ++ ((GramBatch2.idx25 ++ GramBatch2.idx26) ++ (GramBatch2.idx27 ++ GramBatch2.idx28)))))

theorem sound2 : ∀ i ∈ rows2, GramInfeasible gpar10 (entry tab10 i) :=
  (forall_append (forall_append (forall_append (forall_append (gramChunk_sound GramBatch2.ok0)
    (forall_append (gramChunk_sound GramBatch2.ok1)
    (gramChunk_sound GramBatch2.ok2)))
    (forall_append (forall_append (gramChunk_sound GramBatch2.ok3)
    (gramChunk_sound GramBatch2.ok4))
    (forall_append (gramChunk_sound GramBatch2.ok5)
    (gramChunk_sound GramBatch2.ok6))))
    (forall_append (forall_append (gramChunk_sound GramBatch2.ok7)
    (forall_append (gramChunk_sound GramBatch2.ok8)
    (gramChunk_sound GramBatch2.ok9)))
    (forall_append (forall_append (gramChunk_sound GramBatch2.ok10)
    (gramChunk_sound GramBatch2.ok11))
    (forall_append (gramChunk_sound GramBatch2.ok12)
    (gramChunk_sound GramBatch2.ok13)))))
    (forall_append (forall_append (forall_append (gramChunk_sound GramBatch2.ok14)
    (forall_append (gramChunk_sound GramBatch2.ok15)
    (gramChunk_sound GramBatch2.ok16)))
    (forall_append (forall_append (gramChunk_sound GramBatch2.ok17)
    (gramChunk_sound GramBatch2.ok18))
    (forall_append (gramChunk_sound GramBatch2.ok19)
    (gramChunk_sound GramBatch2.ok20))))
    (forall_append (forall_append (forall_append (gramChunk_sound GramBatch2.ok21)
    (gramChunk_sound GramBatch2.ok22))
    (forall_append (gramChunk_sound GramBatch2.ok23)
    (gramChunk_sound GramBatch2.ok24)))
    (forall_append (forall_append (gramChunk_sound GramBatch2.ok25)
    (gramChunk_sound GramBatch2.ok26))
    (forall_append (gramChunk_sound GramBatch2.ok27)
    (gramChunk_sound GramBatch2.ok28))))))

def rows3 : List Nat :=
  ((((GramBatch3.idx0 ++ (GramBatch3.idx1 ++ GramBatch3.idx2)) ++ ((GramBatch3.idx3 ++ GramBatch3.idx4) ++ (GramBatch3.idx5 ++ GramBatch3.idx6))) ++ ((GramBatch3.idx7 ++ (GramBatch3.idx8 ++ GramBatch3.idx9)) ++ ((GramBatch3.idx10 ++ GramBatch3.idx11) ++ (GramBatch3.idx12 ++ GramBatch3.idx13)))) ++ (((GramBatch3.idx14 ++ (GramBatch3.idx15 ++ GramBatch3.idx16)) ++ ((GramBatch3.idx17 ++ GramBatch3.idx18) ++ (GramBatch3.idx19 ++ GramBatch3.idx20))) ++ (((GramBatch3.idx21 ++ GramBatch3.idx22) ++ (GramBatch3.idx23 ++ GramBatch3.idx24)) ++ ((GramBatch3.idx25 ++ GramBatch3.idx26) ++ (GramBatch3.idx27 ++ GramBatch3.idx28)))))

theorem sound3 : ∀ i ∈ rows3, GramInfeasible gpar10 (entry tab10 i) :=
  (forall_append (forall_append (forall_append (forall_append (gramChunk_sound GramBatch3.ok0)
    (forall_append (gramChunk_sound GramBatch3.ok1)
    (gramChunk_sound GramBatch3.ok2)))
    (forall_append (forall_append (gramChunk_sound GramBatch3.ok3)
    (gramChunk_sound GramBatch3.ok4))
    (forall_append (gramChunk_sound GramBatch3.ok5)
    (gramChunk_sound GramBatch3.ok6))))
    (forall_append (forall_append (gramChunk_sound GramBatch3.ok7)
    (forall_append (gramChunk_sound GramBatch3.ok8)
    (gramChunk_sound GramBatch3.ok9)))
    (forall_append (forall_append (gramChunk_sound GramBatch3.ok10)
    (gramChunk_sound GramBatch3.ok11))
    (forall_append (gramChunk_sound GramBatch3.ok12)
    (gramChunk_sound GramBatch3.ok13)))))
    (forall_append (forall_append (forall_append (gramChunk_sound GramBatch3.ok14)
    (forall_append (gramChunk_sound GramBatch3.ok15)
    (gramChunk_sound GramBatch3.ok16)))
    (forall_append (forall_append (gramChunk_sound GramBatch3.ok17)
    (gramChunk_sound GramBatch3.ok18))
    (forall_append (gramChunk_sound GramBatch3.ok19)
    (gramChunk_sound GramBatch3.ok20))))
    (forall_append (forall_append (forall_append (gramChunk_sound GramBatch3.ok21)
    (gramChunk_sound GramBatch3.ok22))
    (forall_append (gramChunk_sound GramBatch3.ok23)
    (gramChunk_sound GramBatch3.ok24)))
    (forall_append (forall_append (gramChunk_sound GramBatch3.ok25)
    (gramChunk_sound GramBatch3.ok26))
    (forall_append (gramChunk_sound GramBatch3.ok27)
    (gramChunk_sound GramBatch3.ok28))))))

def rows4 : List Nat :=
  ((((GramBatch4.idx0 ++ (GramBatch4.idx1 ++ GramBatch4.idx2)) ++ ((GramBatch4.idx3 ++ GramBatch4.idx4) ++ (GramBatch4.idx5 ++ GramBatch4.idx6))) ++ (((GramBatch4.idx7 ++ GramBatch4.idx8) ++ (GramBatch4.idx9 ++ GramBatch4.idx10)) ++ ((GramBatch4.idx11 ++ GramBatch4.idx12) ++ (GramBatch4.idx13 ++ GramBatch4.idx14)))) ++ (((GramBatch4.idx15 ++ (GramBatch4.idx16 ++ GramBatch4.idx17)) ++ ((GramBatch4.idx18 ++ GramBatch4.idx19) ++ (GramBatch4.idx20 ++ GramBatch4.idx21))) ++ (((GramBatch4.idx22 ++ GramBatch4.idx23) ++ (GramBatch4.idx24 ++ GramBatch4.idx25)) ++ ((GramBatch4.idx26 ++ GramBatch4.idx27) ++ (GramBatch4.idx28 ++ GramBatch4.idx29)))))

theorem sound4 : ∀ i ∈ rows4, GramInfeasible gpar10 (entry tab10 i) :=
  (forall_append (forall_append (forall_append (forall_append (gramChunk_sound GramBatch4.ok0)
    (forall_append (gramChunk_sound GramBatch4.ok1)
    (gramChunk_sound GramBatch4.ok2)))
    (forall_append (forall_append (gramChunk_sound GramBatch4.ok3)
    (gramChunk_sound GramBatch4.ok4))
    (forall_append (gramChunk_sound GramBatch4.ok5)
    (gramChunk_sound GramBatch4.ok6))))
    (forall_append (forall_append (forall_append (gramChunk_sound GramBatch4.ok7)
    (gramChunk_sound GramBatch4.ok8))
    (forall_append (gramChunk_sound GramBatch4.ok9)
    (gramChunk_sound GramBatch4.ok10)))
    (forall_append (forall_append (gramChunk_sound GramBatch4.ok11)
    (gramChunk_sound GramBatch4.ok12))
    (forall_append (gramChunk_sound GramBatch4.ok13)
    (gramChunk_sound GramBatch4.ok14)))))
    (forall_append (forall_append (forall_append (gramChunk_sound GramBatch4.ok15)
    (forall_append (gramChunk_sound GramBatch4.ok16)
    (gramChunk_sound GramBatch4.ok17)))
    (forall_append (forall_append (gramChunk_sound GramBatch4.ok18)
    (gramChunk_sound GramBatch4.ok19))
    (forall_append (gramChunk_sound GramBatch4.ok20)
    (gramChunk_sound GramBatch4.ok21))))
    (forall_append (forall_append (forall_append (gramChunk_sound GramBatch4.ok22)
    (gramChunk_sound GramBatch4.ok23))
    (forall_append (gramChunk_sound GramBatch4.ok24)
    (gramChunk_sound GramBatch4.ok25)))
    (forall_append (forall_append (gramChunk_sound GramBatch4.ok26)
    (gramChunk_sound GramBatch4.ok27))
    (forall_append (gramChunk_sound GramBatch4.ok28)
    (gramChunk_sound GramBatch4.ok29))))))

def rows5 : List Nat :=
  ((((GramBatch5.idx0 ++ (GramBatch5.idx1 ++ GramBatch5.idx2)) ++ ((GramBatch5.idx3 ++ GramBatch5.idx4) ++ (GramBatch5.idx5 ++ GramBatch5.idx6))) ++ ((GramBatch5.idx7 ++ (GramBatch5.idx8 ++ GramBatch5.idx9)) ++ ((GramBatch5.idx10 ++ GramBatch5.idx11) ++ (GramBatch5.idx12 ++ GramBatch5.idx13)))) ++ (((GramBatch5.idx14 ++ (GramBatch5.idx15 ++ GramBatch5.idx16)) ++ ((GramBatch5.idx17 ++ GramBatch5.idx18) ++ (GramBatch5.idx19 ++ GramBatch5.idx20))) ++ (((GramBatch5.idx21 ++ GramBatch5.idx22) ++ (GramBatch5.idx23 ++ GramBatch5.idx24)) ++ ((GramBatch5.idx25 ++ GramBatch5.idx26) ++ (GramBatch5.idx27 ++ GramBatch5.idx28)))))

theorem sound5 : ∀ i ∈ rows5, GramInfeasible gpar10 (entry tab10 i) :=
  (forall_append (forall_append (forall_append (forall_append (gramChunk_sound GramBatch5.ok0)
    (forall_append (gramChunk_sound GramBatch5.ok1)
    (gramChunk_sound GramBatch5.ok2)))
    (forall_append (forall_append (gramChunk_sound GramBatch5.ok3)
    (gramChunk_sound GramBatch5.ok4))
    (forall_append (gramChunk_sound GramBatch5.ok5)
    (gramChunk_sound GramBatch5.ok6))))
    (forall_append (forall_append (gramChunk_sound GramBatch5.ok7)
    (forall_append (gramChunk_sound GramBatch5.ok8)
    (gramChunk_sound GramBatch5.ok9)))
    (forall_append (forall_append (gramChunk_sound GramBatch5.ok10)
    (gramChunk_sound GramBatch5.ok11))
    (forall_append (gramChunk_sound GramBatch5.ok12)
    (gramChunk_sound GramBatch5.ok13)))))
    (forall_append (forall_append (forall_append (gramChunk_sound GramBatch5.ok14)
    (forall_append (gramChunk_sound GramBatch5.ok15)
    (gramChunk_sound GramBatch5.ok16)))
    (forall_append (forall_append (gramChunk_sound GramBatch5.ok17)
    (gramChunk_sound GramBatch5.ok18))
    (forall_append (gramChunk_sound GramBatch5.ok19)
    (gramChunk_sound GramBatch5.ok20))))
    (forall_append (forall_append (forall_append (gramChunk_sound GramBatch5.ok21)
    (gramChunk_sound GramBatch5.ok22))
    (forall_append (gramChunk_sound GramBatch5.ok23)
    (gramChunk_sound GramBatch5.ok24)))
    (forall_append (forall_append (gramChunk_sound GramBatch5.ok25)
    (gramChunk_sound GramBatch5.ok26))
    (forall_append (gramChunk_sound GramBatch5.ok27)
    (gramChunk_sound GramBatch5.ok28))))))

def rows6 : List Nat :=
  ((((GramBatch6.idx0 ++ (GramBatch6.idx1 ++ GramBatch6.idx2)) ++ (GramBatch6.idx3 ++ (GramBatch6.idx4 ++ GramBatch6.idx5))) ++ ((GramBatch6.idx6 ++ (GramBatch6.idx7 ++ GramBatch6.idx8)) ++ ((GramBatch6.idx9 ++ GramBatch6.idx10) ++ (GramBatch6.idx11 ++ GramBatch6.idx12)))) ++ (((GramBatch6.idx13 ++ (GramBatch6.idx14 ++ GramBatch6.idx15)) ++ ((GramBatch6.idx16 ++ GramBatch6.idx17) ++ (GramBatch6.idx18 ++ GramBatch6.idx19))) ++ ((GramBatch6.idx20 ++ (GramBatch6.idx21 ++ GramBatch6.idx22)) ++ ((GramBatch6.idx23 ++ GramBatch6.idx24) ++ (GramBatch6.idx25 ++ GramBatch6.idx26)))))

theorem sound6 : ∀ i ∈ rows6, GramInfeasible gpar10 (entry tab10 i) :=
  (forall_append (forall_append (forall_append (forall_append (gramChunk_sound GramBatch6.ok0)
    (forall_append (gramChunk_sound GramBatch6.ok1)
    (gramChunk_sound GramBatch6.ok2)))
    (forall_append (gramChunk_sound GramBatch6.ok3)
    (forall_append (gramChunk_sound GramBatch6.ok4)
    (gramChunk_sound GramBatch6.ok5))))
    (forall_append (forall_append (gramChunk_sound GramBatch6.ok6)
    (forall_append (gramChunk_sound GramBatch6.ok7)
    (gramChunk_sound GramBatch6.ok8)))
    (forall_append (forall_append (gramChunk_sound GramBatch6.ok9)
    (gramChunk_sound GramBatch6.ok10))
    (forall_append (gramChunk_sound GramBatch6.ok11)
    (gramChunk_sound GramBatch6.ok12)))))
    (forall_append (forall_append (forall_append (gramChunk_sound GramBatch6.ok13)
    (forall_append (gramChunk_sound GramBatch6.ok14)
    (gramChunk_sound GramBatch6.ok15)))
    (forall_append (forall_append (gramChunk_sound GramBatch6.ok16)
    (gramChunk_sound GramBatch6.ok17))
    (forall_append (gramChunk_sound GramBatch6.ok18)
    (gramChunk_sound GramBatch6.ok19))))
    (forall_append (forall_append (gramChunk_sound GramBatch6.ok20)
    (forall_append (gramChunk_sound GramBatch6.ok21)
    (gramChunk_sound GramBatch6.ok22)))
    (forall_append (forall_append (gramChunk_sound GramBatch6.ok23)
    (gramChunk_sound GramBatch6.ok24))
    (forall_append (gramChunk_sound GramBatch6.ok25)
    (gramChunk_sound GramBatch6.ok26))))))

def rows7 : List Nat :=
  (((GramBatch7.idx0 ++ (GramBatch7.idx1 ++ GramBatch7.idx2)) ++ (GramBatch7.idx3 ++ (GramBatch7.idx4 ++ GramBatch7.idx5))) ++ ((GramBatch7.idx6 ++ (GramBatch7.idx7 ++ GramBatch7.idx8)) ++ (GramBatch7.idx9 ++ (GramBatch7.idx10 ++ GramBatch7.idx11))))

theorem sound7 : ∀ i ∈ rows7, GramInfeasible gpar10 (entry tab10 i) :=
  (forall_append (forall_append (forall_append (gramChunk_sound GramBatch7.ok0)
    (forall_append (gramChunk_sound GramBatch7.ok1)
    (gramChunk_sound GramBatch7.ok2)))
    (forall_append (gramChunk_sound GramBatch7.ok3)
    (forall_append (gramChunk_sound GramBatch7.ok4)
    (gramChunk_sound GramBatch7.ok5))))
    (forall_append (forall_append (gramChunk_sound GramBatch7.ok6)
    (forall_append (gramChunk_sound GramBatch7.ok7)
    (gramChunk_sound GramBatch7.ok8)))
    (forall_append (gramChunk_sound GramBatch7.ok9)
    (forall_append (gramChunk_sound GramBatch7.ok10)
    (gramChunk_sound GramBatch7.ok11)))))

end GramRows10

def gramIdx10 : List Nat :=
  (((GramRows10.rows0 ++ GramRows10.rows1) ++ (GramRows10.rows2 ++ GramRows10.rows3)) ++ ((GramRows10.rows4 ++ GramRows10.rows5) ++ (GramRows10.rows6 ++ GramRows10.rows7)))

theorem gram10 : ∀ i ∈ gramIdx10, GramInfeasible gpar10 (entry tab10 i) :=
  (forall_append (forall_append (forall_append GramRows10.sound0
    GramRows10.sound1)
    (forall_append GramRows10.sound2
    GramRows10.sound3))
    (forall_append (forall_append GramRows10.sound4
    GramRows10.sound5)
    (forall_append GramRows10.sound6
    GramRows10.sound7)))

end LinePackings.Certificates.Map
