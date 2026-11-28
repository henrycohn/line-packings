module

public import LinePackings.Certificates.Map.GramVecSound
public import LinePackings.Certificates.Cases.Order11.GramOrientFourCycleBatch0
public import LinePackings.Certificates.Cases.Order11.GramOrientFourCycleBatch1
public import LinePackings.Certificates.Cases.Order11.GramOrientFourCycleBatch2
public import LinePackings.Certificates.Cases.Order11.GramOrientFourCycleBatch3

/-! # Checked GramOrientFourCycle certificates for 11 lines

-/

@[expose] public section

namespace LinePackings.Certificates.Map
open LinePackings.Census.PackedDisk LinePackings.Certificates.Cases.Order11 LinePackings

namespace GramOrientFourCycleRows11

def rows0 : List Nat :=
  ((((GramOrientFourCycleBatch0.idx0 ++ GramOrientFourCycleBatch0.idx1) ++ (GramOrientFourCycleBatch0.idx2 ++ (GramOrientFourCycleBatch0.idx3 ++ GramOrientFourCycleBatch0.idx4))) ++ ((GramOrientFourCycleBatch0.idx5 ++ GramOrientFourCycleBatch0.idx6) ++ (GramOrientFourCycleBatch0.idx7 ++ (GramOrientFourCycleBatch0.idx8 ++ GramOrientFourCycleBatch0.idx9)))) ++ (((GramOrientFourCycleBatch0.idx10 ++ GramOrientFourCycleBatch0.idx11) ++ (GramOrientFourCycleBatch0.idx12 ++ (GramOrientFourCycleBatch0.idx13 ++ GramOrientFourCycleBatch0.idx14))) ++ ((GramOrientFourCycleBatch0.idx15 ++ GramOrientFourCycleBatch0.idx16) ++ (GramOrientFourCycleBatch0.idx17 ++ (GramOrientFourCycleBatch0.idx18 ++ GramOrientFourCycleBatch0.idx19)))))

theorem sound0 : ∀ i ∈ rows0, GramOrientInfeasible gpar11c (entry tab11 i) :=
  (forall_append (forall_append (forall_append (forall_append (gramOChunk_sound GramOrientFourCycleBatch0.ok0)
    (gramOChunk_sound GramOrientFourCycleBatch0.ok1))
    (forall_append (gramOChunk_sound GramOrientFourCycleBatch0.ok2)
    (forall_append (gramOChunk_sound GramOrientFourCycleBatch0.ok3)
    (gramOChunk_sound GramOrientFourCycleBatch0.ok4))))
    (forall_append (forall_append (gramOChunk_sound GramOrientFourCycleBatch0.ok5)
    (gramOChunk_sound GramOrientFourCycleBatch0.ok6))
    (forall_append (gramOChunk_sound GramOrientFourCycleBatch0.ok7)
    (forall_append (gramOChunk_sound GramOrientFourCycleBatch0.ok8)
    (gramOChunk_sound GramOrientFourCycleBatch0.ok9)))))
    (forall_append (forall_append (forall_append (gramOChunk_sound GramOrientFourCycleBatch0.ok10)
    (gramOChunk_sound GramOrientFourCycleBatch0.ok11))
    (forall_append (gramOChunk_sound GramOrientFourCycleBatch0.ok12)
    (forall_append (gramOChunk_sound GramOrientFourCycleBatch0.ok13)
    (gramOChunk_sound GramOrientFourCycleBatch0.ok14))))
    (forall_append (forall_append (gramOChunk_sound GramOrientFourCycleBatch0.ok15)
    (gramOChunk_sound GramOrientFourCycleBatch0.ok16))
    (forall_append (gramOChunk_sound GramOrientFourCycleBatch0.ok17)
    (forall_append (gramOChunk_sound GramOrientFourCycleBatch0.ok18)
    (gramOChunk_sound GramOrientFourCycleBatch0.ok19))))))

def rows1 : List Nat :=
  ((((GramOrientFourCycleBatch1.idx0 ++ (GramOrientFourCycleBatch1.idx1 ++ GramOrientFourCycleBatch1.idx2)) ++ (GramOrientFourCycleBatch1.idx3 ++ (GramOrientFourCycleBatch1.idx4 ++ GramOrientFourCycleBatch1.idx5))) ++ ((GramOrientFourCycleBatch1.idx6 ++ (GramOrientFourCycleBatch1.idx7 ++ GramOrientFourCycleBatch1.idx8)) ++ (GramOrientFourCycleBatch1.idx9 ++ (GramOrientFourCycleBatch1.idx10 ++ GramOrientFourCycleBatch1.idx11)))) ++ (((GramOrientFourCycleBatch1.idx12 ++ (GramOrientFourCycleBatch1.idx13 ++ GramOrientFourCycleBatch1.idx14)) ++ (GramOrientFourCycleBatch1.idx15 ++ (GramOrientFourCycleBatch1.idx16 ++ GramOrientFourCycleBatch1.idx17))) ++ ((GramOrientFourCycleBatch1.idx18 ++ (GramOrientFourCycleBatch1.idx19 ++ GramOrientFourCycleBatch1.idx20)) ++ ((GramOrientFourCycleBatch1.idx21 ++ GramOrientFourCycleBatch1.idx22) ++ (GramOrientFourCycleBatch1.idx23 ++ GramOrientFourCycleBatch1.idx24)))))

theorem sound1 : ∀ i ∈ rows1, GramOrientInfeasible gpar11c (entry tab11 i) :=
  (forall_append (forall_append (forall_append (forall_append (gramOChunk_sound GramOrientFourCycleBatch1.ok0)
    (forall_append (gramOChunk_sound GramOrientFourCycleBatch1.ok1)
    (gramOChunk_sound GramOrientFourCycleBatch1.ok2)))
    (forall_append (gramOChunk_sound GramOrientFourCycleBatch1.ok3)
    (forall_append (gramOChunk_sound GramOrientFourCycleBatch1.ok4)
    (gramOChunk_sound GramOrientFourCycleBatch1.ok5))))
    (forall_append (forall_append (gramOChunk_sound GramOrientFourCycleBatch1.ok6)
    (forall_append (gramOChunk_sound GramOrientFourCycleBatch1.ok7)
    (gramOChunk_sound GramOrientFourCycleBatch1.ok8)))
    (forall_append (gramOChunk_sound GramOrientFourCycleBatch1.ok9)
    (forall_append (gramOChunk_sound GramOrientFourCycleBatch1.ok10)
    (gramOChunk_sound GramOrientFourCycleBatch1.ok11)))))
    (forall_append (forall_append (forall_append (gramOChunk_sound GramOrientFourCycleBatch1.ok12)
    (forall_append (gramOChunk_sound GramOrientFourCycleBatch1.ok13)
    (gramOChunk_sound GramOrientFourCycleBatch1.ok14)))
    (forall_append (gramOChunk_sound GramOrientFourCycleBatch1.ok15)
    (forall_append (gramOChunk_sound GramOrientFourCycleBatch1.ok16)
    (gramOChunk_sound GramOrientFourCycleBatch1.ok17))))
    (forall_append (forall_append (gramOChunk_sound GramOrientFourCycleBatch1.ok18)
    (forall_append (gramOChunk_sound GramOrientFourCycleBatch1.ok19)
    (gramOChunk_sound GramOrientFourCycleBatch1.ok20)))
    (forall_append (forall_append (gramOChunk_sound GramOrientFourCycleBatch1.ok21)
    (gramOChunk_sound GramOrientFourCycleBatch1.ok22))
    (forall_append (gramOChunk_sound GramOrientFourCycleBatch1.ok23)
    (gramOChunk_sound GramOrientFourCycleBatch1.ok24))))))

def rows2 : List Nat :=
  ((((GramOrientFourCycleBatch2.idx0 ++ GramOrientFourCycleBatch2.idx1) ++ (GramOrientFourCycleBatch2.idx2 ++ GramOrientFourCycleBatch2.idx3)) ++ ((GramOrientFourCycleBatch2.idx4 ++ GramOrientFourCycleBatch2.idx5) ++ (GramOrientFourCycleBatch2.idx6 ++ (GramOrientFourCycleBatch2.idx7 ++ GramOrientFourCycleBatch2.idx8)))) ++ (((GramOrientFourCycleBatch2.idx9 ++ GramOrientFourCycleBatch2.idx10) ++ (GramOrientFourCycleBatch2.idx11 ++ GramOrientFourCycleBatch2.idx12)) ++ ((GramOrientFourCycleBatch2.idx13 ++ GramOrientFourCycleBatch2.idx14) ++ (GramOrientFourCycleBatch2.idx15 ++ (GramOrientFourCycleBatch2.idx16 ++ GramOrientFourCycleBatch2.idx17)))))

theorem sound2 : ∀ i ∈ rows2, GramOrientInfeasible gpar11c (entry tab11 i) :=
  (forall_append (forall_append (forall_append (forall_append (gramOChunk_sound GramOrientFourCycleBatch2.ok0)
    (gramOChunk_sound GramOrientFourCycleBatch2.ok1))
    (forall_append (gramOChunk_sound GramOrientFourCycleBatch2.ok2)
    (gramOChunk_sound GramOrientFourCycleBatch2.ok3)))
    (forall_append (forall_append (gramOChunk_sound GramOrientFourCycleBatch2.ok4)
    (gramOChunk_sound GramOrientFourCycleBatch2.ok5))
    (forall_append (gramOChunk_sound GramOrientFourCycleBatch2.ok6)
    (forall_append (gramOChunk_sound GramOrientFourCycleBatch2.ok7)
    (gramOChunk_sound GramOrientFourCycleBatch2.ok8)))))
    (forall_append (forall_append (forall_append (gramOChunk_sound GramOrientFourCycleBatch2.ok9)
    (gramOChunk_sound GramOrientFourCycleBatch2.ok10))
    (forall_append (gramOChunk_sound GramOrientFourCycleBatch2.ok11)
    (gramOChunk_sound GramOrientFourCycleBatch2.ok12)))
    (forall_append (forall_append (gramOChunk_sound GramOrientFourCycleBatch2.ok13)
    (gramOChunk_sound GramOrientFourCycleBatch2.ok14))
    (forall_append (gramOChunk_sound GramOrientFourCycleBatch2.ok15)
    (forall_append (gramOChunk_sound GramOrientFourCycleBatch2.ok16)
    (gramOChunk_sound GramOrientFourCycleBatch2.ok17))))))

def rows3 : List Nat :=
  ((GramOrientFourCycleBatch3.idx0 ++ GramOrientFourCycleBatch3.idx1) ++ (GramOrientFourCycleBatch3.idx2 ++ GramOrientFourCycleBatch3.idx3))

theorem sound3 : ∀ i ∈ rows3, GramOrientInfeasible gpar11c (entry tab11 i) :=
  (forall_append (forall_append (gramOChunk_sound GramOrientFourCycleBatch3.ok0)
    (gramOChunk_sound GramOrientFourCycleBatch3.ok1))
    (forall_append (gramOChunk_sound GramOrientFourCycleBatch3.ok2)
    (gramOChunk_sound GramOrientFourCycleBatch3.ok3)))

end GramOrientFourCycleRows11

def gramocIdx11 : List Nat :=
  ((GramOrientFourCycleRows11.rows0 ++ GramOrientFourCycleRows11.rows1) ++ (GramOrientFourCycleRows11.rows2 ++ GramOrientFourCycleRows11.rows3))

theorem gramoc11 : ∀ i ∈ gramocIdx11, GramOrientInfeasible gpar11c (entry tab11 i) :=
  (forall_append (forall_append GramOrientFourCycleRows11.sound0
    GramOrientFourCycleRows11.sound1)
    (forall_append GramOrientFourCycleRows11.sound2
    GramOrientFourCycleRows11.sound3))

end LinePackings.Certificates.Map
