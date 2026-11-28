module

public import LinePackings.Certificates.Cases.LocalAngleRows
public import LinePackings.Certificates.Cases.Order12.Angles

/-! # Local polygon angle exclusions in the 12-line catalogue

-/

@[expose] public section

namespace LinePackings.Certificates.Map
open LinePackings.Census.PackedDisk LinePackings.Certificates.Cases.Order12

def angleLocalRows12_0 : List Nat :=
  (((AnglesBatch0.localIdx0 ++ (AnglesBatch0.localIdx1 ++ AnglesBatch0.localIdx2)) ++ ((AnglesBatch0.localIdx3 ++ AnglesBatch0.localIdx4) ++ (AnglesBatch0.localIdx5 ++ AnglesBatch0.localIdx6))) ++ (((AnglesBatch0.localIdx7 ++ AnglesBatch0.localIdx8) ++ (AnglesBatch0.localIdx9 ++ AnglesBatch0.localIdx10)) ++ ((AnglesBatch0.localIdx11 ++ AnglesBatch0.localIdx12) ++ (AnglesBatch0.localIdx13 ++ AnglesBatch0.localIdx14))))

private theorem angleLocalProof12_0 : ∀ i ∈ angleLocalRows12_0, LocallyInfeasible par12 (entry tab12 i) :=
  (forall_append (forall_append (forall_append (angleChunk_local AnglesBatch0.ok0 AnglesBatch0.localOk0)
    (forall_append (angleChunk_local AnglesBatch0.ok1 AnglesBatch0.localOk1)
    (angleChunk_local AnglesBatch0.ok2 AnglesBatch0.localOk2)))
    (forall_append (forall_append (angleChunk_local AnglesBatch0.ok3 AnglesBatch0.localOk3)
    (angleChunk_local AnglesBatch0.ok4 AnglesBatch0.localOk4))
    (forall_append (angleChunk_local AnglesBatch0.ok5 AnglesBatch0.localOk5)
    (angleChunk_local AnglesBatch0.ok6 AnglesBatch0.localOk6))))
    (forall_append (forall_append (forall_append (angleChunk_local AnglesBatch0.ok7 AnglesBatch0.localOk7)
    (angleChunk_local AnglesBatch0.ok8 AnglesBatch0.localOk8))
    (forall_append (angleChunk_local AnglesBatch0.ok9 AnglesBatch0.localOk9)
    (angleChunk_local AnglesBatch0.ok10 AnglesBatch0.localOk10)))
    (forall_append (forall_append (angleChunk_local AnglesBatch0.ok11 AnglesBatch0.localOk11)
    (angleChunk_local AnglesBatch0.ok12 AnglesBatch0.localOk12))
    (forall_append (angleChunk_local AnglesBatch0.ok13 AnglesBatch0.localOk13)
    (angleChunk_local AnglesBatch0.ok14 AnglesBatch0.localOk14)))))

def angleLocalRows12_1 : List Nat :=
  (((AnglesBatch1.localIdx0 ++ (AnglesBatch1.localIdx1 ++ AnglesBatch1.localIdx2)) ++ ((AnglesBatch1.localIdx3 ++ AnglesBatch1.localIdx4) ++ (AnglesBatch1.localIdx5 ++ AnglesBatch1.localIdx6))) ++ (((AnglesBatch1.localIdx7 ++ AnglesBatch1.localIdx8) ++ (AnglesBatch1.localIdx9 ++ AnglesBatch1.localIdx10)) ++ ((AnglesBatch1.localIdx11 ++ AnglesBatch1.localIdx12) ++ (AnglesBatch1.localIdx13 ++ AnglesBatch1.localIdx14))))

private theorem angleLocalProof12_1 : ∀ i ∈ angleLocalRows12_1, LocallyInfeasible par12 (entry tab12 i) :=
  (forall_append (forall_append (forall_append (angleChunk_local AnglesBatch1.ok0 AnglesBatch1.localOk0)
    (forall_append (angleChunk_local AnglesBatch1.ok1 AnglesBatch1.localOk1)
    (angleChunk_local AnglesBatch1.ok2 AnglesBatch1.localOk2)))
    (forall_append (forall_append (angleChunk_local AnglesBatch1.ok3 AnglesBatch1.localOk3)
    (angleChunk_local AnglesBatch1.ok4 AnglesBatch1.localOk4))
    (forall_append (angleChunk_local AnglesBatch1.ok5 AnglesBatch1.localOk5)
    (angleChunk_local AnglesBatch1.ok6 AnglesBatch1.localOk6))))
    (forall_append (forall_append (forall_append (angleChunk_local AnglesBatch1.ok7 AnglesBatch1.localOk7)
    (angleChunk_local AnglesBatch1.ok8 AnglesBatch1.localOk8))
    (forall_append (angleChunk_local AnglesBatch1.ok9 AnglesBatch1.localOk9)
    (angleChunk_local AnglesBatch1.ok10 AnglesBatch1.localOk10)))
    (forall_append (forall_append (angleChunk_local AnglesBatch1.ok11 AnglesBatch1.localOk11)
    (angleChunk_local AnglesBatch1.ok12 AnglesBatch1.localOk12))
    (forall_append (angleChunk_local AnglesBatch1.ok13 AnglesBatch1.localOk13)
    (angleChunk_local AnglesBatch1.ok14 AnglesBatch1.localOk14)))))

def angleLocalRows12_2 : List Nat :=
  (((AnglesBatch2.localIdx0 ++ (AnglesBatch2.localIdx1 ++ AnglesBatch2.localIdx2)) ++ ((AnglesBatch2.localIdx3 ++ AnglesBatch2.localIdx4) ++ (AnglesBatch2.localIdx5 ++ AnglesBatch2.localIdx6))) ++ (((AnglesBatch2.localIdx7 ++ AnglesBatch2.localIdx8) ++ (AnglesBatch2.localIdx9 ++ AnglesBatch2.localIdx10)) ++ ((AnglesBatch2.localIdx11 ++ AnglesBatch2.localIdx12) ++ (AnglesBatch2.localIdx13 ++ AnglesBatch2.localIdx14))))

private theorem angleLocalProof12_2 : ∀ i ∈ angleLocalRows12_2, LocallyInfeasible par12 (entry tab12 i) :=
  (forall_append (forall_append (forall_append (angleChunk_local AnglesBatch2.ok0 AnglesBatch2.localOk0)
    (forall_append (angleChunk_local AnglesBatch2.ok1 AnglesBatch2.localOk1)
    (angleChunk_local AnglesBatch2.ok2 AnglesBatch2.localOk2)))
    (forall_append (forall_append (angleChunk_local AnglesBatch2.ok3 AnglesBatch2.localOk3)
    (angleChunk_local AnglesBatch2.ok4 AnglesBatch2.localOk4))
    (forall_append (angleChunk_local AnglesBatch2.ok5 AnglesBatch2.localOk5)
    (angleChunk_local AnglesBatch2.ok6 AnglesBatch2.localOk6))))
    (forall_append (forall_append (forall_append (angleChunk_local AnglesBatch2.ok7 AnglesBatch2.localOk7)
    (angleChunk_local AnglesBatch2.ok8 AnglesBatch2.localOk8))
    (forall_append (angleChunk_local AnglesBatch2.ok9 AnglesBatch2.localOk9)
    (angleChunk_local AnglesBatch2.ok10 AnglesBatch2.localOk10)))
    (forall_append (forall_append (angleChunk_local AnglesBatch2.ok11 AnglesBatch2.localOk11)
    (angleChunk_local AnglesBatch2.ok12 AnglesBatch2.localOk12))
    (forall_append (angleChunk_local AnglesBatch2.ok13 AnglesBatch2.localOk13)
    (angleChunk_local AnglesBatch2.ok14 AnglesBatch2.localOk14)))))

def angleLocalRows12_3 : List Nat :=
  (((AnglesBatch3.localIdx0 ++ (AnglesBatch3.localIdx1 ++ AnglesBatch3.localIdx2)) ++ ((AnglesBatch3.localIdx3 ++ AnglesBatch3.localIdx4) ++ (AnglesBatch3.localIdx5 ++ AnglesBatch3.localIdx6))) ++ (((AnglesBatch3.localIdx7 ++ AnglesBatch3.localIdx8) ++ (AnglesBatch3.localIdx9 ++ AnglesBatch3.localIdx10)) ++ ((AnglesBatch3.localIdx11 ++ AnglesBatch3.localIdx12) ++ (AnglesBatch3.localIdx13 ++ AnglesBatch3.localIdx14))))

private theorem angleLocalProof12_3 : ∀ i ∈ angleLocalRows12_3, LocallyInfeasible par12 (entry tab12 i) :=
  (forall_append (forall_append (forall_append (angleChunk_local AnglesBatch3.ok0 AnglesBatch3.localOk0)
    (forall_append (angleChunk_local AnglesBatch3.ok1 AnglesBatch3.localOk1)
    (angleChunk_local AnglesBatch3.ok2 AnglesBatch3.localOk2)))
    (forall_append (forall_append (angleChunk_local AnglesBatch3.ok3 AnglesBatch3.localOk3)
    (angleChunk_local AnglesBatch3.ok4 AnglesBatch3.localOk4))
    (forall_append (angleChunk_local AnglesBatch3.ok5 AnglesBatch3.localOk5)
    (angleChunk_local AnglesBatch3.ok6 AnglesBatch3.localOk6))))
    (forall_append (forall_append (forall_append (angleChunk_local AnglesBatch3.ok7 AnglesBatch3.localOk7)
    (angleChunk_local AnglesBatch3.ok8 AnglesBatch3.localOk8))
    (forall_append (angleChunk_local AnglesBatch3.ok9 AnglesBatch3.localOk9)
    (angleChunk_local AnglesBatch3.ok10 AnglesBatch3.localOk10)))
    (forall_append (forall_append (angleChunk_local AnglesBatch3.ok11 AnglesBatch3.localOk11)
    (angleChunk_local AnglesBatch3.ok12 AnglesBatch3.localOk12))
    (forall_append (angleChunk_local AnglesBatch3.ok13 AnglesBatch3.localOk13)
    (angleChunk_local AnglesBatch3.ok14 AnglesBatch3.localOk14)))))

def angleLocalRows12_4 : List Nat :=
  (((AnglesBatch4.localIdx0 ++ (AnglesBatch4.localIdx1 ++ AnglesBatch4.localIdx2)) ++ ((AnglesBatch4.localIdx3 ++ AnglesBatch4.localIdx4) ++ (AnglesBatch4.localIdx5 ++ AnglesBatch4.localIdx6))) ++ (((AnglesBatch4.localIdx7 ++ AnglesBatch4.localIdx8) ++ (AnglesBatch4.localIdx9 ++ AnglesBatch4.localIdx10)) ++ ((AnglesBatch4.localIdx11 ++ AnglesBatch4.localIdx12) ++ (AnglesBatch4.localIdx13 ++ AnglesBatch4.localIdx14))))

private theorem angleLocalProof12_4 : ∀ i ∈ angleLocalRows12_4, LocallyInfeasible par12 (entry tab12 i) :=
  (forall_append (forall_append (forall_append (angleChunk_local AnglesBatch4.ok0 AnglesBatch4.localOk0)
    (forall_append (angleChunk_local AnglesBatch4.ok1 AnglesBatch4.localOk1)
    (angleChunk_local AnglesBatch4.ok2 AnglesBatch4.localOk2)))
    (forall_append (forall_append (angleChunk_local AnglesBatch4.ok3 AnglesBatch4.localOk3)
    (angleChunk_local AnglesBatch4.ok4 AnglesBatch4.localOk4))
    (forall_append (angleChunk_local AnglesBatch4.ok5 AnglesBatch4.localOk5)
    (angleChunk_local AnglesBatch4.ok6 AnglesBatch4.localOk6))))
    (forall_append (forall_append (forall_append (angleChunk_local AnglesBatch4.ok7 AnglesBatch4.localOk7)
    (angleChunk_local AnglesBatch4.ok8 AnglesBatch4.localOk8))
    (forall_append (angleChunk_local AnglesBatch4.ok9 AnglesBatch4.localOk9)
    (angleChunk_local AnglesBatch4.ok10 AnglesBatch4.localOk10)))
    (forall_append (forall_append (angleChunk_local AnglesBatch4.ok11 AnglesBatch4.localOk11)
    (angleChunk_local AnglesBatch4.ok12 AnglesBatch4.localOk12))
    (forall_append (angleChunk_local AnglesBatch4.ok13 AnglesBatch4.localOk13)
    (angleChunk_local AnglesBatch4.ok14 AnglesBatch4.localOk14)))))

def angleLocalRows12_5 : List Nat :=
  (((AnglesBatch5.localIdx0 ++ (AnglesBatch5.localIdx1 ++ AnglesBatch5.localIdx2)) ++ ((AnglesBatch5.localIdx3 ++ AnglesBatch5.localIdx4) ++ (AnglesBatch5.localIdx5 ++ AnglesBatch5.localIdx6))) ++ (((AnglesBatch5.localIdx7 ++ AnglesBatch5.localIdx8) ++ (AnglesBatch5.localIdx9 ++ AnglesBatch5.localIdx10)) ++ ((AnglesBatch5.localIdx11 ++ AnglesBatch5.localIdx12) ++ (AnglesBatch5.localIdx13 ++ AnglesBatch5.localIdx14))))

private theorem angleLocalProof12_5 : ∀ i ∈ angleLocalRows12_5, LocallyInfeasible par12 (entry tab12 i) :=
  (forall_append (forall_append (forall_append (angleChunk_local AnglesBatch5.ok0 AnglesBatch5.localOk0)
    (forall_append (angleChunk_local AnglesBatch5.ok1 AnglesBatch5.localOk1)
    (angleChunk_local AnglesBatch5.ok2 AnglesBatch5.localOk2)))
    (forall_append (forall_append (angleChunk_local AnglesBatch5.ok3 AnglesBatch5.localOk3)
    (angleChunk_local AnglesBatch5.ok4 AnglesBatch5.localOk4))
    (forall_append (angleChunk_local AnglesBatch5.ok5 AnglesBatch5.localOk5)
    (angleChunk_local AnglesBatch5.ok6 AnglesBatch5.localOk6))))
    (forall_append (forall_append (forall_append (angleChunk_local AnglesBatch5.ok7 AnglesBatch5.localOk7)
    (angleChunk_local AnglesBatch5.ok8 AnglesBatch5.localOk8))
    (forall_append (angleChunk_local AnglesBatch5.ok9 AnglesBatch5.localOk9)
    (angleChunk_local AnglesBatch5.ok10 AnglesBatch5.localOk10)))
    (forall_append (forall_append (angleChunk_local AnglesBatch5.ok11 AnglesBatch5.localOk11)
    (angleChunk_local AnglesBatch5.ok12 AnglesBatch5.localOk12))
    (forall_append (angleChunk_local AnglesBatch5.ok13 AnglesBatch5.localOk13)
    (angleChunk_local AnglesBatch5.ok14 AnglesBatch5.localOk14)))))

def angleLocalRows12_6 : List Nat :=
  (((AnglesBatch6.localIdx0 ++ (AnglesBatch6.localIdx1 ++ AnglesBatch6.localIdx2)) ++ ((AnglesBatch6.localIdx3 ++ AnglesBatch6.localIdx4) ++ (AnglesBatch6.localIdx5 ++ AnglesBatch6.localIdx6))) ++ (((AnglesBatch6.localIdx7 ++ AnglesBatch6.localIdx8) ++ (AnglesBatch6.localIdx9 ++ AnglesBatch6.localIdx10)) ++ ((AnglesBatch6.localIdx11 ++ AnglesBatch6.localIdx12) ++ (AnglesBatch6.localIdx13 ++ AnglesBatch6.localIdx14))))

private theorem angleLocalProof12_6 : ∀ i ∈ angleLocalRows12_6, LocallyInfeasible par12 (entry tab12 i) :=
  (forall_append (forall_append (forall_append (angleChunk_local AnglesBatch6.ok0 AnglesBatch6.localOk0)
    (forall_append (angleChunk_local AnglesBatch6.ok1 AnglesBatch6.localOk1)
    (angleChunk_local AnglesBatch6.ok2 AnglesBatch6.localOk2)))
    (forall_append (forall_append (angleChunk_local AnglesBatch6.ok3 AnglesBatch6.localOk3)
    (angleChunk_local AnglesBatch6.ok4 AnglesBatch6.localOk4))
    (forall_append (angleChunk_local AnglesBatch6.ok5 AnglesBatch6.localOk5)
    (angleChunk_local AnglesBatch6.ok6 AnglesBatch6.localOk6))))
    (forall_append (forall_append (forall_append (angleChunk_local AnglesBatch6.ok7 AnglesBatch6.localOk7)
    (angleChunk_local AnglesBatch6.ok8 AnglesBatch6.localOk8))
    (forall_append (angleChunk_local AnglesBatch6.ok9 AnglesBatch6.localOk9)
    (angleChunk_local AnglesBatch6.ok10 AnglesBatch6.localOk10)))
    (forall_append (forall_append (angleChunk_local AnglesBatch6.ok11 AnglesBatch6.localOk11)
    (angleChunk_local AnglesBatch6.ok12 AnglesBatch6.localOk12))
    (forall_append (angleChunk_local AnglesBatch6.ok13 AnglesBatch6.localOk13)
    (angleChunk_local AnglesBatch6.ok14 AnglesBatch6.localOk14)))))

def angleLocalRows12_7 : List Nat :=
  (((AnglesBatch7.localIdx0 ++ (AnglesBatch7.localIdx1 ++ AnglesBatch7.localIdx2)) ++ ((AnglesBatch7.localIdx3 ++ AnglesBatch7.localIdx4) ++ (AnglesBatch7.localIdx5 ++ AnglesBatch7.localIdx6))) ++ (((AnglesBatch7.localIdx7 ++ AnglesBatch7.localIdx8) ++ (AnglesBatch7.localIdx9 ++ AnglesBatch7.localIdx10)) ++ ((AnglesBatch7.localIdx11 ++ AnglesBatch7.localIdx12) ++ (AnglesBatch7.localIdx13 ++ AnglesBatch7.localIdx14))))

private theorem angleLocalProof12_7 : ∀ i ∈ angleLocalRows12_7, LocallyInfeasible par12 (entry tab12 i) :=
  (forall_append (forall_append (forall_append (angleChunk_local AnglesBatch7.ok0 AnglesBatch7.localOk0)
    (forall_append (angleChunk_local AnglesBatch7.ok1 AnglesBatch7.localOk1)
    (angleChunk_local AnglesBatch7.ok2 AnglesBatch7.localOk2)))
    (forall_append (forall_append (angleChunk_local AnglesBatch7.ok3 AnglesBatch7.localOk3)
    (angleChunk_local AnglesBatch7.ok4 AnglesBatch7.localOk4))
    (forall_append (angleChunk_local AnglesBatch7.ok5 AnglesBatch7.localOk5)
    (angleChunk_local AnglesBatch7.ok6 AnglesBatch7.localOk6))))
    (forall_append (forall_append (forall_append (angleChunk_local AnglesBatch7.ok7 AnglesBatch7.localOk7)
    (angleChunk_local AnglesBatch7.ok8 AnglesBatch7.localOk8))
    (forall_append (angleChunk_local AnglesBatch7.ok9 AnglesBatch7.localOk9)
    (angleChunk_local AnglesBatch7.ok10 AnglesBatch7.localOk10)))
    (forall_append (forall_append (angleChunk_local AnglesBatch7.ok11 AnglesBatch7.localOk11)
    (angleChunk_local AnglesBatch7.ok12 AnglesBatch7.localOk12))
    (forall_append (angleChunk_local AnglesBatch7.ok13 AnglesBatch7.localOk13)
    (angleChunk_local AnglesBatch7.ok14 AnglesBatch7.localOk14)))))

def angleLocalRows12_8 : List Nat :=
  (((AnglesBatch8.localIdx0 ++ (AnglesBatch8.localIdx1 ++ AnglesBatch8.localIdx2)) ++ ((AnglesBatch8.localIdx3 ++ AnglesBatch8.localIdx4) ++ (AnglesBatch8.localIdx5 ++ AnglesBatch8.localIdx6))) ++ (((AnglesBatch8.localIdx7 ++ AnglesBatch8.localIdx8) ++ (AnglesBatch8.localIdx9 ++ AnglesBatch8.localIdx10)) ++ ((AnglesBatch8.localIdx11 ++ AnglesBatch8.localIdx12) ++ (AnglesBatch8.localIdx13 ++ AnglesBatch8.localIdx14))))

private theorem angleLocalProof12_8 : ∀ i ∈ angleLocalRows12_8, LocallyInfeasible par12 (entry tab12 i) :=
  (forall_append (forall_append (forall_append (angleChunk_local AnglesBatch8.ok0 AnglesBatch8.localOk0)
    (forall_append (angleChunk_local AnglesBatch8.ok1 AnglesBatch8.localOk1)
    (angleChunk_local AnglesBatch8.ok2 AnglesBatch8.localOk2)))
    (forall_append (forall_append (angleChunk_local AnglesBatch8.ok3 AnglesBatch8.localOk3)
    (angleChunk_local AnglesBatch8.ok4 AnglesBatch8.localOk4))
    (forall_append (angleChunk_local AnglesBatch8.ok5 AnglesBatch8.localOk5)
    (angleChunk_local AnglesBatch8.ok6 AnglesBatch8.localOk6))))
    (forall_append (forall_append (forall_append (angleChunk_local AnglesBatch8.ok7 AnglesBatch8.localOk7)
    (angleChunk_local AnglesBatch8.ok8 AnglesBatch8.localOk8))
    (forall_append (angleChunk_local AnglesBatch8.ok9 AnglesBatch8.localOk9)
    (angleChunk_local AnglesBatch8.ok10 AnglesBatch8.localOk10)))
    (forall_append (forall_append (angleChunk_local AnglesBatch8.ok11 AnglesBatch8.localOk11)
    (angleChunk_local AnglesBatch8.ok12 AnglesBatch8.localOk12))
    (forall_append (angleChunk_local AnglesBatch8.ok13 AnglesBatch8.localOk13)
    (angleChunk_local AnglesBatch8.ok14 AnglesBatch8.localOk14)))))

def angleLocalRows12_9 : List Nat :=
  (((AnglesBatch9.localIdx0 ++ (AnglesBatch9.localIdx1 ++ AnglesBatch9.localIdx2)) ++ ((AnglesBatch9.localIdx3 ++ AnglesBatch9.localIdx4) ++ (AnglesBatch9.localIdx5 ++ AnglesBatch9.localIdx6))) ++ (((AnglesBatch9.localIdx7 ++ AnglesBatch9.localIdx8) ++ (AnglesBatch9.localIdx9 ++ AnglesBatch9.localIdx10)) ++ ((AnglesBatch9.localIdx11 ++ AnglesBatch9.localIdx12) ++ (AnglesBatch9.localIdx13 ++ AnglesBatch9.localIdx14))))

private theorem angleLocalProof12_9 : ∀ i ∈ angleLocalRows12_9, LocallyInfeasible par12 (entry tab12 i) :=
  (forall_append (forall_append (forall_append (angleChunk_local AnglesBatch9.ok0 AnglesBatch9.localOk0)
    (forall_append (angleChunk_local AnglesBatch9.ok1 AnglesBatch9.localOk1)
    (angleChunk_local AnglesBatch9.ok2 AnglesBatch9.localOk2)))
    (forall_append (forall_append (angleChunk_local AnglesBatch9.ok3 AnglesBatch9.localOk3)
    (angleChunk_local AnglesBatch9.ok4 AnglesBatch9.localOk4))
    (forall_append (angleChunk_local AnglesBatch9.ok5 AnglesBatch9.localOk5)
    (angleChunk_local AnglesBatch9.ok6 AnglesBatch9.localOk6))))
    (forall_append (forall_append (forall_append (angleChunk_local AnglesBatch9.ok7 AnglesBatch9.localOk7)
    (angleChunk_local AnglesBatch9.ok8 AnglesBatch9.localOk8))
    (forall_append (angleChunk_local AnglesBatch9.ok9 AnglesBatch9.localOk9)
    (angleChunk_local AnglesBatch9.ok10 AnglesBatch9.localOk10)))
    (forall_append (forall_append (angleChunk_local AnglesBatch9.ok11 AnglesBatch9.localOk11)
    (angleChunk_local AnglesBatch9.ok12 AnglesBatch9.localOk12))
    (forall_append (angleChunk_local AnglesBatch9.ok13 AnglesBatch9.localOk13)
    (angleChunk_local AnglesBatch9.ok14 AnglesBatch9.localOk14)))))

def angleLocalRows12_10 : List Nat :=
  (((AnglesBatch10.localIdx0 ++ (AnglesBatch10.localIdx1 ++ AnglesBatch10.localIdx2)) ++ ((AnglesBatch10.localIdx3 ++ AnglesBatch10.localIdx4) ++ (AnglesBatch10.localIdx5 ++ AnglesBatch10.localIdx6))) ++ (((AnglesBatch10.localIdx7 ++ AnglesBatch10.localIdx8) ++ (AnglesBatch10.localIdx9 ++ AnglesBatch10.localIdx10)) ++ ((AnglesBatch10.localIdx11 ++ AnglesBatch10.localIdx12) ++ (AnglesBatch10.localIdx13 ++ AnglesBatch10.localIdx14))))

private theorem angleLocalProof12_10 : ∀ i ∈ angleLocalRows12_10, LocallyInfeasible par12 (entry tab12 i) :=
  (forall_append (forall_append (forall_append (angleChunk_local AnglesBatch10.ok0 AnglesBatch10.localOk0)
    (forall_append (angleChunk_local AnglesBatch10.ok1 AnglesBatch10.localOk1)
    (angleChunk_local AnglesBatch10.ok2 AnglesBatch10.localOk2)))
    (forall_append (forall_append (angleChunk_local AnglesBatch10.ok3 AnglesBatch10.localOk3)
    (angleChunk_local AnglesBatch10.ok4 AnglesBatch10.localOk4))
    (forall_append (angleChunk_local AnglesBatch10.ok5 AnglesBatch10.localOk5)
    (angleChunk_local AnglesBatch10.ok6 AnglesBatch10.localOk6))))
    (forall_append (forall_append (forall_append (angleChunk_local AnglesBatch10.ok7 AnglesBatch10.localOk7)
    (angleChunk_local AnglesBatch10.ok8 AnglesBatch10.localOk8))
    (forall_append (angleChunk_local AnglesBatch10.ok9 AnglesBatch10.localOk9)
    (angleChunk_local AnglesBatch10.ok10 AnglesBatch10.localOk10)))
    (forall_append (forall_append (angleChunk_local AnglesBatch10.ok11 AnglesBatch10.localOk11)
    (angleChunk_local AnglesBatch10.ok12 AnglesBatch10.localOk12))
    (forall_append (angleChunk_local AnglesBatch10.ok13 AnglesBatch10.localOk13)
    (angleChunk_local AnglesBatch10.ok14 AnglesBatch10.localOk14)))))

def angleLocalRows12_11 : List Nat :=
  (((AnglesBatch11.localIdx0 ++ (AnglesBatch11.localIdx1 ++ AnglesBatch11.localIdx2)) ++ ((AnglesBatch11.localIdx3 ++ AnglesBatch11.localIdx4) ++ (AnglesBatch11.localIdx5 ++ AnglesBatch11.localIdx6))) ++ (((AnglesBatch11.localIdx7 ++ AnglesBatch11.localIdx8) ++ (AnglesBatch11.localIdx9 ++ AnglesBatch11.localIdx10)) ++ ((AnglesBatch11.localIdx11 ++ AnglesBatch11.localIdx12) ++ (AnglesBatch11.localIdx13 ++ AnglesBatch11.localIdx14))))

private theorem angleLocalProof12_11 : ∀ i ∈ angleLocalRows12_11, LocallyInfeasible par12 (entry tab12 i) :=
  (forall_append (forall_append (forall_append (angleChunk_local AnglesBatch11.ok0 AnglesBatch11.localOk0)
    (forall_append (angleChunk_local AnglesBatch11.ok1 AnglesBatch11.localOk1)
    (angleChunk_local AnglesBatch11.ok2 AnglesBatch11.localOk2)))
    (forall_append (forall_append (angleChunk_local AnglesBatch11.ok3 AnglesBatch11.localOk3)
    (angleChunk_local AnglesBatch11.ok4 AnglesBatch11.localOk4))
    (forall_append (angleChunk_local AnglesBatch11.ok5 AnglesBatch11.localOk5)
    (angleChunk_local AnglesBatch11.ok6 AnglesBatch11.localOk6))))
    (forall_append (forall_append (forall_append (angleChunk_local AnglesBatch11.ok7 AnglesBatch11.localOk7)
    (angleChunk_local AnglesBatch11.ok8 AnglesBatch11.localOk8))
    (forall_append (angleChunk_local AnglesBatch11.ok9 AnglesBatch11.localOk9)
    (angleChunk_local AnglesBatch11.ok10 AnglesBatch11.localOk10)))
    (forall_append (forall_append (angleChunk_local AnglesBatch11.ok11 AnglesBatch11.localOk11)
    (angleChunk_local AnglesBatch11.ok12 AnglesBatch11.localOk12))
    (forall_append (angleChunk_local AnglesBatch11.ok13 AnglesBatch11.localOk13)
    (angleChunk_local AnglesBatch11.ok14 AnglesBatch11.localOk14)))))

def angleLocalRows12_12 : List Nat :=
  (((AnglesBatch12.localIdx0 ++ (AnglesBatch12.localIdx1 ++ AnglesBatch12.localIdx2)) ++ ((AnglesBatch12.localIdx3 ++ AnglesBatch12.localIdx4) ++ (AnglesBatch12.localIdx5 ++ AnglesBatch12.localIdx6))) ++ (((AnglesBatch12.localIdx7 ++ AnglesBatch12.localIdx8) ++ (AnglesBatch12.localIdx9 ++ AnglesBatch12.localIdx10)) ++ ((AnglesBatch12.localIdx11 ++ AnglesBatch12.localIdx12) ++ (AnglesBatch12.localIdx13 ++ AnglesBatch12.localIdx14))))

private theorem angleLocalProof12_12 : ∀ i ∈ angleLocalRows12_12, LocallyInfeasible par12 (entry tab12 i) :=
  (forall_append (forall_append (forall_append (angleChunk_local AnglesBatch12.ok0 AnglesBatch12.localOk0)
    (forall_append (angleChunk_local AnglesBatch12.ok1 AnglesBatch12.localOk1)
    (angleChunk_local AnglesBatch12.ok2 AnglesBatch12.localOk2)))
    (forall_append (forall_append (angleChunk_local AnglesBatch12.ok3 AnglesBatch12.localOk3)
    (angleChunk_local AnglesBatch12.ok4 AnglesBatch12.localOk4))
    (forall_append (angleChunk_local AnglesBatch12.ok5 AnglesBatch12.localOk5)
    (angleChunk_local AnglesBatch12.ok6 AnglesBatch12.localOk6))))
    (forall_append (forall_append (forall_append (angleChunk_local AnglesBatch12.ok7 AnglesBatch12.localOk7)
    (angleChunk_local AnglesBatch12.ok8 AnglesBatch12.localOk8))
    (forall_append (angleChunk_local AnglesBatch12.ok9 AnglesBatch12.localOk9)
    (angleChunk_local AnglesBatch12.ok10 AnglesBatch12.localOk10)))
    (forall_append (forall_append (angleChunk_local AnglesBatch12.ok11 AnglesBatch12.localOk11)
    (angleChunk_local AnglesBatch12.ok12 AnglesBatch12.localOk12))
    (forall_append (angleChunk_local AnglesBatch12.ok13 AnglesBatch12.localOk13)
    (angleChunk_local AnglesBatch12.ok14 AnglesBatch12.localOk14)))))

def angleLocalRows12_13 : List Nat :=
  (((AnglesBatch13.localIdx0 ++ (AnglesBatch13.localIdx1 ++ AnglesBatch13.localIdx2)) ++ ((AnglesBatch13.localIdx3 ++ AnglesBatch13.localIdx4) ++ (AnglesBatch13.localIdx5 ++ AnglesBatch13.localIdx6))) ++ (((AnglesBatch13.localIdx7 ++ AnglesBatch13.localIdx8) ++ (AnglesBatch13.localIdx9 ++ AnglesBatch13.localIdx10)) ++ ((AnglesBatch13.localIdx11 ++ AnglesBatch13.localIdx12) ++ (AnglesBatch13.localIdx13 ++ AnglesBatch13.localIdx14))))

private theorem angleLocalProof12_13 : ∀ i ∈ angleLocalRows12_13, LocallyInfeasible par12 (entry tab12 i) :=
  (forall_append (forall_append (forall_append (angleChunk_local AnglesBatch13.ok0 AnglesBatch13.localOk0)
    (forall_append (angleChunk_local AnglesBatch13.ok1 AnglesBatch13.localOk1)
    (angleChunk_local AnglesBatch13.ok2 AnglesBatch13.localOk2)))
    (forall_append (forall_append (angleChunk_local AnglesBatch13.ok3 AnglesBatch13.localOk3)
    (angleChunk_local AnglesBatch13.ok4 AnglesBatch13.localOk4))
    (forall_append (angleChunk_local AnglesBatch13.ok5 AnglesBatch13.localOk5)
    (angleChunk_local AnglesBatch13.ok6 AnglesBatch13.localOk6))))
    (forall_append (forall_append (forall_append (angleChunk_local AnglesBatch13.ok7 AnglesBatch13.localOk7)
    (angleChunk_local AnglesBatch13.ok8 AnglesBatch13.localOk8))
    (forall_append (angleChunk_local AnglesBatch13.ok9 AnglesBatch13.localOk9)
    (angleChunk_local AnglesBatch13.ok10 AnglesBatch13.localOk10)))
    (forall_append (forall_append (angleChunk_local AnglesBatch13.ok11 AnglesBatch13.localOk11)
    (angleChunk_local AnglesBatch13.ok12 AnglesBatch13.localOk12))
    (forall_append (angleChunk_local AnglesBatch13.ok13 AnglesBatch13.localOk13)
    (angleChunk_local AnglesBatch13.ok14 AnglesBatch13.localOk14)))))

def angleLocalRows12_14 : List Nat :=
  (((AnglesBatch14.localIdx0 ++ (AnglesBatch14.localIdx1 ++ AnglesBatch14.localIdx2)) ++ ((AnglesBatch14.localIdx3 ++ AnglesBatch14.localIdx4) ++ (AnglesBatch14.localIdx5 ++ AnglesBatch14.localIdx6))) ++ (((AnglesBatch14.localIdx7 ++ AnglesBatch14.localIdx8) ++ (AnglesBatch14.localIdx9 ++ AnglesBatch14.localIdx10)) ++ ((AnglesBatch14.localIdx11 ++ AnglesBatch14.localIdx12) ++ (AnglesBatch14.localIdx13 ++ AnglesBatch14.localIdx14))))

private theorem angleLocalProof12_14 : ∀ i ∈ angleLocalRows12_14, LocallyInfeasible par12 (entry tab12 i) :=
  (forall_append (forall_append (forall_append (angleChunk_local AnglesBatch14.ok0 AnglesBatch14.localOk0)
    (forall_append (angleChunk_local AnglesBatch14.ok1 AnglesBatch14.localOk1)
    (angleChunk_local AnglesBatch14.ok2 AnglesBatch14.localOk2)))
    (forall_append (forall_append (angleChunk_local AnglesBatch14.ok3 AnglesBatch14.localOk3)
    (angleChunk_local AnglesBatch14.ok4 AnglesBatch14.localOk4))
    (forall_append (angleChunk_local AnglesBatch14.ok5 AnglesBatch14.localOk5)
    (angleChunk_local AnglesBatch14.ok6 AnglesBatch14.localOk6))))
    (forall_append (forall_append (forall_append (angleChunk_local AnglesBatch14.ok7 AnglesBatch14.localOk7)
    (angleChunk_local AnglesBatch14.ok8 AnglesBatch14.localOk8))
    (forall_append (angleChunk_local AnglesBatch14.ok9 AnglesBatch14.localOk9)
    (angleChunk_local AnglesBatch14.ok10 AnglesBatch14.localOk10)))
    (forall_append (forall_append (angleChunk_local AnglesBatch14.ok11 AnglesBatch14.localOk11)
    (angleChunk_local AnglesBatch14.ok12 AnglesBatch14.localOk12))
    (forall_append (angleChunk_local AnglesBatch14.ok13 AnglesBatch14.localOk13)
    (angleChunk_local AnglesBatch14.ok14 AnglesBatch14.localOk14)))))

def angleLocalRows12_15 : List Nat :=
  (((AnglesBatch15.localIdx0 ++ (AnglesBatch15.localIdx1 ++ AnglesBatch15.localIdx2)) ++ ((AnglesBatch15.localIdx3 ++ AnglesBatch15.localIdx4) ++ (AnglesBatch15.localIdx5 ++ AnglesBatch15.localIdx6))) ++ (((AnglesBatch15.localIdx7 ++ AnglesBatch15.localIdx8) ++ (AnglesBatch15.localIdx9 ++ AnglesBatch15.localIdx10)) ++ ((AnglesBatch15.localIdx11 ++ AnglesBatch15.localIdx12) ++ (AnglesBatch15.localIdx13 ++ AnglesBatch15.localIdx14))))

private theorem angleLocalProof12_15 : ∀ i ∈ angleLocalRows12_15, LocallyInfeasible par12 (entry tab12 i) :=
  (forall_append (forall_append (forall_append (angleChunk_local AnglesBatch15.ok0 AnglesBatch15.localOk0)
    (forall_append (angleChunk_local AnglesBatch15.ok1 AnglesBatch15.localOk1)
    (angleChunk_local AnglesBatch15.ok2 AnglesBatch15.localOk2)))
    (forall_append (forall_append (angleChunk_local AnglesBatch15.ok3 AnglesBatch15.localOk3)
    (angleChunk_local AnglesBatch15.ok4 AnglesBatch15.localOk4))
    (forall_append (angleChunk_local AnglesBatch15.ok5 AnglesBatch15.localOk5)
    (angleChunk_local AnglesBatch15.ok6 AnglesBatch15.localOk6))))
    (forall_append (forall_append (forall_append (angleChunk_local AnglesBatch15.ok7 AnglesBatch15.localOk7)
    (angleChunk_local AnglesBatch15.ok8 AnglesBatch15.localOk8))
    (forall_append (angleChunk_local AnglesBatch15.ok9 AnglesBatch15.localOk9)
    (angleChunk_local AnglesBatch15.ok10 AnglesBatch15.localOk10)))
    (forall_append (forall_append (angleChunk_local AnglesBatch15.ok11 AnglesBatch15.localOk11)
    (angleChunk_local AnglesBatch15.ok12 AnglesBatch15.localOk12))
    (forall_append (angleChunk_local AnglesBatch15.ok13 AnglesBatch15.localOk13)
    (angleChunk_local AnglesBatch15.ok14 AnglesBatch15.localOk14)))))

def angleLocalRows12_16 : List Nat :=
  (((AnglesBatch16.localIdx0 ++ (AnglesBatch16.localIdx1 ++ AnglesBatch16.localIdx2)) ++ ((AnglesBatch16.localIdx3 ++ AnglesBatch16.localIdx4) ++ (AnglesBatch16.localIdx5 ++ AnglesBatch16.localIdx6))) ++ (((AnglesBatch16.localIdx7 ++ AnglesBatch16.localIdx8) ++ (AnglesBatch16.localIdx9 ++ AnglesBatch16.localIdx10)) ++ ((AnglesBatch16.localIdx11 ++ AnglesBatch16.localIdx12) ++ (AnglesBatch16.localIdx13 ++ AnglesBatch16.localIdx14))))

private theorem angleLocalProof12_16 : ∀ i ∈ angleLocalRows12_16, LocallyInfeasible par12 (entry tab12 i) :=
  (forall_append (forall_append (forall_append (angleChunk_local AnglesBatch16.ok0 AnglesBatch16.localOk0)
    (forall_append (angleChunk_local AnglesBatch16.ok1 AnglesBatch16.localOk1)
    (angleChunk_local AnglesBatch16.ok2 AnglesBatch16.localOk2)))
    (forall_append (forall_append (angleChunk_local AnglesBatch16.ok3 AnglesBatch16.localOk3)
    (angleChunk_local AnglesBatch16.ok4 AnglesBatch16.localOk4))
    (forall_append (angleChunk_local AnglesBatch16.ok5 AnglesBatch16.localOk5)
    (angleChunk_local AnglesBatch16.ok6 AnglesBatch16.localOk6))))
    (forall_append (forall_append (forall_append (angleChunk_local AnglesBatch16.ok7 AnglesBatch16.localOk7)
    (angleChunk_local AnglesBatch16.ok8 AnglesBatch16.localOk8))
    (forall_append (angleChunk_local AnglesBatch16.ok9 AnglesBatch16.localOk9)
    (angleChunk_local AnglesBatch16.ok10 AnglesBatch16.localOk10)))
    (forall_append (forall_append (angleChunk_local AnglesBatch16.ok11 AnglesBatch16.localOk11)
    (angleChunk_local AnglesBatch16.ok12 AnglesBatch16.localOk12))
    (forall_append (angleChunk_local AnglesBatch16.ok13 AnglesBatch16.localOk13)
    (angleChunk_local AnglesBatch16.ok14 AnglesBatch16.localOk14)))))

def angleLocalRows12_17 : List Nat :=
  (((AnglesBatch17.localIdx0 ++ (AnglesBatch17.localIdx1 ++ AnglesBatch17.localIdx2)) ++ ((AnglesBatch17.localIdx3 ++ AnglesBatch17.localIdx4) ++ (AnglesBatch17.localIdx5 ++ AnglesBatch17.localIdx6))) ++ (((AnglesBatch17.localIdx7 ++ AnglesBatch17.localIdx8) ++ (AnglesBatch17.localIdx9 ++ AnglesBatch17.localIdx10)) ++ ((AnglesBatch17.localIdx11 ++ AnglesBatch17.localIdx12) ++ (AnglesBatch17.localIdx13 ++ AnglesBatch17.localIdx14))))

private theorem angleLocalProof12_17 : ∀ i ∈ angleLocalRows12_17, LocallyInfeasible par12 (entry tab12 i) :=
  (forall_append (forall_append (forall_append (angleChunk_local AnglesBatch17.ok0 AnglesBatch17.localOk0)
    (forall_append (angleChunk_local AnglesBatch17.ok1 AnglesBatch17.localOk1)
    (angleChunk_local AnglesBatch17.ok2 AnglesBatch17.localOk2)))
    (forall_append (forall_append (angleChunk_local AnglesBatch17.ok3 AnglesBatch17.localOk3)
    (angleChunk_local AnglesBatch17.ok4 AnglesBatch17.localOk4))
    (forall_append (angleChunk_local AnglesBatch17.ok5 AnglesBatch17.localOk5)
    (angleChunk_local AnglesBatch17.ok6 AnglesBatch17.localOk6))))
    (forall_append (forall_append (forall_append (angleChunk_local AnglesBatch17.ok7 AnglesBatch17.localOk7)
    (angleChunk_local AnglesBatch17.ok8 AnglesBatch17.localOk8))
    (forall_append (angleChunk_local AnglesBatch17.ok9 AnglesBatch17.localOk9)
    (angleChunk_local AnglesBatch17.ok10 AnglesBatch17.localOk10)))
    (forall_append (forall_append (angleChunk_local AnglesBatch17.ok11 AnglesBatch17.localOk11)
    (angleChunk_local AnglesBatch17.ok12 AnglesBatch17.localOk12))
    (forall_append (angleChunk_local AnglesBatch17.ok13 AnglesBatch17.localOk13)
    (angleChunk_local AnglesBatch17.ok14 AnglesBatch17.localOk14)))))

def angleLocalRows12_18 : List Nat :=
  (((AnglesBatch18.localIdx0 ++ (AnglesBatch18.localIdx1 ++ AnglesBatch18.localIdx2)) ++ ((AnglesBatch18.localIdx3 ++ AnglesBatch18.localIdx4) ++ (AnglesBatch18.localIdx5 ++ AnglesBatch18.localIdx6))) ++ (((AnglesBatch18.localIdx7 ++ AnglesBatch18.localIdx8) ++ (AnglesBatch18.localIdx9 ++ AnglesBatch18.localIdx10)) ++ ((AnglesBatch18.localIdx11 ++ AnglesBatch18.localIdx12) ++ (AnglesBatch18.localIdx13 ++ AnglesBatch18.localIdx14))))

private theorem angleLocalProof12_18 : ∀ i ∈ angleLocalRows12_18, LocallyInfeasible par12 (entry tab12 i) :=
  (forall_append (forall_append (forall_append (angleChunk_local AnglesBatch18.ok0 AnglesBatch18.localOk0)
    (forall_append (angleChunk_local AnglesBatch18.ok1 AnglesBatch18.localOk1)
    (angleChunk_local AnglesBatch18.ok2 AnglesBatch18.localOk2)))
    (forall_append (forall_append (angleChunk_local AnglesBatch18.ok3 AnglesBatch18.localOk3)
    (angleChunk_local AnglesBatch18.ok4 AnglesBatch18.localOk4))
    (forall_append (angleChunk_local AnglesBatch18.ok5 AnglesBatch18.localOk5)
    (angleChunk_local AnglesBatch18.ok6 AnglesBatch18.localOk6))))
    (forall_append (forall_append (forall_append (angleChunk_local AnglesBatch18.ok7 AnglesBatch18.localOk7)
    (angleChunk_local AnglesBatch18.ok8 AnglesBatch18.localOk8))
    (forall_append (angleChunk_local AnglesBatch18.ok9 AnglesBatch18.localOk9)
    (angleChunk_local AnglesBatch18.ok10 AnglesBatch18.localOk10)))
    (forall_append (forall_append (angleChunk_local AnglesBatch18.ok11 AnglesBatch18.localOk11)
    (angleChunk_local AnglesBatch18.ok12 AnglesBatch18.localOk12))
    (forall_append (angleChunk_local AnglesBatch18.ok13 AnglesBatch18.localOk13)
    (angleChunk_local AnglesBatch18.ok14 AnglesBatch18.localOk14)))))

def angleLocalRows12_19 : List Nat :=
  (((AnglesBatch19.localIdx0 ++ (AnglesBatch19.localIdx1 ++ AnglesBatch19.localIdx2)) ++ ((AnglesBatch19.localIdx3 ++ AnglesBatch19.localIdx4) ++ (AnglesBatch19.localIdx5 ++ AnglesBatch19.localIdx6))) ++ (((AnglesBatch19.localIdx7 ++ AnglesBatch19.localIdx8) ++ (AnglesBatch19.localIdx9 ++ AnglesBatch19.localIdx10)) ++ ((AnglesBatch19.localIdx11 ++ AnglesBatch19.localIdx12) ++ (AnglesBatch19.localIdx13 ++ AnglesBatch19.localIdx14))))

private theorem angleLocalProof12_19 : ∀ i ∈ angleLocalRows12_19, LocallyInfeasible par12 (entry tab12 i) :=
  (forall_append (forall_append (forall_append (angleChunk_local AnglesBatch19.ok0 AnglesBatch19.localOk0)
    (forall_append (angleChunk_local AnglesBatch19.ok1 AnglesBatch19.localOk1)
    (angleChunk_local AnglesBatch19.ok2 AnglesBatch19.localOk2)))
    (forall_append (forall_append (angleChunk_local AnglesBatch19.ok3 AnglesBatch19.localOk3)
    (angleChunk_local AnglesBatch19.ok4 AnglesBatch19.localOk4))
    (forall_append (angleChunk_local AnglesBatch19.ok5 AnglesBatch19.localOk5)
    (angleChunk_local AnglesBatch19.ok6 AnglesBatch19.localOk6))))
    (forall_append (forall_append (forall_append (angleChunk_local AnglesBatch19.ok7 AnglesBatch19.localOk7)
    (angleChunk_local AnglesBatch19.ok8 AnglesBatch19.localOk8))
    (forall_append (angleChunk_local AnglesBatch19.ok9 AnglesBatch19.localOk9)
    (angleChunk_local AnglesBatch19.ok10 AnglesBatch19.localOk10)))
    (forall_append (forall_append (angleChunk_local AnglesBatch19.ok11 AnglesBatch19.localOk11)
    (angleChunk_local AnglesBatch19.ok12 AnglesBatch19.localOk12))
    (forall_append (angleChunk_local AnglesBatch19.ok13 AnglesBatch19.localOk13)
    (angleChunk_local AnglesBatch19.ok14 AnglesBatch19.localOk14)))))

def angleLocalRows12_20 : List Nat :=
  (AnglesBatch20.localIdx0 ++ AnglesBatch20.localIdx1)

private theorem angleLocalProof12_20 : ∀ i ∈ angleLocalRows12_20, LocallyInfeasible par12 (entry tab12 i) :=
  (forall_append (angleChunk_local AnglesBatch20.ok0 AnglesBatch20.localOk0)
    (angleChunk_local AnglesBatch20.ok1 AnglesBatch20.localOk1))

def angleLocalIdx12 : List Nat :=
  ((((angleLocalRows12_0 ++ angleLocalRows12_1) ++ (angleLocalRows12_2 ++ (angleLocalRows12_3 ++ angleLocalRows12_4))) ++ ((angleLocalRows12_5 ++ angleLocalRows12_6) ++ (angleLocalRows12_7 ++ (angleLocalRows12_8 ++ angleLocalRows12_9)))) ++ (((angleLocalRows12_10 ++ angleLocalRows12_11) ++ (angleLocalRows12_12 ++ (angleLocalRows12_13 ++ angleLocalRows12_14))) ++ ((angleLocalRows12_15 ++ (angleLocalRows12_16 ++ angleLocalRows12_17)) ++ (angleLocalRows12_18 ++ (angleLocalRows12_19 ++ angleLocalRows12_20)))))

theorem angleLocal12 : ∀ i ∈ angleLocalIdx12, LocallyInfeasible par12 (entry tab12 i) :=
  (forall_append (forall_append (forall_append (forall_append angleLocalProof12_0
    angleLocalProof12_1)
    (forall_append angleLocalProof12_2
    (forall_append angleLocalProof12_3
    angleLocalProof12_4)))
    (forall_append (forall_append angleLocalProof12_5
    angleLocalProof12_6)
    (forall_append angleLocalProof12_7
    (forall_append angleLocalProof12_8
    angleLocalProof12_9))))
    (forall_append (forall_append (forall_append angleLocalProof12_10
    angleLocalProof12_11)
    (forall_append angleLocalProof12_12
    (forall_append angleLocalProof12_13
    angleLocalProof12_14)))
    (forall_append (forall_append angleLocalProof12_15
    (forall_append angleLocalProof12_16
    angleLocalProof12_17))
    (forall_append angleLocalProof12_18
    (forall_append angleLocalProof12_19
    angleLocalProof12_20)))))

theorem angleLocal_count12 : angleLocalIdx12.length = 5582 := by decide +kernel

theorem angleLocal_all12 : angleLocalIdx12 = angleIdx12 := by decide +kernel

end LinePackings.Certificates.Map
