module

public import LinePackings.Certificates.Map.Sound
public import LinePackings.Certificates.Cases.Order11.PerimeterBatch0
public import LinePackings.Certificates.Cases.Order11.PerimeterBatch1
public import LinePackings.Certificates.Cases.Order11.PerimeterBatch2
public import LinePackings.Certificates.Cases.Order11.PerimeterBatch3
public import LinePackings.Certificates.Cases.Order11.PerimeterBatch4
public import LinePackings.Certificates.Cases.Order11.PerimeterBatch5
public import LinePackings.Certificates.Cases.Order11.PerimeterBatch6
public import LinePackings.Certificates.Cases.Order11.PerimeterBatch7
public import LinePackings.Certificates.Cases.Order11.PerimeterBatch8
public import LinePackings.Certificates.Cases.Order11.PerimeterBatch9

/-! # Checked Perimeter certificates for 11 lines

-/

@[expose] public section

namespace LinePackings.Certificates.Map
open LinePackings.Census.PackedDisk LinePackings.Certificates.Cases.Order11 LinePackings

namespace PerimeterRows11

def rows0 : List Nat :=
  ((PerimeterBatch0.idx0 ++ (PerimeterBatch0.idx1 ++ PerimeterBatch0.idx2)) ++ (PerimeterBatch0.idx3 ++ (PerimeterBatch0.idx4 ++ PerimeterBatch0.idx5)))

theorem sound0 : ∀ i ∈ rows0, Perimeter 11 (entry tab11 i) :=
  (forall_append (forall_append (perimChunk_sound PerimeterBatch0.ok0)
    (forall_append (perimChunk_sound PerimeterBatch0.ok1)
    (perimChunk_sound PerimeterBatch0.ok2)))
    (forall_append (perimChunk_sound PerimeterBatch0.ok3)
    (forall_append (perimChunk_sound PerimeterBatch0.ok4)
    (perimChunk_sound PerimeterBatch0.ok5))))

def rows1 : List Nat :=
  ((PerimeterBatch1.idx0 ++ (PerimeterBatch1.idx1 ++ PerimeterBatch1.idx2)) ++ (PerimeterBatch1.idx3 ++ (PerimeterBatch1.idx4 ++ PerimeterBatch1.idx5)))

theorem sound1 : ∀ i ∈ rows1, Perimeter 11 (entry tab11 i) :=
  (forall_append (forall_append (perimChunk_sound PerimeterBatch1.ok0)
    (forall_append (perimChunk_sound PerimeterBatch1.ok1)
    (perimChunk_sound PerimeterBatch1.ok2)))
    (forall_append (perimChunk_sound PerimeterBatch1.ok3)
    (forall_append (perimChunk_sound PerimeterBatch1.ok4)
    (perimChunk_sound PerimeterBatch1.ok5))))

def rows2 : List Nat :=
  ((PerimeterBatch2.idx0 ++ (PerimeterBatch2.idx1 ++ PerimeterBatch2.idx2)) ++ (PerimeterBatch2.idx3 ++ (PerimeterBatch2.idx4 ++ PerimeterBatch2.idx5)))

theorem sound2 : ∀ i ∈ rows2, Perimeter 11 (entry tab11 i) :=
  (forall_append (forall_append (perimChunk_sound PerimeterBatch2.ok0)
    (forall_append (perimChunk_sound PerimeterBatch2.ok1)
    (perimChunk_sound PerimeterBatch2.ok2)))
    (forall_append (perimChunk_sound PerimeterBatch2.ok3)
    (forall_append (perimChunk_sound PerimeterBatch2.ok4)
    (perimChunk_sound PerimeterBatch2.ok5))))

def rows3 : List Nat :=
  ((PerimeterBatch3.idx0 ++ (PerimeterBatch3.idx1 ++ PerimeterBatch3.idx2)) ++ (PerimeterBatch3.idx3 ++ (PerimeterBatch3.idx4 ++ PerimeterBatch3.idx5)))

theorem sound3 : ∀ i ∈ rows3, Perimeter 11 (entry tab11 i) :=
  (forall_append (forall_append (perimChunk_sound PerimeterBatch3.ok0)
    (forall_append (perimChunk_sound PerimeterBatch3.ok1)
    (perimChunk_sound PerimeterBatch3.ok2)))
    (forall_append (perimChunk_sound PerimeterBatch3.ok3)
    (forall_append (perimChunk_sound PerimeterBatch3.ok4)
    (perimChunk_sound PerimeterBatch3.ok5))))

def rows4 : List Nat :=
  ((PerimeterBatch4.idx0 ++ (PerimeterBatch4.idx1 ++ PerimeterBatch4.idx2)) ++ (PerimeterBatch4.idx3 ++ (PerimeterBatch4.idx4 ++ PerimeterBatch4.idx5)))

theorem sound4 : ∀ i ∈ rows4, Perimeter 11 (entry tab11 i) :=
  (forall_append (forall_append (perimChunk_sound PerimeterBatch4.ok0)
    (forall_append (perimChunk_sound PerimeterBatch4.ok1)
    (perimChunk_sound PerimeterBatch4.ok2)))
    (forall_append (perimChunk_sound PerimeterBatch4.ok3)
    (forall_append (perimChunk_sound PerimeterBatch4.ok4)
    (perimChunk_sound PerimeterBatch4.ok5))))

def rows5 : List Nat :=
  ((PerimeterBatch5.idx0 ++ (PerimeterBatch5.idx1 ++ PerimeterBatch5.idx2)) ++ (PerimeterBatch5.idx3 ++ (PerimeterBatch5.idx4 ++ PerimeterBatch5.idx5)))

theorem sound5 : ∀ i ∈ rows5, Perimeter 11 (entry tab11 i) :=
  (forall_append (forall_append (perimChunk_sound PerimeterBatch5.ok0)
    (forall_append (perimChunk_sound PerimeterBatch5.ok1)
    (perimChunk_sound PerimeterBatch5.ok2)))
    (forall_append (perimChunk_sound PerimeterBatch5.ok3)
    (forall_append (perimChunk_sound PerimeterBatch5.ok4)
    (perimChunk_sound PerimeterBatch5.ok5))))

def rows6 : List Nat :=
  ((PerimeterBatch6.idx0 ++ (PerimeterBatch6.idx1 ++ PerimeterBatch6.idx2)) ++ (PerimeterBatch6.idx3 ++ (PerimeterBatch6.idx4 ++ PerimeterBatch6.idx5)))

theorem sound6 : ∀ i ∈ rows6, Perimeter 11 (entry tab11 i) :=
  (forall_append (forall_append (perimChunk_sound PerimeterBatch6.ok0)
    (forall_append (perimChunk_sound PerimeterBatch6.ok1)
    (perimChunk_sound PerimeterBatch6.ok2)))
    (forall_append (perimChunk_sound PerimeterBatch6.ok3)
    (forall_append (perimChunk_sound PerimeterBatch6.ok4)
    (perimChunk_sound PerimeterBatch6.ok5))))

def rows7 : List Nat :=
  ((PerimeterBatch7.idx0 ++ (PerimeterBatch7.idx1 ++ PerimeterBatch7.idx2)) ++ (PerimeterBatch7.idx3 ++ (PerimeterBatch7.idx4 ++ PerimeterBatch7.idx5)))

theorem sound7 : ∀ i ∈ rows7, Perimeter 11 (entry tab11 i) :=
  (forall_append (forall_append (perimChunk_sound PerimeterBatch7.ok0)
    (forall_append (perimChunk_sound PerimeterBatch7.ok1)
    (perimChunk_sound PerimeterBatch7.ok2)))
    (forall_append (perimChunk_sound PerimeterBatch7.ok3)
    (forall_append (perimChunk_sound PerimeterBatch7.ok4)
    (perimChunk_sound PerimeterBatch7.ok5))))

def rows8 : List Nat :=
  ((PerimeterBatch8.idx0 ++ (PerimeterBatch8.idx1 ++ PerimeterBatch8.idx2)) ++ (PerimeterBatch8.idx3 ++ (PerimeterBatch8.idx4 ++ PerimeterBatch8.idx5)))

theorem sound8 : ∀ i ∈ rows8, Perimeter 11 (entry tab11 i) :=
  (forall_append (forall_append (perimChunk_sound PerimeterBatch8.ok0)
    (forall_append (perimChunk_sound PerimeterBatch8.ok1)
    (perimChunk_sound PerimeterBatch8.ok2)))
    (forall_append (perimChunk_sound PerimeterBatch8.ok3)
    (forall_append (perimChunk_sound PerimeterBatch8.ok4)
    (perimChunk_sound PerimeterBatch8.ok5))))

def rows9 : List Nat :=
  ((PerimeterBatch9.idx0 ++ PerimeterBatch9.idx1) ++ (PerimeterBatch9.idx2 ++ (PerimeterBatch9.idx3 ++ PerimeterBatch9.idx4)))

theorem sound9 : ∀ i ∈ rows9, Perimeter 11 (entry tab11 i) :=
  (forall_append (forall_append (perimChunk_sound PerimeterBatch9.ok0)
    (perimChunk_sound PerimeterBatch9.ok1))
    (forall_append (perimChunk_sound PerimeterBatch9.ok2)
    (forall_append (perimChunk_sound PerimeterBatch9.ok3)
    (perimChunk_sound PerimeterBatch9.ok4))))

end PerimeterRows11

def perimIdx11 : List Nat :=
  (((PerimeterRows11.rows0 ++ PerimeterRows11.rows1) ++ (PerimeterRows11.rows2 ++ (PerimeterRows11.rows3 ++ PerimeterRows11.rows4))) ++ ((PerimeterRows11.rows5 ++ PerimeterRows11.rows6) ++ (PerimeterRows11.rows7 ++ (PerimeterRows11.rows8 ++ PerimeterRows11.rows9))))

theorem perim11 : ∀ i ∈ perimIdx11, Perimeter 11 (entry tab11 i) :=
  (forall_append (forall_append (forall_append PerimeterRows11.sound0
    PerimeterRows11.sound1)
    (forall_append PerimeterRows11.sound2
    (forall_append PerimeterRows11.sound3
    PerimeterRows11.sound4)))
    (forall_append (forall_append PerimeterRows11.sound5
    PerimeterRows11.sound6)
    (forall_append PerimeterRows11.sound7
    (forall_append PerimeterRows11.sound8
    PerimeterRows11.sound9))))

end LinePackings.Certificates.Map
