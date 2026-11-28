module

public import LinePackings.Certificates.Map.GramNearSound
public import LinePackings.Certificates.Cases.Order10.Near10Batch0
public import LinePackings.Certificates.Cases.Order10.Near10Batch1
public import LinePackings.Certificates.Cases.Order10.Near10Batch2
public import LinePackings.Certificates.Cases.Order10.Near10Batch3
public import LinePackings.Certificates.Cases.Order10.Near10Batch4
public import LinePackings.Certificates.Cases.Order10.Near10Batch5
public import LinePackings.Certificates.Cases.Order10.Frames

/-! # Checked Near10 certificates for 10 lines

-/

@[expose] public section

namespace LinePackings.Certificates.Map
open LinePackings.Census.PackedDisk LinePackings.Certificates.Cases.Order10 LinePackings

namespace Near10Rows10

def rows0 : List Nat :=
  Near10Batch0.idx0

theorem sound0 : ∀ i ∈ rows0, GramNear gpar10 (entry tab10 i) nd10.n (frameCoords (core10Frame)) (1 / (nd10.E : ℝ)) :=
  (gramNChunk_sound (enc10) Near10Batch0.ok0)

def rows1 : List Nat :=
  Near10Batch1.idx0

theorem sound1 : ∀ i ∈ rows1, GramNear gpar10 (entry tab10 i) nd10.n (frameCoords (core10Frame)) (1 / (nd10.E : ℝ)) :=
  (gramNChunk_sound (enc10) Near10Batch1.ok0)

def rows2 : List Nat :=
  Near10Batch2.idx0

theorem sound2 : ∀ i ∈ rows2, GramNear gpar10 (entry tab10 i) nd10.n (frameCoords (core10Frame)) (1 / (nd10.E : ℝ)) :=
  (gramNChunk_sound (enc10) Near10Batch2.ok0)

def rows3 : List Nat :=
  Near10Batch3.idx0

theorem sound3 : ∀ i ∈ rows3, GramNear gpar10 (entry tab10 i) nd10.n (frameCoords (core10Frame)) (1 / (nd10.E : ℝ)) :=
  (gramNChunk_sound (enc10) Near10Batch3.ok0)

def rows4 : List Nat :=
  Near10Batch4.idx0

theorem sound4 : ∀ i ∈ rows4, GramNear gpar10 (entry tab10 i) nd10.n (frameCoords (core10Frame)) (1 / (nd10.E : ℝ)) :=
  (gramNChunk_sound (enc10) Near10Batch4.ok0)

def rows5 : List Nat :=
  Near10Batch5.idx0

theorem sound5 : ∀ i ∈ rows5, GramNear gpar10 (entry tab10 i) nd10.n (frameCoords (core10Frame)) (1 / (nd10.E : ℝ)) :=
  (gramNChunk_sound (enc10) Near10Batch5.ok0)

end Near10Rows10

def near10Idx10 : List Nat :=
  ((Near10Rows10.rows0 ++ (Near10Rows10.rows1 ++ Near10Rows10.rows2)) ++ (Near10Rows10.rows3 ++ (Near10Rows10.rows4 ++ Near10Rows10.rows5)))

theorem near10_10 : ∀ i ∈ near10Idx10, GramNear gpar10 (entry tab10 i) nd10.n (frameCoords (core10Frame)) (1 / (nd10.E : ℝ)) :=
  (forall_append (forall_append Near10Rows10.sound0
    (forall_append Near10Rows10.sound1
    Near10Rows10.sound2))
    (forall_append Near10Rows10.sound3
    (forall_append Near10Rows10.sound4
    Near10Rows10.sound5)))

end LinePackings.Certificates.Map
