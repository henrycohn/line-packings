module

public import LinePackings.Certificates.Map.GramNearSound
public import LinePackings.Certificates.Cases.Order12.Near12Batch0
public import LinePackings.Certificates.Cases.Order12.Near12Batch1
public import LinePackings.Certificates.Cases.Order12.Near12Batch2
public import LinePackings.Certificates.Cases.Order12.Near12Batch3
public import LinePackings.Certificates.Cases.Order12.Near12Batch4
public import LinePackings.Certificates.Geometry.NearTwelveFrame

/-! # Checked Near12 certificates for 12 lines

-/

@[expose] public section

namespace LinePackings.Certificates.Map
open LinePackings.Census.PackedDisk LinePackings.Certificates.Cases.Order12 LinePackings

namespace Near12Rows12

def rows0 : List Nat :=
  Near12Batch0.idx0

theorem sound0 : ∀ i ∈ rows0, GramNear gpar12 (entry tab12 i) nd12.n (frameCoords (LinePackings.Certificates.twelveFrame)) (1 / (nd12.E : ℝ)) :=
  (gramNChunk_sound (LinePackings.Certificates.nearEnc_twelveFrame) Near12Batch0.ok0)

def rows1 : List Nat :=
  Near12Batch1.idx0

theorem sound1 : ∀ i ∈ rows1, GramNear gpar12 (entry tab12 i) nd12.n (frameCoords (LinePackings.Certificates.twelveFrame)) (1 / (nd12.E : ℝ)) :=
  (gramNChunk_sound (LinePackings.Certificates.nearEnc_twelveFrame) Near12Batch1.ok0)

def rows2 : List Nat :=
  Near12Batch2.idx0

theorem sound2 : ∀ i ∈ rows2, GramNear gpar12 (entry tab12 i) nd12.n (frameCoords (LinePackings.Certificates.twelveFrame)) (1 / (nd12.E : ℝ)) :=
  (gramNChunk_sound (LinePackings.Certificates.nearEnc_twelveFrame) Near12Batch2.ok0)

def rows3 : List Nat :=
  Near12Batch3.idx0

theorem sound3 : ∀ i ∈ rows3, GramNear gpar12 (entry tab12 i) nd12.n (frameCoords (LinePackings.Certificates.twelveFrame)) (1 / (nd12.E : ℝ)) :=
  (gramNChunk_sound (LinePackings.Certificates.nearEnc_twelveFrame) Near12Batch3.ok0)

def rows4 : List Nat :=
  Near12Batch4.idx0

theorem sound4 : ∀ i ∈ rows4, GramNear gpar12 (entry tab12 i) nd12.n (frameCoords (LinePackings.Certificates.twelveFrame)) (1 / (nd12.E : ℝ)) :=
  (gramNChunk_sound (LinePackings.Certificates.nearEnc_twelveFrame) Near12Batch4.ok0)

end Near12Rows12

def near12Idx12 : List Nat :=
  ((Near12Rows12.rows0 ++ Near12Rows12.rows1) ++ (Near12Rows12.rows2 ++ (Near12Rows12.rows3 ++ Near12Rows12.rows4)))

theorem near12_12 : ∀ i ∈ near12Idx12, GramNear gpar12 (entry tab12 i) nd12.n (frameCoords (LinePackings.Certificates.twelveFrame)) (1 / (nd12.E : ℝ)) :=
  (forall_append (forall_append Near12Rows12.sound0
    Near12Rows12.sound1)
    (forall_append Near12Rows12.sound2
    (forall_append Near12Rows12.sound3
    Near12Rows12.sound4)))

end LinePackings.Certificates.Map
