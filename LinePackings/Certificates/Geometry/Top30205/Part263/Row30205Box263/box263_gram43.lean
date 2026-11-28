module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Geometry.Top30205.Part263.Row30205Box263.Bounds

public import LinePackings.Certificates.Geometry.Top30205.Part263.Row30205Box263.Bounds

/-! # Gram and frame checks on coherence interval 263
-/

@[expose] public section
namespace LinePackings.Certificates.Geometry.Top30205
open RankThreeGram Census Census.PackedDisk
open Schur.Orientations

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box263_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box263_gram41_right.bind (run signs 29 0x20a7a28672b5a894a9649854b254825495b3b493706386536453658254829852854293b1b391a051953165315431a9b091b03190ba7031208210))).map Grid.toRows)
private def box263_gram43_run0 : Option (Grid 12) := box263_gram43_run0Rows.map Grid.ofRows
private theorem box263_gram43_run0_eq : (box263_gram41_right.bind (run signs 29 0x20a7a28672b5a894a9649854b254825495b3b493706386536453658254829852854293b1b391a051953165315431a9b091b03190ba7031208210)) = box263_gram43_run0 := by decide +kernel

private theorem box263_gram43_run : box263_gram41_right.bind (run signs 29 0x20a7a28672b5a894a9649854b254825495b3b493706386536453658254829852854293b1b391a051953165315431a9b091b03190ba7031208210) = box263_gram43_run0 :=
  box263_gram43_run0_eq

def box263_gram43 : Tree 12 := .close 29 0x20a7a28672b5a894a9649854b254825495b3b493706386536453658254829852854293b1b391a051953165315431a9b091b03190ba7031208210
theorem box263_gram43_checked : box263_gram43.checkToFrom signs ((TwelveFrame.finish placements) bounds263) box263_gram41_right = true :=
  Tree.checkToFrom_close_eq box263_gram43_run (by decide +kernel)

end LinePackings.Certificates.Geometry.Top30205
