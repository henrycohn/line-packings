module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Geometry.Top30205.Part249.Row30205Box249.Bounds

public import LinePackings.Certificates.Geometry.Top30205.Part249.Row30205Box249.Bounds

/-! # Gram and frame checks on coherence interval 249
-/

@[expose] public section
namespace LinePackings.Certificates.Geometry.Top30205
open RankThreeGram Census Census.PackedDisk
open Schur.Orientations

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box249_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box249_gram30_left.bind (run signs 20 0xb0a7b096ba86a894867370639062a051a9b076a0ba70983060ba60b9a0b690b6b096ba8676b360b3))).map Grid.toRows)
private def box249_gram31_run0 : Option (Grid 12) := box249_gram31_run0Rows.map Grid.ofRows
private theorem box249_gram31_run0_eq : (box249_gram30_left.bind (run signs 20 0xb0a7b096ba86a894867370639062a051a9b076a0ba70983060ba60b9a0b690b6b096ba8676b360b3)) = box249_gram31_run0 := by decide +kernel

private theorem box249_gram31_run : box249_gram30_left.bind (run signs 20 0xb0a7b096ba86a894867370639062a051a9b076a0ba70983060ba60b9a0b690b6b096ba8676b360b3) = box249_gram31_run0 :=
  box249_gram31_run0_eq

def box249_gram31 : Tree 12 := .close 20 0xb0a7b096ba86a894867370639062a051a9b076a0ba70983060ba60b9a0b690b6b096ba8676b360b3
theorem box249_gram31_checked : box249_gram31.checkToFrom signs ((TwelveFrame.finish placements) bounds249) box249_gram30_left = true :=
  Tree.checkToFrom_close_eq box249_gram31_run (by decide +kernel)

end LinePackings.Certificates.Geometry.Top30205
