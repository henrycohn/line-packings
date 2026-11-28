module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Geometry.Top30205.Part312.Row30205Box312.Bounds

public import LinePackings.Certificates.Geometry.Top30205.Part312.Row30205Box312.Bounds

/-! # Gram and frame checks on coherence interval 312
-/

@[expose] public section
namespace LinePackings.Certificates.Geometry.Top30205
open RankThreeGram Census Census.PackedDisk
open Schur.Orientations

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box312_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box312_gram57_left.bind (run signs 25 0xa062a051a2b0ba7060b9a0b690b6b296a586a2867063865360b26582b0629062821060ba60b985b692b682b681b690b6b296))).map Grid.toRows)
private def box312_gram58_run0 : Option (Grid 12) := box312_gram58_run0Rows.map Grid.ofRows
private theorem box312_gram58_run0_eq : (box312_gram57_left.bind (run signs 25 0xa062a051a2b0ba7060b9a0b690b6b296a586a2867063865360b26582b0629062821060ba60b985b692b682b681b690b6b296)) = box312_gram58_run0 := by decide +kernel

private theorem box312_gram58_run : box312_gram57_left.bind (run signs 25 0xa062a051a2b0ba7060b9a0b690b6b296a586a2867063865360b26582b0629062821060ba60b985b692b682b681b690b6b296) = box312_gram58_run0 :=
  box312_gram58_run0_eq

def box312_gram58 : Tree 12 := .close 25 0xa062a051a2b0ba7060b9a0b690b6b296a586a2867063865360b26582b0629062821060ba60b985b692b682b681b690b6b296
theorem box312_gram58_checked : box312_gram58.checkToFrom signs ((TwelveFrame.finish placements) bounds312) box312_gram57_left = true :=
  Tree.checkToFrom_close_eq box312_gram58_run (by decide +kernel)

end LinePackings.Certificates.Geometry.Top30205
