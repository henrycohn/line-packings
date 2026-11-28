module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Geometry.Top30205.Part313.Row30205Box313.Bounds

public import LinePackings.Certificates.Geometry.Top30205.Part313.Row30205Box313.Bounds

/-! # Gram and frame checks on coherence interval 313
-/

@[expose] public section
namespace LinePackings.Certificates.Geometry.Top30205
open RankThreeGram Census Census.PackedDisk
open Schur.Orientations

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box313_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box313_gram57_left.bind (run signs 27 0xa062a051a2b0ba7060b9a0b690b6b296a586a28686737063865360b26582b0629052a05160ba95b692b682b6b296ba86a58676b365b3))).map Grid.toRows)
private def box313_gram58_run0 : Option (Grid 12) := box313_gram58_run0Rows.map Grid.ofRows
private theorem box313_gram58_run0_eq : (box313_gram57_left.bind (run signs 27 0xa062a051a2b0ba7060b9a0b690b6b296a586a28686737063865360b26582b0629052a05160ba95b692b682b6b296ba86a58676b365b3)) = box313_gram58_run0 := by decide +kernel

private theorem box313_gram58_run : box313_gram57_left.bind (run signs 27 0xa062a051a2b0ba7060b9a0b690b6b296a586a28686737063865360b26582b0629052a05160ba95b692b682b6b296ba86a58676b365b3) = box313_gram58_run0 :=
  box313_gram58_run0_eq

def box313_gram58 : Tree 12 := .close 27 0xa062a051a2b0ba7060b9a0b690b6b296a586a28686737063865360b26582b0629052a05160ba95b692b682b6b296ba86a58676b365b3
theorem box313_gram58_checked : box313_gram58.checkToFrom signs ((TwelveFrame.finish placements) bounds313) box313_gram57_left = true :=
  Tree.checkToFrom_close_eq box313_gram58_run (by decide +kernel)

end LinePackings.Certificates.Geometry.Top30205
