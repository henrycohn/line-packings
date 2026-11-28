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

private def box313_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box313_gram64_right.bind (run signs 5 0x206565b360b365828230))).map Grid.toRows)
private def box313_gram68_run0 : Option (Grid 12) := box313_gram68_run0Rows.map Grid.ofRows
private theorem box313_gram68_run0_eq : (box313_gram64_right.bind (run signs 5 0x206565b360b365828230)) = box313_gram68_run0 := by decide +kernel

private theorem box313_gram68_run : box313_gram64_right.bind (run signs 5 0x206565b360b365828230) = box313_gram68_run0 :=
  box313_gram68_run0_eq

def box313_gram68 : Tree 12 := .close 5 0x206565b360b365828230
theorem box313_gram68_checked : box313_gram68.checkToFrom signs ((TwelveFrame.finish placements) bounds313) box313_gram64_right = true :=
  Tree.checkToFrom_close_eq box313_gram68_run (by decide +kernel)

end LinePackings.Certificates.Geometry.Top30205
