module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Geometry.Top30205.Part292.Row30205Box292.Bounds

public import LinePackings.Certificates.Geometry.Top30205.Part292.Row30205Box292.Bounds

/-! # Gram and frame checks on coherence interval 292
-/

@[expose] public section
namespace LinePackings.Certificates.Geometry.Top30205
open RankThreeGram Census Census.PackedDisk
open Schur.Orientations

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box292_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box292_gram36_left.bind (run signs 4 0x635232b6b29665b3))).map Grid.toRows)
private def box292_gram37_run0 : Option (Grid 12) := box292_gram37_run0Rows.map Grid.ofRows
private theorem box292_gram37_run0_eq : (box292_gram36_left.bind (run signs 4 0x635232b6b29665b3)) = box292_gram37_run0 := by decide +kernel

private theorem box292_gram37_run : box292_gram36_left.bind (run signs 4 0x635232b6b29665b3) = box292_gram37_run0 :=
  box292_gram37_run0_eq

def box292_gram37 : Tree 12 := .close 4 0x635232b6b29665b3
theorem box292_gram37_checked : box292_gram37.checkToFrom signs ((TwelveFrame.finish placements) bounds292) box292_gram36_left = true :=
  Tree.checkToFrom_close_eq box292_gram37_run (by decide +kernel)

end LinePackings.Certificates.Geometry.Top30205
