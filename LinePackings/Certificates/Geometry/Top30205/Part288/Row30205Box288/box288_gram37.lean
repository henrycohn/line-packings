module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Geometry.Top30205.Part288.Row30205Box288.Bounds

public import LinePackings.Certificates.Geometry.Top30205.Part288.Row30205Box288.Bounds

/-! # Gram and frame checks on coherence interval 288
-/

@[expose] public section
namespace LinePackings.Certificates.Geometry.Top30205
open RankThreeGram Census Census.PackedDisk
open Schur.Orientations

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box288_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box288_gram36_left.bind (run signs 4 0x635232b6b29665b3))).map Grid.toRows)
private def box288_gram37_run0 : Option (Grid 12) := box288_gram37_run0Rows.map Grid.ofRows
private theorem box288_gram37_run0_eq : (box288_gram36_left.bind (run signs 4 0x635232b6b29665b3)) = box288_gram37_run0 := by decide +kernel

private theorem box288_gram37_run : box288_gram36_left.bind (run signs 4 0x635232b6b29665b3) = box288_gram37_run0 :=
  box288_gram37_run0_eq

def box288_gram37 : Tree 12 := .close 4 0x635232b6b29665b3
theorem box288_gram37_checked : box288_gram37.checkToFrom signs ((TwelveFrame.finish placements) bounds288) box288_gram36_left = true :=
  Tree.checkToFrom_close_eq box288_gram37_run (by decide +kernel)

end LinePackings.Certificates.Geometry.Top30205
