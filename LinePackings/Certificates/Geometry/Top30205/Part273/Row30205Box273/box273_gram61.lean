module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Geometry.Top30205.Part273.Row30205Box273.Bounds

public import LinePackings.Certificates.Geometry.Top30205.Part273.Row30205Box273.Bounds

/-! # Gram and frame checks on coherence interval 273
-/

@[expose] public section
namespace LinePackings.Certificates.Geometry.Top30205
open RankThreeGram Census Census.PackedDisk
open Schur.Orientations

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box273_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box273_gram55_right.bind (run signs 29 0x5431312054b921b943b853b795b692b632b6b496b286b365b2653265b16561a4918465b38653b453645381536153954365825431215082303120))).map Grid.toRows)
private def box273_gram61_run0 : Option (Grid 12) := box273_gram61_run0Rows.map Grid.ofRows
private theorem box273_gram61_run0_eq : (box273_gram55_right.bind (run signs 29 0x5431312054b921b943b853b795b692b632b6b496b286b365b2653265b16561a4918465b38653b453645381536153954365825431215082303120)) = box273_gram61_run0 := by decide +kernel

private theorem box273_gram61_run : box273_gram55_right.bind (run signs 29 0x5431312054b921b943b853b795b692b632b6b496b286b365b2653265b16561a4918465b38653b453645381536153954365825431215082303120) = box273_gram61_run0 :=
  box273_gram61_run0_eq

def box273_gram61 : Tree 12 := .close 29 0x5431312054b921b943b853b795b692b632b6b496b286b365b2653265b16561a4918465b38653b453645381536153954365825431215082303120
theorem box273_gram61_checked : box273_gram61.checkToFrom signs ((TwelveFrame.finish placements) bounds273) box273_gram55_right = true :=
  Tree.checkToFrom_close_eq box273_gram61_run (by decide +kernel)

end LinePackings.Certificates.Geometry.Top30205
