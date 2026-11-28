module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Geometry.Top30205.Part275.Row30205Box275.Bounds

public import LinePackings.Certificates.Geometry.Top30205.Part275.Row30205Box275.Bounds

/-! # Gram and frame checks on coherence interval 275
-/

@[expose] public section
namespace LinePackings.Certificates.Geometry.Top30205
open RankThreeGram Census Census.PackedDisk
open Schur.Orientations

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box275_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box275_gram55_right.bind (run signs 30 0x5431312054b921b943b853b795b692b632b6b496b2866485b365b2653265b16561a4918465b38653b453645381536153954365825431215082303120))).map Grid.toRows)
private def box275_gram61_run0 : Option (Grid 12) := box275_gram61_run0Rows.map Grid.ofRows
private theorem box275_gram61_run0_eq : (box275_gram55_right.bind (run signs 30 0x5431312054b921b943b853b795b692b632b6b496b2866485b365b2653265b16561a4918465b38653b453645381536153954365825431215082303120)) = box275_gram61_run0 := by decide +kernel

private theorem box275_gram61_run : box275_gram55_right.bind (run signs 30 0x5431312054b921b943b853b795b692b632b6b496b2866485b365b2653265b16561a4918465b38653b453645381536153954365825431215082303120) = box275_gram61_run0 :=
  box275_gram61_run0_eq

def box275_gram61 : Tree 12 := .close 30 0x5431312054b921b943b853b795b692b632b6b496b2866485b365b2653265b16561a4918465b38653b453645381536153954365825431215082303120
theorem box275_gram61_checked : box275_gram61.checkToFrom signs ((TwelveFrame.finish placements) bounds275) box275_gram55_right = true :=
  Tree.checkToFrom_close_eq box275_gram61_run (by decide +kernel)

end LinePackings.Certificates.Geometry.Top30205
