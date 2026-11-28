module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Geometry.Top30205.Part285.Row30205Box285.Bounds

public import LinePackings.Certificates.Geometry.Top30205.Part285.Row30205Box285.Bounds

/-! # Gram and frame checks on coherence interval 285
-/

@[expose] public section
namespace LinePackings.Certificates.Geometry.Top30205
open RankThreeGram Census Census.PackedDisk
open Schur.Orientations

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box285_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box285_gram59_right.bind (run signs 29 0x53415431312054b921b943b895b692b632b6b496b2866485b2653265b165918465b361b38653b453645381536153954365825431215082303120))).map Grid.toRows)
private def box285_gram67_run0 : Option (Grid 12) := box285_gram67_run0Rows.map Grid.ofRows
private theorem box285_gram67_run0_eq : (box285_gram59_right.bind (run signs 29 0x53415431312054b921b943b895b692b632b6b496b2866485b2653265b165918465b361b38653b453645381536153954365825431215082303120)) = box285_gram67_run0 := by decide +kernel

private theorem box285_gram67_run : box285_gram59_right.bind (run signs 29 0x53415431312054b921b943b895b692b632b6b496b2866485b2653265b165918465b361b38653b453645381536153954365825431215082303120) = box285_gram67_run0 :=
  box285_gram67_run0_eq

def box285_gram67 : Tree 12 := .close 29 0x53415431312054b921b943b895b692b632b6b496b2866485b2653265b165918465b361b38653b453645381536153954365825431215082303120
theorem box285_gram67_checked : box285_gram67.checkToFrom signs ((TwelveFrame.finish placements) bounds285) box285_gram59_right = true :=
  Tree.checkToFrom_close_eq box285_gram67_run (by decide +kernel)

end LinePackings.Certificates.Geometry.Top30205
