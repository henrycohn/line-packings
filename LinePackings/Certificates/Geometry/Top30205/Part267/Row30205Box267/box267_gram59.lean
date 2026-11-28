module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Geometry.Top30205.Part267.Row30205Box267.Bounds

public import LinePackings.Certificates.Geometry.Top30205.Part267.Row30205Box267.Bounds

/-! # Gram and frame checks on coherence interval 267
-/

@[expose] public section
namespace LinePackings.Certificates.Geometry.Top30205
open RankThreeGram Census Census.PackedDisk
open Schur.Orientations

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box267_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box267_gram53_right.bind (run signs 27 0x5431312054b921b943b895b692b632b6b496b286b2653265b16561a4918465b38653b453645381536153954365825431215082303120))).map Grid.toRows)
private def box267_gram59_run0 : Option (Grid 12) := box267_gram59_run0Rows.map Grid.ofRows
private theorem box267_gram59_run0_eq : (box267_gram53_right.bind (run signs 27 0x5431312054b921b943b895b692b632b6b496b286b2653265b16561a4918465b38653b453645381536153954365825431215082303120)) = box267_gram59_run0 := by decide +kernel

private theorem box267_gram59_run : box267_gram53_right.bind (run signs 27 0x5431312054b921b943b895b692b632b6b496b286b2653265b16561a4918465b38653b453645381536153954365825431215082303120) = box267_gram59_run0 :=
  box267_gram59_run0_eq

def box267_gram59 : Tree 12 := .close 27 0x5431312054b921b943b895b692b632b6b496b286b2653265b16561a4918465b38653b453645381536153954365825431215082303120
theorem box267_gram59_checked : box267_gram59.checkToFrom signs ((TwelveFrame.finish placements) bounds267) box267_gram53_right = true :=
  Tree.checkToFrom_close_eq box267_gram59_run (by decide +kernel)

end LinePackings.Certificates.Geometry.Top30205
