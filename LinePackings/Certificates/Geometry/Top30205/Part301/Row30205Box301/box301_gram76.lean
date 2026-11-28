module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Geometry.Top30205.Part301.Row30205Box301.Bounds

public import LinePackings.Certificates.Geometry.Top30205.Part301.Row30205Box301.Bounds

/-! # Gram and frame checks on coherence interval 301
-/

@[expose] public section
namespace LinePackings.Certificates.Geometry.Top30205
open RankThreeGram Census Census.PackedDisk
open Schur.Orientations

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box301_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box301_gram72_right.bind (run signs 28 0x53415431312054b921b943b895b692b632b6b496b286b265b16561a49184325465b38653b453645381536153954365825431215082303120))).map Grid.toRows)
private def box301_gram76_run0 : Option (Grid 12) := box301_gram76_run0Rows.map Grid.ofRows
private theorem box301_gram76_run0_eq : (box301_gram72_right.bind (run signs 28 0x53415431312054b921b943b895b692b632b6b496b286b265b16561a49184325465b38653b453645381536153954365825431215082303120)) = box301_gram76_run0 := by decide +kernel

private theorem box301_gram76_run : box301_gram72_right.bind (run signs 28 0x53415431312054b921b943b895b692b632b6b496b286b265b16561a49184325465b38653b453645381536153954365825431215082303120) = box301_gram76_run0 :=
  box301_gram76_run0_eq

def box301_gram76 : Tree 12 := .close 28 0x53415431312054b921b943b895b692b632b6b496b286b265b16561a49184325465b38653b453645381536153954365825431215082303120
theorem box301_gram76_checked : box301_gram76.checkToFrom signs ((TwelveFrame.finish placements) bounds301) box301_gram72_right = true :=
  Tree.checkToFrom_close_eq box301_gram76_run (by decide +kernel)

end LinePackings.Certificates.Geometry.Top30205
