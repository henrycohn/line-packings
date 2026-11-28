module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Geometry.Top30205.Part295.Row30205Box295.Bounds

public import LinePackings.Certificates.Geometry.Top30205.Part295.Row30205Box295.Bounds

/-! # Gram and frame checks on coherence interval 295
-/

@[expose] public section
namespace LinePackings.Certificates.Geometry.Top30205
open RankThreeGram Census Census.PackedDisk
open Schur.Orientations

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box295_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box295_gram66_right.bind (run signs 28 0x53415431312054b921b943b895b692b632b6b496b286b265b16561a49184325465b38653b453645381536153954365825431215082303120))).map Grid.toRows)
private def box295_gram70_run0 : Option (Grid 12) := box295_gram70_run0Rows.map Grid.ofRows
private theorem box295_gram70_run0_eq : (box295_gram66_right.bind (run signs 28 0x53415431312054b921b943b895b692b632b6b496b286b265b16561a49184325465b38653b453645381536153954365825431215082303120)) = box295_gram70_run0 := by decide +kernel

private theorem box295_gram70_run : box295_gram66_right.bind (run signs 28 0x53415431312054b921b943b895b692b632b6b496b286b265b16561a49184325465b38653b453645381536153954365825431215082303120) = box295_gram70_run0 :=
  box295_gram70_run0_eq

def box295_gram70 : Tree 12 := .close 28 0x53415431312054b921b943b895b692b632b6b496b286b265b16561a49184325465b38653b453645381536153954365825431215082303120
theorem box295_gram70_checked : box295_gram70.checkToFrom signs ((TwelveFrame.finish placements) bounds295) box295_gram66_right = true :=
  Tree.checkToFrom_close_eq box295_gram70_run (by decide +kernel)

end LinePackings.Certificates.Geometry.Top30205
