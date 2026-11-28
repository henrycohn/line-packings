module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Geometry.Top30205.Part304.Row30205Box304.Bounds

public import LinePackings.Certificates.Geometry.Top30205.Part304.Row30205Box304.Bounds

/-! # Gram and frame checks on coherence interval 304
-/

@[expose] public section
namespace LinePackings.Certificates.Geometry.Top30205
open RankThreeGram Census Census.PackedDisk
open Schur.Orientations

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box304_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box304_gram78_right.bind (run signs 28 0x53415431312054b921b943b895b692b632b6b496b286b265b16561a49184325465b38653b453645381536153954365825431215082303120))).map Grid.toRows)
private def box304_gram82_run0 : Option (Grid 12) := box304_gram82_run0Rows.map Grid.ofRows
private theorem box304_gram82_run0_eq : (box304_gram78_right.bind (run signs 28 0x53415431312054b921b943b895b692b632b6b496b286b265b16561a49184325465b38653b453645381536153954365825431215082303120)) = box304_gram82_run0 := by decide +kernel

private theorem box304_gram82_run : box304_gram78_right.bind (run signs 28 0x53415431312054b921b943b895b692b632b6b496b286b265b16561a49184325465b38653b453645381536153954365825431215082303120) = box304_gram82_run0 :=
  box304_gram82_run0_eq

def box304_gram82 : Tree 12 := .close 28 0x53415431312054b921b943b895b692b632b6b496b286b265b16561a49184325465b38653b453645381536153954365825431215082303120
theorem box304_gram82_checked : box304_gram82.checkToFrom signs ((TwelveFrame.finish placements) bounds304) box304_gram78_right = true :=
  Tree.checkToFrom_close_eq box304_gram82_run (by decide +kernel)

end LinePackings.Certificates.Geometry.Top30205
