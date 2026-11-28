module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Geometry.Top30205.Part293.Row30205Box293.Bounds

public import LinePackings.Certificates.Geometry.Top30205.Part293.Row30205Box293.Bounds

/-! # Gram and frame checks on coherence interval 293
-/

@[expose] public section
namespace LinePackings.Certificates.Geometry.Top30205
open RankThreeGram Census Census.PackedDisk
open Schur.Orientations

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box293_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box293_gram64_right.bind (run signs 27 0x5431312054b921b943b895b692b632b6b496b286b265b16561a49184325465b38653b453645381536153954365825431215082303120))).map Grid.toRows)
private def box293_gram68_run0 : Option (Grid 12) := box293_gram68_run0Rows.map Grid.ofRows
private theorem box293_gram68_run0_eq : (box293_gram64_right.bind (run signs 27 0x5431312054b921b943b895b692b632b6b496b286b265b16561a49184325465b38653b453645381536153954365825431215082303120)) = box293_gram68_run0 := by decide +kernel

private theorem box293_gram68_run : box293_gram64_right.bind (run signs 27 0x5431312054b921b943b895b692b632b6b496b286b265b16561a49184325465b38653b453645381536153954365825431215082303120) = box293_gram68_run0 :=
  box293_gram68_run0_eq

def box293_gram68 : Tree 12 := .close 27 0x5431312054b921b943b895b692b632b6b496b286b265b16561a49184325465b38653b453645381536153954365825431215082303120
theorem box293_gram68_checked : box293_gram68.checkToFrom signs ((TwelveFrame.finish placements) bounds293) box293_gram64_right = true :=
  Tree.checkToFrom_close_eq box293_gram68_run (by decide +kernel)

end LinePackings.Certificates.Geometry.Top30205
