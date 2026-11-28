module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Geometry.Top30205.Part291.Row30205Box291.Bounds

public import LinePackings.Certificates.Geometry.Top30205.Part291.Row30205Box291.Bounds

/-! # Gram and frame checks on coherence interval 291
-/

@[expose] public section
namespace LinePackings.Certificates.Geometry.Top30205
open RankThreeGram Census Census.PackedDisk
open Schur.Orientations

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box291_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box291_gram62_right.bind (run signs 27 0x5431312054b921b943b895b692b632b6b496b286b265b16561a49184325465b38653b453645381536153954365825431215082303120))).map Grid.toRows)
private def box291_gram66_run0 : Option (Grid 12) := box291_gram66_run0Rows.map Grid.ofRows
private theorem box291_gram66_run0_eq : (box291_gram62_right.bind (run signs 27 0x5431312054b921b943b895b692b632b6b496b286b265b16561a49184325465b38653b453645381536153954365825431215082303120)) = box291_gram66_run0 := by decide +kernel

private theorem box291_gram66_run : box291_gram62_right.bind (run signs 27 0x5431312054b921b943b895b692b632b6b496b286b265b16561a49184325465b38653b453645381536153954365825431215082303120) = box291_gram66_run0 :=
  box291_gram66_run0_eq

def box291_gram66 : Tree 12 := .close 27 0x5431312054b921b943b895b692b632b6b496b286b265b16561a49184325465b38653b453645381536153954365825431215082303120
theorem box291_gram66_checked : box291_gram66.checkToFrom signs ((TwelveFrame.finish placements) bounds291) box291_gram62_right = true :=
  Tree.checkToFrom_close_eq box291_gram66_run (by decide +kernel)

end LinePackings.Certificates.Geometry.Top30205
