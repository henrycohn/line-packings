module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Geometry.Top30205.Part300.Row30205Box300.Bounds

public import LinePackings.Certificates.Geometry.Top30205.Part300.Row30205Box300.Bounds

/-! # Gram and frame checks on coherence interval 300
-/

@[expose] public section
namespace LinePackings.Certificates.Geometry.Top30205
open RankThreeGram Census Census.PackedDisk
open Schur.Orientations

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box300_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box300_gram67_right.bind (run signs 32 0x504240515431312054b942b921b943b895b692b632b6b496b28664854285b2653265b165918465b361b38653b453645381536153954365825431215082303120))).map Grid.toRows)
private def box300_gram75_run0 : Option (Grid 12) := box300_gram75_run0Rows.map Grid.ofRows
private theorem box300_gram75_run0_eq : (box300_gram67_right.bind (run signs 32 0x504240515431312054b942b921b943b895b692b632b6b496b28664854285b2653265b165918465b361b38653b453645381536153954365825431215082303120)) = box300_gram75_run0 := by decide +kernel

private theorem box300_gram75_run : box300_gram67_right.bind (run signs 32 0x504240515431312054b942b921b943b895b692b632b6b496b28664854285b2653265b165918465b361b38653b453645381536153954365825431215082303120) = box300_gram75_run0 :=
  box300_gram75_run0_eq

def box300_gram75 : Tree 12 := .close 32 0x504240515431312054b942b921b943b895b692b632b6b496b28664854285b2653265b165918465b361b38653b453645381536153954365825431215082303120
theorem box300_gram75_checked : box300_gram75.checkToFrom signs ((TwelveFrame.finish placements) bounds300) box300_gram67_right = true :=
  Tree.checkToFrom_close_eq box300_gram75_run (by decide +kernel)

end LinePackings.Certificates.Geometry.Top30205
