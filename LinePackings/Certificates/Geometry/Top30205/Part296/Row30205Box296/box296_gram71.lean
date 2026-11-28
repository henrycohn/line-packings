module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Geometry.Top30205.Part296.Row30205Box296.Bounds

public import LinePackings.Certificates.Geometry.Top30205.Part296.Row30205Box296.Bounds

/-! # Gram and frame checks on coherence interval 296
-/

@[expose] public section
namespace LinePackings.Certificates.Geometry.Top30205
open RankThreeGram Census Census.PackedDisk
open Schur.Orientations

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box296_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box296_gram63_right.bind (run signs 31 0x504240515431312054b942b921b943b895b692b632b6b496b28664854285b2653265b165918465b38653b453645381536153954365825431215082303120))).map Grid.toRows)
private def box296_gram71_run0 : Option (Grid 12) := box296_gram71_run0Rows.map Grid.ofRows
private theorem box296_gram71_run0_eq : (box296_gram63_right.bind (run signs 31 0x504240515431312054b942b921b943b895b692b632b6b496b28664854285b2653265b165918465b38653b453645381536153954365825431215082303120)) = box296_gram71_run0 := by decide +kernel

private theorem box296_gram71_run : box296_gram63_right.bind (run signs 31 0x504240515431312054b942b921b943b895b692b632b6b496b28664854285b2653265b165918465b38653b453645381536153954365825431215082303120) = box296_gram71_run0 :=
  box296_gram71_run0_eq

def box296_gram71 : Tree 12 := .close 31 0x504240515431312054b942b921b943b895b692b632b6b496b28664854285b2653265b165918465b38653b453645381536153954365825431215082303120
theorem box296_gram71_checked : box296_gram71.checkToFrom signs ((TwelveFrame.finish placements) bounds296) box296_gram63_right = true :=
  Tree.checkToFrom_close_eq box296_gram71_run (by decide +kernel)

end LinePackings.Certificates.Geometry.Top30205
