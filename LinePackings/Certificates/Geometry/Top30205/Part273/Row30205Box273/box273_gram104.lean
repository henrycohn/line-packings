module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Geometry.Top30205.Part273.Row30205Box273.Bounds

public import LinePackings.Certificates.Geometry.Top30205.Part273.Row30205Box273.Bounds

/-! # Gram and frame checks on coherence interval 273
-/

@[expose] public section
namespace LinePackings.Certificates.Geometry.Top30205
open RankThreeGram Census Census.PackedDisk
open Schur.Orientations

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box273_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box273_gram66_right.bind (run signs 32 0x65436452435254325431312042b921b943b853b753b692b632b6b296927676b572b5b365b26542653265b16521659184987487b365b361b3b473b653b453b15381536582543131908230))).map Grid.toRows)
private def box273_gram104_run0 : Option (Grid 12) := box273_gram104_run0Rows.map Grid.ofRows
private theorem box273_gram104_run0_eq : (box273_gram66_right.bind (run signs 32 0x65436452435254325431312042b921b943b853b753b692b632b6b296927676b572b5b365b26542653265b16521659184987487b365b361b3b473b653b453b15381536582543131908230)) = box273_gram104_run0 := by decide +kernel

private def box273_gram104_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box273_gram104_run0.bind (run signs 5 0x65436452435254325431))).map Grid.toRows)
private def box273_gram104_run32 : Option (Grid 12) := box273_gram104_run32Rows.map Grid.ofRows
private theorem box273_gram104_run32_eq : (box273_gram104_run0.bind (run signs 5 0x65436452435254325431)) = box273_gram104_run32 := by decide +kernel

private theorem box273_gram104_run : box273_gram66_right.bind (run signs 37 0x65436452435254325431312042b921b943b853b753b692b632b6b296927676b572b5b365b26542653265b16521659184987487b365b361b3b473b653b453b15381536582543131908230) = box273_gram104_run32 :=
  run_from_eq signs 32 5 0x65436452435254325431312042b921b943b853b753b692b632b6b296927676b572b5b365b26542653265b16521659184987487b365b361b3b473b653b453b15381536582543131908230 box273_gram104_run0_eq (box273_gram104_run32_eq)

def box273_gram104 : Tree 12 := .close 37 0x65436452435254325431312042b921b943b853b753b692b632b6b296927676b572b5b365b26542653265b16521659184987487b365b361b3b473b653b453b15381536582543131908230
theorem box273_gram104_checked : box273_gram104.checkToFrom signs ((TwelveFrame.finish placements) bounds273) box273_gram66_right = true :=
  Tree.checkToFrom_close_eq box273_gram104_run (by decide +kernel)

end LinePackings.Certificates.Geometry.Top30205
