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

private def box293_gram114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box293_gram74_right.bind (run signs 32 0x65436452435254325431312042b921b943b853b753b692b632b6b296927676b572b5b365b26542653265b16521659184987487b365b361b3b473b653b453b15381536582543131908230))).map Grid.toRows)
private def box293_gram114_run0 : Option (Grid 12) := box293_gram114_run0Rows.map Grid.ofRows
private theorem box293_gram114_run0_eq : (box293_gram74_right.bind (run signs 32 0x65436452435254325431312042b921b943b853b753b692b632b6b296927676b572b5b365b26542653265b16521659184987487b365b361b3b473b653b453b15381536582543131908230)) = box293_gram114_run0 := by decide +kernel

private def box293_gram114_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box293_gram114_run0.bind (run signs 5 0x65436452435254325431))).map Grid.toRows)
private def box293_gram114_run32 : Option (Grid 12) := box293_gram114_run32Rows.map Grid.ofRows
private theorem box293_gram114_run32_eq : (box293_gram114_run0.bind (run signs 5 0x65436452435254325431)) = box293_gram114_run32 := by decide +kernel

private theorem box293_gram114_run : box293_gram74_right.bind (run signs 37 0x65436452435254325431312042b921b943b853b753b692b632b6b296927676b572b5b365b26542653265b16521659184987487b365b361b3b473b653b453b15381536582543131908230) = box293_gram114_run32 :=
  run_from_eq signs 32 5 0x65436452435254325431312042b921b943b853b753b692b632b6b296927676b572b5b365b26542653265b16521659184987487b365b361b3b473b653b453b15381536582543131908230 box293_gram114_run0_eq (box293_gram114_run32_eq)

def box293_gram114 : Tree 12 := .close 37 0x65436452435254325431312042b921b943b853b753b692b632b6b296927676b572b5b365b26542653265b16521659184987487b365b361b3b473b653b453b15381536582543131908230
theorem box293_gram114_checked : box293_gram114.checkToFrom signs ((TwelveFrame.finish placements) bounds293) box293_gram74_right = true :=
  Tree.checkToFrom_close_eq box293_gram114_run (by decide +kernel)

end LinePackings.Certificates.Geometry.Top30205
