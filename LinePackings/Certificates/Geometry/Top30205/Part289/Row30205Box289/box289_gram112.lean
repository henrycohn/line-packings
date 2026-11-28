module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Geometry.Top30205.Part289.Row30205Box289.Bounds

public import LinePackings.Certificates.Geometry.Top30205.Part289.Row30205Box289.Bounds

/-! # Gram and frame checks on coherence interval 289
-/

@[expose] public section
namespace LinePackings.Certificates.Geometry.Top30205
open RankThreeGram Census Census.PackedDisk
open Schur.Orientations

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box289_gram112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box289_gram72_right.bind (run signs 32 0x65436452435254325431312042b921b943b853b753b692b632b6b296927676b572b5b365b26542653265b16521659184987487b365b361b3b473b653b453b15381536582543131908230))).map Grid.toRows)
private def box289_gram112_run0 : Option (Grid 12) := box289_gram112_run0Rows.map Grid.ofRows
private theorem box289_gram112_run0_eq : (box289_gram72_right.bind (run signs 32 0x65436452435254325431312042b921b943b853b753b692b632b6b296927676b572b5b365b26542653265b16521659184987487b365b361b3b473b653b453b15381536582543131908230)) = box289_gram112_run0 := by decide +kernel

private def box289_gram112_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box289_gram112_run0.bind (run signs 5 0x65436452435254325431))).map Grid.toRows)
private def box289_gram112_run32 : Option (Grid 12) := box289_gram112_run32Rows.map Grid.ofRows
private theorem box289_gram112_run32_eq : (box289_gram112_run0.bind (run signs 5 0x65436452435254325431)) = box289_gram112_run32 := by decide +kernel

private theorem box289_gram112_run : box289_gram72_right.bind (run signs 37 0x65436452435254325431312042b921b943b853b753b692b632b6b296927676b572b5b365b26542653265b16521659184987487b365b361b3b473b653b453b15381536582543131908230) = box289_gram112_run32 :=
  run_from_eq signs 32 5 0x65436452435254325431312042b921b943b853b753b692b632b6b296927676b572b5b365b26542653265b16521659184987487b365b361b3b473b653b453b15381536582543131908230 box289_gram112_run0_eq (box289_gram112_run32_eq)

def box289_gram112 : Tree 12 := .close 37 0x65436452435254325431312042b921b943b853b753b692b632b6b296927676b572b5b365b26542653265b16521659184987487b365b361b3b473b653b453b15381536582543131908230
theorem box289_gram112_checked : box289_gram112.checkToFrom signs ((TwelveFrame.finish placements) bounds289) box289_gram72_right = true :=
  Tree.checkToFrom_close_eq box289_gram112_run (by decide +kernel)

end LinePackings.Certificates.Geometry.Top30205
