module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Geometry.Top30205.Part253.Row30205Box253.Bounds

public import LinePackings.Certificates.Geometry.Top30205.Part253.Row30205Box253.Bounds

/-! # Gram and frame checks on coherence interval 253
-/

@[expose] public section
namespace LinePackings.Certificates.Geometry.Top30205
open RankThreeGram Census Census.PackedDisk
open Schur.Orientations

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box253_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box253_gram56_right.bind (run signs 32 0x65436452435254325431312042b921b943b853b753b692b632b6b296927676b572b5b365b26542653265b16521659184987487b365b361b37493b473b653b453b15381536582543131908230))).map Grid.toRows)
private def box253_gram92_run0 : Option (Grid 12) := box253_gram92_run0Rows.map Grid.ofRows
private theorem box253_gram92_run0_eq : (box253_gram56_right.bind (run signs 32 0x65436452435254325431312042b921b943b853b753b692b632b6b296927676b572b5b365b26542653265b16521659184987487b365b361b37493b473b653b453b15381536582543131908230)) = box253_gram92_run0 := by decide +kernel

private def box253_gram92_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box253_gram92_run0.bind (run signs 6 0x654364524352543254313120))).map Grid.toRows)
private def box253_gram92_run32 : Option (Grid 12) := box253_gram92_run32Rows.map Grid.ofRows
private theorem box253_gram92_run32_eq : (box253_gram92_run0.bind (run signs 6 0x654364524352543254313120)) = box253_gram92_run32 := by decide +kernel

private theorem box253_gram92_run : box253_gram56_right.bind (run signs 38 0x65436452435254325431312042b921b943b853b753b692b632b6b296927676b572b5b365b26542653265b16521659184987487b365b361b37493b473b653b453b15381536582543131908230) = box253_gram92_run32 :=
  run_from_eq signs 32 6 0x65436452435254325431312042b921b943b853b753b692b632b6b296927676b572b5b365b26542653265b16521659184987487b365b361b37493b473b653b453b15381536582543131908230 box253_gram92_run0_eq (box253_gram92_run32_eq)

def box253_gram92 : Tree 12 := .close 38 0x65436452435254325431312042b921b943b853b753b692b632b6b296927676b572b5b365b26542653265b16521659184987487b365b361b37493b473b653b453b15381536582543131908230
theorem box253_gram92_checked : box253_gram92.checkToFrom signs ((TwelveFrame.finish placements) bounds253) box253_gram56_right = true :=
  Tree.checkToFrom_close_eq box253_gram92_run (by decide +kernel)

end LinePackings.Certificates.Geometry.Top30205
