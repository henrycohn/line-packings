module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Geometry.Top30205.Part266.Row30205Box266.Bounds

public import LinePackings.Certificates.Geometry.Top30205.Part266.Row30205Box266.Bounds

/-! # Gram and frame checks on coherence interval 266
-/

@[expose] public section
namespace LinePackings.Certificates.Geometry.Top30205
open RankThreeGram Census Census.PackedDisk
open Schur.Orientations

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box266_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box266_gram64_right.bind (run signs 32 0x65436452435254325431312042b921b943b853b753b692b632b6b296927676b572b5b365b26542653265b16521659184987487b365b361b37493b473b653b453b15381536582543131908230))).map Grid.toRows)
private def box266_gram100_run0 : Option (Grid 12) := box266_gram100_run0Rows.map Grid.ofRows
private theorem box266_gram100_run0_eq : (box266_gram64_right.bind (run signs 32 0x65436452435254325431312042b921b943b853b753b692b632b6b296927676b572b5b365b26542653265b16521659184987487b365b361b37493b473b653b453b15381536582543131908230)) = box266_gram100_run0 := by decide +kernel

private def box266_gram100_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box266_gram100_run0.bind (run signs 6 0x654364524352543254313120))).map Grid.toRows)
private def box266_gram100_run32 : Option (Grid 12) := box266_gram100_run32Rows.map Grid.ofRows
private theorem box266_gram100_run32_eq : (box266_gram100_run0.bind (run signs 6 0x654364524352543254313120)) = box266_gram100_run32 := by decide +kernel

private theorem box266_gram100_run : box266_gram64_right.bind (run signs 38 0x65436452435254325431312042b921b943b853b753b692b632b6b296927676b572b5b365b26542653265b16521659184987487b365b361b37493b473b653b453b15381536582543131908230) = box266_gram100_run32 :=
  run_from_eq signs 32 6 0x65436452435254325431312042b921b943b853b753b692b632b6b296927676b572b5b365b26542653265b16521659184987487b365b361b37493b473b653b453b15381536582543131908230 box266_gram100_run0_eq (box266_gram100_run32_eq)

def box266_gram100 : Tree 12 := .close 38 0x65436452435254325431312042b921b943b853b753b692b632b6b296927676b572b5b365b26542653265b16521659184987487b365b361b37493b473b653b453b15381536582543131908230
theorem box266_gram100_checked : box266_gram100.checkToFrom signs ((TwelveFrame.finish placements) bounds266) box266_gram64_right = true :=
  Tree.checkToFrom_close_eq box266_gram100_run (by decide +kernel)

end LinePackings.Certificates.Geometry.Top30205
