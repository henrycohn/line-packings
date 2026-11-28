module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Geometry.Top30205.Part303.Row30205Box303.Bounds

public import LinePackings.Certificates.Geometry.Top30205.Part303.Row30205Box303.Bounds

/-! # Gram and frame checks on coherence interval 303
-/

@[expose] public section
namespace LinePackings.Certificates.Geometry.Top30205
open RankThreeGram Census Census.PackedDisk
open Schur.Orientations

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box303_gram126_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box303_gram86_right.bind (run signs 32 0x65436452435254325431312042b921b943b853b753b692b632b6b296927676b572b5b365b26542653265b16521659184987487b365b361b37493b473b653b453b15381536582543131908230))).map Grid.toRows)
private def box303_gram126_run0 : Option (Grid 12) := box303_gram126_run0Rows.map Grid.ofRows
private theorem box303_gram126_run0_eq : (box303_gram86_right.bind (run signs 32 0x65436452435254325431312042b921b943b853b753b692b632b6b296927676b572b5b365b26542653265b16521659184987487b365b361b37493b473b653b453b15381536582543131908230)) = box303_gram126_run0 := by decide +kernel

private def box303_gram126_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box303_gram126_run0.bind (run signs 6 0x654364524352543254313120))).map Grid.toRows)
private def box303_gram126_run32 : Option (Grid 12) := box303_gram126_run32Rows.map Grid.ofRows
private theorem box303_gram126_run32_eq : (box303_gram126_run0.bind (run signs 6 0x654364524352543254313120)) = box303_gram126_run32 := by decide +kernel

private theorem box303_gram126_run : box303_gram86_right.bind (run signs 38 0x65436452435254325431312042b921b943b853b753b692b632b6b296927676b572b5b365b26542653265b16521659184987487b365b361b37493b473b653b453b15381536582543131908230) = box303_gram126_run32 :=
  run_from_eq signs 32 6 0x65436452435254325431312042b921b943b853b753b692b632b6b296927676b572b5b365b26542653265b16521659184987487b365b361b37493b473b653b453b15381536582543131908230 box303_gram126_run0_eq (box303_gram126_run32_eq)

def box303_gram126 : Tree 12 := .close 38 0x65436452435254325431312042b921b943b853b753b692b632b6b296927676b572b5b365b26542653265b16521659184987487b365b361b37493b473b653b453b15381536582543131908230
theorem box303_gram126_checked : box303_gram126.checkToFrom signs ((TwelveFrame.finish placements) bounds303) box303_gram86_right = true :=
  Tree.checkToFrom_close_eq box303_gram126_run (by decide +kernel)

end LinePackings.Certificates.Geometry.Top30205
