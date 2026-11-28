module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Geometry.Top30205.Part257.Row30205Box257.Bounds

public import LinePackings.Certificates.Geometry.Top30205.Part257.Row30205Box257.Bounds

/-! # Gram and frame checks on coherence interval 257
-/

@[expose] public section
namespace LinePackings.Certificates.Geometry.Top30205
open RankThreeGram Census Census.PackedDisk
open Schur.Orientations

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box257_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box257_gram60_right.bind (run signs 32 0x65436452435254325431312042b921b943b853b753b692b632b6b296927676b572b5b365b26542653265b16521659184987487b365b361b3b473b653b453b15381536582543131908230))).map Grid.toRows)
private def box257_gram96_run0 : Option (Grid 12) := box257_gram96_run0Rows.map Grid.ofRows
private theorem box257_gram96_run0_eq : (box257_gram60_right.bind (run signs 32 0x65436452435254325431312042b921b943b853b753b692b632b6b296927676b572b5b365b26542653265b16521659184987487b365b361b3b473b653b453b15381536582543131908230)) = box257_gram96_run0 := by decide +kernel

private def box257_gram96_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box257_gram96_run0.bind (run signs 5 0x65436452435254325431))).map Grid.toRows)
private def box257_gram96_run32 : Option (Grid 12) := box257_gram96_run32Rows.map Grid.ofRows
private theorem box257_gram96_run32_eq : (box257_gram96_run0.bind (run signs 5 0x65436452435254325431)) = box257_gram96_run32 := by decide +kernel

private theorem box257_gram96_run : box257_gram60_right.bind (run signs 37 0x65436452435254325431312042b921b943b853b753b692b632b6b296927676b572b5b365b26542653265b16521659184987487b365b361b3b473b653b453b15381536582543131908230) = box257_gram96_run32 :=
  run_from_eq signs 32 5 0x65436452435254325431312042b921b943b853b753b692b632b6b296927676b572b5b365b26542653265b16521659184987487b365b361b3b473b653b453b15381536582543131908230 box257_gram96_run0_eq (box257_gram96_run32_eq)

def box257_gram96 : Tree 12 := .close 37 0x65436452435254325431312042b921b943b853b753b692b632b6b296927676b572b5b365b26542653265b16521659184987487b365b361b3b473b653b453b15381536582543131908230
theorem box257_gram96_checked : box257_gram96.checkToFrom signs ((TwelveFrame.finish placements) bounds257) box257_gram60_right = true :=
  Tree.checkToFrom_close_eq box257_gram96_run (by decide +kernel)

end LinePackings.Certificates.Geometry.Top30205
