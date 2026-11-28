module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Geometry.Top30205.Part302.Row30205Box302.Bounds

public import LinePackings.Certificates.Geometry.Top30205.Part302.Row30205Box302.Bounds

/-! # Gram and frame checks on coherence interval 302
-/

@[expose] public section
namespace LinePackings.Certificates.Geometry.Top30205
open RankThreeGram Census Census.PackedDisk
open Schur.Orientations

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box302_gram124_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box302_gram84_right.bind (run signs 32 0x65436452435254325431312042b921b943b853b753b692b632b6b296927676b572b5b365b26542653265b16521659184987487b365b361b37493b473b653b453b153815354313190))).map Grid.toRows)
private def box302_gram124_run0 : Option (Grid 12) := box302_gram124_run0Rows.map Grid.ofRows
private theorem box302_gram124_run0_eq : (box302_gram84_right.bind (run signs 32 0x65436452435254325431312042b921b943b853b753b692b632b6b296927676b572b5b365b26542653265b16521659184987487b365b361b37493b473b653b453b153815354313190)) = box302_gram124_run0 := by decide +kernel

private def box302_gram124_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box302_gram124_run0.bind (run signs 4 0x6543645243525432))).map Grid.toRows)
private def box302_gram124_run32 : Option (Grid 12) := box302_gram124_run32Rows.map Grid.ofRows
private theorem box302_gram124_run32_eq : (box302_gram124_run0.bind (run signs 4 0x6543645243525432)) = box302_gram124_run32 := by decide +kernel

private theorem box302_gram124_run : box302_gram84_right.bind (run signs 36 0x65436452435254325431312042b921b943b853b753b692b632b6b296927676b572b5b365b26542653265b16521659184987487b365b361b37493b473b653b453b153815354313190) = box302_gram124_run32 :=
  run_from_eq signs 32 4 0x65436452435254325431312042b921b943b853b753b692b632b6b296927676b572b5b365b26542653265b16521659184987487b365b361b37493b473b653b453b153815354313190 box302_gram124_run0_eq (box302_gram124_run32_eq)

def box302_gram124 : Tree 12 := .close 36 0x65436452435254325431312042b921b943b853b753b692b632b6b296927676b572b5b365b26542653265b16521659184987487b365b361b37493b473b653b453b153815354313190
theorem box302_gram124_checked : box302_gram124.checkToFrom signs ((TwelveFrame.finish placements) bounds302) box302_gram84_right = true :=
  Tree.checkToFrom_close_eq box302_gram124_run (by decide +kernel)

end LinePackings.Certificates.Geometry.Top30205
