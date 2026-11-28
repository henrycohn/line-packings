module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Geometry.Top30205.Part274.Row30205Box274.Bounds

public import LinePackings.Certificates.Geometry.Top30205.Part274.Row30205Box274.Bounds

/-! # Gram and frame checks on coherence interval 274
-/

@[expose] public section
namespace LinePackings.Certificates.Geometry.Top30205
open RankThreeGram Census Census.PackedDisk
open Schur.Orientations

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box274_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box274_gram66_right.bind (run signs 32 0x65436452435254325431312042b921b943b853b753b692b632b6b296927676b572b5b365b26542653265b16521659184987487b365b361b37493b473b653b453b153815354313190))).map Grid.toRows)
private def box274_gram104_run0 : Option (Grid 12) := box274_gram104_run0Rows.map Grid.ofRows
private theorem box274_gram104_run0_eq : (box274_gram66_right.bind (run signs 32 0x65436452435254325431312042b921b943b853b753b692b632b6b296927676b572b5b365b26542653265b16521659184987487b365b361b37493b473b653b453b153815354313190)) = box274_gram104_run0 := by decide +kernel

private def box274_gram104_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box274_gram104_run0.bind (run signs 4 0x6543645243525432))).map Grid.toRows)
private def box274_gram104_run32 : Option (Grid 12) := box274_gram104_run32Rows.map Grid.ofRows
private theorem box274_gram104_run32_eq : (box274_gram104_run0.bind (run signs 4 0x6543645243525432)) = box274_gram104_run32 := by decide +kernel

private theorem box274_gram104_run : box274_gram66_right.bind (run signs 36 0x65436452435254325431312042b921b943b853b753b692b632b6b296927676b572b5b365b26542653265b16521659184987487b365b361b37493b473b653b453b153815354313190) = box274_gram104_run32 :=
  run_from_eq signs 32 4 0x65436452435254325431312042b921b943b853b753b692b632b6b296927676b572b5b365b26542653265b16521659184987487b365b361b37493b473b653b453b153815354313190 box274_gram104_run0_eq (box274_gram104_run32_eq)

def box274_gram104 : Tree 12 := .close 36 0x65436452435254325431312042b921b943b853b753b692b632b6b296927676b572b5b365b26542653265b16521659184987487b365b361b37493b473b653b453b153815354313190
theorem box274_gram104_checked : box274_gram104.checkToFrom signs ((TwelveFrame.finish placements) bounds274) box274_gram66_right = true :=
  Tree.checkToFrom_close_eq box274_gram104_run (by decide +kernel)

end LinePackings.Certificates.Geometry.Top30205
