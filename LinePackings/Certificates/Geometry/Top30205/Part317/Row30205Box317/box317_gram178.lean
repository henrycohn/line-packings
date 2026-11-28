module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Geometry.Top30205.Part317.Row30205Box317.Bounds

public import LinePackings.Certificates.Geometry.Top30205.Part317.Row30205Box317.Bounds

/-! # Gram and frame checks on coherence interval 317
-/

@[expose] public section
namespace LinePackings.Certificates.Geometry.Top30205
open RankThreeGram Census Census.PackedDisk
open Schur.Orientations

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box317_gram178_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box317_gram136_right.bind (run signs 32 0x65436452435254325431312042b921b943b853b753b692b632b6b296927676b572b5b365b26542653265b16521659184987487b365b361b3b473b653b453b153815354313190))).map Grid.toRows)
private def box317_gram178_run0 : Option (Grid 12) := box317_gram178_run0Rows.map Grid.ofRows
private theorem box317_gram178_run0_eq : (box317_gram136_right.bind (run signs 32 0x65436452435254325431312042b921b943b853b753b692b632b6b296927676b572b5b365b26542653265b16521659184987487b365b361b3b473b653b453b153815354313190)) = box317_gram178_run0 := by decide +kernel

private def box317_gram178_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box317_gram178_run0.bind (run signs 3 0x654364524352))).map Grid.toRows)
private def box317_gram178_run32 : Option (Grid 12) := box317_gram178_run32Rows.map Grid.ofRows
private theorem box317_gram178_run32_eq : (box317_gram178_run0.bind (run signs 3 0x654364524352)) = box317_gram178_run32 := by decide +kernel

private theorem box317_gram178_run : box317_gram136_right.bind (run signs 35 0x65436452435254325431312042b921b943b853b753b692b632b6b296927676b572b5b365b26542653265b16521659184987487b365b361b3b473b653b453b153815354313190) = box317_gram178_run32 :=
  run_from_eq signs 32 3 0x65436452435254325431312042b921b943b853b753b692b632b6b296927676b572b5b365b26542653265b16521659184987487b365b361b3b473b653b453b153815354313190 box317_gram178_run0_eq (box317_gram178_run32_eq)

def box317_gram178 : Tree 12 := .close 35 0x65436452435254325431312042b921b943b853b753b692b632b6b296927676b572b5b365b26542653265b16521659184987487b365b361b3b473b653b453b153815354313190
theorem box317_gram178_checked : box317_gram178.checkToFrom signs ((TwelveFrame.finish placements) bounds317) box317_gram136_right = true :=
  Tree.checkToFrom_close_eq box317_gram178_run (by decide +kernel)

end LinePackings.Certificates.Geometry.Top30205
