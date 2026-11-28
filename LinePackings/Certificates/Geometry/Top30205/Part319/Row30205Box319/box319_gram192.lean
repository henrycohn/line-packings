module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Geometry.Top30205.Part319.Row30205Box319.Bounds

public import LinePackings.Certificates.Geometry.Top30205.Part319.Row30205Box319.Bounds

/-! # Gram and frame checks on coherence interval 319
-/

@[expose] public section
namespace LinePackings.Certificates.Geometry.Top30205
open RankThreeGram Census Census.PackedDisk
open Schur.Orientations

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box319_gram192_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box319_gram150_right.bind (run signs 32 0x65436452435254325431312042b921b943b853b753b692b632b6b296927676b572b5b365b26542653265b16521659184987487b365b361b3b473b653b453b153815354313190))).map Grid.toRows)
private def box319_gram192_run0 : Option (Grid 12) := box319_gram192_run0Rows.map Grid.ofRows
private theorem box319_gram192_run0_eq : (box319_gram150_right.bind (run signs 32 0x65436452435254325431312042b921b943b853b753b692b632b6b296927676b572b5b365b26542653265b16521659184987487b365b361b3b473b653b453b153815354313190)) = box319_gram192_run0 := by decide +kernel

private def box319_gram192_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box319_gram192_run0.bind (run signs 3 0x654364524352))).map Grid.toRows)
private def box319_gram192_run32 : Option (Grid 12) := box319_gram192_run32Rows.map Grid.ofRows
private theorem box319_gram192_run32_eq : (box319_gram192_run0.bind (run signs 3 0x654364524352)) = box319_gram192_run32 := by decide +kernel

private theorem box319_gram192_run : box319_gram150_right.bind (run signs 35 0x65436452435254325431312042b921b943b853b753b692b632b6b296927676b572b5b365b26542653265b16521659184987487b365b361b3b473b653b453b153815354313190) = box319_gram192_run32 :=
  run_from_eq signs 32 3 0x65436452435254325431312042b921b943b853b753b692b632b6b296927676b572b5b365b26542653265b16521659184987487b365b361b3b473b653b453b153815354313190 box319_gram192_run0_eq (box319_gram192_run32_eq)

def box319_gram192 : Tree 12 := .close 35 0x65436452435254325431312042b921b943b853b753b692b632b6b296927676b572b5b365b26542653265b16521659184987487b365b361b3b473b653b453b153815354313190
theorem box319_gram192_checked : box319_gram192.checkToFrom signs ((TwelveFrame.finish placements) bounds319) box319_gram150_right = true :=
  Tree.checkToFrom_close_eq box319_gram192_run (by decide +kernel)

end LinePackings.Certificates.Geometry.Top30205
