module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Geometry.Top30205.Part241.Row30205Box241.Bounds

public import LinePackings.Certificates.Geometry.Top30205.Part241.Row30205Box241.Bounds

/-! # Gram and frame checks on coherence interval 241
-/

@[expose] public section
namespace LinePackings.Certificates.Geometry.Top30205
open RankThreeGram Census Census.PackedDisk
open Schur.Orientations

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box241_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box241_gram40_right.bind (run signs 32 0x7453546243525431312042b921b943b853b7649753b632b6b296927676b572b5b365b2653265b16521659184987487b365b361b37493b473b653b453b153815354313190))).map Grid.toRows)
private def box241_gram70_run0 : Option (Grid 12) := box241_gram70_run0Rows.map Grid.ofRows
private theorem box241_gram70_run0_eq : (box241_gram40_right.bind (run signs 32 0x7453546243525431312042b921b943b853b7649753b632b6b296927676b572b5b365b2653265b16521659184987487b365b361b37493b473b653b453b153815354313190)) = box241_gram70_run0 := by decide +kernel

private def box241_gram70_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box241_gram70_run0.bind (run signs 2 0x74535462))).map Grid.toRows)
private def box241_gram70_run32 : Option (Grid 12) := box241_gram70_run32Rows.map Grid.ofRows
private theorem box241_gram70_run32_eq : (box241_gram70_run0.bind (run signs 2 0x74535462)) = box241_gram70_run32 := by decide +kernel

private theorem box241_gram70_run : box241_gram40_right.bind (run signs 34 0x7453546243525431312042b921b943b853b7649753b632b6b296927676b572b5b365b2653265b16521659184987487b365b361b37493b473b653b453b153815354313190) = box241_gram70_run32 :=
  run_from_eq signs 32 2 0x7453546243525431312042b921b943b853b7649753b632b6b296927676b572b5b365b2653265b16521659184987487b365b361b37493b473b653b453b153815354313190 box241_gram70_run0_eq (box241_gram70_run32_eq)

def box241_gram70 : Tree 12 := .close 34 0x7453546243525431312042b921b943b853b7649753b632b6b296927676b572b5b365b2653265b16521659184987487b365b361b37493b473b653b453b153815354313190
theorem box241_gram70_checked : box241_gram70.checkToFrom signs ((TwelveFrame.finish placements) bounds241) box241_gram40_right = true :=
  Tree.checkToFrom_close_eq box241_gram70_run (by decide +kernel)

end LinePackings.Certificates.Geometry.Top30205
