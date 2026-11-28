module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Geometry.Top30205.Part248.Row30205Box248.Bounds

public import LinePackings.Certificates.Geometry.Top30205.Part248.Row30205Box248.Bounds

/-! # Gram and frame checks on coherence interval 248
-/

@[expose] public section
namespace LinePackings.Certificates.Geometry.Top30205
open RankThreeGram Census Census.PackedDisk
open Schur.Orientations

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box248_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box248_gram48_right.bind (run signs 32 0x7453546243525431312042b921b943b853b7649753b632b6b296927676b572b5b365b2653265b16521659184987487b365b361b3b473b653b453b153815354313190))).map Grid.toRows)
private def box248_gram78_run0 : Option (Grid 12) := box248_gram78_run0Rows.map Grid.ofRows
private theorem box248_gram78_run0_eq : (box248_gram48_right.bind (run signs 32 0x7453546243525431312042b921b943b853b7649753b632b6b296927676b572b5b365b2653265b16521659184987487b365b361b3b473b653b453b153815354313190)) = box248_gram78_run0 := by decide +kernel

private def box248_gram78_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box248_gram78_run0.bind (run signs 1 0x7453))).map Grid.toRows)
private def box248_gram78_run32 : Option (Grid 12) := box248_gram78_run32Rows.map Grid.ofRows
private theorem box248_gram78_run32_eq : (box248_gram78_run0.bind (run signs 1 0x7453)) = box248_gram78_run32 := by decide +kernel

private theorem box248_gram78_run : box248_gram48_right.bind (run signs 33 0x7453546243525431312042b921b943b853b7649753b632b6b296927676b572b5b365b2653265b16521659184987487b365b361b3b473b653b453b153815354313190) = box248_gram78_run32 :=
  run_from_eq signs 32 1 0x7453546243525431312042b921b943b853b7649753b632b6b296927676b572b5b365b2653265b16521659184987487b365b361b3b473b653b453b153815354313190 box248_gram78_run0_eq (box248_gram78_run32_eq)

def box248_gram78 : Tree 12 := .close 33 0x7453546243525431312042b921b943b853b7649753b632b6b296927676b572b5b365b2653265b16521659184987487b365b361b3b473b653b453b153815354313190
theorem box248_gram78_checked : box248_gram78.checkToFrom signs ((TwelveFrame.finish placements) bounds248) box248_gram48_right = true :=
  Tree.checkToFrom_close_eq box248_gram78_run (by decide +kernel)

end LinePackings.Certificates.Geometry.Top30205
