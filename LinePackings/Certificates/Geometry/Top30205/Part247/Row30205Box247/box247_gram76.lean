module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Geometry.Top30205.Part247.Row30205Box247.Bounds

public import LinePackings.Certificates.Geometry.Top30205.Part247.Row30205Box247.Bounds

/-! # Gram and frame checks on coherence interval 247
-/

@[expose] public section
namespace LinePackings.Certificates.Geometry.Top30205
open RankThreeGram Census Census.PackedDisk
open Schur.Orientations

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box247_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box247_gram46_right.bind (run signs 32 0x7453546243525431312042b921b943b853b7649753b692b632b6b296927676b572b5b365b2653265b16521659184987487b365b361b3b473b653b453b153815354313190))).map Grid.toRows)
private def box247_gram76_run0 : Option (Grid 12) := box247_gram76_run0Rows.map Grid.ofRows
private theorem box247_gram76_run0_eq : (box247_gram46_right.bind (run signs 32 0x7453546243525431312042b921b943b853b7649753b692b632b6b296927676b572b5b365b2653265b16521659184987487b365b361b3b473b653b453b153815354313190)) = box247_gram76_run0 := by decide +kernel

private def box247_gram76_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box247_gram76_run0.bind (run signs 2 0x74535462))).map Grid.toRows)
private def box247_gram76_run32 : Option (Grid 12) := box247_gram76_run32Rows.map Grid.ofRows
private theorem box247_gram76_run32_eq : (box247_gram76_run0.bind (run signs 2 0x74535462)) = box247_gram76_run32 := by decide +kernel

private theorem box247_gram76_run : box247_gram46_right.bind (run signs 34 0x7453546243525431312042b921b943b853b7649753b692b632b6b296927676b572b5b365b2653265b16521659184987487b365b361b3b473b653b453b153815354313190) = box247_gram76_run32 :=
  run_from_eq signs 32 2 0x7453546243525431312042b921b943b853b7649753b692b632b6b296927676b572b5b365b2653265b16521659184987487b365b361b3b473b653b453b153815354313190 box247_gram76_run0_eq (box247_gram76_run32_eq)

def box247_gram76 : Tree 12 := .close 34 0x7453546243525431312042b921b943b853b7649753b692b632b6b296927676b572b5b365b2653265b16521659184987487b365b361b3b473b653b453b153815354313190
theorem box247_gram76_checked : box247_gram76.checkToFrom signs ((TwelveFrame.finish placements) bounds247) box247_gram46_right = true :=
  Tree.checkToFrom_close_eq box247_gram76_run (by decide +kernel)

end LinePackings.Certificates.Geometry.Top30205
