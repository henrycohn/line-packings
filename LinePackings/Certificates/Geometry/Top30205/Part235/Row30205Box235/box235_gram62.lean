module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Geometry.Top30205.Part235.Row30205Box235.Bounds

public import LinePackings.Certificates.Geometry.Top30205.Part235.Row30205Box235.Bounds

/-! # Gram and frame checks on coherence interval 235
-/

@[expose] public section
namespace LinePackings.Certificates.Geometry.Top30205
open RankThreeGram Census Census.PackedDisk
open Schur.Orientations

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box235_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box235_gram34_right.bind (run signs 32 0x7453546243525431312042b921b943b853b7649753b632b6b296927676b572b5b365b2653265b16521659184987487b365b361b3b473b653b453815354313190))).map Grid.toRows)
private def box235_gram62_run0 : Option (Grid 12) := box235_gram62_run0Rows.map Grid.ofRows
private theorem box235_gram62_run0_eq : (box235_gram34_right.bind (run signs 32 0x7453546243525431312042b921b943b853b7649753b632b6b296927676b572b5b365b2653265b16521659184987487b365b361b3b473b653b453815354313190)) = box235_gram62_run0 := by decide +kernel

private theorem box235_gram62_run : box235_gram34_right.bind (run signs 32 0x7453546243525431312042b921b943b853b7649753b632b6b296927676b572b5b365b2653265b16521659184987487b365b361b3b473b653b453815354313190) = box235_gram62_run0 :=
  box235_gram62_run0_eq

def box235_gram62 : Tree 12 := .close 32 0x7453546243525431312042b921b943b853b7649753b632b6b296927676b572b5b365b2653265b16521659184987487b365b361b3b473b653b453815354313190
theorem box235_gram62_checked : box235_gram62.checkToFrom signs ((TwelveFrame.finish placements) bounds235) box235_gram34_right = true :=
  Tree.checkToFrom_close_eq box235_gram62_run (by decide +kernel)

end LinePackings.Certificates.Geometry.Top30205
