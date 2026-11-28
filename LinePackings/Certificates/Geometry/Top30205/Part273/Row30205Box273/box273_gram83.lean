module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Geometry.Top30205.Part273.Row30205Box273.Bounds

public import LinePackings.Certificates.Geometry.Top30205.Part273.Row30205Box273.Bounds

/-! # Gram and frame checks on coherence interval 273
-/

@[expose] public section
namespace LinePackings.Certificates.Geometry.Top30205
open RankThreeGram Census Census.PackedDisk
open Schur.Orientations

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box273_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box273_gram77_right.bind (run signs 20 0x645265425431312042b921b943b853b732b631b6b2966485b26592654265b16585b365b3b4536453))).map Grid.toRows)
private def box273_gram83_run0 : Option (Grid 12) := box273_gram83_run0Rows.map Grid.ofRows
private theorem box273_gram83_run0_eq : (box273_gram77_right.bind (run signs 20 0x645265425431312042b921b943b853b732b631b6b2966485b26592654265b16585b365b3b4536453)) = box273_gram83_run0 := by decide +kernel

private theorem box273_gram83_run : box273_gram77_right.bind (run signs 20 0x645265425431312042b921b943b853b732b631b6b2966485b26592654265b16585b365b3b4536453) = box273_gram83_run0 :=
  box273_gram83_run0_eq

def box273_gram83 : Tree 12 := .close 20 0x645265425431312042b921b943b853b732b631b6b2966485b26592654265b16585b365b3b4536453
theorem box273_gram83_checked : box273_gram83.checkToFrom signs ((TwelveFrame.finish placements) bounds273) box273_gram77_right = true :=
  Tree.checkToFrom_close_eq box273_gram83_run (by decide +kernel)

end LinePackings.Certificates.Geometry.Top30205
