module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Geometry.Top30205.Part233.Row30205Box233.Bounds

public import LinePackings.Certificates.Geometry.Top30205.Part233.Row30205Box233.Bounds

/-! # Gram and frame checks on coherence interval 233
-/

@[expose] public section
namespace LinePackings.Certificates.Geometry.Top30205
open RankThreeGram Census Census.PackedDisk
open Schur.Orientations

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box233_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box233_gram42_right.bind (run signs 19 0x645265315431312061ba42b921b943b853b732b631b66485b2654265b16565b3b493b4536453))).map Grid.toRows)
private def box233_gram46_run0 : Option (Grid 12) := box233_gram46_run0Rows.map Grid.ofRows
private theorem box233_gram46_run0_eq : (box233_gram42_right.bind (run signs 19 0x645265315431312061ba42b921b943b853b732b631b66485b2654265b16565b3b493b4536453)) = box233_gram46_run0 := by decide +kernel

private theorem box233_gram46_run : box233_gram42_right.bind (run signs 19 0x645265315431312061ba42b921b943b853b732b631b66485b2654265b16565b3b493b4536453) = box233_gram46_run0 :=
  box233_gram46_run0_eq

def box233_gram46 : Tree 12 := .close 19 0x645265315431312061ba42b921b943b853b732b631b66485b2654265b16565b3b493b4536453
theorem box233_gram46_checked : box233_gram46.checkToFrom signs ((TwelveFrame.finish placements) bounds233) box233_gram42_right = true :=
  Tree.checkToFrom_close_eq box233_gram46_run (by decide +kernel)

end LinePackings.Certificates.Geometry.Top30205
