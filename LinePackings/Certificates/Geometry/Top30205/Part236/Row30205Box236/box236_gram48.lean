module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Geometry.Top30205.Part236.Row30205Box236.Bounds

public import LinePackings.Certificates.Geometry.Top30205.Part236.Row30205Box236.Bounds

/-! # Gram and frame checks on coherence interval 236
-/

@[expose] public section
namespace LinePackings.Certificates.Geometry.Top30205
open RankThreeGram Census Census.PackedDisk
open Schur.Orientations

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box236_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box236_gram44_right.bind (run signs 20 0x645265315431312061ba42b921b943b853b732b631b66485b2654265b16565b361b3b493b4536453))).map Grid.toRows)
private def box236_gram48_run0 : Option (Grid 12) := box236_gram48_run0Rows.map Grid.ofRows
private theorem box236_gram48_run0_eq : (box236_gram44_right.bind (run signs 20 0x645265315431312061ba42b921b943b853b732b631b66485b2654265b16565b361b3b493b4536453)) = box236_gram48_run0 := by decide +kernel

private theorem box236_gram48_run : box236_gram44_right.bind (run signs 20 0x645265315431312061ba42b921b943b853b732b631b66485b2654265b16565b361b3b493b4536453) = box236_gram48_run0 :=
  box236_gram48_run0_eq

def box236_gram48 : Tree 12 := .close 20 0x645265315431312061ba42b921b943b853b732b631b66485b2654265b16565b361b3b493b4536453
theorem box236_gram48_checked : box236_gram48.checkToFrom signs ((TwelveFrame.finish placements) bounds236) box236_gram44_right = true :=
  Tree.checkToFrom_close_eq box236_gram48_run (by decide +kernel)

end LinePackings.Certificates.Geometry.Top30205
