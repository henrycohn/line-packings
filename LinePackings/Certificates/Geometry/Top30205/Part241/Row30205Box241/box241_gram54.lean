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

private def box241_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box241_gram48_right.bind (run signs 22 0x645265315431312061ba42b921b943b853b732b631b6b2966485b26592654265b16585b365b361b3b4536453))).map Grid.toRows)
private def box241_gram54_run0 : Option (Grid 12) := box241_gram54_run0Rows.map Grid.ofRows
private theorem box241_gram54_run0_eq : (box241_gram48_right.bind (run signs 22 0x645265315431312061ba42b921b943b853b732b631b6b2966485b26592654265b16585b365b361b3b4536453)) = box241_gram54_run0 := by decide +kernel

private theorem box241_gram54_run : box241_gram48_right.bind (run signs 22 0x645265315431312061ba42b921b943b853b732b631b6b2966485b26592654265b16585b365b361b3b4536453) = box241_gram54_run0 :=
  box241_gram54_run0_eq

def box241_gram54 : Tree 12 := .close 22 0x645265315431312061ba42b921b943b853b732b631b6b2966485b26592654265b16585b365b361b3b4536453
theorem box241_gram54_checked : box241_gram54.checkToFrom signs ((TwelveFrame.finish placements) bounds241) box241_gram48_right = true :=
  Tree.checkToFrom_close_eq box241_gram54_run (by decide +kernel)

end LinePackings.Certificates.Geometry.Top30205
