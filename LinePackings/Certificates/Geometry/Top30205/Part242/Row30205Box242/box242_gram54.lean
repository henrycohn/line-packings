module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Geometry.Top30205.Part242.Row30205Box242.Bounds

public import LinePackings.Certificates.Geometry.Top30205.Part242.Row30205Box242.Bounds

/-! # Gram and frame checks on coherence interval 242
-/

@[expose] public section
namespace LinePackings.Certificates.Geometry.Top30205
open RankThreeGram Census Census.PackedDisk
open Schur.Orientations

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box242_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box242_gram48_right.bind (run signs 22 0x645265315431312061ba42b921b943b853b732b631b6b2966485b26592654265b16585b365b361b3b4536453))).map Grid.toRows)
private def box242_gram54_run0 : Option (Grid 12) := box242_gram54_run0Rows.map Grid.ofRows
private theorem box242_gram54_run0_eq : (box242_gram48_right.bind (run signs 22 0x645265315431312061ba42b921b943b853b732b631b6b2966485b26592654265b16585b365b361b3b4536453)) = box242_gram54_run0 := by decide +kernel

private theorem box242_gram54_run : box242_gram48_right.bind (run signs 22 0x645265315431312061ba42b921b943b853b732b631b6b2966485b26592654265b16585b365b361b3b4536453) = box242_gram54_run0 :=
  box242_gram54_run0_eq

def box242_gram54 : Tree 12 := .close 22 0x645265315431312061ba42b921b943b853b732b631b6b2966485b26592654265b16585b365b361b3b4536453
theorem box242_gram54_checked : box242_gram54.checkToFrom signs ((TwelveFrame.finish placements) bounds242) box242_gram48_right = true :=
  Tree.checkToFrom_close_eq box242_gram54_run (by decide +kernel)

end LinePackings.Certificates.Geometry.Top30205
