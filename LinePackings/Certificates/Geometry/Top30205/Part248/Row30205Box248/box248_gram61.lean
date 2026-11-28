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

private def box248_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box248_gram59_right.bind (run signs 20 0x645265315431312061ba42b921b943b853b731b66485b2654265b16585b365b361b3b493b4536453))).map Grid.toRows)
private def box248_gram61_run0 : Option (Grid 12) := box248_gram61_run0Rows.map Grid.ofRows
private theorem box248_gram61_run0_eq : (box248_gram59_right.bind (run signs 20 0x645265315431312061ba42b921b943b853b731b66485b2654265b16585b365b361b3b493b4536453)) = box248_gram61_run0 := by decide +kernel

private theorem box248_gram61_run : box248_gram59_right.bind (run signs 20 0x645265315431312061ba42b921b943b853b731b66485b2654265b16585b365b361b3b493b4536453) = box248_gram61_run0 :=
  box248_gram61_run0_eq

def box248_gram61 : Tree 12 := .close 20 0x645265315431312061ba42b921b943b853b731b66485b2654265b16585b365b361b3b493b4536453
theorem box248_gram61_checked : box248_gram61.checkToFrom signs ((TwelveFrame.finish placements) bounds248) box248_gram59_right = true :=
  Tree.checkToFrom_close_eq box248_gram61_run (by decide +kernel)

end LinePackings.Certificates.Geometry.Top30205
