module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Geometry.Top30205.Part292.Row30205Box292.Bounds

public import LinePackings.Certificates.Geometry.Top30205.Part292.Row30205Box292.Bounds

/-! # Gram and frame checks on coherence interval 292
-/

@[expose] public section
namespace LinePackings.Certificates.Geometry.Top30205
open RankThreeGram Census Census.PackedDisk
open Schur.Orientations

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box292_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box292_gram83_right.bind (run signs 28 0x645265425431312042b921b943b853b732b732b6b29672b56485b26592654265b1652165918495b385b365b361b3b493b453645395436582))).map Grid.toRows)
private def box292_gram89_run0 : Option (Grid 12) := box292_gram89_run0Rows.map Grid.ofRows
private theorem box292_gram89_run0_eq : (box292_gram83_right.bind (run signs 28 0x645265425431312042b921b943b853b732b732b6b29672b56485b26592654265b1652165918495b385b365b361b3b493b453645395436582)) = box292_gram89_run0 := by decide +kernel

private theorem box292_gram89_run : box292_gram83_right.bind (run signs 28 0x645265425431312042b921b943b853b732b732b6b29672b56485b26592654265b1652165918495b385b365b361b3b493b453645395436582) = box292_gram89_run0 :=
  box292_gram89_run0_eq

def box292_gram89 : Tree 12 := .close 28 0x645265425431312042b921b943b853b732b732b6b29672b56485b26592654265b1652165918495b385b365b361b3b493b453645395436582
theorem box292_gram89_checked : box292_gram89.checkToFrom signs ((TwelveFrame.finish placements) bounds292) box292_gram83_right = true :=
  Tree.checkToFrom_close_eq box292_gram89_run (by decide +kernel)

end LinePackings.Certificates.Geometry.Top30205
