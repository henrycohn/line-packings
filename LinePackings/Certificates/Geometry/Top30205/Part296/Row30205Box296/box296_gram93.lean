module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Geometry.Top30205.Part296.Row30205Box296.Bounds

public import LinePackings.Certificates.Geometry.Top30205.Part296.Row30205Box296.Bounds

/-! # Gram and frame checks on coherence interval 296
-/

@[expose] public section
namespace LinePackings.Certificates.Geometry.Top30205
open RankThreeGram Census Census.PackedDisk
open Schur.Orientations

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box296_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box296_gram87_right.bind (run signs 32 0x645265425431312042b921b943b853b732b732b6b29672b56485b26592654265b1652165918495b385b365b361b3b493b45364539543658293b1543131208210))).map Grid.toRows)
private def box296_gram93_run0 : Option (Grid 12) := box296_gram93_run0Rows.map Grid.ofRows
private theorem box296_gram93_run0_eq : (box296_gram87_right.bind (run signs 32 0x645265425431312042b921b943b853b732b732b6b29672b56485b26592654265b1652165918495b385b365b361b3b493b45364539543658293b1543131208210)) = box296_gram93_run0 := by decide +kernel

private theorem box296_gram93_run : box296_gram87_right.bind (run signs 32 0x645265425431312042b921b943b853b732b732b6b29672b56485b26592654265b1652165918495b385b365b361b3b493b45364539543658293b1543131208210) = box296_gram93_run0 :=
  box296_gram93_run0_eq

def box296_gram93 : Tree 12 := .close 32 0x645265425431312042b921b943b853b732b732b6b29672b56485b26592654265b1652165918495b385b365b361b3b493b45364539543658293b1543131208210
theorem box296_gram93_checked : box296_gram93.checkToFrom signs ((TwelveFrame.finish placements) bounds296) box296_gram87_right = true :=
  Tree.checkToFrom_close_eq box296_gram93_run (by decide +kernel)

end LinePackings.Certificates.Geometry.Top30205
