module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Geometry.Top30205.Part303.Row30205Box303.Bounds

public import LinePackings.Certificates.Geometry.Top30205.Part303.Row30205Box303.Bounds

/-! # Gram and frame checks on coherence interval 303
-/

@[expose] public section
namespace LinePackings.Certificates.Geometry.Top30205
open RankThreeGram Census Census.PackedDisk
open Schur.Orientations

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box303_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box303_gram97_right.bind (run signs 32 0x645265425431312042b921b943b853b732b732b6b29672b56485b26592654265b1652165918495b385b365b361b3b493b45364539543658293b1543131208210))).map Grid.toRows)
private def box303_gram103_run0 : Option (Grid 12) := box303_gram103_run0Rows.map Grid.ofRows
private theorem box303_gram103_run0_eq : (box303_gram97_right.bind (run signs 32 0x645265425431312042b921b943b853b732b732b6b29672b56485b26592654265b1652165918495b385b365b361b3b493b45364539543658293b1543131208210)) = box303_gram103_run0 := by decide +kernel

private theorem box303_gram103_run : box303_gram97_right.bind (run signs 32 0x645265425431312042b921b943b853b732b732b6b29672b56485b26592654265b1652165918495b385b365b361b3b493b45364539543658293b1543131208210) = box303_gram103_run0 :=
  box303_gram103_run0_eq

def box303_gram103 : Tree 12 := .close 32 0x645265425431312042b921b943b853b732b732b6b29672b56485b26592654265b1652165918495b385b365b361b3b493b45364539543658293b1543131208210
theorem box303_gram103_checked : box303_gram103.checkToFrom signs ((TwelveFrame.finish placements) bounds303) box303_gram97_right = true :=
  Tree.checkToFrom_close_eq box303_gram103_run (by decide +kernel)

end LinePackings.Certificates.Geometry.Top30205
