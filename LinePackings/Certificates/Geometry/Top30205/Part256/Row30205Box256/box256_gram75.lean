module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Geometry.Top30205.Part256.Row30205Box256.Bounds

public import LinePackings.Certificates.Geometry.Top30205.Part256.Row30205Box256.Bounds

/-! # Gram and frame checks on coherence interval 256
-/

@[expose] public section
namespace LinePackings.Certificates.Geometry.Top30205
open RankThreeGram Census Census.PackedDisk
open Schur.Orientations

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box256_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box256_gram71_right.bind (run signs 32 0x645265425431312064b942b921b943b853b732b6b2966485b265926542653265b1652165918495b385b365b361b3b493b45364539543658293b1543131208210))).map Grid.toRows)
private def box256_gram75_run0 : Option (Grid 12) := box256_gram75_run0Rows.map Grid.ofRows
private theorem box256_gram75_run0_eq : (box256_gram71_right.bind (run signs 32 0x645265425431312064b942b921b943b853b732b6b2966485b265926542653265b1652165918495b385b365b361b3b493b45364539543658293b1543131208210)) = box256_gram75_run0 := by decide +kernel

private theorem box256_gram75_run : box256_gram71_right.bind (run signs 32 0x645265425431312064b942b921b943b853b732b6b2966485b265926542653265b1652165918495b385b365b361b3b493b45364539543658293b1543131208210) = box256_gram75_run0 :=
  box256_gram75_run0_eq

def box256_gram75 : Tree 12 := .close 32 0x645265425431312064b942b921b943b853b732b6b2966485b265926542653265b1652165918495b385b365b361b3b493b45364539543658293b1543131208210
theorem box256_gram75_checked : box256_gram75.checkToFrom signs ((TwelveFrame.finish placements) bounds256) box256_gram71_right = true :=
  Tree.checkToFrom_close_eq box256_gram75_run (by decide +kernel)

end LinePackings.Certificates.Geometry.Top30205
