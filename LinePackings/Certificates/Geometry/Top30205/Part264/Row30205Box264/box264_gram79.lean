module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Geometry.Top30205.Part264.Row30205Box264.Bounds

public import LinePackings.Certificates.Geometry.Top30205.Part264.Row30205Box264.Bounds

/-! # Gram and frame checks on coherence interval 264
-/

@[expose] public section
namespace LinePackings.Certificates.Geometry.Top30205
open RankThreeGram Census Census.PackedDisk
open Schur.Orientations

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box264_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box264_gram75_right.bind (run signs 32 0x645265425431312064b942b921b943b853b732b6b2966485b265926542653265b1652165918495b385b365b361b3b493b45364539543658293b1543131208210))).map Grid.toRows)
private def box264_gram79_run0 : Option (Grid 12) := box264_gram79_run0Rows.map Grid.ofRows
private theorem box264_gram79_run0_eq : (box264_gram75_right.bind (run signs 32 0x645265425431312064b942b921b943b853b732b6b2966485b265926542653265b1652165918495b385b365b361b3b493b45364539543658293b1543131208210)) = box264_gram79_run0 := by decide +kernel

private theorem box264_gram79_run : box264_gram75_right.bind (run signs 32 0x645265425431312064b942b921b943b853b732b6b2966485b265926542653265b1652165918495b385b365b361b3b493b45364539543658293b1543131208210) = box264_gram79_run0 :=
  box264_gram79_run0_eq

def box264_gram79 : Tree 12 := .close 32 0x645265425431312064b942b921b943b853b732b6b2966485b265926542653265b1652165918495b385b365b361b3b493b45364539543658293b1543131208210
theorem box264_gram79_checked : box264_gram79.checkToFrom signs ((TwelveFrame.finish placements) bounds264) box264_gram75_right = true :=
  Tree.checkToFrom_close_eq box264_gram79_run (by decide +kernel)

end LinePackings.Certificates.Geometry.Top30205
