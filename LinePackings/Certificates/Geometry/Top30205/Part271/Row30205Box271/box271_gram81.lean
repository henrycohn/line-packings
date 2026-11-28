module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Geometry.Top30205.Part271.Row30205Box271.Bounds

public import LinePackings.Certificates.Geometry.Top30205.Part271.Row30205Box271.Bounds

/-! # Gram and frame checks on coherence interval 271
-/

@[expose] public section
namespace LinePackings.Certificates.Geometry.Top30205
open RankThreeGram Census Census.PackedDisk
open Schur.Orientations

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box271_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box271_gram75_right.bind (run signs 32 0x645265425431312064b942b921b943b853b732b6b2966485b265926542653265b1652165918495b385b365b361b3b493b45364539543658293b1543131208210))).map Grid.toRows)
private def box271_gram81_run0 : Option (Grid 12) := box271_gram81_run0Rows.map Grid.ofRows
private theorem box271_gram81_run0_eq : (box271_gram75_right.bind (run signs 32 0x645265425431312064b942b921b943b853b732b6b2966485b265926542653265b1652165918495b385b365b361b3b493b45364539543658293b1543131208210)) = box271_gram81_run0 := by decide +kernel

private theorem box271_gram81_run : box271_gram75_right.bind (run signs 32 0x645265425431312064b942b921b943b853b732b6b2966485b265926542653265b1652165918495b385b365b361b3b493b45364539543658293b1543131208210) = box271_gram81_run0 :=
  box271_gram81_run0_eq

def box271_gram81 : Tree 12 := .close 32 0x645265425431312064b942b921b943b853b732b6b2966485b265926542653265b1652165918495b385b365b361b3b493b45364539543658293b1543131208210
theorem box271_gram81_checked : box271_gram81.checkToFrom signs ((TwelveFrame.finish placements) bounds271) box271_gram75_right = true :=
  Tree.checkToFrom_close_eq box271_gram81_run (by decide +kernel)

end LinePackings.Certificates.Geometry.Top30205
