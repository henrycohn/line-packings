module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Geometry.Top30205.Part261.Row30205Box261.Bounds

public import LinePackings.Certificates.Geometry.Top30205.Part261.Row30205Box261.Bounds

/-! # Gram and frame checks on coherence interval 261
-/

@[expose] public section
namespace LinePackings.Certificates.Geometry.Top30205
open RankThreeGram Census Census.PackedDisk
open Schur.Orientations

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box261_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box261_gram73_right.bind (run signs 32 0x645265425431312064b942b921b943b853b732b6b2966485b265926542653265b1652165918495b385b365b361b3b493b45364539543658293b1543131208210))).map Grid.toRows)
private def box261_gram77_run0 : Option (Grid 12) := box261_gram77_run0Rows.map Grid.ofRows
private theorem box261_gram77_run0_eq : (box261_gram73_right.bind (run signs 32 0x645265425431312064b942b921b943b853b732b6b2966485b265926542653265b1652165918495b385b365b361b3b493b45364539543658293b1543131208210)) = box261_gram77_run0 := by decide +kernel

private theorem box261_gram77_run : box261_gram73_right.bind (run signs 32 0x645265425431312064b942b921b943b853b732b6b2966485b265926542653265b1652165918495b385b365b361b3b493b45364539543658293b1543131208210) = box261_gram77_run0 :=
  box261_gram77_run0_eq

def box261_gram77 : Tree 12 := .close 32 0x645265425431312064b942b921b943b853b732b6b2966485b265926542653265b1652165918495b385b365b361b3b493b45364539543658293b1543131208210
theorem box261_gram77_checked : box261_gram77.checkToFrom signs ((TwelveFrame.finish placements) bounds261) box261_gram73_right = true :=
  Tree.checkToFrom_close_eq box261_gram77_run (by decide +kernel)

end LinePackings.Certificates.Geometry.Top30205
