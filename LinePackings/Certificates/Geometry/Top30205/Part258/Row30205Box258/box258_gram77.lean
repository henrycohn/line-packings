module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Geometry.Top30205.Part258.Row30205Box258.Bounds

public import LinePackings.Certificates.Geometry.Top30205.Part258.Row30205Box258.Bounds

/-! # Gram and frame checks on coherence interval 258
-/

@[expose] public section
namespace LinePackings.Certificates.Geometry.Top30205
open RankThreeGram Census Census.PackedDisk
open Schur.Orientations

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box258_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box258_gram73_right.bind (run signs 32 0x645265425431312064b942b921b943b853b732b6b2966485b265926542653265b1652165918495b385b365b361b3b493b45364539543658293b1543131208210))).map Grid.toRows)
private def box258_gram77_run0 : Option (Grid 12) := box258_gram77_run0Rows.map Grid.ofRows
private theorem box258_gram77_run0_eq : (box258_gram73_right.bind (run signs 32 0x645265425431312064b942b921b943b853b732b6b2966485b265926542653265b1652165918495b385b365b361b3b493b45364539543658293b1543131208210)) = box258_gram77_run0 := by decide +kernel

private theorem box258_gram77_run : box258_gram73_right.bind (run signs 32 0x645265425431312064b942b921b943b853b732b6b2966485b265926542653265b1652165918495b385b365b361b3b493b45364539543658293b1543131208210) = box258_gram77_run0 :=
  box258_gram77_run0_eq

def box258_gram77 : Tree 12 := .close 32 0x645265425431312064b942b921b943b853b732b6b2966485b265926542653265b1652165918495b385b365b361b3b493b45364539543658293b1543131208210
theorem box258_gram77_checked : box258_gram77.checkToFrom signs ((TwelveFrame.finish placements) bounds258) box258_gram73_right = true :=
  Tree.checkToFrom_close_eq box258_gram77_run (by decide +kernel)

end LinePackings.Certificates.Geometry.Top30205
