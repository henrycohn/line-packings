module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Geometry.Top30205.Part246.Row30205Box246.Bounds

public import LinePackings.Certificates.Geometry.Top30205.Part246.Row30205Box246.Bounds

/-! # Gram and frame checks on coherence interval 246
-/

@[expose] public section
namespace LinePackings.Certificates.Geometry.Top30205
open RankThreeGram Census Census.PackedDisk
open Schur.Orientations

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box246_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box246_gram53_right.bind (run signs 15 0x6052504254314031312042b921b943b831b6b265b16565b361b360b3b453))).map Grid.toRows)
private def box246_gram55_run0 : Option (Grid 12) := box246_gram55_run0Rows.map Grid.ofRows
private theorem box246_gram55_run0_eq : (box246_gram53_right.bind (run signs 15 0x6052504254314031312042b921b943b831b6b265b16565b361b360b3b453)) = box246_gram55_run0 := by decide +kernel

private theorem box246_gram55_run : box246_gram53_right.bind (run signs 15 0x6052504254314031312042b921b943b831b6b265b16565b361b360b3b453) = box246_gram55_run0 :=
  box246_gram55_run0_eq

def box246_gram55 : Tree 12 := .close 15 0x6052504254314031312042b921b943b831b6b265b16565b361b360b3b453
theorem box246_gram55_checked : box246_gram55.checkToFrom signs ((TwelveFrame.finish placements) bounds246) box246_gram53_right = true :=
  Tree.checkToFrom_close_eq box246_gram55_run (by decide +kernel)

end LinePackings.Certificates.Geometry.Top30205
