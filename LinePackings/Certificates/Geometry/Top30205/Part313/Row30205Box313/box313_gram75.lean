module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Geometry.Top30205.Part313.Row30205Box313.Bounds

public import LinePackings.Certificates.Geometry.Top30205.Part313.Row30205Box313.Bounds

/-! # Gram and frame checks on coherence interval 313
-/

@[expose] public section
namespace LinePackings.Certificates.Geometry.Top30205
open RankThreeGram Census Census.PackedDisk
open Schur.Orientations

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box313_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box313_gram73_right.bind (run signs 17 0x6052504254314031312042b921b943b853b792b632b631b6b265b16565b360b3b453))).map Grid.toRows)
private def box313_gram75_run0 : Option (Grid 12) := box313_gram75_run0Rows.map Grid.ofRows
private theorem box313_gram75_run0_eq : (box313_gram73_right.bind (run signs 17 0x6052504254314031312042b921b943b853b792b632b631b6b265b16565b360b3b453)) = box313_gram75_run0 := by decide +kernel

private theorem box313_gram75_run : box313_gram73_right.bind (run signs 17 0x6052504254314031312042b921b943b853b792b632b631b6b265b16565b360b3b453) = box313_gram75_run0 :=
  box313_gram75_run0_eq

def box313_gram75 : Tree 12 := .close 17 0x6052504254314031312042b921b943b853b792b632b631b6b265b16565b360b3b453
theorem box313_gram75_checked : box313_gram75.checkToFrom signs ((TwelveFrame.finish placements) bounds313) box313_gram73_right = true :=
  Tree.checkToFrom_close_eq box313_gram75_run (by decide +kernel)

end LinePackings.Certificates.Geometry.Top30205
