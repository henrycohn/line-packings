module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Geometry.Top30205.Part305.Row30205Box305.Bounds

public import LinePackings.Certificates.Geometry.Top30205.Part305.Row30205Box305.Bounds

/-! # Gram and frame checks on coherence interval 305
-/

@[expose] public section
namespace LinePackings.Certificates.Geometry.Top30205
open RankThreeGram Census Census.PackedDisk
open Schur.Orientations

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box305_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box305_gram56_right.bind (run signs 24 0x6052504254314031312042b921b943b853b732b631b6b296b26592654265b16565b361b360b3b493b45364536582b091))).map Grid.toRows)
private def box305_gram58_run0 : Option (Grid 12) := box305_gram58_run0Rows.map Grid.ofRows
private theorem box305_gram58_run0_eq : (box305_gram56_right.bind (run signs 24 0x6052504254314031312042b921b943b853b732b631b6b296b26592654265b16565b361b360b3b493b45364536582b091)) = box305_gram58_run0 := by decide +kernel

private theorem box305_gram58_run : box305_gram56_right.bind (run signs 24 0x6052504254314031312042b921b943b853b732b631b6b296b26592654265b16565b361b360b3b493b45364536582b091) = box305_gram58_run0 :=
  box305_gram58_run0_eq

def box305_gram58 : Tree 12 := .close 24 0x6052504254314031312042b921b943b853b732b631b6b296b26592654265b16565b361b360b3b493b45364536582b091
theorem box305_gram58_checked : box305_gram58.checkToFrom signs ((TwelveFrame.finish placements) bounds305) box305_gram56_right = true :=
  Tree.checkToFrom_close_eq box305_gram58_run (by decide +kernel)

end LinePackings.Certificates.Geometry.Top30205
