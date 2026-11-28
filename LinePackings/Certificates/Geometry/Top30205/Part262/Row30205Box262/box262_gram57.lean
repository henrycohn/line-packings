module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Geometry.Top30205.Part262.Row30205Box262.Bounds

public import LinePackings.Certificates.Geometry.Top30205.Part262.Row30205Box262.Bounds

/-! # Gram and frame checks on coherence interval 262
-/

@[expose] public section
namespace LinePackings.Certificates.Geometry.Top30205
open RankThreeGram Census Census.PackedDisk
open Schur.Orientations

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box262_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box262_gram51_right.bind (run signs 21 0x642121b042b961b992b6b286b265b16561a4918465b38653b4536453815361536582b091543182303120))).map Grid.toRows)
private def box262_gram57_run0 : Option (Grid 12) := box262_gram57_run0Rows.map Grid.ofRows
private theorem box262_gram57_run0_eq : (box262_gram51_right.bind (run signs 21 0x642121b042b961b992b6b286b265b16561a4918465b38653b4536453815361536582b091543182303120)) = box262_gram57_run0 := by decide +kernel

private theorem box262_gram57_run : box262_gram51_right.bind (run signs 21 0x642121b042b961b992b6b286b265b16561a4918465b38653b4536453815361536582b091543182303120) = box262_gram57_run0 :=
  box262_gram57_run0_eq

def box262_gram57 : Tree 12 := .close 21 0x642121b042b961b992b6b286b265b16561a4918465b38653b4536453815361536582b091543182303120
theorem box262_gram57_checked : box262_gram57.checkToFrom signs ((TwelveFrame.finish placements) bounds262) box262_gram51_right = true :=
  Tree.checkToFrom_close_eq box262_gram57_run (by decide +kernel)

end LinePackings.Certificates.Geometry.Top30205
