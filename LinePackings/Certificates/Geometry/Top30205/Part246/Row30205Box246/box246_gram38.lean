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

private def box246_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box246_gram32_right.bind (run signs 8 0x62b8b286b265826565b3865365828230))).map Grid.toRows)
private def box246_gram38_run0 : Option (Grid 12) := box246_gram38_run0Rows.map Grid.ofRows
private theorem box246_gram38_run0_eq : (box246_gram32_right.bind (run signs 8 0x62b8b286b265826565b3865365828230)) = box246_gram38_run0 := by decide +kernel

private theorem box246_gram38_run : box246_gram32_right.bind (run signs 8 0x62b8b286b265826565b3865365828230) = box246_gram38_run0 :=
  box246_gram38_run0_eq

def box246_gram38 : Tree 12 := .close 8 0x62b8b286b265826565b3865365828230
theorem box246_gram38_checked : box246_gram38.checkToFrom signs ((TwelveFrame.finish placements) bounds246) box246_gram32_right = true :=
  Tree.checkToFrom_close_eq box246_gram38_run (by decide +kernel)

end LinePackings.Certificates.Geometry.Top30205
