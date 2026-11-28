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

private def box246_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box246_gram30_left.bind (run signs 6 0x6320326565b360b3b0836582))).map Grid.toRows)
private def box246_gram31_run0 : Option (Grid 12) := box246_gram31_run0Rows.map Grid.ofRows
private theorem box246_gram31_run0_eq : (box246_gram30_left.bind (run signs 6 0x6320326565b360b3b0836582)) = box246_gram31_run0 := by decide +kernel

private theorem box246_gram31_run : box246_gram30_left.bind (run signs 6 0x6320326565b360b3b0836582) = box246_gram31_run0 :=
  box246_gram31_run0_eq

def box246_gram31 : Tree 12 := .close 6 0x6320326565b360b3b0836582
theorem box246_gram31_checked : box246_gram31.checkToFrom signs ((TwelveFrame.finish placements) bounds246) box246_gram30_left = true :=
  Tree.checkToFrom_close_eq box246_gram31_run (by decide +kernel)

end LinePackings.Certificates.Geometry.Top30205
