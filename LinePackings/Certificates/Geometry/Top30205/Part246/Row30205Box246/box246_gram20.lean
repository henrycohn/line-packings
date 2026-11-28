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

private def box246_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box246_gram19_left.bind (run signs 15 0x705272b0b29672b570835083706360b2b062806285b692b682b6b296b286))).map Grid.toRows)
private def box246_gram20_run0 : Option (Grid 12) := box246_gram20_run0Rows.map Grid.ofRows
private theorem box246_gram20_run0_eq : (box246_gram19_left.bind (run signs 15 0x705272b0b29672b570835083706360b2b062806285b692b682b6b296b286)) = box246_gram20_run0 := by decide +kernel

private theorem box246_gram20_run : box246_gram19_left.bind (run signs 15 0x705272b0b29672b570835083706360b2b062806285b692b682b6b296b286) = box246_gram20_run0 :=
  box246_gram20_run0_eq

def box246_gram20 : Tree 12 := .close 15 0x705272b0b29672b570835083706360b2b062806285b692b682b6b296b286
theorem box246_gram20_checked : box246_gram20.checkToFrom signs ((TwelveFrame.finish placements) bounds246) box246_gram19_left = true :=
  Tree.checkToFrom_close_eq box246_gram20_run (by decide +kernel)

end LinePackings.Certificates.Geometry.Top30205
