module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Geometry.Top30205.Part251.Row30205Box251.Bounds

public import LinePackings.Certificates.Geometry.Top30205.Part251.Row30205Box251.Bounds

/-! # Gram and frame checks on coherence interval 251
-/

@[expose] public section
namespace LinePackings.Certificates.Geometry.Top30205
open RankThreeGram Census Census.PackedDisk
open Schur.Orientations

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box251_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box251_gram32_left.bind (run signs 32 0xa062a051a2b0ba7060ba60b9a0b690b6b296ba86a586a286a89450838673706360b29862b0629052a05160baa9b698b695b685b692b682b6b296ba86a58676b365b3))).map Grid.toRows)
private def box251_gram33_run0 : Option (Grid 12) := box251_gram33_run0Rows.map Grid.ofRows
private theorem box251_gram33_run0_eq : (box251_gram32_left.bind (run signs 32 0xa062a051a2b0ba7060ba60b9a0b690b6b296ba86a586a286a89450838673706360b29862b0629052a05160baa9b698b695b685b692b682b6b296ba86a58676b365b3)) = box251_gram33_run0 := by decide +kernel

private def box251_gram33_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box251_gram33_run0.bind (run signs 1 0xa062))).map Grid.toRows)
private def box251_gram33_run32 : Option (Grid 12) := box251_gram33_run32Rows.map Grid.ofRows
private theorem box251_gram33_run32_eq : (box251_gram33_run0.bind (run signs 1 0xa062)) = box251_gram33_run32 := by decide +kernel

private theorem box251_gram33_run : box251_gram32_left.bind (run signs 33 0xa062a051a2b0ba7060ba60b9a0b690b6b296ba86a586a286a89450838673706360b29862b0629052a05160baa9b698b695b685b692b682b6b296ba86a58676b365b3) = box251_gram33_run32 :=
  run_from_eq signs 32 1 0xa062a051a2b0ba7060ba60b9a0b690b6b296ba86a586a286a89450838673706360b29862b0629052a05160baa9b698b695b685b692b682b6b296ba86a58676b365b3 box251_gram33_run0_eq (box251_gram33_run32_eq)

def box251_gram33 : Tree 12 := .close 33 0xa062a051a2b0ba7060ba60b9a0b690b6b296ba86a586a286a89450838673706360b29862b0629052a05160baa9b698b695b685b692b682b6b296ba86a58676b365b3
theorem box251_gram33_checked : box251_gram33.checkToFrom signs ((TwelveFrame.finish placements) bounds251) box251_gram32_left = true :=
  Tree.checkToFrom_close_eq box251_gram33_run (by decide +kernel)

end LinePackings.Certificates.Geometry.Top30205
