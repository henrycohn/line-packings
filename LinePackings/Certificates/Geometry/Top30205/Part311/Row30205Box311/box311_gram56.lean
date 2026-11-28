module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Geometry.Top30205.Part311.Row30205Box311.Bounds

public import LinePackings.Certificates.Geometry.Top30205.Part311.Row30205Box311.Bounds

/-! # Gram and frame checks on coherence interval 311
-/

@[expose] public section
namespace LinePackings.Certificates.Geometry.Top30205
open RankThreeGram Census Census.PackedDisk
open Schur.Orientations

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box311_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box311_gram55_left.bind (run signs 28 0xa0b8a0b7b096ba86a8948673706360b29062a9b076a0b2a0ba70983060ba60b990b6b296b096ba8676b360b3a07280629052b091a051ba70))).map Grid.toRows)
private def box311_gram56_run0 : Option (Grid 12) := box311_gram56_run0Rows.map Grid.ofRows
private theorem box311_gram56_run0_eq : (box311_gram55_left.bind (run signs 28 0xa0b8a0b7b096ba86a8948673706360b29062a9b076a0b2a0ba70983060ba60b990b6b296b096ba8676b360b3a07280629052b091a051ba70)) = box311_gram56_run0 := by decide +kernel

private theorem box311_gram56_run : box311_gram55_left.bind (run signs 28 0xa0b8a0b7b096ba86a8948673706360b29062a9b076a0b2a0ba70983060ba60b990b6b296b096ba8676b360b3a07280629052b091a051ba70) = box311_gram56_run0 :=
  box311_gram56_run0_eq

def box311_gram56 : Tree 12 := .close 28 0xa0b8a0b7b096ba86a8948673706360b29062a9b076a0b2a0ba70983060ba60b990b6b296b096ba8676b360b3a07280629052b091a051ba70
theorem box311_gram56_checked : box311_gram56.checkToFrom signs ((TwelveFrame.finish placements) bounds311) box311_gram55_left = true :=
  Tree.checkToFrom_close_eq box311_gram56_run (by decide +kernel)

end LinePackings.Certificates.Geometry.Top30205
