module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box01.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box01.Bounds

/-! # Gram checks for row 30493 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30493_1_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_1_gram83_left.bind (run row30493Orientation.signs 10 0x653253b663b5b5636352b532327063b5b2537032))).map Grid.toRows)
private def box30493_1_gram84_run0 : Option (Grid 12) := box30493_1_gram84_run0Rows.map Grid.ofRows
private theorem box30493_1_gram84_run0_eq : (box30493_1_gram83_left.bind (run row30493Orientation.signs 10 0x653253b663b5b5636352b532327063b5b2537032)) = box30493_1_gram84_run0 := by decide +kernel

private theorem box30493_1_gram84_run : box30493_1_gram83_left.bind (run row30493Orientation.signs 10 0x653253b663b5b5636352b532327063b5b2537032) = box30493_1_gram84_run0 :=
  box30493_1_gram84_run0_eq

def box30493_1_gram84 : Tree 12 := .close 10 0x653253b663b5b5636352b532327063b5b2537032
theorem box30493_1_gram84_checked : box30493_1_gram84.checkToFrom row30493Orientation.signs (fun _ => false) box30493_1_gram83_left = true :=
  Tree.checkToFrom_close_eq box30493_1_gram84_run (by decide +kernel)

end LinePackings.DirectSubgraphs.Order12StressFaces
