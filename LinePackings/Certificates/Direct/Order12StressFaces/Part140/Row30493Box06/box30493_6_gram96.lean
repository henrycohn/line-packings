module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box06.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box06.Bounds

/-! # Gram checks for row 30493 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30493_6_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_6_gram95_left.bind (run row30493Orientation.signs 21 0x53b66352327053b66352b5327032327053b6b3656352b5327032327053b66352b53270323270b2537032))).map Grid.toRows)
private def box30493_6_gram96_run0 : Option (Grid 12) := box30493_6_gram96_run0Rows.map Grid.ofRows
private theorem box30493_6_gram96_run0_eq : (box30493_6_gram95_left.bind (run row30493Orientation.signs 21 0x53b66352327053b66352b5327032327053b6b3656352b5327032327053b66352b53270323270b2537032)) = box30493_6_gram96_run0 := by decide +kernel

private theorem box30493_6_gram96_run : box30493_6_gram95_left.bind (run row30493Orientation.signs 21 0x53b66352327053b66352b5327032327053b6b3656352b5327032327053b66352b53270323270b2537032) = box30493_6_gram96_run0 :=
  box30493_6_gram96_run0_eq

def box30493_6_gram96 : Tree 12 := .close 21 0x53b66352327053b66352b5327032327053b6b3656352b5327032327053b66352b53270323270b2537032
theorem box30493_6_gram96_checked : box30493_6_gram96.checkToFrom row30493Orientation.signs (fun _ => false) box30493_6_gram95_left = true :=
  Tree.checkToFrom_close_eq box30493_6_gram96_run (by decide +kernel)

end LinePackings.DirectSubgraphs.Order12StressFaces
