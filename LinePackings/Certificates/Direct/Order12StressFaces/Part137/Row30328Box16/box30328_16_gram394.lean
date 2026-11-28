module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box16.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box16.Bounds

/-! # Gram checks for row 30328 on coherence interval 16

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_16_gram394_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram340_right.bind (run row30328Orientation.signs 10 0x723032a7a372a32072a6a073a672a37232707230))).map Grid.toRows)
private def box30328_16_gram394_run0 : Option (Grid 12) := box30328_16_gram394_run0Rows.map Grid.ofRows
private theorem box30328_16_gram394_run0_eq : (box30328_16_gram340_right.bind (run row30328Orientation.signs 10 0x723032a7a372a32072a6a073a672a37232707230)) = box30328_16_gram394_run0 := by decide +kernel

private theorem box30328_16_gram394_run : box30328_16_gram340_right.bind (run row30328Orientation.signs 10 0x723032a7a372a32072a6a073a672a37232707230) = box30328_16_gram394_run0 :=
  box30328_16_gram394_run0_eq

def box30328_16_gram394 : Tree 12 := .close 10 0x723032a7a372a32072a6a073a672a37232707230
theorem box30328_16_gram394_checked : box30328_16_gram394.checkToFrom row30328Orientation.signs (fun _ => false) box30328_16_gram340_right = true :=
  Tree.checkToFrom_close_eq box30328_16_gram394_run (by decide +kernel)

end LinePackings.DirectSubgraphs.Order12StressFaces
