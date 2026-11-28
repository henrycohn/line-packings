module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box24.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box24.Bounds

/-! # Gram checks for row 30328 on coherence interval 24

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_24_gram574_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram522_right.bind (run row30328Orientation.signs 7 0x723032a772a6a672a37232707230))).map Grid.toRows)
private def box30328_24_gram574_run0 : Option (Grid 12) := box30328_24_gram574_run0Rows.map Grid.ofRows
private theorem box30328_24_gram574_run0_eq : (box30328_24_gram522_right.bind (run row30328Orientation.signs 7 0x723032a772a6a672a37232707230)) = box30328_24_gram574_run0 := by decide +kernel

private theorem box30328_24_gram574_run : box30328_24_gram522_right.bind (run row30328Orientation.signs 7 0x723032a772a6a672a37232707230) = box30328_24_gram574_run0 :=
  box30328_24_gram574_run0_eq

def box30328_24_gram574 : Tree 12 := .close 7 0x723032a772a6a672a37232707230
theorem box30328_24_gram574_checked : box30328_24_gram574.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram522_right = true :=
  Tree.checkToFrom_close_eq box30328_24_gram574_run (by decide +kernel)

end LinePackings.DirectSubgraphs.Order12StressFaces
