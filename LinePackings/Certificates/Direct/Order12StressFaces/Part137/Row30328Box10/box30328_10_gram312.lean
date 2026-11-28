module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box10.Bounds

/-! # Gram checks for row 30328 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_10_gram312_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram266_right.bind (run row30328Orientation.signs 11 0xa27332707230a32032a7a073a372327072a6a6727230))).map Grid.toRows)
private def box30328_10_gram312_run0 : Option (Grid 12) := box30328_10_gram312_run0Rows.map Grid.ofRows
private theorem box30328_10_gram312_run0_eq : (box30328_10_gram266_right.bind (run row30328Orientation.signs 11 0xa27332707230a32032a7a073a372327072a6a6727230)) = box30328_10_gram312_run0 := by decide +kernel

private theorem box30328_10_gram312_run : box30328_10_gram266_right.bind (run row30328Orientation.signs 11 0xa27332707230a32032a7a073a372327072a6a6727230) = box30328_10_gram312_run0 :=
  box30328_10_gram312_run0_eq

def box30328_10_gram312 : Tree 12 := .close 11 0xa27332707230a32032a7a073a372327072a6a6727230
theorem box30328_10_gram312_checked : box30328_10_gram312.checkToFrom row30328Orientation.signs (fun _ => false) box30328_10_gram266_right = true :=
  Tree.checkToFrom_close_eq box30328_10_gram312_run (by decide +kernel)

end LinePackings.DirectSubgraphs.Order12StressFaces
