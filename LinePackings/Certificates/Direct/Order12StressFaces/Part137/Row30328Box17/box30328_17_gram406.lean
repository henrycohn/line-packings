module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box17.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box17.Bounds

/-! # Gram checks for row 30328 on coherence interval 17

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_17_gram406_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram350_right.bind (run row30328Orientation.signs 18 0xa32032a7a273a073a372a062605232707230a32032a772a6a073a6726572a37232707230))).map Grid.toRows)
private def box30328_17_gram406_run0 : Option (Grid 12) := box30328_17_gram406_run0Rows.map Grid.ofRows
private theorem box30328_17_gram406_run0_eq : (box30328_17_gram350_right.bind (run row30328Orientation.signs 18 0xa32032a7a273a073a372a062605232707230a32032a772a6a073a6726572a37232707230)) = box30328_17_gram406_run0 := by decide +kernel

private theorem box30328_17_gram406_run : box30328_17_gram350_right.bind (run row30328Orientation.signs 18 0xa32032a7a273a073a372a062605232707230a32032a772a6a073a6726572a37232707230) = box30328_17_gram406_run0 :=
  box30328_17_gram406_run0_eq

def box30328_17_gram406 : Tree 12 := .close 18 0xa32032a7a273a073a372a062605232707230a32032a772a6a073a6726572a37232707230
theorem box30328_17_gram406_checked : box30328_17_gram406.checkToFrom row30328Orientation.signs (fun _ => false) box30328_17_gram350_right = true :=
  Tree.checkToFrom_close_eq box30328_17_gram406_run (by decide +kernel)

end LinePackings.DirectSubgraphs.Order12StressFaces
