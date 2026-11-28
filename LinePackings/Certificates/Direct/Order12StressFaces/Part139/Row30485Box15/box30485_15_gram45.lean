module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part139.Row30485Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part139.Row30485Box15.Bounds

/-! # Gram checks for row 30485 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30485_15_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30485_15_gram1_right.bind (run row30485Orientation.signs 8 0x70527042754054105074705440515041))).map Grid.toRows)
private def box30485_15_gram45_run0 : Option (Grid 12) := box30485_15_gram45_run0Rows.map Grid.ofRows
private theorem box30485_15_gram45_run0_eq : (box30485_15_gram1_right.bind (run row30485Orientation.signs 8 0x70527042754054105074705440515041)) = box30485_15_gram45_run0 := by decide +kernel

private theorem box30485_15_gram45_run : box30485_15_gram1_right.bind (run row30485Orientation.signs 8 0x70527042754054105074705440515041) = box30485_15_gram45_run0 :=
  box30485_15_gram45_run0_eq

def box30485_15_gram45 : Tree 12 := .close 8 0x70527042754054105074705440515041
theorem box30485_15_gram45_checked : box30485_15_gram45.checkToFrom row30485Orientation.signs (fun _ => false) box30485_15_gram1_right = true :=
  Tree.checkToFrom_close_eq box30485_15_gram45_run (by decide +kernel)

end LinePackings.DirectSubgraphs.Order12StressFaces
