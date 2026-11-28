module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part139.Row30485Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part139.Row30485Box13.Bounds

/-! # Gram checks for row 30485 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30485_13_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30485_13_gram1_right.bind (run row30485Orientation.signs 7 0x7052704275405074705440515041))).map Grid.toRows)
private def box30485_13_gram25_run0 : Option (Grid 12) := box30485_13_gram25_run0Rows.map Grid.ofRows
private theorem box30485_13_gram25_run0_eq : (box30485_13_gram1_right.bind (run row30485Orientation.signs 7 0x7052704275405074705440515041)) = box30485_13_gram25_run0 := by decide +kernel

private theorem box30485_13_gram25_run : box30485_13_gram1_right.bind (run row30485Orientation.signs 7 0x7052704275405074705440515041) = box30485_13_gram25_run0 :=
  box30485_13_gram25_run0_eq

def box30485_13_gram25 : Tree 12 := .close 7 0x7052704275405074705440515041
theorem box30485_13_gram25_checked : box30485_13_gram25.checkToFrom row30485Orientation.signs (fun _ => false) box30485_13_gram1_right = true :=
  Tree.checkToFrom_close_eq box30485_13_gram25_run (by decide +kernel)

end LinePackings.DirectSubgraphs.Order12StressFaces
