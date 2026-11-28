module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30300Box09.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30300Box09.Bounds

/-! # Gram checks for row 30300 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30300_9_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_9_gram2_left.bind (run row30300Orientation.signs 9 0x915454919154549191545491915454919154))).map Grid.toRows)
private def box30300_9_gram3_run0 : Option (Grid 12) := box30300_9_gram3_run0Rows.map Grid.ofRows
private theorem box30300_9_gram3_run0_eq : (box30300_9_gram2_left.bind (run row30300Orientation.signs 9 0x915454919154549191545491915454919154)) = box30300_9_gram3_run0 := by decide +kernel

private theorem box30300_9_gram3_run : box30300_9_gram2_left.bind (run row30300Orientation.signs 9 0x915454919154549191545491915454919154) = box30300_9_gram3_run0 :=
  box30300_9_gram3_run0_eq

def box30300_9_gram3 : Tree 12 := .close 9 0x915454919154549191545491915454919154
theorem box30300_9_gram3_checked : box30300_9_gram3.checkToFrom row30300Orientation.signs (fun _ => false) box30300_9_gram2_left = true :=
  Tree.checkToFrom_close_eq box30300_9_gram3_run (by decide +kernel)

end LinePackings.DirectSubgraphs.Order12StressFaces
