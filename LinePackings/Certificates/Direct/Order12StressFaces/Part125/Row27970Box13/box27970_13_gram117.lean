module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27970Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27970Box13.Bounds

/-! # Gram checks for row 27970 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27970_13_gram117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_13_gram51_right.bind (run row27970Orientation.signs 11 0x98b3b39898b3b39898b3b39898b3b39898b3b39898b3))).map Grid.toRows)
private def box27970_13_gram117_run0 : Option (Grid 12) := box27970_13_gram117_run0Rows.map Grid.ofRows
private theorem box27970_13_gram117_run0_eq : (box27970_13_gram51_right.bind (run row27970Orientation.signs 11 0x98b3b39898b3b39898b3b39898b3b39898b3b39898b3)) = box27970_13_gram117_run0 := by decide +kernel

private theorem box27970_13_gram117_run : box27970_13_gram51_right.bind (run row27970Orientation.signs 11 0x98b3b39898b3b39898b3b39898b3b39898b3b39898b3) = box27970_13_gram117_run0 :=
  box27970_13_gram117_run0_eq

def box27970_13_gram117 : Tree 12 := .close 11 0x98b3b39898b3b39898b3b39898b3b39898b3b39898b3
theorem box27970_13_gram117_checked : box27970_13_gram117.checkToFrom row27970Orientation.signs (fun _ => false) box27970_13_gram51_right = true :=
  Tree.checkToFrom_close_eq box27970_13_gram117_run (by decide +kernel)

end LinePackings.DirectSubgraphs.Order12StressFaces
