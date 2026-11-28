module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part47.Row14881Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part47.Row14881Box15.Bounds

/-! # Gram checks for row 14881 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box14881_15_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_15_gram86_right.bind (run row14881Orientation.signs 1 0x87b3))).map Grid.toRows)
private def box14881_15_gram106_run0 : Option (Grid 12) := box14881_15_gram106_run0Rows.map Grid.ofRows
private theorem box14881_15_gram106_run0_eq : (box14881_15_gram86_right.bind (run row14881Orientation.signs 1 0x87b3)) = box14881_15_gram106_run0 := by decide +kernel

private theorem box14881_15_gram106_run : box14881_15_gram86_right.bind (run row14881Orientation.signs 1 0x87b3) = box14881_15_gram106_run0 :=
  box14881_15_gram106_run0_eq

def box14881_15_gram106 : Tree 12 := .close 1 0x87b3
theorem box14881_15_gram106_checked : box14881_15_gram106.checkToFrom row14881Orientation.signs (fun _ => false) box14881_15_gram86_right = true :=
  Tree.checkToFrom_close_eq box14881_15_gram106_run (by decide +kernel)

end LinePackings.DirectSubgraphs.Order12StressFaces
