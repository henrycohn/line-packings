module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box01.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box01.Bounds

/-! # Gram checks for row 27658 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27658_1_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_1_gram45_left.bind (run row27658Orientation.signs 9 0x307173207120321021303210213032707310))).map Grid.toRows)
private def box27658_1_gram46_run0 : Option (Grid 12) := box27658_1_gram46_run0Rows.map Grid.ofRows
private theorem box27658_1_gram46_run0_eq : (box27658_1_gram45_left.bind (run row27658Orientation.signs 9 0x307173207120321021303210213032707310)) = box27658_1_gram46_run0 := by decide +kernel

private theorem box27658_1_gram46_run : box27658_1_gram45_left.bind (run row27658Orientation.signs 9 0x307173207120321021303210213032707310) = box27658_1_gram46_run0 :=
  box27658_1_gram46_run0_eq

def box27658_1_gram46 : Tree 12 := .close 9 0x307173207120321021303210213032707310
theorem box27658_1_gram46_checked : box27658_1_gram46.checkToFrom row27658Orientation.signs (fun _ => false) box27658_1_gram45_left = true :=
  Tree.checkToFrom_close_eq box27658_1_gram46_run (by decide +kernel)

end LinePackings.DirectSubgraphs.Order12StressFaces
