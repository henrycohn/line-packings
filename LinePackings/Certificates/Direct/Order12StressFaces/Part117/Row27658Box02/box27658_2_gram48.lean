module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box02.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box02.Bounds

/-! # Gram checks for row 27658 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27658_2_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_2_gram47_left.bind (run row27658Orientation.signs 19 0x5170713073207310321050717031502121307320712032102130321021305074547132707310))).map Grid.toRows)
private def box27658_2_gram48_run0 : Option (Grid 12) := box27658_2_gram48_run0Rows.map Grid.ofRows
private theorem box27658_2_gram48_run0_eq : (box27658_2_gram47_left.bind (run row27658Orientation.signs 19 0x5170713073207310321050717031502121307320712032102130321021305074547132707310)) = box27658_2_gram48_run0 := by decide +kernel

private theorem box27658_2_gram48_run : box27658_2_gram47_left.bind (run row27658Orientation.signs 19 0x5170713073207310321050717031502121307320712032102130321021305074547132707310) = box27658_2_gram48_run0 :=
  box27658_2_gram48_run0_eq

def box27658_2_gram48 : Tree 12 := .close 19 0x5170713073207310321050717031502121307320712032102130321021305074547132707310
theorem box27658_2_gram48_checked : box27658_2_gram48.checkToFrom row27658Orientation.signs (fun _ => false) box27658_2_gram47_left = true :=
  Tree.checkToFrom_close_eq box27658_2_gram48_run (by decide +kernel)

end LinePackings.DirectSubgraphs.Order12StressFaces
