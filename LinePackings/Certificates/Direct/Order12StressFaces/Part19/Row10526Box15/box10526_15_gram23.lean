module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part19.Row10526Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part19.Row10526Box15.Bounds

/-! # Gram checks for row 10526 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box10526_15_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10526_15_gram5_right.bind (run row10526Orientation.signs 3 0xa97474a9a974))).map Grid.toRows)
private def box10526_15_gram23_run0 : Option (Grid 12) := box10526_15_gram23_run0Rows.map Grid.ofRows
private theorem box10526_15_gram23_run0_eq : (box10526_15_gram5_right.bind (run row10526Orientation.signs 3 0xa97474a9a974)) = box10526_15_gram23_run0 := by decide +kernel

private theorem box10526_15_gram23_run : box10526_15_gram5_right.bind (run row10526Orientation.signs 3 0xa97474a9a974) = box10526_15_gram23_run0 :=
  box10526_15_gram23_run0_eq

def box10526_15_gram23 : Tree 12 := .close 3 0xa97474a9a974
theorem box10526_15_gram23_checked : box10526_15_gram23.checkToFrom row10526Orientation.signs (fun _ => false) box10526_15_gram5_right = true :=
  Tree.checkToFrom_close_eq box10526_15_gram23_run (by decide +kernel)

end LinePackings.DirectSubgraphs.Order12StressFaces
