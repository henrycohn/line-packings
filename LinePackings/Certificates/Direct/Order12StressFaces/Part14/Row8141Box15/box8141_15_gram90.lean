module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8141Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8141Box15.Bounds

/-! # Gram checks for row 8141 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box8141_15_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_15_gram66_right.bind (run row8141Orientation.signs 1 0x9071))).map Grid.toRows)
private def box8141_15_gram90_run0 : Option (Grid 12) := box8141_15_gram90_run0Rows.map Grid.ofRows
private theorem box8141_15_gram90_run0_eq : (box8141_15_gram66_right.bind (run row8141Orientation.signs 1 0x9071)) = box8141_15_gram90_run0 := by decide +kernel

private theorem box8141_15_gram90_run : box8141_15_gram66_right.bind (run row8141Orientation.signs 1 0x9071) = box8141_15_gram90_run0 :=
  box8141_15_gram90_run0_eq

def box8141_15_gram90 : Tree 12 := .close 1 0x9071
theorem box8141_15_gram90_checked : box8141_15_gram90.checkToFrom row8141Orientation.signs (fun _ => false) box8141_15_gram66_right = true :=
  Tree.checkToFrom_close_eq box8141_15_gram90_run (by decide +kernel)

end LinePackings.DirectSubgraphs.Order12StressFaces
