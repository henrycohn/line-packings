module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8141Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8141Box13.Bounds

/-! # Gram checks for row 8141 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box8141_13_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_13_gram27_right.bind (run row8141Orientation.signs 1 0x1073))).map Grid.toRows)
private def box8141_13_gram51_run0 : Option (Grid 12) := box8141_13_gram51_run0Rows.map Grid.ofRows
private theorem box8141_13_gram51_run0_eq : (box8141_13_gram27_right.bind (run row8141Orientation.signs 1 0x1073)) = box8141_13_gram51_run0 := by decide +kernel

private theorem box8141_13_gram51_run : box8141_13_gram27_right.bind (run row8141Orientation.signs 1 0x1073) = box8141_13_gram51_run0 :=
  box8141_13_gram51_run0_eq

def box8141_13_gram51 : Tree 12 := .close 1 0x1073
theorem box8141_13_gram51_checked : box8141_13_gram51.checkToFrom row8141Orientation.signs (fun _ => false) box8141_13_gram27_right = true :=
  Tree.checkToFrom_close_eq box8141_13_gram51_run (by decide +kernel)

end LinePackings.DirectSubgraphs.Order12StressFaces
