module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8141Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8141Box14.Bounds

/-! # Gram checks for row 8141 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box8141_14_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_14_gram4_left.bind (run row8141Orientation.signs 19 0x97b67691967176b996b7619776b996b77691967176b996b776b996b776b996b776b996b1b197))).map Grid.toRows)
private def box8141_14_gram5_run0 : Option (Grid 12) := box8141_14_gram5_run0Rows.map Grid.ofRows
private theorem box8141_14_gram5_run0_eq : (box8141_14_gram4_left.bind (run row8141Orientation.signs 19 0x97b67691967176b996b7619776b996b77691967176b996b776b996b776b996b776b996b1b197)) = box8141_14_gram5_run0 := by decide +kernel

private theorem box8141_14_gram5_run : box8141_14_gram4_left.bind (run row8141Orientation.signs 19 0x97b67691967176b996b7619776b996b77691967176b996b776b996b776b996b776b996b1b197) = box8141_14_gram5_run0 :=
  box8141_14_gram5_run0_eq

def box8141_14_gram5 : Tree 12 := .close 19 0x97b67691967176b996b7619776b996b77691967176b996b776b996b776b996b776b996b1b197
theorem box8141_14_gram5_checked : box8141_14_gram5.checkToFrom row8141Orientation.signs (fun _ => false) box8141_14_gram4_left = true :=
  Tree.checkToFrom_close_eq box8141_14_gram5_run (by decide +kernel)

end LinePackings.DirectSubgraphs.Order12StressFaces
