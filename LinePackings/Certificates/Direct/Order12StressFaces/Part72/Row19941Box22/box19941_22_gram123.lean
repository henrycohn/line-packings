module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box22.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box22.Bounds

/-! # Gram checks for row 19941 on coherence interval 22

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box19941_22_gram123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram122_left.bind (run row19941Orientation.signs 19 0xb1a7a1b471b4b7a474b1b471b74174ba74b1b74174bab74174ba71bab74174bab74174bab731))).map Grid.toRows)
private def box19941_22_gram123_run0 : Option (Grid 12) := box19941_22_gram123_run0Rows.map Grid.ofRows
private theorem box19941_22_gram123_run0_eq : (box19941_22_gram122_left.bind (run row19941Orientation.signs 19 0xb1a7a1b471b4b7a474b1b471b74174ba74b1b74174bab74174ba71bab74174bab74174bab731)) = box19941_22_gram123_run0 := by decide +kernel

private theorem box19941_22_gram123_run : box19941_22_gram122_left.bind (run row19941Orientation.signs 19 0xb1a7a1b471b4b7a474b1b471b74174ba74b1b74174bab74174ba71bab74174bab74174bab731) = box19941_22_gram123_run0 :=
  box19941_22_gram123_run0_eq

def box19941_22_gram123 : Tree 12 := .close 19 0xb1a7a1b471b4b7a474b1b471b74174ba74b1b74174bab74174ba71bab74174bab74174bab731
theorem box19941_22_gram123_checked : box19941_22_gram123.checkToFrom row19941Orientation.signs (fun _ => false) box19941_22_gram122_left = true :=
  Tree.checkToFrom_close_eq box19941_22_gram123_run (by decide +kernel)

end LinePackings.DirectSubgraphs.Order12StressFaces
