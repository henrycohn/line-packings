module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box17.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box17.Bounds

/-! # Gram checks for row 19941 on coherence interval 17

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box19941_17_gram138_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_17_gram114_right.bind (run row19941Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19941_17_gram138_run0 : Option (Grid 12) := box19941_17_gram138_run0Rows.map Grid.ofRows
private theorem box19941_17_gram138_run0_eq : (box19941_17_gram114_right.bind (run row19941Orientation.signs 1 0xb031)) = box19941_17_gram138_run0 := by decide +kernel

private theorem box19941_17_gram138_run : box19941_17_gram114_right.bind (run row19941Orientation.signs 1 0xb031) = box19941_17_gram138_run0 :=
  box19941_17_gram138_run0_eq

def box19941_17_gram138 : Tree 12 := .close 1 0xb031
theorem box19941_17_gram138_checked : box19941_17_gram138.checkToFrom row19941Orientation.signs (fun _ => false) box19941_17_gram114_right = true :=
  Tree.checkToFrom_close_eq box19941_17_gram138_run (by decide +kernel)

end LinePackings.DirectSubgraphs.Order12StressFaces
