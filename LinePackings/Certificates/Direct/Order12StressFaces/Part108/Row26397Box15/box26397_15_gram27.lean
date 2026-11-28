module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26397Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26397Box15.Bounds

/-! # Gram checks for row 26397 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box26397_15_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_15_gram26_left.bind (run row26397Orientation.signs 1 0x4120))).map Grid.toRows)
private def box26397_15_gram27_run0 : Option (Grid 12) := box26397_15_gram27_run0Rows.map Grid.ofRows
private theorem box26397_15_gram27_run0_eq : (box26397_15_gram26_left.bind (run row26397Orientation.signs 1 0x4120)) = box26397_15_gram27_run0 := by decide +kernel

private theorem box26397_15_gram27_run : box26397_15_gram26_left.bind (run row26397Orientation.signs 1 0x4120) = box26397_15_gram27_run0 :=
  box26397_15_gram27_run0_eq

def box26397_15_gram27 : Tree 12 := .close 1 0x4120
theorem box26397_15_gram27_checked : box26397_15_gram27.checkToFrom row26397Orientation.signs (fun _ => false) box26397_15_gram26_left = true :=
  Tree.checkToFrom_close_eq box26397_15_gram27_run (by decide +kernel)

end LinePackings.DirectSubgraphs.Order12StressFaces
