module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row29713Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row29713Box15.Bounds

/-! # Gram checks for row 29713 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box29713_15_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_15_gram17_right.bind (run row29713Orientation.signs 1 0xb6a5))).map Grid.toRows)
private def box29713_15_gram39_run0 : Option (Grid 12) := box29713_15_gram39_run0Rows.map Grid.ofRows
private theorem box29713_15_gram39_run0_eq : (box29713_15_gram17_right.bind (run row29713Orientation.signs 1 0xb6a5)) = box29713_15_gram39_run0 := by decide +kernel

private theorem box29713_15_gram39_run : box29713_15_gram17_right.bind (run row29713Orientation.signs 1 0xb6a5) = box29713_15_gram39_run0 :=
  box29713_15_gram39_run0_eq

def box29713_15_gram39 : Tree 12 := .close 1 0xb6a5
theorem box29713_15_gram39_checked : box29713_15_gram39.checkToFrom row29713Orientation.signs (fun _ => false) box29713_15_gram17_right = true :=
  Tree.checkToFrom_close_eq box29713_15_gram39_run (by decide +kernel)

end LinePackings.DirectSubgraphs.Order12StressFaces
