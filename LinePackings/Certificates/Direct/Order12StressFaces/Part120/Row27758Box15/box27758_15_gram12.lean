module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27758Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27758Box15.Bounds

/-! # Gram checks for row 27758 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27758_15_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_15_gram11_left.bind (run row27758Orientation.signs 1 0x6054))).map Grid.toRows)
private def box27758_15_gram12_run0 : Option (Grid 12) := box27758_15_gram12_run0Rows.map Grid.ofRows
private theorem box27758_15_gram12_run0_eq : (box27758_15_gram11_left.bind (run row27758Orientation.signs 1 0x6054)) = box27758_15_gram12_run0 := by decide +kernel

private theorem box27758_15_gram12_run : box27758_15_gram11_left.bind (run row27758Orientation.signs 1 0x6054) = box27758_15_gram12_run0 :=
  box27758_15_gram12_run0_eq

def box27758_15_gram12 : Tree 12 := .close 1 0x6054
theorem box27758_15_gram12_checked : box27758_15_gram12.checkToFrom row27758Orientation.signs (fun _ => false) box27758_15_gram11_left = true :=
  Tree.checkToFrom_close_eq box27758_15_gram12_run (by decide +kernel)

end LinePackings.DirectSubgraphs.Order12StressFaces
