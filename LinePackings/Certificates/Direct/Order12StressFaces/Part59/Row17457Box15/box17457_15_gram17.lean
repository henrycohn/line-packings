module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part59.Row17457Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part59.Row17457Box15.Bounds

/-! # Gram checks for row 17457 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17457_15_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_15_gram3_right.bind (run row17457Orientation.signs 2 0x53989853))).map Grid.toRows)
private def box17457_15_gram17_run0 : Option (Grid 12) := box17457_15_gram17_run0Rows.map Grid.ofRows
private theorem box17457_15_gram17_run0_eq : (box17457_15_gram3_right.bind (run row17457Orientation.signs 2 0x53989853)) = box17457_15_gram17_run0 := by decide +kernel

private theorem box17457_15_gram17_run : box17457_15_gram3_right.bind (run row17457Orientation.signs 2 0x53989853) = box17457_15_gram17_run0 :=
  box17457_15_gram17_run0_eq

def box17457_15_gram17 : Tree 12 := .close 2 0x53989853
theorem box17457_15_gram17_checked : box17457_15_gram17.checkToFrom row17457Orientation.signs (fun _ => false) box17457_15_gram3_right = true :=
  Tree.checkToFrom_close_eq box17457_15_gram17_run (by decide +kernel)

end LinePackings.DirectSubgraphs.Order12StressFaces
