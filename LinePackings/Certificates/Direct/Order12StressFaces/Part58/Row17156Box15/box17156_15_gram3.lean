module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part58.Row17156Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part58.Row17156Box15.Bounds

/-! # Gram checks for row 17156 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17156_15_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_15_gram2_left.bind (run row17156Orientation.signs 1 0x6210))).map Grid.toRows)
private def box17156_15_gram3_run0 : Option (Grid 12) := box17156_15_gram3_run0Rows.map Grid.ofRows
private theorem box17156_15_gram3_run0_eq : (box17156_15_gram2_left.bind (run row17156Orientation.signs 1 0x6210)) = box17156_15_gram3_run0 := by decide +kernel

private theorem box17156_15_gram3_run : box17156_15_gram2_left.bind (run row17156Orientation.signs 1 0x6210) = box17156_15_gram3_run0 :=
  box17156_15_gram3_run0_eq

def box17156_15_gram3 : Tree 12 := .close 1 0x6210
theorem box17156_15_gram3_checked : box17156_15_gram3.checkToFrom row17156Orientation.signs (fun _ => false) box17156_15_gram2_left = true :=
  Tree.checkToFrom_close_eq box17156_15_gram3_run (by decide +kernel)

end LinePackings.DirectSubgraphs.Order12StressFaces
