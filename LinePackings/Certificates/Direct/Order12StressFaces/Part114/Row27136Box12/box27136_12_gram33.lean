module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27136Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27136Box12.Bounds

/-! # Gram checks for row 27136 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27136_12_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_12_gram32_left.bind (run row27136Orientation.signs 1 0x9374))).map Grid.toRows)
private def box27136_12_gram33_run0 : Option (Grid 12) := box27136_12_gram33_run0Rows.map Grid.ofRows
private theorem box27136_12_gram33_run0_eq : (box27136_12_gram32_left.bind (run row27136Orientation.signs 1 0x9374)) = box27136_12_gram33_run0 := by decide +kernel

private theorem box27136_12_gram33_run : box27136_12_gram32_left.bind (run row27136Orientation.signs 1 0x9374) = box27136_12_gram33_run0 :=
  box27136_12_gram33_run0_eq

def box27136_12_gram33 : Tree 12 := .close 1 0x9374
theorem box27136_12_gram33_checked : box27136_12_gram33.checkToFrom row27136Orientation.signs (fun _ => false) box27136_12_gram32_left = true :=
  Tree.checkToFrom_close_eq box27136_12_gram33_run (by decide +kernel)

end LinePackings.DirectSubgraphs.Order12StressFaces
