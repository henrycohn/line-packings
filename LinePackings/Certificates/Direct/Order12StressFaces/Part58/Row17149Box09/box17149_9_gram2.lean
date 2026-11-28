module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part58.Row17149Box09.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part58.Row17149Box09.Bounds

/-! # Gram checks for row 17149 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17149_9_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_9_gram1_left.bind (run row17149Orientation.signs 32 0x64a774a676a47430431074a676a4734270424031431074a6706576a43274407273424031431074a6507676a4407274a6706576a4329074a65096926576a47652))).map Grid.toRows)
private def box17149_9_gram2_run0 : Option (Grid 12) := box17149_9_gram2_run0Rows.map Grid.ofRows
private theorem box17149_9_gram2_run0_eq : (box17149_9_gram1_left.bind (run row17149Orientation.signs 32 0x64a774a676a47430431074a676a4734270424031431074a6706576a43274407273424031431074a6507676a4407274a6706576a4329074a65096926576a47652)) = box17149_9_gram2_run0 := by decide +kernel

private theorem box17149_9_gram2_run : box17149_9_gram1_left.bind (run row17149Orientation.signs 32 0x64a774a676a47430431074a676a4734270424031431074a6706576a43274407273424031431074a6507676a4407274a6706576a4329074a65096926576a47652) = box17149_9_gram2_run0 :=
  box17149_9_gram2_run0_eq

def box17149_9_gram2 : Tree 12 := .close 32 0x64a774a676a47430431074a676a4734270424031431074a6706576a43274407273424031431074a6507676a4407274a6706576a4329074a65096926576a47652
theorem box17149_9_gram2_checked : box17149_9_gram2.checkToFrom row17149Orientation.signs (fun _ => false) box17149_9_gram1_left = true :=
  Tree.checkToFrom_close_eq box17149_9_gram2_run (by decide +kernel)

end LinePackings.DirectSubgraphs.Order12StressFaces
