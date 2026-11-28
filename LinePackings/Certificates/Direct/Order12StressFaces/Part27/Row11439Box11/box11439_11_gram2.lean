module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11439Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11439Box11.Bounds

/-! # Gram checks for row 11439 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box11439_11_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_11_gram1_left.bind (run row11439Orientation.signs 28 0x4320324140312130432032414031213043203241403121304320324140312130432032414031213043203210403121304320321042532153))).map Grid.toRows)
private def box11439_11_gram2_run0 : Option (Grid 12) := box11439_11_gram2_run0Rows.map Grid.ofRows
private theorem box11439_11_gram2_run0_eq : (box11439_11_gram1_left.bind (run row11439Orientation.signs 28 0x4320324140312130432032414031213043203241403121304320324140312130432032414031213043203210403121304320321042532153)) = box11439_11_gram2_run0 := by decide +kernel

private theorem box11439_11_gram2_run : box11439_11_gram1_left.bind (run row11439Orientation.signs 28 0x4320324140312130432032414031213043203241403121304320324140312130432032414031213043203210403121304320321042532153) = box11439_11_gram2_run0 :=
  box11439_11_gram2_run0_eq

def box11439_11_gram2 : Tree 12 := .close 28 0x4320324140312130432032414031213043203241403121304320324140312130432032414031213043203210403121304320321042532153
theorem box11439_11_gram2_checked : box11439_11_gram2.checkToFrom row11439Orientation.signs (fun _ => false) box11439_11_gram1_left = true :=
  Tree.checkToFrom_close_eq box11439_11_gram2_run (by decide +kernel)

end LinePackings.DirectSubgraphs.Order12StressFaces
