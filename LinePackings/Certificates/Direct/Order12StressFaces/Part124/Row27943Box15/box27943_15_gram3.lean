module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part124.Row27943Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part124.Row27943Box15.Bounds

/-! # Gram checks for row 27943 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27943_15_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_15_gram2_left.bind (run row27943Orientation.signs 17 0x321032a6216561b352a3a263a2532130321063a963b5a395968598b321b3a3b153b1))).map Grid.toRows)
private def box27943_15_gram3_run0 : Option (Grid 12) := box27943_15_gram3_run0Rows.map Grid.ofRows
private theorem box27943_15_gram3_run0_eq : (box27943_15_gram2_left.bind (run row27943Orientation.signs 17 0x321032a6216561b352a3a263a2532130321063a963b5a395968598b321b3a3b153b1)) = box27943_15_gram3_run0 := by decide +kernel

private theorem box27943_15_gram3_run : box27943_15_gram2_left.bind (run row27943Orientation.signs 17 0x321032a6216561b352a3a263a2532130321063a963b5a395968598b321b3a3b153b1) = box27943_15_gram3_run0 :=
  box27943_15_gram3_run0_eq

def box27943_15_gram3 : Tree 12 := .close 17 0x321032a6216561b352a3a263a2532130321063a963b5a395968598b321b3a3b153b1
theorem box27943_15_gram3_checked : box27943_15_gram3.checkToFrom row27943Orientation.signs (fun _ => false) box27943_15_gram2_left = true :=
  Tree.checkToFrom_close_eq box27943_15_gram3_run (by decide +kernel)

end LinePackings.DirectSubgraphs.Order12StressFaces
