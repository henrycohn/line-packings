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
private def box27943_15_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_15_gram1_right.bind (run row27943Orientation.signs 15 0xb693968386b163b1b361635163a961b5b1a3ba93968398b1a3b163b1b381))).map Grid.toRows)
private def box27943_15_gram25_run0 : Option (Grid 12) := box27943_15_gram25_run0Rows.map Grid.ofRows
private theorem box27943_15_gram25_run0_eq : (box27943_15_gram1_right.bind (run row27943Orientation.signs 15 0xb693968386b163b1b361635163a961b5b1a3ba93968398b1a3b163b1b381)) = box27943_15_gram25_run0 := by decide +kernel

private theorem box27943_15_gram25_run : box27943_15_gram1_right.bind (run row27943Orientation.signs 15 0xb693968386b163b1b361635163a961b5b1a3ba93968398b1a3b163b1b381) = box27943_15_gram25_run0 :=
  box27943_15_gram25_run0_eq

def box27943_15_gram25 : Tree 12 := .close 15 0xb693968386b163b1b361635163a961b5b1a3ba93968398b1a3b163b1b381
theorem box27943_15_gram25_checked : box27943_15_gram25.checkToFrom row27943Orientation.signs (fun _ => false) box27943_15_gram1_right = true :=
  Tree.checkToFrom_close_eq box27943_15_gram25_run (by decide +kernel)

end LinePackings.DirectSubgraphs.Order12StressFaces
