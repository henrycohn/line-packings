module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21998Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21998Box15.Bounds

/-! # Gram checks for row 21998 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box21998_15_gram182_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_15_gram128_right.bind (run row21998Orientation.signs 2 0x60546582))).map Grid.toRows)
private def box21998_15_gram182_run0 : Option (Grid 12) := box21998_15_gram182_run0Rows.map Grid.ofRows
private theorem box21998_15_gram182_run0_eq : (box21998_15_gram128_right.bind (run row21998Orientation.signs 2 0x60546582)) = box21998_15_gram182_run0 := by decide +kernel

private theorem box21998_15_gram182_run : box21998_15_gram128_right.bind (run row21998Orientation.signs 2 0x60546582) = box21998_15_gram182_run0 :=
  box21998_15_gram182_run0_eq

def box21998_15_gram182 : Tree 12 := .close 2 0x60546582
theorem box21998_15_gram182_checked : box21998_15_gram182.checkToFrom row21998Orientation.signs (fun _ => false) box21998_15_gram128_right = true :=
  Tree.checkToFrom_close_eq box21998_15_gram182_run (by decide +kernel)

end LinePackings.DirectSubgraphs.Order12StressFaces
