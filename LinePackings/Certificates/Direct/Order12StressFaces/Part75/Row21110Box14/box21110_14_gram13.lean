module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row21110Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row21110Box14.Bounds

/-! # Gram checks for row 21110 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box21110_14_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_14_gram12_left.bind (run row21110Orientation.signs 2 0x10323251))).map Grid.toRows)
private def box21110_14_gram13_run0 : Option (Grid 12) := box21110_14_gram13_run0Rows.map Grid.ofRows
private theorem box21110_14_gram13_run0_eq : (box21110_14_gram12_left.bind (run row21110Orientation.signs 2 0x10323251)) = box21110_14_gram13_run0 := by decide +kernel

private theorem box21110_14_gram13_run : box21110_14_gram12_left.bind (run row21110Orientation.signs 2 0x10323251) = box21110_14_gram13_run0 :=
  box21110_14_gram13_run0_eq

def box21110_14_gram13 : Tree 12 := .close 2 0x10323251
theorem box21110_14_gram13_checked : box21110_14_gram13.checkToFrom row21110Orientation.signs (fun _ => false) box21110_14_gram12_left = true :=
  Tree.checkToFrom_close_eq box21110_14_gram13_run (by decide +kernel)

end LinePackings.DirectSubgraphs.Order12StressFaces
