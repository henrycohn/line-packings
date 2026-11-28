module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30612Box08.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30612Box08.Bounds

/-! # Gram checks for row 30612 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30612_8_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30612_8_gram24_left.bind (run row30612Orientation.signs 2 0xb983b398))).map Grid.toRows)
private def box30612_8_gram25_run0 : Option (Grid 12) := box30612_8_gram25_run0Rows.map Grid.ofRows
private theorem box30612_8_gram25_run0_eq : (box30612_8_gram24_left.bind (run row30612Orientation.signs 2 0xb983b398)) = box30612_8_gram25_run0 := by decide +kernel

private theorem box30612_8_gram25_run : box30612_8_gram24_left.bind (run row30612Orientation.signs 2 0xb983b398) = box30612_8_gram25_run0 :=
  box30612_8_gram25_run0_eq

def box30612_8_gram25 : Tree 12 := .close 2 0xb983b398
theorem box30612_8_gram25_checked : box30612_8_gram25.checkToFrom row30612Orientation.signs (fun _ => false) box30612_8_gram24_left = true :=
  Tree.checkToFrom_close_eq box30612_8_gram25_run (by decide +kernel)

end LinePackings.DirectSubgraphs.Order12StressFaces
