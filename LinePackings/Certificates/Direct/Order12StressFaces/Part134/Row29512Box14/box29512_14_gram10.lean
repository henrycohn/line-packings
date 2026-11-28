module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29512Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29512Box14.Bounds

/-! # Gram checks for row 29512 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box29512_14_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_14_gram9_left.bind (run row29512Orientation.signs 1 0x9084))).map Grid.toRows)
private def box29512_14_gram10_run0 : Option (Grid 12) := box29512_14_gram10_run0Rows.map Grid.ofRows
private theorem box29512_14_gram10_run0_eq : (box29512_14_gram9_left.bind (run row29512Orientation.signs 1 0x9084)) = box29512_14_gram10_run0 := by decide +kernel

private theorem box29512_14_gram10_run : box29512_14_gram9_left.bind (run row29512Orientation.signs 1 0x9084) = box29512_14_gram10_run0 :=
  box29512_14_gram10_run0_eq

def box29512_14_gram10 : Tree 12 := .close 1 0x9084
theorem box29512_14_gram10_checked : box29512_14_gram10.checkToFrom row29512Orientation.signs (fun _ => false) box29512_14_gram9_left = true :=
  Tree.checkToFrom_close_eq box29512_14_gram10_run (by decide +kernel)

end LinePackings.DirectSubgraphs.Order12StressFaces
