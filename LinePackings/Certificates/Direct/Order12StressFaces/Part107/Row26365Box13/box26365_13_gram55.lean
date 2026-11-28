module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part107.Row26365Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part107.Row26365Box13.Bounds

/-! # Gram checks for row 26365 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box26365_13_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_13_gram54_left.bind (run row26365Orientation.signs 1 0x4120))).map Grid.toRows)
private def box26365_13_gram55_run0 : Option (Grid 12) := box26365_13_gram55_run0Rows.map Grid.ofRows
private theorem box26365_13_gram55_run0_eq : (box26365_13_gram54_left.bind (run row26365Orientation.signs 1 0x4120)) = box26365_13_gram55_run0 := by decide +kernel

private theorem box26365_13_gram55_run : box26365_13_gram54_left.bind (run row26365Orientation.signs 1 0x4120) = box26365_13_gram55_run0 :=
  box26365_13_gram55_run0_eq

def box26365_13_gram55 : Tree 12 := .close 1 0x4120
theorem box26365_13_gram55_checked : box26365_13_gram55.checkToFrom row26365Orientation.signs (fun _ => false) box26365_13_gram54_left = true :=
  Tree.checkToFrom_close_eq box26365_13_gram55_run (by decide +kernel)

end LinePackings.DirectSubgraphs.Order12StressFaces
