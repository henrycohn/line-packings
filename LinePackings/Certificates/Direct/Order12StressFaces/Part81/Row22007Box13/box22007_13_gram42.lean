module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row22007Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row22007Box13.Bounds

/-! # Gram checks for row 22007 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box22007_13_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_13_gram41_left.bind (run row22007Orientation.signs 2 0x10323251))).map Grid.toRows)
private def box22007_13_gram42_run0 : Option (Grid 12) := box22007_13_gram42_run0Rows.map Grid.ofRows
private theorem box22007_13_gram42_run0_eq : (box22007_13_gram41_left.bind (run row22007Orientation.signs 2 0x10323251)) = box22007_13_gram42_run0 := by decide +kernel

private theorem box22007_13_gram42_run : box22007_13_gram41_left.bind (run row22007Orientation.signs 2 0x10323251) = box22007_13_gram42_run0 :=
  box22007_13_gram42_run0_eq

def box22007_13_gram42 : Tree 12 := .close 2 0x10323251
theorem box22007_13_gram42_checked : box22007_13_gram42.checkToFrom row22007Orientation.signs (fun _ => false) box22007_13_gram41_left = true :=
  Tree.checkToFrom_close_eq box22007_13_gram42_run (by decide +kernel)

end LinePackings.DirectSubgraphs.Order12StressFaces
