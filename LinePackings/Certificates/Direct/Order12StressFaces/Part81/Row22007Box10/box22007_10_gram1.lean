module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row22007Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row22007Box10.Bounds

/-! # Gram checks for row 22007 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box22007_10_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_10_gram0_left.bind (run row22007Orientation.signs 23 0x21402130321042764076607470642153607274602130321040767064215360722130321040767064215374902130))).map Grid.toRows)
private def box22007_10_gram1_run0 : Option (Grid 12) := box22007_10_gram1_run0Rows.map Grid.ofRows
private theorem box22007_10_gram1_run0_eq : (box22007_10_gram0_left.bind (run row22007Orientation.signs 23 0x21402130321042764076607470642153607274602130321040767064215360722130321040767064215374902130)) = box22007_10_gram1_run0 := by decide +kernel

private theorem box22007_10_gram1_run : box22007_10_gram0_left.bind (run row22007Orientation.signs 23 0x21402130321042764076607470642153607274602130321040767064215360722130321040767064215374902130) = box22007_10_gram1_run0 :=
  box22007_10_gram1_run0_eq

def box22007_10_gram1 : Tree 12 := .close 23 0x21402130321042764076607470642153607274602130321040767064215360722130321040767064215374902130
theorem box22007_10_gram1_checked : box22007_10_gram1.checkToFrom row22007Orientation.signs (fun _ => false) box22007_10_gram0_left = true :=
  Tree.checkToFrom_close_eq box22007_10_gram1_run (by decide +kernel)

end LinePackings.DirectSubgraphs.Order12StressFaces
