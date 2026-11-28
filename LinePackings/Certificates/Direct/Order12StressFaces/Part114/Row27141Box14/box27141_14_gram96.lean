module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27141Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27141Box14.Bounds

/-! # Gram checks for row 27141 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27141_14_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_14_gram32_right.bind (run row27141Orientation.signs 20 0x20a6a27676a4a064a6537462763253613261a3414260216073406340614064106310a16470626041))).map Grid.toRows)
private def box27141_14_gram96_run0 : Option (Grid 12) := box27141_14_gram96_run0Rows.map Grid.ofRows
private theorem box27141_14_gram96_run0_eq : (box27141_14_gram32_right.bind (run row27141Orientation.signs 20 0x20a6a27676a4a064a6537462763253613261a3414260216073406340614064106310a16470626041)) = box27141_14_gram96_run0 := by decide +kernel

private theorem box27141_14_gram96_run : box27141_14_gram32_right.bind (run row27141Orientation.signs 20 0x20a6a27676a4a064a6537462763253613261a3414260216073406340614064106310a16470626041) = box27141_14_gram96_run0 :=
  box27141_14_gram96_run0_eq

def box27141_14_gram96 : Tree 12 := .close 20 0x20a6a27676a4a064a6537462763253613261a3414260216073406340614064106310a16470626041
theorem box27141_14_gram96_checked : box27141_14_gram96.checkToFrom row27141Orientation.signs (fun _ => false) box27141_14_gram32_right = true :=
  Tree.checkToFrom_close_eq box27141_14_gram96_run (by decide +kernel)

end LinePackings.DirectSubgraphs.Order12StressFaces
