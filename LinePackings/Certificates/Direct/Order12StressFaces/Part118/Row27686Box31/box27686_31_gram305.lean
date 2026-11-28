module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box31.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box31.Bounds

/-! # Gram checks for row 27686 on coherence interval 31

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_31_gram305_run : box27686_31_gram304_left.bind (run row27686Orientation.signs 0 0x0) = box27686_31_gram304_left :=
  run_from_zero row27686Orientation.signs 0 box27686_31_gram304_left

private def box27686_31_gram305_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram304_left 0 0 1 7 (-97653386698534) false).map Grid.toRows)
private def box27686_31_gram305_left : Option (Grid 12) := box27686_31_gram305_leftRows.map Grid.ofRows
private theorem box27686_31_gram305_left_eq : splitChild? row27686Orientation.signs box27686_31_gram304_left 0 0 1 7 (-97653386698534) false = box27686_31_gram305_left := by decide +kernel

private def box27686_31_gram305_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram304_left 0 0 1 7 (-97653386698534) true).map Grid.toRows)
private def box27686_31_gram305_right : Option (Grid 12) := box27686_31_gram305_rightRows.map Grid.ofRows
private theorem box27686_31_gram305_right_eq : splitChild? row27686Orientation.signs box27686_31_gram304_left 0 0 1 7 (-97653386698534) true = box27686_31_gram305_right := by decide +kernel

private def box27686_31_gram306_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram305_left.bind (run row27686Orientation.signs 6 0x714343717341437575a15471))).map Grid.toRows)
private def box27686_31_gram306_run0 : Option (Grid 12) := box27686_31_gram306_run0Rows.map Grid.ofRows
private theorem box27686_31_gram306_run0_eq : (box27686_31_gram305_left.bind (run row27686Orientation.signs 6 0x714343717341437575a15471)) = box27686_31_gram306_run0 := by decide +kernel

private theorem box27686_31_gram306_run : box27686_31_gram305_left.bind (run row27686Orientation.signs 6 0x714343717341437575a15471) = box27686_31_gram306_run0 :=
  box27686_31_gram306_run0_eq

def box27686_31_gram306 : Tree 12 := .close 6 0x714343717341437575a15471
private theorem box27686_31_gram306_checked : box27686_31_gram306.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram305_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram306_run (by decide +kernel)

private def box27686_31_gram307_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram305_right.bind (run row27686Orientation.signs 6 0x71434371734143a7a471a371))).map Grid.toRows)
private def box27686_31_gram307_run0 : Option (Grid 12) := box27686_31_gram307_run0Rows.map Grid.ofRows
private theorem box27686_31_gram307_run0_eq : (box27686_31_gram305_right.bind (run row27686Orientation.signs 6 0x71434371734143a7a471a371)) = box27686_31_gram307_run0 := by decide +kernel

private theorem box27686_31_gram307_run : box27686_31_gram305_right.bind (run row27686Orientation.signs 6 0x71434371734143a7a471a371) = box27686_31_gram307_run0 :=
  box27686_31_gram307_run0_eq

def box27686_31_gram307 : Tree 12 := .close 6 0x71434371734143a7a471a371
private theorem box27686_31_gram307_checked : box27686_31_gram307.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram305_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram307_run (by decide +kernel)

def box27686_31_gram305 : Tree 12 := .split 0 0x0 1 7 (-97653386698534) box27686_31_gram306 box27686_31_gram307
theorem box27686_31_gram305_checked : box27686_31_gram305.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram304_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram305_run box27686_31_gram305_left_eq box27686_31_gram305_right_eq box27686_31_gram306_checked box27686_31_gram307_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
