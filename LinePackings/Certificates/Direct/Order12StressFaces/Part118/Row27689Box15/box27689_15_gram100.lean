module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27689Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27689Box15.Bounds

/-! # Gram checks for row 27689 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27689_15_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_15_gram99_left.bind (run row27689Orientation.signs 12 0x52a33210a287827321303210213032102173827132717531))).map Grid.toRows)
private def box27689_15_gram100_run0 : Option (Grid 12) := box27689_15_gram100_run0Rows.map Grid.ofRows
private theorem box27689_15_gram100_run0_eq : (box27689_15_gram99_left.bind (run row27689Orientation.signs 12 0x52a33210a287827321303210213032102173827132717531)) = box27689_15_gram100_run0 := by decide +kernel

private theorem box27689_15_gram100_run : box27689_15_gram99_left.bind (run row27689Orientation.signs 12 0x52a33210a287827321303210213032102173827132717531) = box27689_15_gram100_run0 :=
  box27689_15_gram100_run0_eq

private def box27689_15_gram100_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_15_gram100_run0 0 0 3 7 (99733248854096) false).map Grid.toRows)
private def box27689_15_gram100_left : Option (Grid 12) := box27689_15_gram100_leftRows.map Grid.ofRows
private theorem box27689_15_gram100_left_eq : splitChild? row27689Orientation.signs box27689_15_gram100_run0 0 0 3 7 (99733248854096) false = box27689_15_gram100_left := by decide +kernel

private def box27689_15_gram100_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_15_gram100_run0 0 0 3 7 (99733248854096) true).map Grid.toRows)
private def box27689_15_gram100_right : Option (Grid 12) := box27689_15_gram100_rightRows.map Grid.ofRows
private theorem box27689_15_gram100_right_eq : splitChild? row27689Orientation.signs box27689_15_gram100_run0 0 0 3 7 (99733248854096) true = box27689_15_gram100_right := by decide +kernel

private def box27689_15_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_15_gram100_left.bind (run row27689Orientation.signs 27 0x73a553a7a38773a553a7a38773a575a35371a38773a575a371535371a38775a371535371735175a37153537175a353a7a38775a37532))).map Grid.toRows)
private def box27689_15_gram101_run0 : Option (Grid 12) := box27689_15_gram101_run0Rows.map Grid.ofRows
private theorem box27689_15_gram101_run0_eq : (box27689_15_gram100_left.bind (run row27689Orientation.signs 27 0x73a553a7a38773a553a7a38773a575a35371a38773a575a371535371a38775a371535371735175a37153537175a353a7a38775a37532)) = box27689_15_gram101_run0 := by decide +kernel

private theorem box27689_15_gram101_run : box27689_15_gram100_left.bind (run row27689Orientation.signs 27 0x73a553a7a38773a553a7a38773a575a35371a38773a575a371535371a38775a371535371735175a37153537175a353a7a38775a37532) = box27689_15_gram101_run0 :=
  box27689_15_gram101_run0_eq

def box27689_15_gram101 : Tree 12 := .close 27 0x73a553a7a38773a553a7a38773a575a35371a38773a575a371535371a38775a371535371735175a37153537175a353a7a38775a37532
private theorem box27689_15_gram101_checked : box27689_15_gram101.checkToFrom row27689Orientation.signs (fun _ => false) box27689_15_gram100_left = true :=
  Tree.checkToFrom_close_eq box27689_15_gram101_run (by decide +kernel)

private def box27689_15_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_15_gram100_right.bind (run row27689Orientation.signs 5 0xa37575a3753232717531))).map Grid.toRows)
private def box27689_15_gram102_run0 : Option (Grid 12) := box27689_15_gram102_run0Rows.map Grid.ofRows
private theorem box27689_15_gram102_run0_eq : (box27689_15_gram100_right.bind (run row27689Orientation.signs 5 0xa37575a3753232717531)) = box27689_15_gram102_run0 := by decide +kernel

private theorem box27689_15_gram102_run : box27689_15_gram100_right.bind (run row27689Orientation.signs 5 0xa37575a3753232717531) = box27689_15_gram102_run0 :=
  box27689_15_gram102_run0_eq

def box27689_15_gram102 : Tree 12 := .close 5 0xa37575a3753232717531
private theorem box27689_15_gram102_checked : box27689_15_gram102.checkToFrom row27689Orientation.signs (fun _ => false) box27689_15_gram100_right = true :=
  Tree.checkToFrom_close_eq box27689_15_gram102_run (by decide +kernel)

def box27689_15_gram100 : Tree 12 := .split 12 0x52a33210a287827321303210213032102173827132717531 3 7 (99733248854096) box27689_15_gram101 box27689_15_gram102
theorem box27689_15_gram100_checked : box27689_15_gram100.checkToFrom row27689Orientation.signs (fun _ => false) box27689_15_gram99_left = true :=
  Tree.checkToFrom_split_eq box27689_15_gram100_run box27689_15_gram100_left_eq box27689_15_gram100_right_eq box27689_15_gram101_checked box27689_15_gram102_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
