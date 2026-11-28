module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5620Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5620Box13.Bounds

/-! # Gram checks for row 5620 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box5620_13_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram2_right.bind (run row5620Orientation.signs 7 0x3210213032102130321021303296))).map Grid.toRows)
private def box5620_13_gram96_run0 : Option (Grid 12) := box5620_13_gram96_run0Rows.map Grid.ofRows
private theorem box5620_13_gram96_run0_eq : (box5620_13_gram2_right.bind (run row5620Orientation.signs 7 0x3210213032102130321021303296)) = box5620_13_gram96_run0 := by decide +kernel

private theorem box5620_13_gram96_run : box5620_13_gram2_right.bind (run row5620Orientation.signs 7 0x3210213032102130321021303296) = box5620_13_gram96_run0 :=
  box5620_13_gram96_run0_eq

private def box5620_13_gram96_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_13_gram96_run0 0 0 7 9 (-163640562402262) false).map Grid.toRows)
private def box5620_13_gram96_left : Option (Grid 12) := box5620_13_gram96_leftRows.map Grid.ofRows
private theorem box5620_13_gram96_left_eq : splitChild? row5620Orientation.signs box5620_13_gram96_run0 0 0 7 9 (-163640562402262) false = box5620_13_gram96_left := by decide +kernel

private def box5620_13_gram96_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_13_gram96_run0 0 0 7 9 (-163640562402262) true).map Grid.toRows)
private def box5620_13_gram96_right : Option (Grid 12) := box5620_13_gram96_rightRows.map Grid.ofRows
private theorem box5620_13_gram96_right_eq : splitChild? row5620Orientation.signs box5620_13_gram96_run0 0 0 7 9 (-163640562402262) true = box5620_13_gram96_right := by decide +kernel

private def box5620_13_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram96_left.bind (run row5620Orientation.signs 8 0x829391329321819491848162983291328293))).map Grid.toRows)
private def box5620_13_gram97_run0 : Option (Grid 12) := box5620_13_gram97_run0Rows.map Grid.ofRows
private theorem box5620_13_gram97_run0_eq : (box5620_13_gram96_left.bind (run row5620Orientation.signs 8 0x829391329321819491848162983291328293)) = box5620_13_gram97_run0 := by decide +kernel

private def box5620_13_gram97_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram97_run0.bind (run row5620Orientation.signs 1 0x8293))).map Grid.toRows)
private def box5620_13_gram97_run8 : Option (Grid 12) := box5620_13_gram97_run8Rows.map Grid.ofRows
private theorem box5620_13_gram97_run8_eq : (box5620_13_gram97_run0.bind (run row5620Orientation.signs 1 0x8293)) = box5620_13_gram97_run8 := by decide +kernel

private theorem box5620_13_gram97_run : box5620_13_gram96_left.bind (run row5620Orientation.signs 9 0x829391329321819491848162983291328293) = box5620_13_gram97_run8 :=
  run_from_eq row5620Orientation.signs 8 1 0x829391329321819491848162983291328293 box5620_13_gram97_run0_eq (box5620_13_gram97_run8_eq)

private def box5620_13_gram97_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_13_gram97_run8 0 0 1 9 (59980765191485) false).map Grid.toRows)
private def box5620_13_gram97_left : Option (Grid 12) := box5620_13_gram97_leftRows.map Grid.ofRows
private theorem box5620_13_gram97_left_eq : splitChild? row5620Orientation.signs box5620_13_gram97_run8 0 0 1 9 (59980765191485) false = box5620_13_gram97_left := by decide +kernel

private def box5620_13_gram97_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_13_gram97_run8 0 0 1 9 (59980765191485) true).map Grid.toRows)
private def box5620_13_gram97_right : Option (Grid 12) := box5620_13_gram97_rightRows.map Grid.ofRows
private theorem box5620_13_gram97_right_eq : splitChild? row5620Orientation.signs box5620_13_gram97_run8 0 0 1 9 (59980765191485) true = box5620_13_gram97_right := by decide +kernel

private def box5620_13_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram97_left.bind (run row5620Orientation.signs 8 0x21868194619321939263936298329132329192319321))).map Grid.toRows)
private def box5620_13_gram98_run0 : Option (Grid 12) := box5620_13_gram98_run0Rows.map Grid.ofRows
private theorem box5620_13_gram98_run0_eq : (box5620_13_gram97_left.bind (run row5620Orientation.signs 8 0x21868194619321939263936298329132329192319321)) = box5620_13_gram98_run0 := by decide +kernel

private def box5620_13_gram98_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram98_run0.bind (run row5620Orientation.signs 3 0x218681946193))).map Grid.toRows)
private def box5620_13_gram98_run8 : Option (Grid 12) := box5620_13_gram98_run8Rows.map Grid.ofRows
private theorem box5620_13_gram98_run8_eq : (box5620_13_gram98_run0.bind (run row5620Orientation.signs 3 0x218681946193)) = box5620_13_gram98_run8 := by decide +kernel

private theorem box5620_13_gram98_run : box5620_13_gram97_left.bind (run row5620Orientation.signs 11 0x21868194619321939263936298329132329192319321) = box5620_13_gram98_run8 :=
  run_from_eq row5620Orientation.signs 8 3 0x21868194619321939263936298329132329192319321 box5620_13_gram98_run0_eq (box5620_13_gram98_run8_eq)

def box5620_13_gram98 : Tree 12 := .close 11 0x21868194619321939263936298329132329192319321
private theorem box5620_13_gram98_checked : box5620_13_gram98.checkToFrom row5620Orientation.signs (fun _ => false) box5620_13_gram97_left = true :=
  Tree.checkToFrom_close_eq box5620_13_gram98_run (by decide +kernel)

private def box5620_13_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram97_right.bind (run row5620Orientation.signs 5 0x32102186819498329841))).map Grid.toRows)
private def box5620_13_gram99_run0 : Option (Grid 12) := box5620_13_gram99_run0Rows.map Grid.ofRows
private theorem box5620_13_gram99_run0_eq : (box5620_13_gram97_right.bind (run row5620Orientation.signs 5 0x32102186819498329841)) = box5620_13_gram99_run0 := by decide +kernel

private theorem box5620_13_gram99_run : box5620_13_gram97_right.bind (run row5620Orientation.signs 5 0x32102186819498329841) = box5620_13_gram99_run0 :=
  box5620_13_gram99_run0_eq

def box5620_13_gram99 : Tree 12 := .close 5 0x32102186819498329841
private theorem box5620_13_gram99_checked : box5620_13_gram99.checkToFrom row5620Orientation.signs (fun _ => false) box5620_13_gram97_right = true :=
  Tree.checkToFrom_close_eq box5620_13_gram99_run (by decide +kernel)

def box5620_13_gram97 : Tree 12 := .split 9 0x829391329321819491848162983291328293 1 9 (59980765191485) box5620_13_gram98 box5620_13_gram99
private theorem box5620_13_gram97_checked : box5620_13_gram97.checkToFrom row5620Orientation.signs (fun _ => false) box5620_13_gram96_left = true :=
  Tree.checkToFrom_split_eq box5620_13_gram97_run box5620_13_gram97_left_eq box5620_13_gram97_right_eq box5620_13_gram98_checked box5620_13_gram99_checked

private def box5620_13_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram96_right.bind (run row5620Orientation.signs 8 0x829391329321819491848162983291328293))).map Grid.toRows)
private def box5620_13_gram100_run0 : Option (Grid 12) := box5620_13_gram100_run0Rows.map Grid.ofRows
private theorem box5620_13_gram100_run0_eq : (box5620_13_gram96_right.bind (run row5620Orientation.signs 8 0x829391329321819491848162983291328293)) = box5620_13_gram100_run0 := by decide +kernel

private def box5620_13_gram100_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram100_run0.bind (run row5620Orientation.signs 1 0x8293))).map Grid.toRows)
private def box5620_13_gram100_run8 : Option (Grid 12) := box5620_13_gram100_run8Rows.map Grid.ofRows
private theorem box5620_13_gram100_run8_eq : (box5620_13_gram100_run0.bind (run row5620Orientation.signs 1 0x8293)) = box5620_13_gram100_run8 := by decide +kernel

private theorem box5620_13_gram100_run : box5620_13_gram96_right.bind (run row5620Orientation.signs 9 0x829391329321819491848162983291328293) = box5620_13_gram100_run8 :=
  run_from_eq row5620Orientation.signs 8 1 0x829391329321819491848162983291328293 box5620_13_gram100_run0_eq (box5620_13_gram100_run8_eq)

private def box5620_13_gram100_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_13_gram100_run8 0 0 1 9 (59980765191485) false).map Grid.toRows)
private def box5620_13_gram100_left : Option (Grid 12) := box5620_13_gram100_leftRows.map Grid.ofRows
private theorem box5620_13_gram100_left_eq : splitChild? row5620Orientation.signs box5620_13_gram100_run8 0 0 1 9 (59980765191485) false = box5620_13_gram100_left := by decide +kernel

private def box5620_13_gram100_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_13_gram100_run8 0 0 1 9 (59980765191485) true).map Grid.toRows)
private def box5620_13_gram100_right : Option (Grid 12) := box5620_13_gram100_rightRows.map Grid.ofRows
private theorem box5620_13_gram100_right_eq : splitChild? row5620Orientation.signs box5620_13_gram100_run8 0 0 1 9 (59980765191485) true = box5620_13_gram100_right := by decide +kernel

private def box5620_13_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram100_left.bind (run row5620Orientation.signs 8 0x21868194619321939263936298329132329192319321))).map Grid.toRows)
private def box5620_13_gram101_run0 : Option (Grid 12) := box5620_13_gram101_run0Rows.map Grid.ofRows
private theorem box5620_13_gram101_run0_eq : (box5620_13_gram100_left.bind (run row5620Orientation.signs 8 0x21868194619321939263936298329132329192319321)) = box5620_13_gram101_run0 := by decide +kernel

private def box5620_13_gram101_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram101_run0.bind (run row5620Orientation.signs 3 0x218681946193))).map Grid.toRows)
private def box5620_13_gram101_run8 : Option (Grid 12) := box5620_13_gram101_run8Rows.map Grid.ofRows
private theorem box5620_13_gram101_run8_eq : (box5620_13_gram101_run0.bind (run row5620Orientation.signs 3 0x218681946193)) = box5620_13_gram101_run8 := by decide +kernel

private theorem box5620_13_gram101_run : box5620_13_gram100_left.bind (run row5620Orientation.signs 11 0x21868194619321939263936298329132329192319321) = box5620_13_gram101_run8 :=
  run_from_eq row5620Orientation.signs 8 3 0x21868194619321939263936298329132329192319321 box5620_13_gram101_run0_eq (box5620_13_gram101_run8_eq)

def box5620_13_gram101 : Tree 12 := .close 11 0x21868194619321939263936298329132329192319321
private theorem box5620_13_gram101_checked : box5620_13_gram101.checkToFrom row5620Orientation.signs (fun _ => false) box5620_13_gram100_left = true :=
  Tree.checkToFrom_close_eq box5620_13_gram101_run (by decide +kernel)

private def box5620_13_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram100_right.bind (run row5620Orientation.signs 5 0x32102186819498329841))).map Grid.toRows)
private def box5620_13_gram102_run0 : Option (Grid 12) := box5620_13_gram102_run0Rows.map Grid.ofRows
private theorem box5620_13_gram102_run0_eq : (box5620_13_gram100_right.bind (run row5620Orientation.signs 5 0x32102186819498329841)) = box5620_13_gram102_run0 := by decide +kernel

private theorem box5620_13_gram102_run : box5620_13_gram100_right.bind (run row5620Orientation.signs 5 0x32102186819498329841) = box5620_13_gram102_run0 :=
  box5620_13_gram102_run0_eq

def box5620_13_gram102 : Tree 12 := .close 5 0x32102186819498329841
private theorem box5620_13_gram102_checked : box5620_13_gram102.checkToFrom row5620Orientation.signs (fun _ => false) box5620_13_gram100_right = true :=
  Tree.checkToFrom_close_eq box5620_13_gram102_run (by decide +kernel)

def box5620_13_gram100 : Tree 12 := .split 9 0x829391329321819491848162983291328293 1 9 (59980765191485) box5620_13_gram101 box5620_13_gram102
private theorem box5620_13_gram100_checked : box5620_13_gram100.checkToFrom row5620Orientation.signs (fun _ => false) box5620_13_gram96_right = true :=
  Tree.checkToFrom_split_eq box5620_13_gram100_run box5620_13_gram100_left_eq box5620_13_gram100_right_eq box5620_13_gram101_checked box5620_13_gram102_checked

def box5620_13_gram96 : Tree 12 := .split 7 0x3210213032102130321021303296 7 9 (-163640562402262) box5620_13_gram97 box5620_13_gram100
theorem box5620_13_gram96_checked : box5620_13_gram96.checkToFrom row5620Orientation.signs (fun _ => false) box5620_13_gram2_right = true :=
  Tree.checkToFrom_split_eq box5620_13_gram96_run box5620_13_gram96_left_eq box5620_13_gram96_right_eq box5620_13_gram97_checked box5620_13_gram100_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
