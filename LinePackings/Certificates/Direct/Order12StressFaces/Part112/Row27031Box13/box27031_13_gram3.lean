module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27031Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27031Box13.Bounds

/-! # Gram checks for row 27031 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27031_13_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram2_left.bind (run row27031Orientation.signs 1 0x7120))).map Grid.toRows)
private def box27031_13_gram3_run0 : Option (Grid 12) := box27031_13_gram3_run0Rows.map Grid.ofRows
private theorem box27031_13_gram3_run0_eq : (box27031_13_gram2_left.bind (run row27031Orientation.signs 1 0x7120)) = box27031_13_gram3_run0 := by decide +kernel

private theorem box27031_13_gram3_run : box27031_13_gram2_left.bind (run row27031Orientation.signs 1 0x7120) = box27031_13_gram3_run0 :=
  box27031_13_gram3_run0_eq

private def box27031_13_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram3_run0 0 0 4 7 (-118321138968951) false).map Grid.toRows)
private def box27031_13_gram3_left : Option (Grid 12) := box27031_13_gram3_leftRows.map Grid.ofRows
private theorem box27031_13_gram3_left_eq : splitChild? row27031Orientation.signs box27031_13_gram3_run0 0 0 4 7 (-118321138968951) false = box27031_13_gram3_left := by decide +kernel

private def box27031_13_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram3_run0 0 0 4 7 (-118321138968951) true).map Grid.toRows)
private def box27031_13_gram3_right : Option (Grid 12) := box27031_13_gram3_rightRows.map Grid.ofRows
private theorem box27031_13_gram3_right_eq : splitChild? row27031Orientation.signs box27031_13_gram3_run0 0 0 4 7 (-118321138968951) true = box27031_13_gram3_right := by decide +kernel

private def box27031_13_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram3_left.bind (run row27031Orientation.signs 1 0x7194))).map Grid.toRows)
private def box27031_13_gram4_run0 : Option (Grid 12) := box27031_13_gram4_run0Rows.map Grid.ofRows
private theorem box27031_13_gram4_run0_eq : (box27031_13_gram3_left.bind (run row27031Orientation.signs 1 0x7194)) = box27031_13_gram4_run0 := by decide +kernel

private theorem box27031_13_gram4_run : box27031_13_gram3_left.bind (run row27031Orientation.signs 1 0x7194) = box27031_13_gram4_run0 :=
  box27031_13_gram4_run0_eq

private def box27031_13_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram4_run0 0 0 0 10 (-162390233900834) false).map Grid.toRows)
private def box27031_13_gram4_left : Option (Grid 12) := box27031_13_gram4_leftRows.map Grid.ofRows
private theorem box27031_13_gram4_left_eq : splitChild? row27031Orientation.signs box27031_13_gram4_run0 0 0 0 10 (-162390233900834) false = box27031_13_gram4_left := by decide +kernel

private def box27031_13_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram4_run0 0 0 0 10 (-162390233900834) true).map Grid.toRows)
private def box27031_13_gram4_right : Option (Grid 12) := box27031_13_gram4_rightRows.map Grid.ofRows
private theorem box27031_13_gram4_right_eq : splitChild? row27031Orientation.signs box27031_13_gram4_run0 0 0 0 10 (-162390233900834) true = box27031_13_gram4_right := by decide +kernel

private def box27031_13_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram4_left.bind (run row27031Orientation.signs 32 0x421042a7a253a431532132402140a1302130a2104210321042a7a4314231a350a2502150a2302130532050a1a3413250a13052a775a0a35050a1534154a0a230a130a320a410a310))).map Grid.toRows)
private def box27031_13_gram5_run0 : Option (Grid 12) := box27031_13_gram5_run0Rows.map Grid.ofRows
private theorem box27031_13_gram5_run0_eq : (box27031_13_gram4_left.bind (run row27031Orientation.signs 32 0x421042a7a253a431532132402140a1302130a2104210321042a7a4314231a350a2502150a2302130532050a1a3413250a13052a775a0a35050a1534154a0a230a130a320a410a310)) = box27031_13_gram5_run0 := by decide +kernel

private def box27031_13_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram5_run0.bind (run row27031Orientation.signs 4 0x421042a7a253a431))).map Grid.toRows)
private def box27031_13_gram5_run32 : Option (Grid 12) := box27031_13_gram5_run32Rows.map Grid.ofRows
private theorem box27031_13_gram5_run32_eq : (box27031_13_gram5_run0.bind (run row27031Orientation.signs 4 0x421042a7a253a431)) = box27031_13_gram5_run32 := by decide +kernel

private theorem box27031_13_gram5_run : box27031_13_gram4_left.bind (run row27031Orientation.signs 36 0x421042a7a253a431532132402140a1302130a2104210321042a7a4314231a350a2502150a2302130532050a1a3413250a13052a775a0a35050a1534154a0a230a130a320a410a310) = box27031_13_gram5_run32 :=
  run_from_eq row27031Orientation.signs 32 4 0x421042a7a253a431532132402140a1302130a2104210321042a7a4314231a350a2502150a2302130532050a1a3413250a13052a775a0a35050a1534154a0a230a130a320a410a310 box27031_13_gram5_run0_eq (box27031_13_gram5_run32_eq)

def box27031_13_gram5 : Tree 12 := .close 36 0x421042a7a253a431532132402140a1302130a2104210321042a7a4314231a350a2502150a2302130532050a1a3413250a13052a775a0a35050a1534154a0a230a130a320a410a310
private theorem box27031_13_gram5_checked : box27031_13_gram5.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram4_left = true :=
  Tree.checkToFrom_close_eq box27031_13_gram5_run (by decide +kernel)

private theorem box27031_13_gram6_run : box27031_13_gram4_right.bind (run row27031Orientation.signs 0 0x0) = box27031_13_gram4_right :=
  run_from_zero row27031Orientation.signs 0 box27031_13_gram4_right

private def box27031_13_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram4_right 0 0 0 7 (73001715535639) false).map Grid.toRows)
private def box27031_13_gram6_left : Option (Grid 12) := box27031_13_gram6_leftRows.map Grid.ofRows
private theorem box27031_13_gram6_left_eq : splitChild? row27031Orientation.signs box27031_13_gram4_right 0 0 0 7 (73001715535639) false = box27031_13_gram6_left := by decide +kernel

private def box27031_13_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram4_right 0 0 0 7 (73001715535639) true).map Grid.toRows)
private def box27031_13_gram6_right : Option (Grid 12) := box27031_13_gram6_rightRows.map Grid.ofRows
private theorem box27031_13_gram6_right_eq : splitChild? row27031Orientation.signs box27031_13_gram4_right 0 0 0 7 (73001715535639) true = box27031_13_gram6_right := by decide +kernel

private theorem box27031_13_gram7_run : box27031_13_gram6_left.bind (run row27031Orientation.signs 0 0x0) = box27031_13_gram6_left :=
  run_from_zero row27031Orientation.signs 0 box27031_13_gram6_left

private def box27031_13_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram6_left 0 0 4 7 (-163640562402262) false).map Grid.toRows)
private def box27031_13_gram7_left : Option (Grid 12) := box27031_13_gram7_leftRows.map Grid.ofRows
private theorem box27031_13_gram7_left_eq : splitChild? row27031Orientation.signs box27031_13_gram6_left 0 0 4 7 (-163640562402262) false = box27031_13_gram7_left := by decide +kernel

private def box27031_13_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram6_left 0 0 4 7 (-163640562402262) true).map Grid.toRows)
private def box27031_13_gram7_right : Option (Grid 12) := box27031_13_gram7_rightRows.map Grid.ofRows
private theorem box27031_13_gram7_right_eq : splitChild? row27031Orientation.signs box27031_13_gram6_left 0 0 4 7 (-163640562402262) true = box27031_13_gram7_right := by decide +kernel

private def box27031_13_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram7_left.bind (run row27031Orientation.signs 2 0xa4977194))).map Grid.toRows)
private def box27031_13_gram8_run0 : Option (Grid 12) := box27031_13_gram8_run0Rows.map Grid.ofRows
private theorem box27031_13_gram8_run0_eq : (box27031_13_gram7_left.bind (run row27031Orientation.signs 2 0xa4977194)) = box27031_13_gram8_run0 := by decide +kernel

private theorem box27031_13_gram8_run : box27031_13_gram7_left.bind (run row27031Orientation.signs 2 0xa4977194) = box27031_13_gram8_run0 :=
  box27031_13_gram8_run0_eq

private def box27031_13_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram8_run0 0 0 0 10 (-139105357933464) false).map Grid.toRows)
private def box27031_13_gram8_left : Option (Grid 12) := box27031_13_gram8_leftRows.map Grid.ofRows
private theorem box27031_13_gram8_left_eq : splitChild? row27031Orientation.signs box27031_13_gram8_run0 0 0 0 10 (-139105357933464) false = box27031_13_gram8_left := by decide +kernel

private def box27031_13_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram8_run0 0 0 0 10 (-139105357933464) true).map Grid.toRows)
private def box27031_13_gram8_right : Option (Grid 12) := box27031_13_gram8_rightRows.map Grid.ofRows
private theorem box27031_13_gram8_right_eq : splitChild? row27031Orientation.signs box27031_13_gram8_run0 0 0 0 10 (-139105357933464) true = box27031_13_gram8_right := by decide +kernel

private def box27031_13_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram8_left.bind (run row27031Orientation.signs 1 0xa130))).map Grid.toRows)
private def box27031_13_gram9_run0 : Option (Grid 12) := box27031_13_gram9_run0Rows.map Grid.ofRows
private theorem box27031_13_gram9_run0_eq : (box27031_13_gram8_left.bind (run row27031Orientation.signs 1 0xa130)) = box27031_13_gram9_run0 := by decide +kernel

private theorem box27031_13_gram9_run : box27031_13_gram8_left.bind (run row27031Orientation.signs 1 0xa130) = box27031_13_gram9_run0 :=
  box27031_13_gram9_run0_eq

private def box27031_13_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram9_run0 0 0 0 7 (50342003818983) false).map Grid.toRows)
private def box27031_13_gram9_left : Option (Grid 12) := box27031_13_gram9_leftRows.map Grid.ofRows
private theorem box27031_13_gram9_left_eq : splitChild? row27031Orientation.signs box27031_13_gram9_run0 0 0 0 7 (50342003818983) false = box27031_13_gram9_left := by decide +kernel

private def box27031_13_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram9_run0 0 0 0 7 (50342003818983) true).map Grid.toRows)
private def box27031_13_gram9_right : Option (Grid 12) := box27031_13_gram9_rightRows.map Grid.ofRows
private theorem box27031_13_gram9_right_eq : splitChild? row27031Orientation.signs box27031_13_gram9_run0 0 0 0 7 (50342003818983) true = box27031_13_gram9_right := by decide +kernel

private def box27031_13_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram9_left.bind (run row27031Orientation.signs 2 0xa052a270))).map Grid.toRows)
private def box27031_13_gram10_run0 : Option (Grid 12) := box27031_13_gram10_run0Rows.map Grid.ofRows
private theorem box27031_13_gram10_run0_eq : (box27031_13_gram9_left.bind (run row27031Orientation.signs 2 0xa052a270)) = box27031_13_gram10_run0 := by decide +kernel

private theorem box27031_13_gram10_run : box27031_13_gram9_left.bind (run row27031Orientation.signs 2 0xa052a270) = box27031_13_gram10_run0 :=
  box27031_13_gram10_run0_eq

def box27031_13_gram10 : Tree 12 := .close 2 0xa052a270
private theorem box27031_13_gram10_checked : box27031_13_gram10.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram9_left = true :=
  Tree.checkToFrom_close_eq box27031_13_gram10_run (by decide +kernel)

private def box27031_13_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram9_right.bind (run row27031Orientation.signs 1 0xa270))).map Grid.toRows)
private def box27031_13_gram11_run0 : Option (Grid 12) := box27031_13_gram11_run0Rows.map Grid.ofRows
private theorem box27031_13_gram11_run0_eq : (box27031_13_gram9_right.bind (run row27031Orientation.signs 1 0xa270)) = box27031_13_gram11_run0 := by decide +kernel

private theorem box27031_13_gram11_run : box27031_13_gram9_right.bind (run row27031Orientation.signs 1 0xa270) = box27031_13_gram11_run0 :=
  box27031_13_gram11_run0_eq

private def box27031_13_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram11_run0 0 0 4 7 (-186300274118918) false).map Grid.toRows)
private def box27031_13_gram11_left : Option (Grid 12) := box27031_13_gram11_leftRows.map Grid.ofRows
private theorem box27031_13_gram11_left_eq : splitChild? row27031Orientation.signs box27031_13_gram11_run0 0 0 4 7 (-186300274118918) false = box27031_13_gram11_left := by decide +kernel

private def box27031_13_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram11_run0 0 0 4 7 (-186300274118918) true).map Grid.toRows)
private def box27031_13_gram11_right : Option (Grid 12) := box27031_13_gram11_rightRows.map Grid.ofRows
private theorem box27031_13_gram11_right_eq : splitChild? row27031Orientation.signs box27031_13_gram11_run0 0 0 4 7 (-186300274118918) true = box27031_13_gram11_right := by decide +kernel

private def box27031_13_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram11_left.bind (run row27031Orientation.signs 7 0xa752754154a0a4707140a4977194))).map Grid.toRows)
private def box27031_13_gram12_run0 : Option (Grid 12) := box27031_13_gram12_run0Rows.map Grid.ofRows
private theorem box27031_13_gram12_run0_eq : (box27031_13_gram11_left.bind (run row27031Orientation.signs 7 0xa752754154a0a4707140a4977194)) = box27031_13_gram12_run0 := by decide +kernel

private theorem box27031_13_gram12_run : box27031_13_gram11_left.bind (run row27031Orientation.signs 7 0xa752754154a0a4707140a4977194) = box27031_13_gram12_run0 :=
  box27031_13_gram12_run0_eq

def box27031_13_gram12 : Tree 12 := .close 7 0xa752754154a0a4707140a4977194
private theorem box27031_13_gram12_checked : box27031_13_gram12.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram11_left = true :=
  Tree.checkToFrom_close_eq box27031_13_gram12_run (by decide +kernel)

private def box27031_13_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram11_right.bind (run row27031Orientation.signs 3 0xa471a4707140))).map Grid.toRows)
private def box27031_13_gram13_run0 : Option (Grid 12) := box27031_13_gram13_run0Rows.map Grid.ofRows
private theorem box27031_13_gram13_run0_eq : (box27031_13_gram11_right.bind (run row27031Orientation.signs 3 0xa471a4707140)) = box27031_13_gram13_run0 := by decide +kernel

private theorem box27031_13_gram13_run : box27031_13_gram11_right.bind (run row27031Orientation.signs 3 0xa471a4707140) = box27031_13_gram13_run0 :=
  box27031_13_gram13_run0_eq

def box27031_13_gram13 : Tree 12 := .close 3 0xa471a4707140
private theorem box27031_13_gram13_checked : box27031_13_gram13.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram11_right = true :=
  Tree.checkToFrom_close_eq box27031_13_gram13_run (by decide +kernel)

def box27031_13_gram11 : Tree 12 := .split 1 0xa270 4 7 (-186300274118918) box27031_13_gram12 box27031_13_gram13
private theorem box27031_13_gram11_checked : box27031_13_gram11.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram9_right = true :=
  Tree.checkToFrom_split_eq box27031_13_gram11_run box27031_13_gram11_left_eq box27031_13_gram11_right_eq box27031_13_gram12_checked box27031_13_gram13_checked

def box27031_13_gram9 : Tree 12 := .split 1 0xa130 0 7 (50342003818983) box27031_13_gram10 box27031_13_gram11
private theorem box27031_13_gram9_checked : box27031_13_gram9.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram8_left = true :=
  Tree.checkToFrom_split_eq box27031_13_gram9_run box27031_13_gram9_left_eq box27031_13_gram9_right_eq box27031_13_gram10_checked box27031_13_gram11_checked

private def box27031_13_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram8_right.bind (run row27031Orientation.signs 1 0xa130))).map Grid.toRows)
private def box27031_13_gram14_run0 : Option (Grid 12) := box27031_13_gram14_run0Rows.map Grid.ofRows
private theorem box27031_13_gram14_run0_eq : (box27031_13_gram8_right.bind (run row27031Orientation.signs 1 0xa130)) = box27031_13_gram14_run0 := by decide +kernel

private theorem box27031_13_gram14_run : box27031_13_gram8_right.bind (run row27031Orientation.signs 1 0xa130) = box27031_13_gram14_run0 :=
  box27031_13_gram14_run0_eq

private def box27031_13_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram14_run0 0 0 0 7 (50342003818983) false).map Grid.toRows)
private def box27031_13_gram14_left : Option (Grid 12) := box27031_13_gram14_leftRows.map Grid.ofRows
private theorem box27031_13_gram14_left_eq : splitChild? row27031Orientation.signs box27031_13_gram14_run0 0 0 0 7 (50342003818983) false = box27031_13_gram14_left := by decide +kernel

private def box27031_13_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram14_run0 0 0 0 7 (50342003818983) true).map Grid.toRows)
private def box27031_13_gram14_right : Option (Grid 12) := box27031_13_gram14_rightRows.map Grid.ofRows
private theorem box27031_13_gram14_right_eq : splitChild? row27031Orientation.signs box27031_13_gram14_run0 0 0 0 7 (50342003818983) true = box27031_13_gram14_right := by decide +kernel

private theorem box27031_13_gram15_run : box27031_13_gram14_left.bind (run row27031Orientation.signs 0 0x0) = box27031_13_gram14_left :=
  run_from_zero row27031Orientation.signs 0 box27031_13_gram14_left

private def box27031_13_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram14_left 0 0 4 7 (-186300274118918) false).map Grid.toRows)
private def box27031_13_gram15_left : Option (Grid 12) := box27031_13_gram15_leftRows.map Grid.ofRows
private theorem box27031_13_gram15_left_eq : splitChild? row27031Orientation.signs box27031_13_gram14_left 0 0 4 7 (-186300274118918) false = box27031_13_gram15_left := by decide +kernel

private def box27031_13_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram14_left 0 0 4 7 (-186300274118918) true).map Grid.toRows)
private def box27031_13_gram15_right : Option (Grid 12) := box27031_13_gram15_rightRows.map Grid.ofRows
private theorem box27031_13_gram15_right_eq : splitChild? row27031Orientation.signs box27031_13_gram14_left 0 0 4 7 (-186300274118918) true = box27031_13_gram15_right := by decide +kernel

private def box27031_13_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram15_left.bind (run row27031Orientation.signs 5 0xa471a4707140a4977194))).map Grid.toRows)
private def box27031_13_gram16_run0 : Option (Grid 12) := box27031_13_gram16_run0Rows.map Grid.ofRows
private theorem box27031_13_gram16_run0_eq : (box27031_13_gram15_left.bind (run row27031Orientation.signs 5 0xa471a4707140a4977194)) = box27031_13_gram16_run0 := by decide +kernel

private theorem box27031_13_gram16_run : box27031_13_gram15_left.bind (run row27031Orientation.signs 5 0xa471a4707140a4977194) = box27031_13_gram16_run0 :=
  box27031_13_gram16_run0_eq

def box27031_13_gram16 : Tree 12 := .close 5 0xa471a4707140a4977194
private theorem box27031_13_gram16_checked : box27031_13_gram16.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram15_left = true :=
  Tree.checkToFrom_close_eq box27031_13_gram16_run (by decide +kernel)

private def box27031_13_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram15_right.bind (run row27031Orientation.signs 3 0xa471a4707140))).map Grid.toRows)
private def box27031_13_gram17_run0 : Option (Grid 12) := box27031_13_gram17_run0Rows.map Grid.ofRows
private theorem box27031_13_gram17_run0_eq : (box27031_13_gram15_right.bind (run row27031Orientation.signs 3 0xa471a4707140)) = box27031_13_gram17_run0 := by decide +kernel

private theorem box27031_13_gram17_run : box27031_13_gram15_right.bind (run row27031Orientation.signs 3 0xa471a4707140) = box27031_13_gram17_run0 :=
  box27031_13_gram17_run0_eq

def box27031_13_gram17 : Tree 12 := .close 3 0xa471a4707140
private theorem box27031_13_gram17_checked : box27031_13_gram17.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram15_right = true :=
  Tree.checkToFrom_close_eq box27031_13_gram17_run (by decide +kernel)

def box27031_13_gram15 : Tree 12 := .split 0 0x0 4 7 (-186300274118918) box27031_13_gram16 box27031_13_gram17
private theorem box27031_13_gram15_checked : box27031_13_gram15.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram14_left = true :=
  Tree.checkToFrom_split_eq box27031_13_gram15_run box27031_13_gram15_left_eq box27031_13_gram15_right_eq box27031_13_gram16_checked box27031_13_gram17_checked

private theorem box27031_13_gram18_run : box27031_13_gram14_right.bind (run row27031Orientation.signs 0 0x0) = box27031_13_gram14_right :=
  run_from_zero row27031Orientation.signs 0 box27031_13_gram14_right

private def box27031_13_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram14_right 0 0 4 7 (-186300274118918) false).map Grid.toRows)
private def box27031_13_gram18_left : Option (Grid 12) := box27031_13_gram18_leftRows.map Grid.ofRows
private theorem box27031_13_gram18_left_eq : splitChild? row27031Orientation.signs box27031_13_gram14_right 0 0 4 7 (-186300274118918) false = box27031_13_gram18_left := by decide +kernel

private def box27031_13_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram14_right 0 0 4 7 (-186300274118918) true).map Grid.toRows)
private def box27031_13_gram18_right : Option (Grid 12) := box27031_13_gram18_rightRows.map Grid.ofRows
private theorem box27031_13_gram18_right_eq : splitChild? row27031Orientation.signs box27031_13_gram14_right 0 0 4 7 (-186300274118918) true = box27031_13_gram18_right := by decide +kernel

private def box27031_13_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram18_left.bind (run row27031Orientation.signs 5 0xa471a4707140a4977194))).map Grid.toRows)
private def box27031_13_gram19_run0 : Option (Grid 12) := box27031_13_gram19_run0Rows.map Grid.ofRows
private theorem box27031_13_gram19_run0_eq : (box27031_13_gram18_left.bind (run row27031Orientation.signs 5 0xa471a4707140a4977194)) = box27031_13_gram19_run0 := by decide +kernel

private theorem box27031_13_gram19_run : box27031_13_gram18_left.bind (run row27031Orientation.signs 5 0xa471a4707140a4977194) = box27031_13_gram19_run0 :=
  box27031_13_gram19_run0_eq

def box27031_13_gram19 : Tree 12 := .close 5 0xa471a4707140a4977194
private theorem box27031_13_gram19_checked : box27031_13_gram19.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram18_left = true :=
  Tree.checkToFrom_close_eq box27031_13_gram19_run (by decide +kernel)

private def box27031_13_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram18_right.bind (run row27031Orientation.signs 3 0xa471a4707140))).map Grid.toRows)
private def box27031_13_gram20_run0 : Option (Grid 12) := box27031_13_gram20_run0Rows.map Grid.ofRows
private theorem box27031_13_gram20_run0_eq : (box27031_13_gram18_right.bind (run row27031Orientation.signs 3 0xa471a4707140)) = box27031_13_gram20_run0 := by decide +kernel

private theorem box27031_13_gram20_run : box27031_13_gram18_right.bind (run row27031Orientation.signs 3 0xa471a4707140) = box27031_13_gram20_run0 :=
  box27031_13_gram20_run0_eq

def box27031_13_gram20 : Tree 12 := .close 3 0xa471a4707140
private theorem box27031_13_gram20_checked : box27031_13_gram20.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram18_right = true :=
  Tree.checkToFrom_close_eq box27031_13_gram20_run (by decide +kernel)

def box27031_13_gram18 : Tree 12 := .split 0 0x0 4 7 (-186300274118918) box27031_13_gram19 box27031_13_gram20
private theorem box27031_13_gram18_checked : box27031_13_gram18.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram14_right = true :=
  Tree.checkToFrom_split_eq box27031_13_gram18_run box27031_13_gram18_left_eq box27031_13_gram18_right_eq box27031_13_gram19_checked box27031_13_gram20_checked

def box27031_13_gram14 : Tree 12 := .split 1 0xa130 0 7 (50342003818983) box27031_13_gram15 box27031_13_gram18
private theorem box27031_13_gram14_checked : box27031_13_gram14.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram8_right = true :=
  Tree.checkToFrom_split_eq box27031_13_gram14_run box27031_13_gram14_left_eq box27031_13_gram14_right_eq box27031_13_gram15_checked box27031_13_gram18_checked

def box27031_13_gram8 : Tree 12 := .split 2 0xa4977194 0 10 (-139105357933464) box27031_13_gram9 box27031_13_gram14
private theorem box27031_13_gram8_checked : box27031_13_gram8.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram7_left = true :=
  Tree.checkToFrom_split_eq box27031_13_gram8_run box27031_13_gram8_left_eq box27031_13_gram8_right_eq box27031_13_gram9_checked box27031_13_gram14_checked

private theorem box27031_13_gram21_run : box27031_13_gram7_right.bind (run row27031Orientation.signs 0 0x0) = box27031_13_gram7_right :=
  run_from_zero row27031Orientation.signs 0 box27031_13_gram7_right

private def box27031_13_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram7_right 0 0 0 10 (-139105357933464) false).map Grid.toRows)
private def box27031_13_gram21_left : Option (Grid 12) := box27031_13_gram21_leftRows.map Grid.ofRows
private theorem box27031_13_gram21_left_eq : splitChild? row27031Orientation.signs box27031_13_gram7_right 0 0 0 10 (-139105357933464) false = box27031_13_gram21_left := by decide +kernel

private def box27031_13_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram7_right 0 0 0 10 (-139105357933464) true).map Grid.toRows)
private def box27031_13_gram21_right : Option (Grid 12) := box27031_13_gram21_rightRows.map Grid.ofRows
private theorem box27031_13_gram21_right_eq : splitChild? row27031Orientation.signs box27031_13_gram7_right 0 0 0 10 (-139105357933464) true = box27031_13_gram21_right := by decide +kernel

private def box27031_13_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram21_left.bind (run row27031Orientation.signs 17 0x753175407340714073107143734173a0a34071a454a150a171a0a470a430a130a410))).map Grid.toRows)
private def box27031_13_gram22_run0 : Option (Grid 12) := box27031_13_gram22_run0Rows.map Grid.ofRows
private theorem box27031_13_gram22_run0_eq : (box27031_13_gram21_left.bind (run row27031Orientation.signs 17 0x753175407340714073107143734173a0a34071a454a150a171a0a470a430a130a410)) = box27031_13_gram22_run0 := by decide +kernel

private theorem box27031_13_gram22_run : box27031_13_gram21_left.bind (run row27031Orientation.signs 17 0x753175407340714073107143734173a0a34071a454a150a171a0a470a430a130a410) = box27031_13_gram22_run0 :=
  box27031_13_gram22_run0_eq

def box27031_13_gram22 : Tree 12 := .close 17 0x753175407340714073107143734173a0a34071a454a150a171a0a470a430a130a410
private theorem box27031_13_gram22_checked : box27031_13_gram22.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram21_left = true :=
  Tree.checkToFrom_close_eq box27031_13_gram22_run (by decide +kernel)

private def box27031_13_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram21_right.bind (run row27031Orientation.signs 3 0xa430a130a410))).map Grid.toRows)
private def box27031_13_gram23_run0 : Option (Grid 12) := box27031_13_gram23_run0Rows.map Grid.ofRows
private theorem box27031_13_gram23_run0_eq : (box27031_13_gram21_right.bind (run row27031Orientation.signs 3 0xa430a130a410)) = box27031_13_gram23_run0 := by decide +kernel

private theorem box27031_13_gram23_run : box27031_13_gram21_right.bind (run row27031Orientation.signs 3 0xa430a130a410) = box27031_13_gram23_run0 :=
  box27031_13_gram23_run0_eq

private def box27031_13_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram23_run0 0 0 0 7 (50342003818983) false).map Grid.toRows)
private def box27031_13_gram23_left : Option (Grid 12) := box27031_13_gram23_leftRows.map Grid.ofRows
private theorem box27031_13_gram23_left_eq : splitChild? row27031Orientation.signs box27031_13_gram23_run0 0 0 0 7 (50342003818983) false = box27031_13_gram23_left := by decide +kernel

private def box27031_13_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram23_run0 0 0 0 7 (50342003818983) true).map Grid.toRows)
private def box27031_13_gram23_right : Option (Grid 12) := box27031_13_gram23_rightRows.map Grid.ofRows
private theorem box27031_13_gram23_right_eq : splitChild? row27031Orientation.signs box27031_13_gram23_run0 0 0 0 7 (50342003818983) true = box27031_13_gram23_right := by decide +kernel

private def box27031_13_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram23_left.bind (run row27031Orientation.signs 6 0x7130731073a471a473a0a470))).map Grid.toRows)
private def box27031_13_gram24_run0 : Option (Grid 12) := box27031_13_gram24_run0Rows.map Grid.ofRows
private theorem box27031_13_gram24_run0_eq : (box27031_13_gram23_left.bind (run row27031Orientation.signs 6 0x7130731073a471a473a0a470)) = box27031_13_gram24_run0 := by decide +kernel

private theorem box27031_13_gram24_run : box27031_13_gram23_left.bind (run row27031Orientation.signs 6 0x7130731073a471a473a0a470) = box27031_13_gram24_run0 :=
  box27031_13_gram24_run0_eq

def box27031_13_gram24 : Tree 12 := .close 6 0x7130731073a471a473a0a470
private theorem box27031_13_gram24_checked : box27031_13_gram24.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram23_left = true :=
  Tree.checkToFrom_close_eq box27031_13_gram24_run (by decide +kernel)

private def box27031_13_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram23_right.bind (run row27031Orientation.signs 7 0x71407130731073a471a473a0a470))).map Grid.toRows)
private def box27031_13_gram25_run0 : Option (Grid 12) := box27031_13_gram25_run0Rows.map Grid.ofRows
private theorem box27031_13_gram25_run0_eq : (box27031_13_gram23_right.bind (run row27031Orientation.signs 7 0x71407130731073a471a473a0a470)) = box27031_13_gram25_run0 := by decide +kernel

private theorem box27031_13_gram25_run : box27031_13_gram23_right.bind (run row27031Orientation.signs 7 0x71407130731073a471a473a0a470) = box27031_13_gram25_run0 :=
  box27031_13_gram25_run0_eq

def box27031_13_gram25 : Tree 12 := .close 7 0x71407130731073a471a473a0a470
private theorem box27031_13_gram25_checked : box27031_13_gram25.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram23_right = true :=
  Tree.checkToFrom_close_eq box27031_13_gram25_run (by decide +kernel)

def box27031_13_gram23 : Tree 12 := .split 3 0xa430a130a410 0 7 (50342003818983) box27031_13_gram24 box27031_13_gram25
private theorem box27031_13_gram23_checked : box27031_13_gram23.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram21_right = true :=
  Tree.checkToFrom_split_eq box27031_13_gram23_run box27031_13_gram23_left_eq box27031_13_gram23_right_eq box27031_13_gram24_checked box27031_13_gram25_checked

def box27031_13_gram21 : Tree 12 := .split 0 0x0 0 10 (-139105357933464) box27031_13_gram22 box27031_13_gram23
private theorem box27031_13_gram21_checked : box27031_13_gram21.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram7_right = true :=
  Tree.checkToFrom_split_eq box27031_13_gram21_run box27031_13_gram21_left_eq box27031_13_gram21_right_eq box27031_13_gram22_checked box27031_13_gram23_checked

def box27031_13_gram7 : Tree 12 := .split 0 0x0 4 7 (-163640562402262) box27031_13_gram8 box27031_13_gram21
private theorem box27031_13_gram7_checked : box27031_13_gram7.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram6_left = true :=
  Tree.checkToFrom_split_eq box27031_13_gram7_run box27031_13_gram7_left_eq box27031_13_gram7_right_eq box27031_13_gram8_checked box27031_13_gram21_checked

private theorem box27031_13_gram26_run : box27031_13_gram6_right.bind (run row27031Orientation.signs 0 0x0) = box27031_13_gram6_right :=
  run_from_zero row27031Orientation.signs 0 box27031_13_gram6_right

private def box27031_13_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram6_right 0 0 4 7 (-163640562402262) false).map Grid.toRows)
private def box27031_13_gram26_left : Option (Grid 12) := box27031_13_gram26_leftRows.map Grid.ofRows
private theorem box27031_13_gram26_left_eq : splitChild? row27031Orientation.signs box27031_13_gram6_right 0 0 4 7 (-163640562402262) false = box27031_13_gram26_left := by decide +kernel

private def box27031_13_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram6_right 0 0 4 7 (-163640562402262) true).map Grid.toRows)
private def box27031_13_gram26_right : Option (Grid 12) := box27031_13_gram26_rightRows.map Grid.ofRows
private theorem box27031_13_gram26_right_eq : splitChild? row27031Orientation.signs box27031_13_gram6_right 0 0 4 7 (-163640562402262) true = box27031_13_gram26_right := by decide +kernel

private def box27031_13_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram26_left.bind (run row27031Orientation.signs 2 0xa4977194))).map Grid.toRows)
private def box27031_13_gram27_run0 : Option (Grid 12) := box27031_13_gram27_run0Rows.map Grid.ofRows
private theorem box27031_13_gram27_run0_eq : (box27031_13_gram26_left.bind (run row27031Orientation.signs 2 0xa4977194)) = box27031_13_gram27_run0 := by decide +kernel

private theorem box27031_13_gram27_run : box27031_13_gram26_left.bind (run row27031Orientation.signs 2 0xa4977194) = box27031_13_gram27_run0 :=
  box27031_13_gram27_run0_eq

private def box27031_13_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram27_run0 0 0 0 10 (-139105357933464) false).map Grid.toRows)
private def box27031_13_gram27_left : Option (Grid 12) := box27031_13_gram27_leftRows.map Grid.ofRows
private theorem box27031_13_gram27_left_eq : splitChild? row27031Orientation.signs box27031_13_gram27_run0 0 0 0 10 (-139105357933464) false = box27031_13_gram27_left := by decide +kernel

private def box27031_13_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram27_run0 0 0 0 10 (-139105357933464) true).map Grid.toRows)
private def box27031_13_gram27_right : Option (Grid 12) := box27031_13_gram27_rightRows.map Grid.ofRows
private theorem box27031_13_gram27_right_eq : splitChild? row27031Orientation.signs box27031_13_gram27_run0 0 0 0 10 (-139105357933464) true = box27031_13_gram27_right := by decide +kernel

private def box27031_13_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram27_left.bind (run row27031Orientation.signs 2 0xa130a310))).map Grid.toRows)
private def box27031_13_gram28_run0 : Option (Grid 12) := box27031_13_gram28_run0Rows.map Grid.ofRows
private theorem box27031_13_gram28_run0_eq : (box27031_13_gram27_left.bind (run row27031Orientation.signs 2 0xa130a310)) = box27031_13_gram28_run0 := by decide +kernel

private theorem box27031_13_gram28_run : box27031_13_gram27_left.bind (run row27031Orientation.signs 2 0xa130a310) = box27031_13_gram28_run0 :=
  box27031_13_gram28_run0_eq

private def box27031_13_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram28_run0 0 0 0 7 (95661427252294) false).map Grid.toRows)
private def box27031_13_gram28_left : Option (Grid 12) := box27031_13_gram28_leftRows.map Grid.ofRows
private theorem box27031_13_gram28_left_eq : splitChild? row27031Orientation.signs box27031_13_gram28_run0 0 0 0 7 (95661427252294) false = box27031_13_gram28_left := by decide +kernel

private def box27031_13_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram28_run0 0 0 0 7 (95661427252294) true).map Grid.toRows)
private def box27031_13_gram28_right : Option (Grid 12) := box27031_13_gram28_rightRows.map Grid.ofRows
private theorem box27031_13_gram28_right_eq : splitChild? row27031Orientation.signs box27031_13_gram28_run0 0 0 0 7 (95661427252294) true = box27031_13_gram28_right := by decide +kernel

private theorem box27031_13_gram29_run : box27031_13_gram28_left.bind (run row27031Orientation.signs 0 0x0) = box27031_13_gram28_left :=
  run_from_zero row27031Orientation.signs 0 box27031_13_gram28_left

private def box27031_13_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram28_left 0 0 4 7 (-186300274118918) false).map Grid.toRows)
private def box27031_13_gram29_left : Option (Grid 12) := box27031_13_gram29_leftRows.map Grid.ofRows
private theorem box27031_13_gram29_left_eq : splitChild? row27031Orientation.signs box27031_13_gram28_left 0 0 4 7 (-186300274118918) false = box27031_13_gram29_left := by decide +kernel

private def box27031_13_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram28_left 0 0 4 7 (-186300274118918) true).map Grid.toRows)
private def box27031_13_gram29_right : Option (Grid 12) := box27031_13_gram29_rightRows.map Grid.ofRows
private theorem box27031_13_gram29_right_eq : splitChild? row27031Orientation.signs box27031_13_gram28_left 0 0 4 7 (-186300274118918) true = box27031_13_gram29_right := by decide +kernel

private def box27031_13_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram29_left.bind (run row27031Orientation.signs 11 0x30919341904191a790a7a9749174a4717140a4977194))).map Grid.toRows)
private def box27031_13_gram30_run0 : Option (Grid 12) := box27031_13_gram30_run0Rows.map Grid.ofRows
private theorem box27031_13_gram30_run0_eq : (box27031_13_gram29_left.bind (run row27031Orientation.signs 11 0x30919341904191a790a7a9749174a4717140a4977194)) = box27031_13_gram30_run0 := by decide +kernel

private theorem box27031_13_gram30_run : box27031_13_gram29_left.bind (run row27031Orientation.signs 11 0x30919341904191a790a7a9749174a4717140a4977194) = box27031_13_gram30_run0 :=
  box27031_13_gram30_run0_eq

def box27031_13_gram30 : Tree 12 := .close 11 0x30919341904191a790a7a9749174a4717140a4977194
private theorem box27031_13_gram30_checked : box27031_13_gram30.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram29_left = true :=
  Tree.checkToFrom_close_eq box27031_13_gram30_run (by decide +kernel)

private def box27031_13_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram29_right.bind (run row27031Orientation.signs 3 0xa471a4707140))).map Grid.toRows)
private def box27031_13_gram31_run0 : Option (Grid 12) := box27031_13_gram31_run0Rows.map Grid.ofRows
private theorem box27031_13_gram31_run0_eq : (box27031_13_gram29_right.bind (run row27031Orientation.signs 3 0xa471a4707140)) = box27031_13_gram31_run0 := by decide +kernel

private theorem box27031_13_gram31_run : box27031_13_gram29_right.bind (run row27031Orientation.signs 3 0xa471a4707140) = box27031_13_gram31_run0 :=
  box27031_13_gram31_run0_eq

def box27031_13_gram31 : Tree 12 := .close 3 0xa471a4707140
private theorem box27031_13_gram31_checked : box27031_13_gram31.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram29_right = true :=
  Tree.checkToFrom_close_eq box27031_13_gram31_run (by decide +kernel)

def box27031_13_gram29 : Tree 12 := .split 0 0x0 4 7 (-186300274118918) box27031_13_gram30 box27031_13_gram31
private theorem box27031_13_gram29_checked : box27031_13_gram29.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram28_left = true :=
  Tree.checkToFrom_split_eq box27031_13_gram29_run box27031_13_gram29_left_eq box27031_13_gram29_right_eq box27031_13_gram30_checked box27031_13_gram31_checked

private def box27031_13_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram28_right.bind (run row27031Orientation.signs 7 0xa1302130a32032a0a370a2707320))).map Grid.toRows)
private def box27031_13_gram32_run0 : Option (Grid 12) := box27031_13_gram32_run0Rows.map Grid.ofRows
private theorem box27031_13_gram32_run0_eq : (box27031_13_gram28_right.bind (run row27031Orientation.signs 7 0xa1302130a32032a0a370a2707320)) = box27031_13_gram32_run0 := by decide +kernel

private theorem box27031_13_gram32_run : box27031_13_gram28_right.bind (run row27031Orientation.signs 7 0xa1302130a32032a0a370a2707320) = box27031_13_gram32_run0 :=
  box27031_13_gram32_run0_eq

private def box27031_13_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram32_run0 0 0 4 7 (-186300274118918) false).map Grid.toRows)
private def box27031_13_gram32_left : Option (Grid 12) := box27031_13_gram32_leftRows.map Grid.ofRows
private theorem box27031_13_gram32_left_eq : splitChild? row27031Orientation.signs box27031_13_gram32_run0 0 0 4 7 (-186300274118918) false = box27031_13_gram32_left := by decide +kernel

private def box27031_13_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram32_run0 0 0 4 7 (-186300274118918) true).map Grid.toRows)
private def box27031_13_gram32_right : Option (Grid 12) := box27031_13_gram32_rightRows.map Grid.ofRows
private theorem box27031_13_gram32_right_eq : splitChild? row27031Orientation.signs box27031_13_gram32_run0 0 0 4 7 (-186300274118918) true = box27031_13_gram32_right := by decide +kernel

private def box27031_13_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram32_left.bind (run row27031Orientation.signs 14 0x709490439310907292a1a97193419031917490719341719491747140))).map Grid.toRows)
private def box27031_13_gram33_run0 : Option (Grid 12) := box27031_13_gram33_run0Rows.map Grid.ofRows
private theorem box27031_13_gram33_run0_eq : (box27031_13_gram32_left.bind (run row27031Orientation.signs 14 0x709490439310907292a1a97193419031917490719341719491747140)) = box27031_13_gram33_run0 := by decide +kernel

private theorem box27031_13_gram33_run : box27031_13_gram32_left.bind (run row27031Orientation.signs 14 0x709490439310907292a1a97193419031917490719341719491747140) = box27031_13_gram33_run0 :=
  box27031_13_gram33_run0_eq

def box27031_13_gram33 : Tree 12 := .close 14 0x709490439310907292a1a97193419031917490719341719491747140
private theorem box27031_13_gram33_checked : box27031_13_gram33.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram32_left = true :=
  Tree.checkToFrom_close_eq box27031_13_gram33_run (by decide +kernel)

private def box27031_13_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram32_right.bind (run row27031Orientation.signs 14 0x90439372907292a1a9719071934173a032a0a3707340917473417140))).map Grid.toRows)
private def box27031_13_gram34_run0 : Option (Grid 12) := box27031_13_gram34_run0Rows.map Grid.ofRows
private theorem box27031_13_gram34_run0_eq : (box27031_13_gram32_right.bind (run row27031Orientation.signs 14 0x90439372907292a1a9719071934173a032a0a3707340917473417140)) = box27031_13_gram34_run0 := by decide +kernel

private theorem box27031_13_gram34_run : box27031_13_gram32_right.bind (run row27031Orientation.signs 14 0x90439372907292a1a9719071934173a032a0a3707340917473417140) = box27031_13_gram34_run0 :=
  box27031_13_gram34_run0_eq

def box27031_13_gram34 : Tree 12 := .close 14 0x90439372907292a1a9719071934173a032a0a3707340917473417140
private theorem box27031_13_gram34_checked : box27031_13_gram34.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram32_right = true :=
  Tree.checkToFrom_close_eq box27031_13_gram34_run (by decide +kernel)

def box27031_13_gram32 : Tree 12 := .split 7 0xa1302130a32032a0a370a2707320 4 7 (-186300274118918) box27031_13_gram33 box27031_13_gram34
private theorem box27031_13_gram32_checked : box27031_13_gram32.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram28_right = true :=
  Tree.checkToFrom_split_eq box27031_13_gram32_run box27031_13_gram32_left_eq box27031_13_gram32_right_eq box27031_13_gram33_checked box27031_13_gram34_checked

def box27031_13_gram28 : Tree 12 := .split 2 0xa130a310 0 7 (95661427252294) box27031_13_gram29 box27031_13_gram32
private theorem box27031_13_gram28_checked : box27031_13_gram28.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram27_left = true :=
  Tree.checkToFrom_split_eq box27031_13_gram28_run box27031_13_gram28_left_eq box27031_13_gram28_right_eq box27031_13_gram29_checked box27031_13_gram32_checked

private def box27031_13_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram27_right.bind (run row27031Orientation.signs 1 0xa130))).map Grid.toRows)
private def box27031_13_gram35_run0 : Option (Grid 12) := box27031_13_gram35_run0Rows.map Grid.ofRows
private theorem box27031_13_gram35_run0_eq : (box27031_13_gram27_right.bind (run row27031Orientation.signs 1 0xa130)) = box27031_13_gram35_run0 := by decide +kernel

private theorem box27031_13_gram35_run : box27031_13_gram27_right.bind (run row27031Orientation.signs 1 0xa130) = box27031_13_gram35_run0 :=
  box27031_13_gram35_run0_eq

private def box27031_13_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram35_run0 0 0 0 7 (95661427252294) false).map Grid.toRows)
private def box27031_13_gram35_left : Option (Grid 12) := box27031_13_gram35_leftRows.map Grid.ofRows
private theorem box27031_13_gram35_left_eq : splitChild? row27031Orientation.signs box27031_13_gram35_run0 0 0 0 7 (95661427252294) false = box27031_13_gram35_left := by decide +kernel

private def box27031_13_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram35_run0 0 0 0 7 (95661427252294) true).map Grid.toRows)
private def box27031_13_gram35_right : Option (Grid 12) := box27031_13_gram35_rightRows.map Grid.ofRows
private theorem box27031_13_gram35_right_eq : splitChild? row27031Orientation.signs box27031_13_gram35_run0 0 0 0 7 (95661427252294) true = box27031_13_gram35_right := by decide +kernel

private def box27031_13_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram35_left.bind (run row27031Orientation.signs 1 0xa270))).map Grid.toRows)
private def box27031_13_gram36_run0 : Option (Grid 12) := box27031_13_gram36_run0Rows.map Grid.ofRows
private theorem box27031_13_gram36_run0_eq : (box27031_13_gram35_left.bind (run row27031Orientation.signs 1 0xa270)) = box27031_13_gram36_run0 := by decide +kernel

private theorem box27031_13_gram36_run : box27031_13_gram35_left.bind (run row27031Orientation.signs 1 0xa270) = box27031_13_gram36_run0 :=
  box27031_13_gram36_run0_eq

private def box27031_13_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram36_run0 0 0 4 7 (-186300274118918) false).map Grid.toRows)
private def box27031_13_gram36_left : Option (Grid 12) := box27031_13_gram36_leftRows.map Grid.ofRows
private theorem box27031_13_gram36_left_eq : splitChild? row27031Orientation.signs box27031_13_gram36_run0 0 0 4 7 (-186300274118918) false = box27031_13_gram36_left := by decide +kernel

private def box27031_13_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram36_run0 0 0 4 7 (-186300274118918) true).map Grid.toRows)
private def box27031_13_gram36_right : Option (Grid 12) := box27031_13_gram36_rightRows.map Grid.ofRows
private theorem box27031_13_gram36_right_eq : splitChild? row27031Orientation.signs box27031_13_gram36_run0 0 0 4 7 (-186300274118918) true = box27031_13_gram36_right := by decide +kernel

private def box27031_13_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram36_left.bind (run row27031Orientation.signs 16 0x907490729231903121309341904132a0a370734091747341a3407140a4977194))).map Grid.toRows)
private def box27031_13_gram37_run0 : Option (Grid 12) := box27031_13_gram37_run0Rows.map Grid.ofRows
private theorem box27031_13_gram37_run0_eq : (box27031_13_gram36_left.bind (run row27031Orientation.signs 16 0x907490729231903121309341904132a0a370734091747341a3407140a4977194)) = box27031_13_gram37_run0 := by decide +kernel

private theorem box27031_13_gram37_run : box27031_13_gram36_left.bind (run row27031Orientation.signs 16 0x907490729231903121309341904132a0a370734091747341a3407140a4977194) = box27031_13_gram37_run0 :=
  box27031_13_gram37_run0_eq

def box27031_13_gram37 : Tree 12 := .close 16 0x907490729231903121309341904132a0a370734091747341a3407140a4977194
private theorem box27031_13_gram37_checked : box27031_13_gram37.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram36_left = true :=
  Tree.checkToFrom_close_eq box27031_13_gram37_run (by decide +kernel)

private def box27031_13_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram36_right.bind (run row27031Orientation.signs 3 0xa471a4707140))).map Grid.toRows)
private def box27031_13_gram38_run0 : Option (Grid 12) := box27031_13_gram38_run0Rows.map Grid.ofRows
private theorem box27031_13_gram38_run0_eq : (box27031_13_gram36_right.bind (run row27031Orientation.signs 3 0xa471a4707140)) = box27031_13_gram38_run0 := by decide +kernel

private theorem box27031_13_gram38_run : box27031_13_gram36_right.bind (run row27031Orientation.signs 3 0xa471a4707140) = box27031_13_gram38_run0 :=
  box27031_13_gram38_run0_eq

def box27031_13_gram38 : Tree 12 := .close 3 0xa471a4707140
private theorem box27031_13_gram38_checked : box27031_13_gram38.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram36_right = true :=
  Tree.checkToFrom_close_eq box27031_13_gram38_run (by decide +kernel)

def box27031_13_gram36 : Tree 12 := .split 1 0xa270 4 7 (-186300274118918) box27031_13_gram37 box27031_13_gram38
private theorem box27031_13_gram36_checked : box27031_13_gram36.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram35_left = true :=
  Tree.checkToFrom_split_eq box27031_13_gram36_run box27031_13_gram36_left_eq box27031_13_gram36_right_eq box27031_13_gram37_checked box27031_13_gram38_checked

private def box27031_13_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram35_right.bind (run row27031Orientation.signs 5 0xa1302130a32032a0a270))).map Grid.toRows)
private def box27031_13_gram39_run0 : Option (Grid 12) := box27031_13_gram39_run0Rows.map Grid.ofRows
private theorem box27031_13_gram39_run0_eq : (box27031_13_gram35_right.bind (run row27031Orientation.signs 5 0xa1302130a32032a0a270)) = box27031_13_gram39_run0 := by decide +kernel

private theorem box27031_13_gram39_run : box27031_13_gram35_right.bind (run row27031Orientation.signs 5 0xa1302130a32032a0a270) = box27031_13_gram39_run0 :=
  box27031_13_gram39_run0_eq

private def box27031_13_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram39_run0 0 0 4 7 (-186300274118918) false).map Grid.toRows)
private def box27031_13_gram39_left : Option (Grid 12) := box27031_13_gram39_leftRows.map Grid.ofRows
private theorem box27031_13_gram39_left_eq : splitChild? row27031Orientation.signs box27031_13_gram39_run0 0 0 4 7 (-186300274118918) false = box27031_13_gram39_left := by decide +kernel

private def box27031_13_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram39_run0 0 0 4 7 (-186300274118918) true).map Grid.toRows)
private def box27031_13_gram39_right : Option (Grid 12) := box27031_13_gram39_rightRows.map Grid.ofRows
private theorem box27031_13_gram39_right_eq : splitChild? row27031Orientation.signs box27031_13_gram39_run0 0 0 4 7 (-186300274118918) true = box27031_13_gram39_right := by decide +kernel

private def box27031_13_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram39_left.bind (run row27031Orientation.signs 24 0x7094904390729231324093104297907292a1a9719341423190312130429791749071934132a0a340a497719491747140))).map Grid.toRows)
private def box27031_13_gram40_run0 : Option (Grid 12) := box27031_13_gram40_run0Rows.map Grid.ofRows
private theorem box27031_13_gram40_run0_eq : (box27031_13_gram39_left.bind (run row27031Orientation.signs 24 0x7094904390729231324093104297907292a1a9719341423190312130429791749071934132a0a340a497719491747140)) = box27031_13_gram40_run0 := by decide +kernel

private theorem box27031_13_gram40_run : box27031_13_gram39_left.bind (run row27031Orientation.signs 24 0x7094904390729231324093104297907292a1a9719341423190312130429791749071934132a0a340a497719491747140) = box27031_13_gram40_run0 :=
  box27031_13_gram40_run0_eq

def box27031_13_gram40 : Tree 12 := .close 24 0x7094904390729231324093104297907292a1a9719341423190312130429791749071934132a0a340a497719491747140
private theorem box27031_13_gram40_checked : box27031_13_gram40.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram39_left = true :=
  Tree.checkToFrom_close_eq box27031_13_gram40_run (by decide +kernel)

private def box27031_13_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram39_right.bind (run row27031Orientation.signs 8 0x70949074907292a1a971907191747140))).map Grid.toRows)
private def box27031_13_gram41_run0 : Option (Grid 12) := box27031_13_gram41_run0Rows.map Grid.ofRows
private theorem box27031_13_gram41_run0_eq : (box27031_13_gram39_right.bind (run row27031Orientation.signs 8 0x70949074907292a1a971907191747140)) = box27031_13_gram41_run0 := by decide +kernel

private theorem box27031_13_gram41_run : box27031_13_gram39_right.bind (run row27031Orientation.signs 8 0x70949074907292a1a971907191747140) = box27031_13_gram41_run0 :=
  box27031_13_gram41_run0_eq

def box27031_13_gram41 : Tree 12 := .close 8 0x70949074907292a1a971907191747140
private theorem box27031_13_gram41_checked : box27031_13_gram41.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram39_right = true :=
  Tree.checkToFrom_close_eq box27031_13_gram41_run (by decide +kernel)

def box27031_13_gram39 : Tree 12 := .split 5 0xa1302130a32032a0a270 4 7 (-186300274118918) box27031_13_gram40 box27031_13_gram41
private theorem box27031_13_gram39_checked : box27031_13_gram39.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram35_right = true :=
  Tree.checkToFrom_split_eq box27031_13_gram39_run box27031_13_gram39_left_eq box27031_13_gram39_right_eq box27031_13_gram40_checked box27031_13_gram41_checked

def box27031_13_gram35 : Tree 12 := .split 1 0xa130 0 7 (95661427252294) box27031_13_gram36 box27031_13_gram39
private theorem box27031_13_gram35_checked : box27031_13_gram35.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram27_right = true :=
  Tree.checkToFrom_split_eq box27031_13_gram35_run box27031_13_gram35_left_eq box27031_13_gram35_right_eq box27031_13_gram36_checked box27031_13_gram39_checked

def box27031_13_gram27 : Tree 12 := .split 2 0xa4977194 0 10 (-139105357933464) box27031_13_gram28 box27031_13_gram35
private theorem box27031_13_gram27_checked : box27031_13_gram27.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram26_left = true :=
  Tree.checkToFrom_split_eq box27031_13_gram27_run box27031_13_gram27_left_eq box27031_13_gram27_right_eq box27031_13_gram28_checked box27031_13_gram35_checked

private theorem box27031_13_gram42_run : box27031_13_gram26_right.bind (run row27031Orientation.signs 0 0x0) = box27031_13_gram26_right :=
  run_from_zero row27031Orientation.signs 0 box27031_13_gram26_right

private def box27031_13_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram26_right 0 0 0 10 (-139105357933464) false).map Grid.toRows)
private def box27031_13_gram42_left : Option (Grid 12) := box27031_13_gram42_leftRows.map Grid.ofRows
private theorem box27031_13_gram42_left_eq : splitChild? row27031Orientation.signs box27031_13_gram26_right 0 0 0 10 (-139105357933464) false = box27031_13_gram42_left := by decide +kernel

private def box27031_13_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram26_right 0 0 0 10 (-139105357933464) true).map Grid.toRows)
private def box27031_13_gram42_right : Option (Grid 12) := box27031_13_gram42_rightRows.map Grid.ofRows
private theorem box27031_13_gram42_right_eq : splitChild? row27031Orientation.signs box27031_13_gram26_right 0 0 0 10 (-139105357933464) true = box27031_13_gram42_right := by decide +kernel

private def box27031_13_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram42_left.bind (run row27031Orientation.signs 20 0x74204210214370424231324042a7423132a0a23042302130a34132a0a470a270a430a130a410a310))).map Grid.toRows)
private def box27031_13_gram43_run0 : Option (Grid 12) := box27031_13_gram43_run0Rows.map Grid.ofRows
private theorem box27031_13_gram43_run0_eq : (box27031_13_gram42_left.bind (run row27031Orientation.signs 20 0x74204210214370424231324042a7423132a0a23042302130a34132a0a470a270a430a130a410a310)) = box27031_13_gram43_run0 := by decide +kernel

private theorem box27031_13_gram43_run : box27031_13_gram42_left.bind (run row27031Orientation.signs 20 0x74204210214370424231324042a7423132a0a23042302130a34132a0a470a270a430a130a410a310) = box27031_13_gram43_run0 :=
  box27031_13_gram43_run0_eq

def box27031_13_gram43 : Tree 12 := .close 20 0x74204210214370424231324042a7423132a0a23042302130a34132a0a470a270a430a130a410a310
private theorem box27031_13_gram43_checked : box27031_13_gram43.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram42_left = true :=
  Tree.checkToFrom_close_eq box27031_13_gram43_run (by decide +kernel)

private def box27031_13_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram42_right.bind (run row27031Orientation.signs 7 0x213032a0a270a430a130a410a310))).map Grid.toRows)
private def box27031_13_gram44_run0 : Option (Grid 12) := box27031_13_gram44_run0Rows.map Grid.ofRows
private theorem box27031_13_gram44_run0_eq : (box27031_13_gram42_right.bind (run row27031Orientation.signs 7 0x213032a0a270a430a130a410a310)) = box27031_13_gram44_run0 := by decide +kernel

private theorem box27031_13_gram44_run : box27031_13_gram42_right.bind (run row27031Orientation.signs 7 0x213032a0a270a430a130a410a310) = box27031_13_gram44_run0 :=
  box27031_13_gram44_run0_eq

private def box27031_13_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram44_run0 0 0 0 7 (95661427252294) false).map Grid.toRows)
private def box27031_13_gram44_left : Option (Grid 12) := box27031_13_gram44_leftRows.map Grid.ofRows
private theorem box27031_13_gram44_left_eq : splitChild? row27031Orientation.signs box27031_13_gram44_run0 0 0 0 7 (95661427252294) false = box27031_13_gram44_left := by decide +kernel

private def box27031_13_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram44_run0 0 0 0 7 (95661427252294) true).map Grid.toRows)
private def box27031_13_gram44_right : Option (Grid 12) := box27031_13_gram44_rightRows.map Grid.ofRows
private theorem box27031_13_gram44_right_eq : splitChild? row27031Orientation.signs box27031_13_gram44_run0 0 0 0 7 (95661427252294) true = box27031_13_gram44_right := by decide +kernel

private def box27031_13_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram44_left.bind (run row27031Orientation.signs 8 0x7140712021a771a4a194a974a470a270))).map Grid.toRows)
private def box27031_13_gram45_run0 : Option (Grid 12) := box27031_13_gram45_run0Rows.map Grid.ofRows
private theorem box27031_13_gram45_run0_eq : (box27031_13_gram44_left.bind (run row27031Orientation.signs 8 0x7140712021a771a4a194a974a470a270)) = box27031_13_gram45_run0 := by decide +kernel

private theorem box27031_13_gram45_run : box27031_13_gram44_left.bind (run row27031Orientation.signs 8 0x7140712021a771a4a194a974a470a270) = box27031_13_gram45_run0 :=
  box27031_13_gram45_run0_eq

def box27031_13_gram45 : Tree 12 := .close 8 0x7140712021a771a4a194a974a470a270
private theorem box27031_13_gram45_checked : box27031_13_gram45.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram44_left = true :=
  Tree.checkToFrom_close_eq box27031_13_gram45_run (by decide +kernel)

private def box27031_13_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram44_right.bind (run row27031Orientation.signs 3 0xa430a320a270))).map Grid.toRows)
private def box27031_13_gram46_run0 : Option (Grid 12) := box27031_13_gram46_run0Rows.map Grid.ofRows
private theorem box27031_13_gram46_run0_eq : (box27031_13_gram44_right.bind (run row27031Orientation.signs 3 0xa430a320a270)) = box27031_13_gram46_run0 := by decide +kernel

private theorem box27031_13_gram46_run : box27031_13_gram44_right.bind (run row27031Orientation.signs 3 0xa430a320a270) = box27031_13_gram46_run0 :=
  box27031_13_gram46_run0_eq

private def box27031_13_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram46_run0 0 0 4 7 (-140980850685607) false).map Grid.toRows)
private def box27031_13_gram46_left : Option (Grid 12) := box27031_13_gram46_leftRows.map Grid.ofRows
private theorem box27031_13_gram46_left_eq : splitChild? row27031Orientation.signs box27031_13_gram46_run0 0 0 4 7 (-140980850685607) false = box27031_13_gram46_left := by decide +kernel

private def box27031_13_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram46_run0 0 0 4 7 (-140980850685607) true).map Grid.toRows)
private def box27031_13_gram46_right : Option (Grid 12) := box27031_13_gram46_rightRows.map Grid.ofRows
private theorem box27031_13_gram46_right_eq : splitChild? row27031Orientation.signs box27031_13_gram46_run0 0 0 4 7 (-140980850685607) true = box27031_13_gram46_right := by decide +kernel

private def box27031_13_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram46_left.bind (run row27031Orientation.signs 4 0xa074a47171407194))).map Grid.toRows)
private def box27031_13_gram47_run0 : Option (Grid 12) := box27031_13_gram47_run0Rows.map Grid.ofRows
private theorem box27031_13_gram47_run0_eq : (box27031_13_gram46_left.bind (run row27031Orientation.signs 4 0xa074a47171407194)) = box27031_13_gram47_run0 := by decide +kernel

private theorem box27031_13_gram47_run : box27031_13_gram46_left.bind (run row27031Orientation.signs 4 0xa074a47171407194) = box27031_13_gram47_run0 :=
  box27031_13_gram47_run0_eq

def box27031_13_gram47 : Tree 12 := .close 4 0xa074a47171407194
private theorem box27031_13_gram47_checked : box27031_13_gram47.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram46_left = true :=
  Tree.checkToFrom_close_eq box27031_13_gram47_run (by decide +kernel)

private def box27031_13_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram46_right.bind (run row27031Orientation.signs 2 0x74a0a470))).map Grid.toRows)
private def box27031_13_gram48_run0 : Option (Grid 12) := box27031_13_gram48_run0Rows.map Grid.ofRows
private theorem box27031_13_gram48_run0_eq : (box27031_13_gram46_right.bind (run row27031Orientation.signs 2 0x74a0a470)) = box27031_13_gram48_run0 := by decide +kernel

private theorem box27031_13_gram48_run : box27031_13_gram46_right.bind (run row27031Orientation.signs 2 0x74a0a470) = box27031_13_gram48_run0 :=
  box27031_13_gram48_run0_eq

def box27031_13_gram48 : Tree 12 := .close 2 0x74a0a470
private theorem box27031_13_gram48_checked : box27031_13_gram48.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram46_right = true :=
  Tree.checkToFrom_close_eq box27031_13_gram48_run (by decide +kernel)

def box27031_13_gram46 : Tree 12 := .split 3 0xa430a320a270 4 7 (-140980850685607) box27031_13_gram47 box27031_13_gram48
private theorem box27031_13_gram46_checked : box27031_13_gram46.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram44_right = true :=
  Tree.checkToFrom_split_eq box27031_13_gram46_run box27031_13_gram46_left_eq box27031_13_gram46_right_eq box27031_13_gram47_checked box27031_13_gram48_checked

def box27031_13_gram44 : Tree 12 := .split 7 0x213032a0a270a430a130a410a310 0 7 (95661427252294) box27031_13_gram45 box27031_13_gram46
private theorem box27031_13_gram44_checked : box27031_13_gram44.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram42_right = true :=
  Tree.checkToFrom_split_eq box27031_13_gram44_run box27031_13_gram44_left_eq box27031_13_gram44_right_eq box27031_13_gram45_checked box27031_13_gram46_checked

def box27031_13_gram42 : Tree 12 := .split 0 0x0 0 10 (-139105357933464) box27031_13_gram43 box27031_13_gram44
private theorem box27031_13_gram42_checked : box27031_13_gram42.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram26_right = true :=
  Tree.checkToFrom_split_eq box27031_13_gram42_run box27031_13_gram42_left_eq box27031_13_gram42_right_eq box27031_13_gram43_checked box27031_13_gram44_checked

def box27031_13_gram26 : Tree 12 := .split 0 0x0 4 7 (-163640562402262) box27031_13_gram27 box27031_13_gram42
private theorem box27031_13_gram26_checked : box27031_13_gram26.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram6_right = true :=
  Tree.checkToFrom_split_eq box27031_13_gram26_run box27031_13_gram26_left_eq box27031_13_gram26_right_eq box27031_13_gram27_checked box27031_13_gram42_checked

def box27031_13_gram6 : Tree 12 := .split 0 0x0 0 7 (73001715535639) box27031_13_gram7 box27031_13_gram26
private theorem box27031_13_gram6_checked : box27031_13_gram6.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram4_right = true :=
  Tree.checkToFrom_split_eq box27031_13_gram6_run box27031_13_gram6_left_eq box27031_13_gram6_right_eq box27031_13_gram7_checked box27031_13_gram26_checked

def box27031_13_gram4 : Tree 12 := .split 1 0x7194 0 10 (-162390233900834) box27031_13_gram5 box27031_13_gram6
private theorem box27031_13_gram4_checked : box27031_13_gram4.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram3_left = true :=
  Tree.checkToFrom_split_eq box27031_13_gram4_run box27031_13_gram4_left_eq box27031_13_gram4_right_eq box27031_13_gram5_checked box27031_13_gram6_checked

private theorem box27031_13_gram49_run : box27031_13_gram3_right.bind (run row27031Orientation.signs 0 0x0) = box27031_13_gram3_right :=
  run_from_zero row27031Orientation.signs 0 box27031_13_gram3_right

private def box27031_13_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram3_right 0 0 0 10 (-162390233900834) false).map Grid.toRows)
private def box27031_13_gram49_left : Option (Grid 12) := box27031_13_gram49_leftRows.map Grid.ofRows
private theorem box27031_13_gram49_left_eq : splitChild? row27031Orientation.signs box27031_13_gram3_right 0 0 0 10 (-162390233900834) false = box27031_13_gram49_left := by decide +kernel

private def box27031_13_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram3_right 0 0 0 10 (-162390233900834) true).map Grid.toRows)
private def box27031_13_gram49_right : Option (Grid 12) := box27031_13_gram49_rightRows.map Grid.ofRows
private theorem box27031_13_gram49_right_eq : splitChild? row27031Orientation.signs box27031_13_gram3_right 0 0 0 10 (-162390233900834) true = box27031_13_gram49_right := by decide +kernel

private def box27031_13_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram49_left.bind (run row27031Orientation.signs 16 0xa47274a1a471423142302130321042a721a771a4a43171a0a230a130a410a310))).map Grid.toRows)
private def box27031_13_gram50_run0 : Option (Grid 12) := box27031_13_gram50_run0Rows.map Grid.ofRows
private theorem box27031_13_gram50_run0_eq : (box27031_13_gram49_left.bind (run row27031Orientation.signs 16 0xa47274a1a471423142302130321042a721a771a4a43171a0a230a130a410a310)) = box27031_13_gram50_run0 := by decide +kernel

private theorem box27031_13_gram50_run : box27031_13_gram49_left.bind (run row27031Orientation.signs 16 0xa47274a1a471423142302130321042a721a771a4a43171a0a230a130a410a310) = box27031_13_gram50_run0 :=
  box27031_13_gram50_run0_eq

def box27031_13_gram50 : Tree 12 := .close 16 0xa47274a1a471423142302130321042a721a771a4a43171a0a230a130a410a310
private theorem box27031_13_gram50_checked : box27031_13_gram50.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram49_left = true :=
  Tree.checkToFrom_close_eq box27031_13_gram50_run (by decide +kernel)

private def box27031_13_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram49_right.bind (run row27031Orientation.signs 4 0x73a0a341a130a410))).map Grid.toRows)
private def box27031_13_gram51_run0 : Option (Grid 12) := box27031_13_gram51_run0Rows.map Grid.ofRows
private theorem box27031_13_gram51_run0_eq : (box27031_13_gram49_right.bind (run row27031Orientation.signs 4 0x73a0a341a130a410)) = box27031_13_gram51_run0 := by decide +kernel

private theorem box27031_13_gram51_run : box27031_13_gram49_right.bind (run row27031Orientation.signs 4 0x73a0a341a130a410) = box27031_13_gram51_run0 :=
  box27031_13_gram51_run0_eq

private def box27031_13_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram51_run0 0 0 4 7 (-73001715535640) false).map Grid.toRows)
private def box27031_13_gram51_left : Option (Grid 12) := box27031_13_gram51_leftRows.map Grid.ofRows
private theorem box27031_13_gram51_left_eq : splitChild? row27031Orientation.signs box27031_13_gram51_run0 0 0 4 7 (-73001715535640) false = box27031_13_gram51_left := by decide +kernel

private def box27031_13_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram51_run0 0 0 4 7 (-73001715535640) true).map Grid.toRows)
private def box27031_13_gram51_right : Option (Grid 12) := box27031_13_gram51_rightRows.map Grid.ofRows
private theorem box27031_13_gram51_right_eq : splitChild? row27031Orientation.signs box27031_13_gram51_run0 0 0 4 7 (-73001715535640) true = box27031_13_gram51_right := by decide +kernel

private theorem box27031_13_gram52_run : box27031_13_gram51_left.bind (run row27031Orientation.signs 0 0x0) = box27031_13_gram51_left :=
  run_from_zero row27031Orientation.signs 0 box27031_13_gram51_left

private def box27031_13_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram51_left 0 0 0 7 (73001715535639) false).map Grid.toRows)
private def box27031_13_gram52_left : Option (Grid 12) := box27031_13_gram52_leftRows.map Grid.ofRows
private theorem box27031_13_gram52_left_eq : splitChild? row27031Orientation.signs box27031_13_gram51_left 0 0 0 7 (73001715535639) false = box27031_13_gram52_left := by decide +kernel

private def box27031_13_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram51_left 0 0 0 7 (73001715535639) true).map Grid.toRows)
private def box27031_13_gram52_right : Option (Grid 12) := box27031_13_gram52_rightRows.map Grid.ofRows
private theorem box27031_13_gram52_right_eq : splitChild? row27031Orientation.signs box27031_13_gram51_left 0 0 0 7 (73001715535639) true = box27031_13_gram52_right := by decide +kernel

private def box27031_13_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram52_left.bind (run row27031Orientation.signs 7 0xa471714071307341a47071407120))).map Grid.toRows)
private def box27031_13_gram53_run0 : Option (Grid 12) := box27031_13_gram53_run0Rows.map Grid.ofRows
private theorem box27031_13_gram53_run0_eq : (box27031_13_gram52_left.bind (run row27031Orientation.signs 7 0xa471714071307341a47071407120)) = box27031_13_gram53_run0 := by decide +kernel

private theorem box27031_13_gram53_run : box27031_13_gram52_left.bind (run row27031Orientation.signs 7 0xa471714071307341a47071407120) = box27031_13_gram53_run0 :=
  box27031_13_gram53_run0_eq

def box27031_13_gram53 : Tree 12 := .close 7 0xa471714071307341a47071407120
private theorem box27031_13_gram53_checked : box27031_13_gram53.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram52_left = true :=
  Tree.checkToFrom_close_eq box27031_13_gram53_run (by decide +kernel)

private def box27031_13_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram52_right.bind (run row27031Orientation.signs 11 0x712021a7a1737143734073a0a340a470a27071407320))).map Grid.toRows)
private def box27031_13_gram54_run0 : Option (Grid 12) := box27031_13_gram54_run0Rows.map Grid.ofRows
private theorem box27031_13_gram54_run0_eq : (box27031_13_gram52_right.bind (run row27031Orientation.signs 11 0x712021a7a1737143734073a0a340a470a27071407320)) = box27031_13_gram54_run0 := by decide +kernel

private theorem box27031_13_gram54_run : box27031_13_gram52_right.bind (run row27031Orientation.signs 11 0x712021a7a1737143734073a0a340a470a27071407320) = box27031_13_gram54_run0 :=
  box27031_13_gram54_run0_eq

def box27031_13_gram54 : Tree 12 := .close 11 0x712021a7a1737143734073a0a340a470a27071407320
private theorem box27031_13_gram54_checked : box27031_13_gram54.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram52_right = true :=
  Tree.checkToFrom_close_eq box27031_13_gram54_run (by decide +kernel)

def box27031_13_gram52 : Tree 12 := .split 0 0x0 0 7 (73001715535639) box27031_13_gram53 box27031_13_gram54
private theorem box27031_13_gram52_checked : box27031_13_gram52.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram51_left = true :=
  Tree.checkToFrom_split_eq box27031_13_gram52_run box27031_13_gram52_left_eq box27031_13_gram52_right_eq box27031_13_gram53_checked box27031_13_gram54_checked

private def box27031_13_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram51_right.bind (run row27031Orientation.signs 10 0xa4717140713071a4a471734171307341a4707140))).map Grid.toRows)
private def box27031_13_gram55_run0 : Option (Grid 12) := box27031_13_gram55_run0Rows.map Grid.ofRows
private theorem box27031_13_gram55_run0_eq : (box27031_13_gram51_right.bind (run row27031Orientation.signs 10 0xa4717140713071a4a471734171307341a4707140)) = box27031_13_gram55_run0 := by decide +kernel

private theorem box27031_13_gram55_run : box27031_13_gram51_right.bind (run row27031Orientation.signs 10 0xa4717140713071a4a471734171307341a4707140) = box27031_13_gram55_run0 :=
  box27031_13_gram55_run0_eq

def box27031_13_gram55 : Tree 12 := .close 10 0xa4717140713071a4a471734171307341a4707140
private theorem box27031_13_gram55_checked : box27031_13_gram55.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram51_right = true :=
  Tree.checkToFrom_close_eq box27031_13_gram55_run (by decide +kernel)

def box27031_13_gram51 : Tree 12 := .split 4 0x73a0a341a130a410 4 7 (-73001715535640) box27031_13_gram52 box27031_13_gram55
private theorem box27031_13_gram51_checked : box27031_13_gram51.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram49_right = true :=
  Tree.checkToFrom_split_eq box27031_13_gram51_run box27031_13_gram51_left_eq box27031_13_gram51_right_eq box27031_13_gram52_checked box27031_13_gram55_checked

def box27031_13_gram49 : Tree 12 := .split 0 0x0 0 10 (-162390233900834) box27031_13_gram50 box27031_13_gram51
private theorem box27031_13_gram49_checked : box27031_13_gram49.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram3_right = true :=
  Tree.checkToFrom_split_eq box27031_13_gram49_run box27031_13_gram49_left_eq box27031_13_gram49_right_eq box27031_13_gram50_checked box27031_13_gram51_checked

def box27031_13_gram3 : Tree 12 := .split 1 0x7120 4 7 (-118321138968951) box27031_13_gram4 box27031_13_gram49
theorem box27031_13_gram3_checked : box27031_13_gram3.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram2_left = true :=
  Tree.checkToFrom_split_eq box27031_13_gram3_run box27031_13_gram3_left_eq box27031_13_gram3_right_eq box27031_13_gram4_checked box27031_13_gram49_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
