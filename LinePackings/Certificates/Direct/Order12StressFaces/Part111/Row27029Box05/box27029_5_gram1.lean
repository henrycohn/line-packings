module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part111.Row27029Box05.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part111.Row27029Box05.Bounds

/-! # Gram checks for row 27029 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27029_5_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_5_gram0_left.bind (run row27029Orientation.signs 2 0xa051a1b5))).map Grid.toRows)
private def box27029_5_gram1_run0 : Option (Grid 12) := box27029_5_gram1_run0Rows.map Grid.ofRows
private theorem box27029_5_gram1_run0_eq : (box27029_5_gram0_left.bind (run row27029Orientation.signs 2 0xa051a1b5)) = box27029_5_gram1_run0 := by decide +kernel

private theorem box27029_5_gram1_run : box27029_5_gram0_left.bind (run row27029Orientation.signs 2 0xa051a1b5) = box27029_5_gram1_run0 :=
  box27029_5_gram1_run0_eq

private def box27029_5_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_5_gram1_run0 0 0 3 11 (-100337879047749) false).map Grid.toRows)
private def box27029_5_gram1_left : Option (Grid 12) := box27029_5_gram1_leftRows.map Grid.ofRows
private theorem box27029_5_gram1_left_eq : splitChild? row27029Orientation.signs box27029_5_gram1_run0 0 0 3 11 (-100337879047749) false = box27029_5_gram1_left := by decide +kernel

private def box27029_5_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_5_gram1_run0 0 0 3 11 (-100337879047749) true).map Grid.toRows)
private def box27029_5_gram1_right : Option (Grid 12) := box27029_5_gram1_rightRows.map Grid.ofRows
private theorem box27029_5_gram1_right_eq : splitChild? row27029Orientation.signs box27029_5_gram1_run0 0 0 3 11 (-100337879047749) true = box27029_5_gram1_right := by decide +kernel

private def box27029_5_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_5_gram1_left.bind (run row27029Orientation.signs 4 0x73b8a3b5b483b753))).map Grid.toRows)
private def box27029_5_gram2_run0 : Option (Grid 12) := box27029_5_gram2_run0Rows.map Grid.ofRows
private theorem box27029_5_gram2_run0_eq : (box27029_5_gram1_left.bind (run row27029Orientation.signs 4 0x73b8a3b5b483b753)) = box27029_5_gram2_run0 := by decide +kernel

private theorem box27029_5_gram2_run : box27029_5_gram1_left.bind (run row27029Orientation.signs 4 0x73b8a3b5b483b753) = box27029_5_gram2_run0 :=
  box27029_5_gram2_run0_eq

private def box27029_5_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_5_gram2_run0 0 0 1 11 (71516570669218) false).map Grid.toRows)
private def box27029_5_gram2_left : Option (Grid 12) := box27029_5_gram2_leftRows.map Grid.ofRows
private theorem box27029_5_gram2_left_eq : splitChild? row27029Orientation.signs box27029_5_gram2_run0 0 0 1 11 (71516570669218) false = box27029_5_gram2_left := by decide +kernel

private def box27029_5_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_5_gram2_run0 0 0 1 11 (71516570669218) true).map Grid.toRows)
private def box27029_5_gram2_right : Option (Grid 12) := box27029_5_gram2_rightRows.map Grid.ofRows
private theorem box27029_5_gram2_right_eq : splitChild? row27029Orientation.signs box27029_5_gram2_run0 0 0 1 11 (71516570669218) true = box27029_5_gram2_right := by decide +kernel

private def box27029_5_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_5_gram2_left.bind (run row27029Orientation.signs 9 0xa041a431a031a3b8a1b771b5ba75b781b751))).map Grid.toRows)
private def box27029_5_gram3_run0 : Option (Grid 12) := box27029_5_gram3_run0Rows.map Grid.ofRows
private theorem box27029_5_gram3_run0_eq : (box27029_5_gram2_left.bind (run row27029Orientation.signs 9 0xa041a431a031a3b8a1b771b5ba75b781b751)) = box27029_5_gram3_run0 := by decide +kernel

private theorem box27029_5_gram3_run : box27029_5_gram2_left.bind (run row27029Orientation.signs 9 0xa041a431a031a3b8a1b771b5ba75b781b751) = box27029_5_gram3_run0 :=
  box27029_5_gram3_run0_eq

def box27029_5_gram3 : Tree 12 := .close 9 0xa041a431a031a3b8a1b771b5ba75b781b751
private theorem box27029_5_gram3_checked : box27029_5_gram3.checkToFrom row27029Orientation.signs (fun _ => false) box27029_5_gram2_left = true :=
  Tree.checkToFrom_close_eq box27029_5_gram3_run (by decide +kernel)

private theorem box27029_5_gram4_run : box27029_5_gram2_right.bind (run row27029Orientation.signs 0 0x0) = box27029_5_gram2_right :=
  run_from_zero row27029Orientation.signs 0 box27029_5_gram2_right

private def box27029_5_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_5_gram2_right 0 0 3 11 (-141015041452780) false).map Grid.toRows)
private def box27029_5_gram4_left : Option (Grid 12) := box27029_5_gram4_leftRows.map Grid.ofRows
private theorem box27029_5_gram4_left_eq : splitChild? row27029Orientation.signs box27029_5_gram2_right 0 0 3 11 (-141015041452780) false = box27029_5_gram4_left := by decide +kernel

private def box27029_5_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_5_gram2_right 0 0 3 11 (-141015041452780) true).map Grid.toRows)
private def box27029_5_gram4_right : Option (Grid 12) := box27029_5_gram4_rightRows.map Grid.ofRows
private theorem box27029_5_gram4_right_eq : splitChild? row27029Orientation.signs box27029_5_gram2_right 0 0 3 11 (-141015041452780) true = box27029_5_gram4_right := by decide +kernel

private def box27029_5_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_5_gram4_left.bind (run row27029Orientation.signs 1 0xb031))).map Grid.toRows)
private def box27029_5_gram5_run0 : Option (Grid 12) := box27029_5_gram5_run0Rows.map Grid.ofRows
private theorem box27029_5_gram5_run0_eq : (box27029_5_gram4_left.bind (run row27029Orientation.signs 1 0xb031)) = box27029_5_gram5_run0 := by decide +kernel

private theorem box27029_5_gram5_run : box27029_5_gram4_left.bind (run row27029Orientation.signs 1 0xb031) = box27029_5_gram5_run0 :=
  box27029_5_gram5_run0_eq

def box27029_5_gram5 : Tree 12 := .close 1 0xb031
private theorem box27029_5_gram5_checked : box27029_5_gram5.checkToFrom row27029Orientation.signs (fun _ => false) box27029_5_gram4_left = true :=
  Tree.checkToFrom_close_eq box27029_5_gram5_run (by decide +kernel)

private def box27029_5_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_5_gram4_right.bind (run row27029Orientation.signs 10 0xb041b4a07483a153a053b041a3b884b3b043b431))).map Grid.toRows)
private def box27029_5_gram6_run0 : Option (Grid 12) := box27029_5_gram6_run0Rows.map Grid.ofRows
private theorem box27029_5_gram6_run0_eq : (box27029_5_gram4_right.bind (run row27029Orientation.signs 10 0xb041b4a07483a153a053b041a3b884b3b043b431)) = box27029_5_gram6_run0 := by decide +kernel

private theorem box27029_5_gram6_run : box27029_5_gram4_right.bind (run row27029Orientation.signs 10 0xb041b4a07483a153a053b041a3b884b3b043b431) = box27029_5_gram6_run0 :=
  box27029_5_gram6_run0_eq

private def box27029_5_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_5_gram6_run0 0 0 1 11 (93931225321033) false).map Grid.toRows)
private def box27029_5_gram6_left : Option (Grid 12) := box27029_5_gram6_leftRows.map Grid.ofRows
private theorem box27029_5_gram6_left_eq : splitChild? row27029Orientation.signs box27029_5_gram6_run0 0 0 1 11 (93931225321033) false = box27029_5_gram6_left := by decide +kernel

private def box27029_5_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_5_gram6_run0 0 0 1 11 (93931225321033) true).map Grid.toRows)
private def box27029_5_gram6_right : Option (Grid 12) := box27029_5_gram6_rightRows.map Grid.ofRows
private theorem box27029_5_gram6_right_eq : splitChild? row27029Orientation.signs box27029_5_gram6_run0 0 0 1 11 (93931225321033) true = box27029_5_gram6_right := by decide +kernel

private def box27029_5_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_5_gram6_left.bind (run row27029Orientation.signs 19 0x54a774a5a4b354b1b4715471a3417431a4b0b4a0a3b873b8a1b871b5ba75a0b1b781b751b031))).map Grid.toRows)
private def box27029_5_gram7_run0 : Option (Grid 12) := box27029_5_gram7_run0Rows.map Grid.ofRows
private theorem box27029_5_gram7_run0_eq : (box27029_5_gram6_left.bind (run row27029Orientation.signs 19 0x54a774a5a4b354b1b4715471a3417431a4b0b4a0a3b873b8a1b871b5ba75a0b1b781b751b031)) = box27029_5_gram7_run0 := by decide +kernel

private theorem box27029_5_gram7_run : box27029_5_gram6_left.bind (run row27029Orientation.signs 19 0x54a774a5a4b354b1b4715471a3417431a4b0b4a0a3b873b8a1b871b5ba75a0b1b781b751b031) = box27029_5_gram7_run0 :=
  box27029_5_gram7_run0_eq

def box27029_5_gram7 : Tree 12 := .close 19 0x54a774a5a4b354b1b4715471a3417431a4b0b4a0a3b873b8a1b871b5ba75a0b1b781b751b031
private theorem box27029_5_gram7_checked : box27029_5_gram7.checkToFrom row27029Orientation.signs (fun _ => false) box27029_5_gram6_left = true :=
  Tree.checkToFrom_close_eq box27029_5_gram7_run (by decide +kernel)

private def box27029_5_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_5_gram6_right.bind (run row27029Orientation.signs 6 0xa143a341a4b0b041b431b031))).map Grid.toRows)
private def box27029_5_gram8_run0 : Option (Grid 12) := box27029_5_gram8_run0Rows.map Grid.ofRows
private theorem box27029_5_gram8_run0_eq : (box27029_5_gram6_right.bind (run row27029Orientation.signs 6 0xa143a341a4b0b041b431b031)) = box27029_5_gram8_run0 := by decide +kernel

private theorem box27029_5_gram8_run : box27029_5_gram6_right.bind (run row27029Orientation.signs 6 0xa143a341a4b0b041b431b031) = box27029_5_gram8_run0 :=
  box27029_5_gram8_run0_eq

def box27029_5_gram8 : Tree 12 := .close 6 0xa143a341a4b0b041b431b031
private theorem box27029_5_gram8_checked : box27029_5_gram8.checkToFrom row27029Orientation.signs (fun _ => false) box27029_5_gram6_right = true :=
  Tree.checkToFrom_close_eq box27029_5_gram8_run (by decide +kernel)

def box27029_5_gram6 : Tree 12 := .split 10 0xb041b4a07483a153a053b041a3b884b3b043b431 1 11 (93931225321033) box27029_5_gram7 box27029_5_gram8
private theorem box27029_5_gram6_checked : box27029_5_gram6.checkToFrom row27029Orientation.signs (fun _ => false) box27029_5_gram4_right = true :=
  Tree.checkToFrom_split_eq box27029_5_gram6_run box27029_5_gram6_left_eq box27029_5_gram6_right_eq box27029_5_gram7_checked box27029_5_gram8_checked

def box27029_5_gram4 : Tree 12 := .split 0 0x0 3 11 (-141015041452780) box27029_5_gram5 box27029_5_gram6
private theorem box27029_5_gram4_checked : box27029_5_gram4.checkToFrom row27029Orientation.signs (fun _ => false) box27029_5_gram2_right = true :=
  Tree.checkToFrom_split_eq box27029_5_gram4_run box27029_5_gram4_left_eq box27029_5_gram4_right_eq box27029_5_gram5_checked box27029_5_gram6_checked

def box27029_5_gram2 : Tree 12 := .split 4 0x73b8a3b5b483b753 1 11 (71516570669218) box27029_5_gram3 box27029_5_gram4
private theorem box27029_5_gram2_checked : box27029_5_gram2.checkToFrom row27029Orientation.signs (fun _ => false) box27029_5_gram1_left = true :=
  Tree.checkToFrom_split_eq box27029_5_gram2_run box27029_5_gram2_left_eq box27029_5_gram2_right_eq box27029_5_gram3_checked box27029_5_gram4_checked

private theorem box27029_5_gram9_run : box27029_5_gram1_right.bind (run row27029Orientation.signs 0 0x0) = box27029_5_gram1_right :=
  run_from_zero row27029Orientation.signs 0 box27029_5_gram1_right

private def box27029_5_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_5_gram1_right 0 0 1 11 (71516570669218) false).map Grid.toRows)
private def box27029_5_gram9_left : Option (Grid 12) := box27029_5_gram9_leftRows.map Grid.ofRows
private theorem box27029_5_gram9_left_eq : splitChild? row27029Orientation.signs box27029_5_gram1_right 0 0 1 11 (71516570669218) false = box27029_5_gram9_left := by decide +kernel

private def box27029_5_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_5_gram1_right 0 0 1 11 (71516570669218) true).map Grid.toRows)
private def box27029_5_gram9_right : Option (Grid 12) := box27029_5_gram9_rightRows.map Grid.ofRows
private theorem box27029_5_gram9_right_eq : splitChild? row27029Orientation.signs box27029_5_gram1_right 0 0 1 11 (71516570669218) true = box27029_5_gram9_right := by decide +kernel

private def box27029_5_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_5_gram9_left.bind (run row27029Orientation.signs 16 0xb081803180baa8b781b7b0a3a3b1a0b1b751b051a1b571b5ba75b175b781b751))).map Grid.toRows)
private def box27029_5_gram10_run0 : Option (Grid 12) := box27029_5_gram10_run0Rows.map Grid.ofRows
private theorem box27029_5_gram10_run0_eq : (box27029_5_gram9_left.bind (run row27029Orientation.signs 16 0xb081803180baa8b781b7b0a3a3b1a0b1b751b051a1b571b5ba75b175b781b751)) = box27029_5_gram10_run0 := by decide +kernel

private theorem box27029_5_gram10_run : box27029_5_gram9_left.bind (run row27029Orientation.signs 16 0xb081803180baa8b781b7b0a3a3b1a0b1b751b051a1b571b5ba75b175b781b751) = box27029_5_gram10_run0 :=
  box27029_5_gram10_run0_eq

def box27029_5_gram10 : Tree 12 := .close 16 0xb081803180baa8b781b7b0a3a3b1a0b1b751b051a1b571b5ba75b175b781b751
private theorem box27029_5_gram10_checked : box27029_5_gram10.checkToFrom row27029Orientation.signs (fun _ => false) box27029_5_gram9_left = true :=
  Tree.checkToFrom_close_eq box27029_5_gram10_run (by decide +kernel)

private def box27029_5_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_5_gram9_right.bind (run row27029Orientation.signs 1 0xb051))).map Grid.toRows)
private def box27029_5_gram11_run0 : Option (Grid 12) := box27029_5_gram11_run0Rows.map Grid.ofRows
private theorem box27029_5_gram11_run0_eq : (box27029_5_gram9_right.bind (run row27029Orientation.signs 1 0xb051)) = box27029_5_gram11_run0 := by decide +kernel

private theorem box27029_5_gram11_run : box27029_5_gram9_right.bind (run row27029Orientation.signs 1 0xb051) = box27029_5_gram11_run0 :=
  box27029_5_gram11_run0_eq

private def box27029_5_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_5_gram11_run0 0 0 3 11 (-59660716642718) false).map Grid.toRows)
private def box27029_5_gram11_left : Option (Grid 12) := box27029_5_gram11_leftRows.map Grid.ofRows
private theorem box27029_5_gram11_left_eq : splitChild? row27029Orientation.signs box27029_5_gram11_run0 0 0 3 11 (-59660716642718) false = box27029_5_gram11_left := by decide +kernel

private def box27029_5_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_5_gram11_run0 0 0 3 11 (-59660716642718) true).map Grid.toRows)
private def box27029_5_gram11_right : Option (Grid 12) := box27029_5_gram11_rightRows.map Grid.ofRows
private theorem box27029_5_gram11_right_eq : splitChild? row27029Orientation.signs box27029_5_gram11_run0 0 0 3 11 (-59660716642718) true = box27029_5_gram11_right := by decide +kernel

private def box27029_5_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_5_gram11_left.bind (run row27029Orientation.signs 2 0xa3b5b483))).map Grid.toRows)
private def box27029_5_gram12_run0 : Option (Grid 12) := box27029_5_gram12_run0Rows.map Grid.ofRows
private theorem box27029_5_gram12_run0_eq : (box27029_5_gram11_left.bind (run row27029Orientation.signs 2 0xa3b5b483)) = box27029_5_gram12_run0 := by decide +kernel

private theorem box27029_5_gram12_run : box27029_5_gram11_left.bind (run row27029Orientation.signs 2 0xa3b5b483) = box27029_5_gram12_run0 :=
  box27029_5_gram12_run0_eq

private def box27029_5_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_5_gram12_run0 0 0 1 11 (93931225321033) false).map Grid.toRows)
private def box27029_5_gram12_left : Option (Grid 12) := box27029_5_gram12_leftRows.map Grid.ofRows
private theorem box27029_5_gram12_left_eq : splitChild? row27029Orientation.signs box27029_5_gram12_run0 0 0 1 11 (93931225321033) false = box27029_5_gram12_left := by decide +kernel

private def box27029_5_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_5_gram12_run0 0 0 1 11 (93931225321033) true).map Grid.toRows)
private def box27029_5_gram12_right : Option (Grid 12) := box27029_5_gram12_rightRows.map Grid.ofRows
private theorem box27029_5_gram12_right_eq : splitChild? row27029Orientation.signs box27029_5_gram12_run0 0 0 1 11 (93931225321033) true = box27029_5_gram12_right := by decide +kernel

private def box27029_5_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_5_gram12_left.bind (run row27029Orientation.signs 32 0x31203295935495a3a34193415341a43154a0541091a595a491a450a3a143a04354a1a341a041a431a031a143a341a4315410a4b3a3415041b431b4a154a1a451a3b8ba75a175b75171b5b781))).map Grid.toRows)
private def box27029_5_gram13_run0 : Option (Grid 12) := box27029_5_gram13_run0Rows.map Grid.ofRows
private theorem box27029_5_gram13_run0_eq : (box27029_5_gram12_left.bind (run row27029Orientation.signs 32 0x31203295935495a3a34193415341a43154a0541091a595a491a450a3a143a04354a1a341a041a431a031a143a341a4315410a4b3a3415041b431b4a154a1a451a3b8ba75a175b75171b5b781)) = box27029_5_gram13_run0 := by decide +kernel

private def box27029_5_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_5_gram13_run0.bind (run row27029Orientation.signs 6 0x31203295935495a3a3419341))).map Grid.toRows)
private def box27029_5_gram13_run32 : Option (Grid 12) := box27029_5_gram13_run32Rows.map Grid.ofRows
private theorem box27029_5_gram13_run32_eq : (box27029_5_gram13_run0.bind (run row27029Orientation.signs 6 0x31203295935495a3a3419341)) = box27029_5_gram13_run32 := by decide +kernel

private theorem box27029_5_gram13_run : box27029_5_gram12_left.bind (run row27029Orientation.signs 38 0x31203295935495a3a34193415341a43154a0541091a595a491a450a3a143a04354a1a341a041a431a031a143a341a4315410a4b3a3415041b431b4a154a1a451a3b8ba75a175b75171b5b781) = box27029_5_gram13_run32 :=
  run_from_eq row27029Orientation.signs 32 6 0x31203295935495a3a34193415341a43154a0541091a595a491a450a3a143a04354a1a341a041a431a031a143a341a4315410a4b3a3415041b431b4a154a1a451a3b8ba75a175b75171b5b781 box27029_5_gram13_run0_eq (box27029_5_gram13_run32_eq)

def box27029_5_gram13 : Tree 12 := .close 38 0x31203295935495a3a34193415341a43154a0541091a595a491a450a3a143a04354a1a341a041a431a031a143a341a4315410a4b3a3415041b431b4a154a1a451a3b8ba75a175b75171b5b781
private theorem box27029_5_gram13_checked : box27029_5_gram13.checkToFrom row27029Orientation.signs (fun _ => false) box27029_5_gram12_left = true :=
  Tree.checkToFrom_close_eq box27029_5_gram13_run (by decide +kernel)

private def box27029_5_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_5_gram12_right.bind (run row27029Orientation.signs 1 0xb051))).map Grid.toRows)
private def box27029_5_gram14_run0 : Option (Grid 12) := box27029_5_gram14_run0Rows.map Grid.ofRows
private theorem box27029_5_gram14_run0_eq : (box27029_5_gram12_right.bind (run row27029Orientation.signs 1 0xb051)) = box27029_5_gram14_run0 := by decide +kernel

private theorem box27029_5_gram14_run : box27029_5_gram12_right.bind (run row27029Orientation.signs 1 0xb051) = box27029_5_gram14_run0 :=
  box27029_5_gram14_run0_eq

private def box27029_5_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_5_gram14_run0 0 0 3 11 (-79999297845234) false).map Grid.toRows)
private def box27029_5_gram14_left : Option (Grid 12) := box27029_5_gram14_leftRows.map Grid.ofRows
private theorem box27029_5_gram14_left_eq : splitChild? row27029Orientation.signs box27029_5_gram14_run0 0 0 3 11 (-79999297845234) false = box27029_5_gram14_left := by decide +kernel

private def box27029_5_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_5_gram14_run0 0 0 3 11 (-79999297845234) true).map Grid.toRows)
private def box27029_5_gram14_right : Option (Grid 12) := box27029_5_gram14_rightRows.map Grid.ofRows
private theorem box27029_5_gram14_right_eq : splitChild? row27029Orientation.signs box27029_5_gram14_run0 0 0 3 11 (-79999297845234) true = box27029_5_gram14_right := by decide +kernel

private def box27029_5_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_5_gram14_left.bind (run row27029Orientation.signs 18 0xb1a5ba43a143a341a4b3a341a4b884b3b4a0a0b1a051a153a05350b1a3b8b483b043b431))).map Grid.toRows)
private def box27029_5_gram15_run0 : Option (Grid 12) := box27029_5_gram15_run0Rows.map Grid.ofRows
private theorem box27029_5_gram15_run0_eq : (box27029_5_gram14_left.bind (run row27029Orientation.signs 18 0xb1a5ba43a143a341a4b3a341a4b884b3b4a0a0b1a051a153a05350b1a3b8b483b043b431)) = box27029_5_gram15_run0 := by decide +kernel

private theorem box27029_5_gram15_run : box27029_5_gram14_left.bind (run row27029Orientation.signs 18 0xb1a5ba43a143a341a4b3a341a4b884b3b4a0a0b1a051a153a05350b1a3b8b483b043b431) = box27029_5_gram15_run0 :=
  box27029_5_gram15_run0_eq

def box27029_5_gram15 : Tree 12 := .close 18 0xb1a5ba43a143a341a4b3a341a4b884b3b4a0a0b1a051a153a05350b1a3b8b483b043b431
private theorem box27029_5_gram15_checked : box27029_5_gram15.checkToFrom row27029Orientation.signs (fun _ => false) box27029_5_gram14_left = true :=
  Tree.checkToFrom_close_eq box27029_5_gram15_run (by decide +kernel)

private def box27029_5_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_5_gram14_right.bind (run row27029Orientation.signs 1 0xa3b8))).map Grid.toRows)
private def box27029_5_gram16_run0 : Option (Grid 12) := box27029_5_gram16_run0Rows.map Grid.ofRows
private theorem box27029_5_gram16_run0_eq : (box27029_5_gram14_right.bind (run row27029Orientation.signs 1 0xa3b8)) = box27029_5_gram16_run0 := by decide +kernel

private theorem box27029_5_gram16_run : box27029_5_gram14_right.bind (run row27029Orientation.signs 1 0xa3b8) = box27029_5_gram16_run0 :=
  box27029_5_gram16_run0_eq

private def box27029_5_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_5_gram16_run0 0 0 1 11 (105138552646941) false).map Grid.toRows)
private def box27029_5_gram16_left : Option (Grid 12) := box27029_5_gram16_leftRows.map Grid.ofRows
private theorem box27029_5_gram16_left_eq : splitChild? row27029Orientation.signs box27029_5_gram16_run0 0 0 1 11 (105138552646941) false = box27029_5_gram16_left := by decide +kernel

private def box27029_5_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_5_gram16_run0 0 0 1 11 (105138552646941) true).map Grid.toRows)
private def box27029_5_gram16_right : Option (Grid 12) := box27029_5_gram16_rightRows.map Grid.ofRows
private theorem box27029_5_gram16_right_eq : splitChild? row27029Orientation.signs box27029_5_gram16_run0 0 0 1 11 (105138552646941) true = box27029_5_gram16_right := by decide +kernel

private def box27029_5_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_5_gram16_left.bind (run row27029Orientation.signs 32 0x92b6b9a392539352b281827121303295ba7593a4a4b395a3b7539253321073a5a3b493b495a4a4b3a341b431a4802150b4105410a1b8ba7584b381b3a05353b1a0b180b150b1b781b751b431b031))).map Grid.toRows)
private def box27029_5_gram17_run0 : Option (Grid 12) := box27029_5_gram17_run0Rows.map Grid.ofRows
private theorem box27029_5_gram17_run0_eq : (box27029_5_gram16_left.bind (run row27029Orientation.signs 32 0x92b6b9a392539352b281827121303295ba7593a4a4b395a3b7539253321073a5a3b493b495a4a4b3a341b431a4802150b4105410a1b8ba7584b381b3a05353b1a0b180b150b1b781b751b431b031)) = box27029_5_gram17_run0 := by decide +kernel

private def box27029_5_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_5_gram17_run0.bind (run row27029Orientation.signs 7 0x92b6b9a392539352b28182712130))).map Grid.toRows)
private def box27029_5_gram17_run32 : Option (Grid 12) := box27029_5_gram17_run32Rows.map Grid.ofRows
private theorem box27029_5_gram17_run32_eq : (box27029_5_gram17_run0.bind (run row27029Orientation.signs 7 0x92b6b9a392539352b28182712130)) = box27029_5_gram17_run32 := by decide +kernel

private theorem box27029_5_gram17_run : box27029_5_gram16_left.bind (run row27029Orientation.signs 39 0x92b6b9a392539352b281827121303295ba7593a4a4b395a3b7539253321073a5a3b493b495a4a4b3a341b431a4802150b4105410a1b8ba7584b381b3a05353b1a0b180b150b1b781b751b431b031) = box27029_5_gram17_run32 :=
  run_from_eq row27029Orientation.signs 32 7 0x92b6b9a392539352b281827121303295ba7593a4a4b395a3b7539253321073a5a3b493b495a4a4b3a341b431a4802150b4105410a1b8ba7584b381b3a05353b1a0b180b150b1b781b751b431b031 box27029_5_gram17_run0_eq (box27029_5_gram17_run32_eq)

def box27029_5_gram17 : Tree 12 := .close 39 0x92b6b9a392539352b281827121303295ba7593a4a4b395a3b7539253321073a5a3b493b495a4a4b3a341b431a4802150b4105410a1b8ba7584b381b3a05353b1a0b180b150b1b781b751b431b031
private theorem box27029_5_gram17_checked : box27029_5_gram17.checkToFrom row27029Orientation.signs (fun _ => false) box27029_5_gram16_left = true :=
  Tree.checkToFrom_close_eq box27029_5_gram17_run (by decide +kernel)

private def box27029_5_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_5_gram16_right.bind (run row27029Orientation.signs 13 0xb1a5ba43a143a3b4a341a4b884b3b431b410b05353b150b1b031))).map Grid.toRows)
private def box27029_5_gram18_run0 : Option (Grid 12) := box27029_5_gram18_run0Rows.map Grid.ofRows
private theorem box27029_5_gram18_run0_eq : (box27029_5_gram16_right.bind (run row27029Orientation.signs 13 0xb1a5ba43a143a3b4a341a4b884b3b431b410b05353b150b1b031)) = box27029_5_gram18_run0 := by decide +kernel

private theorem box27029_5_gram18_run : box27029_5_gram16_right.bind (run row27029Orientation.signs 13 0xb1a5ba43a143a3b4a341a4b884b3b431b410b05353b150b1b031) = box27029_5_gram18_run0 :=
  box27029_5_gram18_run0_eq

def box27029_5_gram18 : Tree 12 := .close 13 0xb1a5ba43a143a3b4a341a4b884b3b431b410b05353b150b1b031
private theorem box27029_5_gram18_checked : box27029_5_gram18.checkToFrom row27029Orientation.signs (fun _ => false) box27029_5_gram16_right = true :=
  Tree.checkToFrom_close_eq box27029_5_gram18_run (by decide +kernel)

def box27029_5_gram16 : Tree 12 := .split 1 0xa3b8 1 11 (105138552646941) box27029_5_gram17 box27029_5_gram18
private theorem box27029_5_gram16_checked : box27029_5_gram16.checkToFrom row27029Orientation.signs (fun _ => false) box27029_5_gram14_right = true :=
  Tree.checkToFrom_split_eq box27029_5_gram16_run box27029_5_gram16_left_eq box27029_5_gram16_right_eq box27029_5_gram17_checked box27029_5_gram18_checked

def box27029_5_gram14 : Tree 12 := .split 1 0xb051 3 11 (-79999297845234) box27029_5_gram15 box27029_5_gram16
private theorem box27029_5_gram14_checked : box27029_5_gram14.checkToFrom row27029Orientation.signs (fun _ => false) box27029_5_gram12_right = true :=
  Tree.checkToFrom_split_eq box27029_5_gram14_run box27029_5_gram14_left_eq box27029_5_gram14_right_eq box27029_5_gram15_checked box27029_5_gram16_checked

def box27029_5_gram12 : Tree 12 := .split 2 0xa3b5b483 1 11 (93931225321033) box27029_5_gram13 box27029_5_gram14
private theorem box27029_5_gram12_checked : box27029_5_gram12.checkToFrom row27029Orientation.signs (fun _ => false) box27029_5_gram11_left = true :=
  Tree.checkToFrom_split_eq box27029_5_gram12_run box27029_5_gram12_left_eq box27029_5_gram12_right_eq box27029_5_gram13_checked box27029_5_gram14_checked

private theorem box27029_5_gram19_run : box27029_5_gram11_right.bind (run row27029Orientation.signs 0 0x0) = box27029_5_gram11_right :=
  run_from_zero row27029Orientation.signs 0 box27029_5_gram11_right

private def box27029_5_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_5_gram11_right 0 0 1 11 (93931225321033) false).map Grid.toRows)
private def box27029_5_gram19_left : Option (Grid 12) := box27029_5_gram19_leftRows.map Grid.ofRows
private theorem box27029_5_gram19_left_eq : splitChild? row27029Orientation.signs box27029_5_gram11_right 0 0 1 11 (93931225321033) false = box27029_5_gram19_left := by decide +kernel

private def box27029_5_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_5_gram11_right 0 0 1 11 (93931225321033) true).map Grid.toRows)
private def box27029_5_gram19_right : Option (Grid 12) := box27029_5_gram19_rightRows.map Grid.ofRows
private theorem box27029_5_gram19_right_eq : splitChild? row27029Orientation.signs box27029_5_gram11_right 0 0 1 11 (93931225321033) true = box27029_5_gram19_right := by decide +kernel

private def box27029_5_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_5_gram19_left.bind (run row27029Orientation.signs 28 0x64a9a45121305410321032b1502121b04210b2a7ba75a17593b4b751b051b431502121b0b210a3b8b2a771b550b1b781b751b451b051b031))).map Grid.toRows)
private def box27029_5_gram20_run0 : Option (Grid 12) := box27029_5_gram20_run0Rows.map Grid.ofRows
private theorem box27029_5_gram20_run0_eq : (box27029_5_gram19_left.bind (run row27029Orientation.signs 28 0x64a9a45121305410321032b1502121b04210b2a7ba75a17593b4b751b051b431502121b0b210a3b8b2a771b550b1b781b751b451b051b031)) = box27029_5_gram20_run0 := by decide +kernel

private theorem box27029_5_gram20_run : box27029_5_gram19_left.bind (run row27029Orientation.signs 28 0x64a9a45121305410321032b1502121b04210b2a7ba75a17593b4b751b051b431502121b0b210a3b8b2a771b550b1b781b751b451b051b031) = box27029_5_gram20_run0 :=
  box27029_5_gram20_run0_eq

private def box27029_5_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_5_gram20_run0 0 0 3 11 (-39322135440202) false).map Grid.toRows)
private def box27029_5_gram20_left : Option (Grid 12) := box27029_5_gram20_leftRows.map Grid.ofRows
private theorem box27029_5_gram20_left_eq : splitChild? row27029Orientation.signs box27029_5_gram20_run0 0 0 3 11 (-39322135440202) false = box27029_5_gram20_left := by decide +kernel

private def box27029_5_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_5_gram20_run0 0 0 3 11 (-39322135440202) true).map Grid.toRows)
private def box27029_5_gram20_right : Option (Grid 12) := box27029_5_gram20_rightRows.map Grid.ofRows
private theorem box27029_5_gram20_right_eq : splitChild? row27029Orientation.signs box27029_5_gram20_run0 0 0 3 11 (-39322135440202) true = box27029_5_gram20_right := by decide +kernel

private def box27029_5_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_5_gram20_left.bind (run row27029Orientation.signs 13 0xb2969254b9a395a395baa3b892b642b693b44253b943a3b1b431))).map Grid.toRows)
private def box27029_5_gram21_run0 : Option (Grid 12) := box27029_5_gram21_run0Rows.map Grid.ofRows
private theorem box27029_5_gram21_run0_eq : (box27029_5_gram20_left.bind (run row27029Orientation.signs 13 0xb2969254b9a395a395baa3b892b642b693b44253b943a3b1b431)) = box27029_5_gram21_run0 := by decide +kernel

private theorem box27029_5_gram21_run : box27029_5_gram20_left.bind (run row27029Orientation.signs 13 0xb2969254b9a395a395baa3b892b642b693b44253b943a3b1b431) = box27029_5_gram21_run0 :=
  box27029_5_gram21_run0_eq

def box27029_5_gram21 : Tree 12 := .close 13 0xb2969254b9a395a395baa3b892b642b693b44253b943a3b1b431
private theorem box27029_5_gram21_checked : box27029_5_gram21.checkToFrom row27029Orientation.signs (fun _ => false) box27029_5_gram20_left = true :=
  Tree.checkToFrom_close_eq box27029_5_gram21_run (by decide +kernel)

private def box27029_5_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_5_gram20_right.bind (run row27029Orientation.signs 9 0x3240321042b621b3425332b1b431b2313210))).map Grid.toRows)
private def box27029_5_gram22_run0 : Option (Grid 12) := box27029_5_gram22_run0Rows.map Grid.ofRows
private theorem box27029_5_gram22_run0_eq : (box27029_5_gram20_right.bind (run row27029Orientation.signs 9 0x3240321042b621b3425332b1b431b2313210)) = box27029_5_gram22_run0 := by decide +kernel

private theorem box27029_5_gram22_run : box27029_5_gram20_right.bind (run row27029Orientation.signs 9 0x3240321042b621b3425332b1b431b2313210) = box27029_5_gram22_run0 :=
  box27029_5_gram22_run0_eq

def box27029_5_gram22 : Tree 12 := .close 9 0x3240321042b621b3425332b1b431b2313210
private theorem box27029_5_gram22_checked : box27029_5_gram22.checkToFrom row27029Orientation.signs (fun _ => false) box27029_5_gram20_right = true :=
  Tree.checkToFrom_close_eq box27029_5_gram22_run (by decide +kernel)

def box27029_5_gram20 : Tree 12 := .split 28 0x64a9a45121305410321032b1502121b04210b2a7ba75a17593b4b751b051b431502121b0b210a3b8b2a771b550b1b781b751b451b051b031 3 11 (-39322135440202) box27029_5_gram21 box27029_5_gram22
private theorem box27029_5_gram20_checked : box27029_5_gram20.checkToFrom row27029Orientation.signs (fun _ => false) box27029_5_gram19_left = true :=
  Tree.checkToFrom_split_eq box27029_5_gram20_run box27029_5_gram20_left_eq box27029_5_gram20_right_eq box27029_5_gram21_checked box27029_5_gram22_checked

private def box27029_5_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_5_gram19_right.bind (run row27029Orientation.signs 4 0xb430b03161b5b051))).map Grid.toRows)
private def box27029_5_gram23_run0 : Option (Grid 12) := box27029_5_gram23_run0Rows.map Grid.ofRows
private theorem box27029_5_gram23_run0_eq : (box27029_5_gram19_right.bind (run row27029Orientation.signs 4 0xb430b03161b5b051)) = box27029_5_gram23_run0 := by decide +kernel

private theorem box27029_5_gram23_run : box27029_5_gram19_right.bind (run row27029Orientation.signs 4 0xb430b03161b5b051) = box27029_5_gram23_run0 :=
  box27029_5_gram23_run0_eq

private def box27029_5_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_5_gram23_run0 0 0 3 11 (-39322135440202) false).map Grid.toRows)
private def box27029_5_gram23_left : Option (Grid 12) := box27029_5_gram23_leftRows.map Grid.ofRows
private theorem box27029_5_gram23_left_eq : splitChild? row27029Orientation.signs box27029_5_gram23_run0 0 0 3 11 (-39322135440202) false = box27029_5_gram23_left := by decide +kernel

private def box27029_5_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_5_gram23_run0 0 0 3 11 (-39322135440202) true).map Grid.toRows)
private def box27029_5_gram23_right : Option (Grid 12) := box27029_5_gram23_rightRows.map Grid.ofRows
private theorem box27029_5_gram23_right_eq : splitChild? row27029Orientation.signs box27029_5_gram23_run0 0 0 3 11 (-39322135440202) true = box27029_5_gram23_right := by decide +kernel

private def box27029_5_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_5_gram23_left.bind (run row27029Orientation.signs 26 0x8271218082712180827121808271218082712180827121808271218071b542838043b781827121b0a3b584b381b3b253b431b031))).map Grid.toRows)
private def box27029_5_gram24_run0 : Option (Grid 12) := box27029_5_gram24_run0Rows.map Grid.ofRows
private theorem box27029_5_gram24_run0_eq : (box27029_5_gram23_left.bind (run row27029Orientation.signs 26 0x8271218082712180827121808271218082712180827121808271218071b542838043b781827121b0a3b584b381b3b253b431b031)) = box27029_5_gram24_run0 := by decide +kernel

private theorem box27029_5_gram24_run : box27029_5_gram23_left.bind (run row27029Orientation.signs 26 0x8271218082712180827121808271218082712180827121808271218071b542838043b781827121b0a3b584b381b3b253b431b031) = box27029_5_gram24_run0 :=
  box27029_5_gram24_run0_eq

private def box27029_5_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_5_gram24_run0 0 0 1 11 (105138552646941) false).map Grid.toRows)
private def box27029_5_gram24_left : Option (Grid 12) := box27029_5_gram24_leftRows.map Grid.ofRows
private theorem box27029_5_gram24_left_eq : splitChild? row27029Orientation.signs box27029_5_gram24_run0 0 0 1 11 (105138552646941) false = box27029_5_gram24_left := by decide +kernel

private def box27029_5_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_5_gram24_run0 0 0 1 11 (105138552646941) true).map Grid.toRows)
private def box27029_5_gram24_right : Option (Grid 12) := box27029_5_gram24_rightRows.map Grid.ofRows
private theorem box27029_5_gram24_right_eq : splitChild? row27029Orientation.signs box27029_5_gram24_run0 0 0 1 11 (105138552646941) true = box27029_5_gram24_right := by decide +kernel

private def box27029_5_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_5_gram24_left.bind (run row27029Orientation.signs 29 0x32808240324042a992b6b9a3ba53a25392538043a3b1a34142312180b2103210a4b8a3b8a1b8a3b773b593b484b381b373b153b1b781b431b031))).map Grid.toRows)
private def box27029_5_gram25_run0 : Option (Grid 12) := box27029_5_gram25_run0Rows.map Grid.ofRows
private theorem box27029_5_gram25_run0_eq : (box27029_5_gram24_left.bind (run row27029Orientation.signs 29 0x32808240324042a992b6b9a3ba53a25392538043a3b1a34142312180b2103210a4b8a3b8a1b8a3b773b593b484b381b373b153b1b781b431b031)) = box27029_5_gram25_run0 := by decide +kernel

private theorem box27029_5_gram25_run : box27029_5_gram24_left.bind (run row27029Orientation.signs 29 0x32808240324042a992b6b9a3ba53a25392538043a3b1a34142312180b2103210a4b8a3b8a1b8a3b773b593b484b381b373b153b1b781b431b031) = box27029_5_gram25_run0 :=
  box27029_5_gram25_run0_eq

def box27029_5_gram25 : Tree 12 := .close 29 0x32808240324042a992b6b9a3ba53a25392538043a3b1a34142312180b2103210a4b8a3b8a1b8a3b773b593b484b381b373b153b1b781b431b031
private theorem box27029_5_gram25_checked : box27029_5_gram25.checkToFrom row27029Orientation.signs (fun _ => false) box27029_5_gram24_left = true :=
  Tree.checkToFrom_close_eq box27029_5_gram25_run (by decide +kernel)

private def box27029_5_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_5_gram24_right.bind (run row27029Orientation.signs 32 0x529495a3423154212140321095ba42a992b6b9a3ba53b253a253925342312140321095baa3b8a3b742b673b5ba75a3b4a394b253b781423121805410321064a9a4b871b5ba7593b484b381b353b150b1b7818271b431b0312180))).map Grid.toRows)
private def box27029_5_gram26_run0 : Option (Grid 12) := box27029_5_gram26_run0Rows.map Grid.ofRows
private theorem box27029_5_gram26_run0_eq : (box27029_5_gram24_right.bind (run row27029Orientation.signs 32 0x529495a3423154212140321095ba42a992b6b9a3ba53b253a253925342312140321095baa3b8a3b742b673b5ba75a3b4a394b253b781423121805410321064a9a4b871b5ba7593b484b381b353b150b1b7818271b431b0312180)) = box27029_5_gram26_run0 := by decide +kernel

private def box27029_5_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_5_gram26_run0.bind (run row27029Orientation.signs 13 0x529495a3423154212140321095ba42a992b6b9a3ba53b253a253))).map Grid.toRows)
private def box27029_5_gram26_run32 : Option (Grid 12) := box27029_5_gram26_run32Rows.map Grid.ofRows
private theorem box27029_5_gram26_run32_eq : (box27029_5_gram26_run0.bind (run row27029Orientation.signs 13 0x529495a3423154212140321095ba42a992b6b9a3ba53b253a253)) = box27029_5_gram26_run32 := by decide +kernel

private theorem box27029_5_gram26_run : box27029_5_gram24_right.bind (run row27029Orientation.signs 45 0x529495a3423154212140321095ba42a992b6b9a3ba53b253a253925342312140321095baa3b8a3b742b673b5ba75a3b4a394b253b781423121805410321064a9a4b871b5ba7593b484b381b353b150b1b7818271b431b0312180) = box27029_5_gram26_run32 :=
  run_from_eq row27029Orientation.signs 32 13 0x529495a3423154212140321095ba42a992b6b9a3ba53b253a253925342312140321095baa3b8a3b742b673b5ba75a3b4a394b253b781423121805410321064a9a4b871b5ba7593b484b381b353b150b1b7818271b431b0312180 box27029_5_gram26_run0_eq (box27029_5_gram26_run32_eq)

def box27029_5_gram26 : Tree 12 := .close 45 0x529495a3423154212140321095ba42a992b6b9a3ba53b253a253925342312140321095baa3b8a3b742b673b5ba75a3b4a394b253b781423121805410321064a9a4b871b5ba7593b484b381b353b150b1b7818271b431b0312180
private theorem box27029_5_gram26_checked : box27029_5_gram26.checkToFrom row27029Orientation.signs (fun _ => false) box27029_5_gram24_right = true :=
  Tree.checkToFrom_close_eq box27029_5_gram26_run (by decide +kernel)

def box27029_5_gram24 : Tree 12 := .split 26 0x8271218082712180827121808271218082712180827121808271218071b542838043b781827121b0a3b584b381b3b253b431b031 1 11 (105138552646941) box27029_5_gram25 box27029_5_gram26
private theorem box27029_5_gram24_checked : box27029_5_gram24.checkToFrom row27029Orientation.signs (fun _ => false) box27029_5_gram23_left = true :=
  Tree.checkToFrom_split_eq box27029_5_gram24_run box27029_5_gram24_left_eq box27029_5_gram24_right_eq box27029_5_gram25_checked box27029_5_gram26_checked

private def box27029_5_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_5_gram23_right.bind (run row27029Orientation.signs 32 0x92b6b29492b3b963b94363523241423121404296b26593b492b465b364b392b3b963635242312180321092b642b6b26565b364b382b3b943635221806320321065b382b321806320321082b32180321093b482b332802180321082b34283b943804365b161b02180b21093b463b484b382b380b3b253605253b150b1b431b031))).map Grid.toRows)
private def box27029_5_gram27_run0 : Option (Grid 12) := box27029_5_gram27_run0Rows.map Grid.ofRows
private theorem box27029_5_gram27_run0_eq : (box27029_5_gram23_right.bind (run row27029Orientation.signs 32 0x92b6b29492b3b963b94363523241423121404296b26593b492b465b364b392b3b963635242312180321092b642b6b26565b364b382b3b943635221806320321065b382b321806320321082b32180321093b482b332802180321082b34283b943804365b161b02180b21093b463b484b382b380b3b253605253b150b1b431b031)) = box27029_5_gram27_run0 := by decide +kernel

private def box27029_5_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_5_gram27_run0.bind (run row27029Orientation.signs 32 0x92b6b29492b3b963b94363523241423121404296b26593b492b465b364b392b3b963635242312180321092b642b6b26565b364b382b3b9436352218063203210))).map Grid.toRows)
private def box27029_5_gram27_run32 : Option (Grid 12) := box27029_5_gram27_run32Rows.map Grid.ofRows
private theorem box27029_5_gram27_run32_eq : (box27029_5_gram27_run0.bind (run row27029Orientation.signs 32 0x92b6b29492b3b963b94363523241423121404296b26593b492b465b364b392b3b963635242312180321092b642b6b26565b364b382b3b9436352218063203210)) = box27029_5_gram27_run32 := by decide +kernel

private theorem box27029_5_gram27_run : box27029_5_gram23_right.bind (run row27029Orientation.signs 64 0x92b6b29492b3b963b94363523241423121404296b26593b492b465b364b392b3b963635242312180321092b642b6b26565b364b382b3b943635221806320321065b382b321806320321082b32180321093b482b332802180321082b34283b943804365b161b02180b21093b463b484b382b380b3b253605253b150b1b431b031) = box27029_5_gram27_run32 :=
  run_from_eq row27029Orientation.signs 32 32 0x92b6b29492b3b963b94363523241423121404296b26593b492b465b364b392b3b963635242312180321092b642b6b26565b364b382b3b943635221806320321065b382b321806320321082b32180321093b482b332802180321082b34283b943804365b161b02180b21093b463b484b382b380b3b253605253b150b1b431b031 box27029_5_gram27_run0_eq (box27029_5_gram27_run32_eq)

def box27029_5_gram27 : Tree 12 := .close 64 0x92b6b29492b3b963b94363523241423121404296b26593b492b465b364b392b3b963635242312180321092b642b6b26565b364b382b3b943635221806320321065b382b321806320321082b32180321093b482b332802180321082b34283b943804365b161b02180b21093b463b484b382b380b3b253605253b150b1b431b031
private theorem box27029_5_gram27_checked : box27029_5_gram27.checkToFrom row27029Orientation.signs (fun _ => false) box27029_5_gram23_right = true :=
  Tree.checkToFrom_close_eq box27029_5_gram27_run (by decide +kernel)

def box27029_5_gram23 : Tree 12 := .split 4 0xb430b03161b5b051 3 11 (-39322135440202) box27029_5_gram24 box27029_5_gram27
private theorem box27029_5_gram23_checked : box27029_5_gram23.checkToFrom row27029Orientation.signs (fun _ => false) box27029_5_gram19_right = true :=
  Tree.checkToFrom_split_eq box27029_5_gram23_run box27029_5_gram23_left_eq box27029_5_gram23_right_eq box27029_5_gram24_checked box27029_5_gram27_checked

def box27029_5_gram19 : Tree 12 := .split 0 0x0 1 11 (93931225321033) box27029_5_gram20 box27029_5_gram23
private theorem box27029_5_gram19_checked : box27029_5_gram19.checkToFrom row27029Orientation.signs (fun _ => false) box27029_5_gram11_right = true :=
  Tree.checkToFrom_split_eq box27029_5_gram19_run box27029_5_gram19_left_eq box27029_5_gram19_right_eq box27029_5_gram20_checked box27029_5_gram23_checked

def box27029_5_gram11 : Tree 12 := .split 1 0xb051 3 11 (-59660716642718) box27029_5_gram12 box27029_5_gram19
private theorem box27029_5_gram11_checked : box27029_5_gram11.checkToFrom row27029Orientation.signs (fun _ => false) box27029_5_gram9_right = true :=
  Tree.checkToFrom_split_eq box27029_5_gram11_run box27029_5_gram11_left_eq box27029_5_gram11_right_eq box27029_5_gram12_checked box27029_5_gram19_checked

def box27029_5_gram9 : Tree 12 := .split 0 0x0 1 11 (71516570669218) box27029_5_gram10 box27029_5_gram11
private theorem box27029_5_gram9_checked : box27029_5_gram9.checkToFrom row27029Orientation.signs (fun _ => false) box27029_5_gram1_right = true :=
  Tree.checkToFrom_split_eq box27029_5_gram9_run box27029_5_gram9_left_eq box27029_5_gram9_right_eq box27029_5_gram10_checked box27029_5_gram11_checked

def box27029_5_gram1 : Tree 12 := .split 2 0xa051a1b5 3 11 (-100337879047749) box27029_5_gram2 box27029_5_gram9
theorem box27029_5_gram1_checked : box27029_5_gram1.checkToFrom row27029Orientation.signs (fun _ => false) box27029_5_gram0_left = true :=
  Tree.checkToFrom_split_eq box27029_5_gram1_run box27029_5_gram1_left_eq box27029_5_gram1_right_eq box27029_5_gram2_checked box27029_5_gram9_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
