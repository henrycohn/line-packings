module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part111.Row27029Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part111.Row27029Box14.Bounds

/-! # Gram checks for row 27029 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27029_14_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_14_gram1_left.bind (run row27029Orientation.signs 3 0xa053a3b8b483))).map Grid.toRows)
private def box27029_14_gram2_run0 : Option (Grid 12) := box27029_14_gram2_run0Rows.map Grid.ofRows
private theorem box27029_14_gram2_run0_eq : (box27029_14_gram1_left.bind (run row27029Orientation.signs 3 0xa053a3b8b483)) = box27029_14_gram2_run0 := by decide +kernel

private theorem box27029_14_gram2_run : box27029_14_gram1_left.bind (run row27029Orientation.signs 3 0xa053a3b8b483) = box27029_14_gram2_run0 :=
  box27029_14_gram2_run0_eq

private def box27029_14_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_14_gram2_run0 0 0 1 11 (87456498500358) false).map Grid.toRows)
private def box27029_14_gram2_left : Option (Grid 12) := box27029_14_gram2_leftRows.map Grid.ofRows
private theorem box27029_14_gram2_left_eq : splitChild? row27029Orientation.signs box27029_14_gram2_run0 0 0 1 11 (87456498500358) false = box27029_14_gram2_left := by decide +kernel

private def box27029_14_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_14_gram2_run0 0 0 1 11 (87456498500358) true).map Grid.toRows)
private def box27029_14_gram2_right : Option (Grid 12) := box27029_14_gram2_rightRows.map Grid.ofRows
private theorem box27029_14_gram2_right_eq : splitChild? row27029Orientation.signs box27029_14_gram2_run0 0 0 1 11 (87456498500358) true = box27029_14_gram2_right := by decide +kernel

private def box27029_14_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_14_gram2_left.bind (run row27029Orientation.signs 7 0xa341a451a1b5ba75b75171b5b781))).map Grid.toRows)
private def box27029_14_gram3_run0 : Option (Grid 12) := box27029_14_gram3_run0Rows.map Grid.ofRows
private theorem box27029_14_gram3_run0_eq : (box27029_14_gram2_left.bind (run row27029Orientation.signs 7 0xa341a451a1b5ba75b75171b5b781)) = box27029_14_gram3_run0 := by decide +kernel

private theorem box27029_14_gram3_run : box27029_14_gram2_left.bind (run row27029Orientation.signs 7 0xa341a451a1b5ba75b75171b5b781) = box27029_14_gram3_run0 :=
  box27029_14_gram3_run0_eq

private def box27029_14_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_14_gram3_run0 0 0 3 11 (-129346424472513) false).map Grid.toRows)
private def box27029_14_gram3_left : Option (Grid 12) := box27029_14_gram3_leftRows.map Grid.ofRows
private theorem box27029_14_gram3_left_eq : splitChild? row27029Orientation.signs box27029_14_gram3_run0 0 0 3 11 (-129346424472513) false = box27029_14_gram3_left := by decide +kernel

private def box27029_14_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_14_gram3_run0 0 0 3 11 (-129346424472513) true).map Grid.toRows)
private def box27029_14_gram3_right : Option (Grid 12) := box27029_14_gram3_rightRows.map Grid.ofRows
private theorem box27029_14_gram3_right_eq : splitChild? row27029Orientation.signs box27029_14_gram3_run0 0 0 3 11 (-129346424472513) true = box27029_14_gram3_right := by decide +kernel

private def box27029_14_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_14_gram3_left.bind (run row27029Orientation.signs 10 0xa341a431a4b8a3b8a1b5ba7584b3b483b753b431))).map Grid.toRows)
private def box27029_14_gram4_run0 : Option (Grid 12) := box27029_14_gram4_run0Rows.map Grid.ofRows
private theorem box27029_14_gram4_run0_eq : (box27029_14_gram3_left.bind (run row27029Orientation.signs 10 0xa341a431a4b8a3b8a1b5ba7584b3b483b753b431)) = box27029_14_gram4_run0 := by decide +kernel

private theorem box27029_14_gram4_run : box27029_14_gram3_left.bind (run row27029Orientation.signs 10 0xa341a431a4b8a3b8a1b5ba7584b3b483b753b431) = box27029_14_gram4_run0 :=
  box27029_14_gram4_run0_eq

def box27029_14_gram4 : Tree 12 := .close 10 0xa341a431a4b8a3b8a1b5ba7584b3b483b753b431
private theorem box27029_14_gram4_checked : box27029_14_gram4.checkToFrom row27029Orientation.signs (fun _ => false) box27029_14_gram3_left = true :=
  Tree.checkToFrom_close_eq box27029_14_gram4_run (by decide +kernel)

private theorem box27029_14_gram5_run : box27029_14_gram3_right.bind (run row27029Orientation.signs 0 0x0) = box27029_14_gram3_right :=
  run_from_zero row27029Orientation.signs 0 box27029_14_gram3_right

private def box27029_14_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_14_gram3_right 0 0 1 11 (67144344626667) false).map Grid.toRows)
private def box27029_14_gram5_left : Option (Grid 12) := box27029_14_gram5_leftRows.map Grid.ofRows
private theorem box27029_14_gram5_left_eq : splitChild? row27029Orientation.signs box27029_14_gram3_right 0 0 1 11 (67144344626667) false = box27029_14_gram5_left := by decide +kernel

private def box27029_14_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_14_gram3_right 0 0 1 11 (67144344626667) true).map Grid.toRows)
private def box27029_14_gram5_right : Option (Grid 12) := box27029_14_gram5_rightRows.map Grid.ofRows
private theorem box27029_14_gram5_right_eq : splitChild? row27029Orientation.signs box27029_14_gram3_right 0 0 1 11 (67144344626667) true = box27029_14_gram5_right := by decide +kernel

private def box27029_14_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_14_gram5_left.bind (run row27029Orientation.signs 11 0x43a1a471a3717431741073b8a1b571b5ba75b781b751))).map Grid.toRows)
private def box27029_14_gram6_run0 : Option (Grid 12) := box27029_14_gram6_run0Rows.map Grid.ofRows
private theorem box27029_14_gram6_run0_eq : (box27029_14_gram5_left.bind (run row27029Orientation.signs 11 0x43a1a471a3717431741073b8a1b571b5ba75b781b751)) = box27029_14_gram6_run0 := by decide +kernel

private theorem box27029_14_gram6_run : box27029_14_gram5_left.bind (run row27029Orientation.signs 11 0x43a1a471a3717431741073b8a1b571b5ba75b781b751) = box27029_14_gram6_run0 :=
  box27029_14_gram6_run0_eq

def box27029_14_gram6 : Tree 12 := .close 11 0x43a1a471a3717431741073b8a1b571b5ba75b781b751
private theorem box27029_14_gram6_checked : box27029_14_gram6.checkToFrom row27029Orientation.signs (fun _ => false) box27029_14_gram5_left = true :=
  Tree.checkToFrom_close_eq box27029_14_gram6_run (by decide +kernel)

private def box27029_14_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_14_gram5_right.bind (run row27029Orientation.signs 12 0x41a3a341a431a143a451547174317483a3b873b884b3b431))).map Grid.toRows)
private def box27029_14_gram7_run0 : Option (Grid 12) := box27029_14_gram7_run0Rows.map Grid.ofRows
private theorem box27029_14_gram7_run0_eq : (box27029_14_gram5_right.bind (run row27029Orientation.signs 12 0x41a3a341a431a143a451547174317483a3b873b884b3b431)) = box27029_14_gram7_run0 := by decide +kernel

private theorem box27029_14_gram7_run : box27029_14_gram5_right.bind (run row27029Orientation.signs 12 0x41a3a341a431a143a451547174317483a3b873b884b3b431) = box27029_14_gram7_run0 :=
  box27029_14_gram7_run0_eq

def box27029_14_gram7 : Tree 12 := .close 12 0x41a3a341a431a143a451547174317483a3b873b884b3b431
private theorem box27029_14_gram7_checked : box27029_14_gram7.checkToFrom row27029Orientation.signs (fun _ => false) box27029_14_gram5_right = true :=
  Tree.checkToFrom_close_eq box27029_14_gram7_run (by decide +kernel)

def box27029_14_gram5 : Tree 12 := .split 0 0x0 1 11 (67144344626667) box27029_14_gram6 box27029_14_gram7
private theorem box27029_14_gram5_checked : box27029_14_gram5.checkToFrom row27029Orientation.signs (fun _ => false) box27029_14_gram3_right = true :=
  Tree.checkToFrom_split_eq box27029_14_gram5_run box27029_14_gram5_left_eq box27029_14_gram5_right_eq box27029_14_gram6_checked box27029_14_gram7_checked

def box27029_14_gram3 : Tree 12 := .split 7 0xa341a451a1b5ba75b75171b5b781 3 11 (-129346424472513) box27029_14_gram4 box27029_14_gram5
private theorem box27029_14_gram3_checked : box27029_14_gram3.checkToFrom row27029Orientation.signs (fun _ => false) box27029_14_gram2_left = true :=
  Tree.checkToFrom_split_eq box27029_14_gram3_run box27029_14_gram3_left_eq box27029_14_gram3_right_eq box27029_14_gram4_checked box27029_14_gram5_checked

private def box27029_14_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_14_gram2_right.bind (run row27029Orientation.signs 1 0xb051))).map Grid.toRows)
private def box27029_14_gram8_run0 : Option (Grid 12) := box27029_14_gram8_run0Rows.map Grid.ofRows
private theorem box27029_14_gram8_run0_eq : (box27029_14_gram2_right.bind (run row27029Orientation.signs 1 0xb051)) = box27029_14_gram8_run0 := by decide +kernel

private theorem box27029_14_gram8_run : box27029_14_gram2_right.bind (run row27029Orientation.signs 1 0xb051) = box27029_14_gram8_run0 :=
  box27029_14_gram8_run0_eq

private def box27029_14_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_14_gram8_run0 0 0 3 11 (-129346424472513) false).map Grid.toRows)
private def box27029_14_gram8_left : Option (Grid 12) := box27029_14_gram8_leftRows.map Grid.ofRows
private theorem box27029_14_gram8_left_eq : splitChild? row27029Orientation.signs box27029_14_gram8_run0 0 0 3 11 (-129346424472513) false = box27029_14_gram8_left := by decide +kernel

private def box27029_14_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_14_gram8_run0 0 0 3 11 (-129346424472513) true).map Grid.toRows)
private def box27029_14_gram8_right : Option (Grid 12) := box27029_14_gram8_rightRows.map Grid.ofRows
private theorem box27029_14_gram8_right_eq : splitChild? row27029Orientation.signs box27029_14_gram8_run0 0 0 3 11 (-129346424472513) true = box27029_14_gram8_right := by decide +kernel

private def box27029_14_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_14_gram8_left.bind (run row27029Orientation.signs 1 0xb031))).map Grid.toRows)
private def box27029_14_gram9_run0 : Option (Grid 12) := box27029_14_gram9_run0Rows.map Grid.ofRows
private theorem box27029_14_gram9_run0_eq : (box27029_14_gram8_left.bind (run row27029Orientation.signs 1 0xb031)) = box27029_14_gram9_run0 := by decide +kernel

private theorem box27029_14_gram9_run : box27029_14_gram8_left.bind (run row27029Orientation.signs 1 0xb031) = box27029_14_gram9_run0 :=
  box27029_14_gram9_run0_eq

def box27029_14_gram9 : Tree 12 := .close 1 0xb031
private theorem box27029_14_gram9_checked : box27029_14_gram9.checkToFrom row27029Orientation.signs (fun _ => false) box27029_14_gram8_left = true :=
  Tree.checkToFrom_close_eq box27029_14_gram9_run (by decide +kernel)

private theorem box27029_14_gram10_run : box27029_14_gram8_right.bind (run row27029Orientation.signs 0 0x0) = box27029_14_gram8_right :=
  run_from_zero row27029Orientation.signs 0 box27029_14_gram8_right

private def box27029_14_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_14_gram8_right 0 0 1 11 (107768652374049) false).map Grid.toRows)
private def box27029_14_gram10_left : Option (Grid 12) := box27029_14_gram10_leftRows.map Grid.ofRows
private theorem box27029_14_gram10_left_eq : splitChild? row27029Orientation.signs box27029_14_gram8_right 0 0 1 11 (107768652374049) false = box27029_14_gram10_left := by decide +kernel

private def box27029_14_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_14_gram8_right 0 0 1 11 (107768652374049) true).map Grid.toRows)
private def box27029_14_gram10_right : Option (Grid 12) := box27029_14_gram10_rightRows.map Grid.ofRows
private theorem box27029_14_gram10_right_eq : splitChild? row27029Orientation.signs box27029_14_gram8_right 0 0 1 11 (107768652374049) true = box27029_14_gram10_right := by decide +kernel

private def box27029_14_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_14_gram10_left.bind (run row27029Orientation.signs 2 0xa051a1b5))).map Grid.toRows)
private def box27029_14_gram11_run0 : Option (Grid 12) := box27029_14_gram11_run0Rows.map Grid.ofRows
private theorem box27029_14_gram11_run0_eq : (box27029_14_gram10_left.bind (run row27029Orientation.signs 2 0xa051a1b5)) = box27029_14_gram11_run0 := by decide +kernel

private theorem box27029_14_gram11_run : box27029_14_gram10_left.bind (run row27029Orientation.signs 2 0xa051a1b5) = box27029_14_gram11_run0 :=
  box27029_14_gram11_run0_eq

private def box27029_14_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_14_gram11_run0 0 0 3 11 (-112585080770213) false).map Grid.toRows)
private def box27029_14_gram11_left : Option (Grid 12) := box27029_14_gram11_leftRows.map Grid.ofRows
private theorem box27029_14_gram11_left_eq : splitChild? row27029Orientation.signs box27029_14_gram11_run0 0 0 3 11 (-112585080770213) false = box27029_14_gram11_left := by decide +kernel

private def box27029_14_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_14_gram11_run0 0 0 3 11 (-112585080770213) true).map Grid.toRows)
private def box27029_14_gram11_right : Option (Grid 12) := box27029_14_gram11_rightRows.map Grid.ofRows
private theorem box27029_14_gram11_right_eq : splitChild? row27029Orientation.signs box27029_14_gram11_run0 0 0 3 11 (-112585080770213) true = box27029_14_gram11_right := by decide +kernel

private def box27029_14_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_14_gram11_left.bind (run row27029Orientation.signs 7 0xba40b4a8a0b484b3b483b431b031))).map Grid.toRows)
private def box27029_14_gram12_run0 : Option (Grid 12) := box27029_14_gram12_run0Rows.map Grid.ofRows
private theorem box27029_14_gram12_run0_eq : (box27029_14_gram11_left.bind (run row27029Orientation.signs 7 0xba40b4a8a0b484b3b483b431b031)) = box27029_14_gram12_run0 := by decide +kernel

private theorem box27029_14_gram12_run : box27029_14_gram11_left.bind (run row27029Orientation.signs 7 0xba40b4a8a0b484b3b483b431b031) = box27029_14_gram12_run0 :=
  box27029_14_gram12_run0_eq

def box27029_14_gram12 : Tree 12 := .close 7 0xba40b4a8a0b484b3b483b431b031
private theorem box27029_14_gram12_checked : box27029_14_gram12.checkToFrom row27029Orientation.signs (fun _ => false) box27029_14_gram11_left = true :=
  Tree.checkToFrom_close_eq box27029_14_gram12_run (by decide +kernel)

private def box27029_14_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_14_gram11_right.bind (run row27029Orientation.signs 23 0xb0a4ba83a043a341a041a431a143a341a4b3a341a4b0b4a0a0b1b041b4a0a0b1a051b083804350b184b3b043b431))).map Grid.toRows)
private def box27029_14_gram13_run0 : Option (Grid 12) := box27029_14_gram13_run0Rows.map Grid.ofRows
private theorem box27029_14_gram13_run0_eq : (box27029_14_gram11_right.bind (run row27029Orientation.signs 23 0xb0a4ba83a043a341a041a431a143a341a4b3a341a4b0b4a0a0b1b041b4a0a0b1a051b083804350b184b3b043b431)) = box27029_14_gram13_run0 := by decide +kernel

private theorem box27029_14_gram13_run : box27029_14_gram11_right.bind (run row27029Orientation.signs 23 0xb0a4ba83a043a341a041a431a143a341a4b3a341a4b0b4a0a0b1b041b4a0a0b1a051b083804350b184b3b043b431) = box27029_14_gram13_run0 :=
  box27029_14_gram13_run0_eq

def box27029_14_gram13 : Tree 12 := .close 23 0xb0a4ba83a043a341a041a431a143a341a4b3a341a4b0b4a0a0b1b041b4a0a0b1a051b083804350b184b3b043b431
private theorem box27029_14_gram13_checked : box27029_14_gram13.checkToFrom row27029Orientation.signs (fun _ => false) box27029_14_gram11_right = true :=
  Tree.checkToFrom_close_eq box27029_14_gram13_run (by decide +kernel)

def box27029_14_gram11 : Tree 12 := .split 2 0xa051a1b5 3 11 (-112585080770213) box27029_14_gram12 box27029_14_gram13
private theorem box27029_14_gram11_checked : box27029_14_gram11.checkToFrom row27029Orientation.signs (fun _ => false) box27029_14_gram10_left = true :=
  Tree.checkToFrom_split_eq box27029_14_gram11_run box27029_14_gram11_left_eq box27029_14_gram11_right_eq box27029_14_gram12_checked box27029_14_gram13_checked

private def box27029_14_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_14_gram10_right.bind (run row27029Orientation.signs 1 0xb031))).map Grid.toRows)
private def box27029_14_gram14_run0 : Option (Grid 12) := box27029_14_gram14_run0Rows.map Grid.ofRows
private theorem box27029_14_gram14_run0_eq : (box27029_14_gram10_right.bind (run row27029Orientation.signs 1 0xb031)) = box27029_14_gram14_run0 := by decide +kernel

private theorem box27029_14_gram14_run : box27029_14_gram10_right.bind (run row27029Orientation.signs 1 0xb031) = box27029_14_gram14_run0 :=
  box27029_14_gram14_run0_eq

def box27029_14_gram14 : Tree 12 := .close 1 0xb031
private theorem box27029_14_gram14_checked : box27029_14_gram14.checkToFrom row27029Orientation.signs (fun _ => false) box27029_14_gram10_right = true :=
  Tree.checkToFrom_close_eq box27029_14_gram14_run (by decide +kernel)

def box27029_14_gram10 : Tree 12 := .split 0 0x0 1 11 (107768652374049) box27029_14_gram11 box27029_14_gram14
private theorem box27029_14_gram10_checked : box27029_14_gram10.checkToFrom row27029Orientation.signs (fun _ => false) box27029_14_gram8_right = true :=
  Tree.checkToFrom_split_eq box27029_14_gram10_run box27029_14_gram10_left_eq box27029_14_gram10_right_eq box27029_14_gram11_checked box27029_14_gram14_checked

def box27029_14_gram8 : Tree 12 := .split 1 0xb051 3 11 (-129346424472513) box27029_14_gram9 box27029_14_gram10
private theorem box27029_14_gram8_checked : box27029_14_gram8.checkToFrom row27029Orientation.signs (fun _ => false) box27029_14_gram2_right = true :=
  Tree.checkToFrom_split_eq box27029_14_gram8_run box27029_14_gram8_left_eq box27029_14_gram8_right_eq box27029_14_gram9_checked box27029_14_gram10_checked

def box27029_14_gram2 : Tree 12 := .split 3 0xa053a3b8b483 1 11 (87456498500358) box27029_14_gram3 box27029_14_gram8
theorem box27029_14_gram2_checked : box27029_14_gram2.checkToFrom row27029Orientation.signs (fun _ => false) box27029_14_gram1_left = true :=
  Tree.checkToFrom_split_eq box27029_14_gram2_run box27029_14_gram2_left_eq box27029_14_gram2_right_eq box27029_14_gram3_checked box27029_14_gram8_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
