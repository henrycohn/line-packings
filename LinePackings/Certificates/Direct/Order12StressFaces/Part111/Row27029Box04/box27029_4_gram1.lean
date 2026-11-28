module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part111.Row27029Box04.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part111.Row27029Box04.Bounds

/-! # Gram checks for row 27029 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27029_4_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_4_gram0_left.bind (run row27029Orientation.signs 2 0xa051a1b5))).map Grid.toRows)
private def box27029_4_gram1_run0 : Option (Grid 12) := box27029_4_gram1_run0Rows.map Grid.ofRows
private theorem box27029_4_gram1_run0_eq : (box27029_4_gram0_left.bind (run row27029Orientation.signs 2 0xa051a1b5)) = box27029_4_gram1_run0 := by decide +kernel

private theorem box27029_4_gram1_run : box27029_4_gram0_left.bind (run row27029Orientation.signs 2 0xa051a1b5) = box27029_4_gram1_run0 :=
  box27029_4_gram1_run0_eq

private def box27029_4_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_4_gram1_run0 0 0 3 11 (-100686198473807) false).map Grid.toRows)
private def box27029_4_gram1_left : Option (Grid 12) := box27029_4_gram1_leftRows.map Grid.ofRows
private theorem box27029_4_gram1_left_eq : splitChild? row27029Orientation.signs box27029_4_gram1_run0 0 0 3 11 (-100686198473807) false = box27029_4_gram1_left := by decide +kernel

private def box27029_4_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_4_gram1_run0 0 0 3 11 (-100686198473807) true).map Grid.toRows)
private def box27029_4_gram1_right : Option (Grid 12) := box27029_4_gram1_rightRows.map Grid.ofRows
private theorem box27029_4_gram1_right_eq : splitChild? row27029Orientation.signs box27029_4_gram1_run0 0 0 3 11 (-100686198473807) true = box27029_4_gram1_right := by decide +kernel

private def box27029_4_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_4_gram1_left.bind (run row27029Orientation.signs 4 0x73b8a3b5b483b753))).map Grid.toRows)
private def box27029_4_gram2_run0 : Option (Grid 12) := box27029_4_gram2_run0Rows.map Grid.ofRows
private theorem box27029_4_gram2_run0_eq : (box27029_4_gram1_left.bind (run row27029Orientation.signs 4 0x73b8a3b5b483b753)) = box27029_4_gram2_run0 := by decide +kernel

private theorem box27029_4_gram2_run : box27029_4_gram1_left.bind (run row27029Orientation.signs 4 0x73b8a3b5b483b753) = box27029_4_gram2_run0 :=
  box27029_4_gram2_run0_eq

private def box27029_4_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_4_gram2_run0 0 0 1 11 (69966954335064) false).map Grid.toRows)
private def box27029_4_gram2_left : Option (Grid 12) := box27029_4_gram2_leftRows.map Grid.ofRows
private theorem box27029_4_gram2_left_eq : splitChild? row27029Orientation.signs box27029_4_gram2_run0 0 0 1 11 (69966954335064) false = box27029_4_gram2_left := by decide +kernel

private def box27029_4_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_4_gram2_run0 0 0 1 11 (69966954335064) true).map Grid.toRows)
private def box27029_4_gram2_right : Option (Grid 12) := box27029_4_gram2_rightRows.map Grid.ofRows
private theorem box27029_4_gram2_right_eq : splitChild? row27029Orientation.signs box27029_4_gram2_run0 0 0 1 11 (69966954335064) true = box27029_4_gram2_right := by decide +kernel

private def box27029_4_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_4_gram2_left.bind (run row27029Orientation.signs 8 0xa041a431a031a3b8a1b771b5b781b751))).map Grid.toRows)
private def box27029_4_gram3_run0 : Option (Grid 12) := box27029_4_gram3_run0Rows.map Grid.ofRows
private theorem box27029_4_gram3_run0_eq : (box27029_4_gram2_left.bind (run row27029Orientation.signs 8 0xa041a431a031a3b8a1b771b5b781b751)) = box27029_4_gram3_run0 := by decide +kernel

private theorem box27029_4_gram3_run : box27029_4_gram2_left.bind (run row27029Orientation.signs 8 0xa041a431a031a3b8a1b771b5b781b751) = box27029_4_gram3_run0 :=
  box27029_4_gram3_run0_eq

def box27029_4_gram3 : Tree 12 := .close 8 0xa041a431a031a3b8a1b771b5b781b751
private theorem box27029_4_gram3_checked : box27029_4_gram3.checkToFrom row27029Orientation.signs (fun _ => false) box27029_4_gram2_left = true :=
  Tree.checkToFrom_close_eq box27029_4_gram3_run (by decide +kernel)

private theorem box27029_4_gram4_run : box27029_4_gram2_right.bind (run row27029Orientation.signs 0 0x0) = box27029_4_gram2_right :=
  run_from_zero row27029Orientation.signs 0 box27029_4_gram2_right

private def box27029_4_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_4_gram2_right 0 0 3 11 (-142076827746756) false).map Grid.toRows)
private def box27029_4_gram4_left : Option (Grid 12) := box27029_4_gram4_leftRows.map Grid.ofRows
private theorem box27029_4_gram4_left_eq : splitChild? row27029Orientation.signs box27029_4_gram2_right 0 0 3 11 (-142076827746756) false = box27029_4_gram4_left := by decide +kernel

private def box27029_4_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_4_gram2_right 0 0 3 11 (-142076827746756) true).map Grid.toRows)
private def box27029_4_gram4_right : Option (Grid 12) := box27029_4_gram4_rightRows.map Grid.ofRows
private theorem box27029_4_gram4_right_eq : splitChild? row27029Orientation.signs box27029_4_gram2_right 0 0 3 11 (-142076827746756) true = box27029_4_gram4_right := by decide +kernel

private def box27029_4_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_4_gram4_left.bind (run row27029Orientation.signs 1 0xb031))).map Grid.toRows)
private def box27029_4_gram5_run0 : Option (Grid 12) := box27029_4_gram5_run0Rows.map Grid.ofRows
private theorem box27029_4_gram5_run0_eq : (box27029_4_gram4_left.bind (run row27029Orientation.signs 1 0xb031)) = box27029_4_gram5_run0 := by decide +kernel

private theorem box27029_4_gram5_run : box27029_4_gram4_left.bind (run row27029Orientation.signs 1 0xb031) = box27029_4_gram5_run0 :=
  box27029_4_gram5_run0_eq

def box27029_4_gram5 : Tree 12 := .close 1 0xb031
private theorem box27029_4_gram5_checked : box27029_4_gram5.checkToFrom row27029Orientation.signs (fun _ => false) box27029_4_gram4_left = true :=
  Tree.checkToFrom_close_eq box27029_4_gram5_run (by decide +kernel)

private def box27029_4_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_4_gram4_right.bind (run row27029Orientation.signs 10 0xb041b4a07483a153a053b041a3b884b3b043b431))).map Grid.toRows)
private def box27029_4_gram6_run0 : Option (Grid 12) := box27029_4_gram6_run0Rows.map Grid.ofRows
private theorem box27029_4_gram6_run0_eq : (box27029_4_gram4_right.bind (run row27029Orientation.signs 10 0xb041b4a07483a153a053b041a3b884b3b043b431)) = box27029_4_gram6_run0 := by decide +kernel

private theorem box27029_4_gram6_run : box27029_4_gram4_right.bind (run row27029Orientation.signs 10 0xb041b4a07483a153a053b041a3b884b3b043b431) = box27029_4_gram6_run0 :=
  box27029_4_gram6_run0_eq

private def box27029_4_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_4_gram6_run0 0 0 1 11 (92578305724749) false).map Grid.toRows)
private def box27029_4_gram6_left : Option (Grid 12) := box27029_4_gram6_leftRows.map Grid.ofRows
private theorem box27029_4_gram6_left_eq : splitChild? row27029Orientation.signs box27029_4_gram6_run0 0 0 1 11 (92578305724749) false = box27029_4_gram6_left := by decide +kernel

private def box27029_4_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_4_gram6_run0 0 0 1 11 (92578305724749) true).map Grid.toRows)
private def box27029_4_gram6_right : Option (Grid 12) := box27029_4_gram6_rightRows.map Grid.ofRows
private theorem box27029_4_gram6_right_eq : splitChild? row27029Orientation.signs box27029_4_gram6_run0 0 0 1 11 (92578305724749) true = box27029_4_gram6_right := by decide +kernel

private def box27029_4_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_4_gram6_left.bind (run row27029Orientation.signs 19 0xa3b4a4b3b4a3b471b751a3417431a4b0b4a0a3b873b8a1b871b5ba75a0b1b781b751b431b031))).map Grid.toRows)
private def box27029_4_gram7_run0 : Option (Grid 12) := box27029_4_gram7_run0Rows.map Grid.ofRows
private theorem box27029_4_gram7_run0_eq : (box27029_4_gram6_left.bind (run row27029Orientation.signs 19 0xa3b4a4b3b4a3b471b751a3417431a4b0b4a0a3b873b8a1b871b5ba75a0b1b781b751b431b031)) = box27029_4_gram7_run0 := by decide +kernel

private theorem box27029_4_gram7_run : box27029_4_gram6_left.bind (run row27029Orientation.signs 19 0xa3b4a4b3b4a3b471b751a3417431a4b0b4a0a3b873b8a1b871b5ba75a0b1b781b751b431b031) = box27029_4_gram7_run0 :=
  box27029_4_gram7_run0_eq

def box27029_4_gram7 : Tree 12 := .close 19 0xa3b4a4b3b4a3b471b751a3417431a4b0b4a0a3b873b8a1b871b5ba75a0b1b781b751b431b031
private theorem box27029_4_gram7_checked : box27029_4_gram7.checkToFrom row27029Orientation.signs (fun _ => false) box27029_4_gram6_left = true :=
  Tree.checkToFrom_close_eq box27029_4_gram7_run (by decide +kernel)

private def box27029_4_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_4_gram6_right.bind (run row27029Orientation.signs 5 0xa143a341a4b884b3b431))).map Grid.toRows)
private def box27029_4_gram8_run0 : Option (Grid 12) := box27029_4_gram8_run0Rows.map Grid.ofRows
private theorem box27029_4_gram8_run0_eq : (box27029_4_gram6_right.bind (run row27029Orientation.signs 5 0xa143a341a4b884b3b431)) = box27029_4_gram8_run0 := by decide +kernel

private theorem box27029_4_gram8_run : box27029_4_gram6_right.bind (run row27029Orientation.signs 5 0xa143a341a4b884b3b431) = box27029_4_gram8_run0 :=
  box27029_4_gram8_run0_eq

def box27029_4_gram8 : Tree 12 := .close 5 0xa143a341a4b884b3b431
private theorem box27029_4_gram8_checked : box27029_4_gram8.checkToFrom row27029Orientation.signs (fun _ => false) box27029_4_gram6_right = true :=
  Tree.checkToFrom_close_eq box27029_4_gram8_run (by decide +kernel)

def box27029_4_gram6 : Tree 12 := .split 10 0xb041b4a07483a153a053b041a3b884b3b043b431 1 11 (92578305724749) box27029_4_gram7 box27029_4_gram8
private theorem box27029_4_gram6_checked : box27029_4_gram6.checkToFrom row27029Orientation.signs (fun _ => false) box27029_4_gram4_right = true :=
  Tree.checkToFrom_split_eq box27029_4_gram6_run box27029_4_gram6_left_eq box27029_4_gram6_right_eq box27029_4_gram7_checked box27029_4_gram8_checked

def box27029_4_gram4 : Tree 12 := .split 0 0x0 3 11 (-142076827746756) box27029_4_gram5 box27029_4_gram6
private theorem box27029_4_gram4_checked : box27029_4_gram4.checkToFrom row27029Orientation.signs (fun _ => false) box27029_4_gram2_right = true :=
  Tree.checkToFrom_split_eq box27029_4_gram4_run box27029_4_gram4_left_eq box27029_4_gram4_right_eq box27029_4_gram5_checked box27029_4_gram6_checked

def box27029_4_gram2 : Tree 12 := .split 4 0x73b8a3b5b483b753 1 11 (69966954335064) box27029_4_gram3 box27029_4_gram4
private theorem box27029_4_gram2_checked : box27029_4_gram2.checkToFrom row27029Orientation.signs (fun _ => false) box27029_4_gram1_left = true :=
  Tree.checkToFrom_split_eq box27029_4_gram2_run box27029_4_gram2_left_eq box27029_4_gram2_right_eq box27029_4_gram3_checked box27029_4_gram4_checked

private theorem box27029_4_gram9_run : box27029_4_gram1_right.bind (run row27029Orientation.signs 0 0x0) = box27029_4_gram1_right :=
  run_from_zero row27029Orientation.signs 0 box27029_4_gram1_right

private def box27029_4_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_4_gram1_right 0 0 1 11 (69966954335064) false).map Grid.toRows)
private def box27029_4_gram9_left : Option (Grid 12) := box27029_4_gram9_leftRows.map Grid.ofRows
private theorem box27029_4_gram9_left_eq : splitChild? row27029Orientation.signs box27029_4_gram1_right 0 0 1 11 (69966954335064) false = box27029_4_gram9_left := by decide +kernel

private def box27029_4_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_4_gram1_right 0 0 1 11 (69966954335064) true).map Grid.toRows)
private def box27029_4_gram9_right : Option (Grid 12) := box27029_4_gram9_rightRows.map Grid.ofRows
private theorem box27029_4_gram9_right_eq : splitChild? row27029Orientation.signs box27029_4_gram1_right 0 0 1 11 (69966954335064) true = box27029_4_gram9_right := by decide +kernel

private def box27029_4_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_4_gram9_left.bind (run row27029Orientation.signs 15 0x10b3b0a3a3b1b381b051a0515021a1b781b771b521b5ba75b175b781b751))).map Grid.toRows)
private def box27029_4_gram10_run0 : Option (Grid 12) := box27029_4_gram10_run0Rows.map Grid.ofRows
private theorem box27029_4_gram10_run0_eq : (box27029_4_gram9_left.bind (run row27029Orientation.signs 15 0x10b3b0a3a3b1b381b051a0515021a1b781b771b521b5ba75b175b781b751)) = box27029_4_gram10_run0 := by decide +kernel

private theorem box27029_4_gram10_run : box27029_4_gram9_left.bind (run row27029Orientation.signs 15 0x10b3b0a3a3b1b381b051a0515021a1b781b771b521b5ba75b175b781b751) = box27029_4_gram10_run0 :=
  box27029_4_gram10_run0_eq

def box27029_4_gram10 : Tree 12 := .close 15 0x10b3b0a3a3b1b381b051a0515021a1b781b771b521b5ba75b175b781b751
private theorem box27029_4_gram10_checked : box27029_4_gram10.checkToFrom row27029Orientation.signs (fun _ => false) box27029_4_gram9_left = true :=
  Tree.checkToFrom_close_eq box27029_4_gram10_run (by decide +kernel)

private def box27029_4_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_4_gram9_right.bind (run row27029Orientation.signs 2 0xb451b051))).map Grid.toRows)
private def box27029_4_gram11_run0 : Option (Grid 12) := box27029_4_gram11_run0Rows.map Grid.ofRows
private theorem box27029_4_gram11_run0_eq : (box27029_4_gram9_right.bind (run row27029Orientation.signs 2 0xb451b051)) = box27029_4_gram11_run0 := by decide +kernel

private theorem box27029_4_gram11_run : box27029_4_gram9_right.bind (run row27029Orientation.signs 2 0xb451b051) = box27029_4_gram11_run0 :=
  box27029_4_gram11_run0_eq

private def box27029_4_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_4_gram11_run0 0 0 3 11 (-59295569200859) false).map Grid.toRows)
private def box27029_4_gram11_left : Option (Grid 12) := box27029_4_gram11_leftRows.map Grid.ofRows
private theorem box27029_4_gram11_left_eq : splitChild? row27029Orientation.signs box27029_4_gram11_run0 0 0 3 11 (-59295569200859) false = box27029_4_gram11_left := by decide +kernel

private def box27029_4_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_4_gram11_run0 0 0 3 11 (-59295569200859) true).map Grid.toRows)
private def box27029_4_gram11_right : Option (Grid 12) := box27029_4_gram11_rightRows.map Grid.ofRows
private theorem box27029_4_gram11_right_eq : splitChild? row27029Orientation.signs box27029_4_gram11_run0 0 0 3 11 (-59295569200859) true = box27029_4_gram11_right := by decide +kernel

private def box27029_4_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_4_gram11_left.bind (run row27029Orientation.signs 2 0xa3b5b483))).map Grid.toRows)
private def box27029_4_gram12_run0 : Option (Grid 12) := box27029_4_gram12_run0Rows.map Grid.ofRows
private theorem box27029_4_gram12_run0_eq : (box27029_4_gram11_left.bind (run row27029Orientation.signs 2 0xa3b5b483)) = box27029_4_gram12_run0 := by decide +kernel

private theorem box27029_4_gram12_run : box27029_4_gram11_left.bind (run row27029Orientation.signs 2 0xa3b5b483) = box27029_4_gram12_run0 :=
  box27029_4_gram12_run0_eq

private def box27029_4_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_4_gram12_run0 0 0 1 11 (92578305724749) false).map Grid.toRows)
private def box27029_4_gram12_left : Option (Grid 12) := box27029_4_gram12_leftRows.map Grid.ofRows
private theorem box27029_4_gram12_left_eq : splitChild? row27029Orientation.signs box27029_4_gram12_run0 0 0 1 11 (92578305724749) false = box27029_4_gram12_left := by decide +kernel

private def box27029_4_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_4_gram12_run0 0 0 1 11 (92578305724749) true).map Grid.toRows)
private def box27029_4_gram12_right : Option (Grid 12) := box27029_4_gram12_rightRows.map Grid.ofRows
private theorem box27029_4_gram12_right_eq : splitChild? row27029Orientation.signs box27029_4_gram12_run0 0 0 1 11 (92578305724749) true = box27029_4_gram12_right := by decide +kernel

private def box27029_4_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_4_gram12_left.bind (run row27029Orientation.signs 30 0x54a774a554a354a15471a341743171a574b3b4a3a143a341a4317410a4b3b4a1a451a3417031a3b873b8a175b751a451a1b871b5ba75b781b751b431))).map Grid.toRows)
private def box27029_4_gram13_run0 : Option (Grid 12) := box27029_4_gram13_run0Rows.map Grid.ofRows
private theorem box27029_4_gram13_run0_eq : (box27029_4_gram12_left.bind (run row27029Orientation.signs 30 0x54a774a554a354a15471a341743171a574b3b4a3a143a341a4317410a4b3b4a1a451a3417031a3b873b8a175b751a451a1b871b5ba75b781b751b431)) = box27029_4_gram13_run0 := by decide +kernel

private theorem box27029_4_gram13_run : box27029_4_gram12_left.bind (run row27029Orientation.signs 30 0x54a774a554a354a15471a341743171a574b3b4a3a143a341a4317410a4b3b4a1a451a3417031a3b873b8a175b751a451a1b871b5ba75b781b751b431) = box27029_4_gram13_run0 :=
  box27029_4_gram13_run0_eq

def box27029_4_gram13 : Tree 12 := .close 30 0x54a774a554a354a15471a341743171a574b3b4a3a143a341a4317410a4b3b4a1a451a3417031a3b873b8a175b751a451a1b871b5ba75b781b751b431
private theorem box27029_4_gram13_checked : box27029_4_gram13.checkToFrom row27029Orientation.signs (fun _ => false) box27029_4_gram12_left = true :=
  Tree.checkToFrom_close_eq box27029_4_gram13_run (by decide +kernel)

private def box27029_4_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_4_gram12_right.bind (run row27029Orientation.signs 1 0xb051))).map Grid.toRows)
private def box27029_4_gram14_run0 : Option (Grid 12) := box27029_4_gram14_run0Rows.map Grid.ofRows
private theorem box27029_4_gram14_run0_eq : (box27029_4_gram12_right.bind (run row27029Orientation.signs 1 0xb051)) = box27029_4_gram14_run0 := by decide +kernel

private theorem box27029_4_gram14_run : box27029_4_gram12_right.bind (run row27029Orientation.signs 1 0xb051) = box27029_4_gram14_run0 :=
  box27029_4_gram14_run0_eq

private def box27029_4_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_4_gram14_run0 0 0 3 11 (-79990883837333) false).map Grid.toRows)
private def box27029_4_gram14_left : Option (Grid 12) := box27029_4_gram14_leftRows.map Grid.ofRows
private theorem box27029_4_gram14_left_eq : splitChild? row27029Orientation.signs box27029_4_gram14_run0 0 0 3 11 (-79990883837333) false = box27029_4_gram14_left := by decide +kernel

private def box27029_4_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_4_gram14_run0 0 0 3 11 (-79990883837333) true).map Grid.toRows)
private def box27029_4_gram14_right : Option (Grid 12) := box27029_4_gram14_rightRows.map Grid.ofRows
private theorem box27029_4_gram14_right_eq : splitChild? row27029Orientation.signs box27029_4_gram14_run0 0 0 3 11 (-79990883837333) true = box27029_4_gram14_right := by decide +kernel

private def box27029_4_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_4_gram14_left.bind (run row27029Orientation.signs 16 0xa341a431a143a341a4b884b3b4a0a0b1a051a153a05350b1a3b8b483b043b431))).map Grid.toRows)
private def box27029_4_gram15_run0 : Option (Grid 12) := box27029_4_gram15_run0Rows.map Grid.ofRows
private theorem box27029_4_gram15_run0_eq : (box27029_4_gram14_left.bind (run row27029Orientation.signs 16 0xa341a431a143a341a4b884b3b4a0a0b1a051a153a05350b1a3b8b483b043b431)) = box27029_4_gram15_run0 := by decide +kernel

private theorem box27029_4_gram15_run : box27029_4_gram14_left.bind (run row27029Orientation.signs 16 0xa341a431a143a341a4b884b3b4a0a0b1a051a153a05350b1a3b8b483b043b431) = box27029_4_gram15_run0 :=
  box27029_4_gram15_run0_eq

def box27029_4_gram15 : Tree 12 := .close 16 0xa341a431a143a341a4b884b3b4a0a0b1a051a153a05350b1a3b8b483b043b431
private theorem box27029_4_gram15_checked : box27029_4_gram15.checkToFrom row27029Orientation.signs (fun _ => false) box27029_4_gram14_left = true :=
  Tree.checkToFrom_close_eq box27029_4_gram15_run (by decide +kernel)

private def box27029_4_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_4_gram14_right.bind (run row27029Orientation.signs 1 0xa3b8))).map Grid.toRows)
private def box27029_4_gram16_run0 : Option (Grid 12) := box27029_4_gram16_run0Rows.map Grid.ofRows
private theorem box27029_4_gram16_run0_eq : (box27029_4_gram14_right.bind (run row27029Orientation.signs 1 0xa3b8)) = box27029_4_gram16_run0 := by decide +kernel

private theorem box27029_4_gram16_run : box27029_4_gram14_right.bind (run row27029Orientation.signs 1 0xa3b8) = box27029_4_gram16_run0 :=
  box27029_4_gram16_run0_eq

private def box27029_4_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_4_gram16_run0 0 0 1 11 (103883981419592) false).map Grid.toRows)
private def box27029_4_gram16_left : Option (Grid 12) := box27029_4_gram16_leftRows.map Grid.ofRows
private theorem box27029_4_gram16_left_eq : splitChild? row27029Orientation.signs box27029_4_gram16_run0 0 0 1 11 (103883981419592) false = box27029_4_gram16_left := by decide +kernel

private def box27029_4_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_4_gram16_run0 0 0 1 11 (103883981419592) true).map Grid.toRows)
private def box27029_4_gram16_right : Option (Grid 12) := box27029_4_gram16_rightRows.map Grid.ofRows
private theorem box27029_4_gram16_right_eq : splitChild? row27029Orientation.signs box27029_4_gram16_run0 0 0 1 11 (103883981419592) true = box27029_4_gram16_right := by decide +kernel

private def box27029_4_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_4_gram16_left.bind (run row27029Orientation.signs 32 0xb492b962b942b2818271925142314230213092b6b296329593a491a4a4b3b9a395a3b4a3b25392533210ba75a3b493b495a4a4b3a3b1b781b751a341b43121b0a480b4105410a3b8a1b871b5ba7581b380b3b253a05353b1a0b150b1b781b751b031))).map Grid.toRows)
private def box27029_4_gram17_run0 : Option (Grid 12) := box27029_4_gram17_run0Rows.map Grid.ofRows
private theorem box27029_4_gram17_run0_eq : (box27029_4_gram16_left.bind (run row27029Orientation.signs 32 0xb492b962b942b2818271925142314230213092b6b296329593a491a4a4b3b9a395a3b4a3b25392533210ba75a3b493b495a4a4b3a3b1b781b751a341b43121b0a480b4105410a3b8a1b871b5ba7581b380b3b253a05353b1a0b150b1b781b751b031)) = box27029_4_gram17_run0 := by decide +kernel

private def box27029_4_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_4_gram17_run0.bind (run row27029Orientation.signs 17 0xb492b962b942b2818271925142314230213092b6b296329593a491a4a4b3b9a395a3))).map Grid.toRows)
private def box27029_4_gram17_run32 : Option (Grid 12) := box27029_4_gram17_run32Rows.map Grid.ofRows
private theorem box27029_4_gram17_run32_eq : (box27029_4_gram17_run0.bind (run row27029Orientation.signs 17 0xb492b962b942b2818271925142314230213092b6b296329593a491a4a4b3b9a395a3)) = box27029_4_gram17_run32 := by decide +kernel

private theorem box27029_4_gram17_run : box27029_4_gram16_left.bind (run row27029Orientation.signs 49 0xb492b962b942b2818271925142314230213092b6b296329593a491a4a4b3b9a395a3b4a3b25392533210ba75a3b493b495a4a4b3a3b1b781b751a341b43121b0a480b4105410a3b8a1b871b5ba7581b380b3b253a05353b1a0b150b1b781b751b031) = box27029_4_gram17_run32 :=
  run_from_eq row27029Orientation.signs 32 17 0xb492b962b942b2818271925142314230213092b6b296329593a491a4a4b3b9a395a3b4a3b25392533210ba75a3b493b495a4a4b3a3b1b781b751a341b43121b0a480b4105410a3b8a1b871b5ba7581b380b3b253a05353b1a0b150b1b781b751b031 box27029_4_gram17_run0_eq (box27029_4_gram17_run32_eq)

def box27029_4_gram17 : Tree 12 := .close 49 0xb492b962b942b2818271925142314230213092b6b296329593a491a4a4b3b9a395a3b4a3b25392533210ba75a3b493b495a4a4b3a3b1b781b751a341b43121b0a480b4105410a3b8a1b871b5ba7581b380b3b253a05353b1a0b150b1b781b751b031
private theorem box27029_4_gram17_checked : box27029_4_gram17.checkToFrom row27029Orientation.signs (fun _ => false) box27029_4_gram16_left = true :=
  Tree.checkToFrom_close_eq box27029_4_gram17_run (by decide +kernel)

private def box27029_4_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_4_gram16_right.bind (run row27029Orientation.signs 13 0xb1a5ba43a143a3b4a341a4b884b3b431b410b05350b1b051b031))).map Grid.toRows)
private def box27029_4_gram18_run0 : Option (Grid 12) := box27029_4_gram18_run0Rows.map Grid.ofRows
private theorem box27029_4_gram18_run0_eq : (box27029_4_gram16_right.bind (run row27029Orientation.signs 13 0xb1a5ba43a143a3b4a341a4b884b3b431b410b05350b1b051b031)) = box27029_4_gram18_run0 := by decide +kernel

private theorem box27029_4_gram18_run : box27029_4_gram16_right.bind (run row27029Orientation.signs 13 0xb1a5ba43a143a3b4a341a4b884b3b431b410b05350b1b051b031) = box27029_4_gram18_run0 :=
  box27029_4_gram18_run0_eq

def box27029_4_gram18 : Tree 12 := .close 13 0xb1a5ba43a143a3b4a341a4b884b3b431b410b05350b1b051b031
private theorem box27029_4_gram18_checked : box27029_4_gram18.checkToFrom row27029Orientation.signs (fun _ => false) box27029_4_gram16_right = true :=
  Tree.checkToFrom_close_eq box27029_4_gram18_run (by decide +kernel)

def box27029_4_gram16 : Tree 12 := .split 1 0xa3b8 1 11 (103883981419592) box27029_4_gram17 box27029_4_gram18
private theorem box27029_4_gram16_checked : box27029_4_gram16.checkToFrom row27029Orientation.signs (fun _ => false) box27029_4_gram14_right = true :=
  Tree.checkToFrom_split_eq box27029_4_gram16_run box27029_4_gram16_left_eq box27029_4_gram16_right_eq box27029_4_gram17_checked box27029_4_gram18_checked

def box27029_4_gram14 : Tree 12 := .split 1 0xb051 3 11 (-79990883837333) box27029_4_gram15 box27029_4_gram16
private theorem box27029_4_gram14_checked : box27029_4_gram14.checkToFrom row27029Orientation.signs (fun _ => false) box27029_4_gram12_right = true :=
  Tree.checkToFrom_split_eq box27029_4_gram14_run box27029_4_gram14_left_eq box27029_4_gram14_right_eq box27029_4_gram15_checked box27029_4_gram16_checked

def box27029_4_gram12 : Tree 12 := .split 2 0xa3b5b483 1 11 (92578305724749) box27029_4_gram13 box27029_4_gram14
private theorem box27029_4_gram12_checked : box27029_4_gram12.checkToFrom row27029Orientation.signs (fun _ => false) box27029_4_gram11_left = true :=
  Tree.checkToFrom_split_eq box27029_4_gram12_run box27029_4_gram12_left_eq box27029_4_gram12_right_eq box27029_4_gram13_checked box27029_4_gram14_checked

private theorem box27029_4_gram19_run : box27029_4_gram11_right.bind (run row27029Orientation.signs 0 0x0) = box27029_4_gram11_right :=
  run_from_zero row27029Orientation.signs 0 box27029_4_gram11_right

private def box27029_4_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_4_gram11_right 0 0 1 11 (92578305724749) false).map Grid.toRows)
private def box27029_4_gram19_left : Option (Grid 12) := box27029_4_gram19_leftRows.map Grid.ofRows
private theorem box27029_4_gram19_left_eq : splitChild? row27029Orientation.signs box27029_4_gram11_right 0 0 1 11 (92578305724749) false = box27029_4_gram19_left := by decide +kernel

private def box27029_4_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_4_gram11_right 0 0 1 11 (92578305724749) true).map Grid.toRows)
private def box27029_4_gram19_right : Option (Grid 12) := box27029_4_gram19_rightRows.map Grid.ofRows
private theorem box27029_4_gram19_right_eq : splitChild? row27029Orientation.signs box27029_4_gram11_right 0 0 1 11 (92578305724749) true = box27029_4_gram19_right := by decide +kernel

private def box27029_4_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_4_gram19_left.bind (run row27029Orientation.signs 32 0x432132402140321042b642314230213064a9a6b3a3b1a451632054103210a3b7ba75a17573b132b1b751502121b0b210b2a771b5ba7563b4605250b1b781b751b051b431b031))).map Grid.toRows)
private def box27029_4_gram20_run0 : Option (Grid 12) := box27029_4_gram20_run0Rows.map Grid.ofRows
private theorem box27029_4_gram20_run0_eq : (box27029_4_gram19_left.bind (run row27029Orientation.signs 32 0x432132402140321042b642314230213064a9a6b3a3b1a451632054103210a3b7ba75a17573b132b1b751502121b0b210b2a771b5ba7563b4605250b1b781b751b051b431b031)) = box27029_4_gram20_run0 := by decide +kernel

private def box27029_4_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_4_gram20_run0.bind (run row27029Orientation.signs 3 0x432132402140))).map Grid.toRows)
private def box27029_4_gram20_run32 : Option (Grid 12) := box27029_4_gram20_run32Rows.map Grid.ofRows
private theorem box27029_4_gram20_run32_eq : (box27029_4_gram20_run0.bind (run row27029Orientation.signs 3 0x432132402140)) = box27029_4_gram20_run32 := by decide +kernel

private theorem box27029_4_gram20_run : box27029_4_gram19_left.bind (run row27029Orientation.signs 35 0x432132402140321042b642314230213064a9a6b3a3b1a451632054103210a3b7ba75a17573b132b1b751502121b0b210b2a771b5ba7563b4605250b1b781b751b051b431b031) = box27029_4_gram20_run32 :=
  run_from_eq row27029Orientation.signs 32 3 0x432132402140321042b642314230213064a9a6b3a3b1a451632054103210a3b7ba75a17573b132b1b751502121b0b210b2a771b5ba7563b4605250b1b781b751b051b431b031 box27029_4_gram20_run0_eq (box27029_4_gram20_run32_eq)

def box27029_4_gram20 : Tree 12 := .close 35 0x432132402140321042b642314230213064a9a6b3a3b1a451632054103210a3b7ba75a17573b132b1b751502121b0b210b2a771b5ba7563b4605250b1b781b751b051b431b031
private theorem box27029_4_gram20_checked : box27029_4_gram20.checkToFrom row27029Orientation.signs (fun _ => false) box27029_4_gram19_left = true :=
  Tree.checkToFrom_close_eq box27029_4_gram20_run (by decide +kernel)

private def box27029_4_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_4_gram19_right.bind (run row27029Orientation.signs 7 0x32102150b43050b1b03161b5b051))).map Grid.toRows)
private def box27029_4_gram21_run0 : Option (Grid 12) := box27029_4_gram21_run0Rows.map Grid.ofRows
private theorem box27029_4_gram21_run0_eq : (box27029_4_gram19_right.bind (run row27029Orientation.signs 7 0x32102150b43050b1b03161b5b051)) = box27029_4_gram21_run0 := by decide +kernel

private theorem box27029_4_gram21_run : box27029_4_gram19_right.bind (run row27029Orientation.signs 7 0x32102150b43050b1b03161b5b051) = box27029_4_gram21_run0 :=
  box27029_4_gram21_run0_eq

private def box27029_4_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_4_gram21_run0 0 0 3 11 (-38600254564385) false).map Grid.toRows)
private def box27029_4_gram21_left : Option (Grid 12) := box27029_4_gram21_leftRows.map Grid.ofRows
private theorem box27029_4_gram21_left_eq : splitChild? row27029Orientation.signs box27029_4_gram21_run0 0 0 3 11 (-38600254564385) false = box27029_4_gram21_left := by decide +kernel

private def box27029_4_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_4_gram21_run0 0 0 3 11 (-38600254564385) true).map Grid.toRows)
private def box27029_4_gram21_right : Option (Grid 12) := box27029_4_gram21_rightRows.map Grid.ofRows
private theorem box27029_4_gram21_right_eq : splitChild? row27029Orientation.signs box27029_4_gram21_run0 0 0 3 11 (-38600254564385) true = box27029_4_gram21_right := by decide +kernel

private def box27029_4_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_4_gram21_left.bind (run row27029Orientation.signs 22 0x827121808271218082712180827121808271218071b542838043b781827121b0a3b584b381b3b253b431b031))).map Grid.toRows)
private def box27029_4_gram22_run0 : Option (Grid 12) := box27029_4_gram22_run0Rows.map Grid.ofRows
private theorem box27029_4_gram22_run0_eq : (box27029_4_gram21_left.bind (run row27029Orientation.signs 22 0x827121808271218082712180827121808271218071b542838043b781827121b0a3b584b381b3b253b431b031)) = box27029_4_gram22_run0 := by decide +kernel

private theorem box27029_4_gram22_run : box27029_4_gram21_left.bind (run row27029Orientation.signs 22 0x827121808271218082712180827121808271218071b542838043b781827121b0a3b584b381b3b253b431b031) = box27029_4_gram22_run0 :=
  box27029_4_gram22_run0_eq

private def box27029_4_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_4_gram22_run0 0 0 1 11 (103883981419592) false).map Grid.toRows)
private def box27029_4_gram22_left : Option (Grid 12) := box27029_4_gram22_leftRows.map Grid.ofRows
private theorem box27029_4_gram22_left_eq : splitChild? row27029Orientation.signs box27029_4_gram22_run0 0 0 1 11 (103883981419592) false = box27029_4_gram22_left := by decide +kernel

private def box27029_4_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_4_gram22_run0 0 0 1 11 (103883981419592) true).map Grid.toRows)
private def box27029_4_gram22_right : Option (Grid 12) := box27029_4_gram22_rightRows.map Grid.ofRows
private theorem box27029_4_gram22_right_eq : splitChild? row27029Orientation.signs box27029_4_gram22_run0 0 0 1 11 (103883981419592) true = box27029_4_gram22_right := by decide +kernel

private def box27029_4_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_4_gram22_left.bind (run row27029Orientation.signs 25 0x92b69254b9a395a39253a3b1a34142315410b210321095baa4b8a3b8a1b8a3b773b5ba7593b453b150b1b781b751b431b031))).map Grid.toRows)
private def box27029_4_gram23_run0 : Option (Grid 12) := box27029_4_gram23_run0Rows.map Grid.ofRows
private theorem box27029_4_gram23_run0_eq : (box27029_4_gram22_left.bind (run row27029Orientation.signs 25 0x92b69254b9a395a39253a3b1a34142315410b210321095baa4b8a3b8a1b8a3b773b5ba7593b453b150b1b781b751b431b031)) = box27029_4_gram23_run0 := by decide +kernel

private theorem box27029_4_gram23_run : box27029_4_gram22_left.bind (run row27029Orientation.signs 25 0x92b69254b9a395a39253a3b1a34142315410b210321095baa4b8a3b8a1b8a3b773b5ba7593b453b150b1b781b751b431b031) = box27029_4_gram23_run0 :=
  box27029_4_gram23_run0_eq

def box27029_4_gram23 : Tree 12 := .close 25 0x92b69254b9a395a39253a3b1a34142315410b210321095baa4b8a3b8a1b8a3b773b5ba7593b453b150b1b781b751b431b031
private theorem box27029_4_gram23_checked : box27029_4_gram23.checkToFrom row27029Orientation.signs (fun _ => false) box27029_4_gram22_left = true :=
  Tree.checkToFrom_close_eq box27029_4_gram23_run (by decide +kernel)

private def box27029_4_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_4_gram22_right.bind (run row27029Orientation.signs 32 0x4230321042a992b6a294925495b3a4b3b9a3ba53b253a25132414231542121403210a3b892b642b6ba75a3b4b9a3b2539253b781a34142312180321064a9a4b8a3b8a1b8a3b773b5ba7593b484b354b381b373b153b1b7818271b4312180))).map Grid.toRows)
private def box27029_4_gram24_run0 : Option (Grid 12) := box27029_4_gram24_run0Rows.map Grid.ofRows
private theorem box27029_4_gram24_run0_eq : (box27029_4_gram22_right.bind (run row27029Orientation.signs 32 0x4230321042a992b6a294925495b3a4b3b9a3ba53b253a25132414231542121403210a3b892b642b6ba75a3b4b9a3b2539253b781a34142312180321064a9a4b8a3b8a1b8a3b773b5ba7593b484b354b381b373b153b1b7818271b4312180)) = box27029_4_gram24_run0 := by decide +kernel

private def box27029_4_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_4_gram24_run0.bind (run row27029Orientation.signs 15 0x4230321042a992b6a294925495b3a4b3b9a3ba53b253a251324142315421))).map Grid.toRows)
private def box27029_4_gram24_run32 : Option (Grid 12) := box27029_4_gram24_run32Rows.map Grid.ofRows
private theorem box27029_4_gram24_run32_eq : (box27029_4_gram24_run0.bind (run row27029Orientation.signs 15 0x4230321042a992b6a294925495b3a4b3b9a3ba53b253a251324142315421)) = box27029_4_gram24_run32 := by decide +kernel

private theorem box27029_4_gram24_run : box27029_4_gram22_right.bind (run row27029Orientation.signs 47 0x4230321042a992b6a294925495b3a4b3b9a3ba53b253a25132414231542121403210a3b892b642b6ba75a3b4b9a3b2539253b781a34142312180321064a9a4b8a3b8a1b8a3b773b5ba7593b484b354b381b373b153b1b7818271b4312180) = box27029_4_gram24_run32 :=
  run_from_eq row27029Orientation.signs 32 15 0x4230321042a992b6a294925495b3a4b3b9a3ba53b253a25132414231542121403210a3b892b642b6ba75a3b4b9a3b2539253b781a34142312180321064a9a4b8a3b8a1b8a3b773b5ba7593b484b354b381b373b153b1b7818271b4312180 box27029_4_gram24_run0_eq (box27029_4_gram24_run32_eq)

def box27029_4_gram24 : Tree 12 := .close 47 0x4230321042a992b6a294925495b3a4b3b9a3ba53b253a25132414231542121403210a3b892b642b6ba75a3b4b9a3b2539253b781a34142312180321064a9a4b8a3b8a1b8a3b773b5ba7593b484b354b381b373b153b1b7818271b4312180
private theorem box27029_4_gram24_checked : box27029_4_gram24.checkToFrom row27029Orientation.signs (fun _ => false) box27029_4_gram22_right = true :=
  Tree.checkToFrom_close_eq box27029_4_gram24_run (by decide +kernel)

def box27029_4_gram22 : Tree 12 := .split 22 0x827121808271218082712180827121808271218071b542838043b781827121b0a3b584b381b3b253b431b031 1 11 (103883981419592) box27029_4_gram23 box27029_4_gram24
private theorem box27029_4_gram22_checked : box27029_4_gram22.checkToFrom row27029Orientation.signs (fun _ => false) box27029_4_gram21_left = true :=
  Tree.checkToFrom_split_eq box27029_4_gram22_run box27029_4_gram22_left_eq box27029_4_gram22_right_eq box27029_4_gram23_checked box27029_4_gram24_checked

private def box27029_4_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_4_gram21_right.bind (run row27029Orientation.signs 32 0x429692b464b3b96363524231214032104296b26565b364b39253635242312180321095ba92b665b382b3b94321806320321082b332802180321093b482b3b943804365b18271425161b021805410b21093b463b484b382b380b3b253605253b150b1b431b031))).map Grid.toRows)
private def box27029_4_gram25_run0 : Option (Grid 12) := box27029_4_gram25_run0Rows.map Grid.ofRows
private theorem box27029_4_gram25_run0_eq : (box27029_4_gram21_right.bind (run row27029Orientation.signs 32 0x429692b464b3b96363524231214032104296b26565b364b39253635242312180321095ba92b665b382b3b94321806320321082b332802180321093b482b3b943804365b18271425161b021805410b21093b463b484b382b380b3b253605253b150b1b431b031)) = box27029_4_gram25_run0 := by decide +kernel

private def box27029_4_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_4_gram25_run0.bind (run row27029Orientation.signs 19 0x429692b464b3b96363524231214032104296b26565b364b39253635242312180321095ba92b6))).map Grid.toRows)
private def box27029_4_gram25_run32 : Option (Grid 12) := box27029_4_gram25_run32Rows.map Grid.ofRows
private theorem box27029_4_gram25_run32_eq : (box27029_4_gram25_run0.bind (run row27029Orientation.signs 19 0x429692b464b3b96363524231214032104296b26565b364b39253635242312180321095ba92b6)) = box27029_4_gram25_run32 := by decide +kernel

private theorem box27029_4_gram25_run : box27029_4_gram21_right.bind (run row27029Orientation.signs 51 0x429692b464b3b96363524231214032104296b26565b364b39253635242312180321095ba92b665b382b3b94321806320321082b332802180321093b482b3b943804365b18271425161b021805410b21093b463b484b382b380b3b253605253b150b1b431b031) = box27029_4_gram25_run32 :=
  run_from_eq row27029Orientation.signs 32 19 0x429692b464b3b96363524231214032104296b26565b364b39253635242312180321095ba92b665b382b3b94321806320321082b332802180321093b482b3b943804365b18271425161b021805410b21093b463b484b382b380b3b253605253b150b1b431b031 box27029_4_gram25_run0_eq (box27029_4_gram25_run32_eq)

def box27029_4_gram25 : Tree 12 := .close 51 0x429692b464b3b96363524231214032104296b26565b364b39253635242312180321095ba92b665b382b3b94321806320321082b332802180321093b482b3b943804365b18271425161b021805410b21093b463b484b382b380b3b253605253b150b1b431b031
private theorem box27029_4_gram25_checked : box27029_4_gram25.checkToFrom row27029Orientation.signs (fun _ => false) box27029_4_gram21_right = true :=
  Tree.checkToFrom_close_eq box27029_4_gram25_run (by decide +kernel)

def box27029_4_gram21 : Tree 12 := .split 7 0x32102150b43050b1b03161b5b051 3 11 (-38600254564385) box27029_4_gram22 box27029_4_gram25
private theorem box27029_4_gram21_checked : box27029_4_gram21.checkToFrom row27029Orientation.signs (fun _ => false) box27029_4_gram19_right = true :=
  Tree.checkToFrom_split_eq box27029_4_gram21_run box27029_4_gram21_left_eq box27029_4_gram21_right_eq box27029_4_gram22_checked box27029_4_gram25_checked

def box27029_4_gram19 : Tree 12 := .split 0 0x0 1 11 (92578305724749) box27029_4_gram20 box27029_4_gram21
private theorem box27029_4_gram19_checked : box27029_4_gram19.checkToFrom row27029Orientation.signs (fun _ => false) box27029_4_gram11_right = true :=
  Tree.checkToFrom_split_eq box27029_4_gram19_run box27029_4_gram19_left_eq box27029_4_gram19_right_eq box27029_4_gram20_checked box27029_4_gram21_checked

def box27029_4_gram11 : Tree 12 := .split 2 0xb451b051 3 11 (-59295569200859) box27029_4_gram12 box27029_4_gram19
private theorem box27029_4_gram11_checked : box27029_4_gram11.checkToFrom row27029Orientation.signs (fun _ => false) box27029_4_gram9_right = true :=
  Tree.checkToFrom_split_eq box27029_4_gram11_run box27029_4_gram11_left_eq box27029_4_gram11_right_eq box27029_4_gram12_checked box27029_4_gram19_checked

def box27029_4_gram9 : Tree 12 := .split 0 0x0 1 11 (69966954335064) box27029_4_gram10 box27029_4_gram11
private theorem box27029_4_gram9_checked : box27029_4_gram9.checkToFrom row27029Orientation.signs (fun _ => false) box27029_4_gram1_right = true :=
  Tree.checkToFrom_split_eq box27029_4_gram9_run box27029_4_gram9_left_eq box27029_4_gram9_right_eq box27029_4_gram10_checked box27029_4_gram11_checked

def box27029_4_gram1 : Tree 12 := .split 2 0xa051a1b5 3 11 (-100686198473807) box27029_4_gram2 box27029_4_gram9
theorem box27029_4_gram1_checked : box27029_4_gram1.checkToFrom row27029Orientation.signs (fun _ => false) box27029_4_gram0_left = true :=
  Tree.checkToFrom_split_eq box27029_4_gram1_run box27029_4_gram1_left_eq box27029_4_gram1_right_eq box27029_4_gram2_checked box27029_4_gram9_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
