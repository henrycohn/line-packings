module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part111.Row27029Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part111.Row27029Box11.Bounds

/-! # Gram checks for row 27029 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27029_11_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_11_gram1_left.bind (run row27029Orientation.signs 6 0xa0537031a3b873b8b483b753))).map Grid.toRows)
private def box27029_11_gram2_run0 : Option (Grid 12) := box27029_11_gram2_run0Rows.map Grid.ofRows
private theorem box27029_11_gram2_run0_eq : (box27029_11_gram1_left.bind (run row27029Orientation.signs 6 0xa0537031a3b873b8b483b753)) = box27029_11_gram2_run0 := by decide +kernel

private theorem box27029_11_gram2_run : box27029_11_gram1_left.bind (run row27029Orientation.signs 6 0xa0537031a3b873b8b483b753) = box27029_11_gram2_run0 :=
  box27029_11_gram2_run0_eq

private def box27029_11_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_11_gram2_run0 0 0 1 11 (81733044905104) false).map Grid.toRows)
private def box27029_11_gram2_left : Option (Grid 12) := box27029_11_gram2_leftRows.map Grid.ofRows
private theorem box27029_11_gram2_left_eq : splitChild? row27029Orientation.signs box27029_11_gram2_run0 0 0 1 11 (81733044905104) false = box27029_11_gram2_left := by decide +kernel

private def box27029_11_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_11_gram2_run0 0 0 1 11 (81733044905104) true).map Grid.toRows)
private def box27029_11_gram2_right : Option (Grid 12) := box27029_11_gram2_rightRows.map Grid.ofRows
private theorem box27029_11_gram2_right_eq : splitChild? row27029Orientation.signs box27029_11_gram2_run0 0 0 1 11 (81733044905104) true = box27029_11_gram2_right := by decide +kernel

private def box27029_11_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_11_gram2_left.bind (run row27029Orientation.signs 18 0xa341a431a4b8a3b8a175b4a1b4718471a4517431741073b8a1b571b5ba75b175b781b751))).map Grid.toRows)
private def box27029_11_gram3_run0 : Option (Grid 12) := box27029_11_gram3_run0Rows.map Grid.ofRows
private theorem box27029_11_gram3_run0_eq : (box27029_11_gram2_left.bind (run row27029Orientation.signs 18 0xa341a431a4b8a3b8a175b4a1b4718471a4517431741073b8a1b571b5ba75b175b781b751)) = box27029_11_gram3_run0 := by decide +kernel

private theorem box27029_11_gram3_run : box27029_11_gram2_left.bind (run row27029Orientation.signs 18 0xa341a431a4b8a3b8a175b4a1b4718471a4517431741073b8a1b571b5ba75b175b781b751) = box27029_11_gram3_run0 :=
  box27029_11_gram3_run0_eq

def box27029_11_gram3 : Tree 12 := .close 18 0xa341a431a4b8a3b8a175b4a1b4718471a4517431741073b8a1b571b5ba75b175b781b751
private theorem box27029_11_gram3_checked : box27029_11_gram3.checkToFrom row27029Orientation.signs (fun _ => false) box27029_11_gram2_left = true :=
  Tree.checkToFrom_close_eq box27029_11_gram3_run (by decide +kernel)

private def box27029_11_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_11_gram2_right.bind (run row27029Orientation.signs 1 0xb051))).map Grid.toRows)
private def box27029_11_gram4_run0 : Option (Grid 12) := box27029_11_gram4_run0Rows.map Grid.ofRows
private theorem box27029_11_gram4_run0_eq : (box27029_11_gram2_right.bind (run row27029Orientation.signs 1 0xb051)) = box27029_11_gram4_run0 := by decide +kernel

private theorem box27029_11_gram4_run : box27029_11_gram2_right.bind (run row27029Orientation.signs 1 0xb051) = box27029_11_gram4_run0 :=
  box27029_11_gram4_run0_eq

private def box27029_11_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_11_gram4_run0 0 0 3 11 (-133678086045055) false).map Grid.toRows)
private def box27029_11_gram4_left : Option (Grid 12) := box27029_11_gram4_leftRows.map Grid.ofRows
private theorem box27029_11_gram4_left_eq : splitChild? row27029Orientation.signs box27029_11_gram4_run0 0 0 3 11 (-133678086045055) false = box27029_11_gram4_left := by decide +kernel

private def box27029_11_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_11_gram4_run0 0 0 3 11 (-133678086045055) true).map Grid.toRows)
private def box27029_11_gram4_right : Option (Grid 12) := box27029_11_gram4_rightRows.map Grid.ofRows
private theorem box27029_11_gram4_right_eq : splitChild? row27029Orientation.signs box27029_11_gram4_run0 0 0 3 11 (-133678086045055) true = box27029_11_gram4_right := by decide +kernel

private def box27029_11_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_11_gram4_left.bind (run row27029Orientation.signs 1 0xb031))).map Grid.toRows)
private def box27029_11_gram5_run0 : Option (Grid 12) := box27029_11_gram5_run0Rows.map Grid.ofRows
private theorem box27029_11_gram5_run0_eq : (box27029_11_gram4_left.bind (run row27029Orientation.signs 1 0xb031)) = box27029_11_gram5_run0 := by decide +kernel

private theorem box27029_11_gram5_run : box27029_11_gram4_left.bind (run row27029Orientation.signs 1 0xb031) = box27029_11_gram5_run0 :=
  box27029_11_gram5_run0_eq

def box27029_11_gram5 : Tree 12 := .close 1 0xb031
private theorem box27029_11_gram5_checked : box27029_11_gram5.checkToFrom row27029Orientation.signs (fun _ => false) box27029_11_gram4_left = true :=
  Tree.checkToFrom_close_eq box27029_11_gram5_run (by decide +kernel)

private def box27029_11_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_11_gram4_right.bind (run row27029Orientation.signs 1 0xa051))).map Grid.toRows)
private def box27029_11_gram6_run0 : Option (Grid 12) := box27029_11_gram6_run0Rows.map Grid.ofRows
private theorem box27029_11_gram6_run0_eq : (box27029_11_gram4_right.bind (run row27029Orientation.signs 1 0xa051)) = box27029_11_gram6_run0 := by decide +kernel

private theorem box27029_11_gram6_run : box27029_11_gram4_right.bind (run row27029Orientation.signs 1 0xa051) = box27029_11_gram6_run0 :=
  box27029_11_gram6_run0_eq

private def box27029_11_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_11_gram6_run0 0 0 1 11 (102814389757871) false).map Grid.toRows)
private def box27029_11_gram6_left : Option (Grid 12) := box27029_11_gram6_leftRows.map Grid.ofRows
private theorem box27029_11_gram6_left_eq : splitChild? row27029Orientation.signs box27029_11_gram6_run0 0 0 1 11 (102814389757871) false = box27029_11_gram6_left := by decide +kernel

private def box27029_11_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_11_gram6_run0 0 0 1 11 (102814389757871) true).map Grid.toRows)
private def box27029_11_gram6_right : Option (Grid 12) := box27029_11_gram6_rightRows.map Grid.ofRows
private theorem box27029_11_gram6_right_eq : splitChild? row27029Orientation.signs box27029_11_gram6_run0 0 0 1 11 (102814389757871) true = box27029_11_gram6_right := by decide +kernel

private def box27029_11_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_11_gram6_left.bind (run row27029Orientation.signs 7 0xa0b1a051b041b4a0a1b550b1b031))).map Grid.toRows)
private def box27029_11_gram7_run0 : Option (Grid 12) := box27029_11_gram7_run0Rows.map Grid.ofRows
private theorem box27029_11_gram7_run0_eq : (box27029_11_gram6_left.bind (run row27029Orientation.signs 7 0xa0b1a051b041b4a0a1b550b1b031)) = box27029_11_gram7_run0 := by decide +kernel

private theorem box27029_11_gram7_run : box27029_11_gram6_left.bind (run row27029Orientation.signs 7 0xa0b1a051b041b4a0a1b550b1b031) = box27029_11_gram7_run0 :=
  box27029_11_gram7_run0_eq

private def box27029_11_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_11_gram7_run0 0 0 3 11 (-115647733438396) false).map Grid.toRows)
private def box27029_11_gram7_left : Option (Grid 12) := box27029_11_gram7_leftRows.map Grid.ofRows
private theorem box27029_11_gram7_left_eq : splitChild? row27029Orientation.signs box27029_11_gram7_run0 0 0 3 11 (-115647733438396) false = box27029_11_gram7_left := by decide +kernel

private def box27029_11_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_11_gram7_run0 0 0 3 11 (-115647733438396) true).map Grid.toRows)
private def box27029_11_gram7_right : Option (Grid 12) := box27029_11_gram7_rightRows.map Grid.ofRows
private theorem box27029_11_gram7_right_eq : splitChild? row27029Orientation.signs box27029_11_gram7_run0 0 0 3 11 (-115647733438396) true = box27029_11_gram7_right := by decide +kernel

private def box27029_11_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_11_gram7_left.bind (run row27029Orientation.signs 10 0xa341a140a4b8a0b484b3b483b043b041b431b4a0))).map Grid.toRows)
private def box27029_11_gram8_run0 : Option (Grid 12) := box27029_11_gram8_run0Rows.map Grid.ofRows
private theorem box27029_11_gram8_run0_eq : (box27029_11_gram7_left.bind (run row27029Orientation.signs 10 0xa341a140a4b8a0b484b3b483b043b041b431b4a0)) = box27029_11_gram8_run0 := by decide +kernel

private theorem box27029_11_gram8_run : box27029_11_gram7_left.bind (run row27029Orientation.signs 10 0xa341a140a4b8a0b484b3b483b043b041b431b4a0) = box27029_11_gram8_run0 :=
  box27029_11_gram8_run0_eq

def box27029_11_gram8 : Tree 12 := .close 10 0xa341a140a4b8a0b484b3b483b043b041b431b4a0
private theorem box27029_11_gram8_checked : box27029_11_gram8.checkToFrom row27029Orientation.signs (fun _ => false) box27029_11_gram7_left = true :=
  Tree.checkToFrom_close_eq box27029_11_gram8_run (by decide +kernel)

private def box27029_11_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_11_gram7_right.bind (run row27029Orientation.signs 8 0xa341a431a143a341a4b884b3b431b4a0))).map Grid.toRows)
private def box27029_11_gram9_run0 : Option (Grid 12) := box27029_11_gram9_run0Rows.map Grid.ofRows
private theorem box27029_11_gram9_run0_eq : (box27029_11_gram7_right.bind (run row27029Orientation.signs 8 0xa341a431a143a341a4b884b3b431b4a0)) = box27029_11_gram9_run0 := by decide +kernel

private theorem box27029_11_gram9_run : box27029_11_gram7_right.bind (run row27029Orientation.signs 8 0xa341a431a143a341a4b884b3b431b4a0) = box27029_11_gram9_run0 :=
  box27029_11_gram9_run0_eq

def box27029_11_gram9 : Tree 12 := .close 8 0xa341a431a143a341a4b884b3b431b4a0
private theorem box27029_11_gram9_checked : box27029_11_gram9.checkToFrom row27029Orientation.signs (fun _ => false) box27029_11_gram7_right = true :=
  Tree.checkToFrom_close_eq box27029_11_gram9_run (by decide +kernel)

def box27029_11_gram7 : Tree 12 := .split 7 0xa0b1a051b041b4a0a1b550b1b031 3 11 (-115647733438396) box27029_11_gram8 box27029_11_gram9
private theorem box27029_11_gram7_checked : box27029_11_gram7.checkToFrom row27029Orientation.signs (fun _ => false) box27029_11_gram6_left = true :=
  Tree.checkToFrom_split_eq box27029_11_gram7_run box27029_11_gram7_left_eq box27029_11_gram7_right_eq box27029_11_gram8_checked box27029_11_gram9_checked

private def box27029_11_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_11_gram6_right.bind (run row27029Orientation.signs 8 0xa143a341a4b0a140a0b4b051b431b031))).map Grid.toRows)
private def box27029_11_gram10_run0 : Option (Grid 12) := box27029_11_gram10_run0Rows.map Grid.ofRows
private theorem box27029_11_gram10_run0_eq : (box27029_11_gram6_right.bind (run row27029Orientation.signs 8 0xa143a341a4b0a140a0b4b051b431b031)) = box27029_11_gram10_run0 := by decide +kernel

private theorem box27029_11_gram10_run : box27029_11_gram6_right.bind (run row27029Orientation.signs 8 0xa143a341a4b0a140a0b4b051b431b031) = box27029_11_gram10_run0 :=
  box27029_11_gram10_run0_eq

def box27029_11_gram10 : Tree 12 := .close 8 0xa143a341a4b0a140a0b4b051b431b031
private theorem box27029_11_gram10_checked : box27029_11_gram10.checkToFrom row27029Orientation.signs (fun _ => false) box27029_11_gram6_right = true :=
  Tree.checkToFrom_close_eq box27029_11_gram10_run (by decide +kernel)

def box27029_11_gram6 : Tree 12 := .split 1 0xa051 1 11 (102814389757871) box27029_11_gram7 box27029_11_gram10
private theorem box27029_11_gram6_checked : box27029_11_gram6.checkToFrom row27029Orientation.signs (fun _ => false) box27029_11_gram4_right = true :=
  Tree.checkToFrom_split_eq box27029_11_gram6_run box27029_11_gram6_left_eq box27029_11_gram6_right_eq box27029_11_gram7_checked box27029_11_gram10_checked

def box27029_11_gram4 : Tree 12 := .split 1 0xb051 3 11 (-133678086045055) box27029_11_gram5 box27029_11_gram6
private theorem box27029_11_gram4_checked : box27029_11_gram4.checkToFrom row27029Orientation.signs (fun _ => false) box27029_11_gram2_right = true :=
  Tree.checkToFrom_split_eq box27029_11_gram4_run box27029_11_gram4_left_eq box27029_11_gram4_right_eq box27029_11_gram5_checked box27029_11_gram6_checked

def box27029_11_gram2 : Tree 12 := .split 6 0xa0537031a3b873b8b483b753 1 11 (81733044905104) box27029_11_gram3 box27029_11_gram4
theorem box27029_11_gram2_checked : box27029_11_gram2.checkToFrom row27029Orientation.signs (fun _ => false) box27029_11_gram1_left = true :=
  Tree.checkToFrom_split_eq box27029_11_gram2_run box27029_11_gram2_left_eq box27029_11_gram2_right_eq box27029_11_gram3_checked box27029_11_gram4_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
