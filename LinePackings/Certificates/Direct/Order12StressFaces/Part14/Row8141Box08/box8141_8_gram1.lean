module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8141Box08.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8141Box08.Bounds

/-! # Gram checks for row 8141 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box8141_8_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_8_gram0_left.bind (run row8141Orientation.signs 2 0x76b9b194))).map Grid.toRows)
private def box8141_8_gram1_run0 : Option (Grid 12) := box8141_8_gram1_run0Rows.map Grid.ofRows
private theorem box8141_8_gram1_run0_eq : (box8141_8_gram0_left.bind (run row8141Orientation.signs 2 0x76b9b194)) = box8141_8_gram1_run0 := by decide +kernel

private theorem box8141_8_gram1_run : box8141_8_gram0_left.bind (run row8141Orientation.signs 2 0x76b9b194) = box8141_8_gram1_run0 :=
  box8141_8_gram1_run0_eq

private def box8141_8_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_8_gram1_run0 0 0 1 7 (80056553395009) false).map Grid.toRows)
private def box8141_8_gram1_left : Option (Grid 12) := box8141_8_gram1_leftRows.map Grid.ofRows
private theorem box8141_8_gram1_left_eq : splitChild? row8141Orientation.signs box8141_8_gram1_run0 0 0 1 7 (80056553395009) false = box8141_8_gram1_left := by decide +kernel

private def box8141_8_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_8_gram1_run0 0 0 1 7 (80056553395009) true).map Grid.toRows)
private def box8141_8_gram1_right : Option (Grid 12) := box8141_8_gram1_rightRows.map Grid.ofRows
private theorem box8141_8_gram1_right_eq : splitChild? row8141Orientation.signs box8141_8_gram1_run0 0 0 1 7 (80056553395009) true = box8141_8_gram1_right := by decide +kernel

private def box8141_8_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_8_gram1_left.bind (run row8141Orientation.signs 5 0x76b996b7321076b996b7))).map Grid.toRows)
private def box8141_8_gram2_run0 : Option (Grid 12) := box8141_8_gram2_run0Rows.map Grid.ofRows
private theorem box8141_8_gram2_run0_eq : (box8141_8_gram1_left.bind (run row8141Orientation.signs 5 0x76b996b7321076b996b7)) = box8141_8_gram2_run0 := by decide +kernel

private theorem box8141_8_gram2_run : box8141_8_gram1_left.bind (run row8141Orientation.signs 5 0x76b996b7321076b996b7) = box8141_8_gram2_run0 :=
  box8141_8_gram2_run0_eq

private def box8141_8_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_8_gram2_run0 0 0 1 9 (76424757007964) false).map Grid.toRows)
private def box8141_8_gram2_left : Option (Grid 12) := box8141_8_gram2_leftRows.map Grid.ofRows
private theorem box8141_8_gram2_left_eq : splitChild? row8141Orientation.signs box8141_8_gram2_run0 0 0 1 9 (76424757007964) false = box8141_8_gram2_left := by decide +kernel

private def box8141_8_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_8_gram2_run0 0 0 1 9 (76424757007964) true).map Grid.toRows)
private def box8141_8_gram2_right : Option (Grid 12) := box8141_8_gram2_rightRows.map Grid.ofRows
private theorem box8141_8_gram2_right_eq : splitChild? row8141Orientation.signs box8141_8_gram2_run0 0 0 1 9 (76424757007964) true = box8141_8_gram2_right := by decide +kernel

private def box8141_8_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_8_gram2_left.bind (run row8141Orientation.signs 6 0x967176b996b7769196719641))).map Grid.toRows)
private def box8141_8_gram3_run0 : Option (Grid 12) := box8141_8_gram3_run0Rows.map Grid.ofRows
private theorem box8141_8_gram3_run0_eq : (box8141_8_gram2_left.bind (run row8141Orientation.signs 6 0x967176b996b7769196719641)) = box8141_8_gram3_run0 := by decide +kernel

private theorem box8141_8_gram3_run : box8141_8_gram2_left.bind (run row8141Orientation.signs 6 0x967176b996b7769196719641) = box8141_8_gram3_run0 :=
  box8141_8_gram3_run0_eq

def box8141_8_gram3 : Tree 12 := .close 6 0x967176b996b7769196719641
private theorem box8141_8_gram3_checked : box8141_8_gram3.checkToFrom row8141Orientation.signs (fun _ => false) box8141_8_gram2_left = true :=
  Tree.checkToFrom_close_eq box8141_8_gram3_run (by decide +kernel)

private def box8141_8_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_8_gram2_right.bind (run row8141Orientation.signs 1 0xb194))).map Grid.toRows)
private def box8141_8_gram4_run0 : Option (Grid 12) := box8141_8_gram4_run0Rows.map Grid.ofRows
private theorem box8141_8_gram4_run0_eq : (box8141_8_gram2_right.bind (run row8141Orientation.signs 1 0xb194)) = box8141_8_gram4_run0 := by decide +kernel

private theorem box8141_8_gram4_run : box8141_8_gram2_right.bind (run row8141Orientation.signs 1 0xb194) = box8141_8_gram4_run0 :=
  box8141_8_gram4_run0_eq

private def box8141_8_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_8_gram4_run0 0 0 1 7 (51143793896550) false).map Grid.toRows)
private def box8141_8_gram4_left : Option (Grid 12) := box8141_8_gram4_leftRows.map Grid.ofRows
private theorem box8141_8_gram4_left_eq : splitChild? row8141Orientation.signs box8141_8_gram4_run0 0 0 1 7 (51143793896550) false = box8141_8_gram4_left := by decide +kernel

private def box8141_8_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_8_gram4_run0 0 0 1 7 (51143793896550) true).map Grid.toRows)
private def box8141_8_gram4_right : Option (Grid 12) := box8141_8_gram4_rightRows.map Grid.ofRows
private theorem box8141_8_gram4_right_eq : splitChild? row8141Orientation.signs box8141_8_gram4_run0 0 0 1 7 (51143793896550) true = box8141_8_gram4_right := by decide +kernel

private def box8141_8_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_8_gram4_left.bind (run row8141Orientation.signs 10 0x97b67691967176b996b77691967176b996b1b197))).map Grid.toRows)
private def box8141_8_gram5_run0 : Option (Grid 12) := box8141_8_gram5_run0Rows.map Grid.ofRows
private theorem box8141_8_gram5_run0_eq : (box8141_8_gram4_left.bind (run row8141Orientation.signs 10 0x97b67691967176b996b77691967176b996b1b197)) = box8141_8_gram5_run0 := by decide +kernel

private theorem box8141_8_gram5_run : box8141_8_gram4_left.bind (run row8141Orientation.signs 10 0x97b67691967176b996b77691967176b996b1b197) = box8141_8_gram5_run0 :=
  box8141_8_gram5_run0_eq

def box8141_8_gram5 : Tree 12 := .close 10 0x97b67691967176b996b77691967176b996b1b197
private theorem box8141_8_gram5_checked : box8141_8_gram5.checkToFrom row8141Orientation.signs (fun _ => false) box8141_8_gram4_left = true :=
  Tree.checkToFrom_close_eq box8141_8_gram5_run (by decide +kernel)

private def box8141_8_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_8_gram4_right.bind (run row8141Orientation.signs 8 0x9041214051b8b1739073437140717031))).map Grid.toRows)
private def box8141_8_gram6_run0 : Option (Grid 12) := box8141_8_gram6_run0Rows.map Grid.ofRows
private theorem box8141_8_gram6_run0_eq : (box8141_8_gram4_right.bind (run row8141Orientation.signs 8 0x9041214051b8b1739073437140717031)) = box8141_8_gram6_run0 := by decide +kernel

private theorem box8141_8_gram6_run : box8141_8_gram4_right.bind (run row8141Orientation.signs 8 0x9041214051b8b1739073437140717031) = box8141_8_gram6_run0 :=
  box8141_8_gram6_run0_eq

private def box8141_8_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_8_gram6_run0 0 0 1 9 (98206098556788) false).map Grid.toRows)
private def box8141_8_gram6_left : Option (Grid 12) := box8141_8_gram6_leftRows.map Grid.ofRows
private theorem box8141_8_gram6_left_eq : splitChild? row8141Orientation.signs box8141_8_gram6_run0 0 0 1 9 (98206098556788) false = box8141_8_gram6_left := by decide +kernel

private def box8141_8_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_8_gram6_run0 0 0 1 9 (98206098556788) true).map Grid.toRows)
private def box8141_8_gram6_right : Option (Grid 12) := box8141_8_gram6_rightRows.map Grid.ofRows
private theorem box8141_8_gram6_right_eq : splitChild? row8141Orientation.signs box8141_8_gram6_run0 0 0 1 9 (98206098556788) true = box8141_8_gram6_right := by decide +kernel

private def box8141_8_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_8_gram6_left.bind (run row8141Orientation.signs 4 0x1073709190419031))).map Grid.toRows)
private def box8141_8_gram7_run0 : Option (Grid 12) := box8141_8_gram7_run0Rows.map Grid.ofRows
private theorem box8141_8_gram7_run0_eq : (box8141_8_gram6_left.bind (run row8141Orientation.signs 4 0x1073709190419031)) = box8141_8_gram7_run0 := by decide +kernel

private theorem box8141_8_gram7_run : box8141_8_gram6_left.bind (run row8141Orientation.signs 4 0x1073709190419031) = box8141_8_gram7_run0 :=
  box8141_8_gram7_run0_eq

def box8141_8_gram7 : Tree 12 := .close 4 0x1073709190419031
private theorem box8141_8_gram7_checked : box8141_8_gram7.checkToFrom row8141Orientation.signs (fun _ => false) box8141_8_gram6_left = true :=
  Tree.checkToFrom_close_eq box8141_8_gram7_run (by decide +kernel)

private def box8141_8_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_8_gram6_right.bind (run row8141Orientation.signs 32 0xb19882b672b6b27681b5b2a5a285b17376b1b321519882b6b27681b5b17376b1b3212170b19872b681b5b2a5a285b173b3212170b19882b672b6b27681b5b2a5a28576b182b6b276519072403240b1984391509140919031))).map Grid.toRows)
private def box8141_8_gram8_run0 : Option (Grid 12) := box8141_8_gram8_run0Rows.map Grid.ofRows
private theorem box8141_8_gram8_run0_eq : (box8141_8_gram6_right.bind (run row8141Orientation.signs 32 0xb19882b672b6b27681b5b2a5a285b17376b1b321519882b6b27681b5b17376b1b3212170b19872b681b5b2a5a285b173b3212170b19882b672b6b27681b5b2a5a28576b182b6b276519072403240b1984391509140919031)) = box8141_8_gram8_run0 := by decide +kernel

private def box8141_8_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_8_gram8_run0.bind (run row8141Orientation.signs 12 0xb19882b672b6b27681b5b2a5a285b17376b1b321519882b6))).map Grid.toRows)
private def box8141_8_gram8_run32 : Option (Grid 12) := box8141_8_gram8_run32Rows.map Grid.ofRows
private theorem box8141_8_gram8_run32_eq : (box8141_8_gram8_run0.bind (run row8141Orientation.signs 12 0xb19882b672b6b27681b5b2a5a285b17376b1b321519882b6)) = box8141_8_gram8_run32 := by decide +kernel

private theorem box8141_8_gram8_run : box8141_8_gram6_right.bind (run row8141Orientation.signs 44 0xb19882b672b6b27681b5b2a5a285b17376b1b321519882b6b27681b5b17376b1b3212170b19872b681b5b2a5a285b173b3212170b19882b672b6b27681b5b2a5a28576b182b6b276519072403240b1984391509140919031) = box8141_8_gram8_run32 :=
  run_from_eq row8141Orientation.signs 32 12 0xb19882b672b6b27681b5b2a5a285b17376b1b321519882b6b27681b5b17376b1b3212170b19872b681b5b2a5a285b173b3212170b19882b672b6b27681b5b2a5a28576b182b6b276519072403240b1984391509140919031 box8141_8_gram8_run0_eq (box8141_8_gram8_run32_eq)

private def box8141_8_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_8_gram8_run32 0 0 1 7 (65600173645779) false).map Grid.toRows)
private def box8141_8_gram8_left : Option (Grid 12) := box8141_8_gram8_leftRows.map Grid.ofRows
private theorem box8141_8_gram8_left_eq : splitChild? row8141Orientation.signs box8141_8_gram8_run32 0 0 1 7 (65600173645779) false = box8141_8_gram8_left := by decide +kernel

private def box8141_8_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_8_gram8_run32 0 0 1 7 (65600173645779) true).map Grid.toRows)
private def box8141_8_gram8_right : Option (Grid 12) := box8141_8_gram8_rightRows.map Grid.ofRows
private theorem box8141_8_gram8_right_eq : splitChild? row8141Orientation.signs box8141_8_gram8_run32 0 0 1 7 (65600173645779) true = box8141_8_gram8_right := by decide +kernel

private def box8141_8_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_8_gram8_left.bind (run row8141Orientation.signs 4 0x1094907140717031))).map Grid.toRows)
private def box8141_8_gram9_run0 : Option (Grid 12) := box8141_8_gram9_run0Rows.map Grid.ofRows
private theorem box8141_8_gram9_run0_eq : (box8141_8_gram8_left.bind (run row8141Orientation.signs 4 0x1094907140717031)) = box8141_8_gram9_run0 := by decide +kernel

private theorem box8141_8_gram9_run : box8141_8_gram8_left.bind (run row8141Orientation.signs 4 0x1094907140717031) = box8141_8_gram9_run0 :=
  box8141_8_gram9_run0_eq

def box8141_8_gram9 : Tree 12 := .close 4 0x1094907140717031
private theorem box8141_8_gram9_checked : box8141_8_gram9.checkToFrom row8141Orientation.signs (fun _ => false) box8141_8_gram8_left = true :=
  Tree.checkToFrom_close_eq box8141_8_gram9_run (by decide +kernel)

private def box8141_8_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_8_gram8_right.bind (run row8141Orientation.signs 32 0x9071903190217021217071209210721091b7b19772b621b6b2a592a5b194b173b471a271b470b37021707240b09772b6a1b5b2a5a285b173b062607140717031b3212170))).map Grid.toRows)
private def box8141_8_gram10_run0 : Option (Grid 12) := box8141_8_gram10_run0Rows.map Grid.ofRows
private theorem box8141_8_gram10_run0_eq : (box8141_8_gram8_right.bind (run row8141Orientation.signs 32 0x9071903190217021217071209210721091b7b19772b621b6b2a592a5b194b173b471a271b470b37021707240b09772b6a1b5b2a5a285b173b062607140717031b3212170)) = box8141_8_gram10_run0 := by decide +kernel

private def box8141_8_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_8_gram10_run0.bind (run row8141Orientation.signs 2 0x90719031))).map Grid.toRows)
private def box8141_8_gram10_run32 : Option (Grid 12) := box8141_8_gram10_run32Rows.map Grid.ofRows
private theorem box8141_8_gram10_run32_eq : (box8141_8_gram10_run0.bind (run row8141Orientation.signs 2 0x90719031)) = box8141_8_gram10_run32 := by decide +kernel

private theorem box8141_8_gram10_run : box8141_8_gram8_right.bind (run row8141Orientation.signs 34 0x9071903190217021217071209210721091b7b19772b621b6b2a592a5b194b173b471a271b470b37021707240b09772b6a1b5b2a5a285b173b062607140717031b3212170) = box8141_8_gram10_run32 :=
  run_from_eq row8141Orientation.signs 32 2 0x9071903190217021217071209210721091b7b19772b621b6b2a592a5b194b173b471a271b470b37021707240b09772b6a1b5b2a5a285b173b062607140717031b3212170 box8141_8_gram10_run0_eq (box8141_8_gram10_run32_eq)

def box8141_8_gram10 : Tree 12 := .close 34 0x9071903190217021217071209210721091b7b19772b621b6b2a592a5b194b173b471a271b470b37021707240b09772b6a1b5b2a5a285b173b062607140717031b3212170
private theorem box8141_8_gram10_checked : box8141_8_gram10.checkToFrom row8141Orientation.signs (fun _ => false) box8141_8_gram8_right = true :=
  Tree.checkToFrom_close_eq box8141_8_gram10_run (by decide +kernel)

def box8141_8_gram8 : Tree 12 := .split 44 0xb19882b672b6b27681b5b2a5a285b17376b1b321519882b6b27681b5b17376b1b3212170b19872b681b5b2a5a285b173b3212170b19882b672b6b27681b5b2a5a28576b182b6b276519072403240b1984391509140919031 1 7 (65600173645779) box8141_8_gram9 box8141_8_gram10
private theorem box8141_8_gram8_checked : box8141_8_gram8.checkToFrom row8141Orientation.signs (fun _ => false) box8141_8_gram6_right = true :=
  Tree.checkToFrom_split_eq box8141_8_gram8_run box8141_8_gram8_left_eq box8141_8_gram8_right_eq box8141_8_gram9_checked box8141_8_gram10_checked

def box8141_8_gram6 : Tree 12 := .split 8 0x9041214051b8b1739073437140717031 1 9 (98206098556788) box8141_8_gram7 box8141_8_gram8
private theorem box8141_8_gram6_checked : box8141_8_gram6.checkToFrom row8141Orientation.signs (fun _ => false) box8141_8_gram4_right = true :=
  Tree.checkToFrom_split_eq box8141_8_gram6_run box8141_8_gram6_left_eq box8141_8_gram6_right_eq box8141_8_gram7_checked box8141_8_gram8_checked

def box8141_8_gram4 : Tree 12 := .split 1 0xb194 1 7 (51143793896550) box8141_8_gram5 box8141_8_gram6
private theorem box8141_8_gram4_checked : box8141_8_gram4.checkToFrom row8141Orientation.signs (fun _ => false) box8141_8_gram2_right = true :=
  Tree.checkToFrom_split_eq box8141_8_gram4_run box8141_8_gram4_left_eq box8141_8_gram4_right_eq box8141_8_gram5_checked box8141_8_gram6_checked

def box8141_8_gram2 : Tree 12 := .split 5 0x76b996b7321076b996b7 1 9 (76424757007964) box8141_8_gram3 box8141_8_gram4
private theorem box8141_8_gram2_checked : box8141_8_gram2.checkToFrom row8141Orientation.signs (fun _ => false) box8141_8_gram1_left = true :=
  Tree.checkToFrom_split_eq box8141_8_gram2_run box8141_8_gram2_left_eq box8141_8_gram2_right_eq box8141_8_gram3_checked box8141_8_gram4_checked

private def box8141_8_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_8_gram1_right.bind (run row8141Orientation.signs 20 0x43717130703171307031713051b896b7b17390737031713076b996b7703176b996b7817471434371))).map Grid.toRows)
private def box8141_8_gram11_run0 : Option (Grid 12) := box8141_8_gram11_run0Rows.map Grid.ofRows
private theorem box8141_8_gram11_run0_eq : (box8141_8_gram1_right.bind (run row8141Orientation.signs 20 0x43717130703171307031713051b896b7b17390737031713076b996b7703176b996b7817471434371)) = box8141_8_gram11_run0 := by decide +kernel

private theorem box8141_8_gram11_run : box8141_8_gram1_right.bind (run row8141Orientation.signs 20 0x43717130703171307031713051b896b7b17390737031713076b996b7703176b996b7817471434371) = box8141_8_gram11_run0 :=
  box8141_8_gram11_run0_eq

private def box8141_8_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_8_gram11_run0 0 0 1 9 (76424757007964) false).map Grid.toRows)
private def box8141_8_gram11_left : Option (Grid 12) := box8141_8_gram11_leftRows.map Grid.ofRows
private theorem box8141_8_gram11_left_eq : splitChild? row8141Orientation.signs box8141_8_gram11_run0 0 0 1 9 (76424757007964) false = box8141_8_gram11_left := by decide +kernel

private def box8141_8_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_8_gram11_run0 0 0 1 9 (76424757007964) true).map Grid.toRows)
private def box8141_8_gram11_right : Option (Grid 12) := box8141_8_gram11_rightRows.map Grid.ofRows
private theorem box8141_8_gram11_right_eq : splitChild? row8141Orientation.signs box8141_8_gram11_run0 0 0 1 9 (76424757007964) true = box8141_8_gram11_right := by decide +kernel

private def box8141_8_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_8_gram11_left.bind (run row8141Orientation.signs 14 0x91525190219092105198819498645042964192419041903140312140))).map Grid.toRows)
private def box8141_8_gram12_run0 : Option (Grid 12) := box8141_8_gram12_run0Rows.map Grid.ofRows
private theorem box8141_8_gram12_run0_eq : (box8141_8_gram11_left.bind (run row8141Orientation.signs 14 0x91525190219092105198819498645042964192419041903140312140)) = box8141_8_gram12_run0 := by decide +kernel

private theorem box8141_8_gram12_run : box8141_8_gram11_left.bind (run row8141Orientation.signs 14 0x91525190219092105198819498645042964192419041903140312140) = box8141_8_gram12_run0 :=
  box8141_8_gram12_run0_eq

def box8141_8_gram12 : Tree 12 := .close 14 0x91525190219092105198819498645042964192419041903140312140
private theorem box8141_8_gram12_checked : box8141_8_gram12.checkToFrom row8141Orientation.signs (fun _ => false) box8141_8_gram11_left = true :=
  Tree.checkToFrom_close_eq box8141_8_gram12_run (by decide +kernel)

private def box8141_8_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_8_gram11_right.bind (run row8141Orientation.signs 3 0x3210b1982140))).map Grid.toRows)
private def box8141_8_gram13_run0 : Option (Grid 12) := box8141_8_gram13_run0Rows.map Grid.ofRows
private theorem box8141_8_gram13_run0_eq : (box8141_8_gram11_right.bind (run row8141Orientation.signs 3 0x3210b1982140)) = box8141_8_gram13_run0 := by decide +kernel

private theorem box8141_8_gram13_run : box8141_8_gram11_right.bind (run row8141Orientation.signs 3 0x3210b1982140) = box8141_8_gram13_run0 :=
  box8141_8_gram13_run0_eq

private def box8141_8_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_8_gram13_run0 0 0 1 7 (102623588066395) false).map Grid.toRows)
private def box8141_8_gram13_left : Option (Grid 12) := box8141_8_gram13_leftRows.map Grid.ofRows
private theorem box8141_8_gram13_left_eq : splitChild? row8141Orientation.signs box8141_8_gram13_run0 0 0 1 7 (102623588066395) false = box8141_8_gram13_left := by decide +kernel

private def box8141_8_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_8_gram13_run0 0 0 1 7 (102623588066395) true).map Grid.toRows)
private def box8141_8_gram13_right : Option (Grid 12) := box8141_8_gram13_rightRows.map Grid.ofRows
private theorem box8141_8_gram13_right_eq : splitChild? row8141Orientation.signs box8141_8_gram13_run0 0 0 1 7 (102623588066395) true = box8141_8_gram13_right := by decide +kernel

private def box8141_8_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_8_gram13_left.bind (run row8141Orientation.signs 32 0xa2b8b19872b682b5b2a592a5a2858164b17351b2b2618241b370217081b951b872b6b2a5a2856194b173b06260718241b370217096b772b6b2a5a285b06276b1b07160718241217081b972b6b2a5a2856194b17376b1b370b19896b782b66194b17376b1b071b261b370217081b9b19896b772b6b2a5a2856194b17396b176b1b071b37081b982b66194b17396b1b071b261b370b173b071b370b085b062217072b6b2a5a285b09782b6b27676b1807160718041903172408074b17390737243437140717031))).map Grid.toRows)
private def box8141_8_gram14_run0 : Option (Grid 12) := box8141_8_gram14_run0Rows.map Grid.ofRows
private theorem box8141_8_gram14_run0_eq : (box8141_8_gram13_left.bind (run row8141Orientation.signs 32 0xa2b8b19872b682b5b2a592a5a2858164b17351b2b2618241b370217081b951b872b6b2a5a2856194b173b06260718241b370217096b772b6b2a5a285b06276b1b07160718241217081b972b6b2a5a2856194b17376b1b370b19896b782b66194b17376b1b071b261b370217081b9b19896b772b6b2a5a2856194b17396b176b1b071b37081b982b66194b17396b1b071b261b370b173b071b370b085b062217072b6b2a5a285b09782b6b27676b1807160718041903172408074b17390737243437140717031)) = box8141_8_gram14_run0 := by decide +kernel

private def box8141_8_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_8_gram14_run0.bind (run row8141Orientation.signs 32 0xa2b8b19872b682b5b2a592a5a2858164b17351b2b2618241b370217081b951b872b6b2a5a2856194b173b06260718241b370217096b772b6b2a5a285b06276b1b07160718241217081b972b6b2a5a2856194b17376b1b370b19896b782b66194b17376b1b071b261b370217081b9b19896b772b6b2a5a2856194b17396b176b1b071b37081b9))).map Grid.toRows)
private def box8141_8_gram14_run32 : Option (Grid 12) := box8141_8_gram14_run32Rows.map Grid.ofRows
private theorem box8141_8_gram14_run32_eq : (box8141_8_gram14_run0.bind (run row8141Orientation.signs 32 0xa2b8b19872b682b5b2a592a5a2858164b17351b2b2618241b370217081b951b872b6b2a5a2856194b173b06260718241b370217096b772b6b2a5a285b06276b1b07160718241217081b972b6b2a5a2856194b17376b1b370b19896b782b66194b17376b1b071b261b370217081b9b19896b772b6b2a5a2856194b17396b176b1b071b37081b9)) = box8141_8_gram14_run32 := by decide +kernel

private def box8141_8_gram14_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_8_gram14_run32.bind (run row8141Orientation.signs 32 0xa2b8b19872b682b5b2a592a5a2858164b17351b2b2618241b370217081b951b872b6b2a5a2856194b173b06260718241b370217096b772b6b2a5a285b06276b1b07160718241))).map Grid.toRows)
private def box8141_8_gram14_run64 : Option (Grid 12) := box8141_8_gram14_run64Rows.map Grid.ofRows
private theorem box8141_8_gram14_run64_eq : (box8141_8_gram14_run32.bind (run row8141Orientation.signs 32 0xa2b8b19872b682b5b2a592a5a2858164b17351b2b2618241b370217081b951b872b6b2a5a2856194b173b06260718241b370217096b772b6b2a5a285b06276b1b07160718241)) = box8141_8_gram14_run64 := by decide +kernel

private def box8141_8_gram14_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_8_gram14_run64.bind (run row8141Orientation.signs 3 0xa2b8b19872b6))).map Grid.toRows)
private def box8141_8_gram14_run96 : Option (Grid 12) := box8141_8_gram14_run96Rows.map Grid.ofRows
private theorem box8141_8_gram14_run96_eq : (box8141_8_gram14_run64.bind (run row8141Orientation.signs 3 0xa2b8b19872b6)) = box8141_8_gram14_run96 := by decide +kernel

private theorem box8141_8_gram14_run : box8141_8_gram13_left.bind (run row8141Orientation.signs 99 0xa2b8b19872b682b5b2a592a5a2858164b17351b2b2618241b370217081b951b872b6b2a5a2856194b173b06260718241b370217096b772b6b2a5a285b06276b1b07160718241217081b972b6b2a5a2856194b17376b1b370b19896b782b66194b17376b1b071b261b370217081b9b19896b772b6b2a5a2856194b17396b176b1b071b37081b982b66194b17396b1b071b261b370b173b071b370b085b062217072b6b2a5a285b09782b6b27676b1807160718041903172408074b17390737243437140717031) = box8141_8_gram14_run96 :=
  run_from_eq row8141Orientation.signs 32 67 0xa2b8b19872b682b5b2a592a5a2858164b17351b2b2618241b370217081b951b872b6b2a5a2856194b173b06260718241b370217096b772b6b2a5a285b06276b1b07160718241217081b972b6b2a5a2856194b17376b1b370b19896b782b66194b17376b1b071b261b370217081b9b19896b772b6b2a5a2856194b17396b176b1b071b37081b982b66194b17396b1b071b261b370b173b071b370b085b062217072b6b2a5a285b09782b6b27676b1807160718041903172408074b17390737243437140717031 box8141_8_gram14_run0_eq (run_from_eq row8141Orientation.signs 32 35 0xa2b8b19872b682b5b2a592a5a2858164b17351b2b2618241b370217081b951b872b6b2a5a2856194b173b06260718241b370217096b772b6b2a5a285b06276b1b07160718241217081b972b6b2a5a2856194b17376b1b370b19896b782b66194b17376b1b071b261b370217081b9b19896b772b6b2a5a2856194b17396b176b1b071b37081b9 box8141_8_gram14_run32_eq (run_from_eq row8141Orientation.signs 32 3 0xa2b8b19872b682b5b2a592a5a2858164b17351b2b2618241b370217081b951b872b6b2a5a2856194b173b06260718241b370217096b772b6b2a5a285b06276b1b07160718241 box8141_8_gram14_run64_eq (box8141_8_gram14_run96_eq)))

private def box8141_8_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_8_gram14_run96 0 0 1 9 (98206098556788) false).map Grid.toRows)
private def box8141_8_gram14_left : Option (Grid 12) := box8141_8_gram14_leftRows.map Grid.ofRows
private theorem box8141_8_gram14_left_eq : splitChild? row8141Orientation.signs box8141_8_gram14_run96 0 0 1 9 (98206098556788) false = box8141_8_gram14_left := by decide +kernel

private def box8141_8_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_8_gram14_run96 0 0 1 9 (98206098556788) true).map Grid.toRows)
private def box8141_8_gram14_right : Option (Grid 12) := box8141_8_gram14_rightRows.map Grid.ofRows
private theorem box8141_8_gram14_right_eq : splitChild? row8141Orientation.signs box8141_8_gram14_run96 0 0 1 9 (98206098556788) true = box8141_8_gram14_right := by decide +kernel

private def box8141_8_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_8_gram14_left.bind (run row8141Orientation.signs 26 0x952151902130512092103210509892a521958095986451b280b2b16296b13291b09180915091b261964190419231903121703210))).map Grid.toRows)
private def box8141_8_gram15_run0 : Option (Grid 12) := box8141_8_gram15_run0Rows.map Grid.ofRows
private theorem box8141_8_gram15_run0_eq : (box8141_8_gram14_left.bind (run row8141Orientation.signs 26 0x952151902130512092103210509892a521958095986451b280b2b16296b13291b09180915091b261964190419231903121703210)) = box8141_8_gram15_run0 := by decide +kernel

private theorem box8141_8_gram15_run : box8141_8_gram14_left.bind (run row8141Orientation.signs 26 0x952151902130512092103210509892a521958095986451b280b2b16296b13291b09180915091b261964190419231903121703210) = box8141_8_gram15_run0 :=
  box8141_8_gram15_run0_eq

def box8141_8_gram15 : Tree 12 := .close 26 0x952151902130512092103210509892a521958095986451b280b2b16296b13291b09180915091b261964190419231903121703210
private theorem box8141_8_gram15_checked : box8141_8_gram15.checkToFrom row8141Orientation.signs (fun _ => false) box8141_8_gram14_left = true :=
  Tree.checkToFrom_close_eq box8141_8_gram15_run (by decide +kernel)

private def box8141_8_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_8_gram14_right.bind (run row8141Orientation.signs 14 0x219551b2b261923121707230321072b621b6b2a5b173b32121703210))).map Grid.toRows)
private def box8141_8_gram16_run0 : Option (Grid 12) := box8141_8_gram16_run0Rows.map Grid.ofRows
private theorem box8141_8_gram16_run0_eq : (box8141_8_gram14_right.bind (run row8141Orientation.signs 14 0x219551b2b261923121707230321072b621b6b2a5b173b32121703210)) = box8141_8_gram16_run0 := by decide +kernel

private theorem box8141_8_gram16_run : box8141_8_gram14_right.bind (run row8141Orientation.signs 14 0x219551b2b261923121707230321072b621b6b2a5b173b32121703210) = box8141_8_gram16_run0 :=
  box8141_8_gram16_run0_eq

def box8141_8_gram16 : Tree 12 := .close 14 0x219551b2b261923121707230321072b621b6b2a5b173b32121703210
private theorem box8141_8_gram16_checked : box8141_8_gram16.checkToFrom row8141Orientation.signs (fun _ => false) box8141_8_gram14_right = true :=
  Tree.checkToFrom_close_eq box8141_8_gram16_run (by decide +kernel)

def box8141_8_gram14 : Tree 12 := .split 99 0xa2b8b19872b682b5b2a592a5a2858164b17351b2b2618241b370217081b951b872b6b2a5a2856194b173b06260718241b370217096b772b6b2a5a285b06276b1b07160718241217081b972b6b2a5a2856194b17376b1b370b19896b782b66194b17376b1b071b261b370217081b9b19896b772b6b2a5a2856194b17396b176b1b071b37081b982b66194b17396b1b071b261b370b173b071b370b085b062217072b6b2a5a285b09782b6b27676b1807160718041903172408074b17390737243437140717031 1 9 (98206098556788) box8141_8_gram15 box8141_8_gram16
private theorem box8141_8_gram14_checked : box8141_8_gram14.checkToFrom row8141Orientation.signs (fun _ => false) box8141_8_gram13_left = true :=
  Tree.checkToFrom_split_eq box8141_8_gram14_run box8141_8_gram14_left_eq box8141_8_gram14_right_eq box8141_8_gram15_checked box8141_8_gram16_checked

private def box8141_8_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_8_gram13_right.bind (run row8141Orientation.signs 1 0x1073))).map Grid.toRows)
private def box8141_8_gram17_run0 : Option (Grid 12) := box8141_8_gram17_run0Rows.map Grid.ofRows
private theorem box8141_8_gram17_run0_eq : (box8141_8_gram13_right.bind (run row8141Orientation.signs 1 0x1073)) = box8141_8_gram17_run0 := by decide +kernel

private theorem box8141_8_gram17_run : box8141_8_gram13_right.bind (run row8141Orientation.signs 1 0x1073) = box8141_8_gram17_run0 :=
  box8141_8_gram17_run0_eq

def box8141_8_gram17 : Tree 12 := .close 1 0x1073
private theorem box8141_8_gram17_checked : box8141_8_gram17.checkToFrom row8141Orientation.signs (fun _ => false) box8141_8_gram13_right = true :=
  Tree.checkToFrom_close_eq box8141_8_gram17_run (by decide +kernel)

def box8141_8_gram13 : Tree 12 := .split 3 0x3210b1982140 1 7 (102623588066395) box8141_8_gram14 box8141_8_gram17
private theorem box8141_8_gram13_checked : box8141_8_gram13.checkToFrom row8141Orientation.signs (fun _ => false) box8141_8_gram11_right = true :=
  Tree.checkToFrom_split_eq box8141_8_gram13_run box8141_8_gram13_left_eq box8141_8_gram13_right_eq box8141_8_gram14_checked box8141_8_gram17_checked

def box8141_8_gram11 : Tree 12 := .split 20 0x43717130703171307031713051b896b7b17390737031713076b996b7703176b996b7817471434371 1 9 (76424757007964) box8141_8_gram12 box8141_8_gram13
private theorem box8141_8_gram11_checked : box8141_8_gram11.checkToFrom row8141Orientation.signs (fun _ => false) box8141_8_gram1_right = true :=
  Tree.checkToFrom_split_eq box8141_8_gram11_run box8141_8_gram11_left_eq box8141_8_gram11_right_eq box8141_8_gram12_checked box8141_8_gram13_checked

def box8141_8_gram1 : Tree 12 := .split 2 0x76b9b194 1 7 (80056553395009) box8141_8_gram2 box8141_8_gram11
theorem box8141_8_gram1_checked : box8141_8_gram1.checkToFrom row8141Orientation.signs (fun _ => false) box8141_8_gram0_left = true :=
  Tree.checkToFrom_split_eq box8141_8_gram1_run box8141_8_gram1_left_eq box8141_8_gram1_right_eq box8141_8_gram2_checked box8141_8_gram11_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
