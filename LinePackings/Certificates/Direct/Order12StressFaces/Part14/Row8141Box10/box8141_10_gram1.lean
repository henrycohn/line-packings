module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8141Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8141Box10.Bounds

/-! # Gram checks for row 8141 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box8141_10_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_10_gram0_left.bind (run row8141Orientation.signs 10 0x76b996b776b996b776b996b776b996b776b98194))).map Grid.toRows)
private def box8141_10_gram1_run0 : Option (Grid 12) := box8141_10_gram1_run0Rows.map Grid.ofRows
private theorem box8141_10_gram1_run0_eq : (box8141_10_gram0_left.bind (run row8141Orientation.signs 10 0x76b996b776b996b776b996b776b996b776b98194)) = box8141_10_gram1_run0 := by decide +kernel

private theorem box8141_10_gram1_run : box8141_10_gram0_left.bind (run row8141Orientation.signs 10 0x76b996b776b996b776b996b776b996b776b98194) = box8141_10_gram1_run0 :=
  box8141_10_gram1_run0_eq

private def box8141_10_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_10_gram1_run0 0 0 1 7 (80900398693581) false).map Grid.toRows)
private def box8141_10_gram1_left : Option (Grid 12) := box8141_10_gram1_leftRows.map Grid.ofRows
private theorem box8141_10_gram1_left_eq : splitChild? row8141Orientation.signs box8141_10_gram1_run0 0 0 1 7 (80900398693581) false = box8141_10_gram1_left := by decide +kernel

private def box8141_10_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_10_gram1_run0 0 0 1 7 (80900398693581) true).map Grid.toRows)
private def box8141_10_gram1_right : Option (Grid 12) := box8141_10_gram1_rightRows.map Grid.ofRows
private theorem box8141_10_gram1_right_eq : splitChild? row8141Orientation.signs box8141_10_gram1_run0 0 0 1 7 (80900398693581) true = box8141_10_gram1_right := by decide +kernel

private def box8141_10_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_10_gram1_left.bind (run row8141Orientation.signs 5 0x96b776b996b776b996b7))).map Grid.toRows)
private def box8141_10_gram2_run0 : Option (Grid 12) := box8141_10_gram2_run0Rows.map Grid.ofRows
private theorem box8141_10_gram2_run0_eq : (box8141_10_gram1_left.bind (run row8141Orientation.signs 5 0x96b776b996b776b996b7)) = box8141_10_gram2_run0 := by decide +kernel

private theorem box8141_10_gram2_run : box8141_10_gram1_left.bind (run row8141Orientation.signs 5 0x96b776b996b776b996b7) = box8141_10_gram2_run0 :=
  box8141_10_gram2_run0_eq

private def box8141_10_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_10_gram2_run0 0 0 1 9 (79336492501528) false).map Grid.toRows)
private def box8141_10_gram2_left : Option (Grid 12) := box8141_10_gram2_leftRows.map Grid.ofRows
private theorem box8141_10_gram2_left_eq : splitChild? row8141Orientation.signs box8141_10_gram2_run0 0 0 1 9 (79336492501528) false = box8141_10_gram2_left := by decide +kernel

private def box8141_10_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_10_gram2_run0 0 0 1 9 (79336492501528) true).map Grid.toRows)
private def box8141_10_gram2_right : Option (Grid 12) := box8141_10_gram2_rightRows.map Grid.ofRows
private theorem box8141_10_gram2_right_eq : splitChild? row8141Orientation.signs box8141_10_gram2_run0 0 0 1 9 (79336492501528) true = box8141_10_gram2_right := by decide +kernel

private def box8141_10_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_10_gram2_left.bind (run row8141Orientation.signs 6 0x967176b996b7769196719641))).map Grid.toRows)
private def box8141_10_gram3_run0 : Option (Grid 12) := box8141_10_gram3_run0Rows.map Grid.ofRows
private theorem box8141_10_gram3_run0_eq : (box8141_10_gram2_left.bind (run row8141Orientation.signs 6 0x967176b996b7769196719641)) = box8141_10_gram3_run0 := by decide +kernel

private theorem box8141_10_gram3_run : box8141_10_gram2_left.bind (run row8141Orientation.signs 6 0x967176b996b7769196719641) = box8141_10_gram3_run0 :=
  box8141_10_gram3_run0_eq

def box8141_10_gram3 : Tree 12 := .close 6 0x967176b996b7769196719641
private theorem box8141_10_gram3_checked : box8141_10_gram3.checkToFrom row8141Orientation.signs (fun _ => false) box8141_10_gram2_left = true :=
  Tree.checkToFrom_close_eq box8141_10_gram3_run (by decide +kernel)

private def box8141_10_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_10_gram2_right.bind (run row8141Orientation.signs 2 0xb198b194))).map Grid.toRows)
private def box8141_10_gram4_run0 : Option (Grid 12) := box8141_10_gram4_run0Rows.map Grid.ofRows
private theorem box8141_10_gram4_run0_eq : (box8141_10_gram2_right.bind (run row8141Orientation.signs 2 0xb198b194)) = box8141_10_gram4_run0 := by decide +kernel

private theorem box8141_10_gram4_run : box8141_10_gram2_right.bind (run row8141Orientation.signs 2 0xb198b194) = box8141_10_gram4_run0 :=
  box8141_10_gram4_run0_eq

private def box8141_10_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_10_gram4_run0 0 0 1 7 (52653058778915) false).map Grid.toRows)
private def box8141_10_gram4_left : Option (Grid 12) := box8141_10_gram4_leftRows.map Grid.ofRows
private theorem box8141_10_gram4_left_eq : splitChild? row8141Orientation.signs box8141_10_gram4_run0 0 0 1 7 (52653058778915) false = box8141_10_gram4_left := by decide +kernel

private def box8141_10_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_10_gram4_run0 0 0 1 7 (52653058778915) true).map Grid.toRows)
private def box8141_10_gram4_right : Option (Grid 12) := box8141_10_gram4_rightRows.map Grid.ofRows
private theorem box8141_10_gram4_right_eq : splitChild? row8141Orientation.signs box8141_10_gram4_run0 0 0 1 7 (52653058778915) true = box8141_10_gram4_right := by decide +kernel

private def box8141_10_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_10_gram4_left.bind (run row8141Orientation.signs 9 0x769196b776b996b77691967176b996b1b197))).map Grid.toRows)
private def box8141_10_gram5_run0 : Option (Grid 12) := box8141_10_gram5_run0Rows.map Grid.ofRows
private theorem box8141_10_gram5_run0_eq : (box8141_10_gram4_left.bind (run row8141Orientation.signs 9 0x769196b776b996b77691967176b996b1b197)) = box8141_10_gram5_run0 := by decide +kernel

private theorem box8141_10_gram5_run : box8141_10_gram4_left.bind (run row8141Orientation.signs 9 0x769196b776b996b77691967176b996b1b197) = box8141_10_gram5_run0 :=
  box8141_10_gram5_run0_eq

def box8141_10_gram5 : Tree 12 := .close 9 0x769196b776b996b77691967176b996b1b197
private theorem box8141_10_gram5_checked : box8141_10_gram5.checkToFrom row8141Orientation.signs (fun _ => false) box8141_10_gram4_left = true :=
  Tree.checkToFrom_close_eq box8141_10_gram5_run (by decide +kernel)

private def box8141_10_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_10_gram4_right.bind (run row8141Orientation.signs 13 0xb062b2a5a285607182b6b27676b172402140b173907340717031))).map Grid.toRows)
private def box8141_10_gram6_run0 : Option (Grid 12) := box8141_10_gram6_run0Rows.map Grid.ofRows
private theorem box8141_10_gram6_run0_eq : (box8141_10_gram4_right.bind (run row8141Orientation.signs 13 0xb062b2a5a285607182b6b27676b172402140b173907340717031)) = box8141_10_gram6_run0 := by decide +kernel

private theorem box8141_10_gram6_run : box8141_10_gram4_right.bind (run row8141Orientation.signs 13 0xb062b2a5a285607182b6b27676b172402140b173907340717031) = box8141_10_gram6_run0 :=
  box8141_10_gram6_run0_eq

private def box8141_10_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_10_gram6_run0 0 0 1 9 (100367851587902) false).map Grid.toRows)
private def box8141_10_gram6_left : Option (Grid 12) := box8141_10_gram6_leftRows.map Grid.ofRows
private theorem box8141_10_gram6_left_eq : splitChild? row8141Orientation.signs box8141_10_gram6_run0 0 0 1 9 (100367851587902) false = box8141_10_gram6_left := by decide +kernel

private def box8141_10_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_10_gram6_run0 0 0 1 9 (100367851587902) true).map Grid.toRows)
private def box8141_10_gram6_right : Option (Grid 12) := box8141_10_gram6_rightRows.map Grid.ofRows
private theorem box8141_10_gram6_right_eq : splitChild? row8141Orientation.signs box8141_10_gram6_run0 0 0 1 9 (100367851587902) true = box8141_10_gram6_right := by decide +kernel

private def box8141_10_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_10_gram6_left.bind (run row8141Orientation.signs 4 0x1073709190419031))).map Grid.toRows)
private def box8141_10_gram7_run0 : Option (Grid 12) := box8141_10_gram7_run0Rows.map Grid.ofRows
private theorem box8141_10_gram7_run0_eq : (box8141_10_gram6_left.bind (run row8141Orientation.signs 4 0x1073709190419031)) = box8141_10_gram7_run0 := by decide +kernel

private theorem box8141_10_gram7_run : box8141_10_gram6_left.bind (run row8141Orientation.signs 4 0x1073709190419031) = box8141_10_gram7_run0 :=
  box8141_10_gram7_run0_eq

def box8141_10_gram7 : Tree 12 := .close 4 0x1073709190419031
private theorem box8141_10_gram7_checked : box8141_10_gram7.checkToFrom row8141Orientation.signs (fun _ => false) box8141_10_gram6_left = true :=
  Tree.checkToFrom_close_eq box8141_10_gram7_run (by decide +kernel)

private def box8141_10_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_10_gram6_right.bind (run row8141Orientation.signs 2 0xb370b071))).map Grid.toRows)
private def box8141_10_gram8_run0 : Option (Grid 12) := box8141_10_gram8_run0Rows.map Grid.ofRows
private theorem box8141_10_gram8_run0_eq : (box8141_10_gram6_right.bind (run row8141Orientation.signs 2 0xb370b071)) = box8141_10_gram8_run0 := by decide +kernel

private theorem box8141_10_gram8_run : box8141_10_gram6_right.bind (run row8141Orientation.signs 2 0xb370b071) = box8141_10_gram8_run0 :=
  box8141_10_gram8_run0_eq

private def box8141_10_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_10_gram8_run0 0 0 1 7 (66776728736248) false).map Grid.toRows)
private def box8141_10_gram8_left : Option (Grid 12) := box8141_10_gram8_leftRows.map Grid.ofRows
private theorem box8141_10_gram8_left_eq : splitChild? row8141Orientation.signs box8141_10_gram8_run0 0 0 1 7 (66776728736248) false = box8141_10_gram8_left := by decide +kernel

private def box8141_10_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_10_gram8_run0 0 0 1 7 (66776728736248) true).map Grid.toRows)
private def box8141_10_gram8_right : Option (Grid 12) := box8141_10_gram8_rightRows.map Grid.ofRows
private theorem box8141_10_gram8_right_eq : splitChild? row8141Orientation.signs box8141_10_gram8_run0 0 0 1 7 (66776728736248) true = box8141_10_gram8_right := by decide +kernel

private def box8141_10_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_10_gram8_left.bind (run row8141Orientation.signs 10 0x109390719041903191b7b197b173907340717031))).map Grid.toRows)
private def box8141_10_gram9_run0 : Option (Grid 12) := box8141_10_gram9_run0Rows.map Grid.ofRows
private theorem box8141_10_gram9_run0_eq : (box8141_10_gram8_left.bind (run row8141Orientation.signs 10 0x109390719041903191b7b197b173907340717031)) = box8141_10_gram9_run0 := by decide +kernel

private theorem box8141_10_gram9_run : box8141_10_gram8_left.bind (run row8141Orientation.signs 10 0x109390719041903191b7b197b173907340717031) = box8141_10_gram9_run0 :=
  box8141_10_gram9_run0_eq

def box8141_10_gram9 : Tree 12 := .close 10 0x109390719041903191b7b197b173907340717031
private theorem box8141_10_gram9_checked : box8141_10_gram9.checkToFrom row8141Orientation.signs (fun _ => false) box8141_10_gram8_left = true :=
  Tree.checkToFrom_close_eq box8141_10_gram9_run (by decide +kernel)

private def box8141_10_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_10_gram8_right.bind (run row8141Orientation.signs 32 0xb1a7a1b2b162ba52a271b2612170a1b872b6a1b5b2a5816451b2a271b261217072b6a1b5b2a5619451b2a271b261217096b772b6a1b5b2a5a28576b18241217051b872b6b2a5a285b194b1738241b370217072b6b2a5a28581b982b6b27676b1b471b071b194b473b173b37072404371b07140717031))).map Grid.toRows)
private def box8141_10_gram10_run0 : Option (Grid 12) := box8141_10_gram10_run0Rows.map Grid.ofRows
private theorem box8141_10_gram10_run0_eq : (box8141_10_gram8_right.bind (run row8141Orientation.signs 32 0xb1a7a1b2b162ba52a271b2612170a1b872b6a1b5b2a5816451b2a271b261217072b6a1b5b2a5619451b2a271b261217096b772b6a1b5b2a5a28576b18241217051b872b6b2a5a285b194b1738241b370217072b6b2a5a28581b982b6b27676b1b471b071b194b473b173b37072404371b07140717031)) = box8141_10_gram10_run0 := by decide +kernel

private def box8141_10_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_10_gram10_run0.bind (run row8141Orientation.signs 27 0xb1a7a1b2b162ba52a271b2612170a1b872b6a1b5b2a5816451b2a271b261217072b6a1b5b2a5619451b2a271b261217096b772b6a1b5))).map Grid.toRows)
private def box8141_10_gram10_run32 : Option (Grid 12) := box8141_10_gram10_run32Rows.map Grid.ofRows
private theorem box8141_10_gram10_run32_eq : (box8141_10_gram10_run0.bind (run row8141Orientation.signs 27 0xb1a7a1b2b162ba52a271b2612170a1b872b6a1b5b2a5816451b2a271b261217072b6a1b5b2a5619451b2a271b261217096b772b6a1b5)) = box8141_10_gram10_run32 := by decide +kernel

private theorem box8141_10_gram10_run : box8141_10_gram8_right.bind (run row8141Orientation.signs 59 0xb1a7a1b2b162ba52a271b2612170a1b872b6a1b5b2a5816451b2a271b261217072b6a1b5b2a5619451b2a271b261217096b772b6a1b5b2a5a28576b18241217051b872b6b2a5a285b194b1738241b370217072b6b2a5a28581b982b6b27676b1b471b071b194b473b173b37072404371b07140717031) = box8141_10_gram10_run32 :=
  run_from_eq row8141Orientation.signs 32 27 0xb1a7a1b2b162ba52a271b2612170a1b872b6a1b5b2a5816451b2a271b261217072b6a1b5b2a5619451b2a271b261217096b772b6a1b5b2a5a28576b18241217051b872b6b2a5a285b194b1738241b370217072b6b2a5a28581b982b6b27676b1b471b071b194b473b173b37072404371b07140717031 box8141_10_gram10_run0_eq (box8141_10_gram10_run32_eq)

def box8141_10_gram10 : Tree 12 := .close 59 0xb1a7a1b2b162ba52a271b2612170a1b872b6a1b5b2a5816451b2a271b261217072b6a1b5b2a5619451b2a271b261217096b772b6a1b5b2a5a28576b18241217051b872b6b2a5a285b194b1738241b370217072b6b2a5a28581b982b6b27676b1b471b071b194b473b173b37072404371b07140717031
private theorem box8141_10_gram10_checked : box8141_10_gram10.checkToFrom row8141Orientation.signs (fun _ => false) box8141_10_gram8_right = true :=
  Tree.checkToFrom_close_eq box8141_10_gram10_run (by decide +kernel)

def box8141_10_gram8 : Tree 12 := .split 2 0xb370b071 1 7 (66776728736248) box8141_10_gram9 box8141_10_gram10
private theorem box8141_10_gram8_checked : box8141_10_gram8.checkToFrom row8141Orientation.signs (fun _ => false) box8141_10_gram6_right = true :=
  Tree.checkToFrom_split_eq box8141_10_gram8_run box8141_10_gram8_left_eq box8141_10_gram8_right_eq box8141_10_gram9_checked box8141_10_gram10_checked

def box8141_10_gram6 : Tree 12 := .split 13 0xb062b2a5a285607182b6b27676b172402140b173907340717031 1 9 (100367851587902) box8141_10_gram7 box8141_10_gram8
private theorem box8141_10_gram6_checked : box8141_10_gram6.checkToFrom row8141Orientation.signs (fun _ => false) box8141_10_gram4_right = true :=
  Tree.checkToFrom_split_eq box8141_10_gram6_run box8141_10_gram6_left_eq box8141_10_gram6_right_eq box8141_10_gram7_checked box8141_10_gram8_checked

def box8141_10_gram4 : Tree 12 := .split 2 0xb198b194 1 7 (52653058778915) box8141_10_gram5 box8141_10_gram6
private theorem box8141_10_gram4_checked : box8141_10_gram4.checkToFrom row8141Orientation.signs (fun _ => false) box8141_10_gram2_right = true :=
  Tree.checkToFrom_split_eq box8141_10_gram4_run box8141_10_gram4_left_eq box8141_10_gram4_right_eq box8141_10_gram5_checked box8141_10_gram6_checked

def box8141_10_gram2 : Tree 12 := .split 5 0x96b776b996b776b996b7 1 9 (79336492501528) box8141_10_gram3 box8141_10_gram4
private theorem box8141_10_gram2_checked : box8141_10_gram2.checkToFrom row8141Orientation.signs (fun _ => false) box8141_10_gram1_left = true :=
  Tree.checkToFrom_split_eq box8141_10_gram2_run box8141_10_gram2_left_eq box8141_10_gram2_right_eq box8141_10_gram3_checked box8141_10_gram4_checked

private def box8141_10_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_10_gram1_right.bind (run row8141Orientation.signs 10 0x4371713070317130703171309073703171434371))).map Grid.toRows)
private def box8141_10_gram11_run0 : Option (Grid 12) := box8141_10_gram11_run0Rows.map Grid.ofRows
private theorem box8141_10_gram11_run0_eq : (box8141_10_gram1_right.bind (run row8141Orientation.signs 10 0x4371713070317130703171309073703171434371)) = box8141_10_gram11_run0 := by decide +kernel

private theorem box8141_10_gram11_run : box8141_10_gram1_right.bind (run row8141Orientation.signs 10 0x4371713070317130703171309073703171434371) = box8141_10_gram11_run0 :=
  box8141_10_gram11_run0_eq

private def box8141_10_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_10_gram11_run0 0 0 1 9 (79336492501528) false).map Grid.toRows)
private def box8141_10_gram11_left : Option (Grid 12) := box8141_10_gram11_leftRows.map Grid.ofRows
private theorem box8141_10_gram11_left_eq : splitChild? row8141Orientation.signs box8141_10_gram11_run0 0 0 1 9 (79336492501528) false = box8141_10_gram11_left := by decide +kernel

private def box8141_10_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_10_gram11_run0 0 0 1 9 (79336492501528) true).map Grid.toRows)
private def box8141_10_gram11_right : Option (Grid 12) := box8141_10_gram11_rightRows.map Grid.ofRows
private theorem box8141_10_gram11_right_eq : splitChild? row8141Orientation.signs box8141_10_gram11_run0 0 0 1 9 (79336492501528) true = box8141_10_gram11_right := by decide +kernel

private def box8141_10_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_10_gram11_left.bind (run row8141Orientation.signs 8 0x10939341904140314310409190314031))).map Grid.toRows)
private def box8141_10_gram12_run0 : Option (Grid 12) := box8141_10_gram12_run0Rows.map Grid.ofRows
private theorem box8141_10_gram12_run0_eq : (box8141_10_gram11_left.bind (run row8141Orientation.signs 8 0x10939341904140314310409190314031)) = box8141_10_gram12_run0 := by decide +kernel

private theorem box8141_10_gram12_run : box8141_10_gram11_left.bind (run row8141Orientation.signs 8 0x10939341904140314310409190314031) = box8141_10_gram12_run0 :=
  box8141_10_gram12_run0_eq

def box8141_10_gram12 : Tree 12 := .close 8 0x10939341904140314310409190314031
private theorem box8141_10_gram12_checked : box8141_10_gram12.checkToFrom row8141Orientation.signs (fun _ => false) box8141_10_gram11_left = true :=
  Tree.checkToFrom_close_eq box8141_10_gram12_run (by decide +kernel)

private def box8141_10_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_10_gram11_right.bind (run row8141Orientation.signs 3 0x2140b198b194))).map Grid.toRows)
private def box8141_10_gram13_run0 : Option (Grid 12) := box8141_10_gram13_run0Rows.map Grid.ofRows
private theorem box8141_10_gram13_run0_eq : (box8141_10_gram11_right.bind (run row8141Orientation.signs 3 0x2140b198b194)) = box8141_10_gram13_run0 := by decide +kernel

private theorem box8141_10_gram13_run : box8141_10_gram11_right.bind (run row8141Orientation.signs 3 0x2140b198b194) = box8141_10_gram13_run0 :=
  box8141_10_gram13_run0_eq

private def box8141_10_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_10_gram13_run0 0 0 1 7 (104443791200908) false).map Grid.toRows)
private def box8141_10_gram13_left : Option (Grid 12) := box8141_10_gram13_leftRows.map Grid.ofRows
private theorem box8141_10_gram13_left_eq : splitChild? row8141Orientation.signs box8141_10_gram13_run0 0 0 1 7 (104443791200908) false = box8141_10_gram13_left := by decide +kernel

private def box8141_10_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_10_gram13_run0 0 0 1 7 (104443791200908) true).map Grid.toRows)
private def box8141_10_gram13_right : Option (Grid 12) := box8141_10_gram13_rightRows.map Grid.ofRows
private theorem box8141_10_gram13_right_eq : splitChild? row8141Orientation.signs box8141_10_gram13_run0 0 0 1 7 (104443791200908) true = box8141_10_gram13_right := by decide +kernel

private def box8141_10_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_10_gram13_left.bind (run row8141Orientation.signs 11 0x80414031b17390737243b06243716071407170313210))).map Grid.toRows)
private def box8141_10_gram14_run0 : Option (Grid 12) := box8141_10_gram14_run0Rows.map Grid.ofRows
private theorem box8141_10_gram14_run0_eq : (box8141_10_gram13_left.bind (run row8141Orientation.signs 11 0x80414031b17390737243b06243716071407170313210)) = box8141_10_gram14_run0 := by decide +kernel

private theorem box8141_10_gram14_run : box8141_10_gram13_left.bind (run row8141Orientation.signs 11 0x80414031b17390737243b06243716071407170313210) = box8141_10_gram14_run0 :=
  box8141_10_gram14_run0_eq

private def box8141_10_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_10_gram14_run0 0 0 1 9 (100367851587902) false).map Grid.toRows)
private def box8141_10_gram14_left : Option (Grid 12) := box8141_10_gram14_leftRows.map Grid.ofRows
private theorem box8141_10_gram14_left_eq : splitChild? row8141Orientation.signs box8141_10_gram14_run0 0 0 1 9 (100367851587902) false = box8141_10_gram14_left := by decide +kernel

private def box8141_10_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_10_gram14_run0 0 0 1 9 (100367851587902) true).map Grid.toRows)
private def box8141_10_gram14_right : Option (Grid 12) := box8141_10_gram14_rightRows.map Grid.ofRows
private theorem box8141_10_gram14_right_eq : splitChild? row8141Orientation.signs box8141_10_gram14_run0 0 0 1 9 (100367851587902) true = box8141_10_gram14_right := by decide +kernel

private def box8141_10_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_10_gram14_left.bind (run row8141Orientation.signs 32 0x921021b6b2a592a5a2959085b173a2b12130b310a9b8a1b8b598b198b0988196a1b580956194986496b1329180915091b071b261925196418041403151904310321081b951b8b198509861949864b173804140312190b37050b896b7b276b0714310921076b9b198b098b09781948074809140919641924190419031))).map Grid.toRows)
private def box8141_10_gram15_run0 : Option (Grid 12) := box8141_10_gram15_run0Rows.map Grid.ofRows
private theorem box8141_10_gram15_run0_eq : (box8141_10_gram14_left.bind (run row8141Orientation.signs 32 0x921021b6b2a592a5a2959085b173a2b12130b310a9b8a1b8b598b198b0988196a1b580956194986496b1329180915091b071b261925196418041403151904310321081b951b8b198509861949864b173804140312190b37050b896b7b276b0714310921076b9b198b098b09781948074809140919641924190419031)) = box8141_10_gram15_run0 := by decide +kernel

private def box8141_10_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_10_gram15_run0.bind (run row8141Orientation.signs 30 0x921021b6b2a592a5a2959085b173a2b12130b310a9b8a1b8b598b198b0988196a1b580956194986496b1329180915091b071b2619251964180414031))).map Grid.toRows)
private def box8141_10_gram15_run32 : Option (Grid 12) := box8141_10_gram15_run32Rows.map Grid.ofRows
private theorem box8141_10_gram15_run32_eq : (box8141_10_gram15_run0.bind (run row8141Orientation.signs 30 0x921021b6b2a592a5a2959085b173a2b12130b310a9b8a1b8b598b198b0988196a1b580956194986496b1329180915091b071b2619251964180414031)) = box8141_10_gram15_run32 := by decide +kernel

private theorem box8141_10_gram15_run : box8141_10_gram14_left.bind (run row8141Orientation.signs 62 0x921021b6b2a592a5a2959085b173a2b12130b310a9b8a1b8b598b198b0988196a1b580956194986496b1329180915091b071b261925196418041403151904310321081b951b8b198509861949864b173804140312190b37050b896b7b276b0714310921076b9b198b098b09781948074809140919641924190419031) = box8141_10_gram15_run32 :=
  run_from_eq row8141Orientation.signs 32 30 0x921021b6b2a592a5a2959085b173a2b12130b310a9b8a1b8b598b198b0988196a1b580956194986496b1329180915091b071b261925196418041403151904310321081b951b8b198509861949864b173804140312190b37050b896b7b276b0714310921076b9b198b098b09781948074809140919641924190419031 box8141_10_gram15_run0_eq (box8141_10_gram15_run32_eq)

def box8141_10_gram15 : Tree 12 := .close 62 0x921021b6b2a592a5a2959085b173a2b12130b310a9b8a1b8b598b198b0988196a1b580956194986496b1329180915091b071b261925196418041403151904310321081b951b8b198509861949864b173804140312190b37050b896b7b276b0714310921076b9b198b098b09781948074809140919641924190419031
private theorem box8141_10_gram15_checked : box8141_10_gram15.checkToFrom row8141Orientation.signs (fun _ => false) box8141_10_gram14_left = true :=
  Tree.checkToFrom_close_eq box8141_10_gram15_run (by decide +kernel)

private def box8141_10_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_10_gram14_right.bind (run row8141Orientation.signs 1 0x9031))).map Grid.toRows)
private def box8141_10_gram16_run0 : Option (Grid 12) := box8141_10_gram16_run0Rows.map Grid.ofRows
private theorem box8141_10_gram16_run0_eq : (box8141_10_gram14_right.bind (run row8141Orientation.signs 1 0x9031)) = box8141_10_gram16_run0 := by decide +kernel

private theorem box8141_10_gram16_run : box8141_10_gram14_right.bind (run row8141Orientation.signs 1 0x9031) = box8141_10_gram16_run0 :=
  box8141_10_gram16_run0_eq

private def box8141_10_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_10_gram16_run0 0 0 1 7 (92672094947244) false).map Grid.toRows)
private def box8141_10_gram16_left : Option (Grid 12) := box8141_10_gram16_leftRows.map Grid.ofRows
private theorem box8141_10_gram16_left_eq : splitChild? row8141Orientation.signs box8141_10_gram16_run0 0 0 1 7 (92672094947244) false = box8141_10_gram16_left := by decide +kernel

private def box8141_10_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_10_gram16_run0 0 0 1 7 (92672094947244) true).map Grid.toRows)
private def box8141_10_gram16_right : Option (Grid 12) := box8141_10_gram16_rightRows.map Grid.ofRows
private theorem box8141_10_gram16_right_eq : splitChild? row8141Orientation.signs box8141_10_gram16_run0 0 0 1 7 (92672094947244) true = box8141_10_gram16_right := by decide +kernel

private def box8141_10_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_10_gram16_left.bind (run row8141Orientation.signs 32 0x70a8a0b7b0a780a7a0738062ba52b052a052a2b1a371b2612170a1b850b872b6b2a5a1848164a2b18091b261217072b6a1b5b2a5a285619451b296b182b1b071b261217072b6b2a5a285b194b1738062b471b37081b951b882b6b194b473b173b071b261b370217072b6b2a5a285b085b194b473b173b09882b6b276b394b06276b1809160719041b4707240b0978074b173b06276b14371607140717031))).map Grid.toRows)
private def box8141_10_gram17_run0 : Option (Grid 12) := box8141_10_gram17_run0Rows.map Grid.ofRows
private theorem box8141_10_gram17_run0_eq : (box8141_10_gram16_left.bind (run row8141Orientation.signs 32 0x70a8a0b7b0a780a7a0738062ba52b052a052a2b1a371b2612170a1b850b872b6b2a5a1848164a2b18091b261217072b6a1b5b2a5a285619451b296b182b1b071b261217072b6b2a5a285b194b1738062b471b37081b951b882b6b194b473b173b071b261b370217072b6b2a5a285b085b194b473b173b09882b6b276b394b06276b1809160719041b4707240b0978074b173b06276b14371607140717031)) = box8141_10_gram17_run0 := by decide +kernel

private def box8141_10_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_10_gram17_run0.bind (run row8141Orientation.signs 32 0x70a8a0b7b0a780a7a0738062ba52b052a052a2b1a371b2612170a1b850b872b6b2a5a1848164a2b18091b261217072b6a1b5b2a5a285619451b296b182b1b071b261217072b6b2a5a285b194b1738062b471b37081b951b882b6b194b473))).map Grid.toRows)
private def box8141_10_gram17_run32 : Option (Grid 12) := box8141_10_gram17_run32Rows.map Grid.ofRows
private theorem box8141_10_gram17_run32_eq : (box8141_10_gram17_run0.bind (run row8141Orientation.signs 32 0x70a8a0b7b0a780a7a0738062ba52b052a052a2b1a371b2612170a1b850b872b6b2a5a1848164a2b18091b261217072b6a1b5b2a5a285619451b296b182b1b071b261217072b6b2a5a285b194b1738062b471b37081b951b882b6b194b473)) = box8141_10_gram17_run32 := by decide +kernel

private def box8141_10_gram17_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_10_gram17_run32.bind (run row8141Orientation.signs 15 0x70a8a0b7b0a780a7a0738062ba52b052a052a2b1a371b2612170a1b850b8))).map Grid.toRows)
private def box8141_10_gram17_run64 : Option (Grid 12) := box8141_10_gram17_run64Rows.map Grid.ofRows
private theorem box8141_10_gram17_run64_eq : (box8141_10_gram17_run32.bind (run row8141Orientation.signs 15 0x70a8a0b7b0a780a7a0738062ba52b052a052a2b1a371b2612170a1b850b8)) = box8141_10_gram17_run64 := by decide +kernel

private theorem box8141_10_gram17_run : box8141_10_gram16_left.bind (run row8141Orientation.signs 79 0x70a8a0b7b0a780a7a0738062ba52b052a052a2b1a371b2612170a1b850b872b6b2a5a1848164a2b18091b261217072b6a1b5b2a5a285619451b296b182b1b071b261217072b6b2a5a285b194b1738062b471b37081b951b882b6b194b473b173b071b261b370217072b6b2a5a285b085b194b473b173b09882b6b276b394b06276b1809160719041b4707240b0978074b173b06276b14371607140717031) = box8141_10_gram17_run64 :=
  run_from_eq row8141Orientation.signs 32 47 0x70a8a0b7b0a780a7a0738062ba52b052a052a2b1a371b2612170a1b850b872b6b2a5a1848164a2b18091b261217072b6a1b5b2a5a285619451b296b182b1b071b261217072b6b2a5a285b194b1738062b471b37081b951b882b6b194b473b173b071b261b370217072b6b2a5a285b085b194b473b173b09882b6b276b394b06276b1809160719041b4707240b0978074b173b06276b14371607140717031 box8141_10_gram17_run0_eq (run_from_eq row8141Orientation.signs 32 15 0x70a8a0b7b0a780a7a0738062ba52b052a052a2b1a371b2612170a1b850b872b6b2a5a1848164a2b18091b261217072b6a1b5b2a5a285619451b296b182b1b071b261217072b6b2a5a285b194b1738062b471b37081b951b882b6b194b473 box8141_10_gram17_run32_eq (box8141_10_gram17_run64_eq))

def box8141_10_gram17 : Tree 12 := .close 79 0x70a8a0b7b0a780a7a0738062ba52b052a052a2b1a371b2612170a1b850b872b6b2a5a1848164a2b18091b261217072b6a1b5b2a5a285619451b296b182b1b071b261217072b6b2a5a285b194b1738062b471b37081b951b882b6b194b473b173b071b261b370217072b6b2a5a285b085b194b473b173b09882b6b276b394b06276b1809160719041b4707240b0978074b173b06276b14371607140717031
private theorem box8141_10_gram17_checked : box8141_10_gram17.checkToFrom row8141Orientation.signs (fun _ => false) box8141_10_gram16_left = true :=
  Tree.checkToFrom_close_eq box8141_10_gram17_run (by decide +kernel)

private def box8141_10_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_10_gram16_right.bind (run row8141Orientation.signs 32 0x8164607182b6619496b176b1b261217051b872b6b2a5a285b173b370b085b06282b6b276b2a5a2856071724050b882b6b27676b1804140317240b197b09781748074437140717031))).map Grid.toRows)
private def box8141_10_gram18_run0 : Option (Grid 12) := box8141_10_gram18_run0Rows.map Grid.ofRows
private theorem box8141_10_gram18_run0_eq : (box8141_10_gram16_right.bind (run row8141Orientation.signs 32 0x8164607182b6619496b176b1b261217051b872b6b2a5a285b173b370b085b06282b6b276b2a5a2856071724050b882b6b27676b1804140317240b197b09781748074437140717031)) = box8141_10_gram18_run0 := by decide +kernel

private def box8141_10_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_10_gram18_run0.bind (run row8141Orientation.signs 4 0x8164607182b66194))).map Grid.toRows)
private def box8141_10_gram18_run32 : Option (Grid 12) := box8141_10_gram18_run32Rows.map Grid.ofRows
private theorem box8141_10_gram18_run32_eq : (box8141_10_gram18_run0.bind (run row8141Orientation.signs 4 0x8164607182b66194)) = box8141_10_gram18_run32 := by decide +kernel

private theorem box8141_10_gram18_run : box8141_10_gram16_right.bind (run row8141Orientation.signs 36 0x8164607182b6619496b176b1b261217051b872b6b2a5a285b173b370b085b06282b6b276b2a5a2856071724050b882b6b27676b1804140317240b197b09781748074437140717031) = box8141_10_gram18_run32 :=
  run_from_eq row8141Orientation.signs 32 4 0x8164607182b6619496b176b1b261217051b872b6b2a5a285b173b370b085b06282b6b276b2a5a2856071724050b882b6b27676b1804140317240b197b09781748074437140717031 box8141_10_gram18_run0_eq (box8141_10_gram18_run32_eq)

private def box8141_10_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_10_gram18_run32 0 0 1 9 (110883531131089) false).map Grid.toRows)
private def box8141_10_gram18_left : Option (Grid 12) := box8141_10_gram18_leftRows.map Grid.ofRows
private theorem box8141_10_gram18_left_eq : splitChild? row8141Orientation.signs box8141_10_gram18_run32 0 0 1 9 (110883531131089) false = box8141_10_gram18_left := by decide +kernel

private def box8141_10_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_10_gram18_run32 0 0 1 9 (110883531131089) true).map Grid.toRows)
private def box8141_10_gram18_right : Option (Grid 12) := box8141_10_gram18_rightRows.map Grid.ofRows
private theorem box8141_10_gram18_right_eq : splitChild? row8141Orientation.signs box8141_10_gram18_run32 0 0 1 9 (110883531131089) true = box8141_10_gram18_right := by decide +kernel

private def box8141_10_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_10_gram18_left.bind (run row8141Orientation.signs 15 0x712072b621b6b2a5a2b12170a1b8b19872b6a1b5b2a5a285986496b19641))).map Grid.toRows)
private def box8141_10_gram19_run0 : Option (Grid 12) := box8141_10_gram19_run0Rows.map Grid.ofRows
private theorem box8141_10_gram19_run0_eq : (box8141_10_gram18_left.bind (run row8141Orientation.signs 15 0x712072b621b6b2a5a2b12170a1b8b19872b6a1b5b2a5a285986496b19641)) = box8141_10_gram19_run0 := by decide +kernel

private theorem box8141_10_gram19_run : box8141_10_gram18_left.bind (run row8141Orientation.signs 15 0x712072b621b6b2a5a2b12170a1b8b19872b6a1b5b2a5a285986496b19641) = box8141_10_gram19_run0 :=
  box8141_10_gram19_run0_eq

def box8141_10_gram19 : Tree 12 := .close 15 0x712072b621b6b2a5a2b12170a1b8b19872b6a1b5b2a5a285986496b19641
private theorem box8141_10_gram19_checked : box8141_10_gram19.checkToFrom row8141Orientation.signs (fun _ => false) box8141_10_gram18_left = true :=
  Tree.checkToFrom_close_eq box8141_10_gram19_run (by decide +kernel)

private def box8141_10_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_10_gram18_right.bind (run row8141Orientation.signs 19 0x605265b150916521519021906520921051baa1b850b890b7b197b097a1b592a5b08580919071))).map Grid.toRows)
private def box8141_10_gram20_run0 : Option (Grid 12) := box8141_10_gram20_run0Rows.map Grid.ofRows
private theorem box8141_10_gram20_run0_eq : (box8141_10_gram18_right.bind (run row8141Orientation.signs 19 0x605265b150916521519021906520921051baa1b850b890b7b197b097a1b592a5b08580919071)) = box8141_10_gram20_run0 := by decide +kernel

private theorem box8141_10_gram20_run : box8141_10_gram18_right.bind (run row8141Orientation.signs 19 0x605265b150916521519021906520921051baa1b850b890b7b197b097a1b592a5b08580919071) = box8141_10_gram20_run0 :=
  box8141_10_gram20_run0_eq

def box8141_10_gram20 : Tree 12 := .close 19 0x605265b150916521519021906520921051baa1b850b890b7b197b097a1b592a5b08580919071
private theorem box8141_10_gram20_checked : box8141_10_gram20.checkToFrom row8141Orientation.signs (fun _ => false) box8141_10_gram18_right = true :=
  Tree.checkToFrom_close_eq box8141_10_gram20_run (by decide +kernel)

def box8141_10_gram18 : Tree 12 := .split 36 0x8164607182b6619496b176b1b261217051b872b6b2a5a285b173b370b085b06282b6b276b2a5a2856071724050b882b6b27676b1804140317240b197b09781748074437140717031 1 9 (110883531131089) box8141_10_gram19 box8141_10_gram20
private theorem box8141_10_gram18_checked : box8141_10_gram18.checkToFrom row8141Orientation.signs (fun _ => false) box8141_10_gram16_right = true :=
  Tree.checkToFrom_split_eq box8141_10_gram18_run box8141_10_gram18_left_eq box8141_10_gram18_right_eq box8141_10_gram19_checked box8141_10_gram20_checked

def box8141_10_gram16 : Tree 12 := .split 1 0x9031 1 7 (92672094947244) box8141_10_gram17 box8141_10_gram18
private theorem box8141_10_gram16_checked : box8141_10_gram16.checkToFrom row8141Orientation.signs (fun _ => false) box8141_10_gram14_right = true :=
  Tree.checkToFrom_split_eq box8141_10_gram16_run box8141_10_gram16_left_eq box8141_10_gram16_right_eq box8141_10_gram17_checked box8141_10_gram18_checked

def box8141_10_gram14 : Tree 12 := .split 11 0x80414031b17390737243b06243716071407170313210 1 9 (100367851587902) box8141_10_gram15 box8141_10_gram16
private theorem box8141_10_gram14_checked : box8141_10_gram14.checkToFrom row8141Orientation.signs (fun _ => false) box8141_10_gram13_left = true :=
  Tree.checkToFrom_split_eq box8141_10_gram14_run box8141_10_gram14_left_eq box8141_10_gram14_right_eq box8141_10_gram15_checked box8141_10_gram16_checked

private def box8141_10_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_10_gram13_right.bind (run row8141Orientation.signs 1 0x1073))).map Grid.toRows)
private def box8141_10_gram21_run0 : Option (Grid 12) := box8141_10_gram21_run0Rows.map Grid.ofRows
private theorem box8141_10_gram21_run0_eq : (box8141_10_gram13_right.bind (run row8141Orientation.signs 1 0x1073)) = box8141_10_gram21_run0 := by decide +kernel

private theorem box8141_10_gram21_run : box8141_10_gram13_right.bind (run row8141Orientation.signs 1 0x1073) = box8141_10_gram21_run0 :=
  box8141_10_gram21_run0_eq

def box8141_10_gram21 : Tree 12 := .close 1 0x1073
private theorem box8141_10_gram21_checked : box8141_10_gram21.checkToFrom row8141Orientation.signs (fun _ => false) box8141_10_gram13_right = true :=
  Tree.checkToFrom_close_eq box8141_10_gram21_run (by decide +kernel)

def box8141_10_gram13 : Tree 12 := .split 3 0x2140b198b194 1 7 (104443791200908) box8141_10_gram14 box8141_10_gram21
private theorem box8141_10_gram13_checked : box8141_10_gram13.checkToFrom row8141Orientation.signs (fun _ => false) box8141_10_gram11_right = true :=
  Tree.checkToFrom_split_eq box8141_10_gram13_run box8141_10_gram13_left_eq box8141_10_gram13_right_eq box8141_10_gram14_checked box8141_10_gram21_checked

def box8141_10_gram11 : Tree 12 := .split 10 0x4371713070317130703171309073703171434371 1 9 (79336492501528) box8141_10_gram12 box8141_10_gram13
private theorem box8141_10_gram11_checked : box8141_10_gram11.checkToFrom row8141Orientation.signs (fun _ => false) box8141_10_gram1_right = true :=
  Tree.checkToFrom_split_eq box8141_10_gram11_run box8141_10_gram11_left_eq box8141_10_gram11_right_eq box8141_10_gram12_checked box8141_10_gram13_checked

def box8141_10_gram1 : Tree 12 := .split 10 0x76b996b776b996b776b996b776b996b776b98194 1 7 (80900398693581) box8141_10_gram2 box8141_10_gram11
theorem box8141_10_gram1_checked : box8141_10_gram1.checkToFrom row8141Orientation.signs (fun _ => false) box8141_10_gram0_left = true :=
  Tree.checkToFrom_split_eq box8141_10_gram1_run box8141_10_gram1_left_eq box8141_10_gram1_right_eq box8141_10_gram2_checked box8141_10_gram11_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
