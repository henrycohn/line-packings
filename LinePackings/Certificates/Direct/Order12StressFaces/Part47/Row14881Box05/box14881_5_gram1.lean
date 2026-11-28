module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part47.Row14881Box05.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part47.Row14881Box05.Bounds

/-! # Gram checks for row 14881 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box14881_5_gram1_run : box14881_5_gram0_left.bind (run row14881Orientation.signs 0 0x0) = box14881_5_gram0_left :=
  run_from_zero row14881Orientation.signs 0 box14881_5_gram0_left

private def box14881_5_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_5_gram0_left 0 0 3 11 (-123547285042882) false).map Grid.toRows)
private def box14881_5_gram1_left : Option (Grid 12) := box14881_5_gram1_leftRows.map Grid.ofRows
private theorem box14881_5_gram1_left_eq : splitChild? row14881Orientation.signs box14881_5_gram0_left 0 0 3 11 (-123547285042882) false = box14881_5_gram1_left := by decide +kernel

private def box14881_5_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_5_gram0_left 0 0 3 11 (-123547285042882) true).map Grid.toRows)
private def box14881_5_gram1_right : Option (Grid 12) := box14881_5_gram1_rightRows.map Grid.ofRows
private theorem box14881_5_gram1_right_eq : splitChild? row14881Orientation.signs box14881_5_gram0_left 0 0 3 11 (-123547285042882) true = box14881_5_gram1_right := by decide +kernel

private def box14881_5_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_5_gram1_left.bind (run row14881Orientation.signs 32 0xb182b132b281823182b021b0b280b180325032402130432053b832b850b8b097b38782b5b28587b38193b09397839173807350b2408182b042b0b980b250324050b8b097b38782b587b3b0939783807350b24281408184b043b042b0b390b980b250213070b950b8b09782b587b3b0939783807350b2408184b0b390b980b2503240421070b950b8b09787b3b0939783807350b287b1408184b043b042b0b390b98070b9b09787b3b093408184b0b390b980b18070b9b097b093b98070b9b093))).map Grid.toRows)
private def box14881_5_gram2_run0 : Option (Grid 12) := box14881_5_gram2_run0Rows.map Grid.ofRows
private theorem box14881_5_gram2_run0_eq : (box14881_5_gram1_left.bind (run row14881Orientation.signs 32 0xb182b132b281823182b021b0b280b180325032402130432053b832b850b8b097b38782b5b28587b38193b09397839173807350b2408182b042b0b980b250324050b8b097b38782b587b3b0939783807350b24281408184b043b042b0b390b980b250213070b950b8b09782b587b3b0939783807350b2408184b0b390b980b2503240421070b950b8b09787b3b0939783807350b287b1408184b043b042b0b390b98070b9b09787b3b093408184b0b390b980b18070b9b097b093b98070b9b093)) = box14881_5_gram2_run0 := by decide +kernel

private def box14881_5_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_5_gram2_run0.bind (run row14881Orientation.signs 32 0xb182b132b281823182b021b0b280b180325032402130432053b832b850b8b097b38782b5b28587b38193b09397839173807350b2408182b042b0b980b250324050b8b097b38782b587b3b0939783807350b24281408184b043b042b0b390b980b250213070b950b8b09782b587b3b0939783807350b2408184b0b390b980b250))).map Grid.toRows)
private def box14881_5_gram2_run32 : Option (Grid 12) := box14881_5_gram2_run32Rows.map Grid.ofRows
private theorem box14881_5_gram2_run32_eq : (box14881_5_gram2_run0.bind (run row14881Orientation.signs 32 0xb182b132b281823182b021b0b280b180325032402130432053b832b850b8b097b38782b5b28587b38193b09397839173807350b2408182b042b0b980b250324050b8b097b38782b587b3b0939783807350b24281408184b043b042b0b390b980b250213070b950b8b09782b587b3b0939783807350b2408184b0b390b980b250)) = box14881_5_gram2_run32 := by decide +kernel

private def box14881_5_gram2_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_5_gram2_run32.bind (run row14881Orientation.signs 32 0xb182b132b281823182b021b0b280b180325032402130432053b832b850b8b097b38782b5b28587b38193b09397839173807350b2408182b042b0b980b2503240))).map Grid.toRows)
private def box14881_5_gram2_run64 : Option (Grid 12) := box14881_5_gram2_run64Rows.map Grid.ofRows
private theorem box14881_5_gram2_run64_eq : (box14881_5_gram2_run32.bind (run row14881Orientation.signs 32 0xb182b132b281823182b021b0b280b180325032402130432053b832b850b8b097b38782b5b28587b38193b09397839173807350b2408182b042b0b980b2503240)) = box14881_5_gram2_run64 := by decide +kernel

private theorem box14881_5_gram2_run : box14881_5_gram1_left.bind (run row14881Orientation.signs 96 0xb182b132b281823182b021b0b280b180325032402130432053b832b850b8b097b38782b5b28587b38193b09397839173807350b2408182b042b0b980b250324050b8b097b38782b587b3b0939783807350b24281408184b043b042b0b390b980b250213070b950b8b09782b587b3b0939783807350b2408184b0b390b980b2503240421070b950b8b09787b3b0939783807350b287b1408184b043b042b0b390b98070b9b09787b3b093408184b0b390b980b18070b9b097b093b98070b9b093) = box14881_5_gram2_run64 :=
  run_from_eq row14881Orientation.signs 32 64 0xb182b132b281823182b021b0b280b180325032402130432053b832b850b8b097b38782b5b28587b38193b09397839173807350b2408182b042b0b980b250324050b8b097b38782b587b3b0939783807350b24281408184b043b042b0b390b980b250213070b950b8b09782b587b3b0939783807350b2408184b0b390b980b2503240421070b950b8b09787b3b0939783807350b287b1408184b043b042b0b390b98070b9b09787b3b093408184b0b390b980b18070b9b097b093b98070b9b093 box14881_5_gram2_run0_eq (run_from_eq row14881Orientation.signs 32 32 0xb182b132b281823182b021b0b280b180325032402130432053b832b850b8b097b38782b5b28587b38193b09397839173807350b2408182b042b0b980b250324050b8b097b38782b587b3b0939783807350b24281408184b043b042b0b390b980b250213070b950b8b09782b587b3b0939783807350b2408184b0b390b980b250 box14881_5_gram2_run32_eq (box14881_5_gram2_run64_eq))

def box14881_5_gram2 : Tree 12 := .close 96 0xb182b132b281823182b021b0b280b180325032402130432053b832b850b8b097b38782b5b28587b38193b09397839173807350b2408182b042b0b980b250324050b8b097b38782b587b3b0939783807350b24281408184b043b042b0b390b980b250213070b950b8b09782b587b3b0939783807350b2408184b0b390b980b2503240421070b950b8b09787b3b0939783807350b287b1408184b043b042b0b390b98070b9b09787b3b093408184b0b390b980b18070b9b097b093b98070b9b093
private theorem box14881_5_gram2_checked : box14881_5_gram2.checkToFrom row14881Orientation.signs (fun _ => false) box14881_5_gram1_left = true :=
  Tree.checkToFrom_close_eq box14881_5_gram2_run (by decide +kernel)

private theorem box14881_5_gram3_run : box14881_5_gram1_right.bind (run row14881Orientation.signs 0 0x0) = box14881_5_gram1_right :=
  run_from_zero row14881Orientation.signs 0 box14881_5_gram1_right

private def box14881_5_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_5_gram1_right 0 0 3 11 (-86611986087288) false).map Grid.toRows)
private def box14881_5_gram3_left : Option (Grid 12) := box14881_5_gram3_leftRows.map Grid.ofRows
private theorem box14881_5_gram3_left_eq : splitChild? row14881Orientation.signs box14881_5_gram1_right 0 0 3 11 (-86611986087288) false = box14881_5_gram3_left := by decide +kernel

private def box14881_5_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_5_gram1_right 0 0 3 11 (-86611986087288) true).map Grid.toRows)
private def box14881_5_gram3_right : Option (Grid 12) := box14881_5_gram3_rightRows.map Grid.ofRows
private theorem box14881_5_gram3_right_eq : splitChild? row14881Orientation.signs box14881_5_gram1_right 0 0 3 11 (-86611986087288) true = box14881_5_gram3_right := by decide +kernel

private def box14881_5_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_5_gram3_left.bind (run row14881Orientation.signs 1 0x53b8))).map Grid.toRows)
private def box14881_5_gram4_run0 : Option (Grid 12) := box14881_5_gram4_run0Rows.map Grid.ofRows
private theorem box14881_5_gram4_run0_eq : (box14881_5_gram3_left.bind (run row14881Orientation.signs 1 0x53b8)) = box14881_5_gram4_run0 := by decide +kernel

private theorem box14881_5_gram4_run : box14881_5_gram3_left.bind (run row14881Orientation.signs 1 0x53b8) = box14881_5_gram4_run0 :=
  box14881_5_gram4_run0_eq

private def box14881_5_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_5_gram4_run0 0 0 1 11 (77065961169307) false).map Grid.toRows)
private def box14881_5_gram4_left : Option (Grid 12) := box14881_5_gram4_leftRows.map Grid.ofRows
private theorem box14881_5_gram4_left_eq : splitChild? row14881Orientation.signs box14881_5_gram4_run0 0 0 1 11 (77065961169307) false = box14881_5_gram4_left := by decide +kernel

private def box14881_5_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_5_gram4_run0 0 0 1 11 (77065961169307) true).map Grid.toRows)
private def box14881_5_gram4_right : Option (Grid 12) := box14881_5_gram4_rightRows.map Grid.ofRows
private theorem box14881_5_gram4_right_eq : splitChild? row14881Orientation.signs box14881_5_gram4_run0 0 0 1 11 (77065961169307) true = box14881_5_gram4_right := by decide +kernel

private def box14881_5_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_5_gram4_left.bind (run row14881Orientation.signs 11 0x50b8b097b987978370838073705350b287b1b081b041))).map Grid.toRows)
private def box14881_5_gram5_run0 : Option (Grid 12) := box14881_5_gram5_run0Rows.map Grid.ofRows
private theorem box14881_5_gram5_run0_eq : (box14881_5_gram4_left.bind (run row14881Orientation.signs 11 0x50b8b097b987978370838073705350b287b1b081b041)) = box14881_5_gram5_run0 := by decide +kernel

private theorem box14881_5_gram5_run : box14881_5_gram4_left.bind (run row14881Orientation.signs 11 0x50b8b097b987978370838073705350b287b1b081b041) = box14881_5_gram5_run0 :=
  box14881_5_gram5_run0_eq

def box14881_5_gram5 : Tree 12 := .close 11 0x50b8b097b987978370838073705350b287b1b081b041
private theorem box14881_5_gram5_checked : box14881_5_gram5.checkToFrom row14881Orientation.signs (fun _ => false) box14881_5_gram4_left = true :=
  Tree.checkToFrom_close_eq box14881_5_gram5_run (by decide +kernel)

private theorem box14881_5_gram6_run : box14881_5_gram4_right.bind (run row14881Orientation.signs 0 0x0) = box14881_5_gram4_right :=
  run_from_zero row14881Orientation.signs 0 box14881_5_gram4_right

private def box14881_5_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_5_gram4_right 0 0 3 11 (-105079635565085) false).map Grid.toRows)
private def box14881_5_gram6_left : Option (Grid 12) := box14881_5_gram6_leftRows.map Grid.ofRows
private theorem box14881_5_gram6_left_eq : splitChild? row14881Orientation.signs box14881_5_gram4_right 0 0 3 11 (-105079635565085) false = box14881_5_gram6_left := by decide +kernel

private def box14881_5_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_5_gram4_right 0 0 3 11 (-105079635565085) true).map Grid.toRows)
private def box14881_5_gram6_right : Option (Grid 12) := box14881_5_gram6_rightRows.map Grid.ofRows
private theorem box14881_5_gram6_right_eq : splitChild? row14881Orientation.signs box14881_5_gram4_right 0 0 3 11 (-105079635565085) true = box14881_5_gram6_right := by decide +kernel

private def box14881_5_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_5_gram6_left.bind (run row14881Orientation.signs 24 0x20b882b5b285b05350b282b0b25050b8b05350b2b052b250b0979783b0838073507350b275b853b887b370b3b093b983))).map Grid.toRows)
private def box14881_5_gram7_run0 : Option (Grid 12) := box14881_5_gram7_run0Rows.map Grid.ofRows
private theorem box14881_5_gram7_run0_eq : (box14881_5_gram6_left.bind (run row14881Orientation.signs 24 0x20b882b5b285b05350b282b0b25050b8b05350b2b052b250b0979783b0838073507350b275b853b887b370b3b093b983)) = box14881_5_gram7_run0 := by decide +kernel

private theorem box14881_5_gram7_run : box14881_5_gram6_left.bind (run row14881Orientation.signs 24 0x20b882b5b285b05350b282b0b25050b8b05350b2b052b250b0979783b0838073507350b275b853b887b370b3b093b983) = box14881_5_gram7_run0 :=
  box14881_5_gram7_run0_eq

def box14881_5_gram7 : Tree 12 := .close 24 0x20b882b5b285b05350b282b0b25050b8b05350b2b052b250b0979783b0838073507350b275b853b887b370b3b093b983
private theorem box14881_5_gram7_checked : box14881_5_gram7.checkToFrom row14881Orientation.signs (fun _ => false) box14881_5_gram6_left = true :=
  Tree.checkToFrom_close_eq box14881_5_gram7_run (by decide +kernel)

private def box14881_5_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_5_gram6_right.bind (run row14881Orientation.signs 6 0xb081b0979783807353b887b3))).map Grid.toRows)
private def box14881_5_gram8_run0 : Option (Grid 12) := box14881_5_gram8_run0Rows.map Grid.ofRows
private theorem box14881_5_gram8_run0_eq : (box14881_5_gram6_right.bind (run row14881Orientation.signs 6 0xb081b0979783807353b887b3)) = box14881_5_gram8_run0 := by decide +kernel

private theorem box14881_5_gram8_run : box14881_5_gram6_right.bind (run row14881Orientation.signs 6 0xb081b0979783807353b887b3) = box14881_5_gram8_run0 :=
  box14881_5_gram8_run0_eq

private def box14881_5_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_5_gram8_run0 0 0 1 11 (92319013639927) false).map Grid.toRows)
private def box14881_5_gram8_left : Option (Grid 12) := box14881_5_gram8_leftRows.map Grid.ofRows
private theorem box14881_5_gram8_left_eq : splitChild? row14881Orientation.signs box14881_5_gram8_run0 0 0 1 11 (92319013639927) false = box14881_5_gram8_left := by decide +kernel

private def box14881_5_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_5_gram8_run0 0 0 1 11 (92319013639927) true).map Grid.toRows)
private def box14881_5_gram8_right : Option (Grid 12) := box14881_5_gram8_rightRows.map Grid.ofRows
private theorem box14881_5_gram8_right_eq : splitChild? row14881Orientation.signs box14881_5_gram8_run0 0 0 1 11 (92319013639927) true = box14881_5_gram8_right := by decide +kernel

private def box14881_5_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_5_gram8_left.bind (run row14881Orientation.signs 2 0xb081b031))).map Grid.toRows)
private def box14881_5_gram9_run0 : Option (Grid 12) := box14881_5_gram9_run0Rows.map Grid.ofRows
private theorem box14881_5_gram9_run0_eq : (box14881_5_gram8_left.bind (run row14881Orientation.signs 2 0xb081b031)) = box14881_5_gram9_run0 := by decide +kernel

private theorem box14881_5_gram9_run : box14881_5_gram8_left.bind (run row14881Orientation.signs 2 0xb081b031) = box14881_5_gram9_run0 :=
  box14881_5_gram9_run0_eq

def box14881_5_gram9 : Tree 12 := .close 2 0xb081b031
private theorem box14881_5_gram9_checked : box14881_5_gram9.checkToFrom row14881Orientation.signs (fun _ => false) box14881_5_gram8_left = true :=
  Tree.checkToFrom_close_eq box14881_5_gram9_run (by decide +kernel)

private def box14881_5_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_5_gram8_right.bind (run row14881Orientation.signs 14 0x312032b821b882b5b28582b1213032b882b5b25332b0b253321021b0))).map Grid.toRows)
private def box14881_5_gram10_run0 : Option (Grid 12) := box14881_5_gram10_run0Rows.map Grid.ofRows
private theorem box14881_5_gram10_run0_eq : (box14881_5_gram8_right.bind (run row14881Orientation.signs 14 0x312032b821b882b5b28582b1213032b882b5b25332b0b253321021b0)) = box14881_5_gram10_run0 := by decide +kernel

private theorem box14881_5_gram10_run : box14881_5_gram8_right.bind (run row14881Orientation.signs 14 0x312032b821b882b5b28582b1213032b882b5b25332b0b253321021b0) = box14881_5_gram10_run0 :=
  box14881_5_gram10_run0_eq

def box14881_5_gram10 : Tree 12 := .close 14 0x312032b821b882b5b28582b1213032b882b5b25332b0b253321021b0
private theorem box14881_5_gram10_checked : box14881_5_gram10.checkToFrom row14881Orientation.signs (fun _ => false) box14881_5_gram8_right = true :=
  Tree.checkToFrom_close_eq box14881_5_gram10_run (by decide +kernel)

def box14881_5_gram8 : Tree 12 := .split 6 0xb081b0979783807353b887b3 1 11 (92319013639927) box14881_5_gram9 box14881_5_gram10
private theorem box14881_5_gram8_checked : box14881_5_gram8.checkToFrom row14881Orientation.signs (fun _ => false) box14881_5_gram6_right = true :=
  Tree.checkToFrom_split_eq box14881_5_gram8_run box14881_5_gram8_left_eq box14881_5_gram8_right_eq box14881_5_gram9_checked box14881_5_gram10_checked

def box14881_5_gram6 : Tree 12 := .split 0 0x0 3 11 (-105079635565085) box14881_5_gram7 box14881_5_gram8
private theorem box14881_5_gram6_checked : box14881_5_gram6.checkToFrom row14881Orientation.signs (fun _ => false) box14881_5_gram4_right = true :=
  Tree.checkToFrom_split_eq box14881_5_gram6_run box14881_5_gram6_left_eq box14881_5_gram6_right_eq box14881_5_gram7_checked box14881_5_gram8_checked

def box14881_5_gram4 : Tree 12 := .split 1 0x53b8 1 11 (77065961169307) box14881_5_gram5 box14881_5_gram6
private theorem box14881_5_gram4_checked : box14881_5_gram4.checkToFrom row14881Orientation.signs (fun _ => false) box14881_5_gram3_left = true :=
  Tree.checkToFrom_split_eq box14881_5_gram4_run box14881_5_gram4_left_eq box14881_5_gram4_right_eq box14881_5_gram5_checked box14881_5_gram6_checked

private def box14881_5_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_5_gram3_right.bind (run row14881Orientation.signs 16 0xb031b09790b370b3b193b9839173b081b397b09797837083807387b187b3b193))).map Grid.toRows)
private def box14881_5_gram11_run0 : Option (Grid 12) := box14881_5_gram11_run0Rows.map Grid.ofRows
private theorem box14881_5_gram11_run0_eq : (box14881_5_gram3_right.bind (run row14881Orientation.signs 16 0xb031b09790b370b3b193b9839173b081b397b09797837083807387b187b3b193)) = box14881_5_gram11_run0 := by decide +kernel

private theorem box14881_5_gram11_run : box14881_5_gram3_right.bind (run row14881Orientation.signs 16 0xb031b09790b370b3b193b9839173b081b397b09797837083807387b187b3b193) = box14881_5_gram11_run0 :=
  box14881_5_gram11_run0_eq

def box14881_5_gram11 : Tree 12 := .close 16 0xb031b09790b370b3b193b9839173b081b397b09797837083807387b187b3b193
private theorem box14881_5_gram11_checked : box14881_5_gram11.checkToFrom row14881Orientation.signs (fun _ => false) box14881_5_gram3_right = true :=
  Tree.checkToFrom_close_eq box14881_5_gram11_run (by decide +kernel)

def box14881_5_gram3 : Tree 12 := .split 0 0x0 3 11 (-86611986087288) box14881_5_gram4 box14881_5_gram11
private theorem box14881_5_gram3_checked : box14881_5_gram3.checkToFrom row14881Orientation.signs (fun _ => false) box14881_5_gram1_right = true :=
  Tree.checkToFrom_split_eq box14881_5_gram3_run box14881_5_gram3_left_eq box14881_5_gram3_right_eq box14881_5_gram4_checked box14881_5_gram11_checked

def box14881_5_gram1 : Tree 12 := .split 0 0x0 3 11 (-123547285042882) box14881_5_gram2 box14881_5_gram3
theorem box14881_5_gram1_checked : box14881_5_gram1.checkToFrom row14881Orientation.signs (fun _ => false) box14881_5_gram0_left = true :=
  Tree.checkToFrom_split_eq box14881_5_gram1_run box14881_5_gram1_left_eq box14881_5_gram1_right_eq box14881_5_gram2_checked box14881_5_gram3_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
