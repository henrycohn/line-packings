module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part47.Row14881Box08.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part47.Row14881Box08.Bounds

/-! # Gram checks for row 14881 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box14881_8_gram1_run : box14881_8_gram0_left.bind (run row14881Orientation.signs 0 0x0) = box14881_8_gram0_left :=
  run_from_zero row14881Orientation.signs 0 box14881_8_gram0_left

private def box14881_8_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_8_gram0_left 0 0 3 11 (-127813508010282) false).map Grid.toRows)
private def box14881_8_gram1_left : Option (Grid 12) := box14881_8_gram1_leftRows.map Grid.ofRows
private theorem box14881_8_gram1_left_eq : splitChild? row14881Orientation.signs box14881_8_gram0_left 0 0 3 11 (-127813508010282) false = box14881_8_gram1_left := by decide +kernel

private def box14881_8_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_8_gram0_left 0 0 3 11 (-127813508010282) true).map Grid.toRows)
private def box14881_8_gram1_right : Option (Grid 12) := box14881_8_gram1_rightRows.map Grid.ofRows
private theorem box14881_8_gram1_right_eq : splitChild? row14881Orientation.signs box14881_8_gram0_left 0 0 3 11 (-127813508010282) true = box14881_8_gram1_right := by decide +kernel

private def box14881_8_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_8_gram1_left.bind (run row14881Orientation.signs 32 0x321032b821b8b38782b5b28587b382b0b280213032b8b097b38782b5b28587b382b0b980b250324070b950b8b097b38782b5b0939783807350b242b0b980b25070b950b8b09787b3b0939783807350b2b390b980b25070b950b8b09787b3b09397838073b390b98070b9b09787b3b0939783807350b243b0b390b98070b9b09787b3b093b390b980b097b093b98070b9b093))).map Grid.toRows)
private def box14881_8_gram2_run0 : Option (Grid 12) := box14881_8_gram2_run0Rows.map Grid.ofRows
private theorem box14881_8_gram2_run0_eq : (box14881_8_gram1_left.bind (run row14881Orientation.signs 32 0x321032b821b8b38782b5b28587b382b0b280213032b8b097b38782b5b28587b382b0b980b250324070b950b8b097b38782b5b0939783807350b242b0b980b25070b950b8b09787b3b0939783807350b2b390b980b25070b950b8b09787b3b09397838073b390b98070b9b09787b3b0939783807350b243b0b390b98070b9b09787b3b093b390b980b097b093b98070b9b093)) = box14881_8_gram2_run0 := by decide +kernel

private def box14881_8_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_8_gram2_run0.bind (run row14881Orientation.signs 32 0x321032b821b8b38782b5b28587b382b0b280213032b8b097b38782b5b28587b382b0b980b250324070b950b8b097b38782b5b0939783807350b242b0b980b25070b950b8b09787b3b0939783807350b2b390))).map Grid.toRows)
private def box14881_8_gram2_run32 : Option (Grid 12) := box14881_8_gram2_run32Rows.map Grid.ofRows
private theorem box14881_8_gram2_run32_eq : (box14881_8_gram2_run0.bind (run row14881Orientation.signs 32 0x321032b821b8b38782b5b28587b382b0b280213032b8b097b38782b5b28587b382b0b980b250324070b950b8b097b38782b5b0939783807350b242b0b980b25070b950b8b09787b3b0939783807350b2b390)) = box14881_8_gram2_run32 := by decide +kernel

private def box14881_8_gram2_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_8_gram2_run32.bind (run row14881Orientation.signs 9 0x321032b821b8b38782b5b28587b382b0b280))).map Grid.toRows)
private def box14881_8_gram2_run64 : Option (Grid 12) := box14881_8_gram2_run64Rows.map Grid.ofRows
private theorem box14881_8_gram2_run64_eq : (box14881_8_gram2_run32.bind (run row14881Orientation.signs 9 0x321032b821b8b38782b5b28587b382b0b280)) = box14881_8_gram2_run64 := by decide +kernel

private theorem box14881_8_gram2_run : box14881_8_gram1_left.bind (run row14881Orientation.signs 73 0x321032b821b8b38782b5b28587b382b0b280213032b8b097b38782b5b28587b382b0b980b250324070b950b8b097b38782b5b0939783807350b242b0b980b25070b950b8b09787b3b0939783807350b2b390b980b25070b950b8b09787b3b09397838073b390b98070b9b09787b3b0939783807350b243b0b390b98070b9b09787b3b093b390b980b097b093b98070b9b093) = box14881_8_gram2_run64 :=
  run_from_eq row14881Orientation.signs 32 41 0x321032b821b8b38782b5b28587b382b0b280213032b8b097b38782b5b28587b382b0b980b250324070b950b8b097b38782b5b0939783807350b242b0b980b25070b950b8b09787b3b0939783807350b2b390b980b25070b950b8b09787b3b09397838073b390b98070b9b09787b3b0939783807350b243b0b390b98070b9b09787b3b093b390b980b097b093b98070b9b093 box14881_8_gram2_run0_eq (run_from_eq row14881Orientation.signs 32 9 0x321032b821b8b38782b5b28587b382b0b280213032b8b097b38782b5b28587b382b0b980b250324070b950b8b097b38782b5b0939783807350b242b0b980b25070b950b8b09787b3b0939783807350b2b390 box14881_8_gram2_run32_eq (box14881_8_gram2_run64_eq))

def box14881_8_gram2 : Tree 12 := .close 73 0x321032b821b8b38782b5b28587b382b0b280213032b8b097b38782b5b28587b382b0b980b250324070b950b8b097b38782b5b0939783807350b242b0b980b25070b950b8b09787b3b0939783807350b2b390b980b25070b950b8b09787b3b09397838073b390b98070b9b09787b3b0939783807350b243b0b390b98070b9b09787b3b093b390b980b097b093b98070b9b093
private theorem box14881_8_gram2_checked : box14881_8_gram2.checkToFrom row14881Orientation.signs (fun _ => false) box14881_8_gram1_left = true :=
  Tree.checkToFrom_close_eq box14881_8_gram2_run (by decide +kernel)

private theorem box14881_8_gram3_run : box14881_8_gram1_right.bind (run row14881Orientation.signs 0 0x0) = box14881_8_gram1_right :=
  run_from_zero row14881Orientation.signs 0 box14881_8_gram1_right

private def box14881_8_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_8_gram1_right 0 0 3 11 (-90103346834639) false).map Grid.toRows)
private def box14881_8_gram3_left : Option (Grid 12) := box14881_8_gram3_leftRows.map Grid.ofRows
private theorem box14881_8_gram3_left_eq : splitChild? row14881Orientation.signs box14881_8_gram1_right 0 0 3 11 (-90103346834639) false = box14881_8_gram3_left := by decide +kernel

private def box14881_8_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_8_gram1_right 0 0 3 11 (-90103346834639) true).map Grid.toRows)
private def box14881_8_gram3_right : Option (Grid 12) := box14881_8_gram3_rightRows.map Grid.ofRows
private theorem box14881_8_gram3_right_eq : splitChild? row14881Orientation.signs box14881_8_gram1_right 0 0 3 11 (-90103346834639) true = box14881_8_gram3_right := by decide +kernel

private def box14881_8_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_8_gram3_left.bind (run row14881Orientation.signs 1 0x53b8))).map Grid.toRows)
private def box14881_8_gram4_run0 : Option (Grid 12) := box14881_8_gram4_run0Rows.map Grid.ofRows
private theorem box14881_8_gram4_run0_eq : (box14881_8_gram3_left.bind (run row14881Orientation.signs 1 0x53b8)) = box14881_8_gram4_run0 := by decide +kernel

private theorem box14881_8_gram4_run : box14881_8_gram3_left.bind (run row14881Orientation.signs 1 0x53b8) = box14881_8_gram4_run0 :=
  box14881_8_gram4_run0_eq

private def box14881_8_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_8_gram4_run0 0 0 1 11 (71377470909277) false).map Grid.toRows)
private def box14881_8_gram4_left : Option (Grid 12) := box14881_8_gram4_leftRows.map Grid.ofRows
private theorem box14881_8_gram4_left_eq : splitChild? row14881Orientation.signs box14881_8_gram4_run0 0 0 1 11 (71377470909277) false = box14881_8_gram4_left := by decide +kernel

private def box14881_8_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_8_gram4_run0 0 0 1 11 (71377470909277) true).map Grid.toRows)
private def box14881_8_gram4_right : Option (Grid 12) := box14881_8_gram4_rightRows.map Grid.ofRows
private theorem box14881_8_gram4_right_eq : splitChild? row14881Orientation.signs box14881_8_gram4_run0 0 0 1 11 (71377470909277) true = box14881_8_gram4_right := by decide +kernel

private def box14881_8_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_8_gram4_left.bind (run row14881Orientation.signs 15 0x753075b853b850b8b097b987b387978370838073705350b287b1b081b041))).map Grid.toRows)
private def box14881_8_gram5_run0 : Option (Grid 12) := box14881_8_gram5_run0Rows.map Grid.ofRows
private theorem box14881_8_gram5_run0_eq : (box14881_8_gram4_left.bind (run row14881Orientation.signs 15 0x753075b853b850b8b097b987b387978370838073705350b287b1b081b041)) = box14881_8_gram5_run0 := by decide +kernel

private theorem box14881_8_gram5_run : box14881_8_gram4_left.bind (run row14881Orientation.signs 15 0x753075b853b850b8b097b987b387978370838073705350b287b1b081b041) = box14881_8_gram5_run0 :=
  box14881_8_gram5_run0_eq

def box14881_8_gram5 : Tree 12 := .close 15 0x753075b853b850b8b097b987b387978370838073705350b287b1b081b041
private theorem box14881_8_gram5_checked : box14881_8_gram5.checkToFrom row14881Orientation.signs (fun _ => false) box14881_8_gram4_left = true :=
  Tree.checkToFrom_close_eq box14881_8_gram5_run (by decide +kernel)

private theorem box14881_8_gram6_run : box14881_8_gram4_right.bind (run row14881Orientation.signs 0 0x0) = box14881_8_gram4_right :=
  run_from_zero row14881Orientation.signs 0 box14881_8_gram4_right

private def box14881_8_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_8_gram4_right 0 0 3 11 (-108958427422461) false).map Grid.toRows)
private def box14881_8_gram6_left : Option (Grid 12) := box14881_8_gram6_leftRows.map Grid.ofRows
private theorem box14881_8_gram6_left_eq : splitChild? row14881Orientation.signs box14881_8_gram4_right 0 0 3 11 (-108958427422461) false = box14881_8_gram6_left := by decide +kernel

private def box14881_8_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_8_gram4_right 0 0 3 11 (-108958427422461) true).map Grid.toRows)
private def box14881_8_gram6_right : Option (Grid 12) := box14881_8_gram6_rightRows.map Grid.ofRows
private theorem box14881_8_gram6_right_eq : splitChild? row14881Orientation.signs box14881_8_gram4_right 0 0 3 11 (-108958427422461) true = box14881_8_gram6_right := by decide +kernel

private def box14881_8_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_8_gram6_left.bind (run row14881Orientation.signs 23 0x312032b821b882b5b28582b1213032b882b5b25332b0b2503210b05221b0507350b275b853b887b3b093b983b073))).map Grid.toRows)
private def box14881_8_gram7_run0 : Option (Grid 12) := box14881_8_gram7_run0Rows.map Grid.ofRows
private theorem box14881_8_gram7_run0_eq : (box14881_8_gram6_left.bind (run row14881Orientation.signs 23 0x312032b821b882b5b28582b1213032b882b5b25332b0b2503210b05221b0507350b275b853b887b3b093b983b073)) = box14881_8_gram7_run0 := by decide +kernel

private theorem box14881_8_gram7_run : box14881_8_gram6_left.bind (run row14881Orientation.signs 23 0x312032b821b882b5b28582b1213032b882b5b25332b0b2503210b05221b0507350b275b853b887b3b093b983b073) = box14881_8_gram7_run0 :=
  box14881_8_gram7_run0_eq

def box14881_8_gram7 : Tree 12 := .close 23 0x312032b821b882b5b28582b1213032b882b5b25332b0b2503210b05221b0507350b275b853b887b3b093b983b073
private theorem box14881_8_gram7_checked : box14881_8_gram7.checkToFrom row14881Orientation.signs (fun _ => false) box14881_8_gram6_left = true :=
  Tree.checkToFrom_close_eq box14881_8_gram7_run (by decide +kernel)

private def box14881_8_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_8_gram6_right.bind (run row14881Orientation.signs 32 0x64a996b794a6967596a4b63265326432b2814281432194b084b04280213032b882b56375b253b082653232b0948032b882b582b3b253659243b092b042b032b092b3b2534081321021b0215051939173507350b2b052b0816397b09795b375b397838073507353b896b7928587b395b3b983))).map Grid.toRows)
private def box14881_8_gram8_run0 : Option (Grid 12) := box14881_8_gram8_run0Rows.map Grid.ofRows
private theorem box14881_8_gram8_run0_eq : (box14881_8_gram6_right.bind (run row14881Orientation.signs 32 0x64a996b794a6967596a4b63265326432b2814281432194b084b04280213032b882b56375b253b082653232b0948032b882b582b3b253659243b092b042b032b092b3b2534081321021b0215051939173507350b2b052b0816397b09795b375b397838073507353b896b7928587b395b3b983)) = box14881_8_gram8_run0 := by decide +kernel

private def box14881_8_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_8_gram8_run0.bind (run row14881Orientation.signs 25 0x64a996b794a6967596a4b63265326432b2814281432194b084b04280213032b882b56375b253b082653232b0948032b882b5))).map Grid.toRows)
private def box14881_8_gram8_run32 : Option (Grid 12) := box14881_8_gram8_run32Rows.map Grid.ofRows
private theorem box14881_8_gram8_run32_eq : (box14881_8_gram8_run0.bind (run row14881Orientation.signs 25 0x64a996b794a6967596a4b63265326432b2814281432194b084b04280213032b882b56375b253b082653232b0948032b882b5)) = box14881_8_gram8_run32 := by decide +kernel

private theorem box14881_8_gram8_run : box14881_8_gram6_right.bind (run row14881Orientation.signs 57 0x64a996b794a6967596a4b63265326432b2814281432194b084b04280213032b882b56375b253b082653232b0948032b882b582b3b253659243b092b042b032b092b3b2534081321021b0215051939173507350b2b052b0816397b09795b375b397838073507353b896b7928587b395b3b983) = box14881_8_gram8_run32 :=
  run_from_eq row14881Orientation.signs 32 25 0x64a996b794a6967596a4b63265326432b2814281432194b084b04280213032b882b56375b253b082653232b0948032b882b582b3b253659243b092b042b032b092b3b2534081321021b0215051939173507350b2b052b0816397b09795b375b397838073507353b896b7928587b395b3b983 box14881_8_gram8_run0_eq (box14881_8_gram8_run32_eq)

def box14881_8_gram8 : Tree 12 := .close 57 0x64a996b794a6967596a4b63265326432b2814281432194b084b04280213032b882b56375b253b082653232b0948032b882b582b3b253659243b092b042b032b092b3b2534081321021b0215051939173507350b2b052b0816397b09795b375b397838073507353b896b7928587b395b3b983
private theorem box14881_8_gram8_checked : box14881_8_gram8.checkToFrom row14881Orientation.signs (fun _ => false) box14881_8_gram6_right = true :=
  Tree.checkToFrom_close_eq box14881_8_gram8_run (by decide +kernel)

def box14881_8_gram6 : Tree 12 := .split 0 0x0 3 11 (-108958427422461) box14881_8_gram7 box14881_8_gram8
private theorem box14881_8_gram6_checked : box14881_8_gram6.checkToFrom row14881Orientation.signs (fun _ => false) box14881_8_gram4_right = true :=
  Tree.checkToFrom_split_eq box14881_8_gram6_run box14881_8_gram6_left_eq box14881_8_gram6_right_eq box14881_8_gram7_checked box14881_8_gram8_checked

def box14881_8_gram4 : Tree 12 := .split 1 0x53b8 1 11 (71377470909277) box14881_8_gram5 box14881_8_gram6
private theorem box14881_8_gram4_checked : box14881_8_gram4.checkToFrom row14881Orientation.signs (fun _ => false) box14881_8_gram3_left = true :=
  Tree.checkToFrom_split_eq box14881_8_gram4_run box14881_8_gram4_left_eq box14881_8_gram4_right_eq box14881_8_gram5_checked box14881_8_gram6_checked

private def box14881_8_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_8_gram3_right.bind (run row14881Orientation.signs 11 0x30b1b031b081b097b1937093b983978387b1b397b193))).map Grid.toRows)
private def box14881_8_gram9_run0 : Option (Grid 12) := box14881_8_gram9_run0Rows.map Grid.ofRows
private theorem box14881_8_gram9_run0_eq : (box14881_8_gram3_right.bind (run row14881Orientation.signs 11 0x30b1b031b081b097b1937093b983978387b1b397b193)) = box14881_8_gram9_run0 := by decide +kernel

private theorem box14881_8_gram9_run : box14881_8_gram3_right.bind (run row14881Orientation.signs 11 0x30b1b031b081b097b1937093b983978387b1b397b193) = box14881_8_gram9_run0 :=
  box14881_8_gram9_run0_eq

def box14881_8_gram9 : Tree 12 := .close 11 0x30b1b031b081b097b1937093b983978387b1b397b193
private theorem box14881_8_gram9_checked : box14881_8_gram9.checkToFrom row14881Orientation.signs (fun _ => false) box14881_8_gram3_right = true :=
  Tree.checkToFrom_close_eq box14881_8_gram9_run (by decide +kernel)

def box14881_8_gram3 : Tree 12 := .split 0 0x0 3 11 (-90103346834639) box14881_8_gram4 box14881_8_gram9
private theorem box14881_8_gram3_checked : box14881_8_gram3.checkToFrom row14881Orientation.signs (fun _ => false) box14881_8_gram1_right = true :=
  Tree.checkToFrom_split_eq box14881_8_gram3_run box14881_8_gram3_left_eq box14881_8_gram3_right_eq box14881_8_gram4_checked box14881_8_gram9_checked

def box14881_8_gram1 : Tree 12 := .split 0 0x0 3 11 (-127813508010282) box14881_8_gram2 box14881_8_gram3
theorem box14881_8_gram1_checked : box14881_8_gram1.checkToFrom row14881Orientation.signs (fun _ => false) box14881_8_gram0_left = true :=
  Tree.checkToFrom_split_eq box14881_8_gram1_run box14881_8_gram1_left_eq box14881_8_gram1_right_eq box14881_8_gram2_checked box14881_8_gram3_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
