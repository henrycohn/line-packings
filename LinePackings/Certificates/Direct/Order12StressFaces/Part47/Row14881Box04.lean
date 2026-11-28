module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part47.Row14881Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part47.Row14881Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 14881 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box14881_4_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row14881Pattern row14881Cuts (205265626766245, 205635062673177)))).map Grid.toRows)
private def box14881_4_start : Option (Grid 12) := box14881_4_startRows.map Grid.ofRows
private theorem box14881_4_start_eq : (some (angleStart row14881Pattern row14881Cuts (205265626766245, 205635062673177))) = box14881_4_start := by decide +kernel

private def box14881_4_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_4_start.bind (run row14881Orientation.signs 17 0xb285321082b5b2852130321082b5b28521303210b09782b5b2855183b08140812130))).map Grid.toRows)
private def box14881_4_gram0_run0 : Option (Grid 12) := box14881_4_gram0_run0Rows.map Grid.ofRows
private theorem box14881_4_gram0_run0_eq : (box14881_4_start.bind (run row14881Orientation.signs 17 0xb285321082b5b2852130321082b5b28521303210b09782b5b2855183b08140812130)) = box14881_4_gram0_run0 := by decide +kernel

private theorem box14881_4_gram0_run : box14881_4_start.bind (run row14881Orientation.signs 17 0xb285321082b5b2852130321082b5b28521303210b09782b5b2855183b08140812130) = box14881_4_gram0_run0 :=
  box14881_4_gram0_run0_eq

private def box14881_4_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_4_gram0_run0 0 0 1 11 (109090974851718) false).map Grid.toRows)
private def box14881_4_gram0_left : Option (Grid 12) := box14881_4_gram0_leftRows.map Grid.ofRows
private theorem box14881_4_gram0_left_eq : splitChild? row14881Orientation.signs box14881_4_gram0_run0 0 0 1 11 (109090974851718) false = box14881_4_gram0_left := by decide +kernel

private def box14881_4_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_4_gram0_run0 0 0 1 11 (109090974851718) true).map Grid.toRows)
private def box14881_4_gram0_right : Option (Grid 12) := box14881_4_gram0_rightRows.map Grid.ofRows
private theorem box14881_4_gram0_right_eq : splitChild? row14881Orientation.signs box14881_4_gram0_run0 0 0 1 11 (109090974851718) true = box14881_4_gram0_right := by decide +kernel

private theorem box14881_4_gram1_run : box14881_4_gram0_left.bind (run row14881Orientation.signs 0 0x0) = box14881_4_gram0_left :=
  run_from_zero row14881Orientation.signs 0 box14881_4_gram0_left

private def box14881_4_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_4_gram0_left 0 0 3 11 (-122194418570181) false).map Grid.toRows)
private def box14881_4_gram1_left : Option (Grid 12) := box14881_4_gram1_leftRows.map Grid.ofRows
private theorem box14881_4_gram1_left_eq : splitChild? row14881Orientation.signs box14881_4_gram0_left 0 0 3 11 (-122194418570181) false = box14881_4_gram1_left := by decide +kernel

private def box14881_4_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_4_gram0_left 0 0 3 11 (-122194418570181) true).map Grid.toRows)
private def box14881_4_gram1_right : Option (Grid 12) := box14881_4_gram1_rightRows.map Grid.ofRows
private theorem box14881_4_gram1_right_eq : splitChild? row14881Orientation.signs box14881_4_gram0_left 0 0 3 11 (-122194418570181) true = box14881_4_gram1_right := by decide +kernel

private def box14881_4_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_4_gram1_left.bind (run row14881Orientation.signs 32 0x50323250324053b832b850b8b38782b5b28587b3807350b2b052408184b043b082b042b0b25050b8b097b38782b587b3b0939783807350b2b980b25050b8b097b38787b3b0938073b390b980b09787b3b09397838073b390b980b09787b3b09350b2b390b98070b9b097b093b980b093))).map Grid.toRows)
private def box14881_4_gram2_run0 : Option (Grid 12) := box14881_4_gram2_run0Rows.map Grid.ofRows
private theorem box14881_4_gram2_run0_eq : (box14881_4_gram1_left.bind (run row14881Orientation.signs 32 0x50323250324053b832b850b8b38782b5b28587b3807350b2b052408184b043b082b042b0b25050b8b097b38782b587b3b0939783807350b2b980b25050b8b097b38787b3b0938073b390b980b09787b3b09397838073b390b980b09787b3b09350b2b390b98070b9b097b093b980b093)) = box14881_4_gram2_run0 := by decide +kernel

private def box14881_4_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_4_gram2_run0.bind (run row14881Orientation.signs 24 0x50323250324053b832b850b8b38782b5b28587b3807350b2b052408184b043b082b042b0b25050b8b097b38782b587b3))).map Grid.toRows)
private def box14881_4_gram2_run32 : Option (Grid 12) := box14881_4_gram2_run32Rows.map Grid.ofRows
private theorem box14881_4_gram2_run32_eq : (box14881_4_gram2_run0.bind (run row14881Orientation.signs 24 0x50323250324053b832b850b8b38782b5b28587b3807350b2b052408184b043b082b042b0b25050b8b097b38782b587b3)) = box14881_4_gram2_run32 := by decide +kernel

private theorem box14881_4_gram2_run : box14881_4_gram1_left.bind (run row14881Orientation.signs 56 0x50323250324053b832b850b8b38782b5b28587b3807350b2b052408184b043b082b042b0b25050b8b097b38782b587b3b0939783807350b2b980b25050b8b097b38787b3b0938073b390b980b09787b3b09397838073b390b980b09787b3b09350b2b390b98070b9b097b093b980b093) = box14881_4_gram2_run32 :=
  run_from_eq row14881Orientation.signs 32 24 0x50323250324053b832b850b8b38782b5b28587b3807350b2b052408184b043b082b042b0b25050b8b097b38782b587b3b0939783807350b2b980b25050b8b097b38787b3b0938073b390b980b09787b3b09397838073b390b980b09787b3b09350b2b390b98070b9b097b093b980b093 box14881_4_gram2_run0_eq (box14881_4_gram2_run32_eq)

def box14881_4_gram2 : Tree 12 := .close 56 0x50323250324053b832b850b8b38782b5b28587b3807350b2b052408184b043b082b042b0b25050b8b097b38782b587b3b0939783807350b2b980b25050b8b097b38787b3b0938073b390b980b09787b3b09397838073b390b980b09787b3b09350b2b390b98070b9b097b093b980b093
private theorem box14881_4_gram2_checked : box14881_4_gram2.checkToFrom row14881Orientation.signs (fun _ => false) box14881_4_gram1_left = true :=
  Tree.checkToFrom_close_eq box14881_4_gram2_run (by decide +kernel)

private theorem box14881_4_gram3_run : box14881_4_gram1_right.bind (run row14881Orientation.signs 0 0x0) = box14881_4_gram1_right :=
  run_from_zero row14881Orientation.signs 0 box14881_4_gram1_right

private def box14881_4_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_4_gram1_right 0 0 3 11 (-85484076501528) false).map Grid.toRows)
private def box14881_4_gram3_left : Option (Grid 12) := box14881_4_gram3_leftRows.map Grid.ofRows
private theorem box14881_4_gram3_left_eq : splitChild? row14881Orientation.signs box14881_4_gram1_right 0 0 3 11 (-85484076501528) false = box14881_4_gram3_left := by decide +kernel

private def box14881_4_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_4_gram1_right 0 0 3 11 (-85484076501528) true).map Grid.toRows)
private def box14881_4_gram3_right : Option (Grid 12) := box14881_4_gram3_rightRows.map Grid.ofRows
private theorem box14881_4_gram3_right_eq : splitChild? row14881Orientation.signs box14881_4_gram1_right 0 0 3 11 (-85484076501528) true = box14881_4_gram3_right := by decide +kernel

private def box14881_4_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_4_gram3_left.bind (run row14881Orientation.signs 7 0x8073507353b8b09787b3b093b983))).map Grid.toRows)
private def box14881_4_gram4_run0 : Option (Grid 12) := box14881_4_gram4_run0Rows.map Grid.ofRows
private theorem box14881_4_gram4_run0_eq : (box14881_4_gram3_left.bind (run row14881Orientation.signs 7 0x8073507353b8b09787b3b093b983)) = box14881_4_gram4_run0 := by decide +kernel

private theorem box14881_4_gram4_run : box14881_4_gram3_left.bind (run row14881Orientation.signs 7 0x8073507353b8b09787b3b093b983) = box14881_4_gram4_run0 :=
  box14881_4_gram4_run0_eq

private def box14881_4_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_4_gram4_run0 0 0 1 11 (78814959704130) false).map Grid.toRows)
private def box14881_4_gram4_left : Option (Grid 12) := box14881_4_gram4_leftRows.map Grid.ofRows
private theorem box14881_4_gram4_left_eq : splitChild? row14881Orientation.signs box14881_4_gram4_run0 0 0 1 11 (78814959704130) false = box14881_4_gram4_left := by decide +kernel

private def box14881_4_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_4_gram4_run0 0 0 1 11 (78814959704130) true).map Grid.toRows)
private def box14881_4_gram4_right : Option (Grid 12) := box14881_4_gram4_rightRows.map Grid.ofRows
private theorem box14881_4_gram4_right_eq : splitChild? row14881Orientation.signs box14881_4_gram4_run0 0 0 1 11 (78814959704130) true = box14881_4_gram4_right := by decide +kernel

private def box14881_4_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_4_gram4_left.bind (run row14881Orientation.signs 11 0xb097b987b085978370838073705350b287b1b081b041))).map Grid.toRows)
private def box14881_4_gram5_run0 : Option (Grid 12) := box14881_4_gram5_run0Rows.map Grid.ofRows
private theorem box14881_4_gram5_run0_eq : (box14881_4_gram4_left.bind (run row14881Orientation.signs 11 0xb097b987b085978370838073705350b287b1b081b041)) = box14881_4_gram5_run0 := by decide +kernel

private theorem box14881_4_gram5_run : box14881_4_gram4_left.bind (run row14881Orientation.signs 11 0xb097b987b085978370838073705350b287b1b081b041) = box14881_4_gram5_run0 :=
  box14881_4_gram5_run0_eq

def box14881_4_gram5 : Tree 12 := .close 11 0xb097b987b085978370838073705350b287b1b081b041
private theorem box14881_4_gram5_checked : box14881_4_gram5.checkToFrom row14881Orientation.signs (fun _ => false) box14881_4_gram4_left = true :=
  Tree.checkToFrom_close_eq box14881_4_gram5_run (by decide +kernel)

private def box14881_4_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_4_gram4_right.bind (run row14881Orientation.signs 6 0x9480408184b0408184b0b081))).map Grid.toRows)
private def box14881_4_gram6_run0 : Option (Grid 12) := box14881_4_gram6_run0Rows.map Grid.ofRows
private theorem box14881_4_gram6_run0_eq : (box14881_4_gram4_right.bind (run row14881Orientation.signs 6 0x9480408184b0408184b0b081)) = box14881_4_gram6_run0 := by decide +kernel

private theorem box14881_4_gram6_run : box14881_4_gram4_right.bind (run row14881Orientation.signs 6 0x9480408184b0408184b0b081) = box14881_4_gram6_run0 :=
  box14881_4_gram6_run0_eq

private def box14881_4_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_4_gram6_run0 0 0 3 11 (-103839247535855) false).map Grid.toRows)
private def box14881_4_gram6_left : Option (Grid 12) := box14881_4_gram6_leftRows.map Grid.ofRows
private theorem box14881_4_gram6_left_eq : splitChild? row14881Orientation.signs box14881_4_gram6_run0 0 0 3 11 (-103839247535855) false = box14881_4_gram6_left := by decide +kernel

private def box14881_4_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_4_gram6_run0 0 0 3 11 (-103839247535855) true).map Grid.toRows)
private def box14881_4_gram6_right : Option (Grid 12) := box14881_4_gram6_rightRows.map Grid.ofRows
private theorem box14881_4_gram6_right_eq : splitChild? row14881Orientation.signs box14881_4_gram6_run0 0 0 3 11 (-103839247535855) true = box14881_4_gram6_right := by decide +kernel

private def box14881_4_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_4_gram6_left.bind (run row14881Orientation.signs 32 0xa276a795a29595b37253a543a59254b0a3b043b092b032b0b980a580b250a094a0b390b3b05350b2b0524081a04194b084b09480b250b097a19495b39783b0839083708381738073507350b2408194b084b070b975b853b8b097928597b387b390b3b093b983b073))).map Grid.toRows)
private def box14881_4_gram7_run0 : Option (Grid 12) := box14881_4_gram7_run0Rows.map Grid.ofRows
private theorem box14881_4_gram7_run0_eq : (box14881_4_gram6_left.bind (run row14881Orientation.signs 32 0xa276a795a29595b37253a543a59254b0a3b043b092b032b0b980a580b250a094a0b390b3b05350b2b0524081a04194b084b09480b250b097a19495b39783b0839083708381738073507350b2408194b084b070b975b853b8b097928597b387b390b3b093b983b073)) = box14881_4_gram7_run0 := by decide +kernel

private def box14881_4_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_4_gram7_run0.bind (run row14881Orientation.signs 20 0xa276a795a29595b37253a543a59254b0a3b043b092b032b0b980a580b250a094a0b390b3b05350b2))).map Grid.toRows)
private def box14881_4_gram7_run32 : Option (Grid 12) := box14881_4_gram7_run32Rows.map Grid.ofRows
private theorem box14881_4_gram7_run32_eq : (box14881_4_gram7_run0.bind (run row14881Orientation.signs 20 0xa276a795a29595b37253a543a59254b0a3b043b092b032b0b980a580b250a094a0b390b3b05350b2)) = box14881_4_gram7_run32 := by decide +kernel

private theorem box14881_4_gram7_run : box14881_4_gram6_left.bind (run row14881Orientation.signs 52 0xa276a795a29595b37253a543a59254b0a3b043b092b032b0b980a580b250a094a0b390b3b05350b2b0524081a04194b084b09480b250b097a19495b39783b0839083708381738073507350b2408194b084b070b975b853b8b097928597b387b390b3b093b983b073) = box14881_4_gram7_run32 :=
  run_from_eq row14881Orientation.signs 32 20 0xa276a795a29595b37253a543a59254b0a3b043b092b032b0b980a580b250a094a0b390b3b05350b2b0524081a04194b084b09480b250b097a19495b39783b0839083708381738073507350b2408194b084b070b975b853b8b097928597b387b390b3b093b983b073 box14881_4_gram7_run0_eq (box14881_4_gram7_run32_eq)

def box14881_4_gram7 : Tree 12 := .close 52 0xa276a795a29595b37253a543a59254b0a3b043b092b032b0b980a580b250a094a0b390b3b05350b2b0524081a04194b084b09480b250b097a19495b39783b0839083708381738073507350b2408194b084b070b975b853b8b097928597b387b390b3b093b983b073
private theorem box14881_4_gram7_checked : box14881_4_gram7.checkToFrom row14881Orientation.signs (fun _ => false) box14881_4_gram6_left = true :=
  Tree.checkToFrom_close_eq box14881_4_gram7_run (by decide +kernel)

private def box14881_4_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_4_gram6_right.bind (run row14881Orientation.signs 22 0x94b0215050b2b0525193917350737481b08142b096b76397b09795b375b39783807353b8928587b395b3b983))).map Grid.toRows)
private def box14881_4_gram8_run0 : Option (Grid 12) := box14881_4_gram8_run0Rows.map Grid.ofRows
private theorem box14881_4_gram8_run0_eq : (box14881_4_gram6_right.bind (run row14881Orientation.signs 22 0x94b0215050b2b0525193917350737481b08142b096b76397b09795b375b39783807353b8928587b395b3b983)) = box14881_4_gram8_run0 := by decide +kernel

private theorem box14881_4_gram8_run : box14881_4_gram6_right.bind (run row14881Orientation.signs 22 0x94b0215050b2b0525193917350737481b08142b096b76397b09795b375b39783807353b8928587b395b3b983) = box14881_4_gram8_run0 :=
  box14881_4_gram8_run0_eq

private def box14881_4_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_4_gram8_run0 0 0 1 11 (93952967277924) false).map Grid.toRows)
private def box14881_4_gram8_left : Option (Grid 12) := box14881_4_gram8_leftRows.map Grid.ofRows
private theorem box14881_4_gram8_left_eq : splitChild? row14881Orientation.signs box14881_4_gram8_run0 0 0 1 11 (93952967277924) false = box14881_4_gram8_left := by decide +kernel

private def box14881_4_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_4_gram8_run0 0 0 1 11 (93952967277924) true).map Grid.toRows)
private def box14881_4_gram8_right : Option (Grid 12) := box14881_4_gram8_rightRows.map Grid.ofRows
private theorem box14881_4_gram8_right_eq : splitChild? row14881Orientation.signs box14881_4_gram8_run0 0 0 1 11 (93952967277924) true = box14881_4_gram8_right := by decide +kernel

private def box14881_4_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_4_gram8_left.bind (run row14881Orientation.signs 2 0xb081b031))).map Grid.toRows)
private def box14881_4_gram9_run0 : Option (Grid 12) := box14881_4_gram9_run0Rows.map Grid.ofRows
private theorem box14881_4_gram9_run0_eq : (box14881_4_gram8_left.bind (run row14881Orientation.signs 2 0xb081b031)) = box14881_4_gram9_run0 := by decide +kernel

private theorem box14881_4_gram9_run : box14881_4_gram8_left.bind (run row14881Orientation.signs 2 0xb081b031) = box14881_4_gram9_run0 :=
  box14881_4_gram9_run0_eq

def box14881_4_gram9 : Tree 12 := .close 2 0xb081b031
private theorem box14881_4_gram9_checked : box14881_4_gram9.checkToFrom row14881Orientation.signs (fun _ => false) box14881_4_gram8_left = true :=
  Tree.checkToFrom_close_eq box14881_4_gram9_run (by decide +kernel)

private def box14881_4_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_4_gram8_right.bind (run row14881Orientation.signs 25 0x9576967596a4645354b2653242b1b28143214280213032b882b5637582b3b2536592965292b032b092b3b253321043b721b0))).map Grid.toRows)
private def box14881_4_gram10_run0 : Option (Grid 12) := box14881_4_gram10_run0Rows.map Grid.ofRows
private theorem box14881_4_gram10_run0_eq : (box14881_4_gram8_right.bind (run row14881Orientation.signs 25 0x9576967596a4645354b2653242b1b28143214280213032b882b5637582b3b2536592965292b032b092b3b253321043b721b0)) = box14881_4_gram10_run0 := by decide +kernel

private theorem box14881_4_gram10_run : box14881_4_gram8_right.bind (run row14881Orientation.signs 25 0x9576967596a4645354b2653242b1b28143214280213032b882b5637582b3b2536592965292b032b092b3b253321043b721b0) = box14881_4_gram10_run0 :=
  box14881_4_gram10_run0_eq

def box14881_4_gram10 : Tree 12 := .close 25 0x9576967596a4645354b2653242b1b28143214280213032b882b5637582b3b2536592965292b032b092b3b253321043b721b0
private theorem box14881_4_gram10_checked : box14881_4_gram10.checkToFrom row14881Orientation.signs (fun _ => false) box14881_4_gram8_right = true :=
  Tree.checkToFrom_close_eq box14881_4_gram10_run (by decide +kernel)

def box14881_4_gram8 : Tree 12 := .split 22 0x94b0215050b2b0525193917350737481b08142b096b76397b09795b375b39783807353b8928587b395b3b983 1 11 (93952967277924) box14881_4_gram9 box14881_4_gram10
private theorem box14881_4_gram8_checked : box14881_4_gram8.checkToFrom row14881Orientation.signs (fun _ => false) box14881_4_gram6_right = true :=
  Tree.checkToFrom_split_eq box14881_4_gram8_run box14881_4_gram8_left_eq box14881_4_gram8_right_eq box14881_4_gram9_checked box14881_4_gram10_checked

def box14881_4_gram6 : Tree 12 := .split 6 0x9480408184b0408184b0b081 3 11 (-103839247535855) box14881_4_gram7 box14881_4_gram8
private theorem box14881_4_gram6_checked : box14881_4_gram6.checkToFrom row14881Orientation.signs (fun _ => false) box14881_4_gram4_right = true :=
  Tree.checkToFrom_split_eq box14881_4_gram6_run box14881_4_gram6_left_eq box14881_4_gram6_right_eq box14881_4_gram7_checked box14881_4_gram8_checked

def box14881_4_gram4 : Tree 12 := .split 7 0x8073507353b8b09787b3b093b983 1 11 (78814959704130) box14881_4_gram5 box14881_4_gram6
private theorem box14881_4_gram4_checked : box14881_4_gram4.checkToFrom row14881Orientation.signs (fun _ => false) box14881_4_gram3_left = true :=
  Tree.checkToFrom_split_eq box14881_4_gram4_run box14881_4_gram4_left_eq box14881_4_gram4_right_eq box14881_4_gram5_checked box14881_4_gram6_checked

private def box14881_4_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_4_gram3_right.bind (run row14881Orientation.signs 15 0xb031b09790b370b3b193b983b081b397b09797837083807387b187b3b193))).map Grid.toRows)
private def box14881_4_gram11_run0 : Option (Grid 12) := box14881_4_gram11_run0Rows.map Grid.ofRows
private theorem box14881_4_gram11_run0_eq : (box14881_4_gram3_right.bind (run row14881Orientation.signs 15 0xb031b09790b370b3b193b983b081b397b09797837083807387b187b3b193)) = box14881_4_gram11_run0 := by decide +kernel

private theorem box14881_4_gram11_run : box14881_4_gram3_right.bind (run row14881Orientation.signs 15 0xb031b09790b370b3b193b983b081b397b09797837083807387b187b3b193) = box14881_4_gram11_run0 :=
  box14881_4_gram11_run0_eq

def box14881_4_gram11 : Tree 12 := .close 15 0xb031b09790b370b3b193b983b081b397b09797837083807387b187b3b193
private theorem box14881_4_gram11_checked : box14881_4_gram11.checkToFrom row14881Orientation.signs (fun _ => false) box14881_4_gram3_right = true :=
  Tree.checkToFrom_close_eq box14881_4_gram11_run (by decide +kernel)

def box14881_4_gram3 : Tree 12 := .split 0 0x0 3 11 (-85484076501528) box14881_4_gram4 box14881_4_gram11
private theorem box14881_4_gram3_checked : box14881_4_gram3.checkToFrom row14881Orientation.signs (fun _ => false) box14881_4_gram1_right = true :=
  Tree.checkToFrom_split_eq box14881_4_gram3_run box14881_4_gram3_left_eq box14881_4_gram3_right_eq box14881_4_gram4_checked box14881_4_gram11_checked

def box14881_4_gram1 : Tree 12 := .split 0 0x0 3 11 (-122194418570181) box14881_4_gram2 box14881_4_gram3
private theorem box14881_4_gram1_checked : box14881_4_gram1.checkToFrom row14881Orientation.signs (fun _ => false) box14881_4_gram0_left = true :=
  Tree.checkToFrom_split_eq box14881_4_gram1_run box14881_4_gram1_left_eq box14881_4_gram1_right_eq box14881_4_gram2_checked box14881_4_gram3_checked

private theorem box14881_4_gram12_run : box14881_4_gram0_right.bind (run row14881Orientation.signs 0 0x0) = box14881_4_gram0_right :=
  run_from_zero row14881Orientation.signs 0 box14881_4_gram0_right

private def box14881_4_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_4_gram0_right 0 0 3 11 (-103348243586021) false).map Grid.toRows)
private def box14881_4_gram12_left : Option (Grid 12) := box14881_4_gram12_leftRows.map Grid.ofRows
private theorem box14881_4_gram12_left_eq : splitChild? row14881Orientation.signs box14881_4_gram0_right 0 0 3 11 (-103348243586021) false = box14881_4_gram12_left := by decide +kernel

private def box14881_4_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_4_gram0_right 0 0 3 11 (-103348243586021) true).map Grid.toRows)
private def box14881_4_gram12_right : Option (Grid 12) := box14881_4_gram12_rightRows.map Grid.ofRows
private theorem box14881_4_gram12_right_eq : splitChild? row14881Orientation.signs box14881_4_gram0_right 0 0 3 11 (-103348243586021) true = box14881_4_gram12_right := by decide +kernel

private def box14881_4_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_4_gram12_left.bind (run row14881Orientation.signs 1 0xb031))).map Grid.toRows)
private def box14881_4_gram13_run0 : Option (Grid 12) := box14881_4_gram13_run0Rows.map Grid.ofRows
private theorem box14881_4_gram13_run0_eq : (box14881_4_gram12_left.bind (run row14881Orientation.signs 1 0xb031)) = box14881_4_gram13_run0 := by decide +kernel

private theorem box14881_4_gram13_run : box14881_4_gram12_left.bind (run row14881Orientation.signs 1 0xb031) = box14881_4_gram13_run0 :=
  box14881_4_gram13_run0_eq

def box14881_4_gram13 : Tree 12 := .close 1 0xb031
private theorem box14881_4_gram13_checked : box14881_4_gram13.checkToFrom row14881Orientation.signs (fun _ => false) box14881_4_gram12_left = true :=
  Tree.checkToFrom_close_eq box14881_4_gram13_run (by decide +kernel)

private theorem box14881_4_gram14_run : box14881_4_gram12_right.bind (run row14881Orientation.signs 0 0x0) = box14881_4_gram12_right :=
  run_from_zero row14881Orientation.signs 0 box14881_4_gram12_right

private def box14881_4_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_4_gram12_right 0 0 1 11 (144060087121328) false).map Grid.toRows)
private def box14881_4_gram14_left : Option (Grid 12) := box14881_4_gram14_leftRows.map Grid.ofRows
private theorem box14881_4_gram14_left_eq : splitChild? row14881Orientation.signs box14881_4_gram12_right 0 0 1 11 (144060087121328) false = box14881_4_gram14_left := by decide +kernel

private def box14881_4_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_4_gram12_right 0 0 1 11 (144060087121328) true).map Grid.toRows)
private def box14881_4_gram14_right : Option (Grid 12) := box14881_4_gram14_rightRows.map Grid.ofRows
private theorem box14881_4_gram14_right_eq : splitChild? row14881Orientation.signs box14881_4_gram12_right 0 0 1 11 (144060087121328) true = box14881_4_gram14_right := by decide +kernel

private theorem box14881_4_gram15_run : box14881_4_gram14_left.bind (run row14881Orientation.signs 0 0x0) = box14881_4_gram14_left :=
  run_from_zero row14881Orientation.signs 0 box14881_4_gram14_left

private def box14881_4_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_4_gram14_left 0 0 3 11 (-76307020499729) false).map Grid.toRows)
private def box14881_4_gram15_left : Option (Grid 12) := box14881_4_gram15_leftRows.map Grid.ofRows
private theorem box14881_4_gram15_left_eq : splitChild? row14881Orientation.signs box14881_4_gram14_left 0 0 3 11 (-76307020499729) false = box14881_4_gram15_left := by decide +kernel

private def box14881_4_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_4_gram14_left 0 0 3 11 (-76307020499729) true).map Grid.toRows)
private def box14881_4_gram15_right : Option (Grid 12) := box14881_4_gram15_rightRows.map Grid.ofRows
private theorem box14881_4_gram15_right_eq : splitChild? row14881Orientation.signs box14881_4_gram14_left 0 0 3 11 (-76307020499729) true = box14881_4_gram15_right := by decide +kernel

private theorem box14881_4_gram16_run : box14881_4_gram15_left.bind (run row14881Orientation.signs 0 0x0) = box14881_4_gram15_left :=
  run_from_zero row14881Orientation.signs 0 box14881_4_gram15_left

private def box14881_4_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_4_gram15_left 0 0 1 11 (126575530986523) false).map Grid.toRows)
private def box14881_4_gram16_left : Option (Grid 12) := box14881_4_gram16_leftRows.map Grid.ofRows
private theorem box14881_4_gram16_left_eq : splitChild? row14881Orientation.signs box14881_4_gram15_left 0 0 1 11 (126575530986523) false = box14881_4_gram16_left := by decide +kernel

private def box14881_4_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_4_gram15_left 0 0 1 11 (126575530986523) true).map Grid.toRows)
private def box14881_4_gram16_right : Option (Grid 12) := box14881_4_gram16_rightRows.map Grid.ofRows
private theorem box14881_4_gram16_right_eq : splitChild? row14881Orientation.signs box14881_4_gram15_left 0 0 1 11 (126575530986523) true = box14881_4_gram16_right := by decide +kernel

private theorem box14881_4_gram17_run : box14881_4_gram16_left.bind (run row14881Orientation.signs 0 0x0) = box14881_4_gram16_left :=
  run_from_zero row14881Orientation.signs 0 box14881_4_gram16_left

private def box14881_4_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_4_gram16_left 0 0 3 11 (-89827632042875) false).map Grid.toRows)
private def box14881_4_gram17_left : Option (Grid 12) := box14881_4_gram17_leftRows.map Grid.ofRows
private theorem box14881_4_gram17_left_eq : splitChild? row14881Orientation.signs box14881_4_gram16_left 0 0 3 11 (-89827632042875) false = box14881_4_gram17_left := by decide +kernel

private def box14881_4_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_4_gram16_left 0 0 3 11 (-89827632042875) true).map Grid.toRows)
private def box14881_4_gram17_right : Option (Grid 12) := box14881_4_gram17_rightRows.map Grid.ofRows
private theorem box14881_4_gram17_right_eq : splitChild? row14881Orientation.signs box14881_4_gram16_left 0 0 3 11 (-89827632042875) true = box14881_4_gram17_right := by decide +kernel

private def box14881_4_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_4_gram17_left.bind (run row14881Orientation.signs 32 0x64b0b680b640864086a964a9b695967596a465929652408194b084b092b094806480b29596a4b05260524081867194b084b092b094806480612090b381939173507386536153b0526052408184b06397b09795b375b351b370939783b0838073507375b853b886b7928587b395b392b3b093b983))).map Grid.toRows)
private def box14881_4_gram18_run0 : Option (Grid 12) := box14881_4_gram18_run0Rows.map Grid.ofRows
private theorem box14881_4_gram18_run0_eq : (box14881_4_gram17_left.bind (run row14881Orientation.signs 32 0x64b0b680b640864086a964a9b695967596a465929652408194b084b092b094806480b29596a4b05260524081867194b084b092b094806480612090b381939173507386536153b0526052408184b06397b09795b375b351b370939783b0838073507375b853b886b7928587b395b392b3b093b983)) = box14881_4_gram18_run0 := by decide +kernel

private def box14881_4_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_4_gram18_run0.bind (run row14881Orientation.signs 26 0x64b0b680b640864086a964a9b695967596a465929652408194b084b092b094806480b29596a4b05260524081867194b084b092b0))).map Grid.toRows)
private def box14881_4_gram18_run32 : Option (Grid 12) := box14881_4_gram18_run32Rows.map Grid.ofRows
private theorem box14881_4_gram18_run32_eq : (box14881_4_gram18_run0.bind (run row14881Orientation.signs 26 0x64b0b680b640864086a964a9b695967596a465929652408194b084b092b094806480b29596a4b05260524081867194b084b092b0)) = box14881_4_gram18_run32 := by decide +kernel

private theorem box14881_4_gram18_run : box14881_4_gram17_left.bind (run row14881Orientation.signs 58 0x64b0b680b640864086a964a9b695967596a465929652408194b084b092b094806480b29596a4b05260524081867194b084b092b094806480612090b381939173507386536153b0526052408184b06397b09795b375b351b370939783b0838073507375b853b886b7928587b395b392b3b093b983) = box14881_4_gram18_run32 :=
  run_from_eq row14881Orientation.signs 32 26 0x64b0b680b640864086a964a9b695967596a465929652408194b084b092b094806480b29596a4b05260524081867194b084b092b094806480612090b381939173507386536153b0526052408184b06397b09795b375b351b370939783b0838073507375b853b886b7928587b395b392b3b093b983 box14881_4_gram18_run0_eq (box14881_4_gram18_run32_eq)

def box14881_4_gram18 : Tree 12 := .close 58 0x64b0b680b640864086a964a9b695967596a465929652408194b084b092b094806480b29596a4b05260524081867194b084b092b094806480612090b381939173507386536153b0526052408184b06397b09795b375b351b370939783b0838073507375b853b886b7928587b395b392b3b093b983
private theorem box14881_4_gram18_checked : box14881_4_gram18.checkToFrom row14881Orientation.signs (fun _ => false) box14881_4_gram17_left = true :=
  Tree.checkToFrom_close_eq box14881_4_gram18_run (by decide +kernel)

private def box14881_4_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_4_gram17_right.bind (run row14881Orientation.signs 15 0xb0526052408196b795b3978380735073748153b8928587b395b392b3b983))).map Grid.toRows)
private def box14881_4_gram19_run0 : Option (Grid 12) := box14881_4_gram19_run0Rows.map Grid.ofRows
private theorem box14881_4_gram19_run0_eq : (box14881_4_gram17_right.bind (run row14881Orientation.signs 15 0xb0526052408196b795b3978380735073748153b8928587b395b392b3b983)) = box14881_4_gram19_run0 := by decide +kernel

private theorem box14881_4_gram19_run : box14881_4_gram17_right.bind (run row14881Orientation.signs 15 0xb0526052408196b795b3978380735073748153b8928587b395b392b3b983) = box14881_4_gram19_run0 :=
  box14881_4_gram19_run0_eq

private def box14881_4_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_4_gram19_run0 0 0 1 11 (117833252919120) false).map Grid.toRows)
private def box14881_4_gram19_left : Option (Grid 12) := box14881_4_gram19_leftRows.map Grid.ofRows
private theorem box14881_4_gram19_left_eq : splitChild? row14881Orientation.signs box14881_4_gram19_run0 0 0 1 11 (117833252919120) false = box14881_4_gram19_left := by decide +kernel

private def box14881_4_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_4_gram19_run0 0 0 1 11 (117833252919120) true).map Grid.toRows)
private def box14881_4_gram19_right : Option (Grid 12) := box14881_4_gram19_rightRows.map Grid.ofRows
private theorem box14881_4_gram19_right_eq : splitChild? row14881Orientation.signs box14881_4_gram19_run0 0 0 1 11 (117833252919120) true = box14881_4_gram19_right := by decide +kernel

private def box14881_4_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_4_gram19_left.bind (run row14881Orientation.signs 32 0x74657453645354b243b24362653242b132b06480213064a932b896b786b782b56375b253b6926592965292b032b032b882b5b25342b032b09480b29594b092b074b1b081))).map Grid.toRows)
private def box14881_4_gram20_run0 : Option (Grid 12) := box14881_4_gram20_run0Rows.map Grid.ofRows
private theorem box14881_4_gram20_run0_eq : (box14881_4_gram19_left.bind (run row14881Orientation.signs 32 0x74657453645354b243b24362653242b132b06480213064a932b896b786b782b56375b253b6926592965292b032b032b882b5b25342b032b09480b29594b092b074b1b081)) = box14881_4_gram20_run0 := by decide +kernel

private def box14881_4_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_4_gram20_run0.bind (run row14881Orientation.signs 2 0x74657453))).map Grid.toRows)
private def box14881_4_gram20_run32 : Option (Grid 12) := box14881_4_gram20_run32Rows.map Grid.ofRows
private theorem box14881_4_gram20_run32_eq : (box14881_4_gram20_run0.bind (run row14881Orientation.signs 2 0x74657453)) = box14881_4_gram20_run32 := by decide +kernel

private theorem box14881_4_gram20_run : box14881_4_gram19_left.bind (run row14881Orientation.signs 34 0x74657453645354b243b24362653242b132b06480213064a932b896b786b782b56375b253b6926592965292b032b032b882b5b25342b032b09480b29594b092b074b1b081) = box14881_4_gram20_run32 :=
  run_from_eq row14881Orientation.signs 32 2 0x74657453645354b243b24362653242b132b06480213064a932b896b786b782b56375b253b6926592965292b032b032b882b5b25342b032b09480b29594b092b074b1b081 box14881_4_gram20_run0_eq (box14881_4_gram20_run32_eq)

def box14881_4_gram20 : Tree 12 := .close 34 0x74657453645354b243b24362653242b132b06480213064a932b896b786b782b56375b253b6926592965292b032b032b882b5b25342b032b09480b29594b092b074b1b081
private theorem box14881_4_gram20_checked : box14881_4_gram20.checkToFrom row14881Orientation.signs (fun _ => false) box14881_4_gram19_left = true :=
  Tree.checkToFrom_close_eq box14881_4_gram20_run (by decide +kernel)

private theorem box14881_4_gram21_run : box14881_4_gram19_right.bind (run row14881Orientation.signs 0 0x0) = box14881_4_gram19_right :=
  run_from_zero row14881Orientation.signs 0 box14881_4_gram19_right

private def box14881_4_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_4_gram19_right 0 0 3 11 (-83067326271302) false).map Grid.toRows)
private def box14881_4_gram21_left : Option (Grid 12) := box14881_4_gram21_leftRows.map Grid.ofRows
private theorem box14881_4_gram21_left_eq : splitChild? row14881Orientation.signs box14881_4_gram19_right 0 0 3 11 (-83067326271302) false = box14881_4_gram21_left := by decide +kernel

private def box14881_4_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_4_gram19_right 0 0 3 11 (-83067326271302) true).map Grid.toRows)
private def box14881_4_gram21_right : Option (Grid 12) := box14881_4_gram21_rightRows.map Grid.ofRows
private theorem box14881_4_gram21_right_eq : splitChild? row14881Orientation.signs box14881_4_gram19_right 0 0 3 11 (-83067326271302) true = box14881_4_gram21_right := by decide +kernel

private def box14881_4_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_4_gram21_left.bind (run row14881Orientation.signs 32 0xb641b680648061808640613064a996b786b794b7b695b675967563756084819391736153659296528652b0526052408184b092b082b09480648096b786b7b697b29595b375b351b381939783b0838073507374b1748192b075b853b8b295928587b395b392b391b3b093b983b073))).map Grid.toRows)
private def box14881_4_gram22_run0 : Option (Grid 12) := box14881_4_gram22_run0Rows.map Grid.ofRows
private theorem box14881_4_gram22_run0_eq : (box14881_4_gram21_left.bind (run row14881Orientation.signs 32 0xb641b680648061808640613064a996b786b794b7b695b675967563756084819391736153659296528652b0526052408184b092b082b09480648096b786b7b697b29595b375b351b381939783b0838073507374b1748192b075b853b8b295928587b395b392b391b3b093b983b073)) = box14881_4_gram22_run0 := by decide +kernel

private def box14881_4_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_4_gram22_run0.bind (run row14881Orientation.signs 23 0xb641b680648061808640613064a996b786b794b7b695b675967563756084819391736153659296528652b0526052))).map Grid.toRows)
private def box14881_4_gram22_run32 : Option (Grid 12) := box14881_4_gram22_run32Rows.map Grid.ofRows
private theorem box14881_4_gram22_run32_eq : (box14881_4_gram22_run0.bind (run row14881Orientation.signs 23 0xb641b680648061808640613064a996b786b794b7b695b675967563756084819391736153659296528652b0526052)) = box14881_4_gram22_run32 := by decide +kernel

private theorem box14881_4_gram22_run : box14881_4_gram21_left.bind (run row14881Orientation.signs 55 0xb641b680648061808640613064a996b786b794b7b695b675967563756084819391736153659296528652b0526052408184b092b082b09480648096b786b7b697b29595b375b351b381939783b0838073507374b1748192b075b853b8b295928587b395b392b391b3b093b983b073) = box14881_4_gram22_run32 :=
  run_from_eq row14881Orientation.signs 32 23 0xb641b680648061808640613064a996b786b794b7b695b675967563756084819391736153659296528652b0526052408184b092b082b09480648096b786b7b697b29595b375b351b381939783b0838073507374b1748192b075b853b8b295928587b395b392b391b3b093b983b073 box14881_4_gram22_run0_eq (box14881_4_gram22_run32_eq)

def box14881_4_gram22 : Tree 12 := .close 55 0xb641b680648061808640613064a996b786b794b7b695b675967563756084819391736153659296528652b0526052408184b092b082b09480648096b786b7b697b29595b375b351b381939783b0838073507374b1748192b075b853b8b295928587b395b392b391b3b093b983b073
private theorem box14881_4_gram22_checked : box14881_4_gram22.checkToFrom row14881Orientation.signs (fun _ => false) box14881_4_gram21_left = true :=
  Tree.checkToFrom_close_eq box14881_4_gram22_run (by decide +kernel)

private def box14881_4_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_4_gram21_right.bind (run row14881Orientation.signs 32 0x864242b164808640213064a932b886b782b59675b2538253b6926592605292b032b0948096b7967595b375b3978380735073b253659294b092b042b032b075b853b896b797b387b395b392b3b093b983b253))).map Grid.toRows)
private def box14881_4_gram23_run0 : Option (Grid 12) := box14881_4_gram23_run0Rows.map Grid.ofRows
private theorem box14881_4_gram23_run0_eq : (box14881_4_gram21_right.bind (run row14881Orientation.signs 32 0x864242b164808640213064a932b886b782b59675b2538253b6926592605292b032b0948096b7967595b375b3978380735073b253659294b092b042b032b075b853b896b797b387b395b392b3b093b983b253)) = box14881_4_gram23_run0 := by decide +kernel

private def box14881_4_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_4_gram23_run0.bind (run row14881Orientation.signs 9 0x864242b164808640213064a932b886b782b5))).map Grid.toRows)
private def box14881_4_gram23_run32 : Option (Grid 12) := box14881_4_gram23_run32Rows.map Grid.ofRows
private theorem box14881_4_gram23_run32_eq : (box14881_4_gram23_run0.bind (run row14881Orientation.signs 9 0x864242b164808640213064a932b886b782b5)) = box14881_4_gram23_run32 := by decide +kernel

private theorem box14881_4_gram23_run : box14881_4_gram21_right.bind (run row14881Orientation.signs 41 0x864242b164808640213064a932b886b782b59675b2538253b6926592605292b032b0948096b7967595b375b3978380735073b253659294b092b042b032b075b853b896b797b387b395b392b3b093b983b253) = box14881_4_gram23_run32 :=
  run_from_eq row14881Orientation.signs 32 9 0x864242b164808640213064a932b886b782b59675b2538253b6926592605292b032b0948096b7967595b375b3978380735073b253659294b092b042b032b075b853b896b797b387b395b392b3b093b983b253 box14881_4_gram23_run0_eq (box14881_4_gram23_run32_eq)

def box14881_4_gram23 : Tree 12 := .close 41 0x864242b164808640213064a932b886b782b59675b2538253b6926592605292b032b0948096b7967595b375b3978380735073b253659294b092b042b032b075b853b896b797b387b395b392b3b093b983b253
private theorem box14881_4_gram23_checked : box14881_4_gram23.checkToFrom row14881Orientation.signs (fun _ => false) box14881_4_gram21_right = true :=
  Tree.checkToFrom_close_eq box14881_4_gram23_run (by decide +kernel)

def box14881_4_gram21 : Tree 12 := .split 0 0x0 3 11 (-83067326271302) box14881_4_gram22 box14881_4_gram23
private theorem box14881_4_gram21_checked : box14881_4_gram21.checkToFrom row14881Orientation.signs (fun _ => false) box14881_4_gram19_right = true :=
  Tree.checkToFrom_split_eq box14881_4_gram21_run box14881_4_gram21_left_eq box14881_4_gram21_right_eq box14881_4_gram22_checked box14881_4_gram23_checked

def box14881_4_gram19 : Tree 12 := .split 15 0xb0526052408196b795b3978380735073748153b8928587b395b392b3b983 1 11 (117833252919120) box14881_4_gram20 box14881_4_gram21
private theorem box14881_4_gram19_checked : box14881_4_gram19.checkToFrom row14881Orientation.signs (fun _ => false) box14881_4_gram17_right = true :=
  Tree.checkToFrom_split_eq box14881_4_gram19_run box14881_4_gram19_left_eq box14881_4_gram19_right_eq box14881_4_gram20_checked box14881_4_gram21_checked

def box14881_4_gram17 : Tree 12 := .split 0 0x0 3 11 (-89827632042875) box14881_4_gram18 box14881_4_gram19
private theorem box14881_4_gram17_checked : box14881_4_gram17.checkToFrom row14881Orientation.signs (fun _ => false) box14881_4_gram16_left = true :=
  Tree.checkToFrom_split_eq box14881_4_gram17_run box14881_4_gram17_left_eq box14881_4_gram17_right_eq box14881_4_gram18_checked box14881_4_gram19_checked

private def box14881_4_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_4_gram16_right.bind (run row14881Orientation.signs 4 0x54b151b8b041b031))).map Grid.toRows)
private def box14881_4_gram24_run0 : Option (Grid 12) := box14881_4_gram24_run0Rows.map Grid.ofRows
private theorem box14881_4_gram24_run0_eq : (box14881_4_gram16_right.bind (run row14881Orientation.signs 4 0x54b151b8b041b031)) = box14881_4_gram24_run0 := by decide +kernel

private theorem box14881_4_gram24_run : box14881_4_gram16_right.bind (run row14881Orientation.signs 4 0x54b151b8b041b031) = box14881_4_gram24_run0 :=
  box14881_4_gram24_run0_eq

private def box14881_4_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_4_gram24_run0 0 0 3 11 (-89827632042875) false).map Grid.toRows)
private def box14881_4_gram24_left : Option (Grid 12) := box14881_4_gram24_leftRows.map Grid.ofRows
private theorem box14881_4_gram24_left_eq : splitChild? row14881Orientation.signs box14881_4_gram24_run0 0 0 3 11 (-89827632042875) false = box14881_4_gram24_left := by decide +kernel

private def box14881_4_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_4_gram24_run0 0 0 3 11 (-89827632042875) true).map Grid.toRows)
private def box14881_4_gram24_right : Option (Grid 12) := box14881_4_gram24_rightRows.map Grid.ofRows
private theorem box14881_4_gram24_right_eq : splitChild? row14881Orientation.signs box14881_4_gram24_run0 0 0 3 11 (-89827632042875) true = box14881_4_gram24_right := by decide +kernel

private def box14881_4_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_4_gram24_left.bind (run row14881Orientation.signs 1 0xb031))).map Grid.toRows)
private def box14881_4_gram25_run0 : Option (Grid 12) := box14881_4_gram25_run0Rows.map Grid.ofRows
private theorem box14881_4_gram25_run0_eq : (box14881_4_gram24_left.bind (run row14881Orientation.signs 1 0xb031)) = box14881_4_gram25_run0 := by decide +kernel

private theorem box14881_4_gram25_run : box14881_4_gram24_left.bind (run row14881Orientation.signs 1 0xb031) = box14881_4_gram25_run0 :=
  box14881_4_gram25_run0_eq

def box14881_4_gram25 : Tree 12 := .close 1 0xb031
private theorem box14881_4_gram25_checked : box14881_4_gram25.checkToFrom row14881Orientation.signs (fun _ => false) box14881_4_gram24_left = true :=
  Tree.checkToFrom_close_eq box14881_4_gram25_run (by decide +kernel)

private def box14881_4_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_4_gram24_right.bind (run row14881Orientation.signs 32 0x64a996b794a6967596a4b6536453653232b063756592965292b0b25332b092b3b25332109480215096b7639795b375b354b351b3519397838073507353b8928587b395b375b391b3b98343b1))).map Grid.toRows)
private def box14881_4_gram26_run0 : Option (Grid 12) := box14881_4_gram26_run0Rows.map Grid.ofRows
private theorem box14881_4_gram26_run0_eq : (box14881_4_gram24_right.bind (run row14881Orientation.signs 32 0x64a996b794a6967596a4b6536453653232b063756592965292b0b25332b092b3b25332109480215096b7639795b375b354b351b3519397838073507353b8928587b395b375b391b3b98343b1)) = box14881_4_gram26_run0 := by decide +kernel

private def box14881_4_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_4_gram26_run0.bind (run row14881Orientation.signs 6 0x64a996b794a6967596a4b653))).map Grid.toRows)
private def box14881_4_gram26_run32 : Option (Grid 12) := box14881_4_gram26_run32Rows.map Grid.ofRows
private theorem box14881_4_gram26_run32_eq : (box14881_4_gram26_run0.bind (run row14881Orientation.signs 6 0x64a996b794a6967596a4b653)) = box14881_4_gram26_run32 := by decide +kernel

private theorem box14881_4_gram26_run : box14881_4_gram24_right.bind (run row14881Orientation.signs 38 0x64a996b794a6967596a4b6536453653232b063756592965292b0b25332b092b3b25332109480215096b7639795b375b354b351b3519397838073507353b8928587b395b375b391b3b98343b1) = box14881_4_gram26_run32 :=
  run_from_eq row14881Orientation.signs 32 6 0x64a996b794a6967596a4b6536453653232b063756592965292b0b25332b092b3b25332109480215096b7639795b375b354b351b3519397838073507353b8928587b395b375b391b3b98343b1 box14881_4_gram26_run0_eq (box14881_4_gram26_run32_eq)

def box14881_4_gram26 : Tree 12 := .close 38 0x64a996b794a6967596a4b6536453653232b063756592965292b0b25332b092b3b25332109480215096b7639795b375b354b351b3519397838073507353b8928587b395b375b391b3b98343b1
private theorem box14881_4_gram26_checked : box14881_4_gram26.checkToFrom row14881Orientation.signs (fun _ => false) box14881_4_gram24_right = true :=
  Tree.checkToFrom_close_eq box14881_4_gram26_run (by decide +kernel)

def box14881_4_gram24 : Tree 12 := .split 4 0x54b151b8b041b031 3 11 (-89827632042875) box14881_4_gram25 box14881_4_gram26
private theorem box14881_4_gram24_checked : box14881_4_gram24.checkToFrom row14881Orientation.signs (fun _ => false) box14881_4_gram16_right = true :=
  Tree.checkToFrom_split_eq box14881_4_gram24_run box14881_4_gram24_left_eq box14881_4_gram24_right_eq box14881_4_gram25_checked box14881_4_gram26_checked

def box14881_4_gram16 : Tree 12 := .split 0 0x0 1 11 (126575530986523) box14881_4_gram17 box14881_4_gram24
private theorem box14881_4_gram16_checked : box14881_4_gram16.checkToFrom row14881Orientation.signs (fun _ => false) box14881_4_gram15_left = true :=
  Tree.checkToFrom_split_eq box14881_4_gram16_run box14881_4_gram16_left_eq box14881_4_gram16_right_eq box14881_4_gram17_checked box14881_4_gram24_checked

private def box14881_4_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_4_gram15_right.bind (run row14881Orientation.signs 11 0x928553b8b39797835183957387b353b8b397978387b3))).map Grid.toRows)
private def box14881_4_gram27_run0 : Option (Grid 12) := box14881_4_gram27_run0Rows.map Grid.ofRows
private theorem box14881_4_gram27_run0_eq : (box14881_4_gram15_right.bind (run row14881Orientation.signs 11 0x928553b8b39797835183957387b353b8b397978387b3)) = box14881_4_gram27_run0 := by decide +kernel

private theorem box14881_4_gram27_run : box14881_4_gram15_right.bind (run row14881Orientation.signs 11 0x928553b8b39797835183957387b353b8b397978387b3) = box14881_4_gram27_run0 :=
  box14881_4_gram27_run0_eq

private def box14881_4_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_4_gram27_run0 0 0 1 11 (126575530986523) false).map Grid.toRows)
private def box14881_4_gram27_left : Option (Grid 12) := box14881_4_gram27_leftRows.map Grid.ofRows
private theorem box14881_4_gram27_left_eq : splitChild? row14881Orientation.signs box14881_4_gram27_run0 0 0 1 11 (126575530986523) false = box14881_4_gram27_left := by decide +kernel

private def box14881_4_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_4_gram27_run0 0 0 1 11 (126575530986523) true).map Grid.toRows)
private def box14881_4_gram27_right : Option (Grid 12) := box14881_4_gram27_rightRows.map Grid.ofRows
private theorem box14881_4_gram27_right_eq : splitChild? row14881Orientation.signs box14881_4_gram27_run0 0 0 1 11 (126575530986523) true = box14881_4_gram27_right := by decide +kernel

private def box14881_4_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_4_gram27_left.bind (run row14881Orientation.signs 1 0x51b8))).map Grid.toRows)
private def box14881_4_gram28_run0 : Option (Grid 12) := box14881_4_gram28_run0Rows.map Grid.ofRows
private theorem box14881_4_gram28_run0_eq : (box14881_4_gram27_left.bind (run row14881Orientation.signs 1 0x51b8)) = box14881_4_gram28_run0 := by decide +kernel

private theorem box14881_4_gram28_run : box14881_4_gram27_left.bind (run row14881Orientation.signs 1 0x51b8) = box14881_4_gram28_run0 :=
  box14881_4_gram28_run0_eq

private def box14881_4_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_4_gram28_run0 0 0 3 11 (-65283143079456) false).map Grid.toRows)
private def box14881_4_gram28_left : Option (Grid 12) := box14881_4_gram28_leftRows.map Grid.ofRows
private theorem box14881_4_gram28_left_eq : splitChild? row14881Orientation.signs box14881_4_gram28_run0 0 0 3 11 (-65283143079456) false = box14881_4_gram28_left := by decide +kernel

private def box14881_4_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_4_gram28_run0 0 0 3 11 (-65283143079456) true).map Grid.toRows)
private def box14881_4_gram28_right : Option (Grid 12) := box14881_4_gram28_rightRows.map Grid.ofRows
private theorem box14881_4_gram28_right_eq : splitChild? row14881Orientation.signs box14881_4_gram28_run0 0 0 3 11 (-65283143079456) true = box14881_4_gram28_right := by decide +kernel

private def box14881_4_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_4_gram28_left.bind (run row14881Orientation.signs 32 0x608486b7b69292b032b0648086b7b253b69292b032b0b253615232b0218082b5b253659294b092b032b0b295b052605292b096b795b375b392b397835073b25353b887b3b093b983))).map Grid.toRows)
private def box14881_4_gram29_run0 : Option (Grid 12) := box14881_4_gram29_run0Rows.map Grid.ofRows
private theorem box14881_4_gram29_run0_eq : (box14881_4_gram28_left.bind (run row14881Orientation.signs 32 0x608486b7b69292b032b0648086b7b253b69292b032b0b253615232b0218082b5b253659294b092b032b0b295b052605292b096b795b375b392b397835073b25353b887b3b093b983)) = box14881_4_gram29_run0 := by decide +kernel

private def box14881_4_gram29_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_4_gram29_run0.bind (run row14881Orientation.signs 4 0x608486b7b69292b0))).map Grid.toRows)
private def box14881_4_gram29_run32 : Option (Grid 12) := box14881_4_gram29_run32Rows.map Grid.ofRows
private theorem box14881_4_gram29_run32_eq : (box14881_4_gram29_run0.bind (run row14881Orientation.signs 4 0x608486b7b69292b0)) = box14881_4_gram29_run32 := by decide +kernel

private theorem box14881_4_gram29_run : box14881_4_gram28_left.bind (run row14881Orientation.signs 36 0x608486b7b69292b032b0648086b7b253b69292b032b0b253615232b0218082b5b253659294b092b032b0b295b052605292b096b795b375b392b397835073b25353b887b3b093b983) = box14881_4_gram29_run32 :=
  run_from_eq row14881Orientation.signs 32 4 0x608486b7b69292b032b0648086b7b253b69292b032b0b253615232b0218082b5b253659294b092b032b0b295b052605292b096b795b375b392b397835073b25353b887b3b093b983 box14881_4_gram29_run0_eq (box14881_4_gram29_run32_eq)

private def box14881_4_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_4_gram29_run32 0 0 1 11 (117833252919120) false).map Grid.toRows)
private def box14881_4_gram29_left : Option (Grid 12) := box14881_4_gram29_leftRows.map Grid.ofRows
private theorem box14881_4_gram29_left_eq : splitChild? row14881Orientation.signs box14881_4_gram29_run32 0 0 1 11 (117833252919120) false = box14881_4_gram29_left := by decide +kernel

private def box14881_4_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_4_gram29_run32 0 0 1 11 (117833252919120) true).map Grid.toRows)
private def box14881_4_gram29_right : Option (Grid 12) := box14881_4_gram29_rightRows.map Grid.ofRows
private theorem box14881_4_gram29_right_eq : splitChild? row14881Orientation.signs box14881_4_gram29_run32 0 0 1 11 (117833252919120) true = box14881_4_gram29_right := by decide +kernel

private def box14881_4_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_4_gram29_left.bind (run row14881Orientation.signs 2 0xb081b031))).map Grid.toRows)
private def box14881_4_gram30_run0 : Option (Grid 12) := box14881_4_gram30_run0Rows.map Grid.ofRows
private theorem box14881_4_gram30_run0_eq : (box14881_4_gram29_left.bind (run row14881Orientation.signs 2 0xb081b031)) = box14881_4_gram30_run0 := by decide +kernel

private theorem box14881_4_gram30_run : box14881_4_gram29_left.bind (run row14881Orientation.signs 2 0xb081b031) = box14881_4_gram30_run0 :=
  box14881_4_gram30_run0_eq

def box14881_4_gram30 : Tree 12 := .close 2 0xb081b031
private theorem box14881_4_gram30_checked : box14881_4_gram30.checkToFrom row14881Orientation.signs (fun _ => false) box14881_4_gram29_left = true :=
  Tree.checkToFrom_close_eq box14881_4_gram30_run (by decide +kernel)

private def box14881_4_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_4_gram29_right.bind (run row14881Orientation.signs 32 0x86416180864064a996b786b794a69675b6536532648086b763756084b653653286b763756592b6716480618096b786b763b76084b671618086b76084b6716480618086b76084b6716480618086b7b6716180))).map Grid.toRows)
private def box14881_4_gram31_run0 : Option (Grid 12) := box14881_4_gram31_run0Rows.map Grid.ofRows
private theorem box14881_4_gram31_run0_eq : (box14881_4_gram29_right.bind (run row14881Orientation.signs 32 0x86416180864064a996b786b794a69675b6536532648086b763756084b653653286b763756592b6716480618096b786b763b76084b671618086b76084b6716480618086b76084b6716480618086b7b6716180)) = box14881_4_gram31_run0 := by decide +kernel

private def box14881_4_gram31_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_4_gram31_run0.bind (run row14881Orientation.signs 9 0x86416180864064a996b786b794a69675b653))).map Grid.toRows)
private def box14881_4_gram31_run32 : Option (Grid 12) := box14881_4_gram31_run32Rows.map Grid.ofRows
private theorem box14881_4_gram31_run32_eq : (box14881_4_gram31_run0.bind (run row14881Orientation.signs 9 0x86416180864064a996b786b794a69675b653)) = box14881_4_gram31_run32 := by decide +kernel

private theorem box14881_4_gram31_run : box14881_4_gram29_right.bind (run row14881Orientation.signs 41 0x86416180864064a996b786b794a69675b6536532648086b763756084b653653286b763756592b6716480618096b786b763b76084b671618086b76084b6716480618086b76084b6716480618086b7b6716180) = box14881_4_gram31_run32 :=
  run_from_eq row14881Orientation.signs 32 9 0x86416180864064a996b786b794a69675b6536532648086b763756084b653653286b763756592b6716480618096b786b763b76084b671618086b76084b6716480618086b76084b6716480618086b7b6716180 box14881_4_gram31_run0_eq (box14881_4_gram31_run32_eq)

def box14881_4_gram31 : Tree 12 := .close 41 0x86416180864064a996b786b794a69675b6536532648086b763756084b653653286b763756592b6716480618096b786b763b76084b671618086b76084b6716480618086b76084b6716480618086b7b6716180
private theorem box14881_4_gram31_checked : box14881_4_gram31.checkToFrom row14881Orientation.signs (fun _ => false) box14881_4_gram29_right = true :=
  Tree.checkToFrom_close_eq box14881_4_gram31_run (by decide +kernel)

def box14881_4_gram29 : Tree 12 := .split 36 0x608486b7b69292b032b0648086b7b253b69292b032b0b253615232b0218082b5b253659294b092b032b0b295b052605292b096b795b375b392b397835073b25353b887b3b093b983 1 11 (117833252919120) box14881_4_gram30 box14881_4_gram31
private theorem box14881_4_gram29_checked : box14881_4_gram29.checkToFrom row14881Orientation.signs (fun _ => false) box14881_4_gram28_left = true :=
  Tree.checkToFrom_split_eq box14881_4_gram29_run box14881_4_gram29_left_eq box14881_4_gram29_right_eq box14881_4_gram30_checked box14881_4_gram31_checked

private def box14881_4_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_4_gram28_right.bind (run row14881Orientation.signs 4 0xb93191b3b193b973))).map Grid.toRows)
private def box14881_4_gram32_run0 : Option (Grid 12) := box14881_4_gram32_run0Rows.map Grid.ofRows
private theorem box14881_4_gram32_run0_eq : (box14881_4_gram28_right.bind (run row14881Orientation.signs 4 0xb93191b3b193b973)) = box14881_4_gram32_run0 := by decide +kernel

private theorem box14881_4_gram32_run : box14881_4_gram28_right.bind (run row14881Orientation.signs 4 0xb93191b3b193b973) = box14881_4_gram32_run0 :=
  box14881_4_gram32_run0_eq

def box14881_4_gram32 : Tree 12 := .close 4 0xb93191b3b193b973
private theorem box14881_4_gram32_checked : box14881_4_gram32.checkToFrom row14881Orientation.signs (fun _ => false) box14881_4_gram28_right = true :=
  Tree.checkToFrom_close_eq box14881_4_gram32_run (by decide +kernel)

def box14881_4_gram28 : Tree 12 := .split 1 0x51b8 3 11 (-65283143079456) box14881_4_gram29 box14881_4_gram32
private theorem box14881_4_gram28_checked : box14881_4_gram28.checkToFrom row14881Orientation.signs (fun _ => false) box14881_4_gram27_left = true :=
  Tree.checkToFrom_split_eq box14881_4_gram28_run box14881_4_gram28_left_eq box14881_4_gram28_right_eq box14881_4_gram29_checked box14881_4_gram32_checked

private def box14881_4_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_4_gram27_right.bind (run row14881Orientation.signs 1 0xb041))).map Grid.toRows)
private def box14881_4_gram33_run0 : Option (Grid 12) := box14881_4_gram33_run0Rows.map Grid.ofRows
private theorem box14881_4_gram33_run0_eq : (box14881_4_gram27_right.bind (run row14881Orientation.signs 1 0xb041)) = box14881_4_gram33_run0 := by decide +kernel

private theorem box14881_4_gram33_run : box14881_4_gram27_right.bind (run row14881Orientation.signs 1 0xb041) = box14881_4_gram33_run0 :=
  box14881_4_gram33_run0_eq

private def box14881_4_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_4_gram33_run0 0 0 3 11 (-65283143079456) false).map Grid.toRows)
private def box14881_4_gram33_left : Option (Grid 12) := box14881_4_gram33_leftRows.map Grid.ofRows
private theorem box14881_4_gram33_left_eq : splitChild? row14881Orientation.signs box14881_4_gram33_run0 0 0 3 11 (-65283143079456) false = box14881_4_gram33_left := by decide +kernel

private def box14881_4_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_4_gram33_run0 0 0 3 11 (-65283143079456) true).map Grid.toRows)
private def box14881_4_gram33_right : Option (Grid 12) := box14881_4_gram33_rightRows.map Grid.ofRows
private theorem box14881_4_gram33_right_eq : splitChild? row14881Orientation.signs box14881_4_gram33_run0 0 0 3 11 (-65283143079456) true = box14881_4_gram33_right := by decide +kernel

private def box14881_4_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_4_gram33_left.bind (run row14881Orientation.signs 32 0x864064a996b786b794a6967596a4b6536532648064a986b7967563756084b653653286b76375659296b763b7b671618086b7b67192b0618086b7b253b692615292b032b0218082b5b253659232b0b25332b0b295605292b095b375b351b397835073b25394b053b896b787b392b3b093b983))).map Grid.toRows)
private def box14881_4_gram34_run0 : Option (Grid 12) := box14881_4_gram34_run0Rows.map Grid.ofRows
private theorem box14881_4_gram34_run0_eq : (box14881_4_gram33_left.bind (run row14881Orientation.signs 32 0x864064a996b786b794a6967596a4b6536532648064a986b7967563756084b653653286b76375659296b763b7b671618086b7b67192b0618086b7b253b692615292b032b0218082b5b253659232b0b25332b0b295605292b095b375b351b397835073b25394b053b896b787b392b3b093b983)) = box14881_4_gram34_run0 := by decide +kernel

private def box14881_4_gram34_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_4_gram34_run0.bind (run row14881Orientation.signs 25 0x864064a996b786b794a6967596a4b6536532648064a986b7967563756084b653653286b76375659296b763b7b671618086b7))).map Grid.toRows)
private def box14881_4_gram34_run32 : Option (Grid 12) := box14881_4_gram34_run32Rows.map Grid.ofRows
private theorem box14881_4_gram34_run32_eq : (box14881_4_gram34_run0.bind (run row14881Orientation.signs 25 0x864064a996b786b794a6967596a4b6536532648064a986b7967563756084b653653286b76375659296b763b7b671618086b7)) = box14881_4_gram34_run32 := by decide +kernel

private theorem box14881_4_gram34_run : box14881_4_gram33_left.bind (run row14881Orientation.signs 57 0x864064a996b786b794a6967596a4b6536532648064a986b7967563756084b653653286b76375659296b763b7b671618086b7b67192b0618086b7b253b692615292b032b0218082b5b253659232b0b25332b0b295605292b095b375b351b397835073b25394b053b896b787b392b3b093b983) = box14881_4_gram34_run32 :=
  run_from_eq row14881Orientation.signs 32 25 0x864064a996b786b794a6967596a4b6536532648064a986b7967563756084b653653286b76375659296b763b7b671618086b7b67192b0618086b7b253b692615292b032b0218082b5b253659232b0b25332b0b295605292b095b375b351b397835073b25394b053b896b787b392b3b093b983 box14881_4_gram34_run0_eq (box14881_4_gram34_run32_eq)

def box14881_4_gram34 : Tree 12 := .close 57 0x864064a996b786b794a6967596a4b6536532648064a986b7967563756084b653653286b76375659296b763b7b671618086b7b67192b0618086b7b253b692615292b032b0218082b5b253659232b0b25332b0b295605292b095b375b351b397835073b25394b053b896b787b392b3b093b983
private theorem box14881_4_gram34_checked : box14881_4_gram34.checkToFrom row14881Orientation.signs (fun _ => false) box14881_4_gram33_left = true :=
  Tree.checkToFrom_close_eq box14881_4_gram34_run (by decide +kernel)

private def box14881_4_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_4_gram33_right.bind (run row14881Orientation.signs 32 0x64a996b794a6b675967595b39783b653653294b032b0648053b896b786b7b697b387b67596756375b2536592605292b032b075b896b76397b097b29587b395b392b39783507392b053b7b397b09797b387b3b973b253))).map Grid.toRows)
private def box14881_4_gram35_run0 : Option (Grid 12) := box14881_4_gram35_run0Rows.map Grid.ofRows
private theorem box14881_4_gram35_run0_eq : (box14881_4_gram33_right.bind (run row14881Orientation.signs 32 0x64a996b794a6b675967595b39783b653653294b032b0648053b896b786b7b697b387b67596756375b2536592605292b032b075b896b76397b097b29587b395b392b39783507392b053b7b397b09797b387b3b973b253)) = box14881_4_gram35_run0 := by decide +kernel

private def box14881_4_gram35_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_4_gram35_run0.bind (run row14881Orientation.signs 11 0x64a996b794a6b675967595b39783b653653294b032b0))).map Grid.toRows)
private def box14881_4_gram35_run32 : Option (Grid 12) := box14881_4_gram35_run32Rows.map Grid.ofRows
private theorem box14881_4_gram35_run32_eq : (box14881_4_gram35_run0.bind (run row14881Orientation.signs 11 0x64a996b794a6b675967595b39783b653653294b032b0)) = box14881_4_gram35_run32 := by decide +kernel

private theorem box14881_4_gram35_run : box14881_4_gram33_right.bind (run row14881Orientation.signs 43 0x64a996b794a6b675967595b39783b653653294b032b0648053b896b786b7b697b387b67596756375b2536592605292b032b075b896b76397b097b29587b395b392b39783507392b053b7b397b09797b387b3b973b253) = box14881_4_gram35_run32 :=
  run_from_eq row14881Orientation.signs 32 11 0x64a996b794a6b675967595b39783b653653294b032b0648053b896b786b7b697b387b67596756375b2536592605292b032b075b896b76397b097b29587b395b392b39783507392b053b7b397b09797b387b3b973b253 box14881_4_gram35_run0_eq (box14881_4_gram35_run32_eq)

def box14881_4_gram35 : Tree 12 := .close 43 0x64a996b794a6b675967595b39783b653653294b032b0648053b896b786b7b697b387b67596756375b2536592605292b032b075b896b76397b097b29587b395b392b39783507392b053b7b397b09797b387b3b973b253
private theorem box14881_4_gram35_checked : box14881_4_gram35.checkToFrom row14881Orientation.signs (fun _ => false) box14881_4_gram33_right = true :=
  Tree.checkToFrom_close_eq box14881_4_gram35_run (by decide +kernel)

def box14881_4_gram33 : Tree 12 := .split 1 0xb041 3 11 (-65283143079456) box14881_4_gram34 box14881_4_gram35
private theorem box14881_4_gram33_checked : box14881_4_gram33.checkToFrom row14881Orientation.signs (fun _ => false) box14881_4_gram27_right = true :=
  Tree.checkToFrom_split_eq box14881_4_gram33_run box14881_4_gram33_left_eq box14881_4_gram33_right_eq box14881_4_gram34_checked box14881_4_gram35_checked

def box14881_4_gram27 : Tree 12 := .split 11 0x928553b8b39797835183957387b353b8b397978387b3 1 11 (126575530986523) box14881_4_gram28 box14881_4_gram33
private theorem box14881_4_gram27_checked : box14881_4_gram27.checkToFrom row14881Orientation.signs (fun _ => false) box14881_4_gram15_right = true :=
  Tree.checkToFrom_split_eq box14881_4_gram27_run box14881_4_gram27_left_eq box14881_4_gram27_right_eq box14881_4_gram28_checked box14881_4_gram33_checked

def box14881_4_gram15 : Tree 12 := .split 0 0x0 3 11 (-76307020499729) box14881_4_gram16 box14881_4_gram27
private theorem box14881_4_gram15_checked : box14881_4_gram15.checkToFrom row14881Orientation.signs (fun _ => false) box14881_4_gram14_left = true :=
  Tree.checkToFrom_split_eq box14881_4_gram15_run box14881_4_gram15_left_eq box14881_4_gram15_right_eq box14881_4_gram16_checked box14881_4_gram27_checked

private def box14881_4_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_4_gram14_right.bind (run row14881Orientation.signs 1 0xb041))).map Grid.toRows)
private def box14881_4_gram36_run0 : Option (Grid 12) := box14881_4_gram36_run0Rows.map Grid.ofRows
private theorem box14881_4_gram36_run0_eq : (box14881_4_gram14_right.bind (run row14881Orientation.signs 1 0xb041)) = box14881_4_gram36_run0 := by decide +kernel

private theorem box14881_4_gram36_run : box14881_4_gram14_right.bind (run row14881Orientation.signs 1 0xb041) = box14881_4_gram36_run0 :=
  box14881_4_gram36_run0_eq

private def box14881_4_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_4_gram36_run0 0 0 3 11 (-78116816438994) false).map Grid.toRows)
private def box14881_4_gram36_left : Option (Grid 12) := box14881_4_gram36_leftRows.map Grid.ofRows
private theorem box14881_4_gram36_left_eq : splitChild? row14881Orientation.signs box14881_4_gram36_run0 0 0 3 11 (-78116816438994) false = box14881_4_gram36_left := by decide +kernel

private def box14881_4_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_4_gram36_run0 0 0 3 11 (-78116816438994) true).map Grid.toRows)
private def box14881_4_gram36_right : Option (Grid 12) := box14881_4_gram36_rightRows.map Grid.ofRows
private theorem box14881_4_gram36_right_eq : splitChild? row14881Orientation.signs box14881_4_gram36_run0 0 0 3 11 (-78116816438994) true = box14881_4_gram36_right := by decide +kernel

private def box14881_4_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_4_gram36_left.bind (run row14881Orientation.signs 1 0xb031))).map Grid.toRows)
private def box14881_4_gram37_run0 : Option (Grid 12) := box14881_4_gram37_run0Rows.map Grid.ofRows
private theorem box14881_4_gram37_run0_eq : (box14881_4_gram36_left.bind (run row14881Orientation.signs 1 0xb031)) = box14881_4_gram37_run0 := by decide +kernel

private theorem box14881_4_gram37_run : box14881_4_gram36_left.bind (run row14881Orientation.signs 1 0xb031) = box14881_4_gram37_run0 :=
  box14881_4_gram37_run0_eq

def box14881_4_gram37 : Tree 12 := .close 1 0xb031
private theorem box14881_4_gram37_checked : box14881_4_gram37.checkToFrom row14881Orientation.signs (fun _ => false) box14881_4_gram36_left = true :=
  Tree.checkToFrom_close_eq box14881_4_gram37_run (by decide +kernel)

private def box14881_4_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_4_gram36_right.bind (run row14881Orientation.signs 19 0x92b053b8b397b0979783605287b3b983b3979783507387b353b8b397978387b3b397928595b3))).map Grid.toRows)
private def box14881_4_gram38_run0 : Option (Grid 12) := box14881_4_gram38_run0Rows.map Grid.ofRows
private theorem box14881_4_gram38_run0_eq : (box14881_4_gram36_right.bind (run row14881Orientation.signs 19 0x92b053b8b397b0979783605287b3b983b3979783507387b353b8b397978387b3b397928595b3)) = box14881_4_gram38_run0 := by decide +kernel

private theorem box14881_4_gram38_run : box14881_4_gram36_right.bind (run row14881Orientation.signs 19 0x92b053b8b397b0979783605287b3b983b3979783507387b353b8b397978387b3b397928595b3) = box14881_4_gram38_run0 :=
  box14881_4_gram38_run0_eq

private def box14881_4_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_4_gram38_run0 0 0 3 11 (-65924309861015) false).map Grid.toRows)
private def box14881_4_gram38_left : Option (Grid 12) := box14881_4_gram38_leftRows.map Grid.ofRows
private theorem box14881_4_gram38_left_eq : splitChild? row14881Orientation.signs box14881_4_gram38_run0 0 0 3 11 (-65924309861015) false = box14881_4_gram38_left := by decide +kernel

private def box14881_4_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_4_gram38_run0 0 0 3 11 (-65924309861015) true).map Grid.toRows)
private def box14881_4_gram38_right : Option (Grid 12) := box14881_4_gram38_rightRows.map Grid.ofRows
private theorem box14881_4_gram38_right_eq : splitChild? row14881Orientation.signs box14881_4_gram38_run0 0 0 3 11 (-65924309861015) true = box14881_4_gram38_right := by decide +kernel

private def box14881_4_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_4_gram38_left.bind (run row14881Orientation.signs 1 0xb031))).map Grid.toRows)
private def box14881_4_gram39_run0 : Option (Grid 12) := box14881_4_gram39_run0Rows.map Grid.ofRows
private theorem box14881_4_gram39_run0_eq : (box14881_4_gram38_left.bind (run row14881Orientation.signs 1 0xb031)) = box14881_4_gram39_run0 := by decide +kernel

private theorem box14881_4_gram39_run : box14881_4_gram38_left.bind (run row14881Orientation.signs 1 0xb031) = box14881_4_gram39_run0 :=
  box14881_4_gram39_run0_eq

def box14881_4_gram39 : Tree 12 := .close 1 0xb031
private theorem box14881_4_gram39_checked : box14881_4_gram39.checkToFrom row14881Orientation.signs (fun _ => false) box14881_4_gram38_left = true :=
  Tree.checkToFrom_close_eq box14881_4_gram39_run (by decide +kernel)

private def box14881_4_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_4_gram38_right.bind (run row14881Orientation.signs 32 0x864064a996b786b794b796a487b374b397838073605243b174814081b67194b0948064806180612086b7b697b397b675608487b381b371b390b370b3b1939783918380735073659260524081b03192b0648095b875b8509896b786b753b7b697b397b097b29597b387b395b392b381b370b3b193b973))).map Grid.toRows)
private def box14881_4_gram40_run0 : Option (Grid 12) := box14881_4_gram40_run0Rows.map Grid.ofRows
private theorem box14881_4_gram40_run0_eq : (box14881_4_gram38_right.bind (run row14881Orientation.signs 32 0x864064a996b786b794b796a487b374b397838073605243b174814081b67194b0948064806180612086b7b697b397b675608487b381b371b390b370b3b1939783918380735073659260524081b03192b0648095b875b8509896b786b753b7b697b397b097b29597b387b395b392b381b370b3b193b973)) = box14881_4_gram40_run0 := by decide +kernel

private def box14881_4_gram40_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_4_gram40_run0.bind (run row14881Orientation.signs 27 0x864064a996b786b794b796a487b374b397838073605243b174814081b67194b0948064806180612086b7b697b397b675608487b381b3))).map Grid.toRows)
private def box14881_4_gram40_run32 : Option (Grid 12) := box14881_4_gram40_run32Rows.map Grid.ofRows
private theorem box14881_4_gram40_run32_eq : (box14881_4_gram40_run0.bind (run row14881Orientation.signs 27 0x864064a996b786b794b796a487b374b397838073605243b174814081b67194b0948064806180612086b7b697b397b675608487b381b3)) = box14881_4_gram40_run32 := by decide +kernel

private theorem box14881_4_gram40_run : box14881_4_gram38_right.bind (run row14881Orientation.signs 59 0x864064a996b786b794b796a487b374b397838073605243b174814081b67194b0948064806180612086b7b697b397b675608487b381b371b390b370b3b1939783918380735073659260524081b03192b0648095b875b8509896b786b753b7b697b397b097b29597b387b395b392b381b370b3b193b973) = box14881_4_gram40_run32 :=
  run_from_eq row14881Orientation.signs 32 27 0x864064a996b786b794b796a487b374b397838073605243b174814081b67194b0948064806180612086b7b697b397b675608487b381b371b390b370b3b1939783918380735073659260524081b03192b0648095b875b8509896b786b753b7b697b397b097b29597b387b395b392b381b370b3b193b973 box14881_4_gram40_run0_eq (box14881_4_gram40_run32_eq)

def box14881_4_gram40 : Tree 12 := .close 59 0x864064a996b786b794b796a487b374b397838073605243b174814081b67194b0948064806180612086b7b697b397b675608487b381b371b390b370b3b1939783918380735073659260524081b03192b0648095b875b8509896b786b753b7b697b397b097b29597b387b395b392b381b370b3b193b973
private theorem box14881_4_gram40_checked : box14881_4_gram40.checkToFrom row14881Orientation.signs (fun _ => false) box14881_4_gram38_right = true :=
  Tree.checkToFrom_close_eq box14881_4_gram40_run (by decide +kernel)

def box14881_4_gram38 : Tree 12 := .split 19 0x92b053b8b397b0979783605287b3b983b3979783507387b353b8b397978387b3b397928595b3 3 11 (-65924309861015) box14881_4_gram39 box14881_4_gram40
private theorem box14881_4_gram38_checked : box14881_4_gram38.checkToFrom row14881Orientation.signs (fun _ => false) box14881_4_gram36_right = true :=
  Tree.checkToFrom_split_eq box14881_4_gram38_run box14881_4_gram38_left_eq box14881_4_gram38_right_eq box14881_4_gram39_checked box14881_4_gram40_checked

def box14881_4_gram36 : Tree 12 := .split 1 0xb041 3 11 (-78116816438994) box14881_4_gram37 box14881_4_gram38
private theorem box14881_4_gram36_checked : box14881_4_gram36.checkToFrom row14881Orientation.signs (fun _ => false) box14881_4_gram14_right = true :=
  Tree.checkToFrom_split_eq box14881_4_gram36_run box14881_4_gram36_left_eq box14881_4_gram36_right_eq box14881_4_gram37_checked box14881_4_gram38_checked

def box14881_4_gram14 : Tree 12 := .split 0 0x0 1 11 (144060087121328) box14881_4_gram15 box14881_4_gram36
private theorem box14881_4_gram14_checked : box14881_4_gram14.checkToFrom row14881Orientation.signs (fun _ => false) box14881_4_gram12_right = true :=
  Tree.checkToFrom_split_eq box14881_4_gram14_run box14881_4_gram14_left_eq box14881_4_gram14_right_eq box14881_4_gram15_checked box14881_4_gram36_checked

def box14881_4_gram12 : Tree 12 := .split 0 0x0 3 11 (-103348243586021) box14881_4_gram13 box14881_4_gram14
private theorem box14881_4_gram12_checked : box14881_4_gram12.checkToFrom row14881Orientation.signs (fun _ => false) box14881_4_gram0_right = true :=
  Tree.checkToFrom_split_eq box14881_4_gram12_run box14881_4_gram12_left_eq box14881_4_gram12_right_eq box14881_4_gram13_checked box14881_4_gram14_checked

def box14881_4_gram0 : Tree 12 := .split 17 0xb285321082b5b2852130321082b5b28521303210b09782b5b2855183b08140812130 1 11 (109090974851718) box14881_4_gram1 box14881_4_gram12
private theorem box14881_4_gram0_checked : box14881_4_gram0.checkToFrom row14881Orientation.signs (fun _ => false) box14881_4_start = true :=
  Tree.checkToFrom_split_eq box14881_4_gram0_run box14881_4_gram0_left_eq box14881_4_gram0_right_eq box14881_4_gram1_checked box14881_4_gram12_checked

def box14881_4 : CoherenceTree 12 := .box box14881_4_gram0

theorem box14881_4_checked : box14881_4.withAngles row14881Pattern row14881Orientation.signs row14881Cuts
    (fun _ _ => false) (205265626766245, 205635062673177) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row14881Pattern) (s := row14881Orientation.signs) (cuts := row14881Cuts)
    (finish := (fun _ _ => false)) (b := (205265626766245, 205635062673177)) (t := box14881_4_gram0)
    box14881_4_start_eq box14881_4_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
