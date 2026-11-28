module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part34.Row12806Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part34.Row12806Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12806 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box12806_15_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12806Pattern row12806Cuts (209329421742506, 209698857649439)))).map Grid.toRows)
private def box12806_15_start : Option (Grid 12) := box12806_15_startRows.map Grid.ofRows
private theorem box12806_15_start_eq : (some (angleStart row12806Pattern row12806Cuts (209329421742506, 209698857649439))) = box12806_15_start := by decide +kernel

private def box12806_15_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12806_15_start.bind (run row12806Orientation.signs 9 0x2130321021303210b6954295b1a421303210))).map Grid.toRows)
private def box12806_15_gram0_run0 : Option (Grid 12) := box12806_15_gram0_run0Rows.map Grid.ofRows
private theorem box12806_15_gram0_run0_eq : (box12806_15_start.bind (run row12806Orientation.signs 9 0x2130321021303210b6954295b1a421303210)) = box12806_15_gram0_run0 := by decide +kernel

private theorem box12806_15_gram0_run : box12806_15_start.bind (run row12806Orientation.signs 9 0x2130321021303210b6954295b1a421303210) = box12806_15_gram0_run0 :=
  box12806_15_gram0_run0_eq

private def box12806_15_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12806Orientation.signs box12806_15_gram0_run0 0 0 3 11 (-119787614801521) false).map Grid.toRows)
private def box12806_15_gram0_left : Option (Grid 12) := box12806_15_gram0_leftRows.map Grid.ofRows
private theorem box12806_15_gram0_left_eq : splitChild? row12806Orientation.signs box12806_15_gram0_run0 0 0 3 11 (-119787614801521) false = box12806_15_gram0_left := by decide +kernel

private def box12806_15_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12806Orientation.signs box12806_15_gram0_run0 0 0 3 11 (-119787614801521) true).map Grid.toRows)
private def box12806_15_gram0_right : Option (Grid 12) := box12806_15_gram0_rightRows.map Grid.ofRows
private theorem box12806_15_gram0_right_eq : splitChild? row12806Orientation.signs box12806_15_gram0_run0 0 0 3 11 (-119787614801521) true = box12806_15_gram0_right := by decide +kernel

private theorem box12806_15_gram1_run : box12806_15_gram0_left.bind (run row12806Orientation.signs 0 0x0) = box12806_15_gram0_left :=
  run_from_zero row12806Orientation.signs 0 box12806_15_gram0_left

private def box12806_15_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12806Orientation.signs box12806_15_gram0_left 0 0 3 4 (113967486704656) false).map Grid.toRows)
private def box12806_15_gram1_left : Option (Grid 12) := box12806_15_gram1_leftRows.map Grid.ofRows
private theorem box12806_15_gram1_left_eq : splitChild? row12806Orientation.signs box12806_15_gram0_left 0 0 3 4 (113967486704656) false = box12806_15_gram1_left := by decide +kernel

private def box12806_15_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12806Orientation.signs box12806_15_gram0_left 0 0 3 4 (113967486704656) true).map Grid.toRows)
private def box12806_15_gram1_right : Option (Grid 12) := box12806_15_gram1_rightRows.map Grid.ofRows
private theorem box12806_15_gram1_right_eq : splitChild? row12806Orientation.signs box12806_15_gram0_left 0 0 3 4 (113967486704656) true = box12806_15_gram1_right := by decide +kernel

private theorem box12806_15_gram2_run : box12806_15_gram1_left.bind (run row12806Orientation.signs 0 0x0) = box12806_15_gram1_left :=
  run_from_zero row12806Orientation.signs 0 box12806_15_gram1_left

private def box12806_15_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12806Orientation.signs box12806_15_gram1_left 0 0 3 11 (-164743236225480) false).map Grid.toRows)
private def box12806_15_gram2_left : Option (Grid 12) := box12806_15_gram2_leftRows.map Grid.ofRows
private theorem box12806_15_gram2_left_eq : splitChild? row12806Orientation.signs box12806_15_gram1_left 0 0 3 11 (-164743236225480) false = box12806_15_gram2_left := by decide +kernel

private def box12806_15_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12806Orientation.signs box12806_15_gram1_left 0 0 3 11 (-164743236225480) true).map Grid.toRows)
private def box12806_15_gram2_right : Option (Grid 12) := box12806_15_gram2_rightRows.map Grid.ofRows
private theorem box12806_15_gram2_right_eq : splitChild? row12806Orientation.signs box12806_15_gram1_left 0 0 3 11 (-164743236225480) true = box12806_15_gram2_right := by decide +kernel

private def box12806_15_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12806_15_gram2_left.bind (run row12806Orientation.signs 3 0x708387b3b783))).map Grid.toRows)
private def box12806_15_gram3_run0 : Option (Grid 12) := box12806_15_gram3_run0Rows.map Grid.ofRows
private theorem box12806_15_gram3_run0_eq : (box12806_15_gram2_left.bind (run row12806Orientation.signs 3 0x708387b3b783)) = box12806_15_gram3_run0 := by decide +kernel

private theorem box12806_15_gram3_run : box12806_15_gram2_left.bind (run row12806Orientation.signs 3 0x708387b3b783) = box12806_15_gram3_run0 :=
  box12806_15_gram3_run0_eq

private def box12806_15_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12806Orientation.signs box12806_15_gram3_run0 0 0 3 4 (71921929329129) false).map Grid.toRows)
private def box12806_15_gram3_left : Option (Grid 12) := box12806_15_gram3_leftRows.map Grid.ofRows
private theorem box12806_15_gram3_left_eq : splitChild? row12806Orientation.signs box12806_15_gram3_run0 0 0 3 4 (71921929329129) false = box12806_15_gram3_left := by decide +kernel

private def box12806_15_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12806Orientation.signs box12806_15_gram3_run0 0 0 3 4 (71921929329129) true).map Grid.toRows)
private def box12806_15_gram3_right : Option (Grid 12) := box12806_15_gram3_rightRows.map Grid.ofRows
private theorem box12806_15_gram3_right_eq : splitChild? row12806Orientation.signs box12806_15_gram3_run0 0 0 3 4 (71921929329129) true = box12806_15_gram3_right := by decide +kernel

private theorem box12806_15_gram4_run : box12806_15_gram3_left.bind (run row12806Orientation.signs 0 0x0) = box12806_15_gram3_left :=
  run_from_zero row12806Orientation.signs 0 box12806_15_gram3_left

private def box12806_15_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12806Orientation.signs box12806_15_gram3_left 0 0 3 11 (-187221046937460) false).map Grid.toRows)
private def box12806_15_gram4_left : Option (Grid 12) := box12806_15_gram4_leftRows.map Grid.ofRows
private theorem box12806_15_gram4_left_eq : splitChild? row12806Orientation.signs box12806_15_gram3_left 0 0 3 11 (-187221046937460) false = box12806_15_gram4_left := by decide +kernel

private def box12806_15_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12806Orientation.signs box12806_15_gram3_left 0 0 3 11 (-187221046937460) true).map Grid.toRows)
private def box12806_15_gram4_right : Option (Grid 12) := box12806_15_gram4_rightRows.map Grid.ofRows
private theorem box12806_15_gram4_right_eq : splitChild? row12806Orientation.signs box12806_15_gram3_left 0 0 3 11 (-187221046937460) true = box12806_15_gram4_right := by decide +kernel

private def box12806_15_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12806_15_gram4_left.bind (run row12806Orientation.signs 4 0xb07374ba74b5b783))).map Grid.toRows)
private def box12806_15_gram5_run0 : Option (Grid 12) := box12806_15_gram5_run0Rows.map Grid.ofRows
private theorem box12806_15_gram5_run0_eq : (box12806_15_gram4_left.bind (run row12806Orientation.signs 4 0xb07374ba74b5b783)) = box12806_15_gram5_run0 := by decide +kernel

private theorem box12806_15_gram5_run : box12806_15_gram4_left.bind (run row12806Orientation.signs 4 0xb07374ba74b5b783) = box12806_15_gram5_run0 :=
  box12806_15_gram5_run0_eq

private def box12806_15_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12806Orientation.signs box12806_15_gram5_run0 0 0 3 4 (50899150641365) false).map Grid.toRows)
private def box12806_15_gram5_left : Option (Grid 12) := box12806_15_gram5_leftRows.map Grid.ofRows
private theorem box12806_15_gram5_left_eq : splitChild? row12806Orientation.signs box12806_15_gram5_run0 0 0 3 4 (50899150641365) false = box12806_15_gram5_left := by decide +kernel

private def box12806_15_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12806Orientation.signs box12806_15_gram5_run0 0 0 3 4 (50899150641365) true).map Grid.toRows)
private def box12806_15_gram5_right : Option (Grid 12) := box12806_15_gram5_rightRows.map Grid.ofRows
private theorem box12806_15_gram5_right_eq : splitChild? row12806Orientation.signs box12806_15_gram5_run0 0 0 3 4 (50899150641365) true = box12806_15_gram5_right := by decide +kernel

private def box12806_15_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12806_15_gram5_left.bind (run row12806Orientation.signs 21 0x21303240421021303240743071305374407342538143704384b075ba74ba639553b470b4b743b0434031))).map Grid.toRows)
private def box12806_15_gram6_run0 : Option (Grid 12) := box12806_15_gram6_run0Rows.map Grid.ofRows
private theorem box12806_15_gram6_run0_eq : (box12806_15_gram5_left.bind (run row12806Orientation.signs 21 0x21303240421021303240743071305374407342538143704384b075ba74ba639553b470b4b743b0434031)) = box12806_15_gram6_run0 := by decide +kernel

private theorem box12806_15_gram6_run : box12806_15_gram5_left.bind (run row12806Orientation.signs 21 0x21303240421021303240743071305374407342538143704384b075ba74ba639553b470b4b743b0434031) = box12806_15_gram6_run0 :=
  box12806_15_gram6_run0_eq

private def box12806_15_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12806Orientation.signs box12806_15_gram6_run0 0 0 3 11 (-198459952293450) false).map Grid.toRows)
private def box12806_15_gram6_left : Option (Grid 12) := box12806_15_gram6_leftRows.map Grid.ofRows
private theorem box12806_15_gram6_left_eq : splitChild? row12806Orientation.signs box12806_15_gram6_run0 0 0 3 11 (-198459952293450) false = box12806_15_gram6_left := by decide +kernel

private def box12806_15_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12806Orientation.signs box12806_15_gram6_run0 0 0 3 11 (-198459952293450) true).map Grid.toRows)
private def box12806_15_gram6_right : Option (Grid 12) := box12806_15_gram6_rightRows.map Grid.ofRows
private theorem box12806_15_gram6_right_eq : splitChild? row12806Orientation.signs box12806_15_gram6_run0 0 0 3 11 (-198459952293450) true = box12806_15_gram6_right := by decide +kernel

private def box12806_15_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12806_15_gram6_left.bind (run row12806Orientation.signs 7 0xb7a1b74174baa1b4b783b183b173))).map Grid.toRows)
private def box12806_15_gram7_run0 : Option (Grid 12) := box12806_15_gram7_run0Rows.map Grid.ofRows
private theorem box12806_15_gram7_run0_eq : (box12806_15_gram6_left.bind (run row12806Orientation.signs 7 0xb7a1b74174baa1b4b783b183b173)) = box12806_15_gram7_run0 := by decide +kernel

private theorem box12806_15_gram7_run : box12806_15_gram6_left.bind (run row12806Orientation.signs 7 0xb7a1b74174baa1b4b783b183b173) = box12806_15_gram7_run0 :=
  box12806_15_gram7_run0_eq

def box12806_15_gram7 : Tree 12 := .close 7 0xb7a1b74174baa1b4b783b183b173
private theorem box12806_15_gram7_checked : box12806_15_gram7.checkToFrom row12806Orientation.signs (fun _ => false) box12806_15_gram6_left = true :=
  Tree.checkToFrom_close_eq box12806_15_gram7_run (by decide +kernel)

private def box12806_15_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12806_15_gram6_right.bind (run row12806Orientation.signs 32 0x93859375976597849574875365328471324075ba74ba85b784b781b774b56375976587b3b17342536532b7a1324075ba6375a154715442536532b7a1324075baa1b451b45174b173407342536592b7a174ba51ba53b4a1b451b4b783b183b173b74332404210))).map Grid.toRows)
private def box12806_15_gram8_run0 : Option (Grid 12) := box12806_15_gram8_run0Rows.map Grid.ofRows
private theorem box12806_15_gram8_run0_eq : (box12806_15_gram6_right.bind (run row12806Orientation.signs 32 0x93859375976597849574875365328471324075ba74ba85b784b781b774b56375976587b3b17342536532b7a1324075ba6375a154715442536532b7a1324075baa1b451b45174b173407342536592b7a174ba51ba53b4a1b451b4b783b183b173b74332404210)) = box12806_15_gram8_run0 := by decide +kernel

private def box12806_15_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12806_15_gram8_run0.bind (run row12806Orientation.signs 19 0x93859375976597849574875365328471324075ba74ba85b784b781b774b56375976587b3b173))).map Grid.toRows)
private def box12806_15_gram8_run32 : Option (Grid 12) := box12806_15_gram8_run32Rows.map Grid.ofRows
private theorem box12806_15_gram8_run32_eq : (box12806_15_gram8_run0.bind (run row12806Orientation.signs 19 0x93859375976597849574875365328471324075ba74ba85b784b781b774b56375976587b3b173)) = box12806_15_gram8_run32 := by decide +kernel

private theorem box12806_15_gram8_run : box12806_15_gram6_right.bind (run row12806Orientation.signs 51 0x93859375976597849574875365328471324075ba74ba85b784b781b774b56375976587b3b17342536532b7a1324075ba6375a154715442536532b7a1324075baa1b451b45174b173407342536592b7a174ba51ba53b4a1b451b4b783b183b173b74332404210) = box12806_15_gram8_run32 :=
  run_from_eq row12806Orientation.signs 32 19 0x93859375976597849574875365328471324075ba74ba85b784b781b774b56375976587b3b17342536532b7a1324075ba6375a154715442536532b7a1324075baa1b451b45174b173407342536592b7a174ba51ba53b4a1b451b4b783b183b173b74332404210 box12806_15_gram8_run0_eq (box12806_15_gram8_run32_eq)

def box12806_15_gram8 : Tree 12 := .close 51 0x93859375976597849574875365328471324075ba74ba85b784b781b774b56375976587b3b17342536532b7a1324075ba6375a154715442536532b7a1324075baa1b451b45174b173407342536592b7a174ba51ba53b4a1b451b4b783b183b173b74332404210
private theorem box12806_15_gram8_checked : box12806_15_gram8.checkToFrom row12806Orientation.signs (fun _ => false) box12806_15_gram6_right = true :=
  Tree.checkToFrom_close_eq box12806_15_gram8_run (by decide +kernel)

def box12806_15_gram6 : Tree 12 := .split 21 0x21303240421021303240743071305374407342538143704384b075ba74ba639553b470b4b743b0434031 3 11 (-198459952293450) box12806_15_gram7 box12806_15_gram8
private theorem box12806_15_gram6_checked : box12806_15_gram6.checkToFrom row12806Orientation.signs (fun _ => false) box12806_15_gram5_left = true :=
  Tree.checkToFrom_split_eq box12806_15_gram6_run box12806_15_gram6_left_eq box12806_15_gram6_right_eq box12806_15_gram7_checked box12806_15_gram8_checked

private def box12806_15_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12806_15_gram5_right.bind (run row12806Orientation.signs 5 0x7043432070b4b0434031))).map Grid.toRows)
private def box12806_15_gram9_run0 : Option (Grid 12) := box12806_15_gram9_run0Rows.map Grid.ofRows
private theorem box12806_15_gram9_run0_eq : (box12806_15_gram5_right.bind (run row12806Orientation.signs 5 0x7043432070b4b0434031)) = box12806_15_gram9_run0 := by decide +kernel

private theorem box12806_15_gram9_run : box12806_15_gram5_right.bind (run row12806Orientation.signs 5 0x7043432070b4b0434031) = box12806_15_gram9_run0 :=
  box12806_15_gram9_run0_eq

def box12806_15_gram9 : Tree 12 := .close 5 0x7043432070b4b0434031
private theorem box12806_15_gram9_checked : box12806_15_gram9.checkToFrom row12806Orientation.signs (fun _ => false) box12806_15_gram5_right = true :=
  Tree.checkToFrom_close_eq box12806_15_gram9_run (by decide +kernel)

def box12806_15_gram5 : Tree 12 := .split 4 0xb07374ba74b5b783 3 4 (50899150641365) box12806_15_gram6 box12806_15_gram9
private theorem box12806_15_gram5_checked : box12806_15_gram5.checkToFrom row12806Orientation.signs (fun _ => false) box12806_15_gram4_left = true :=
  Tree.checkToFrom_split_eq box12806_15_gram5_run box12806_15_gram5_left_eq box12806_15_gram5_right_eq box12806_15_gram6_checked box12806_15_gram9_checked

private def box12806_15_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12806_15_gram4_right.bind (run row12806Orientation.signs 4 0x53baa3b453b484b3))).map Grid.toRows)
private def box12806_15_gram10_run0 : Option (Grid 12) := box12806_15_gram10_run0Rows.map Grid.ofRows
private theorem box12806_15_gram10_run0_eq : (box12806_15_gram4_right.bind (run row12806Orientation.signs 4 0x53baa3b453b484b3)) = box12806_15_gram10_run0 := by decide +kernel

private theorem box12806_15_gram10_run : box12806_15_gram4_right.bind (run row12806Orientation.signs 4 0x53baa3b453b484b3) = box12806_15_gram10_run0 :=
  box12806_15_gram10_run0_eq

private def box12806_15_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12806Orientation.signs box12806_15_gram10_run0 0 0 3 4 (50899150641365) false).map Grid.toRows)
private def box12806_15_gram10_left : Option (Grid 12) := box12806_15_gram10_leftRows.map Grid.ofRows
private theorem box12806_15_gram10_left_eq : splitChild? row12806Orientation.signs box12806_15_gram10_run0 0 0 3 4 (50899150641365) false = box12806_15_gram10_left := by decide +kernel

private def box12806_15_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12806Orientation.signs box12806_15_gram10_run0 0 0 3 4 (50899150641365) true).map Grid.toRows)
private def box12806_15_gram10_right : Option (Grid 12) := box12806_15_gram10_rightRows.map Grid.ofRows
private theorem box12806_15_gram10_right_eq : splitChild? row12806Orientation.signs box12806_15_gram10_run0 0 0 3 4 (50899150641365) true = box12806_15_gram10_right := by decide +kernel

private def box12806_15_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12806_15_gram10_left.bind (run row12806Orientation.signs 32 0x637542536532324063754253653232406375425365323240639542536532324042533240321042ba63956592b2a121a0a073708387b3b7a1a15451b4a04351baa3b453b4a354b1839243b14381434031))).map Grid.toRows)
private def box12806_15_gram11_run0 : Option (Grid 12) := box12806_15_gram11_run0Rows.map Grid.ofRows
private theorem box12806_15_gram11_run0_eq : (box12806_15_gram10_left.bind (run row12806Orientation.signs 32 0x637542536532324063754253653232406375425365323240639542536532324042533240321042ba63956592b2a121a0a073708387b3b7a1a15451b4a04351baa3b453b4a354b1839243b14381434031)) = box12806_15_gram11_run0 := by decide +kernel

private def box12806_15_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12806_15_gram11_run0.bind (run row12806Orientation.signs 8 0x63754253653232406375425365323240))).map Grid.toRows)
private def box12806_15_gram11_run32 : Option (Grid 12) := box12806_15_gram11_run32Rows.map Grid.ofRows
private theorem box12806_15_gram11_run32_eq : (box12806_15_gram11_run0.bind (run row12806Orientation.signs 8 0x63754253653232406375425365323240)) = box12806_15_gram11_run32 := by decide +kernel

private theorem box12806_15_gram11_run : box12806_15_gram10_left.bind (run row12806Orientation.signs 40 0x637542536532324063754253653232406375425365323240639542536532324042533240321042ba63956592b2a121a0a073708387b3b7a1a15451b4a04351baa3b453b4a354b1839243b14381434031) = box12806_15_gram11_run32 :=
  run_from_eq row12806Orientation.signs 32 8 0x637542536532324063754253653232406375425365323240639542536532324042533240321042ba63956592b2a121a0a073708387b3b7a1a15451b4a04351baa3b453b4a354b1839243b14381434031 box12806_15_gram11_run0_eq (box12806_15_gram11_run32_eq)

private def box12806_15_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12806Orientation.signs box12806_15_gram11_run32 0 0 3 11 (-175982141581470) false).map Grid.toRows)
private def box12806_15_gram11_left : Option (Grid 12) := box12806_15_gram11_leftRows.map Grid.ofRows
private theorem box12806_15_gram11_left_eq : splitChild? row12806Orientation.signs box12806_15_gram11_run32 0 0 3 11 (-175982141581470) false = box12806_15_gram11_left := by decide +kernel

private def box12806_15_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12806Orientation.signs box12806_15_gram11_run32 0 0 3 11 (-175982141581470) true).map Grid.toRows)
private def box12806_15_gram11_right : Option (Grid 12) := box12806_15_gram11_rightRows.map Grid.ofRows
private theorem box12806_15_gram11_right_eq : splitChild? row12806Orientation.signs box12806_15_gram11_run32 0 0 3 11 (-175982141581470) true = box12806_15_gram11_right := by decide +kernel

private def box12806_15_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12806_15_gram11_left.bind (run row12806Orientation.signs 32 0x53965386857686956395637595b493b487b3b9838653b9436532b7a1324075ba93b885b763759365a15487b3b9834253b94395436532b7a175ba93b8b98593756375976551b4b974a154b1736532b7a1324075ba74ba85b76375976551b4a15487b3b17342536532b7a1324075ba637551b4a154b17342536532b7a1324075ba637553b451b4b783b183b173425365323240))).map Grid.toRows)
private def box12806_15_gram12_run0 : Option (Grid 12) := box12806_15_gram12_run0Rows.map Grid.ofRows
private theorem box12806_15_gram12_run0_eq : (box12806_15_gram11_left.bind (run row12806Orientation.signs 32 0x53965386857686956395637595b493b487b3b9838653b9436532b7a1324075ba93b885b763759365a15487b3b9834253b94395436532b7a175ba93b8b98593756375976551b4b974a154b1736532b7a1324075ba74ba85b76375976551b4a15487b3b17342536532b7a1324075ba637551b4a154b17342536532b7a1324075ba637553b451b4b783b183b173425365323240)) = box12806_15_gram12_run0 := by decide +kernel

private def box12806_15_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12806_15_gram12_run0.bind (run row12806Orientation.signs 32 0x53965386857686956395637595b493b487b3b9838653b9436532b7a1324075ba93b885b763759365a15487b3b9834253b94395436532b7a175ba93b8b98593756375976551b4b974a154b1736532b7a13240))).map Grid.toRows)
private def box12806_15_gram12_run32 : Option (Grid 12) := box12806_15_gram12_run32Rows.map Grid.ofRows
private theorem box12806_15_gram12_run32_eq : (box12806_15_gram12_run0.bind (run row12806Orientation.signs 32 0x53965386857686956395637595b493b487b3b9838653b9436532b7a1324075ba93b885b763759365a15487b3b9834253b94395436532b7a175ba93b8b98593756375976551b4b974a154b1736532b7a13240)) = box12806_15_gram12_run32 := by decide +kernel

private def box12806_15_gram12_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12806_15_gram12_run32.bind (run row12806Orientation.signs 9 0x53965386857686956395637595b493b487b3))).map Grid.toRows)
private def box12806_15_gram12_run64 : Option (Grid 12) := box12806_15_gram12_run64Rows.map Grid.ofRows
private theorem box12806_15_gram12_run64_eq : (box12806_15_gram12_run32.bind (run row12806Orientation.signs 9 0x53965386857686956395637595b493b487b3)) = box12806_15_gram12_run64 := by decide +kernel

private theorem box12806_15_gram12_run : box12806_15_gram11_left.bind (run row12806Orientation.signs 73 0x53965386857686956395637595b493b487b3b9838653b9436532b7a1324075ba93b885b763759365a15487b3b9834253b94395436532b7a175ba93b8b98593756375976551b4b974a154b1736532b7a1324075ba74ba85b76375976551b4a15487b3b17342536532b7a1324075ba637551b4a154b17342536532b7a1324075ba637553b451b4b783b183b173425365323240) = box12806_15_gram12_run64 :=
  run_from_eq row12806Orientation.signs 32 41 0x53965386857686956395637595b493b487b3b9838653b9436532b7a1324075ba93b885b763759365a15487b3b9834253b94395436532b7a175ba93b8b98593756375976551b4b974a154b1736532b7a1324075ba74ba85b76375976551b4a15487b3b17342536532b7a1324075ba637551b4a154b17342536532b7a1324075ba637553b451b4b783b183b173425365323240 box12806_15_gram12_run0_eq (run_from_eq row12806Orientation.signs 32 9 0x53965386857686956395637595b493b487b3b9838653b9436532b7a1324075ba93b885b763759365a15487b3b9834253b94395436532b7a175ba93b8b98593756375976551b4b974a154b1736532b7a13240 box12806_15_gram12_run32_eq (box12806_15_gram12_run64_eq))

def box12806_15_gram12 : Tree 12 := .close 73 0x53965386857686956395637595b493b487b3b9838653b9436532b7a1324075ba93b885b763759365a15487b3b9834253b94395436532b7a175ba93b8b98593756375976551b4b974a154b1736532b7a1324075ba74ba85b76375976551b4a15487b3b17342536532b7a1324075ba637551b4a154b17342536532b7a1324075ba637553b451b4b783b183b173425365323240
private theorem box12806_15_gram12_checked : box12806_15_gram12.checkToFrom row12806Orientation.signs (fun _ => false) box12806_15_gram11_left = true :=
  Tree.checkToFrom_close_eq box12806_15_gram12_run (by decide +kernel)

private def box12806_15_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12806_15_gram11_right.bind (run row12806Orientation.signs 27 0x32a7729697539543924393b8b94393b89365b9439543653293b863754253b94375ba93b8b9436532b7a1a3b453b4938484b3b783b183))).map Grid.toRows)
private def box12806_15_gram13_run0 : Option (Grid 12) := box12806_15_gram13_run0Rows.map Grid.ofRows
private theorem box12806_15_gram13_run0_eq : (box12806_15_gram11_right.bind (run row12806Orientation.signs 27 0x32a7729697539543924393b8b94393b89365b9439543653293b863754253b94375ba93b8b9436532b7a1a3b453b4938484b3b783b183)) = box12806_15_gram13_run0 := by decide +kernel

private theorem box12806_15_gram13_run : box12806_15_gram11_right.bind (run row12806Orientation.signs 27 0x32a7729697539543924393b8b94393b89365b9439543653293b863754253b94375ba93b8b9436532b7a1a3b453b4938484b3b783b183) = box12806_15_gram13_run0 :=
  box12806_15_gram13_run0_eq

def box12806_15_gram13 : Tree 12 := .close 27 0x32a7729697539543924393b8b94393b89365b9439543653293b863754253b94375ba93b8b9436532b7a1a3b453b4938484b3b783b183
private theorem box12806_15_gram13_checked : box12806_15_gram13.checkToFrom row12806Orientation.signs (fun _ => false) box12806_15_gram11_right = true :=
  Tree.checkToFrom_close_eq box12806_15_gram13_run (by decide +kernel)

def box12806_15_gram11 : Tree 12 := .split 40 0x637542536532324063754253653232406375425365323240639542536532324042533240321042ba63956592b2a121a0a073708387b3b7a1a15451b4a04351baa3b453b4a354b1839243b14381434031 3 11 (-175982141581470) box12806_15_gram12 box12806_15_gram13
private theorem box12806_15_gram11_checked : box12806_15_gram11.checkToFrom row12806Orientation.signs (fun _ => false) box12806_15_gram10_left = true :=
  Tree.checkToFrom_split_eq box12806_15_gram11_run box12806_15_gram11_left_eq box12806_15_gram11_right_eq box12806_15_gram12_checked box12806_15_gram13_checked

private def box12806_15_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12806_15_gram10_right.bind (run row12806Orientation.signs 4 0x4320403143204031))).map Grid.toRows)
private def box12806_15_gram14_run0 : Option (Grid 12) := box12806_15_gram14_run0Rows.map Grid.ofRows
private theorem box12806_15_gram14_run0_eq : (box12806_15_gram10_right.bind (run row12806Orientation.signs 4 0x4320403143204031)) = box12806_15_gram14_run0 := by decide +kernel

private theorem box12806_15_gram14_run : box12806_15_gram10_right.bind (run row12806Orientation.signs 4 0x4320403143204031) = box12806_15_gram14_run0 :=
  box12806_15_gram14_run0_eq

def box12806_15_gram14 : Tree 12 := .close 4 0x4320403143204031
private theorem box12806_15_gram14_checked : box12806_15_gram14.checkToFrom row12806Orientation.signs (fun _ => false) box12806_15_gram10_right = true :=
  Tree.checkToFrom_close_eq box12806_15_gram14_run (by decide +kernel)

def box12806_15_gram10 : Tree 12 := .split 4 0x53baa3b453b484b3 3 4 (50899150641365) box12806_15_gram11 box12806_15_gram14
private theorem box12806_15_gram10_checked : box12806_15_gram10.checkToFrom row12806Orientation.signs (fun _ => false) box12806_15_gram4_right = true :=
  Tree.checkToFrom_split_eq box12806_15_gram10_run box12806_15_gram10_left_eq box12806_15_gram10_right_eq box12806_15_gram11_checked box12806_15_gram14_checked

def box12806_15_gram4 : Tree 12 := .split 0 0x0 3 11 (-187221046937460) box12806_15_gram5 box12806_15_gram10
private theorem box12806_15_gram4_checked : box12806_15_gram4.checkToFrom row12806Orientation.signs (fun _ => false) box12806_15_gram3_left = true :=
  Tree.checkToFrom_split_eq box12806_15_gram4_run box12806_15_gram4_left_eq box12806_15_gram4_right_eq box12806_15_gram5_checked box12806_15_gram10_checked

private def box12806_15_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12806_15_gram3_right.bind (run row12806Orientation.signs 2 0x43204031))).map Grid.toRows)
private def box12806_15_gram15_run0 : Option (Grid 12) := box12806_15_gram15_run0Rows.map Grid.ofRows
private theorem box12806_15_gram15_run0_eq : (box12806_15_gram3_right.bind (run row12806Orientation.signs 2 0x43204031)) = box12806_15_gram15_run0 := by decide +kernel

private theorem box12806_15_gram15_run : box12806_15_gram3_right.bind (run row12806Orientation.signs 2 0x43204031) = box12806_15_gram15_run0 :=
  box12806_15_gram15_run0_eq

def box12806_15_gram15 : Tree 12 := .close 2 0x43204031
private theorem box12806_15_gram15_checked : box12806_15_gram15.checkToFrom row12806Orientation.signs (fun _ => false) box12806_15_gram3_right = true :=
  Tree.checkToFrom_close_eq box12806_15_gram15_run (by decide +kernel)

def box12806_15_gram3 : Tree 12 := .split 3 0x708387b3b783 3 4 (71921929329129) box12806_15_gram4 box12806_15_gram15
private theorem box12806_15_gram3_checked : box12806_15_gram3.checkToFrom row12806Orientation.signs (fun _ => false) box12806_15_gram2_left = true :=
  Tree.checkToFrom_split_eq box12806_15_gram3_run box12806_15_gram3_left_eq box12806_15_gram3_right_eq box12806_15_gram4_checked box12806_15_gram15_checked

private theorem box12806_15_gram16_run : box12806_15_gram2_right.bind (run row12806Orientation.signs 0 0x0) = box12806_15_gram2_right :=
  run_from_zero row12806Orientation.signs 0 box12806_15_gram2_right

private def box12806_15_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12806Orientation.signs box12806_15_gram2_right 0 0 3 4 (71921929329129) false).map Grid.toRows)
private def box12806_15_gram16_left : Option (Grid 12) := box12806_15_gram16_leftRows.map Grid.ofRows
private theorem box12806_15_gram16_left_eq : splitChild? row12806Orientation.signs box12806_15_gram2_right 0 0 3 4 (71921929329129) false = box12806_15_gram16_left := by decide +kernel

private def box12806_15_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12806Orientation.signs box12806_15_gram2_right 0 0 3 4 (71921929329129) true).map Grid.toRows)
private def box12806_15_gram16_right : Option (Grid 12) := box12806_15_gram16_rightRows.map Grid.ofRows
private theorem box12806_15_gram16_right_eq : splitChild? row12806Orientation.signs box12806_15_gram2_right 0 0 3 4 (71921929329129) true = box12806_15_gram16_right := by decide +kernel

private def box12806_15_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12806_15_gram16_left.bind (run row12806Orientation.signs 2 0x53baa3b4))).map Grid.toRows)
private def box12806_15_gram17_run0 : Option (Grid 12) := box12806_15_gram17_run0Rows.map Grid.ofRows
private theorem box12806_15_gram17_run0_eq : (box12806_15_gram16_left.bind (run row12806Orientation.signs 2 0x53baa3b4)) = box12806_15_gram17_run0 := by decide +kernel

private theorem box12806_15_gram17_run : box12806_15_gram16_left.bind (run row12806Orientation.signs 2 0x53baa3b4) = box12806_15_gram17_run0 :=
  box12806_15_gram17_run0_eq

private def box12806_15_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12806Orientation.signs box12806_15_gram17_run0 0 0 3 11 (-142265425513501) false).map Grid.toRows)
private def box12806_15_gram17_left : Option (Grid 12) := box12806_15_gram17_leftRows.map Grid.ofRows
private theorem box12806_15_gram17_left_eq : splitChild? row12806Orientation.signs box12806_15_gram17_run0 0 0 3 11 (-142265425513501) false = box12806_15_gram17_left := by decide +kernel

private def box12806_15_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12806Orientation.signs box12806_15_gram17_run0 0 0 3 11 (-142265425513501) true).map Grid.toRows)
private def box12806_15_gram17_right : Option (Grid 12) := box12806_15_gram17_rightRows.map Grid.ofRows
private theorem box12806_15_gram17_right_eq : splitChild? row12806Orientation.signs box12806_15_gram17_run0 0 0 3 11 (-142265425513501) true = box12806_15_gram17_right := by decide +kernel

private def box12806_15_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12806_15_gram17_left.bind (run row12806Orientation.signs 1 0x84b3))).map Grid.toRows)
private def box12806_15_gram18_run0 : Option (Grid 12) := box12806_15_gram18_run0Rows.map Grid.ofRows
private theorem box12806_15_gram18_run0_eq : (box12806_15_gram17_left.bind (run row12806Orientation.signs 1 0x84b3)) = box12806_15_gram18_run0 := by decide +kernel

private theorem box12806_15_gram18_run : box12806_15_gram17_left.bind (run row12806Orientation.signs 1 0x84b3) = box12806_15_gram18_run0 :=
  box12806_15_gram18_run0_eq

private def box12806_15_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12806Orientation.signs box12806_15_gram18_run0 0 0 3 4 (50899150641365) false).map Grid.toRows)
private def box12806_15_gram18_left : Option (Grid 12) := box12806_15_gram18_leftRows.map Grid.ofRows
private theorem box12806_15_gram18_left_eq : splitChild? row12806Orientation.signs box12806_15_gram18_run0 0 0 3 4 (50899150641365) false = box12806_15_gram18_left := by decide +kernel

private def box12806_15_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12806Orientation.signs box12806_15_gram18_run0 0 0 3 4 (50899150641365) true).map Grid.toRows)
private def box12806_15_gram18_right : Option (Grid 12) := box12806_15_gram18_rightRows.map Grid.ofRows
private theorem box12806_15_gram18_right_eq : splitChild? row12806Orientation.signs box12806_15_gram18_run0 0 0 3 4 (50899150641365) true = box12806_15_gram18_right := by decide +kernel

private def box12806_15_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12806_15_gram18_left.bind (run row12806Orientation.signs 29 0x6375653263756532637565326375653263756532637565326375653232404253324063b84253b643659242ba8543b2a153b484b3b18381434031))).map Grid.toRows)
private def box12806_15_gram19_run0 : Option (Grid 12) := box12806_15_gram19_run0Rows.map Grid.ofRows
private theorem box12806_15_gram19_run0_eq : (box12806_15_gram18_left.bind (run row12806Orientation.signs 29 0x6375653263756532637565326375653263756532637565326375653232404253324063b84253b643659242ba8543b2a153b484b3b18381434031)) = box12806_15_gram19_run0 := by decide +kernel

private theorem box12806_15_gram19_run : box12806_15_gram18_left.bind (run row12806Orientation.signs 29 0x6375653263756532637565326375653263756532637565326375653232404253324063b84253b643659242ba8543b2a153b484b3b18381434031) = box12806_15_gram19_run0 :=
  box12806_15_gram19_run0_eq

private def box12806_15_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12806Orientation.signs box12806_15_gram19_run0 0 0 3 11 (-153504330869491) false).map Grid.toRows)
private def box12806_15_gram19_left : Option (Grid 12) := box12806_15_gram19_leftRows.map Grid.ofRows
private theorem box12806_15_gram19_left_eq : splitChild? row12806Orientation.signs box12806_15_gram19_run0 0 0 3 11 (-153504330869491) false = box12806_15_gram19_left := by decide +kernel

private def box12806_15_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12806Orientation.signs box12806_15_gram19_run0 0 0 3 11 (-153504330869491) true).map Grid.toRows)
private def box12806_15_gram19_right : Option (Grid 12) := box12806_15_gram19_rightRows.map Grid.ofRows
private theorem box12806_15_gram19_right_eq : splitChild? row12806Orientation.signs box12806_15_gram19_run0 0 0 3 11 (-153504330869491) true = box12806_15_gram19_right := by decide +kernel

private def box12806_15_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12806_15_gram19_left.bind (run row12806Orientation.signs 14 0x32a7729697539543924393b8b94393b893854253b943a3b4938484b3))).map Grid.toRows)
private def box12806_15_gram20_run0 : Option (Grid 12) := box12806_15_gram20_run0Rows.map Grid.ofRows
private theorem box12806_15_gram20_run0_eq : (box12806_15_gram19_left.bind (run row12806Orientation.signs 14 0x32a7729697539543924393b8b94393b893854253b943a3b4938484b3)) = box12806_15_gram20_run0 := by decide +kernel

private theorem box12806_15_gram20_run : box12806_15_gram19_left.bind (run row12806Orientation.signs 14 0x32a7729697539543924393b8b94393b893854253b943a3b4938484b3) = box12806_15_gram20_run0 :=
  box12806_15_gram20_run0_eq

def box12806_15_gram20 : Tree 12 := .close 14 0x32a7729697539543924393b8b94393b893854253b943a3b4938484b3
private theorem box12806_15_gram20_checked : box12806_15_gram20.checkToFrom row12806Orientation.signs (fun _ => false) box12806_15_gram19_left = true :=
  Tree.checkToFrom_close_eq box12806_15_gram20_run (by decide +kernel)

private def box12806_15_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12806_15_gram19_right.bind (run row12806Orientation.signs 32 0x21a7729697539253954353626532213093b832a7729663959753b94395439243653293b8938563754253b9438543653293856375a3b453b421b4938484b3b183b2436532))).map Grid.toRows)
private def box12806_15_gram21_run0 : Option (Grid 12) := box12806_15_gram21_run0Rows.map Grid.ofRows
private theorem box12806_15_gram21_run0_eq : (box12806_15_gram19_right.bind (run row12806Orientation.signs 32 0x21a7729697539253954353626532213093b832a7729663959753b94395439243653293b8938563754253b9438543653293856375a3b453b421b4938484b3b183b2436532)) = box12806_15_gram21_run0 := by decide +kernel

private def box12806_15_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12806_15_gram21_run0.bind (run row12806Orientation.signs 2 0x21a77296))).map Grid.toRows)
private def box12806_15_gram21_run32 : Option (Grid 12) := box12806_15_gram21_run32Rows.map Grid.ofRows
private theorem box12806_15_gram21_run32_eq : (box12806_15_gram21_run0.bind (run row12806Orientation.signs 2 0x21a77296)) = box12806_15_gram21_run32 := by decide +kernel

private theorem box12806_15_gram21_run : box12806_15_gram19_right.bind (run row12806Orientation.signs 34 0x21a7729697539253954353626532213093b832a7729663959753b94395439243653293b8938563754253b9438543653293856375a3b453b421b4938484b3b183b2436532) = box12806_15_gram21_run32 :=
  run_from_eq row12806Orientation.signs 32 2 0x21a7729697539253954353626532213093b832a7729663959753b94395439243653293b8938563754253b9438543653293856375a3b453b421b4938484b3b183b2436532 box12806_15_gram21_run0_eq (box12806_15_gram21_run32_eq)

def box12806_15_gram21 : Tree 12 := .close 34 0x21a7729697539253954353626532213093b832a7729663959753b94395439243653293b8938563754253b9438543653293856375a3b453b421b4938484b3b183b2436532
private theorem box12806_15_gram21_checked : box12806_15_gram21.checkToFrom row12806Orientation.signs (fun _ => false) box12806_15_gram19_right = true :=
  Tree.checkToFrom_close_eq box12806_15_gram21_run (by decide +kernel)

def box12806_15_gram19 : Tree 12 := .split 29 0x6375653263756532637565326375653263756532637565326375653232404253324063b84253b643659242ba8543b2a153b484b3b18381434031 3 11 (-153504330869491) box12806_15_gram20 box12806_15_gram21
private theorem box12806_15_gram19_checked : box12806_15_gram19.checkToFrom row12806Orientation.signs (fun _ => false) box12806_15_gram18_left = true :=
  Tree.checkToFrom_split_eq box12806_15_gram19_run box12806_15_gram19_left_eq box12806_15_gram19_right_eq box12806_15_gram20_checked box12806_15_gram21_checked

private def box12806_15_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12806_15_gram18_right.bind (run row12806Orientation.signs 4 0x4320403143204031))).map Grid.toRows)
private def box12806_15_gram22_run0 : Option (Grid 12) := box12806_15_gram22_run0Rows.map Grid.ofRows
private theorem box12806_15_gram22_run0_eq : (box12806_15_gram18_right.bind (run row12806Orientation.signs 4 0x4320403143204031)) = box12806_15_gram22_run0 := by decide +kernel

private theorem box12806_15_gram22_run : box12806_15_gram18_right.bind (run row12806Orientation.signs 4 0x4320403143204031) = box12806_15_gram22_run0 :=
  box12806_15_gram22_run0_eq

def box12806_15_gram22 : Tree 12 := .close 4 0x4320403143204031
private theorem box12806_15_gram22_checked : box12806_15_gram22.checkToFrom row12806Orientation.signs (fun _ => false) box12806_15_gram18_right = true :=
  Tree.checkToFrom_close_eq box12806_15_gram22_run (by decide +kernel)

def box12806_15_gram18 : Tree 12 := .split 1 0x84b3 3 4 (50899150641365) box12806_15_gram19 box12806_15_gram22
private theorem box12806_15_gram18_checked : box12806_15_gram18.checkToFrom row12806Orientation.signs (fun _ => false) box12806_15_gram17_left = true :=
  Tree.checkToFrom_split_eq box12806_15_gram18_run box12806_15_gram18_left_eq box12806_15_gram18_right_eq box12806_15_gram19_checked box12806_15_gram22_checked

private def box12806_15_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12806_15_gram17_right.bind (run row12806Orientation.signs 5 0x42bab2a1b183814384b3))).map Grid.toRows)
private def box12806_15_gram23_run0 : Option (Grid 12) := box12806_15_gram23_run0Rows.map Grid.ofRows
private theorem box12806_15_gram23_run0_eq : (box12806_15_gram17_right.bind (run row12806Orientation.signs 5 0x42bab2a1b183814384b3)) = box12806_15_gram23_run0 := by decide +kernel

private theorem box12806_15_gram23_run : box12806_15_gram17_right.bind (run row12806Orientation.signs 5 0x42bab2a1b183814384b3) = box12806_15_gram23_run0 :=
  box12806_15_gram23_run0_eq

private def box12806_15_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12806Orientation.signs box12806_15_gram23_run0 0 0 3 4 (50899150641365) false).map Grid.toRows)
private def box12806_15_gram23_left : Option (Grid 12) := box12806_15_gram23_leftRows.map Grid.ofRows
private theorem box12806_15_gram23_left_eq : splitChild? row12806Orientation.signs box12806_15_gram23_run0 0 0 3 4 (50899150641365) false = box12806_15_gram23_left := by decide +kernel

private def box12806_15_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12806Orientation.signs box12806_15_gram23_run0 0 0 3 4 (50899150641365) true).map Grid.toRows)
private def box12806_15_gram23_right : Option (Grid 12) := box12806_15_gram23_rightRows.map Grid.ofRows
private theorem box12806_15_gram23_right_eq : splitChild? row12806Orientation.signs box12806_15_gram23_run0 0 0 3 4 (50899150641365) true = box12806_15_gram23_right := by decide +kernel

private def box12806_15_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12806_15_gram23_left.bind (run row12806Orientation.signs 17 0x93b8b94393b8b943324093b84253b94332409384845342538143938553b484b34031))).map Grid.toRows)
private def box12806_15_gram24_run0 : Option (Grid 12) := box12806_15_gram24_run0Rows.map Grid.ofRows
private theorem box12806_15_gram24_run0_eq : (box12806_15_gram23_left.bind (run row12806Orientation.signs 17 0x93b8b94393b8b943324093b84253b94332409384845342538143938553b484b34031)) = box12806_15_gram24_run0 := by decide +kernel

private theorem box12806_15_gram24_run : box12806_15_gram23_left.bind (run row12806Orientation.signs 17 0x93b8b94393b8b943324093b84253b94332409384845342538143938553b484b34031) = box12806_15_gram24_run0 :=
  box12806_15_gram24_run0_eq

private def box12806_15_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12806Orientation.signs box12806_15_gram24_run0 0 0 3 11 (-131026520157511) false).map Grid.toRows)
private def box12806_15_gram24_left : Option (Grid 12) := box12806_15_gram24_leftRows.map Grid.ofRows
private theorem box12806_15_gram24_left_eq : splitChild? row12806Orientation.signs box12806_15_gram24_run0 0 0 3 11 (-131026520157511) false = box12806_15_gram24_left := by decide +kernel

private def box12806_15_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12806Orientation.signs box12806_15_gram24_run0 0 0 3 11 (-131026520157511) true).map Grid.toRows)
private def box12806_15_gram24_right : Option (Grid 12) := box12806_15_gram24_rightRows.map Grid.ofRows
private theorem box12806_15_gram24_right_eq : splitChild? row12806Orientation.signs box12806_15_gram24_run0 0 0 3 11 (-131026520157511) true = box12806_15_gram24_right := by decide +kernel

private def box12806_15_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12806_15_gram24_left.bind (run row12806Orientation.signs 11 0x32a7729697539543924393b842b5a3b453b4b943b243))).map Grid.toRows)
private def box12806_15_gram25_run0 : Option (Grid 12) := box12806_15_gram25_run0Rows.map Grid.ofRows
private theorem box12806_15_gram25_run0_eq : (box12806_15_gram24_left.bind (run row12806Orientation.signs 11 0x32a7729697539543924393b842b5a3b453b4b943b243)) = box12806_15_gram25_run0 := by decide +kernel

private theorem box12806_15_gram25_run : box12806_15_gram24_left.bind (run row12806Orientation.signs 11 0x32a7729697539543924393b842b5a3b453b4b943b243) = box12806_15_gram25_run0 :=
  box12806_15_gram25_run0_eq

def box12806_15_gram25 : Tree 12 := .close 11 0x32a7729697539543924393b842b5a3b453b4b943b243
private theorem box12806_15_gram25_checked : box12806_15_gram25.checkToFrom row12806Orientation.signs (fun _ => false) box12806_15_gram24_left = true :=
  Tree.checkToFrom_close_eq box12806_15_gram25_run (by decide +kernel)

private def box12806_15_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12806_15_gram24_right.bind (run row12806Orientation.signs 14 0x40b3b043b042403242b1b24140314321213042b532b421b4b183b243))).map Grid.toRows)
private def box12806_15_gram26_run0 : Option (Grid 12) := box12806_15_gram26_run0Rows.map Grid.ofRows
private theorem box12806_15_gram26_run0_eq : (box12806_15_gram24_right.bind (run row12806Orientation.signs 14 0x40b3b043b042403242b1b24140314321213042b532b421b4b183b243)) = box12806_15_gram26_run0 := by decide +kernel

private theorem box12806_15_gram26_run : box12806_15_gram24_right.bind (run row12806Orientation.signs 14 0x40b3b043b042403242b1b24140314321213042b532b421b4b183b243) = box12806_15_gram26_run0 :=
  box12806_15_gram26_run0_eq

def box12806_15_gram26 : Tree 12 := .close 14 0x40b3b043b042403242b1b24140314321213042b532b421b4b183b243
private theorem box12806_15_gram26_checked : box12806_15_gram26.checkToFrom row12806Orientation.signs (fun _ => false) box12806_15_gram24_right = true :=
  Tree.checkToFrom_close_eq box12806_15_gram26_run (by decide +kernel)

def box12806_15_gram24 : Tree 12 := .split 17 0x93b8b94393b8b943324093b84253b94332409384845342538143938553b484b34031 3 11 (-131026520157511) box12806_15_gram25 box12806_15_gram26
private theorem box12806_15_gram24_checked : box12806_15_gram24.checkToFrom row12806Orientation.signs (fun _ => false) box12806_15_gram23_left = true :=
  Tree.checkToFrom_split_eq box12806_15_gram24_run box12806_15_gram24_left_eq box12806_15_gram24_right_eq box12806_15_gram25_checked box12806_15_gram26_checked

private def box12806_15_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12806_15_gram23_right.bind (run row12806Orientation.signs 10 0x312021b44253b243b14332404320421053b44031))).map Grid.toRows)
private def box12806_15_gram27_run0 : Option (Grid 12) := box12806_15_gram27_run0Rows.map Grid.ofRows
private theorem box12806_15_gram27_run0_eq : (box12806_15_gram23_right.bind (run row12806Orientation.signs 10 0x312021b44253b243b14332404320421053b44031)) = box12806_15_gram27_run0 := by decide +kernel

private theorem box12806_15_gram27_run : box12806_15_gram23_right.bind (run row12806Orientation.signs 10 0x312021b44253b243b14332404320421053b44031) = box12806_15_gram27_run0 :=
  box12806_15_gram27_run0_eq

def box12806_15_gram27 : Tree 12 := .close 10 0x312021b44253b243b14332404320421053b44031
private theorem box12806_15_gram27_checked : box12806_15_gram27.checkToFrom row12806Orientation.signs (fun _ => false) box12806_15_gram23_right = true :=
  Tree.checkToFrom_close_eq box12806_15_gram27_run (by decide +kernel)

def box12806_15_gram23 : Tree 12 := .split 5 0x42bab2a1b183814384b3 3 4 (50899150641365) box12806_15_gram24 box12806_15_gram27
private theorem box12806_15_gram23_checked : box12806_15_gram23.checkToFrom row12806Orientation.signs (fun _ => false) box12806_15_gram17_right = true :=
  Tree.checkToFrom_split_eq box12806_15_gram23_run box12806_15_gram23_left_eq box12806_15_gram23_right_eq box12806_15_gram24_checked box12806_15_gram27_checked

def box12806_15_gram17 : Tree 12 := .split 2 0x53baa3b4 3 11 (-142265425513501) box12806_15_gram18 box12806_15_gram23
private theorem box12806_15_gram17_checked : box12806_15_gram17.checkToFrom row12806Orientation.signs (fun _ => false) box12806_15_gram16_left = true :=
  Tree.checkToFrom_split_eq box12806_15_gram17_run box12806_15_gram17_left_eq box12806_15_gram17_right_eq box12806_15_gram18_checked box12806_15_gram23_checked

private def box12806_15_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12806_15_gram16_right.bind (run row12806Orientation.signs 2 0x43204031))).map Grid.toRows)
private def box12806_15_gram28_run0 : Option (Grid 12) := box12806_15_gram28_run0Rows.map Grid.ofRows
private theorem box12806_15_gram28_run0_eq : (box12806_15_gram16_right.bind (run row12806Orientation.signs 2 0x43204031)) = box12806_15_gram28_run0 := by decide +kernel

private theorem box12806_15_gram28_run : box12806_15_gram16_right.bind (run row12806Orientation.signs 2 0x43204031) = box12806_15_gram28_run0 :=
  box12806_15_gram28_run0_eq

def box12806_15_gram28 : Tree 12 := .close 2 0x43204031
private theorem box12806_15_gram28_checked : box12806_15_gram28.checkToFrom row12806Orientation.signs (fun _ => false) box12806_15_gram16_right = true :=
  Tree.checkToFrom_close_eq box12806_15_gram28_run (by decide +kernel)

def box12806_15_gram16 : Tree 12 := .split 0 0x0 3 4 (71921929329129) box12806_15_gram17 box12806_15_gram28
private theorem box12806_15_gram16_checked : box12806_15_gram16.checkToFrom row12806Orientation.signs (fun _ => false) box12806_15_gram2_right = true :=
  Tree.checkToFrom_split_eq box12806_15_gram16_run box12806_15_gram16_left_eq box12806_15_gram16_right_eq box12806_15_gram17_checked box12806_15_gram28_checked

def box12806_15_gram2 : Tree 12 := .split 0 0x0 3 11 (-164743236225480) box12806_15_gram3 box12806_15_gram16
private theorem box12806_15_gram2_checked : box12806_15_gram2.checkToFrom row12806Orientation.signs (fun _ => false) box12806_15_gram1_left = true :=
  Tree.checkToFrom_split_eq box12806_15_gram2_run box12806_15_gram2_left_eq box12806_15_gram2_right_eq box12806_15_gram3_checked box12806_15_gram16_checked

private def box12806_15_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12806_15_gram1_right.bind (run row12806Orientation.signs 1 0x3041))).map Grid.toRows)
private def box12806_15_gram29_run0 : Option (Grid 12) := box12806_15_gram29_run0Rows.map Grid.ofRows
private theorem box12806_15_gram29_run0_eq : (box12806_15_gram1_right.bind (run row12806Orientation.signs 1 0x3041)) = box12806_15_gram29_run0 := by decide +kernel

private theorem box12806_15_gram29_run : box12806_15_gram1_right.bind (run row12806Orientation.signs 1 0x3041) = box12806_15_gram29_run0 :=
  box12806_15_gram29_run0_eq

def box12806_15_gram29 : Tree 12 := .close 1 0x3041
private theorem box12806_15_gram29_checked : box12806_15_gram29.checkToFrom row12806Orientation.signs (fun _ => false) box12806_15_gram1_right = true :=
  Tree.checkToFrom_close_eq box12806_15_gram29_run (by decide +kernel)

def box12806_15_gram1 : Tree 12 := .split 0 0x0 3 4 (113967486704656) box12806_15_gram2 box12806_15_gram29
private theorem box12806_15_gram1_checked : box12806_15_gram1.checkToFrom row12806Orientation.signs (fun _ => false) box12806_15_gram0_left = true :=
  Tree.checkToFrom_split_eq box12806_15_gram1_run box12806_15_gram1_left_eq box12806_15_gram1_right_eq box12806_15_gram2_checked box12806_15_gram29_checked

private theorem box12806_15_gram30_run : box12806_15_gram0_right.bind (run row12806Orientation.signs 0 0x0) = box12806_15_gram0_right :=
  run_from_zero row12806Orientation.signs 0 box12806_15_gram0_right

private def box12806_15_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12806Orientation.signs box12806_15_gram0_right 0 0 3 4 (108318191478389) false).map Grid.toRows)
private def box12806_15_gram30_left : Option (Grid 12) := box12806_15_gram30_leftRows.map Grid.ofRows
private theorem box12806_15_gram30_left_eq : splitChild? row12806Orientation.signs box12806_15_gram0_right 0 0 3 4 (108318191478389) false = box12806_15_gram30_left := by decide +kernel

private def box12806_15_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12806Orientation.signs box12806_15_gram0_right 0 0 3 4 (108318191478389) true).map Grid.toRows)
private def box12806_15_gram30_right : Option (Grid 12) := box12806_15_gram30_rightRows.map Grid.ofRows
private theorem box12806_15_gram30_right_eq : splitChild? row12806Orientation.signs box12806_15_gram0_right 0 0 3 4 (108318191478389) true = box12806_15_gram30_right := by decide +kernel

private theorem box12806_15_gram31_run : box12806_15_gram30_left.bind (run row12806Orientation.signs 0 0x0) = box12806_15_gram30_left :=
  run_from_zero row12806Orientation.signs 0 box12806_15_gram30_left

private def box12806_15_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12806Orientation.signs box12806_15_gram30_left 0 0 3 11 (-74831993377562) false).map Grid.toRows)
private def box12806_15_gram31_left : Option (Grid 12) := box12806_15_gram31_leftRows.map Grid.ofRows
private theorem box12806_15_gram31_left_eq : splitChild? row12806Orientation.signs box12806_15_gram30_left 0 0 3 11 (-74831993377562) false = box12806_15_gram31_left := by decide +kernel

private def box12806_15_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12806Orientation.signs box12806_15_gram30_left 0 0 3 11 (-74831993377562) true).map Grid.toRows)
private def box12806_15_gram31_right : Option (Grid 12) := box12806_15_gram31_rightRows.map Grid.ofRows
private theorem box12806_15_gram31_right_eq : splitChild? row12806Orientation.signs box12806_15_gram30_left 0 0 3 11 (-74831993377562) true = box12806_15_gram31_right := by decide +kernel

private def box12806_15_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12806_15_gram31_left.bind (run row12806Orientation.signs 2 0x53baa3b4))).map Grid.toRows)
private def box12806_15_gram32_run0 : Option (Grid 12) := box12806_15_gram32_run0Rows.map Grid.ofRows
private theorem box12806_15_gram32_run0_eq : (box12806_15_gram31_left.bind (run row12806Orientation.signs 2 0x53baa3b4)) = box12806_15_gram32_run0 := by decide +kernel

private theorem box12806_15_gram32_run : box12806_15_gram31_left.bind (run row12806Orientation.signs 2 0x53baa3b4) = box12806_15_gram32_run0 :=
  box12806_15_gram32_run0_eq

private def box12806_15_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12806Orientation.signs box12806_15_gram32_run0 0 0 3 4 (69097281715995) false).map Grid.toRows)
private def box12806_15_gram32_left : Option (Grid 12) := box12806_15_gram32_leftRows.map Grid.ofRows
private theorem box12806_15_gram32_left_eq : splitChild? row12806Orientation.signs box12806_15_gram32_run0 0 0 3 4 (69097281715995) false = box12806_15_gram32_left := by decide +kernel

private def box12806_15_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12806Orientation.signs box12806_15_gram32_run0 0 0 3 4 (69097281715995) true).map Grid.toRows)
private def box12806_15_gram32_right : Option (Grid 12) := box12806_15_gram32_rightRows.map Grid.ofRows
private theorem box12806_15_gram32_right_eq : splitChild? row12806Orientation.signs box12806_15_gram32_run0 0 0 3 4 (69097281715995) true = box12806_15_gram32_right := by decide +kernel

private theorem box12806_15_gram33_run : box12806_15_gram32_left.bind (run row12806Orientation.signs 0 0x0) = box12806_15_gram32_left :=
  run_from_zero row12806Orientation.signs 0 box12806_15_gram32_left

private def box12806_15_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12806Orientation.signs box12806_15_gram32_left 0 0 3 11 (-97309804089542) false).map Grid.toRows)
private def box12806_15_gram33_left : Option (Grid 12) := box12806_15_gram33_leftRows.map Grid.ofRows
private theorem box12806_15_gram33_left_eq : splitChild? row12806Orientation.signs box12806_15_gram32_left 0 0 3 11 (-97309804089542) false = box12806_15_gram33_left := by decide +kernel

private def box12806_15_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12806Orientation.signs box12806_15_gram32_left 0 0 3 11 (-97309804089542) true).map Grid.toRows)
private def box12806_15_gram33_right : Option (Grid 12) := box12806_15_gram33_rightRows.map Grid.ofRows
private theorem box12806_15_gram33_right_eq : splitChild? row12806Orientation.signs box12806_15_gram32_left 0 0 3 11 (-97309804089542) true = box12806_15_gram33_right := by decide +kernel

private def box12806_15_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12806_15_gram33_left.bind (run row12806Orientation.signs 7 0x42bab2a151bab183814353b484b3))).map Grid.toRows)
private def box12806_15_gram34_run0 : Option (Grid 12) := box12806_15_gram34_run0Rows.map Grid.ofRows
private theorem box12806_15_gram34_run0_eq : (box12806_15_gram33_left.bind (run row12806Orientation.signs 7 0x42bab2a151bab183814353b484b3)) = box12806_15_gram34_run0 := by decide +kernel

private theorem box12806_15_gram34_run : box12806_15_gram33_left.bind (run row12806Orientation.signs 7 0x42bab2a151bab183814353b484b3) = box12806_15_gram34_run0 :=
  box12806_15_gram34_run0_eq

private def box12806_15_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12806Orientation.signs box12806_15_gram34_run0 0 0 3 4 (49486826834798) false).map Grid.toRows)
private def box12806_15_gram34_left : Option (Grid 12) := box12806_15_gram34_leftRows.map Grid.ofRows
private theorem box12806_15_gram34_left_eq : splitChild? row12806Orientation.signs box12806_15_gram34_run0 0 0 3 4 (49486826834798) false = box12806_15_gram34_left := by decide +kernel

private def box12806_15_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12806Orientation.signs box12806_15_gram34_run0 0 0 3 4 (49486826834798) true).map Grid.toRows)
private def box12806_15_gram34_right : Option (Grid 12) := box12806_15_gram34_rightRows.map Grid.ofRows
private theorem box12806_15_gram34_right_eq : splitChild? row12806Orientation.signs box12806_15_gram34_run0 0 0 3 4 (49486826834798) true = box12806_15_gram34_right := by decide +kernel

private def box12806_15_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12806_15_gram34_left.bind (run row12806Orientation.signs 11 0x312032b421b44253b2433240425353b4b18381434031))).map Grid.toRows)
private def box12806_15_gram35_run0 : Option (Grid 12) := box12806_15_gram35_run0Rows.map Grid.ofRows
private theorem box12806_15_gram35_run0_eq : (box12806_15_gram34_left.bind (run row12806Orientation.signs 11 0x312032b421b44253b2433240425353b4b18381434031)) = box12806_15_gram35_run0 := by decide +kernel

private theorem box12806_15_gram35_run : box12806_15_gram34_left.bind (run row12806Orientation.signs 11 0x312032b421b44253b2433240425353b4b18381434031) = box12806_15_gram35_run0 :=
  box12806_15_gram35_run0_eq

def box12806_15_gram35 : Tree 12 := .close 11 0x312032b421b44253b2433240425353b4b18381434031
private theorem box12806_15_gram35_checked : box12806_15_gram35.checkToFrom row12806Orientation.signs (fun _ => false) box12806_15_gram34_left = true :=
  Tree.checkToFrom_close_eq box12806_15_gram35_run (by decide +kernel)

private def box12806_15_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12806_15_gram34_right.bind (run row12806Orientation.signs 14 0x40b24231403121a0b240324021404320a0b44253b0435341a0414031))).map Grid.toRows)
private def box12806_15_gram36_run0 : Option (Grid 12) := box12806_15_gram36_run0Rows.map Grid.ofRows
private theorem box12806_15_gram36_run0_eq : (box12806_15_gram34_right.bind (run row12806Orientation.signs 14 0x40b24231403121a0b240324021404320a0b44253b0435341a0414031)) = box12806_15_gram36_run0 := by decide +kernel

private theorem box12806_15_gram36_run : box12806_15_gram34_right.bind (run row12806Orientation.signs 14 0x40b24231403121a0b240324021404320a0b44253b0435341a0414031) = box12806_15_gram36_run0 :=
  box12806_15_gram36_run0_eq

def box12806_15_gram36 : Tree 12 := .close 14 0x40b24231403121a0b240324021404320a0b44253b0435341a0414031
private theorem box12806_15_gram36_checked : box12806_15_gram36.checkToFrom row12806Orientation.signs (fun _ => false) box12806_15_gram34_right = true :=
  Tree.checkToFrom_close_eq box12806_15_gram36_run (by decide +kernel)

def box12806_15_gram34 : Tree 12 := .split 7 0x42bab2a151bab183814353b484b3 3 4 (49486826834798) box12806_15_gram35 box12806_15_gram36
private theorem box12806_15_gram34_checked : box12806_15_gram34.checkToFrom row12806Orientation.signs (fun _ => false) box12806_15_gram33_left = true :=
  Tree.checkToFrom_split_eq box12806_15_gram34_run box12806_15_gram34_left_eq box12806_15_gram34_right_eq box12806_15_gram35_checked box12806_15_gram36_checked

private def box12806_15_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12806_15_gram33_right.bind (run row12806Orientation.signs 5 0x51bab183814353b484b3))).map Grid.toRows)
private def box12806_15_gram37_run0 : Option (Grid 12) := box12806_15_gram37_run0Rows.map Grid.ofRows
private theorem box12806_15_gram37_run0_eq : (box12806_15_gram33_right.bind (run row12806Orientation.signs 5 0x51bab183814353b484b3)) = box12806_15_gram37_run0 := by decide +kernel

private theorem box12806_15_gram37_run : box12806_15_gram33_right.bind (run row12806Orientation.signs 5 0x51bab183814353b484b3) = box12806_15_gram37_run0 :=
  box12806_15_gram37_run0_eq

private def box12806_15_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12806Orientation.signs box12806_15_gram37_run0 0 0 3 4 (49486826834798) false).map Grid.toRows)
private def box12806_15_gram37_left : Option (Grid 12) := box12806_15_gram37_leftRows.map Grid.ofRows
private theorem box12806_15_gram37_left_eq : splitChild? row12806Orientation.signs box12806_15_gram37_run0 0 0 3 4 (49486826834798) false = box12806_15_gram37_left := by decide +kernel

private def box12806_15_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12806Orientation.signs box12806_15_gram37_run0 0 0 3 4 (49486826834798) true).map Grid.toRows)
private def box12806_15_gram37_right : Option (Grid 12) := box12806_15_gram37_rightRows.map Grid.ofRows
private theorem box12806_15_gram37_right_eq : splitChild? row12806Orientation.signs box12806_15_gram37_run0 0 0 3 4 (49486826834798) true = box12806_15_gram37_right := by decide +kernel

private def box12806_15_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12806_15_gram37_left.bind (run row12806Orientation.signs 5 0x432032b4425353b44031))).map Grid.toRows)
private def box12806_15_gram38_run0 : Option (Grid 12) := box12806_15_gram38_run0Rows.map Grid.ofRows
private theorem box12806_15_gram38_run0_eq : (box12806_15_gram37_left.bind (run row12806Orientation.signs 5 0x432032b4425353b44031)) = box12806_15_gram38_run0 := by decide +kernel

private theorem box12806_15_gram38_run : box12806_15_gram37_left.bind (run row12806Orientation.signs 5 0x432032b4425353b44031) = box12806_15_gram38_run0 :=
  box12806_15_gram38_run0_eq

def box12806_15_gram38 : Tree 12 := .close 5 0x432032b4425353b44031
private theorem box12806_15_gram38_checked : box12806_15_gram38.checkToFrom row12806Orientation.signs (fun _ => false) box12806_15_gram37_left = true :=
  Tree.checkToFrom_close_eq box12806_15_gram38_run (by decide +kernel)

private def box12806_15_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12806_15_gram37_right.bind (run row12806Orientation.signs 7 0x312032b421b4b183425381435341))).map Grid.toRows)
private def box12806_15_gram39_run0 : Option (Grid 12) := box12806_15_gram39_run0Rows.map Grid.ofRows
private theorem box12806_15_gram39_run0_eq : (box12806_15_gram37_right.bind (run row12806Orientation.signs 7 0x312032b421b4b183425381435341)) = box12806_15_gram39_run0 := by decide +kernel

private theorem box12806_15_gram39_run : box12806_15_gram37_right.bind (run row12806Orientation.signs 7 0x312032b421b4b183425381435341) = box12806_15_gram39_run0 :=
  box12806_15_gram39_run0_eq

def box12806_15_gram39 : Tree 12 := .close 7 0x312032b421b4b183425381435341
private theorem box12806_15_gram39_checked : box12806_15_gram39.checkToFrom row12806Orientation.signs (fun _ => false) box12806_15_gram37_right = true :=
  Tree.checkToFrom_close_eq box12806_15_gram39_run (by decide +kernel)

def box12806_15_gram37 : Tree 12 := .split 5 0x51bab183814353b484b3 3 4 (49486826834798) box12806_15_gram38 box12806_15_gram39
private theorem box12806_15_gram37_checked : box12806_15_gram37.checkToFrom row12806Orientation.signs (fun _ => false) box12806_15_gram33_right = true :=
  Tree.checkToFrom_split_eq box12806_15_gram37_run box12806_15_gram37_left_eq box12806_15_gram37_right_eq box12806_15_gram38_checked box12806_15_gram39_checked

def box12806_15_gram33 : Tree 12 := .split 0 0x0 3 11 (-97309804089542) box12806_15_gram34 box12806_15_gram37
private theorem box12806_15_gram33_checked : box12806_15_gram33.checkToFrom row12806Orientation.signs (fun _ => false) box12806_15_gram32_left = true :=
  Tree.checkToFrom_split_eq box12806_15_gram33_run box12806_15_gram33_left_eq box12806_15_gram33_right_eq box12806_15_gram34_checked box12806_15_gram37_checked

private def box12806_15_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12806_15_gram32_right.bind (run row12806Orientation.signs 2 0x43204031))).map Grid.toRows)
private def box12806_15_gram40_run0 : Option (Grid 12) := box12806_15_gram40_run0Rows.map Grid.ofRows
private theorem box12806_15_gram40_run0_eq : (box12806_15_gram32_right.bind (run row12806Orientation.signs 2 0x43204031)) = box12806_15_gram40_run0 := by decide +kernel

private theorem box12806_15_gram40_run : box12806_15_gram32_right.bind (run row12806Orientation.signs 2 0x43204031) = box12806_15_gram40_run0 :=
  box12806_15_gram40_run0_eq

def box12806_15_gram40 : Tree 12 := .close 2 0x43204031
private theorem box12806_15_gram40_checked : box12806_15_gram40.checkToFrom row12806Orientation.signs (fun _ => false) box12806_15_gram32_right = true :=
  Tree.checkToFrom_close_eq box12806_15_gram40_run (by decide +kernel)

def box12806_15_gram32 : Tree 12 := .split 2 0x53baa3b4 3 4 (69097281715995) box12806_15_gram33 box12806_15_gram40
private theorem box12806_15_gram32_checked : box12806_15_gram32.checkToFrom row12806Orientation.signs (fun _ => false) box12806_15_gram31_left = true :=
  Tree.checkToFrom_split_eq box12806_15_gram32_run box12806_15_gram32_left_eq box12806_15_gram32_right_eq box12806_15_gram33_checked box12806_15_gram40_checked

private def box12806_15_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12806_15_gram31_right.bind (run row12806Orientation.signs 1 0xb083))).map Grid.toRows)
private def box12806_15_gram41_run0 : Option (Grid 12) := box12806_15_gram41_run0Rows.map Grid.ofRows
private theorem box12806_15_gram41_run0_eq : (box12806_15_gram31_right.bind (run row12806Orientation.signs 1 0xb083)) = box12806_15_gram41_run0 := by decide +kernel

private theorem box12806_15_gram41_run : box12806_15_gram31_right.bind (run row12806Orientation.signs 1 0xb083) = box12806_15_gram41_run0 :=
  box12806_15_gram41_run0_eq

private def box12806_15_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12806Orientation.signs box12806_15_gram41_run0 0 0 3 4 (69097281715995) false).map Grid.toRows)
private def box12806_15_gram41_left : Option (Grid 12) := box12806_15_gram41_leftRows.map Grid.ofRows
private theorem box12806_15_gram41_left_eq : splitChild? row12806Orientation.signs box12806_15_gram41_run0 0 0 3 4 (69097281715995) false = box12806_15_gram41_left := by decide +kernel

private def box12806_15_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12806Orientation.signs box12806_15_gram41_run0 0 0 3 4 (69097281715995) true).map Grid.toRows)
private def box12806_15_gram41_right : Option (Grid 12) := box12806_15_gram41_rightRows.map Grid.ofRows
private theorem box12806_15_gram41_right_eq : splitChild? row12806Orientation.signs box12806_15_gram41_run0 0 0 3 4 (69097281715995) true = box12806_15_gram41_right := by decide +kernel

private def box12806_15_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12806_15_gram41_left.bind (run row12806Orientation.signs 15 0x42b3b243324042b5b24342bab24342bab243321021a0a0b4b043a0414031))).map Grid.toRows)
private def box12806_15_gram42_run0 : Option (Grid 12) := box12806_15_gram42_run0Rows.map Grid.ofRows
private theorem box12806_15_gram42_run0_eq : (box12806_15_gram41_left.bind (run row12806Orientation.signs 15 0x42b3b243324042b5b24342bab24342bab243321021a0a0b4b043a0414031)) = box12806_15_gram42_run0 := by decide +kernel

private theorem box12806_15_gram42_run : box12806_15_gram41_left.bind (run row12806Orientation.signs 15 0x42b3b243324042b5b24342bab24342bab243321021a0a0b4b043a0414031) = box12806_15_gram42_run0 :=
  box12806_15_gram42_run0_eq

def box12806_15_gram42 : Tree 12 := .close 15 0x42b3b243324042b5b24342bab24342bab243321021a0a0b4b043a0414031
private theorem box12806_15_gram42_checked : box12806_15_gram42.checkToFrom row12806Orientation.signs (fun _ => false) box12806_15_gram41_left = true :=
  Tree.checkToFrom_close_eq box12806_15_gram42_run (by decide +kernel)

private def box12806_15_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12806_15_gram41_right.bind (run row12806Orientation.signs 4 0x10b4b143b0434031))).map Grid.toRows)
private def box12806_15_gram43_run0 : Option (Grid 12) := box12806_15_gram43_run0Rows.map Grid.ofRows
private theorem box12806_15_gram43_run0_eq : (box12806_15_gram41_right.bind (run row12806Orientation.signs 4 0x10b4b143b0434031)) = box12806_15_gram43_run0 := by decide +kernel

private theorem box12806_15_gram43_run : box12806_15_gram41_right.bind (run row12806Orientation.signs 4 0x10b4b143b0434031) = box12806_15_gram43_run0 :=
  box12806_15_gram43_run0_eq

def box12806_15_gram43 : Tree 12 := .close 4 0x10b4b143b0434031
private theorem box12806_15_gram43_checked : box12806_15_gram43.checkToFrom row12806Orientation.signs (fun _ => false) box12806_15_gram41_right = true :=
  Tree.checkToFrom_close_eq box12806_15_gram43_run (by decide +kernel)

def box12806_15_gram41 : Tree 12 := .split 1 0xb083 3 4 (69097281715995) box12806_15_gram42 box12806_15_gram43
private theorem box12806_15_gram41_checked : box12806_15_gram41.checkToFrom row12806Orientation.signs (fun _ => false) box12806_15_gram31_right = true :=
  Tree.checkToFrom_split_eq box12806_15_gram41_run box12806_15_gram41_left_eq box12806_15_gram41_right_eq box12806_15_gram42_checked box12806_15_gram43_checked

def box12806_15_gram31 : Tree 12 := .split 0 0x0 3 11 (-74831993377562) box12806_15_gram32 box12806_15_gram41
private theorem box12806_15_gram31_checked : box12806_15_gram31.checkToFrom row12806Orientation.signs (fun _ => false) box12806_15_gram30_left = true :=
  Tree.checkToFrom_split_eq box12806_15_gram31_run box12806_15_gram31_left_eq box12806_15_gram31_right_eq box12806_15_gram32_checked box12806_15_gram41_checked

private def box12806_15_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12806_15_gram30_right.bind (run row12806Orientation.signs 1 0x3041))).map Grid.toRows)
private def box12806_15_gram44_run0 : Option (Grid 12) := box12806_15_gram44_run0Rows.map Grid.ofRows
private theorem box12806_15_gram44_run0_eq : (box12806_15_gram30_right.bind (run row12806Orientation.signs 1 0x3041)) = box12806_15_gram44_run0 := by decide +kernel

private theorem box12806_15_gram44_run : box12806_15_gram30_right.bind (run row12806Orientation.signs 1 0x3041) = box12806_15_gram44_run0 :=
  box12806_15_gram44_run0_eq

def box12806_15_gram44 : Tree 12 := .close 1 0x3041
private theorem box12806_15_gram44_checked : box12806_15_gram44.checkToFrom row12806Orientation.signs (fun _ => false) box12806_15_gram30_right = true :=
  Tree.checkToFrom_close_eq box12806_15_gram44_run (by decide +kernel)

def box12806_15_gram30 : Tree 12 := .split 0 0x0 3 4 (108318191478389) box12806_15_gram31 box12806_15_gram44
private theorem box12806_15_gram30_checked : box12806_15_gram30.checkToFrom row12806Orientation.signs (fun _ => false) box12806_15_gram0_right = true :=
  Tree.checkToFrom_split_eq box12806_15_gram30_run box12806_15_gram30_left_eq box12806_15_gram30_right_eq box12806_15_gram31_checked box12806_15_gram44_checked

def box12806_15_gram0 : Tree 12 := .split 9 0x2130321021303210b6954295b1a421303210 3 11 (-119787614801521) box12806_15_gram1 box12806_15_gram30
private theorem box12806_15_gram0_checked : box12806_15_gram0.checkToFrom row12806Orientation.signs (fun _ => false) box12806_15_start = true :=
  Tree.checkToFrom_split_eq box12806_15_gram0_run box12806_15_gram0_left_eq box12806_15_gram0_right_eq box12806_15_gram1_checked box12806_15_gram30_checked

def box12806_15 : CoherenceTree 12 := .box box12806_15_gram0

theorem box12806_15_checked : box12806_15.withAngles row12806Pattern row12806Orientation.signs row12806Cuts
    (fun _ _ => false) (209329421742506, 209698857649439) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12806Pattern) (s := row12806Orientation.signs) (cuts := row12806Cuts)
    (finish := (fun _ _ => false)) (b := (209329421742506, 209698857649439)) (t := box12806_15_gram0)
    box12806_15_start_eq box12806_15_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
