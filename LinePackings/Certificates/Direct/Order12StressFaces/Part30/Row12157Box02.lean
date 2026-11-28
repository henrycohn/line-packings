module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12157Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12157Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12157 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box12157_2_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12157Pattern row12157Cuts (204526754952379, 204896190859312)))).map Grid.toRows)
private def box12157_2_start : Option (Grid 12) := box12157_2_startRows.map Grid.ofRows
private theorem box12157_2_start_eq : (some (angleStart row12157Pattern row12157Cuts (204526754952379, 204896190859312))) = box12157_2_start := by decide +kernel

private def box12157_2_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12157_2_start.bind (run row12157Orientation.signs 13 0x605232109576a964506260522130321097b6b296403121303210))).map Grid.toRows)
private def box12157_2_gram0_run0 : Option (Grid 12) := box12157_2_gram0_run0Rows.map Grid.ofRows
private theorem box12157_2_gram0_run0_eq : (box12157_2_start.bind (run row12157Orientation.signs 13 0x605232109576a964506260522130321097b6b296403121303210)) = box12157_2_gram0_run0 := by decide +kernel

private theorem box12157_2_gram0_run : box12157_2_start.bind (run row12157Orientation.signs 13 0x605232109576a964506260522130321097b6b296403121303210) = box12157_2_gram0_run0 :=
  box12157_2_gram0_run0_eq

private def box12157_2_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12157Orientation.signs box12157_2_gram0_run0 0 0 5 11 (-117867169014528) false).map Grid.toRows)
private def box12157_2_gram0_left : Option (Grid 12) := box12157_2_gram0_leftRows.map Grid.ofRows
private theorem box12157_2_gram0_left_eq : splitChild? row12157Orientation.signs box12157_2_gram0_run0 0 0 5 11 (-117867169014528) false = box12157_2_gram0_left := by decide +kernel

private def box12157_2_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12157Orientation.signs box12157_2_gram0_run0 0 0 5 11 (-117867169014528) true).map Grid.toRows)
private def box12157_2_gram0_right : Option (Grid 12) := box12157_2_gram0_rightRows.map Grid.ofRows
private theorem box12157_2_gram0_right_eq : splitChild? row12157Orientation.signs box12157_2_gram0_run0 0 0 5 11 (-117867169014528) true = box12157_2_gram0_right := by decide +kernel

private def box12157_2_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12157_2_gram0_left.bind (run row12157Orientation.signs 4 0xb6a9a9b67296b6a9))).map Grid.toRows)
private def box12157_2_gram1_run0 : Option (Grid 12) := box12157_2_gram1_run0Rows.map Grid.ofRows
private theorem box12157_2_gram1_run0_eq : (box12157_2_gram0_left.bind (run row12157Orientation.signs 4 0xb6a9a9b67296b6a9)) = box12157_2_gram1_run0 := by decide +kernel

private theorem box12157_2_gram1_run : box12157_2_gram0_left.bind (run row12157Orientation.signs 4 0xb6a9a9b67296b6a9) = box12157_2_gram1_run0 :=
  box12157_2_gram1_run0_eq

private def box12157_2_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12157Orientation.signs box12157_2_gram1_run0 0 0 6 11 (70961749773126) false).map Grid.toRows)
private def box12157_2_gram1_left : Option (Grid 12) := box12157_2_gram1_leftRows.map Grid.ofRows
private theorem box12157_2_gram1_left_eq : splitChild? row12157Orientation.signs box12157_2_gram1_run0 0 0 6 11 (70961749773126) false = box12157_2_gram1_left := by decide +kernel

private def box12157_2_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12157Orientation.signs box12157_2_gram1_run0 0 0 6 11 (70961749773126) true).map Grid.toRows)
private def box12157_2_gram1_right : Option (Grid 12) := box12157_2_gram1_rightRows.map Grid.ofRows
private theorem box12157_2_gram1_right_eq : splitChild? row12157Orientation.signs box12157_2_gram1_run0 0 0 6 11 (70961749773126) true = box12157_2_gram1_right := by decide +kernel

private def box12157_2_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12157_2_gram1_left.bind (run row12157Orientation.signs 2 0x729697b6))).map Grid.toRows)
private def box12157_2_gram2_run0 : Option (Grid 12) := box12157_2_gram2_run0Rows.map Grid.ofRows
private theorem box12157_2_gram2_run0_eq : (box12157_2_gram1_left.bind (run row12157Orientation.signs 2 0x729697b6)) = box12157_2_gram2_run0 := by decide +kernel

private theorem box12157_2_gram2_run : box12157_2_gram1_left.bind (run row12157Orientation.signs 2 0x729697b6) = box12157_2_gram2_run0 :=
  box12157_2_gram2_run0_eq

private def box12157_2_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12157Orientation.signs box12157_2_gram2_run0 0 0 5 11 (-161381679936920) false).map Grid.toRows)
private def box12157_2_gram2_left : Option (Grid 12) := box12157_2_gram2_leftRows.map Grid.ofRows
private theorem box12157_2_gram2_left_eq : splitChild? row12157Orientation.signs box12157_2_gram2_run0 0 0 5 11 (-161381679936920) false = box12157_2_gram2_left := by decide +kernel

private def box12157_2_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12157Orientation.signs box12157_2_gram2_run0 0 0 5 11 (-161381679936920) true).map Grid.toRows)
private def box12157_2_gram2_right : Option (Grid 12) := box12157_2_gram2_rightRows.map Grid.ofRows
private theorem box12157_2_gram2_right_eq : splitChild? row12157Orientation.signs box12157_2_gram2_run0 0 0 5 11 (-161381679936920) true = box12157_2_gram2_right := by decide +kernel

private def box12157_2_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12157_2_gram2_left.bind (run row12157Orientation.signs 27 0x30626352605250989075908370539382936250626032902132109182917263522130321032b8b2a5a285213032b895b6a8b5b375b265))).map Grid.toRows)
private def box12157_2_gram3_run0 : Option (Grid 12) := box12157_2_gram3_run0Rows.map Grid.ofRows
private theorem box12157_2_gram3_run0_eq : (box12157_2_gram2_left.bind (run row12157Orientation.signs 27 0x30626352605250989075908370539382936250626032902132109182917263522130321032b8b2a5a285213032b895b6a8b5b375b265)) = box12157_2_gram3_run0 := by decide +kernel

private theorem box12157_2_gram3_run : box12157_2_gram2_left.bind (run row12157Orientation.signs 27 0x30626352605250989075908370539382936250626032902132109182917263522130321032b8b2a5a285213032b895b6a8b5b375b265) = box12157_2_gram3_run0 :=
  box12157_2_gram3_run0_eq

def box12157_2_gram3 : Tree 12 := .close 27 0x30626352605250989075908370539382936250626032902132109182917263522130321032b8b2a5a285213032b895b6a8b5b375b265
private theorem box12157_2_gram3_checked : box12157_2_gram3.checkToFrom row12157Orientation.signs (fun _ => false) box12157_2_gram2_left = true :=
  Tree.checkToFrom_close_eq box12157_2_gram3_run (by decide +kernel)

private theorem box12157_2_gram4_run : box12157_2_gram2_right.bind (run row12157Orientation.signs 0 0x0) = box12157_2_gram2_right :=
  run_from_zero row12157Orientation.signs 0 box12157_2_gram2_right

private def box12157_2_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12157Orientation.signs box12157_2_gram2_right 0 0 6 11 (43357639848506) false).map Grid.toRows)
private def box12157_2_gram4_left : Option (Grid 12) := box12157_2_gram4_leftRows.map Grid.ofRows
private theorem box12157_2_gram4_left_eq : splitChild? row12157Orientation.signs box12157_2_gram2_right 0 0 6 11 (43357639848506) false = box12157_2_gram4_left := by decide +kernel

private def box12157_2_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12157Orientation.signs box12157_2_gram2_right 0 0 6 11 (43357639848506) true).map Grid.toRows)
private def box12157_2_gram4_right : Option (Grid 12) := box12157_2_gram4_rightRows.map Grid.ofRows
private theorem box12157_2_gram4_right_eq : splitChild? row12157Orientation.signs box12157_2_gram2_right 0 0 6 11 (43357639848506) true = box12157_2_gram4_right := by decide +kernel

private def box12157_2_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12157_2_gram4_left.bind (run row12157Orientation.signs 1 0x64a9))).map Grid.toRows)
private def box12157_2_gram5_run0 : Option (Grid 12) := box12157_2_gram5_run0Rows.map Grid.ofRows
private theorem box12157_2_gram5_run0_eq : (box12157_2_gram4_left.bind (run row12157Orientation.signs 1 0x64a9)) = box12157_2_gram5_run0 := by decide +kernel

private theorem box12157_2_gram5_run : box12157_2_gram4_left.bind (run row12157Orientation.signs 1 0x64a9) = box12157_2_gram5_run0 :=
  box12157_2_gram5_run0_eq

private def box12157_2_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12157Orientation.signs box12157_2_gram5_run0 0 0 5 11 (-139624424475724) false).map Grid.toRows)
private def box12157_2_gram5_left : Option (Grid 12) := box12157_2_gram5_leftRows.map Grid.ofRows
private theorem box12157_2_gram5_left_eq : splitChild? row12157Orientation.signs box12157_2_gram5_run0 0 0 5 11 (-139624424475724) false = box12157_2_gram5_left := by decide +kernel

private def box12157_2_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12157Orientation.signs box12157_2_gram5_run0 0 0 5 11 (-139624424475724) true).map Grid.toRows)
private def box12157_2_gram5_right : Option (Grid 12) := box12157_2_gram5_rightRows.map Grid.ofRows
private theorem box12157_2_gram5_right_eq : splitChild? row12157Orientation.signs box12157_2_gram5_run0 0 0 5 11 (-139624424475724) true = box12157_2_gram5_right := by decide +kernel

private def box12157_2_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12157_2_gram5_left.bind (run row12157Orientation.signs 19 0x638021303210b2a5b1837053506260522130506260525062a2853285508386ba53b8a8b5b375))).map Grid.toRows)
private def box12157_2_gram6_run0 : Option (Grid 12) := box12157_2_gram6_run0Rows.map Grid.ofRows
private theorem box12157_2_gram6_run0_eq : (box12157_2_gram5_left.bind (run row12157Orientation.signs 19 0x638021303210b2a5b1837053506260522130506260525062a2853285508386ba53b8a8b5b375)) = box12157_2_gram6_run0 := by decide +kernel

private theorem box12157_2_gram6_run : box12157_2_gram5_left.bind (run row12157Orientation.signs 19 0x638021303210b2a5b1837053506260522130506260525062a2853285508386ba53b8a8b5b375) = box12157_2_gram6_run0 :=
  box12157_2_gram6_run0_eq

private def box12157_2_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12157Orientation.signs box12157_2_gram6_run0 0 0 6 11 (29555584886196) false).map Grid.toRows)
private def box12157_2_gram6_left : Option (Grid 12) := box12157_2_gram6_leftRows.map Grid.ofRows
private theorem box12157_2_gram6_left_eq : splitChild? row12157Orientation.signs box12157_2_gram6_run0 0 0 6 11 (29555584886196) false = box12157_2_gram6_left := by decide +kernel

private def box12157_2_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12157Orientation.signs box12157_2_gram6_run0 0 0 6 11 (29555584886196) true).map Grid.toRows)
private def box12157_2_gram6_right : Option (Grid 12) := box12157_2_gram6_rightRows.map Grid.ofRows
private theorem box12157_2_gram6_right_eq : splitChild? row12157Orientation.signs box12157_2_gram6_run0 0 0 6 11 (29555584886196) true = box12157_2_gram6_right := by decide +kernel

private def box12157_2_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12157_2_gram6_left.bind (run row12157Orientation.signs 13 0x321021b93298b176b18393b261b2817087b692b6b176b2656130))).map Grid.toRows)
private def box12157_2_gram7_run0 : Option (Grid 12) := box12157_2_gram7_run0Rows.map Grid.ofRows
private theorem box12157_2_gram7_run0_eq : (box12157_2_gram6_left.bind (run row12157Orientation.signs 13 0x321021b93298b176b18393b261b2817087b692b6b176b2656130)) = box12157_2_gram7_run0 := by decide +kernel

private theorem box12157_2_gram7_run : box12157_2_gram6_left.bind (run row12157Orientation.signs 13 0x321021b93298b176b18393b261b2817087b692b6b176b2656130) = box12157_2_gram7_run0 :=
  box12157_2_gram7_run0_eq

def box12157_2_gram7 : Tree 12 := .close 13 0x321021b93298b176b18393b261b2817087b692b6b176b2656130
private theorem box12157_2_gram7_checked : box12157_2_gram7.checkToFrom row12157Orientation.signs (fun _ => false) box12157_2_gram6_left = true :=
  Tree.checkToFrom_close_eq box12157_2_gram7_run (by decide +kernel)

private def box12157_2_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12157_2_gram6_right.bind (run row12157Orientation.signs 12 0x936293526352927172302130321095ba32b8219797b6b265))).map Grid.toRows)
private def box12157_2_gram8_run0 : Option (Grid 12) := box12157_2_gram8_run0Rows.map Grid.ofRows
private theorem box12157_2_gram8_run0_eq : (box12157_2_gram6_right.bind (run row12157Orientation.signs 12 0x936293526352927172302130321095ba32b8219797b6b265)) = box12157_2_gram8_run0 := by decide +kernel

private theorem box12157_2_gram8_run : box12157_2_gram6_right.bind (run row12157Orientation.signs 12 0x936293526352927172302130321095ba32b8219797b6b265) = box12157_2_gram8_run0 :=
  box12157_2_gram8_run0_eq

def box12157_2_gram8 : Tree 12 := .close 12 0x936293526352927172302130321095ba32b8219797b6b265
private theorem box12157_2_gram8_checked : box12157_2_gram8.checkToFrom row12157Orientation.signs (fun _ => false) box12157_2_gram6_right = true :=
  Tree.checkToFrom_close_eq box12157_2_gram8_run (by decide +kernel)

def box12157_2_gram6 : Tree 12 := .split 19 0x638021303210b2a5b1837053506260522130506260525062a2853285508386ba53b8a8b5b375 6 11 (29555584886196) box12157_2_gram7 box12157_2_gram8
private theorem box12157_2_gram6_checked : box12157_2_gram6.checkToFrom row12157Orientation.signs (fun _ => false) box12157_2_gram5_left = true :=
  Tree.checkToFrom_split_eq box12157_2_gram6_run box12157_2_gram6_left_eq box12157_2_gram6_right_eq box12157_2_gram7_checked box12157_2_gram8_checked

private def box12157_2_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12157_2_gram5_right.bind (run row12157Orientation.signs 22 0x324121304210321042b632b6b4a6a68563854285b2658265213053b83298b38686b593b5b29586ba95b6a8b5))).map Grid.toRows)
private def box12157_2_gram9_run0 : Option (Grid 12) := box12157_2_gram9_run0Rows.map Grid.ofRows
private theorem box12157_2_gram9_run0_eq : (box12157_2_gram5_right.bind (run row12157Orientation.signs 22 0x324121304210321042b632b6b4a6a68563854285b2658265213053b83298b38686b593b5b29586ba95b6a8b5)) = box12157_2_gram9_run0 := by decide +kernel

private theorem box12157_2_gram9_run : box12157_2_gram5_right.bind (run row12157Orientation.signs 22 0x324121304210321042b632b6b4a6a68563854285b2658265213053b83298b38686b593b5b29586ba95b6a8b5) = box12157_2_gram9_run0 :=
  box12157_2_gram9_run0_eq

def box12157_2_gram9 : Tree 12 := .close 22 0x324121304210321042b632b6b4a6a68563854285b2658265213053b83298b38686b593b5b29586ba95b6a8b5
private theorem box12157_2_gram9_checked : box12157_2_gram9.checkToFrom row12157Orientation.signs (fun _ => false) box12157_2_gram5_right = true :=
  Tree.checkToFrom_close_eq box12157_2_gram9_run (by decide +kernel)

def box12157_2_gram5 : Tree 12 := .split 1 0x64a9 5 11 (-139624424475724) box12157_2_gram6 box12157_2_gram9
private theorem box12157_2_gram5_checked : box12157_2_gram5.checkToFrom row12157Orientation.signs (fun _ => false) box12157_2_gram4_left = true :=
  Tree.checkToFrom_split_eq box12157_2_gram5_run box12157_2_gram5_left_eq box12157_2_gram5_right_eq box12157_2_gram6_checked box12157_2_gram9_checked

private def box12157_2_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12157_2_gram4_right.bind (run row12157Orientation.signs 7 0x93b293823210219797b6b296b276))).map Grid.toRows)
private def box12157_2_gram10_run0 : Option (Grid 12) := box12157_2_gram10_run0Rows.map Grid.ofRows
private theorem box12157_2_gram10_run0_eq : (box12157_2_gram4_right.bind (run row12157Orientation.signs 7 0x93b293823210219797b6b296b276)) = box12157_2_gram10_run0 := by decide +kernel

private theorem box12157_2_gram10_run : box12157_2_gram4_right.bind (run row12157Orientation.signs 7 0x93b293823210219797b6b296b276) = box12157_2_gram10_run0 :=
  box12157_2_gram10_run0_eq

def box12157_2_gram10 : Tree 12 := .close 7 0x93b293823210219797b6b296b276
private theorem box12157_2_gram10_checked : box12157_2_gram10.checkToFrom row12157Orientation.signs (fun _ => false) box12157_2_gram4_right = true :=
  Tree.checkToFrom_close_eq box12157_2_gram10_run (by decide +kernel)

def box12157_2_gram4 : Tree 12 := .split 0 0x0 6 11 (43357639848506) box12157_2_gram5 box12157_2_gram10
private theorem box12157_2_gram4_checked : box12157_2_gram4.checkToFrom row12157Orientation.signs (fun _ => false) box12157_2_gram2_right = true :=
  Tree.checkToFrom_split_eq box12157_2_gram4_run box12157_2_gram4_left_eq box12157_2_gram4_right_eq box12157_2_gram5_checked box12157_2_gram10_checked

def box12157_2_gram2 : Tree 12 := .split 2 0x729697b6 5 11 (-161381679936920) box12157_2_gram3 box12157_2_gram4
private theorem box12157_2_gram2_checked : box12157_2_gram2.checkToFrom row12157Orientation.signs (fun _ => false) box12157_2_gram1_left = true :=
  Tree.checkToFrom_split_eq box12157_2_gram2_run box12157_2_gram2_left_eq box12157_2_gram2_right_eq box12157_2_gram3_checked box12157_2_gram4_checked

private def box12157_2_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12157_2_gram1_right.bind (run row12157Orientation.signs 11 0x93b2b3929382936263523210219797b6b9a6b296b276))).map Grid.toRows)
private def box12157_2_gram11_run0 : Option (Grid 12) := box12157_2_gram11_run0Rows.map Grid.ofRows
private theorem box12157_2_gram11_run0_eq : (box12157_2_gram1_right.bind (run row12157Orientation.signs 11 0x93b2b3929382936263523210219797b6b9a6b296b276)) = box12157_2_gram11_run0 := by decide +kernel

private theorem box12157_2_gram11_run : box12157_2_gram1_right.bind (run row12157Orientation.signs 11 0x93b2b3929382936263523210219797b6b9a6b296b276) = box12157_2_gram11_run0 :=
  box12157_2_gram11_run0_eq

def box12157_2_gram11 : Tree 12 := .close 11 0x93b2b3929382936263523210219797b6b9a6b296b276
private theorem box12157_2_gram11_checked : box12157_2_gram11.checkToFrom row12157Orientation.signs (fun _ => false) box12157_2_gram1_right = true :=
  Tree.checkToFrom_close_eq box12157_2_gram11_run (by decide +kernel)

def box12157_2_gram1 : Tree 12 := .split 4 0xb6a9a9b67296b6a9 6 11 (70961749773126) box12157_2_gram2 box12157_2_gram11
private theorem box12157_2_gram1_checked : box12157_2_gram1.checkToFrom row12157Orientation.signs (fun _ => false) box12157_2_gram0_left = true :=
  Tree.checkToFrom_split_eq box12157_2_gram1_run box12157_2_gram1_left_eq box12157_2_gram1_right_eq box12157_2_gram2_checked box12157_2_gram11_checked

private def box12157_2_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12157_2_gram0_right.bind (run row12157Orientation.signs 16 0x21939382918291729362635221303210329893b5213095bab5a995b8329893b5))).map Grid.toRows)
private def box12157_2_gram12_run0 : Option (Grid 12) := box12157_2_gram12_run0Rows.map Grid.ofRows
private theorem box12157_2_gram12_run0_eq : (box12157_2_gram0_right.bind (run row12157Orientation.signs 16 0x21939382918291729362635221303210329893b5213095bab5a995b8329893b5)) = box12157_2_gram12_run0 := by decide +kernel

private theorem box12157_2_gram12_run : box12157_2_gram0_right.bind (run row12157Orientation.signs 16 0x21939382918291729362635221303210329893b5213095bab5a995b8329893b5) = box12157_2_gram12_run0 :=
  box12157_2_gram12_run0_eq

def box12157_2_gram12 : Tree 12 := .close 16 0x21939382918291729362635221303210329893b5213095bab5a995b8329893b5
private theorem box12157_2_gram12_checked : box12157_2_gram12.checkToFrom row12157Orientation.signs (fun _ => false) box12157_2_gram0_right = true :=
  Tree.checkToFrom_close_eq box12157_2_gram12_run (by decide +kernel)

def box12157_2_gram0 : Tree 12 := .split 13 0x605232109576a964506260522130321097b6b296403121303210 5 11 (-117867169014528) box12157_2_gram1 box12157_2_gram12
private theorem box12157_2_gram0_checked : box12157_2_gram0.checkToFrom row12157Orientation.signs (fun _ => false) box12157_2_start = true :=
  Tree.checkToFrom_split_eq box12157_2_gram0_run box12157_2_gram0_left_eq box12157_2_gram0_right_eq box12157_2_gram1_checked box12157_2_gram12_checked

def box12157_2 : CoherenceTree 12 := .box box12157_2_gram0

theorem box12157_2_checked : box12157_2.withAngles row12157Pattern row12157Orientation.signs row12157Cuts
    (fun _ _ => false) (204526754952379, 204896190859312) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12157Pattern) (s := row12157Orientation.signs) (cuts := row12157Cuts)
    (finish := (fun _ _ => false)) (b := (204526754952379, 204896190859312)) (t := box12157_2_gram0)
    box12157_2_start_eq box12157_2_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
