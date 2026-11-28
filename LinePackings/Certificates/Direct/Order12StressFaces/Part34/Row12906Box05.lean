module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part34.Row12906Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part34.Row12906Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12906 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box12906_5_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12906Pattern row12906Cuts (205635062673177, 206004498580110)))).map Grid.toRows)
private def box12906_5_start : Option (Grid 12) := box12906_5_startRows.map Grid.ofRows
private theorem box12906_5_start_eq : (some (angleStart row12906Pattern row12906Cuts (205635062673177, 206004498580110))) = box12906_5_start := by decide +kernel

private def box12906_5_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12906_5_start.bind (run row12906Orientation.signs 7 0x2130321021303210213061a4a564))).map Grid.toRows)
private def box12906_5_gram0_run0 : Option (Grid 12) := box12906_5_gram0_run0Rows.map Grid.ofRows
private theorem box12906_5_gram0_run0_eq : (box12906_5_start.bind (run row12906Orientation.signs 7 0x2130321021303210213061a4a564)) = box12906_5_gram0_run0 := by decide +kernel

private theorem box12906_5_gram0_run : box12906_5_start.bind (run row12906Orientation.signs 7 0x2130321021303210213061a4a564) = box12906_5_gram0_run0 :=
  box12906_5_gram0_run0_eq

private def box12906_5_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12906Orientation.signs box12906_5_gram0_run0 0 0 0 6 (112494026408898) false).map Grid.toRows)
private def box12906_5_gram0_left : Option (Grid 12) := box12906_5_gram0_leftRows.map Grid.ofRows
private theorem box12906_5_gram0_left_eq : splitChild? row12906Orientation.signs box12906_5_gram0_run0 0 0 0 6 (112494026408898) false = box12906_5_gram0_left := by decide +kernel

private def box12906_5_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12906Orientation.signs box12906_5_gram0_run0 0 0 0 6 (112494026408898) true).map Grid.toRows)
private def box12906_5_gram0_right : Option (Grid 12) := box12906_5_gram0_rightRows.map Grid.ofRows
private theorem box12906_5_gram0_right_eq : splitChild? row12906Orientation.signs box12906_5_gram0_run0 0 0 0 6 (112494026408898) true = box12906_5_gram0_right := by decide +kernel

private def box12906_5_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12906_5_gram0_left.bind (run row12906Orientation.signs 1 0x6120))).map Grid.toRows)
private def box12906_5_gram1_run0 : Option (Grid 12) := box12906_5_gram1_run0Rows.map Grid.ofRows
private theorem box12906_5_gram1_run0_eq : (box12906_5_gram0_left.bind (run row12906Orientation.signs 1 0x6120)) = box12906_5_gram1_run0 := by decide +kernel

private theorem box12906_5_gram1_run : box12906_5_gram0_left.bind (run row12906Orientation.signs 1 0x6120) = box12906_5_gram1_run0 :=
  box12906_5_gram1_run0_eq

private def box12906_5_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12906Orientation.signs box12906_5_gram1_run0 0 0 0 4 (92259761052504) false).map Grid.toRows)
private def box12906_5_gram1_left : Option (Grid 12) := box12906_5_gram1_leftRows.map Grid.ofRows
private theorem box12906_5_gram1_left_eq : splitChild? row12906Orientation.signs box12906_5_gram1_run0 0 0 0 4 (92259761052504) false = box12906_5_gram1_left := by decide +kernel

private def box12906_5_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12906Orientation.signs box12906_5_gram1_run0 0 0 0 4 (92259761052504) true).map Grid.toRows)
private def box12906_5_gram1_right : Option (Grid 12) := box12906_5_gram1_rightRows.map Grid.ofRows
private theorem box12906_5_gram1_right_eq : splitChild? row12906Orientation.signs box12906_5_gram1_run0 0 0 0 4 (92259761052504) true = box12906_5_gram1_right := by decide +kernel

private def box12906_5_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12906_5_gram1_left.bind (run row12906Orientation.signs 11 0x61306320631063846084846086408496608484a68640))).map Grid.toRows)
private def box12906_5_gram2_run0 : Option (Grid 12) := box12906_5_gram2_run0Rows.map Grid.ofRows
private theorem box12906_5_gram2_run0_eq : (box12906_5_gram1_left.bind (run row12906Orientation.signs 11 0x61306320631063846084846086408496608484a68640)) = box12906_5_gram2_run0 := by decide +kernel

private theorem box12906_5_gram2_run : box12906_5_gram1_left.bind (run row12906Orientation.signs 11 0x61306320631063846084846086408496608484a68640) = box12906_5_gram2_run0 :=
  box12906_5_gram2_run0_eq

def box12906_5_gram2 : Tree 12 := .close 11 0x61306320631063846084846086408496608484a68640
private theorem box12906_5_gram2_checked : box12906_5_gram2.checkToFrom row12906Orientation.signs (fun _ => false) box12906_5_gram1_left = true :=
  Tree.checkToFrom_close_eq box12906_5_gram2_run (by decide +kernel)

private def box12906_5_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12906_5_gram1_right.bind (run row12906Orientation.signs 4 0x4061604140314310))).map Grid.toRows)
private def box12906_5_gram3_run0 : Option (Grid 12) := box12906_5_gram3_run0Rows.map Grid.ofRows
private theorem box12906_5_gram3_run0_eq : (box12906_5_gram1_right.bind (run row12906Orientation.signs 4 0x4061604140314310)) = box12906_5_gram3_run0 := by decide +kernel

private theorem box12906_5_gram3_run : box12906_5_gram1_right.bind (run row12906Orientation.signs 4 0x4061604140314310) = box12906_5_gram3_run0 :=
  box12906_5_gram3_run0_eq

def box12906_5_gram3 : Tree 12 := .close 4 0x4061604140314310
private theorem box12906_5_gram3_checked : box12906_5_gram3.checkToFrom row12906Orientation.signs (fun _ => false) box12906_5_gram1_right = true :=
  Tree.checkToFrom_close_eq box12906_5_gram3_run (by decide +kernel)

def box12906_5_gram1 : Tree 12 := .split 1 0x6120 0 4 (92259761052504) box12906_5_gram2 box12906_5_gram3
private theorem box12906_5_gram1_checked : box12906_5_gram1.checkToFrom row12906Orientation.signs (fun _ => false) box12906_5_gram0_left = true :=
  Tree.checkToFrom_split_eq box12906_5_gram1_run box12906_5_gram1_left_eq box12906_5_gram1_right_eq box12906_5_gram2_checked box12906_5_gram3_checked

private def box12906_5_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12906_5_gram0_right.bind (run row12906Orientation.signs 1 0x6320))).map Grid.toRows)
private def box12906_5_gram4_run0 : Option (Grid 12) := box12906_5_gram4_run0Rows.map Grid.ofRows
private theorem box12906_5_gram4_run0_eq : (box12906_5_gram0_right.bind (run row12906Orientation.signs 1 0x6320)) = box12906_5_gram4_run0 := by decide +kernel

private theorem box12906_5_gram4_run : box12906_5_gram0_right.bind (run row12906Orientation.signs 1 0x6320) = box12906_5_gram4_run0 :=
  box12906_5_gram4_run0_eq

private def box12906_5_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12906Orientation.signs box12906_5_gram4_run0 0 0 0 4 (96776882242099) false).map Grid.toRows)
private def box12906_5_gram4_left : Option (Grid 12) := box12906_5_gram4_leftRows.map Grid.ofRows
private theorem box12906_5_gram4_left_eq : splitChild? row12906Orientation.signs box12906_5_gram4_run0 0 0 0 4 (96776882242099) false = box12906_5_gram4_left := by decide +kernel

private def box12906_5_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12906Orientation.signs box12906_5_gram4_run0 0 0 0 4 (96776882242099) true).map Grid.toRows)
private def box12906_5_gram4_right : Option (Grid 12) := box12906_5_gram4_rightRows.map Grid.ofRows
private theorem box12906_5_gram4_right_eq : splitChild? row12906Orientation.signs box12906_5_gram4_run0 0 0 0 4 (96776882242099) true = box12906_5_gram4_right := by decide +kernel

private theorem box12906_5_gram5_run : box12906_5_gram4_left.bind (run row12906Orientation.signs 0 0x0) = box12906_5_gram4_left :=
  run_from_zero row12906Orientation.signs 0 box12906_5_gram4_left

private def box12906_5_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12906Orientation.signs box12906_5_gram4_left 0 0 0 6 (159249262494504) false).map Grid.toRows)
private def box12906_5_gram5_left : Option (Grid 12) := box12906_5_gram5_leftRows.map Grid.ofRows
private theorem box12906_5_gram5_left_eq : splitChild? row12906Orientation.signs box12906_5_gram4_left 0 0 0 6 (159249262494504) false = box12906_5_gram5_left := by decide +kernel

private def box12906_5_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12906Orientation.signs box12906_5_gram4_left 0 0 0 6 (159249262494504) true).map Grid.toRows)
private def box12906_5_gram5_right : Option (Grid 12) := box12906_5_gram5_rightRows.map Grid.ofRows
private theorem box12906_5_gram5_right_eq : splitChild? row12906Orientation.signs box12906_5_gram4_left 0 0 0 6 (159249262494504) true = box12906_5_gram5_right := by decide +kernel

private def box12906_5_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12906_5_gram5_left.bind (run row12906Orientation.signs 2 0x63808640))).map Grid.toRows)
private def box12906_5_gram6_run0 : Option (Grid 12) := box12906_5_gram6_run0Rows.map Grid.ofRows
private theorem box12906_5_gram6_run0_eq : (box12906_5_gram5_left.bind (run row12906Orientation.signs 2 0x63808640)) = box12906_5_gram6_run0 := by decide +kernel

private theorem box12906_5_gram6_run : box12906_5_gram5_left.bind (run row12906Orientation.signs 2 0x63808640) = box12906_5_gram6_run0 :=
  box12906_5_gram6_run0_eq

private def box12906_5_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12906Orientation.signs box12906_5_gram6_run0 0 0 0 4 (57880218239892) false).map Grid.toRows)
private def box12906_5_gram6_left : Option (Grid 12) := box12906_5_gram6_leftRows.map Grid.ofRows
private theorem box12906_5_gram6_left_eq : splitChild? row12906Orientation.signs box12906_5_gram6_run0 0 0 0 4 (57880218239892) false = box12906_5_gram6_left := by decide +kernel

private def box12906_5_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12906Orientation.signs box12906_5_gram6_run0 0 0 0 4 (57880218239892) true).map Grid.toRows)
private def box12906_5_gram6_right : Option (Grid 12) := box12906_5_gram6_rightRows.map Grid.ofRows
private theorem box12906_5_gram6_right_eq : splitChild? row12906Orientation.signs box12906_5_gram6_run0 0 0 0 4 (57880218239892) true = box12906_5_gram6_right := by decide +kernel

private def box12906_5_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12906_5_gram6_left.bind (run row12906Orientation.signs 6 0x432042636340324043204210))).map Grid.toRows)
private def box12906_5_gram7_run0 : Option (Grid 12) := box12906_5_gram7_run0Rows.map Grid.ofRows
private theorem box12906_5_gram7_run0_eq : (box12906_5_gram6_left.bind (run row12906Orientation.signs 6 0x432042636340324043204210)) = box12906_5_gram7_run0 := by decide +kernel

private theorem box12906_5_gram7_run : box12906_5_gram6_left.bind (run row12906Orientation.signs 6 0x432042636340324043204210) = box12906_5_gram7_run0 :=
  box12906_5_gram7_run0_eq

def box12906_5_gram7 : Tree 12 := .close 6 0x432042636340324043204210
private theorem box12906_5_gram7_checked : box12906_5_gram7.checkToFrom row12906Orientation.signs (fun _ => false) box12906_5_gram6_left = true :=
  Tree.checkToFrom_close_eq box12906_5_gram7_run (by decide +kernel)

private def box12906_5_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12906_5_gram6_right.bind (run row12906Orientation.signs 22 0x6043603243613261406160316321634021402130612032104263603232402140213042636340324043104210))).map Grid.toRows)
private def box12906_5_gram8_run0 : Option (Grid 12) := box12906_5_gram8_run0Rows.map Grid.ofRows
private theorem box12906_5_gram8_run0_eq : (box12906_5_gram6_right.bind (run row12906Orientation.signs 22 0x6043603243613261406160316321634021402130612032104263603232402140213042636340324043104210)) = box12906_5_gram8_run0 := by decide +kernel

private theorem box12906_5_gram8_run : box12906_5_gram6_right.bind (run row12906Orientation.signs 22 0x6043603243613261406160316321634021402130612032104263603232402140213042636340324043104210) = box12906_5_gram8_run0 :=
  box12906_5_gram8_run0_eq

def box12906_5_gram8 : Tree 12 := .close 22 0x6043603243613261406160316321634021402130612032104263603232402140213042636340324043104210
private theorem box12906_5_gram8_checked : box12906_5_gram8.checkToFrom row12906Orientation.signs (fun _ => false) box12906_5_gram6_right = true :=
  Tree.checkToFrom_close_eq box12906_5_gram8_run (by decide +kernel)

def box12906_5_gram6 : Tree 12 := .split 2 0x63808640 0 4 (57880218239892) box12906_5_gram7 box12906_5_gram8
private theorem box12906_5_gram6_checked : box12906_5_gram6.checkToFrom row12906Orientation.signs (fun _ => false) box12906_5_gram5_left = true :=
  Tree.checkToFrom_split_eq box12906_5_gram6_run box12906_5_gram6_left_eq box12906_5_gram6_right_eq box12906_5_gram7_checked box12906_5_gram8_checked

private def box12906_5_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12906_5_gram5_right.bind (run row12906Orientation.signs 1 0x6320))).map Grid.toRows)
private def box12906_5_gram9_run0 : Option (Grid 12) := box12906_5_gram9_run0Rows.map Grid.ofRows
private theorem box12906_5_gram9_run0_eq : (box12906_5_gram5_right.bind (run row12906Orientation.signs 1 0x6320)) = box12906_5_gram9_run0 := by decide +kernel

private theorem box12906_5_gram9_run : box12906_5_gram5_right.bind (run row12906Orientation.signs 1 0x6320) = box12906_5_gram9_run0 :=
  box12906_5_gram9_run0_eq

private def box12906_5_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12906Orientation.signs box12906_5_gram9_run0 0 0 0 4 (57880218239892) false).map Grid.toRows)
private def box12906_5_gram9_left : Option (Grid 12) := box12906_5_gram9_leftRows.map Grid.ofRows
private theorem box12906_5_gram9_left_eq : splitChild? row12906Orientation.signs box12906_5_gram9_run0 0 0 0 4 (57880218239892) false = box12906_5_gram9_left := by decide +kernel

private def box12906_5_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12906Orientation.signs box12906_5_gram9_run0 0 0 0 4 (57880218239892) true).map Grid.toRows)
private def box12906_5_gram9_right : Option (Grid 12) := box12906_5_gram9_rightRows.map Grid.ofRows
private theorem box12906_5_gram9_right_eq : splitChild? row12906Orientation.signs box12906_5_gram9_run0 0 0 0 4 (57880218239892) true = box12906_5_gram9_right := by decide +kernel

private def box12906_5_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12906_5_gram9_left.bind (run row12906Orientation.signs 8 0x42104263634021303210639421404320))).map Grid.toRows)
private def box12906_5_gram10_run0 : Option (Grid 12) := box12906_5_gram10_run0Rows.map Grid.ofRows
private theorem box12906_5_gram10_run0_eq : (box12906_5_gram9_left.bind (run row12906Orientation.signs 8 0x42104263634021303210639421404320)) = box12906_5_gram10_run0 := by decide +kernel

private theorem box12906_5_gram10_run : box12906_5_gram9_left.bind (run row12906Orientation.signs 8 0x42104263634021303210639421404320) = box12906_5_gram10_run0 :=
  box12906_5_gram10_run0_eq

def box12906_5_gram10 : Tree 12 := .close 8 0x42104263634021303210639421404320
private theorem box12906_5_gram10_checked : box12906_5_gram10.checkToFrom row12906Orientation.signs (fun _ => false) box12906_5_gram9_left = true :=
  Tree.checkToFrom_close_eq box12906_5_gram10_run (by decide +kernel)

private def box12906_5_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12906_5_gram9_right.bind (run row12906Orientation.signs 32 0x9164514276a14210613221303210516421303210619421305320321091a6659250426132214021306120321042633240214042104263634021306394324043104210))).map Grid.toRows)
private def box12906_5_gram11_run0 : Option (Grid 12) := box12906_5_gram11_run0Rows.map Grid.ofRows
private theorem box12906_5_gram11_run0_eq : (box12906_5_gram9_right.bind (run row12906Orientation.signs 32 0x9164514276a14210613221303210516421303210619421305320321091a6659250426132214021306120321042633240214042104263634021306394324043104210)) = box12906_5_gram11_run0 := by decide +kernel

private def box12906_5_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12906_5_gram11_run0.bind (run row12906Orientation.signs 1 0x9164))).map Grid.toRows)
private def box12906_5_gram11_run32 : Option (Grid 12) := box12906_5_gram11_run32Rows.map Grid.ofRows
private theorem box12906_5_gram11_run32_eq : (box12906_5_gram11_run0.bind (run row12906Orientation.signs 1 0x9164)) = box12906_5_gram11_run32 := by decide +kernel

private theorem box12906_5_gram11_run : box12906_5_gram9_right.bind (run row12906Orientation.signs 33 0x9164514276a14210613221303210516421303210619421305320321091a6659250426132214021306120321042633240214042104263634021306394324043104210) = box12906_5_gram11_run32 :=
  run_from_eq row12906Orientation.signs 32 1 0x9164514276a14210613221303210516421303210619421305320321091a6659250426132214021306120321042633240214042104263634021306394324043104210 box12906_5_gram11_run0_eq (box12906_5_gram11_run32_eq)

private def box12906_5_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12906Orientation.signs box12906_5_gram11_run32 0 0 0 6 (182626880537307) false).map Grid.toRows)
private def box12906_5_gram11_left : Option (Grid 12) := box12906_5_gram11_leftRows.map Grid.ofRows
private theorem box12906_5_gram11_left_eq : splitChild? row12906Orientation.signs box12906_5_gram11_run32 0 0 0 6 (182626880537307) false = box12906_5_gram11_left := by decide +kernel

private def box12906_5_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12906Orientation.signs box12906_5_gram11_run32 0 0 0 6 (182626880537307) true).map Grid.toRows)
private def box12906_5_gram11_right : Option (Grid 12) := box12906_5_gram11_rightRows.map Grid.ofRows
private theorem box12906_5_gram11_right_eq : splitChild? row12906Orientation.signs box12906_5_gram11_run32 0 0 0 6 (182626880537307) true = box12906_5_gram11_right := by decide +kernel

private def box12906_5_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12906_5_gram11_left.bind (run row12906Orientation.signs 25 0x7152514272a1a261214021303210519772957564926472547463426371632163613276a17561436165216340213061203210))).map Grid.toRows)
private def box12906_5_gram12_run0 : Option (Grid 12) := box12906_5_gram12_run0Rows.map Grid.ofRows
private theorem box12906_5_gram12_run0_eq : (box12906_5_gram11_left.bind (run row12906Orientation.signs 25 0x7152514272a1a261214021303210519772957564926472547463426371632163613276a17561436165216340213061203210)) = box12906_5_gram12_run0 := by decide +kernel

private theorem box12906_5_gram12_run : box12906_5_gram11_left.bind (run row12906Orientation.signs 25 0x7152514272a1a261214021303210519772957564926472547463426371632163613276a17561436165216340213061203210) = box12906_5_gram12_run0 :=
  box12906_5_gram12_run0_eq

def box12906_5_gram12 : Tree 12 := .close 25 0x7152514272a1a261214021303210519772957564926472547463426371632163613276a17561436165216340213061203210
private theorem box12906_5_gram12_checked : box12906_5_gram12.checkToFrom row12906Orientation.signs (fun _ => false) box12906_5_gram11_left = true :=
  Tree.checkToFrom_close_eq box12906_5_gram12_run (by decide +kernel)

private def box12906_5_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12906_5_gram11_right.bind (run row12906Orientation.signs 32 0x4052503153a751a775a4a56451646532746132105397a59695646532613253a7a596534265322130321053b7534275902140b3a8a3649364906442637063504290416320))).map Grid.toRows)
private def box12906_5_gram13_run0 : Option (Grid 12) := box12906_5_gram13_run0Rows.map Grid.ofRows
private theorem box12906_5_gram13_run0_eq : (box12906_5_gram11_right.bind (run row12906Orientation.signs 32 0x4052503153a751a775a4a56451646532746132105397a59695646532613253a7a596534265322130321053b7534275902140b3a8a3649364906442637063504290416320)) = box12906_5_gram13_run0 := by decide +kernel

private def box12906_5_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12906_5_gram13_run0.bind (run row12906Orientation.signs 2 0x40525031))).map Grid.toRows)
private def box12906_5_gram13_run32 : Option (Grid 12) := box12906_5_gram13_run32Rows.map Grid.ofRows
private theorem box12906_5_gram13_run32_eq : (box12906_5_gram13_run0.bind (run row12906Orientation.signs 2 0x40525031)) = box12906_5_gram13_run32 := by decide +kernel

private theorem box12906_5_gram13_run : box12906_5_gram11_right.bind (run row12906Orientation.signs 34 0x4052503153a751a775a4a56451646532746132105397a59695646532613253a7a596534265322130321053b7534275902140b3a8a3649364906442637063504290416320) = box12906_5_gram13_run32 :=
  run_from_eq row12906Orientation.signs 32 2 0x4052503153a751a775a4a56451646532746132105397a59695646532613253a7a596534265322130321053b7534275902140b3a8a3649364906442637063504290416320 box12906_5_gram13_run0_eq (box12906_5_gram13_run32_eq)

def box12906_5_gram13 : Tree 12 := .close 34 0x4052503153a751a775a4a56451646532746132105397a59695646532613253a7a596534265322130321053b7534275902140b3a8a3649364906442637063504290416320
private theorem box12906_5_gram13_checked : box12906_5_gram13.checkToFrom row12906Orientation.signs (fun _ => false) box12906_5_gram11_right = true :=
  Tree.checkToFrom_close_eq box12906_5_gram13_run (by decide +kernel)

def box12906_5_gram11 : Tree 12 := .split 33 0x9164514276a14210613221303210516421303210619421305320321091a6659250426132214021306120321042633240214042104263634021306394324043104210 0 6 (182626880537307) box12906_5_gram12 box12906_5_gram13
private theorem box12906_5_gram11_checked : box12906_5_gram11.checkToFrom row12906Orientation.signs (fun _ => false) box12906_5_gram9_right = true :=
  Tree.checkToFrom_split_eq box12906_5_gram11_run box12906_5_gram11_left_eq box12906_5_gram11_right_eq box12906_5_gram12_checked box12906_5_gram13_checked

def box12906_5_gram9 : Tree 12 := .split 1 0x6320 0 4 (57880218239892) box12906_5_gram10 box12906_5_gram11
private theorem box12906_5_gram9_checked : box12906_5_gram9.checkToFrom row12906Orientation.signs (fun _ => false) box12906_5_gram5_right = true :=
  Tree.checkToFrom_split_eq box12906_5_gram9_run box12906_5_gram9_left_eq box12906_5_gram9_right_eq box12906_5_gram10_checked box12906_5_gram11_checked

def box12906_5_gram5 : Tree 12 := .split 0 0x0 0 6 (159249262494504) box12906_5_gram6 box12906_5_gram9
private theorem box12906_5_gram5_checked : box12906_5_gram5.checkToFrom row12906Orientation.signs (fun _ => false) box12906_5_gram4_left = true :=
  Tree.checkToFrom_split_eq box12906_5_gram5_run box12906_5_gram5_left_eq box12906_5_gram5_right_eq box12906_5_gram6_checked box12906_5_gram9_checked

private def box12906_5_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12906_5_gram4_right.bind (run row12906Orientation.signs 1 0x3041))).map Grid.toRows)
private def box12906_5_gram14_run0 : Option (Grid 12) := box12906_5_gram14_run0Rows.map Grid.ofRows
private theorem box12906_5_gram14_run0_eq : (box12906_5_gram4_right.bind (run row12906Orientation.signs 1 0x3041)) = box12906_5_gram14_run0 := by decide +kernel

private theorem box12906_5_gram14_run : box12906_5_gram4_right.bind (run row12906Orientation.signs 1 0x3041) = box12906_5_gram14_run0 :=
  box12906_5_gram14_run0_eq

def box12906_5_gram14 : Tree 12 := .close 1 0x3041
private theorem box12906_5_gram14_checked : box12906_5_gram14.checkToFrom row12906Orientation.signs (fun _ => false) box12906_5_gram4_right = true :=
  Tree.checkToFrom_close_eq box12906_5_gram14_run (by decide +kernel)

def box12906_5_gram4 : Tree 12 := .split 1 0x6320 0 4 (96776882242099) box12906_5_gram5 box12906_5_gram14
private theorem box12906_5_gram4_checked : box12906_5_gram4.checkToFrom row12906Orientation.signs (fun _ => false) box12906_5_gram0_right = true :=
  Tree.checkToFrom_split_eq box12906_5_gram4_run box12906_5_gram4_left_eq box12906_5_gram4_right_eq box12906_5_gram5_checked box12906_5_gram14_checked

def box12906_5_gram0 : Tree 12 := .split 7 0x2130321021303210213061a4a564 0 6 (112494026408898) box12906_5_gram1 box12906_5_gram4
private theorem box12906_5_gram0_checked : box12906_5_gram0.checkToFrom row12906Orientation.signs (fun _ => false) box12906_5_start = true :=
  Tree.checkToFrom_split_eq box12906_5_gram0_run box12906_5_gram0_left_eq box12906_5_gram0_right_eq box12906_5_gram1_checked box12906_5_gram4_checked

def box12906_5 : CoherenceTree 12 := .box box12906_5_gram0

theorem box12906_5_checked : box12906_5.withAngles row12906Pattern row12906Orientation.signs row12906Cuts
    (fun _ _ => false) (205635062673177, 206004498580110) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12906Pattern) (s := row12906Orientation.signs) (cuts := row12906Cuts)
    (finish := (fun _ _ => false)) (b := (205635062673177, 206004498580110)) (t := box12906_5_gram0)
    box12906_5_start_eq box12906_5_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
