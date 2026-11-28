module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12157Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12157Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12157 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box12157_1_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12157Pattern row12157Cuts (204157319045446, 204526754952379)))).map Grid.toRows)
private def box12157_1_start : Option (Grid 12) := box12157_1_startRows.map Grid.ofRows
private theorem box12157_1_start_eq : (some (angleStart row12157Pattern row12157Cuts (204157319045446, 204526754952379))) = box12157_1_start := by decide +kernel

private def box12157_1_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12157_1_start.bind (run row12157Orientation.signs 16 0x6052321050626052213032105062605221303210b697b296a375506240312130))).map Grid.toRows)
private def box12157_1_gram0_run0 : Option (Grid 12) := box12157_1_gram0_run0Rows.map Grid.ofRows
private theorem box12157_1_gram0_run0_eq : (box12157_1_start.bind (run row12157Orientation.signs 16 0x6052321050626052213032105062605221303210b697b296a375506240312130)) = box12157_1_gram0_run0 := by decide +kernel

private theorem box12157_1_gram0_run : box12157_1_start.bind (run row12157Orientation.signs 16 0x6052321050626052213032105062605221303210b697b296a375506240312130) = box12157_1_gram0_run0 :=
  box12157_1_gram0_run0_eq

private def box12157_1_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12157Orientation.signs box12157_1_gram0_run0 0 0 5 11 (-116416825135375) false).map Grid.toRows)
private def box12157_1_gram0_left : Option (Grid 12) := box12157_1_gram0_leftRows.map Grid.ofRows
private theorem box12157_1_gram0_left_eq : splitChild? row12157Orientation.signs box12157_1_gram0_run0 0 0 5 11 (-116416825135375) false = box12157_1_gram0_left := by decide +kernel

private def box12157_1_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12157Orientation.signs box12157_1_gram0_run0 0 0 5 11 (-116416825135375) true).map Grid.toRows)
private def box12157_1_gram0_right : Option (Grid 12) := box12157_1_gram0_rightRows.map Grid.ofRows
private theorem box12157_1_gram0_right_eq : splitChild? row12157Orientation.signs box12157_1_gram0_run0 0 0 5 11 (-116416825135375) true = box12157_1_gram0_right := by decide +kernel

private def box12157_1_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12157_1_gram0_left.bind (run row12157Orientation.signs 10 0xb6a9a9b6b6a9a9b67296b6a9a9b697b6b6a9a9b6))).map Grid.toRows)
private def box12157_1_gram1_run0 : Option (Grid 12) := box12157_1_gram1_run0Rows.map Grid.ofRows
private theorem box12157_1_gram1_run0_eq : (box12157_1_gram0_left.bind (run row12157Orientation.signs 10 0xb6a9a9b6b6a9a9b67296b6a9a9b697b6b6a9a9b6)) = box12157_1_gram1_run0 := by decide +kernel

private theorem box12157_1_gram1_run : box12157_1_gram0_left.bind (run row12157Orientation.signs 10 0xb6a9a9b6b6a9a9b67296b6a9a9b697b6b6a9a9b6) = box12157_1_gram1_run0 :=
  box12157_1_gram1_run0_eq

private def box12157_1_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12157Orientation.signs box12157_1_gram1_run0 0 0 6 11 (75155463077078) false).map Grid.toRows)
private def box12157_1_gram1_left : Option (Grid 12) := box12157_1_gram1_leftRows.map Grid.ofRows
private theorem box12157_1_gram1_left_eq : splitChild? row12157Orientation.signs box12157_1_gram1_run0 0 0 6 11 (75155463077078) false = box12157_1_gram1_left := by decide +kernel

private def box12157_1_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12157Orientation.signs box12157_1_gram1_run0 0 0 6 11 (75155463077078) true).map Grid.toRows)
private def box12157_1_gram1_right : Option (Grid 12) := box12157_1_gram1_rightRows.map Grid.ofRows
private theorem box12157_1_gram1_right_eq : splitChild? row12157Orientation.signs box12157_1_gram1_run0 0 0 6 11 (75155463077078) true = box12157_1_gram1_right := by decide +kernel

private theorem box12157_1_gram2_run : box12157_1_gram1_left.bind (run row12157Orientation.signs 0 0x0) = box12157_1_gram1_left :=
  run_from_zero row12157Orientation.signs 0 box12157_1_gram1_left

private def box12157_1_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12157Orientation.signs box12157_1_gram1_left 0 0 5 11 (-160471790043877) false).map Grid.toRows)
private def box12157_1_gram2_left : Option (Grid 12) := box12157_1_gram2_leftRows.map Grid.ofRows
private theorem box12157_1_gram2_left_eq : splitChild? row12157Orientation.signs box12157_1_gram1_left 0 0 5 11 (-160471790043877) false = box12157_1_gram2_left := by decide +kernel

private def box12157_1_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12157Orientation.signs box12157_1_gram1_left 0 0 5 11 (-160471790043877) true).map Grid.toRows)
private def box12157_1_gram2_right : Option (Grid 12) := box12157_1_gram2_rightRows.map Grid.ofRows
private theorem box12157_1_gram2_right_eq : splitChild? row12157Orientation.signs box12157_1_gram1_left 0 0 5 11 (-160471790043877) true = box12157_1_gram2_right := by decide +kernel

private def box12157_1_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12157_1_gram2_left.bind (run row12157Orientation.signs 32 0x503232505320321032b850989075b2939083705393829362506260329021213032109182917263522130321032b8b2a5a285b265213032b897b695b6a8b5b6a5b375b265))).map Grid.toRows)
private def box12157_1_gram3_run0 : Option (Grid 12) := box12157_1_gram3_run0Rows.map Grid.ofRows
private theorem box12157_1_gram3_run0_eq : (box12157_1_gram2_left.bind (run row12157Orientation.signs 32 0x503232505320321032b850989075b2939083705393829362506260329021213032109182917263522130321032b8b2a5a285b265213032b897b695b6a8b5b6a5b375b265)) = box12157_1_gram3_run0 := by decide +kernel

private def box12157_1_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12157_1_gram3_run0.bind (run row12157Orientation.signs 2 0x50323250))).map Grid.toRows)
private def box12157_1_gram3_run32 : Option (Grid 12) := box12157_1_gram3_run32Rows.map Grid.ofRows
private theorem box12157_1_gram3_run32_eq : (box12157_1_gram3_run0.bind (run row12157Orientation.signs 2 0x50323250)) = box12157_1_gram3_run32 := by decide +kernel

private theorem box12157_1_gram3_run : box12157_1_gram2_left.bind (run row12157Orientation.signs 34 0x503232505320321032b850989075b2939083705393829362506260329021213032109182917263522130321032b8b2a5a285b265213032b897b695b6a8b5b6a5b375b265) = box12157_1_gram3_run32 :=
  run_from_eq row12157Orientation.signs 32 2 0x503232505320321032b850989075b2939083705393829362506260329021213032109182917263522130321032b8b2a5a285b265213032b897b695b6a8b5b6a5b375b265 box12157_1_gram3_run0_eq (box12157_1_gram3_run32_eq)

def box12157_1_gram3 : Tree 12 := .close 34 0x503232505320321032b850989075b2939083705393829362506260329021213032109182917263522130321032b8b2a5a285b265213032b897b695b6a8b5b6a5b375b265
private theorem box12157_1_gram3_checked : box12157_1_gram3.checkToFrom row12157Orientation.signs (fun _ => false) box12157_1_gram2_left = true :=
  Tree.checkToFrom_close_eq box12157_1_gram3_run (by decide +kernel)

private theorem box12157_1_gram4_run : box12157_1_gram2_right.bind (run row12157Orientation.signs 0 0x0) = box12157_1_gram2_right :=
  run_from_zero row12157Orientation.signs 0 box12157_1_gram2_right

private def box12157_1_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12157Orientation.signs box12157_1_gram2_right 0 0 6 11 (44918098653359) false).map Grid.toRows)
private def box12157_1_gram4_left : Option (Grid 12) := box12157_1_gram4_leftRows.map Grid.ofRows
private theorem box12157_1_gram4_left_eq : splitChild? row12157Orientation.signs box12157_1_gram2_right 0 0 6 11 (44918098653359) false = box12157_1_gram4_left := by decide +kernel

private def box12157_1_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12157Orientation.signs box12157_1_gram2_right 0 0 6 11 (44918098653359) true).map Grid.toRows)
private def box12157_1_gram4_right : Option (Grid 12) := box12157_1_gram4_rightRows.map Grid.ofRows
private theorem box12157_1_gram4_right_eq : splitChild? row12157Orientation.signs box12157_1_gram2_right 0 0 6 11 (44918098653359) true = box12157_1_gram4_right := by decide +kernel

private def box12157_1_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12157_1_gram4_left.bind (run row12157Orientation.signs 2 0x64a9a9b6))).map Grid.toRows)
private def box12157_1_gram5_run0 : Option (Grid 12) := box12157_1_gram5_run0Rows.map Grid.ofRows
private theorem box12157_1_gram5_run0_eq : (box12157_1_gram4_left.bind (run row12157Orientation.signs 2 0x64a9a9b6)) = box12157_1_gram5_run0 := by decide +kernel

private theorem box12157_1_gram5_run : box12157_1_gram4_left.bind (run row12157Orientation.signs 2 0x64a9a9b6) = box12157_1_gram5_run0 :=
  box12157_1_gram5_run0_eq

private def box12157_1_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12157Orientation.signs box12157_1_gram5_run0 0 0 5 11 (-138444307589626) false).map Grid.toRows)
private def box12157_1_gram5_left : Option (Grid 12) := box12157_1_gram5_leftRows.map Grid.ofRows
private theorem box12157_1_gram5_left_eq : splitChild? row12157Orientation.signs box12157_1_gram5_run0 0 0 5 11 (-138444307589626) false = box12157_1_gram5_left := by decide +kernel

private def box12157_1_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12157Orientation.signs box12157_1_gram5_run0 0 0 5 11 (-138444307589626) true).map Grid.toRows)
private def box12157_1_gram5_right : Option (Grid 12) := box12157_1_gram5_rightRows.map Grid.ofRows
private theorem box12157_1_gram5_right_eq : splitChild? row12157Orientation.signs box12157_1_gram5_run0 0 0 5 11 (-138444307589626) true = box12157_1_gram5_right := by decide +kernel

private def box12157_1_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12157_1_gram5_left.bind (run row12157Orientation.signs 9 0x32102130b2a5a2853285a3b853b8a8b5b375))).map Grid.toRows)
private def box12157_1_gram6_run0 : Option (Grid 12) := box12157_1_gram6_run0Rows.map Grid.ofRows
private theorem box12157_1_gram6_run0_eq : (box12157_1_gram5_left.bind (run row12157Orientation.signs 9 0x32102130b2a5a2853285a3b853b8a8b5b375)) = box12157_1_gram6_run0 := by decide +kernel

private theorem box12157_1_gram6_run : box12157_1_gram5_left.bind (run row12157Orientation.signs 9 0x32102130b2a5a2853285a3b853b8a8b5b375) = box12157_1_gram6_run0 :=
  box12157_1_gram6_run0_eq

private def box12157_1_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12157Orientation.signs box12157_1_gram6_run0 0 0 6 11 (29799416441499) false).map Grid.toRows)
private def box12157_1_gram6_left : Option (Grid 12) := box12157_1_gram6_leftRows.map Grid.ofRows
private theorem box12157_1_gram6_left_eq : splitChild? row12157Orientation.signs box12157_1_gram6_run0 0 0 6 11 (29799416441499) false = box12157_1_gram6_left := by decide +kernel

private def box12157_1_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12157Orientation.signs box12157_1_gram6_run0 0 0 6 11 (29799416441499) true).map Grid.toRows)
private def box12157_1_gram6_right : Option (Grid 12) := box12157_1_gram6_rightRows.map Grid.ofRows
private theorem box12157_1_gram6_right_eq : splitChild? row12157Orientation.signs box12157_1_gram6_run0 0 0 6 11 (29799416441499) true = box12157_1_gram6_right := by decide +kernel

private def box12157_1_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12157_1_gram6_left.bind (run row12157Orientation.signs 15 0x65323241213043206398329842b6b4a686b542a586b293b2a2b692b6b265))).map Grid.toRows)
private def box12157_1_gram7_run0 : Option (Grid 12) := box12157_1_gram7_run0Rows.map Grid.ofRows
private theorem box12157_1_gram7_run0_eq : (box12157_1_gram6_left.bind (run row12157Orientation.signs 15 0x65323241213043206398329842b6b4a686b542a586b293b2a2b692b6b265)) = box12157_1_gram7_run0 := by decide +kernel

private theorem box12157_1_gram7_run : box12157_1_gram6_left.bind (run row12157Orientation.signs 15 0x65323241213043206398329842b6b4a686b542a586b293b2a2b692b6b265) = box12157_1_gram7_run0 :=
  box12157_1_gram7_run0_eq

def box12157_1_gram7 : Tree 12 := .close 15 0x65323241213043206398329842b6b4a686b542a586b293b2a2b692b6b265
private theorem box12157_1_gram7_checked : box12157_1_gram7.checkToFrom row12157Orientation.signs (fun _ => false) box12157_1_gram6_left = true :=
  Tree.checkToFrom_close_eq box12157_1_gram7_run (by decide +kernel)

private def box12157_1_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12157_1_gram6_right.bind (run row12157Orientation.signs 9 0xa3929382a35232102197a9b697b6a2b6b265))).map Grid.toRows)
private def box12157_1_gram8_run0 : Option (Grid 12) := box12157_1_gram8_run0Rows.map Grid.ofRows
private theorem box12157_1_gram8_run0_eq : (box12157_1_gram6_right.bind (run row12157Orientation.signs 9 0xa3929382a35232102197a9b697b6a2b6b265)) = box12157_1_gram8_run0 := by decide +kernel

private theorem box12157_1_gram8_run : box12157_1_gram6_right.bind (run row12157Orientation.signs 9 0xa3929382a35232102197a9b697b6a2b6b265) = box12157_1_gram8_run0 :=
  box12157_1_gram8_run0_eq

def box12157_1_gram8 : Tree 12 := .close 9 0xa3929382a35232102197a9b697b6a2b6b265
private theorem box12157_1_gram8_checked : box12157_1_gram8.checkToFrom row12157Orientation.signs (fun _ => false) box12157_1_gram6_right = true :=
  Tree.checkToFrom_close_eq box12157_1_gram8_run (by decide +kernel)

def box12157_1_gram6 : Tree 12 := .split 9 0x32102130b2a5a2853285a3b853b8a8b5b375 6 11 (29799416441499) box12157_1_gram7 box12157_1_gram8
private theorem box12157_1_gram6_checked : box12157_1_gram6.checkToFrom row12157Orientation.signs (fun _ => false) box12157_1_gram5_left = true :=
  Tree.checkToFrom_split_eq box12157_1_gram6_run box12157_1_gram6_left_eq box12157_1_gram6_right_eq box12157_1_gram7_checked box12157_1_gram8_checked

private def box12157_1_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12157_1_gram5_right.bind (run row12157Orientation.signs 21 0x324121304210321042b632b6b4a6a6854285b2658265213063983298b38686b593b5b29586ba95b6a8b5))).map Grid.toRows)
private def box12157_1_gram9_run0 : Option (Grid 12) := box12157_1_gram9_run0Rows.map Grid.ofRows
private theorem box12157_1_gram9_run0_eq : (box12157_1_gram5_right.bind (run row12157Orientation.signs 21 0x324121304210321042b632b6b4a6a6854285b2658265213063983298b38686b593b5b29586ba95b6a8b5)) = box12157_1_gram9_run0 := by decide +kernel

private theorem box12157_1_gram9_run : box12157_1_gram5_right.bind (run row12157Orientation.signs 21 0x324121304210321042b632b6b4a6a6854285b2658265213063983298b38686b593b5b29586ba95b6a8b5) = box12157_1_gram9_run0 :=
  box12157_1_gram9_run0_eq

def box12157_1_gram9 : Tree 12 := .close 21 0x324121304210321042b632b6b4a6a6854285b2658265213063983298b38686b593b5b29586ba95b6a8b5
private theorem box12157_1_gram9_checked : box12157_1_gram9.checkToFrom row12157Orientation.signs (fun _ => false) box12157_1_gram5_right = true :=
  Tree.checkToFrom_close_eq box12157_1_gram9_run (by decide +kernel)

def box12157_1_gram5 : Tree 12 := .split 2 0x64a9a9b6 5 11 (-138444307589626) box12157_1_gram6 box12157_1_gram9
private theorem box12157_1_gram5_checked : box12157_1_gram5.checkToFrom row12157Orientation.signs (fun _ => false) box12157_1_gram4_left = true :=
  Tree.checkToFrom_split_eq box12157_1_gram5_run box12157_1_gram5_left_eq box12157_1_gram5_right_eq box12157_1_gram6_checked box12157_1_gram9_checked

private def box12157_1_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12157_1_gram4_right.bind (run row12157Orientation.signs 7 0x93b293823210219797b6b296b276))).map Grid.toRows)
private def box12157_1_gram10_run0 : Option (Grid 12) := box12157_1_gram10_run0Rows.map Grid.ofRows
private theorem box12157_1_gram10_run0_eq : (box12157_1_gram4_right.bind (run row12157Orientation.signs 7 0x93b293823210219797b6b296b276)) = box12157_1_gram10_run0 := by decide +kernel

private theorem box12157_1_gram10_run : box12157_1_gram4_right.bind (run row12157Orientation.signs 7 0x93b293823210219797b6b296b276) = box12157_1_gram10_run0 :=
  box12157_1_gram10_run0_eq

def box12157_1_gram10 : Tree 12 := .close 7 0x93b293823210219797b6b296b276
private theorem box12157_1_gram10_checked : box12157_1_gram10.checkToFrom row12157Orientation.signs (fun _ => false) box12157_1_gram4_right = true :=
  Tree.checkToFrom_close_eq box12157_1_gram10_run (by decide +kernel)

def box12157_1_gram4 : Tree 12 := .split 0 0x0 6 11 (44918098653359) box12157_1_gram5 box12157_1_gram10
private theorem box12157_1_gram4_checked : box12157_1_gram4.checkToFrom row12157Orientation.signs (fun _ => false) box12157_1_gram2_right = true :=
  Tree.checkToFrom_split_eq box12157_1_gram4_run box12157_1_gram4_left_eq box12157_1_gram4_right_eq box12157_1_gram5_checked box12157_1_gram10_checked

def box12157_1_gram2 : Tree 12 := .split 0 0x0 5 11 (-160471790043877) box12157_1_gram3 box12157_1_gram4
private theorem box12157_1_gram2_checked : box12157_1_gram2.checkToFrom row12157Orientation.signs (fun _ => false) box12157_1_gram1_left = true :=
  Tree.checkToFrom_split_eq box12157_1_gram2_run box12157_1_gram2_left_eq box12157_1_gram2_right_eq box12157_1_gram3_checked box12157_1_gram4_checked

private def box12157_1_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12157_1_gram1_right.bind (run row12157Orientation.signs 10 0x93b29382936263523210219797b6b9a6b296b276))).map Grid.toRows)
private def box12157_1_gram11_run0 : Option (Grid 12) := box12157_1_gram11_run0Rows.map Grid.ofRows
private theorem box12157_1_gram11_run0_eq : (box12157_1_gram1_right.bind (run row12157Orientation.signs 10 0x93b29382936263523210219797b6b9a6b296b276)) = box12157_1_gram11_run0 := by decide +kernel

private theorem box12157_1_gram11_run : box12157_1_gram1_right.bind (run row12157Orientation.signs 10 0x93b29382936263523210219797b6b9a6b296b276) = box12157_1_gram11_run0 :=
  box12157_1_gram11_run0_eq

def box12157_1_gram11 : Tree 12 := .close 10 0x93b29382936263523210219797b6b9a6b296b276
private theorem box12157_1_gram11_checked : box12157_1_gram11.checkToFrom row12157Orientation.signs (fun _ => false) box12157_1_gram1_right = true :=
  Tree.checkToFrom_close_eq box12157_1_gram11_run (by decide +kernel)

def box12157_1_gram1 : Tree 12 := .split 10 0xb6a9a9b6b6a9a9b67296b6a9a9b697b6b6a9a9b6 6 11 (75155463077078) box12157_1_gram2 box12157_1_gram11
private theorem box12157_1_gram1_checked : box12157_1_gram1.checkToFrom row12157Orientation.signs (fun _ => false) box12157_1_gram0_left = true :=
  Tree.checkToFrom_split_eq box12157_1_gram1_run box12157_1_gram1_left_eq box12157_1_gram1_right_eq box12157_1_gram2_checked box12157_1_gram11_checked

private def box12157_1_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12157_1_gram0_right.bind (run row12157Orientation.signs 13 0x3210329893b797b693b5b3759721213095bab5a995b8329893b5))).map Grid.toRows)
private def box12157_1_gram12_run0 : Option (Grid 12) := box12157_1_gram12_run0Rows.map Grid.ofRows
private theorem box12157_1_gram12_run0_eq : (box12157_1_gram0_right.bind (run row12157Orientation.signs 13 0x3210329893b797b693b5b3759721213095bab5a995b8329893b5)) = box12157_1_gram12_run0 := by decide +kernel

private theorem box12157_1_gram12_run : box12157_1_gram0_right.bind (run row12157Orientation.signs 13 0x3210329893b797b693b5b3759721213095bab5a995b8329893b5) = box12157_1_gram12_run0 :=
  box12157_1_gram12_run0_eq

def box12157_1_gram12 : Tree 12 := .close 13 0x3210329893b797b693b5b3759721213095bab5a995b8329893b5
private theorem box12157_1_gram12_checked : box12157_1_gram12.checkToFrom row12157Orientation.signs (fun _ => false) box12157_1_gram0_right = true :=
  Tree.checkToFrom_close_eq box12157_1_gram12_run (by decide +kernel)

def box12157_1_gram0 : Tree 12 := .split 16 0x6052321050626052213032105062605221303210b697b296a375506240312130 5 11 (-116416825135375) box12157_1_gram1 box12157_1_gram12
private theorem box12157_1_gram0_checked : box12157_1_gram0.checkToFrom row12157Orientation.signs (fun _ => false) box12157_1_start = true :=
  Tree.checkToFrom_split_eq box12157_1_gram0_run box12157_1_gram0_left_eq box12157_1_gram0_right_eq box12157_1_gram1_checked box12157_1_gram12_checked

def box12157_1 : CoherenceTree 12 := .box box12157_1_gram0

theorem box12157_1_checked : box12157_1.withAngles row12157Pattern row12157Orientation.signs row12157Cuts
    (fun _ _ => false) (204157319045446, 204526754952379) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12157Pattern) (s := row12157Orientation.signs) (cuts := row12157Cuts)
    (finish := (fun _ _ => false)) (b := (204157319045446, 204526754952379)) (t := box12157_1_gram0)
    box12157_1_start_eq box12157_1_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
