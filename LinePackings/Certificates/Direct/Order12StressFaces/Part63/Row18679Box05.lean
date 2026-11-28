module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part63.Row18679Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part63.Row18679Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 18679 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box18679_5_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row18679Pattern row18679Cuts (205635062673177, 206004498580110)))).map Grid.toRows)
private def box18679_5_start : Option (Grid 12) := box18679_5_startRows.map Grid.ofRows
private theorem box18679_5_start_eq : (some (angleStart row18679Pattern row18679Cuts (205635062673177, 206004498580110))) = box18679_5_start := by decide +kernel

private def box18679_5_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18679_5_start.bind (run row18679Orientation.signs 15 0x823032102153321021303210215321303210908421536351438021303210))).map Grid.toRows)
private def box18679_5_gram0_run0 : Option (Grid 12) := box18679_5_gram0_run0Rows.map Grid.ofRows
private theorem box18679_5_gram0_run0_eq : (box18679_5_start.bind (run row18679Orientation.signs 15 0x823032102153321021303210215321303210908421536351438021303210)) = box18679_5_gram0_run0 := by decide +kernel

private theorem box18679_5_gram0_run : box18679_5_start.bind (run row18679Orientation.signs 15 0x823032102153321021303210215321303210908421536351438021303210) = box18679_5_gram0_run0 :=
  box18679_5_gram0_run0_eq

private def box18679_5_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18679Orientation.signs box18679_5_gram0_run0 0 0 3 9 (-112494026408898) false).map Grid.toRows)
private def box18679_5_gram0_left : Option (Grid 12) := box18679_5_gram0_leftRows.map Grid.ofRows
private theorem box18679_5_gram0_left_eq : splitChild? row18679Orientation.signs box18679_5_gram0_run0 0 0 3 9 (-112494026408898) false = box18679_5_gram0_left := by decide +kernel

private def box18679_5_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18679Orientation.signs box18679_5_gram0_run0 0 0 3 9 (-112494026408898) true).map Grid.toRows)
private def box18679_5_gram0_right : Option (Grid 12) := box18679_5_gram0_rightRows.map Grid.ofRows
private theorem box18679_5_gram0_right_eq : splitChild? row18679Orientation.signs box18679_5_gram0_run0 0 0 3 9 (-112494026408898) true = box18679_5_gram0_right := by decide +kernel

private def box18679_5_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18679_5_gram0_left.bind (run row18679Orientation.signs 8 0x82312130321043986397819321539531))).map Grid.toRows)
private def box18679_5_gram1_run0 : Option (Grid 12) := box18679_5_gram1_run0Rows.map Grid.ofRows
private theorem box18679_5_gram1_run0_eq : (box18679_5_gram0_left.bind (run row18679Orientation.signs 8 0x82312130321043986397819321539531)) = box18679_5_gram1_run0 := by decide +kernel

private theorem box18679_5_gram1_run : box18679_5_gram0_left.bind (run row18679Orientation.signs 8 0x82312130321043986397819321539531) = box18679_5_gram1_run0 :=
  box18679_5_gram1_run0_eq

private def box18679_5_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18679Orientation.signs box18679_5_gram1_run0 0 0 3 9 (-159249262494504) false).map Grid.toRows)
private def box18679_5_gram1_left : Option (Grid 12) := box18679_5_gram1_leftRows.map Grid.ofRows
private theorem box18679_5_gram1_left_eq : splitChild? row18679Orientation.signs box18679_5_gram1_run0 0 0 3 9 (-159249262494504) false = box18679_5_gram1_left := by decide +kernel

private def box18679_5_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18679Orientation.signs box18679_5_gram1_run0 0 0 3 9 (-159249262494504) true).map Grid.toRows)
private def box18679_5_gram1_right : Option (Grid 12) := box18679_5_gram1_rightRows.map Grid.ofRows
private theorem box18679_5_gram1_right_eq : splitChild? row18679Orientation.signs box18679_5_gram1_run0 0 0 3 9 (-159249262494504) true = box18679_5_gram1_right := by decide +kernel

private def box18679_5_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18679_5_gram1_left.bind (run row18679Orientation.signs 1 0x9043))).map Grid.toRows)
private def box18679_5_gram2_run0 : Option (Grid 12) := box18679_5_gram2_run0Rows.map Grid.ofRows
private theorem box18679_5_gram2_run0_eq : (box18679_5_gram1_left.bind (run row18679Orientation.signs 1 0x9043)) = box18679_5_gram2_run0 := by decide +kernel

private theorem box18679_5_gram2_run : box18679_5_gram1_left.bind (run row18679Orientation.signs 1 0x9043) = box18679_5_gram2_run0 :=
  box18679_5_gram2_run0_eq

def box18679_5_gram2 : Tree 12 := .close 1 0x9043
private theorem box18679_5_gram2_checked : box18679_5_gram2.checkToFrom row18679Orientation.signs (fun _ => false) box18679_5_gram1_left = true :=
  Tree.checkToFrom_close_eq box18679_5_gram2_run (by decide +kernel)

private theorem box18679_5_gram3_run : box18679_5_gram1_right.bind (run row18679Orientation.signs 0 0x0) = box18679_5_gram1_right :=
  run_from_zero row18679Orientation.signs 0 box18679_5_gram1_right

private def box18679_5_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18679Orientation.signs box18679_5_gram1_right 0 0 3 4 (90705557688306) false).map Grid.toRows)
private def box18679_5_gram3_left : Option (Grid 12) := box18679_5_gram3_leftRows.map Grid.ofRows
private theorem box18679_5_gram3_left_eq : splitChild? row18679Orientation.signs box18679_5_gram1_right 0 0 3 4 (90705557688306) false = box18679_5_gram3_left := by decide +kernel

private def box18679_5_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18679Orientation.signs box18679_5_gram1_right 0 0 3 4 (90705557688306) true).map Grid.toRows)
private def box18679_5_gram3_right : Option (Grid 12) := box18679_5_gram3_rightRows.map Grid.ofRows
private theorem box18679_5_gram3_right_eq : splitChild? row18679Orientation.signs box18679_5_gram1_right 0 0 3 4 (90705557688306) true = box18679_5_gram3_right := by decide +kernel

private def box18679_5_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18679_5_gram3_left.bind (run row18679Orientation.signs 19 0x9132854192846084605286425432403150214380824032402130403143803240814380434031))).map Grid.toRows)
private def box18679_5_gram4_run0 : Option (Grid 12) := box18679_5_gram4_run0Rows.map Grid.ofRows
private theorem box18679_5_gram4_run0_eq : (box18679_5_gram3_left.bind (run row18679Orientation.signs 19 0x9132854192846084605286425432403150214380824032402130403143803240814380434031)) = box18679_5_gram4_run0 := by decide +kernel

private theorem box18679_5_gram4_run : box18679_5_gram3_left.bind (run row18679Orientation.signs 19 0x9132854192846084605286425432403150214380824032402130403143803240814380434031) = box18679_5_gram4_run0 :=
  box18679_5_gram4_run0_eq

private def box18679_5_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18679Orientation.signs box18679_5_gram4_run0 0 0 3 9 (-135871644451701) false).map Grid.toRows)
private def box18679_5_gram4_left : Option (Grid 12) := box18679_5_gram4_leftRows.map Grid.ofRows
private theorem box18679_5_gram4_left_eq : splitChild? row18679Orientation.signs box18679_5_gram4_run0 0 0 3 9 (-135871644451701) false = box18679_5_gram4_left := by decide +kernel

private def box18679_5_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18679Orientation.signs box18679_5_gram4_run0 0 0 3 9 (-135871644451701) true).map Grid.toRows)
private def box18679_5_gram4_right : Option (Grid 12) := box18679_5_gram4_rightRows.map Grid.ofRows
private theorem box18679_5_gram4_right_eq : splitChild? row18679Orientation.signs box18679_5_gram4_run0 0 0 3 9 (-135871644451701) true = box18679_5_gram4_right := by decide +kernel

private def box18679_5_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18679_5_gram4_left.bind (run row18679Orientation.signs 19 0x9261913092b890b8b29882b6927672937263b0627691b291b0619130b1987693918390836391))).map Grid.toRows)
private def box18679_5_gram5_run0 : Option (Grid 12) := box18679_5_gram5_run0Rows.map Grid.ofRows
private theorem box18679_5_gram5_run0_eq : (box18679_5_gram4_left.bind (run row18679Orientation.signs 19 0x9261913092b890b8b29882b6927672937263b0627691b291b0619130b1987693918390836391)) = box18679_5_gram5_run0 := by decide +kernel

private theorem box18679_5_gram5_run : box18679_5_gram4_left.bind (run row18679Orientation.signs 19 0x9261913092b890b8b29882b6927672937263b0627691b291b0619130b1987693918390836391) = box18679_5_gram5_run0 :=
  box18679_5_gram5_run0_eq

def box18679_5_gram5 : Tree 12 := .close 19 0x9261913092b890b8b29882b6927672937263b0627691b291b0619130b1987693918390836391
private theorem box18679_5_gram5_checked : box18679_5_gram5.checkToFrom row18679Orientation.signs (fun _ => false) box18679_5_gram4_left = true :=
  Tree.checkToFrom_close_eq box18679_5_gram5_run (by decide +kernel)

private def box18679_5_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18679_5_gram4_right.bind (run row18679Orientation.signs 2 0xb5989532))).map Grid.toRows)
private def box18679_5_gram6_run0 : Option (Grid 12) := box18679_5_gram6_run0Rows.map Grid.ofRows
private theorem box18679_5_gram6_run0_eq : (box18679_5_gram4_right.bind (run row18679Orientation.signs 2 0xb5989532)) = box18679_5_gram6_run0 := by decide +kernel

private theorem box18679_5_gram6_run : box18679_5_gram4_right.bind (run row18679Orientation.signs 2 0xb5989532) = box18679_5_gram6_run0 :=
  box18679_5_gram6_run0_eq

private def box18679_5_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18679Orientation.signs box18679_5_gram6_run0 0 0 3 4 (68470767079168) false).map Grid.toRows)
private def box18679_5_gram6_left : Option (Grid 12) := box18679_5_gram6_leftRows.map Grid.ofRows
private theorem box18679_5_gram6_left_eq : splitChild? row18679Orientation.signs box18679_5_gram6_run0 0 0 3 4 (68470767079168) false = box18679_5_gram6_left := by decide +kernel

private def box18679_5_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18679Orientation.signs box18679_5_gram6_run0 0 0 3 4 (68470767079168) true).map Grid.toRows)
private def box18679_5_gram6_right : Option (Grid 12) := box18679_5_gram6_rightRows.map Grid.ofRows
private theorem box18679_5_gram6_right_eq : splitChild? row18679Orientation.signs box18679_5_gram6_run0 0 0 3 4 (68470767079168) true = box18679_5_gram6_right := by decide +kernel

private def box18679_5_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18679_5_gram6_left.bind (run row18679Orientation.signs 15 0x1093916290622140213092b8b298b2656084408392638243653263413240))).map Grid.toRows)
private def box18679_5_gram7_run0 : Option (Grid 12) := box18679_5_gram7_run0Rows.map Grid.ofRows
private theorem box18679_5_gram7_run0_eq : (box18679_5_gram6_left.bind (run row18679Orientation.signs 15 0x1093916290622140213092b8b298b2656084408392638243653263413240)) = box18679_5_gram7_run0 := by decide +kernel

private theorem box18679_5_gram7_run : box18679_5_gram6_left.bind (run row18679Orientation.signs 15 0x1093916290622140213092b8b298b2656084408392638243653263413240) = box18679_5_gram7_run0 :=
  box18679_5_gram7_run0_eq

def box18679_5_gram7 : Tree 12 := .close 15 0x1093916290622140213092b8b298b2656084408392638243653263413240
private theorem box18679_5_gram7_checked : box18679_5_gram7.checkToFrom row18679Orientation.signs (fun _ => false) box18679_5_gram6_left = true :=
  Tree.checkToFrom_close_eq box18679_5_gram7_run (by decide +kernel)

private def box18679_5_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18679_5_gram6_right.bind (run row18679Orientation.signs 23 0x90629261213092b8b29882b6b2659284608421438642653282403240b59882b6b265634295326532913240313240))).map Grid.toRows)
private def box18679_5_gram8_run0 : Option (Grid 12) := box18679_5_gram8_run0Rows.map Grid.ofRows
private theorem box18679_5_gram8_run0_eq : (box18679_5_gram6_right.bind (run row18679Orientation.signs 23 0x90629261213092b8b29882b6b2659284608421438642653282403240b59882b6b265634295326532913240313240)) = box18679_5_gram8_run0 := by decide +kernel

private theorem box18679_5_gram8_run : box18679_5_gram6_right.bind (run row18679Orientation.signs 23 0x90629261213092b8b29882b6b2659284608421438642653282403240b59882b6b265634295326532913240313240) = box18679_5_gram8_run0 :=
  box18679_5_gram8_run0_eq

def box18679_5_gram8 : Tree 12 := .close 23 0x90629261213092b8b29882b6b2659284608421438642653282403240b59882b6b265634295326532913240313240
private theorem box18679_5_gram8_checked : box18679_5_gram8.checkToFrom row18679Orientation.signs (fun _ => false) box18679_5_gram6_right = true :=
  Tree.checkToFrom_close_eq box18679_5_gram8_run (by decide +kernel)

def box18679_5_gram6 : Tree 12 := .split 2 0xb5989532 3 4 (68470767079168) box18679_5_gram7 box18679_5_gram8
private theorem box18679_5_gram6_checked : box18679_5_gram6.checkToFrom row18679Orientation.signs (fun _ => false) box18679_5_gram4_right = true :=
  Tree.checkToFrom_split_eq box18679_5_gram6_run box18679_5_gram6_left_eq box18679_5_gram6_right_eq box18679_5_gram7_checked box18679_5_gram8_checked

def box18679_5_gram4 : Tree 12 := .split 19 0x9132854192846084605286425432403150214380824032402130403143803240814380434031 3 9 (-135871644451701) box18679_5_gram5 box18679_5_gram6
private theorem box18679_5_gram4_checked : box18679_5_gram4.checkToFrom row18679Orientation.signs (fun _ => false) box18679_5_gram3_left = true :=
  Tree.checkToFrom_split_eq box18679_5_gram4_run box18679_5_gram4_left_eq box18679_5_gram4_right_eq box18679_5_gram5_checked box18679_5_gram6_checked

private def box18679_5_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18679_5_gram3_right.bind (run row18679Orientation.signs 21 0x9062605260424231403143215021213092b8b29882b6b265928460848642653282403240639442314031))).map Grid.toRows)
private def box18679_5_gram9_run0 : Option (Grid 12) := box18679_5_gram9_run0Rows.map Grid.ofRows
private theorem box18679_5_gram9_run0_eq : (box18679_5_gram3_right.bind (run row18679Orientation.signs 21 0x9062605260424231403143215021213092b8b29882b6b265928460848642653282403240639442314031)) = box18679_5_gram9_run0 := by decide +kernel

private theorem box18679_5_gram9_run : box18679_5_gram3_right.bind (run row18679Orientation.signs 21 0x9062605260424231403143215021213092b8b29882b6b265928460848642653282403240639442314031) = box18679_5_gram9_run0 :=
  box18679_5_gram9_run0_eq

def box18679_5_gram9 : Tree 12 := .close 21 0x9062605260424231403143215021213092b8b29882b6b265928460848642653282403240639442314031
private theorem box18679_5_gram9_checked : box18679_5_gram9.checkToFrom row18679Orientation.signs (fun _ => false) box18679_5_gram3_right = true :=
  Tree.checkToFrom_close_eq box18679_5_gram9_run (by decide +kernel)

def box18679_5_gram3 : Tree 12 := .split 0 0x0 3 4 (90705557688306) box18679_5_gram4 box18679_5_gram9
private theorem box18679_5_gram3_checked : box18679_5_gram3.checkToFrom row18679Orientation.signs (fun _ => false) box18679_5_gram1_right = true :=
  Tree.checkToFrom_split_eq box18679_5_gram3_run box18679_5_gram3_left_eq box18679_5_gram3_right_eq box18679_5_gram4_checked box18679_5_gram9_checked

def box18679_5_gram1 : Tree 12 := .split 8 0x82312130321043986397819321539531 3 9 (-159249262494504) box18679_5_gram2 box18679_5_gram3
private theorem box18679_5_gram1_checked : box18679_5_gram1.checkToFrom row18679Orientation.signs (fun _ => false) box18679_5_gram0_left = true :=
  Tree.checkToFrom_split_eq box18679_5_gram1_run box18679_5_gram1_left_eq box18679_5_gram1_right_eq box18679_5_gram2_checked box18679_5_gram3_checked

private def box18679_5_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18679_5_gram0_right.bind (run row18679Orientation.signs 9 0x213032102153213032102153213032102130))).map Grid.toRows)
private def box18679_5_gram10_run0 : Option (Grid 12) := box18679_5_gram10_run0Rows.map Grid.ofRows
private theorem box18679_5_gram10_run0_eq : (box18679_5_gram0_right.bind (run row18679Orientation.signs 9 0x213032102153213032102153213032102130)) = box18679_5_gram10_run0 := by decide +kernel

private theorem box18679_5_gram10_run : box18679_5_gram0_right.bind (run row18679Orientation.signs 9 0x213032102153213032102153213032102130) = box18679_5_gram10_run0 :=
  box18679_5_gram10_run0_eq

private def box18679_5_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18679Orientation.signs box18679_5_gram10_run0 0 0 3 4 (125253412774622) false).map Grid.toRows)
private def box18679_5_gram10_left : Option (Grid 12) := box18679_5_gram10_leftRows.map Grid.ofRows
private theorem box18679_5_gram10_left_eq : splitChild? row18679Orientation.signs box18679_5_gram10_run0 0 0 3 4 (125253412774622) false = box18679_5_gram10_left := by decide +kernel

private def box18679_5_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18679Orientation.signs box18679_5_gram10_run0 0 0 3 4 (125253412774622) true).map Grid.toRows)
private def box18679_5_gram10_right : Option (Grid 12) := box18679_5_gram10_rightRows.map Grid.ofRows
private theorem box18679_5_gram10_right_eq : splitChild? row18679Orientation.signs box18679_5_gram10_run0 0 0 3 4 (125253412774622) true = box18679_5_gram10_right := by decide +kernel

private def box18679_5_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18679_5_gram10_left.bind (run row18679Orientation.signs 4 0x9284824082318143))).map Grid.toRows)
private def box18679_5_gram11_run0 : Option (Grid 12) := box18679_5_gram11_run0Rows.map Grid.ofRows
private theorem box18679_5_gram11_run0_eq : (box18679_5_gram10_left.bind (run row18679Orientation.signs 4 0x9284824082318143)) = box18679_5_gram11_run0 := by decide +kernel

private theorem box18679_5_gram11_run : box18679_5_gram10_left.bind (run row18679Orientation.signs 4 0x9284824082318143) = box18679_5_gram11_run0 :=
  box18679_5_gram11_run0_eq

private def box18679_5_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18679Orientation.signs box18679_5_gram11_run0 0 0 3 9 (-65738790323292) false).map Grid.toRows)
private def box18679_5_gram11_left : Option (Grid 12) := box18679_5_gram11_leftRows.map Grid.ofRows
private theorem box18679_5_gram11_left_eq : splitChild? row18679Orientation.signs box18679_5_gram11_run0 0 0 3 9 (-65738790323292) false = box18679_5_gram11_left := by decide +kernel

private def box18679_5_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18679Orientation.signs box18679_5_gram11_run0 0 0 3 9 (-65738790323292) true).map Grid.toRows)
private def box18679_5_gram11_right : Option (Grid 12) := box18679_5_gram11_rightRows.map Grid.ofRows
private theorem box18679_5_gram11_right_eq : splitChild? row18679Orientation.signs box18679_5_gram11_run0 0 0 3 9 (-65738790323292) true = box18679_5_gram11_right := by decide +kernel

private theorem box18679_5_gram12_run : box18679_5_gram11_left.bind (run row18679Orientation.signs 0 0x0) = box18679_5_gram11_left :=
  run_from_zero row18679Orientation.signs 0 box18679_5_gram11_left

private def box18679_5_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18679Orientation.signs box18679_5_gram11_left 0 0 3 4 (84877869871878) false).map Grid.toRows)
private def box18679_5_gram12_left : Option (Grid 12) := box18679_5_gram12_leftRows.map Grid.ofRows
private theorem box18679_5_gram12_left_eq : splitChild? row18679Orientation.signs box18679_5_gram11_left 0 0 3 4 (84877869871878) false = box18679_5_gram12_left := by decide +kernel

private def box18679_5_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18679Orientation.signs box18679_5_gram11_left 0 0 3 4 (84877869871878) true).map Grid.toRows)
private def box18679_5_gram12_right : Option (Grid 12) := box18679_5_gram12_rightRows.map Grid.ofRows
private theorem box18679_5_gram12_right_eq : splitChild? row18679Orientation.signs box18679_5_gram11_left 0 0 3 4 (84877869871878) true = box18679_5_gram12_right := by decide +kernel

private def box18679_5_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18679_5_gram12_left.bind (run row18679Orientation.signs 24 0x9263639292b8b29882b6b296926363218240324021302153864240314380324040314380804340314380804363414031))).map Grid.toRows)
private def box18679_5_gram13_run0 : Option (Grid 12) := box18679_5_gram13_run0Rows.map Grid.ofRows
private theorem box18679_5_gram13_run0_eq : (box18679_5_gram12_left.bind (run row18679Orientation.signs 24 0x9263639292b8b29882b6b296926363218240324021302153864240314380324040314380804340314380804363414031)) = box18679_5_gram13_run0 := by decide +kernel

private theorem box18679_5_gram13_run : box18679_5_gram12_left.bind (run row18679Orientation.signs 24 0x9263639292b8b29882b6b296926363218240324021302153864240314380324040314380804340314380804363414031) = box18679_5_gram13_run0 :=
  box18679_5_gram13_run0_eq

def box18679_5_gram13 : Tree 12 := .close 24 0x9263639292b8b29882b6b296926363218240324021302153864240314380324040314380804340314380804363414031
private theorem box18679_5_gram13_checked : box18679_5_gram13.checkToFrom row18679Orientation.signs (fun _ => false) box18679_5_gram12_left = true :=
  Tree.checkToFrom_close_eq box18679_5_gram13_run (by decide +kernel)

private def box18679_5_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18679_5_gram12_right.bind (run row18679Orientation.signs 29 0x982082b992b8b298b2969263906263212130632092b882b6824032406084b293864263424231213082b6b2969284214386428240324042314031))).map Grid.toRows)
private def box18679_5_gram14_run0 : Option (Grid 12) := box18679_5_gram14_run0Rows.map Grid.ofRows
private theorem box18679_5_gram14_run0_eq : (box18679_5_gram12_right.bind (run row18679Orientation.signs 29 0x982082b992b8b298b2969263906263212130632092b882b6824032406084b293864263424231213082b6b2969284214386428240324042314031)) = box18679_5_gram14_run0 := by decide +kernel

private theorem box18679_5_gram14_run : box18679_5_gram12_right.bind (run row18679Orientation.signs 29 0x982082b992b8b298b2969263906263212130632092b882b6824032406084b293864263424231213082b6b2969284214386428240324042314031) = box18679_5_gram14_run0 :=
  box18679_5_gram14_run0_eq

def box18679_5_gram14 : Tree 12 := .close 29 0x982082b992b8b298b2969263906263212130632092b882b6824032406084b293864263424231213082b6b2969284214386428240324042314031
private theorem box18679_5_gram14_checked : box18679_5_gram14.checkToFrom row18679Orientation.signs (fun _ => false) box18679_5_gram12_right = true :=
  Tree.checkToFrom_close_eq box18679_5_gram14_run (by decide +kernel)

def box18679_5_gram12 : Tree 12 := .split 0 0x0 3 4 (84877869871878) box18679_5_gram13 box18679_5_gram14
private theorem box18679_5_gram12_checked : box18679_5_gram12.checkToFrom row18679Orientation.signs (fun _ => false) box18679_5_gram11_left = true :=
  Tree.checkToFrom_split_eq box18679_5_gram12_run box18679_5_gram12_left_eq box18679_5_gram12_right_eq box18679_5_gram13_checked box18679_5_gram14_checked

private def box18679_5_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18679_5_gram11_right.bind (run row18679Orientation.signs 8 0x209595b392b3b293b9329541b3989183))).map Grid.toRows)
private def box18679_5_gram15_run0 : Option (Grid 12) := box18679_5_gram15_run0Rows.map Grid.ofRows
private theorem box18679_5_gram15_run0_eq : (box18679_5_gram11_right.bind (run row18679Orientation.signs 8 0x209595b392b3b293b9329541b3989183)) = box18679_5_gram15_run0 := by decide +kernel

private theorem box18679_5_gram15_run : box18679_5_gram11_right.bind (run row18679Orientation.signs 8 0x209595b392b3b293b9329541b3989183) = box18679_5_gram15_run0 :=
  box18679_5_gram15_run0_eq

def box18679_5_gram15 : Tree 12 := .close 8 0x209595b392b3b293b9329541b3989183
private theorem box18679_5_gram15_checked : box18679_5_gram15.checkToFrom row18679Orientation.signs (fun _ => false) box18679_5_gram11_right = true :=
  Tree.checkToFrom_close_eq box18679_5_gram15_run (by decide +kernel)

def box18679_5_gram11 : Tree 12 := .split 4 0x9284824082318143 3 9 (-65738790323292) box18679_5_gram12 box18679_5_gram15
private theorem box18679_5_gram11_checked : box18679_5_gram11.checkToFrom row18679Orientation.signs (fun _ => false) box18679_5_gram10_left = true :=
  Tree.checkToFrom_split_eq box18679_5_gram11_run box18679_5_gram11_left_eq box18679_5_gram11_right_eq box18679_5_gram12_checked box18679_5_gram15_checked

private def box18679_5_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18679_5_gram10_right.bind (run row18679Orientation.signs 12 0x63206084864282b686428240823181949174634274314231))).map Grid.toRows)
private def box18679_5_gram16_run0 : Option (Grid 12) := box18679_5_gram16_run0Rows.map Grid.ofRows
private theorem box18679_5_gram16_run0_eq : (box18679_5_gram10_right.bind (run row18679Orientation.signs 12 0x63206084864282b686428240823181949174634274314231)) = box18679_5_gram16_run0 := by decide +kernel

private theorem box18679_5_gram16_run : box18679_5_gram10_right.bind (run row18679Orientation.signs 12 0x63206084864282b686428240823181949174634274314231) = box18679_5_gram16_run0 :=
  box18679_5_gram16_run0_eq

private def box18679_5_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18679Orientation.signs box18679_5_gram16_run0 0 0 3 9 (-65738790323292) false).map Grid.toRows)
private def box18679_5_gram16_left : Option (Grid 12) := box18679_5_gram16_leftRows.map Grid.ofRows
private theorem box18679_5_gram16_left_eq : splitChild? row18679Orientation.signs box18679_5_gram16_run0 0 0 3 9 (-65738790323292) false = box18679_5_gram16_left := by decide +kernel

private def box18679_5_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18679Orientation.signs box18679_5_gram16_run0 0 0 3 9 (-65738790323292) true).map Grid.toRows)
private def box18679_5_gram16_right : Option (Grid 12) := box18679_5_gram16_rightRows.map Grid.ofRows
private theorem box18679_5_gram16_right_eq : splitChild? row18679Orientation.signs box18679_5_gram16_run0 0 0 3 9 (-65738790323292) true = box18679_5_gram16_right := by decide +kernel

private def box18679_5_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18679_5_gram16_left.bind (run row18679Orientation.signs 14 0x20b6b296b084b064b463926380436342604232414231403143214398))).map Grid.toRows)
private def box18679_5_gram17_run0 : Option (Grid 12) := box18679_5_gram17_run0Rows.map Grid.ofRows
private theorem box18679_5_gram17_run0_eq : (box18679_5_gram16_left.bind (run row18679Orientation.signs 14 0x20b6b296b084b064b463926380436342604232414231403143214398)) = box18679_5_gram17_run0 := by decide +kernel

private theorem box18679_5_gram17_run : box18679_5_gram16_left.bind (run row18679Orientation.signs 14 0x20b6b296b084b064b463926380436342604232414231403143214398) = box18679_5_gram17_run0 :=
  box18679_5_gram17_run0_eq

def box18679_5_gram17 : Tree 12 := .close 14 0x20b6b296b084b064b463926380436342604232414231403143214398
private theorem box18679_5_gram17_checked : box18679_5_gram17.checkToFrom row18679Orientation.signs (fun _ => false) box18679_5_gram16_left = true :=
  Tree.checkToFrom_close_eq box18679_5_gram17_run (by decide +kernel)

private def box18679_5_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18679_5_gram16_right.bind (run row18679Orientation.signs 5 0xb29882b6b29692649263))).map Grid.toRows)
private def box18679_5_gram18_run0 : Option (Grid 12) := box18679_5_gram18_run0Rows.map Grid.ofRows
private theorem box18679_5_gram18_run0_eq : (box18679_5_gram16_right.bind (run row18679Orientation.signs 5 0xb29882b6b29692649263)) = box18679_5_gram18_run0 := by decide +kernel

private theorem box18679_5_gram18_run : box18679_5_gram16_right.bind (run row18679Orientation.signs 5 0xb29882b6b29692649263) = box18679_5_gram18_run0 :=
  box18679_5_gram18_run0_eq

def box18679_5_gram18 : Tree 12 := .close 5 0xb29882b6b29692649263
private theorem box18679_5_gram18_checked : box18679_5_gram18.checkToFrom row18679Orientation.signs (fun _ => false) box18679_5_gram16_right = true :=
  Tree.checkToFrom_close_eq box18679_5_gram18_run (by decide +kernel)

def box18679_5_gram16 : Tree 12 := .split 12 0x63206084864282b686428240823181949174634274314231 3 9 (-65738790323292) box18679_5_gram17 box18679_5_gram18
private theorem box18679_5_gram16_checked : box18679_5_gram16.checkToFrom row18679Orientation.signs (fun _ => false) box18679_5_gram10_right = true :=
  Tree.checkToFrom_split_eq box18679_5_gram16_run box18679_5_gram16_left_eq box18679_5_gram16_right_eq box18679_5_gram17_checked box18679_5_gram18_checked

def box18679_5_gram10 : Tree 12 := .split 9 0x213032102153213032102153213032102130 3 4 (125253412774622) box18679_5_gram11 box18679_5_gram16
private theorem box18679_5_gram10_checked : box18679_5_gram10.checkToFrom row18679Orientation.signs (fun _ => false) box18679_5_gram0_right = true :=
  Tree.checkToFrom_split_eq box18679_5_gram10_run box18679_5_gram10_left_eq box18679_5_gram10_right_eq box18679_5_gram11_checked box18679_5_gram16_checked

def box18679_5_gram0 : Tree 12 := .split 15 0x823032102153321021303210215321303210908421536351438021303210 3 9 (-112494026408898) box18679_5_gram1 box18679_5_gram10
private theorem box18679_5_gram0_checked : box18679_5_gram0.checkToFrom row18679Orientation.signs (fun _ => false) box18679_5_start = true :=
  Tree.checkToFrom_split_eq box18679_5_gram0_run box18679_5_gram0_left_eq box18679_5_gram0_right_eq box18679_5_gram1_checked box18679_5_gram10_checked

def box18679_5 : CoherenceTree 12 := .box box18679_5_gram0

theorem box18679_5_checked : box18679_5.withAngles row18679Pattern row18679Orientation.signs row18679Cuts
    (fun _ _ => false) (205635062673177, 206004498580110) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row18679Pattern) (s := row18679Orientation.signs) (cuts := row18679Cuts)
    (finish := (fun _ _ => false)) (b := (205635062673177, 206004498580110)) (t := box18679_5_gram0)
    box18679_5_start_eq box18679_5_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
