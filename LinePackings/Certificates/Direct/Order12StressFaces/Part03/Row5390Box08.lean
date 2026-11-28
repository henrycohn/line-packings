module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part03.Row5390Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part03.Row5390Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 5390 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box5390_8_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row5390Pattern row5390Cuts (208221114021707, 208590549928640)))).map Grid.toRows)
private def box5390_8_start : Option (Grid 12) := box5390_8_startRows.map Grid.ofRows
private theorem box5390_8_start_eq : (some (angleStart row5390Pattern row5390Cuts (208221114021707, 208590549928640))) = box5390_8_start := by decide +kernel

private def box5390_8_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5390_8_start.bind (run row5390Orientation.signs 8 0x32612130321032612130321065a776b332612130321085bab7a8516332612130))).map Grid.toRows)
private def box5390_8_gram0_run0 : Option (Grid 12) := box5390_8_gram0_run0Rows.map Grid.ofRows
private theorem box5390_8_gram0_run0_eq : (box5390_8_start.bind (run row5390Orientation.signs 8 0x32612130321032612130321065a776b332612130321085bab7a8516332612130)) = box5390_8_gram0_run0 := by decide +kernel

private def box5390_8_gram0_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5390_8_gram0_run0.bind (run row5390Orientation.signs 8 0x32612130321032612130321065a776b3))).map Grid.toRows)
private def box5390_8_gram0_run8 : Option (Grid 12) := box5390_8_gram0_run8Rows.map Grid.ofRows
private theorem box5390_8_gram0_run8_eq : (box5390_8_gram0_run0.bind (run row5390Orientation.signs 8 0x32612130321032612130321065a776b3)) = box5390_8_gram0_run8 := by decide +kernel

private theorem box5390_8_gram0_run : box5390_8_start.bind (run row5390Orientation.signs 16 0x32612130321032612130321065a776b332612130321085bab7a8516332612130) = box5390_8_gram0_run8 :=
  run_from_eq row5390Orientation.signs 8 8 0x32612130321032612130321065a776b332612130321085bab7a8516332612130 box5390_8_gram0_run0_eq (box5390_8_gram0_run8_eq)

private def box5390_8_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5390Orientation.signs box5390_8_gram0_run8 0 0 5 6 (111124695434946) false).map Grid.toRows)
private def box5390_8_gram0_left : Option (Grid 12) := box5390_8_gram0_leftRows.map Grid.ofRows
private theorem box5390_8_gram0_left_eq : splitChild? row5390Orientation.signs box5390_8_gram0_run8 0 0 5 6 (111124695434946) false = box5390_8_gram0_left := by decide +kernel

private def box5390_8_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5390Orientation.signs box5390_8_gram0_run8 0 0 5 6 (111124695434946) true).map Grid.toRows)
private def box5390_8_gram0_right : Option (Grid 12) := box5390_8_gram0_rightRows.map Grid.ofRows
private theorem box5390_8_gram0_right_eq : splitChild? row5390Orientation.signs box5390_8_gram0_run8 0 0 5 6 (111124695434946) true = box5390_8_gram0_right := by decide +kernel

private def box5390_8_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5390_8_gram0_left.bind (run row5390Orientation.signs 2 0x82b5b265))).map Grid.toRows)
private def box5390_8_gram1_run0 : Option (Grid 12) := box5390_8_gram1_run0Rows.map Grid.ofRows
private theorem box5390_8_gram1_run0_eq : (box5390_8_gram0_left.bind (run row5390Orientation.signs 2 0x82b5b265)) = box5390_8_gram1_run0 := by decide +kernel

private theorem box5390_8_gram1_run : box5390_8_gram0_left.bind (run row5390Orientation.signs 2 0x82b5b265) = box5390_8_gram1_run0 :=
  box5390_8_gram1_run0_eq

private def box5390_8_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5390Orientation.signs box5390_8_gram1_run0 0 0 6 7 (106734966878637) false).map Grid.toRows)
private def box5390_8_gram1_left : Option (Grid 12) := box5390_8_gram1_leftRows.map Grid.ofRows
private theorem box5390_8_gram1_left_eq : splitChild? row5390Orientation.signs box5390_8_gram1_run0 0 0 6 7 (106734966878637) false = box5390_8_gram1_left := by decide +kernel

private def box5390_8_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5390Orientation.signs box5390_8_gram1_run0 0 0 6 7 (106734966878637) true).map Grid.toRows)
private def box5390_8_gram1_right : Option (Grid 12) := box5390_8_gram1_rightRows.map Grid.ofRows
private theorem box5390_8_gram1_right_eq : splitChild? row5390Orientation.signs box5390_8_gram1_run0 0 0 6 7 (106734966878637) true = box5390_8_gram1_right := by decide +kernel

private theorem box5390_8_gram2_run : box5390_8_gram1_left.bind (run row5390Orientation.signs 0 0x0) = box5390_8_gram1_left :=
  run_from_zero row5390Orientation.signs 0 box5390_8_gram1_left

private def box5390_8_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5390Orientation.signs box5390_8_gram1_left 0 0 5 6 (68856428459702) false).map Grid.toRows)
private def box5390_8_gram2_left : Option (Grid 12) := box5390_8_gram2_leftRows.map Grid.ofRows
private theorem box5390_8_gram2_left_eq : splitChild? row5390Orientation.signs box5390_8_gram1_left 0 0 5 6 (68856428459702) false = box5390_8_gram2_left := by decide +kernel

private def box5390_8_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5390Orientation.signs box5390_8_gram1_left 0 0 5 6 (68856428459702) true).map Grid.toRows)
private def box5390_8_gram2_right : Option (Grid 12) := box5390_8_gram2_rightRows.map Grid.ofRows
private theorem box5390_8_gram2_right_eq : splitChild? row5390Orientation.signs box5390_8_gram1_left 0 0 5 6 (68856428459702) true = box5390_8_gram2_right := by decide +kernel

private def box5390_8_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5390_8_gram2_left.bind (run row5390Orientation.signs 2 0xb652b265))).map Grid.toRows)
private def box5390_8_gram3_run0 : Option (Grid 12) := box5390_8_gram3_run0Rows.map Grid.ofRows
private theorem box5390_8_gram3_run0_eq : (box5390_8_gram2_left.bind (run row5390Orientation.signs 2 0xb652b265)) = box5390_8_gram3_run0 := by decide +kernel

private theorem box5390_8_gram3_run : box5390_8_gram2_left.bind (run row5390Orientation.signs 2 0xb652b265) = box5390_8_gram3_run0 :=
  box5390_8_gram3_run0_eq

def box5390_8_gram3 : Tree 12 := .close 2 0xb652b265
private theorem box5390_8_gram3_checked : box5390_8_gram3.checkToFrom row5390Orientation.signs (fun _ => false) box5390_8_gram2_left = true :=
  Tree.checkToFrom_close_eq box5390_8_gram3_run (by decide +kernel)

private def box5390_8_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5390_8_gram2_right.bind (run row5390Orientation.signs 8 0x6032321082ba97a550626032213032102130321082b5a29591659063b062603295612130857632b59365b2655162))).map Grid.toRows)
private def box5390_8_gram4_run0 : Option (Grid 12) := box5390_8_gram4_run0Rows.map Grid.ofRows
private theorem box5390_8_gram4_run0_eq : (box5390_8_gram2_right.bind (run row5390Orientation.signs 8 0x6032321082ba97a550626032213032102130321082b5a29591659063b062603295612130857632b59365b2655162)) = box5390_8_gram4_run0 := by decide +kernel

private def box5390_8_gram4_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5390_8_gram4_run0.bind (run row5390Orientation.signs 8 0x6032321082ba97a550626032213032102130321082b5a29591659063b062))).map Grid.toRows)
private def box5390_8_gram4_run8 : Option (Grid 12) := box5390_8_gram4_run8Rows.map Grid.ofRows
private theorem box5390_8_gram4_run8_eq : (box5390_8_gram4_run0.bind (run row5390Orientation.signs 8 0x6032321082ba97a550626032213032102130321082b5a29591659063b062)) = box5390_8_gram4_run8 := by decide +kernel

private def box5390_8_gram4_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5390_8_gram4_run8.bind (run row5390Orientation.signs 7 0x6032321082ba97a5506260322130))).map Grid.toRows)
private def box5390_8_gram4_run16 : Option (Grid 12) := box5390_8_gram4_run16Rows.map Grid.ofRows
private theorem box5390_8_gram4_run16_eq : (box5390_8_gram4_run8.bind (run row5390Orientation.signs 7 0x6032321082ba97a5506260322130)) = box5390_8_gram4_run16 := by decide +kernel

private theorem box5390_8_gram4_run : box5390_8_gram2_right.bind (run row5390Orientation.signs 23 0x6032321082ba97a550626032213032102130321082b5a29591659063b062603295612130857632b59365b2655162) = box5390_8_gram4_run16 :=
  run_from_eq row5390Orientation.signs 8 15 0x6032321082ba97a550626032213032102130321082b5a29591659063b062603295612130857632b59365b2655162 box5390_8_gram4_run0_eq (run_from_eq row5390Orientation.signs 8 7 0x6032321082ba97a550626032213032102130321082b5a29591659063b062 box5390_8_gram4_run8_eq (box5390_8_gram4_run16_eq))

private def box5390_8_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5390Orientation.signs box5390_8_gram4_run16 0 0 6 7 (68693792192202) false).map Grid.toRows)
private def box5390_8_gram4_left : Option (Grid 12) := box5390_8_gram4_leftRows.map Grid.ofRows
private theorem box5390_8_gram4_left_eq : splitChild? row5390Orientation.signs box5390_8_gram4_run16 0 0 6 7 (68693792192202) false = box5390_8_gram4_left := by decide +kernel

private def box5390_8_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5390Orientation.signs box5390_8_gram4_run16 0 0 6 7 (68693792192202) true).map Grid.toRows)
private def box5390_8_gram4_right : Option (Grid 12) := box5390_8_gram4_rightRows.map Grid.ofRows
private theorem box5390_8_gram4_right_eq : splitChild? row5390Orientation.signs box5390_8_gram4_run16 0 0 6 7 (68693792192202) true = box5390_8_gram4_right := by decide +kernel

private def box5390_8_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5390_8_gram4_left.bind (run row5390Orientation.signs 2 0x20636072))).map Grid.toRows)
private def box5390_8_gram5_run0 : Option (Grid 12) := box5390_8_gram5_run0Rows.map Grid.ofRows
private theorem box5390_8_gram5_run0_eq : (box5390_8_gram4_left.bind (run row5390Orientation.signs 2 0x20636072)) = box5390_8_gram5_run0 := by decide +kernel

private theorem box5390_8_gram5_run : box5390_8_gram4_left.bind (run row5390Orientation.signs 2 0x20636072) = box5390_8_gram5_run0 :=
  box5390_8_gram5_run0_eq

def box5390_8_gram5 : Tree 12 := .close 2 0x20636072
private theorem box5390_8_gram5_checked : box5390_8_gram5.checkToFrom row5390Orientation.signs (fun _ => false) box5390_8_gram4_left = true :=
  Tree.checkToFrom_close_eq box5390_8_gram5_run (by decide +kernel)

private def box5390_8_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5390_8_gram4_right.bind (run row5390Orientation.signs 6 0x819298729072827690769765))).map Grid.toRows)
private def box5390_8_gram6_run0 : Option (Grid 12) := box5390_8_gram6_run0Rows.map Grid.ofRows
private theorem box5390_8_gram6_run0_eq : (box5390_8_gram4_right.bind (run row5390Orientation.signs 6 0x819298729072827690769765)) = box5390_8_gram6_run0 := by decide +kernel

private theorem box5390_8_gram6_run : box5390_8_gram4_right.bind (run row5390Orientation.signs 6 0x819298729072827690769765) = box5390_8_gram6_run0 :=
  box5390_8_gram6_run0_eq

private def box5390_8_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5390Orientation.signs box5390_8_gram6_run0 0 0 5 6 (89990561947324) false).map Grid.toRows)
private def box5390_8_gram6_left : Option (Grid 12) := box5390_8_gram6_leftRows.map Grid.ofRows
private theorem box5390_8_gram6_left_eq : splitChild? row5390Orientation.signs box5390_8_gram6_run0 0 0 5 6 (89990561947324) false = box5390_8_gram6_left := by decide +kernel

private def box5390_8_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5390Orientation.signs box5390_8_gram6_run0 0 0 5 6 (89990561947324) true).map Grid.toRows)
private def box5390_8_gram6_right : Option (Grid 12) := box5390_8_gram6_rightRows.map Grid.ofRows
private theorem box5390_8_gram6_right_eq : splitChild? row5390Orientation.signs box5390_8_gram6_run0 0 0 5 6 (89990561947324) true = box5390_8_gram6_right := by decide +kernel

private def box5390_8_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5390_8_gram6_left.bind (run row5390Orientation.signs 8 0x20a5a275a07572633210a0b732b5a0636053a3b25362b06250626032b7502130a37632b5a675b765b265b0656053))).map Grid.toRows)
private def box5390_8_gram7_run0 : Option (Grid 12) := box5390_8_gram7_run0Rows.map Grid.ofRows
private theorem box5390_8_gram7_run0_eq : (box5390_8_gram6_left.bind (run row5390Orientation.signs 8 0x20a5a275a07572633210a0b732b5a0636053a3b25362b06250626032b7502130a37632b5a675b765b265b0656053)) = box5390_8_gram7_run0 := by decide +kernel

private def box5390_8_gram7_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5390_8_gram7_run0.bind (run row5390Orientation.signs 8 0x20a5a275a07572633210a0b732b5a0636053a3b25362b06250626032b750))).map Grid.toRows)
private def box5390_8_gram7_run8 : Option (Grid 12) := box5390_8_gram7_run8Rows.map Grid.ofRows
private theorem box5390_8_gram7_run8_eq : (box5390_8_gram7_run0.bind (run row5390Orientation.signs 8 0x20a5a275a07572633210a0b732b5a0636053a3b25362b06250626032b750)) = box5390_8_gram7_run8 := by decide +kernel

private def box5390_8_gram7_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5390_8_gram7_run8.bind (run row5390Orientation.signs 7 0x20a5a275a07572633210a0b732b5))).map Grid.toRows)
private def box5390_8_gram7_run16 : Option (Grid 12) := box5390_8_gram7_run16Rows.map Grid.ofRows
private theorem box5390_8_gram7_run16_eq : (box5390_8_gram7_run8.bind (run row5390Orientation.signs 7 0x20a5a275a07572633210a0b732b5)) = box5390_8_gram7_run16 := by decide +kernel

private theorem box5390_8_gram7_run : box5390_8_gram6_left.bind (run row5390Orientation.signs 23 0x20a5a275a07572633210a0b732b5a0636053a3b25362b06250626032b7502130a37632b5a675b765b265b0656053) = box5390_8_gram7_run16 :=
  run_from_eq row5390Orientation.signs 8 15 0x20a5a275a07572633210a0b732b5a0636053a3b25362b06250626032b7502130a37632b5a675b765b265b0656053 box5390_8_gram7_run0_eq (run_from_eq row5390Orientation.signs 8 7 0x20a5a275a07572633210a0b732b5a0636053a3b25362b06250626032b750 box5390_8_gram7_run8_eq (box5390_8_gram7_run16_eq))

def box5390_8_gram7 : Tree 12 := .close 23 0x20a5a275a07572633210a0b732b5a0636053a3b25362b06250626032b7502130a37632b5a675b765b265b0656053
private theorem box5390_8_gram7_checked : box5390_8_gram7.checkToFrom row5390Orientation.signs (fun _ => false) box5390_8_gram6_left = true :=
  Tree.checkToFrom_close_eq box5390_8_gram7_run (by decide +kernel)

private def box5390_8_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5390_8_gram6_right.bind (run row5390Orientation.signs 8 0x9182987298219750213082ba32b5b26591659065516250629561))).map Grid.toRows)
private def box5390_8_gram8_run0 : Option (Grid 12) := box5390_8_gram8_run0Rows.map Grid.ofRows
private theorem box5390_8_gram8_run0_eq : (box5390_8_gram6_right.bind (run row5390Orientation.signs 8 0x9182987298219750213082ba32b5b26591659065516250629561)) = box5390_8_gram8_run0 := by decide +kernel

private def box5390_8_gram8_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5390_8_gram8_run0.bind (run row5390Orientation.signs 5 0x91829872982197502130))).map Grid.toRows)
private def box5390_8_gram8_run8 : Option (Grid 12) := box5390_8_gram8_run8Rows.map Grid.ofRows
private theorem box5390_8_gram8_run8_eq : (box5390_8_gram8_run0.bind (run row5390Orientation.signs 5 0x91829872982197502130)) = box5390_8_gram8_run8 := by decide +kernel

private theorem box5390_8_gram8_run : box5390_8_gram6_right.bind (run row5390Orientation.signs 13 0x9182987298219750213082ba32b5b26591659065516250629561) = box5390_8_gram8_run8 :=
  run_from_eq row5390Orientation.signs 8 5 0x9182987298219750213082ba32b5b26591659065516250629561 box5390_8_gram8_run0_eq (box5390_8_gram8_run8_eq)

def box5390_8_gram8 : Tree 12 := .close 13 0x9182987298219750213082ba32b5b26591659065516250629561
private theorem box5390_8_gram8_checked : box5390_8_gram8.checkToFrom row5390Orientation.signs (fun _ => false) box5390_8_gram6_right = true :=
  Tree.checkToFrom_close_eq box5390_8_gram8_run (by decide +kernel)

def box5390_8_gram6 : Tree 12 := .split 6 0x819298729072827690769765 5 6 (89990561947324) box5390_8_gram7 box5390_8_gram8
private theorem box5390_8_gram6_checked : box5390_8_gram6.checkToFrom row5390Orientation.signs (fun _ => false) box5390_8_gram4_right = true :=
  Tree.checkToFrom_split_eq box5390_8_gram6_run box5390_8_gram6_left_eq box5390_8_gram6_right_eq box5390_8_gram7_checked box5390_8_gram8_checked

def box5390_8_gram4 : Tree 12 := .split 23 0x6032321082ba97a550626032213032102130321082b5a29591659063b062603295612130857632b59365b2655162 6 7 (68693792192202) box5390_8_gram5 box5390_8_gram6
private theorem box5390_8_gram4_checked : box5390_8_gram4.checkToFrom row5390Orientation.signs (fun _ => false) box5390_8_gram2_right = true :=
  Tree.checkToFrom_split_eq box5390_8_gram4_run box5390_8_gram4_left_eq box5390_8_gram4_right_eq box5390_8_gram5_checked box5390_8_gram6_checked

def box5390_8_gram2 : Tree 12 := .split 0 0x0 5 6 (68856428459702) box5390_8_gram3 box5390_8_gram4
private theorem box5390_8_gram2_checked : box5390_8_gram2.checkToFrom row5390Orientation.signs (fun _ => false) box5390_8_gram1_left = true :=
  Tree.checkToFrom_split_eq box5390_8_gram2_run box5390_8_gram2_left_eq box5390_8_gram2_right_eq box5390_8_gram3_checked box5390_8_gram4_checked

private def box5390_8_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5390_8_gram1_right.bind (run row5390Orientation.signs 8 0x3210218686736182826121308310321032b580628261803183702130b2a832b5706381628062603282618031837021303210b2a832b5816280628261803121303210b276a29570637682867281626032213095ba82b532b5b9328576b27682768672))).map Grid.toRows)
private def box5390_8_gram9_run0 : Option (Grid 12) := box5390_8_gram9_run0Rows.map Grid.ofRows
private theorem box5390_8_gram9_run0_eq : (box5390_8_gram1_right.bind (run row5390Orientation.signs 8 0x3210218686736182826121308310321032b580628261803183702130b2a832b5706381628062603282618031837021303210b2a832b5816280628261803121303210b276a29570637682867281626032213095ba82b532b5b9328576b27682768672)) = box5390_8_gram9_run0 := by decide +kernel

private def box5390_8_gram9_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5390_8_gram9_run0.bind (run row5390Orientation.signs 8 0x3210218686736182826121308310321032b580628261803183702130b2a832b5706381628062603282618031837021303210b2a832b5816280628261803121303210b276a295706376828672816260322130))).map Grid.toRows)
private def box5390_8_gram9_run8 : Option (Grid 12) := box5390_8_gram9_run8Rows.map Grid.ofRows
private theorem box5390_8_gram9_run8_eq : (box5390_8_gram9_run0.bind (run row5390Orientation.signs 8 0x3210218686736182826121308310321032b580628261803183702130b2a832b5706381628062603282618031837021303210b2a832b5816280628261803121303210b276a295706376828672816260322130)) = box5390_8_gram9_run8 := by decide +kernel

private def box5390_8_gram9_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5390_8_gram9_run8.bind (run row5390Orientation.signs 8 0x3210218686736182826121308310321032b580628261803183702130b2a832b5706381628062603282618031837021303210b2a832b5816280628261803121303210))).map Grid.toRows)
private def box5390_8_gram9_run16 : Option (Grid 12) := box5390_8_gram9_run16Rows.map Grid.ofRows
private theorem box5390_8_gram9_run16_eq : (box5390_8_gram9_run8.bind (run row5390Orientation.signs 8 0x3210218686736182826121308310321032b580628261803183702130b2a832b5706381628062603282618031837021303210b2a832b5816280628261803121303210)) = box5390_8_gram9_run16 := by decide +kernel

private def box5390_8_gram9_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5390_8_gram9_run16.bind (run row5390Orientation.signs 8 0x3210218686736182826121308310321032b580628261803183702130b2a832b5706381628062603282618031837021303210))).map Grid.toRows)
private def box5390_8_gram9_run24 : Option (Grid 12) := box5390_8_gram9_run24Rows.map Grid.ofRows
private theorem box5390_8_gram9_run24_eq : (box5390_8_gram9_run16.bind (run row5390Orientation.signs 8 0x3210218686736182826121308310321032b580628261803183702130b2a832b5706381628062603282618031837021303210)) = box5390_8_gram9_run24 := by decide +kernel

private def box5390_8_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5390_8_gram9_run24.bind (run row5390Orientation.signs 8 0x3210218686736182826121308310321032b580628261803183702130b2a832b57063))).map Grid.toRows)
private def box5390_8_gram9_run32 : Option (Grid 12) := box5390_8_gram9_run32Rows.map Grid.ofRows
private theorem box5390_8_gram9_run32_eq : (box5390_8_gram9_run24.bind (run row5390Orientation.signs 8 0x3210218686736182826121308310321032b580628261803183702130b2a832b57063)) = box5390_8_gram9_run32 := by decide +kernel

private def box5390_8_gram9_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5390_8_gram9_run32.bind (run row5390Orientation.signs 8 0x3210218686736182826121308310321032b5))).map Grid.toRows)
private def box5390_8_gram9_run40 : Option (Grid 12) := box5390_8_gram9_run40Rows.map Grid.ofRows
private theorem box5390_8_gram9_run40_eq : (box5390_8_gram9_run32.bind (run row5390Orientation.signs 8 0x3210218686736182826121308310321032b5)) = box5390_8_gram9_run40 := by decide +kernel

private def box5390_8_gram9_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5390_8_gram9_run40.bind (run row5390Orientation.signs 1 0x3210))).map Grid.toRows)
private def box5390_8_gram9_run48 : Option (Grid 12) := box5390_8_gram9_run48Rows.map Grid.ofRows
private theorem box5390_8_gram9_run48_eq : (box5390_8_gram9_run40.bind (run row5390Orientation.signs 1 0x3210)) = box5390_8_gram9_run48 := by decide +kernel

private theorem box5390_8_gram9_run : box5390_8_gram1_right.bind (run row5390Orientation.signs 49 0x3210218686736182826121308310321032b580628261803183702130b2a832b5706381628062603282618031837021303210b2a832b5816280628261803121303210b276a29570637682867281626032213095ba82b532b5b9328576b27682768672) = box5390_8_gram9_run48 :=
  run_from_eq row5390Orientation.signs 8 41 0x3210218686736182826121308310321032b580628261803183702130b2a832b5706381628062603282618031837021303210b2a832b5816280628261803121303210b276a29570637682867281626032213095ba82b532b5b9328576b27682768672 box5390_8_gram9_run0_eq (run_from_eq row5390Orientation.signs 8 33 0x3210218686736182826121308310321032b580628261803183702130b2a832b5706381628062603282618031837021303210b2a832b5816280628261803121303210b276a295706376828672816260322130 box5390_8_gram9_run8_eq (run_from_eq row5390Orientation.signs 8 25 0x3210218686736182826121308310321032b580628261803183702130b2a832b5706381628062603282618031837021303210b2a832b5816280628261803121303210 box5390_8_gram9_run16_eq (run_from_eq row5390Orientation.signs 8 17 0x3210218686736182826121308310321032b580628261803183702130b2a832b5706381628062603282618031837021303210 box5390_8_gram9_run24_eq (run_from_eq row5390Orientation.signs 8 9 0x3210218686736182826121308310321032b580628261803183702130b2a832b57063 box5390_8_gram9_run32_eq (run_from_eq row5390Orientation.signs 8 1 0x3210218686736182826121308310321032b5 box5390_8_gram9_run40_eq (box5390_8_gram9_run48_eq))))))

def box5390_8_gram9 : Tree 12 := .close 49 0x3210218686736182826121308310321032b580628261803183702130b2a832b5706381628062603282618031837021303210b2a832b5816280628261803121303210b276a29570637682867281626032213095ba82b532b5b9328576b27682768672
private theorem box5390_8_gram9_checked : box5390_8_gram9.checkToFrom row5390Orientation.signs (fun _ => false) box5390_8_gram1_right = true :=
  Tree.checkToFrom_close_eq box5390_8_gram9_run (by decide +kernel)

def box5390_8_gram1 : Tree 12 := .split 2 0x82b5b265 6 7 (106734966878637) box5390_8_gram2 box5390_8_gram9
private theorem box5390_8_gram1_checked : box5390_8_gram1.checkToFrom row5390Orientation.signs (fun _ => false) box5390_8_gram0_left = true :=
  Tree.checkToFrom_split_eq box5390_8_gram1_run box5390_8_gram1_left_eq box5390_8_gram1_right_eq box5390_8_gram2_checked box5390_8_gram9_checked

private def box5390_8_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5390_8_gram0_right.bind (run row5390Orientation.signs 8 0x509797a590635062603295615130321065a797659365506276526052603221303210))).map Grid.toRows)
private def box5390_8_gram10_run0 : Option (Grid 12) := box5390_8_gram10_run0Rows.map Grid.ofRows
private theorem box5390_8_gram10_run0_eq : (box5390_8_gram0_right.bind (run row5390Orientation.signs 8 0x509797a590635062603295615130321065a797659365506276526052603221303210)) = box5390_8_gram10_run0 := by decide +kernel

private def box5390_8_gram10_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5390_8_gram10_run0.bind (run row5390Orientation.signs 8 0x509797a590635062603295615130321065a7))).map Grid.toRows)
private def box5390_8_gram10_run8 : Option (Grid 12) := box5390_8_gram10_run8Rows.map Grid.ofRows
private theorem box5390_8_gram10_run8_eq : (box5390_8_gram10_run0.bind (run row5390Orientation.signs 8 0x509797a590635062603295615130321065a7)) = box5390_8_gram10_run8 := by decide +kernel

private def box5390_8_gram10_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5390_8_gram10_run8.bind (run row5390Orientation.signs 1 0x5097))).map Grid.toRows)
private def box5390_8_gram10_run16 : Option (Grid 12) := box5390_8_gram10_run16Rows.map Grid.ofRows
private theorem box5390_8_gram10_run16_eq : (box5390_8_gram10_run8.bind (run row5390Orientation.signs 1 0x5097)) = box5390_8_gram10_run16 := by decide +kernel

private theorem box5390_8_gram10_run : box5390_8_gram0_right.bind (run row5390Orientation.signs 17 0x509797a590635062603295615130321065a797659365506276526052603221303210) = box5390_8_gram10_run16 :=
  run_from_eq row5390Orientation.signs 8 9 0x509797a590635062603295615130321065a797659365506276526052603221303210 box5390_8_gram10_run0_eq (run_from_eq row5390Orientation.signs 8 1 0x509797a590635062603295615130321065a7 box5390_8_gram10_run8_eq (box5390_8_gram10_run16_eq))

def box5390_8_gram10 : Tree 12 := .close 17 0x509797a590635062603295615130321065a797659365506276526052603221303210
private theorem box5390_8_gram10_checked : box5390_8_gram10.checkToFrom row5390Orientation.signs (fun _ => false) box5390_8_gram0_right = true :=
  Tree.checkToFrom_close_eq box5390_8_gram10_run (by decide +kernel)

def box5390_8_gram0 : Tree 12 := .split 16 0x32612130321032612130321065a776b332612130321085bab7a8516332612130 5 6 (111124695434946) box5390_8_gram1 box5390_8_gram10
private theorem box5390_8_gram0_checked : box5390_8_gram0.checkToFrom row5390Orientation.signs (fun _ => false) box5390_8_start = true :=
  Tree.checkToFrom_split_eq box5390_8_gram0_run box5390_8_gram0_left_eq box5390_8_gram0_right_eq box5390_8_gram1_checked box5390_8_gram10_checked

def box5390_8 : CoherenceTree 12 := .box box5390_8_gram0

theorem box5390_8_checked : box5390_8.withAngles row5390Pattern row5390Orientation.signs row5390Cuts
    (fun _ _ => false) (208221114021707, 208590549928640) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row5390Pattern) (s := row5390Orientation.signs) (cuts := row5390Cuts)
    (finish := (fun _ _ => false)) (b := (208221114021707, 208590549928640)) (t := box5390_8_gram0)
    box5390_8_start_eq box5390_8_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
