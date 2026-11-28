module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part63.Row18679Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part63.Row18679Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 18679 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box18679_10_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row18679Pattern row18679Cuts (207482242207841, 207851678114774)))).map Grid.toRows)
private def box18679_10_start : Option (Grid 12) := box18679_10_startRows.map Grid.ofRows
private theorem box18679_10_start_eq : (some (angleStart row18679Pattern row18679Cuts (207482242207841, 207851678114774))) = box18679_10_start := by decide +kernel

private def box18679_10_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18679_10_start.bind (run row18679Orientation.signs 7 0x21303210b4982153635195314380))).map Grid.toRows)
private def box18679_10_gram0_run0 : Option (Grid 12) := box18679_10_gram0_run0Rows.map Grid.ofRows
private theorem box18679_10_gram0_run0_eq : (box18679_10_start.bind (run row18679Orientation.signs 7 0x21303210b4982153635195314380)) = box18679_10_gram0_run0 := by decide +kernel

private theorem box18679_10_gram0_run : box18679_10_start.bind (run row18679Orientation.signs 7 0x21303210b4982153635195314380) = box18679_10_gram0_run0 :=
  box18679_10_gram0_run0_eq

private def box18679_10_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18679Orientation.signs box18679_10_gram0_run0 0 0 3 9 (-116128698489512) false).map Grid.toRows)
private def box18679_10_gram0_left : Option (Grid 12) := box18679_10_gram0_leftRows.map Grid.ofRows
private theorem box18679_10_gram0_left_eq : splitChild? row18679Orientation.signs box18679_10_gram0_run0 0 0 3 9 (-116128698489512) false = box18679_10_gram0_left := by decide +kernel

private def box18679_10_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18679Orientation.signs box18679_10_gram0_run0 0 0 3 9 (-116128698489512) true).map Grid.toRows)
private def box18679_10_gram0_right : Option (Grid 12) := box18679_10_gram0_rightRows.map Grid.ofRows
private theorem box18679_10_gram0_right_eq : splitChild? row18679Orientation.signs box18679_10_gram0_run0 0 0 3 9 (-116128698489512) true = box18679_10_gram0_right := by decide +kernel

private def box18679_10_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18679_10_gram0_left.bind (run row18679Orientation.signs 9 0x823182302130321063978193908321533210))).map Grid.toRows)
private def box18679_10_gram1_run0 : Option (Grid 12) := box18679_10_gram1_run0Rows.map Grid.ofRows
private theorem box18679_10_gram1_run0_eq : (box18679_10_gram0_left.bind (run row18679Orientation.signs 9 0x823182302130321063978193908321533210)) = box18679_10_gram1_run0 := by decide +kernel

private theorem box18679_10_gram1_run : box18679_10_gram0_left.bind (run row18679Orientation.signs 9 0x823182302130321063978193908321533210) = box18679_10_gram1_run0 :=
  box18679_10_gram1_run0_eq

private def box18679_10_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18679Orientation.signs box18679_10_gram1_run0 0 0 3 9 (-161990188302143) false).map Grid.toRows)
private def box18679_10_gram1_left : Option (Grid 12) := box18679_10_gram1_leftRows.map Grid.ofRows
private theorem box18679_10_gram1_left_eq : splitChild? row18679Orientation.signs box18679_10_gram1_run0 0 0 3 9 (-161990188302143) false = box18679_10_gram1_left := by decide +kernel

private def box18679_10_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18679Orientation.signs box18679_10_gram1_run0 0 0 3 9 (-161990188302143) true).map Grid.toRows)
private def box18679_10_gram1_right : Option (Grid 12) := box18679_10_gram1_rightRows.map Grid.ofRows
private theorem box18679_10_gram1_right_eq : splitChild? row18679Orientation.signs box18679_10_gram1_run0 0 0 3 9 (-161990188302143) true = box18679_10_gram1_right := by decide +kernel

private def box18679_10_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18679_10_gram1_left.bind (run row18679Orientation.signs 1 0x9043))).map Grid.toRows)
private def box18679_10_gram2_run0 : Option (Grid 12) := box18679_10_gram2_run0Rows.map Grid.ofRows
private theorem box18679_10_gram2_run0_eq : (box18679_10_gram1_left.bind (run row18679Orientation.signs 1 0x9043)) = box18679_10_gram2_run0 := by decide +kernel

private theorem box18679_10_gram2_run : box18679_10_gram1_left.bind (run row18679Orientation.signs 1 0x9043) = box18679_10_gram2_run0 :=
  box18679_10_gram2_run0_eq

def box18679_10_gram2 : Tree 12 := .close 1 0x9043
private theorem box18679_10_gram2_checked : box18679_10_gram2.checkToFrom row18679Orientation.signs (fun _ => false) box18679_10_gram1_left = true :=
  Tree.checkToFrom_close_eq box18679_10_gram2_run (by decide +kernel)

private theorem box18679_10_gram3_run : box18679_10_gram1_right.bind (run row18679Orientation.signs 0 0x0) = box18679_10_gram1_right :=
  run_from_zero row18679Orientation.signs 0 box18679_10_gram1_right

private def box18679_10_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18679Orientation.signs box18679_10_gram1_right 0 0 3 4 (90064852043466) false).map Grid.toRows)
private def box18679_10_gram3_left : Option (Grid 12) := box18679_10_gram3_leftRows.map Grid.ofRows
private theorem box18679_10_gram3_left_eq : splitChild? row18679Orientation.signs box18679_10_gram1_right 0 0 3 4 (90064852043466) false = box18679_10_gram3_left := by decide +kernel

private def box18679_10_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18679Orientation.signs box18679_10_gram1_right 0 0 3 4 (90064852043466) true).map Grid.toRows)
private def box18679_10_gram3_right : Option (Grid 12) := box18679_10_gram3_rightRows.map Grid.ofRows
private theorem box18679_10_gram3_right_eq : splitChild? row18679Orientation.signs box18679_10_gram1_right 0 0 3 4 (90064852043466) true = box18679_10_gram3_right := by decide +kernel

private def box18679_10_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18679_10_gram3_left.bind (run row18679Orientation.signs 31 0x9284908481438043605285414031502143808240324021302153403143803240403143808043653254324031438081438043403143808043543140313240))).map Grid.toRows)
private def box18679_10_gram4_run0 : Option (Grid 12) := box18679_10_gram4_run0Rows.map Grid.ofRows
private theorem box18679_10_gram4_run0_eq : (box18679_10_gram3_left.bind (run row18679Orientation.signs 31 0x9284908481438043605285414031502143808240324021302153403143803240403143808043653254324031438081438043403143808043543140313240)) = box18679_10_gram4_run0 := by decide +kernel

private theorem box18679_10_gram4_run : box18679_10_gram3_left.bind (run row18679Orientation.signs 31 0x9284908481438043605285414031502143808240324021302153403143803240403143808043653254324031438081438043403143808043543140313240) = box18679_10_gram4_run0 :=
  box18679_10_gram4_run0_eq

private def box18679_10_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18679Orientation.signs box18679_10_gram4_run0 0 0 3 9 (-139059443395828) false).map Grid.toRows)
private def box18679_10_gram4_left : Option (Grid 12) := box18679_10_gram4_leftRows.map Grid.ofRows
private theorem box18679_10_gram4_left_eq : splitChild? row18679Orientation.signs box18679_10_gram4_run0 0 0 3 9 (-139059443395828) false = box18679_10_gram4_left := by decide +kernel

private def box18679_10_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18679Orientation.signs box18679_10_gram4_run0 0 0 3 9 (-139059443395828) true).map Grid.toRows)
private def box18679_10_gram4_right : Option (Grid 12) := box18679_10_gram4_rightRows.map Grid.ofRows
private theorem box18679_10_gram4_right_eq : splitChild? row18679Orientation.signs box18679_10_gram4_run0 0 0 3 9 (-139059443395828) true = box18679_10_gram4_right := by decide +kernel

private def box18679_10_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18679_10_gram4_left.bind (run row18679Orientation.signs 32 0xb432b391b29132919261b92142b0b290b980b480438092804280913021309820b310321092b890b8b198b09882b621b692767293b06286917691b291b0619031803172309130b1986084819370939183908392538691953190319130))).map Grid.toRows)
private def box18679_10_gram5_run0 : Option (Grid 12) := box18679_10_gram5_run0Rows.map Grid.ofRows
private theorem box18679_10_gram5_run0_eq : (box18679_10_gram4_left.bind (run row18679Orientation.signs 32 0xb432b391b29132919261b92142b0b290b980b480438092804280913021309820b310321092b890b8b198b09882b621b692767293b06286917691b291b0619031803172309130b1986084819370939183908392538691953190319130)) = box18679_10_gram5_run0 := by decide +kernel

private def box18679_10_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18679_10_gram5_run0.bind (run row18679Orientation.signs 14 0xb432b391b29132919261b92142b0b290b980b4804380928042809130))).map Grid.toRows)
private def box18679_10_gram5_run32 : Option (Grid 12) := box18679_10_gram5_run32Rows.map Grid.ofRows
private theorem box18679_10_gram5_run32_eq : (box18679_10_gram5_run0.bind (run row18679Orientation.signs 14 0xb432b391b29132919261b92142b0b290b980b4804380928042809130)) = box18679_10_gram5_run32 := by decide +kernel

private theorem box18679_10_gram5_run : box18679_10_gram4_left.bind (run row18679Orientation.signs 46 0xb432b391b29132919261b92142b0b290b980b480438092804280913021309820b310321092b890b8b198b09882b621b692767293b06286917691b291b0619031803172309130b1986084819370939183908392538691953190319130) = box18679_10_gram5_run32 :=
  run_from_eq row18679Orientation.signs 32 14 0xb432b391b29132919261b92142b0b290b980b480438092804280913021309820b310321092b890b8b198b09882b621b692767293b06286917691b291b0619031803172309130b1986084819370939183908392538691953190319130 box18679_10_gram5_run0_eq (box18679_10_gram5_run32_eq)

def box18679_10_gram5 : Tree 12 := .close 46 0xb432b391b29132919261b92142b0b290b980b480438092804280913021309820b310321092b890b8b198b09882b621b692767293b06286917691b291b0619031803172309130b1986084819370939183908392538691953190319130
private theorem box18679_10_gram5_checked : box18679_10_gram5.checkToFrom row18679Orientation.signs (fun _ => false) box18679_10_gram4_left = true :=
  Tree.checkToFrom_close_eq box18679_10_gram5_run (by decide +kernel)

private def box18679_10_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18679_10_gram4_right.bind (run row18679Orientation.signs 3 0x769370938642))).map Grid.toRows)
private def box18679_10_gram6_run0 : Option (Grid 12) := box18679_10_gram6_run0Rows.map Grid.ofRows
private theorem box18679_10_gram6_run0_eq : (box18679_10_gram4_right.bind (run row18679Orientation.signs 3 0x769370938642)) = box18679_10_gram6_run0 := by decide +kernel

private theorem box18679_10_gram6_run : box18679_10_gram4_right.bind (run row18679Orientation.signs 3 0x769370938642) = box18679_10_gram6_run0 :=
  box18679_10_gram6_run0_eq

private def box18679_10_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18679Orientation.signs box18679_10_gram6_run0 0 0 3 4 (70814330043853) false).map Grid.toRows)
private def box18679_10_gram6_left : Option (Grid 12) := box18679_10_gram6_leftRows.map Grid.ofRows
private theorem box18679_10_gram6_left_eq : splitChild? row18679Orientation.signs box18679_10_gram6_run0 0 0 3 4 (70814330043853) false = box18679_10_gram6_left := by decide +kernel

private def box18679_10_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18679Orientation.signs box18679_10_gram6_run0 0 0 3 4 (70814330043853) true).map Grid.toRows)
private def box18679_10_gram6_right : Option (Grid 12) := box18679_10_gram6_rightRows.map Grid.ofRows
private theorem box18679_10_gram6_right_eq : splitChild? row18679Orientation.signs box18679_10_gram6_run0 0 0 3 4 (70814330043853) true = box18679_10_gram6_right := by decide +kernel

private def box18679_10_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18679_10_gram6_left.bind (run row18679Orientation.signs 17 0xb480b420b0984296b06292b8b298b265908460844083926382438043653263413240))).map Grid.toRows)
private def box18679_10_gram7_run0 : Option (Grid 12) := box18679_10_gram7_run0Rows.map Grid.ofRows
private theorem box18679_10_gram7_run0_eq : (box18679_10_gram6_left.bind (run row18679Orientation.signs 17 0xb480b420b0984296b06292b8b298b265908460844083926382438043653263413240)) = box18679_10_gram7_run0 := by decide +kernel

private theorem box18679_10_gram7_run : box18679_10_gram6_left.bind (run row18679Orientation.signs 17 0xb480b420b0984296b06292b8b298b265908460844083926382438043653263413240) = box18679_10_gram7_run0 :=
  box18679_10_gram7_run0_eq

def box18679_10_gram7 : Tree 12 := .close 17 0xb480b420b0984296b06292b8b298b265908460844083926382438043653263413240
private theorem box18679_10_gram7_checked : box18679_10_gram7.checkToFrom row18679Orientation.signs (fun _ => false) box18679_10_gram6_left = true :=
  Tree.checkToFrom_close_eq box18679_10_gram7_run (by decide +kernel)

private def box18679_10_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18679_10_gram6_right.bind (run row18679Orientation.signs 26 0x312021969263639292b8b29882b69276b26572939263b5626532869176918240724032407230b598914381439532403132407430))).map Grid.toRows)
private def box18679_10_gram8_run0 : Option (Grid 12) := box18679_10_gram8_run0Rows.map Grid.ofRows
private theorem box18679_10_gram8_run0_eq : (box18679_10_gram6_right.bind (run row18679Orientation.signs 26 0x312021969263639292b8b29882b69276b26572939263b5626532869176918240724032407230b598914381439532403132407430)) = box18679_10_gram8_run0 := by decide +kernel

private theorem box18679_10_gram8_run : box18679_10_gram6_right.bind (run row18679Orientation.signs 26 0x312021969263639292b8b29882b69276b26572939263b5626532869176918240724032407230b598914381439532403132407430) = box18679_10_gram8_run0 :=
  box18679_10_gram8_run0_eq

def box18679_10_gram8 : Tree 12 := .close 26 0x312021969263639292b8b29882b69276b26572939263b5626532869176918240724032407230b598914381439532403132407430
private theorem box18679_10_gram8_checked : box18679_10_gram8.checkToFrom row18679Orientation.signs (fun _ => false) box18679_10_gram6_right = true :=
  Tree.checkToFrom_close_eq box18679_10_gram8_run (by decide +kernel)

def box18679_10_gram6 : Tree 12 := .split 3 0x769370938642 3 4 (70814330043853) box18679_10_gram7 box18679_10_gram8
private theorem box18679_10_gram6_checked : box18679_10_gram6.checkToFrom row18679Orientation.signs (fun _ => false) box18679_10_gram4_right = true :=
  Tree.checkToFrom_split_eq box18679_10_gram6_run box18679_10_gram6_left_eq box18679_10_gram6_right_eq box18679_10_gram7_checked box18679_10_gram8_checked

def box18679_10_gram4 : Tree 12 := .split 31 0x9284908481438043605285414031502143808240324021302153403143803240403143808043653254324031438081438043403143808043543140313240 3 9 (-139059443395828) box18679_10_gram5 box18679_10_gram6
private theorem box18679_10_gram4_checked : box18679_10_gram4.checkToFrom row18679Orientation.signs (fun _ => false) box18679_10_gram3_left = true :=
  Tree.checkToFrom_split_eq box18679_10_gram4_run box18679_10_gram4_left_eq box18679_10_gram4_right_eq box18679_10_gram5_checked box18679_10_gram6_checked

private def box18679_10_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18679_10_gram3_right.bind (run row18679Orientation.signs 1 0x9043))).map Grid.toRows)
private def box18679_10_gram9_run0 : Option (Grid 12) := box18679_10_gram9_run0Rows.map Grid.ofRows
private theorem box18679_10_gram9_run0_eq : (box18679_10_gram3_right.bind (run row18679Orientation.signs 1 0x9043)) = box18679_10_gram9_run0 := by decide +kernel

private theorem box18679_10_gram9_run : box18679_10_gram3_right.bind (run row18679Orientation.signs 1 0x9043) = box18679_10_gram9_run0 :=
  box18679_10_gram9_run0_eq

def box18679_10_gram9 : Tree 12 := .close 1 0x9043
private theorem box18679_10_gram9_checked : box18679_10_gram9.checkToFrom row18679Orientation.signs (fun _ => false) box18679_10_gram3_right = true :=
  Tree.checkToFrom_close_eq box18679_10_gram9_run (by decide +kernel)

def box18679_10_gram3 : Tree 12 := .split 0 0x0 3 4 (90064852043466) box18679_10_gram4 box18679_10_gram9
private theorem box18679_10_gram3_checked : box18679_10_gram3.checkToFrom row18679Orientation.signs (fun _ => false) box18679_10_gram1_right = true :=
  Tree.checkToFrom_split_eq box18679_10_gram3_run box18679_10_gram3_left_eq box18679_10_gram3_right_eq box18679_10_gram4_checked box18679_10_gram9_checked

def box18679_10_gram1 : Tree 12 := .split 9 0x823182302130321063978193908321533210 3 9 (-161990188302143) box18679_10_gram2 box18679_10_gram3
private theorem box18679_10_gram1_checked : box18679_10_gram1.checkToFrom row18679Orientation.signs (fun _ => false) box18679_10_gram0_left = true :=
  Tree.checkToFrom_split_eq box18679_10_gram1_run box18679_10_gram1_left_eq box18679_10_gram1_right_eq box18679_10_gram2_checked box18679_10_gram3_checked

private def box18679_10_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18679_10_gram0_right.bind (run row18679Orientation.signs 18 0x213032102153823021303210215321303210215321303210215321303210215321303210))).map Grid.toRows)
private def box18679_10_gram10_run0 : Option (Grid 12) := box18679_10_gram10_run0Rows.map Grid.ofRows
private theorem box18679_10_gram10_run0_eq : (box18679_10_gram0_right.bind (run row18679Orientation.signs 18 0x213032102153823021303210215321303210215321303210215321303210215321303210)) = box18679_10_gram10_run0 := by decide +kernel

private theorem box18679_10_gram10_run : box18679_10_gram0_right.bind (run row18679Orientation.signs 18 0x213032102153823021303210215321303210215321303210215321303210215321303210) = box18679_10_gram10_run0 :=
  box18679_10_gram10_run0_eq

private def box18679_10_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18679Orientation.signs box18679_10_gram10_run0 0 0 3 4 (126913955578578) false).map Grid.toRows)
private def box18679_10_gram10_left : Option (Grid 12) := box18679_10_gram10_leftRows.map Grid.ofRows
private theorem box18679_10_gram10_left_eq : splitChild? row18679Orientation.signs box18679_10_gram10_run0 0 0 3 4 (126913955578578) false = box18679_10_gram10_left := by decide +kernel

private def box18679_10_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18679Orientation.signs box18679_10_gram10_run0 0 0 3 4 (126913955578578) true).map Grid.toRows)
private def box18679_10_gram10_right : Option (Grid 12) := box18679_10_gram10_rightRows.map Grid.ofRows
private theorem box18679_10_gram10_right_eq : splitChild? row18679Orientation.signs box18679_10_gram10_run0 0 0 3 4 (126913955578578) true = box18679_10_gram10_right := by decide +kernel

private def box18679_10_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18679_10_gram10_left.bind (run row18679Orientation.signs 4 0x9284824082318143))).map Grid.toRows)
private def box18679_10_gram11_run0 : Option (Grid 12) := box18679_10_gram11_run0Rows.map Grid.ofRows
private theorem box18679_10_gram11_run0_eq : (box18679_10_gram10_left.bind (run row18679Orientation.signs 4 0x9284824082318143)) = box18679_10_gram11_run0 := by decide +kernel

private theorem box18679_10_gram11_run : box18679_10_gram10_left.bind (run row18679Orientation.signs 4 0x9284824082318143) = box18679_10_gram11_run0 :=
  box18679_10_gram11_run0_eq

private def box18679_10_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18679Orientation.signs box18679_10_gram11_run0 0 0 3 9 (-70267208676881) false).map Grid.toRows)
private def box18679_10_gram11_left : Option (Grid 12) := box18679_10_gram11_leftRows.map Grid.ofRows
private theorem box18679_10_gram11_left_eq : splitChild? row18679Orientation.signs box18679_10_gram11_run0 0 0 3 9 (-70267208676881) false = box18679_10_gram11_left := by decide +kernel

private def box18679_10_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18679Orientation.signs box18679_10_gram11_run0 0 0 3 9 (-70267208676881) true).map Grid.toRows)
private def box18679_10_gram11_right : Option (Grid 12) := box18679_10_gram11_rightRows.map Grid.ofRows
private theorem box18679_10_gram11_right_eq : splitChild? row18679Orientation.signs box18679_10_gram11_run0 0 0 3 9 (-70267208676881) true = box18679_10_gram11_right := by decide +kernel

private theorem box18679_10_gram12_run : box18679_10_gram11_left.bind (run row18679Orientation.signs 0 0x0) = box18679_10_gram11_left :=
  run_from_zero row18679Orientation.signs 0 box18679_10_gram11_left

private def box18679_10_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18679Orientation.signs box18679_10_gram11_left 0 0 3 4 (87608609857980) false).map Grid.toRows)
private def box18679_10_gram12_left : Option (Grid 12) := box18679_10_gram12_leftRows.map Grid.ofRows
private theorem box18679_10_gram12_left_eq : splitChild? row18679Orientation.signs box18679_10_gram11_left 0 0 3 4 (87608609857980) false = box18679_10_gram12_left := by decide +kernel

private def box18679_10_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18679Orientation.signs box18679_10_gram11_left 0 0 3 4 (87608609857980) true).map Grid.toRows)
private def box18679_10_gram12_right : Option (Grid 12) := box18679_10_gram12_rightRows.map Grid.ofRows
private theorem box18679_10_gram12_right_eq : splitChild? row18679Orientation.signs box18679_10_gram11_left 0 0 3 4 (87608609857980) true = box18679_10_gram12_right := by decide +kernel

private def box18679_10_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18679_10_gram12_left.bind (run row18679Orientation.signs 13 0x4380824032402130917440314380324074308143804363414031))).map Grid.toRows)
private def box18679_10_gram13_run0 : Option (Grid 12) := box18679_10_gram13_run0Rows.map Grid.ofRows
private theorem box18679_10_gram13_run0_eq : (box18679_10_gram12_left.bind (run row18679Orientation.signs 13 0x4380824032402130917440314380324074308143804363414031)) = box18679_10_gram13_run0 := by decide +kernel

private theorem box18679_10_gram13_run : box18679_10_gram12_left.bind (run row18679Orientation.signs 13 0x4380824032402130917440314380324074308143804363414031) = box18679_10_gram13_run0 :=
  box18679_10_gram13_run0_eq

private def box18679_10_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18679Orientation.signs box18679_10_gram13_run0 0 0 3 9 (-93197953583197) false).map Grid.toRows)
private def box18679_10_gram13_left : Option (Grid 12) := box18679_10_gram13_leftRows.map Grid.ofRows
private theorem box18679_10_gram13_left_eq : splitChild? row18679Orientation.signs box18679_10_gram13_run0 0 0 3 9 (-93197953583197) false = box18679_10_gram13_left := by decide +kernel

private def box18679_10_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18679Orientation.signs box18679_10_gram13_run0 0 0 3 9 (-93197953583197) true).map Grid.toRows)
private def box18679_10_gram13_right : Option (Grid 12) := box18679_10_gram13_rightRows.map Grid.ofRows
private theorem box18679_10_gram13_right_eq : splitChild? row18679Orientation.signs box18679_10_gram13_run0 0 0 3 9 (-93197953583197) true = box18679_10_gram13_right := by decide +kernel

private theorem box18679_10_gram14_run : box18679_10_gram13_left.bind (run row18679Orientation.signs 0 0x0) = box18679_10_gram13_left :=
  run_from_zero row18679Orientation.signs 0 box18679_10_gram13_left

private def box18679_10_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18679Orientation.signs box18679_10_gram13_left 0 0 3 4 (70054581579470) false).map Grid.toRows)
private def box18679_10_gram14_left : Option (Grid 12) := box18679_10_gram14_leftRows.map Grid.ofRows
private theorem box18679_10_gram14_left_eq : splitChild? row18679Orientation.signs box18679_10_gram13_left 0 0 3 4 (70054581579470) false = box18679_10_gram14_left := by decide +kernel

private def box18679_10_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18679Orientation.signs box18679_10_gram13_left 0 0 3 4 (70054581579470) true).map Grid.toRows)
private def box18679_10_gram14_right : Option (Grid 12) := box18679_10_gram14_rightRows.map Grid.ofRows
private theorem box18679_10_gram14_right_eq : splitChild? row18679Orientation.signs box18679_10_gram13_left 0 0 3 4 (70054581579470) true = box18679_10_gram14_right := by decide +kernel

private def box18679_10_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18679_10_gram14_left.bind (run row18679Orientation.signs 13 0x42804230431082b992b8b2983296639440839263824363413240))).map Grid.toRows)
private def box18679_10_gram15_run0 : Option (Grid 12) := box18679_10_gram15_run0Rows.map Grid.ofRows
private theorem box18679_10_gram15_run0_eq : (box18679_10_gram14_left.bind (run row18679Orientation.signs 13 0x42804230431082b992b8b2983296639440839263824363413240)) = box18679_10_gram15_run0 := by decide +kernel

private theorem box18679_10_gram15_run : box18679_10_gram14_left.bind (run row18679Orientation.signs 13 0x42804230431082b992b8b2983296639440839263824363413240) = box18679_10_gram15_run0 :=
  box18679_10_gram15_run0_eq

def box18679_10_gram15 : Tree 12 := .close 13 0x42804230431082b992b8b2983296639440839263824363413240
private theorem box18679_10_gram15_checked : box18679_10_gram15.checkToFrom row18679Orientation.signs (fun _ => false) box18679_10_gram14_left = true :=
  Tree.checkToFrom_close_eq box18679_10_gram15_run (by decide +kernel)

private def box18679_10_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18679_10_gram14_right.bind (run row18679Orientation.signs 23 0x32103296219663848692913292b8b29882b6b26592638642653263212130b5982143953285418240324054324031))).map Grid.toRows)
private def box18679_10_gram16_run0 : Option (Grid 12) := box18679_10_gram16_run0Rows.map Grid.ofRows
private theorem box18679_10_gram16_run0_eq : (box18679_10_gram14_right.bind (run row18679Orientation.signs 23 0x32103296219663848692913292b8b29882b6b26592638642653263212130b5982143953285418240324054324031)) = box18679_10_gram16_run0 := by decide +kernel

private theorem box18679_10_gram16_run : box18679_10_gram14_right.bind (run row18679Orientation.signs 23 0x32103296219663848692913292b8b29882b6b26592638642653263212130b5982143953285418240324054324031) = box18679_10_gram16_run0 :=
  box18679_10_gram16_run0_eq

def box18679_10_gram16 : Tree 12 := .close 23 0x32103296219663848692913292b8b29882b6b26592638642653263212130b5982143953285418240324054324031
private theorem box18679_10_gram16_checked : box18679_10_gram16.checkToFrom row18679Orientation.signs (fun _ => false) box18679_10_gram14_right = true :=
  Tree.checkToFrom_close_eq box18679_10_gram16_run (by decide +kernel)

def box18679_10_gram14 : Tree 12 := .split 0 0x0 3 4 (70054581579470) box18679_10_gram15 box18679_10_gram16
private theorem box18679_10_gram14_checked : box18679_10_gram14.checkToFrom row18679Orientation.signs (fun _ => false) box18679_10_gram13_left = true :=
  Tree.checkToFrom_split_eq box18679_10_gram14_run box18679_10_gram14_left_eq box18679_10_gram14_right_eq box18679_10_gram15_checked box18679_10_gram16_checked

private def box18679_10_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18679_10_gram13_right.bind (run row18679Orientation.signs 12 0x926392436392936263212130321042962196918392639243))).map Grid.toRows)
private def box18679_10_gram17_run0 : Option (Grid 12) := box18679_10_gram17_run0Rows.map Grid.ofRows
private theorem box18679_10_gram17_run0_eq : (box18679_10_gram13_right.bind (run row18679Orientation.signs 12 0x926392436392936263212130321042962196918392639243)) = box18679_10_gram17_run0 := by decide +kernel

private theorem box18679_10_gram17_run : box18679_10_gram13_right.bind (run row18679Orientation.signs 12 0x926392436392936263212130321042962196918392639243) = box18679_10_gram17_run0 :=
  box18679_10_gram17_run0_eq

def box18679_10_gram17 : Tree 12 := .close 12 0x926392436392936263212130321042962196918392639243
private theorem box18679_10_gram17_checked : box18679_10_gram17.checkToFrom row18679Orientation.signs (fun _ => false) box18679_10_gram13_right = true :=
  Tree.checkToFrom_close_eq box18679_10_gram17_run (by decide +kernel)

def box18679_10_gram13 : Tree 12 := .split 13 0x4380824032402130917440314380324074308143804363414031 3 9 (-93197953583197) box18679_10_gram14 box18679_10_gram17
private theorem box18679_10_gram13_checked : box18679_10_gram13.checkToFrom row18679Orientation.signs (fun _ => false) box18679_10_gram12_left = true :=
  Tree.checkToFrom_split_eq box18679_10_gram13_run box18679_10_gram13_left_eq box18679_10_gram13_right_eq box18679_10_gram14_checked box18679_10_gram17_checked

private def box18679_10_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18679_10_gram12_right.bind (run row18679Orientation.signs 4 0x2130824032404031))).map Grid.toRows)
private def box18679_10_gram18_run0 : Option (Grid 12) := box18679_10_gram18_run0Rows.map Grid.ofRows
private theorem box18679_10_gram18_run0_eq : (box18679_10_gram12_right.bind (run row18679Orientation.signs 4 0x2130824032404031)) = box18679_10_gram18_run0 := by decide +kernel

private theorem box18679_10_gram18_run : box18679_10_gram12_right.bind (run row18679Orientation.signs 4 0x2130824032404031) = box18679_10_gram18_run0 :=
  box18679_10_gram18_run0_eq

private def box18679_10_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18679Orientation.signs box18679_10_gram18_run0 0 0 3 9 (-93197953583197) false).map Grid.toRows)
private def box18679_10_gram18_left : Option (Grid 12) := box18679_10_gram18_leftRows.map Grid.ofRows
private theorem box18679_10_gram18_left_eq : splitChild? row18679Orientation.signs box18679_10_gram18_run0 0 0 3 9 (-93197953583197) false = box18679_10_gram18_left := by decide +kernel

private def box18679_10_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18679Orientation.signs box18679_10_gram18_run0 0 0 3 9 (-93197953583197) true).map Grid.toRows)
private def box18679_10_gram18_right : Option (Grid 12) := box18679_10_gram18_rightRows.map Grid.ofRows
private theorem box18679_10_gram18_right_eq : splitChild? row18679Orientation.signs box18679_10_gram18_run0 0 0 3 9 (-93197953583197) true = box18679_10_gram18_right := by decide +kernel

private theorem box18679_10_gram19_run : box18679_10_gram18_left.bind (run row18679Orientation.signs 0 0x0) = box18679_10_gram18_left :=
  run_from_zero row18679Orientation.signs 0 box18679_10_gram18_left

private def box18679_10_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18679Orientation.signs box18679_10_gram18_left 0 0 3 4 (107261282718279) false).map Grid.toRows)
private def box18679_10_gram19_left : Option (Grid 12) := box18679_10_gram19_leftRows.map Grid.ofRows
private theorem box18679_10_gram19_left_eq : splitChild? row18679Orientation.signs box18679_10_gram18_left 0 0 3 4 (107261282718279) false = box18679_10_gram19_left := by decide +kernel

private def box18679_10_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18679Orientation.signs box18679_10_gram18_left 0 0 3 4 (107261282718279) true).map Grid.toRows)
private def box18679_10_gram19_right : Option (Grid 12) := box18679_10_gram19_rightRows.map Grid.ofRows
private theorem box18679_10_gram19_right_eq : splitChild? row18679Orientation.signs box18679_10_gram18_left 0 0 3 4 (107261282718279) true = box18679_10_gram19_right := by decide +kernel

private def box18679_10_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18679_10_gram19_left.bind (run row18679Orientation.signs 32 0x21969165618495638692639295326532913292b8b29882b6b265926386426342653242316321824032402130b5986384864263429532854181432143543240313240))).map Grid.toRows)
private def box18679_10_gram20_run0 : Option (Grid 12) := box18679_10_gram20_run0Rows.map Grid.ofRows
private theorem box18679_10_gram20_run0_eq : (box18679_10_gram19_left.bind (run row18679Orientation.signs 32 0x21969165618495638692639295326532913292b8b29882b6b265926386426342653242316321824032402130b5986384864263429532854181432143543240313240)) = box18679_10_gram20_run0 := by decide +kernel

private def box18679_10_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18679_10_gram20_run0.bind (run row18679Orientation.signs 1 0x2196))).map Grid.toRows)
private def box18679_10_gram20_run32 : Option (Grid 12) := box18679_10_gram20_run32Rows.map Grid.ofRows
private theorem box18679_10_gram20_run32_eq : (box18679_10_gram20_run0.bind (run row18679Orientation.signs 1 0x2196)) = box18679_10_gram20_run32 := by decide +kernel

private theorem box18679_10_gram20_run : box18679_10_gram19_left.bind (run row18679Orientation.signs 33 0x21969165618495638692639295326532913292b8b29882b6b265926386426342653242316321824032402130b5986384864263429532854181432143543240313240) = box18679_10_gram20_run32 :=
  run_from_eq row18679Orientation.signs 32 1 0x21969165618495638692639295326532913292b8b29882b6b265926386426342653242316321824032402130b5986384864263429532854181432143543240313240 box18679_10_gram20_run0_eq (box18679_10_gram20_run32_eq)

def box18679_10_gram20 : Tree 12 := .close 33 0x21969165618495638692639295326532913292b8b29882b6b265926386426342653242316321824032402130b5986384864263429532854181432143543240313240
private theorem box18679_10_gram20_checked : box18679_10_gram20.checkToFrom row18679Orientation.signs (fun _ => false) box18679_10_gram19_left = true :=
  Tree.checkToFrom_close_eq box18679_10_gram20_run (by decide +kernel)

private def box18679_10_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18679_10_gram19_right.bind (run row18679Orientation.signs 11 0x9264924392b1423121303210b1989143814321433240))).map Grid.toRows)
private def box18679_10_gram21_run0 : Option (Grid 12) := box18679_10_gram21_run0Rows.map Grid.ofRows
private theorem box18679_10_gram21_run0_eq : (box18679_10_gram19_right.bind (run row18679Orientation.signs 11 0x9264924392b1423121303210b1989143814321433240)) = box18679_10_gram21_run0 := by decide +kernel

private theorem box18679_10_gram21_run : box18679_10_gram19_right.bind (run row18679Orientation.signs 11 0x9264924392b1423121303210b1989143814321433240) = box18679_10_gram21_run0 :=
  box18679_10_gram21_run0_eq

def box18679_10_gram21 : Tree 12 := .close 11 0x9264924392b1423121303210b1989143814321433240
private theorem box18679_10_gram21_checked : box18679_10_gram21.checkToFrom row18679Orientation.signs (fun _ => false) box18679_10_gram19_right = true :=
  Tree.checkToFrom_close_eq box18679_10_gram21_run (by decide +kernel)

def box18679_10_gram19 : Tree 12 := .split 0 0x0 3 4 (107261282718279) box18679_10_gram20 box18679_10_gram21
private theorem box18679_10_gram19_checked : box18679_10_gram19.checkToFrom row18679Orientation.signs (fun _ => false) box18679_10_gram18_left = true :=
  Tree.checkToFrom_split_eq box18679_10_gram19_run box18679_10_gram19_left_eq box18679_10_gram19_right_eq box18679_10_gram20_checked box18679_10_gram21_checked

private def box18679_10_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18679_10_gram18_right.bind (run row18679Orientation.signs 2 0x63848642))).map Grid.toRows)
private def box18679_10_gram22_run0 : Option (Grid 12) := box18679_10_gram22_run0Rows.map Grid.ofRows
private theorem box18679_10_gram22_run0_eq : (box18679_10_gram18_right.bind (run row18679Orientation.signs 2 0x63848642)) = box18679_10_gram22_run0 := by decide +kernel

private theorem box18679_10_gram22_run : box18679_10_gram18_right.bind (run row18679Orientation.signs 2 0x63848642) = box18679_10_gram22_run0 :=
  box18679_10_gram22_run0_eq

private def box18679_10_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18679Orientation.signs box18679_10_gram22_run0 0 0 3 4 (107261282718279) false).map Grid.toRows)
private def box18679_10_gram22_left : Option (Grid 12) := box18679_10_gram22_leftRows.map Grid.ofRows
private theorem box18679_10_gram22_left_eq : splitChild? row18679Orientation.signs box18679_10_gram22_run0 0 0 3 4 (107261282718279) false = box18679_10_gram22_left := by decide +kernel

private def box18679_10_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18679Orientation.signs box18679_10_gram22_run0 0 0 3 4 (107261282718279) true).map Grid.toRows)
private def box18679_10_gram22_right : Option (Grid 12) := box18679_10_gram22_rightRows.map Grid.ofRows
private theorem box18679_10_gram22_right_eq : splitChild? row18679Orientation.signs box18679_10_gram22_run0 0 0 3 4 (107261282718279) true = box18679_10_gram22_right := by decide +kernel

private def box18679_10_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18679_10_gram22_left.bind (run row18679Orientation.signs 11 0x329663848692864292b8b29882b6b293926363423240))).map Grid.toRows)
private def box18679_10_gram23_run0 : Option (Grid 12) := box18679_10_gram23_run0Rows.map Grid.ofRows
private theorem box18679_10_gram23_run0_eq : (box18679_10_gram22_left.bind (run row18679Orientation.signs 11 0x329663848692864292b8b29882b6b293926363423240)) = box18679_10_gram23_run0 := by decide +kernel

private theorem box18679_10_gram23_run : box18679_10_gram22_left.bind (run row18679Orientation.signs 11 0x329663848692864292b8b29882b6b293926363423240) = box18679_10_gram23_run0 :=
  box18679_10_gram23_run0_eq

def box18679_10_gram23 : Tree 12 := .close 11 0x329663848692864292b8b29882b6b293926363423240
private theorem box18679_10_gram23_checked : box18679_10_gram23.checkToFrom row18679Orientation.signs (fun _ => false) box18679_10_gram22_left = true :=
  Tree.checkToFrom_close_eq box18679_10_gram23_run (by decide +kernel)

private def box18679_10_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18679_10_gram22_right.bind (run row18679Orientation.signs 7 0x92b8b29892649263634242313240))).map Grid.toRows)
private def box18679_10_gram24_run0 : Option (Grid 12) := box18679_10_gram24_run0Rows.map Grid.ofRows
private theorem box18679_10_gram24_run0_eq : (box18679_10_gram22_right.bind (run row18679Orientation.signs 7 0x92b8b29892649263634242313240)) = box18679_10_gram24_run0 := by decide +kernel

private theorem box18679_10_gram24_run : box18679_10_gram22_right.bind (run row18679Orientation.signs 7 0x92b8b29892649263634242313240) = box18679_10_gram24_run0 :=
  box18679_10_gram24_run0_eq

def box18679_10_gram24 : Tree 12 := .close 7 0x92b8b29892649263634242313240
private theorem box18679_10_gram24_checked : box18679_10_gram24.checkToFrom row18679Orientation.signs (fun _ => false) box18679_10_gram22_right = true :=
  Tree.checkToFrom_close_eq box18679_10_gram24_run (by decide +kernel)

def box18679_10_gram22 : Tree 12 := .split 2 0x63848642 3 4 (107261282718279) box18679_10_gram23 box18679_10_gram24
private theorem box18679_10_gram22_checked : box18679_10_gram22.checkToFrom row18679Orientation.signs (fun _ => false) box18679_10_gram18_right = true :=
  Tree.checkToFrom_split_eq box18679_10_gram22_run box18679_10_gram22_left_eq box18679_10_gram22_right_eq box18679_10_gram23_checked box18679_10_gram24_checked

def box18679_10_gram18 : Tree 12 := .split 4 0x2130824032404031 3 9 (-93197953583197) box18679_10_gram19 box18679_10_gram22
private theorem box18679_10_gram18_checked : box18679_10_gram18.checkToFrom row18679Orientation.signs (fun _ => false) box18679_10_gram12_right = true :=
  Tree.checkToFrom_split_eq box18679_10_gram18_run box18679_10_gram18_left_eq box18679_10_gram18_right_eq box18679_10_gram19_checked box18679_10_gram22_checked

def box18679_10_gram12 : Tree 12 := .split 0 0x0 3 4 (87608609857980) box18679_10_gram13 box18679_10_gram18
private theorem box18679_10_gram12_checked : box18679_10_gram12.checkToFrom row18679Orientation.signs (fun _ => false) box18679_10_gram11_left = true :=
  Tree.checkToFrom_split_eq box18679_10_gram12_run box18679_10_gram12_left_eq box18679_10_gram12_right_eq box18679_10_gram13_checked box18679_10_gram18_checked

private def box18679_10_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18679_10_gram11_right.bind (run row18679Orientation.signs 16 0x93b29382321082b621969284917474b392b3b293864282404296829492b3b398))).map Grid.toRows)
private def box18679_10_gram25_run0 : Option (Grid 12) := box18679_10_gram25_run0Rows.map Grid.ofRows
private theorem box18679_10_gram25_run0_eq : (box18679_10_gram11_right.bind (run row18679Orientation.signs 16 0x93b29382321082b621969284917474b392b3b293864282404296829492b3b398)) = box18679_10_gram25_run0 := by decide +kernel

private theorem box18679_10_gram25_run : box18679_10_gram11_right.bind (run row18679Orientation.signs 16 0x93b29382321082b621969284917474b392b3b293864282404296829492b3b398) = box18679_10_gram25_run0 :=
  box18679_10_gram25_run0_eq

def box18679_10_gram25 : Tree 12 := .close 16 0x93b29382321082b621969284917474b392b3b293864282404296829492b3b398
private theorem box18679_10_gram25_checked : box18679_10_gram25.checkToFrom row18679Orientation.signs (fun _ => false) box18679_10_gram11_right = true :=
  Tree.checkToFrom_close_eq box18679_10_gram25_run (by decide +kernel)

def box18679_10_gram11 : Tree 12 := .split 4 0x9284824082318143 3 9 (-70267208676881) box18679_10_gram12 box18679_10_gram25
private theorem box18679_10_gram11_checked : box18679_10_gram11.checkToFrom row18679Orientation.signs (fun _ => false) box18679_10_gram10_left = true :=
  Tree.checkToFrom_split_eq box18679_10_gram11_run box18679_10_gram11_left_eq box18679_10_gram11_right_eq box18679_10_gram12_checked box18679_10_gram25_checked

private def box18679_10_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18679_10_gram10_right.bind (run row18679Orientation.signs 5 0x82318194917474314231))).map Grid.toRows)
private def box18679_10_gram26_run0 : Option (Grid 12) := box18679_10_gram26_run0Rows.map Grid.ofRows
private theorem box18679_10_gram26_run0_eq : (box18679_10_gram10_right.bind (run row18679Orientation.signs 5 0x82318194917474314231)) = box18679_10_gram26_run0 := by decide +kernel

private theorem box18679_10_gram26_run : box18679_10_gram10_right.bind (run row18679Orientation.signs 5 0x82318194917474314231) = box18679_10_gram26_run0 :=
  box18679_10_gram26_run0_eq

private def box18679_10_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18679Orientation.signs box18679_10_gram26_run0 0 0 3 9 (-70267208676881) false).map Grid.toRows)
private def box18679_10_gram26_left : Option (Grid 12) := box18679_10_gram26_leftRows.map Grid.ofRows
private theorem box18679_10_gram26_left_eq : splitChild? row18679Orientation.signs box18679_10_gram26_run0 0 0 3 9 (-70267208676881) false = box18679_10_gram26_left := by decide +kernel

private def box18679_10_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18679Orientation.signs box18679_10_gram26_run0 0 0 3 9 (-70267208676881) true).map Grid.toRows)
private def box18679_10_gram26_right : Option (Grid 12) := box18679_10_gram26_rightRows.map Grid.ofRows
private theorem box18679_10_gram26_right_eq : splitChild? row18679Orientation.signs box18679_10_gram26_run0 0 0 3 9 (-70267208676881) true = box18679_10_gram26_right := by decide +kernel

private def box18679_10_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18679_10_gram26_left.bind (run row18679Orientation.signs 10 0x926492b882b6b296928486428240423140314398))).map Grid.toRows)
private def box18679_10_gram27_run0 : Option (Grid 12) := box18679_10_gram27_run0Rows.map Grid.ofRows
private theorem box18679_10_gram27_run0_eq : (box18679_10_gram26_left.bind (run row18679Orientation.signs 10 0x926492b882b6b296928486428240423140314398)) = box18679_10_gram27_run0 := by decide +kernel

private theorem box18679_10_gram27_run : box18679_10_gram26_left.bind (run row18679Orientation.signs 10 0x926492b882b6b296928486428240423140314398) = box18679_10_gram27_run0 :=
  box18679_10_gram27_run0_eq

def box18679_10_gram27 : Tree 12 := .close 10 0x926492b882b6b296928486428240423140314398
private theorem box18679_10_gram27_checked : box18679_10_gram27.checkToFrom row18679Orientation.signs (fun _ => false) box18679_10_gram26_left = true :=
  Tree.checkToFrom_close_eq box18679_10_gram27_run (by decide +kernel)

private def box18679_10_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18679_10_gram26_right.bind (run row18679Orientation.signs 13 0x4321213043b832b5b352b532b253b593b2939532926492b3b398))).map Grid.toRows)
private def box18679_10_gram28_run0 : Option (Grid 12) := box18679_10_gram28_run0Rows.map Grid.ofRows
private theorem box18679_10_gram28_run0_eq : (box18679_10_gram26_right.bind (run row18679Orientation.signs 13 0x4321213043b832b5b352b532b253b593b2939532926492b3b398)) = box18679_10_gram28_run0 := by decide +kernel

private theorem box18679_10_gram28_run : box18679_10_gram26_right.bind (run row18679Orientation.signs 13 0x4321213043b832b5b352b532b253b593b2939532926492b3b398) = box18679_10_gram28_run0 :=
  box18679_10_gram28_run0_eq

def box18679_10_gram28 : Tree 12 := .close 13 0x4321213043b832b5b352b532b253b593b2939532926492b3b398
private theorem box18679_10_gram28_checked : box18679_10_gram28.checkToFrom row18679Orientation.signs (fun _ => false) box18679_10_gram26_right = true :=
  Tree.checkToFrom_close_eq box18679_10_gram28_run (by decide +kernel)

def box18679_10_gram26 : Tree 12 := .split 5 0x82318194917474314231 3 9 (-70267208676881) box18679_10_gram27 box18679_10_gram28
private theorem box18679_10_gram26_checked : box18679_10_gram26.checkToFrom row18679Orientation.signs (fun _ => false) box18679_10_gram10_right = true :=
  Tree.checkToFrom_split_eq box18679_10_gram26_run box18679_10_gram26_left_eq box18679_10_gram26_right_eq box18679_10_gram27_checked box18679_10_gram28_checked

def box18679_10_gram10 : Tree 12 := .split 18 0x213032102153823021303210215321303210215321303210215321303210215321303210 3 4 (126913955578578) box18679_10_gram11 box18679_10_gram26
private theorem box18679_10_gram10_checked : box18679_10_gram10.checkToFrom row18679Orientation.signs (fun _ => false) box18679_10_gram0_right = true :=
  Tree.checkToFrom_split_eq box18679_10_gram10_run box18679_10_gram10_left_eq box18679_10_gram10_right_eq box18679_10_gram11_checked box18679_10_gram26_checked

def box18679_10_gram0 : Tree 12 := .split 7 0x21303210b4982153635195314380 3 9 (-116128698489512) box18679_10_gram1 box18679_10_gram10
private theorem box18679_10_gram0_checked : box18679_10_gram0.checkToFrom row18679Orientation.signs (fun _ => false) box18679_10_start = true :=
  Tree.checkToFrom_split_eq box18679_10_gram0_run box18679_10_gram0_left_eq box18679_10_gram0_right_eq box18679_10_gram1_checked box18679_10_gram10_checked

def box18679_10 : CoherenceTree 12 := .box box18679_10_gram0

theorem box18679_10_checked : box18679_10.withAngles row18679Pattern row18679Orientation.signs row18679Cuts
    (fun _ _ => false) (207482242207841, 207851678114774) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row18679Pattern) (s := row18679Orientation.signs) (cuts := row18679Cuts)
    (finish := (fun _ _ => false)) (b := (207482242207841, 207851678114774)) (t := box18679_10_gram0)
    box18679_10_start_eq box18679_10_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
