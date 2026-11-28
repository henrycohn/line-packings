module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21998Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21998Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 21998 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box21998_5_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row21998Pattern row21998Cuts (205635062673177, 206004498580110)))).map Grid.toRows)
private def box21998_5_start : Option (Grid 12) := box21998_5_startRows.map Grid.ofRows
private theorem box21998_5_start_eq : (some (angleStart row21998Pattern row21998Cuts (205635062673177, 206004498580110))) = box21998_5_start := by decide +kernel

private def box21998_5_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_5_start.bind (run row21998Orientation.signs 18 0xb13221303210b253215321303210215321303210215321303210b0932153853121303210))).map Grid.toRows)
private def box21998_5_gram0_run0 : Option (Grid 12) := box21998_5_gram0_run0Rows.map Grid.ofRows
private theorem box21998_5_gram0_run0_eq : (box21998_5_start.bind (run row21998Orientation.signs 18 0xb13221303210b253215321303210215321303210215321303210b0932153853121303210)) = box21998_5_gram0_run0 := by decide +kernel

private theorem box21998_5_gram0_run : box21998_5_start.bind (run row21998Orientation.signs 18 0xb13221303210b253215321303210215321303210215321303210b0932153853121303210) = box21998_5_gram0_run0 :=
  box21998_5_gram0_run0_eq

private def box21998_5_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_5_gram0_run0 0 0 0 8 (115204498658819) false).map Grid.toRows)
private def box21998_5_gram0_left : Option (Grid 12) := box21998_5_gram0_leftRows.map Grid.ofRows
private theorem box21998_5_gram0_left_eq : splitChild? row21998Orientation.signs box21998_5_gram0_run0 0 0 0 8 (115204498658819) false = box21998_5_gram0_left := by decide +kernel

private def box21998_5_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_5_gram0_run0 0 0 0 8 (115204498658819) true).map Grid.toRows)
private def box21998_5_gram0_right : Option (Grid 12) := box21998_5_gram0_rightRows.map Grid.ofRows
private theorem box21998_5_gram0_right_eq : splitChild? row21998Orientation.signs box21998_5_gram0_run0 0 0 0 8 (115204498658819) true = box21998_5_gram0_right := by decide +kernel

private def box21998_5_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_5_gram0_left.bind (run row21998Orientation.signs 20 0xb051b150b120b198b09881939083b253215391b2b832b13280323251b05150219180218082303210))).map Grid.toRows)
private def box21998_5_gram1_run0 : Option (Grid 12) := box21998_5_gram1_run0Rows.map Grid.ofRows
private theorem box21998_5_gram1_run0_eq : (box21998_5_gram0_left.bind (run row21998Orientation.signs 20 0xb051b150b120b198b09881939083b253215391b2b832b13280323251b05150219180218082303210)) = box21998_5_gram1_run0 := by decide +kernel

private theorem box21998_5_gram1_run : box21998_5_gram0_left.bind (run row21998Orientation.signs 20 0xb051b150b120b198b09881939083b253215391b2b832b13280323251b05150219180218082303210) = box21998_5_gram1_run0 :=
  box21998_5_gram1_run0_eq

def box21998_5_gram1 : Tree 12 := .close 20 0xb051b150b120b198b09881939083b253215391b2b832b13280323251b05150219180218082303210
private theorem box21998_5_gram1_checked : box21998_5_gram1.checkToFrom row21998Orientation.signs (fun _ => false) box21998_5_gram0_left = true :=
  Tree.checkToFrom_close_eq box21998_5_gram1_run (by decide +kernel)

private def box21998_5_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_5_gram0_right.bind (run row21998Orientation.signs 13 0xb1325021213071203210b2532153213032102153703221303210))).map Grid.toRows)
private def box21998_5_gram2_run0 : Option (Grid 12) := box21998_5_gram2_run0Rows.map Grid.ofRows
private theorem box21998_5_gram2_run0_eq : (box21998_5_gram0_right.bind (run row21998Orientation.signs 13 0xb1325021213071203210b2532153213032102153703221303210)) = box21998_5_gram2_run0 := by decide +kernel

private theorem box21998_5_gram2_run : box21998_5_gram0_right.bind (run row21998Orientation.signs 13 0xb1325021213071203210b2532153213032102153703221303210) = box21998_5_gram2_run0 :=
  box21998_5_gram2_run0_eq

private def box21998_5_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_5_gram2_run0 0 0 2 8 (108920570635650) false).map Grid.toRows)
private def box21998_5_gram2_left : Option (Grid 12) := box21998_5_gram2_leftRows.map Grid.ofRows
private theorem box21998_5_gram2_left_eq : splitChild? row21998Orientation.signs box21998_5_gram2_run0 0 0 2 8 (108920570635650) false = box21998_5_gram2_left := by decide +kernel

private def box21998_5_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_5_gram2_run0 0 0 2 8 (108920570635650) true).map Grid.toRows)
private def box21998_5_gram2_right : Option (Grid 12) := box21998_5_gram2_rightRows.map Grid.ofRows
private theorem box21998_5_gram2_right_eq : splitChild? row21998Orientation.signs box21998_5_gram2_run0 0 0 2 8 (108920570635650) true = box21998_5_gram2_right := by decide +kernel

private def box21998_5_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_5_gram2_left.bind (run row21998Orientation.signs 1 0xb832))).map Grid.toRows)
private def box21998_5_gram3_run0 : Option (Grid 12) := box21998_5_gram3_run0Rows.map Grid.ofRows
private theorem box21998_5_gram3_run0_eq : (box21998_5_gram2_left.bind (run row21998Orientation.signs 1 0xb832)) = box21998_5_gram3_run0 := by decide +kernel

private theorem box21998_5_gram3_run : box21998_5_gram2_left.bind (run row21998Orientation.signs 1 0xb832) = box21998_5_gram3_run0 :=
  box21998_5_gram3_run0_eq

private def box21998_5_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_5_gram3_run0 0 0 0 8 (160604498619464) false).map Grid.toRows)
private def box21998_5_gram3_left : Option (Grid 12) := box21998_5_gram3_leftRows.map Grid.ofRows
private theorem box21998_5_gram3_left_eq : splitChild? row21998Orientation.signs box21998_5_gram3_run0 0 0 0 8 (160604498619464) false = box21998_5_gram3_left := by decide +kernel

private def box21998_5_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_5_gram3_run0 0 0 0 8 (160604498619464) true).map Grid.toRows)
private def box21998_5_gram3_right : Option (Grid 12) := box21998_5_gram3_rightRows.map Grid.ofRows
private theorem box21998_5_gram3_right_eq : splitChild? row21998Orientation.signs box21998_5_gram3_run0 0 0 0 8 (160604498619464) true = box21998_5_gram3_right := by decide +kernel

private def box21998_5_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_5_gram3_left.bind (run row21998Orientation.signs 7 0x738594608510b198b09390838130))).map Grid.toRows)
private def box21998_5_gram4_run0 : Option (Grid 12) := box21998_5_gram4_run0Rows.map Grid.ofRows
private theorem box21998_5_gram4_run0_eq : (box21998_5_gram3_left.bind (run row21998Orientation.signs 7 0x738594608510b198b09390838130)) = box21998_5_gram4_run0 := by decide +kernel

private theorem box21998_5_gram4_run : box21998_5_gram3_left.bind (run row21998Orientation.signs 7 0x738594608510b198b09390838130) = box21998_5_gram4_run0 :=
  box21998_5_gram4_run0_eq

private def box21998_5_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_5_gram4_run0 0 0 2 8 (63952062436668) false).map Grid.toRows)
private def box21998_5_gram4_left : Option (Grid 12) := box21998_5_gram4_leftRows.map Grid.ofRows
private theorem box21998_5_gram4_left_eq : splitChild? row21998Orientation.signs box21998_5_gram4_run0 0 0 2 8 (63952062436668) false = box21998_5_gram4_left := by decide +kernel

private def box21998_5_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_5_gram4_run0 0 0 2 8 (63952062436668) true).map Grid.toRows)
private def box21998_5_gram4_right : Option (Grid 12) := box21998_5_gram4_rightRows.map Grid.ofRows
private theorem box21998_5_gram4_right_eq : splitChild? row21998Orientation.signs box21998_5_gram4_run0 0 0 2 8 (63952062436668) true = box21998_5_gram4_right := by decide +kernel

private def box21998_5_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_5_gram4_left.bind (run row21998Orientation.signs 15 0x74bab73273989783b49073989783b0517398b19897837382b1827182b832))).map Grid.toRows)
private def box21998_5_gram5_run0 : Option (Grid 12) := box21998_5_gram5_run0Rows.map Grid.ofRows
private theorem box21998_5_gram5_run0_eq : (box21998_5_gram4_left.bind (run row21998Orientation.signs 15 0x74bab73273989783b49073989783b0517398b19897837382b1827182b832)) = box21998_5_gram5_run0 := by decide +kernel

private theorem box21998_5_gram5_run : box21998_5_gram4_left.bind (run row21998Orientation.signs 15 0x74bab73273989783b49073989783b0517398b19897837382b1827182b832) = box21998_5_gram5_run0 :=
  box21998_5_gram5_run0_eq

private def box21998_5_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_5_gram5_run0 0 0 0 8 (137904498639141) false).map Grid.toRows)
private def box21998_5_gram5_left : Option (Grid 12) := box21998_5_gram5_leftRows.map Grid.ofRows
private theorem box21998_5_gram5_left_eq : splitChild? row21998Orientation.signs box21998_5_gram5_run0 0 0 0 8 (137904498639141) false = box21998_5_gram5_left := by decide +kernel

private def box21998_5_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_5_gram5_run0 0 0 0 8 (137904498639141) true).map Grid.toRows)
private def box21998_5_gram5_right : Option (Grid 12) := box21998_5_gram5_rightRows.map Grid.ofRows
private theorem box21998_5_gram5_right_eq : splitChild? row21998Orientation.signs box21998_5_gram5_run0 0 0 0 8 (137904498639141) true = box21998_5_gram5_right := by decide +kernel

private def box21998_5_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_5_gram5_left.bind (run row21998Orientation.signs 32 0x8210218782b67194b25386b291b2b682b86292b0b69086907490b390978094609130b12071203210b0987094978392839083b253215373823251532121808130))).map Grid.toRows)
private def box21998_5_gram6_run0 : Option (Grid 12) := box21998_5_gram6_run0Rows.map Grid.ofRows
private theorem box21998_5_gram6_run0_eq : (box21998_5_gram5_left.bind (run row21998Orientation.signs 32 0x8210218782b67194b25386b291b2b682b86292b0b69086907490b390978094609130b12071203210b0987094978392839083b253215373823251532121808130)) = box21998_5_gram6_run0 := by decide +kernel

private theorem box21998_5_gram6_run : box21998_5_gram5_left.bind (run row21998Orientation.signs 32 0x8210218782b67194b25386b291b2b682b86292b0b69086907490b390978094609130b12071203210b0987094978392839083b253215373823251532121808130) = box21998_5_gram6_run0 :=
  box21998_5_gram6_run0_eq

def box21998_5_gram6 : Tree 12 := .close 32 0x8210218782b67194b25386b291b2b682b86292b0b69086907490b390978094609130b12071203210b0987094978392839083b253215373823251532121808130
private theorem box21998_5_gram6_checked : box21998_5_gram6.checkToFrom row21998Orientation.signs (fun _ => false) box21998_5_gram5_left = true :=
  Tree.checkToFrom_close_eq box21998_5_gram6_run (by decide +kernel)

private def box21998_5_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_5_gram5_right.bind (run row21998Orientation.signs 22 0x74909470946074ba7094b73240919781b490719097809460913073987194b093978390837082749091808130))).map Grid.toRows)
private def box21998_5_gram7_run0 : Option (Grid 12) := box21998_5_gram7_run0Rows.map Grid.ofRows
private theorem box21998_5_gram7_run0_eq : (box21998_5_gram5_right.bind (run row21998Orientation.signs 22 0x74909470946074ba7094b73240919781b490719097809460913073987194b093978390837082749091808130)) = box21998_5_gram7_run0 := by decide +kernel

private theorem box21998_5_gram7_run : box21998_5_gram5_right.bind (run row21998Orientation.signs 22 0x74909470946074ba7094b73240919781b490719097809460913073987194b093978390837082749091808130) = box21998_5_gram7_run0 :=
  box21998_5_gram7_run0_eq

def box21998_5_gram7 : Tree 12 := .close 22 0x74909470946074ba7094b73240919781b490719097809460913073987194b093978390837082749091808130
private theorem box21998_5_gram7_checked : box21998_5_gram7.checkToFrom row21998Orientation.signs (fun _ => false) box21998_5_gram5_right = true :=
  Tree.checkToFrom_close_eq box21998_5_gram7_run (by decide +kernel)

def box21998_5_gram5 : Tree 12 := .split 15 0x74bab73273989783b49073989783b0517398b19897837382b1827182b832 0 8 (137904498639141) box21998_5_gram6 box21998_5_gram7
private theorem box21998_5_gram5_checked : box21998_5_gram5.checkToFrom row21998Orientation.signs (fun _ => false) box21998_5_gram4_left = true :=
  Tree.checkToFrom_split_eq box21998_5_gram5_run box21998_5_gram5_left_eq box21998_5_gram5_right_eq box21998_5_gram6_checked box21998_5_gram7_checked

private def box21998_5_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_5_gram4_right.bind (run row21998Orientation.signs 32 0x7210719870987094978391b27132974074ba7398709497839283b732b4909740321074ba7398b2532153b051b490974074bab1989783b732b1327032b051b890b4903210b198b25321537382b832b132b05132107082b1322180))).map Grid.toRows)
private def box21998_5_gram8_run0 : Option (Grid 12) := box21998_5_gram8_run0Rows.map Grid.ofRows
private theorem box21998_5_gram8_run0_eq : (box21998_5_gram4_right.bind (run row21998Orientation.signs 32 0x7210719870987094978391b27132974074ba7398709497839283b732b4909740321074ba7398b2532153b051b490974074bab1989783b732b1327032b051b890b4903210b198b25321537382b832b132b05132107082b1322180)) = box21998_5_gram8_run0 := by decide +kernel

private def box21998_5_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_5_gram8_run0.bind (run row21998Orientation.signs 13 0x7210719870987094978391b27132974074ba7398709497839283))).map Grid.toRows)
private def box21998_5_gram8_run32 : Option (Grid 12) := box21998_5_gram8_run32Rows.map Grid.ofRows
private theorem box21998_5_gram8_run32_eq : (box21998_5_gram8_run0.bind (run row21998Orientation.signs 13 0x7210719870987094978391b27132974074ba7398709497839283)) = box21998_5_gram8_run32 := by decide +kernel

private theorem box21998_5_gram8_run : box21998_5_gram4_right.bind (run row21998Orientation.signs 45 0x7210719870987094978391b27132974074ba7398709497839283b732b4909740321074ba7398b2532153b051b490974074bab1989783b732b1327032b051b890b4903210b198b25321537382b832b132b05132107082b1322180) = box21998_5_gram8_run32 :=
  run_from_eq row21998Orientation.signs 32 13 0x7210719870987094978391b27132974074ba7398709497839283b732b4909740321074ba7398b2532153b051b490974074bab1989783b732b1327032b051b890b4903210b198b25321537382b832b132b05132107082b1322180 box21998_5_gram8_run0_eq (box21998_5_gram8_run32_eq)

def box21998_5_gram8 : Tree 12 := .close 45 0x7210719870987094978391b27132974074ba7398709497839283b732b4909740321074ba7398b2532153b051b490974074bab1989783b732b1327032b051b890b4903210b198b25321537382b832b132b05132107082b1322180
private theorem box21998_5_gram8_checked : box21998_5_gram8.checkToFrom row21998Orientation.signs (fun _ => false) box21998_5_gram4_right = true :=
  Tree.checkToFrom_close_eq box21998_5_gram8_run (by decide +kernel)

def box21998_5_gram4 : Tree 12 := .split 7 0x738594608510b198b09390838130 2 8 (63952062436668) box21998_5_gram5 box21998_5_gram8
private theorem box21998_5_gram4_checked : box21998_5_gram4.checkToFrom row21998Orientation.signs (fun _ => false) box21998_5_gram3_left = true :=
  Tree.checkToFrom_split_eq box21998_5_gram4_run box21998_5_gram4_left_eq box21998_5_gram4_right_eq box21998_5_gram5_checked box21998_5_gram8_checked

private def box21998_5_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_5_gram3_right.bind (run row21998Orientation.signs 2 0x82308410))).map Grid.toRows)
private def box21998_5_gram9_run0 : Option (Grid 12) := box21998_5_gram9_run0Rows.map Grid.ofRows
private theorem box21998_5_gram9_run0_eq : (box21998_5_gram3_right.bind (run row21998Orientation.signs 2 0x82308410)) = box21998_5_gram9_run0 := by decide +kernel

private theorem box21998_5_gram9_run : box21998_5_gram3_right.bind (run row21998Orientation.signs 2 0x82308410) = box21998_5_gram9_run0 :=
  box21998_5_gram9_run0_eq

private def box21998_5_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_5_gram9_run0 0 0 2 8 (68423126645215) false).map Grid.toRows)
private def box21998_5_gram9_left : Option (Grid 12) := box21998_5_gram9_leftRows.map Grid.ofRows
private theorem box21998_5_gram9_left_eq : splitChild? row21998Orientation.signs box21998_5_gram9_run0 0 0 2 8 (68423126645215) false = box21998_5_gram9_left := by decide +kernel

private def box21998_5_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_5_gram9_run0 0 0 2 8 (68423126645215) true).map Grid.toRows)
private def box21998_5_gram9_right : Option (Grid 12) := box21998_5_gram9_rightRows.map Grid.ofRows
private theorem box21998_5_gram9_right_eq : splitChild? row21998Orientation.signs box21998_5_gram9_run0 0 0 2 8 (68423126645215) true = box21998_5_gram9_right := by decide +kernel

private def box21998_5_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_5_gram9_left.bind (run row21998Orientation.signs 5 0x97839180908373828032))).map Grid.toRows)
private def box21998_5_gram10_run0 : Option (Grid 12) := box21998_5_gram10_run0Rows.map Grid.ofRows
private theorem box21998_5_gram10_run0_eq : (box21998_5_gram9_left.bind (run row21998Orientation.signs 5 0x97839180908373828032)) = box21998_5_gram10_run0 := by decide +kernel

private theorem box21998_5_gram10_run : box21998_5_gram9_left.bind (run row21998Orientation.signs 5 0x97839180908373828032) = box21998_5_gram10_run0 :=
  box21998_5_gram10_run0_eq

private def box21998_5_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_5_gram10_run0 0 0 2 8 (48174404649998) false).map Grid.toRows)
private def box21998_5_gram10_left : Option (Grid 12) := box21998_5_gram10_leftRows.map Grid.ofRows
private theorem box21998_5_gram10_left_eq : splitChild? row21998Orientation.signs box21998_5_gram10_run0 0 0 2 8 (48174404649998) false = box21998_5_gram10_left := by decide +kernel

private def box21998_5_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_5_gram10_run0 0 0 2 8 (48174404649998) true).map Grid.toRows)
private def box21998_5_gram10_right : Option (Grid 12) := box21998_5_gram10_rightRows.map Grid.ofRows
private theorem box21998_5_gram10_right_eq : splitChild? row21998Orientation.signs box21998_5_gram10_run0 0 0 2 8 (48174404649998) true = box21998_5_gram10_right := by decide +kernel

private def box21998_5_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_5_gram10_left.bind (run row21998Orientation.signs 7 0xb2939283b38232b99283b253b382))).map Grid.toRows)
private def box21998_5_gram11_run0 : Option (Grid 12) := box21998_5_gram11_run0Rows.map Grid.ofRows
private theorem box21998_5_gram11_run0_eq : (box21998_5_gram10_left.bind (run row21998Orientation.signs 7 0xb2939283b38232b99283b253b382)) = box21998_5_gram11_run0 := by decide +kernel

private theorem box21998_5_gram11_run : box21998_5_gram10_left.bind (run row21998Orientation.signs 7 0xb2939283b38232b99283b253b382) = box21998_5_gram11_run0 :=
  box21998_5_gram11_run0_eq

def box21998_5_gram11 : Tree 12 := .close 7 0xb2939283b38232b99283b253b382
private theorem box21998_5_gram11_checked : box21998_5_gram11.checkToFrom row21998Orientation.signs (fun _ => false) box21998_5_gram10_left = true :=
  Tree.checkToFrom_close_eq box21998_5_gram11_run (by decide +kernel)

private def box21998_5_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_5_gram10_right.bind (run row21998Orientation.signs 21 0x409194604091946040917190946040919781719094604091978171909781719094609130908370828032))).map Grid.toRows)
private def box21998_5_gram12_run0 : Option (Grid 12) := box21998_5_gram12_run0Rows.map Grid.ofRows
private theorem box21998_5_gram12_run0_eq : (box21998_5_gram10_right.bind (run row21998Orientation.signs 21 0x409194604091946040917190946040919781719094604091978171909781719094609130908370828032)) = box21998_5_gram12_run0 := by decide +kernel

private theorem box21998_5_gram12_run : box21998_5_gram10_right.bind (run row21998Orientation.signs 21 0x409194604091946040917190946040919781719094604091978171909781719094609130908370828032) = box21998_5_gram12_run0 :=
  box21998_5_gram12_run0_eq

private def box21998_5_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_5_gram12_run0 0 0 0 8 (178891081315237) false).map Grid.toRows)
private def box21998_5_gram12_left : Option (Grid 12) := box21998_5_gram12_leftRows.map Grid.ofRows
private theorem box21998_5_gram12_left_eq : splitChild? row21998Orientation.signs box21998_5_gram12_run0 0 0 0 8 (178891081315237) false = box21998_5_gram12_left := by decide +kernel

private def box21998_5_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_5_gram12_run0 0 0 0 8 (178891081315237) true).map Grid.toRows)
private def box21998_5_gram12_right : Option (Grid 12) := box21998_5_gram12_rightRows.map Grid.ofRows
private theorem box21998_5_gram12_right_eq : splitChild? row21998Orientation.signs box21998_5_gram12_run0 0 0 0 8 (178891081315237) true = box21998_5_gram12_right := by decide +kernel

private def box21998_5_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_5_gram12_left.bind (run row21998Orientation.signs 27 0x974074bab482b7328491409197818490719094609130b39873984296428692839083b25373826082b832849140919781328094608130))).map Grid.toRows)
private def box21998_5_gram13_run0 : Option (Grid 12) := box21998_5_gram13_run0Rows.map Grid.ofRows
private theorem box21998_5_gram13_run0_eq : (box21998_5_gram12_left.bind (run row21998Orientation.signs 27 0x974074bab482b7328491409197818490719094609130b39873984296428692839083b25373826082b832849140919781328094608130)) = box21998_5_gram13_run0 := by decide +kernel

private theorem box21998_5_gram13_run : box21998_5_gram12_left.bind (run row21998Orientation.signs 27 0x974074bab482b7328491409197818490719094609130b39873984296428692839083b25373826082b832849140919781328094608130) = box21998_5_gram13_run0 :=
  box21998_5_gram13_run0_eq

def box21998_5_gram13 : Tree 12 := .close 27 0x974074bab482b7328491409197818490719094609130b39873984296428692839083b25373826082b832849140919781328094608130
private theorem box21998_5_gram13_checked : box21998_5_gram13.checkToFrom row21998Orientation.signs (fun _ => false) box21998_5_gram12_left = true :=
  Tree.checkToFrom_close_eq box21998_5_gram13_run (by decide +kernel)

private def box21998_5_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_5_gram12_right.bind (run row21998Orientation.signs 30 0x97417190946074bab4826072b73276918491409197817190619094609130813032104296928321839083b25376827382708280329781328082308130))).map Grid.toRows)
private def box21998_5_gram14_run0 : Option (Grid 12) := box21998_5_gram14_run0Rows.map Grid.ofRows
private theorem box21998_5_gram14_run0_eq : (box21998_5_gram12_right.bind (run row21998Orientation.signs 30 0x97417190946074bab4826072b73276918491409197817190619094609130813032104296928321839083b25376827382708280329781328082308130)) = box21998_5_gram14_run0 := by decide +kernel

private theorem box21998_5_gram14_run : box21998_5_gram12_right.bind (run row21998Orientation.signs 30 0x97417190946074bab4826072b73276918491409197817190619094609130813032104296928321839083b25376827382708280329781328082308130) = box21998_5_gram14_run0 :=
  box21998_5_gram14_run0_eq

def box21998_5_gram14 : Tree 12 := .close 30 0x97417190946074bab4826072b73276918491409197817190619094609130813032104296928321839083b25376827382708280329781328082308130
private theorem box21998_5_gram14_checked : box21998_5_gram14.checkToFrom row21998Orientation.signs (fun _ => false) box21998_5_gram12_right = true :=
  Tree.checkToFrom_close_eq box21998_5_gram14_run (by decide +kernel)

def box21998_5_gram12 : Tree 12 := .split 21 0x409194604091946040917190946040919781719094604091978171909781719094609130908370828032 0 8 (178891081315237) box21998_5_gram13 box21998_5_gram14
private theorem box21998_5_gram12_checked : box21998_5_gram12.checkToFrom row21998Orientation.signs (fun _ => false) box21998_5_gram10_right = true :=
  Tree.checkToFrom_split_eq box21998_5_gram12_run box21998_5_gram12_left_eq box21998_5_gram12_right_eq box21998_5_gram13_checked box21998_5_gram14_checked

def box21998_5_gram10 : Tree 12 := .split 5 0x97839180908373828032 2 8 (48174404649998) box21998_5_gram11 box21998_5_gram12
private theorem box21998_5_gram10_checked : box21998_5_gram10.checkToFrom row21998Orientation.signs (fun _ => false) box21998_5_gram9_left = true :=
  Tree.checkToFrom_split_eq box21998_5_gram10_run box21998_5_gram10_left_eq box21998_5_gram10_right_eq box21998_5_gram11_checked box21998_5_gram12_checked

private def box21998_5_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_5_gram9_right.bind (run row21998Orientation.signs 4 0x9783b75371537382))).map Grid.toRows)
private def box21998_5_gram15_run0 : Option (Grid 12) := box21998_5_gram15_run0Rows.map Grid.ofRows
private theorem box21998_5_gram15_run0_eq : (box21998_5_gram9_right.bind (run row21998Orientation.signs 4 0x9783b75371537382)) = box21998_5_gram15_run0 := by decide +kernel

private theorem box21998_5_gram15_run : box21998_5_gram9_right.bind (run row21998Orientation.signs 4 0x9783b75371537382) = box21998_5_gram15_run0 :=
  box21998_5_gram15_run0_eq

private def box21998_5_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_5_gram15_run0 0 0 0 8 (183304498599787) false).map Grid.toRows)
private def box21998_5_gram15_left : Option (Grid 12) := box21998_5_gram15_leftRows.map Grid.ofRows
private theorem box21998_5_gram15_left_eq : splitChild? row21998Orientation.signs box21998_5_gram15_run0 0 0 0 8 (183304498599787) false = box21998_5_gram15_left := by decide +kernel

private def box21998_5_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_5_gram15_run0 0 0 0 8 (183304498599787) true).map Grid.toRows)
private def box21998_5_gram15_right : Option (Grid 12) := box21998_5_gram15_rightRows.map Grid.ofRows
private theorem box21998_5_gram15_right_eq : splitChild? row21998Orientation.signs box21998_5_gram15_run0 0 0 0 8 (183304498599787) true = box21998_5_gram15_right := by decide +kernel

private def box21998_5_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_5_gram15_left.bind (run row21998Orientation.signs 32 0x91877194978171909460974074ba7194709440919781b49074907190946074ba40919781b051b4909460b1984091b05194609130b198b09390837182708291808130))).map Grid.toRows)
private def box21998_5_gram16_run0 : Option (Grid 12) := box21998_5_gram16_run0Rows.map Grid.ofRows
private theorem box21998_5_gram16_run0_eq : (box21998_5_gram15_left.bind (run row21998Orientation.signs 32 0x91877194978171909460974074ba7194709440919781b49074907190946074ba40919781b051b4909460b1984091b05194609130b198b09390837182708291808130)) = box21998_5_gram16_run0 := by decide +kernel

private def box21998_5_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_5_gram16_run0.bind (run row21998Orientation.signs 1 0x9187))).map Grid.toRows)
private def box21998_5_gram16_run32 : Option (Grid 12) := box21998_5_gram16_run32Rows.map Grid.ofRows
private theorem box21998_5_gram16_run32_eq : (box21998_5_gram16_run0.bind (run row21998Orientation.signs 1 0x9187)) = box21998_5_gram16_run32 := by decide +kernel

private theorem box21998_5_gram16_run : box21998_5_gram15_left.bind (run row21998Orientation.signs 33 0x91877194978171909460974074ba7194709440919781b49074907190946074ba40919781b051b4909460b1984091b05194609130b198b09390837182708291808130) = box21998_5_gram16_run32 :=
  run_from_eq row21998Orientation.signs 32 1 0x91877194978171909460974074ba7194709440919781b49074907190946074ba40919781b051b4909460b1984091b05194609130b198b09390837182708291808130 box21998_5_gram16_run0_eq (box21998_5_gram16_run32_eq)

def box21998_5_gram16 : Tree 12 := .close 33 0x91877194978171909460974074ba7194709440919781b49074907190946074ba40919781b051b4909460b1984091b05194609130b198b09390837182708291808130
private theorem box21998_5_gram16_checked : box21998_5_gram16.checkToFrom row21998Orientation.signs (fun _ => false) box21998_5_gram15_left = true :=
  Tree.checkToFrom_close_eq box21998_5_gram16_run (by decide +kernel)

private def box21998_5_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_5_gram15_right.bind (run row21998Orientation.signs 4 0x9130908391808130))).map Grid.toRows)
private def box21998_5_gram17_run0 : Option (Grid 12) := box21998_5_gram17_run0Rows.map Grid.ofRows
private theorem box21998_5_gram17_run0_eq : (box21998_5_gram15_right.bind (run row21998Orientation.signs 4 0x9130908391808130)) = box21998_5_gram17_run0 := by decide +kernel

private theorem box21998_5_gram17_run : box21998_5_gram15_right.bind (run row21998Orientation.signs 4 0x9130908391808130) = box21998_5_gram17_run0 :=
  box21998_5_gram17_run0_eq

private def box21998_5_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_5_gram17_run0 0 0 2 8 (88671848640432) false).map Grid.toRows)
private def box21998_5_gram17_left : Option (Grid 12) := box21998_5_gram17_leftRows.map Grid.ofRows
private theorem box21998_5_gram17_left_eq : splitChild? row21998Orientation.signs box21998_5_gram17_run0 0 0 2 8 (88671848640432) false = box21998_5_gram17_left := by decide +kernel

private def box21998_5_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_5_gram17_run0 0 0 2 8 (88671848640432) true).map Grid.toRows)
private def box21998_5_gram17_right : Option (Grid 12) := box21998_5_gram17_rightRows.map Grid.ofRows
private theorem box21998_5_gram17_right_eq : splitChild? row21998Orientation.signs box21998_5_gram17_run0 0 0 2 8 (88671848640432) true = box21998_5_gram17_right := by decide +kernel

private def box21998_5_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_5_gram17_left.bind (run row21998Orientation.signs 24 0x4091b051769071909460b198b83240919781719094603210b25340919781946021303210218376827182708240919460))).map Grid.toRows)
private def box21998_5_gram18_run0 : Option (Grid 12) := box21998_5_gram18_run0Rows.map Grid.ofRows
private theorem box21998_5_gram18_run0_eq : (box21998_5_gram17_left.bind (run row21998Orientation.signs 24 0x4091b051769071909460b198b83240919781719094603210b25340919781946021303210218376827182708240919460)) = box21998_5_gram18_run0 := by decide +kernel

private theorem box21998_5_gram18_run : box21998_5_gram17_left.bind (run row21998Orientation.signs 24 0x4091b051769071909460b198b83240919781719094603210b25340919781946021303210218376827182708240919460) = box21998_5_gram18_run0 :=
  box21998_5_gram18_run0_eq

private def box21998_5_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_5_gram18_run0 0 0 0 8 (194654498589948) false).map Grid.toRows)
private def box21998_5_gram18_left : Option (Grid 12) := box21998_5_gram18_leftRows.map Grid.ofRows
private theorem box21998_5_gram18_left_eq : splitChild? row21998Orientation.signs box21998_5_gram18_run0 0 0 0 8 (194654498589948) false = box21998_5_gram18_left := by decide +kernel

private def box21998_5_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_5_gram18_run0 0 0 0 8 (194654498589948) true).map Grid.toRows)
private def box21998_5_gram18_right : Option (Grid 12) := box21998_5_gram18_rightRows.map Grid.ofRows
private theorem box21998_5_gram18_right_eq : splitChild? row21998Orientation.signs box21998_5_gram18_run0 0 0 0 8 (194654498589948) true = box21998_5_gram18_right := by decide +kernel

private def box21998_5_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_5_gram18_left.bind (run row21998Orientation.signs 32 0x21877184817471648472849174914291978194717190946074ba76826072b732769140919781b490719061909460913021304296b09392839083b25373827082978132808130))).map Grid.toRows)
private def box21998_5_gram19_run0 : Option (Grid 12) := box21998_5_gram19_run0Rows.map Grid.ofRows
private theorem box21998_5_gram19_run0_eq : (box21998_5_gram18_left.bind (run row21998Orientation.signs 32 0x21877184817471648472849174914291978194717190946074ba76826072b732769140919781b490719061909460913021304296b09392839083b25373827082978132808130)) = box21998_5_gram19_run0 := by decide +kernel

private def box21998_5_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_5_gram19_run0.bind (run row21998Orientation.signs 3 0x218771848174))).map Grid.toRows)
private def box21998_5_gram19_run32 : Option (Grid 12) := box21998_5_gram19_run32Rows.map Grid.ofRows
private theorem box21998_5_gram19_run32_eq : (box21998_5_gram19_run0.bind (run row21998Orientation.signs 3 0x218771848174)) = box21998_5_gram19_run32 := by decide +kernel

private theorem box21998_5_gram19_run : box21998_5_gram18_left.bind (run row21998Orientation.signs 35 0x21877184817471648472849174914291978194717190946074ba76826072b732769140919781b490719061909460913021304296b09392839083b25373827082978132808130) = box21998_5_gram19_run32 :=
  run_from_eq row21998Orientation.signs 32 3 0x21877184817471648472849174914291978194717190946074ba76826072b732769140919781b490719061909460913021304296b09392839083b25373827082978132808130 box21998_5_gram19_run0_eq (box21998_5_gram19_run32_eq)

def box21998_5_gram19 : Tree 12 := .close 35 0x21877184817471648472849174914291978194717190946074ba76826072b732769140919781b490719061909460913021304296b09392839083b25373827082978132808130
private theorem box21998_5_gram19_checked : box21998_5_gram19.checkToFrom row21998Orientation.signs (fun _ => false) box21998_5_gram18_left = true :=
  Tree.checkToFrom_close_eq box21998_5_gram19_run (by decide +kernel)

private def box21998_5_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_5_gram18_right.bind (run row21998Orientation.signs 32 0xb7a4b73274919781b49071909460321074bab4a7b253b392b092738271826072b73274914091b4909460213071203210b0989283918321839083b25376827382718270826082b8323280218082308130))).map Grid.toRows)
private def box21998_5_gram20_run0 : Option (Grid 12) := box21998_5_gram20_run0Rows.map Grid.ofRows
private theorem box21998_5_gram20_run0_eq : (box21998_5_gram18_right.bind (run row21998Orientation.signs 32 0xb7a4b73274919781b49071909460321074bab4a7b253b392b092738271826072b73274914091b4909460213071203210b0989283918321839083b25376827382718270826082b8323280218082308130)) = box21998_5_gram20_run0 := by decide +kernel

private def box21998_5_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_5_gram20_run0.bind (run row21998Orientation.signs 8 0xb7a4b73274919781b490719094603210))).map Grid.toRows)
private def box21998_5_gram20_run32 : Option (Grid 12) := box21998_5_gram20_run32Rows.map Grid.ofRows
private theorem box21998_5_gram20_run32_eq : (box21998_5_gram20_run0.bind (run row21998Orientation.signs 8 0xb7a4b73274919781b490719094603210)) = box21998_5_gram20_run32 := by decide +kernel

private theorem box21998_5_gram20_run : box21998_5_gram18_right.bind (run row21998Orientation.signs 40 0xb7a4b73274919781b49071909460321074bab4a7b253b392b092738271826072b73274914091b4909460213071203210b0989283918321839083b25376827382718270826082b8323280218082308130) = box21998_5_gram20_run32 :=
  run_from_eq row21998Orientation.signs 32 8 0xb7a4b73274919781b49071909460321074bab4a7b253b392b092738271826072b73274914091b4909460213071203210b0989283918321839083b25376827382718270826082b8323280218082308130 box21998_5_gram20_run0_eq (box21998_5_gram20_run32_eq)

def box21998_5_gram20 : Tree 12 := .close 40 0xb7a4b73274919781b49071909460321074bab4a7b253b392b092738271826072b73274914091b4909460213071203210b0989283918321839083b25376827382718270826082b8323280218082308130
private theorem box21998_5_gram20_checked : box21998_5_gram20.checkToFrom row21998Orientation.signs (fun _ => false) box21998_5_gram18_right = true :=
  Tree.checkToFrom_close_eq box21998_5_gram20_run (by decide +kernel)

def box21998_5_gram18 : Tree 12 := .split 24 0x4091b051769071909460b198b83240919781719094603210b25340919781946021303210218376827182708240919460 0 8 (194654498589948) box21998_5_gram19 box21998_5_gram20
private theorem box21998_5_gram18_checked : box21998_5_gram18.checkToFrom row21998Orientation.signs (fun _ => false) box21998_5_gram17_left = true :=
  Tree.checkToFrom_split_eq box21998_5_gram18_run box21998_5_gram18_left_eq box21998_5_gram18_right_eq box21998_5_gram19_checked box21998_5_gram20_checked

private def box21998_5_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_5_gram17_right.bind (run row21998Orientation.signs 12 0x719040919781b05171909460b19876827182708240919460))).map Grid.toRows)
private def box21998_5_gram21_run0 : Option (Grid 12) := box21998_5_gram21_run0Rows.map Grid.ofRows
private theorem box21998_5_gram21_run0_eq : (box21998_5_gram17_right.bind (run row21998Orientation.signs 12 0x719040919781b05171909460b19876827182708240919460)) = box21998_5_gram21_run0 := by decide +kernel

private theorem box21998_5_gram21_run : box21998_5_gram17_right.bind (run row21998Orientation.signs 12 0x719040919781b05171909460b19876827182708240919460) = box21998_5_gram21_run0 :=
  box21998_5_gram21_run0_eq

private def box21998_5_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_5_gram21_run0 0 0 0 8 (194654498589948) false).map Grid.toRows)
private def box21998_5_gram21_left : Option (Grid 12) := box21998_5_gram21_leftRows.map Grid.ofRows
private theorem box21998_5_gram21_left_eq : splitChild? row21998Orientation.signs box21998_5_gram21_run0 0 0 0 8 (194654498589948) false = box21998_5_gram21_left := by decide +kernel

private def box21998_5_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_5_gram21_run0 0 0 0 8 (194654498589948) true).map Grid.toRows)
private def box21998_5_gram21_right : Option (Grid 12) := box21998_5_gram21_rightRows.map Grid.ofRows
private theorem box21998_5_gram21_right_eq : splitChild? row21998Orientation.signs box21998_5_gram21_run0 0 0 0 8 (194654498589948) true = box21998_5_gram21_right := by decide +kernel

private def box21998_5_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_5_gram21_left.bind (run row21998Orientation.signs 32 0x9187718471648472849142919471974174907190946074ba7682b732769140919781b49071906190946091304296b09392839083b25373827082328021808130))).map Grid.toRows)
private def box21998_5_gram22_run0 : Option (Grid 12) := box21998_5_gram22_run0Rows.map Grid.ofRows
private theorem box21998_5_gram22_run0_eq : (box21998_5_gram21_left.bind (run row21998Orientation.signs 32 0x9187718471648472849142919471974174907190946074ba7682b732769140919781b49071906190946091304296b09392839083b25373827082328021808130)) = box21998_5_gram22_run0 := by decide +kernel

private theorem box21998_5_gram22_run : box21998_5_gram21_left.bind (run row21998Orientation.signs 32 0x9187718471648472849142919471974174907190946074ba7682b732769140919781b49071906190946091304296b09392839083b25373827082328021808130) = box21998_5_gram22_run0 :=
  box21998_5_gram22_run0_eq

def box21998_5_gram22 : Tree 12 := .close 32 0x9187718471648472849142919471974174907190946074ba7682b732769140919781b49071906190946091304296b09392839083b25373827082328021808130
private theorem box21998_5_gram22_checked : box21998_5_gram22.checkToFrom row21998Orientation.signs (fun _ => false) box21998_5_gram21_left = true :=
  Tree.checkToFrom_close_eq box21998_5_gram22_run (by decide +kernel)

private def box21998_5_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_5_gram21_right.bind (run row21998Orientation.signs 32 0x97609740764074ba6072749140919781b4907190946076826072b732769140919781b0517190619094609130b19891839083b25373827082b832978132808130))).map Grid.toRows)
private def box21998_5_gram23_run0 : Option (Grid 12) := box21998_5_gram23_run0Rows.map Grid.ofRows
private theorem box21998_5_gram23_run0_eq : (box21998_5_gram21_right.bind (run row21998Orientation.signs 32 0x97609740764074ba6072749140919781b4907190946076826072b732769140919781b0517190619094609130b19891839083b25373827082b832978132808130)) = box21998_5_gram23_run0 := by decide +kernel

private theorem box21998_5_gram23_run : box21998_5_gram21_right.bind (run row21998Orientation.signs 32 0x97609740764074ba6072749140919781b4907190946076826072b732769140919781b0517190619094609130b19891839083b25373827082b832978132808130) = box21998_5_gram23_run0 :=
  box21998_5_gram23_run0_eq

def box21998_5_gram23 : Tree 12 := .close 32 0x97609740764074ba6072749140919781b4907190946076826072b732769140919781b0517190619094609130b19891839083b25373827082b832978132808130
private theorem box21998_5_gram23_checked : box21998_5_gram23.checkToFrom row21998Orientation.signs (fun _ => false) box21998_5_gram21_right = true :=
  Tree.checkToFrom_close_eq box21998_5_gram23_run (by decide +kernel)

def box21998_5_gram21 : Tree 12 := .split 12 0x719040919781b05171909460b19876827182708240919460 0 8 (194654498589948) box21998_5_gram22 box21998_5_gram23
private theorem box21998_5_gram21_checked : box21998_5_gram21.checkToFrom row21998Orientation.signs (fun _ => false) box21998_5_gram17_right = true :=
  Tree.checkToFrom_split_eq box21998_5_gram21_run box21998_5_gram21_left_eq box21998_5_gram21_right_eq box21998_5_gram22_checked box21998_5_gram23_checked

def box21998_5_gram17 : Tree 12 := .split 4 0x9130908391808130 2 8 (88671848640432) box21998_5_gram18 box21998_5_gram21
private theorem box21998_5_gram17_checked : box21998_5_gram17.checkToFrom row21998Orientation.signs (fun _ => false) box21998_5_gram15_right = true :=
  Tree.checkToFrom_split_eq box21998_5_gram17_run box21998_5_gram17_left_eq box21998_5_gram17_right_eq box21998_5_gram18_checked box21998_5_gram21_checked

def box21998_5_gram15 : Tree 12 := .split 4 0x9783b75371537382 0 8 (183304498599787) box21998_5_gram16 box21998_5_gram17
private theorem box21998_5_gram15_checked : box21998_5_gram15.checkToFrom row21998Orientation.signs (fun _ => false) box21998_5_gram9_right = true :=
  Tree.checkToFrom_split_eq box21998_5_gram15_run box21998_5_gram15_left_eq box21998_5_gram15_right_eq box21998_5_gram16_checked box21998_5_gram17_checked

def box21998_5_gram9 : Tree 12 := .split 2 0x82308410 2 8 (68423126645215) box21998_5_gram10 box21998_5_gram15
private theorem box21998_5_gram9_checked : box21998_5_gram9.checkToFrom row21998Orientation.signs (fun _ => false) box21998_5_gram3_right = true :=
  Tree.checkToFrom_split_eq box21998_5_gram9_run box21998_5_gram9_left_eq box21998_5_gram9_right_eq box21998_5_gram10_checked box21998_5_gram15_checked

def box21998_5_gram3 : Tree 12 := .split 1 0xb832 0 8 (160604498619464) box21998_5_gram4 box21998_5_gram9
private theorem box21998_5_gram3_checked : box21998_5_gram3.checkToFrom row21998Orientation.signs (fun _ => false) box21998_5_gram2_left = true :=
  Tree.checkToFrom_split_eq box21998_5_gram3_run box21998_5_gram3_left_eq box21998_5_gram3_right_eq box21998_5_gram4_checked box21998_5_gram9_checked

private theorem box21998_5_gram24_run : box21998_5_gram2_right.bind (run row21998Orientation.signs 0 0x0) = box21998_5_gram2_right :=
  run_from_zero row21998Orientation.signs 0 box21998_5_gram2_right

private def box21998_5_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_5_gram2_right 0 0 0 8 (160604498619464) false).map Grid.toRows)
private def box21998_5_gram24_left : Option (Grid 12) := box21998_5_gram24_leftRows.map Grid.ofRows
private theorem box21998_5_gram24_left_eq : splitChild? row21998Orientation.signs box21998_5_gram2_right 0 0 0 8 (160604498619464) false = box21998_5_gram24_left := by decide +kernel

private def box21998_5_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_5_gram2_right 0 0 0 8 (160604498619464) true).map Grid.toRows)
private def box21998_5_gram24_right : Option (Grid 12) := box21998_5_gram24_rightRows.map Grid.ofRows
private theorem box21998_5_gram24_right_eq : splitChild? row21998Orientation.signs box21998_5_gram2_right 0 0 0 8 (160604498619464) true = box21998_5_gram24_right := by decide +kernel

private def box21998_5_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_5_gram24_left.bind (run row21998Orientation.signs 9 0x853185212180812082102153325121808230))).map Grid.toRows)
private def box21998_5_gram25_run0 : Option (Grid 12) := box21998_5_gram25_run0Rows.map Grid.ofRows
private theorem box21998_5_gram25_run0_eq : (box21998_5_gram24_left.bind (run row21998Orientation.signs 9 0x853185212180812082102153325121808230)) = box21998_5_gram25_run0 := by decide +kernel

private theorem box21998_5_gram25_run : box21998_5_gram24_left.bind (run row21998Orientation.signs 9 0x853185212180812082102153325121808230) = box21998_5_gram25_run0 :=
  box21998_5_gram25_run0_eq

def box21998_5_gram25 : Tree 12 := .close 9 0x853185212180812082102153325121808230
private theorem box21998_5_gram25_checked : box21998_5_gram25.checkToFrom row21998Orientation.signs (fun _ => false) box21998_5_gram24_left = true :=
  Tree.checkToFrom_close_eq box21998_5_gram25_run (by decide +kernel)

private def box21998_5_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_5_gram24_right.bind (run row21998Orientation.signs 3 0x918081308410))).map Grid.toRows)
private def box21998_5_gram26_run0 : Option (Grid 12) := box21998_5_gram26_run0Rows.map Grid.ofRows
private theorem box21998_5_gram26_run0_eq : (box21998_5_gram24_right.bind (run row21998Orientation.signs 3 0x918081308410)) = box21998_5_gram26_run0 := by decide +kernel

private theorem box21998_5_gram26_run : box21998_5_gram24_right.bind (run row21998Orientation.signs 3 0x918081308410) = box21998_5_gram26_run0 :=
  box21998_5_gram26_run0_eq

private def box21998_5_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_5_gram26_run0 0 0 2 8 (153889078834632) false).map Grid.toRows)
private def box21998_5_gram26_left : Option (Grid 12) := box21998_5_gram26_leftRows.map Grid.ofRows
private theorem box21998_5_gram26_left_eq : splitChild? row21998Orientation.signs box21998_5_gram26_run0 0 0 2 8 (153889078834632) false = box21998_5_gram26_left := by decide +kernel

private def box21998_5_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_5_gram26_run0 0 0 2 8 (153889078834632) true).map Grid.toRows)
private def box21998_5_gram26_right : Option (Grid 12) := box21998_5_gram26_rightRows.map Grid.ofRows
private theorem box21998_5_gram26_right_eq : splitChild? row21998Orientation.signs box21998_5_gram26_run0 0 0 2 8 (153889078834632) true = box21998_5_gram26_right := by decide +kernel

private def box21998_5_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_5_gram26_left.bind (run row21998Orientation.signs 2 0x97837382))).map Grid.toRows)
private def box21998_5_gram27_run0 : Option (Grid 12) := box21998_5_gram27_run0Rows.map Grid.ofRows
private theorem box21998_5_gram27_run0_eq : (box21998_5_gram26_left.bind (run row21998Orientation.signs 2 0x97837382)) = box21998_5_gram27_run0 := by decide +kernel

private theorem box21998_5_gram27_run : box21998_5_gram26_left.bind (run row21998Orientation.signs 2 0x97837382) = box21998_5_gram27_run0 :=
  box21998_5_gram27_run0_eq

private def box21998_5_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_5_gram27_run0 0 0 0 8 (183304498599787) false).map Grid.toRows)
private def box21998_5_gram27_left : Option (Grid 12) := box21998_5_gram27_leftRows.map Grid.ofRows
private theorem box21998_5_gram27_left_eq : splitChild? row21998Orientation.signs box21998_5_gram27_run0 0 0 0 8 (183304498599787) false = box21998_5_gram27_left := by decide +kernel

private def box21998_5_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_5_gram27_run0 0 0 0 8 (183304498599787) true).map Grid.toRows)
private def box21998_5_gram27_right : Option (Grid 12) := box21998_5_gram27_rightRows.map Grid.ofRows
private theorem box21998_5_gram27_right_eq : splitChild? row21998Orientation.signs box21998_5_gram27_run0 0 0 0 8 (183304498599787) true = box21998_5_gram27_right := by decide +kernel

private def box21998_5_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_5_gram27_left.bind (run row21998Orientation.signs 27 0x74bab732b49074909460b2537382709140919781b051946091303210b1987185b093908371827082b132b85185318521918021808130))).map Grid.toRows)
private def box21998_5_gram28_run0 : Option (Grid 12) := box21998_5_gram28_run0Rows.map Grid.ofRows
private theorem box21998_5_gram28_run0_eq : (box21998_5_gram27_left.bind (run row21998Orientation.signs 27 0x74bab732b49074909460b2537382709140919781b051946091303210b1987185b093908371827082b132b85185318521918021808130)) = box21998_5_gram28_run0 := by decide +kernel

private theorem box21998_5_gram28_run : box21998_5_gram27_left.bind (run row21998Orientation.signs 27 0x74bab732b49074909460b2537382709140919781b051946091303210b1987185b093908371827082b132b85185318521918021808130) = box21998_5_gram28_run0 :=
  box21998_5_gram28_run0_eq

def box21998_5_gram28 : Tree 12 := .close 27 0x74bab732b49074909460b2537382709140919781b051946091303210b1987185b093908371827082b132b85185318521918021808130
private theorem box21998_5_gram28_checked : box21998_5_gram28.checkToFrom row21998Orientation.signs (fun _ => false) box21998_5_gram27_left = true :=
  Tree.checkToFrom_close_eq box21998_5_gram28_run (by decide +kernel)

private def box21998_5_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_5_gram27_right.bind (run row21998Orientation.signs 3 0x913090838130))).map Grid.toRows)
private def box21998_5_gram29_run0 : Option (Grid 12) := box21998_5_gram29_run0Rows.map Grid.ofRows
private theorem box21998_5_gram29_run0_eq : (box21998_5_gram27_right.bind (run row21998Orientation.signs 3 0x913090838130)) = box21998_5_gram29_run0 := by decide +kernel

private theorem box21998_5_gram29_run : box21998_5_gram27_right.bind (run row21998Orientation.signs 3 0x913090838130) = box21998_5_gram29_run0 :=
  box21998_5_gram29_run0_eq

private def box21998_5_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_5_gram29_run0 0 0 2 8 (131404824735141) false).map Grid.toRows)
private def box21998_5_gram29_left : Option (Grid 12) := box21998_5_gram29_leftRows.map Grid.ofRows
private theorem box21998_5_gram29_left_eq : splitChild? row21998Orientation.signs box21998_5_gram29_run0 0 0 2 8 (131404824735141) false = box21998_5_gram29_left := by decide +kernel

private def box21998_5_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_5_gram29_run0 0 0 2 8 (131404824735141) true).map Grid.toRows)
private def box21998_5_gram29_right : Option (Grid 12) := box21998_5_gram29_rightRows.map Grid.ofRows
private theorem box21998_5_gram29_right_eq : splitChild? row21998Orientation.signs box21998_5_gram29_run0 0 0 2 8 (131404824735141) true = box21998_5_gram29_right := by decide +kernel

private theorem box21998_5_gram30_run : box21998_5_gram29_left.bind (run row21998Orientation.signs 0 0x0) = box21998_5_gram29_left :=
  run_from_zero row21998Orientation.signs 0 box21998_5_gram29_left

private def box21998_5_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_5_gram29_left 0 0 0 8 (194654498589948) false).map Grid.toRows)
private def box21998_5_gram30_left : Option (Grid 12) := box21998_5_gram30_leftRows.map Grid.ofRows
private theorem box21998_5_gram30_left_eq : splitChild? row21998Orientation.signs box21998_5_gram29_left 0 0 0 8 (194654498589948) false = box21998_5_gram30_left := by decide +kernel

private def box21998_5_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_5_gram29_left 0 0 0 8 (194654498589948) true).map Grid.toRows)
private def box21998_5_gram30_right : Option (Grid 12) := box21998_5_gram30_rightRows.map Grid.ofRows
private theorem box21998_5_gram30_right_eq : splitChild? row21998Orientation.signs box21998_5_gram29_left 0 0 0 8 (194654498589948) true = box21998_5_gram30_right := by decide +kernel

private def box21998_5_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_5_gram30_left.bind (run row21998Orientation.signs 19 0x74bab49074909460b73240919781b051719094609130b1989083715373827082b83232808130))).map Grid.toRows)
private def box21998_5_gram31_run0 : Option (Grid 12) := box21998_5_gram31_run0Rows.map Grid.ofRows
private theorem box21998_5_gram31_run0_eq : (box21998_5_gram30_left.bind (run row21998Orientation.signs 19 0x74bab49074909460b73240919781b051719094609130b1989083715373827082b83232808130)) = box21998_5_gram31_run0 := by decide +kernel

private theorem box21998_5_gram31_run : box21998_5_gram30_left.bind (run row21998Orientation.signs 19 0x74bab49074909460b73240919781b051719094609130b1989083715373827082b83232808130) = box21998_5_gram31_run0 :=
  box21998_5_gram31_run0_eq

def box21998_5_gram31 : Tree 12 := .close 19 0x74bab49074909460b73240919781b051719094609130b1989083715373827082b83232808130
private theorem box21998_5_gram31_checked : box21998_5_gram31.checkToFrom row21998Orientation.signs (fun _ => false) box21998_5_gram30_left = true :=
  Tree.checkToFrom_close_eq box21998_5_gram31_run (by decide +kernel)

private def box21998_5_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_5_gram30_right.bind (run row21998Orientation.signs 32 0x40919460849140919460409194604091946040919460769140919781b05171909460b1987185b83286914091978171906190946091309083b25373827082853232808130))).map Grid.toRows)
private def box21998_5_gram32_run0 : Option (Grid 12) := box21998_5_gram32_run0Rows.map Grid.ofRows
private theorem box21998_5_gram32_run0_eq : (box21998_5_gram30_right.bind (run row21998Orientation.signs 32 0x40919460849140919460409194604091946040919460769140919781b05171909460b1987185b83286914091978171906190946091309083b25373827082853232808130)) = box21998_5_gram32_run0 := by decide +kernel

private def box21998_5_gram32_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_5_gram32_run0.bind (run row21998Orientation.signs 2 0x40919460))).map Grid.toRows)
private def box21998_5_gram32_run32 : Option (Grid 12) := box21998_5_gram32_run32Rows.map Grid.ofRows
private theorem box21998_5_gram32_run32_eq : (box21998_5_gram32_run0.bind (run row21998Orientation.signs 2 0x40919460)) = box21998_5_gram32_run32 := by decide +kernel

private theorem box21998_5_gram32_run : box21998_5_gram30_right.bind (run row21998Orientation.signs 34 0x40919460849140919460409194604091946040919460769140919781b05171909460b1987185b83286914091978171906190946091309083b25373827082853232808130) = box21998_5_gram32_run32 :=
  run_from_eq row21998Orientation.signs 32 2 0x40919460849140919460409194604091946040919460769140919781b05171909460b1987185b83286914091978171906190946091309083b25373827082853232808130 box21998_5_gram32_run0_eq (box21998_5_gram32_run32_eq)

private def box21998_5_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_5_gram32_run32 0 0 2 8 (120162697685395) false).map Grid.toRows)
private def box21998_5_gram32_left : Option (Grid 12) := box21998_5_gram32_leftRows.map Grid.ofRows
private theorem box21998_5_gram32_left_eq : splitChild? row21998Orientation.signs box21998_5_gram32_run32 0 0 2 8 (120162697685395) false = box21998_5_gram32_left := by decide +kernel

private def box21998_5_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_5_gram32_run32 0 0 2 8 (120162697685395) true).map Grid.toRows)
private def box21998_5_gram32_right : Option (Grid 12) := box21998_5_gram32_rightRows.map Grid.ofRows
private theorem box21998_5_gram32_right_eq : splitChild? row21998Orientation.signs box21998_5_gram32_run32 0 0 2 8 (120162697685395) true = box21998_5_gram32_right := by decide +kernel

private def box21998_5_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_5_gram32_left.bind (run row21998Orientation.signs 28 0x76417490719061909460974074ba719461746072b73297819471b49074907190946074bab2537682738270826082b7324091b49032809460))).map Grid.toRows)
private def box21998_5_gram33_run0 : Option (Grid 12) := box21998_5_gram33_run0Rows.map Grid.ofRows
private theorem box21998_5_gram33_run0_eq : (box21998_5_gram32_left.bind (run row21998Orientation.signs 28 0x76417490719061909460974074ba719461746072b73297819471b49074907190946074bab2537682738270826082b7324091b49032809460)) = box21998_5_gram33_run0 := by decide +kernel

private theorem box21998_5_gram33_run : box21998_5_gram32_left.bind (run row21998Orientation.signs 28 0x76417490719061909460974074ba719461746072b73297819471b49074907190946074bab2537682738270826082b7324091b49032809460) = box21998_5_gram33_run0 :=
  box21998_5_gram33_run0_eq

def box21998_5_gram33 : Tree 12 := .close 28 0x76417490719061909460974074ba719461746072b73297819471b49074907190946074bab2537682738270826082b7324091b49032809460
private theorem box21998_5_gram33_checked : box21998_5_gram33.checkToFrom row21998Orientation.signs (fun _ => false) box21998_5_gram32_left = true :=
  Tree.checkToFrom_close_eq box21998_5_gram33_run (by decide +kernel)

private def box21998_5_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_5_gram32_right.bind (run row21998Orientation.signs 32 0x70424091428184719420842074ba4287429684757194b732753284919781928194715471b49074907190219094709460974074ba71852185b253b09273827082b73275324091548192818521b490328021809460))).map Grid.toRows)
private def box21998_5_gram34_run0 : Option (Grid 12) := box21998_5_gram34_run0Rows.map Grid.ofRows
private theorem box21998_5_gram34_run0_eq : (box21998_5_gram32_right.bind (run row21998Orientation.signs 32 0x70424091428184719420842074ba4287429684757194b732753284919781928194715471b49074907190219094709460974074ba71852185b253b09273827082b73275324091548192818521b490328021809460)) = box21998_5_gram34_run0 := by decide +kernel

private def box21998_5_gram34_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_5_gram34_run0.bind (run row21998Orientation.signs 10 0x70424091428184719420842074ba428742968475))).map Grid.toRows)
private def box21998_5_gram34_run32 : Option (Grid 12) := box21998_5_gram34_run32Rows.map Grid.ofRows
private theorem box21998_5_gram34_run32_eq : (box21998_5_gram34_run0.bind (run row21998Orientation.signs 10 0x70424091428184719420842074ba428742968475)) = box21998_5_gram34_run32 := by decide +kernel

private theorem box21998_5_gram34_run : box21998_5_gram32_right.bind (run row21998Orientation.signs 42 0x70424091428184719420842074ba4287429684757194b732753284919781928194715471b49074907190219094709460974074ba71852185b253b09273827082b73275324091548192818521b490328021809460) = box21998_5_gram34_run32 :=
  run_from_eq row21998Orientation.signs 32 10 0x70424091428184719420842074ba4287429684757194b732753284919781928194715471b49074907190219094709460974074ba71852185b253b09273827082b73275324091548192818521b490328021809460 box21998_5_gram34_run0_eq (box21998_5_gram34_run32_eq)

def box21998_5_gram34 : Tree 12 := .close 42 0x70424091428184719420842074ba4287429684757194b732753284919781928194715471b49074907190219094709460974074ba71852185b253b09273827082b73275324091548192818521b490328021809460
private theorem box21998_5_gram34_checked : box21998_5_gram34.checkToFrom row21998Orientation.signs (fun _ => false) box21998_5_gram32_right = true :=
  Tree.checkToFrom_close_eq box21998_5_gram34_run (by decide +kernel)

def box21998_5_gram32 : Tree 12 := .split 34 0x40919460849140919460409194604091946040919460769140919781b05171909460b1987185b83286914091978171906190946091309083b25373827082853232808130 2 8 (120162697685395) box21998_5_gram33 box21998_5_gram34
private theorem box21998_5_gram32_checked : box21998_5_gram32.checkToFrom row21998Orientation.signs (fun _ => false) box21998_5_gram30_right = true :=
  Tree.checkToFrom_split_eq box21998_5_gram32_run box21998_5_gram32_left_eq box21998_5_gram32_right_eq box21998_5_gram33_checked box21998_5_gram34_checked

def box21998_5_gram30 : Tree 12 := .split 0 0x0 0 8 (194654498589948) box21998_5_gram31 box21998_5_gram32
private theorem box21998_5_gram30_checked : box21998_5_gram30.checkToFrom row21998Orientation.signs (fun _ => false) box21998_5_gram29_left = true :=
  Tree.checkToFrom_split_eq box21998_5_gram30_run box21998_5_gram30_left_eq box21998_5_gram30_right_eq box21998_5_gram31_checked box21998_5_gram32_checked

private def box21998_5_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_5_gram29_right.bind (run row21998Orientation.signs 32 0x74ba74858475b453b73285327532849154815321738584754375853275325471719021909460321074ba7385b25371536052b7327532709140919781658154819281852153217490719061902190321073852185b2537153738275328491978192813251852153212190946021857153658273827182708285329281))).map Grid.toRows)
private def box21998_5_gram35_run0 : Option (Grid 12) := box21998_5_gram35_run0Rows.map Grid.ofRows
private theorem box21998_5_gram35_run0_eq : (box21998_5_gram29_right.bind (run row21998Orientation.signs 32 0x74ba74858475b453b73285327532849154815321738584754375853275325471719021909460321074ba7385b25371536052b7327532709140919781658154819281852153217490719061902190321073852185b2537153738275328491978192813251852153212190946021857153658273827182708285329281)) = box21998_5_gram35_run0 := by decide +kernel

private def box21998_5_gram35_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_5_gram35_run0.bind (run row21998Orientation.signs 30 0x74ba74858475b453b73285327532849154815321738584754375853275325471719021909460321074ba7385b25371536052b7327532709140919781))).map Grid.toRows)
private def box21998_5_gram35_run32 : Option (Grid 12) := box21998_5_gram35_run32Rows.map Grid.ofRows
private theorem box21998_5_gram35_run32_eq : (box21998_5_gram35_run0.bind (run row21998Orientation.signs 30 0x74ba74858475b453b73285327532849154815321738584754375853275325471719021909460321074ba7385b25371536052b7327532709140919781)) = box21998_5_gram35_run32 := by decide +kernel

private theorem box21998_5_gram35_run : box21998_5_gram29_right.bind (run row21998Orientation.signs 62 0x74ba74858475b453b73285327532849154815321738584754375853275325471719021909460321074ba7385b25371536052b7327532709140919781658154819281852153217490719061902190321073852185b2537153738275328491978192813251852153212190946021857153658273827182708285329281) = box21998_5_gram35_run32 :=
  run_from_eq row21998Orientation.signs 32 30 0x74ba74858475b453b73285327532849154815321738584754375853275325471719021909460321074ba7385b25371536052b7327532709140919781658154819281852153217490719061902190321073852185b2537153738275328491978192813251852153212190946021857153658273827182708285329281 box21998_5_gram35_run0_eq (box21998_5_gram35_run32_eq)

def box21998_5_gram35 : Tree 12 := .close 62 0x74ba74858475b453b73285327532849154815321738584754375853275325471719021909460321074ba7385b25371536052b7327532709140919781658154819281852153217490719061902190321073852185b2537153738275328491978192813251852153212190946021857153658273827182708285329281
private theorem box21998_5_gram35_checked : box21998_5_gram35.checkToFrom row21998Orientation.signs (fun _ => false) box21998_5_gram29_right = true :=
  Tree.checkToFrom_close_eq box21998_5_gram35_run (by decide +kernel)

def box21998_5_gram29 : Tree 12 := .split 3 0x913090838130 2 8 (131404824735141) box21998_5_gram30 box21998_5_gram35
private theorem box21998_5_gram29_checked : box21998_5_gram29.checkToFrom row21998Orientation.signs (fun _ => false) box21998_5_gram27_right = true :=
  Tree.checkToFrom_split_eq box21998_5_gram29_run box21998_5_gram29_left_eq box21998_5_gram29_right_eq box21998_5_gram30_checked box21998_5_gram35_checked

def box21998_5_gram27 : Tree 12 := .split 2 0x97837382 0 8 (183304498599787) box21998_5_gram28 box21998_5_gram29
private theorem box21998_5_gram27_checked : box21998_5_gram27.checkToFrom row21998Orientation.signs (fun _ => false) box21998_5_gram26_left = true :=
  Tree.checkToFrom_split_eq box21998_5_gram27_run box21998_5_gram27_left_eq box21998_5_gram27_right_eq box21998_5_gram28_checked box21998_5_gram29_checked

private def box21998_5_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_5_gram26_right.bind (run row21998Orientation.signs 6 0x908292102185853291329281))).map Grid.toRows)
private def box21998_5_gram36_run0 : Option (Grid 12) := box21998_5_gram36_run0Rows.map Grid.ofRows
private theorem box21998_5_gram36_run0_eq : (box21998_5_gram26_right.bind (run row21998Orientation.signs 6 0x908292102185853291329281)) = box21998_5_gram36_run0 := by decide +kernel

private theorem box21998_5_gram36_run : box21998_5_gram26_right.bind (run row21998Orientation.signs 6 0x908292102185853291329281) = box21998_5_gram36_run0 :=
  box21998_5_gram36_run0_eq

def box21998_5_gram36 : Tree 12 := .close 6 0x908292102185853291329281
private theorem box21998_5_gram36_checked : box21998_5_gram36.checkToFrom row21998Orientation.signs (fun _ => false) box21998_5_gram26_right = true :=
  Tree.checkToFrom_close_eq box21998_5_gram36_run (by decide +kernel)

def box21998_5_gram26 : Tree 12 := .split 3 0x918081308410 2 8 (153889078834632) box21998_5_gram27 box21998_5_gram36
private theorem box21998_5_gram26_checked : box21998_5_gram26.checkToFrom row21998Orientation.signs (fun _ => false) box21998_5_gram24_right = true :=
  Tree.checkToFrom_split_eq box21998_5_gram26_run box21998_5_gram26_left_eq box21998_5_gram26_right_eq box21998_5_gram27_checked box21998_5_gram36_checked

def box21998_5_gram24 : Tree 12 := .split 0 0x0 0 8 (160604498619464) box21998_5_gram25 box21998_5_gram26
private theorem box21998_5_gram24_checked : box21998_5_gram24.checkToFrom row21998Orientation.signs (fun _ => false) box21998_5_gram2_right = true :=
  Tree.checkToFrom_split_eq box21998_5_gram24_run box21998_5_gram24_left_eq box21998_5_gram24_right_eq box21998_5_gram25_checked box21998_5_gram26_checked

def box21998_5_gram2 : Tree 12 := .split 13 0xb1325021213071203210b2532153213032102153703221303210 2 8 (108920570635650) box21998_5_gram3 box21998_5_gram24
private theorem box21998_5_gram2_checked : box21998_5_gram2.checkToFrom row21998Orientation.signs (fun _ => false) box21998_5_gram0_right = true :=
  Tree.checkToFrom_split_eq box21998_5_gram2_run box21998_5_gram2_left_eq box21998_5_gram2_right_eq box21998_5_gram3_checked box21998_5_gram24_checked

def box21998_5_gram0 : Tree 12 := .split 18 0xb13221303210b253215321303210215321303210215321303210b0932153853121303210 0 8 (115204498658819) box21998_5_gram1 box21998_5_gram2
private theorem box21998_5_gram0_checked : box21998_5_gram0.checkToFrom row21998Orientation.signs (fun _ => false) box21998_5_start = true :=
  Tree.checkToFrom_split_eq box21998_5_gram0_run box21998_5_gram0_left_eq box21998_5_gram0_right_eq box21998_5_gram1_checked box21998_5_gram2_checked

def box21998_5 : CoherenceTree 12 := .box box21998_5_gram0

theorem box21998_5_checked : box21998_5.withAngles row21998Pattern row21998Orientation.signs row21998Cuts
    (fun _ _ => false) (205635062673177, 206004498580110) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row21998Pattern) (s := row21998Orientation.signs) (cuts := row21998Cuts)
    (finish := (fun _ _ => false)) (b := (205635062673177, 206004498580110)) (t := box21998_5_gram0)
    box21998_5_start_eq box21998_5_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
