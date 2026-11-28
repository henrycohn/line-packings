module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part22.Row11070Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part22.Row11070Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11070 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box11070_13_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11070Pattern row11070Cuts (208590549928640, 208959985835573)))).map Grid.toRows)
private def box11070_13_start : Option (Grid 12) := box11070_13_startRows.map Grid.ofRows
private theorem box11070_13_start_eq : (some (angleStart row11070Pattern row11070Cuts (208590549928640, 208959985835573))) = box11070_13_start := by decide +kernel

private theorem box11070_13_gram0_run : box11070_13_start.bind (run row11070Orientation.signs 0 0x0) = box11070_13_start :=
  run_from_zero row11070Orientation.signs 0 box11070_13_start

private def box11070_13_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11070Orientation.signs box11070_13_start 0 0 4 5 (114388534666666) false).map Grid.toRows)
private def box11070_13_gram0_left : Option (Grid 12) := box11070_13_gram0_leftRows.map Grid.ofRows
private theorem box11070_13_gram0_left_eq : splitChild? row11070Orientation.signs box11070_13_start 0 0 4 5 (114388534666666) false = box11070_13_gram0_left := by decide +kernel

private def box11070_13_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11070Orientation.signs box11070_13_start 0 0 4 5 (114388534666666) true).map Grid.toRows)
private def box11070_13_gram0_right : Option (Grid 12) := box11070_13_gram0_rightRows.map Grid.ofRows
private theorem box11070_13_gram0_right_eq : splitChild? row11070Orientation.signs box11070_13_start 0 0 4 5 (114388534666666) true = box11070_13_gram0_right := by decide +kernel

private theorem box11070_13_gram1_run : box11070_13_gram0_left.bind (run row11070Orientation.signs 0 0x0) = box11070_13_gram0_left :=
  run_from_zero row11070Orientation.signs 0 box11070_13_gram0_left

private def box11070_13_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11070Orientation.signs box11070_13_gram0_left 0 0 6 10 (-129787871000572) false).map Grid.toRows)
private def box11070_13_gram1_left : Option (Grid 12) := box11070_13_gram1_leftRows.map Grid.ofRows
private theorem box11070_13_gram1_left_eq : splitChild? row11070Orientation.signs box11070_13_gram0_left 0 0 6 10 (-129787871000572) false = box11070_13_gram1_left := by decide +kernel

private def box11070_13_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11070Orientation.signs box11070_13_gram0_left 0 0 6 10 (-129787871000572) true).map Grid.toRows)
private def box11070_13_gram1_right : Option (Grid 12) := box11070_13_gram1_rightRows.map Grid.ofRows
private theorem box11070_13_gram1_right_eq : splitChild? row11070Orientation.signs box11070_13_gram0_left 0 0 6 10 (-129787871000572) true = box11070_13_gram1_right := by decide +kernel

private theorem box11070_13_gram2_run : box11070_13_gram1_left.bind (run row11070Orientation.signs 0 0x0) = box11070_13_gram1_left :=
  run_from_zero row11070Orientation.signs 0 box11070_13_gram1_left

private def box11070_13_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11070Orientation.signs box11070_13_gram1_left 0 0 4 5 (71035413384497) false).map Grid.toRows)
private def box11070_13_gram2_left : Option (Grid 12) := box11070_13_gram2_leftRows.map Grid.ofRows
private theorem box11070_13_gram2_left_eq : splitChild? row11070Orientation.signs box11070_13_gram1_left 0 0 4 5 (71035413384497) false = box11070_13_gram2_left := by decide +kernel

private def box11070_13_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11070Orientation.signs box11070_13_gram1_left 0 0 4 5 (71035413384497) true).map Grid.toRows)
private def box11070_13_gram2_right : Option (Grid 12) := box11070_13_gram2_rightRows.map Grid.ofRows
private theorem box11070_13_gram2_right_eq : splitChild? row11070Orientation.signs box11070_13_gram1_left 0 0 4 5 (71035413384497) true = box11070_13_gram2_right := by decide +kernel

private def box11070_13_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11070_13_gram2_left.bind (run row11070Orientation.signs 1 0x65a4))).map Grid.toRows)
private def box11070_13_gram3_run0 : Option (Grid 12) := box11070_13_gram3_run0Rows.map Grid.ofRows
private theorem box11070_13_gram3_run0_eq : (box11070_13_gram2_left.bind (run row11070Orientation.signs 1 0x65a4)) = box11070_13_gram3_run0 := by decide +kernel

private theorem box11070_13_gram3_run : box11070_13_gram2_left.bind (run row11070Orientation.signs 1 0x65a4) = box11070_13_gram3_run0 :=
  box11070_13_gram3_run0_eq

private def box11070_13_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11070Orientation.signs box11070_13_gram3_run0 0 0 6 10 (-164513750915855) false).map Grid.toRows)
private def box11070_13_gram3_left : Option (Grid 12) := box11070_13_gram3_leftRows.map Grid.ofRows
private theorem box11070_13_gram3_left_eq : splitChild? row11070Orientation.signs box11070_13_gram3_run0 0 0 6 10 (-164513750915855) false = box11070_13_gram3_left := by decide +kernel

private def box11070_13_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11070Orientation.signs box11070_13_gram3_run0 0 0 6 10 (-164513750915855) true).map Grid.toRows)
private def box11070_13_gram3_right : Option (Grid 12) := box11070_13_gram3_rightRows.map Grid.ofRows
private theorem box11070_13_gram3_right_eq : splitChild? row11070Orientation.signs box11070_13_gram3_run0 0 0 6 10 (-164513750915855) true = box11070_13_gram3_right := by decide +kernel

private def box11070_13_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11070_13_gram3_left.bind (run row11070Orientation.signs 1 0xa062))).map Grid.toRows)
private def box11070_13_gram4_run0 : Option (Grid 12) := box11070_13_gram4_run0Rows.map Grid.ofRows
private theorem box11070_13_gram4_run0_eq : (box11070_13_gram3_left.bind (run row11070Orientation.signs 1 0xa062)) = box11070_13_gram4_run0 := by decide +kernel

private theorem box11070_13_gram4_run : box11070_13_gram3_left.bind (run row11070Orientation.signs 1 0xa062) = box11070_13_gram4_run0 :=
  box11070_13_gram4_run0_eq

def box11070_13_gram4 : Tree 12 := .close 1 0xa062
private theorem box11070_13_gram4_checked : box11070_13_gram4.checkToFrom row11070Orientation.signs (fun _ => false) box11070_13_gram3_left = true :=
  Tree.checkToFrom_close_eq box11070_13_gram4_run (by decide +kernel)

private def box11070_13_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11070_13_gram3_right.bind (run row11070Orientation.signs 4 0x873282a5a296a964))).map Grid.toRows)
private def box11070_13_gram5_run0 : Option (Grid 12) := box11070_13_gram5_run0Rows.map Grid.ofRows
private theorem box11070_13_gram5_run0_eq : (box11070_13_gram3_right.bind (run row11070Orientation.signs 4 0x873282a5a296a964)) = box11070_13_gram5_run0 := by decide +kernel

private theorem box11070_13_gram5_run : box11070_13_gram3_right.bind (run row11070Orientation.signs 4 0x873282a5a296a964) = box11070_13_gram5_run0 :=
  box11070_13_gram5_run0_eq

private def box11070_13_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11070Orientation.signs box11070_13_gram5_run0 0 0 4 5 (49358852743412) false).map Grid.toRows)
private def box11070_13_gram5_left : Option (Grid 12) := box11070_13_gram5_leftRows.map Grid.ofRows
private theorem box11070_13_gram5_left_eq : splitChild? row11070Orientation.signs box11070_13_gram5_run0 0 0 4 5 (49358852743412) false = box11070_13_gram5_left := by decide +kernel

private def box11070_13_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11070Orientation.signs box11070_13_gram5_run0 0 0 4 5 (49358852743412) true).map Grid.toRows)
private def box11070_13_gram5_right : Option (Grid 12) := box11070_13_gram5_rightRows.map Grid.ofRows
private theorem box11070_13_gram5_right_eq : splitChild? row11070Orientation.signs box11070_13_gram5_run0 0 0 4 5 (49358852743412) true = box11070_13_gram5_right := by decide +kernel

private def box11070_13_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11070_13_gram5_left.bind (run row11070Orientation.signs 6 0x956497ba9785a76565a49564))).map Grid.toRows)
private def box11070_13_gram6_run0 : Option (Grid 12) := box11070_13_gram6_run0Rows.map Grid.ofRows
private theorem box11070_13_gram6_run0_eq : (box11070_13_gram5_left.bind (run row11070Orientation.signs 6 0x956497ba9785a76565a49564)) = box11070_13_gram6_run0 := by decide +kernel

private theorem box11070_13_gram6_run : box11070_13_gram5_left.bind (run row11070Orientation.signs 6 0x956497ba9785a76565a49564) = box11070_13_gram6_run0 :=
  box11070_13_gram6_run0_eq

private def box11070_13_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11070Orientation.signs box11070_13_gram6_run0 0 0 6 10 (-147150810958214) false).map Grid.toRows)
private def box11070_13_gram6_left : Option (Grid 12) := box11070_13_gram6_leftRows.map Grid.ofRows
private theorem box11070_13_gram6_left_eq : splitChild? row11070Orientation.signs box11070_13_gram6_run0 0 0 6 10 (-147150810958214) false = box11070_13_gram6_left := by decide +kernel

private def box11070_13_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11070Orientation.signs box11070_13_gram6_run0 0 0 6 10 (-147150810958214) true).map Grid.toRows)
private def box11070_13_gram6_right : Option (Grid 12) := box11070_13_gram6_rightRows.map Grid.ofRows
private theorem box11070_13_gram6_right_eq : splitChild? row11070Orientation.signs box11070_13_gram6_run0 0 0 6 10 (-147150810958214) true = box11070_13_gram6_right := by decide +kernel

private def box11070_13_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11070_13_gram6_left.bind (run row11070Orientation.signs 5 0xa9b7b9a6978595a4a964))).map Grid.toRows)
private def box11070_13_gram7_run0 : Option (Grid 12) := box11070_13_gram7_run0Rows.map Grid.ofRows
private theorem box11070_13_gram7_run0_eq : (box11070_13_gram6_left.bind (run row11070Orientation.signs 5 0xa9b7b9a6978595a4a964)) = box11070_13_gram7_run0 := by decide +kernel

private theorem box11070_13_gram7_run : box11070_13_gram6_left.bind (run row11070Orientation.signs 5 0xa9b7b9a6978595a4a964) = box11070_13_gram7_run0 :=
  box11070_13_gram7_run0_eq

def box11070_13_gram7 : Tree 12 := .close 5 0xa9b7b9a6978595a4a964
private theorem box11070_13_gram7_checked : box11070_13_gram7.checkToFrom row11070Orientation.signs (fun _ => false) box11070_13_gram6_left = true :=
  Tree.checkToFrom_close_eq box11070_13_gram7_run (by decide +kernel)

private def box11070_13_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11070_13_gram6_right.bind (run row11070Orientation.signs 5 0xa9b7978597bab9a6a964))).map Grid.toRows)
private def box11070_13_gram8_run0 : Option (Grid 12) := box11070_13_gram8_run0Rows.map Grid.ofRows
private theorem box11070_13_gram8_run0_eq : (box11070_13_gram6_right.bind (run row11070Orientation.signs 5 0xa9b7978597bab9a6a964)) = box11070_13_gram8_run0 := by decide +kernel

private theorem box11070_13_gram8_run : box11070_13_gram6_right.bind (run row11070Orientation.signs 5 0xa9b7978597bab9a6a964) = box11070_13_gram8_run0 :=
  box11070_13_gram8_run0_eq

def box11070_13_gram8 : Tree 12 := .close 5 0xa9b7978597bab9a6a964
private theorem box11070_13_gram8_checked : box11070_13_gram8.checkToFrom row11070Orientation.signs (fun _ => false) box11070_13_gram6_right = true :=
  Tree.checkToFrom_close_eq box11070_13_gram8_run (by decide +kernel)

def box11070_13_gram6 : Tree 12 := .split 6 0x956497ba9785a76565a49564 6 10 (-147150810958214) box11070_13_gram7 box11070_13_gram8
private theorem box11070_13_gram6_checked : box11070_13_gram6.checkToFrom row11070Orientation.signs (fun _ => false) box11070_13_gram5_left = true :=
  Tree.checkToFrom_split_eq box11070_13_gram6_run box11070_13_gram6_left_eq box11070_13_gram6_right_eq box11070_13_gram7_checked box11070_13_gram8_checked

private def box11070_13_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11070_13_gram5_right.bind (run row11070Orientation.signs 2 0x956465a4))).map Grid.toRows)
private def box11070_13_gram9_run0 : Option (Grid 12) := box11070_13_gram9_run0Rows.map Grid.ofRows
private theorem box11070_13_gram9_run0_eq : (box11070_13_gram5_right.bind (run row11070Orientation.signs 2 0x956465a4)) = box11070_13_gram9_run0 := by decide +kernel

private theorem box11070_13_gram9_run : box11070_13_gram5_right.bind (run row11070Orientation.signs 2 0x956465a4) = box11070_13_gram9_run0 :=
  box11070_13_gram9_run0_eq

private def box11070_13_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11070Orientation.signs box11070_13_gram9_run0 0 0 6 10 (-147150810958214) false).map Grid.toRows)
private def box11070_13_gram9_left : Option (Grid 12) := box11070_13_gram9_leftRows.map Grid.ofRows
private theorem box11070_13_gram9_left_eq : splitChild? row11070Orientation.signs box11070_13_gram9_run0 0 0 6 10 (-147150810958214) false = box11070_13_gram9_left := by decide +kernel

private def box11070_13_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11070Orientation.signs box11070_13_gram9_run0 0 0 6 10 (-147150810958214) true).map Grid.toRows)
private def box11070_13_gram9_right : Option (Grid 12) := box11070_13_gram9_rightRows.map Grid.ofRows
private theorem box11070_13_gram9_right_eq : splitChild? row11070Orientation.signs box11070_13_gram9_run0 0 0 6 10 (-147150810958214) true = box11070_13_gram9_right := by decide +kernel

private def box11070_13_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11070_13_gram9_left.bind (run row11070Orientation.signs 8 0x9785956497bab9a69785a76565a4a964))).map Grid.toRows)
private def box11070_13_gram10_run0 : Option (Grid 12) := box11070_13_gram10_run0Rows.map Grid.ofRows
private theorem box11070_13_gram10_run0_eq : (box11070_13_gram9_left.bind (run row11070Orientation.signs 8 0x9785956497bab9a69785a76565a4a964)) = box11070_13_gram10_run0 := by decide +kernel

private theorem box11070_13_gram10_run : box11070_13_gram9_left.bind (run row11070Orientation.signs 8 0x9785956497bab9a69785a76565a4a964) = box11070_13_gram10_run0 :=
  box11070_13_gram10_run0_eq

def box11070_13_gram10 : Tree 12 := .close 8 0x9785956497bab9a69785a76565a4a964
private theorem box11070_13_gram10_checked : box11070_13_gram10.checkToFrom row11070Orientation.signs (fun _ => false) box11070_13_gram9_left = true :=
  Tree.checkToFrom_close_eq box11070_13_gram10_run (by decide +kernel)

private def box11070_13_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11070_13_gram9_right.bind (run row11070Orientation.signs 11 0xa7b6a7867685a865876186a9869476ba84a9a765a964))).map Grid.toRows)
private def box11070_13_gram11_run0 : Option (Grid 12) := box11070_13_gram11_run0Rows.map Grid.ofRows
private theorem box11070_13_gram11_run0_eq : (box11070_13_gram9_right.bind (run row11070Orientation.signs 11 0xa7b6a7867685a865876186a9869476ba84a9a765a964)) = box11070_13_gram11_run0 := by decide +kernel

private theorem box11070_13_gram11_run : box11070_13_gram9_right.bind (run row11070Orientation.signs 11 0xa7b6a7867685a865876186a9869476ba84a9a765a964) = box11070_13_gram11_run0 :=
  box11070_13_gram11_run0_eq

def box11070_13_gram11 : Tree 12 := .close 11 0xa7b6a7867685a865876186a9869476ba84a9a765a964
private theorem box11070_13_gram11_checked : box11070_13_gram11.checkToFrom row11070Orientation.signs (fun _ => false) box11070_13_gram9_right = true :=
  Tree.checkToFrom_close_eq box11070_13_gram11_run (by decide +kernel)

def box11070_13_gram9 : Tree 12 := .split 2 0x956465a4 6 10 (-147150810958214) box11070_13_gram10 box11070_13_gram11
private theorem box11070_13_gram9_checked : box11070_13_gram9.checkToFrom row11070Orientation.signs (fun _ => false) box11070_13_gram5_right = true :=
  Tree.checkToFrom_split_eq box11070_13_gram9_run box11070_13_gram9_left_eq box11070_13_gram9_right_eq box11070_13_gram10_checked box11070_13_gram11_checked

def box11070_13_gram5 : Tree 12 := .split 4 0x873282a5a296a964 4 5 (49358852743412) box11070_13_gram6 box11070_13_gram9
private theorem box11070_13_gram5_checked : box11070_13_gram5.checkToFrom row11070Orientation.signs (fun _ => false) box11070_13_gram3_right = true :=
  Tree.checkToFrom_split_eq box11070_13_gram5_run box11070_13_gram5_left_eq box11070_13_gram5_right_eq box11070_13_gram6_checked box11070_13_gram9_checked

def box11070_13_gram3 : Tree 12 := .split 1 0x65a4 6 10 (-164513750915855) box11070_13_gram4 box11070_13_gram5
private theorem box11070_13_gram3_checked : box11070_13_gram3.checkToFrom row11070Orientation.signs (fun _ => false) box11070_13_gram2_left = true :=
  Tree.checkToFrom_split_eq box11070_13_gram3_run box11070_13_gram3_left_eq box11070_13_gram3_right_eq box11070_13_gram4_checked box11070_13_gram5_checked

private def box11070_13_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11070_13_gram2_right.bind (run row11070Orientation.signs 2 0x74a5a765))).map Grid.toRows)
private def box11070_13_gram12_run0 : Option (Grid 12) := box11070_13_gram12_run0Rows.map Grid.ofRows
private theorem box11070_13_gram12_run0_eq : (box11070_13_gram2_right.bind (run row11070Orientation.signs 2 0x74a5a765)) = box11070_13_gram12_run0 := by decide +kernel

private theorem box11070_13_gram12_run : box11070_13_gram2_right.bind (run row11070Orientation.signs 2 0x74a5a765) = box11070_13_gram12_run0 :=
  box11070_13_gram12_run0_eq

private def box11070_13_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11070Orientation.signs box11070_13_gram12_run0 0 0 6 10 (-168413672716496) false).map Grid.toRows)
private def box11070_13_gram12_left : Option (Grid 12) := box11070_13_gram12_leftRows.map Grid.ofRows
private theorem box11070_13_gram12_left_eq : splitChild? row11070Orientation.signs box11070_13_gram12_run0 0 0 6 10 (-168413672716496) false = box11070_13_gram12_left := by decide +kernel

private def box11070_13_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11070Orientation.signs box11070_13_gram12_run0 0 0 6 10 (-168413672716496) true).map Grid.toRows)
private def box11070_13_gram12_right : Option (Grid 12) := box11070_13_gram12_rightRows.map Grid.ofRows
private theorem box11070_13_gram12_right_eq : splitChild? row11070Orientation.signs box11070_13_gram12_run0 0 0 6 10 (-168413672716496) true = box11070_13_gram12_right := by decide +kernel

private def box11070_13_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11070_13_gram12_left.bind (run row11070Orientation.signs 1 0xa062))).map Grid.toRows)
private def box11070_13_gram13_run0 : Option (Grid 12) := box11070_13_gram13_run0Rows.map Grid.ofRows
private theorem box11070_13_gram13_run0_eq : (box11070_13_gram12_left.bind (run row11070Orientation.signs 1 0xa062)) = box11070_13_gram13_run0 := by decide +kernel

private theorem box11070_13_gram13_run : box11070_13_gram12_left.bind (run row11070Orientation.signs 1 0xa062) = box11070_13_gram13_run0 :=
  box11070_13_gram13_run0_eq

def box11070_13_gram13 : Tree 12 := .close 1 0xa062
private theorem box11070_13_gram13_checked : box11070_13_gram13.checkToFrom row11070Orientation.signs (fun _ => false) box11070_13_gram12_left = true :=
  Tree.checkToFrom_close_eq box11070_13_gram13_run (by decide +kernel)

private def box11070_13_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11070_13_gram12_right.bind (run row11070Orientation.signs 2 0x92a6a964))).map Grid.toRows)
private def box11070_13_gram14_run0 : Option (Grid 12) := box11070_13_gram14_run0Rows.map Grid.ofRows
private theorem box11070_13_gram14_run0_eq : (box11070_13_gram12_right.bind (run row11070Orientation.signs 2 0x92a6a964)) = box11070_13_gram14_run0 := by decide +kernel

private theorem box11070_13_gram14_run : box11070_13_gram12_right.bind (run row11070Orientation.signs 2 0x92a6a964) = box11070_13_gram14_run0 :=
  box11070_13_gram14_run0_eq

private def box11070_13_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11070Orientation.signs box11070_13_gram14_run0 0 0 4 5 (92711974025581) false).map Grid.toRows)
private def box11070_13_gram14_left : Option (Grid 12) := box11070_13_gram14_leftRows.map Grid.ofRows
private theorem box11070_13_gram14_left_eq : splitChild? row11070Orientation.signs box11070_13_gram14_run0 0 0 4 5 (92711974025581) false = box11070_13_gram14_left := by decide +kernel

private def box11070_13_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11070Orientation.signs box11070_13_gram14_run0 0 0 4 5 (92711974025581) true).map Grid.toRows)
private def box11070_13_gram14_right : Option (Grid 12) := box11070_13_gram14_rightRows.map Grid.ofRows
private theorem box11070_13_gram14_right_eq : splitChild? row11070Orientation.signs box11070_13_gram14_run0 0 0 4 5 (92711974025581) true = box11070_13_gram14_right := by decide +kernel

private def box11070_13_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11070_13_gram14_left.bind (run row11070Orientation.signs 11 0x429692a882a5a254429692a8a254429692a882a5a254))).map Grid.toRows)
private def box11070_13_gram15_run0 : Option (Grid 12) := box11070_13_gram15_run0Rows.map Grid.ofRows
private theorem box11070_13_gram15_run0_eq : (box11070_13_gram14_left.bind (run row11070Orientation.signs 11 0x429692a882a5a254429692a8a254429692a882a5a254)) = box11070_13_gram15_run0 := by decide +kernel

private theorem box11070_13_gram15_run : box11070_13_gram14_left.bind (run row11070Orientation.signs 11 0x429692a882a5a254429692a8a254429692a882a5a254) = box11070_13_gram15_run0 :=
  box11070_13_gram15_run0_eq

private def box11070_13_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11070Orientation.signs box11070_13_gram15_run0 0 0 6 10 (-149100771858534) false).map Grid.toRows)
private def box11070_13_gram15_left : Option (Grid 12) := box11070_13_gram15_leftRows.map Grid.ofRows
private theorem box11070_13_gram15_left_eq : splitChild? row11070Orientation.signs box11070_13_gram15_run0 0 0 6 10 (-149100771858534) false = box11070_13_gram15_left := by decide +kernel

private def box11070_13_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11070Orientation.signs box11070_13_gram15_run0 0 0 6 10 (-149100771858534) true).map Grid.toRows)
private def box11070_13_gram15_right : Option (Grid 12) := box11070_13_gram15_rightRows.map Grid.ofRows
private theorem box11070_13_gram15_right_eq : splitChild? row11070Orientation.signs box11070_13_gram15_run0 0 0 6 10 (-149100771858534) true = box11070_13_gram15_right := by decide +kernel

private def box11070_13_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11070_13_gram15_left.bind (run row11070Orientation.signs 6 0x812082a9a29682a5a964a264))).map Grid.toRows)
private def box11070_13_gram16_run0 : Option (Grid 12) := box11070_13_gram16_run0Rows.map Grid.ofRows
private theorem box11070_13_gram16_run0_eq : (box11070_13_gram15_left.bind (run row11070Orientation.signs 6 0x812082a9a29682a5a964a264)) = box11070_13_gram16_run0 := by decide +kernel

private theorem box11070_13_gram16_run : box11070_13_gram15_left.bind (run row11070Orientation.signs 6 0x812082a9a29682a5a964a264) = box11070_13_gram16_run0 :=
  box11070_13_gram16_run0_eq

def box11070_13_gram16 : Tree 12 := .close 6 0x812082a9a29682a5a964a264
private theorem box11070_13_gram16_checked : box11070_13_gram16.checkToFrom row11070Orientation.signs (fun _ => false) box11070_13_gram15_left = true :=
  Tree.checkToFrom_close_eq box11070_13_gram16_run (by decide +kernel)

private def box11070_13_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11070_13_gram15_right.bind (run row11070Orientation.signs 5 0x812082a982a5a964a254))).map Grid.toRows)
private def box11070_13_gram17_run0 : Option (Grid 12) := box11070_13_gram17_run0Rows.map Grid.ofRows
private theorem box11070_13_gram17_run0_eq : (box11070_13_gram15_right.bind (run row11070Orientation.signs 5 0x812082a982a5a964a254)) = box11070_13_gram17_run0 := by decide +kernel

private theorem box11070_13_gram17_run : box11070_13_gram15_right.bind (run row11070Orientation.signs 5 0x812082a982a5a964a254) = box11070_13_gram17_run0 :=
  box11070_13_gram17_run0_eq

def box11070_13_gram17 : Tree 12 := .close 5 0x812082a982a5a964a254
private theorem box11070_13_gram17_checked : box11070_13_gram17.checkToFrom row11070Orientation.signs (fun _ => false) box11070_13_gram15_right = true :=
  Tree.checkToFrom_close_eq box11070_13_gram17_run (by decide +kernel)

def box11070_13_gram15 : Tree 12 := .split 11 0x429692a882a5a254429692a8a254429692a882a5a254 6 10 (-149100771858534) box11070_13_gram16 box11070_13_gram17
private theorem box11070_13_gram15_checked : box11070_13_gram15.checkToFrom row11070Orientation.signs (fun _ => false) box11070_13_gram14_left = true :=
  Tree.checkToFrom_split_eq box11070_13_gram15_run box11070_13_gram15_left_eq box11070_13_gram15_right_eq box11070_13_gram16_checked box11070_13_gram17_checked

private def box11070_13_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11070_13_gram14_right.bind (run row11070Orientation.signs 18 0x8496867584758765869465747654875384a28452534274a582a542a5a7647654a2547452))).map Grid.toRows)
private def box11070_13_gram18_run0 : Option (Grid 12) := box11070_13_gram18_run0Rows.map Grid.ofRows
private theorem box11070_13_gram18_run0_eq : (box11070_13_gram14_right.bind (run row11070Orientation.signs 18 0x8496867584758765869465747654875384a28452534274a582a542a5a7647654a2547452)) = box11070_13_gram18_run0 := by decide +kernel

private theorem box11070_13_gram18_run : box11070_13_gram14_right.bind (run row11070Orientation.signs 18 0x8496867584758765869465747654875384a28452534274a582a542a5a7647654a2547452) = box11070_13_gram18_run0 :=
  box11070_13_gram18_run0_eq

def box11070_13_gram18 : Tree 12 := .close 18 0x8496867584758765869465747654875384a28452534274a582a542a5a7647654a2547452
private theorem box11070_13_gram18_checked : box11070_13_gram18.checkToFrom row11070Orientation.signs (fun _ => false) box11070_13_gram14_right = true :=
  Tree.checkToFrom_close_eq box11070_13_gram18_run (by decide +kernel)

def box11070_13_gram14 : Tree 12 := .split 2 0x92a6a964 4 5 (92711974025581) box11070_13_gram15 box11070_13_gram18
private theorem box11070_13_gram14_checked : box11070_13_gram14.checkToFrom row11070Orientation.signs (fun _ => false) box11070_13_gram12_right = true :=
  Tree.checkToFrom_split_eq box11070_13_gram14_run box11070_13_gram14_left_eq box11070_13_gram14_right_eq box11070_13_gram15_checked box11070_13_gram18_checked

def box11070_13_gram12 : Tree 12 := .split 2 0x74a5a765 6 10 (-168413672716496) box11070_13_gram13 box11070_13_gram14
private theorem box11070_13_gram12_checked : box11070_13_gram12.checkToFrom row11070Orientation.signs (fun _ => false) box11070_13_gram2_right = true :=
  Tree.checkToFrom_split_eq box11070_13_gram12_run box11070_13_gram12_left_eq box11070_13_gram12_right_eq box11070_13_gram13_checked box11070_13_gram14_checked

def box11070_13_gram2 : Tree 12 := .split 0 0x0 4 5 (71035413384497) box11070_13_gram3 box11070_13_gram12
private theorem box11070_13_gram2_checked : box11070_13_gram2.checkToFrom row11070Orientation.signs (fun _ => false) box11070_13_gram1_left = true :=
  Tree.checkToFrom_split_eq box11070_13_gram2_run box11070_13_gram2_left_eq box11070_13_gram2_right_eq box11070_13_gram3_checked box11070_13_gram12_checked

private theorem box11070_13_gram19_run : box11070_13_gram1_right.bind (run row11070Orientation.signs 0 0x0) = box11070_13_gram1_right :=
  run_from_zero row11070Orientation.signs 0 box11070_13_gram1_right

private def box11070_13_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11070Orientation.signs box11070_13_gram1_right 0 0 4 5 (71035413384497) false).map Grid.toRows)
private def box11070_13_gram19_left : Option (Grid 12) := box11070_13_gram19_leftRows.map Grid.ofRows
private theorem box11070_13_gram19_left_eq : splitChild? row11070Orientation.signs box11070_13_gram1_right 0 0 4 5 (71035413384497) false = box11070_13_gram19_left := by decide +kernel

private def box11070_13_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11070Orientation.signs box11070_13_gram1_right 0 0 4 5 (71035413384497) true).map Grid.toRows)
private def box11070_13_gram19_right : Option (Grid 12) := box11070_13_gram19_rightRows.map Grid.ofRows
private theorem box11070_13_gram19_right_eq : splitChild? row11070Orientation.signs box11070_13_gram1_right 0 0 4 5 (71035413384497) true = box11070_13_gram19_right := by decide +kernel

private def box11070_13_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11070_13_gram19_left.bind (run row11070Orientation.signs 3 0x873282a5a254))).map Grid.toRows)
private def box11070_13_gram20_run0 : Option (Grid 12) := box11070_13_gram20_run0Rows.map Grid.ofRows
private theorem box11070_13_gram20_run0_eq : (box11070_13_gram19_left.bind (run row11070Orientation.signs 3 0x873282a5a254)) = box11070_13_gram20_run0 := by decide +kernel

private theorem box11070_13_gram20_run : box11070_13_gram19_left.bind (run row11070Orientation.signs 3 0x873282a5a254) = box11070_13_gram20_run0 :=
  box11070_13_gram20_run0_eq

private def box11070_13_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11070Orientation.signs box11070_13_gram20_run0 0 0 6 10 (-90201813583071) false).map Grid.toRows)
private def box11070_13_gram20_left : Option (Grid 12) := box11070_13_gram20_leftRows.map Grid.ofRows
private theorem box11070_13_gram20_left_eq : splitChild? row11070Orientation.signs box11070_13_gram20_run0 0 0 6 10 (-90201813583071) false = box11070_13_gram20_left := by decide +kernel

private def box11070_13_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11070Orientation.signs box11070_13_gram20_run0 0 0 6 10 (-90201813583071) true).map Grid.toRows)
private def box11070_13_gram20_right : Option (Grid 12) := box11070_13_gram20_rightRows.map Grid.ofRows
private theorem box11070_13_gram20_right_eq : splitChild? row11070Orientation.signs box11070_13_gram20_run0 0 0 6 10 (-90201813583071) true = box11070_13_gram20_right := by decide +kernel

private def box11070_13_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11070_13_gram20_left.bind (run row11070Orientation.signs 14 0xb5a8b875b5a87465b8a965a884a6b896849686a9869484a9b4a6a964))).map Grid.toRows)
private def box11070_13_gram21_run0 : Option (Grid 12) := box11070_13_gram21_run0Rows.map Grid.ofRows
private theorem box11070_13_gram21_run0_eq : (box11070_13_gram20_left.bind (run row11070Orientation.signs 14 0xb5a8b875b5a87465b8a965a884a6b896849686a9869484a9b4a6a964)) = box11070_13_gram21_run0 := by decide +kernel

private theorem box11070_13_gram21_run : box11070_13_gram20_left.bind (run row11070Orientation.signs 14 0xb5a8b875b5a87465b8a965a884a6b896849686a9869484a9b4a6a964) = box11070_13_gram21_run0 :=
  box11070_13_gram21_run0_eq

private def box11070_13_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11070Orientation.signs box11070_13_gram21_run0 0 0 4 5 (49358852743412) false).map Grid.toRows)
private def box11070_13_gram21_left : Option (Grid 12) := box11070_13_gram21_leftRows.map Grid.ofRows
private theorem box11070_13_gram21_left_eq : splitChild? row11070Orientation.signs box11070_13_gram21_run0 0 0 4 5 (49358852743412) false = box11070_13_gram21_left := by decide +kernel

private def box11070_13_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11070Orientation.signs box11070_13_gram21_run0 0 0 4 5 (49358852743412) true).map Grid.toRows)
private def box11070_13_gram21_right : Option (Grid 12) := box11070_13_gram21_rightRows.map Grid.ofRows
private theorem box11070_13_gram21_right_eq : splitChild? row11070Orientation.signs box11070_13_gram21_run0 0 0 4 5 (49358852743412) true = box11070_13_gram21_right := by decide +kernel

private def box11070_13_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11070_13_gram21_left.bind (run row11070Orientation.signs 12 0xb5a8b875a765b5a87685b875874274a582a5b564a2548254))).map Grid.toRows)
private def box11070_13_gram22_run0 : Option (Grid 12) := box11070_13_gram22_run0Rows.map Grid.ofRows
private theorem box11070_13_gram22_run0_eq : (box11070_13_gram21_left.bind (run row11070Orientation.signs 12 0xb5a8b875a765b5a87685b875874274a582a5b564a2548254)) = box11070_13_gram22_run0 := by decide +kernel

private theorem box11070_13_gram22_run : box11070_13_gram21_left.bind (run row11070Orientation.signs 12 0xb5a8b875a765b5a87685b875874274a582a5b564a2548254) = box11070_13_gram22_run0 :=
  box11070_13_gram22_run0_eq

private def box11070_13_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11070Orientation.signs box11070_13_gram22_run0 0 0 6 10 (-109994842291822) false).map Grid.toRows)
private def box11070_13_gram22_left : Option (Grid 12) := box11070_13_gram22_leftRows.map Grid.ofRows
private theorem box11070_13_gram22_left_eq : splitChild? row11070Orientation.signs box11070_13_gram22_run0 0 0 6 10 (-109994842291822) false = box11070_13_gram22_left := by decide +kernel

private def box11070_13_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11070Orientation.signs box11070_13_gram22_run0 0 0 6 10 (-109994842291822) true).map Grid.toRows)
private def box11070_13_gram22_right : Option (Grid 12) := box11070_13_gram22_rightRows.map Grid.ofRows
private theorem box11070_13_gram22_right_eq : splitChild? row11070Orientation.signs box11070_13_gram22_run0 0 0 6 10 (-109994842291822) true = box11070_13_gram22_right := by decide +kernel

private def box11070_13_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11070_13_gram22_left.bind (run row11070Orientation.signs 19 0xa897a8b6a7b697857685b875b564956497ba87ba76ba86a965a8b9a6b4a69785a76595a4a964))).map Grid.toRows)
private def box11070_13_gram23_run0 : Option (Grid 12) := box11070_13_gram23_run0Rows.map Grid.ofRows
private theorem box11070_13_gram23_run0_eq : (box11070_13_gram22_left.bind (run row11070Orientation.signs 19 0xa897a8b6a7b697857685b875b564956497ba87ba76ba86a965a8b9a6b4a69785a76595a4a964)) = box11070_13_gram23_run0 := by decide +kernel

private theorem box11070_13_gram23_run : box11070_13_gram22_left.bind (run row11070Orientation.signs 19 0xa897a8b6a7b697857685b875b564956497ba87ba76ba86a965a8b9a6b4a69785a76595a4a964) = box11070_13_gram23_run0 :=
  box11070_13_gram23_run0_eq

def box11070_13_gram23 : Tree 12 := .close 19 0xa897a8b6a7b697857685b875b564956497ba87ba76ba86a965a8b9a6b4a69785a76595a4a964
private theorem box11070_13_gram23_checked : box11070_13_gram23.checkToFrom row11070Orientation.signs (fun _ => false) box11070_13_gram22_left = true :=
  Tree.checkToFrom_close_eq box11070_13_gram23_run (by decide +kernel)

private def box11070_13_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11070_13_gram22_right.bind (run row11070Orientation.signs 12 0x65a8a8b6b87587bab5a8a8b6b875b5a4b8a986a9b4a6a964))).map Grid.toRows)
private def box11070_13_gram24_run0 : Option (Grid 12) := box11070_13_gram24_run0Rows.map Grid.ofRows
private theorem box11070_13_gram24_run0_eq : (box11070_13_gram22_right.bind (run row11070Orientation.signs 12 0x65a8a8b6b87587bab5a8a8b6b875b5a4b8a986a9b4a6a964)) = box11070_13_gram24_run0 := by decide +kernel

private theorem box11070_13_gram24_run : box11070_13_gram22_right.bind (run row11070Orientation.signs 12 0x65a8a8b6b87587bab5a8a8b6b875b5a4b8a986a9b4a6a964) = box11070_13_gram24_run0 :=
  box11070_13_gram24_run0_eq

def box11070_13_gram24 : Tree 12 := .close 12 0x65a8a8b6b87587bab5a8a8b6b875b5a4b8a986a9b4a6a964
private theorem box11070_13_gram24_checked : box11070_13_gram24.checkToFrom row11070Orientation.signs (fun _ => false) box11070_13_gram22_right = true :=
  Tree.checkToFrom_close_eq box11070_13_gram24_run (by decide +kernel)

def box11070_13_gram22 : Tree 12 := .split 12 0xb5a8b875a765b5a87685b875874274a582a5b564a2548254 6 10 (-109994842291822) box11070_13_gram23 box11070_13_gram24
private theorem box11070_13_gram22_checked : box11070_13_gram22.checkToFrom row11070Orientation.signs (fun _ => false) box11070_13_gram21_left = true :=
  Tree.checkToFrom_split_eq box11070_13_gram22_run box11070_13_gram22_left_eq box11070_13_gram22_right_eq box11070_13_gram23_checked box11070_13_gram24_checked

private def box11070_13_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11070_13_gram21_right.bind (run row11070Orientation.signs 9 0xb875b5a487bab5a8b486a7b5b4a5b875b5a4))).map Grid.toRows)
private def box11070_13_gram25_run0 : Option (Grid 12) := box11070_13_gram25_run0Rows.map Grid.ofRows
private theorem box11070_13_gram25_run0_eq : (box11070_13_gram21_right.bind (run row11070Orientation.signs 9 0xb875b5a487bab5a8b486a7b5b4a5b875b5a4)) = box11070_13_gram25_run0 := by decide +kernel

private theorem box11070_13_gram25_run : box11070_13_gram21_right.bind (run row11070Orientation.signs 9 0xb875b5a487bab5a8b486a7b5b4a5b875b5a4) = box11070_13_gram25_run0 :=
  box11070_13_gram25_run0_eq

def box11070_13_gram25 : Tree 12 := .close 9 0xb875b5a487bab5a8b486a7b5b4a5b875b5a4
private theorem box11070_13_gram25_checked : box11070_13_gram25.checkToFrom row11070Orientation.signs (fun _ => false) box11070_13_gram21_right = true :=
  Tree.checkToFrom_close_eq box11070_13_gram25_run (by decide +kernel)

def box11070_13_gram21 : Tree 12 := .split 14 0xb5a8b875b5a87465b8a965a884a6b896849686a9869484a9b4a6a964 4 5 (49358852743412) box11070_13_gram22 box11070_13_gram25
private theorem box11070_13_gram21_checked : box11070_13_gram21.checkToFrom row11070Orientation.signs (fun _ => false) box11070_13_gram20_left = true :=
  Tree.checkToFrom_split_eq box11070_13_gram21_run box11070_13_gram21_left_eq box11070_13_gram21_right_eq box11070_13_gram22_checked box11070_13_gram25_checked

private def box11070_13_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11070_13_gram20_right.bind (run row11070Orientation.signs 23 0xb5a886a965a8b875b5a4a964a6b986a9b5a8b9a6b4a6a964a6b9b8a9b896a964a6b986a9b9a6a964a6b9a9b6b9a6))).map Grid.toRows)
private def box11070_13_gram26_run0 : Option (Grid 12) := box11070_13_gram26_run0Rows.map Grid.ofRows
private theorem box11070_13_gram26_run0_eq : (box11070_13_gram20_right.bind (run row11070Orientation.signs 23 0xb5a886a965a8b875b5a4a964a6b986a9b5a8b9a6b4a6a964a6b9b8a9b896a964a6b986a9b9a6a964a6b9a9b6b9a6)) = box11070_13_gram26_run0 := by decide +kernel

private theorem box11070_13_gram26_run : box11070_13_gram20_right.bind (run row11070Orientation.signs 23 0xb5a886a965a8b875b5a4a964a6b986a9b5a8b9a6b4a6a964a6b9b8a9b896a964a6b986a9b9a6a964a6b9a9b6b9a6) = box11070_13_gram26_run0 :=
  box11070_13_gram26_run0_eq

private def box11070_13_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11070Orientation.signs box11070_13_gram26_run0 0 0 4 5 (49358852743412) false).map Grid.toRows)
private def box11070_13_gram26_left : Option (Grid 12) := box11070_13_gram26_leftRows.map Grid.ofRows
private theorem box11070_13_gram26_left_eq : splitChild? row11070Orientation.signs box11070_13_gram26_run0 0 0 4 5 (49358852743412) false = box11070_13_gram26_left := by decide +kernel

private def box11070_13_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11070Orientation.signs box11070_13_gram26_run0 0 0 4 5 (49358852743412) true).map Grid.toRows)
private def box11070_13_gram26_right : Option (Grid 12) := box11070_13_gram26_rightRows.map Grid.ofRows
private theorem box11070_13_gram26_right_eq : splitChild? row11070Orientation.signs box11070_13_gram26_run0 0 0 4 5 (49358852743412) true = box11070_13_gram26_right := by decide +kernel

private def box11070_13_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11070_13_gram26_left.bind (run row11070Orientation.signs 7 0xa9b8b87587bab5a8a7b5b875b5a4))).map Grid.toRows)
private def box11070_13_gram27_run0 : Option (Grid 12) := box11070_13_gram27_run0Rows.map Grid.ofRows
private theorem box11070_13_gram27_run0_eq : (box11070_13_gram26_left.bind (run row11070Orientation.signs 7 0xa9b8b87587bab5a8a7b5b875b5a4)) = box11070_13_gram27_run0 := by decide +kernel

private theorem box11070_13_gram27_run : box11070_13_gram26_left.bind (run row11070Orientation.signs 7 0xa9b8b87587bab5a8a7b5b875b5a4) = box11070_13_gram27_run0 :=
  box11070_13_gram27_run0_eq

def box11070_13_gram27 : Tree 12 := .close 7 0xa9b8b87587bab5a8a7b5b875b5a4
private theorem box11070_13_gram27_checked : box11070_13_gram27.checkToFrom row11070Orientation.signs (fun _ => false) box11070_13_gram26_left = true :=
  Tree.checkToFrom_close_eq box11070_13_gram27_run (by decide +kernel)

private def box11070_13_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11070_13_gram26_right.bind (run row11070Orientation.signs 4 0x42a5a285826565a4))).map Grid.toRows)
private def box11070_13_gram28_run0 : Option (Grid 12) := box11070_13_gram28_run0Rows.map Grid.ofRows
private theorem box11070_13_gram28_run0_eq : (box11070_13_gram26_right.bind (run row11070Orientation.signs 4 0x42a5a285826565a4)) = box11070_13_gram28_run0 := by decide +kernel

private theorem box11070_13_gram28_run : box11070_13_gram26_right.bind (run row11070Orientation.signs 4 0x42a5a285826565a4) = box11070_13_gram28_run0 :=
  box11070_13_gram28_run0_eq

def box11070_13_gram28 : Tree 12 := .close 4 0x42a5a285826565a4
private theorem box11070_13_gram28_checked : box11070_13_gram28.checkToFrom row11070Orientation.signs (fun _ => false) box11070_13_gram26_right = true :=
  Tree.checkToFrom_close_eq box11070_13_gram28_run (by decide +kernel)

def box11070_13_gram26 : Tree 12 := .split 23 0xb5a886a965a8b875b5a4a964a6b986a9b5a8b9a6b4a6a964a6b9b8a9b896a964a6b986a9b9a6a964a6b9a9b6b9a6 4 5 (49358852743412) box11070_13_gram27 box11070_13_gram28
private theorem box11070_13_gram26_checked : box11070_13_gram26.checkToFrom row11070Orientation.signs (fun _ => false) box11070_13_gram20_right = true :=
  Tree.checkToFrom_split_eq box11070_13_gram26_run box11070_13_gram26_left_eq box11070_13_gram26_right_eq box11070_13_gram27_checked box11070_13_gram28_checked

def box11070_13_gram20 : Tree 12 := .split 3 0x873282a5a254 6 10 (-90201813583071) box11070_13_gram21 box11070_13_gram26
private theorem box11070_13_gram20_checked : box11070_13_gram20.checkToFrom row11070Orientation.signs (fun _ => false) box11070_13_gram19_left = true :=
  Tree.checkToFrom_split_eq box11070_13_gram20_run box11070_13_gram20_left_eq box11070_13_gram20_right_eq box11070_13_gram21_checked box11070_13_gram26_checked

private def box11070_13_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11070_13_gram19_right.bind (run row11070Orientation.signs 2 0x87535342))).map Grid.toRows)
private def box11070_13_gram29_run0 : Option (Grid 12) := box11070_13_gram29_run0Rows.map Grid.ofRows
private theorem box11070_13_gram29_run0_eq : (box11070_13_gram19_right.bind (run row11070Orientation.signs 2 0x87535342)) = box11070_13_gram29_run0 := by decide +kernel

private theorem box11070_13_gram29_run : box11070_13_gram19_right.bind (run row11070Orientation.signs 2 0x87535342) = box11070_13_gram29_run0 :=
  box11070_13_gram29_run0_eq

private def box11070_13_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11070Orientation.signs box11070_13_gram29_run0 0 0 6 10 (-90201813583071) false).map Grid.toRows)
private def box11070_13_gram29_left : Option (Grid 12) := box11070_13_gram29_leftRows.map Grid.ofRows
private theorem box11070_13_gram29_left_eq : splitChild? row11070Orientation.signs box11070_13_gram29_run0 0 0 6 10 (-90201813583071) false = box11070_13_gram29_left := by decide +kernel

private def box11070_13_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11070Orientation.signs box11070_13_gram29_run0 0 0 6 10 (-90201813583071) true).map Grid.toRows)
private def box11070_13_gram29_right : Option (Grid 12) := box11070_13_gram29_rightRows.map Grid.ofRows
private theorem box11070_13_gram29_right_eq : splitChild? row11070Orientation.signs box11070_13_gram29_run0 0 0 6 10 (-90201813583071) true = box11070_13_gram29_right := by decide +kernel

private def box11070_13_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11070_13_gram29_left.bind (run row11070Orientation.signs 19 0x54bab5a8b486b875846587bab8a9b5a865a8b8a6b89686a9a7b5b8a5b5a4869484a9b4a6a964))).map Grid.toRows)
private def box11070_13_gram30_run0 : Option (Grid 12) := box11070_13_gram30_run0Rows.map Grid.ofRows
private theorem box11070_13_gram30_run0_eq : (box11070_13_gram29_left.bind (run row11070Orientation.signs 19 0x54bab5a8b486b875846587bab8a9b5a865a8b8a6b89686a9a7b5b8a5b5a4869484a9b4a6a964)) = box11070_13_gram30_run0 := by decide +kernel

private theorem box11070_13_gram30_run : box11070_13_gram29_left.bind (run row11070Orientation.signs 19 0x54bab5a8b486b875846587bab8a9b5a865a8b8a6b89686a9a7b5b8a5b5a4869484a9b4a6a964) = box11070_13_gram30_run0 :=
  box11070_13_gram30_run0_eq

def box11070_13_gram30 : Tree 12 := .close 19 0x54bab5a8b486b875846587bab8a9b5a865a8b8a6b89686a9a7b5b8a5b5a4869484a9b4a6a964
private theorem box11070_13_gram30_checked : box11070_13_gram30.checkToFrom row11070Orientation.signs (fun _ => false) box11070_13_gram29_left = true :=
  Tree.checkToFrom_close_eq box11070_13_gram30_run (by decide +kernel)

private def box11070_13_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11070_13_gram29_right.bind (run row11070Orientation.signs 12 0xb8a9a9b8b9a8b9a6b896b8a5b5a486a9b4a6a964a6b9a9b6))).map Grid.toRows)
private def box11070_13_gram31_run0 : Option (Grid 12) := box11070_13_gram31_run0Rows.map Grid.ofRows
private theorem box11070_13_gram31_run0_eq : (box11070_13_gram29_right.bind (run row11070Orientation.signs 12 0xb8a9a9b8b9a8b9a6b896b8a5b5a486a9b4a6a964a6b9a9b6)) = box11070_13_gram31_run0 := by decide +kernel

private theorem box11070_13_gram31_run : box11070_13_gram29_right.bind (run row11070Orientation.signs 12 0xb8a9a9b8b9a8b9a6b896b8a5b5a486a9b4a6a964a6b9a9b6) = box11070_13_gram31_run0 :=
  box11070_13_gram31_run0_eq

def box11070_13_gram31 : Tree 12 := .close 12 0xb8a9a9b8b9a8b9a6b896b8a5b5a486a9b4a6a964a6b9a9b6
private theorem box11070_13_gram31_checked : box11070_13_gram31.checkToFrom row11070Orientation.signs (fun _ => false) box11070_13_gram29_right = true :=
  Tree.checkToFrom_close_eq box11070_13_gram31_run (by decide +kernel)

def box11070_13_gram29 : Tree 12 := .split 2 0x87535342 6 10 (-90201813583071) box11070_13_gram30 box11070_13_gram31
private theorem box11070_13_gram29_checked : box11070_13_gram29.checkToFrom row11070Orientation.signs (fun _ => false) box11070_13_gram19_right = true :=
  Tree.checkToFrom_split_eq box11070_13_gram29_run box11070_13_gram29_left_eq box11070_13_gram29_right_eq box11070_13_gram30_checked box11070_13_gram31_checked

def box11070_13_gram19 : Tree 12 := .split 0 0x0 4 5 (71035413384497) box11070_13_gram20 box11070_13_gram29
private theorem box11070_13_gram19_checked : box11070_13_gram19.checkToFrom row11070Orientation.signs (fun _ => false) box11070_13_gram1_right = true :=
  Tree.checkToFrom_split_eq box11070_13_gram19_run box11070_13_gram19_left_eq box11070_13_gram19_right_eq box11070_13_gram20_checked box11070_13_gram29_checked

def box11070_13_gram1 : Tree 12 := .split 0 0x0 6 10 (-129787871000572) box11070_13_gram2 box11070_13_gram19
private theorem box11070_13_gram1_checked : box11070_13_gram1.checkToFrom row11070Orientation.signs (fun _ => false) box11070_13_gram0_left = true :=
  Tree.checkToFrom_split_eq box11070_13_gram1_run box11070_13_gram1_left_eq box11070_13_gram1_right_eq box11070_13_gram2_checked box11070_13_gram19_checked

private def box11070_13_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11070_13_gram0_right.bind (run row11070Orientation.signs 1 0x42a5))).map Grid.toRows)
private def box11070_13_gram32_run0 : Option (Grid 12) := box11070_13_gram32_run0Rows.map Grid.ofRows
private theorem box11070_13_gram32_run0_eq : (box11070_13_gram0_right.bind (run row11070Orientation.signs 1 0x42a5)) = box11070_13_gram32_run0 := by decide +kernel

private theorem box11070_13_gram32_run : box11070_13_gram0_right.bind (run row11070Orientation.signs 1 0x42a5) = box11070_13_gram32_run0 :=
  box11070_13_gram32_run0_eq

def box11070_13_gram32 : Tree 12 := .close 1 0x42a5
private theorem box11070_13_gram32_checked : box11070_13_gram32.checkToFrom row11070Orientation.signs (fun _ => false) box11070_13_gram0_right = true :=
  Tree.checkToFrom_close_eq box11070_13_gram32_run (by decide +kernel)

def box11070_13_gram0 : Tree 12 := .split 0 0x0 4 5 (114388534666666) box11070_13_gram1 box11070_13_gram32
private theorem box11070_13_gram0_checked : box11070_13_gram0.checkToFrom row11070Orientation.signs (fun _ => false) box11070_13_start = true :=
  Tree.checkToFrom_split_eq box11070_13_gram0_run box11070_13_gram0_left_eq box11070_13_gram0_right_eq box11070_13_gram1_checked box11070_13_gram32_checked

def box11070_13 : CoherenceTree 12 := .box box11070_13_gram0

theorem box11070_13_checked : box11070_13.withAngles row11070Pattern row11070Orientation.signs row11070Cuts
    (fun _ _ => false) (208590549928640, 208959985835573) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11070Pattern) (s := row11070Orientation.signs) (cuts := row11070Cuts)
    (finish := (fun _ _ => false)) (b := (208590549928640, 208959985835573)) (t := box11070_13_gram0)
    box11070_13_start_eq box11070_13_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
