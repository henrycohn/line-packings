module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27033Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27033Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27033 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27033_3_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27033Pattern row27033Cuts (204896190859312, 205265626766245)))).map Grid.toRows)
private def box27033_3_start : Option (Grid 12) := box27033_3_startRows.map Grid.ofRows
private theorem box27033_3_start_eq : (some (angleStart row27033Pattern row27033Cuts (204896190859312, 205265626766245))) = box27033_3_start := by decide +kernel

private def box27033_3_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27033_3_start.bind (run row27033Orientation.signs 12 0x213032105491934150412130321092b7915476b254912130))).map Grid.toRows)
private def box27033_3_gram0_run0 : Option (Grid 12) := box27033_3_gram0_run0Rows.map Grid.ofRows
private theorem box27033_3_gram0_run0_eq : (box27033_3_start.bind (run row27033Orientation.signs 12 0x213032105491934150412130321092b7915476b254912130)) = box27033_3_gram0_run0 := by decide +kernel

private theorem box27033_3_gram0_run : box27033_3_start.bind (run row27033Orientation.signs 12 0x213032105491934150412130321092b7915476b254912130) = box27033_3_gram0_run0 :=
  box27033_3_gram0_run0_eq

private def box27033_3_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27033Orientation.signs box27033_3_gram0_run0 0 0 0 7 (111046945961443) false).map Grid.toRows)
private def box27033_3_gram0_left : Option (Grid 12) := box27033_3_gram0_leftRows.map Grid.ofRows
private theorem box27033_3_gram0_left_eq : splitChild? row27033Orientation.signs box27033_3_gram0_run0 0 0 0 7 (111046945961443) false = box27033_3_gram0_left := by decide +kernel

private def box27033_3_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27033Orientation.signs box27033_3_gram0_run0 0 0 0 7 (111046945961443) true).map Grid.toRows)
private def box27033_3_gram0_right : Option (Grid 12) := box27033_3_gram0_rightRows.map Grid.ofRows
private theorem box27033_3_gram0_right_eq : splitChild? row27033Orientation.signs box27033_3_gram0_run0 0 0 0 7 (111046945961443) true = box27033_3_gram0_right := by decide +kernel

private theorem box27033_3_gram1_run : box27033_3_gram0_left.bind (run row27033Orientation.signs 0 0x0) = box27033_3_gram0_left :=
  run_from_zero row27033Orientation.signs 0 box27033_3_gram0_left

private def box27033_3_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27033Orientation.signs box27033_3_gram0_left 0 0 4 7 (-114564960772116) false).map Grid.toRows)
private def box27033_3_gram1_left : Option (Grid 12) := box27033_3_gram1_leftRows.map Grid.ofRows
private theorem box27033_3_gram1_left_eq : splitChild? row27033Orientation.signs box27033_3_gram0_left 0 0 4 7 (-114564960772116) false = box27033_3_gram1_left := by decide +kernel

private def box27033_3_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27033Orientation.signs box27033_3_gram0_left 0 0 4 7 (-114564960772116) true).map Grid.toRows)
private def box27033_3_gram1_right : Option (Grid 12) := box27033_3_gram1_rightRows.map Grid.ofRows
private theorem box27033_3_gram1_right_eq : splitChild? row27033Orientation.signs box27033_3_gram0_left 0 0 4 7 (-114564960772116) true = box27033_3_gram1_right := by decide +kernel

private theorem box27033_3_gram2_run : box27033_3_gram1_left.bind (run row27033Orientation.signs 0 0x0) = box27033_3_gram1_left :=
  run_from_zero row27033Orientation.signs 0 box27033_3_gram1_left

private def box27033_3_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27033Orientation.signs box27033_3_gram1_left 0 0 0 7 (63937605559042) false).map Grid.toRows)
private def box27033_3_gram2_left : Option (Grid 12) := box27033_3_gram2_leftRows.map Grid.ofRows
private theorem box27033_3_gram2_left_eq : splitChild? row27033Orientation.signs box27033_3_gram1_left 0 0 0 7 (63937605559042) false = box27033_3_gram2_left := by decide +kernel

private def box27033_3_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27033Orientation.signs box27033_3_gram1_left 0 0 0 7 (63937605559042) true).map Grid.toRows)
private def box27033_3_gram2_right : Option (Grid 12) := box27033_3_gram2_rightRows.map Grid.ofRows
private theorem box27033_3_gram2_right_eq : splitChild? row27033Orientation.signs box27033_3_gram1_left 0 0 0 7 (63937605559042) true = box27033_3_gram2_right := by decide +kernel

private def box27033_3_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27033_3_gram2_left.bind (run row27033Orientation.signs 1 0x4270))).map Grid.toRows)
private def box27033_3_gram3_run0 : Option (Grid 12) := box27033_3_gram3_run0Rows.map Grid.ofRows
private theorem box27033_3_gram3_run0_eq : (box27033_3_gram2_left.bind (run row27033Orientation.signs 1 0x4270)) = box27033_3_gram3_run0 := by decide +kernel

private theorem box27033_3_gram3_run : box27033_3_gram2_left.bind (run row27033Orientation.signs 1 0x4270) = box27033_3_gram3_run0 :=
  box27033_3_gram3_run0_eq

private def box27033_3_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27033Orientation.signs box27033_3_gram3_run0 0 0 4 7 (-159915293769181) false).map Grid.toRows)
private def box27033_3_gram3_left : Option (Grid 12) := box27033_3_gram3_leftRows.map Grid.ofRows
private theorem box27033_3_gram3_left_eq : splitChild? row27033Orientation.signs box27033_3_gram3_run0 0 0 4 7 (-159915293769181) false = box27033_3_gram3_left := by decide +kernel

private def box27033_3_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27033Orientation.signs box27033_3_gram3_run0 0 0 4 7 (-159915293769181) true).map Grid.toRows)
private def box27033_3_gram3_right : Option (Grid 12) := box27033_3_gram3_rightRows.map Grid.ofRows
private theorem box27033_3_gram3_right_eq : splitChild? row27033Orientation.signs box27033_3_gram3_run0 0 0 4 7 (-159915293769181) true = box27033_3_gram3_right := by decide +kernel

private theorem box27033_3_gram4_run : box27033_3_gram3_left.bind (run row27033Orientation.signs 0 0x0) = box27033_3_gram3_left :=
  run_from_zero row27033Orientation.signs 0 box27033_3_gram3_left

private def box27033_3_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27033Orientation.signs box27033_3_gram3_left 0 0 0 7 (40382935357842) false).map Grid.toRows)
private def box27033_3_gram4_left : Option (Grid 12) := box27033_3_gram4_leftRows.map Grid.ofRows
private theorem box27033_3_gram4_left_eq : splitChild? row27033Orientation.signs box27033_3_gram3_left 0 0 0 7 (40382935357842) false = box27033_3_gram4_left := by decide +kernel

private def box27033_3_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27033Orientation.signs box27033_3_gram3_left 0 0 0 7 (40382935357842) true).map Grid.toRows)
private def box27033_3_gram4_right : Option (Grid 12) := box27033_3_gram4_rightRows.map Grid.ofRows
private theorem box27033_3_gram4_right_eq : splitChild? row27033Orientation.signs box27033_3_gram3_left 0 0 0 7 (40382935357842) true = box27033_3_gram4_right := by decide +kernel

private def box27033_3_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27033_3_gram4_left.bind (run row27033Orientation.signs 18 0x547075405497759676406042429792766072764060727640607276406072427076407540))).map Grid.toRows)
private def box27033_3_gram5_run0 : Option (Grid 12) := box27033_3_gram5_run0Rows.map Grid.ofRows
private theorem box27033_3_gram5_run0_eq : (box27033_3_gram4_left.bind (run row27033Orientation.signs 18 0x547075405497759676406042429792766072764060727640607276406072427076407540)) = box27033_3_gram5_run0 := by decide +kernel

private theorem box27033_3_gram5_run : box27033_3_gram4_left.bind (run row27033Orientation.signs 18 0x547075405497759676406042429792766072764060727640607276406072427076407540) = box27033_3_gram5_run0 :=
  box27033_3_gram5_run0_eq

def box27033_3_gram5 : Tree 12 := .close 18 0x547075405497759676406042429792766072764060727640607276406072427076407540
private theorem box27033_3_gram5_checked : box27033_3_gram5.checkToFrom row27033Orientation.signs (fun _ => false) box27033_3_gram4_left = true :=
  Tree.checkToFrom_close_eq box27033_3_gram5_run (by decide +kernel)

private def box27033_3_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27033_3_gram4_right.bind (run row27033Orientation.signs 24 0x706363716071736176316170716076407340634071406140713063107354607275627640614060727640607273407320))).map Grid.toRows)
private def box27033_3_gram6_run0 : Option (Grid 12) := box27033_3_gram6_run0Rows.map Grid.ofRows
private theorem box27033_3_gram6_run0_eq : (box27033_3_gram4_right.bind (run row27033Orientation.signs 24 0x706363716071736176316170716076407340634071406140713063107354607275627640614060727640607273407320)) = box27033_3_gram6_run0 := by decide +kernel

private theorem box27033_3_gram6_run : box27033_3_gram4_right.bind (run row27033Orientation.signs 24 0x706363716071736176316170716076407340634071406140713063107354607275627640614060727640607273407320) = box27033_3_gram6_run0 :=
  box27033_3_gram6_run0_eq

def box27033_3_gram6 : Tree 12 := .close 24 0x706363716071736176316170716076407340634071406140713063107354607275627640614060727640607273407320
private theorem box27033_3_gram6_checked : box27033_3_gram6.checkToFrom row27033Orientation.signs (fun _ => false) box27033_3_gram4_right = true :=
  Tree.checkToFrom_close_eq box27033_3_gram6_run (by decide +kernel)

def box27033_3_gram4 : Tree 12 := .split 0 0x0 0 7 (40382935357842) box27033_3_gram5 box27033_3_gram6
private theorem box27033_3_gram4_checked : box27033_3_gram4.checkToFrom row27033Orientation.signs (fun _ => false) box27033_3_gram3_left = true :=
  Tree.checkToFrom_split_eq box27033_3_gram4_run box27033_3_gram4_left_eq box27033_3_gram4_right_eq box27033_3_gram5_checked box27033_3_gram6_checked

private def box27033_3_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27033_3_gram3_right.bind (run row27033Orientation.signs 7 0x6470764064204297607460727640))).map Grid.toRows)
private def box27033_3_gram7_run0 : Option (Grid 12) := box27033_3_gram7_run0Rows.map Grid.ofRows
private theorem box27033_3_gram7_run0_eq : (box27033_3_gram3_right.bind (run row27033Orientation.signs 7 0x6470764064204297607460727640)) = box27033_3_gram7_run0 := by decide +kernel

private theorem box27033_3_gram7_run : box27033_3_gram3_right.bind (run row27033Orientation.signs 7 0x6470764064204297607460727640) = box27033_3_gram7_run0 :=
  box27033_3_gram7_run0_eq

def box27033_3_gram7 : Tree 12 := .close 7 0x6470764064204297607460727640
private theorem box27033_3_gram7_checked : box27033_3_gram7.checkToFrom row27033Orientation.signs (fun _ => false) box27033_3_gram3_right = true :=
  Tree.checkToFrom_close_eq box27033_3_gram7_run (by decide +kernel)

def box27033_3_gram3 : Tree 12 := .split 1 0x4270 4 7 (-159915293769181) box27033_3_gram4 box27033_3_gram7
private theorem box27033_3_gram3_checked : box27033_3_gram3.checkToFrom row27033Orientation.signs (fun _ => false) box27033_3_gram2_left = true :=
  Tree.checkToFrom_split_eq box27033_3_gram3_run box27033_3_gram3_left_eq box27033_3_gram3_right_eq box27033_3_gram4_checked box27033_3_gram7_checked

private def box27033_3_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27033_3_gram2_right.bind (run row27033Orientation.signs 1 0x6072))).map Grid.toRows)
private def box27033_3_gram8_run0 : Option (Grid 12) := box27033_3_gram8_run0Rows.map Grid.ofRows
private theorem box27033_3_gram8_run0_eq : (box27033_3_gram2_right.bind (run row27033Orientation.signs 1 0x6072)) = box27033_3_gram8_run0 := by decide +kernel

private theorem box27033_3_gram8_run : box27033_3_gram2_right.bind (run row27033Orientation.signs 1 0x6072) = box27033_3_gram8_run0 :=
  box27033_3_gram8_run0_eq

private def box27033_3_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27033Orientation.signs box27033_3_gram8_run0 0 0 4 7 (-159915293769181) false).map Grid.toRows)
private def box27033_3_gram8_left : Option (Grid 12) := box27033_3_gram8_leftRows.map Grid.ofRows
private theorem box27033_3_gram8_left_eq : splitChild? row27033Orientation.signs box27033_3_gram8_run0 0 0 4 7 (-159915293769181) false = box27033_3_gram8_left := by decide +kernel

private def box27033_3_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27033Orientation.signs box27033_3_gram8_run0 0 0 4 7 (-159915293769181) true).map Grid.toRows)
private def box27033_3_gram8_right : Option (Grid 12) := box27033_3_gram8_rightRows.map Grid.ofRows
private theorem box27033_3_gram8_right_eq : splitChild? row27033Orientation.signs box27033_3_gram8_run0 0 0 4 7 (-159915293769181) true = box27033_3_gram8_right := by decide +kernel

private def box27033_3_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27033_3_gram8_left.bind (run row27033Orientation.signs 1 0x4297))).map Grid.toRows)
private def box27033_3_gram9_run0 : Option (Grid 12) := box27033_3_gram9_run0Rows.map Grid.ofRows
private theorem box27033_3_gram9_run0_eq : (box27033_3_gram8_left.bind (run row27033Orientation.signs 1 0x4297)) = box27033_3_gram9_run0 := by decide +kernel

private theorem box27033_3_gram9_run : box27033_3_gram8_left.bind (run row27033Orientation.signs 1 0x4297) = box27033_3_gram9_run0 :=
  box27033_3_gram9_run0_eq

private def box27033_3_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27033Orientation.signs box27033_3_gram9_run0 0 0 0 7 (87492275760242) false).map Grid.toRows)
private def box27033_3_gram9_left : Option (Grid 12) := box27033_3_gram9_leftRows.map Grid.ofRows
private theorem box27033_3_gram9_left_eq : splitChild? row27033Orientation.signs box27033_3_gram9_run0 0 0 0 7 (87492275760242) false = box27033_3_gram9_left := by decide +kernel

private def box27033_3_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27033Orientation.signs box27033_3_gram9_run0 0 0 0 7 (87492275760242) true).map Grid.toRows)
private def box27033_3_gram9_right : Option (Grid 12) := box27033_3_gram9_rightRows.map Grid.ofRows
private theorem box27033_3_gram9_right_eq : splitChild? row27033Orientation.signs box27033_3_gram9_run0 0 0 0 7 (87492275760242) true = box27033_3_gram9_right := by decide +kernel

private def box27033_3_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27033_3_gram9_left.bind (run row27033Orientation.signs 23 0x76326371736171607640734063407140614071303210739493646072216076406340614063206072327076407340))).map Grid.toRows)
private def box27033_3_gram10_run0 : Option (Grid 12) := box27033_3_gram10_run0Rows.map Grid.ofRows
private theorem box27033_3_gram10_run0_eq : (box27033_3_gram9_left.bind (run row27033Orientation.signs 23 0x76326371736171607640734063407140614071303210739493646072216076406340614063206072327076407340)) = box27033_3_gram10_run0 := by decide +kernel

private theorem box27033_3_gram10_run : box27033_3_gram9_left.bind (run row27033Orientation.signs 23 0x76326371736171607640734063407140614071303210739493646072216076406340614063206072327076407340) = box27033_3_gram10_run0 :=
  box27033_3_gram10_run0_eq

def box27033_3_gram10 : Tree 12 := .close 23 0x76326371736171607640734063407140614071303210739493646072216076406340614063206072327076407340
private theorem box27033_3_gram10_checked : box27033_3_gram10.checkToFrom row27033Orientation.signs (fun _ => false) box27033_3_gram9_left = true :=
  Tree.checkToFrom_close_eq box27033_3_gram10_run (by decide +kernel)

private def box27033_3_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27033_3_gram9_right.bind (run row27033Orientation.signs 15 0x706276426042427042104231216061406072764021306072327073407320))).map Grid.toRows)
private def box27033_3_gram11_run0 : Option (Grid 12) := box27033_3_gram11_run0Rows.map Grid.ofRows
private theorem box27033_3_gram11_run0_eq : (box27033_3_gram9_right.bind (run row27033Orientation.signs 15 0x706276426042427042104231216061406072764021306072327073407320)) = box27033_3_gram11_run0 := by decide +kernel

private theorem box27033_3_gram11_run : box27033_3_gram9_right.bind (run row27033Orientation.signs 15 0x706276426042427042104231216061406072764021306072327073407320) = box27033_3_gram11_run0 :=
  box27033_3_gram11_run0_eq

def box27033_3_gram11 : Tree 12 := .close 15 0x706276426042427042104231216061406072764021306072327073407320
private theorem box27033_3_gram11_checked : box27033_3_gram11.checkToFrom row27033Orientation.signs (fun _ => false) box27033_3_gram9_right = true :=
  Tree.checkToFrom_close_eq box27033_3_gram11_run (by decide +kernel)

def box27033_3_gram9 : Tree 12 := .split 1 0x4297 0 7 (87492275760242) box27033_3_gram10 box27033_3_gram11
private theorem box27033_3_gram9_checked : box27033_3_gram9.checkToFrom row27033Orientation.signs (fun _ => false) box27033_3_gram8_left = true :=
  Tree.checkToFrom_split_eq box27033_3_gram9_run box27033_3_gram9_left_eq box27033_3_gram9_right_eq box27033_3_gram10_checked box27033_3_gram11_checked

private def box27033_3_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27033_3_gram8_right.bind (run row27033Orientation.signs 10 0x5470756074607640507660747064607264707640))).map Grid.toRows)
private def box27033_3_gram12_run0 : Option (Grid 12) := box27033_3_gram12_run0Rows.map Grid.ofRows
private theorem box27033_3_gram12_run0_eq : (box27033_3_gram8_right.bind (run row27033Orientation.signs 10 0x5470756074607640507660747064607264707640)) = box27033_3_gram12_run0 := by decide +kernel

private theorem box27033_3_gram12_run : box27033_3_gram8_right.bind (run row27033Orientation.signs 10 0x5470756074607640507660747064607264707640) = box27033_3_gram12_run0 :=
  box27033_3_gram12_run0_eq

def box27033_3_gram12 : Tree 12 := .close 10 0x5470756074607640507660747064607264707640
private theorem box27033_3_gram12_checked : box27033_3_gram12.checkToFrom row27033Orientation.signs (fun _ => false) box27033_3_gram8_right = true :=
  Tree.checkToFrom_close_eq box27033_3_gram12_run (by decide +kernel)

def box27033_3_gram8 : Tree 12 := .split 1 0x6072 4 7 (-159915293769181) box27033_3_gram9 box27033_3_gram12
private theorem box27033_3_gram8_checked : box27033_3_gram8.checkToFrom row27033Orientation.signs (fun _ => false) box27033_3_gram2_right = true :=
  Tree.checkToFrom_split_eq box27033_3_gram8_run box27033_3_gram8_left_eq box27033_3_gram8_right_eq box27033_3_gram9_checked box27033_3_gram12_checked

def box27033_3_gram2 : Tree 12 := .split 0 0x0 0 7 (63937605559042) box27033_3_gram3 box27033_3_gram8
private theorem box27033_3_gram2_checked : box27033_3_gram2.checkToFrom row27033Orientation.signs (fun _ => false) box27033_3_gram1_left = true :=
  Tree.checkToFrom_split_eq box27033_3_gram2_run box27033_3_gram2_left_eq box27033_3_gram2_right_eq box27033_3_gram3_checked box27033_3_gram8_checked

private def box27033_3_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27033_3_gram1_right.bind (run row27033Orientation.signs 6 0x706460727640607460727640))).map Grid.toRows)
private def box27033_3_gram13_run0 : Option (Grid 12) := box27033_3_gram13_run0Rows.map Grid.ofRows
private theorem box27033_3_gram13_run0_eq : (box27033_3_gram1_right.bind (run row27033Orientation.signs 6 0x706460727640607460727640)) = box27033_3_gram13_run0 := by decide +kernel

private theorem box27033_3_gram13_run : box27033_3_gram1_right.bind (run row27033Orientation.signs 6 0x706460727640607460727640) = box27033_3_gram13_run0 :=
  box27033_3_gram13_run0_eq

def box27033_3_gram13 : Tree 12 := .close 6 0x706460727640607460727640
private theorem box27033_3_gram13_checked : box27033_3_gram13.checkToFrom row27033Orientation.signs (fun _ => false) box27033_3_gram1_right = true :=
  Tree.checkToFrom_close_eq box27033_3_gram13_run (by decide +kernel)

def box27033_3_gram1 : Tree 12 := .split 0 0x0 4 7 (-114564960772116) box27033_3_gram2 box27033_3_gram13
private theorem box27033_3_gram1_checked : box27033_3_gram1.checkToFrom row27033Orientation.signs (fun _ => false) box27033_3_gram0_left = true :=
  Tree.checkToFrom_split_eq box27033_3_gram1_run box27033_3_gram1_left_eq box27033_3_gram1_right_eq box27033_3_gram2_checked box27033_3_gram13_checked

private def box27033_3_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27033_3_gram0_right.bind (run row27033Orientation.signs 14 0x914393419041914393419143936463406310b072b062614060727320))).map Grid.toRows)
private def box27033_3_gram14_run0 : Option (Grid 12) := box27033_3_gram14_run0Rows.map Grid.ofRows
private theorem box27033_3_gram14_run0_eq : (box27033_3_gram0_right.bind (run row27033Orientation.signs 14 0x914393419041914393419143936463406310b072b062614060727320)) = box27033_3_gram14_run0 := by decide +kernel

private theorem box27033_3_gram14_run : box27033_3_gram0_right.bind (run row27033Orientation.signs 14 0x914393419041914393419143936463406310b072b062614060727320) = box27033_3_gram14_run0 :=
  box27033_3_gram14_run0_eq

private def box27033_3_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27033Orientation.signs box27033_3_gram14_run0 0 0 4 7 (-114564960772116) false).map Grid.toRows)
private def box27033_3_gram14_left : Option (Grid 12) := box27033_3_gram14_leftRows.map Grid.ofRows
private theorem box27033_3_gram14_left_eq : splitChild? row27033Orientation.signs box27033_3_gram14_run0 0 0 4 7 (-114564960772116) false = box27033_3_gram14_left := by decide +kernel

private def box27033_3_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27033Orientation.signs box27033_3_gram14_run0 0 0 4 7 (-114564960772116) true).map Grid.toRows)
private def box27033_3_gram14_right : Option (Grid 12) := box27033_3_gram14_rightRows.map Grid.ofRows
private theorem box27033_3_gram14_right_eq : splitChild? row27033Orientation.signs box27033_3_gram14_run0 0 0 4 7 (-114564960772116) true = box27033_3_gram14_right := by decide +kernel

private def box27033_3_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27033_3_gram14_left.bind (run row27033Orientation.signs 11 0xb490b194914390319341914393417194736491439341))).map Grid.toRows)
private def box27033_3_gram15_run0 : Option (Grid 12) := box27033_3_gram15_run0Rows.map Grid.ofRows
private theorem box27033_3_gram15_run0_eq : (box27033_3_gram14_left.bind (run row27033Orientation.signs 11 0xb490b194914390319341914393417194736491439341)) = box27033_3_gram15_run0 := by decide +kernel

private theorem box27033_3_gram15_run : box27033_3_gram14_left.bind (run row27033Orientation.signs 11 0xb490b194914390319341914393417194736491439341) = box27033_3_gram15_run0 :=
  box27033_3_gram15_run0_eq

private def box27033_3_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27033Orientation.signs box27033_3_gram15_run0 0 0 0 7 (158156286363844) false).map Grid.toRows)
private def box27033_3_gram15_left : Option (Grid 12) := box27033_3_gram15_leftRows.map Grid.ofRows
private theorem box27033_3_gram15_left_eq : splitChild? row27033Orientation.signs box27033_3_gram15_run0 0 0 0 7 (158156286363844) false = box27033_3_gram15_left := by decide +kernel

private def box27033_3_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27033Orientation.signs box27033_3_gram15_run0 0 0 0 7 (158156286363844) true).map Grid.toRows)
private def box27033_3_gram15_right : Option (Grid 12) := box27033_3_gram15_rightRows.map Grid.ofRows
private theorem box27033_3_gram15_right_eq : splitChild? row27033Orientation.signs box27033_3_gram15_run0 0 0 0 7 (158156286363844) true = box27033_3_gram15_right := by decide +kernel

private def box27033_3_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27033_3_gram15_left.bind (run row27033Orientation.signs 32 0x9341934091409310907292b19031b1409140b1302130321021b7b08371b2907292b193419031b4907160b140b1302130b396b0839143614393419031b49063b9b3969143b3723210936493412160634061409143b072607293417340))).map Grid.toRows)
private def box27033_3_gram16_run0 : Option (Grid 12) := box27033_3_gram16_run0Rows.map Grid.ofRows
private theorem box27033_3_gram16_run0_eq : (box27033_3_gram15_left.bind (run row27033Orientation.signs 32 0x9341934091409310907292b19031b1409140b1302130321021b7b08371b2907292b193419031b4907160b140b1302130b396b0839143614393419031b49063b9b3969143b3723210936493412160634061409143b072607293417340)) = box27033_3_gram16_run0 := by decide +kernel

private def box27033_3_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27033_3_gram16_run0.bind (run row27033Orientation.signs 14 0x9341934091409310907292b19031b1409140b1302130321021b7b083))).map Grid.toRows)
private def box27033_3_gram16_run32 : Option (Grid 12) := box27033_3_gram16_run32Rows.map Grid.ofRows
private theorem box27033_3_gram16_run32_eq : (box27033_3_gram16_run0.bind (run row27033Orientation.signs 14 0x9341934091409310907292b19031b1409140b1302130321021b7b083)) = box27033_3_gram16_run32 := by decide +kernel

private theorem box27033_3_gram16_run : box27033_3_gram15_left.bind (run row27033Orientation.signs 46 0x9341934091409310907292b19031b1409140b1302130321021b7b08371b2907292b193419031b4907160b140b1302130b396b0839143614393419031b49063b9b3969143b3723210936493412160634061409143b072607293417340) = box27033_3_gram16_run32 :=
  run_from_eq row27033Orientation.signs 32 14 0x9341934091409310907292b19031b1409140b1302130321021b7b08371b2907292b193419031b4907160b140b1302130b396b0839143614393419031b49063b9b3969143b3723210936493412160634061409143b072607293417340 box27033_3_gram16_run0_eq (box27033_3_gram16_run32_eq)

def box27033_3_gram16 : Tree 12 := .close 46 0x9341934091409310907292b19031b1409140b1302130321021b7b08371b2907292b193419031b4907160b140b1302130b396b0839143614393419031b49063b9b3969143b3723210936493412160634061409143b072607293417340
private theorem box27033_3_gram16_checked : box27033_3_gram16.checkToFrom row27033Orientation.signs (fun _ => false) box27033_3_gram15_left = true :=
  Tree.checkToFrom_close_eq box27033_3_gram16_run (by decide +kernel)

private def box27033_3_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27033_3_gram15_right.bind (run row27033Orientation.signs 31 0x421021b74297217374637653925373b271b2b13263404230b13021307120321063b921b7b1947364b0837653914371b2b372607293413270b14071307320))).map Grid.toRows)
private def box27033_3_gram17_run0 : Option (Grid 12) := box27033_3_gram17_run0Rows.map Grid.ofRows
private theorem box27033_3_gram17_run0_eq : (box27033_3_gram15_right.bind (run row27033Orientation.signs 31 0x421021b74297217374637653925373b271b2b13263404230b13021307120321063b921b7b1947364b0837653914371b2b372607293413270b14071307320)) = box27033_3_gram17_run0 := by decide +kernel

private theorem box27033_3_gram17_run : box27033_3_gram15_right.bind (run row27033Orientation.signs 31 0x421021b74297217374637653925373b271b2b13263404230b13021307120321063b921b7b1947364b0837653914371b2b372607293413270b14071307320) = box27033_3_gram17_run0 :=
  box27033_3_gram17_run0_eq

def box27033_3_gram17 : Tree 12 := .close 31 0x421021b74297217374637653925373b271b2b13263404230b13021307120321063b921b7b1947364b0837653914371b2b372607293413270b14071307320
private theorem box27033_3_gram17_checked : box27033_3_gram17.checkToFrom row27033Orientation.signs (fun _ => false) box27033_3_gram15_right = true :=
  Tree.checkToFrom_close_eq box27033_3_gram17_run (by decide +kernel)

def box27033_3_gram15 : Tree 12 := .split 11 0xb490b194914390319341914393417194736491439341 0 7 (158156286363844) box27033_3_gram16 box27033_3_gram17
private theorem box27033_3_gram15_checked : box27033_3_gram15.checkToFrom row27033Orientation.signs (fun _ => false) box27033_3_gram14_left = true :=
  Tree.checkToFrom_split_eq box27033_3_gram15_run box27033_3_gram15_left_eq box27033_3_gram15_right_eq box27033_3_gram16_checked box27033_3_gram17_checked

private def box27033_3_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27033_3_gram14_right.bind (run row27033Orientation.signs 16 0x746242314260216061402130321021b7b19491436072716293417640b1407140))).map Grid.toRows)
private def box27033_3_gram18_run0 : Option (Grid 12) := box27033_3_gram18_run0Rows.map Grid.ofRows
private theorem box27033_3_gram18_run0_eq : (box27033_3_gram14_right.bind (run row27033Orientation.signs 16 0x746242314260216061402130321021b7b19491436072716293417640b1407140)) = box27033_3_gram18_run0 := by decide +kernel

private theorem box27033_3_gram18_run : box27033_3_gram14_right.bind (run row27033Orientation.signs 16 0x746242314260216061402130321021b7b19491436072716293417640b1407140) = box27033_3_gram18_run0 :=
  box27033_3_gram18_run0_eq

def box27033_3_gram18 : Tree 12 := .close 16 0x746242314260216061402130321021b7b19491436072716293417640b1407140
private theorem box27033_3_gram18_checked : box27033_3_gram18.checkToFrom row27033Orientation.signs (fun _ => false) box27033_3_gram14_right = true :=
  Tree.checkToFrom_close_eq box27033_3_gram18_run (by decide +kernel)

def box27033_3_gram14 : Tree 12 := .split 14 0x914393419041914393419143936463406310b072b062614060727320 4 7 (-114564960772116) box27033_3_gram15 box27033_3_gram18
private theorem box27033_3_gram14_checked : box27033_3_gram14.checkToFrom row27033Orientation.signs (fun _ => false) box27033_3_gram0_right = true :=
  Tree.checkToFrom_split_eq box27033_3_gram14_run box27033_3_gram14_left_eq box27033_3_gram14_right_eq box27033_3_gram15_checked box27033_3_gram18_checked

def box27033_3_gram0 : Tree 12 := .split 12 0x213032105491934150412130321092b7915476b254912130 0 7 (111046945961443) box27033_3_gram1 box27033_3_gram14
private theorem box27033_3_gram0_checked : box27033_3_gram0.checkToFrom row27033Orientation.signs (fun _ => false) box27033_3_start = true :=
  Tree.checkToFrom_split_eq box27033_3_gram0_run box27033_3_gram0_left_eq box27033_3_gram0_right_eq box27033_3_gram1_checked box27033_3_gram14_checked

def box27033_3 : CoherenceTree 12 := .box box27033_3_gram0

theorem box27033_3_checked : box27033_3.withAngles row27033Pattern row27033Orientation.signs row27033Cuts
    (fun _ _ => false) (204896190859312, 205265626766245) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27033Pattern) (s := row27033Orientation.signs) (cuts := row27033Cuts)
    (finish := (fun _ _ => false)) (b := (204896190859312, 205265626766245)) (t := box27033_3_gram0)
    box27033_3_start_eq box27033_3_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
