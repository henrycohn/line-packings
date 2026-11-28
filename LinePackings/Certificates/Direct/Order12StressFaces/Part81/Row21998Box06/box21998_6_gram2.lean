module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21998Box06.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21998Box06.Bounds

/-! # Gram checks for row 21998 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box21998_6_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_6_gram0_right.bind (run row21998Orientation.signs 11 0x3210b253215350212130712032102153213032102153))).map Grid.toRows)
private def box21998_6_gram2_run0 : Option (Grid 12) := box21998_6_gram2_run0Rows.map Grid.ofRows
private theorem box21998_6_gram2_run0_eq : (box21998_6_gram0_right.bind (run row21998Orientation.signs 11 0x3210b253215350212130712032102153213032102153)) = box21998_6_gram2_run0 := by decide +kernel

private theorem box21998_6_gram2_run : box21998_6_gram0_right.bind (run row21998Orientation.signs 11 0x3210b253215350212130712032102153213032102153) = box21998_6_gram2_run0 :=
  box21998_6_gram2_run0_eq

private def box21998_6_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_6_gram2_run0 0 0 2 8 (109872388924474) false).map Grid.toRows)
private def box21998_6_gram2_left : Option (Grid 12) := box21998_6_gram2_leftRows.map Grid.ofRows
private theorem box21998_6_gram2_left_eq : splitChild? row21998Orientation.signs box21998_6_gram2_run0 0 0 2 8 (109872388924474) false = box21998_6_gram2_left := by decide +kernel

private def box21998_6_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_6_gram2_run0 0 0 2 8 (109872388924474) true).map Grid.toRows)
private def box21998_6_gram2_right : Option (Grid 12) := box21998_6_gram2_rightRows.map Grid.ofRows
private theorem box21998_6_gram2_right_eq : splitChild? row21998Orientation.signs box21998_6_gram2_run0 0 0 2 8 (109872388924474) true = box21998_6_gram2_right := by decide +kernel

private def box21998_6_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_6_gram2_left.bind (run row21998Orientation.signs 1 0xb832))).map Grid.toRows)
private def box21998_6_gram3_run0 : Option (Grid 12) := box21998_6_gram3_run0Rows.map Grid.ofRows
private theorem box21998_6_gram3_run0_eq : (box21998_6_gram2_left.bind (run row21998Orientation.signs 1 0xb832)) = box21998_6_gram3_run0 := by decide +kernel

private theorem box21998_6_gram3_run : box21998_6_gram2_left.bind (run row21998Orientation.signs 1 0xb832) = box21998_6_gram3_run0 :=
  box21998_6_gram3_run0_eq

private def box21998_6_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_6_gram3_run0 0 0 0 8 (160910657686000) false).map Grid.toRows)
private def box21998_6_gram3_left : Option (Grid 12) := box21998_6_gram3_leftRows.map Grid.ofRows
private theorem box21998_6_gram3_left_eq : splitChild? row21998Orientation.signs box21998_6_gram3_run0 0 0 0 8 (160910657686000) false = box21998_6_gram3_left := by decide +kernel

private def box21998_6_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_6_gram3_run0 0 0 0 8 (160910657686000) true).map Grid.toRows)
private def box21998_6_gram3_right : Option (Grid 12) := box21998_6_gram3_rightRows.map Grid.ofRows
private theorem box21998_6_gram3_right_eq : splitChild? row21998Orientation.signs box21998_6_gram3_run0 0 0 0 8 (160910657686000) true = box21998_6_gram3_right := by decide +kernel

private def box21998_6_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_6_gram3_left.bind (run row21998Orientation.signs 4 0x9460b09390838130))).map Grid.toRows)
private def box21998_6_gram4_run0 : Option (Grid 12) := box21998_6_gram4_run0Rows.map Grid.ofRows
private theorem box21998_6_gram4_run0_eq : (box21998_6_gram3_left.bind (run row21998Orientation.signs 4 0x9460b09390838130)) = box21998_6_gram4_run0 := by decide +kernel

private theorem box21998_6_gram4_run : box21998_6_gram3_left.bind (run row21998Orientation.signs 4 0x9460b09390838130) = box21998_6_gram4_run0 :=
  box21998_6_gram4_run0_eq

private def box21998_6_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_6_gram4_run0 0 0 2 8 (64968248505226) false).map Grid.toRows)
private def box21998_6_gram4_left : Option (Grid 12) := box21998_6_gram4_leftRows.map Grid.ofRows
private theorem box21998_6_gram4_left_eq : splitChild? row21998Orientation.signs box21998_6_gram4_run0 0 0 2 8 (64968248505226) false = box21998_6_gram4_left := by decide +kernel

private def box21998_6_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_6_gram4_run0 0 0 2 8 (64968248505226) true).map Grid.toRows)
private def box21998_6_gram4_right : Option (Grid 12) := box21998_6_gram4_rightRows.map Grid.ofRows
private theorem box21998_6_gram4_right_eq : splitChild? row21998Orientation.signs box21998_6_gram4_run0 0 0 2 8 (64968248505226) true = box21998_6_gram4_right := by decide +kernel

private def box21998_6_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_6_gram4_left.bind (run row21998Orientation.signs 4 0xb051b198b182b832))).map Grid.toRows)
private def box21998_6_gram5_run0 : Option (Grid 12) := box21998_6_gram5_run0Rows.map Grid.ofRows
private theorem box21998_6_gram5_run0_eq : (box21998_6_gram4_left.bind (run row21998Orientation.signs 4 0xb051b198b182b832)) = box21998_6_gram5_run0 := by decide +kernel

private theorem box21998_6_gram5_run : box21998_6_gram4_left.bind (run row21998Orientation.signs 4 0xb051b198b182b832) = box21998_6_gram5_run0 :=
  box21998_6_gram5_run0_eq

private def box21998_6_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_6_gram5_run0 0 0 0 8 (138179019285479) false).map Grid.toRows)
private def box21998_6_gram5_left : Option (Grid 12) := box21998_6_gram5_leftRows.map Grid.ofRows
private theorem box21998_6_gram5_left_eq : splitChild? row21998Orientation.signs box21998_6_gram5_run0 0 0 0 8 (138179019285479) false = box21998_6_gram5_left := by decide +kernel

private def box21998_6_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_6_gram5_run0 0 0 0 8 (138179019285479) true).map Grid.toRows)
private def box21998_6_gram5_right : Option (Grid 12) := box21998_6_gram5_rightRows.map Grid.ofRows
private theorem box21998_6_gram5_right_eq : splitChild? row21998Orientation.signs box21998_6_gram5_run0 0 0 0 8 (138179019285479) true = box21998_6_gram5_right := by decide +kernel

private def box21998_6_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_6_gram5_left.bind (run row21998Orientation.signs 14 0xb052b286b25386b2b682b69086903210b0989083b253325153212180))).map Grid.toRows)
private def box21998_6_gram6_run0 : Option (Grid 12) := box21998_6_gram6_run0Rows.map Grid.ofRows
private theorem box21998_6_gram6_run0_eq : (box21998_6_gram5_left.bind (run row21998Orientation.signs 14 0xb052b286b25386b2b682b69086903210b0989083b253325153212180)) = box21998_6_gram6_run0 := by decide +kernel

private theorem box21998_6_gram6_run : box21998_6_gram5_left.bind (run row21998Orientation.signs 14 0xb052b286b25386b2b682b69086903210b0989083b253325153212180) = box21998_6_gram6_run0 :=
  box21998_6_gram6_run0_eq

def box21998_6_gram6 : Tree 12 := .close 14 0xb052b286b25386b2b682b69086903210b0989083b253325153212180
private theorem box21998_6_gram6_checked : box21998_6_gram6.checkToFrom row21998Orientation.signs (fun _ => false) box21998_6_gram5_left = true :=
  Tree.checkToFrom_close_eq box21998_6_gram6_run (by decide +kernel)

private def box21998_6_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_6_gram5_right.bind (run row21998Orientation.signs 20 0x74bab732b49074909460739840919781b0517190978094609130978390837382b182708291808130))).map Grid.toRows)
private def box21998_6_gram7_run0 : Option (Grid 12) := box21998_6_gram7_run0Rows.map Grid.ofRows
private theorem box21998_6_gram7_run0_eq : (box21998_6_gram5_right.bind (run row21998Orientation.signs 20 0x74bab732b49074909460739840919781b0517190978094609130978390837382b182708291808130)) = box21998_6_gram7_run0 := by decide +kernel

private theorem box21998_6_gram7_run : box21998_6_gram5_right.bind (run row21998Orientation.signs 20 0x74bab732b49074909460739840919781b0517190978094609130978390837382b182708291808130) = box21998_6_gram7_run0 :=
  box21998_6_gram7_run0_eq

def box21998_6_gram7 : Tree 12 := .close 20 0x74bab732b49074909460739840919781b0517190978094609130978390837382b182708291808130
private theorem box21998_6_gram7_checked : box21998_6_gram7.checkToFrom row21998Orientation.signs (fun _ => false) box21998_6_gram5_right = true :=
  Tree.checkToFrom_close_eq box21998_6_gram7_run (by decide +kernel)

def box21998_6_gram5 : Tree 12 := .split 4 0xb051b198b182b832 0 8 (138179019285479) box21998_6_gram6 box21998_6_gram7
private theorem box21998_6_gram5_checked : box21998_6_gram5.checkToFrom row21998Orientation.signs (fun _ => false) box21998_6_gram4_left = true :=
  Tree.checkToFrom_split_eq box21998_6_gram5_run box21998_6_gram5_left_eq box21998_6_gram5_right_eq box21998_6_gram6_checked box21998_6_gram7_checked

private def box21998_6_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_6_gram4_right.bind (run row21998Orientation.signs 17 0xb051b19897837382b732b132b8903210b253b051b19821537382b132321071522180))).map Grid.toRows)
private def box21998_6_gram8_run0 : Option (Grid 12) := box21998_6_gram8_run0Rows.map Grid.ofRows
private theorem box21998_6_gram8_run0_eq : (box21998_6_gram4_right.bind (run row21998Orientation.signs 17 0xb051b19897837382b732b132b8903210b253b051b19821537382b132321071522180)) = box21998_6_gram8_run0 := by decide +kernel

private theorem box21998_6_gram8_run : box21998_6_gram4_right.bind (run row21998Orientation.signs 17 0xb051b19897837382b732b132b8903210b253b051b19821537382b132321071522180) = box21998_6_gram8_run0 :=
  box21998_6_gram8_run0_eq

private def box21998_6_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_6_gram8_run0 0 0 0 8 (138179019285479) false).map Grid.toRows)
private def box21998_6_gram8_left : Option (Grid 12) := box21998_6_gram8_leftRows.map Grid.ofRows
private theorem box21998_6_gram8_left_eq : splitChild? row21998Orientation.signs box21998_6_gram8_run0 0 0 0 8 (138179019285479) false = box21998_6_gram8_left := by decide +kernel

private def box21998_6_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_6_gram8_run0 0 0 0 8 (138179019285479) true).map Grid.toRows)
private def box21998_6_gram8_right : Option (Grid 12) := box21998_6_gram8_rightRows.map Grid.ofRows
private theorem box21998_6_gram8_right_eq : splitChild? row21998Orientation.signs box21998_6_gram8_run0 0 0 0 8 (138179019285479) true = box21998_6_gram8_right := by decide +kernel

private def box21998_6_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_6_gram8_left.bind (run row21998Orientation.signs 2 0x50212180))).map Grid.toRows)
private def box21998_6_gram9_run0 : Option (Grid 12) := box21998_6_gram9_run0Rows.map Grid.ofRows
private theorem box21998_6_gram9_run0_eq : (box21998_6_gram8_left.bind (run row21998Orientation.signs 2 0x50212180)) = box21998_6_gram9_run0 := by decide +kernel

private theorem box21998_6_gram9_run : box21998_6_gram8_left.bind (run row21998Orientation.signs 2 0x50212180) = box21998_6_gram9_run0 :=
  box21998_6_gram9_run0_eq

def box21998_6_gram9 : Tree 12 := .close 2 0x50212180
private theorem box21998_6_gram9_checked : box21998_6_gram9.checkToFrom row21998Orientation.signs (fun _ => false) box21998_6_gram8_left = true :=
  Tree.checkToFrom_close_eq box21998_6_gram9_run (by decide +kernel)

private def box21998_6_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_6_gram8_right.bind (run row21998Orientation.signs 28 0x749097809470946074ba7094b73240919781b49094609130321074ba73857185b0939083b25371827082853185215321b490918021808130))).map Grid.toRows)
private def box21998_6_gram10_run0 : Option (Grid 12) := box21998_6_gram10_run0Rows.map Grid.ofRows
private theorem box21998_6_gram10_run0_eq : (box21998_6_gram8_right.bind (run row21998Orientation.signs 28 0x749097809470946074ba7094b73240919781b49094609130321074ba73857185b0939083b25371827082853185215321b490918021808130)) = box21998_6_gram10_run0 := by decide +kernel

private theorem box21998_6_gram10_run : box21998_6_gram8_right.bind (run row21998Orientation.signs 28 0x749097809470946074ba7094b73240919781b49094609130321074ba73857185b0939083b25371827082853185215321b490918021808130) = box21998_6_gram10_run0 :=
  box21998_6_gram10_run0_eq

def box21998_6_gram10 : Tree 12 := .close 28 0x749097809470946074ba7094b73240919781b49094609130321074ba73857185b0939083b25371827082853185215321b490918021808130
private theorem box21998_6_gram10_checked : box21998_6_gram10.checkToFrom row21998Orientation.signs (fun _ => false) box21998_6_gram8_right = true :=
  Tree.checkToFrom_close_eq box21998_6_gram10_run (by decide +kernel)

def box21998_6_gram8 : Tree 12 := .split 17 0xb051b19897837382b732b132b8903210b253b051b19821537382b132321071522180 0 8 (138179019285479) box21998_6_gram9 box21998_6_gram10
private theorem box21998_6_gram8_checked : box21998_6_gram8.checkToFrom row21998Orientation.signs (fun _ => false) box21998_6_gram4_right = true :=
  Tree.checkToFrom_split_eq box21998_6_gram8_run box21998_6_gram8_left_eq box21998_6_gram8_right_eq box21998_6_gram9_checked box21998_6_gram10_checked

def box21998_6_gram4 : Tree 12 := .split 4 0x9460b09390838130 2 8 (64968248505226) box21998_6_gram5 box21998_6_gram8
private theorem box21998_6_gram4_checked : box21998_6_gram4.checkToFrom row21998Orientation.signs (fun _ => false) box21998_6_gram3_left = true :=
  Tree.checkToFrom_split_eq box21998_6_gram4_run box21998_6_gram4_left_eq box21998_6_gram4_right_eq box21998_6_gram5_checked box21998_6_gram8_checked

private def box21998_6_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_6_gram3_right.bind (run row21998Orientation.signs 4 0x7120708282308410))).map Grid.toRows)
private def box21998_6_gram11_run0 : Option (Grid 12) := box21998_6_gram11_run0Rows.map Grid.ofRows
private theorem box21998_6_gram11_run0_eq : (box21998_6_gram3_right.bind (run row21998Orientation.signs 4 0x7120708282308410)) = box21998_6_gram11_run0 := by decide +kernel

private theorem box21998_6_gram11_run : box21998_6_gram3_right.bind (run row21998Orientation.signs 4 0x7120708282308410) = box21998_6_gram11_run0 :=
  box21998_6_gram11_run0_eq

private def box21998_6_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_6_gram11_run0 0 0 2 8 (69147268709937) false).map Grid.toRows)
private def box21998_6_gram11_left : Option (Grid 12) := box21998_6_gram11_leftRows.map Grid.ofRows
private theorem box21998_6_gram11_left_eq : splitChild? row21998Orientation.signs box21998_6_gram11_run0 0 0 2 8 (69147268709937) false = box21998_6_gram11_left := by decide +kernel

private def box21998_6_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_6_gram11_run0 0 0 2 8 (69147268709937) true).map Grid.toRows)
private def box21998_6_gram11_right : Option (Grid 12) := box21998_6_gram11_rightRows.map Grid.ofRows
private theorem box21998_6_gram11_right_eq : splitChild? row21998Orientation.signs box21998_6_gram11_run0 0 0 2 8 (69147268709937) true = box21998_6_gram11_right := by decide +kernel

private def box21998_6_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_6_gram11_left.bind (run row21998Orientation.signs 22 0x85b9957171909781719097817190978171909781719095109781913071909180813097839083738270828032))).map Grid.toRows)
private def box21998_6_gram12_run0 : Option (Grid 12) := box21998_6_gram12_run0Rows.map Grid.ofRows
private theorem box21998_6_gram12_run0_eq : (box21998_6_gram11_left.bind (run row21998Orientation.signs 22 0x85b9957171909781719097817190978171909781719095109781913071909180813097839083738270828032)) = box21998_6_gram12_run0 := by decide +kernel

private theorem box21998_6_gram12_run : box21998_6_gram11_left.bind (run row21998Orientation.signs 22 0x85b9957171909781719097817190978171909781719095109781913071909180813097839083738270828032) = box21998_6_gram12_run0 :=
  box21998_6_gram12_run0_eq

private def box21998_6_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_6_gram12_run0 0 0 2 8 (48784708602668) false).map Grid.toRows)
private def box21998_6_gram12_left : Option (Grid 12) := box21998_6_gram12_leftRows.map Grid.ofRows
private theorem box21998_6_gram12_left_eq : splitChild? row21998Orientation.signs box21998_6_gram12_run0 0 0 2 8 (48784708602668) false = box21998_6_gram12_left := by decide +kernel

private def box21998_6_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_6_gram12_run0 0 0 2 8 (48784708602668) true).map Grid.toRows)
private def box21998_6_gram12_right : Option (Grid 12) := box21998_6_gram12_rightRows.map Grid.ofRows
private theorem box21998_6_gram12_right_eq : splitChild? row21998Orientation.signs box21998_6_gram12_run0 0 0 2 8 (48784708602668) true = box21998_6_gram12_right := by decide +kernel

private def box21998_6_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_6_gram12_left.bind (run row21998Orientation.signs 21 0x928692b3b2939283b25386b2b682b382b652b832b69032b9b398b09392839083b2536582b382b8328032))).map Grid.toRows)
private def box21998_6_gram13_run0 : Option (Grid 12) := box21998_6_gram13_run0Rows.map Grid.ofRows
private theorem box21998_6_gram13_run0_eq : (box21998_6_gram12_left.bind (run row21998Orientation.signs 21 0x928692b3b2939283b25386b2b682b382b652b832b69032b9b398b09392839083b2536582b382b8328032)) = box21998_6_gram13_run0 := by decide +kernel

private theorem box21998_6_gram13_run : box21998_6_gram12_left.bind (run row21998Orientation.signs 21 0x928692b3b2939283b25386b2b682b382b652b832b69032b9b398b09392839083b2536582b382b8328032) = box21998_6_gram13_run0 :=
  box21998_6_gram13_run0_eq

def box21998_6_gram13 : Tree 12 := .close 21 0x928692b3b2939283b25386b2b682b382b652b832b69032b9b398b09392839083b2536582b382b8328032
private theorem box21998_6_gram13_checked : box21998_6_gram13.checkToFrom row21998Orientation.signs (fun _ => false) box21998_6_gram12_left = true :=
  Tree.checkToFrom_close_eq box21998_6_gram13_run (by decide +kernel)

private theorem box21998_6_gram14_run : box21998_6_gram12_right.bind (run row21998Orientation.signs 0 0x0) = box21998_6_gram12_right :=
  run_from_zero row21998Orientation.signs 0 box21998_6_gram12_right

private def box21998_6_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_6_gram12_right 0 0 0 8 (179410681097928) false).map Grid.toRows)
private def box21998_6_gram14_left : Option (Grid 12) := box21998_6_gram14_leftRows.map Grid.ofRows
private theorem box21998_6_gram14_left_eq : splitChild? row21998Orientation.signs box21998_6_gram12_right 0 0 0 8 (179410681097928) false = box21998_6_gram14_left := by decide +kernel

private def box21998_6_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_6_gram12_right 0 0 0 8 (179410681097928) true).map Grid.toRows)
private def box21998_6_gram14_right : Option (Grid 12) := box21998_6_gram14_rightRows.map Grid.ofRows
private theorem box21998_6_gram14_right_eq : splitChild? row21998Orientation.signs box21998_6_gram12_right 0 0 0 8 (179410681097928) true = box21998_6_gram14_right := by decide +kernel

private def box21998_6_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_6_gram14_left.bind (run row21998Orientation.signs 22 0x974074bab73240919781b490719094607398b09240919781719094609130b09392839083b253978132808130))).map Grid.toRows)
private def box21998_6_gram15_run0 : Option (Grid 12) := box21998_6_gram15_run0Rows.map Grid.ofRows
private theorem box21998_6_gram15_run0_eq : (box21998_6_gram14_left.bind (run row21998Orientation.signs 22 0x974074bab73240919781b490719094607398b09240919781719094609130b09392839083b253978132808130)) = box21998_6_gram15_run0 := by decide +kernel

private theorem box21998_6_gram15_run : box21998_6_gram14_left.bind (run row21998Orientation.signs 22 0x974074bab73240919781b490719094607398b09240919781719094609130b09392839083b253978132808130) = box21998_6_gram15_run0 :=
  box21998_6_gram15_run0_eq

def box21998_6_gram15 : Tree 12 := .close 22 0x974074bab73240919781b490719094607398b09240919781719094609130b09392839083b253978132808130
private theorem box21998_6_gram15_checked : box21998_6_gram15.checkToFrom row21998Orientation.signs (fun _ => false) box21998_6_gram14_left = true :=
  Tree.checkToFrom_close_eq box21998_6_gram15_run (by decide +kernel)

private def box21998_6_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_6_gram14_right.bind (run row21998Orientation.signs 32 0x74bab482b73284917491978171909460913081304296b79392839083b2537382607280327691409197817190619094609130813032102183908376827082803282308130))).map Grid.toRows)
private def box21998_6_gram16_run0 : Option (Grid 12) := box21998_6_gram16_run0Rows.map Grid.ofRows
private theorem box21998_6_gram16_run0_eq : (box21998_6_gram14_right.bind (run row21998Orientation.signs 32 0x74bab482b73284917491978171909460913081304296b79392839083b2537382607280327691409197817190619094609130813032102183908376827082803282308130)) = box21998_6_gram16_run0 := by decide +kernel

private def box21998_6_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_6_gram16_run0.bind (run row21998Orientation.signs 2 0x74bab482))).map Grid.toRows)
private def box21998_6_gram16_run32 : Option (Grid 12) := box21998_6_gram16_run32Rows.map Grid.ofRows
private theorem box21998_6_gram16_run32_eq : (box21998_6_gram16_run0.bind (run row21998Orientation.signs 2 0x74bab482)) = box21998_6_gram16_run32 := by decide +kernel

private theorem box21998_6_gram16_run : box21998_6_gram14_right.bind (run row21998Orientation.signs 34 0x74bab482b73284917491978171909460913081304296b79392839083b2537382607280327691409197817190619094609130813032102183908376827082803282308130) = box21998_6_gram16_run32 :=
  run_from_eq row21998Orientation.signs 32 2 0x74bab482b73284917491978171909460913081304296b79392839083b2537382607280327691409197817190619094609130813032102183908376827082803282308130 box21998_6_gram16_run0_eq (box21998_6_gram16_run32_eq)

def box21998_6_gram16 : Tree 12 := .close 34 0x74bab482b73284917491978171909460913081304296b79392839083b2537382607280327691409197817190619094609130813032102183908376827082803282308130
private theorem box21998_6_gram16_checked : box21998_6_gram16.checkToFrom row21998Orientation.signs (fun _ => false) box21998_6_gram14_right = true :=
  Tree.checkToFrom_close_eq box21998_6_gram16_run (by decide +kernel)

def box21998_6_gram14 : Tree 12 := .split 0 0x0 0 8 (179410681097928) box21998_6_gram15 box21998_6_gram16
private theorem box21998_6_gram14_checked : box21998_6_gram14.checkToFrom row21998Orientation.signs (fun _ => false) box21998_6_gram12_right = true :=
  Tree.checkToFrom_split_eq box21998_6_gram14_run box21998_6_gram14_left_eq box21998_6_gram14_right_eq box21998_6_gram15_checked box21998_6_gram16_checked

def box21998_6_gram12 : Tree 12 := .split 22 0x85b9957171909781719097817190978171909781719095109781913071909180813097839083738270828032 2 8 (48784708602668) box21998_6_gram13 box21998_6_gram14
private theorem box21998_6_gram12_checked : box21998_6_gram12.checkToFrom row21998Orientation.signs (fun _ => false) box21998_6_gram11_left = true :=
  Tree.checkToFrom_split_eq box21998_6_gram12_run box21998_6_gram12_left_eq box21998_6_gram12_right_eq box21998_6_gram13_checked box21998_6_gram14_checked

private def box21998_6_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_6_gram11_right.bind (run row21998Orientation.signs 4 0x9783b75371537382))).map Grid.toRows)
private def box21998_6_gram17_run0 : Option (Grid 12) := box21998_6_gram17_run0Rows.map Grid.ofRows
private theorem box21998_6_gram17_run0_eq : (box21998_6_gram11_right.bind (run row21998Orientation.signs 4 0x9783b75371537382)) = box21998_6_gram17_run0 := by decide +kernel

private theorem box21998_6_gram17_run : box21998_6_gram11_right.bind (run row21998Orientation.signs 4 0x9783b75371537382) = box21998_6_gram17_run0 :=
  box21998_6_gram17_run0_eq

private def box21998_6_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_6_gram17_run0 0 0 0 8 (183642296086521) false).map Grid.toRows)
private def box21998_6_gram17_left : Option (Grid 12) := box21998_6_gram17_leftRows.map Grid.ofRows
private theorem box21998_6_gram17_left_eq : splitChild? row21998Orientation.signs box21998_6_gram17_run0 0 0 0 8 (183642296086521) false = box21998_6_gram17_left := by decide +kernel

private def box21998_6_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_6_gram17_run0 0 0 0 8 (183642296086521) true).map Grid.toRows)
private def box21998_6_gram17_right : Option (Grid 12) := box21998_6_gram17_rightRows.map Grid.ofRows
private theorem box21998_6_gram17_right_eq : splitChild? row21998Orientation.signs box21998_6_gram17_run0 0 0 0 8 (183642296086521) true = box21998_6_gram17_right := by decide +kernel

private def box21998_6_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_6_gram17_left.bind (run row21998Orientation.signs 32 0x74a9a9b794b7b4a7b7a4a974b732978173819471749071909460b420321074ba7398b4a742872187b7a47194b253b7328491749170914091978173814231b490719094602130321074ba7398b4a784a7a897218771947094b753749140919781b49043907190946074ba73987194709440919781b490946074ba71944091b4907490946074ba4091b49094604091b0519460b19843914091978194609130b09390837182708291808130))).map Grid.toRows)
private def box21998_6_gram18_run0 : Option (Grid 12) := box21998_6_gram18_run0Rows.map Grid.ofRows
private theorem box21998_6_gram18_run0_eq : (box21998_6_gram17_left.bind (run row21998Orientation.signs 32 0x74a9a9b794b7b4a7b7a4a974b732978173819471749071909460b420321074ba7398b4a742872187b7a47194b253b7328491749170914091978173814231b490719094602130321074ba7398b4a784a7a897218771947094b753749140919781b49043907190946074ba73987194709440919781b490946074ba71944091b4907490946074ba4091b49094604091b0519460b19843914091978194609130b09390837182708291808130)) = box21998_6_gram18_run0 := by decide +kernel

private def box21998_6_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_6_gram18_run0.bind (run row21998Orientation.signs 32 0x74a9a9b794b7b4a7b7a4a974b732978173819471749071909460b420321074ba7398b4a742872187b7a47194b253b7328491749170914091978173814231b490719094602130321074ba7398b4a784a7a897218771947094b753749140919781b49043907190946074ba))).map Grid.toRows)
private def box21998_6_gram18_run32 : Option (Grid 12) := box21998_6_gram18_run32Rows.map Grid.ofRows
private theorem box21998_6_gram18_run32_eq : (box21998_6_gram18_run0.bind (run row21998Orientation.signs 32 0x74a9a9b794b7b4a7b7a4a974b732978173819471749071909460b420321074ba7398b4a742872187b7a47194b253b7328491749170914091978173814231b490719094602130321074ba7398b4a784a7a897218771947094b753749140919781b49043907190946074ba)) = box21998_6_gram18_run32 := by decide +kernel

private def box21998_6_gram18_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_6_gram18_run32.bind (run row21998Orientation.signs 21 0x74a9a9b794b7b4a7b7a4a974b732978173819471749071909460b420321074ba7398b4a742872187b7a4))).map Grid.toRows)
private def box21998_6_gram18_run64 : Option (Grid 12) := box21998_6_gram18_run64Rows.map Grid.ofRows
private theorem box21998_6_gram18_run64_eq : (box21998_6_gram18_run32.bind (run row21998Orientation.signs 21 0x74a9a9b794b7b4a7b7a4a974b732978173819471749071909460b420321074ba7398b4a742872187b7a4)) = box21998_6_gram18_run64 := by decide +kernel

private theorem box21998_6_gram18_run : box21998_6_gram17_left.bind (run row21998Orientation.signs 85 0x74a9a9b794b7b4a7b7a4a974b732978173819471749071909460b420321074ba7398b4a742872187b7a47194b253b7328491749170914091978173814231b490719094602130321074ba7398b4a784a7a897218771947094b753749140919781b49043907190946074ba73987194709440919781b490946074ba71944091b4907490946074ba4091b49094604091b0519460b19843914091978194609130b09390837182708291808130) = box21998_6_gram18_run64 :=
  run_from_eq row21998Orientation.signs 32 53 0x74a9a9b794b7b4a7b7a4a974b732978173819471749071909460b420321074ba7398b4a742872187b7a47194b253b7328491749170914091978173814231b490719094602130321074ba7398b4a784a7a897218771947094b753749140919781b49043907190946074ba73987194709440919781b490946074ba71944091b4907490946074ba4091b49094604091b0519460b19843914091978194609130b09390837182708291808130 box21998_6_gram18_run0_eq (run_from_eq row21998Orientation.signs 32 21 0x74a9a9b794b7b4a7b7a4a974b732978173819471749071909460b420321074ba7398b4a742872187b7a47194b253b7328491749170914091978173814231b490719094602130321074ba7398b4a784a7a897218771947094b753749140919781b49043907190946074ba box21998_6_gram18_run32_eq (box21998_6_gram18_run64_eq))

def box21998_6_gram18 : Tree 12 := .close 85 0x74a9a9b794b7b4a7b7a4a974b732978173819471749071909460b420321074ba7398b4a742872187b7a47194b253b7328491749170914091978173814231b490719094602130321074ba7398b4a784a7a897218771947094b753749140919781b49043907190946074ba73987194709440919781b490946074ba71944091b4907490946074ba4091b49094604091b0519460b19843914091978194609130b09390837182708291808130
private theorem box21998_6_gram18_checked : box21998_6_gram18.checkToFrom row21998Orientation.signs (fun _ => false) box21998_6_gram17_left = true :=
  Tree.checkToFrom_close_eq box21998_6_gram18_run (by decide +kernel)

private def box21998_6_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_6_gram17_right.bind (run row21998Orientation.signs 4 0x9183908391808130))).map Grid.toRows)
private def box21998_6_gram19_run0 : Option (Grid 12) := box21998_6_gram19_run0Rows.map Grid.ofRows
private theorem box21998_6_gram19_run0_eq : (box21998_6_gram17_right.bind (run row21998Orientation.signs 4 0x9183908391808130)) = box21998_6_gram19_run0 := by decide +kernel

private theorem box21998_6_gram19_run : box21998_6_gram17_right.bind (run row21998Orientation.signs 4 0x9183908391808130) = box21998_6_gram19_run0 :=
  box21998_6_gram19_run0_eq

private def box21998_6_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_6_gram19_run0 0 0 2 8 (89509828817205) false).map Grid.toRows)
private def box21998_6_gram19_left : Option (Grid 12) := box21998_6_gram19_leftRows.map Grid.ofRows
private theorem box21998_6_gram19_left_eq : splitChild? row21998Orientation.signs box21998_6_gram19_run0 0 0 2 8 (89509828817205) false = box21998_6_gram19_left := by decide +kernel

private def box21998_6_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_6_gram19_run0 0 0 2 8 (89509828817205) true).map Grid.toRows)
private def box21998_6_gram19_right : Option (Grid 12) := box21998_6_gram19_rightRows.map Grid.ofRows
private theorem box21998_6_gram19_right_eq : splitChild? row21998Orientation.signs box21998_6_gram19_run0 0 0 2 8 (89509828817205) true = box21998_6_gram19_right := by decide +kernel

private def box21998_6_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_6_gram19_left.bind (run row21998Orientation.signs 7 0x7690978171909781768271827082))).map Grid.toRows)
private def box21998_6_gram20_run0 : Option (Grid 12) := box21998_6_gram20_run0Rows.map Grid.ofRows
private theorem box21998_6_gram20_run0_eq : (box21998_6_gram19_left.bind (run row21998Orientation.signs 7 0x7690978171909781768271827082)) = box21998_6_gram20_run0 := by decide +kernel

private theorem box21998_6_gram20_run : box21998_6_gram19_left.bind (run row21998Orientation.signs 7 0x7690978171909781768271827082) = box21998_6_gram20_run0 :=
  box21998_6_gram20_run0_eq

private def box21998_6_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_6_gram20_run0 0 0 0 8 (195008115286782) false).map Grid.toRows)
private def box21998_6_gram20_left : Option (Grid 12) := box21998_6_gram20_leftRows.map Grid.ofRows
private theorem box21998_6_gram20_left_eq : splitChild? row21998Orientation.signs box21998_6_gram20_run0 0 0 0 8 (195008115286782) false = box21998_6_gram20_left := by decide +kernel

private def box21998_6_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_6_gram20_run0 0 0 0 8 (195008115286782) true).map Grid.toRows)
private def box21998_6_gram20_right : Option (Grid 12) := box21998_6_gram20_rightRows.map Grid.ofRows
private theorem box21998_6_gram20_right_eq : splitChild? row21998Orientation.signs box21998_6_gram20_run0 0 0 0 8 (195008115286782) true = box21998_6_gram20_right := by decide +kernel

private def box21998_6_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_6_gram20_left.bind (run row21998Orientation.signs 32 0x74909470946074ba607240919781b4907190946076826072b732769140919781b0517190619094609130b198b09391839083b25373827082b832978132808130))).map Grid.toRows)
private def box21998_6_gram21_run0 : Option (Grid 12) := box21998_6_gram21_run0Rows.map Grid.ofRows
private theorem box21998_6_gram21_run0_eq : (box21998_6_gram20_left.bind (run row21998Orientation.signs 32 0x74909470946074ba607240919781b4907190946076826072b732769140919781b0517190619094609130b198b09391839083b25373827082b832978132808130)) = box21998_6_gram21_run0 := by decide +kernel

private theorem box21998_6_gram21_run : box21998_6_gram20_left.bind (run row21998Orientation.signs 32 0x74909470946074ba607240919781b4907190946076826072b732769140919781b0517190619094609130b198b09391839083b25373827082b832978132808130) = box21998_6_gram21_run0 :=
  box21998_6_gram21_run0_eq

def box21998_6_gram21 : Tree 12 := .close 32 0x74909470946074ba607240919781b4907190946076826072b732769140919781b0517190619094609130b198b09391839083b25373827082b832978132808130
private theorem box21998_6_gram21_checked : box21998_6_gram21.checkToFrom row21998Orientation.signs (fun _ => false) box21998_6_gram20_left = true :=
  Tree.checkToFrom_close_eq box21998_6_gram21_run (by decide +kernel)

private def box21998_6_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_6_gram20_right.bind (run row21998Orientation.signs 24 0x74bab73274919781b49071909460b092718260729281b0515021913021309083b2537682738270823280218082308130))).map Grid.toRows)
private def box21998_6_gram22_run0 : Option (Grid 12) := box21998_6_gram22_run0Rows.map Grid.ofRows
private theorem box21998_6_gram22_run0_eq : (box21998_6_gram20_right.bind (run row21998Orientation.signs 24 0x74bab73274919781b49071909460b092718260729281b0515021913021309083b2537682738270823280218082308130)) = box21998_6_gram22_run0 := by decide +kernel

private theorem box21998_6_gram22_run : box21998_6_gram20_right.bind (run row21998Orientation.signs 24 0x74bab73274919781b49071909460b092718260729281b0515021913021309083b2537682738270823280218082308130) = box21998_6_gram22_run0 :=
  box21998_6_gram22_run0_eq

def box21998_6_gram22 : Tree 12 := .close 24 0x74bab73274919781b49071909460b092718260729281b0515021913021309083b2537682738270823280218082308130
private theorem box21998_6_gram22_checked : box21998_6_gram22.checkToFrom row21998Orientation.signs (fun _ => false) box21998_6_gram20_right = true :=
  Tree.checkToFrom_close_eq box21998_6_gram22_run (by decide +kernel)

def box21998_6_gram20 : Tree 12 := .split 7 0x7690978171909781768271827082 0 8 (195008115286782) box21998_6_gram21 box21998_6_gram22
private theorem box21998_6_gram20_checked : box21998_6_gram20.checkToFrom row21998Orientation.signs (fun _ => false) box21998_6_gram19_left = true :=
  Tree.checkToFrom_split_eq box21998_6_gram20_run box21998_6_gram20_left_eq box21998_6_gram20_right_eq box21998_6_gram21_checked box21998_6_gram22_checked

private def box21998_6_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_6_gram19_right.bind (run row21998Orientation.signs 7 0x7190978171909781768271827082))).map Grid.toRows)
private def box21998_6_gram23_run0 : Option (Grid 12) := box21998_6_gram23_run0Rows.map Grid.ofRows
private theorem box21998_6_gram23_run0_eq : (box21998_6_gram19_right.bind (run row21998Orientation.signs 7 0x7190978171909781768271827082)) = box21998_6_gram23_run0 := by decide +kernel

private theorem box21998_6_gram23_run : box21998_6_gram19_right.bind (run row21998Orientation.signs 7 0x7190978171909781768271827082) = box21998_6_gram23_run0 :=
  box21998_6_gram23_run0_eq

private def box21998_6_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_6_gram23_run0 0 0 0 8 (195008115286782) false).map Grid.toRows)
private def box21998_6_gram23_left : Option (Grid 12) := box21998_6_gram23_leftRows.map Grid.ofRows
private theorem box21998_6_gram23_left_eq : splitChild? row21998Orientation.signs box21998_6_gram23_run0 0 0 0 8 (195008115286782) false = box21998_6_gram23_left := by decide +kernel

private def box21998_6_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_6_gram23_run0 0 0 0 8 (195008115286782) true).map Grid.toRows)
private def box21998_6_gram23_right : Option (Grid 12) := box21998_6_gram23_rightRows.map Grid.ofRows
private theorem box21998_6_gram23_right_eq : splitChild? row21998Orientation.signs box21998_6_gram23_run0 0 0 0 8 (195008115286782) true = box21998_6_gram23_right := by decide +kernel

private def box21998_6_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_6_gram23_left.bind (run row21998Orientation.signs 28 0x7460764074ba60724091b490749094607682b732769140919781b0517190619094609130b198b0939183908373827082b832978132808130))).map Grid.toRows)
private def box21998_6_gram24_run0 : Option (Grid 12) := box21998_6_gram24_run0Rows.map Grid.ofRows
private theorem box21998_6_gram24_run0_eq : (box21998_6_gram23_left.bind (run row21998Orientation.signs 28 0x7460764074ba60724091b490749094607682b732769140919781b0517190619094609130b198b0939183908373827082b832978132808130)) = box21998_6_gram24_run0 := by decide +kernel

private theorem box21998_6_gram24_run : box21998_6_gram23_left.bind (run row21998Orientation.signs 28 0x7460764074ba60724091b490749094607682b732769140919781b0517190619094609130b198b0939183908373827082b832978132808130) = box21998_6_gram24_run0 :=
  box21998_6_gram24_run0_eq

def box21998_6_gram24 : Tree 12 := .close 28 0x7460764074ba60724091b490749094607682b732769140919781b0517190619094609130b198b0939183908373827082b832978132808130
private theorem box21998_6_gram24_checked : box21998_6_gram24.checkToFrom row21998Orientation.signs (fun _ => false) box21998_6_gram23_left = true :=
  Tree.checkToFrom_close_eq box21998_6_gram24_run (by decide +kernel)

private def box21998_6_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_6_gram23_right.bind (run row21998Orientation.signs 32 0x74ba74919781b49071909460607240919781b05171909460b19876826072b832b7328691769197815021719061909130213021839083b25373827082978132808130))).map Grid.toRows)
private def box21998_6_gram25_run0 : Option (Grid 12) := box21998_6_gram25_run0Rows.map Grid.ofRows
private theorem box21998_6_gram25_run0_eq : (box21998_6_gram23_right.bind (run row21998Orientation.signs 32 0x74ba74919781b49071909460607240919781b05171909460b19876826072b832b7328691769197815021719061909130213021839083b25373827082978132808130)) = box21998_6_gram25_run0 := by decide +kernel

private def box21998_6_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_6_gram25_run0.bind (run row21998Orientation.signs 1 0x74ba))).map Grid.toRows)
private def box21998_6_gram25_run32 : Option (Grid 12) := box21998_6_gram25_run32Rows.map Grid.ofRows
private theorem box21998_6_gram25_run32_eq : (box21998_6_gram25_run0.bind (run row21998Orientation.signs 1 0x74ba)) = box21998_6_gram25_run32 := by decide +kernel

private theorem box21998_6_gram25_run : box21998_6_gram23_right.bind (run row21998Orientation.signs 33 0x74ba74919781b49071909460607240919781b05171909460b19876826072b832b7328691769197815021719061909130213021839083b25373827082978132808130) = box21998_6_gram25_run32 :=
  run_from_eq row21998Orientation.signs 32 1 0x74ba74919781b49071909460607240919781b05171909460b19876826072b832b7328691769197815021719061909130213021839083b25373827082978132808130 box21998_6_gram25_run0_eq (box21998_6_gram25_run32_eq)

def box21998_6_gram25 : Tree 12 := .close 33 0x74ba74919781b49071909460607240919781b05171909460b19876826072b832b7328691769197815021719061909130213021839083b25373827082978132808130
private theorem box21998_6_gram25_checked : box21998_6_gram25.checkToFrom row21998Orientation.signs (fun _ => false) box21998_6_gram23_right = true :=
  Tree.checkToFrom_close_eq box21998_6_gram25_run (by decide +kernel)

def box21998_6_gram23 : Tree 12 := .split 7 0x7190978171909781768271827082 0 8 (195008115286782) box21998_6_gram24 box21998_6_gram25
private theorem box21998_6_gram23_checked : box21998_6_gram23.checkToFrom row21998Orientation.signs (fun _ => false) box21998_6_gram19_right = true :=
  Tree.checkToFrom_split_eq box21998_6_gram23_run box21998_6_gram23_left_eq box21998_6_gram23_right_eq box21998_6_gram24_checked box21998_6_gram25_checked

def box21998_6_gram19 : Tree 12 := .split 4 0x9183908391808130 2 8 (89509828817205) box21998_6_gram20 box21998_6_gram23
private theorem box21998_6_gram19_checked : box21998_6_gram19.checkToFrom row21998Orientation.signs (fun _ => false) box21998_6_gram17_right = true :=
  Tree.checkToFrom_split_eq box21998_6_gram19_run box21998_6_gram19_left_eq box21998_6_gram19_right_eq box21998_6_gram20_checked box21998_6_gram23_checked

def box21998_6_gram17 : Tree 12 := .split 4 0x9783b75371537382 0 8 (183642296086521) box21998_6_gram18 box21998_6_gram19
private theorem box21998_6_gram17_checked : box21998_6_gram17.checkToFrom row21998Orientation.signs (fun _ => false) box21998_6_gram11_right = true :=
  Tree.checkToFrom_split_eq box21998_6_gram17_run box21998_6_gram17_left_eq box21998_6_gram17_right_eq box21998_6_gram18_checked box21998_6_gram19_checked

def box21998_6_gram11 : Tree 12 := .split 4 0x7120708282308410 2 8 (69147268709937) box21998_6_gram12 box21998_6_gram17
private theorem box21998_6_gram11_checked : box21998_6_gram11.checkToFrom row21998Orientation.signs (fun _ => false) box21998_6_gram3_right = true :=
  Tree.checkToFrom_split_eq box21998_6_gram11_run box21998_6_gram11_left_eq box21998_6_gram11_right_eq box21998_6_gram12_checked box21998_6_gram17_checked

def box21998_6_gram3 : Tree 12 := .split 1 0xb832 0 8 (160910657686000) box21998_6_gram4 box21998_6_gram11
private theorem box21998_6_gram3_checked : box21998_6_gram3.checkToFrom row21998Orientation.signs (fun _ => false) box21998_6_gram2_left = true :=
  Tree.checkToFrom_split_eq box21998_6_gram3_run box21998_6_gram3_left_eq box21998_6_gram3_right_eq box21998_6_gram4_checked box21998_6_gram11_checked

private theorem box21998_6_gram26_run : box21998_6_gram2_right.bind (run row21998Orientation.signs 0 0x0) = box21998_6_gram2_right :=
  run_from_zero row21998Orientation.signs 0 box21998_6_gram2_right

private def box21998_6_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_6_gram2_right 0 0 0 8 (160910657686000) false).map Grid.toRows)
private def box21998_6_gram26_left : Option (Grid 12) := box21998_6_gram26_leftRows.map Grid.ofRows
private theorem box21998_6_gram26_left_eq : splitChild? row21998Orientation.signs box21998_6_gram2_right 0 0 0 8 (160910657686000) false = box21998_6_gram26_left := by decide +kernel

private def box21998_6_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_6_gram2_right 0 0 0 8 (160910657686000) true).map Grid.toRows)
private def box21998_6_gram26_right : Option (Grid 12) := box21998_6_gram26_rightRows.map Grid.ofRows
private theorem box21998_6_gram26_right_eq : splitChild? row21998Orientation.signs box21998_6_gram2_right 0 0 0 8 (160910657686000) true = box21998_6_gram26_right := by decide +kernel

private def box21998_6_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_6_gram26_left.bind (run row21998Orientation.signs 10 0x8531852121808120821021533251218082308130))).map Grid.toRows)
private def box21998_6_gram27_run0 : Option (Grid 12) := box21998_6_gram27_run0Rows.map Grid.ofRows
private theorem box21998_6_gram27_run0_eq : (box21998_6_gram26_left.bind (run row21998Orientation.signs 10 0x8531852121808120821021533251218082308130)) = box21998_6_gram27_run0 := by decide +kernel

private theorem box21998_6_gram27_run : box21998_6_gram26_left.bind (run row21998Orientation.signs 10 0x8531852121808120821021533251218082308130) = box21998_6_gram27_run0 :=
  box21998_6_gram27_run0_eq

def box21998_6_gram27 : Tree 12 := .close 10 0x8531852121808120821021533251218082308130
private theorem box21998_6_gram27_checked : box21998_6_gram27.checkToFrom row21998Orientation.signs (fun _ => false) box21998_6_gram26_left = true :=
  Tree.checkToFrom_close_eq box21998_6_gram27_run (by decide +kernel)

private def box21998_6_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_6_gram26_right.bind (run row21998Orientation.signs 2 0x91808410))).map Grid.toRows)
private def box21998_6_gram28_run0 : Option (Grid 12) := box21998_6_gram28_run0Rows.map Grid.ofRows
private theorem box21998_6_gram28_run0_eq : (box21998_6_gram26_right.bind (run row21998Orientation.signs 2 0x91808410)) = box21998_6_gram28_run0 := by decide +kernel

private theorem box21998_6_gram28_run : box21998_6_gram26_right.bind (run row21998Orientation.signs 2 0x91808410) = box21998_6_gram28_run0 :=
  box21998_6_gram28_run0_eq

private def box21998_6_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_6_gram28_run0 0 0 2 8 (154776529343722) false).map Grid.toRows)
private def box21998_6_gram28_left : Option (Grid 12) := box21998_6_gram28_leftRows.map Grid.ofRows
private theorem box21998_6_gram28_left_eq : splitChild? row21998Orientation.signs box21998_6_gram28_run0 0 0 2 8 (154776529343722) false = box21998_6_gram28_left := by decide +kernel

private def box21998_6_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_6_gram28_run0 0 0 2 8 (154776529343722) true).map Grid.toRows)
private def box21998_6_gram28_right : Option (Grid 12) := box21998_6_gram28_rightRows.map Grid.ofRows
private theorem box21998_6_gram28_right_eq : splitChild? row21998Orientation.signs box21998_6_gram28_run0 0 0 2 8 (154776529343722) true = box21998_6_gram28_right := by decide +kernel

private def box21998_6_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_6_gram28_left.bind (run row21998Orientation.signs 2 0x97837382))).map Grid.toRows)
private def box21998_6_gram29_run0 : Option (Grid 12) := box21998_6_gram29_run0Rows.map Grid.ofRows
private theorem box21998_6_gram29_run0_eq : (box21998_6_gram28_left.bind (run row21998Orientation.signs 2 0x97837382)) = box21998_6_gram29_run0 := by decide +kernel

private theorem box21998_6_gram29_run : box21998_6_gram28_left.bind (run row21998Orientation.signs 2 0x97837382) = box21998_6_gram29_run0 :=
  box21998_6_gram29_run0_eq

private def box21998_6_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_6_gram29_run0 0 0 0 8 (183642296086521) false).map Grid.toRows)
private def box21998_6_gram29_left : Option (Grid 12) := box21998_6_gram29_leftRows.map Grid.ofRows
private theorem box21998_6_gram29_left_eq : splitChild? row21998Orientation.signs box21998_6_gram29_run0 0 0 0 8 (183642296086521) false = box21998_6_gram29_left := by decide +kernel

private def box21998_6_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_6_gram29_run0 0 0 0 8 (183642296086521) true).map Grid.toRows)
private def box21998_6_gram29_right : Option (Grid 12) := box21998_6_gram29_rightRows.map Grid.ofRows
private theorem box21998_6_gram29_right_eq : splitChild? row21998Orientation.signs box21998_6_gram29_run0 0 0 0 8 (183642296086521) true = box21998_6_gram29_right := by decide +kernel

private def box21998_6_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_6_gram29_left.bind (run row21998Orientation.signs 32 0x2087708484728491409142317490439042902190947094609740921074ba2153b73270914091978192815321b4907190219094603210b25371532153738243917091409197819281b0512190946091303210b1987185b0939083b85321537082b1329281b8513251853185215321918021808130))).map Grid.toRows)
private def box21998_6_gram30_run0 : Option (Grid 12) := box21998_6_gram30_run0Rows.map Grid.ofRows
private theorem box21998_6_gram30_run0_eq : (box21998_6_gram29_left.bind (run row21998Orientation.signs 32 0x2087708484728491409142317490439042902190947094609740921074ba2153b73270914091978192815321b4907190219094603210b25371532153738243917091409197819281b0512190946091303210b1987185b0939083b85321537082b1329281b8513251853185215321918021808130)) = box21998_6_gram30_run0 := by decide +kernel

private def box21998_6_gram30_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_6_gram30_run0.bind (run row21998Orientation.signs 26 0x2087708484728491409142317490439042902190947094609740921074ba2153b73270914091978192815321b490719021909460))).map Grid.toRows)
private def box21998_6_gram30_run32 : Option (Grid 12) := box21998_6_gram30_run32Rows.map Grid.ofRows
private theorem box21998_6_gram30_run32_eq : (box21998_6_gram30_run0.bind (run row21998Orientation.signs 26 0x2087708484728491409142317490439042902190947094609740921074ba2153b73270914091978192815321b490719021909460)) = box21998_6_gram30_run32 := by decide +kernel

private theorem box21998_6_gram30_run : box21998_6_gram29_left.bind (run row21998Orientation.signs 58 0x2087708484728491409142317490439042902190947094609740921074ba2153b73270914091978192815321b4907190219094603210b25371532153738243917091409197819281b0512190946091303210b1987185b0939083b85321537082b1329281b8513251853185215321918021808130) = box21998_6_gram30_run32 :=
  run_from_eq row21998Orientation.signs 32 26 0x2087708484728491409142317490439042902190947094609740921074ba2153b73270914091978192815321b4907190219094603210b25371532153738243917091409197819281b0512190946091303210b1987185b0939083b85321537082b1329281b8513251853185215321918021808130 box21998_6_gram30_run0_eq (box21998_6_gram30_run32_eq)

def box21998_6_gram30 : Tree 12 := .close 58 0x2087708484728491409142317490439042902190947094609740921074ba2153b73270914091978192815321b4907190219094603210b25371532153738243917091409197819281b0512190946091303210b1987185b0939083b85321537082b1329281b8513251853185215321918021808130
private theorem box21998_6_gram30_checked : box21998_6_gram30.checkToFrom row21998Orientation.signs (fun _ => false) box21998_6_gram29_left = true :=
  Tree.checkToFrom_close_eq box21998_6_gram30_run (by decide +kernel)

private def box21998_6_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_6_gram29_right.bind (run row21998Orientation.signs 3 0x913090838130))).map Grid.toRows)
private def box21998_6_gram31_run0 : Option (Grid 12) := box21998_6_gram31_run0Rows.map Grid.ofRows
private theorem box21998_6_gram31_run0_eq : (box21998_6_gram29_right.bind (run row21998Orientation.signs 3 0x913090838130)) = box21998_6_gram31_run0 := by decide +kernel

private theorem box21998_6_gram31_run : box21998_6_gram29_right.bind (run row21998Orientation.signs 3 0x913090838130) = box21998_6_gram31_run0 :=
  box21998_6_gram31_run0_eq

private def box21998_6_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_6_gram31_run0 0 0 2 8 (132324459134098) false).map Grid.toRows)
private def box21998_6_gram31_left : Option (Grid 12) := box21998_6_gram31_leftRows.map Grid.ofRows
private theorem box21998_6_gram31_left_eq : splitChild? row21998Orientation.signs box21998_6_gram31_run0 0 0 2 8 (132324459134098) false = box21998_6_gram31_left := by decide +kernel

private def box21998_6_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_6_gram31_run0 0 0 2 8 (132324459134098) true).map Grid.toRows)
private def box21998_6_gram31_right : Option (Grid 12) := box21998_6_gram31_rightRows.map Grid.ofRows
private theorem box21998_6_gram31_right_eq : splitChild? row21998Orientation.signs box21998_6_gram31_run0 0 0 2 8 (132324459134098) true = box21998_6_gram31_right := by decide +kernel

private theorem box21998_6_gram32_run : box21998_6_gram31_left.bind (run row21998Orientation.signs 0 0x0) = box21998_6_gram31_left :=
  run_from_zero row21998Orientation.signs 0 box21998_6_gram31_left

private def box21998_6_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_6_gram31_left 0 0 0 8 (195008115286782) false).map Grid.toRows)
private def box21998_6_gram32_left : Option (Grid 12) := box21998_6_gram32_leftRows.map Grid.ofRows
private theorem box21998_6_gram32_left_eq : splitChild? row21998Orientation.signs box21998_6_gram31_left 0 0 0 8 (195008115286782) false = box21998_6_gram32_left := by decide +kernel

private def box21998_6_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_6_gram31_left 0 0 0 8 (195008115286782) true).map Grid.toRows)
private def box21998_6_gram32_right : Option (Grid 12) := box21998_6_gram32_rightRows.map Grid.ofRows
private theorem box21998_6_gram32_right_eq : splitChild? row21998Orientation.signs box21998_6_gram31_left 0 0 0 8 (195008115286782) true = box21998_6_gram32_right := by decide +kernel

private def box21998_6_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_6_gram32_left.bind (run row21998Orientation.signs 32 0x90744091978174bab490719094607185b732753240919781b0518521719094609130b1987185b09391839083b253215373827082b832853185215321328021808130))).map Grid.toRows)
private def box21998_6_gram33_run0 : Option (Grid 12) := box21998_6_gram33_run0Rows.map Grid.ofRows
private theorem box21998_6_gram33_run0_eq : (box21998_6_gram32_left.bind (run row21998Orientation.signs 32 0x90744091978174bab490719094607185b732753240919781b0518521719094609130b1987185b09391839083b253215373827082b832853185215321328021808130)) = box21998_6_gram33_run0 := by decide +kernel

private def box21998_6_gram33_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_6_gram33_run0.bind (run row21998Orientation.signs 1 0x9074))).map Grid.toRows)
private def box21998_6_gram33_run32 : Option (Grid 12) := box21998_6_gram33_run32Rows.map Grid.ofRows
private theorem box21998_6_gram33_run32_eq : (box21998_6_gram33_run0.bind (run row21998Orientation.signs 1 0x9074)) = box21998_6_gram33_run32 := by decide +kernel

private theorem box21998_6_gram33_run : box21998_6_gram32_left.bind (run row21998Orientation.signs 33 0x90744091978174bab490719094607185b732753240919781b0518521719094609130b1987185b09391839083b253215373827082b832853185215321328021808130) = box21998_6_gram33_run32 :=
  run_from_eq row21998Orientation.signs 32 1 0x90744091978174bab490719094607185b732753240919781b0518521719094609130b1987185b09391839083b253215373827082b832853185215321328021808130 box21998_6_gram33_run0_eq (box21998_6_gram33_run32_eq)

def box21998_6_gram33 : Tree 12 := .close 33 0x90744091978174bab490719094607185b732753240919781b0518521719094609130b1987185b09391839083b253215373827082b832853185215321328021808130
private theorem box21998_6_gram33_checked : box21998_6_gram33.checkToFrom row21998Orientation.signs (fun _ => false) box21998_6_gram32_left = true :=
  Tree.checkToFrom_close_eq box21998_6_gram33_run (by decide +kernel)

private def box21998_6_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_6_gram32_right.bind (run row21998Orientation.signs 18 0x769184914091a94171909460869197817190619071859183908321537082853232808130))).map Grid.toRows)
private def box21998_6_gram34_run0 : Option (Grid 12) := box21998_6_gram34_run0Rows.map Grid.ofRows
private theorem box21998_6_gram34_run0_eq : (box21998_6_gram32_right.bind (run row21998Orientation.signs 18 0x769184914091a94171909460869197817190619071859183908321537082853232808130)) = box21998_6_gram34_run0 := by decide +kernel

private theorem box21998_6_gram34_run : box21998_6_gram32_right.bind (run row21998Orientation.signs 18 0x769184914091a94171909460869197817190619071859183908321537082853232808130) = box21998_6_gram34_run0 :=
  box21998_6_gram34_run0_eq

private def box21998_6_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_6_gram34_run0 0 0 2 8 (121098424029286) false).map Grid.toRows)
private def box21998_6_gram34_left : Option (Grid 12) := box21998_6_gram34_leftRows.map Grid.ofRows
private theorem box21998_6_gram34_left_eq : splitChild? row21998Orientation.signs box21998_6_gram34_run0 0 0 2 8 (121098424029286) false = box21998_6_gram34_left := by decide +kernel

private def box21998_6_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_6_gram34_run0 0 0 2 8 (121098424029286) true).map Grid.toRows)
private def box21998_6_gram34_right : Option (Grid 12) := box21998_6_gram34_rightRows.map Grid.ofRows
private theorem box21998_6_gram34_right_eq : splitChild? row21998Orientation.signs box21998_6_gram34_run0 0 0 2 8 (121098424029286) true = box21998_6_gram34_right := by decide +kernel

private def box21998_6_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_6_gram34_left.bind (run row21998Orientation.signs 13 0x74bab490749094606072b7329781b051b198768273827082b832))).map Grid.toRows)
private def box21998_6_gram35_run0 : Option (Grid 12) := box21998_6_gram35_run0Rows.map Grid.ofRows
private theorem box21998_6_gram35_run0_eq : (box21998_6_gram34_left.bind (run row21998Orientation.signs 13 0x74bab490749094606072b7329781b051b198768273827082b832)) = box21998_6_gram35_run0 := by decide +kernel

private theorem box21998_6_gram35_run : box21998_6_gram34_left.bind (run row21998Orientation.signs 13 0x74bab490749094606072b7329781b051b198768273827082b832) = box21998_6_gram35_run0 :=
  box21998_6_gram35_run0_eq

def box21998_6_gram35 : Tree 12 := .close 13 0x74bab490749094606072b7329781b051b198768273827082b832
private theorem box21998_6_gram35_checked : box21998_6_gram35.checkToFrom row21998Orientation.signs (fun _ => false) box21998_6_gram34_left = true :=
  Tree.checkToFrom_close_eq box21998_6_gram35_run (by decide +kernel)

private def box21998_6_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_6_gram34_right.bind (run row21998Orientation.signs 32 0xa094a054a5b3a9b240919481548192818471a341946074ba71baa197a097a587a28771a4b253a9b2a1b2a18243914091a8415021b49074909460a197a287a08771858475b092607297815481b051a941a84185217190219074bab198a897a1977185218584757682b73276919781928154715371b851a941852174907190219074bab198a19771852185b253b73275329781548192815371b851852171902190b19871852185b25373827082b83275329281852132802180))).map Grid.toRows)
private def box21998_6_gram36_run0 : Option (Grid 12) := box21998_6_gram36_run0Rows.map Grid.ofRows
private theorem box21998_6_gram36_run0_eq : (box21998_6_gram34_right.bind (run row21998Orientation.signs 32 0xa094a054a5b3a9b240919481548192818471a341946074ba71baa197a097a587a28771a4b253a9b2a1b2a18243914091a8415021b49074909460a197a287a08771858475b092607297815481b051a941a84185217190219074bab198a897a1977185218584757682b73276919781928154715371b851a941852174907190219074bab198a19771852185b253b73275329781548192815371b851852171902190b19871852185b25373827082b83275329281852132802180)) = box21998_6_gram36_run0 := by decide +kernel

private def box21998_6_gram36_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_6_gram36_run0.bind (run row21998Orientation.signs 32 0xa094a054a5b3a9b240919481548192818471a341946074ba71baa197a097a587a28771a4b253a9b2a1b2a18243914091a8415021b49074909460a197a287a08771858475b092607297815481b051a941a84185217190219074bab198a897a1977185218584757682b73276919781928154715371b851a941))).map Grid.toRows)
private def box21998_6_gram36_run32 : Option (Grid 12) := box21998_6_gram36_run32Rows.map Grid.ofRows
private theorem box21998_6_gram36_run32_eq : (box21998_6_gram36_run0.bind (run row21998Orientation.signs 32 0xa094a054a5b3a9b240919481548192818471a341946074ba71baa197a097a587a28771a4b253a9b2a1b2a18243914091a8415021b49074909460a197a287a08771858475b092607297815481b051a941a84185217190219074bab198a897a1977185218584757682b73276919781928154715371b851a941)) = box21998_6_gram36_run32 := by decide +kernel

private def box21998_6_gram36_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_6_gram36_run32.bind (run row21998Orientation.signs 28 0xa094a054a5b3a9b240919481548192818471a341946074ba71baa197a097a587a28771a4b253a9b2a1b2a18243914091a8415021b4907490))).map Grid.toRows)
private def box21998_6_gram36_run64 : Option (Grid 12) := box21998_6_gram36_run64Rows.map Grid.ofRows
private theorem box21998_6_gram36_run64_eq : (box21998_6_gram36_run32.bind (run row21998Orientation.signs 28 0xa094a054a5b3a9b240919481548192818471a341946074ba71baa197a097a587a28771a4b253a9b2a1b2a18243914091a8415021b4907490)) = box21998_6_gram36_run64 := by decide +kernel

private theorem box21998_6_gram36_run : box21998_6_gram34_right.bind (run row21998Orientation.signs 92 0xa094a054a5b3a9b240919481548192818471a341946074ba71baa197a097a587a28771a4b253a9b2a1b2a18243914091a8415021b49074909460a197a287a08771858475b092607297815481b051a941a84185217190219074bab198a897a1977185218584757682b73276919781928154715371b851a941852174907190219074bab198a19771852185b253b73275329781548192815371b851852171902190b19871852185b25373827082b83275329281852132802180) = box21998_6_gram36_run64 :=
  run_from_eq row21998Orientation.signs 32 60 0xa094a054a5b3a9b240919481548192818471a341946074ba71baa197a097a587a28771a4b253a9b2a1b2a18243914091a8415021b49074909460a197a287a08771858475b092607297815481b051a941a84185217190219074bab198a897a1977185218584757682b73276919781928154715371b851a941852174907190219074bab198a19771852185b253b73275329781548192815371b851852171902190b19871852185b25373827082b83275329281852132802180 box21998_6_gram36_run0_eq (run_from_eq row21998Orientation.signs 32 28 0xa094a054a5b3a9b240919481548192818471a341946074ba71baa197a097a587a28771a4b253a9b2a1b2a18243914091a8415021b49074909460a197a287a08771858475b092607297815481b051a941a84185217190219074bab198a897a1977185218584757682b73276919781928154715371b851a941 box21998_6_gram36_run32_eq (box21998_6_gram36_run64_eq))

def box21998_6_gram36 : Tree 12 := .close 92 0xa094a054a5b3a9b240919481548192818471a341946074ba71baa197a097a587a28771a4b253a9b2a1b2a18243914091a8415021b49074909460a197a287a08771858475b092607297815481b051a941a84185217190219074bab198a897a1977185218584757682b73276919781928154715371b851a941852174907190219074bab198a19771852185b253b73275329781548192815371b851852171902190b19871852185b25373827082b83275329281852132802180
private theorem box21998_6_gram36_checked : box21998_6_gram36.checkToFrom row21998Orientation.signs (fun _ => false) box21998_6_gram34_right = true :=
  Tree.checkToFrom_close_eq box21998_6_gram36_run (by decide +kernel)

def box21998_6_gram34 : Tree 12 := .split 18 0x769184914091a94171909460869197817190619071859183908321537082853232808130 2 8 (121098424029286) box21998_6_gram35 box21998_6_gram36
private theorem box21998_6_gram34_checked : box21998_6_gram34.checkToFrom row21998Orientation.signs (fun _ => false) box21998_6_gram32_right = true :=
  Tree.checkToFrom_split_eq box21998_6_gram34_run box21998_6_gram34_left_eq box21998_6_gram34_right_eq box21998_6_gram35_checked box21998_6_gram36_checked

def box21998_6_gram32 : Tree 12 := .split 0 0x0 0 8 (195008115286782) box21998_6_gram33 box21998_6_gram34
private theorem box21998_6_gram32_checked : box21998_6_gram32.checkToFrom row21998Orientation.signs (fun _ => false) box21998_6_gram31_left = true :=
  Tree.checkToFrom_split_eq box21998_6_gram32_run box21998_6_gram32_left_eq box21998_6_gram32_right_eq box21998_6_gram33_checked box21998_6_gram34_checked

private def box21998_6_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_6_gram31_right.bind (run row21998Orientation.signs 32 0x87548472853284914231547094607540321074ba74854285847543757054b4536052b732409165815481738584754375853275328491548153215021619021909460321074ba73858475b2536052b7328532753240916581548192815321619021909460321074ba7385b2536052b73285327532849165819281852153217490619021909460321073852185b2537532928132518521532121902185658273827082853292812180))).map Grid.toRows)
private def box21998_6_gram37_run0 : Option (Grid 12) := box21998_6_gram37_run0Rows.map Grid.ofRows
private theorem box21998_6_gram37_run0_eq : (box21998_6_gram31_right.bind (run row21998Orientation.signs 32 0x87548472853284914231547094607540321074ba74854285847543757054b4536052b732409165815481738584754375853275328491548153215021619021909460321074ba73858475b2536052b7328532753240916581548192815321619021909460321074ba7385b2536052b73285327532849165819281852153217490619021909460321073852185b2537532928132518521532121902185658273827082853292812180)) = box21998_6_gram37_run0 := by decide +kernel

private def box21998_6_gram37_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_6_gram37_run0.bind (run row21998Orientation.signs 32 0x87548472853284914231547094607540321074ba74854285847543757054b4536052b732409165815481738584754375853275328491548153215021619021909460321074ba73858475b2536052b7328532753240916581548192815321619021909460321074ba))).map Grid.toRows)
private def box21998_6_gram37_run32 : Option (Grid 12) := box21998_6_gram37_run32Rows.map Grid.ofRows
private theorem box21998_6_gram37_run32_eq : (box21998_6_gram37_run0.bind (run row21998Orientation.signs 32 0x87548472853284914231547094607540321074ba74854285847543757054b4536052b732409165815481738584754375853275328491548153215021619021909460321074ba73858475b2536052b7328532753240916581548192815321619021909460321074ba)) = box21998_6_gram37_run32 := by decide +kernel

private def box21998_6_gram37_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_6_gram37_run32.bind (run row21998Orientation.signs 20 0x87548472853284914231547094607540321074ba74854285847543757054b4536052b73240916581))).map Grid.toRows)
private def box21998_6_gram37_run64 : Option (Grid 12) := box21998_6_gram37_run64Rows.map Grid.ofRows
private theorem box21998_6_gram37_run64_eq : (box21998_6_gram37_run32.bind (run row21998Orientation.signs 20 0x87548472853284914231547094607540321074ba74854285847543757054b4536052b73240916581)) = box21998_6_gram37_run64 := by decide +kernel

private theorem box21998_6_gram37_run : box21998_6_gram31_right.bind (run row21998Orientation.signs 84 0x87548472853284914231547094607540321074ba74854285847543757054b4536052b732409165815481738584754375853275328491548153215021619021909460321074ba73858475b2536052b7328532753240916581548192815321619021909460321074ba7385b2536052b73285327532849165819281852153217490619021909460321073852185b2537532928132518521532121902185658273827082853292812180) = box21998_6_gram37_run64 :=
  run_from_eq row21998Orientation.signs 32 52 0x87548472853284914231547094607540321074ba74854285847543757054b4536052b732409165815481738584754375853275328491548153215021619021909460321074ba73858475b2536052b7328532753240916581548192815321619021909460321074ba7385b2536052b73285327532849165819281852153217490619021909460321073852185b2537532928132518521532121902185658273827082853292812180 box21998_6_gram37_run0_eq (run_from_eq row21998Orientation.signs 32 20 0x87548472853284914231547094607540321074ba74854285847543757054b4536052b732409165815481738584754375853275328491548153215021619021909460321074ba73858475b2536052b7328532753240916581548192815321619021909460321074ba box21998_6_gram37_run32_eq (box21998_6_gram37_run64_eq))

def box21998_6_gram37 : Tree 12 := .close 84 0x87548472853284914231547094607540321074ba74854285847543757054b4536052b732409165815481738584754375853275328491548153215021619021909460321074ba73858475b2536052b7328532753240916581548192815321619021909460321074ba7385b2536052b73285327532849165819281852153217490619021909460321073852185b2537532928132518521532121902185658273827082853292812180
private theorem box21998_6_gram37_checked : box21998_6_gram37.checkToFrom row21998Orientation.signs (fun _ => false) box21998_6_gram31_right = true :=
  Tree.checkToFrom_close_eq box21998_6_gram37_run (by decide +kernel)

def box21998_6_gram31 : Tree 12 := .split 3 0x913090838130 2 8 (132324459134098) box21998_6_gram32 box21998_6_gram37
private theorem box21998_6_gram31_checked : box21998_6_gram31.checkToFrom row21998Orientation.signs (fun _ => false) box21998_6_gram29_right = true :=
  Tree.checkToFrom_split_eq box21998_6_gram31_run box21998_6_gram31_left_eq box21998_6_gram31_right_eq box21998_6_gram32_checked box21998_6_gram37_checked

def box21998_6_gram29 : Tree 12 := .split 2 0x97837382 0 8 (183642296086521) box21998_6_gram30 box21998_6_gram31
private theorem box21998_6_gram29_checked : box21998_6_gram29.checkToFrom row21998Orientation.signs (fun _ => false) box21998_6_gram28_left = true :=
  Tree.checkToFrom_split_eq box21998_6_gram29_run box21998_6_gram29_left_eq box21998_6_gram29_right_eq box21998_6_gram30_checked box21998_6_gram31_checked

private def box21998_6_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_6_gram28_right.bind (run row21998Orientation.signs 6 0x908292102185853291329281))).map Grid.toRows)
private def box21998_6_gram38_run0 : Option (Grid 12) := box21998_6_gram38_run0Rows.map Grid.ofRows
private theorem box21998_6_gram38_run0_eq : (box21998_6_gram28_right.bind (run row21998Orientation.signs 6 0x908292102185853291329281)) = box21998_6_gram38_run0 := by decide +kernel

private theorem box21998_6_gram38_run : box21998_6_gram28_right.bind (run row21998Orientation.signs 6 0x908292102185853291329281) = box21998_6_gram38_run0 :=
  box21998_6_gram38_run0_eq

def box21998_6_gram38 : Tree 12 := .close 6 0x908292102185853291329281
private theorem box21998_6_gram38_checked : box21998_6_gram38.checkToFrom row21998Orientation.signs (fun _ => false) box21998_6_gram28_right = true :=
  Tree.checkToFrom_close_eq box21998_6_gram38_run (by decide +kernel)

def box21998_6_gram28 : Tree 12 := .split 2 0x91808410 2 8 (154776529343722) box21998_6_gram29 box21998_6_gram38
private theorem box21998_6_gram28_checked : box21998_6_gram28.checkToFrom row21998Orientation.signs (fun _ => false) box21998_6_gram26_right = true :=
  Tree.checkToFrom_split_eq box21998_6_gram28_run box21998_6_gram28_left_eq box21998_6_gram28_right_eq box21998_6_gram29_checked box21998_6_gram38_checked

def box21998_6_gram26 : Tree 12 := .split 0 0x0 0 8 (160910657686000) box21998_6_gram27 box21998_6_gram28
private theorem box21998_6_gram26_checked : box21998_6_gram26.checkToFrom row21998Orientation.signs (fun _ => false) box21998_6_gram2_right = true :=
  Tree.checkToFrom_split_eq box21998_6_gram26_run box21998_6_gram26_left_eq box21998_6_gram26_right_eq box21998_6_gram27_checked box21998_6_gram28_checked

def box21998_6_gram2 : Tree 12 := .split 11 0x3210b253215350212130712032102153213032102153 2 8 (109872388924474) box21998_6_gram3 box21998_6_gram26
theorem box21998_6_gram2_checked : box21998_6_gram2.checkToFrom row21998Orientation.signs (fun _ => false) box21998_6_gram0_right = true :=
  Tree.checkToFrom_split_eq box21998_6_gram2_run box21998_6_gram2_left_eq box21998_6_gram2_right_eq box21998_6_gram3_checked box21998_6_gram26_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
