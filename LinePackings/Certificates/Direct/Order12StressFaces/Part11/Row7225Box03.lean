module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part11.Row7225Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part11.Row7225Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 7225 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box7225_3_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row7225Pattern row7225Cuts (204896190859312, 205265626766245)))).map Grid.toRows)
private def box7225_3_start : Option (Grid 12) := box7225_3_startRows.map Grid.ofRows
private theorem box7225_3_start_eq : (some (angleStart row7225Pattern row7225Cuts (204896190859312, 205265626766245))) = box7225_3_start := by decide +kernel

private def box7225_3_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_3_start.bind (run row7225Orientation.signs 12 0x32612130321032612130506232612130b586403172303210))).map Grid.toRows)
private def box7225_3_gram0_run0 : Option (Grid 12) := box7225_3_gram0_run0Rows.map Grid.ofRows
private theorem box7225_3_gram0_run0_eq : (box7225_3_start.bind (run row7225Orientation.signs 12 0x32612130321032612130506232612130b586403172303210)) = box7225_3_gram0_run0 := by decide +kernel

private theorem box7225_3_gram0_run : box7225_3_start.bind (run row7225Orientation.signs 12 0x32612130321032612130506232612130b586403172303210) = box7225_3_gram0_run0 :=
  box7225_3_gram0_run0_eq

private def box7225_3_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_3_gram0_run0 0 0 3 5 (-111046945961444) false).map Grid.toRows)
private def box7225_3_gram0_left : Option (Grid 12) := box7225_3_gram0_leftRows.map Grid.ofRows
private theorem box7225_3_gram0_left_eq : splitChild? row7225Orientation.signs box7225_3_gram0_run0 0 0 3 5 (-111046945961444) false = box7225_3_gram0_left := by decide +kernel

private def box7225_3_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_3_gram0_run0 0 0 3 5 (-111046945961444) true).map Grid.toRows)
private def box7225_3_gram0_right : Option (Grid 12) := box7225_3_gram0_rightRows.map Grid.ofRows
private theorem box7225_3_gram0_right_eq : splitChild? row7225Orientation.signs box7225_3_gram0_run0 0 0 3 5 (-111046945961444) true = box7225_3_gram0_right := by decide +kernel

private def box7225_3_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_3_gram0_left.bind (run row7225Orientation.signs 11 0x65315186618586738753536165315183536151835163))).map Grid.toRows)
private def box7225_3_gram1_run0 : Option (Grid 12) := box7225_3_gram1_run0Rows.map Grid.ofRows
private theorem box7225_3_gram1_run0_eq : (box7225_3_gram0_left.bind (run row7225Orientation.signs 11 0x65315186618586738753536165315183536151835163)) = box7225_3_gram1_run0 := by decide +kernel

private theorem box7225_3_gram1_run : box7225_3_gram0_left.bind (run row7225Orientation.signs 11 0x65315186618586738753536165315183536151835163) = box7225_3_gram1_run0 :=
  box7225_3_gram1_run0_eq

def box7225_3_gram1 : Tree 12 := .close 11 0x65315186618586738753536165315183536151835163
private theorem box7225_3_gram1_checked : box7225_3_gram1.checkToFrom row7225Orientation.signs (fun _ => false) box7225_3_gram0_left = true :=
  Tree.checkToFrom_close_eq box7225_3_gram1_run (by decide +kernel)

private def box7225_3_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_3_gram0_right.bind (run row7225Orientation.signs 18 0x21303210b286658282617261326121303210326121303210326121303210326121303210))).map Grid.toRows)
private def box7225_3_gram2_run0 : Option (Grid 12) := box7225_3_gram2_run0Rows.map Grid.ofRows
private theorem box7225_3_gram2_run0_eq : (box7225_3_gram0_right.bind (run row7225Orientation.signs 18 0x21303210b286658282617261326121303210326121303210326121303210326121303210)) = box7225_3_gram2_run0 := by decide +kernel

private theorem box7225_3_gram2_run : box7225_3_gram0_right.bind (run row7225Orientation.signs 18 0x21303210b286658282617261326121303210326121303210326121303210326121303210) = box7225_3_gram2_run0 :=
  box7225_3_gram2_run0_eq

private def box7225_3_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_3_gram2_run0 0 0 3 10 (-109584307479425) false).map Grid.toRows)
private def box7225_3_gram2_left : Option (Grid 12) := box7225_3_gram2_leftRows.map Grid.ofRows
private theorem box7225_3_gram2_left_eq : splitChild? row7225Orientation.signs box7225_3_gram2_run0 0 0 3 10 (-109584307479425) false = box7225_3_gram2_left := by decide +kernel

private def box7225_3_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_3_gram2_run0 0 0 3 10 (-109584307479425) true).map Grid.toRows)
private def box7225_3_gram2_right : Option (Grid 12) := box7225_3_gram2_rightRows.map Grid.ofRows
private theorem box7225_3_gram2_right_eq : splitChild? row7225Orientation.signs box7225_3_gram2_run0 0 0 3 10 (-109584307479425) true = box7225_3_gram2_right := by decide +kernel

private def box7225_3_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_3_gram2_left.bind (run row7225Orientation.signs 9 0xa163a372a17272a1a261a285a183a873a673))).map Grid.toRows)
private def box7225_3_gram3_run0 : Option (Grid 12) := box7225_3_gram3_run0Rows.map Grid.ofRows
private theorem box7225_3_gram3_run0_eq : (box7225_3_gram2_left.bind (run row7225Orientation.signs 9 0xa163a372a17272a1a261a285a183a873a673)) = box7225_3_gram3_run0 := by decide +kernel

private theorem box7225_3_gram3_run : box7225_3_gram2_left.bind (run row7225Orientation.signs 9 0xa163a372a17272a1a261a285a183a873a673) = box7225_3_gram3_run0 :=
  box7225_3_gram3_run0_eq

def box7225_3_gram3 : Tree 12 := .close 9 0xa163a372a17272a1a261a285a183a873a673
private theorem box7225_3_gram3_checked : box7225_3_gram3.checkToFrom row7225Orientation.signs (fun _ => false) box7225_3_gram2_left = true :=
  Tree.checkToFrom_close_eq box7225_3_gram3_run (by decide +kernel)

private theorem box7225_3_gram4_run : box7225_3_gram2_right.bind (run row7225Orientation.signs 0 0x0) = box7225_3_gram2_right :=
  run_from_zero row7225Orientation.signs 0 box7225_3_gram2_right

private def box7225_3_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_3_gram2_right 0 0 0 5 (94723799903912) false).map Grid.toRows)
private def box7225_3_gram4_left : Option (Grid 12) := box7225_3_gram4_leftRows.map Grid.ofRows
private theorem box7225_3_gram4_left_eq : splitChild? row7225Orientation.signs box7225_3_gram2_right 0 0 0 5 (94723799903912) false = box7225_3_gram4_left := by decide +kernel

private def box7225_3_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_3_gram2_right 0 0 0 5 (94723799903912) true).map Grid.toRows)
private def box7225_3_gram4_right : Option (Grid 12) := box7225_3_gram4_rightRows.map Grid.ofRows
private theorem box7225_3_gram4_right_eq : splitChild? row7225Orientation.signs box7225_3_gram2_right 0 0 0 5 (94723799903912) true = box7225_3_gram4_right := by decide +kernel

private def box7225_3_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_3_gram4_left.bind (run row7225Orientation.signs 2 0x65805120))).map Grid.toRows)
private def box7225_3_gram5_run0 : Option (Grid 12) := box7225_3_gram5_run0Rows.map Grid.ofRows
private theorem box7225_3_gram5_run0_eq : (box7225_3_gram4_left.bind (run row7225Orientation.signs 2 0x65805120)) = box7225_3_gram5_run0 := by decide +kernel

private theorem box7225_3_gram5_run : box7225_3_gram4_left.bind (run row7225Orientation.signs 2 0x65805120) = box7225_3_gram5_run0 :=
  box7225_3_gram5_run0_eq

private def box7225_3_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_3_gram5_run0 0 0 3 5 (-63937605559043) false).map Grid.toRows)
private def box7225_3_gram5_left : Option (Grid 12) := box7225_3_gram5_leftRows.map Grid.ofRows
private theorem box7225_3_gram5_left_eq : splitChild? row7225Orientation.signs box7225_3_gram5_run0 0 0 3 5 (-63937605559043) false = box7225_3_gram5_left := by decide +kernel

private def box7225_3_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_3_gram5_run0 0 0 3 5 (-63937605559043) true).map Grid.toRows)
private def box7225_3_gram5_right : Option (Grid 12) := box7225_3_gram5_rightRows.map Grid.ofRows
private theorem box7225_3_gram5_right_eq : splitChild? row7225Orientation.signs box7225_3_gram5_run0 0 0 3 5 (-63937605559043) true = box7225_3_gram5_right := by decide +kernel

private def box7225_3_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_3_gram5_left.bind (run row7225Orientation.signs 11 0x50866085806550626052605150316521517051835163))).map Grid.toRows)
private def box7225_3_gram6_run0 : Option (Grid 12) := box7225_3_gram6_run0Rows.map Grid.ofRows
private theorem box7225_3_gram6_run0_eq : (box7225_3_gram5_left.bind (run row7225Orientation.signs 11 0x50866085806550626052605150316521517051835163)) = box7225_3_gram6_run0 := by decide +kernel

private theorem box7225_3_gram6_run : box7225_3_gram5_left.bind (run row7225Orientation.signs 11 0x50866085806550626052605150316521517051835163) = box7225_3_gram6_run0 :=
  box7225_3_gram6_run0_eq

def box7225_3_gram6 : Tree 12 := .close 11 0x50866085806550626052605150316521517051835163
private theorem box7225_3_gram6_checked : box7225_3_gram6.checkToFrom row7225Orientation.signs (fun _ => false) box7225_3_gram5_left = true :=
  Tree.checkToFrom_close_eq box7225_3_gram6_run (by decide +kernel)

private def box7225_3_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_3_gram5_right.bind (run row7225Orientation.signs 1 0x5183))).map Grid.toRows)
private def box7225_3_gram7_run0 : Option (Grid 12) := box7225_3_gram7_run0Rows.map Grid.ofRows
private theorem box7225_3_gram7_run0_eq : (box7225_3_gram5_right.bind (run row7225Orientation.signs 1 0x5183)) = box7225_3_gram7_run0 := by decide +kernel

private theorem box7225_3_gram7_run : box7225_3_gram5_right.bind (run row7225Orientation.signs 1 0x5183) = box7225_3_gram7_run0 :=
  box7225_3_gram7_run0_eq

private def box7225_3_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_3_gram7_run0 0 0 3 10 (-63206286318034) false).map Grid.toRows)
private def box7225_3_gram7_left : Option (Grid 12) := box7225_3_gram7_leftRows.map Grid.ofRows
private theorem box7225_3_gram7_left_eq : splitChild? row7225Orientation.signs box7225_3_gram7_run0 0 0 3 10 (-63206286318034) false = box7225_3_gram7_left := by decide +kernel

private def box7225_3_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_3_gram7_run0 0 0 3 10 (-63206286318034) true).map Grid.toRows)
private def box7225_3_gram7_right : Option (Grid 12) := box7225_3_gram7_rightRows.map Grid.ofRows
private theorem box7225_3_gram7_right_eq : splitChild? row7225Orientation.signs box7225_3_gram7_run0 0 0 3 10 (-63206286318034) true = box7225_3_gram7_right := by decide +kernel

private def box7225_3_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_3_gram7_left.bind (run row7225Orientation.signs 9 0x21a6a253a153a6525170a28575a3a873a673))).map Grid.toRows)
private def box7225_3_gram8_run0 : Option (Grid 12) := box7225_3_gram8_run0Rows.map Grid.ofRows
private theorem box7225_3_gram8_run0_eq : (box7225_3_gram7_left.bind (run row7225Orientation.signs 9 0x21a6a253a153a6525170a28575a3a873a673)) = box7225_3_gram8_run0 := by decide +kernel

private theorem box7225_3_gram8_run : box7225_3_gram7_left.bind (run row7225Orientation.signs 9 0x21a6a253a153a6525170a28575a3a873a673) = box7225_3_gram8_run0 :=
  box7225_3_gram8_run0_eq

def box7225_3_gram8 : Tree 12 := .close 9 0x21a6a253a153a6525170a28575a3a873a673
private theorem box7225_3_gram8_checked : box7225_3_gram8.checkToFrom row7225Orientation.signs (fun _ => false) box7225_3_gram7_left = true :=
  Tree.checkToFrom_close_eq box7225_3_gram8_run (by decide +kernel)

private theorem box7225_3_gram9_run : box7225_3_gram7_right.bind (run row7225Orientation.signs 0 0x0) = box7225_3_gram7_right :=
  run_from_zero row7225Orientation.signs 0 box7225_3_gram7_right

private def box7225_3_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_3_gram7_right 0 0 0 5 (55776032530277) false).map Grid.toRows)
private def box7225_3_gram9_left : Option (Grid 12) := box7225_3_gram9_leftRows.map Grid.ofRows
private theorem box7225_3_gram9_left_eq : splitChild? row7225Orientation.signs box7225_3_gram7_right 0 0 0 5 (55776032530277) false = box7225_3_gram9_left := by decide +kernel

private def box7225_3_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_3_gram7_right 0 0 0 5 (55776032530277) true).map Grid.toRows)
private def box7225_3_gram9_right : Option (Grid 12) := box7225_3_gram9_rightRows.map Grid.ofRows
private theorem box7225_3_gram9_right_eq : splitChild? row7225Orientation.signs box7225_3_gram7_right 0 0 0 5 (55776032530277) true = box7225_3_gram9_right := by decide +kernel

private def box7225_3_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_3_gram9_left.bind (run row7225Orientation.signs 2 0x31505130))).map Grid.toRows)
private def box7225_3_gram10_run0 : Option (Grid 12) := box7225_3_gram10_run0Rows.map Grid.ofRows
private theorem box7225_3_gram10_run0_eq : (box7225_3_gram9_left.bind (run row7225Orientation.signs 2 0x31505130)) = box7225_3_gram10_run0 := by decide +kernel

private theorem box7225_3_gram10_run : box7225_3_gram9_left.bind (run row7225Orientation.signs 2 0x31505130) = box7225_3_gram10_run0 :=
  box7225_3_gram10_run0_eq

def box7225_3_gram10 : Tree 12 := .close 2 0x31505130
private theorem box7225_3_gram10_checked : box7225_3_gram10.checkToFrom row7225Orientation.signs (fun _ => false) box7225_3_gram9_left = true :=
  Tree.checkToFrom_close_eq box7225_3_gram10_run (by decide +kernel)

private def box7225_3_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_3_gram9_right.bind (run row7225Orientation.signs 6 0x531051835062658051305320))).map Grid.toRows)
private def box7225_3_gram11_run0 : Option (Grid 12) := box7225_3_gram11_run0Rows.map Grid.ofRows
private theorem box7225_3_gram11_run0_eq : (box7225_3_gram9_right.bind (run row7225Orientation.signs 6 0x531051835062658051305320)) = box7225_3_gram11_run0 := by decide +kernel

private theorem box7225_3_gram11_run : box7225_3_gram9_right.bind (run row7225Orientation.signs 6 0x531051835062658051305320) = box7225_3_gram11_run0 :=
  box7225_3_gram11_run0_eq

def box7225_3_gram11 : Tree 12 := .close 6 0x531051835062658051305320
private theorem box7225_3_gram11_checked : box7225_3_gram11.checkToFrom row7225Orientation.signs (fun _ => false) box7225_3_gram9_right = true :=
  Tree.checkToFrom_close_eq box7225_3_gram11_run (by decide +kernel)

def box7225_3_gram9 : Tree 12 := .split 0 0x0 0 5 (55776032530277) box7225_3_gram10 box7225_3_gram11
private theorem box7225_3_gram9_checked : box7225_3_gram9.checkToFrom row7225Orientation.signs (fun _ => false) box7225_3_gram7_right = true :=
  Tree.checkToFrom_split_eq box7225_3_gram9_run box7225_3_gram9_left_eq box7225_3_gram9_right_eq box7225_3_gram10_checked box7225_3_gram11_checked

def box7225_3_gram7 : Tree 12 := .split 1 0x5183 3 10 (-63206286318034) box7225_3_gram8 box7225_3_gram9
private theorem box7225_3_gram7_checked : box7225_3_gram7.checkToFrom row7225Orientation.signs (fun _ => false) box7225_3_gram5_right = true :=
  Tree.checkToFrom_split_eq box7225_3_gram7_run box7225_3_gram7_left_eq box7225_3_gram7_right_eq box7225_3_gram8_checked box7225_3_gram9_checked

def box7225_3_gram5 : Tree 12 := .split 2 0x65805120 3 5 (-63937605559043) box7225_3_gram6 box7225_3_gram7
private theorem box7225_3_gram5_checked : box7225_3_gram5.checkToFrom row7225Orientation.signs (fun _ => false) box7225_3_gram4_left = true :=
  Tree.checkToFrom_split_eq box7225_3_gram5_run box7225_3_gram5_left_eq box7225_3_gram5_right_eq box7225_3_gram6_checked box7225_3_gram7_checked

private def box7225_3_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_3_gram4_right.bind (run row7225Orientation.signs 3 0x518660525120))).map Grid.toRows)
private def box7225_3_gram12_run0 : Option (Grid 12) := box7225_3_gram12_run0Rows.map Grid.ofRows
private theorem box7225_3_gram12_run0_eq : (box7225_3_gram4_right.bind (run row7225Orientation.signs 3 0x518660525120)) = box7225_3_gram12_run0 := by decide +kernel

private theorem box7225_3_gram12_run : box7225_3_gram4_right.bind (run row7225Orientation.signs 3 0x518660525120) = box7225_3_gram12_run0 :=
  box7225_3_gram12_run0_eq

private def box7225_3_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_3_gram12_run0 0 0 3 5 (-63937605559043) false).map Grid.toRows)
private def box7225_3_gram12_left : Option (Grid 12) := box7225_3_gram12_leftRows.map Grid.ofRows
private theorem box7225_3_gram12_left_eq : splitChild? row7225Orientation.signs box7225_3_gram12_run0 0 0 3 5 (-63937605559043) false = box7225_3_gram12_left := by decide +kernel

private def box7225_3_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_3_gram12_run0 0 0 3 5 (-63937605559043) true).map Grid.toRows)
private def box7225_3_gram12_right : Option (Grid 12) := box7225_3_gram12_rightRows.map Grid.ofRows
private theorem box7225_3_gram12_right_eq : splitChild? row7225Orientation.signs box7225_3_gram12_run0 0 0 3 5 (-63937605559043) true = box7225_3_gram12_right := by decide +kernel

private def box7225_3_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_3_gram12_left.bind (run row7225Orientation.signs 2 0x65215163))).map Grid.toRows)
private def box7225_3_gram13_run0 : Option (Grid 12) := box7225_3_gram13_run0Rows.map Grid.ofRows
private theorem box7225_3_gram13_run0_eq : (box7225_3_gram12_left.bind (run row7225Orientation.signs 2 0x65215163)) = box7225_3_gram13_run0 := by decide +kernel

private theorem box7225_3_gram13_run : box7225_3_gram12_left.bind (run row7225Orientation.signs 2 0x65215163) = box7225_3_gram13_run0 :=
  box7225_3_gram13_run0_eq

private def box7225_3_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_3_gram13_run0 0 0 3 10 (-63206286318034) false).map Grid.toRows)
private def box7225_3_gram13_left : Option (Grid 12) := box7225_3_gram13_leftRows.map Grid.ofRows
private theorem box7225_3_gram13_left_eq : splitChild? row7225Orientation.signs box7225_3_gram13_run0 0 0 3 10 (-63206286318034) false = box7225_3_gram13_left := by decide +kernel

private def box7225_3_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_3_gram13_run0 0 0 3 10 (-63206286318034) true).map Grid.toRows)
private def box7225_3_gram13_right : Option (Grid 12) := box7225_3_gram13_rightRows.map Grid.ofRows
private theorem box7225_3_gram13_right_eq : splitChild? row7225Orientation.signs box7225_3_gram13_run0 0 0 3 10 (-63206286318034) true = box7225_3_gram13_right := by decide +kernel

private def box7225_3_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_3_gram13_left.bind (run row7225Orientation.signs 7 0xa38686a5a685a385a873a673a853))).map Grid.toRows)
private def box7225_3_gram14_run0 : Option (Grid 12) := box7225_3_gram14_run0Rows.map Grid.ofRows
private theorem box7225_3_gram14_run0_eq : (box7225_3_gram13_left.bind (run row7225Orientation.signs 7 0xa38686a5a685a385a873a673a853)) = box7225_3_gram14_run0 := by decide +kernel

private theorem box7225_3_gram14_run : box7225_3_gram13_left.bind (run row7225Orientation.signs 7 0xa38686a5a685a385a873a673a853) = box7225_3_gram14_run0 :=
  box7225_3_gram14_run0_eq

def box7225_3_gram14 : Tree 12 := .close 7 0xa38686a5a685a385a873a673a853
private theorem box7225_3_gram14_checked : box7225_3_gram14.checkToFrom row7225Orientation.signs (fun _ => false) box7225_3_gram13_left = true :=
  Tree.checkToFrom_close_eq box7225_3_gram14_run (by decide +kernel)

private def box7225_3_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_3_gram13_right.bind (run row7225Orientation.signs 1 0xa073))).map Grid.toRows)
private def box7225_3_gram15_run0 : Option (Grid 12) := box7225_3_gram15_run0Rows.map Grid.ofRows
private theorem box7225_3_gram15_run0_eq : (box7225_3_gram13_right.bind (run row7225Orientation.signs 1 0xa073)) = box7225_3_gram15_run0 := by decide +kernel

private theorem box7225_3_gram15_run : box7225_3_gram13_right.bind (run row7225Orientation.signs 1 0xa073) = box7225_3_gram15_run0 :=
  box7225_3_gram15_run0_eq

private def box7225_3_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_3_gram15_run0 0 0 0 5 (133671567277547) false).map Grid.toRows)
private def box7225_3_gram15_left : Option (Grid 12) := box7225_3_gram15_leftRows.map Grid.ofRows
private theorem box7225_3_gram15_left_eq : splitChild? row7225Orientation.signs box7225_3_gram15_run0 0 0 0 5 (133671567277547) false = box7225_3_gram15_left := by decide +kernel

private def box7225_3_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_3_gram15_run0 0 0 0 5 (133671567277547) true).map Grid.toRows)
private def box7225_3_gram15_right : Option (Grid 12) := box7225_3_gram15_rightRows.map Grid.ofRows
private theorem box7225_3_gram15_right_eq : splitChild? row7225Orientation.signs box7225_3_gram15_run0 0 0 0 5 (133671567277547) true = box7225_3_gram15_right := by decide +kernel

private theorem box7225_3_gram16_run : box7225_3_gram15_left.bind (run row7225Orientation.signs 0 0x0) = box7225_3_gram15_left :=
  run_from_zero row7225Orientation.signs 0 box7225_3_gram15_left

private def box7225_3_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_3_gram15_left 0 0 3 5 (-87492275760244) false).map Grid.toRows)
private def box7225_3_gram16_left : Option (Grid 12) := box7225_3_gram16_leftRows.map Grid.ofRows
private theorem box7225_3_gram16_left_eq : splitChild? row7225Orientation.signs box7225_3_gram15_left 0 0 3 5 (-87492275760244) false = box7225_3_gram16_left := by decide +kernel

private def box7225_3_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_3_gram15_left 0 0 3 5 (-87492275760244) true).map Grid.toRows)
private def box7225_3_gram16_right : Option (Grid 12) := box7225_3_gram16_rightRows.map Grid.ofRows
private theorem box7225_3_gram16_right_eq : splitChild? row7225Orientation.signs box7225_3_gram15_left 0 0 3 5 (-87492275760244) true = box7225_3_gram16_right := by decide +kernel

private def box7225_3_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_3_gram16_left.bind (run row7225Orientation.signs 32 0xb086b16554a1403165214321b870217042103210b5a7b086ba71b0717251403121704310b1657251425160314031652121704310b187a1548153615372514051a631b8a7b5a7b5867583a1837183518386735163a8538753))).map Grid.toRows)
private def box7225_3_gram17_run0 : Option (Grid 12) := box7225_3_gram17_run0Rows.map Grid.ofRows
private theorem box7225_3_gram17_run0_eq : (box7225_3_gram16_left.bind (run row7225Orientation.signs 32 0xb086b16554a1403165214321b870217042103210b5a7b086ba71b0717251403121704310b1657251425160314031652121704310b187a1548153615372514051a631b8a7b5a7b5867583a1837183518386735163a8538753)) = box7225_3_gram17_run0 := by decide +kernel

private def box7225_3_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_3_gram17_run0.bind (run row7225Orientation.signs 12 0xb086b16554a1403165214321b870217042103210b5a7b086))).map Grid.toRows)
private def box7225_3_gram17_run32 : Option (Grid 12) := box7225_3_gram17_run32Rows.map Grid.ofRows
private theorem box7225_3_gram17_run32_eq : (box7225_3_gram17_run0.bind (run row7225Orientation.signs 12 0xb086b16554a1403165214321b870217042103210b5a7b086)) = box7225_3_gram17_run32 := by decide +kernel

private theorem box7225_3_gram17_run : box7225_3_gram16_left.bind (run row7225Orientation.signs 44 0xb086b16554a1403165214321b870217042103210b5a7b086ba71b0717251403121704310b1657251425160314031652121704310b187a1548153615372514051a631b8a7b5a7b5867583a1837183518386735163a8538753) = box7225_3_gram17_run32 :=
  run_from_eq row7225Orientation.signs 32 12 0xb086b16554a1403165214321b870217042103210b5a7b086ba71b0717251403121704310b1657251425160314031652121704310b187a1548153615372514051a631b8a7b5a7b5867583a1837183518386735163a8538753 box7225_3_gram17_run0_eq (box7225_3_gram17_run32_eq)

private def box7225_3_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_3_gram17_run32 0 0 3 10 (-40017275737338) false).map Grid.toRows)
private def box7225_3_gram17_left : Option (Grid 12) := box7225_3_gram17_leftRows.map Grid.ofRows
private theorem box7225_3_gram17_left_eq : splitChild? row7225Orientation.signs box7225_3_gram17_run32 0 0 3 10 (-40017275737338) false = box7225_3_gram17_left := by decide +kernel

private def box7225_3_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_3_gram17_run32 0 0 3 10 (-40017275737338) true).map Grid.toRows)
private def box7225_3_gram17_right : Option (Grid 12) := box7225_3_gram17_rightRows.map Grid.ofRows
private theorem box7225_3_gram17_right_eq : splitChild? row7225Orientation.signs box7225_3_gram17_run32 0 0 3 10 (-40017275737338) true = box7225_3_gram17_right := by decide +kernel

private def box7225_3_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_3_gram17_left.bind (run row7225Orientation.signs 5 0xa86586a3a873a673a653))).map Grid.toRows)
private def box7225_3_gram18_run0 : Option (Grid 12) := box7225_3_gram18_run0Rows.map Grid.ofRows
private theorem box7225_3_gram18_run0_eq : (box7225_3_gram17_left.bind (run row7225Orientation.signs 5 0xa86586a3a873a673a653)) = box7225_3_gram18_run0 := by decide +kernel

private theorem box7225_3_gram18_run : box7225_3_gram17_left.bind (run row7225Orientation.signs 5 0xa86586a3a873a673a653) = box7225_3_gram18_run0 :=
  box7225_3_gram18_run0_eq

def box7225_3_gram18 : Tree 12 := .close 5 0xa86586a3a873a673a653
private theorem box7225_3_gram18_checked : box7225_3_gram18.checkToFrom row7225Orientation.signs (fun _ => false) box7225_3_gram17_left = true :=
  Tree.checkToFrom_close_eq box7225_3_gram18_run (by decide +kernel)

private def box7225_3_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_3_gram17_right.bind (run row7225Orientation.signs 16 0xb651b541b1a4ba71b451b450b5a7b1a454a3a183a853ba71b571403143214210))).map Grid.toRows)
private def box7225_3_gram19_run0 : Option (Grid 12) := box7225_3_gram19_run0Rows.map Grid.ofRows
private theorem box7225_3_gram19_run0_eq : (box7225_3_gram17_right.bind (run row7225Orientation.signs 16 0xb651b541b1a4ba71b451b450b5a7b1a454a3a183a853ba71b571403143214210)) = box7225_3_gram19_run0 := by decide +kernel

private theorem box7225_3_gram19_run : box7225_3_gram17_right.bind (run row7225Orientation.signs 16 0xb651b541b1a4ba71b451b450b5a7b1a454a3a183a853ba71b571403143214210) = box7225_3_gram19_run0 :=
  box7225_3_gram19_run0_eq

def box7225_3_gram19 : Tree 12 := .close 16 0xb651b541b1a4ba71b451b450b5a7b1a454a3a183a853ba71b571403143214210
private theorem box7225_3_gram19_checked : box7225_3_gram19.checkToFrom row7225Orientation.signs (fun _ => false) box7225_3_gram17_right = true :=
  Tree.checkToFrom_close_eq box7225_3_gram19_run (by decide +kernel)

def box7225_3_gram17 : Tree 12 := .split 44 0xb086b16554a1403165214321b870217042103210b5a7b086ba71b0717251403121704310b1657251425160314031652121704310b187a1548153615372514051a631b8a7b5a7b5867583a1837183518386735163a8538753 3 10 (-40017275737338) box7225_3_gram18 box7225_3_gram19
private theorem box7225_3_gram17_checked : box7225_3_gram17.checkToFrom row7225Orientation.signs (fun _ => false) box7225_3_gram16_left = true :=
  Tree.checkToFrom_split_eq box7225_3_gram17_run box7225_3_gram17_left_eq box7225_3_gram17_right_eq box7225_3_gram18_checked box7225_3_gram19_checked

private def box7225_3_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_3_gram16_right.bind (run row7225Orientation.signs 4 0x6521a1835183a853))).map Grid.toRows)
private def box7225_3_gram20_run0 : Option (Grid 12) := box7225_3_gram20_run0Rows.map Grid.ofRows
private theorem box7225_3_gram20_run0_eq : (box7225_3_gram16_right.bind (run row7225Orientation.signs 4 0x6521a1835183a853)) = box7225_3_gram20_run0 := by decide +kernel

private theorem box7225_3_gram20_run : box7225_3_gram16_right.bind (run row7225Orientation.signs 4 0x6521a1835183a853) = box7225_3_gram20_run0 :=
  box7225_3_gram20_run0_eq

private def box7225_3_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_3_gram20_run0 0 0 3 10 (-40017275737338) false).map Grid.toRows)
private def box7225_3_gram20_left : Option (Grid 12) := box7225_3_gram20_leftRows.map Grid.ofRows
private theorem box7225_3_gram20_left_eq : splitChild? row7225Orientation.signs box7225_3_gram20_run0 0 0 3 10 (-40017275737338) false = box7225_3_gram20_left := by decide +kernel

private def box7225_3_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_3_gram20_run0 0 0 3 10 (-40017275737338) true).map Grid.toRows)
private def box7225_3_gram20_right : Option (Grid 12) := box7225_3_gram20_rightRows.map Grid.ofRows
private theorem box7225_3_gram20_right_eq : splitChild? row7225Orientation.signs box7225_3_gram20_run0 0 0 3 10 (-40017275737338) true = box7225_3_gram20_right := by decide +kernel

private def box7225_3_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_3_gram20_left.bind (run row7225Orientation.signs 11 0x3210218632a5a285a865826586a365a3a673a653a631))).map Grid.toRows)
private def box7225_3_gram21_run0 : Option (Grid 12) := box7225_3_gram21_run0Rows.map Grid.ofRows
private theorem box7225_3_gram21_run0_eq : (box7225_3_gram20_left.bind (run row7225Orientation.signs 11 0x3210218632a5a285a865826586a365a3a673a653a631)) = box7225_3_gram21_run0 := by decide +kernel

private theorem box7225_3_gram21_run : box7225_3_gram20_left.bind (run row7225Orientation.signs 11 0x3210218632a5a285a865826586a365a3a673a653a631) = box7225_3_gram21_run0 :=
  box7225_3_gram21_run0_eq

def box7225_3_gram21 : Tree 12 := .close 11 0x3210218632a5a285a865826586a365a3a673a653a631
private theorem box7225_3_gram21_checked : box7225_3_gram21.checkToFrom row7225Orientation.signs (fun _ => false) box7225_3_gram20_left = true :=
  Tree.checkToFrom_close_eq box7225_3_gram21_run (by decide +kernel)

private def box7225_3_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_3_gram20_right.bind (run row7225Orientation.signs 2 0x75a3a673))).map Grid.toRows)
private def box7225_3_gram22_run0 : Option (Grid 12) := box7225_3_gram22_run0Rows.map Grid.ofRows
private theorem box7225_3_gram22_run0_eq : (box7225_3_gram20_right.bind (run row7225Orientation.signs 2 0x75a3a673)) = box7225_3_gram22_run0 := by decide +kernel

private theorem box7225_3_gram22_run : box7225_3_gram20_right.bind (run row7225Orientation.signs 2 0x75a3a673) = box7225_3_gram22_run0 :=
  box7225_3_gram22_run0_eq

private def box7225_3_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_3_gram22_run0 0 0 0 5 (114197683590729) false).map Grid.toRows)
private def box7225_3_gram22_left : Option (Grid 12) := box7225_3_gram22_leftRows.map Grid.ofRows
private theorem box7225_3_gram22_left_eq : splitChild? row7225Orientation.signs box7225_3_gram22_run0 0 0 0 5 (114197683590729) false = box7225_3_gram22_left := by decide +kernel

private def box7225_3_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_3_gram22_run0 0 0 0 5 (114197683590729) true).map Grid.toRows)
private def box7225_3_gram22_right : Option (Grid 12) := box7225_3_gram22_rightRows.map Grid.ofRows
private theorem box7225_3_gram22_right_eq : splitChild? row7225Orientation.signs box7225_3_gram22_run0 0 0 0 5 (114197683590729) true = box7225_3_gram22_right := by decide +kernel

private def box7225_3_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_3_gram22_left.bind (run row7225Orientation.signs 32 0x41a664b5b465a165a154b5a354a35183a653b4536453615354a16481438184316431432142a0b58065805380b87021508730813061305130a6b7ba86b5865186b0865086b365a2658065a154a1836083a0637063a853a65376536053b062438142514051843165805380b870517086508130b586b286b08680656083b573b07375637063605365808650b376765360536580608565215170))).map Grid.toRows)
private def box7225_3_gram23_run0 : Option (Grid 12) := box7225_3_gram23_run0Rows.map Grid.ofRows
private theorem box7225_3_gram23_run0_eq : (box7225_3_gram22_left.bind (run row7225Orientation.signs 32 0x41a664b5b465a165a154b5a354a35183a653b4536453615354a16481438184316431432142a0b58065805380b87021508730813061305130a6b7ba86b5865186b0865086b365a2658065a154a1836083a0637063a853a65376536053b062438142514051843165805380b870517086508130b586b286b08680656083b573b07375637063605365808650b376765360536580608565215170)) = box7225_3_gram23_run0 := by decide +kernel

private def box7225_3_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_3_gram23_run0.bind (run row7225Orientation.signs 32 0x41a664b5b465a165a154b5a354a35183a653b4536453615354a16481438184316431432142a0b58065805380b87021508730813061305130a6b7ba86b5865186b0865086b365a2658065a154a1836083a0637063a853a653))).map Grid.toRows)
private def box7225_3_gram23_run32 : Option (Grid 12) := box7225_3_gram23_run32Rows.map Grid.ofRows
private theorem box7225_3_gram23_run32_eq : (box7225_3_gram23_run0.bind (run row7225Orientation.signs 32 0x41a664b5b465a165a154b5a354a35183a653b4536453615354a16481438184316431432142a0b58065805380b87021508730813061305130a6b7ba86b5865186b0865086b365a2658065a154a1836083a0637063a853a653)) = box7225_3_gram23_run32 := by decide +kernel

private def box7225_3_gram23_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_3_gram23_run32.bind (run row7225Orientation.signs 12 0x41a664b5b465a165a154b5a354a35183a653b45364536153))).map Grid.toRows)
private def box7225_3_gram23_run64 : Option (Grid 12) := box7225_3_gram23_run64Rows.map Grid.ofRows
private theorem box7225_3_gram23_run64_eq : (box7225_3_gram23_run32.bind (run row7225Orientation.signs 12 0x41a664b5b465a165a154b5a354a35183a653b45364536153)) = box7225_3_gram23_run64 := by decide +kernel

private theorem box7225_3_gram23_run : box7225_3_gram22_left.bind (run row7225Orientation.signs 76 0x41a664b5b465a165a154b5a354a35183a653b4536453615354a16481438184316431432142a0b58065805380b87021508730813061305130a6b7ba86b5865186b0865086b365a2658065a154a1836083a0637063a853a65376536053b062438142514051843165805380b870517086508130b586b286b08680656083b573b07375637063605365808650b376765360536580608565215170) = box7225_3_gram23_run64 :=
  run_from_eq row7225Orientation.signs 32 44 0x41a664b5b465a165a154b5a354a35183a653b4536453615354a16481438184316431432142a0b58065805380b87021508730813061305130a6b7ba86b5865186b0865086b365a2658065a154a1836083a0637063a853a65376536053b062438142514051843165805380b870517086508130b586b286b08680656083b573b07375637063605365808650b376765360536580608565215170 box7225_3_gram23_run0_eq (run_from_eq row7225Orientation.signs 32 12 0x41a664b5b465a165a154b5a354a35183a653b4536453615354a16481438184316431432142a0b58065805380b87021508730813061305130a6b7ba86b5865186b0865086b365a2658065a154a1836083a0637063a853a653 box7225_3_gram23_run32_eq (box7225_3_gram23_run64_eq))

def box7225_3_gram23 : Tree 12 := .close 76 0x41a664b5b465a165a154b5a354a35183a653b4536453615354a16481438184316431432142a0b58065805380b87021508730813061305130a6b7ba86b5865186b0865086b365a2658065a154a1836083a0637063a853a65376536053b062438142514051843165805380b870517086508130b586b286b08680656083b573b07375637063605365808650b376765360536580608565215170
private theorem box7225_3_gram23_checked : box7225_3_gram23.checkToFrom row7225Orientation.signs (fun _ => false) box7225_3_gram22_left = true :=
  Tree.checkToFrom_close_eq box7225_3_gram23_run (by decide +kernel)

private def box7225_3_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_3_gram22_right.bind (run row7225Orientation.signs 8 0x32102170a250a0637063a65360527251))).map Grid.toRows)
private def box7225_3_gram24_run0 : Option (Grid 12) := box7225_3_gram24_run0Rows.map Grid.ofRows
private theorem box7225_3_gram24_run0_eq : (box7225_3_gram22_right.bind (run row7225Orientation.signs 8 0x32102170a250a0637063a65360527251)) = box7225_3_gram24_run0 := by decide +kernel

private theorem box7225_3_gram24_run : box7225_3_gram22_right.bind (run row7225Orientation.signs 8 0x32102170a250a0637063a65360527251) = box7225_3_gram24_run0 :=
  box7225_3_gram24_run0_eq

private def box7225_3_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_3_gram24_run0 0 0 3 5 (-75714940659644) false).map Grid.toRows)
private def box7225_3_gram24_left : Option (Grid 12) := box7225_3_gram24_leftRows.map Grid.ofRows
private theorem box7225_3_gram24_left_eq : splitChild? row7225Orientation.signs box7225_3_gram24_run0 0 0 3 5 (-75714940659644) false = box7225_3_gram24_left := by decide +kernel

private def box7225_3_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_3_gram24_run0 0 0 3 5 (-75714940659644) true).map Grid.toRows)
private def box7225_3_gram24_right : Option (Grid 12) := box7225_3_gram24_rightRows.map Grid.ofRows
private theorem box7225_3_gram24_right_eq : splitChild? row7225Orientation.signs box7225_3_gram24_run0 0 0 3 5 (-75714940659644) true = box7225_3_gram24_right := by decide +kernel

private def box7225_3_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_3_gram24_left.bind (run row7225Orientation.signs 32 0xb15454a3b571b4514351b570b450b086b165b1a4a15454a3432154a042a0b87021703210ba86b586b086a285826572514251405140316521b870217087304310b18775635163a063a653865381536153b0627251405165216130b28682a3a183718351835163a85387538653a2536053))).map Grid.toRows)
private def box7225_3_gram25_run0 : Option (Grid 12) := box7225_3_gram25_run0Rows.map Grid.ofRows
private theorem box7225_3_gram25_run0_eq : (box7225_3_gram24_left.bind (run row7225Orientation.signs 32 0xb15454a3b571b4514351b570b450b086b165b1a4a15454a3432154a042a0b87021703210ba86b586b086a285826572514251405140316521b870217087304310b18775635163a063a653865381536153b0627251405165216130b28682a3a183718351835163a85387538653a2536053)) = box7225_3_gram25_run0 := by decide +kernel

private def box7225_3_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_3_gram25_run0.bind (run row7225Orientation.signs 24 0xb15454a3b571b4514351b570b450b086b165b1a4a15454a3432154a042a0b87021703210ba86b586b086a28582657251))).map Grid.toRows)
private def box7225_3_gram25_run32 : Option (Grid 12) := box7225_3_gram25_run32Rows.map Grid.ofRows
private theorem box7225_3_gram25_run32_eq : (box7225_3_gram25_run0.bind (run row7225Orientation.signs 24 0xb15454a3b571b4514351b570b450b086b165b1a4a15454a3432154a042a0b87021703210ba86b586b086a28582657251)) = box7225_3_gram25_run32 := by decide +kernel

private theorem box7225_3_gram25_run : box7225_3_gram24_left.bind (run row7225Orientation.signs 56 0xb15454a3b571b4514351b570b450b086b165b1a4a15454a3432154a042a0b87021703210ba86b586b086a285826572514251405140316521b870217087304310b18775635163a063a653865381536153b0627251405165216130b28682a3a183718351835163a85387538653a2536053) = box7225_3_gram25_run32 :=
  run_from_eq row7225Orientation.signs 32 24 0xb15454a3b571b4514351b570b450b086b165b1a4a15454a3432154a042a0b87021703210ba86b586b086a285826572514251405140316521b870217087304310b18775635163a063a653865381536153b0627251405165216130b28682a3a183718351835163a85387538653a2536053 box7225_3_gram25_run0_eq (box7225_3_gram25_run32_eq)

def box7225_3_gram25 : Tree 12 := .close 56 0xb15454a3b571b4514351b570b450b086b165b1a4a15454a3432154a042a0b87021703210ba86b586b086a285826572514251405140316521b870217087304310b18775635163a063a653865381536153b0627251405165216130b28682a3a183718351835163a85387538653a2536053
private theorem box7225_3_gram25_checked : box7225_3_gram25.checkToFrom row7225Orientation.signs (fun _ => false) box7225_3_gram24_left = true :=
  Tree.checkToFrom_close_eq box7225_3_gram25_run (by decide +kernel)

private def box7225_3_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_3_gram24_right.bind (run row7225Orientation.signs 32 0xa6b7b365b5a3ba737563a6537653a25360323210b3658265b5a32170ba86b365b1527251405140316521517021704310b586b37671838753a6538653765372613261725140516521517021707250b8a787a375a351837563a8536153))).map Grid.toRows)
private def box7225_3_gram26_run0 : Option (Grid 12) := box7225_3_gram26_run0Rows.map Grid.ofRows
private theorem box7225_3_gram26_run0_eq : (box7225_3_gram24_right.bind (run row7225Orientation.signs 32 0xa6b7b365b5a3ba737563a6537653a25360323210b3658265b5a32170ba86b365b1527251405140316521517021704310b586b37671838753a6538653765372613261725140516521517021707250b8a787a375a351837563a8536153)) = box7225_3_gram26_run0 := by decide +kernel

private def box7225_3_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_3_gram26_run0.bind (run row7225Orientation.signs 14 0xa6b7b365b5a3ba737563a6537653a25360323210b3658265b5a32170))).map Grid.toRows)
private def box7225_3_gram26_run32 : Option (Grid 12) := box7225_3_gram26_run32Rows.map Grid.ofRows
private theorem box7225_3_gram26_run32_eq : (box7225_3_gram26_run0.bind (run row7225Orientation.signs 14 0xa6b7b365b5a3ba737563a6537653a25360323210b3658265b5a32170)) = box7225_3_gram26_run32 := by decide +kernel

private theorem box7225_3_gram26_run : box7225_3_gram24_right.bind (run row7225Orientation.signs 46 0xa6b7b365b5a3ba737563a6537653a25360323210b3658265b5a32170ba86b365b1527251405140316521517021704310b586b37671838753a6538653765372613261725140516521517021707250b8a787a375a351837563a8536153) = box7225_3_gram26_run32 :=
  run_from_eq row7225Orientation.signs 32 14 0xa6b7b365b5a3ba737563a6537653a25360323210b3658265b5a32170ba86b365b1527251405140316521517021704310b586b37671838753a6538653765372613261725140516521517021707250b8a787a375a351837563a8536153 box7225_3_gram26_run0_eq (box7225_3_gram26_run32_eq)

private def box7225_3_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_3_gram26_run32 0 0 3 10 (-28422770446990) false).map Grid.toRows)
private def box7225_3_gram26_left : Option (Grid 12) := box7225_3_gram26_leftRows.map Grid.ofRows
private theorem box7225_3_gram26_left_eq : splitChild? row7225Orientation.signs box7225_3_gram26_run32 0 0 3 10 (-28422770446990) false = box7225_3_gram26_left := by decide +kernel

private def box7225_3_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_3_gram26_run32 0 0 3 10 (-28422770446990) true).map Grid.toRows)
private def box7225_3_gram26_right : Option (Grid 12) := box7225_3_gram26_rightRows.map Grid.ofRows
private theorem box7225_3_gram26_right_eq : splitChild? row7225Orientation.signs box7225_3_gram26_run32 0 0 3 10 (-28422770446990) true = box7225_3_gram26_right := by decide +kernel

private def box7225_3_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_3_gram26_left.bind (run row7225Orientation.signs 3 0x216565a3a673))).map Grid.toRows)
private def box7225_3_gram27_run0 : Option (Grid 12) := box7225_3_gram27_run0Rows.map Grid.ofRows
private theorem box7225_3_gram27_run0_eq : (box7225_3_gram26_left.bind (run row7225Orientation.signs 3 0x216565a3a673)) = box7225_3_gram27_run0 := by decide +kernel

private theorem box7225_3_gram27_run : box7225_3_gram26_left.bind (run row7225Orientation.signs 3 0x216565a3a673) = box7225_3_gram27_run0 :=
  box7225_3_gram27_run0_eq

def box7225_3_gram27 : Tree 12 := .close 3 0x216565a3a673
private theorem box7225_3_gram27_checked : box7225_3_gram27.checkToFrom row7225Orientation.signs (fun _ => false) box7225_3_gram26_left = true :=
  Tree.checkToFrom_close_eq box7225_3_gram27_run (by decide +kernel)

private def box7225_3_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_3_gram26_right.bind (run row7225Orientation.signs 26 0xb1a4b154a154b5a354a3a183b453432154a042a051704310b5a7b3a742a5a285b365b165b5a375a340a3ba73a063a85340314310))).map Grid.toRows)
private def box7225_3_gram28_run0 : Option (Grid 12) := box7225_3_gram28_run0Rows.map Grid.ofRows
private theorem box7225_3_gram28_run0_eq : (box7225_3_gram26_right.bind (run row7225Orientation.signs 26 0xb1a4b154a154b5a354a3a183b453432154a042a051704310b5a7b3a742a5a285b365b165b5a375a340a3ba73a063a85340314310)) = box7225_3_gram28_run0 := by decide +kernel

private theorem box7225_3_gram28_run : box7225_3_gram26_right.bind (run row7225Orientation.signs 26 0xb1a4b154a154b5a354a3a183b453432154a042a051704310b5a7b3a742a5a285b365b165b5a375a340a3ba73a063a85340314310) = box7225_3_gram28_run0 :=
  box7225_3_gram28_run0_eq

def box7225_3_gram28 : Tree 12 := .close 26 0xb1a4b154a154b5a354a3a183b453432154a042a051704310b5a7b3a742a5a285b365b165b5a375a340a3ba73a063a85340314310
private theorem box7225_3_gram28_checked : box7225_3_gram28.checkToFrom row7225Orientation.signs (fun _ => false) box7225_3_gram26_right = true :=
  Tree.checkToFrom_close_eq box7225_3_gram28_run (by decide +kernel)

def box7225_3_gram26 : Tree 12 := .split 46 0xa6b7b365b5a3ba737563a6537653a25360323210b3658265b5a32170ba86b365b1527251405140316521517021704310b586b37671838753a6538653765372613261725140516521517021707250b8a787a375a351837563a8536153 3 10 (-28422770446990) box7225_3_gram27 box7225_3_gram28
private theorem box7225_3_gram26_checked : box7225_3_gram26.checkToFrom row7225Orientation.signs (fun _ => false) box7225_3_gram24_right = true :=
  Tree.checkToFrom_split_eq box7225_3_gram26_run box7225_3_gram26_left_eq box7225_3_gram26_right_eq box7225_3_gram27_checked box7225_3_gram28_checked

def box7225_3_gram24 : Tree 12 := .split 8 0x32102170a250a0637063a65360527251 3 5 (-75714940659644) box7225_3_gram25 box7225_3_gram26
private theorem box7225_3_gram24_checked : box7225_3_gram24.checkToFrom row7225Orientation.signs (fun _ => false) box7225_3_gram22_right = true :=
  Tree.checkToFrom_split_eq box7225_3_gram24_run box7225_3_gram24_left_eq box7225_3_gram24_right_eq box7225_3_gram25_checked box7225_3_gram26_checked

def box7225_3_gram22 : Tree 12 := .split 2 0x75a3a673 0 5 (114197683590729) box7225_3_gram23 box7225_3_gram24
private theorem box7225_3_gram22_checked : box7225_3_gram22.checkToFrom row7225Orientation.signs (fun _ => false) box7225_3_gram20_right = true :=
  Tree.checkToFrom_split_eq box7225_3_gram22_run box7225_3_gram22_left_eq box7225_3_gram22_right_eq box7225_3_gram23_checked box7225_3_gram24_checked

def box7225_3_gram20 : Tree 12 := .split 4 0x6521a1835183a853 3 10 (-40017275737338) box7225_3_gram21 box7225_3_gram22
private theorem box7225_3_gram20_checked : box7225_3_gram20.checkToFrom row7225Orientation.signs (fun _ => false) box7225_3_gram16_right = true :=
  Tree.checkToFrom_split_eq box7225_3_gram20_run box7225_3_gram20_left_eq box7225_3_gram20_right_eq box7225_3_gram21_checked box7225_3_gram22_checked

def box7225_3_gram16 : Tree 12 := .split 0 0x0 3 5 (-87492275760244) box7225_3_gram17 box7225_3_gram20
private theorem box7225_3_gram16_checked : box7225_3_gram16.checkToFrom row7225Orientation.signs (fun _ => false) box7225_3_gram15_left = true :=
  Tree.checkToFrom_split_eq box7225_3_gram16_run box7225_3_gram16_left_eq box7225_3_gram16_right_eq box7225_3_gram17_checked box7225_3_gram20_checked

private def box7225_3_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_3_gram15_right.bind (run row7225Orientation.signs 32 0xa15454a3a362a15254b1a261a2514321b480b870b570b45021305410431042103210a6b7b5a7ba86b086b165a15451638063a853a653865342534051a63140316521b870b5704370536032605160216087307630753061306520b08670635063a1536053b062b152605265215120))).map Grid.toRows)
private def box7225_3_gram29_run0 : Option (Grid 12) := box7225_3_gram29_run0Rows.map Grid.ofRows
private theorem box7225_3_gram29_run0_eq : (box7225_3_gram15_right.bind (run row7225Orientation.signs 32 0xa15454a3a362a15254b1a261a2514321b480b870b570b45021305410431042103210a6b7b5a7ba86b086b165a15451638063a853a653865342534051a63140316521b870b5704370536032605160216087307630753061306520b08670635063a1536053b062b152605265215120)) = box7225_3_gram29_run0 := by decide +kernel

private def box7225_3_gram29_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_3_gram29_run0.bind (run row7225Orientation.signs 23 0xa15454a3a362a15254b1a261a2514321b480b870b570b45021305410431042103210a6b7b5a7ba86b086b165a154))).map Grid.toRows)
private def box7225_3_gram29_run32 : Option (Grid 12) := box7225_3_gram29_run32Rows.map Grid.ofRows
private theorem box7225_3_gram29_run32_eq : (box7225_3_gram29_run0.bind (run row7225Orientation.signs 23 0xa15454a3a362a15254b1a261a2514321b480b870b570b45021305410431042103210a6b7b5a7ba86b086b165a154)) = box7225_3_gram29_run32 := by decide +kernel

private theorem box7225_3_gram29_run : box7225_3_gram15_right.bind (run row7225Orientation.signs 55 0xa15454a3a362a15254b1a261a2514321b480b870b570b45021305410431042103210a6b7b5a7ba86b086b165a15451638063a853a653865342534051a63140316521b870b5704370536032605160216087307630753061306520b08670635063a1536053b062b152605265215120) = box7225_3_gram29_run32 :=
  run_from_eq row7225Orientation.signs 32 23 0xa15454a3a362a15254b1a261a2514321b480b870b570b45021305410431042103210a6b7b5a7ba86b086b165a15451638063a853a653865342534051a63140316521b870b5704370536032605160216087307630753061306520b08670635063a1536053b062b152605265215120 box7225_3_gram29_run0_eq (box7225_3_gram29_run32_eq)

def box7225_3_gram29 : Tree 12 := .close 55 0xa15454a3a362a15254b1a261a2514321b480b870b570b45021305410431042103210a6b7b5a7ba86b086b165a15451638063a853a653865342534051a63140316521b870b5704370536032605160216087307630753061306520b08670635063a1536053b062b152605265215120
private theorem box7225_3_gram29_checked : box7225_3_gram29.checkToFrom row7225Orientation.signs (fun _ => false) box7225_3_gram15_right = true :=
  Tree.checkToFrom_close_eq box7225_3_gram29_run (by decide +kernel)

def box7225_3_gram15 : Tree 12 := .split 1 0xa073 0 5 (133671567277547) box7225_3_gram16 box7225_3_gram29
private theorem box7225_3_gram15_checked : box7225_3_gram15.checkToFrom row7225Orientation.signs (fun _ => false) box7225_3_gram13_right = true :=
  Tree.checkToFrom_split_eq box7225_3_gram15_run box7225_3_gram15_left_eq box7225_3_gram15_right_eq box7225_3_gram16_checked box7225_3_gram29_checked

def box7225_3_gram13 : Tree 12 := .split 2 0x65215163 3 10 (-63206286318034) box7225_3_gram14 box7225_3_gram15
private theorem box7225_3_gram13_checked : box7225_3_gram13.checkToFrom row7225Orientation.signs (fun _ => false) box7225_3_gram12_left = true :=
  Tree.checkToFrom_split_eq box7225_3_gram13_run box7225_3_gram13_left_eq box7225_3_gram13_right_eq box7225_3_gram14_checked box7225_3_gram15_checked

private theorem box7225_3_gram30_run : box7225_3_gram12_right.bind (run row7225Orientation.signs 0 0x0) = box7225_3_gram12_right :=
  run_from_zero row7225Orientation.signs 0 box7225_3_gram12_right

private def box7225_3_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_3_gram12_right 0 0 3 10 (-63206286318034) false).map Grid.toRows)
private def box7225_3_gram30_left : Option (Grid 12) := box7225_3_gram30_leftRows.map Grid.ofRows
private theorem box7225_3_gram30_left_eq : splitChild? row7225Orientation.signs box7225_3_gram12_right 0 0 3 10 (-63206286318034) false = box7225_3_gram30_left := by decide +kernel

private def box7225_3_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_3_gram12_right 0 0 3 10 (-63206286318034) true).map Grid.toRows)
private def box7225_3_gram30_right : Option (Grid 12) := box7225_3_gram30_rightRows.map Grid.ofRows
private theorem box7225_3_gram30_right_eq : splitChild? row7225Orientation.signs box7225_3_gram12_right 0 0 3 10 (-63206286318034) true = box7225_3_gram30_right := by decide +kernel

private def box7225_3_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_3_gram30_left.bind (run row7225Orientation.signs 4 0x70527251517075a3))).map Grid.toRows)
private def box7225_3_gram31_run0 : Option (Grid 12) := box7225_3_gram31_run0Rows.map Grid.ofRows
private theorem box7225_3_gram31_run0_eq : (box7225_3_gram30_left.bind (run row7225Orientation.signs 4 0x70527251517075a3)) = box7225_3_gram31_run0 := by decide +kernel

private theorem box7225_3_gram31_run : box7225_3_gram30_left.bind (run row7225Orientation.signs 4 0x70527251517075a3) = box7225_3_gram31_run0 :=
  box7225_3_gram31_run0_eq

def box7225_3_gram31 : Tree 12 := .close 4 0x70527251517075a3
private theorem box7225_3_gram31_checked : box7225_3_gram31.checkToFrom row7225Orientation.signs (fun _ => false) box7225_3_gram30_left = true :=
  Tree.checkToFrom_close_eq box7225_3_gram31_run (by decide +kernel)

private def box7225_3_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_3_gram30_right.bind (run row7225Orientation.signs 1 0xa073))).map Grid.toRows)
private def box7225_3_gram32_run0 : Option (Grid 12) := box7225_3_gram32_run0Rows.map Grid.ofRows
private theorem box7225_3_gram32_run0_eq : (box7225_3_gram30_right.bind (run row7225Orientation.signs 1 0xa073)) = box7225_3_gram32_run0 := by decide +kernel

private theorem box7225_3_gram32_run : box7225_3_gram30_right.bind (run row7225Orientation.signs 1 0xa073) = box7225_3_gram32_run0 :=
  box7225_3_gram32_run0_eq

private def box7225_3_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_3_gram32_run0 0 0 0 5 (133671567277547) false).map Grid.toRows)
private def box7225_3_gram32_left : Option (Grid 12) := box7225_3_gram32_leftRows.map Grid.ofRows
private theorem box7225_3_gram32_left_eq : splitChild? row7225Orientation.signs box7225_3_gram32_run0 0 0 0 5 (133671567277547) false = box7225_3_gram32_left := by decide +kernel

private def box7225_3_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_3_gram32_run0 0 0 0 5 (133671567277547) true).map Grid.toRows)
private def box7225_3_gram32_right : Option (Grid 12) := box7225_3_gram32_rightRows.map Grid.ofRows
private theorem box7225_3_gram32_right_eq : splitChild? row7225Orientation.signs box7225_3_gram32_run0 0 0 0 5 (133671567277547) true = box7225_3_gram32_right := by decide +kernel

private theorem box7225_3_gram33_run : box7225_3_gram32_left.bind (run row7225Orientation.signs 0 0x0) = box7225_3_gram32_left :=
  run_from_zero row7225Orientation.signs 0 box7225_3_gram32_left

private def box7225_3_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_3_gram32_left 0 0 3 5 (-40382935357843) false).map Grid.toRows)
private def box7225_3_gram33_left : Option (Grid 12) := box7225_3_gram33_leftRows.map Grid.ofRows
private theorem box7225_3_gram33_left_eq : splitChild? row7225Orientation.signs box7225_3_gram32_left 0 0 3 5 (-40382935357843) false = box7225_3_gram33_left := by decide +kernel

private def box7225_3_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_3_gram32_left 0 0 3 5 (-40382935357843) true).map Grid.toRows)
private def box7225_3_gram33_right : Option (Grid 12) := box7225_3_gram33_rightRows.map Grid.ofRows
private theorem box7225_3_gram33_right_eq : splitChild? row7225Orientation.signs box7225_3_gram32_left 0 0 3 5 (-40382935357843) true = box7225_3_gram33_right := by decide +kernel

private def box7225_3_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_3_gram33_left.bind (run row7225Orientation.signs 32 0x51327251217032107251217051327251217032105132326172512170321072512170513232617251217032105132725121703210725121707251a68551326521517075a351835163a853))).map Grid.toRows)
private def box7225_3_gram34_run0 : Option (Grid 12) := box7225_3_gram34_run0Rows.map Grid.ofRows
private theorem box7225_3_gram34_run0_eq : (box7225_3_gram33_left.bind (run row7225Orientation.signs 32 0x51327251217032107251217051327251217032105132326172512170321072512170513232617251217032105132725121703210725121707251a68551326521517075a351835163a853)) = box7225_3_gram34_run0 := by decide +kernel

private def box7225_3_gram34_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_3_gram34_run0.bind (run row7225Orientation.signs 5 0x51327251217032107251))).map Grid.toRows)
private def box7225_3_gram34_run32 : Option (Grid 12) := box7225_3_gram34_run32Rows.map Grid.ofRows
private theorem box7225_3_gram34_run32_eq : (box7225_3_gram34_run0.bind (run row7225Orientation.signs 5 0x51327251217032107251)) = box7225_3_gram34_run32 := by decide +kernel

private theorem box7225_3_gram34_run : box7225_3_gram33_left.bind (run row7225Orientation.signs 37 0x51327251217032107251217051327251217032105132326172512170321072512170513232617251217032105132725121703210725121707251a68551326521517075a351835163a853) = box7225_3_gram34_run32 :=
  run_from_eq row7225Orientation.signs 32 5 0x51327251217032107251217051327251217032105132326172512170321072512170513232617251217032105132725121703210725121707251a68551326521517075a351835163a853 box7225_3_gram34_run0_eq (box7225_3_gram34_run32_eq)

private def box7225_3_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_3_gram34_run32 0 0 3 10 (-40017275737338) false).map Grid.toRows)
private def box7225_3_gram34_left : Option (Grid 12) := box7225_3_gram34_leftRows.map Grid.ofRows
private theorem box7225_3_gram34_left_eq : splitChild? row7225Orientation.signs box7225_3_gram34_run32 0 0 3 10 (-40017275737338) false = box7225_3_gram34_left := by decide +kernel

private def box7225_3_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_3_gram34_run32 0 0 3 10 (-40017275737338) true).map Grid.toRows)
private def box7225_3_gram34_right : Option (Grid 12) := box7225_3_gram34_rightRows.map Grid.ofRows
private theorem box7225_3_gram34_right_eq : splitChild? row7225Orientation.signs box7225_3_gram34_run32 0 0 3 10 (-40017275737338) true = box7225_3_gram34_right := by decide +kernel

private def box7225_3_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_3_gram34_left.bind (run row7225Orientation.signs 9 0x216565a3a673a65351323261652121703210))).map Grid.toRows)
private def box7225_3_gram35_run0 : Option (Grid 12) := box7225_3_gram35_run0Rows.map Grid.ofRows
private theorem box7225_3_gram35_run0_eq : (box7225_3_gram34_left.bind (run row7225Orientation.signs 9 0x216565a3a673a65351323261652121703210)) = box7225_3_gram35_run0 := by decide +kernel

private theorem box7225_3_gram35_run : box7225_3_gram34_left.bind (run row7225Orientation.signs 9 0x216565a3a673a65351323261652121703210) = box7225_3_gram35_run0 :=
  box7225_3_gram35_run0_eq

def box7225_3_gram35 : Tree 12 := .close 9 0x216565a3a673a65351323261652121703210
private theorem box7225_3_gram35_checked : box7225_3_gram35.checkToFrom row7225Orientation.signs (fun _ => false) box7225_3_gram34_left = true :=
  Tree.checkToFrom_close_eq box7225_3_gram35_run (by decide +kernel)

private def box7225_3_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_3_gram34_right.bind (run row7225Orientation.signs 32 0xa6b7b365b5a365212170b365b5a3ba73b573725165212170b365b5a3ba737653a2535132326172513210b365b5a3ba7365212170a285b365725165212170b573756351323210b376765372516521217082617251517075a3))).map Grid.toRows)
private def box7225_3_gram36_run0 : Option (Grid 12) := box7225_3_gram36_run0Rows.map Grid.ofRows
private theorem box7225_3_gram36_run0_eq : (box7225_3_gram34_right.bind (run row7225Orientation.signs 32 0xa6b7b365b5a365212170b365b5a3ba73b573725165212170b365b5a3ba737653a2535132326172513210b365b5a3ba7365212170a285b365725165212170b573756351323210b376765372516521217082617251517075a3)) = box7225_3_gram36_run0 := by decide +kernel

private def box7225_3_gram36_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_3_gram36_run0.bind (run row7225Orientation.signs 12 0xa6b7b365b5a365212170b365b5a3ba73b573725165212170))).map Grid.toRows)
private def box7225_3_gram36_run32 : Option (Grid 12) := box7225_3_gram36_run32Rows.map Grid.ofRows
private theorem box7225_3_gram36_run32_eq : (box7225_3_gram36_run0.bind (run row7225Orientation.signs 12 0xa6b7b365b5a365212170b365b5a3ba73b573725165212170)) = box7225_3_gram36_run32 := by decide +kernel

private theorem box7225_3_gram36_run : box7225_3_gram34_right.bind (run row7225Orientation.signs 44 0xa6b7b365b5a365212170b365b5a3ba73b573725165212170b365b5a3ba737653a2535132326172513210b365b5a3ba7365212170a285b365725165212170b573756351323210b376765372516521217082617251517075a3) = box7225_3_gram36_run32 :=
  run_from_eq row7225Orientation.signs 32 12 0xa6b7b365b5a365212170b365b5a3ba73b573725165212170b365b5a3ba737653a2535132326172513210b365b5a3ba7365212170a285b365725165212170b573756351323210b376765372516521217082617251517075a3 box7225_3_gram36_run0_eq (box7225_3_gram36_run32_eq)

private def box7225_3_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_3_gram36_run32 0 0 0 5 (114197683590729) false).map Grid.toRows)
private def box7225_3_gram36_left : Option (Grid 12) := box7225_3_gram36_leftRows.map Grid.ofRows
private theorem box7225_3_gram36_left_eq : splitChild? row7225Orientation.signs box7225_3_gram36_run32 0 0 0 5 (114197683590729) false = box7225_3_gram36_left := by decide +kernel

private def box7225_3_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_3_gram36_run32 0 0 0 5 (114197683590729) true).map Grid.toRows)
private def box7225_3_gram36_right : Option (Grid 12) := box7225_3_gram36_rightRows.map Grid.ofRows
private theorem box7225_3_gram36_right_eq : splitChild? row7225Orientation.signs box7225_3_gram36_run32 0 0 0 5 (114197683590729) true = box7225_3_gram36_right := by decide +kernel

private def box7225_3_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_3_gram36_left.bind (run row7225Orientation.signs 1 0x5130))).map Grid.toRows)
private def box7225_3_gram37_run0 : Option (Grid 12) := box7225_3_gram37_run0Rows.map Grid.ofRows
private theorem box7225_3_gram37_run0_eq : (box7225_3_gram36_left.bind (run row7225Orientation.signs 1 0x5130)) = box7225_3_gram37_run0 := by decide +kernel

private theorem box7225_3_gram37_run : box7225_3_gram36_left.bind (run row7225Orientation.signs 1 0x5130) = box7225_3_gram37_run0 :=
  box7225_3_gram37_run0_eq

def box7225_3_gram37 : Tree 12 := .close 1 0x5130
private theorem box7225_3_gram37_checked : box7225_3_gram37.checkToFrom row7225Orientation.signs (fun _ => false) box7225_3_gram36_left = true :=
  Tree.checkToFrom_close_eq box7225_3_gram37_run (by decide +kernel)

private def box7225_3_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_3_gram36_right.bind (run row7225Orientation.signs 32 0x54b354a3b5737563b543b37254a172616521432142a032502130532043103210b365b265a165a154b5a3b2a3ba73b5737563a263a063a6537653a253615321536053a05260525132425132514051652151303210))).map Grid.toRows)
private def box7225_3_gram38_run0 : Option (Grid 12) := box7225_3_gram38_run0Rows.map Grid.ofRows
private theorem box7225_3_gram38_run0_eq : (box7225_3_gram36_right.bind (run row7225Orientation.signs 32 0x54b354a3b5737563b543b37254a172616521432142a032502130532043103210b365b265a165a154b5a3b2a3ba73b5737563a263a063a6537653a253615321536053a05260525132425132514051652151303210)) = box7225_3_gram38_run0 := by decide +kernel

private def box7225_3_gram38_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_3_gram38_run0.bind (run row7225Orientation.signs 10 0x54b354a3b5737563b543b37254a1726165214321))).map Grid.toRows)
private def box7225_3_gram38_run32 : Option (Grid 12) := box7225_3_gram38_run32Rows.map Grid.ofRows
private theorem box7225_3_gram38_run32_eq : (box7225_3_gram38_run0.bind (run row7225Orientation.signs 10 0x54b354a3b5737563b543b37254a1726165214321)) = box7225_3_gram38_run32 := by decide +kernel

private theorem box7225_3_gram38_run : box7225_3_gram36_right.bind (run row7225Orientation.signs 42 0x54b354a3b5737563b543b37254a172616521432142a032502130532043103210b365b265a165a154b5a3b2a3ba73b5737563a263a063a6537653a253615321536053a05260525132425132514051652151303210) = box7225_3_gram38_run32 :=
  run_from_eq row7225Orientation.signs 32 10 0x54b354a3b5737563b543b37254a172616521432142a032502130532043103210b365b265a165a154b5a3b2a3ba73b5737563a263a063a6537653a253615321536053a05260525132425132514051652151303210 box7225_3_gram38_run0_eq (box7225_3_gram38_run32_eq)

def box7225_3_gram38 : Tree 12 := .close 42 0x54b354a3b5737563b543b37254a172616521432142a032502130532043103210b365b265a165a154b5a3b2a3ba73b5737563a263a063a6537653a253615321536053a05260525132425132514051652151303210
private theorem box7225_3_gram38_checked : box7225_3_gram38.checkToFrom row7225Orientation.signs (fun _ => false) box7225_3_gram36_right = true :=
  Tree.checkToFrom_close_eq box7225_3_gram38_run (by decide +kernel)

def box7225_3_gram36 : Tree 12 := .split 44 0xa6b7b365b5a365212170b365b5a3ba73b573725165212170b365b5a3ba737653a2535132326172513210b365b5a3ba7365212170a285b365725165212170b573756351323210b376765372516521217082617251517075a3 0 5 (114197683590729) box7225_3_gram37 box7225_3_gram38
private theorem box7225_3_gram36_checked : box7225_3_gram36.checkToFrom row7225Orientation.signs (fun _ => false) box7225_3_gram34_right = true :=
  Tree.checkToFrom_split_eq box7225_3_gram36_run box7225_3_gram36_left_eq box7225_3_gram36_right_eq box7225_3_gram37_checked box7225_3_gram38_checked

def box7225_3_gram34 : Tree 12 := .split 37 0x51327251217032107251217051327251217032105132326172512170321072512170513232617251217032105132725121703210725121707251a68551326521517075a351835163a853 3 10 (-40017275737338) box7225_3_gram35 box7225_3_gram36
private theorem box7225_3_gram34_checked : box7225_3_gram34.checkToFrom row7225Orientation.signs (fun _ => false) box7225_3_gram33_left = true :=
  Tree.checkToFrom_split_eq box7225_3_gram34_run box7225_3_gram34_left_eq box7225_3_gram34_right_eq box7225_3_gram35_checked box7225_3_gram36_checked

private def box7225_3_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_3_gram33_right.bind (run row7225Orientation.signs 4 0x5032325151305183))).map Grid.toRows)
private def box7225_3_gram39_run0 : Option (Grid 12) := box7225_3_gram39_run0Rows.map Grid.ofRows
private theorem box7225_3_gram39_run0_eq : (box7225_3_gram33_right.bind (run row7225Orientation.signs 4 0x5032325151305183)) = box7225_3_gram39_run0 := by decide +kernel

private theorem box7225_3_gram39_run : box7225_3_gram33_right.bind (run row7225Orientation.signs 4 0x5032325151305183) = box7225_3_gram39_run0 :=
  box7225_3_gram39_run0_eq

def box7225_3_gram39 : Tree 12 := .close 4 0x5032325151305183
private theorem box7225_3_gram39_checked : box7225_3_gram39.checkToFrom row7225Orientation.signs (fun _ => false) box7225_3_gram33_right = true :=
  Tree.checkToFrom_close_eq box7225_3_gram39_run (by decide +kernel)

def box7225_3_gram33 : Tree 12 := .split 0 0x0 3 5 (-40382935357843) box7225_3_gram34 box7225_3_gram39
private theorem box7225_3_gram33_checked : box7225_3_gram33.checkToFrom row7225Orientation.signs (fun _ => false) box7225_3_gram32_left = true :=
  Tree.checkToFrom_split_eq box7225_3_gram33_run box7225_3_gram33_left_eq box7225_3_gram33_right_eq box7225_3_gram34_checked box7225_3_gram39_checked

private def box7225_3_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_3_gram32_right.bind (run row7225Orientation.signs 32 0xb541b570b450b198b5a775a654a651a6ba76b165b06591a476b3b5a3b073a1638163a6535362645254a142a140a1652142a051606130213064b996b8a6b776a5a285a865b365a365a165a065b5a375a3a18375638163a063ba53a853a653a253536250626032967165219780b87032605160873061303210a6b7b0869176a285b3658265b5a390737063ba53a85353625062603221303210b586b365826165219780b380b870b5702130321096b8b187b0867680b8702170326051608730613080637063b062605275215120))).map Grid.toRows)
private def box7225_3_gram40_run0 : Option (Grid 12) := box7225_3_gram40_run0Rows.map Grid.ofRows
private theorem box7225_3_gram40_run0_eq : (box7225_3_gram32_right.bind (run row7225Orientation.signs 32 0xb541b570b450b198b5a775a654a651a6ba76b165b06591a476b3b5a3b073a1638163a6535362645254a142a140a1652142a051606130213064b996b8a6b776a5a285a865b365a365a165a065b5a375a3a18375638163a063ba53a853a653a253536250626032967165219780b87032605160873061303210a6b7b0869176a285b3658265b5a390737063ba53a85353625062603221303210b586b365826165219780b380b870b5702130321096b8b187b0867680b8702170326051608730613080637063b062605275215120)) = box7225_3_gram40_run0 := by decide +kernel

private def box7225_3_gram40_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_3_gram40_run0.bind (run row7225Orientation.signs 32 0xb541b570b450b198b5a775a654a651a6ba76b165b06591a476b3b5a3b073a1638163a6535362645254a142a140a1652142a051606130213064b996b8a6b776a5a285a865b365a365a165a065b5a375a3a18375638163a063ba53a853a653a253536250626032967165219780b87032605160873061303210a6b7b0869176a285b3658265b5a390737063ba53))).map Grid.toRows)
private def box7225_3_gram40_run32 : Option (Grid 12) := box7225_3_gram40_run32Rows.map Grid.ofRows
private theorem box7225_3_gram40_run32_eq : (box7225_3_gram40_run0.bind (run row7225Orientation.signs 32 0xb541b570b450b198b5a775a654a651a6ba76b165b06591a476b3b5a3b073a1638163a6535362645254a142a140a1652142a051606130213064b996b8a6b776a5a285a865b365a365a165a065b5a375a3a18375638163a063ba53a853a653a253536250626032967165219780b87032605160873061303210a6b7b0869176a285b3658265b5a390737063ba53)) = box7225_3_gram40_run32 := by decide +kernel

private def box7225_3_gram40_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_3_gram40_run32.bind (run row7225Orientation.signs 32 0xb541b570b450b198b5a775a654a651a6ba76b165b06591a476b3b5a3b073a1638163a6535362645254a142a140a1652142a051606130213064b996b8a6b776a5a285a865b365a365a165a065))).map Grid.toRows)
private def box7225_3_gram40_run64 : Option (Grid 12) := box7225_3_gram40_run64Rows.map Grid.ofRows
private theorem box7225_3_gram40_run64_eq : (box7225_3_gram40_run32.bind (run row7225Orientation.signs 32 0xb541b570b450b198b5a775a654a651a6ba76b165b06591a476b3b5a3b073a1638163a6535362645254a142a140a1652142a051606130213064b996b8a6b776a5a285a865b365a365a165a065)) = box7225_3_gram40_run64 := by decide +kernel

private def box7225_3_gram40_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_3_gram40_run64.bind (run row7225Orientation.signs 6 0xb541b570b450b198b5a775a6))).map Grid.toRows)
private def box7225_3_gram40_run96 : Option (Grid 12) := box7225_3_gram40_run96Rows.map Grid.ofRows
private theorem box7225_3_gram40_run96_eq : (box7225_3_gram40_run64.bind (run row7225Orientation.signs 6 0xb541b570b450b198b5a775a6)) = box7225_3_gram40_run96 := by decide +kernel

private theorem box7225_3_gram40_run : box7225_3_gram32_right.bind (run row7225Orientation.signs 102 0xb541b570b450b198b5a775a654a651a6ba76b165b06591a476b3b5a3b073a1638163a6535362645254a142a140a1652142a051606130213064b996b8a6b776a5a285a865b365a365a165a065b5a375a3a18375638163a063ba53a853a653a253536250626032967165219780b87032605160873061303210a6b7b0869176a285b3658265b5a390737063ba53a85353625062603221303210b586b365826165219780b380b870b5702130321096b8b187b0867680b8702170326051608730613080637063b062605275215120) = box7225_3_gram40_run96 :=
  run_from_eq row7225Orientation.signs 32 70 0xb541b570b450b198b5a775a654a651a6ba76b165b06591a476b3b5a3b073a1638163a6535362645254a142a140a1652142a051606130213064b996b8a6b776a5a285a865b365a365a165a065b5a375a3a18375638163a063ba53a853a653a253536250626032967165219780b87032605160873061303210a6b7b0869176a285b3658265b5a390737063ba53a85353625062603221303210b586b365826165219780b380b870b5702130321096b8b187b0867680b8702170326051608730613080637063b062605275215120 box7225_3_gram40_run0_eq (run_from_eq row7225Orientation.signs 32 38 0xb541b570b450b198b5a775a654a651a6ba76b165b06591a476b3b5a3b073a1638163a6535362645254a142a140a1652142a051606130213064b996b8a6b776a5a285a865b365a365a165a065b5a375a3a18375638163a063ba53a853a653a253536250626032967165219780b87032605160873061303210a6b7b0869176a285b3658265b5a390737063ba53 box7225_3_gram40_run32_eq (run_from_eq row7225Orientation.signs 32 6 0xb541b570b450b198b5a775a654a651a6ba76b165b06591a476b3b5a3b073a1638163a6535362645254a142a140a1652142a051606130213064b996b8a6b776a5a285a865b365a365a165a065 box7225_3_gram40_run64_eq (box7225_3_gram40_run96_eq)))

def box7225_3_gram40 : Tree 12 := .close 102 0xb541b570b450b198b5a775a654a651a6ba76b165b06591a476b3b5a3b073a1638163a6535362645254a142a140a1652142a051606130213064b996b8a6b776a5a285a865b365a365a165a065b5a375a3a18375638163a063ba53a853a653a253536250626032967165219780b87032605160873061303210a6b7b0869176a285b3658265b5a390737063ba53a85353625062603221303210b586b365826165219780b380b870b5702130321096b8b187b0867680b8702170326051608730613080637063b062605275215120
private theorem box7225_3_gram40_checked : box7225_3_gram40.checkToFrom row7225Orientation.signs (fun _ => false) box7225_3_gram32_right = true :=
  Tree.checkToFrom_close_eq box7225_3_gram40_run (by decide +kernel)

def box7225_3_gram32 : Tree 12 := .split 1 0xa073 0 5 (133671567277547) box7225_3_gram33 box7225_3_gram40
private theorem box7225_3_gram32_checked : box7225_3_gram32.checkToFrom row7225Orientation.signs (fun _ => false) box7225_3_gram30_right = true :=
  Tree.checkToFrom_split_eq box7225_3_gram32_run box7225_3_gram32_left_eq box7225_3_gram32_right_eq box7225_3_gram33_checked box7225_3_gram40_checked

def box7225_3_gram30 : Tree 12 := .split 0 0x0 3 10 (-63206286318034) box7225_3_gram31 box7225_3_gram32
private theorem box7225_3_gram30_checked : box7225_3_gram30.checkToFrom row7225Orientation.signs (fun _ => false) box7225_3_gram12_right = true :=
  Tree.checkToFrom_split_eq box7225_3_gram30_run box7225_3_gram30_left_eq box7225_3_gram30_right_eq box7225_3_gram31_checked box7225_3_gram32_checked

def box7225_3_gram12 : Tree 12 := .split 3 0x518660525120 3 5 (-63937605559043) box7225_3_gram13 box7225_3_gram30
private theorem box7225_3_gram12_checked : box7225_3_gram12.checkToFrom row7225Orientation.signs (fun _ => false) box7225_3_gram4_right = true :=
  Tree.checkToFrom_split_eq box7225_3_gram12_run box7225_3_gram12_left_eq box7225_3_gram12_right_eq box7225_3_gram13_checked box7225_3_gram30_checked

def box7225_3_gram4 : Tree 12 := .split 0 0x0 0 5 (94723799903912) box7225_3_gram5 box7225_3_gram12
private theorem box7225_3_gram4_checked : box7225_3_gram4.checkToFrom row7225Orientation.signs (fun _ => false) box7225_3_gram2_right = true :=
  Tree.checkToFrom_split_eq box7225_3_gram4_run box7225_3_gram4_left_eq box7225_3_gram4_right_eq box7225_3_gram5_checked box7225_3_gram12_checked

def box7225_3_gram2 : Tree 12 := .split 18 0x21303210b286658282617261326121303210326121303210326121303210326121303210 3 10 (-109584307479425) box7225_3_gram3 box7225_3_gram4
private theorem box7225_3_gram2_checked : box7225_3_gram2.checkToFrom row7225Orientation.signs (fun _ => false) box7225_3_gram0_right = true :=
  Tree.checkToFrom_split_eq box7225_3_gram2_run box7225_3_gram2_left_eq box7225_3_gram2_right_eq box7225_3_gram3_checked box7225_3_gram4_checked

def box7225_3_gram0 : Tree 12 := .split 12 0x32612130321032612130506232612130b586403172303210 3 5 (-111046945961444) box7225_3_gram1 box7225_3_gram2
private theorem box7225_3_gram0_checked : box7225_3_gram0.checkToFrom row7225Orientation.signs (fun _ => false) box7225_3_start = true :=
  Tree.checkToFrom_split_eq box7225_3_gram0_run box7225_3_gram0_left_eq box7225_3_gram0_right_eq box7225_3_gram1_checked box7225_3_gram2_checked

def box7225_3 : CoherenceTree 12 := .box box7225_3_gram0

theorem box7225_3_checked : box7225_3.withAngles row7225Pattern row7225Orientation.signs row7225Cuts
    (fun _ _ => false) (204896190859312, 205265626766245) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row7225Pattern) (s := row7225Orientation.signs) (cuts := row7225Cuts)
    (finish := (fun _ _ => false)) (b := (204896190859312, 205265626766245)) (t := box7225_3_gram0)
    box7225_3_start_eq box7225_3_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
