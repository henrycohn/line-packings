module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box16.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box16.Bounds

/-! # Gram checks for row 12112 on coherence interval 16

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_16_gram578_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram432_right.bind (run row12112Orientation.signs 22 0x2130321072838231213032102130321092712130321061302130321072834253658281325132603282312130))).map Grid.toRows)
private def box12112_16_gram578_run0 : Option (Grid 12) := box12112_16_gram578_run0Rows.map Grid.ofRows
private theorem box12112_16_gram578_run0_eq : (box12112_16_gram432_right.bind (run row12112Orientation.signs 22 0x2130321072838231213032102130321092712130321061302130321072834253658281325132603282312130)) = box12112_16_gram578_run0 := by decide +kernel

private theorem box12112_16_gram578_run : box12112_16_gram432_right.bind (run row12112Orientation.signs 22 0x2130321072838231213032102130321092712130321061302130321072834253658281325132603282312130) = box12112_16_gram578_run0 :=
  box12112_16_gram578_run0_eq

private def box12112_16_gram578_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram578_run0 0 0 3 6 (63678530527681) false).map Grid.toRows)
private def box12112_16_gram578_left : Option (Grid 12) := box12112_16_gram578_leftRows.map Grid.ofRows
private theorem box12112_16_gram578_left_eq : splitChild? row12112Orientation.signs box12112_16_gram578_run0 0 0 3 6 (63678530527681) false = box12112_16_gram578_left := by decide +kernel

private def box12112_16_gram578_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram578_run0 0 0 3 6 (63678530527681) true).map Grid.toRows)
private def box12112_16_gram578_right : Option (Grid 12) := box12112_16_gram578_rightRows.map Grid.ofRows
private theorem box12112_16_gram578_right_eq : splitChild? row12112Orientation.signs box12112_16_gram578_run0 0 0 3 6 (63678530527681) true = box12112_16_gram578_right := by decide +kernel

private theorem box12112_16_gram579_run : box12112_16_gram578_left.bind (run row12112Orientation.signs 0 0x0) = box12112_16_gram578_left :=
  run_from_zero row12112Orientation.signs 0 box12112_16_gram578_left

private def box12112_16_gram579_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram578_left 0 0 3 6 (39803604224388) false).map Grid.toRows)
private def box12112_16_gram579_left : Option (Grid 12) := box12112_16_gram579_leftRows.map Grid.ofRows
private theorem box12112_16_gram579_left_eq : splitChild? row12112Orientation.signs box12112_16_gram578_left 0 0 3 6 (39803604224388) false = box12112_16_gram579_left := by decide +kernel

private def box12112_16_gram579_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram578_left 0 0 3 6 (39803604224388) true).map Grid.toRows)
private def box12112_16_gram579_right : Option (Grid 12) := box12112_16_gram579_rightRows.map Grid.ofRows
private theorem box12112_16_gram579_right_eq : splitChild? row12112Orientation.signs box12112_16_gram578_left 0 0 3 6 (39803604224388) true = box12112_16_gram579_right := by decide +kernel

private def box12112_16_gram580_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram579_left.bind (run row12112Orientation.signs 5 0x75215120506365326032))).map Grid.toRows)
private def box12112_16_gram580_run0 : Option (Grid 12) := box12112_16_gram580_run0Rows.map Grid.ofRows
private theorem box12112_16_gram580_run0_eq : (box12112_16_gram579_left.bind (run row12112Orientation.signs 5 0x75215120506365326032)) = box12112_16_gram580_run0 := by decide +kernel

private theorem box12112_16_gram580_run : box12112_16_gram579_left.bind (run row12112Orientation.signs 5 0x75215120506365326032) = box12112_16_gram580_run0 :=
  box12112_16_gram580_run0_eq

private def box12112_16_gram580_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram580_run0 0 0 2 8 (-133435227903209) false).map Grid.toRows)
private def box12112_16_gram580_left : Option (Grid 12) := box12112_16_gram580_leftRows.map Grid.ofRows
private theorem box12112_16_gram580_left_eq : splitChild? row12112Orientation.signs box12112_16_gram580_run0 0 0 2 8 (-133435227903209) false = box12112_16_gram580_left := by decide +kernel

private def box12112_16_gram580_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram580_run0 0 0 2 8 (-133435227903209) true).map Grid.toRows)
private def box12112_16_gram580_right : Option (Grid 12) := box12112_16_gram580_rightRows.map Grid.ofRows
private theorem box12112_16_gram580_right_eq : splitChild? row12112Orientation.signs box12112_16_gram580_run0 0 0 2 8 (-133435227903209) true = box12112_16_gram580_right := by decide +kernel

private def box12112_16_gram581_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram580_left.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_16_gram581_run0 : Option (Grid 12) := box12112_16_gram581_run0Rows.map Grid.ofRows
private theorem box12112_16_gram581_run0_eq : (box12112_16_gram580_left.bind (run row12112Orientation.signs 1 0x8032)) = box12112_16_gram581_run0 := by decide +kernel

private theorem box12112_16_gram581_run : box12112_16_gram580_left.bind (run row12112Orientation.signs 1 0x8032) = box12112_16_gram581_run0 :=
  box12112_16_gram581_run0_eq

def box12112_16_gram581 : Tree 12 := .close 1 0x8032
private theorem box12112_16_gram581_checked : box12112_16_gram581.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram580_left = true :=
  Tree.checkToFrom_close_eq box12112_16_gram581_run (by decide +kernel)

private def box12112_16_gram582_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram580_right.bind (run row12112Orientation.signs 1 0x7285))).map Grid.toRows)
private def box12112_16_gram582_run0 : Option (Grid 12) := box12112_16_gram582_run0Rows.map Grid.ofRows
private theorem box12112_16_gram582_run0_eq : (box12112_16_gram580_right.bind (run row12112Orientation.signs 1 0x7285)) = box12112_16_gram582_run0 := by decide +kernel

private theorem box12112_16_gram582_run : box12112_16_gram580_right.bind (run row12112Orientation.signs 1 0x7285) = box12112_16_gram582_run0 :=
  box12112_16_gram582_run0_eq

private def box12112_16_gram582_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram582_run0 0 0 2 3 (90555026844442) false).map Grid.toRows)
private def box12112_16_gram582_left : Option (Grid 12) := box12112_16_gram582_leftRows.map Grid.ofRows
private theorem box12112_16_gram582_left_eq : splitChild? row12112Orientation.signs box12112_16_gram582_run0 0 0 2 3 (90555026844442) false = box12112_16_gram582_left := by decide +kernel

private def box12112_16_gram582_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram582_run0 0 0 2 3 (90555026844442) true).map Grid.toRows)
private def box12112_16_gram582_right : Option (Grid 12) := box12112_16_gram582_rightRows.map Grid.ofRows
private theorem box12112_16_gram582_right_eq : splitChild? row12112Orientation.signs box12112_16_gram582_run0 0 0 2 3 (90555026844442) true = box12112_16_gram582_right := by decide +kernel

private def box12112_16_gram583_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram582_left.bind (run row12112Orientation.signs 14 0x61946430403143214391938292714210728391839362813261322130))).map Grid.toRows)
private def box12112_16_gram583_run0 : Option (Grid 12) := box12112_16_gram583_run0Rows.map Grid.ofRows
private theorem box12112_16_gram583_run0_eq : (box12112_16_gram582_left.bind (run row12112Orientation.signs 14 0x61946430403143214391938292714210728391839362813261322130)) = box12112_16_gram583_run0 := by decide +kernel

private theorem box12112_16_gram583_run : box12112_16_gram582_left.bind (run row12112Orientation.signs 14 0x61946430403143214391938292714210728391839362813261322130) = box12112_16_gram583_run0 :=
  box12112_16_gram583_run0_eq

def box12112_16_gram583 : Tree 12 := .close 14 0x61946430403143214391938292714210728391839362813261322130
private theorem box12112_16_gram583_checked : box12112_16_gram583.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram582_left = true :=
  Tree.checkToFrom_close_eq box12112_16_gram583_run (by decide +kernel)

private def box12112_16_gram584_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram582_right.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_16_gram584_run0 : Option (Grid 12) := box12112_16_gram584_run0Rows.map Grid.ofRows
private theorem box12112_16_gram584_run0_eq : (box12112_16_gram582_right.bind (run row12112Orientation.signs 1 0x8032)) = box12112_16_gram584_run0 := by decide +kernel

private theorem box12112_16_gram584_run : box12112_16_gram582_right.bind (run row12112Orientation.signs 1 0x8032) = box12112_16_gram584_run0 :=
  box12112_16_gram584_run0_eq

def box12112_16_gram584 : Tree 12 := .close 1 0x8032
private theorem box12112_16_gram584_checked : box12112_16_gram584.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram582_right = true :=
  Tree.checkToFrom_close_eq box12112_16_gram584_run (by decide +kernel)

def box12112_16_gram582 : Tree 12 := .split 1 0x7285 2 3 (90555026844442) box12112_16_gram583 box12112_16_gram584
private theorem box12112_16_gram582_checked : box12112_16_gram582.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram580_right = true :=
  Tree.checkToFrom_split_eq box12112_16_gram582_run box12112_16_gram582_left_eq box12112_16_gram582_right_eq box12112_16_gram583_checked box12112_16_gram584_checked

def box12112_16_gram580 : Tree 12 := .split 5 0x75215120506365326032 2 8 (-133435227903209) box12112_16_gram581 box12112_16_gram582
private theorem box12112_16_gram580_checked : box12112_16_gram580.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram579_left = true :=
  Tree.checkToFrom_split_eq box12112_16_gram580_run box12112_16_gram580_left_eq box12112_16_gram580_right_eq box12112_16_gram581_checked box12112_16_gram582_checked

private def box12112_16_gram585_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram579_right.bind (run row12112Orientation.signs 5 0x75215120506365326032))).map Grid.toRows)
private def box12112_16_gram585_run0 : Option (Grid 12) := box12112_16_gram585_run0Rows.map Grid.ofRows
private theorem box12112_16_gram585_run0_eq : (box12112_16_gram579_right.bind (run row12112Orientation.signs 5 0x75215120506365326032)) = box12112_16_gram585_run0 := by decide +kernel

private theorem box12112_16_gram585_run : box12112_16_gram579_right.bind (run row12112Orientation.signs 5 0x75215120506365326032) = box12112_16_gram585_run0 :=
  box12112_16_gram585_run0_eq

private def box12112_16_gram585_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram585_run0 0 0 2 8 (-133435227903209) false).map Grid.toRows)
private def box12112_16_gram585_left : Option (Grid 12) := box12112_16_gram585_leftRows.map Grid.ofRows
private theorem box12112_16_gram585_left_eq : splitChild? row12112Orientation.signs box12112_16_gram585_run0 0 0 2 8 (-133435227903209) false = box12112_16_gram585_left := by decide +kernel

private def box12112_16_gram585_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram585_run0 0 0 2 8 (-133435227903209) true).map Grid.toRows)
private def box12112_16_gram585_right : Option (Grid 12) := box12112_16_gram585_rightRows.map Grid.ofRows
private theorem box12112_16_gram585_right_eq : splitChild? row12112Orientation.signs box12112_16_gram585_run0 0 0 2 8 (-133435227903209) true = box12112_16_gram585_right := by decide +kernel

private def box12112_16_gram586_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram585_left.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_16_gram586_run0 : Option (Grid 12) := box12112_16_gram586_run0Rows.map Grid.ofRows
private theorem box12112_16_gram586_run0_eq : (box12112_16_gram585_left.bind (run row12112Orientation.signs 1 0x8032)) = box12112_16_gram586_run0 := by decide +kernel

private theorem box12112_16_gram586_run : box12112_16_gram585_left.bind (run row12112Orientation.signs 1 0x8032) = box12112_16_gram586_run0 :=
  box12112_16_gram586_run0_eq

def box12112_16_gram586 : Tree 12 := .close 1 0x8032
private theorem box12112_16_gram586_checked : box12112_16_gram586.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram585_left = true :=
  Tree.checkToFrom_close_eq box12112_16_gram586_run (by decide +kernel)

private def box12112_16_gram587_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram585_right.bind (run row12112Orientation.signs 1 0x7285))).map Grid.toRows)
private def box12112_16_gram587_run0 : Option (Grid 12) := box12112_16_gram587_run0Rows.map Grid.ofRows
private theorem box12112_16_gram587_run0_eq : (box12112_16_gram585_right.bind (run row12112Orientation.signs 1 0x7285)) = box12112_16_gram587_run0 := by decide +kernel

private theorem box12112_16_gram587_run : box12112_16_gram585_right.bind (run row12112Orientation.signs 1 0x7285) = box12112_16_gram587_run0 :=
  box12112_16_gram587_run0_eq

private def box12112_16_gram587_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram587_run0 0 0 2 3 (90555026844442) false).map Grid.toRows)
private def box12112_16_gram587_left : Option (Grid 12) := box12112_16_gram587_leftRows.map Grid.ofRows
private theorem box12112_16_gram587_left_eq : splitChild? row12112Orientation.signs box12112_16_gram587_run0 0 0 2 3 (90555026844442) false = box12112_16_gram587_left := by decide +kernel

private def box12112_16_gram587_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram587_run0 0 0 2 3 (90555026844442) true).map Grid.toRows)
private def box12112_16_gram587_right : Option (Grid 12) := box12112_16_gram587_rightRows.map Grid.ofRows
private theorem box12112_16_gram587_right_eq : splitChild? row12112Orientation.signs box12112_16_gram587_run0 0 0 2 3 (90555026844442) true = box12112_16_gram587_right := by decide +kernel

private def box12112_16_gram588_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram587_left.bind (run row12112Orientation.signs 20 0x60316321619464304031432142104391403191839362439192717283918393628132613260322130))).map Grid.toRows)
private def box12112_16_gram588_run0 : Option (Grid 12) := box12112_16_gram588_run0Rows.map Grid.ofRows
private theorem box12112_16_gram588_run0_eq : (box12112_16_gram587_left.bind (run row12112Orientation.signs 20 0x60316321619464304031432142104391403191839362439192717283918393628132613260322130)) = box12112_16_gram588_run0 := by decide +kernel

private theorem box12112_16_gram588_run : box12112_16_gram587_left.bind (run row12112Orientation.signs 20 0x60316321619464304031432142104391403191839362439192717283918393628132613260322130) = box12112_16_gram588_run0 :=
  box12112_16_gram588_run0_eq

def box12112_16_gram588 : Tree 12 := .close 20 0x60316321619464304031432142104391403191839362439192717283918393628132613260322130
private theorem box12112_16_gram588_checked : box12112_16_gram588.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram587_left = true :=
  Tree.checkToFrom_close_eq box12112_16_gram588_run (by decide +kernel)

private def box12112_16_gram589_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram587_right.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_16_gram589_run0 : Option (Grid 12) := box12112_16_gram589_run0Rows.map Grid.ofRows
private theorem box12112_16_gram589_run0_eq : (box12112_16_gram587_right.bind (run row12112Orientation.signs 1 0x8032)) = box12112_16_gram589_run0 := by decide +kernel

private theorem box12112_16_gram589_run : box12112_16_gram587_right.bind (run row12112Orientation.signs 1 0x8032) = box12112_16_gram589_run0 :=
  box12112_16_gram589_run0_eq

def box12112_16_gram589 : Tree 12 := .close 1 0x8032
private theorem box12112_16_gram589_checked : box12112_16_gram589.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram587_right = true :=
  Tree.checkToFrom_close_eq box12112_16_gram589_run (by decide +kernel)

def box12112_16_gram587 : Tree 12 := .split 1 0x7285 2 3 (90555026844442) box12112_16_gram588 box12112_16_gram589
private theorem box12112_16_gram587_checked : box12112_16_gram587.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram585_right = true :=
  Tree.checkToFrom_split_eq box12112_16_gram587_run box12112_16_gram587_left_eq box12112_16_gram587_right_eq box12112_16_gram588_checked box12112_16_gram589_checked

def box12112_16_gram585 : Tree 12 := .split 5 0x75215120506365326032 2 8 (-133435227903209) box12112_16_gram586 box12112_16_gram587
private theorem box12112_16_gram585_checked : box12112_16_gram585.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram579_right = true :=
  Tree.checkToFrom_split_eq box12112_16_gram585_run box12112_16_gram585_left_eq box12112_16_gram585_right_eq box12112_16_gram586_checked box12112_16_gram587_checked

def box12112_16_gram579 : Tree 12 := .split 0 0x0 3 6 (39803604224388) box12112_16_gram580 box12112_16_gram585
private theorem box12112_16_gram579_checked : box12112_16_gram579.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram578_left = true :=
  Tree.checkToFrom_split_eq box12112_16_gram579_run box12112_16_gram579_left_eq box12112_16_gram579_right_eq box12112_16_gram580_checked box12112_16_gram585_checked

private theorem box12112_16_gram590_run : box12112_16_gram578_right.bind (run row12112Orientation.signs 0 0x0) = box12112_16_gram578_right :=
  run_from_zero row12112Orientation.signs 0 box12112_16_gram578_right

private def box12112_16_gram590_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram578_right 0 0 3 6 (87553456830974) false).map Grid.toRows)
private def box12112_16_gram590_left : Option (Grid 12) := box12112_16_gram590_leftRows.map Grid.ofRows
private theorem box12112_16_gram590_left_eq : splitChild? row12112Orientation.signs box12112_16_gram578_right 0 0 3 6 (87553456830974) false = box12112_16_gram590_left := by decide +kernel

private def box12112_16_gram590_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram578_right 0 0 3 6 (87553456830974) true).map Grid.toRows)
private def box12112_16_gram590_right : Option (Grid 12) := box12112_16_gram590_rightRows.map Grid.ofRows
private theorem box12112_16_gram590_right_eq : splitChild? row12112Orientation.signs box12112_16_gram578_right 0 0 3 6 (87553456830974) true = box12112_16_gram590_right := by decide +kernel

private def box12112_16_gram591_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram590_left.bind (run row12112Orientation.signs 9 0x75217285513275215120b263506365326032))).map Grid.toRows)
private def box12112_16_gram591_run0 : Option (Grid 12) := box12112_16_gram591_run0Rows.map Grid.ofRows
private theorem box12112_16_gram591_run0_eq : (box12112_16_gram590_left.bind (run row12112Orientation.signs 9 0x75217285513275215120b263506365326032)) = box12112_16_gram591_run0 := by decide +kernel

private theorem box12112_16_gram591_run : box12112_16_gram590_left.bind (run row12112Orientation.signs 9 0x75217285513275215120b263506365326032) = box12112_16_gram591_run0 :=
  box12112_16_gram591_run0_eq

private def box12112_16_gram591_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram591_run0 0 0 2 8 (-133435227903209) false).map Grid.toRows)
private def box12112_16_gram591_left : Option (Grid 12) := box12112_16_gram591_leftRows.map Grid.ofRows
private theorem box12112_16_gram591_left_eq : splitChild? row12112Orientation.signs box12112_16_gram591_run0 0 0 2 8 (-133435227903209) false = box12112_16_gram591_left := by decide +kernel

private def box12112_16_gram591_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram591_run0 0 0 2 8 (-133435227903209) true).map Grid.toRows)
private def box12112_16_gram591_right : Option (Grid 12) := box12112_16_gram591_rightRows.map Grid.ofRows
private theorem box12112_16_gram591_right_eq : splitChild? row12112Orientation.signs box12112_16_gram591_run0 0 0 2 8 (-133435227903209) true = box12112_16_gram591_right := by decide +kernel

private def box12112_16_gram592_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram591_left.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_16_gram592_run0 : Option (Grid 12) := box12112_16_gram592_run0Rows.map Grid.ofRows
private theorem box12112_16_gram592_run0_eq : (box12112_16_gram591_left.bind (run row12112Orientation.signs 1 0x8032)) = box12112_16_gram592_run0 := by decide +kernel

private theorem box12112_16_gram592_run : box12112_16_gram591_left.bind (run row12112Orientation.signs 1 0x8032) = box12112_16_gram592_run0 :=
  box12112_16_gram592_run0_eq

def box12112_16_gram592 : Tree 12 := .close 1 0x8032
private theorem box12112_16_gram592_checked : box12112_16_gram592.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram591_left = true :=
  Tree.checkToFrom_close_eq box12112_16_gram592_run (by decide +kernel)

private def box12112_16_gram593_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram591_right.bind (run row12112Orientation.signs 23 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b3727285))).map Grid.toRows)
private def box12112_16_gram593_run0 : Option (Grid 12) := box12112_16_gram593_run0Rows.map Grid.ofRows
private theorem box12112_16_gram593_run0_eq : (box12112_16_gram591_right.bind (run row12112Orientation.signs 23 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b3727285)) = box12112_16_gram593_run0 := by decide +kernel

private theorem box12112_16_gram593_run : box12112_16_gram591_right.bind (run row12112Orientation.signs 23 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b3727285) = box12112_16_gram593_run0 :=
  box12112_16_gram593_run0_eq

private def box12112_16_gram593_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram593_run0 0 0 2 3 (90555026844442) false).map Grid.toRows)
private def box12112_16_gram593_left : Option (Grid 12) := box12112_16_gram593_leftRows.map Grid.ofRows
private theorem box12112_16_gram593_left_eq : splitChild? row12112Orientation.signs box12112_16_gram593_run0 0 0 2 3 (90555026844442) false = box12112_16_gram593_left := by decide +kernel

private def box12112_16_gram593_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram593_run0 0 0 2 3 (90555026844442) true).map Grid.toRows)
private def box12112_16_gram593_right : Option (Grid 12) := box12112_16_gram593_rightRows.map Grid.ofRows
private theorem box12112_16_gram593_right_eq : splitChild? row12112Orientation.signs box12112_16_gram593_run0 0 0 2 3 (90555026844442) true = box12112_16_gram593_right := by decide +kernel

private def box12112_16_gram594_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram593_left.bind (run row12112Orientation.signs 32 0x61949174645374b2b432425174214321423074ba54ba4296b263b372b432743140314321643042304210b563b263b3724031a7214321b263b3724391a2514210a1947283b263b37293629162653261325132603292712130))).map Grid.toRows)
private def box12112_16_gram594_run0 : Option (Grid 12) := box12112_16_gram594_run0Rows.map Grid.ofRows
private theorem box12112_16_gram594_run0_eq : (box12112_16_gram593_left.bind (run row12112Orientation.signs 32 0x61949174645374b2b432425174214321423074ba54ba4296b263b372b432743140314321643042304210b563b263b3724031a7214321b263b3724391a2514210a1947283b263b37293629162653261325132603292712130)) = box12112_16_gram594_run0 := by decide +kernel

private def box12112_16_gram594_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram594_run0.bind (run row12112Orientation.signs 12 0x61949174645374b2b432425174214321423074ba54ba4296))).map Grid.toRows)
private def box12112_16_gram594_run32 : Option (Grid 12) := box12112_16_gram594_run32Rows.map Grid.ofRows
private theorem box12112_16_gram594_run32_eq : (box12112_16_gram594_run0.bind (run row12112Orientation.signs 12 0x61949174645374b2b432425174214321423074ba54ba4296)) = box12112_16_gram594_run32 := by decide +kernel

private theorem box12112_16_gram594_run : box12112_16_gram593_left.bind (run row12112Orientation.signs 44 0x61949174645374b2b432425174214321423074ba54ba4296b263b372b432743140314321643042304210b563b263b3724031a7214321b263b3724391a2514210a1947283b263b37293629162653261325132603292712130) = box12112_16_gram594_run32 :=
  run_from_eq row12112Orientation.signs 32 12 0x61949174645374b2b432425174214321423074ba54ba4296b263b372b432743140314321643042304210b563b263b3724031a7214321b263b3724391a2514210a1947283b263b37293629162653261325132603292712130 box12112_16_gram594_run0_eq (box12112_16_gram594_run32_eq)

def box12112_16_gram594 : Tree 12 := .close 44 0x61949174645374b2b432425174214321423074ba54ba4296b263b372b432743140314321643042304210b563b263b3724031a7214321b263b3724391a2514210a1947283b263b37293629162653261325132603292712130
private theorem box12112_16_gram594_checked : box12112_16_gram594.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram593_left = true :=
  Tree.checkToFrom_close_eq box12112_16_gram594_run (by decide +kernel)

private def box12112_16_gram595_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram593_right.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_16_gram595_run0 : Option (Grid 12) := box12112_16_gram595_run0Rows.map Grid.ofRows
private theorem box12112_16_gram595_run0_eq : (box12112_16_gram593_right.bind (run row12112Orientation.signs 1 0x8032)) = box12112_16_gram595_run0 := by decide +kernel

private theorem box12112_16_gram595_run : box12112_16_gram593_right.bind (run row12112Orientation.signs 1 0x8032) = box12112_16_gram595_run0 :=
  box12112_16_gram595_run0_eq

def box12112_16_gram595 : Tree 12 := .close 1 0x8032
private theorem box12112_16_gram595_checked : box12112_16_gram595.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram593_right = true :=
  Tree.checkToFrom_close_eq box12112_16_gram595_run (by decide +kernel)

def box12112_16_gram593 : Tree 12 := .split 23 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b3727285 2 3 (90555026844442) box12112_16_gram594 box12112_16_gram595
private theorem box12112_16_gram593_checked : box12112_16_gram593.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram591_right = true :=
  Tree.checkToFrom_split_eq box12112_16_gram593_run box12112_16_gram593_left_eq box12112_16_gram593_right_eq box12112_16_gram594_checked box12112_16_gram595_checked

def box12112_16_gram591 : Tree 12 := .split 9 0x75217285513275215120b263506365326032 2 8 (-133435227903209) box12112_16_gram592 box12112_16_gram593
private theorem box12112_16_gram591_checked : box12112_16_gram591.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram590_left = true :=
  Tree.checkToFrom_split_eq box12112_16_gram591_run box12112_16_gram591_left_eq box12112_16_gram591_right_eq box12112_16_gram592_checked box12112_16_gram593_checked

private def box12112_16_gram596_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram590_right.bind (run row12112Orientation.signs 20 0xb387b863b387b8634031439193629271752172857521b12051325120b06350639162653261326032))).map Grid.toRows)
private def box12112_16_gram596_run0 : Option (Grid 12) := box12112_16_gram596_run0Rows.map Grid.ofRows
private theorem box12112_16_gram596_run0_eq : (box12112_16_gram590_right.bind (run row12112Orientation.signs 20 0xb387b863b387b8634031439193629271752172857521b12051325120b06350639162653261326032)) = box12112_16_gram596_run0 := by decide +kernel

private theorem box12112_16_gram596_run : box12112_16_gram590_right.bind (run row12112Orientation.signs 20 0xb387b863b387b8634031439193629271752172857521b12051325120b06350639162653261326032) = box12112_16_gram596_run0 :=
  box12112_16_gram596_run0_eq

private def box12112_16_gram596_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram596_run0 0 0 2 8 (-133435227903209) false).map Grid.toRows)
private def box12112_16_gram596_left : Option (Grid 12) := box12112_16_gram596_leftRows.map Grid.ofRows
private theorem box12112_16_gram596_left_eq : splitChild? row12112Orientation.signs box12112_16_gram596_run0 0 0 2 8 (-133435227903209) false = box12112_16_gram596_left := by decide +kernel

private def box12112_16_gram596_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram596_run0 0 0 2 8 (-133435227903209) true).map Grid.toRows)
private def box12112_16_gram596_right : Option (Grid 12) := box12112_16_gram596_rightRows.map Grid.ofRows
private theorem box12112_16_gram596_right_eq : splitChild? row12112Orientation.signs box12112_16_gram596_run0 0 0 2 8 (-133435227903209) true = box12112_16_gram596_right := by decide +kernel

private def box12112_16_gram597_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram596_left.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_16_gram597_run0 : Option (Grid 12) := box12112_16_gram597_run0Rows.map Grid.ofRows
private theorem box12112_16_gram597_run0_eq : (box12112_16_gram596_left.bind (run row12112Orientation.signs 1 0x8032)) = box12112_16_gram597_run0 := by decide +kernel

private theorem box12112_16_gram597_run : box12112_16_gram596_left.bind (run row12112Orientation.signs 1 0x8032) = box12112_16_gram597_run0 :=
  box12112_16_gram597_run0_eq

def box12112_16_gram597 : Tree 12 := .close 1 0x8032
private theorem box12112_16_gram597_checked : box12112_16_gram597.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram596_left = true :=
  Tree.checkToFrom_close_eq box12112_16_gram597_run (by decide +kernel)

private def box12112_16_gram598_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram596_right.bind (run row12112Orientation.signs 24 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b3727285b263))).map Grid.toRows)
private def box12112_16_gram598_run0 : Option (Grid 12) := box12112_16_gram598_run0Rows.map Grid.ofRows
private theorem box12112_16_gram598_run0_eq : (box12112_16_gram596_right.bind (run row12112Orientation.signs 24 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b3727285b263)) = box12112_16_gram598_run0 := by decide +kernel

private theorem box12112_16_gram598_run : box12112_16_gram596_right.bind (run row12112Orientation.signs 24 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b3727285b263) = box12112_16_gram598_run0 :=
  box12112_16_gram598_run0_eq

private def box12112_16_gram598_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram598_run0 0 0 2 3 (90555026844442) false).map Grid.toRows)
private def box12112_16_gram598_left : Option (Grid 12) := box12112_16_gram598_leftRows.map Grid.ofRows
private theorem box12112_16_gram598_left_eq : splitChild? row12112Orientation.signs box12112_16_gram598_run0 0 0 2 3 (90555026844442) false = box12112_16_gram598_left := by decide +kernel

private def box12112_16_gram598_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram598_run0 0 0 2 3 (90555026844442) true).map Grid.toRows)
private def box12112_16_gram598_right : Option (Grid 12) := box12112_16_gram598_rightRows.map Grid.ofRows
private theorem box12112_16_gram598_right_eq : splitChild? row12112Orientation.signs box12112_16_gram598_run0 0 0 2 3 (90555026844442) true = box12112_16_gram598_right := by decide +kernel

private def box12112_16_gram599_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram598_left.bind (run row12112Orientation.signs 32 0xb172b142b432b13242b1b241b421432142304296b1a4b263b372b172b362b4326451403143214230421054bab563b263b372b362b43240314321b263b372b36243914210a1947283b263b372b362936291626532613251322130))).map Grid.toRows)
private def box12112_16_gram599_run0 : Option (Grid 12) := box12112_16_gram599_run0Rows.map Grid.ofRows
private theorem box12112_16_gram599_run0_eq : (box12112_16_gram598_left.bind (run row12112Orientation.signs 32 0xb172b142b432b13242b1b241b421432142304296b1a4b263b372b172b362b4326451403143214230421054bab563b263b372b362b43240314321b263b372b36243914210a1947283b263b372b362936291626532613251322130)) = box12112_16_gram599_run0 := by decide +kernel

private def box12112_16_gram599_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram599_run0.bind (run row12112Orientation.signs 13 0xb172b142b432b13242b1b241b421432142304296b1a4b263b372))).map Grid.toRows)
private def box12112_16_gram599_run32 : Option (Grid 12) := box12112_16_gram599_run32Rows.map Grid.ofRows
private theorem box12112_16_gram599_run32_eq : (box12112_16_gram599_run0.bind (run row12112Orientation.signs 13 0xb172b142b432b13242b1b241b421432142304296b1a4b263b372)) = box12112_16_gram599_run32 := by decide +kernel

private theorem box12112_16_gram599_run : box12112_16_gram598_left.bind (run row12112Orientation.signs 45 0xb172b142b432b13242b1b241b421432142304296b1a4b263b372b172b362b4326451403143214230421054bab563b263b372b362b43240314321b263b372b36243914210a1947283b263b372b362936291626532613251322130) = box12112_16_gram599_run32 :=
  run_from_eq row12112Orientation.signs 32 13 0xb172b142b432b13242b1b241b421432142304296b1a4b263b372b172b362b4326451403143214230421054bab563b263b372b362b43240314321b263b372b36243914210a1947283b263b372b362936291626532613251322130 box12112_16_gram599_run0_eq (box12112_16_gram599_run32_eq)

def box12112_16_gram599 : Tree 12 := .close 45 0xb172b142b432b13242b1b241b421432142304296b1a4b263b372b172b362b4326451403143214230421054bab563b263b372b362b43240314321b263b372b36243914210a1947283b263b372b362936291626532613251322130
private theorem box12112_16_gram599_checked : box12112_16_gram599.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram598_left = true :=
  Tree.checkToFrom_close_eq box12112_16_gram599_run (by decide +kernel)

private def box12112_16_gram600_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram598_right.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_16_gram600_run0 : Option (Grid 12) := box12112_16_gram600_run0Rows.map Grid.ofRows
private theorem box12112_16_gram600_run0_eq : (box12112_16_gram598_right.bind (run row12112Orientation.signs 1 0x8032)) = box12112_16_gram600_run0 := by decide +kernel

private theorem box12112_16_gram600_run : box12112_16_gram598_right.bind (run row12112Orientation.signs 1 0x8032) = box12112_16_gram600_run0 :=
  box12112_16_gram600_run0_eq

def box12112_16_gram600 : Tree 12 := .close 1 0x8032
private theorem box12112_16_gram600_checked : box12112_16_gram600.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram598_right = true :=
  Tree.checkToFrom_close_eq box12112_16_gram600_run (by decide +kernel)

def box12112_16_gram598 : Tree 12 := .split 24 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b3727285b263 2 3 (90555026844442) box12112_16_gram599 box12112_16_gram600
private theorem box12112_16_gram598_checked : box12112_16_gram598.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram596_right = true :=
  Tree.checkToFrom_split_eq box12112_16_gram598_run box12112_16_gram598_left_eq box12112_16_gram598_right_eq box12112_16_gram599_checked box12112_16_gram600_checked

def box12112_16_gram596 : Tree 12 := .split 20 0xb387b863b387b8634031439193629271752172857521b12051325120b06350639162653261326032 2 8 (-133435227903209) box12112_16_gram597 box12112_16_gram598
private theorem box12112_16_gram596_checked : box12112_16_gram596.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram590_right = true :=
  Tree.checkToFrom_split_eq box12112_16_gram596_run box12112_16_gram596_left_eq box12112_16_gram596_right_eq box12112_16_gram597_checked box12112_16_gram598_checked

def box12112_16_gram590 : Tree 12 := .split 0 0x0 3 6 (87553456830974) box12112_16_gram591 box12112_16_gram596
private theorem box12112_16_gram590_checked : box12112_16_gram590.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram578_right = true :=
  Tree.checkToFrom_split_eq box12112_16_gram590_run box12112_16_gram590_left_eq box12112_16_gram590_right_eq box12112_16_gram591_checked box12112_16_gram596_checked

def box12112_16_gram578 : Tree 12 := .split 22 0x2130321072838231213032102130321092712130321061302130321072834253658281325132603282312130 3 6 (63678530527681) box12112_16_gram579 box12112_16_gram590
theorem box12112_16_gram578_checked : box12112_16_gram578.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram432_right = true :=
  Tree.checkToFrom_split_eq box12112_16_gram578_run box12112_16_gram578_left_eq box12112_16_gram578_right_eq box12112_16_gram579_checked box12112_16_gram590_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
