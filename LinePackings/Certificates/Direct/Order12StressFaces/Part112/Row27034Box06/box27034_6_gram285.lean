module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27034Box06.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27034Box06.Bounds

/-! # Gram checks for row 27034 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27034_6_gram285_run : box27034_6_gram209_right.bind (run row27034Orientation.signs 0 0x0) = box27034_6_gram209_right :=
  run_from_zero row27034Orientation.signs 0 box27034_6_gram209_right

private def box27034_6_gram285_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram209_right 0 0 0 11 (64470224410968) false).map Grid.toRows)
private def box27034_6_gram285_left : Option (Grid 12) := box27034_6_gram285_leftRows.map Grid.ofRows
private theorem box27034_6_gram285_left_eq : splitChild? row27034Orientation.signs box27034_6_gram209_right 0 0 0 11 (64470224410968) false = box27034_6_gram285_left := by decide +kernel

private def box27034_6_gram285_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram209_right 0 0 0 11 (64470224410968) true).map Grid.toRows)
private def box27034_6_gram285_right : Option (Grid 12) := box27034_6_gram285_rightRows.map Grid.ofRows
private theorem box27034_6_gram285_right_eq : splitChild? row27034Orientation.signs box27034_6_gram209_right 0 0 0 11 (64470224410968) true = box27034_6_gram285_right := by decide +kernel

private theorem box27034_6_gram286_run : box27034_6_gram285_left.bind (run row27034Orientation.signs 0 0x0) = box27034_6_gram285_left :=
  run_from_zero row27034Orientation.signs 0 box27034_6_gram285_left

private def box27034_6_gram286_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram285_left 0 0 0 6 (159796477886776) false).map Grid.toRows)
private def box27034_6_gram286_left : Option (Grid 12) := box27034_6_gram286_leftRows.map Grid.ofRows
private theorem box27034_6_gram286_left_eq : splitChild? row27034Orientation.signs box27034_6_gram285_left 0 0 0 6 (159796477886776) false = box27034_6_gram286_left := by decide +kernel

private def box27034_6_gram286_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram285_left 0 0 0 6 (159796477886776) true).map Grid.toRows)
private def box27034_6_gram286_right : Option (Grid 12) := box27034_6_gram286_rightRows.map Grid.ofRows
private theorem box27034_6_gram286_right_eq : splitChild? row27034Orientation.signs box27034_6_gram285_left 0 0 0 6 (159796477886776) true = box27034_6_gram286_right := by decide +kernel

private def box27034_6_gram287_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram286_left.bind (run row27034Orientation.signs 1 0x6320))).map Grid.toRows)
private def box27034_6_gram287_run0 : Option (Grid 12) := box27034_6_gram287_run0Rows.map Grid.ofRows
private theorem box27034_6_gram287_run0_eq : (box27034_6_gram286_left.bind (run row27034Orientation.signs 1 0x6320)) = box27034_6_gram287_run0 := by decide +kernel

private theorem box27034_6_gram287_run : box27034_6_gram286_left.bind (run row27034Orientation.signs 1 0x6320) = box27034_6_gram287_run0 :=
  box27034_6_gram287_run0_eq

private def box27034_6_gram287_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram287_run0 0 0 4 6 (-66641564686245) false).map Grid.toRows)
private def box27034_6_gram287_left : Option (Grid 12) := box27034_6_gram287_leftRows.map Grid.ofRows
private theorem box27034_6_gram287_left_eq : splitChild? row27034Orientation.signs box27034_6_gram287_run0 0 0 4 6 (-66641564686245) false = box27034_6_gram287_left := by decide +kernel

private def box27034_6_gram287_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram287_run0 0 0 4 6 (-66641564686245) true).map Grid.toRows)
private def box27034_6_gram287_right : Option (Grid 12) := box27034_6_gram287_rightRows.map Grid.ofRows
private theorem box27034_6_gram287_right_eq : splitChild? row27034Orientation.signs box27034_6_gram287_run0 0 0 4 6 (-66641564686245) true = box27034_6_gram287_right := by decide +kernel

private def box27034_6_gram288_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram287_left.bind (run row27034Orientation.signs 1 0x4296))).map Grid.toRows)
private def box27034_6_gram288_run0 : Option (Grid 12) := box27034_6_gram288_run0Rows.map Grid.ofRows
private theorem box27034_6_gram288_run0_eq : (box27034_6_gram287_left.bind (run row27034Orientation.signs 1 0x4296)) = box27034_6_gram288_run0 := by decide +kernel

private theorem box27034_6_gram288_run : box27034_6_gram287_left.bind (run row27034Orientation.signs 1 0x4296) = box27034_6_gram288_run0 :=
  box27034_6_gram288_run0_eq

private def box27034_6_gram288_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram288_run0 0 0 0 11 (40819606064955) false).map Grid.toRows)
private def box27034_6_gram288_left : Option (Grid 12) := box27034_6_gram288_leftRows.map Grid.ofRows
private theorem box27034_6_gram288_left_eq : splitChild? row27034Orientation.signs box27034_6_gram288_run0 0 0 0 11 (40819606064955) false = box27034_6_gram288_left := by decide +kernel

private def box27034_6_gram288_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram288_run0 0 0 0 11 (40819606064955) true).map Grid.toRows)
private def box27034_6_gram288_right : Option (Grid 12) := box27034_6_gram288_rightRows.map Grid.ofRows
private theorem box27034_6_gram288_right_eq : splitChild? row27034Orientation.signs box27034_6_gram288_run0 0 0 0 11 (40819606064955) true = box27034_6_gram288_right := by decide +kernel

private def box27034_6_gram289_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram288_left.bind (run row27034Orientation.signs 1 0xb410))).map Grid.toRows)
private def box27034_6_gram289_run0 : Option (Grid 12) := box27034_6_gram289_run0Rows.map Grid.ofRows
private theorem box27034_6_gram289_run0_eq : (box27034_6_gram288_left.bind (run row27034Orientation.signs 1 0xb410)) = box27034_6_gram289_run0 := by decide +kernel

private theorem box27034_6_gram289_run : box27034_6_gram288_left.bind (run row27034Orientation.signs 1 0xb410) = box27034_6_gram289_run0 :=
  box27034_6_gram289_run0_eq

private def box27034_6_gram289_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram289_run0 0 0 0 6 (136507749586643) false).map Grid.toRows)
private def box27034_6_gram289_left : Option (Grid 12) := box27034_6_gram289_leftRows.map Grid.ofRows
private theorem box27034_6_gram289_left_eq : splitChild? row27034Orientation.signs box27034_6_gram289_run0 0 0 0 6 (136507749586643) false = box27034_6_gram289_left := by decide +kernel

private def box27034_6_gram289_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram289_run0 0 0 0 6 (136507749586643) true).map Grid.toRows)
private def box27034_6_gram289_right : Option (Grid 12) := box27034_6_gram289_rightRows.map Grid.ofRows
private theorem box27034_6_gram289_right_eq : splitChild? row27034Orientation.signs box27034_6_gram289_run0 0 0 0 6 (136507749586643) true = box27034_6_gram289_right := by decide +kernel

private def box27034_6_gram290_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram289_left.bind (run row27034Orientation.signs 6 0x64204296926442b0b460b260))).map Grid.toRows)
private def box27034_6_gram290_run0 : Option (Grid 12) := box27034_6_gram290_run0Rows.map Grid.ofRows
private theorem box27034_6_gram290_run0_eq : (box27034_6_gram289_left.bind (run row27034Orientation.signs 6 0x64204296926442b0b460b260)) = box27034_6_gram290_run0 := by decide +kernel

private theorem box27034_6_gram290_run : box27034_6_gram289_left.bind (run row27034Orientation.signs 6 0x64204296926442b0b460b260) = box27034_6_gram290_run0 :=
  box27034_6_gram290_run0_eq

def box27034_6_gram290 : Tree 12 := .close 6 0x64204296926442b0b460b260
private theorem box27034_6_gram290_checked : box27034_6_gram290.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram289_left = true :=
  Tree.checkToFrom_close_eq box27034_6_gram290_run (by decide +kernel)

private def box27034_6_gram291_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram289_right.bind (run row27034Orientation.signs 6 0x64204296926442b0b460b260))).map Grid.toRows)
private def box27034_6_gram291_run0 : Option (Grid 12) := box27034_6_gram291_run0Rows.map Grid.ofRows
private theorem box27034_6_gram291_run0_eq : (box27034_6_gram289_right.bind (run row27034Orientation.signs 6 0x64204296926442b0b460b260)) = box27034_6_gram291_run0 := by decide +kernel

private theorem box27034_6_gram291_run : box27034_6_gram289_right.bind (run row27034Orientation.signs 6 0x64204296926442b0b460b260) = box27034_6_gram291_run0 :=
  box27034_6_gram291_run0_eq

def box27034_6_gram291 : Tree 12 := .close 6 0x64204296926442b0b460b260
private theorem box27034_6_gram291_checked : box27034_6_gram291.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram289_right = true :=
  Tree.checkToFrom_close_eq box27034_6_gram291_run (by decide +kernel)

def box27034_6_gram289 : Tree 12 := .split 1 0xb410 0 6 (136507749586643) box27034_6_gram290 box27034_6_gram291
private theorem box27034_6_gram289_checked : box27034_6_gram289.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram288_left = true :=
  Tree.checkToFrom_split_eq box27034_6_gram289_run box27034_6_gram289_left_eq box27034_6_gram289_right_eq box27034_6_gram290_checked box27034_6_gram291_checked

private def box27034_6_gram292_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram288_right.bind (run row27034Orientation.signs 6 0x421021b0b260b430b130b410))).map Grid.toRows)
private def box27034_6_gram292_run0 : Option (Grid 12) := box27034_6_gram292_run0Rows.map Grid.ofRows
private theorem box27034_6_gram292_run0_eq : (box27034_6_gram288_right.bind (run row27034Orientation.signs 6 0x421021b0b260b430b130b410)) = box27034_6_gram292_run0 := by decide +kernel

private theorem box27034_6_gram292_run : box27034_6_gram288_right.bind (run row27034Orientation.signs 6 0x421021b0b260b430b130b410) = box27034_6_gram292_run0 :=
  box27034_6_gram292_run0_eq

private def box27034_6_gram292_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram292_run0 0 0 0 6 (136507749586643) false).map Grid.toRows)
private def box27034_6_gram292_left : Option (Grid 12) := box27034_6_gram292_leftRows.map Grid.ofRows
private theorem box27034_6_gram292_left_eq : splitChild? row27034Orientation.signs box27034_6_gram292_run0 0 0 0 6 (136507749586643) false = box27034_6_gram292_left := by decide +kernel

private def box27034_6_gram292_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram292_run0 0 0 0 6 (136507749586643) true).map Grid.toRows)
private def box27034_6_gram292_right : Option (Grid 12) := box27034_6_gram292_rightRows.map Grid.ofRows
private theorem box27034_6_gram292_right_eq : splitChild? row27034Orientation.signs box27034_6_gram292_run0 0 0 0 6 (136507749586643) true = box27034_6_gram292_right := by decide +kernel

private def box27034_6_gram293_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram292_left.bind (run row27034Orientation.signs 5 0x4296926442b0b460b260))).map Grid.toRows)
private def box27034_6_gram293_run0 : Option (Grid 12) := box27034_6_gram293_run0Rows.map Grid.ofRows
private theorem box27034_6_gram293_run0_eq : (box27034_6_gram292_left.bind (run row27034Orientation.signs 5 0x4296926442b0b460b260)) = box27034_6_gram293_run0 := by decide +kernel

private theorem box27034_6_gram293_run : box27034_6_gram292_left.bind (run row27034Orientation.signs 5 0x4296926442b0b460b260) = box27034_6_gram293_run0 :=
  box27034_6_gram293_run0_eq

def box27034_6_gram293 : Tree 12 := .close 5 0x4296926442b0b460b260
private theorem box27034_6_gram293_checked : box27034_6_gram293.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram292_left = true :=
  Tree.checkToFrom_close_eq box27034_6_gram293_run (by decide +kernel)

private def box27034_6_gram294_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram292_right.bind (run row27034Orientation.signs 9 0x604242b0b460642042969264426042b0b260))).map Grid.toRows)
private def box27034_6_gram294_run0 : Option (Grid 12) := box27034_6_gram294_run0Rows.map Grid.ofRows
private theorem box27034_6_gram294_run0_eq : (box27034_6_gram292_right.bind (run row27034Orientation.signs 9 0x604242b0b460642042969264426042b0b260)) = box27034_6_gram294_run0 := by decide +kernel

private theorem box27034_6_gram294_run : box27034_6_gram292_right.bind (run row27034Orientation.signs 9 0x604242b0b460642042969264426042b0b260) = box27034_6_gram294_run0 :=
  box27034_6_gram294_run0_eq

def box27034_6_gram294 : Tree 12 := .close 9 0x604242b0b460642042969264426042b0b260
private theorem box27034_6_gram294_checked : box27034_6_gram294.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram292_right = true :=
  Tree.checkToFrom_close_eq box27034_6_gram294_run (by decide +kernel)

def box27034_6_gram292 : Tree 12 := .split 6 0x421021b0b260b430b130b410 0 6 (136507749586643) box27034_6_gram293 box27034_6_gram294
private theorem box27034_6_gram292_checked : box27034_6_gram292.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram288_right = true :=
  Tree.checkToFrom_split_eq box27034_6_gram292_run box27034_6_gram292_left_eq box27034_6_gram292_right_eq box27034_6_gram293_checked box27034_6_gram294_checked

def box27034_6_gram288 : Tree 12 := .split 1 0x4296 0 11 (40819606064955) box27034_6_gram289 box27034_6_gram292
private theorem box27034_6_gram288_checked : box27034_6_gram288.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram287_left = true :=
  Tree.checkToFrom_split_eq box27034_6_gram288_run box27034_6_gram288_left_eq box27034_6_gram288_right_eq box27034_6_gram289_checked box27034_6_gram292_checked

private theorem box27034_6_gram295_run : box27034_6_gram287_right.bind (run row27034Orientation.signs 0 0x0) = box27034_6_gram287_right :=
  run_from_zero row27034Orientation.signs 0 box27034_6_gram287_right

private def box27034_6_gram295_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram287_right 0 0 0 11 (40819606064955) false).map Grid.toRows)
private def box27034_6_gram295_left : Option (Grid 12) := box27034_6_gram295_leftRows.map Grid.ofRows
private theorem box27034_6_gram295_left_eq : splitChild? row27034Orientation.signs box27034_6_gram287_right 0 0 0 11 (40819606064955) false = box27034_6_gram295_left := by decide +kernel

private def box27034_6_gram295_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram287_right 0 0 0 11 (40819606064955) true).map Grid.toRows)
private def box27034_6_gram295_right : Option (Grid 12) := box27034_6_gram295_rightRows.map Grid.ofRows
private theorem box27034_6_gram295_right_eq : splitChild? row27034Orientation.signs box27034_6_gram287_right 0 0 0 11 (40819606064955) true = box27034_6_gram295_right := by decide +kernel

private def box27034_6_gram296_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram295_left.bind (run row27034Orientation.signs 5 0x50b1b430b130b410b310))).map Grid.toRows)
private def box27034_6_gram296_run0 : Option (Grid 12) := box27034_6_gram296_run0Rows.map Grid.ofRows
private theorem box27034_6_gram296_run0_eq : (box27034_6_gram295_left.bind (run row27034Orientation.signs 5 0x50b1b430b130b410b310)) = box27034_6_gram296_run0 := by decide +kernel

private theorem box27034_6_gram296_run : box27034_6_gram295_left.bind (run row27034Orientation.signs 5 0x50b1b430b130b410b310) = box27034_6_gram296_run0 :=
  box27034_6_gram296_run0_eq

private def box27034_6_gram296_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram296_run0 0 0 4 6 (-43352836386112) false).map Grid.toRows)
private def box27034_6_gram296_left : Option (Grid 12) := box27034_6_gram296_leftRows.map Grid.ofRows
private theorem box27034_6_gram296_left_eq : splitChild? row27034Orientation.signs box27034_6_gram296_run0 0 0 4 6 (-43352836386112) false = box27034_6_gram296_left := by decide +kernel

private def box27034_6_gram296_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram296_run0 0 0 4 6 (-43352836386112) true).map Grid.toRows)
private def box27034_6_gram296_right : Option (Grid 12) := box27034_6_gram296_rightRows.map Grid.ofRows
private theorem box27034_6_gram296_right_eq : splitChild? row27034Orientation.signs box27034_6_gram296_run0 0 0 4 6 (-43352836386112) true = box27034_6_gram296_right := by decide +kernel

private def box27034_6_gram297_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram296_left.bind (run row27034Orientation.signs 1 0x4296))).map Grid.toRows)
private def box27034_6_gram297_run0 : Option (Grid 12) := box27034_6_gram297_run0Rows.map Grid.ofRows
private theorem box27034_6_gram297_run0_eq : (box27034_6_gram296_left.bind (run row27034Orientation.signs 1 0x4296)) = box27034_6_gram297_run0 := by decide +kernel

private theorem box27034_6_gram297_run : box27034_6_gram296_left.bind (run row27034Orientation.signs 1 0x4296) = box27034_6_gram297_run0 :=
  box27034_6_gram297_run0_eq

private def box27034_6_gram297_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram297_run0 0 0 0 6 (136507749586643) false).map Grid.toRows)
private def box27034_6_gram297_left : Option (Grid 12) := box27034_6_gram297_leftRows.map Grid.ofRows
private theorem box27034_6_gram297_left_eq : splitChild? row27034Orientation.signs box27034_6_gram297_run0 0 0 0 6 (136507749586643) false = box27034_6_gram297_left := by decide +kernel

private def box27034_6_gram297_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram297_run0 0 0 0 6 (136507749586643) true).map Grid.toRows)
private def box27034_6_gram297_right : Option (Grid 12) := box27034_6_gram297_rightRows.map Grid.ofRows
private theorem box27034_6_gram297_right_eq : splitChild? row27034Orientation.signs box27034_6_gram297_run0 0 0 0 6 (136507749586643) true = box27034_6_gram297_right := by decide +kernel

private def box27034_6_gram298_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram297_left.bind (run row27034Orientation.signs 5 0x4296926442b0b460b260))).map Grid.toRows)
private def box27034_6_gram298_run0 : Option (Grid 12) := box27034_6_gram298_run0Rows.map Grid.ofRows
private theorem box27034_6_gram298_run0_eq : (box27034_6_gram297_left.bind (run row27034Orientation.signs 5 0x4296926442b0b460b260)) = box27034_6_gram298_run0 := by decide +kernel

private theorem box27034_6_gram298_run : box27034_6_gram297_left.bind (run row27034Orientation.signs 5 0x4296926442b0b460b260) = box27034_6_gram298_run0 :=
  box27034_6_gram298_run0_eq

def box27034_6_gram298 : Tree 12 := .close 5 0x4296926442b0b460b260
private theorem box27034_6_gram298_checked : box27034_6_gram298.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram297_left = true :=
  Tree.checkToFrom_close_eq box27034_6_gram298_run (by decide +kernel)

private def box27034_6_gram299_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram297_right.bind (run row27034Orientation.signs 4 0x406242b0b460b260))).map Grid.toRows)
private def box27034_6_gram299_run0 : Option (Grid 12) := box27034_6_gram299_run0Rows.map Grid.ofRows
private theorem box27034_6_gram299_run0_eq : (box27034_6_gram297_right.bind (run row27034Orientation.signs 4 0x406242b0b460b260)) = box27034_6_gram299_run0 := by decide +kernel

private theorem box27034_6_gram299_run : box27034_6_gram297_right.bind (run row27034Orientation.signs 4 0x406242b0b460b260) = box27034_6_gram299_run0 :=
  box27034_6_gram299_run0_eq

def box27034_6_gram299 : Tree 12 := .close 4 0x406242b0b460b260
private theorem box27034_6_gram299_checked : box27034_6_gram299.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram297_right = true :=
  Tree.checkToFrom_close_eq box27034_6_gram299_run (by decide +kernel)

def box27034_6_gram297 : Tree 12 := .split 1 0x4296 0 6 (136507749586643) box27034_6_gram298 box27034_6_gram299
private theorem box27034_6_gram297_checked : box27034_6_gram297.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram296_left = true :=
  Tree.checkToFrom_split_eq box27034_6_gram297_run box27034_6_gram297_left_eq box27034_6_gram297_right_eq box27034_6_gram298_checked box27034_6_gram299_checked

private def box27034_6_gram300_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram296_right.bind (run row27034Orientation.signs 10 0x40b5504154b0b460b46354636340631061436340))).map Grid.toRows)
private def box27034_6_gram300_run0 : Option (Grid 12) := box27034_6_gram300_run0Rows.map Grid.ofRows
private theorem box27034_6_gram300_run0_eq : (box27034_6_gram296_right.bind (run row27034Orientation.signs 10 0x40b5504154b0b460b46354636340631061436340)) = box27034_6_gram300_run0 := by decide +kernel

private theorem box27034_6_gram300_run : box27034_6_gram296_right.bind (run row27034Orientation.signs 10 0x40b5504154b0b460b46354636340631061436340) = box27034_6_gram300_run0 :=
  box27034_6_gram300_run0_eq

def box27034_6_gram300 : Tree 12 := .close 10 0x40b5504154b0b460b46354636340631061436340
private theorem box27034_6_gram300_checked : box27034_6_gram300.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram296_right = true :=
  Tree.checkToFrom_close_eq box27034_6_gram300_run (by decide +kernel)

def box27034_6_gram296 : Tree 12 := .split 5 0x50b1b430b130b410b310 4 6 (-43352836386112) box27034_6_gram297 box27034_6_gram300
private theorem box27034_6_gram296_checked : box27034_6_gram296.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram295_left = true :=
  Tree.checkToFrom_split_eq box27034_6_gram296_run box27034_6_gram296_left_eq box27034_6_gram296_right_eq box27034_6_gram297_checked box27034_6_gram300_checked

private def box27034_6_gram301_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram295_right.bind (run row27034Orientation.signs 3 0xb430b410b310))).map Grid.toRows)
private def box27034_6_gram301_run0 : Option (Grid 12) := box27034_6_gram301_run0Rows.map Grid.ofRows
private theorem box27034_6_gram301_run0_eq : (box27034_6_gram295_right.bind (run row27034Orientation.signs 3 0xb430b410b310)) = box27034_6_gram301_run0 := by decide +kernel

private theorem box27034_6_gram301_run : box27034_6_gram295_right.bind (run row27034Orientation.signs 3 0xb430b410b310) = box27034_6_gram301_run0 :=
  box27034_6_gram301_run0_eq

private def box27034_6_gram301_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram301_run0 0 0 4 6 (-43352836386112) false).map Grid.toRows)
private def box27034_6_gram301_left : Option (Grid 12) := box27034_6_gram301_leftRows.map Grid.ofRows
private theorem box27034_6_gram301_left_eq : splitChild? row27034Orientation.signs box27034_6_gram301_run0 0 0 4 6 (-43352836386112) false = box27034_6_gram301_left := by decide +kernel

private def box27034_6_gram301_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram301_run0 0 0 4 6 (-43352836386112) true).map Grid.toRows)
private def box27034_6_gram301_right : Option (Grid 12) := box27034_6_gram301_rightRows.map Grid.ofRows
private theorem box27034_6_gram301_right_eq : splitChild? row27034Orientation.signs box27034_6_gram301_run0 0 0 4 6 (-43352836386112) true = box27034_6_gram301_right := by decide +kernel

private def box27034_6_gram302_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram301_left.bind (run row27034Orientation.signs 1 0x4296))).map Grid.toRows)
private def box27034_6_gram302_run0 : Option (Grid 12) := box27034_6_gram302_run0Rows.map Grid.ofRows
private theorem box27034_6_gram302_run0_eq : (box27034_6_gram301_left.bind (run row27034Orientation.signs 1 0x4296)) = box27034_6_gram302_run0 := by decide +kernel

private theorem box27034_6_gram302_run : box27034_6_gram301_left.bind (run row27034Orientation.signs 1 0x4296) = box27034_6_gram302_run0 :=
  box27034_6_gram302_run0_eq

private def box27034_6_gram302_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram302_run0 0 0 0 6 (136507749586643) false).map Grid.toRows)
private def box27034_6_gram302_left : Option (Grid 12) := box27034_6_gram302_leftRows.map Grid.ofRows
private theorem box27034_6_gram302_left_eq : splitChild? row27034Orientation.signs box27034_6_gram302_run0 0 0 0 6 (136507749586643) false = box27034_6_gram302_left := by decide +kernel

private def box27034_6_gram302_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram302_run0 0 0 0 6 (136507749586643) true).map Grid.toRows)
private def box27034_6_gram302_right : Option (Grid 12) := box27034_6_gram302_rightRows.map Grid.ofRows
private theorem box27034_6_gram302_right_eq : splitChild? row27034Orientation.signs box27034_6_gram302_run0 0 0 0 6 (136507749586643) true = box27034_6_gram302_right := by decide +kernel

private def box27034_6_gram303_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram302_left.bind (run row27034Orientation.signs 6 0xb294b964926442b0b460b260))).map Grid.toRows)
private def box27034_6_gram303_run0 : Option (Grid 12) := box27034_6_gram303_run0Rows.map Grid.ofRows
private theorem box27034_6_gram303_run0_eq : (box27034_6_gram302_left.bind (run row27034Orientation.signs 6 0xb294b964926442b0b460b260)) = box27034_6_gram303_run0 := by decide +kernel

private theorem box27034_6_gram303_run : box27034_6_gram302_left.bind (run row27034Orientation.signs 6 0xb294b964926442b0b460b260) = box27034_6_gram303_run0 :=
  box27034_6_gram303_run0_eq

def box27034_6_gram303 : Tree 12 := .close 6 0xb294b964926442b0b460b260
private theorem box27034_6_gram303_checked : box27034_6_gram303.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram302_left = true :=
  Tree.checkToFrom_close_eq box27034_6_gram303_run (by decide +kernel)

private def box27034_6_gram304_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram302_right.bind (run row27034Orientation.signs 4 0x604242b0b460b260))).map Grid.toRows)
private def box27034_6_gram304_run0 : Option (Grid 12) := box27034_6_gram304_run0Rows.map Grid.ofRows
private theorem box27034_6_gram304_run0_eq : (box27034_6_gram302_right.bind (run row27034Orientation.signs 4 0x604242b0b460b260)) = box27034_6_gram304_run0 := by decide +kernel

private theorem box27034_6_gram304_run : box27034_6_gram302_right.bind (run row27034Orientation.signs 4 0x604242b0b460b260) = box27034_6_gram304_run0 :=
  box27034_6_gram304_run0_eq

def box27034_6_gram304 : Tree 12 := .close 4 0x604242b0b460b260
private theorem box27034_6_gram304_checked : box27034_6_gram304.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram302_right = true :=
  Tree.checkToFrom_close_eq box27034_6_gram304_run (by decide +kernel)

def box27034_6_gram302 : Tree 12 := .split 1 0x4296 0 6 (136507749586643) box27034_6_gram303 box27034_6_gram304
private theorem box27034_6_gram302_checked : box27034_6_gram302.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram301_left = true :=
  Tree.checkToFrom_split_eq box27034_6_gram302_run box27034_6_gram302_left_eq box27034_6_gram302_right_eq box27034_6_gram303_checked box27034_6_gram304_checked

private def box27034_6_gram305_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram301_right.bind (run row27034Orientation.signs 18 0xb05450b1b45154b0b460b160b1406140b43060b4b064b463546361436340631061436340))).map Grid.toRows)
private def box27034_6_gram305_run0 : Option (Grid 12) := box27034_6_gram305_run0Rows.map Grid.ofRows
private theorem box27034_6_gram305_run0_eq : (box27034_6_gram301_right.bind (run row27034Orientation.signs 18 0xb05450b1b45154b0b460b160b1406140b43060b4b064b463546361436340631061436340)) = box27034_6_gram305_run0 := by decide +kernel

private theorem box27034_6_gram305_run : box27034_6_gram301_right.bind (run row27034Orientation.signs 18 0xb05450b1b45154b0b460b160b1406140b43060b4b064b463546361436340631061436340) = box27034_6_gram305_run0 :=
  box27034_6_gram305_run0_eq

def box27034_6_gram305 : Tree 12 := .close 18 0xb05450b1b45154b0b460b160b1406140b43060b4b064b463546361436340631061436340
private theorem box27034_6_gram305_checked : box27034_6_gram305.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram301_right = true :=
  Tree.checkToFrom_close_eq box27034_6_gram305_run (by decide +kernel)

def box27034_6_gram301 : Tree 12 := .split 3 0xb430b410b310 4 6 (-43352836386112) box27034_6_gram302 box27034_6_gram305
private theorem box27034_6_gram301_checked : box27034_6_gram301.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram295_right = true :=
  Tree.checkToFrom_split_eq box27034_6_gram301_run box27034_6_gram301_left_eq box27034_6_gram301_right_eq box27034_6_gram302_checked box27034_6_gram305_checked

def box27034_6_gram295 : Tree 12 := .split 0 0x0 0 11 (40819606064955) box27034_6_gram296 box27034_6_gram301
private theorem box27034_6_gram295_checked : box27034_6_gram295.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram287_right = true :=
  Tree.checkToFrom_split_eq box27034_6_gram295_run box27034_6_gram295_left_eq box27034_6_gram295_right_eq box27034_6_gram296_checked box27034_6_gram301_checked

def box27034_6_gram287 : Tree 12 := .split 1 0x6320 4 6 (-66641564686245) box27034_6_gram288 box27034_6_gram295
private theorem box27034_6_gram287_checked : box27034_6_gram287.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram286_left = true :=
  Tree.checkToFrom_split_eq box27034_6_gram287_run box27034_6_gram287_left_eq box27034_6_gram287_right_eq box27034_6_gram288_checked box27034_6_gram295_checked

private def box27034_6_gram306_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram286_right.bind (run row27034Orientation.signs 1 0x6120))).map Grid.toRows)
private def box27034_6_gram306_run0 : Option (Grid 12) := box27034_6_gram306_run0Rows.map Grid.ofRows
private theorem box27034_6_gram306_run0_eq : (box27034_6_gram286_right.bind (run row27034Orientation.signs 1 0x6120)) = box27034_6_gram306_run0 := by decide +kernel

private theorem box27034_6_gram306_run : box27034_6_gram286_right.bind (run row27034Orientation.signs 1 0x6120) = box27034_6_gram306_run0 :=
  box27034_6_gram306_run0_eq

private def box27034_6_gram306_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram306_run0 0 0 4 6 (-66641564686245) false).map Grid.toRows)
private def box27034_6_gram306_left : Option (Grid 12) := box27034_6_gram306_leftRows.map Grid.ofRows
private theorem box27034_6_gram306_left_eq : splitChild? row27034Orientation.signs box27034_6_gram306_run0 0 0 4 6 (-66641564686245) false = box27034_6_gram306_left := by decide +kernel

private def box27034_6_gram306_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram306_run0 0 0 4 6 (-66641564686245) true).map Grid.toRows)
private def box27034_6_gram306_right : Option (Grid 12) := box27034_6_gram306_rightRows.map Grid.ofRows
private theorem box27034_6_gram306_right_eq : splitChild? row27034Orientation.signs box27034_6_gram306_run0 0 0 4 6 (-66641564686245) true = box27034_6_gram306_right := by decide +kernel

private def box27034_6_gram307_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram306_left.bind (run row27034Orientation.signs 1 0x4296))).map Grid.toRows)
private def box27034_6_gram307_run0 : Option (Grid 12) := box27034_6_gram307_run0Rows.map Grid.ofRows
private theorem box27034_6_gram307_run0_eq : (box27034_6_gram306_left.bind (run row27034Orientation.signs 1 0x4296)) = box27034_6_gram307_run0 := by decide +kernel

private theorem box27034_6_gram307_run : box27034_6_gram306_left.bind (run row27034Orientation.signs 1 0x4296) = box27034_6_gram307_run0 :=
  box27034_6_gram307_run0_eq

private def box27034_6_gram307_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram307_run0 0 0 0 6 (183085206186909) false).map Grid.toRows)
private def box27034_6_gram307_left : Option (Grid 12) := box27034_6_gram307_leftRows.map Grid.ofRows
private theorem box27034_6_gram307_left_eq : splitChild? row27034Orientation.signs box27034_6_gram307_run0 0 0 0 6 (183085206186909) false = box27034_6_gram307_left := by decide +kernel

private def box27034_6_gram307_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram307_run0 0 0 0 6 (183085206186909) true).map Grid.toRows)
private def box27034_6_gram307_right : Option (Grid 12) := box27034_6_gram307_rightRows.map Grid.ofRows
private theorem box27034_6_gram307_right_eq : splitChild? row27034Orientation.signs box27034_6_gram307_run0 0 0 0 6 (183085206186909) true = box27034_6_gram307_right := by decide +kernel

private def box27034_6_gram308_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram307_left.bind (run row27034Orientation.signs 5 0x42b0b260421021606140))).map Grid.toRows)
private def box27034_6_gram308_run0 : Option (Grid 12) := box27034_6_gram308_run0Rows.map Grid.ofRows
private theorem box27034_6_gram308_run0_eq : (box27034_6_gram307_left.bind (run row27034Orientation.signs 5 0x42b0b260421021606140)) = box27034_6_gram308_run0 := by decide +kernel

private theorem box27034_6_gram308_run : box27034_6_gram307_left.bind (run row27034Orientation.signs 5 0x42b0b260421021606140) = box27034_6_gram308_run0 :=
  box27034_6_gram308_run0_eq

private def box27034_6_gram308_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram308_run0 0 0 4 6 (-89930292986378) false).map Grid.toRows)
private def box27034_6_gram308_left : Option (Grid 12) := box27034_6_gram308_leftRows.map Grid.ofRows
private theorem box27034_6_gram308_left_eq : splitChild? row27034Orientation.signs box27034_6_gram308_run0 0 0 4 6 (-89930292986378) false = box27034_6_gram308_left := by decide +kernel

private def box27034_6_gram308_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram308_run0 0 0 4 6 (-89930292986378) true).map Grid.toRows)
private def box27034_6_gram308_right : Option (Grid 12) := box27034_6_gram308_rightRows.map Grid.ofRows
private theorem box27034_6_gram308_right_eq : splitChild? row27034Orientation.signs box27034_6_gram308_run0 0 0 4 6 (-89930292986378) true = box27034_6_gram308_right := by decide +kernel

private def box27034_6_gram309_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram308_left.bind (run row27034Orientation.signs 4 0x6420429692644260))).map Grid.toRows)
private def box27034_6_gram309_run0 : Option (Grid 12) := box27034_6_gram309_run0Rows.map Grid.ofRows
private theorem box27034_6_gram309_run0_eq : (box27034_6_gram308_left.bind (run row27034Orientation.signs 4 0x6420429692644260)) = box27034_6_gram309_run0 := by decide +kernel

private theorem box27034_6_gram309_run : box27034_6_gram308_left.bind (run row27034Orientation.signs 4 0x6420429692644260) = box27034_6_gram309_run0 :=
  box27034_6_gram309_run0_eq

def box27034_6_gram309 : Tree 12 := .close 4 0x6420429692644260
private theorem box27034_6_gram309_checked : box27034_6_gram309.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram308_left = true :=
  Tree.checkToFrom_close_eq box27034_6_gram309_run (by decide +kernel)

private def box27034_6_gram310_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram308_right.bind (run row27034Orientation.signs 3 0x429692644260))).map Grid.toRows)
private def box27034_6_gram310_run0 : Option (Grid 12) := box27034_6_gram310_run0Rows.map Grid.ofRows
private theorem box27034_6_gram310_run0_eq : (box27034_6_gram308_right.bind (run row27034Orientation.signs 3 0x429692644260)) = box27034_6_gram310_run0 := by decide +kernel

private theorem box27034_6_gram310_run : box27034_6_gram308_right.bind (run row27034Orientation.signs 3 0x429692644260) = box27034_6_gram310_run0 :=
  box27034_6_gram310_run0_eq

def box27034_6_gram310 : Tree 12 := .close 3 0x429692644260
private theorem box27034_6_gram310_checked : box27034_6_gram310.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram308_right = true :=
  Tree.checkToFrom_close_eq box27034_6_gram310_run (by decide +kernel)

def box27034_6_gram308 : Tree 12 := .split 5 0x42b0b260421021606140 4 6 (-89930292986378) box27034_6_gram309 box27034_6_gram310
private theorem box27034_6_gram308_checked : box27034_6_gram308.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram307_left = true :=
  Tree.checkToFrom_split_eq box27034_6_gram308_run box27034_6_gram308_left_eq box27034_6_gram308_right_eq box27034_6_gram309_checked box27034_6_gram310_checked

private def box27034_6_gram311_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram307_right.bind (run row27034Orientation.signs 26 0x429692b3b963b2604260b31063103210936460b2b162b06242b0b260216063406140b410631060b2b0624261b260216061406120))).map Grid.toRows)
private def box27034_6_gram311_run0 : Option (Grid 12) := box27034_6_gram311_run0Rows.map Grid.ofRows
private theorem box27034_6_gram311_run0_eq : (box27034_6_gram307_right.bind (run row27034Orientation.signs 26 0x429692b3b963b2604260b31063103210936460b2b162b06242b0b260216063406140b410631060b2b0624261b260216061406120)) = box27034_6_gram311_run0 := by decide +kernel

private theorem box27034_6_gram311_run : box27034_6_gram307_right.bind (run row27034Orientation.signs 26 0x429692b3b963b2604260b31063103210936460b2b162b06242b0b260216063406140b410631060b2b0624261b260216061406120) = box27034_6_gram311_run0 :=
  box27034_6_gram311_run0_eq

def box27034_6_gram311 : Tree 12 := .close 26 0x429692b3b963b2604260b31063103210936460b2b162b06242b0b260216063406140b410631060b2b0624261b260216061406120
private theorem box27034_6_gram311_checked : box27034_6_gram311.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram307_right = true :=
  Tree.checkToFrom_close_eq box27034_6_gram311_run (by decide +kernel)

def box27034_6_gram307 : Tree 12 := .split 1 0x4296 0 6 (183085206186909) box27034_6_gram308 box27034_6_gram311
private theorem box27034_6_gram307_checked : box27034_6_gram307.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram306_left = true :=
  Tree.checkToFrom_split_eq box27034_6_gram307_run box27034_6_gram307_left_eq box27034_6_gram307_right_eq box27034_6_gram308_checked box27034_6_gram311_checked

private def box27034_6_gram312_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram306_right.bind (run row27034Orientation.signs 1 0x4296))).map Grid.toRows)
private def box27034_6_gram312_run0 : Option (Grid 12) := box27034_6_gram312_run0Rows.map Grid.ofRows
private theorem box27034_6_gram312_run0_eq : (box27034_6_gram306_right.bind (run row27034Orientation.signs 1 0x4296)) = box27034_6_gram312_run0 := by decide +kernel

private theorem box27034_6_gram312_run : box27034_6_gram306_right.bind (run row27034Orientation.signs 1 0x4296) = box27034_6_gram312_run0 :=
  box27034_6_gram312_run0_eq

private def box27034_6_gram312_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram312_run0 0 0 0 6 (183085206186909) false).map Grid.toRows)
private def box27034_6_gram312_left : Option (Grid 12) := box27034_6_gram312_leftRows.map Grid.ofRows
private theorem box27034_6_gram312_left_eq : splitChild? row27034Orientation.signs box27034_6_gram312_run0 0 0 0 6 (183085206186909) false = box27034_6_gram312_left := by decide +kernel

private def box27034_6_gram312_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram312_run0 0 0 0 6 (183085206186909) true).map Grid.toRows)
private def box27034_6_gram312_right : Option (Grid 12) := box27034_6_gram312_rightRows.map Grid.ofRows
private theorem box27034_6_gram312_right_eq : splitChild? row27034Orientation.signs box27034_6_gram312_run0 0 0 0 6 (183085206186909) true = box27034_6_gram312_right := by decide +kernel

private def box27034_6_gram313_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram312_left.bind (run row27034Orientation.signs 13 0x6420429664204260423121604210321061432160634061406310))).map Grid.toRows)
private def box27034_6_gram313_run0 : Option (Grid 12) := box27034_6_gram313_run0Rows.map Grid.ofRows
private theorem box27034_6_gram313_run0_eq : (box27034_6_gram312_left.bind (run row27034Orientation.signs 13 0x6420429664204260423121604210321061432160634061406310)) = box27034_6_gram313_run0 := by decide +kernel

private theorem box27034_6_gram313_run : box27034_6_gram312_left.bind (run row27034Orientation.signs 13 0x6420429664204260423121604210321061432160634061406310) = box27034_6_gram313_run0 :=
  box27034_6_gram313_run0_eq

def box27034_6_gram313 : Tree 12 := .close 13 0x6420429664204260423121604210321061432160634061406310
private theorem box27034_6_gram313_checked : box27034_6_gram313.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram312_left = true :=
  Tree.checkToFrom_close_eq box27034_6_gram313_run (by decide +kernel)

private def box27034_6_gram314_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram312_right.bind (run row27034Orientation.signs 11 0x6240642060b2b2604260421060b2b260216061406120))).map Grid.toRows)
private def box27034_6_gram314_run0 : Option (Grid 12) := box27034_6_gram314_run0Rows.map Grid.ofRows
private theorem box27034_6_gram314_run0_eq : (box27034_6_gram312_right.bind (run row27034Orientation.signs 11 0x6240642060b2b2604260421060b2b260216061406120)) = box27034_6_gram314_run0 := by decide +kernel

private theorem box27034_6_gram314_run : box27034_6_gram312_right.bind (run row27034Orientation.signs 11 0x6240642060b2b2604260421060b2b260216061406120) = box27034_6_gram314_run0 :=
  box27034_6_gram314_run0_eq

def box27034_6_gram314 : Tree 12 := .close 11 0x6240642060b2b2604260421060b2b260216061406120
private theorem box27034_6_gram314_checked : box27034_6_gram314.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram312_right = true :=
  Tree.checkToFrom_close_eq box27034_6_gram314_run (by decide +kernel)

def box27034_6_gram312 : Tree 12 := .split 1 0x4296 0 6 (183085206186909) box27034_6_gram313 box27034_6_gram314
private theorem box27034_6_gram312_checked : box27034_6_gram312.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram306_right = true :=
  Tree.checkToFrom_split_eq box27034_6_gram312_run box27034_6_gram312_left_eq box27034_6_gram312_right_eq box27034_6_gram313_checked box27034_6_gram314_checked

def box27034_6_gram306 : Tree 12 := .split 1 0x6120 4 6 (-66641564686245) box27034_6_gram307 box27034_6_gram312
private theorem box27034_6_gram306_checked : box27034_6_gram306.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram286_right = true :=
  Tree.checkToFrom_split_eq box27034_6_gram306_run box27034_6_gram306_left_eq box27034_6_gram306_right_eq box27034_6_gram307_checked box27034_6_gram312_checked

def box27034_6_gram286 : Tree 12 := .split 0 0x0 0 6 (159796477886776) box27034_6_gram287 box27034_6_gram306
private theorem box27034_6_gram286_checked : box27034_6_gram286.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram285_left = true :=
  Tree.checkToFrom_split_eq box27034_6_gram286_run box27034_6_gram286_left_eq box27034_6_gram286_right_eq box27034_6_gram287_checked box27034_6_gram306_checked

private theorem box27034_6_gram315_run : box27034_6_gram285_right.bind (run row27034Orientation.signs 0 0x0) = box27034_6_gram285_right :=
  run_from_zero row27034Orientation.signs 0 box27034_6_gram285_right

private def box27034_6_gram315_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram285_right 0 0 0 6 (159796477886776) false).map Grid.toRows)
private def box27034_6_gram315_left : Option (Grid 12) := box27034_6_gram315_leftRows.map Grid.ofRows
private theorem box27034_6_gram315_left_eq : splitChild? row27034Orientation.signs box27034_6_gram285_right 0 0 0 6 (159796477886776) false = box27034_6_gram315_left := by decide +kernel

private def box27034_6_gram315_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram285_right 0 0 0 6 (159796477886776) true).map Grid.toRows)
private def box27034_6_gram315_right : Option (Grid 12) := box27034_6_gram315_rightRows.map Grid.ofRows
private theorem box27034_6_gram315_right_eq : splitChild? row27034Orientation.signs box27034_6_gram285_right 0 0 0 6 (159796477886776) true = box27034_6_gram315_right := by decide +kernel

private theorem box27034_6_gram316_run : box27034_6_gram315_left.bind (run row27034Orientation.signs 0 0x0) = box27034_6_gram315_left :=
  run_from_zero row27034Orientation.signs 0 box27034_6_gram315_left

private def box27034_6_gram316_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram315_left 0 0 4 6 (-66641564686245) false).map Grid.toRows)
private def box27034_6_gram316_left : Option (Grid 12) := box27034_6_gram316_leftRows.map Grid.ofRows
private theorem box27034_6_gram316_left_eq : splitChild? row27034Orientation.signs box27034_6_gram315_left 0 0 4 6 (-66641564686245) false = box27034_6_gram316_left := by decide +kernel

private def box27034_6_gram316_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram315_left 0 0 4 6 (-66641564686245) true).map Grid.toRows)
private def box27034_6_gram316_right : Option (Grid 12) := box27034_6_gram316_rightRows.map Grid.ofRows
private theorem box27034_6_gram316_right_eq : splitChild? row27034Orientation.signs box27034_6_gram315_left 0 0 4 6 (-66641564686245) true = box27034_6_gram316_right := by decide +kernel

private def box27034_6_gram317_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram316_left.bind (run row27034Orientation.signs 1 0x4296))).map Grid.toRows)
private def box27034_6_gram317_run0 : Option (Grid 12) := box27034_6_gram317_run0Rows.map Grid.ofRows
private theorem box27034_6_gram317_run0_eq : (box27034_6_gram316_left.bind (run row27034Orientation.signs 1 0x4296)) = box27034_6_gram317_run0 := by decide +kernel

private theorem box27034_6_gram317_run : box27034_6_gram316_left.bind (run row27034Orientation.signs 1 0x4296) = box27034_6_gram317_run0 :=
  box27034_6_gram317_run0_eq

private def box27034_6_gram317_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram317_run0 0 0 0 11 (88120842756980) false).map Grid.toRows)
private def box27034_6_gram317_left : Option (Grid 12) := box27034_6_gram317_leftRows.map Grid.ofRows
private theorem box27034_6_gram317_left_eq : splitChild? row27034Orientation.signs box27034_6_gram317_run0 0 0 0 11 (88120842756980) false = box27034_6_gram317_left := by decide +kernel

private def box27034_6_gram317_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram317_run0 0 0 0 11 (88120842756980) true).map Grid.toRows)
private def box27034_6_gram317_right : Option (Grid 12) := box27034_6_gram317_rightRows.map Grid.ofRows
private theorem box27034_6_gram317_right_eq : splitChild? row27034Orientation.signs box27034_6_gram317_run0 0 0 0 11 (88120842756980) true = box27034_6_gram317_right := by decide +kernel

private def box27034_6_gram318_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram317_left.bind (run row27034Orientation.signs 7 0x42b0421021b0b260b430b130b410))).map Grid.toRows)
private def box27034_6_gram318_run0 : Option (Grid 12) := box27034_6_gram318_run0Rows.map Grid.ofRows
private theorem box27034_6_gram318_run0_eq : (box27034_6_gram317_left.bind (run row27034Orientation.signs 7 0x42b0421021b0b260b430b130b410)) = box27034_6_gram318_run0 := by decide +kernel

private theorem box27034_6_gram318_run : box27034_6_gram317_left.bind (run row27034Orientation.signs 7 0x42b0421021b0b260b430b130b410) = box27034_6_gram318_run0 :=
  box27034_6_gram318_run0_eq

private def box27034_6_gram318_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram318_run0 0 0 0 6 (136507749586643) false).map Grid.toRows)
private def box27034_6_gram318_left : Option (Grid 12) := box27034_6_gram318_leftRows.map Grid.ofRows
private theorem box27034_6_gram318_left_eq : splitChild? row27034Orientation.signs box27034_6_gram318_run0 0 0 0 6 (136507749586643) false = box27034_6_gram318_left := by decide +kernel

private def box27034_6_gram318_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram318_run0 0 0 0 6 (136507749586643) true).map Grid.toRows)
private def box27034_6_gram318_right : Option (Grid 12) := box27034_6_gram318_rightRows.map Grid.ofRows
private theorem box27034_6_gram318_right_eq : splitChild? row27034Orientation.signs box27034_6_gram318_run0 0 0 0 6 (136507749586643) true = box27034_6_gram318_right := by decide +kernel

private def box27034_6_gram319_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram318_left.bind (run row27034Orientation.signs 5 0xb4606420429692644260))).map Grid.toRows)
private def box27034_6_gram319_run0 : Option (Grid 12) := box27034_6_gram319_run0Rows.map Grid.ofRows
private theorem box27034_6_gram319_run0_eq : (box27034_6_gram318_left.bind (run row27034Orientation.signs 5 0xb4606420429692644260)) = box27034_6_gram319_run0 := by decide +kernel

private theorem box27034_6_gram319_run : box27034_6_gram318_left.bind (run row27034Orientation.signs 5 0xb4606420429692644260) = box27034_6_gram319_run0 :=
  box27034_6_gram319_run0_eq

def box27034_6_gram319 : Tree 12 := .close 5 0xb4606420429692644260
private theorem box27034_6_gram319_checked : box27034_6_gram319.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram318_left = true :=
  Tree.checkToFrom_close_eq box27034_6_gram319_run (by decide +kernel)

private def box27034_6_gram320_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram318_right.bind (run row27034Orientation.signs 7 0x604242b0b4606420429692644260))).map Grid.toRows)
private def box27034_6_gram320_run0 : Option (Grid 12) := box27034_6_gram320_run0Rows.map Grid.ofRows
private theorem box27034_6_gram320_run0_eq : (box27034_6_gram318_right.bind (run row27034Orientation.signs 7 0x604242b0b4606420429692644260)) = box27034_6_gram320_run0 := by decide +kernel

private theorem box27034_6_gram320_run : box27034_6_gram318_right.bind (run row27034Orientation.signs 7 0x604242b0b4606420429692644260) = box27034_6_gram320_run0 :=
  box27034_6_gram320_run0_eq

def box27034_6_gram320 : Tree 12 := .close 7 0x604242b0b4606420429692644260
private theorem box27034_6_gram320_checked : box27034_6_gram320.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram318_right = true :=
  Tree.checkToFrom_close_eq box27034_6_gram320_run (by decide +kernel)

def box27034_6_gram318 : Tree 12 := .split 7 0x42b0421021b0b260b430b130b410 0 6 (136507749586643) box27034_6_gram319 box27034_6_gram320
private theorem box27034_6_gram318_checked : box27034_6_gram318.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram317_left = true :=
  Tree.checkToFrom_split_eq box27034_6_gram318_run box27034_6_gram318_left_eq box27034_6_gram318_right_eq box27034_6_gram319_checked box27034_6_gram320_checked

private def box27034_6_gram321_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram317_right.bind (run row27034Orientation.signs 7 0x4231421061b021b0b260b430b310))).map Grid.toRows)
private def box27034_6_gram321_run0 : Option (Grid 12) := box27034_6_gram321_run0Rows.map Grid.ofRows
private theorem box27034_6_gram321_run0_eq : (box27034_6_gram317_right.bind (run row27034Orientation.signs 7 0x4231421061b021b0b260b430b310)) = box27034_6_gram321_run0 := by decide +kernel

private theorem box27034_6_gram321_run : box27034_6_gram317_right.bind (run row27034Orientation.signs 7 0x4231421061b021b0b260b430b310) = box27034_6_gram321_run0 :=
  box27034_6_gram321_run0_eq

private def box27034_6_gram321_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram321_run0 0 0 0 6 (136507749586643) false).map Grid.toRows)
private def box27034_6_gram321_left : Option (Grid 12) := box27034_6_gram321_leftRows.map Grid.ofRows
private theorem box27034_6_gram321_left_eq : splitChild? row27034Orientation.signs box27034_6_gram321_run0 0 0 0 6 (136507749586643) false = box27034_6_gram321_left := by decide +kernel

private def box27034_6_gram321_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram321_run0 0 0 0 6 (136507749586643) true).map Grid.toRows)
private def box27034_6_gram321_right : Option (Grid 12) := box27034_6_gram321_rightRows.map Grid.ofRows
private theorem box27034_6_gram321_right_eq : splitChild? row27034Orientation.signs box27034_6_gram321_run0 0 0 0 6 (136507749586643) true = box27034_6_gram321_right := by decide +kernel

private def box27034_6_gram322_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram321_left.bind (run row27034Orientation.signs 4 0xb064b46363406310))).map Grid.toRows)
private def box27034_6_gram322_run0 : Option (Grid 12) := box27034_6_gram322_run0Rows.map Grid.ofRows
private theorem box27034_6_gram322_run0_eq : (box27034_6_gram321_left.bind (run row27034Orientation.signs 4 0xb064b46363406310)) = box27034_6_gram322_run0 := by decide +kernel

private theorem box27034_6_gram322_run : box27034_6_gram321_left.bind (run row27034Orientation.signs 4 0xb064b46363406310) = box27034_6_gram322_run0 :=
  box27034_6_gram322_run0_eq

def box27034_6_gram322 : Tree 12 := .close 4 0xb064b46363406310
private theorem box27034_6_gram322_checked : box27034_6_gram322.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram321_left = true :=
  Tree.checkToFrom_close_eq box27034_6_gram322_run (by decide +kernel)

private def box27034_6_gram323_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram321_right.bind (run row27034Orientation.signs 10 0x604242b0b4606420b410429692644260b1606120))).map Grid.toRows)
private def box27034_6_gram323_run0 : Option (Grid 12) := box27034_6_gram323_run0Rows.map Grid.ofRows
private theorem box27034_6_gram323_run0_eq : (box27034_6_gram321_right.bind (run row27034Orientation.signs 10 0x604242b0b4606420b410429692644260b1606120)) = box27034_6_gram323_run0 := by decide +kernel

private theorem box27034_6_gram323_run : box27034_6_gram321_right.bind (run row27034Orientation.signs 10 0x604242b0b4606420b410429692644260b1606120) = box27034_6_gram323_run0 :=
  box27034_6_gram323_run0_eq

def box27034_6_gram323 : Tree 12 := .close 10 0x604242b0b4606420b410429692644260b1606120
private theorem box27034_6_gram323_checked : box27034_6_gram323.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram321_right = true :=
  Tree.checkToFrom_close_eq box27034_6_gram323_run (by decide +kernel)

def box27034_6_gram321 : Tree 12 := .split 7 0x4231421061b021b0b260b430b310 0 6 (136507749586643) box27034_6_gram322 box27034_6_gram323
private theorem box27034_6_gram321_checked : box27034_6_gram321.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram317_right = true :=
  Tree.checkToFrom_split_eq box27034_6_gram321_run box27034_6_gram321_left_eq box27034_6_gram321_right_eq box27034_6_gram322_checked box27034_6_gram323_checked

def box27034_6_gram317 : Tree 12 := .split 1 0x4296 0 11 (88120842756980) box27034_6_gram318 box27034_6_gram321
private theorem box27034_6_gram317_checked : box27034_6_gram317.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram316_left = true :=
  Tree.checkToFrom_split_eq box27034_6_gram317_run box27034_6_gram317_left_eq box27034_6_gram317_right_eq box27034_6_gram318_checked box27034_6_gram321_checked

private def box27034_6_gram324_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram316_right.bind (run row27034Orientation.signs 1 0x6340))).map Grid.toRows)
private def box27034_6_gram324_run0 : Option (Grid 12) := box27034_6_gram324_run0Rows.map Grid.ofRows
private theorem box27034_6_gram324_run0_eq : (box27034_6_gram316_right.bind (run row27034Orientation.signs 1 0x6340)) = box27034_6_gram324_run0 := by decide +kernel

private theorem box27034_6_gram324_run : box27034_6_gram316_right.bind (run row27034Orientation.signs 1 0x6340) = box27034_6_gram324_run0 :=
  box27034_6_gram324_run0_eq

private def box27034_6_gram324_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram324_run0 0 0 0 11 (88120842756980) false).map Grid.toRows)
private def box27034_6_gram324_left : Option (Grid 12) := box27034_6_gram324_leftRows.map Grid.ofRows
private theorem box27034_6_gram324_left_eq : splitChild? row27034Orientation.signs box27034_6_gram324_run0 0 0 0 11 (88120842756980) false = box27034_6_gram324_left := by decide +kernel

private def box27034_6_gram324_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram324_run0 0 0 0 11 (88120842756980) true).map Grid.toRows)
private def box27034_6_gram324_right : Option (Grid 12) := box27034_6_gram324_rightRows.map Grid.ofRows
private theorem box27034_6_gram324_right_eq : splitChild? row27034Orientation.signs box27034_6_gram324_run0 0 0 0 11 (88120842756980) true = box27034_6_gram324_right := by decide +kernel

private def box27034_6_gram325_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram324_left.bind (run row27034Orientation.signs 13 0xb064b4636340631061436320321061b021b0b260b430b130b310))).map Grid.toRows)
private def box27034_6_gram325_run0 : Option (Grid 12) := box27034_6_gram325_run0Rows.map Grid.ofRows
private theorem box27034_6_gram325_run0_eq : (box27034_6_gram324_left.bind (run row27034Orientation.signs 13 0xb064b4636340631061436320321061b021b0b260b430b130b310)) = box27034_6_gram325_run0 := by decide +kernel

private theorem box27034_6_gram325_run : box27034_6_gram324_left.bind (run row27034Orientation.signs 13 0xb064b4636340631061436320321061b021b0b260b430b130b310) = box27034_6_gram325_run0 :=
  box27034_6_gram325_run0_eq

def box27034_6_gram325 : Tree 12 := .close 13 0xb064b4636340631061436320321061b021b0b260b430b130b310
private theorem box27034_6_gram325_checked : box27034_6_gram325.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram324_left = true :=
  Tree.checkToFrom_close_eq box27034_6_gram325_run (by decide +kernel)

private def box27034_6_gram326_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram324_right.bind (run row27034Orientation.signs 7 0x6420421042b621b0b460b260b430))).map Grid.toRows)
private def box27034_6_gram326_run0 : Option (Grid 12) := box27034_6_gram326_run0Rows.map Grid.ofRows
private theorem box27034_6_gram326_run0_eq : (box27034_6_gram324_right.bind (run row27034Orientation.signs 7 0x6420421042b621b0b460b260b430)) = box27034_6_gram326_run0 := by decide +kernel

private theorem box27034_6_gram326_run : box27034_6_gram324_right.bind (run row27034Orientation.signs 7 0x6420421042b621b0b460b260b430) = box27034_6_gram326_run0 :=
  box27034_6_gram326_run0_eq

def box27034_6_gram326 : Tree 12 := .close 7 0x6420421042b621b0b460b260b430
private theorem box27034_6_gram326_checked : box27034_6_gram326.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram324_right = true :=
  Tree.checkToFrom_close_eq box27034_6_gram326_run (by decide +kernel)

def box27034_6_gram324 : Tree 12 := .split 1 0x6340 0 11 (88120842756980) box27034_6_gram325 box27034_6_gram326
private theorem box27034_6_gram324_checked : box27034_6_gram324.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram316_right = true :=
  Tree.checkToFrom_split_eq box27034_6_gram324_run box27034_6_gram324_left_eq box27034_6_gram324_right_eq box27034_6_gram325_checked box27034_6_gram326_checked

def box27034_6_gram316 : Tree 12 := .split 0 0x0 4 6 (-66641564686245) box27034_6_gram317 box27034_6_gram324
private theorem box27034_6_gram316_checked : box27034_6_gram316.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram315_left = true :=
  Tree.checkToFrom_split_eq box27034_6_gram316_run box27034_6_gram316_left_eq box27034_6_gram316_right_eq box27034_6_gram317_checked box27034_6_gram324_checked

private def box27034_6_gram327_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram315_right.bind (run row27034Orientation.signs 1 0x6120))).map Grid.toRows)
private def box27034_6_gram327_run0 : Option (Grid 12) := box27034_6_gram327_run0Rows.map Grid.ofRows
private theorem box27034_6_gram327_run0_eq : (box27034_6_gram315_right.bind (run row27034Orientation.signs 1 0x6120)) = box27034_6_gram327_run0 := by decide +kernel

private theorem box27034_6_gram327_run : box27034_6_gram315_right.bind (run row27034Orientation.signs 1 0x6120) = box27034_6_gram327_run0 :=
  box27034_6_gram327_run0_eq

private def box27034_6_gram327_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram327_run0 0 0 4 6 (-66641564686245) false).map Grid.toRows)
private def box27034_6_gram327_left : Option (Grid 12) := box27034_6_gram327_leftRows.map Grid.ofRows
private theorem box27034_6_gram327_left_eq : splitChild? row27034Orientation.signs box27034_6_gram327_run0 0 0 4 6 (-66641564686245) false = box27034_6_gram327_left := by decide +kernel

private def box27034_6_gram327_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram327_run0 0 0 4 6 (-66641564686245) true).map Grid.toRows)
private def box27034_6_gram327_right : Option (Grid 12) := box27034_6_gram327_rightRows.map Grid.ofRows
private theorem box27034_6_gram327_right_eq : splitChild? row27034Orientation.signs box27034_6_gram327_run0 0 0 4 6 (-66641564686245) true = box27034_6_gram327_right := by decide +kernel

private def box27034_6_gram328_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram327_left.bind (run row27034Orientation.signs 2 0x42966140))).map Grid.toRows)
private def box27034_6_gram328_run0 : Option (Grid 12) := box27034_6_gram328_run0Rows.map Grid.ofRows
private theorem box27034_6_gram328_run0_eq : (box27034_6_gram327_left.bind (run row27034Orientation.signs 2 0x42966140)) = box27034_6_gram328_run0 := by decide +kernel

private theorem box27034_6_gram328_run : box27034_6_gram327_left.bind (run row27034Orientation.signs 2 0x42966140) = box27034_6_gram328_run0 :=
  box27034_6_gram328_run0_eq

private def box27034_6_gram328_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram328_run0 0 0 0 11 (88120842756980) false).map Grid.toRows)
private def box27034_6_gram328_left : Option (Grid 12) := box27034_6_gram328_leftRows.map Grid.ofRows
private theorem box27034_6_gram328_left_eq : splitChild? row27034Orientation.signs box27034_6_gram328_run0 0 0 0 11 (88120842756980) false = box27034_6_gram328_left := by decide +kernel

private def box27034_6_gram328_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram328_run0 0 0 0 11 (88120842756980) true).map Grid.toRows)
private def box27034_6_gram328_right : Option (Grid 12) := box27034_6_gram328_rightRows.map Grid.ofRows
private theorem box27034_6_gram328_right_eq : splitChild? row27034Orientation.signs box27034_6_gram328_run0 0 0 0 11 (88120842756980) true = box27034_6_gram328_right := by decide +kernel

private def box27034_6_gram329_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram328_left.bind (run row27034Orientation.signs 5 0x421021b0b260b430b410))).map Grid.toRows)
private def box27034_6_gram329_run0 : Option (Grid 12) := box27034_6_gram329_run0Rows.map Grid.ofRows
private theorem box27034_6_gram329_run0_eq : (box27034_6_gram328_left.bind (run row27034Orientation.signs 5 0x421021b0b260b430b410)) = box27034_6_gram329_run0 := by decide +kernel

private theorem box27034_6_gram329_run : box27034_6_gram328_left.bind (run row27034Orientation.signs 5 0x421021b0b260b430b410) = box27034_6_gram329_run0 :=
  box27034_6_gram329_run0_eq

private def box27034_6_gram329_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram329_run0 0 0 0 6 (183085206186909) false).map Grid.toRows)
private def box27034_6_gram329_left : Option (Grid 12) := box27034_6_gram329_leftRows.map Grid.ofRows
private theorem box27034_6_gram329_left_eq : splitChild? row27034Orientation.signs box27034_6_gram329_run0 0 0 0 6 (183085206186909) false = box27034_6_gram329_left := by decide +kernel

private def box27034_6_gram329_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram329_run0 0 0 0 6 (183085206186909) true).map Grid.toRows)
private def box27034_6_gram329_right : Option (Grid 12) := box27034_6_gram329_rightRows.map Grid.ofRows
private theorem box27034_6_gram329_right_eq : splitChild? row27034Orientation.signs box27034_6_gram329_run0 0 0 0 6 (183085206186909) true = box27034_6_gram329_right := by decide +kernel

private def box27034_6_gram330_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram329_left.bind (run row27034Orientation.signs 14 0x429692b3b96342b0b410b31032109364b260b1602160634061406310))).map Grid.toRows)
private def box27034_6_gram330_run0 : Option (Grid 12) := box27034_6_gram330_run0Rows.map Grid.ofRows
private theorem box27034_6_gram330_run0_eq : (box27034_6_gram329_left.bind (run row27034Orientation.signs 14 0x429692b3b96342b0b410b31032109364b260b1602160634061406310)) = box27034_6_gram330_run0 := by decide +kernel

private theorem box27034_6_gram330_run : box27034_6_gram329_left.bind (run row27034Orientation.signs 14 0x429692b3b96342b0b410b31032109364b260b1602160634061406310) = box27034_6_gram330_run0 :=
  box27034_6_gram330_run0_eq

def box27034_6_gram330 : Tree 12 := .close 14 0x429692b3b96342b0b410b31032109364b260b1602160634061406310
private theorem box27034_6_gram330_checked : box27034_6_gram330.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram329_left = true :=
  Tree.checkToFrom_close_eq box27034_6_gram330_run (by decide +kernel)

private def box27034_6_gram331_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram329_right.bind (run row27034Orientation.signs 6 0x631060b242b0b26061406120))).map Grid.toRows)
private def box27034_6_gram331_run0 : Option (Grid 12) := box27034_6_gram331_run0Rows.map Grid.ofRows
private theorem box27034_6_gram331_run0_eq : (box27034_6_gram329_right.bind (run row27034Orientation.signs 6 0x631060b242b0b26061406120)) = box27034_6_gram331_run0 := by decide +kernel

private theorem box27034_6_gram331_run : box27034_6_gram329_right.bind (run row27034Orientation.signs 6 0x631060b242b0b26061406120) = box27034_6_gram331_run0 :=
  box27034_6_gram331_run0_eq

private def box27034_6_gram331_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram331_run0 0 0 4 6 (-89930292986378) false).map Grid.toRows)
private def box27034_6_gram331_left : Option (Grid 12) := box27034_6_gram331_leftRows.map Grid.ofRows
private theorem box27034_6_gram331_left_eq : splitChild? row27034Orientation.signs box27034_6_gram331_run0 0 0 4 6 (-89930292986378) false = box27034_6_gram331_left := by decide +kernel

private def box27034_6_gram331_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram331_run0 0 0 4 6 (-89930292986378) true).map Grid.toRows)
private def box27034_6_gram331_right : Option (Grid 12) := box27034_6_gram331_rightRows.map Grid.ofRows
private theorem box27034_6_gram331_right_eq : splitChild? row27034Orientation.signs box27034_6_gram331_run0 0 0 4 6 (-89930292986378) true = box27034_6_gram331_right := by decide +kernel

private def box27034_6_gram332_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram331_left.bind (run row27034Orientation.signs 9 0x429692313210936491644260216063406140))).map Grid.toRows)
private def box27034_6_gram332_run0 : Option (Grid 12) := box27034_6_gram332_run0Rows.map Grid.ofRows
private theorem box27034_6_gram332_run0_eq : (box27034_6_gram331_left.bind (run row27034Orientation.signs 9 0x429692313210936491644260216063406140)) = box27034_6_gram332_run0 := by decide +kernel

private theorem box27034_6_gram332_run : box27034_6_gram331_left.bind (run row27034Orientation.signs 9 0x429692313210936491644260216063406140) = box27034_6_gram332_run0 :=
  box27034_6_gram332_run0_eq

def box27034_6_gram332 : Tree 12 := .close 9 0x429692313210936491644260216063406140
private theorem box27034_6_gram332_checked : box27034_6_gram332.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram331_left = true :=
  Tree.checkToFrom_close_eq box27034_6_gram332_run (by decide +kernel)

private def box27034_6_gram333_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram331_right.bind (run row27034Orientation.signs 3 0x429692644260))).map Grid.toRows)
private def box27034_6_gram333_run0 : Option (Grid 12) := box27034_6_gram333_run0Rows.map Grid.ofRows
private theorem box27034_6_gram333_run0_eq : (box27034_6_gram331_right.bind (run row27034Orientation.signs 3 0x429692644260)) = box27034_6_gram333_run0 := by decide +kernel

private theorem box27034_6_gram333_run : box27034_6_gram331_right.bind (run row27034Orientation.signs 3 0x429692644260) = box27034_6_gram333_run0 :=
  box27034_6_gram333_run0_eq

def box27034_6_gram333 : Tree 12 := .close 3 0x429692644260
private theorem box27034_6_gram333_checked : box27034_6_gram333.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram331_right = true :=
  Tree.checkToFrom_close_eq box27034_6_gram333_run (by decide +kernel)

def box27034_6_gram331 : Tree 12 := .split 6 0x631060b242b0b26061406120 4 6 (-89930292986378) box27034_6_gram332 box27034_6_gram333
private theorem box27034_6_gram331_checked : box27034_6_gram331.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram329_right = true :=
  Tree.checkToFrom_split_eq box27034_6_gram331_run box27034_6_gram331_left_eq box27034_6_gram331_right_eq box27034_6_gram332_checked box27034_6_gram333_checked

def box27034_6_gram329 : Tree 12 := .split 5 0x421021b0b260b430b410 0 6 (183085206186909) box27034_6_gram330 box27034_6_gram331
private theorem box27034_6_gram329_checked : box27034_6_gram329.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram328_left = true :=
  Tree.checkToFrom_split_eq box27034_6_gram329_run box27034_6_gram329_left_eq box27034_6_gram329_right_eq box27034_6_gram330_checked box27034_6_gram331_checked

private def box27034_6_gram334_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram328_right.bind (run row27034Orientation.signs 4 0x4231421021b0b260))).map Grid.toRows)
private def box27034_6_gram334_run0 : Option (Grid 12) := box27034_6_gram334_run0Rows.map Grid.ofRows
private theorem box27034_6_gram334_run0_eq : (box27034_6_gram328_right.bind (run row27034Orientation.signs 4 0x4231421021b0b260)) = box27034_6_gram334_run0 := by decide +kernel

private theorem box27034_6_gram334_run : box27034_6_gram328_right.bind (run row27034Orientation.signs 4 0x4231421021b0b260) = box27034_6_gram334_run0 :=
  box27034_6_gram334_run0_eq

private def box27034_6_gram334_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram334_run0 0 0 0 6 (183085206186909) false).map Grid.toRows)
private def box27034_6_gram334_left : Option (Grid 12) := box27034_6_gram334_leftRows.map Grid.ofRows
private theorem box27034_6_gram334_left_eq : splitChild? row27034Orientation.signs box27034_6_gram334_run0 0 0 0 6 (183085206186909) false = box27034_6_gram334_left := by decide +kernel

private def box27034_6_gram334_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram334_run0 0 0 0 6 (183085206186909) true).map Grid.toRows)
private def box27034_6_gram334_right : Option (Grid 12) := box27034_6_gram334_rightRows.map Grid.ofRows
private theorem box27034_6_gram334_right_eq : splitChild? row27034Orientation.signs box27034_6_gram334_run0 0 0 0 6 (183085206186909) true = box27034_6_gram334_right := by decide +kernel

private def box27034_6_gram335_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram334_left.bind (run row27034Orientation.signs 13 0x429692b3b96342b0b410b31032109364b463b160634061406310))).map Grid.toRows)
private def box27034_6_gram335_run0 : Option (Grid 12) := box27034_6_gram335_run0Rows.map Grid.ofRows
private theorem box27034_6_gram335_run0_eq : (box27034_6_gram334_left.bind (run row27034Orientation.signs 13 0x429692b3b96342b0b410b31032109364b463b160634061406310)) = box27034_6_gram335_run0 := by decide +kernel

private theorem box27034_6_gram335_run : box27034_6_gram334_left.bind (run row27034Orientation.signs 13 0x429692b3b96342b0b410b31032109364b463b160634061406310) = box27034_6_gram335_run0 :=
  box27034_6_gram335_run0_eq

def box27034_6_gram335 : Tree 12 := .close 13 0x429692b3b96342b0b410b31032109364b463b160634061406310
private theorem box27034_6_gram335_checked : box27034_6_gram335.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram334_left = true :=
  Tree.checkToFrom_close_eq box27034_6_gram335_run (by decide +kernel)

private def box27034_6_gram336_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram334_right.bind (run row27034Orientation.signs 14 0x6240429692b3b96393646340b31063103210b2604260b16061406120))).map Grid.toRows)
private def box27034_6_gram336_run0 : Option (Grid 12) := box27034_6_gram336_run0Rows.map Grid.ofRows
private theorem box27034_6_gram336_run0_eq : (box27034_6_gram334_right.bind (run row27034Orientation.signs 14 0x6240429692b3b96393646340b31063103210b2604260b16061406120)) = box27034_6_gram336_run0 := by decide +kernel

private theorem box27034_6_gram336_run : box27034_6_gram334_right.bind (run row27034Orientation.signs 14 0x6240429692b3b96393646340b31063103210b2604260b16061406120) = box27034_6_gram336_run0 :=
  box27034_6_gram336_run0_eq

def box27034_6_gram336 : Tree 12 := .close 14 0x6240429692b3b96393646340b31063103210b2604260b16061406120
private theorem box27034_6_gram336_checked : box27034_6_gram336.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram334_right = true :=
  Tree.checkToFrom_close_eq box27034_6_gram336_run (by decide +kernel)

def box27034_6_gram334 : Tree 12 := .split 4 0x4231421021b0b260 0 6 (183085206186909) box27034_6_gram335 box27034_6_gram336
private theorem box27034_6_gram334_checked : box27034_6_gram334.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram328_right = true :=
  Tree.checkToFrom_split_eq box27034_6_gram334_run box27034_6_gram334_left_eq box27034_6_gram334_right_eq box27034_6_gram335_checked box27034_6_gram336_checked

def box27034_6_gram328 : Tree 12 := .split 2 0x42966140 0 11 (88120842756980) box27034_6_gram329 box27034_6_gram334
private theorem box27034_6_gram328_checked : box27034_6_gram328.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram327_left = true :=
  Tree.checkToFrom_split_eq box27034_6_gram328_run box27034_6_gram328_left_eq box27034_6_gram328_right_eq box27034_6_gram329_checked box27034_6_gram334_checked

private def box27034_6_gram337_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram327_right.bind (run row27034Orientation.signs 1 0x4296))).map Grid.toRows)
private def box27034_6_gram337_run0 : Option (Grid 12) := box27034_6_gram337_run0Rows.map Grid.ofRows
private theorem box27034_6_gram337_run0_eq : (box27034_6_gram327_right.bind (run row27034Orientation.signs 1 0x4296)) = box27034_6_gram337_run0 := by decide +kernel

private theorem box27034_6_gram337_run : box27034_6_gram327_right.bind (run row27034Orientation.signs 1 0x4296) = box27034_6_gram337_run0 :=
  box27034_6_gram337_run0_eq

private def box27034_6_gram337_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram337_run0 0 0 0 11 (88120842756980) false).map Grid.toRows)
private def box27034_6_gram337_left : Option (Grid 12) := box27034_6_gram337_leftRows.map Grid.ofRows
private theorem box27034_6_gram337_left_eq : splitChild? row27034Orientation.signs box27034_6_gram337_run0 0 0 0 11 (88120842756980) false = box27034_6_gram337_left := by decide +kernel

private def box27034_6_gram337_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram337_run0 0 0 0 11 (88120842756980) true).map Grid.toRows)
private def box27034_6_gram337_right : Option (Grid 12) := box27034_6_gram337_rightRows.map Grid.ofRows
private theorem box27034_6_gram337_right_eq : splitChild? row27034Orientation.signs box27034_6_gram337_run0 0 0 0 11 (88120842756980) true = box27034_6_gram337_right := by decide +kernel

private def box27034_6_gram338_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram337_left.bind (run row27034Orientation.signs 2 0xb430b310))).map Grid.toRows)
private def box27034_6_gram338_run0 : Option (Grid 12) := box27034_6_gram338_run0Rows.map Grid.ofRows
private theorem box27034_6_gram338_run0_eq : (box27034_6_gram337_left.bind (run row27034Orientation.signs 2 0xb430b310)) = box27034_6_gram338_run0 := by decide +kernel

private theorem box27034_6_gram338_run : box27034_6_gram337_left.bind (run row27034Orientation.signs 2 0xb430b310) = box27034_6_gram338_run0 :=
  box27034_6_gram338_run0_eq

private def box27034_6_gram338_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram338_run0 0 0 0 6 (183085206186909) false).map Grid.toRows)
private def box27034_6_gram338_left : Option (Grid 12) := box27034_6_gram338_leftRows.map Grid.ofRows
private theorem box27034_6_gram338_left_eq : splitChild? row27034Orientation.signs box27034_6_gram338_run0 0 0 0 6 (183085206186909) false = box27034_6_gram338_left := by decide +kernel

private def box27034_6_gram338_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram338_run0 0 0 0 6 (183085206186909) true).map Grid.toRows)
private def box27034_6_gram338_right : Option (Grid 12) := box27034_6_gram338_rightRows.map Grid.ofRows
private theorem box27034_6_gram338_right_eq : splitChild? row27034Orientation.signs box27034_6_gram338_run0 0 0 0 6 (183085206186909) true = box27034_6_gram338_right := by decide +kernel

private def box27034_6_gram339_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram338_left.bind (run row27034Orientation.signs 9 0x4296926464b042b0b460b463b26063406310))).map Grid.toRows)
private def box27034_6_gram339_run0 : Option (Grid 12) := box27034_6_gram339_run0Rows.map Grid.ofRows
private theorem box27034_6_gram339_run0_eq : (box27034_6_gram338_left.bind (run row27034Orientation.signs 9 0x4296926464b042b0b460b463b26063406310)) = box27034_6_gram339_run0 := by decide +kernel

private theorem box27034_6_gram339_run : box27034_6_gram338_left.bind (run row27034Orientation.signs 9 0x4296926464b042b0b460b463b26063406310) = box27034_6_gram339_run0 :=
  box27034_6_gram339_run0_eq

def box27034_6_gram339 : Tree 12 := .close 9 0x4296926464b042b0b460b463b26063406310
private theorem box27034_6_gram339_checked : box27034_6_gram339.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram338_left = true :=
  Tree.checkToFrom_close_eq box27034_6_gram339_run (by decide +kernel)

private def box27034_6_gram340_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram338_right.bind (run row27034Orientation.signs 10 0x6240642060b242b0b460b260b410b16061406120))).map Grid.toRows)
private def box27034_6_gram340_run0 : Option (Grid 12) := box27034_6_gram340_run0Rows.map Grid.ofRows
private theorem box27034_6_gram340_run0_eq : (box27034_6_gram338_right.bind (run row27034Orientation.signs 10 0x6240642060b242b0b460b260b410b16061406120)) = box27034_6_gram340_run0 := by decide +kernel

private theorem box27034_6_gram340_run : box27034_6_gram338_right.bind (run row27034Orientation.signs 10 0x6240642060b242b0b460b260b410b16061406120) = box27034_6_gram340_run0 :=
  box27034_6_gram340_run0_eq

def box27034_6_gram340 : Tree 12 := .close 10 0x6240642060b242b0b460b260b410b16061406120
private theorem box27034_6_gram340_checked : box27034_6_gram340.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram338_right = true :=
  Tree.checkToFrom_close_eq box27034_6_gram340_run (by decide +kernel)

def box27034_6_gram338 : Tree 12 := .split 2 0xb430b310 0 6 (183085206186909) box27034_6_gram339 box27034_6_gram340
private theorem box27034_6_gram338_checked : box27034_6_gram338.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram337_left = true :=
  Tree.checkToFrom_split_eq box27034_6_gram338_run box27034_6_gram338_left_eq box27034_6_gram338_right_eq box27034_6_gram339_checked box27034_6_gram340_checked

private def box27034_6_gram341_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram337_right.bind (run row27034Orientation.signs 6 0x42604231421021b0b260b430))).map Grid.toRows)
private def box27034_6_gram341_run0 : Option (Grid 12) := box27034_6_gram341_run0Rows.map Grid.ofRows
private theorem box27034_6_gram341_run0_eq : (box27034_6_gram337_right.bind (run row27034Orientation.signs 6 0x42604231421021b0b260b430)) = box27034_6_gram341_run0 := by decide +kernel

private theorem box27034_6_gram341_run : box27034_6_gram337_right.bind (run row27034Orientation.signs 6 0x42604231421021b0b260b430) = box27034_6_gram341_run0 :=
  box27034_6_gram341_run0_eq

private def box27034_6_gram341_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram341_run0 0 0 0 6 (183085206186909) false).map Grid.toRows)
private def box27034_6_gram341_left : Option (Grid 12) := box27034_6_gram341_leftRows.map Grid.ofRows
private theorem box27034_6_gram341_left_eq : splitChild? row27034Orientation.signs box27034_6_gram341_run0 0 0 0 6 (183085206186909) false = box27034_6_gram341_left := by decide +kernel

private def box27034_6_gram341_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram341_run0 0 0 0 6 (183085206186909) true).map Grid.toRows)
private def box27034_6_gram341_right : Option (Grid 12) := box27034_6_gram341_rightRows.map Grid.ofRows
private theorem box27034_6_gram341_right_eq : splitChild? row27034Orientation.signs box27034_6_gram341_run0 0 0 0 6 (183085206186909) true = box27034_6_gram341_right := by decide +kernel

private def box27034_6_gram342_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram341_left.bind (run row27034Orientation.signs 5 0x604242b0b460b2604260))).map Grid.toRows)
private def box27034_6_gram342_run0 : Option (Grid 12) := box27034_6_gram342_run0Rows.map Grid.ofRows
private theorem box27034_6_gram342_run0_eq : (box27034_6_gram341_left.bind (run row27034Orientation.signs 5 0x604242b0b460b2604260)) = box27034_6_gram342_run0 := by decide +kernel

private theorem box27034_6_gram342_run : box27034_6_gram341_left.bind (run row27034Orientation.signs 5 0x604242b0b460b2604260) = box27034_6_gram342_run0 :=
  box27034_6_gram342_run0_eq

def box27034_6_gram342 : Tree 12 := .close 5 0x604242b0b460b2604260
private theorem box27034_6_gram342_checked : box27034_6_gram342.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram341_left = true :=
  Tree.checkToFrom_close_eq box27034_6_gram342_run (by decide +kernel)

private def box27034_6_gram343_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram341_right.bind (run row27034Orientation.signs 4 0x6420429692646420))).map Grid.toRows)
private def box27034_6_gram343_run0 : Option (Grid 12) := box27034_6_gram343_run0Rows.map Grid.ofRows
private theorem box27034_6_gram343_run0_eq : (box27034_6_gram341_right.bind (run row27034Orientation.signs 4 0x6420429692646420)) = box27034_6_gram343_run0 := by decide +kernel

private theorem box27034_6_gram343_run : box27034_6_gram341_right.bind (run row27034Orientation.signs 4 0x6420429692646420) = box27034_6_gram343_run0 :=
  box27034_6_gram343_run0_eq

def box27034_6_gram343 : Tree 12 := .close 4 0x6420429692646420
private theorem box27034_6_gram343_checked : box27034_6_gram343.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram341_right = true :=
  Tree.checkToFrom_close_eq box27034_6_gram343_run (by decide +kernel)

def box27034_6_gram341 : Tree 12 := .split 6 0x42604231421021b0b260b430 0 6 (183085206186909) box27034_6_gram342 box27034_6_gram343
private theorem box27034_6_gram341_checked : box27034_6_gram341.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram337_right = true :=
  Tree.checkToFrom_split_eq box27034_6_gram341_run box27034_6_gram341_left_eq box27034_6_gram341_right_eq box27034_6_gram342_checked box27034_6_gram343_checked

def box27034_6_gram337 : Tree 12 := .split 1 0x4296 0 11 (88120842756980) box27034_6_gram338 box27034_6_gram341
private theorem box27034_6_gram337_checked : box27034_6_gram337.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram327_right = true :=
  Tree.checkToFrom_split_eq box27034_6_gram337_run box27034_6_gram337_left_eq box27034_6_gram337_right_eq box27034_6_gram338_checked box27034_6_gram341_checked

def box27034_6_gram327 : Tree 12 := .split 1 0x6120 4 6 (-66641564686245) box27034_6_gram328 box27034_6_gram337
private theorem box27034_6_gram327_checked : box27034_6_gram327.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram315_right = true :=
  Tree.checkToFrom_split_eq box27034_6_gram327_run box27034_6_gram327_left_eq box27034_6_gram327_right_eq box27034_6_gram328_checked box27034_6_gram337_checked

def box27034_6_gram315 : Tree 12 := .split 0 0x0 0 6 (159796477886776) box27034_6_gram316 box27034_6_gram327
private theorem box27034_6_gram315_checked : box27034_6_gram315.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram285_right = true :=
  Tree.checkToFrom_split_eq box27034_6_gram315_run box27034_6_gram315_left_eq box27034_6_gram315_right_eq box27034_6_gram316_checked box27034_6_gram327_checked

def box27034_6_gram285 : Tree 12 := .split 0 0x0 0 11 (64470224410968) box27034_6_gram286 box27034_6_gram315
theorem box27034_6_gram285_checked : box27034_6_gram285.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram209_right = true :=
  Tree.checkToFrom_split_eq box27034_6_gram285_run box27034_6_gram285_left_eq box27034_6_gram285_right_eq box27034_6_gram286_checked box27034_6_gram315_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
