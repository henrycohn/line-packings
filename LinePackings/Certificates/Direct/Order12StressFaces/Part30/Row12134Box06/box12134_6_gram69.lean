module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12134Box06.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12134Box06.Bounds

/-! # Gram checks for row 12134 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12134_6_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_6_gram43_right.bind (run row12134Orientation.signs 2 0x95ba91a4))).map Grid.toRows)
private def box12134_6_gram69_run0 : Option (Grid 12) := box12134_6_gram69_run0Rows.map Grid.ofRows
private theorem box12134_6_gram69_run0_eq : (box12134_6_gram43_right.bind (run row12134Orientation.signs 2 0x95ba91a4)) = box12134_6_gram69_run0 := by decide +kernel

private theorem box12134_6_gram69_run : box12134_6_gram43_right.bind (run row12134Orientation.signs 2 0x95ba91a4) = box12134_6_gram69_run0 :=
  box12134_6_gram69_run0_eq

private def box12134_6_gram69_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_6_gram69_run0 0 0 3 10 (-66641564686245) false).map Grid.toRows)
private def box12134_6_gram69_left : Option (Grid 12) := box12134_6_gram69_leftRows.map Grid.ofRows
private theorem box12134_6_gram69_left_eq : splitChild? row12134Orientation.signs box12134_6_gram69_run0 0 0 3 10 (-66641564686245) false = box12134_6_gram69_left := by decide +kernel

private def box12134_6_gram69_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_6_gram69_run0 0 0 3 10 (-66641564686245) true).map Grid.toRows)
private def box12134_6_gram69_right : Option (Grid 12) := box12134_6_gram69_rightRows.map Grid.ofRows
private theorem box12134_6_gram69_right_eq : splitChild? row12134Orientation.signs box12134_6_gram69_run0 0 0 3 10 (-66641564686245) true = box12134_6_gram69_right := by decide +kernel

private def box12134_6_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_6_gram69_left.bind (run row12134Orientation.signs 1 0xb3a7))).map Grid.toRows)
private def box12134_6_gram70_run0 : Option (Grid 12) := box12134_6_gram70_run0Rows.map Grid.ofRows
private theorem box12134_6_gram70_run0_eq : (box12134_6_gram69_left.bind (run row12134Orientation.signs 1 0xb3a7)) = box12134_6_gram70_run0 := by decide +kernel

private theorem box12134_6_gram70_run : box12134_6_gram69_left.bind (run row12134Orientation.signs 1 0xb3a7) = box12134_6_gram70_run0 :=
  box12134_6_gram70_run0_eq

private def box12134_6_gram70_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_6_gram70_run0 0 0 9 10 (159796477886776) false).map Grid.toRows)
private def box12134_6_gram70_left : Option (Grid 12) := box12134_6_gram70_leftRows.map Grid.ofRows
private theorem box12134_6_gram70_left_eq : splitChild? row12134Orientation.signs box12134_6_gram70_run0 0 0 9 10 (159796477886776) false = box12134_6_gram70_left := by decide +kernel

private def box12134_6_gram70_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_6_gram70_run0 0 0 9 10 (159796477886776) true).map Grid.toRows)
private def box12134_6_gram70_right : Option (Grid 12) := box12134_6_gram70_rightRows.map Grid.ofRows
private theorem box12134_6_gram70_right_eq : splitChild? row12134Orientation.signs box12134_6_gram70_run0 0 0 9 10 (159796477886776) true = box12134_6_gram70_right := by decide +kernel

private def box12134_6_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_6_gram70_left.bind (run row12134Orientation.signs 2 0x97bab4a9))).map Grid.toRows)
private def box12134_6_gram71_run0 : Option (Grid 12) := box12134_6_gram71_run0Rows.map Grid.ofRows
private theorem box12134_6_gram71_run0_eq : (box12134_6_gram70_left.bind (run row12134Orientation.signs 2 0x97bab4a9)) = box12134_6_gram71_run0 := by decide +kernel

private theorem box12134_6_gram71_run : box12134_6_gram70_left.bind (run row12134Orientation.signs 2 0x97bab4a9) = box12134_6_gram71_run0 :=
  box12134_6_gram71_run0_eq

private def box12134_6_gram71_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_6_gram71_run0 0 0 3 9 (66641564686244) false).map Grid.toRows)
private def box12134_6_gram71_left : Option (Grid 12) := box12134_6_gram71_leftRows.map Grid.ofRows
private theorem box12134_6_gram71_left_eq : splitChild? row12134Orientation.signs box12134_6_gram71_run0 0 0 3 9 (66641564686244) false = box12134_6_gram71_left := by decide +kernel

private def box12134_6_gram71_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_6_gram71_run0 0 0 3 9 (66641564686244) true).map Grid.toRows)
private def box12134_6_gram71_right : Option (Grid 12) := box12134_6_gram71_rightRows.map Grid.ofRows
private theorem box12134_6_gram71_right_eq : splitChild? row12134Orientation.signs box12134_6_gram71_run0 0 0 3 9 (66641564686244) true = box12134_6_gram71_right := by decide +kernel

private def box12134_6_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_6_gram71_left.bind (run row12134Orientation.signs 13 0x43bab39443bab39443bab39443bab39443bab39443bab3985398))).map Grid.toRows)
private def box12134_6_gram72_run0 : Option (Grid 12) := box12134_6_gram72_run0Rows.map Grid.ofRows
private theorem box12134_6_gram72_run0_eq : (box12134_6_gram71_left.bind (run row12134Orientation.signs 13 0x43bab39443bab39443bab39443bab39443bab39443bab3985398)) = box12134_6_gram72_run0 := by decide +kernel

private theorem box12134_6_gram72_run : box12134_6_gram71_left.bind (run row12134Orientation.signs 13 0x43bab39443bab39443bab39443bab39443bab39443bab3985398) = box12134_6_gram72_run0 :=
  box12134_6_gram72_run0_eq

private def box12134_6_gram72_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_6_gram72_run0 0 0 3 9 (43352836386111) false).map Grid.toRows)
private def box12134_6_gram72_left : Option (Grid 12) := box12134_6_gram72_leftRows.map Grid.ofRows
private theorem box12134_6_gram72_left_eq : splitChild? row12134Orientation.signs box12134_6_gram72_run0 0 0 3 9 (43352836386111) false = box12134_6_gram72_left := by decide +kernel

private def box12134_6_gram72_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_6_gram72_run0 0 0 3 9 (43352836386111) true).map Grid.toRows)
private def box12134_6_gram72_right : Option (Grid 12) := box12134_6_gram72_rightRows.map Grid.ofRows
private theorem box12134_6_gram72_right_eq : splitChild? row12134Orientation.signs box12134_6_gram72_run0 0 0 3 9 (43352836386111) true = box12134_6_gram72_right := by decide +kernel

private def box12134_6_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_6_gram72_left.bind (run row12134Orientation.signs 19 0x40a3a07340314310a3b943b9b4a8b3a7b765b39484937083403143ba43b975a8b39487a3a893))).map Grid.toRows)
private def box12134_6_gram73_run0 : Option (Grid 12) := box12134_6_gram73_run0Rows.map Grid.ofRows
private theorem box12134_6_gram73_run0_eq : (box12134_6_gram72_left.bind (run row12134Orientation.signs 19 0x40a3a07340314310a3b943b9b4a8b3a7b765b39484937083403143ba43b975a8b39487a3a893)) = box12134_6_gram73_run0 := by decide +kernel

private theorem box12134_6_gram73_run : box12134_6_gram72_left.bind (run row12134Orientation.signs 19 0x40a3a07340314310a3b943b9b4a8b3a7b765b39484937083403143ba43b975a8b39487a3a893) = box12134_6_gram73_run0 :=
  box12134_6_gram73_run0_eq

def box12134_6_gram73 : Tree 12 := .close 19 0x40a3a07340314310a3b943b9b4a8b3a7b765b39484937083403143ba43b975a8b39487a3a893
private theorem box12134_6_gram73_checked : box12134_6_gram73.checkToFrom row12134Orientation.signs (fun _ => false) box12134_6_gram72_left = true :=
  Tree.checkToFrom_close_eq box12134_6_gram73_run (by decide +kernel)

private def box12134_6_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_6_gram72_right.bind (run row12134Orientation.signs 2 0x43bab394))).map Grid.toRows)
private def box12134_6_gram74_run0 : Option (Grid 12) := box12134_6_gram74_run0Rows.map Grid.ofRows
private theorem box12134_6_gram74_run0_eq : (box12134_6_gram72_right.bind (run row12134Orientation.signs 2 0x43bab394)) = box12134_6_gram74_run0 := by decide +kernel

private theorem box12134_6_gram74_run : box12134_6_gram72_right.bind (run row12134Orientation.signs 2 0x43bab394) = box12134_6_gram74_run0 :=
  box12134_6_gram74_run0_eq

private def box12134_6_gram74_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_6_gram74_run0 0 0 3 10 (-89930292986378) false).map Grid.toRows)
private def box12134_6_gram74_left : Option (Grid 12) := box12134_6_gram74_leftRows.map Grid.ofRows
private theorem box12134_6_gram74_left_eq : splitChild? row12134Orientation.signs box12134_6_gram74_run0 0 0 3 10 (-89930292986378) false = box12134_6_gram74_left := by decide +kernel

private def box12134_6_gram74_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_6_gram74_run0 0 0 3 10 (-89930292986378) true).map Grid.toRows)
private def box12134_6_gram74_right : Option (Grid 12) := box12134_6_gram74_rightRows.map Grid.ofRows
private theorem box12134_6_gram74_right_eq : splitChild? row12134Orientation.signs box12134_6_gram74_run0 0 0 3 10 (-89930292986378) true = box12134_6_gram74_right := by decide +kernel

private def box12134_6_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_6_gram74_left.bind (run row12134Orientation.signs 15 0xa3b9b3a993a7a397b39497a343ba43a9a397b39497a3978343ba87a3a893))).map Grid.toRows)
private def box12134_6_gram75_run0 : Option (Grid 12) := box12134_6_gram75_run0Rows.map Grid.ofRows
private theorem box12134_6_gram75_run0_eq : (box12134_6_gram74_left.bind (run row12134Orientation.signs 15 0xa3b9b3a993a7a397b39497a343ba43a9a397b39497a3978343ba87a3a893)) = box12134_6_gram75_run0 := by decide +kernel

private theorem box12134_6_gram75_run : box12134_6_gram74_left.bind (run row12134Orientation.signs 15 0xa3b9b3a993a7a397b39497a343ba43a9a397b39497a3978343ba87a3a893) = box12134_6_gram75_run0 :=
  box12134_6_gram75_run0_eq

def box12134_6_gram75 : Tree 12 := .close 15 0xa3b9b3a993a7a397b39497a343ba43a9a397b39497a3978343ba87a3a893
private theorem box12134_6_gram75_checked : box12134_6_gram75.checkToFrom row12134Orientation.signs (fun _ => false) box12134_6_gram74_left = true :=
  Tree.checkToFrom_close_eq box12134_6_gram75_run (by decide +kernel)

private def box12134_6_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_6_gram74_right.bind (run row12134Orientation.signs 7 0x304143b943a9b3a7b765b39475a3))).map Grid.toRows)
private def box12134_6_gram76_run0 : Option (Grid 12) := box12134_6_gram76_run0Rows.map Grid.ofRows
private theorem box12134_6_gram76_run0_eq : (box12134_6_gram74_right.bind (run row12134Orientation.signs 7 0x304143b943a9b3a7b765b39475a3)) = box12134_6_gram76_run0 := by decide +kernel

private theorem box12134_6_gram76_run : box12134_6_gram74_right.bind (run row12134Orientation.signs 7 0x304143b943a9b3a7b765b39475a3) = box12134_6_gram76_run0 :=
  box12134_6_gram76_run0_eq

def box12134_6_gram76 : Tree 12 := .close 7 0x304143b943a9b3a7b765b39475a3
private theorem box12134_6_gram76_checked : box12134_6_gram76.checkToFrom row12134Orientation.signs (fun _ => false) box12134_6_gram74_right = true :=
  Tree.checkToFrom_close_eq box12134_6_gram76_run (by decide +kernel)

def box12134_6_gram74 : Tree 12 := .split 2 0x43bab394 3 10 (-89930292986378) box12134_6_gram75 box12134_6_gram76
private theorem box12134_6_gram74_checked : box12134_6_gram74.checkToFrom row12134Orientation.signs (fun _ => false) box12134_6_gram72_right = true :=
  Tree.checkToFrom_split_eq box12134_6_gram74_run box12134_6_gram74_left_eq box12134_6_gram74_right_eq box12134_6_gram75_checked box12134_6_gram76_checked

def box12134_6_gram72 : Tree 12 := .split 13 0x43bab39443bab39443bab39443bab39443bab39443bab3985398 3 9 (43352836386111) box12134_6_gram73 box12134_6_gram74
private theorem box12134_6_gram72_checked : box12134_6_gram72.checkToFrom row12134Orientation.signs (fun _ => false) box12134_6_gram71_left = true :=
  Tree.checkToFrom_split_eq box12134_6_gram72_run box12134_6_gram72_left_eq box12134_6_gram72_right_eq box12134_6_gram73_checked box12134_6_gram74_checked

private theorem box12134_6_gram77_run : box12134_6_gram71_right.bind (run row12134Orientation.signs 0 0x0) = box12134_6_gram71_right :=
  run_from_zero row12134Orientation.signs 0 box12134_6_gram71_right

private def box12134_6_gram77_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_6_gram71_right 0 0 3 9 (89930292986377) false).map Grid.toRows)
private def box12134_6_gram77_left : Option (Grid 12) := box12134_6_gram77_leftRows.map Grid.ofRows
private theorem box12134_6_gram77_left_eq : splitChild? row12134Orientation.signs box12134_6_gram71_right 0 0 3 9 (89930292986377) false = box12134_6_gram77_left := by decide +kernel

private def box12134_6_gram77_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_6_gram71_right 0 0 3 9 (89930292986377) true).map Grid.toRows)
private def box12134_6_gram77_right : Option (Grid 12) := box12134_6_gram77_rightRows.map Grid.ofRows
private theorem box12134_6_gram77_right_eq : splitChild? row12134Orientation.signs box12134_6_gram71_right 0 0 3 9 (89930292986377) true = box12134_6_gram77_right := by decide +kernel

private theorem box12134_6_gram78_run : box12134_6_gram77_left.bind (run row12134Orientation.signs 0 0x0) = box12134_6_gram77_left :=
  run_from_zero row12134Orientation.signs 0 box12134_6_gram77_left

private def box12134_6_gram78_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_6_gram77_left 0 0 3 10 (-89930292986378) false).map Grid.toRows)
private def box12134_6_gram78_left : Option (Grid 12) := box12134_6_gram78_leftRows.map Grid.ofRows
private theorem box12134_6_gram78_left_eq : splitChild? row12134Orientation.signs box12134_6_gram77_left 0 0 3 10 (-89930292986378) false = box12134_6_gram78_left := by decide +kernel

private def box12134_6_gram78_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_6_gram77_left 0 0 3 10 (-89930292986378) true).map Grid.toRows)
private def box12134_6_gram78_right : Option (Grid 12) := box12134_6_gram78_rightRows.map Grid.ofRows
private theorem box12134_6_gram78_right_eq : splitChild? row12134Orientation.signs box12134_6_gram77_left 0 0 3 10 (-89930292986378) true = box12134_6_gram78_right := by decide +kernel

private def box12134_6_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_6_gram78_left.bind (run row12134Orientation.signs 1 0x43ba))).map Grid.toRows)
private def box12134_6_gram79_run0 : Option (Grid 12) := box12134_6_gram79_run0Rows.map Grid.ofRows
private theorem box12134_6_gram79_run0_eq : (box12134_6_gram78_left.bind (run row12134Orientation.signs 1 0x43ba)) = box12134_6_gram79_run0 := by decide +kernel

private theorem box12134_6_gram79_run : box12134_6_gram78_left.bind (run row12134Orientation.signs 1 0x43ba) = box12134_6_gram79_run0 :=
  box12134_6_gram79_run0_eq

private def box12134_6_gram79_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_6_gram79_run0 0 0 9 10 (136507749586643) false).map Grid.toRows)
private def box12134_6_gram79_left : Option (Grid 12) := box12134_6_gram79_leftRows.map Grid.ofRows
private theorem box12134_6_gram79_left_eq : splitChild? row12134Orientation.signs box12134_6_gram79_run0 0 0 9 10 (136507749586643) false = box12134_6_gram79_left := by decide +kernel

private def box12134_6_gram79_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_6_gram79_run0 0 0 9 10 (136507749586643) true).map Grid.toRows)
private def box12134_6_gram79_right : Option (Grid 12) := box12134_6_gram79_rightRows.map Grid.ofRows
private theorem box12134_6_gram79_right_eq : splitChild? row12134Orientation.signs box12134_6_gram79_run0 0 0 9 10 (136507749586643) true = box12134_6_gram79_right := by decide +kernel

private def box12134_6_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_6_gram79_left.bind (run row12134Orientation.signs 5 0x304143b9b4a943a9b394))).map Grid.toRows)
private def box12134_6_gram80_run0 : Option (Grid 12) := box12134_6_gram80_run0Rows.map Grid.ofRows
private theorem box12134_6_gram80_run0_eq : (box12134_6_gram79_left.bind (run row12134Orientation.signs 5 0x304143b9b4a943a9b394)) = box12134_6_gram80_run0 := by decide +kernel

private theorem box12134_6_gram80_run : box12134_6_gram79_left.bind (run row12134Orientation.signs 5 0x304143b9b4a943a9b394) = box12134_6_gram80_run0 :=
  box12134_6_gram80_run0_eq

def box12134_6_gram80 : Tree 12 := .close 5 0x304143b9b4a943a9b394
private theorem box12134_6_gram80_checked : box12134_6_gram80.checkToFrom row12134Orientation.signs (fun _ => false) box12134_6_gram79_left = true :=
  Tree.checkToFrom_close_eq box12134_6_gram80_run (by decide +kernel)

private def box12134_6_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_6_gram79_right.bind (run row12134Orientation.signs 9 0x7194917497a397839183817391a487a3a893))).map Grid.toRows)
private def box12134_6_gram81_run0 : Option (Grid 12) := box12134_6_gram81_run0Rows.map Grid.ofRows
private theorem box12134_6_gram81_run0_eq : (box12134_6_gram79_right.bind (run row12134Orientation.signs 9 0x7194917497a397839183817391a487a3a893)) = box12134_6_gram81_run0 := by decide +kernel

private theorem box12134_6_gram81_run : box12134_6_gram79_right.bind (run row12134Orientation.signs 9 0x7194917497a397839183817391a487a3a893) = box12134_6_gram81_run0 :=
  box12134_6_gram81_run0_eq

def box12134_6_gram81 : Tree 12 := .close 9 0x7194917497a397839183817391a487a3a893
private theorem box12134_6_gram81_checked : box12134_6_gram81.checkToFrom row12134Orientation.signs (fun _ => false) box12134_6_gram79_right = true :=
  Tree.checkToFrom_close_eq box12134_6_gram81_run (by decide +kernel)

def box12134_6_gram79 : Tree 12 := .split 1 0x43ba 9 10 (136507749586643) box12134_6_gram80 box12134_6_gram81
private theorem box12134_6_gram79_checked : box12134_6_gram79.checkToFrom row12134Orientation.signs (fun _ => false) box12134_6_gram78_left = true :=
  Tree.checkToFrom_split_eq box12134_6_gram79_run box12134_6_gram79_left_eq box12134_6_gram79_right_eq box12134_6_gram80_checked box12134_6_gram81_checked

private def box12134_6_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_6_gram78_right.bind (run row12134Orientation.signs 9 0xa3b9b3a9b394431040314310403143a9b3a7))).map Grid.toRows)
private def box12134_6_gram82_run0 : Option (Grid 12) := box12134_6_gram82_run0Rows.map Grid.ofRows
private theorem box12134_6_gram82_run0_eq : (box12134_6_gram78_right.bind (run row12134Orientation.signs 9 0xa3b9b3a9b394431040314310403143a9b3a7)) = box12134_6_gram82_run0 := by decide +kernel

private theorem box12134_6_gram82_run : box12134_6_gram78_right.bind (run row12134Orientation.signs 9 0xa3b9b3a9b394431040314310403143a9b3a7) = box12134_6_gram82_run0 :=
  box12134_6_gram82_run0_eq

def box12134_6_gram82 : Tree 12 := .close 9 0xa3b9b3a9b394431040314310403143a9b3a7
private theorem box12134_6_gram82_checked : box12134_6_gram82.checkToFrom row12134Orientation.signs (fun _ => false) box12134_6_gram78_right = true :=
  Tree.checkToFrom_close_eq box12134_6_gram82_run (by decide +kernel)

def box12134_6_gram78 : Tree 12 := .split 0 0x0 3 10 (-89930292986378) box12134_6_gram79 box12134_6_gram82
private theorem box12134_6_gram78_checked : box12134_6_gram78.checkToFrom row12134Orientation.signs (fun _ => false) box12134_6_gram77_left = true :=
  Tree.checkToFrom_split_eq box12134_6_gram78_run box12134_6_gram78_left_eq box12134_6_gram78_right_eq box12134_6_gram79_checked box12134_6_gram82_checked

private def box12134_6_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_6_gram77_right.bind (run row12134Orientation.signs 1 0x8193))).map Grid.toRows)
private def box12134_6_gram83_run0 : Option (Grid 12) := box12134_6_gram83_run0Rows.map Grid.ofRows
private theorem box12134_6_gram83_run0_eq : (box12134_6_gram77_right.bind (run row12134Orientation.signs 1 0x8193)) = box12134_6_gram83_run0 := by decide +kernel

private theorem box12134_6_gram83_run : box12134_6_gram77_right.bind (run row12134Orientation.signs 1 0x8193) = box12134_6_gram83_run0 :=
  box12134_6_gram83_run0_eq

private def box12134_6_gram83_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_6_gram83_run0 0 0 3 10 (-89930292986378) false).map Grid.toRows)
private def box12134_6_gram83_left : Option (Grid 12) := box12134_6_gram83_leftRows.map Grid.ofRows
private theorem box12134_6_gram83_left_eq : splitChild? row12134Orientation.signs box12134_6_gram83_run0 0 0 3 10 (-89930292986378) false = box12134_6_gram83_left := by decide +kernel

private def box12134_6_gram83_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_6_gram83_run0 0 0 3 10 (-89930292986378) true).map Grid.toRows)
private def box12134_6_gram83_right : Option (Grid 12) := box12134_6_gram83_rightRows.map Grid.ofRows
private theorem box12134_6_gram83_right_eq : splitChild? row12134Orientation.signs box12134_6_gram83_run0 0 0 3 10 (-89930292986378) true = box12134_6_gram83_right := by decide +kernel

private def box12134_6_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_6_gram83_left.bind (run row12134Orientation.signs 22 0xa183a871874181a0a89090a4a031403143bab39490a38493a093a073903143baa19491837083817387a3a893))).map Grid.toRows)
private def box12134_6_gram84_run0 : Option (Grid 12) := box12134_6_gram84_run0Rows.map Grid.ofRows
private theorem box12134_6_gram84_run0_eq : (box12134_6_gram83_left.bind (run row12134Orientation.signs 22 0xa183a871874181a0a89090a4a031403143bab39490a38493a093a073903143baa19491837083817387a3a893)) = box12134_6_gram84_run0 := by decide +kernel

private theorem box12134_6_gram84_run : box12134_6_gram83_left.bind (run row12134Orientation.signs 22 0xa183a871874181a0a89090a4a031403143bab39490a38493a093a073903143baa19491837083817387a3a893) = box12134_6_gram84_run0 :=
  box12134_6_gram84_run0_eq

def box12134_6_gram84 : Tree 12 := .close 22 0xa183a871874181a0a89090a4a031403143bab39490a38493a093a073903143baa19491837083817387a3a893
private theorem box12134_6_gram84_checked : box12134_6_gram84.checkToFrom row12134Orientation.signs (fun _ => false) box12134_6_gram83_left = true :=
  Tree.checkToFrom_close_eq box12134_6_gram84_run (by decide +kernel)

private def box12134_6_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_6_gram83_right.bind (run row12134Orientation.signs 27 0x304143988471819391a4a130a09490a3a093a07390a470848493a0934031431090a4a0734031431070838173403143ba43a987a3a893))).map Grid.toRows)
private def box12134_6_gram85_run0 : Option (Grid 12) := box12134_6_gram85_run0Rows.map Grid.ofRows
private theorem box12134_6_gram85_run0_eq : (box12134_6_gram83_right.bind (run row12134Orientation.signs 27 0x304143988471819391a4a130a09490a3a093a07390a470848493a0934031431090a4a0734031431070838173403143ba43a987a3a893)) = box12134_6_gram85_run0 := by decide +kernel

private theorem box12134_6_gram85_run : box12134_6_gram83_right.bind (run row12134Orientation.signs 27 0x304143988471819391a4a130a09490a3a093a07390a470848493a0934031431090a4a0734031431070838173403143ba43a987a3a893) = box12134_6_gram85_run0 :=
  box12134_6_gram85_run0_eq

def box12134_6_gram85 : Tree 12 := .close 27 0x304143988471819391a4a130a09490a3a093a07390a470848493a0934031431090a4a0734031431070838173403143ba43a987a3a893
private theorem box12134_6_gram85_checked : box12134_6_gram85.checkToFrom row12134Orientation.signs (fun _ => false) box12134_6_gram83_right = true :=
  Tree.checkToFrom_close_eq box12134_6_gram85_run (by decide +kernel)

def box12134_6_gram83 : Tree 12 := .split 1 0x8193 3 10 (-89930292986378) box12134_6_gram84 box12134_6_gram85
private theorem box12134_6_gram83_checked : box12134_6_gram83.checkToFrom row12134Orientation.signs (fun _ => false) box12134_6_gram77_right = true :=
  Tree.checkToFrom_split_eq box12134_6_gram83_run box12134_6_gram83_left_eq box12134_6_gram83_right_eq box12134_6_gram84_checked box12134_6_gram85_checked

def box12134_6_gram77 : Tree 12 := .split 0 0x0 3 9 (89930292986377) box12134_6_gram78 box12134_6_gram83
private theorem box12134_6_gram77_checked : box12134_6_gram77.checkToFrom row12134Orientation.signs (fun _ => false) box12134_6_gram71_right = true :=
  Tree.checkToFrom_split_eq box12134_6_gram77_run box12134_6_gram77_left_eq box12134_6_gram77_right_eq box12134_6_gram78_checked box12134_6_gram83_checked

def box12134_6_gram71 : Tree 12 := .split 2 0x97bab4a9 3 9 (66641564686244) box12134_6_gram72 box12134_6_gram77
private theorem box12134_6_gram71_checked : box12134_6_gram71.checkToFrom row12134Orientation.signs (fun _ => false) box12134_6_gram70_left = true :=
  Tree.checkToFrom_split_eq box12134_6_gram71_run box12134_6_gram71_left_eq box12134_6_gram71_right_eq box12134_6_gram72_checked box12134_6_gram77_checked

private def box12134_6_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_6_gram70_right.bind (run row12134Orientation.signs 19 0xa8959580903150989174903197ba97a8b76575b487a3a89595ba84ba54ba54b9b4a991a4a194))).map Grid.toRows)
private def box12134_6_gram86_run0 : Option (Grid 12) := box12134_6_gram86_run0Rows.map Grid.ofRows
private theorem box12134_6_gram86_run0_eq : (box12134_6_gram70_right.bind (run row12134Orientation.signs 19 0xa8959580903150989174903197ba97a8b76575b487a3a89595ba84ba54ba54b9b4a991a4a194)) = box12134_6_gram86_run0 := by decide +kernel

private theorem box12134_6_gram86_run : box12134_6_gram70_right.bind (run row12134Orientation.signs 19 0xa8959580903150989174903197ba97a8b76575b487a3a89595ba84ba54ba54b9b4a991a4a194) = box12134_6_gram86_run0 :=
  box12134_6_gram86_run0_eq

private def box12134_6_gram86_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_6_gram86_run0 0 0 3 9 (66641564686244) false).map Grid.toRows)
private def box12134_6_gram86_left : Option (Grid 12) := box12134_6_gram86_leftRows.map Grid.ofRows
private theorem box12134_6_gram86_left_eq : splitChild? row12134Orientation.signs box12134_6_gram86_run0 0 0 3 9 (66641564686244) false = box12134_6_gram86_left := by decide +kernel

private def box12134_6_gram86_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_6_gram86_run0 0 0 3 9 (66641564686244) true).map Grid.toRows)
private def box12134_6_gram86_right : Option (Grid 12) := box12134_6_gram86_rightRows.map Grid.ofRows
private theorem box12134_6_gram86_right_eq : splitChild? row12134Orientation.signs box12134_6_gram86_run0 0 0 3 9 (66641564686244) true = box12134_6_gram86_right := by decide +kernel

private def box12134_6_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_6_gram86_left.bind (run row12134Orientation.signs 20 0xa095a9b39580b398b3a7b895b7549031958054b9b4959174978390319580917487a3a89397839031))).map Grid.toRows)
private def box12134_6_gram87_run0 : Option (Grid 12) := box12134_6_gram87_run0Rows.map Grid.ofRows
private theorem box12134_6_gram87_run0_eq : (box12134_6_gram86_left.bind (run row12134Orientation.signs 20 0xa095a9b39580b398b3a7b895b7549031958054b9b4959174978390319580917487a3a89397839031)) = box12134_6_gram87_run0 := by decide +kernel

private theorem box12134_6_gram87_run : box12134_6_gram86_left.bind (run row12134Orientation.signs 20 0xa095a9b39580b398b3a7b895b7549031958054b9b4959174978390319580917487a3a89397839031) = box12134_6_gram87_run0 :=
  box12134_6_gram87_run0_eq

def box12134_6_gram87 : Tree 12 := .close 20 0xa095a9b39580b398b3a7b895b7549031958054b9b4959174978390319580917487a3a89397839031
private theorem box12134_6_gram87_checked : box12134_6_gram87.checkToFrom row12134Orientation.signs (fun _ => false) box12134_6_gram86_left = true :=
  Tree.checkToFrom_close_eq box12134_6_gram87_run (by decide +kernel)

private def box12134_6_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_6_gram86_right.bind (run row12134Orientation.signs 29 0xa09890a4a09490a3a073a08170819031403143104398a894a19481748193a0939183817340818471403143bab3a7b495917487a3819397838173))).map Grid.toRows)
private def box12134_6_gram88_run0 : Option (Grid 12) := box12134_6_gram88_run0Rows.map Grid.ofRows
private theorem box12134_6_gram88_run0_eq : (box12134_6_gram86_right.bind (run row12134Orientation.signs 29 0xa09890a4a09490a3a073a08170819031403143104398a894a19481748193a0939183817340818471403143bab3a7b495917487a3819397838173)) = box12134_6_gram88_run0 := by decide +kernel

private theorem box12134_6_gram88_run : box12134_6_gram86_right.bind (run row12134Orientation.signs 29 0xa09890a4a09490a3a073a08170819031403143104398a894a19481748193a0939183817340818471403143bab3a7b495917487a3819397838173) = box12134_6_gram88_run0 :=
  box12134_6_gram88_run0_eq

def box12134_6_gram88 : Tree 12 := .close 29 0xa09890a4a09490a3a073a08170819031403143104398a894a19481748193a0939183817340818471403143bab3a7b495917487a3819397838173
private theorem box12134_6_gram88_checked : box12134_6_gram88.checkToFrom row12134Orientation.signs (fun _ => false) box12134_6_gram86_right = true :=
  Tree.checkToFrom_close_eq box12134_6_gram88_run (by decide +kernel)

def box12134_6_gram86 : Tree 12 := .split 19 0xa8959580903150989174903197ba97a8b76575b487a3a89595ba84ba54ba54b9b4a991a4a194 3 9 (66641564686244) box12134_6_gram87 box12134_6_gram88
private theorem box12134_6_gram86_checked : box12134_6_gram86.checkToFrom row12134Orientation.signs (fun _ => false) box12134_6_gram70_right = true :=
  Tree.checkToFrom_split_eq box12134_6_gram86_run box12134_6_gram86_left_eq box12134_6_gram86_right_eq box12134_6_gram87_checked box12134_6_gram88_checked

def box12134_6_gram70 : Tree 12 := .split 1 0xb3a7 9 10 (159796477886776) box12134_6_gram71 box12134_6_gram86
private theorem box12134_6_gram70_checked : box12134_6_gram70.checkToFrom row12134Orientation.signs (fun _ => false) box12134_6_gram69_left = true :=
  Tree.checkToFrom_split_eq box12134_6_gram70_run box12134_6_gram70_left_eq box12134_6_gram70_right_eq box12134_6_gram71_checked box12134_6_gram86_checked

private def box12134_6_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_6_gram69_right.bind (run row12134Orientation.signs 1 0xb3a7))).map Grid.toRows)
private def box12134_6_gram89_run0 : Option (Grid 12) := box12134_6_gram89_run0Rows.map Grid.ofRows
private theorem box12134_6_gram89_run0_eq : (box12134_6_gram69_right.bind (run row12134Orientation.signs 1 0xb3a7)) = box12134_6_gram89_run0 := by decide +kernel

private theorem box12134_6_gram89_run : box12134_6_gram69_right.bind (run row12134Orientation.signs 1 0xb3a7) = box12134_6_gram89_run0 :=
  box12134_6_gram89_run0_eq

private def box12134_6_gram89_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_6_gram89_run0 0 0 9 10 (159796477886776) false).map Grid.toRows)
private def box12134_6_gram89_left : Option (Grid 12) := box12134_6_gram89_leftRows.map Grid.ofRows
private theorem box12134_6_gram89_left_eq : splitChild? row12134Orientation.signs box12134_6_gram89_run0 0 0 9 10 (159796477886776) false = box12134_6_gram89_left := by decide +kernel

private def box12134_6_gram89_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_6_gram89_run0 0 0 9 10 (159796477886776) true).map Grid.toRows)
private def box12134_6_gram89_right : Option (Grid 12) := box12134_6_gram89_rightRows.map Grid.ofRows
private theorem box12134_6_gram89_right_eq : splitChild? row12134Orientation.signs box12134_6_gram89_run0 0 0 9 10 (159796477886776) true = box12134_6_gram89_right := by decide +kernel

private def box12134_6_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_6_gram89_left.bind (run row12134Orientation.signs 1 0xb4a9))).map Grid.toRows)
private def box12134_6_gram90_run0 : Option (Grid 12) := box12134_6_gram90_run0Rows.map Grid.ofRows
private theorem box12134_6_gram90_run0_eq : (box12134_6_gram89_left.bind (run row12134Orientation.signs 1 0xb4a9)) = box12134_6_gram90_run0 := by decide +kernel

private theorem box12134_6_gram90_run : box12134_6_gram89_left.bind (run row12134Orientation.signs 1 0xb4a9) = box12134_6_gram90_run0 :=
  box12134_6_gram90_run0_eq

private def box12134_6_gram90_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_6_gram90_run0 0 0 3 9 (66641564686244) false).map Grid.toRows)
private def box12134_6_gram90_left : Option (Grid 12) := box12134_6_gram90_leftRows.map Grid.ofRows
private theorem box12134_6_gram90_left_eq : splitChild? row12134Orientation.signs box12134_6_gram90_run0 0 0 3 9 (66641564686244) false = box12134_6_gram90_left := by decide +kernel

private def box12134_6_gram90_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_6_gram90_run0 0 0 3 9 (66641564686244) true).map Grid.toRows)
private def box12134_6_gram90_right : Option (Grid 12) := box12134_6_gram90_rightRows.map Grid.ofRows
private theorem box12134_6_gram90_right_eq : splitChild? row12134Orientation.signs box12134_6_gram90_run0 0 0 3 9 (66641564686244) true = box12134_6_gram90_right := by decide +kernel

private def box12134_6_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_6_gram90_left.bind (run row12134Orientation.signs 16 0xa3b9b3a7a394b7a3431093baa9b3403143bab3a9b394431040314310403143a9))).map Grid.toRows)
private def box12134_6_gram91_run0 : Option (Grid 12) := box12134_6_gram91_run0Rows.map Grid.ofRows
private theorem box12134_6_gram91_run0_eq : (box12134_6_gram90_left.bind (run row12134Orientation.signs 16 0xa3b9b3a7a394b7a3431093baa9b3403143bab3a9b394431040314310403143a9)) = box12134_6_gram91_run0 := by decide +kernel

private theorem box12134_6_gram91_run : box12134_6_gram90_left.bind (run row12134Orientation.signs 16 0xa3b9b3a7a394b7a3431093baa9b3403143bab3a9b394431040314310403143a9) = box12134_6_gram91_run0 :=
  box12134_6_gram91_run0_eq

def box12134_6_gram91 : Tree 12 := .close 16 0xa3b9b3a7a394b7a3431093baa9b3403143bab3a9b394431040314310403143a9
private theorem box12134_6_gram91_checked : box12134_6_gram91.checkToFrom row12134Orientation.signs (fun _ => false) box12134_6_gram90_left = true :=
  Tree.checkToFrom_close_eq box12134_6_gram91_run (by decide +kernel)

private def box12134_6_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_6_gram90_right.bind (run row12134Orientation.signs 6 0x4031431040314310403143a9))).map Grid.toRows)
private def box12134_6_gram92_run0 : Option (Grid 12) := box12134_6_gram92_run0Rows.map Grid.ofRows
private theorem box12134_6_gram92_run0_eq : (box12134_6_gram90_right.bind (run row12134Orientation.signs 6 0x4031431040314310403143a9)) = box12134_6_gram92_run0 := by decide +kernel

private theorem box12134_6_gram92_run : box12134_6_gram90_right.bind (run row12134Orientation.signs 6 0x4031431040314310403143a9) = box12134_6_gram92_run0 :=
  box12134_6_gram92_run0_eq

private def box12134_6_gram92_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_6_gram92_run0 0 0 3 9 (89930292986377) false).map Grid.toRows)
private def box12134_6_gram92_left : Option (Grid 12) := box12134_6_gram92_leftRows.map Grid.ofRows
private theorem box12134_6_gram92_left_eq : splitChild? row12134Orientation.signs box12134_6_gram92_run0 0 0 3 9 (89930292986377) false = box12134_6_gram92_left := by decide +kernel

private def box12134_6_gram92_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_6_gram92_run0 0 0 3 9 (89930292986377) true).map Grid.toRows)
private def box12134_6_gram92_right : Option (Grid 12) := box12134_6_gram92_rightRows.map Grid.ofRows
private theorem box12134_6_gram92_right_eq : splitChild? row12134Orientation.signs box12134_6_gram92_run0 0 0 3 9 (89930292986377) true = box12134_6_gram92_right := by decide +kernel

private def box12134_6_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_6_gram92_left.bind (run row12134Orientation.signs 6 0xa3b9b3a9b3a7b394a3944310))).map Grid.toRows)
private def box12134_6_gram93_run0 : Option (Grid 12) := box12134_6_gram93_run0Rows.map Grid.ofRows
private theorem box12134_6_gram93_run0_eq : (box12134_6_gram92_left.bind (run row12134Orientation.signs 6 0xa3b9b3a9b3a7b394a3944310)) = box12134_6_gram93_run0 := by decide +kernel

private theorem box12134_6_gram93_run : box12134_6_gram92_left.bind (run row12134Orientation.signs 6 0xa3b9b3a9b3a7b394a3944310) = box12134_6_gram93_run0 :=
  box12134_6_gram93_run0_eq

def box12134_6_gram93 : Tree 12 := .close 6 0xa3b9b3a9b3a7b394a3944310
private theorem box12134_6_gram93_checked : box12134_6_gram93.checkToFrom row12134Orientation.signs (fun _ => false) box12134_6_gram92_left = true :=
  Tree.checkToFrom_close_eq box12134_6_gram93_run (by decide +kernel)

private def box12134_6_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_6_gram92_right.bind (run row12134Orientation.signs 9 0xa3b9b3a7a394b7a34310b3a9b3a7b394a394))).map Grid.toRows)
private def box12134_6_gram94_run0 : Option (Grid 12) := box12134_6_gram94_run0Rows.map Grid.ofRows
private theorem box12134_6_gram94_run0_eq : (box12134_6_gram92_right.bind (run row12134Orientation.signs 9 0xa3b9b3a7a394b7a34310b3a9b3a7b394a394)) = box12134_6_gram94_run0 := by decide +kernel

private theorem box12134_6_gram94_run : box12134_6_gram92_right.bind (run row12134Orientation.signs 9 0xa3b9b3a7a394b7a34310b3a9b3a7b394a394) = box12134_6_gram94_run0 :=
  box12134_6_gram94_run0_eq

def box12134_6_gram94 : Tree 12 := .close 9 0xa3b9b3a7a394b7a34310b3a9b3a7b394a394
private theorem box12134_6_gram94_checked : box12134_6_gram94.checkToFrom row12134Orientation.signs (fun _ => false) box12134_6_gram92_right = true :=
  Tree.checkToFrom_close_eq box12134_6_gram94_run (by decide +kernel)

def box12134_6_gram92 : Tree 12 := .split 6 0x4031431040314310403143a9 3 9 (89930292986377) box12134_6_gram93 box12134_6_gram94
private theorem box12134_6_gram92_checked : box12134_6_gram92.checkToFrom row12134Orientation.signs (fun _ => false) box12134_6_gram90_right = true :=
  Tree.checkToFrom_split_eq box12134_6_gram92_run box12134_6_gram92_left_eq box12134_6_gram92_right_eq box12134_6_gram93_checked box12134_6_gram94_checked

def box12134_6_gram90 : Tree 12 := .split 1 0xb4a9 3 9 (66641564686244) box12134_6_gram91 box12134_6_gram92
private theorem box12134_6_gram90_checked : box12134_6_gram90.checkToFrom row12134Orientation.signs (fun _ => false) box12134_6_gram89_left = true :=
  Tree.checkToFrom_split_eq box12134_6_gram90_run box12134_6_gram90_left_eq box12134_6_gram90_right_eq box12134_6_gram91_checked box12134_6_gram92_checked

private def box12134_6_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_6_gram89_right.bind (run row12134Orientation.signs 20 0x917497a59580903197bab765917475a397ba93a8539897a5a895b76575a395ba539895a491a4a194))).map Grid.toRows)
private def box12134_6_gram95_run0 : Option (Grid 12) := box12134_6_gram95_run0Rows.map Grid.ofRows
private theorem box12134_6_gram95_run0_eq : (box12134_6_gram89_right.bind (run row12134Orientation.signs 20 0x917497a59580903197bab765917475a397ba93a8539897a5a895b76575a395ba539895a491a4a194)) = box12134_6_gram95_run0 := by decide +kernel

private theorem box12134_6_gram95_run : box12134_6_gram89_right.bind (run row12134Orientation.signs 20 0x917497a59580903197bab765917475a397ba93a8539897a5a895b76575a395ba539895a491a4a194) = box12134_6_gram95_run0 :=
  box12134_6_gram95_run0_eq

private def box12134_6_gram95_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_6_gram95_run0 0 0 3 9 (76250183879882) false).map Grid.toRows)
private def box12134_6_gram95_left : Option (Grid 12) := box12134_6_gram95_leftRows.map Grid.ofRows
private theorem box12134_6_gram95_left_eq : splitChild? row12134Orientation.signs box12134_6_gram95_run0 0 0 3 9 (76250183879882) false = box12134_6_gram95_left := by decide +kernel

private def box12134_6_gram95_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_6_gram95_run0 0 0 3 9 (76250183879882) true).map Grid.toRows)
private def box12134_6_gram95_right : Option (Grid 12) := box12134_6_gram95_rightRows.map Grid.ofRows
private theorem box12134_6_gram95_right_eq : splitChild? row12134Orientation.signs box12134_6_gram95_run0 0 0 3 9 (76250183879882) true = box12134_6_gram95_right := by decide +kernel

private def box12134_6_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_6_gram95_left.bind (run row12134Orientation.signs 12 0xa095a9b3958093bab3a993a8b398a398b895a893a9839031))).map Grid.toRows)
private def box12134_6_gram96_run0 : Option (Grid 12) := box12134_6_gram96_run0Rows.map Grid.ofRows
private theorem box12134_6_gram96_run0_eq : (box12134_6_gram95_left.bind (run row12134Orientation.signs 12 0xa095a9b3958093bab3a993a8b398a398b895a893a9839031)) = box12134_6_gram96_run0 := by decide +kernel

private theorem box12134_6_gram96_run : box12134_6_gram95_left.bind (run row12134Orientation.signs 12 0xa095a9b3958093bab3a993a8b398a398b895a893a9839031) = box12134_6_gram96_run0 :=
  box12134_6_gram96_run0_eq

def box12134_6_gram96 : Tree 12 := .close 12 0xa095a9b3958093bab3a993a8b398a398b895a893a9839031
private theorem box12134_6_gram96_checked : box12134_6_gram96.checkToFrom row12134Orientation.signs (fun _ => false) box12134_6_gram95_left = true :=
  Tree.checkToFrom_close_eq box12134_6_gram96_run (by decide +kernel)

private def box12134_6_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_6_gram95_right.bind (run row12134Orientation.signs 24 0xa895b4958193403195804310439190314031917487a3439197a5a895958097ba9031b765917475a3539897a595809031))).map Grid.toRows)
private def box12134_6_gram97_run0 : Option (Grid 12) := box12134_6_gram97_run0Rows.map Grid.ofRows
private theorem box12134_6_gram97_run0_eq : (box12134_6_gram95_right.bind (run row12134Orientation.signs 24 0xa895b4958193403195804310439190314031917487a3439197a5a895958097ba9031b765917475a3539897a595809031)) = box12134_6_gram97_run0 := by decide +kernel

private theorem box12134_6_gram97_run : box12134_6_gram95_right.bind (run row12134Orientation.signs 24 0xa895b4958193403195804310439190314031917487a3439197a5a895958097ba9031b765917475a3539897a595809031) = box12134_6_gram97_run0 :=
  box12134_6_gram97_run0_eq

private def box12134_6_gram97_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_6_gram97_run0 0 0 3 10 (-43352836386112) false).map Grid.toRows)
private def box12134_6_gram97_left : Option (Grid 12) := box12134_6_gram97_leftRows.map Grid.ofRows
private theorem box12134_6_gram97_left_eq : splitChild? row12134Orientation.signs box12134_6_gram97_run0 0 0 3 10 (-43352836386112) false = box12134_6_gram97_left := by decide +kernel

private def box12134_6_gram97_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_6_gram97_run0 0 0 3 10 (-43352836386112) true).map Grid.toRows)
private def box12134_6_gram97_right : Option (Grid 12) := box12134_6_gram97_rightRows.map Grid.ofRows
private theorem box12134_6_gram97_right_eq : splitChild? row12134Orientation.signs box12134_6_gram97_run0 0 0 3 10 (-43352836386112) true = box12134_6_gram97_right := by decide +kernel

private def box12134_6_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_6_gram97_left.bind (run row12134Orientation.signs 32 0x40b3b0a3b493a093a073b0626052a391439150919041a931b231403121a0a180518032505130431093ba53b9a0985098b3a7b395b195b76591a451a4a894b394a194b1a380a38193a093759143914081847197319031a890a18043105198b3a7b49591a4b194a1949174b05490a380a381939783a183918371838173a07370814031431097ba84ba54ba54b9b4a953985098b0a487a3a093a983a073708140314310))).map Grid.toRows)
private def box12134_6_gram98_run0 : Option (Grid 12) := box12134_6_gram98_run0Rows.map Grid.ofRows
private theorem box12134_6_gram98_run0_eq : (box12134_6_gram97_left.bind (run row12134Orientation.signs 32 0x40b3b0a3b493a093a073b0626052a391439150919041a931b231403121a0a180518032505130431093ba53b9a0985098b3a7b395b195b76591a451a4a894b394a194b1a380a38193a093759143914081847197319031a890a18043105198b3a7b49591a4b194a1949174b05490a380a381939783a183918371838173a07370814031431097ba84ba54ba54b9b4a953985098b0a487a3a093a983a073708140314310)) = box12134_6_gram98_run0 := by decide +kernel

private def box12134_6_gram98_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_6_gram98_run0.bind (run row12134Orientation.signs 32 0x40b3b0a3b493a093a073b0626052a391439150919041a931b231403121a0a180518032505130431093ba53b9a0985098b3a7b395b195b76591a451a4a894b394a194b1a380a38193a093759143914081847197319031a890a18043105198b3a7b495))).map Grid.toRows)
private def box12134_6_gram98_run32 : Option (Grid 12) := box12134_6_gram98_run32Rows.map Grid.ofRows
private theorem box12134_6_gram98_run32_eq : (box12134_6_gram98_run0.bind (run row12134Orientation.signs 32 0x40b3b0a3b493a093a073b0626052a391439150919041a931b231403121a0a180518032505130431093ba53b9a0985098b3a7b395b195b76591a451a4a894b394a194b1a380a38193a093759143914081847197319031a890a18043105198b3a7b495)) = box12134_6_gram98_run32 := by decide +kernel

private def box12134_6_gram98_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_6_gram98_run32.bind (run row12134Orientation.signs 17 0x40b3b0a3b493a093a073b0626052a391439150919041a931b231403121a0a1805180))).map Grid.toRows)
private def box12134_6_gram98_run64 : Option (Grid 12) := box12134_6_gram98_run64Rows.map Grid.ofRows
private theorem box12134_6_gram98_run64_eq : (box12134_6_gram98_run32.bind (run row12134Orientation.signs 17 0x40b3b0a3b493a093a073b0626052a391439150919041a931b231403121a0a1805180)) = box12134_6_gram98_run64 := by decide +kernel

private theorem box12134_6_gram98_run : box12134_6_gram97_left.bind (run row12134Orientation.signs 81 0x40b3b0a3b493a093a073b0626052a391439150919041a931b231403121a0a180518032505130431093ba53b9a0985098b3a7b395b195b76591a451a4a894b394a194b1a380a38193a093759143914081847197319031a890a18043105198b3a7b49591a4b194a1949174b05490a380a381939783a183918371838173a07370814031431097ba84ba54ba54b9b4a953985098b0a487a3a093a983a073708140314310) = box12134_6_gram98_run64 :=
  run_from_eq row12134Orientation.signs 32 49 0x40b3b0a3b493a093a073b0626052a391439150919041a931b231403121a0a180518032505130431093ba53b9a0985098b3a7b395b195b76591a451a4a894b394a194b1a380a38193a093759143914081847197319031a890a18043105198b3a7b49591a4b194a1949174b05490a380a381939783a183918371838173a07370814031431097ba84ba54ba54b9b4a953985098b0a487a3a093a983a073708140314310 box12134_6_gram98_run0_eq (run_from_eq row12134Orientation.signs 32 17 0x40b3b0a3b493a093a073b0626052a391439150919041a931b231403121a0a180518032505130431093ba53b9a0985098b3a7b395b195b76591a451a4a894b394a194b1a380a38193a093759143914081847197319031a890a18043105198b3a7b495 box12134_6_gram98_run32_eq (box12134_6_gram98_run64_eq))

def box12134_6_gram98 : Tree 12 := .close 81 0x40b3b0a3b493a093a073b0626052a391439150919041a931b231403121a0a180518032505130431093ba53b9a0985098b3a7b395b195b76591a451a4a894b394a194b1a380a38193a093759143914081847197319031a890a18043105198b3a7b49591a4b194a1949174b05490a380a381939783a183918371838173a07370814031431097ba84ba54ba54b9b4a953985098b0a487a3a093a983a073708140314310
private theorem box12134_6_gram98_checked : box12134_6_gram98.checkToFrom row12134Orientation.signs (fun _ => false) box12134_6_gram97_left = true :=
  Tree.checkToFrom_close_eq box12134_6_gram98_run (by decide +kernel)

private def box12134_6_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_6_gram97_right.bind (run row12134Orientation.signs 7 0x94a3a94343104031431043a9a983))).map Grid.toRows)
private def box12134_6_gram99_run0 : Option (Grid 12) := box12134_6_gram99_run0Rows.map Grid.ofRows
private theorem box12134_6_gram99_run0_eq : (box12134_6_gram97_right.bind (run row12134Orientation.signs 7 0x94a3a94343104031431043a9a983)) = box12134_6_gram99_run0 := by decide +kernel

private theorem box12134_6_gram99_run : box12134_6_gram97_right.bind (run row12134Orientation.signs 7 0x94a3a94343104031431043a9a983) = box12134_6_gram99_run0 :=
  box12134_6_gram99_run0_eq

def box12134_6_gram99 : Tree 12 := .close 7 0x94a3a94343104031431043a9a983
private theorem box12134_6_gram99_checked : box12134_6_gram99.checkToFrom row12134Orientation.signs (fun _ => false) box12134_6_gram97_right = true :=
  Tree.checkToFrom_close_eq box12134_6_gram99_run (by decide +kernel)

def box12134_6_gram97 : Tree 12 := .split 24 0xa895b4958193403195804310439190314031917487a3439197a5a895958097ba9031b765917475a3539897a595809031 3 10 (-43352836386112) box12134_6_gram98 box12134_6_gram99
private theorem box12134_6_gram97_checked : box12134_6_gram97.checkToFrom row12134Orientation.signs (fun _ => false) box12134_6_gram95_right = true :=
  Tree.checkToFrom_split_eq box12134_6_gram97_run box12134_6_gram97_left_eq box12134_6_gram97_right_eq box12134_6_gram98_checked box12134_6_gram99_checked

def box12134_6_gram95 : Tree 12 := .split 20 0x917497a59580903197bab765917475a397ba93a8539897a5a895b76575a395ba539895a491a4a194 3 9 (76250183879882) box12134_6_gram96 box12134_6_gram97
private theorem box12134_6_gram95_checked : box12134_6_gram95.checkToFrom row12134Orientation.signs (fun _ => false) box12134_6_gram89_right = true :=
  Tree.checkToFrom_split_eq box12134_6_gram95_run box12134_6_gram95_left_eq box12134_6_gram95_right_eq box12134_6_gram96_checked box12134_6_gram97_checked

def box12134_6_gram89 : Tree 12 := .split 1 0xb3a7 9 10 (159796477886776) box12134_6_gram90 box12134_6_gram95
private theorem box12134_6_gram89_checked : box12134_6_gram89.checkToFrom row12134Orientation.signs (fun _ => false) box12134_6_gram69_right = true :=
  Tree.checkToFrom_split_eq box12134_6_gram89_run box12134_6_gram89_left_eq box12134_6_gram89_right_eq box12134_6_gram90_checked box12134_6_gram95_checked

def box12134_6_gram69 : Tree 12 := .split 2 0x95ba91a4 3 10 (-66641564686245) box12134_6_gram70 box12134_6_gram89
theorem box12134_6_gram69_checked : box12134_6_gram69.checkToFrom row12134Orientation.signs (fun _ => false) box12134_6_gram43_right = true :=
  Tree.checkToFrom_split_eq box12134_6_gram69_run box12134_6_gram69_left_eq box12134_6_gram69_right_eq box12134_6_gram70_checked box12134_6_gram89_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
