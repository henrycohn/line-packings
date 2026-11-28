module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12134Box09.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12134Box09.Bounds

/-! # Gram checks for row 12134 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12134_9_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_9_gram37_right.bind (run row12134Orientation.signs 2 0x95ba91a4))).map Grid.toRows)
private def box12134_9_gram77_run0 : Option (Grid 12) := box12134_9_gram77_run0Rows.map Grid.ofRows
private theorem box12134_9_gram77_run0_eq : (box12134_9_gram37_right.bind (run row12134Orientation.signs 2 0x95ba91a4)) = box12134_9_gram77_run0 := by decide +kernel

private theorem box12134_9_gram77_run : box12134_9_gram37_right.bind (run row12134Orientation.signs 2 0x95ba91a4) = box12134_9_gram77_run0 :=
  box12134_9_gram77_run0_eq

private def box12134_9_gram77_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_9_gram77_run0 0 0 3 10 (-69358615698396) false).map Grid.toRows)
private def box12134_9_gram77_left : Option (Grid 12) := box12134_9_gram77_leftRows.map Grid.ofRows
private theorem box12134_9_gram77_left_eq : splitChild? row12134Orientation.signs box12134_9_gram77_run0 0 0 3 10 (-69358615698396) false = box12134_9_gram77_left := by decide +kernel

private def box12134_9_gram77_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_9_gram77_run0 0 0 3 10 (-69358615698396) true).map Grid.toRows)
private def box12134_9_gram77_right : Option (Grid 12) := box12134_9_gram77_rightRows.map Grid.ofRows
private theorem box12134_9_gram77_right_eq : splitChild? row12134Orientation.signs box12134_9_gram77_run0 0 0 3 10 (-69358615698396) true = box12134_9_gram77_right := by decide +kernel

private theorem box12134_9_gram78_run : box12134_9_gram77_left.bind (run row12134Orientation.signs 0 0x0) = box12134_9_gram77_left :=
  run_from_zero row12134Orientation.signs 0 box12134_9_gram77_left

private def box12134_9_gram78_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_9_gram77_left 0 0 9 10 (161441033371359) false).map Grid.toRows)
private def box12134_9_gram78_left : Option (Grid 12) := box12134_9_gram78_leftRows.map Grid.ofRows
private theorem box12134_9_gram78_left_eq : splitChild? row12134Orientation.signs box12134_9_gram77_left 0 0 9 10 (161441033371359) false = box12134_9_gram78_left := by decide +kernel

private def box12134_9_gram78_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_9_gram77_left 0 0 9 10 (161441033371359) true).map Grid.toRows)
private def box12134_9_gram78_right : Option (Grid 12) := box12134_9_gram78_rightRows.map Grid.ofRows
private theorem box12134_9_gram78_right_eq : splitChild? row12134Orientation.signs box12134_9_gram77_left 0 0 9 10 (161441033371359) true = box12134_9_gram78_right := by decide +kernel

private def box12134_9_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_9_gram78_left.bind (run row12134Orientation.signs 2 0x97bab4a9))).map Grid.toRows)
private def box12134_9_gram79_run0 : Option (Grid 12) := box12134_9_gram79_run0Rows.map Grid.ofRows
private theorem box12134_9_gram79_run0_eq : (box12134_9_gram78_left.bind (run row12134Orientation.signs 2 0x97bab4a9)) = box12134_9_gram79_run0 := by decide +kernel

private theorem box12134_9_gram79_run : box12134_9_gram78_left.bind (run row12134Orientation.signs 2 0x97bab4a9) = box12134_9_gram79_run0 :=
  box12134_9_gram79_run0_eq

private def box12134_9_gram79_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_9_gram79_run0 0 0 3 9 (69358615698395) false).map Grid.toRows)
private def box12134_9_gram79_left : Option (Grid 12) := box12134_9_gram79_leftRows.map Grid.ofRows
private theorem box12134_9_gram79_left_eq : splitChild? row12134Orientation.signs box12134_9_gram79_run0 0 0 3 9 (69358615698395) false = box12134_9_gram79_left := by decide +kernel

private def box12134_9_gram79_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_9_gram79_run0 0 0 3 9 (69358615698395) true).map Grid.toRows)
private def box12134_9_gram79_right : Option (Grid 12) := box12134_9_gram79_rightRows.map Grid.ofRows
private theorem box12134_9_gram79_right_eq : splitChild? row12134Orientation.signs box12134_9_gram79_run0 0 0 3 9 (69358615698395) true = box12134_9_gram79_right := by decide +kernel

private def box12134_9_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_9_gram79_left.bind (run row12134Orientation.signs 1 0x5398))).map Grid.toRows)
private def box12134_9_gram80_run0 : Option (Grid 12) := box12134_9_gram80_run0Rows.map Grid.ofRows
private theorem box12134_9_gram80_run0_eq : (box12134_9_gram79_left.bind (run row12134Orientation.signs 1 0x5398)) = box12134_9_gram80_run0 := by decide +kernel

private theorem box12134_9_gram80_run : box12134_9_gram79_left.bind (run row12134Orientation.signs 1 0x5398) = box12134_9_gram80_run0 :=
  box12134_9_gram80_run0_eq

private def box12134_9_gram80_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_9_gram80_run0 0 0 3 10 (-92379220116637) false).map Grid.toRows)
private def box12134_9_gram80_left : Option (Grid 12) := box12134_9_gram80_leftRows.map Grid.ofRows
private theorem box12134_9_gram80_left_eq : splitChild? row12134Orientation.signs box12134_9_gram80_run0 0 0 3 10 (-92379220116637) false = box12134_9_gram80_left := by decide +kernel

private def box12134_9_gram80_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_9_gram80_run0 0 0 3 10 (-92379220116637) true).map Grid.toRows)
private def box12134_9_gram80_right : Option (Grid 12) := box12134_9_gram80_rightRows.map Grid.ofRows
private theorem box12134_9_gram80_right_eq : splitChild? row12134Orientation.signs box12134_9_gram80_run0 0 0 3 10 (-92379220116637) true = box12134_9_gram80_right := by decide +kernel

private def box12134_9_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_9_gram80_left.bind (run row12134Orientation.signs 7 0x43bab3949783b3a743a787a3a893))).map Grid.toRows)
private def box12134_9_gram81_run0 : Option (Grid 12) := box12134_9_gram81_run0Rows.map Grid.ofRows
private theorem box12134_9_gram81_run0_eq : (box12134_9_gram80_left.bind (run row12134Orientation.signs 7 0x43bab3949783b3a743a787a3a893)) = box12134_9_gram81_run0 := by decide +kernel

private theorem box12134_9_gram81_run : box12134_9_gram80_left.bind (run row12134Orientation.signs 7 0x43bab3949783b3a743a787a3a893) = box12134_9_gram81_run0 :=
  box12134_9_gram81_run0_eq

private def box12134_9_gram81_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_9_gram81_run0 0 0 9 10 (138420428953118) false).map Grid.toRows)
private def box12134_9_gram81_left : Option (Grid 12) := box12134_9_gram81_leftRows.map Grid.ofRows
private theorem box12134_9_gram81_left_eq : splitChild? row12134Orientation.signs box12134_9_gram81_run0 0 0 9 10 (138420428953118) false = box12134_9_gram81_left := by decide +kernel

private def box12134_9_gram81_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_9_gram81_run0 0 0 9 10 (138420428953118) true).map Grid.toRows)
private def box12134_9_gram81_right : Option (Grid 12) := box12134_9_gram81_rightRows.map Grid.ofRows
private theorem box12134_9_gram81_right_eq : splitChild? row12134Orientation.signs box12134_9_gram81_run0 0 0 9 10 (138420428953118) true = box12134_9_gram81_right := by decide +kernel

private def box12134_9_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_9_gram81_left.bind (run row12134Orientation.signs 5 0xb3a993a7a397b39497a3))).map Grid.toRows)
private def box12134_9_gram82_run0 : Option (Grid 12) := box12134_9_gram82_run0Rows.map Grid.ofRows
private theorem box12134_9_gram82_run0_eq : (box12134_9_gram81_left.bind (run row12134Orientation.signs 5 0xb3a993a7a397b39497a3)) = box12134_9_gram82_run0 := by decide +kernel

private theorem box12134_9_gram82_run : box12134_9_gram81_left.bind (run row12134Orientation.signs 5 0xb3a993a7a397b39497a3) = box12134_9_gram82_run0 :=
  box12134_9_gram82_run0_eq

def box12134_9_gram82 : Tree 12 := .close 5 0xb3a993a7a397b39497a3
private theorem box12134_9_gram82_checked : box12134_9_gram82.checkToFrom row12134Orientation.signs (fun _ => false) box12134_9_gram81_left = true :=
  Tree.checkToFrom_close_eq box12134_9_gram82_run (by decide +kernel)

private def box12134_9_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_9_gram81_right.bind (run row12134Orientation.signs 4 0x304143b9b4a9b394))).map Grid.toRows)
private def box12134_9_gram83_run0 : Option (Grid 12) := box12134_9_gram83_run0Rows.map Grid.ofRows
private theorem box12134_9_gram83_run0_eq : (box12134_9_gram81_right.bind (run row12134Orientation.signs 4 0x304143b9b4a9b394)) = box12134_9_gram83_run0 := by decide +kernel

private theorem box12134_9_gram83_run : box12134_9_gram81_right.bind (run row12134Orientation.signs 4 0x304143b9b4a9b394) = box12134_9_gram83_run0 :=
  box12134_9_gram83_run0_eq

def box12134_9_gram83 : Tree 12 := .close 4 0x304143b9b4a9b394
private theorem box12134_9_gram83_checked : box12134_9_gram83.checkToFrom row12134Orientation.signs (fun _ => false) box12134_9_gram81_right = true :=
  Tree.checkToFrom_close_eq box12134_9_gram83_run (by decide +kernel)

def box12134_9_gram81 : Tree 12 := .split 7 0x43bab3949783b3a743a787a3a893 9 10 (138420428953118) box12134_9_gram82 box12134_9_gram83
private theorem box12134_9_gram81_checked : box12134_9_gram81.checkToFrom row12134Orientation.signs (fun _ => false) box12134_9_gram80_left = true :=
  Tree.checkToFrom_split_eq box12134_9_gram81_run box12134_9_gram81_left_eq box12134_9_gram81_right_eq box12134_9_gram82_checked box12134_9_gram83_checked

private def box12134_9_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_9_gram80_right.bind (run row12134Orientation.signs 16 0x9580b394903143bab394917443ba91a49783a1838173b3a7b76587a375a3a893))).map Grid.toRows)
private def box12134_9_gram84_run0 : Option (Grid 12) := box12134_9_gram84_run0Rows.map Grid.ofRows
private theorem box12134_9_gram84_run0_eq : (box12134_9_gram80_right.bind (run row12134Orientation.signs 16 0x9580b394903143bab394917443ba91a49783a1838173b3a7b76587a375a3a893)) = box12134_9_gram84_run0 := by decide +kernel

private theorem box12134_9_gram84_run : box12134_9_gram80_right.bind (run row12134Orientation.signs 16 0x9580b394903143bab394917443ba91a49783a1838173b3a7b76587a375a3a893) = box12134_9_gram84_run0 :=
  box12134_9_gram84_run0_eq

private def box12134_9_gram84_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_9_gram84_run0 0 0 9 10 (138420428953118) false).map Grid.toRows)
private def box12134_9_gram84_left : Option (Grid 12) := box12134_9_gram84_leftRows.map Grid.ofRows
private theorem box12134_9_gram84_left_eq : splitChild? row12134Orientation.signs box12134_9_gram84_run0 0 0 9 10 (138420428953118) false = box12134_9_gram84_left := by decide +kernel

private def box12134_9_gram84_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_9_gram84_run0 0 0 9 10 (138420428953118) true).map Grid.toRows)
private def box12134_9_gram84_right : Option (Grid 12) := box12134_9_gram84_rightRows.map Grid.ofRows
private theorem box12134_9_gram84_right_eq : splitChild? row12134Orientation.signs box12134_9_gram84_run0 0 0 9 10 (138420428953118) true = box12134_9_gram84_right := by decide +kernel

private def box12134_9_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_9_gram84_left.bind (run row12134Orientation.signs 3 0x304143b9b4a9))).map Grid.toRows)
private def box12134_9_gram85_run0 : Option (Grid 12) := box12134_9_gram85_run0Rows.map Grid.ofRows
private theorem box12134_9_gram85_run0_eq : (box12134_9_gram84_left.bind (run row12134Orientation.signs 3 0x304143b9b4a9)) = box12134_9_gram85_run0 := by decide +kernel

private theorem box12134_9_gram85_run : box12134_9_gram84_left.bind (run row12134Orientation.signs 3 0x304143b9b4a9) = box12134_9_gram85_run0 :=
  box12134_9_gram85_run0_eq

def box12134_9_gram85 : Tree 12 := .close 3 0x304143b9b4a9
private theorem box12134_9_gram85_checked : box12134_9_gram85.checkToFrom row12134Orientation.signs (fun _ => false) box12134_9_gram84_left = true :=
  Tree.checkToFrom_close_eq box12134_9_gram85_run (by decide +kernel)

private def box12134_9_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_9_gram84_right.bind (run row12134Orientation.signs 14 0xb3a7b794b394978397ba93ba43ba43b9b4a9b398b89595a487a3a893))).map Grid.toRows)
private def box12134_9_gram86_run0 : Option (Grid 12) := box12134_9_gram86_run0Rows.map Grid.ofRows
private theorem box12134_9_gram86_run0_eq : (box12134_9_gram84_right.bind (run row12134Orientation.signs 14 0xb3a7b794b394978397ba93ba43ba43b9b4a9b398b89595a487a3a893)) = box12134_9_gram86_run0 := by decide +kernel

private theorem box12134_9_gram86_run : box12134_9_gram84_right.bind (run row12134Orientation.signs 14 0xb3a7b794b394978397ba93ba43ba43b9b4a9b398b89595a487a3a893) = box12134_9_gram86_run0 :=
  box12134_9_gram86_run0_eq

def box12134_9_gram86 : Tree 12 := .close 14 0xb3a7b794b394978397ba93ba43ba43b9b4a9b398b89595a487a3a893
private theorem box12134_9_gram86_checked : box12134_9_gram86.checkToFrom row12134Orientation.signs (fun _ => false) box12134_9_gram84_right = true :=
  Tree.checkToFrom_close_eq box12134_9_gram86_run (by decide +kernel)

def box12134_9_gram84 : Tree 12 := .split 16 0x9580b394903143bab394917443ba91a49783a1838173b3a7b76587a375a3a893 9 10 (138420428953118) box12134_9_gram85 box12134_9_gram86
private theorem box12134_9_gram84_checked : box12134_9_gram84.checkToFrom row12134Orientation.signs (fun _ => false) box12134_9_gram80_right = true :=
  Tree.checkToFrom_split_eq box12134_9_gram84_run box12134_9_gram84_left_eq box12134_9_gram84_right_eq box12134_9_gram85_checked box12134_9_gram86_checked

def box12134_9_gram80 : Tree 12 := .split 1 0x5398 3 10 (-92379220116637) box12134_9_gram81 box12134_9_gram84
private theorem box12134_9_gram80_checked : box12134_9_gram80.checkToFrom row12134Orientation.signs (fun _ => false) box12134_9_gram79_left = true :=
  Tree.checkToFrom_split_eq box12134_9_gram80_run box12134_9_gram80_left_eq box12134_9_gram80_right_eq box12134_9_gram81_checked box12134_9_gram84_checked

private theorem box12134_9_gram87_run : box12134_9_gram79_right.bind (run row12134Orientation.signs 0 0x0) = box12134_9_gram79_right :=
  run_from_zero row12134Orientation.signs 0 box12134_9_gram79_right

private def box12134_9_gram87_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_9_gram79_right 0 0 3 9 (92379220116636) false).map Grid.toRows)
private def box12134_9_gram87_left : Option (Grid 12) := box12134_9_gram87_leftRows.map Grid.ofRows
private theorem box12134_9_gram87_left_eq : splitChild? row12134Orientation.signs box12134_9_gram79_right 0 0 3 9 (92379220116636) false = box12134_9_gram87_left := by decide +kernel

private def box12134_9_gram87_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_9_gram79_right 0 0 3 9 (92379220116636) true).map Grid.toRows)
private def box12134_9_gram87_right : Option (Grid 12) := box12134_9_gram87_rightRows.map Grid.ofRows
private theorem box12134_9_gram87_right_eq : splitChild? row12134Orientation.signs box12134_9_gram79_right 0 0 3 9 (92379220116636) true = box12134_9_gram87_right := by decide +kernel

private theorem box12134_9_gram88_run : box12134_9_gram87_left.bind (run row12134Orientation.signs 0 0x0) = box12134_9_gram87_left :=
  run_from_zero row12134Orientation.signs 0 box12134_9_gram87_left

private def box12134_9_gram88_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_9_gram87_left 0 0 3 10 (-92379220116637) false).map Grid.toRows)
private def box12134_9_gram88_left : Option (Grid 12) := box12134_9_gram88_leftRows.map Grid.ofRows
private theorem box12134_9_gram88_left_eq : splitChild? row12134Orientation.signs box12134_9_gram87_left 0 0 3 10 (-92379220116637) false = box12134_9_gram88_left := by decide +kernel

private def box12134_9_gram88_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_9_gram87_left 0 0 3 10 (-92379220116637) true).map Grid.toRows)
private def box12134_9_gram88_right : Option (Grid 12) := box12134_9_gram88_rightRows.map Grid.ofRows
private theorem box12134_9_gram88_right_eq : splitChild? row12134Orientation.signs box12134_9_gram87_left 0 0 3 10 (-92379220116637) true = box12134_9_gram88_right := by decide +kernel

private def box12134_9_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_9_gram88_left.bind (run row12134Orientation.signs 3 0x978387a3a893))).map Grid.toRows)
private def box12134_9_gram89_run0 : Option (Grid 12) := box12134_9_gram89_run0Rows.map Grid.ofRows
private theorem box12134_9_gram89_run0_eq : (box12134_9_gram88_left.bind (run row12134Orientation.signs 3 0x978387a3a893)) = box12134_9_gram89_run0 := by decide +kernel

private theorem box12134_9_gram89_run : box12134_9_gram88_left.bind (run row12134Orientation.signs 3 0x978387a3a893) = box12134_9_gram89_run0 :=
  box12134_9_gram89_run0_eq

private def box12134_9_gram89_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_9_gram89_run0 0 0 9 10 (138420428953118) false).map Grid.toRows)
private def box12134_9_gram89_left : Option (Grid 12) := box12134_9_gram89_leftRows.map Grid.ofRows
private theorem box12134_9_gram89_left_eq : splitChild? row12134Orientation.signs box12134_9_gram89_run0 0 0 9 10 (138420428953118) false = box12134_9_gram89_left := by decide +kernel

private def box12134_9_gram89_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_9_gram89_run0 0 0 9 10 (138420428953118) true).map Grid.toRows)
private def box12134_9_gram89_right : Option (Grid 12) := box12134_9_gram89_rightRows.map Grid.ofRows
private theorem box12134_9_gram89_right_eq : splitChild? row12134Orientation.signs box12134_9_gram89_run0 0 0 9 10 (138420428953118) true = box12134_9_gram89_right := by decide +kernel

private def box12134_9_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_9_gram89_left.bind (run row12134Orientation.signs 3 0x74b9b4a997a3))).map Grid.toRows)
private def box12134_9_gram90_run0 : Option (Grid 12) := box12134_9_gram90_run0Rows.map Grid.ofRows
private theorem box12134_9_gram90_run0_eq : (box12134_9_gram89_left.bind (run row12134Orientation.signs 3 0x74b9b4a997a3)) = box12134_9_gram90_run0 := by decide +kernel

private theorem box12134_9_gram90_run : box12134_9_gram89_left.bind (run row12134Orientation.signs 3 0x74b9b4a997a3) = box12134_9_gram90_run0 :=
  box12134_9_gram90_run0_eq

def box12134_9_gram90 : Tree 12 := .close 3 0x74b9b4a997a3
private theorem box12134_9_gram90_checked : box12134_9_gram90.checkToFrom row12134Orientation.signs (fun _ => false) box12134_9_gram89_left = true :=
  Tree.checkToFrom_close_eq box12134_9_gram90_run (by decide +kernel)

private def box12134_9_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_9_gram89_right.bind (run row12134Orientation.signs 9 0x7194917497a397839183817391a487a3a893))).map Grid.toRows)
private def box12134_9_gram91_run0 : Option (Grid 12) := box12134_9_gram91_run0Rows.map Grid.ofRows
private theorem box12134_9_gram91_run0_eq : (box12134_9_gram89_right.bind (run row12134Orientation.signs 9 0x7194917497a397839183817391a487a3a893)) = box12134_9_gram91_run0 := by decide +kernel

private theorem box12134_9_gram91_run : box12134_9_gram89_right.bind (run row12134Orientation.signs 9 0x7194917497a397839183817391a487a3a893) = box12134_9_gram91_run0 :=
  box12134_9_gram91_run0_eq

def box12134_9_gram91 : Tree 12 := .close 9 0x7194917497a397839183817391a487a3a893
private theorem box12134_9_gram91_checked : box12134_9_gram91.checkToFrom row12134Orientation.signs (fun _ => false) box12134_9_gram89_right = true :=
  Tree.checkToFrom_close_eq box12134_9_gram91_run (by decide +kernel)

def box12134_9_gram89 : Tree 12 := .split 3 0x978387a3a893 9 10 (138420428953118) box12134_9_gram90 box12134_9_gram91
private theorem box12134_9_gram89_checked : box12134_9_gram89.checkToFrom row12134Orientation.signs (fun _ => false) box12134_9_gram88_left = true :=
  Tree.checkToFrom_split_eq box12134_9_gram89_run box12134_9_gram89_left_eq box12134_9_gram89_right_eq box12134_9_gram90_checked box12134_9_gram91_checked

private def box12134_9_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_9_gram88_right.bind (run row12134Orientation.signs 18 0xa3b9b3a9b394431043988471403181934391917491a49783a183817343bab3a787a3a893))).map Grid.toRows)
private def box12134_9_gram92_run0 : Option (Grid 12) := box12134_9_gram92_run0Rows.map Grid.ofRows
private theorem box12134_9_gram92_run0_eq : (box12134_9_gram88_right.bind (run row12134Orientation.signs 18 0xa3b9b3a9b394431043988471403181934391917491a49783a183817343bab3a787a3a893)) = box12134_9_gram92_run0 := by decide +kernel

private theorem box12134_9_gram92_run : box12134_9_gram88_right.bind (run row12134Orientation.signs 18 0xa3b9b3a9b394431043988471403181934391917491a49783a183817343bab3a787a3a893) = box12134_9_gram92_run0 :=
  box12134_9_gram92_run0_eq

def box12134_9_gram92 : Tree 12 := .close 18 0xa3b9b3a9b394431043988471403181934391917491a49783a183817343bab3a787a3a893
private theorem box12134_9_gram92_checked : box12134_9_gram92.checkToFrom row12134Orientation.signs (fun _ => false) box12134_9_gram88_right = true :=
  Tree.checkToFrom_close_eq box12134_9_gram92_run (by decide +kernel)

def box12134_9_gram88 : Tree 12 := .split 0 0x0 3 10 (-92379220116637) box12134_9_gram89 box12134_9_gram92
private theorem box12134_9_gram88_checked : box12134_9_gram88.checkToFrom row12134Orientation.signs (fun _ => false) box12134_9_gram87_left = true :=
  Tree.checkToFrom_split_eq box12134_9_gram88_run box12134_9_gram88_left_eq box12134_9_gram88_right_eq box12134_9_gram89_checked box12134_9_gram92_checked

private def box12134_9_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_9_gram87_right.bind (run row12134Orientation.signs 1 0x8193))).map Grid.toRows)
private def box12134_9_gram93_run0 : Option (Grid 12) := box12134_9_gram93_run0Rows.map Grid.ofRows
private theorem box12134_9_gram93_run0_eq : (box12134_9_gram87_right.bind (run row12134Orientation.signs 1 0x8193)) = box12134_9_gram93_run0 := by decide +kernel

private theorem box12134_9_gram93_run : box12134_9_gram87_right.bind (run row12134Orientation.signs 1 0x8193) = box12134_9_gram93_run0 :=
  box12134_9_gram93_run0_eq

private def box12134_9_gram93_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_9_gram93_run0 0 0 3 10 (-92379220116637) false).map Grid.toRows)
private def box12134_9_gram93_left : Option (Grid 12) := box12134_9_gram93_leftRows.map Grid.ofRows
private theorem box12134_9_gram93_left_eq : splitChild? row12134Orientation.signs box12134_9_gram93_run0 0 0 3 10 (-92379220116637) false = box12134_9_gram93_left := by decide +kernel

private def box12134_9_gram93_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_9_gram93_run0 0 0 3 10 (-92379220116637) true).map Grid.toRows)
private def box12134_9_gram93_right : Option (Grid 12) := box12134_9_gram93_rightRows.map Grid.ofRows
private theorem box12134_9_gram93_right_eq : splitChild? row12134Orientation.signs box12134_9_gram93_run0 0 0 3 10 (-92379220116637) true = box12134_9_gram93_right := by decide +kernel

private def box12134_9_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_9_gram93_left.bind (run row12134Orientation.signs 25 0xa183a871874181a0a89090a490a38493a031a19491838173403187a3a093a07343a1a8719031a19491837083817387a3a893))).map Grid.toRows)
private def box12134_9_gram94_run0 : Option (Grid 12) := box12134_9_gram94_run0Rows.map Grid.ofRows
private theorem box12134_9_gram94_run0_eq : (box12134_9_gram93_left.bind (run row12134Orientation.signs 25 0xa183a871874181a0a89090a490a38493a031a19491838173403187a3a093a07343a1a8719031a19491837083817387a3a893)) = box12134_9_gram94_run0 := by decide +kernel

private theorem box12134_9_gram94_run : box12134_9_gram93_left.bind (run row12134Orientation.signs 25 0xa183a871874181a0a89090a490a38493a031a19491838173403187a3a093a07343a1a8719031a19491837083817387a3a893) = box12134_9_gram94_run0 :=
  box12134_9_gram94_run0_eq

def box12134_9_gram94 : Tree 12 := .close 25 0xa183a871874181a0a89090a490a38493a031a19491838173403187a3a093a07343a1a8719031a19491837083817387a3a893
private theorem box12134_9_gram94_checked : box12134_9_gram94.checkToFrom row12134Orientation.signs (fun _ => false) box12134_9_gram93_left = true :=
  Tree.checkToFrom_close_eq box12134_9_gram94_run (by decide +kernel)

private def box12134_9_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_9_gram93_right.bind (run row12134Orientation.signs 4 0x9783b3a787a3a893))).map Grid.toRows)
private def box12134_9_gram95_run0 : Option (Grid 12) := box12134_9_gram95_run0Rows.map Grid.ofRows
private theorem box12134_9_gram95_run0_eq : (box12134_9_gram93_right.bind (run row12134Orientation.signs 4 0x9783b3a787a3a893)) = box12134_9_gram95_run0 := by decide +kernel

private theorem box12134_9_gram95_run : box12134_9_gram93_right.bind (run row12134Orientation.signs 4 0x9783b3a787a3a893) = box12134_9_gram95_run0 :=
  box12134_9_gram95_run0_eq

private def box12134_9_gram95_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_9_gram95_run0 0 0 9 10 (138420428953118) false).map Grid.toRows)
private def box12134_9_gram95_left : Option (Grid 12) := box12134_9_gram95_leftRows.map Grid.ofRows
private theorem box12134_9_gram95_left_eq : splitChild? row12134Orientation.signs box12134_9_gram95_run0 0 0 9 10 (138420428953118) false = box12134_9_gram95_left := by decide +kernel

private def box12134_9_gram95_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_9_gram95_run0 0 0 9 10 (138420428953118) true).map Grid.toRows)
private def box12134_9_gram95_right : Option (Grid 12) := box12134_9_gram95_rightRows.map Grid.ofRows
private theorem box12134_9_gram95_right_eq : splitChild? row12134Orientation.signs box12134_9_gram95_run0 0 0 9 10 (138420428953118) true = box12134_9_gram95_right := by decide +kernel

private def box12134_9_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_9_gram95_left.bind (run row12134Orientation.signs 7 0x43b9b3a7b794b39497ba43bab4a9))).map Grid.toRows)
private def box12134_9_gram96_run0 : Option (Grid 12) := box12134_9_gram96_run0Rows.map Grid.ofRows
private theorem box12134_9_gram96_run0_eq : (box12134_9_gram95_left.bind (run row12134Orientation.signs 7 0x43b9b3a7b794b39497ba43bab4a9)) = box12134_9_gram96_run0 := by decide +kernel

private theorem box12134_9_gram96_run : box12134_9_gram95_left.bind (run row12134Orientation.signs 7 0x43b9b3a7b794b39497ba43bab4a9) = box12134_9_gram96_run0 :=
  box12134_9_gram96_run0_eq

def box12134_9_gram96 : Tree 12 := .close 7 0x43b9b3a7b794b39497ba43bab4a9
private theorem box12134_9_gram96_checked : box12134_9_gram96.checkToFrom row12134Orientation.signs (fun _ => false) box12134_9_gram95_left = true :=
  Tree.checkToFrom_close_eq box12134_9_gram96_run (by decide +kernel)

private def box12134_9_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_9_gram95_right.bind (run row12134Orientation.signs 12 0x319891a781a7a1949174819397839183817391a487a3a893))).map Grid.toRows)
private def box12134_9_gram97_run0 : Option (Grid 12) := box12134_9_gram97_run0Rows.map Grid.ofRows
private theorem box12134_9_gram97_run0_eq : (box12134_9_gram95_right.bind (run row12134Orientation.signs 12 0x319891a781a7a1949174819397839183817391a487a3a893)) = box12134_9_gram97_run0 := by decide +kernel

private theorem box12134_9_gram97_run : box12134_9_gram95_right.bind (run row12134Orientation.signs 12 0x319891a781a7a1949174819397839183817391a487a3a893) = box12134_9_gram97_run0 :=
  box12134_9_gram97_run0_eq

def box12134_9_gram97 : Tree 12 := .close 12 0x319891a781a7a1949174819397839183817391a487a3a893
private theorem box12134_9_gram97_checked : box12134_9_gram97.checkToFrom row12134Orientation.signs (fun _ => false) box12134_9_gram95_right = true :=
  Tree.checkToFrom_close_eq box12134_9_gram97_run (by decide +kernel)

def box12134_9_gram95 : Tree 12 := .split 4 0x9783b3a787a3a893 9 10 (138420428953118) box12134_9_gram96 box12134_9_gram97
private theorem box12134_9_gram95_checked : box12134_9_gram95.checkToFrom row12134Orientation.signs (fun _ => false) box12134_9_gram93_right = true :=
  Tree.checkToFrom_split_eq box12134_9_gram95_run box12134_9_gram95_left_eq box12134_9_gram95_right_eq box12134_9_gram96_checked box12134_9_gram97_checked

def box12134_9_gram93 : Tree 12 := .split 1 0x8193 3 10 (-92379220116637) box12134_9_gram94 box12134_9_gram95
private theorem box12134_9_gram93_checked : box12134_9_gram93.checkToFrom row12134Orientation.signs (fun _ => false) box12134_9_gram87_right = true :=
  Tree.checkToFrom_split_eq box12134_9_gram93_run box12134_9_gram93_left_eq box12134_9_gram93_right_eq box12134_9_gram94_checked box12134_9_gram95_checked

def box12134_9_gram87 : Tree 12 := .split 0 0x0 3 9 (92379220116636) box12134_9_gram88 box12134_9_gram93
private theorem box12134_9_gram87_checked : box12134_9_gram87.checkToFrom row12134Orientation.signs (fun _ => false) box12134_9_gram79_right = true :=
  Tree.checkToFrom_split_eq box12134_9_gram87_run box12134_9_gram87_left_eq box12134_9_gram87_right_eq box12134_9_gram88_checked box12134_9_gram93_checked

def box12134_9_gram79 : Tree 12 := .split 2 0x97bab4a9 3 9 (69358615698395) box12134_9_gram80 box12134_9_gram87
private theorem box12134_9_gram79_checked : box12134_9_gram79.checkToFrom row12134Orientation.signs (fun _ => false) box12134_9_gram78_left = true :=
  Tree.checkToFrom_split_eq box12134_9_gram79_run box12134_9_gram79_left_eq box12134_9_gram79_right_eq box12134_9_gram80_checked box12134_9_gram87_checked

private def box12134_9_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_9_gram78_right.bind (run row12134Orientation.signs 32 0x97bab765917487a3903197ba75a997a8a895b765917487a3958097ba75a997a8a895b7659031958075a99174903197ba97a8b765917487a397ba75a997a8a895b765958075a99031958050989174903197ba97a8b76575b4917487a397ba97a8a895b495b76575b487a395ba54baa8b954b9b4a984a991a4a194))).map Grid.toRows)
private def box12134_9_gram98_run0 : Option (Grid 12) := box12134_9_gram98_run0Rows.map Grid.ofRows
private theorem box12134_9_gram98_run0_eq : (box12134_9_gram78_right.bind (run row12134Orientation.signs 32 0x97bab765917487a3903197ba75a997a8a895b765917487a3958097ba75a997a8a895b7659031958075a99174903197ba97a8b765917487a397ba75a997a8a895b765958075a99031958050989174903197ba97a8b76575b4917487a397ba97a8a895b495b76575b487a395ba54baa8b954b9b4a984a991a4a194)) = box12134_9_gram98_run0 := by decide +kernel

private def box12134_9_gram98_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_9_gram98_run0.bind (run row12134Orientation.signs 29 0x97bab765917487a3903197ba75a997a8a895b765917487a3958097ba75a997a8a895b7659031958075a99174903197ba97a8b765917487a397ba))).map Grid.toRows)
private def box12134_9_gram98_run32 : Option (Grid 12) := box12134_9_gram98_run32Rows.map Grid.ofRows
private theorem box12134_9_gram98_run32_eq : (box12134_9_gram98_run0.bind (run row12134Orientation.signs 29 0x97bab765917487a3903197ba75a997a8a895b765917487a3958097ba75a997a8a895b7659031958075a99174903197ba97a8b765917487a397ba)) = box12134_9_gram98_run32 := by decide +kernel

private theorem box12134_9_gram98_run : box12134_9_gram78_right.bind (run row12134Orientation.signs 61 0x97bab765917487a3903197ba75a997a8a895b765917487a3958097ba75a997a8a895b7659031958075a99174903197ba97a8b765917487a397ba75a997a8a895b765958075a99031958050989174903197ba97a8b76575b4917487a397ba97a8a895b495b76575b487a395ba54baa8b954b9b4a984a991a4a194) = box12134_9_gram98_run32 :=
  run_from_eq row12134Orientation.signs 32 29 0x97bab765917487a3903197ba75a997a8a895b765917487a3958097ba75a997a8a895b7659031958075a99174903197ba97a8b765917487a397ba75a997a8a895b765958075a99031958050989174903197ba97a8b76575b4917487a397ba97a8a895b495b76575b487a395ba54baa8b954b9b4a984a991a4a194 box12134_9_gram98_run0_eq (box12134_9_gram98_run32_eq)

private def box12134_9_gram98_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_9_gram98_run32 0 0 3 9 (69358615698395) false).map Grid.toRows)
private def box12134_9_gram98_left : Option (Grid 12) := box12134_9_gram98_leftRows.map Grid.ofRows
private theorem box12134_9_gram98_left_eq : splitChild? row12134Orientation.signs box12134_9_gram98_run32 0 0 3 9 (69358615698395) false = box12134_9_gram98_left := by decide +kernel

private def box12134_9_gram98_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_9_gram98_run32 0 0 3 9 (69358615698395) true).map Grid.toRows)
private def box12134_9_gram98_right : Option (Grid 12) := box12134_9_gram98_rightRows.map Grid.ofRows
private theorem box12134_9_gram98_right_eq : splitChild? row12134Orientation.signs box12134_9_gram98_run32 0 0 3 9 (69358615698395) true = box12134_9_gram98_right := by decide +kernel

private def box12134_9_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_9_gram98_left.bind (run row12134Orientation.signs 3 0xa09595809031))).map Grid.toRows)
private def box12134_9_gram99_run0 : Option (Grid 12) := box12134_9_gram99_run0Rows.map Grid.ofRows
private theorem box12134_9_gram99_run0_eq : (box12134_9_gram98_left.bind (run row12134Orientation.signs 3 0xa09595809031)) = box12134_9_gram99_run0 := by decide +kernel

private theorem box12134_9_gram99_run : box12134_9_gram98_left.bind (run row12134Orientation.signs 3 0xa09595809031) = box12134_9_gram99_run0 :=
  box12134_9_gram99_run0_eq

def box12134_9_gram99 : Tree 12 := .close 3 0xa09595809031
private theorem box12134_9_gram99_checked : box12134_9_gram99.checkToFrom row12134Orientation.signs (fun _ => false) box12134_9_gram98_left = true :=
  Tree.checkToFrom_close_eq box12134_9_gram99_run (by decide +kernel)

private def box12134_9_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_9_gram98_right.bind (run row12134Orientation.signs 12 0x87a1a871874171a881a7a895a19491748193918381739580))).map Grid.toRows)
private def box12134_9_gram100_run0 : Option (Grid 12) := box12134_9_gram100_run0Rows.map Grid.ofRows
private theorem box12134_9_gram100_run0_eq : (box12134_9_gram98_right.bind (run row12134Orientation.signs 12 0x87a1a871874171a881a7a895a19491748193918381739580)) = box12134_9_gram100_run0 := by decide +kernel

private theorem box12134_9_gram100_run : box12134_9_gram98_right.bind (run row12134Orientation.signs 12 0x87a1a871874171a881a7a895a19491748193918381739580) = box12134_9_gram100_run0 :=
  box12134_9_gram100_run0_eq

def box12134_9_gram100 : Tree 12 := .close 12 0x87a1a871874171a881a7a895a19491748193918381739580
private theorem box12134_9_gram100_checked : box12134_9_gram100.checkToFrom row12134Orientation.signs (fun _ => false) box12134_9_gram98_right = true :=
  Tree.checkToFrom_close_eq box12134_9_gram100_run (by decide +kernel)

def box12134_9_gram98 : Tree 12 := .split 61 0x97bab765917487a3903197ba75a997a8a895b765917487a3958097ba75a997a8a895b7659031958075a99174903197ba97a8b765917487a397ba75a997a8a895b765958075a99031958050989174903197ba97a8b76575b4917487a397ba97a8a895b495b76575b487a395ba54baa8b954b9b4a984a991a4a194 3 9 (69358615698395) box12134_9_gram99 box12134_9_gram100
private theorem box12134_9_gram98_checked : box12134_9_gram98.checkToFrom row12134Orientation.signs (fun _ => false) box12134_9_gram78_right = true :=
  Tree.checkToFrom_split_eq box12134_9_gram98_run box12134_9_gram98_left_eq box12134_9_gram98_right_eq box12134_9_gram99_checked box12134_9_gram100_checked

def box12134_9_gram78 : Tree 12 := .split 0 0x0 9 10 (161441033371359) box12134_9_gram79 box12134_9_gram98
private theorem box12134_9_gram78_checked : box12134_9_gram78.checkToFrom row12134Orientation.signs (fun _ => false) box12134_9_gram77_left = true :=
  Tree.checkToFrom_split_eq box12134_9_gram78_run box12134_9_gram78_left_eq box12134_9_gram78_right_eq box12134_9_gram79_checked box12134_9_gram98_checked

private theorem box12134_9_gram101_run : box12134_9_gram77_right.bind (run row12134Orientation.signs 0 0x0) = box12134_9_gram77_right :=
  run_from_zero row12134Orientation.signs 0 box12134_9_gram77_right

private def box12134_9_gram101_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_9_gram77_right 0 0 9 10 (161441033371359) false).map Grid.toRows)
private def box12134_9_gram101_left : Option (Grid 12) := box12134_9_gram101_leftRows.map Grid.ofRows
private theorem box12134_9_gram101_left_eq : splitChild? row12134Orientation.signs box12134_9_gram77_right 0 0 9 10 (161441033371359) false = box12134_9_gram101_left := by decide +kernel

private def box12134_9_gram101_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_9_gram77_right 0 0 9 10 (161441033371359) true).map Grid.toRows)
private def box12134_9_gram101_right : Option (Grid 12) := box12134_9_gram101_rightRows.map Grid.ofRows
private theorem box12134_9_gram101_right_eq : splitChild? row12134Orientation.signs box12134_9_gram77_right 0 0 9 10 (161441033371359) true = box12134_9_gram101_right := by decide +kernel

private def box12134_9_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_9_gram101_left.bind (run row12134Orientation.signs 1 0xb4a9))).map Grid.toRows)
private def box12134_9_gram102_run0 : Option (Grid 12) := box12134_9_gram102_run0Rows.map Grid.ofRows
private theorem box12134_9_gram102_run0_eq : (box12134_9_gram101_left.bind (run row12134Orientation.signs 1 0xb4a9)) = box12134_9_gram102_run0 := by decide +kernel

private theorem box12134_9_gram102_run : box12134_9_gram101_left.bind (run row12134Orientation.signs 1 0xb4a9) = box12134_9_gram102_run0 :=
  box12134_9_gram102_run0_eq

private def box12134_9_gram102_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_9_gram102_run0 0 0 3 9 (69358615698395) false).map Grid.toRows)
private def box12134_9_gram102_left : Option (Grid 12) := box12134_9_gram102_leftRows.map Grid.ofRows
private theorem box12134_9_gram102_left_eq : splitChild? row12134Orientation.signs box12134_9_gram102_run0 0 0 3 9 (69358615698395) false = box12134_9_gram102_left := by decide +kernel

private def box12134_9_gram102_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_9_gram102_run0 0 0 3 9 (69358615698395) true).map Grid.toRows)
private def box12134_9_gram102_right : Option (Grid 12) := box12134_9_gram102_rightRows.map Grid.ofRows
private theorem box12134_9_gram102_right_eq : splitChild? row12134Orientation.signs box12134_9_gram102_run0 0 0 3 9 (69358615698395) true = box12134_9_gram102_right := by decide +kernel

private def box12134_9_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_9_gram102_left.bind (run row12134Orientation.signs 5 0x40314310403143a95398))).map Grid.toRows)
private def box12134_9_gram103_run0 : Option (Grid 12) := box12134_9_gram103_run0Rows.map Grid.ofRows
private theorem box12134_9_gram103_run0_eq : (box12134_9_gram102_left.bind (run row12134Orientation.signs 5 0x40314310403143a95398)) = box12134_9_gram103_run0 := by decide +kernel

private theorem box12134_9_gram103_run : box12134_9_gram102_left.bind (run row12134Orientation.signs 5 0x40314310403143a95398) = box12134_9_gram103_run0 :=
  box12134_9_gram103_run0_eq

private def box12134_9_gram103_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_9_gram103_run0 0 0 3 10 (-46338011280155) false).map Grid.toRows)
private def box12134_9_gram103_left : Option (Grid 12) := box12134_9_gram103_leftRows.map Grid.ofRows
private theorem box12134_9_gram103_left_eq : splitChild? row12134Orientation.signs box12134_9_gram103_run0 0 0 3 10 (-46338011280155) false = box12134_9_gram103_left := by decide +kernel

private def box12134_9_gram103_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_9_gram103_run0 0 0 3 10 (-46338011280155) true).map Grid.toRows)
private def box12134_9_gram103_right : Option (Grid 12) := box12134_9_gram103_rightRows.map Grid.ofRows
private theorem box12134_9_gram103_right_eq : splitChild? row12134Orientation.signs box12134_9_gram103_run0 0 0 3 10 (-46338011280155) true = box12134_9_gram103_right := by decide +kernel

private def box12134_9_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_9_gram103_left.bind (run row12134Orientation.signs 7 0x93baa3b9b3a7b765b39475a34310))).map Grid.toRows)
private def box12134_9_gram104_run0 : Option (Grid 12) := box12134_9_gram104_run0Rows.map Grid.ofRows
private theorem box12134_9_gram104_run0_eq : (box12134_9_gram103_left.bind (run row12134Orientation.signs 7 0x93baa3b9b3a7b765b39475a34310)) = box12134_9_gram104_run0 := by decide +kernel

private theorem box12134_9_gram104_run : box12134_9_gram103_left.bind (run row12134Orientation.signs 7 0x93baa3b9b3a7b765b39475a34310) = box12134_9_gram104_run0 :=
  box12134_9_gram104_run0_eq

def box12134_9_gram104 : Tree 12 := .close 7 0x93baa3b9b3a7b765b39475a34310
private theorem box12134_9_gram104_checked : box12134_9_gram104.checkToFrom row12134Orientation.signs (fun _ => false) box12134_9_gram103_left = true :=
  Tree.checkToFrom_close_eq box12134_9_gram104_run (by decide +kernel)

private def box12134_9_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_9_gram103_right.bind (run row12134Orientation.signs 10 0x304143bab4a9b3a9a9b393a8b3a7b394a8934310))).map Grid.toRows)
private def box12134_9_gram105_run0 : Option (Grid 12) := box12134_9_gram105_run0Rows.map Grid.ofRows
private theorem box12134_9_gram105_run0_eq : (box12134_9_gram103_right.bind (run row12134Orientation.signs 10 0x304143bab4a9b3a9a9b393a8b3a7b394a8934310)) = box12134_9_gram105_run0 := by decide +kernel

private theorem box12134_9_gram105_run : box12134_9_gram103_right.bind (run row12134Orientation.signs 10 0x304143bab4a9b3a9a9b393a8b3a7b394a8934310) = box12134_9_gram105_run0 :=
  box12134_9_gram105_run0_eq

def box12134_9_gram105 : Tree 12 := .close 10 0x304143bab4a9b3a9a9b393a8b3a7b394a8934310
private theorem box12134_9_gram105_checked : box12134_9_gram105.checkToFrom row12134Orientation.signs (fun _ => false) box12134_9_gram103_right = true :=
  Tree.checkToFrom_close_eq box12134_9_gram105_run (by decide +kernel)

def box12134_9_gram103 : Tree 12 := .split 5 0x40314310403143a95398 3 10 (-46338011280155) box12134_9_gram104 box12134_9_gram105
private theorem box12134_9_gram103_checked : box12134_9_gram103.checkToFrom row12134Orientation.signs (fun _ => false) box12134_9_gram102_left = true :=
  Tree.checkToFrom_split_eq box12134_9_gram103_run box12134_9_gram103_left_eq box12134_9_gram103_right_eq box12134_9_gram104_checked box12134_9_gram105_checked

private def box12134_9_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_9_gram102_right.bind (run row12134Orientation.signs 4 0x40314310403143a9))).map Grid.toRows)
private def box12134_9_gram106_run0 : Option (Grid 12) := box12134_9_gram106_run0Rows.map Grid.ofRows
private theorem box12134_9_gram106_run0_eq : (box12134_9_gram102_right.bind (run row12134Orientation.signs 4 0x40314310403143a9)) = box12134_9_gram106_run0 := by decide +kernel

private theorem box12134_9_gram106_run : box12134_9_gram102_right.bind (run row12134Orientation.signs 4 0x40314310403143a9) = box12134_9_gram106_run0 :=
  box12134_9_gram106_run0_eq

private def box12134_9_gram106_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_9_gram106_run0 0 0 3 9 (92379220116636) false).map Grid.toRows)
private def box12134_9_gram106_left : Option (Grid 12) := box12134_9_gram106_leftRows.map Grid.ofRows
private theorem box12134_9_gram106_left_eq : splitChild? row12134Orientation.signs box12134_9_gram106_run0 0 0 3 9 (92379220116636) false = box12134_9_gram106_left := by decide +kernel

private def box12134_9_gram106_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_9_gram106_run0 0 0 3 9 (92379220116636) true).map Grid.toRows)
private def box12134_9_gram106_right : Option (Grid 12) := box12134_9_gram106_rightRows.map Grid.ofRows
private theorem box12134_9_gram106_right_eq : splitChild? row12134Orientation.signs box12134_9_gram106_run0 0 0 3 9 (92379220116636) true = box12134_9_gram106_right := by decide +kernel

private def box12134_9_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_9_gram106_left.bind (run row12134Orientation.signs 9 0xa3b9b3a9b3a7a3944310403143a9b3944310))).map Grid.toRows)
private def box12134_9_gram107_run0 : Option (Grid 12) := box12134_9_gram107_run0Rows.map Grid.ofRows
private theorem box12134_9_gram107_run0_eq : (box12134_9_gram106_left.bind (run row12134Orientation.signs 9 0xa3b9b3a9b3a7a3944310403143a9b3944310)) = box12134_9_gram107_run0 := by decide +kernel

private theorem box12134_9_gram107_run : box12134_9_gram106_left.bind (run row12134Orientation.signs 9 0xa3b9b3a9b3a7a3944310403143a9b3944310) = box12134_9_gram107_run0 :=
  box12134_9_gram107_run0_eq

def box12134_9_gram107 : Tree 12 := .close 9 0xa3b9b3a9b3a7a3944310403143a9b3944310
private theorem box12134_9_gram107_checked : box12134_9_gram107.checkToFrom row12134Orientation.signs (fun _ => false) box12134_9_gram106_left = true :=
  Tree.checkToFrom_close_eq box12134_9_gram107_run (by decide +kernel)

private def box12134_9_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_9_gram106_right.bind (run row12134Orientation.signs 22 0xa9b393baa3b9b3a9b3a7a394b7a3431043bab3a9b3a7b765a39475a340314310b3944031431043a940314310))).map Grid.toRows)
private def box12134_9_gram108_run0 : Option (Grid 12) := box12134_9_gram108_run0Rows.map Grid.ofRows
private theorem box12134_9_gram108_run0_eq : (box12134_9_gram106_right.bind (run row12134Orientation.signs 22 0xa9b393baa3b9b3a9b3a7a394b7a3431043bab3a9b3a7b765a39475a340314310b3944031431043a940314310)) = box12134_9_gram108_run0 := by decide +kernel

private theorem box12134_9_gram108_run : box12134_9_gram106_right.bind (run row12134Orientation.signs 22 0xa9b393baa3b9b3a9b3a7a394b7a3431043bab3a9b3a7b765a39475a340314310b3944031431043a940314310) = box12134_9_gram108_run0 :=
  box12134_9_gram108_run0_eq

def box12134_9_gram108 : Tree 12 := .close 22 0xa9b393baa3b9b3a9b3a7a394b7a3431043bab3a9b3a7b765a39475a340314310b3944031431043a940314310
private theorem box12134_9_gram108_checked : box12134_9_gram108.checkToFrom row12134Orientation.signs (fun _ => false) box12134_9_gram106_right = true :=
  Tree.checkToFrom_close_eq box12134_9_gram108_run (by decide +kernel)

def box12134_9_gram106 : Tree 12 := .split 4 0x40314310403143a9 3 9 (92379220116636) box12134_9_gram107 box12134_9_gram108
private theorem box12134_9_gram106_checked : box12134_9_gram106.checkToFrom row12134Orientation.signs (fun _ => false) box12134_9_gram102_right = true :=
  Tree.checkToFrom_split_eq box12134_9_gram106_run box12134_9_gram106_left_eq box12134_9_gram106_right_eq box12134_9_gram107_checked box12134_9_gram108_checked

def box12134_9_gram102 : Tree 12 := .split 1 0xb4a9 3 9 (69358615698395) box12134_9_gram103 box12134_9_gram106
private theorem box12134_9_gram102_checked : box12134_9_gram102.checkToFrom row12134Orientation.signs (fun _ => false) box12134_9_gram101_left = true :=
  Tree.checkToFrom_split_eq box12134_9_gram102_run box12134_9_gram102_left_eq box12134_9_gram102_right_eq box12134_9_gram103_checked box12134_9_gram106_checked

private def box12134_9_gram109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_9_gram101_right.bind (run row12134Orientation.signs 32 0xa09595809031917497ba97a5b765958075a99031958093a89031917497a5a8959580903197bab765917475a397ba93a853a8539897a5a895b76575a395ba539895a491a4a194))).map Grid.toRows)
private def box12134_9_gram109_run0 : Option (Grid 12) := box12134_9_gram109_run0Rows.map Grid.ofRows
private theorem box12134_9_gram109_run0_eq : (box12134_9_gram101_right.bind (run row12134Orientation.signs 32 0xa09595809031917497ba97a5b765958075a99031958093a89031917497a5a8959580903197bab765917475a397ba93a853a8539897a5a895b76575a395ba539895a491a4a194)) = box12134_9_gram109_run0 := by decide +kernel

private def box12134_9_gram109_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_9_gram109_run0.bind (run row12134Orientation.signs 3 0xa09595809031))).map Grid.toRows)
private def box12134_9_gram109_run32 : Option (Grid 12) := box12134_9_gram109_run32Rows.map Grid.ofRows
private theorem box12134_9_gram109_run32_eq : (box12134_9_gram109_run0.bind (run row12134Orientation.signs 3 0xa09595809031)) = box12134_9_gram109_run32 := by decide +kernel

private theorem box12134_9_gram109_run : box12134_9_gram101_right.bind (run row12134Orientation.signs 35 0xa09595809031917497ba97a5b765958075a99031958093a89031917497a5a8959580903197bab765917475a397ba93a853a8539897a5a895b76575a395ba539895a491a4a194) = box12134_9_gram109_run32 :=
  run_from_eq row12134Orientation.signs 32 3 0xa09595809031917497ba97a5b765958075a99031958093a89031917497a5a8959580903197bab765917475a397ba93a853a8539897a5a895b76575a395ba539895a491a4a194 box12134_9_gram109_run0_eq (box12134_9_gram109_run32_eq)

def box12134_9_gram109 : Tree 12 := .close 35 0xa09595809031917497ba97a5b765958075a99031958093a89031917497a5a8959580903197bab765917475a397ba93a853a8539897a5a895b76575a395ba539895a491a4a194
private theorem box12134_9_gram109_checked : box12134_9_gram109.checkToFrom row12134Orientation.signs (fun _ => false) box12134_9_gram101_right = true :=
  Tree.checkToFrom_close_eq box12134_9_gram109_run (by decide +kernel)

def box12134_9_gram101 : Tree 12 := .split 0 0x0 9 10 (161441033371359) box12134_9_gram102 box12134_9_gram109
private theorem box12134_9_gram101_checked : box12134_9_gram101.checkToFrom row12134Orientation.signs (fun _ => false) box12134_9_gram77_right = true :=
  Tree.checkToFrom_split_eq box12134_9_gram101_run box12134_9_gram101_left_eq box12134_9_gram101_right_eq box12134_9_gram102_checked box12134_9_gram109_checked

def box12134_9_gram77 : Tree 12 := .split 2 0x95ba91a4 3 10 (-69358615698396) box12134_9_gram78 box12134_9_gram101
theorem box12134_9_gram77_checked : box12134_9_gram77.checkToFrom row12134Orientation.signs (fun _ => false) box12134_9_gram37_right = true :=
  Tree.checkToFrom_split_eq box12134_9_gram77_run box12134_9_gram77_left_eq box12134_9_gram77_right_eq box12134_9_gram78_checked box12134_9_gram101_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
