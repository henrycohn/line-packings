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
private def box12134_9_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_9_gram37_left.bind (run row12134Orientation.signs 2 0xb4a997a4))).map Grid.toRows)
private def box12134_9_gram38_run0 : Option (Grid 12) := box12134_9_gram38_run0Rows.map Grid.ofRows
private theorem box12134_9_gram38_run0_eq : (box12134_9_gram37_left.bind (run row12134Orientation.signs 2 0xb4a997a4)) = box12134_9_gram38_run0 := by decide +kernel

private theorem box12134_9_gram38_run : box12134_9_gram37_left.bind (run row12134Orientation.signs 2 0xb4a997a4) = box12134_9_gram38_run0 :=
  box12134_9_gram38_run0_eq

private def box12134_9_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_9_gram38_run0 0 0 3 10 (-69358615698396) false).map Grid.toRows)
private def box12134_9_gram38_left : Option (Grid 12) := box12134_9_gram38_leftRows.map Grid.ofRows
private theorem box12134_9_gram38_left_eq : splitChild? row12134Orientation.signs box12134_9_gram38_run0 0 0 3 10 (-69358615698396) false = box12134_9_gram38_left := by decide +kernel

private def box12134_9_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_9_gram38_run0 0 0 3 10 (-69358615698396) true).map Grid.toRows)
private def box12134_9_gram38_right : Option (Grid 12) := box12134_9_gram38_rightRows.map Grid.ofRows
private theorem box12134_9_gram38_right_eq : splitChild? row12134Orientation.signs box12134_9_gram38_run0 0 0 3 10 (-69358615698396) true = box12134_9_gram38_right := by decide +kernel

private def box12134_9_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_9_gram38_left.bind (run row12134Orientation.signs 1 0xb3a7))).map Grid.toRows)
private def box12134_9_gram39_run0 : Option (Grid 12) := box12134_9_gram39_run0Rows.map Grid.ofRows
private theorem box12134_9_gram39_run0_eq : (box12134_9_gram38_left.bind (run row12134Orientation.signs 1 0xb3a7)) = box12134_9_gram39_run0 := by decide +kernel

private theorem box12134_9_gram39_run : box12134_9_gram38_left.bind (run row12134Orientation.signs 1 0xb3a7) = box12134_9_gram39_run0 :=
  box12134_9_gram39_run0_eq

private def box12134_9_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_9_gram39_run0 0 0 3 9 (69358615698395) false).map Grid.toRows)
private def box12134_9_gram39_left : Option (Grid 12) := box12134_9_gram39_leftRows.map Grid.ofRows
private theorem box12134_9_gram39_left_eq : splitChild? row12134Orientation.signs box12134_9_gram39_run0 0 0 3 9 (69358615698395) false = box12134_9_gram39_left := by decide +kernel

private def box12134_9_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_9_gram39_run0 0 0 3 9 (69358615698395) true).map Grid.toRows)
private def box12134_9_gram39_right : Option (Grid 12) := box12134_9_gram39_rightRows.map Grid.ofRows
private theorem box12134_9_gram39_right_eq : splitChild? row12134Orientation.signs box12134_9_gram39_run0 0 0 3 9 (69358615698395) true = box12134_9_gram39_right := by decide +kernel

private def box12134_9_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_9_gram39_left.bind (run row12134Orientation.signs 2 0x43b9b398))).map Grid.toRows)
private def box12134_9_gram40_run0 : Option (Grid 12) := box12134_9_gram40_run0Rows.map Grid.ofRows
private theorem box12134_9_gram40_run0_eq : (box12134_9_gram39_left.bind (run row12134Orientation.signs 2 0x43b9b398)) = box12134_9_gram40_run0 := by decide +kernel

private theorem box12134_9_gram40_run : box12134_9_gram39_left.bind (run row12134Orientation.signs 2 0x43b9b398) = box12134_9_gram40_run0 :=
  box12134_9_gram40_run0_eq

private def box12134_9_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_9_gram40_run0 0 0 9 10 (69358615698395) false).map Grid.toRows)
private def box12134_9_gram40_left : Option (Grid 12) := box12134_9_gram40_leftRows.map Grid.ofRows
private theorem box12134_9_gram40_left_eq : splitChild? row12134Orientation.signs box12134_9_gram40_run0 0 0 9 10 (69358615698395) false = box12134_9_gram40_left := by decide +kernel

private def box12134_9_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_9_gram40_run0 0 0 9 10 (69358615698395) true).map Grid.toRows)
private def box12134_9_gram40_right : Option (Grid 12) := box12134_9_gram40_rightRows.map Grid.ofRows
private theorem box12134_9_gram40_right_eq : splitChild? row12134Orientation.signs box12134_9_gram40_run0 0 0 9 10 (69358615698395) true = box12134_9_gram40_right := by decide +kernel

private def box12134_9_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_9_gram40_left.bind (run row12134Orientation.signs 22 0x97a39783874093ba84b9a3b9a9b4b894708487a3a893403184b9b4a9a9b4b894b394849384b9b4a943a997a4))).map Grid.toRows)
private def box12134_9_gram41_run0 : Option (Grid 12) := box12134_9_gram41_run0Rows.map Grid.ofRows
private theorem box12134_9_gram41_run0_eq : (box12134_9_gram40_left.bind (run row12134Orientation.signs 22 0x97a39783874093ba84b9a3b9a9b4b894708487a3a893403184b9b4a9a9b4b894b394849384b9b4a943a997a4)) = box12134_9_gram41_run0 := by decide +kernel

private theorem box12134_9_gram41_run : box12134_9_gram40_left.bind (run row12134Orientation.signs 22 0x97a39783874093ba84b9a3b9a9b4b894708487a3a893403184b9b4a9a9b4b894b394849384b9b4a943a997a4) = box12134_9_gram41_run0 :=
  box12134_9_gram41_run0_eq

def box12134_9_gram41 : Tree 12 := .close 22 0x97a39783874093ba84b9a3b9a9b4b894708487a3a893403184b9b4a9a9b4b894b394849384b9b4a943a997a4
private theorem box12134_9_gram41_checked : box12134_9_gram41.checkToFrom row12134Orientation.signs (fun _ => false) box12134_9_gram40_left = true :=
  Tree.checkToFrom_close_eq box12134_9_gram41_run (by decide +kernel)

private def box12134_9_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_9_gram40_right.bind (run row12134Orientation.signs 6 0x5398b3944310403143104031))).map Grid.toRows)
private def box12134_9_gram42_run0 : Option (Grid 12) := box12134_9_gram42_run0Rows.map Grid.ofRows
private theorem box12134_9_gram42_run0_eq : (box12134_9_gram40_right.bind (run row12134Orientation.signs 6 0x5398b3944310403143104031)) = box12134_9_gram42_run0 := by decide +kernel

private theorem box12134_9_gram42_run : box12134_9_gram40_right.bind (run row12134Orientation.signs 6 0x5398b3944310403143104031) = box12134_9_gram42_run0 :=
  box12134_9_gram42_run0_eq

private def box12134_9_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_9_gram42_run0 0 0 3 10 (-92379220116637) false).map Grid.toRows)
private def box12134_9_gram42_left : Option (Grid 12) := box12134_9_gram42_leftRows.map Grid.ofRows
private theorem box12134_9_gram42_left_eq : splitChild? row12134Orientation.signs box12134_9_gram42_run0 0 0 3 10 (-92379220116637) false = box12134_9_gram42_left := by decide +kernel

private def box12134_9_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_9_gram42_run0 0 0 3 10 (-92379220116637) true).map Grid.toRows)
private def box12134_9_gram42_right : Option (Grid 12) := box12134_9_gram42_rightRows.map Grid.ofRows
private theorem box12134_9_gram42_right_eq : splitChild? row12134Orientation.signs box12134_9_gram42_run0 0 0 3 10 (-92379220116637) true = box12134_9_gram42_right := by decide +kernel

private def box12134_9_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_9_gram42_left.bind (run row12134Orientation.signs 7 0xa397a97497a3978393ba87a3a893))).map Grid.toRows)
private def box12134_9_gram43_run0 : Option (Grid 12) := box12134_9_gram43_run0Rows.map Grid.ofRows
private theorem box12134_9_gram43_run0_eq : (box12134_9_gram42_left.bind (run row12134Orientation.signs 7 0xa397a97497a3978393ba87a3a893)) = box12134_9_gram43_run0 := by decide +kernel

private theorem box12134_9_gram43_run : box12134_9_gram42_left.bind (run row12134Orientation.signs 7 0xa397a97497a3978393ba87a3a893) = box12134_9_gram43_run0 :=
  box12134_9_gram43_run0_eq

def box12134_9_gram43 : Tree 12 := .close 7 0xa397a97497a3978393ba87a3a893
private theorem box12134_9_gram43_checked : box12134_9_gram43.checkToFrom row12134Orientation.signs (fun _ => false) box12134_9_gram42_left = true :=
  Tree.checkToFrom_close_eq box12134_9_gram43_run (by decide +kernel)

private def box12134_9_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_9_gram42_right.bind (run row12134Orientation.signs 5 0xa3b9b3a9b3a7b76575a3))).map Grid.toRows)
private def box12134_9_gram44_run0 : Option (Grid 12) := box12134_9_gram44_run0Rows.map Grid.ofRows
private theorem box12134_9_gram44_run0_eq : (box12134_9_gram42_right.bind (run row12134Orientation.signs 5 0xa3b9b3a9b3a7b76575a3)) = box12134_9_gram44_run0 := by decide +kernel

private theorem box12134_9_gram44_run : box12134_9_gram42_right.bind (run row12134Orientation.signs 5 0xa3b9b3a9b3a7b76575a3) = box12134_9_gram44_run0 :=
  box12134_9_gram44_run0_eq

def box12134_9_gram44 : Tree 12 := .close 5 0xa3b9b3a9b3a7b76575a3
private theorem box12134_9_gram44_checked : box12134_9_gram44.checkToFrom row12134Orientation.signs (fun _ => false) box12134_9_gram42_right = true :=
  Tree.checkToFrom_close_eq box12134_9_gram44_run (by decide +kernel)

def box12134_9_gram42 : Tree 12 := .split 6 0x5398b3944310403143104031 3 10 (-92379220116637) box12134_9_gram43 box12134_9_gram44
private theorem box12134_9_gram42_checked : box12134_9_gram42.checkToFrom row12134Orientation.signs (fun _ => false) box12134_9_gram40_right = true :=
  Tree.checkToFrom_split_eq box12134_9_gram42_run box12134_9_gram42_left_eq box12134_9_gram42_right_eq box12134_9_gram43_checked box12134_9_gram44_checked

def box12134_9_gram40 : Tree 12 := .split 2 0x43b9b398 9 10 (69358615698395) box12134_9_gram41 box12134_9_gram42
private theorem box12134_9_gram40_checked : box12134_9_gram40.checkToFrom row12134Orientation.signs (fun _ => false) box12134_9_gram39_left = true :=
  Tree.checkToFrom_split_eq box12134_9_gram40_run box12134_9_gram40_left_eq box12134_9_gram40_right_eq box12134_9_gram41_checked box12134_9_gram42_checked

private theorem box12134_9_gram45_run : box12134_9_gram39_right.bind (run row12134Orientation.signs 0 0x0) = box12134_9_gram39_right :=
  run_from_zero row12134Orientation.signs 0 box12134_9_gram39_right

private def box12134_9_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_9_gram39_right 0 0 9 10 (69358615698395) false).map Grid.toRows)
private def box12134_9_gram45_left : Option (Grid 12) := box12134_9_gram45_leftRows.map Grid.ofRows
private theorem box12134_9_gram45_left_eq : splitChild? row12134Orientation.signs box12134_9_gram39_right 0 0 9 10 (69358615698395) false = box12134_9_gram45_left := by decide +kernel

private def box12134_9_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_9_gram39_right 0 0 9 10 (69358615698395) true).map Grid.toRows)
private def box12134_9_gram45_right : Option (Grid 12) := box12134_9_gram45_rightRows.map Grid.ofRows
private theorem box12134_9_gram45_right_eq : splitChild? row12134Orientation.signs box12134_9_gram39_right 0 0 9 10 (69358615698395) true = box12134_9_gram45_right := by decide +kernel

private def box12134_9_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_9_gram45_left.bind (run row12134Orientation.signs 24 0xb4a9a9b4403143ba84b9b4a9b3a943a9a9b4b8a3a893b4a9b3a9a9b4b4a9a9b4b4a9a9b4b394b4a943a9a9b4b4a997a4))).map Grid.toRows)
private def box12134_9_gram46_run0 : Option (Grid 12) := box12134_9_gram46_run0Rows.map Grid.ofRows
private theorem box12134_9_gram46_run0_eq : (box12134_9_gram45_left.bind (run row12134Orientation.signs 24 0xb4a9a9b4403143ba84b9b4a9b3a943a9a9b4b8a3a893b4a9b3a9a9b4b4a9a9b4b4a9a9b4b394b4a943a9a9b4b4a997a4)) = box12134_9_gram46_run0 := by decide +kernel

private theorem box12134_9_gram46_run : box12134_9_gram45_left.bind (run row12134Orientation.signs 24 0xb4a9a9b4403143ba84b9b4a9b3a943a9a9b4b8a3a893b4a9b3a9a9b4b4a9a9b4b4a9a9b4b394b4a943a9a9b4b4a997a4) = box12134_9_gram46_run0 :=
  box12134_9_gram46_run0_eq

private def box12134_9_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_9_gram46_run0 0 0 3 9 (92379220116636) false).map Grid.toRows)
private def box12134_9_gram46_left : Option (Grid 12) := box12134_9_gram46_leftRows.map Grid.ofRows
private theorem box12134_9_gram46_left_eq : splitChild? row12134Orientation.signs box12134_9_gram46_run0 0 0 3 9 (92379220116636) false = box12134_9_gram46_left := by decide +kernel

private def box12134_9_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_9_gram46_run0 0 0 3 9 (92379220116636) true).map Grid.toRows)
private def box12134_9_gram46_right : Option (Grid 12) := box12134_9_gram46_rightRows.map Grid.ofRows
private theorem box12134_9_gram46_right_eq : splitChild? row12134Orientation.signs box12134_9_gram46_run0 0 0 3 9 (92379220116636) true = box12134_9_gram46_right := by decide +kernel

private def box12134_9_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_9_gram46_left.bind (run row12134Orientation.signs 7 0xb3a9b3a7a397b79497a397838740))).map Grid.toRows)
private def box12134_9_gram47_run0 : Option (Grid 12) := box12134_9_gram47_run0Rows.map Grid.ofRows
private theorem box12134_9_gram47_run0_eq : (box12134_9_gram46_left.bind (run row12134Orientation.signs 7 0xb3a9b3a7a397b79497a397838740)) = box12134_9_gram47_run0 := by decide +kernel

private theorem box12134_9_gram47_run : box12134_9_gram46_left.bind (run row12134Orientation.signs 7 0xb3a9b3a7a397b79497a397838740) = box12134_9_gram47_run0 :=
  box12134_9_gram47_run0_eq

def box12134_9_gram47 : Tree 12 := .close 7 0xb3a9b3a7a397b79497a397838740
private theorem box12134_9_gram47_checked : box12134_9_gram47.checkToFrom row12134Orientation.signs (fun _ => false) box12134_9_gram46_left = true :=
  Tree.checkToFrom_close_eq box12134_9_gram47_run (by decide +kernel)

private def box12134_9_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_9_gram46_right.bind (run row12134Orientation.signs 9 0xb3a7a397b7949783874084a9b3a987a3a893))).map Grid.toRows)
private def box12134_9_gram48_run0 : Option (Grid 12) := box12134_9_gram48_run0Rows.map Grid.ofRows
private theorem box12134_9_gram48_run0_eq : (box12134_9_gram46_right.bind (run row12134Orientation.signs 9 0xb3a7a397b7949783874084a9b3a987a3a893)) = box12134_9_gram48_run0 := by decide +kernel

private theorem box12134_9_gram48_run : box12134_9_gram46_right.bind (run row12134Orientation.signs 9 0xb3a7a397b7949783874084a9b3a987a3a893) = box12134_9_gram48_run0 :=
  box12134_9_gram48_run0_eq

def box12134_9_gram48 : Tree 12 := .close 9 0xb3a7a397b7949783874084a9b3a987a3a893
private theorem box12134_9_gram48_checked : box12134_9_gram48.checkToFrom row12134Orientation.signs (fun _ => false) box12134_9_gram46_right = true :=
  Tree.checkToFrom_close_eq box12134_9_gram48_run (by decide +kernel)

def box12134_9_gram46 : Tree 12 := .split 24 0xb4a9a9b4403143ba84b9b4a9b3a943a9a9b4b8a3a893b4a9b3a9a9b4b4a9a9b4b4a9a9b4b394b4a943a9a9b4b4a997a4 3 9 (92379220116636) box12134_9_gram47 box12134_9_gram48
private theorem box12134_9_gram46_checked : box12134_9_gram46.checkToFrom row12134Orientation.signs (fun _ => false) box12134_9_gram45_left = true :=
  Tree.checkToFrom_split_eq box12134_9_gram46_run box12134_9_gram46_left_eq box12134_9_gram46_right_eq box12134_9_gram47_checked box12134_9_gram48_checked

private def box12134_9_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_9_gram45_right.bind (run row12134Orientation.signs 1 0xb4a9))).map Grid.toRows)
private def box12134_9_gram49_run0 : Option (Grid 12) := box12134_9_gram49_run0Rows.map Grid.ofRows
private theorem box12134_9_gram49_run0_eq : (box12134_9_gram45_right.bind (run row12134Orientation.signs 1 0xb4a9)) = box12134_9_gram49_run0 := by decide +kernel

private theorem box12134_9_gram49_run : box12134_9_gram45_right.bind (run row12134Orientation.signs 1 0xb4a9) = box12134_9_gram49_run0 :=
  box12134_9_gram49_run0_eq

private def box12134_9_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_9_gram49_run0 0 0 3 9 (92379220116636) false).map Grid.toRows)
private def box12134_9_gram49_left : Option (Grid 12) := box12134_9_gram49_leftRows.map Grid.ofRows
private theorem box12134_9_gram49_left_eq : splitChild? row12134Orientation.signs box12134_9_gram49_run0 0 0 3 9 (92379220116636) false = box12134_9_gram49_left := by decide +kernel

private def box12134_9_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_9_gram49_run0 0 0 3 9 (92379220116636) true).map Grid.toRows)
private def box12134_9_gram49_right : Option (Grid 12) := box12134_9_gram49_rightRows.map Grid.ofRows
private theorem box12134_9_gram49_right_eq : splitChild? row12134Orientation.signs box12134_9_gram49_run0 0 0 3 9 (92379220116636) true = box12134_9_gram49_right := by decide +kernel

private def box12134_9_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_9_gram49_left.bind (run row12134Orientation.signs 2 0xb39443a9))).map Grid.toRows)
private def box12134_9_gram50_run0 : Option (Grid 12) := box12134_9_gram50_run0Rows.map Grid.ofRows
private theorem box12134_9_gram50_run0_eq : (box12134_9_gram49_left.bind (run row12134Orientation.signs 2 0xb39443a9)) = box12134_9_gram50_run0 := by decide +kernel

private theorem box12134_9_gram50_run : box12134_9_gram49_left.bind (run row12134Orientation.signs 2 0xb39443a9) = box12134_9_gram50_run0 :=
  box12134_9_gram50_run0_eq

private def box12134_9_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_9_gram50_run0 0 0 3 10 (-92379220116637) false).map Grid.toRows)
private def box12134_9_gram50_left : Option (Grid 12) := box12134_9_gram50_leftRows.map Grid.ofRows
private theorem box12134_9_gram50_left_eq : splitChild? row12134Orientation.signs box12134_9_gram50_run0 0 0 3 10 (-92379220116637) false = box12134_9_gram50_left := by decide +kernel

private def box12134_9_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_9_gram50_run0 0 0 3 10 (-92379220116637) true).map Grid.toRows)
private def box12134_9_gram50_right : Option (Grid 12) := box12134_9_gram50_rightRows.map Grid.ofRows
private theorem box12134_9_gram50_right_eq : splitChild? row12134Orientation.signs box12134_9_gram50_run0 0 0 3 10 (-92379220116637) true = box12134_9_gram50_right := by decide +kernel

private def box12134_9_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_9_gram50_left.bind (run row12134Orientation.signs 12 0xb3a9b3a7b794b394a97497a3978343b943a9b3a787a3a893))).map Grid.toRows)
private def box12134_9_gram51_run0 : Option (Grid 12) := box12134_9_gram51_run0Rows.map Grid.ofRows
private theorem box12134_9_gram51_run0_eq : (box12134_9_gram50_left.bind (run row12134Orientation.signs 12 0xb3a9b3a7b794b394a97497a3978343b943a9b3a787a3a893)) = box12134_9_gram51_run0 := by decide +kernel

private theorem box12134_9_gram51_run : box12134_9_gram50_left.bind (run row12134Orientation.signs 12 0xb3a9b3a7b794b394a97497a3978343b943a9b3a787a3a893) = box12134_9_gram51_run0 :=
  box12134_9_gram51_run0_eq

def box12134_9_gram51 : Tree 12 := .close 12 0xb3a9b3a7b794b394a97497a3978343b943a9b3a787a3a893
private theorem box12134_9_gram51_checked : box12134_9_gram51.checkToFrom row12134Orientation.signs (fun _ => false) box12134_9_gram50_left = true :=
  Tree.checkToFrom_close_eq box12134_9_gram51_run (by decide +kernel)

private def box12134_9_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_9_gram50_right.bind (run row12134Orientation.signs 11 0x93baa3b9b3a7b794b39497a3978343b9b3a787a3a893))).map Grid.toRows)
private def box12134_9_gram52_run0 : Option (Grid 12) := box12134_9_gram52_run0Rows.map Grid.ofRows
private theorem box12134_9_gram52_run0_eq : (box12134_9_gram50_right.bind (run row12134Orientation.signs 11 0x93baa3b9b3a7b794b39497a3978343b9b3a787a3a893)) = box12134_9_gram52_run0 := by decide +kernel

private theorem box12134_9_gram52_run : box12134_9_gram50_right.bind (run row12134Orientation.signs 11 0x93baa3b9b3a7b794b39497a3978343b9b3a787a3a893) = box12134_9_gram52_run0 :=
  box12134_9_gram52_run0_eq

def box12134_9_gram52 : Tree 12 := .close 11 0x93baa3b9b3a7b794b39497a3978343b9b3a787a3a893
private theorem box12134_9_gram52_checked : box12134_9_gram52.checkToFrom row12134Orientation.signs (fun _ => false) box12134_9_gram50_right = true :=
  Tree.checkToFrom_close_eq box12134_9_gram52_run (by decide +kernel)

def box12134_9_gram50 : Tree 12 := .split 2 0xb39443a9 3 10 (-92379220116637) box12134_9_gram51 box12134_9_gram52
private theorem box12134_9_gram50_checked : box12134_9_gram50.checkToFrom row12134Orientation.signs (fun _ => false) box12134_9_gram49_left = true :=
  Tree.checkToFrom_split_eq box12134_9_gram50_run box12134_9_gram50_left_eq box12134_9_gram50_right_eq box12134_9_gram51_checked box12134_9_gram52_checked

private theorem box12134_9_gram53_run : box12134_9_gram49_right.bind (run row12134Orientation.signs 0 0x0) = box12134_9_gram49_right :=
  run_from_zero row12134Orientation.signs 0 box12134_9_gram49_right

private def box12134_9_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_9_gram49_right 0 0 3 10 (-92379220116637) false).map Grid.toRows)
private def box12134_9_gram53_left : Option (Grid 12) := box12134_9_gram53_leftRows.map Grid.ofRows
private theorem box12134_9_gram53_left_eq : splitChild? row12134Orientation.signs box12134_9_gram49_right 0 0 3 10 (-92379220116637) false = box12134_9_gram53_left := by decide +kernel

private def box12134_9_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_9_gram49_right 0 0 3 10 (-92379220116637) true).map Grid.toRows)
private def box12134_9_gram53_right : Option (Grid 12) := box12134_9_gram53_rightRows.map Grid.ofRows
private theorem box12134_9_gram53_right_eq : splitChild? row12134Orientation.signs box12134_9_gram49_right 0 0 3 10 (-92379220116637) true = box12134_9_gram53_right := by decide +kernel

private def box12134_9_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_9_gram53_left.bind (run row12134Orientation.signs 5 0xb3a7b794978387a3a893))).map Grid.toRows)
private def box12134_9_gram54_run0 : Option (Grid 12) := box12134_9_gram54_run0Rows.map Grid.ofRows
private theorem box12134_9_gram54_run0_eq : (box12134_9_gram53_left.bind (run row12134Orientation.signs 5 0xb3a7b794978387a3a893)) = box12134_9_gram54_run0 := by decide +kernel

private theorem box12134_9_gram54_run : box12134_9_gram53_left.bind (run row12134Orientation.signs 5 0xb3a7b794978387a3a893) = box12134_9_gram54_run0 :=
  box12134_9_gram54_run0_eq

private def box12134_9_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_9_gram54_run0 0 0 9 10 (92379220116636) false).map Grid.toRows)
private def box12134_9_gram54_left : Option (Grid 12) := box12134_9_gram54_leftRows.map Grid.ofRows
private theorem box12134_9_gram54_left_eq : splitChild? row12134Orientation.signs box12134_9_gram54_run0 0 0 9 10 (92379220116636) false = box12134_9_gram54_left := by decide +kernel

private def box12134_9_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_9_gram54_run0 0 0 9 10 (92379220116636) true).map Grid.toRows)
private def box12134_9_gram54_right : Option (Grid 12) := box12134_9_gram54_rightRows.map Grid.ofRows
private theorem box12134_9_gram54_right_eq : splitChild? row12134Orientation.signs box12134_9_gram54_run0 0 0 9 10 (92379220116636) true = box12134_9_gram54_right := by decide +kernel

private def box12134_9_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_9_gram54_left.bind (run row12134Orientation.signs 6 0xb3a9b3a7a39797a4b79497a3))).map Grid.toRows)
private def box12134_9_gram55_run0 : Option (Grid 12) := box12134_9_gram55_run0Rows.map Grid.ofRows
private theorem box12134_9_gram55_run0_eq : (box12134_9_gram54_left.bind (run row12134Orientation.signs 6 0xb3a9b3a7a39797a4b79497a3)) = box12134_9_gram55_run0 := by decide +kernel

private theorem box12134_9_gram55_run : box12134_9_gram54_left.bind (run row12134Orientation.signs 6 0xb3a9b3a7a39797a4b79497a3) = box12134_9_gram55_run0 :=
  box12134_9_gram55_run0_eq

def box12134_9_gram55 : Tree 12 := .close 6 0xb3a9b3a7a39797a4b79497a3
private theorem box12134_9_gram55_checked : box12134_9_gram55.checkToFrom row12134Orientation.signs (fun _ => false) box12134_9_gram54_left = true :=
  Tree.checkToFrom_close_eq box12134_9_gram55_run (by decide +kernel)

private def box12134_9_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_9_gram54_right.bind (run row12134Orientation.signs 4 0x304143b9b4a943a9))).map Grid.toRows)
private def box12134_9_gram56_run0 : Option (Grid 12) := box12134_9_gram56_run0Rows.map Grid.ofRows
private theorem box12134_9_gram56_run0_eq : (box12134_9_gram54_right.bind (run row12134Orientation.signs 4 0x304143b9b4a943a9)) = box12134_9_gram56_run0 := by decide +kernel

private theorem box12134_9_gram56_run : box12134_9_gram54_right.bind (run row12134Orientation.signs 4 0x304143b9b4a943a9) = box12134_9_gram56_run0 :=
  box12134_9_gram56_run0_eq

def box12134_9_gram56 : Tree 12 := .close 4 0x304143b9b4a943a9
private theorem box12134_9_gram56_checked : box12134_9_gram56.checkToFrom row12134Orientation.signs (fun _ => false) box12134_9_gram54_right = true :=
  Tree.checkToFrom_close_eq box12134_9_gram56_run (by decide +kernel)

def box12134_9_gram54 : Tree 12 := .split 5 0xb3a7b794978387a3a893 9 10 (92379220116636) box12134_9_gram55 box12134_9_gram56
private theorem box12134_9_gram54_checked : box12134_9_gram54.checkToFrom row12134Orientation.signs (fun _ => false) box12134_9_gram53_left = true :=
  Tree.checkToFrom_split_eq box12134_9_gram54_run box12134_9_gram54_left_eq box12134_9_gram54_right_eq box12134_9_gram55_checked box12134_9_gram56_checked

private def box12134_9_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_9_gram53_right.bind (run row12134Orientation.signs 7 0x304143b9b3a7b794978387a3a893))).map Grid.toRows)
private def box12134_9_gram57_run0 : Option (Grid 12) := box12134_9_gram57_run0Rows.map Grid.ofRows
private theorem box12134_9_gram57_run0_eq : (box12134_9_gram53_right.bind (run row12134Orientation.signs 7 0x304143b9b3a7b794978387a3a893)) = box12134_9_gram57_run0 := by decide +kernel

private theorem box12134_9_gram57_run : box12134_9_gram53_right.bind (run row12134Orientation.signs 7 0x304143b9b3a7b794978387a3a893) = box12134_9_gram57_run0 :=
  box12134_9_gram57_run0_eq

def box12134_9_gram57 : Tree 12 := .close 7 0x304143b9b3a7b794978387a3a893
private theorem box12134_9_gram57_checked : box12134_9_gram57.checkToFrom row12134Orientation.signs (fun _ => false) box12134_9_gram53_right = true :=
  Tree.checkToFrom_close_eq box12134_9_gram57_run (by decide +kernel)

def box12134_9_gram53 : Tree 12 := .split 0 0x0 3 10 (-92379220116637) box12134_9_gram54 box12134_9_gram57
private theorem box12134_9_gram53_checked : box12134_9_gram53.checkToFrom row12134Orientation.signs (fun _ => false) box12134_9_gram49_right = true :=
  Tree.checkToFrom_split_eq box12134_9_gram53_run box12134_9_gram53_left_eq box12134_9_gram53_right_eq box12134_9_gram54_checked box12134_9_gram57_checked

def box12134_9_gram49 : Tree 12 := .split 1 0xb4a9 3 9 (92379220116636) box12134_9_gram50 box12134_9_gram53
private theorem box12134_9_gram49_checked : box12134_9_gram49.checkToFrom row12134Orientation.signs (fun _ => false) box12134_9_gram45_right = true :=
  Tree.checkToFrom_split_eq box12134_9_gram49_run box12134_9_gram49_left_eq box12134_9_gram49_right_eq box12134_9_gram50_checked box12134_9_gram53_checked

def box12134_9_gram45 : Tree 12 := .split 0 0x0 9 10 (69358615698395) box12134_9_gram46 box12134_9_gram49
private theorem box12134_9_gram45_checked : box12134_9_gram45.checkToFrom row12134Orientation.signs (fun _ => false) box12134_9_gram39_right = true :=
  Tree.checkToFrom_split_eq box12134_9_gram45_run box12134_9_gram45_left_eq box12134_9_gram45_right_eq box12134_9_gram46_checked box12134_9_gram49_checked

def box12134_9_gram39 : Tree 12 := .split 1 0xb3a7 3 9 (69358615698395) box12134_9_gram40 box12134_9_gram45
private theorem box12134_9_gram39_checked : box12134_9_gram39.checkToFrom row12134Orientation.signs (fun _ => false) box12134_9_gram38_left = true :=
  Tree.checkToFrom_split_eq box12134_9_gram39_run box12134_9_gram39_left_eq box12134_9_gram39_right_eq box12134_9_gram40_checked box12134_9_gram45_checked

private def box12134_9_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_9_gram38_right.bind (run row12134Orientation.signs 1 0xb3a7))).map Grid.toRows)
private def box12134_9_gram58_run0 : Option (Grid 12) := box12134_9_gram58_run0Rows.map Grid.ofRows
private theorem box12134_9_gram58_run0_eq : (box12134_9_gram38_right.bind (run row12134Orientation.signs 1 0xb3a7)) = box12134_9_gram58_run0 := by decide +kernel

private theorem box12134_9_gram58_run : box12134_9_gram38_right.bind (run row12134Orientation.signs 1 0xb3a7) = box12134_9_gram58_run0 :=
  box12134_9_gram58_run0_eq

private def box12134_9_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_9_gram58_run0 0 0 3 9 (69358615698395) false).map Grid.toRows)
private def box12134_9_gram58_left : Option (Grid 12) := box12134_9_gram58_leftRows.map Grid.ofRows
private theorem box12134_9_gram58_left_eq : splitChild? row12134Orientation.signs box12134_9_gram58_run0 0 0 3 9 (69358615698395) false = box12134_9_gram58_left := by decide +kernel

private def box12134_9_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_9_gram58_run0 0 0 3 9 (69358615698395) true).map Grid.toRows)
private def box12134_9_gram58_right : Option (Grid 12) := box12134_9_gram58_rightRows.map Grid.ofRows
private theorem box12134_9_gram58_right_eq : splitChild? row12134Orientation.signs box12134_9_gram58_run0 0 0 3 9 (69358615698395) true = box12134_9_gram58_right := by decide +kernel

private def box12134_9_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_9_gram58_left.bind (run row12134Orientation.signs 1 0x5398))).map Grid.toRows)
private def box12134_9_gram59_run0 : Option (Grid 12) := box12134_9_gram59_run0Rows.map Grid.ofRows
private theorem box12134_9_gram59_run0_eq : (box12134_9_gram58_left.bind (run row12134Orientation.signs 1 0x5398)) = box12134_9_gram59_run0 := by decide +kernel

private theorem box12134_9_gram59_run : box12134_9_gram58_left.bind (run row12134Orientation.signs 1 0x5398) = box12134_9_gram59_run0 :=
  box12134_9_gram59_run0_eq

private def box12134_9_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_9_gram59_run0 0 0 9 10 (69358615698395) false).map Grid.toRows)
private def box12134_9_gram59_left : Option (Grid 12) := box12134_9_gram59_leftRows.map Grid.ofRows
private theorem box12134_9_gram59_left_eq : splitChild? row12134Orientation.signs box12134_9_gram59_run0 0 0 9 10 (69358615698395) false = box12134_9_gram59_left := by decide +kernel

private def box12134_9_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_9_gram59_run0 0 0 9 10 (69358615698395) true).map Grid.toRows)
private def box12134_9_gram59_right : Option (Grid 12) := box12134_9_gram59_rightRows.map Grid.ofRows
private theorem box12134_9_gram59_right_eq : splitChild? row12134Orientation.signs box12134_9_gram59_run0 0 0 9 10 (69358615698395) true = box12134_9_gram59_right := by decide +kernel

private def box12134_9_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_9_gram59_left.bind (run row12134Orientation.signs 32 0xb08480648473b062b2714031648043ba84b9b8a964b8439886a7b3a7b27672a5a385b7a4b894a894b184608486748193758374838743814380434031a6b984b964b9b8a9b4a984a943a993a853a85398439896b587a5b765a9b4a89495a3a893759384b9b8a9b4a984a995b853a8a9b4b894a894a893849384b9b4a943a953984398a9b4b89475a3849384b9b4a943a995b84398a9b4b894849384b9b4a943a94398a9b4b89484b9b4a9a9b4b89497a3849343ba84b9b4a9b3a943a9a9b4b894b394849384b9b4a943a997a4))).map Grid.toRows)
private def box12134_9_gram60_run0 : Option (Grid 12) := box12134_9_gram60_run0Rows.map Grid.ofRows
private theorem box12134_9_gram60_run0_eq : (box12134_9_gram59_left.bind (run row12134Orientation.signs 32 0xb08480648473b062b2714031648043ba84b9b8a964b8439886a7b3a7b27672a5a385b7a4b894a894b184608486748193758374838743814380434031a6b984b964b9b8a9b4a984a943a993a853a85398439896b587a5b765a9b4a89495a3a893759384b9b8a9b4a984a995b853a8a9b4b894a894a893849384b9b4a943a953984398a9b4b89475a3849384b9b4a943a995b84398a9b4b894849384b9b4a943a94398a9b4b89484b9b4a9a9b4b89497a3849343ba84b9b4a9b3a943a9a9b4b894b394849384b9b4a943a997a4)) = box12134_9_gram60_run0 := by decide +kernel

private def box12134_9_gram60_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_9_gram60_run0.bind (run row12134Orientation.signs 32 0xb08480648473b062b2714031648043ba84b9b8a964b8439886a7b3a7b27672a5a385b7a4b894a894b184608486748193758374838743814380434031a6b984b964b9b8a9b4a984a943a993a853a85398439896b587a5b765a9b4a89495a3a893759384b9b8a9b4a984a995b853a8a9b4b894a894a893849384b9b4a943a953984398a9b4b89475a3849384b9))).map Grid.toRows)
private def box12134_9_gram60_run32 : Option (Grid 12) := box12134_9_gram60_run32Rows.map Grid.ofRows
private theorem box12134_9_gram60_run32_eq : (box12134_9_gram60_run0.bind (run row12134Orientation.signs 32 0xb08480648473b062b2714031648043ba84b9b8a964b8439886a7b3a7b27672a5a385b7a4b894a894b184608486748193758374838743814380434031a6b984b964b9b8a9b4a984a943a993a853a85398439896b587a5b765a9b4a89495a3a893759384b9b8a9b4a984a995b853a8a9b4b894a894a893849384b9b4a943a953984398a9b4b89475a3849384b9)) = box12134_9_gram60_run32 := by decide +kernel

private def box12134_9_gram60_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_9_gram60_run32.bind (run row12134Orientation.signs 32 0xb08480648473b062b2714031648043ba84b9b8a964b8439886a7b3a7b27672a5a385b7a4b894a894b184608486748193758374838743814380434031a6b984b964b9b8a9b4a984a943a993a8))).map Grid.toRows)
private def box12134_9_gram60_run64 : Option (Grid 12) := box12134_9_gram60_run64Rows.map Grid.ofRows
private theorem box12134_9_gram60_run64_eq : (box12134_9_gram60_run32.bind (run row12134Orientation.signs 32 0xb08480648473b062b2714031648043ba84b9b8a964b8439886a7b3a7b27672a5a385b7a4b894a894b184608486748193758374838743814380434031a6b984b964b9b8a9b4a984a943a993a8)) = box12134_9_gram60_run64 := by decide +kernel

private def box12134_9_gram60_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_9_gram60_run64.bind (run row12134Orientation.signs 6 0xb08480648473b062b2714031))).map Grid.toRows)
private def box12134_9_gram60_run96 : Option (Grid 12) := box12134_9_gram60_run96Rows.map Grid.ofRows
private theorem box12134_9_gram60_run96_eq : (box12134_9_gram60_run64.bind (run row12134Orientation.signs 6 0xb08480648473b062b2714031)) = box12134_9_gram60_run96 := by decide +kernel

private theorem box12134_9_gram60_run : box12134_9_gram59_left.bind (run row12134Orientation.signs 102 0xb08480648473b062b2714031648043ba84b9b8a964b8439886a7b3a7b27672a5a385b7a4b894a894b184608486748193758374838743814380434031a6b984b964b9b8a9b4a984a943a993a853a85398439896b587a5b765a9b4a89495a3a893759384b9b8a9b4a984a995b853a8a9b4b894a894a893849384b9b4a943a953984398a9b4b89475a3849384b9b4a943a995b84398a9b4b894849384b9b4a943a94398a9b4b89484b9b4a9a9b4b89497a3849343ba84b9b4a9b3a943a9a9b4b894b394849384b9b4a943a997a4) = box12134_9_gram60_run96 :=
  run_from_eq row12134Orientation.signs 32 70 0xb08480648473b062b2714031648043ba84b9b8a964b8439886a7b3a7b27672a5a385b7a4b894a894b184608486748193758374838743814380434031a6b984b964b9b8a9b4a984a943a993a853a85398439896b587a5b765a9b4a89495a3a893759384b9b8a9b4a984a995b853a8a9b4b894a894a893849384b9b4a943a953984398a9b4b89475a3849384b9b4a943a995b84398a9b4b894849384b9b4a943a94398a9b4b89484b9b4a9a9b4b89497a3849343ba84b9b4a9b3a943a9a9b4b894b394849384b9b4a943a997a4 box12134_9_gram60_run0_eq (run_from_eq row12134Orientation.signs 32 38 0xb08480648473b062b2714031648043ba84b9b8a964b8439886a7b3a7b27672a5a385b7a4b894a894b184608486748193758374838743814380434031a6b984b964b9b8a9b4a984a943a993a853a85398439896b587a5b765a9b4a89495a3a893759384b9b8a9b4a984a995b853a8a9b4b894a894a893849384b9b4a943a953984398a9b4b89475a3849384b9 box12134_9_gram60_run32_eq (run_from_eq row12134Orientation.signs 32 6 0xb08480648473b062b2714031648043ba84b9b8a964b8439886a7b3a7b27672a5a385b7a4b894a894b184608486748193758374838743814380434031a6b984b964b9b8a9b4a984a943a993a8 box12134_9_gram60_run64_eq (box12134_9_gram60_run96_eq)))

def box12134_9_gram60 : Tree 12 := .close 102 0xb08480648473b062b2714031648043ba84b9b8a964b8439886a7b3a7b27672a5a385b7a4b894a894b184608486748193758374838743814380434031a6b984b964b9b8a9b4a984a943a993a853a85398439896b587a5b765a9b4a89495a3a893759384b9b8a9b4a984a995b853a8a9b4b894a894a893849384b9b4a943a953984398a9b4b89475a3849384b9b4a943a995b84398a9b4b894849384b9b4a943a94398a9b4b89484b9b4a9a9b4b89497a3849343ba84b9b4a9b3a943a9a9b4b894b394849384b9b4a943a997a4
private theorem box12134_9_gram60_checked : box12134_9_gram60.checkToFrom row12134Orientation.signs (fun _ => false) box12134_9_gram59_left = true :=
  Tree.checkToFrom_close_eq box12134_9_gram60_run (by decide +kernel)

private def box12134_9_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_9_gram59_right.bind (run row12134Orientation.signs 4 0xb394439884b9b4a9))).map Grid.toRows)
private def box12134_9_gram61_run0 : Option (Grid 12) := box12134_9_gram61_run0Rows.map Grid.ofRows
private theorem box12134_9_gram61_run0_eq : (box12134_9_gram59_right.bind (run row12134Orientation.signs 4 0xb394439884b9b4a9)) = box12134_9_gram61_run0 := by decide +kernel

private theorem box12134_9_gram61_run : box12134_9_gram59_right.bind (run row12134Orientation.signs 4 0xb394439884b9b4a9) = box12134_9_gram61_run0 :=
  box12134_9_gram61_run0_eq

private def box12134_9_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_9_gram61_run0 0 0 3 10 (-46338011280155) false).map Grid.toRows)
private def box12134_9_gram61_left : Option (Grid 12) := box12134_9_gram61_leftRows.map Grid.ofRows
private theorem box12134_9_gram61_left_eq : splitChild? row12134Orientation.signs box12134_9_gram61_run0 0 0 3 10 (-46338011280155) false = box12134_9_gram61_left := by decide +kernel

private def box12134_9_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_9_gram61_run0 0 0 3 10 (-46338011280155) true).map Grid.toRows)
private def box12134_9_gram61_right : Option (Grid 12) := box12134_9_gram61_rightRows.map Grid.ofRows
private theorem box12134_9_gram61_right_eq : splitChild? row12134Orientation.signs box12134_9_gram61_run0 0 0 3 10 (-46338011280155) true = box12134_9_gram61_right := by decide +kernel

private def box12134_9_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_9_gram61_left.bind (run row12134Orientation.signs 10 0xa3b9b394431093bab394403143b9b3a7b76575a3))).map Grid.toRows)
private def box12134_9_gram62_run0 : Option (Grid 12) := box12134_9_gram62_run0Rows.map Grid.ofRows
private theorem box12134_9_gram62_run0_eq : (box12134_9_gram61_left.bind (run row12134Orientation.signs 10 0xa3b9b394431093bab394403143b9b3a7b76575a3)) = box12134_9_gram62_run0 := by decide +kernel

private theorem box12134_9_gram62_run : box12134_9_gram61_left.bind (run row12134Orientation.signs 10 0xa3b9b394431093bab394403143b9b3a7b76575a3) = box12134_9_gram62_run0 :=
  box12134_9_gram62_run0_eq

def box12134_9_gram62 : Tree 12 := .close 10 0xa3b9b394431093bab394403143b9b3a7b76575a3
private theorem box12134_9_gram62_checked : box12134_9_gram62.checkToFrom row12134Orientation.signs (fun _ => false) box12134_9_gram61_left = true :=
  Tree.checkToFrom_close_eq box12134_9_gram62_run (by decide +kernel)

private def box12134_9_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_9_gram61_right.bind (run row12134Orientation.signs 32 0x91a4a1434310a193a9434031431084b991a4b394b8a3b4a3a193a943a0414031431095b891a4a1939143403143104031431043bab3a9b394b8a34031431043bab394403143bab3a787a3))).map Grid.toRows)
private def box12134_9_gram63_run0 : Option (Grid 12) := box12134_9_gram63_run0Rows.map Grid.ofRows
private theorem box12134_9_gram63_run0_eq : (box12134_9_gram61_right.bind (run row12134Orientation.signs 32 0x91a4a1434310a193a9434031431084b991a4b394b8a3b4a3a193a943a0414031431095b891a4a1939143403143104031431043bab3a9b394b8a34031431043bab394403143bab3a787a3)) = box12134_9_gram63_run0 := by decide +kernel

private def box12134_9_gram63_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_9_gram63_run0.bind (run row12134Orientation.signs 5 0x91a4a1434310a193a943))).map Grid.toRows)
private def box12134_9_gram63_run32 : Option (Grid 12) := box12134_9_gram63_run32Rows.map Grid.ofRows
private theorem box12134_9_gram63_run32_eq : (box12134_9_gram63_run0.bind (run row12134Orientation.signs 5 0x91a4a1434310a193a943)) = box12134_9_gram63_run32 := by decide +kernel

private theorem box12134_9_gram63_run : box12134_9_gram61_right.bind (run row12134Orientation.signs 37 0x91a4a1434310a193a9434031431084b991a4b394b8a3b4a3a193a943a0414031431095b891a4a1939143403143104031431043bab3a9b394b8a34031431043bab394403143bab3a787a3) = box12134_9_gram63_run32 :=
  run_from_eq row12134Orientation.signs 32 5 0x91a4a1434310a193a9434031431084b991a4b394b8a3b4a3a193a943a0414031431095b891a4a1939143403143104031431043bab3a9b394b8a34031431043bab394403143bab3a787a3 box12134_9_gram63_run0_eq (box12134_9_gram63_run32_eq)

private def box12134_9_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_9_gram63_run32 0 0 3 9 (46338011280154) false).map Grid.toRows)
private def box12134_9_gram63_left : Option (Grid 12) := box12134_9_gram63_leftRows.map Grid.ofRows
private theorem box12134_9_gram63_left_eq : splitChild? row12134Orientation.signs box12134_9_gram63_run32 0 0 3 9 (46338011280154) false = box12134_9_gram63_left := by decide +kernel

private def box12134_9_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_9_gram63_run32 0 0 3 9 (46338011280154) true).map Grid.toRows)
private def box12134_9_gram63_right : Option (Grid 12) := box12134_9_gram63_rightRows.map Grid.ofRows
private theorem box12134_9_gram63_right_eq : splitChild? row12134Orientation.signs box12134_9_gram63_run32 0 0 3 9 (46338011280154) true = box12134_9_gram63_right := by decide +kernel

private def box12134_9_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_9_gram63_left.bind (run row12134Orientation.signs 11 0x70657583874353ba84b953984398b89487a3a8938493))).map Grid.toRows)
private def box12134_9_gram64_run0 : Option (Grid 12) := box12134_9_gram64_run0Rows.map Grid.ofRows
private theorem box12134_9_gram64_run0_eq : (box12134_9_gram63_left.bind (run row12134Orientation.signs 11 0x70657583874353ba84b953984398b89487a3a8938493)) = box12134_9_gram64_run0 := by decide +kernel

private theorem box12134_9_gram64_run : box12134_9_gram63_left.bind (run row12134Orientation.signs 11 0x70657583874353ba84b953984398b89487a3a8938493) = box12134_9_gram64_run0 :=
  box12134_9_gram64_run0_eq

def box12134_9_gram64 : Tree 12 := .close 11 0x70657583874353ba84b953984398b89487a3a8938493
private theorem box12134_9_gram64_checked : box12134_9_gram64.checkToFrom row12134Orientation.signs (fun _ => false) box12134_9_gram63_left = true :=
  Tree.checkToFrom_close_eq box12134_9_gram64_run (by decide +kernel)

private def box12134_9_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_9_gram63_right.bind (run row12134Orientation.signs 32 0xb0a4a094a0b3b06290629652b27192312170324042a7b26572a4b1a491a4b08465746074704374a26452427142312170324042a772a3a1937193324043104210403154a02170321042a772a591a475838743a04321708740431084b964b9539896b572a575938493a1937043703140319580431053ba95b853985098b8a3b4a37193a943974390314031431097ba95b891a4b0a4b394b8a3b7a3b4a3a1939783a9434031))).map Grid.toRows)
private def box12134_9_gram65_run0 : Option (Grid 12) := box12134_9_gram65_run0Rows.map Grid.ofRows
private theorem box12134_9_gram65_run0_eq : (box12134_9_gram63_right.bind (run row12134Orientation.signs 32 0xb0a4a094a0b3b06290629652b27192312170324042a7b26572a4b1a491a4b08465746074704374a26452427142312170324042a772a3a1937193324043104210403154a02170321042a772a591a475838743a04321708740431084b964b9539896b572a575938493a1937043703140319580431053ba95b853985098b8a3b4a37193a943974390314031431097ba95b891a4b0a4b394b8a3b7a3b4a3a1939783a9434031)) = box12134_9_gram65_run0 := by decide +kernel

private def box12134_9_gram65_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_9_gram65_run0.bind (run row12134Orientation.signs 32 0xb0a4a094a0b3b06290629652b27192312170324042a7b26572a4b1a491a4b08465746074704374a26452427142312170324042a772a3a1937193324043104210403154a02170321042a772a591a475838743a04321708740431084b964b9539896b572a5))).map Grid.toRows)
private def box12134_9_gram65_run32 : Option (Grid 12) := box12134_9_gram65_run32Rows.map Grid.ofRows
private theorem box12134_9_gram65_run32_eq : (box12134_9_gram65_run0.bind (run row12134Orientation.signs 32 0xb0a4a094a0b3b06290629652b27192312170324042a7b26572a4b1a491a4b08465746074704374a26452427142312170324042a772a3a1937193324043104210403154a02170321042a772a591a475838743a04321708740431084b964b9539896b572a5)) = box12134_9_gram65_run32 := by decide +kernel

private def box12134_9_gram65_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_9_gram65_run32.bind (run row12134Orientation.signs 18 0xb0a4a094a0b3b06290629652b27192312170324042a7b26572a4b1a491a4b08465746074))).map Grid.toRows)
private def box12134_9_gram65_run64 : Option (Grid 12) := box12134_9_gram65_run64Rows.map Grid.ofRows
private theorem box12134_9_gram65_run64_eq : (box12134_9_gram65_run32.bind (run row12134Orientation.signs 18 0xb0a4a094a0b3b06290629652b27192312170324042a7b26572a4b1a491a4b08465746074)) = box12134_9_gram65_run64 := by decide +kernel

private theorem box12134_9_gram65_run : box12134_9_gram63_right.bind (run row12134Orientation.signs 82 0xb0a4a094a0b3b06290629652b27192312170324042a7b26572a4b1a491a4b08465746074704374a26452427142312170324042a772a3a1937193324043104210403154a02170321042a772a591a475838743a04321708740431084b964b9539896b572a575938493a1937043703140319580431053ba95b853985098b8a3b4a37193a943974390314031431097ba95b891a4b0a4b394b8a3b7a3b4a3a1939783a9434031) = box12134_9_gram65_run64 :=
  run_from_eq row12134Orientation.signs 32 50 0xb0a4a094a0b3b06290629652b27192312170324042a7b26572a4b1a491a4b08465746074704374a26452427142312170324042a772a3a1937193324043104210403154a02170321042a772a591a475838743a04321708740431084b964b9539896b572a575938493a1937043703140319580431053ba95b853985098b8a3b4a37193a943974390314031431097ba95b891a4b0a4b394b8a3b7a3b4a3a1939783a9434031 box12134_9_gram65_run0_eq (run_from_eq row12134Orientation.signs 32 18 0xb0a4a094a0b3b06290629652b27192312170324042a7b26572a4b1a491a4b08465746074704374a26452427142312170324042a772a3a1937193324043104210403154a02170321042a772a591a475838743a04321708740431084b964b9539896b572a5 box12134_9_gram65_run32_eq (box12134_9_gram65_run64_eq))

def box12134_9_gram65 : Tree 12 := .close 82 0xb0a4a094a0b3b06290629652b27192312170324042a7b26572a4b1a491a4b08465746074704374a26452427142312170324042a772a3a1937193324043104210403154a02170321042a772a591a475838743a04321708740431084b964b9539896b572a575938493a1937043703140319580431053ba95b853985098b8a3b4a37193a943974390314031431097ba95b891a4b0a4b394b8a3b7a3b4a3a1939783a9434031
private theorem box12134_9_gram65_checked : box12134_9_gram65.checkToFrom row12134Orientation.signs (fun _ => false) box12134_9_gram63_right = true :=
  Tree.checkToFrom_close_eq box12134_9_gram65_run (by decide +kernel)

def box12134_9_gram63 : Tree 12 := .split 37 0x91a4a1434310a193a9434031431084b991a4b394b8a3b4a3a193a943a0414031431095b891a4a1939143403143104031431043bab3a9b394b8a34031431043bab394403143bab3a787a3 3 9 (46338011280154) box12134_9_gram64 box12134_9_gram65
private theorem box12134_9_gram63_checked : box12134_9_gram63.checkToFrom row12134Orientation.signs (fun _ => false) box12134_9_gram61_right = true :=
  Tree.checkToFrom_split_eq box12134_9_gram63_run box12134_9_gram63_left_eq box12134_9_gram63_right_eq box12134_9_gram64_checked box12134_9_gram65_checked

def box12134_9_gram61 : Tree 12 := .split 4 0xb394439884b9b4a9 3 10 (-46338011280155) box12134_9_gram62 box12134_9_gram63
private theorem box12134_9_gram61_checked : box12134_9_gram61.checkToFrom row12134Orientation.signs (fun _ => false) box12134_9_gram59_right = true :=
  Tree.checkToFrom_split_eq box12134_9_gram61_run box12134_9_gram61_left_eq box12134_9_gram61_right_eq box12134_9_gram62_checked box12134_9_gram63_checked

def box12134_9_gram59 : Tree 12 := .split 1 0x5398 9 10 (69358615698395) box12134_9_gram60 box12134_9_gram61
private theorem box12134_9_gram59_checked : box12134_9_gram59.checkToFrom row12134Orientation.signs (fun _ => false) box12134_9_gram58_left = true :=
  Tree.checkToFrom_split_eq box12134_9_gram59_run box12134_9_gram59_left_eq box12134_9_gram59_right_eq box12134_9_gram60_checked box12134_9_gram61_checked

private theorem box12134_9_gram66_run : box12134_9_gram58_right.bind (run row12134Orientation.signs 0 0x0) = box12134_9_gram58_right :=
  run_from_zero row12134Orientation.signs 0 box12134_9_gram58_right

private def box12134_9_gram66_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_9_gram58_right 0 0 9 10 (69358615698395) false).map Grid.toRows)
private def box12134_9_gram66_left : Option (Grid 12) := box12134_9_gram66_leftRows.map Grid.ofRows
private theorem box12134_9_gram66_left_eq : splitChild? row12134Orientation.signs box12134_9_gram58_right 0 0 9 10 (69358615698395) false = box12134_9_gram66_left := by decide +kernel

private def box12134_9_gram66_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_9_gram58_right 0 0 9 10 (69358615698395) true).map Grid.toRows)
private def box12134_9_gram66_right : Option (Grid 12) := box12134_9_gram66_rightRows.map Grid.ofRows
private theorem box12134_9_gram66_right_eq : splitChild? row12134Orientation.signs box12134_9_gram58_right 0 0 9 10 (69358615698395) true = box12134_9_gram66_right := by decide +kernel

private def box12134_9_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_9_gram66_left.bind (run row12134Orientation.signs 32 0x84b9a9b4b8a3a89340314310b4a943a9a9b4b4a9a9b4b394a39440314310b4a943a9a9b440314310b4a943a9a9b440314310b4a943a9a9b440314310b4a943a9a9b4b4a9a9b440314310b4a943a9a9b44031b4a943a9a9b4b4a997a4))).map Grid.toRows)
private def box12134_9_gram67_run0 : Option (Grid 12) := box12134_9_gram67_run0Rows.map Grid.ofRows
private theorem box12134_9_gram67_run0_eq : (box12134_9_gram66_left.bind (run row12134Orientation.signs 32 0x84b9a9b4b8a3a89340314310b4a943a9a9b4b4a9a9b4b394a39440314310b4a943a9a9b440314310b4a943a9a9b440314310b4a943a9a9b440314310b4a943a9a9b4b4a9a9b440314310b4a943a9a9b44031b4a943a9a9b4b4a997a4)) = box12134_9_gram67_run0 := by decide +kernel

private def box12134_9_gram67_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_9_gram67_run0.bind (run row12134Orientation.signs 14 0x84b9a9b4b8a3a89340314310b4a943a9a9b4b4a9a9b4b394a3944031))).map Grid.toRows)
private def box12134_9_gram67_run32 : Option (Grid 12) := box12134_9_gram67_run32Rows.map Grid.ofRows
private theorem box12134_9_gram67_run32_eq : (box12134_9_gram67_run0.bind (run row12134Orientation.signs 14 0x84b9a9b4b8a3a89340314310b4a943a9a9b4b4a9a9b4b394a3944031)) = box12134_9_gram67_run32 := by decide +kernel

private theorem box12134_9_gram67_run : box12134_9_gram66_left.bind (run row12134Orientation.signs 46 0x84b9a9b4b8a3a89340314310b4a943a9a9b4b4a9a9b4b394a39440314310b4a943a9a9b440314310b4a943a9a9b440314310b4a943a9a9b440314310b4a943a9a9b4b4a9a9b440314310b4a943a9a9b44031b4a943a9a9b4b4a997a4) = box12134_9_gram67_run32 :=
  run_from_eq row12134Orientation.signs 32 14 0x84b9a9b4b8a3a89340314310b4a943a9a9b4b4a9a9b4b394a39440314310b4a943a9a9b440314310b4a943a9a9b440314310b4a943a9a9b440314310b4a943a9a9b4b4a9a9b440314310b4a943a9a9b44031b4a943a9a9b4b4a997a4 box12134_9_gram67_run0_eq (box12134_9_gram67_run32_eq)

private def box12134_9_gram67_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_9_gram67_run32 0 0 3 9 (92379220116636) false).map Grid.toRows)
private def box12134_9_gram67_left : Option (Grid 12) := box12134_9_gram67_leftRows.map Grid.ofRows
private theorem box12134_9_gram67_left_eq : splitChild? row12134Orientation.signs box12134_9_gram67_run32 0 0 3 9 (92379220116636) false = box12134_9_gram67_left := by decide +kernel

private def box12134_9_gram67_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_9_gram67_run32 0 0 3 9 (92379220116636) true).map Grid.toRows)
private def box12134_9_gram67_right : Option (Grid 12) := box12134_9_gram67_rightRows.map Grid.ofRows
private theorem box12134_9_gram67_right_eq : splitChild? row12134Orientation.signs box12134_9_gram67_run32 0 0 3 9 (92379220116636) true = box12134_9_gram67_right := by decide +kernel

private def box12134_9_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_9_gram67_left.bind (run row12134Orientation.signs 21 0x93a7a3b4b394978397438740431043ba84b9b3a7a397b894b794b394a394849397839743403187404310))).map Grid.toRows)
private def box12134_9_gram68_run0 : Option (Grid 12) := box12134_9_gram68_run0Rows.map Grid.ofRows
private theorem box12134_9_gram68_run0_eq : (box12134_9_gram67_left.bind (run row12134Orientation.signs 21 0x93a7a3b4b394978397438740431043ba84b9b3a7a397b894b794b394a394849397839743403187404310)) = box12134_9_gram68_run0 := by decide +kernel

private theorem box12134_9_gram68_run : box12134_9_gram67_left.bind (run row12134Orientation.signs 21 0x93a7a3b4b394978397438740431043ba84b9b3a7a397b894b794b394a394849397839743403187404310) = box12134_9_gram68_run0 :=
  box12134_9_gram68_run0_eq

def box12134_9_gram68 : Tree 12 := .close 21 0x93a7a3b4b394978397438740431043ba84b9b3a7a397b894b794b394a394849397839743403187404310
private theorem box12134_9_gram68_checked : box12134_9_gram68.checkToFrom row12134Orientation.signs (fun _ => false) box12134_9_gram67_left = true :=
  Tree.checkToFrom_close_eq box12134_9_gram68_run (by decide +kernel)

private def box12134_9_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_9_gram67_right.bind (run row12134Orientation.signs 7 0x304143bab3a7b794a39497838740))).map Grid.toRows)
private def box12134_9_gram69_run0 : Option (Grid 12) := box12134_9_gram69_run0Rows.map Grid.ofRows
private theorem box12134_9_gram69_run0_eq : (box12134_9_gram67_right.bind (run row12134Orientation.signs 7 0x304143bab3a7b794a39497838740)) = box12134_9_gram69_run0 := by decide +kernel

private theorem box12134_9_gram69_run : box12134_9_gram67_right.bind (run row12134Orientation.signs 7 0x304143bab3a7b794a39497838740) = box12134_9_gram69_run0 :=
  box12134_9_gram69_run0_eq

def box12134_9_gram69 : Tree 12 := .close 7 0x304143bab3a7b794a39497838740
private theorem box12134_9_gram69_checked : box12134_9_gram69.checkToFrom row12134Orientation.signs (fun _ => false) box12134_9_gram67_right = true :=
  Tree.checkToFrom_close_eq box12134_9_gram69_run (by decide +kernel)

def box12134_9_gram67 : Tree 12 := .split 46 0x84b9a9b4b8a3a89340314310b4a943a9a9b4b4a9a9b4b394a39440314310b4a943a9a9b440314310b4a943a9a9b440314310b4a943a9a9b440314310b4a943a9a9b4b4a9a9b440314310b4a943a9a9b44031b4a943a9a9b4b4a997a4 3 9 (92379220116636) box12134_9_gram68 box12134_9_gram69
private theorem box12134_9_gram67_checked : box12134_9_gram67.checkToFrom row12134Orientation.signs (fun _ => false) box12134_9_gram66_left = true :=
  Tree.checkToFrom_split_eq box12134_9_gram67_run box12134_9_gram67_left_eq box12134_9_gram67_right_eq box12134_9_gram68_checked box12134_9_gram69_checked

private def box12134_9_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_9_gram66_right.bind (run row12134Orientation.signs 3 0x4031b4a943a9))).map Grid.toRows)
private def box12134_9_gram70_run0 : Option (Grid 12) := box12134_9_gram70_run0Rows.map Grid.ofRows
private theorem box12134_9_gram70_run0_eq : (box12134_9_gram66_right.bind (run row12134Orientation.signs 3 0x4031b4a943a9)) = box12134_9_gram70_run0 := by decide +kernel

private theorem box12134_9_gram70_run : box12134_9_gram66_right.bind (run row12134Orientation.signs 3 0x4031b4a943a9) = box12134_9_gram70_run0 :=
  box12134_9_gram70_run0_eq

private def box12134_9_gram70_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_9_gram70_run0 0 0 3 9 (92379220116636) false).map Grid.toRows)
private def box12134_9_gram70_left : Option (Grid 12) := box12134_9_gram70_leftRows.map Grid.ofRows
private theorem box12134_9_gram70_left_eq : splitChild? row12134Orientation.signs box12134_9_gram70_run0 0 0 3 9 (92379220116636) false = box12134_9_gram70_left := by decide +kernel

private def box12134_9_gram70_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_9_gram70_run0 0 0 3 9 (92379220116636) true).map Grid.toRows)
private def box12134_9_gram70_right : Option (Grid 12) := box12134_9_gram70_rightRows.map Grid.ofRows
private theorem box12134_9_gram70_right_eq : splitChild? row12134Orientation.signs box12134_9_gram70_run0 0 0 3 9 (92379220116636) true = box12134_9_gram70_right := by decide +kernel

private def box12134_9_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_9_gram70_left.bind (run row12134Orientation.signs 2 0xb3944310))).map Grid.toRows)
private def box12134_9_gram71_run0 : Option (Grid 12) := box12134_9_gram71_run0Rows.map Grid.ofRows
private theorem box12134_9_gram71_run0_eq : (box12134_9_gram70_left.bind (run row12134Orientation.signs 2 0xb3944310)) = box12134_9_gram71_run0 := by decide +kernel

private theorem box12134_9_gram71_run : box12134_9_gram70_left.bind (run row12134Orientation.signs 2 0xb3944310) = box12134_9_gram71_run0 :=
  box12134_9_gram71_run0_eq

private def box12134_9_gram71_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_9_gram71_run0 0 0 3 10 (-46338011280155) false).map Grid.toRows)
private def box12134_9_gram71_left : Option (Grid 12) := box12134_9_gram71_leftRows.map Grid.ofRows
private theorem box12134_9_gram71_left_eq : splitChild? row12134Orientation.signs box12134_9_gram71_run0 0 0 3 10 (-46338011280155) false = box12134_9_gram71_left := by decide +kernel

private def box12134_9_gram71_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_9_gram71_run0 0 0 3 10 (-46338011280155) true).map Grid.toRows)
private def box12134_9_gram71_right : Option (Grid 12) := box12134_9_gram71_rightRows.map Grid.ofRows
private theorem box12134_9_gram71_right_eq : splitChild? row12134Orientation.signs box12134_9_gram71_run0 0 0 3 10 (-46338011280155) true = box12134_9_gram71_right := by decide +kernel

private def box12134_9_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_9_gram71_left.bind (run row12134Orientation.signs 10 0xa3b9b3a9b3a7b794b3949783431087a3a8934031))).map Grid.toRows)
private def box12134_9_gram72_run0 : Option (Grid 12) := box12134_9_gram72_run0Rows.map Grid.ofRows
private theorem box12134_9_gram72_run0_eq : (box12134_9_gram71_left.bind (run row12134Orientation.signs 10 0xa3b9b3a9b3a7b794b3949783431087a3a8934031)) = box12134_9_gram72_run0 := by decide +kernel

private theorem box12134_9_gram72_run : box12134_9_gram71_left.bind (run row12134Orientation.signs 10 0xa3b9b3a9b3a7b794b3949783431087a3a8934031) = box12134_9_gram72_run0 :=
  box12134_9_gram72_run0_eq

def box12134_9_gram72 : Tree 12 := .close 10 0xa3b9b3a9b3a7b794b3949783431087a3a8934031
private theorem box12134_9_gram72_checked : box12134_9_gram72.checkToFrom row12134Orientation.signs (fun _ => false) box12134_9_gram71_left = true :=
  Tree.checkToFrom_close_eq box12134_9_gram72_run (by decide +kernel)

private def box12134_9_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_9_gram71_right.bind (run row12134Orientation.signs 14 0x304143bab3a7a394b7a34310403143104031431043bab3a9b3a74031))).map Grid.toRows)
private def box12134_9_gram73_run0 : Option (Grid 12) := box12134_9_gram73_run0Rows.map Grid.ofRows
private theorem box12134_9_gram73_run0_eq : (box12134_9_gram71_right.bind (run row12134Orientation.signs 14 0x304143bab3a7a394b7a34310403143104031431043bab3a9b3a74031)) = box12134_9_gram73_run0 := by decide +kernel

private theorem box12134_9_gram73_run : box12134_9_gram71_right.bind (run row12134Orientation.signs 14 0x304143bab3a7a394b7a34310403143104031431043bab3a9b3a74031) = box12134_9_gram73_run0 :=
  box12134_9_gram73_run0_eq

def box12134_9_gram73 : Tree 12 := .close 14 0x304143bab3a7a394b7a34310403143104031431043bab3a9b3a74031
private theorem box12134_9_gram73_checked : box12134_9_gram73.checkToFrom row12134Orientation.signs (fun _ => false) box12134_9_gram71_right = true :=
  Tree.checkToFrom_close_eq box12134_9_gram73_run (by decide +kernel)

def box12134_9_gram71 : Tree 12 := .split 2 0xb3944310 3 10 (-46338011280155) box12134_9_gram72 box12134_9_gram73
private theorem box12134_9_gram71_checked : box12134_9_gram71.checkToFrom row12134Orientation.signs (fun _ => false) box12134_9_gram70_left = true :=
  Tree.checkToFrom_split_eq box12134_9_gram71_run box12134_9_gram71_left_eq box12134_9_gram71_right_eq box12134_9_gram72_checked box12134_9_gram73_checked

private def box12134_9_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_9_gram70_right.bind (run row12134Orientation.signs 6 0xb3944031431043a940314310))).map Grid.toRows)
private def box12134_9_gram74_run0 : Option (Grid 12) := box12134_9_gram74_run0Rows.map Grid.ofRows
private theorem box12134_9_gram74_run0_eq : (box12134_9_gram70_right.bind (run row12134Orientation.signs 6 0xb3944031431043a940314310)) = box12134_9_gram74_run0 := by decide +kernel

private theorem box12134_9_gram74_run : box12134_9_gram70_right.bind (run row12134Orientation.signs 6 0xb3944031431043a940314310) = box12134_9_gram74_run0 :=
  box12134_9_gram74_run0_eq

private def box12134_9_gram74_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_9_gram74_run0 0 0 3 10 (-46338011280155) false).map Grid.toRows)
private def box12134_9_gram74_left : Option (Grid 12) := box12134_9_gram74_leftRows.map Grid.ofRows
private theorem box12134_9_gram74_left_eq : splitChild? row12134Orientation.signs box12134_9_gram74_run0 0 0 3 10 (-46338011280155) false = box12134_9_gram74_left := by decide +kernel

private def box12134_9_gram74_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_9_gram74_run0 0 0 3 10 (-46338011280155) true).map Grid.toRows)
private def box12134_9_gram74_right : Option (Grid 12) := box12134_9_gram74_rightRows.map Grid.ofRows
private theorem box12134_9_gram74_right_eq : splitChild? row12134Orientation.signs box12134_9_gram74_run0 0 0 3 10 (-46338011280155) true = box12134_9_gram74_right := by decide +kernel

private def box12134_9_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_9_gram74_left.bind (run row12134Orientation.signs 19 0xa09490a3a073a043904370434031431043bab3a7b79497834031431043bab3a9b3a787a3a893))).map Grid.toRows)
private def box12134_9_gram75_run0 : Option (Grid 12) := box12134_9_gram75_run0Rows.map Grid.ofRows
private theorem box12134_9_gram75_run0_eq : (box12134_9_gram74_left.bind (run row12134Orientation.signs 19 0xa09490a3a073a043904370434031431043bab3a7b79497834031431043bab3a9b3a787a3a893)) = box12134_9_gram75_run0 := by decide +kernel

private theorem box12134_9_gram75_run : box12134_9_gram74_left.bind (run row12134Orientation.signs 19 0xa09490a3a073a043904370434031431043bab3a7b79497834031431043bab3a9b3a787a3a893) = box12134_9_gram75_run0 :=
  box12134_9_gram75_run0_eq

def box12134_9_gram75 : Tree 12 := .close 19 0xa09490a3a073a043904370434031431043bab3a7b79497834031431043bab3a9b3a787a3a893
private theorem box12134_9_gram75_checked : box12134_9_gram75.checkToFrom row12134Orientation.signs (fun _ => false) box12134_9_gram74_left = true :=
  Tree.checkToFrom_close_eq box12134_9_gram75_run (by decide +kernel)

private def box12134_9_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_9_gram74_right.bind (run row12134Orientation.signs 18 0x43b9b3a793a4b794a394b4a3a943431097834031431043bab3a9b3a787a3a89340314310))).map Grid.toRows)
private def box12134_9_gram76_run0 : Option (Grid 12) := box12134_9_gram76_run0Rows.map Grid.ofRows
private theorem box12134_9_gram76_run0_eq : (box12134_9_gram74_right.bind (run row12134Orientation.signs 18 0x43b9b3a793a4b794a394b4a3a943431097834031431043bab3a9b3a787a3a89340314310)) = box12134_9_gram76_run0 := by decide +kernel

private theorem box12134_9_gram76_run : box12134_9_gram74_right.bind (run row12134Orientation.signs 18 0x43b9b3a793a4b794a394b4a3a943431097834031431043bab3a9b3a787a3a89340314310) = box12134_9_gram76_run0 :=
  box12134_9_gram76_run0_eq

def box12134_9_gram76 : Tree 12 := .close 18 0x43b9b3a793a4b794a394b4a3a943431097834031431043bab3a9b3a787a3a89340314310
private theorem box12134_9_gram76_checked : box12134_9_gram76.checkToFrom row12134Orientation.signs (fun _ => false) box12134_9_gram74_right = true :=
  Tree.checkToFrom_close_eq box12134_9_gram76_run (by decide +kernel)

def box12134_9_gram74 : Tree 12 := .split 6 0xb3944031431043a940314310 3 10 (-46338011280155) box12134_9_gram75 box12134_9_gram76
private theorem box12134_9_gram74_checked : box12134_9_gram74.checkToFrom row12134Orientation.signs (fun _ => false) box12134_9_gram70_right = true :=
  Tree.checkToFrom_split_eq box12134_9_gram74_run box12134_9_gram74_left_eq box12134_9_gram74_right_eq box12134_9_gram75_checked box12134_9_gram76_checked

def box12134_9_gram70 : Tree 12 := .split 3 0x4031b4a943a9 3 9 (92379220116636) box12134_9_gram71 box12134_9_gram74
private theorem box12134_9_gram70_checked : box12134_9_gram70.checkToFrom row12134Orientation.signs (fun _ => false) box12134_9_gram66_right = true :=
  Tree.checkToFrom_split_eq box12134_9_gram70_run box12134_9_gram70_left_eq box12134_9_gram70_right_eq box12134_9_gram71_checked box12134_9_gram74_checked

def box12134_9_gram66 : Tree 12 := .split 0 0x0 9 10 (69358615698395) box12134_9_gram67 box12134_9_gram70
private theorem box12134_9_gram66_checked : box12134_9_gram66.checkToFrom row12134Orientation.signs (fun _ => false) box12134_9_gram58_right = true :=
  Tree.checkToFrom_split_eq box12134_9_gram66_run box12134_9_gram66_left_eq box12134_9_gram66_right_eq box12134_9_gram67_checked box12134_9_gram70_checked

def box12134_9_gram58 : Tree 12 := .split 1 0xb3a7 3 9 (69358615698395) box12134_9_gram59 box12134_9_gram66
private theorem box12134_9_gram58_checked : box12134_9_gram58.checkToFrom row12134Orientation.signs (fun _ => false) box12134_9_gram38_right = true :=
  Tree.checkToFrom_split_eq box12134_9_gram58_run box12134_9_gram58_left_eq box12134_9_gram58_right_eq box12134_9_gram59_checked box12134_9_gram66_checked

def box12134_9_gram38 : Tree 12 := .split 2 0xb4a997a4 3 10 (-69358615698396) box12134_9_gram39 box12134_9_gram58
theorem box12134_9_gram38_checked : box12134_9_gram38.checkToFrom row12134Orientation.signs (fun _ => false) box12134_9_gram37_left = true :=
  Tree.checkToFrom_split_eq box12134_9_gram38_run box12134_9_gram38_left_eq box12134_9_gram38_right_eq box12134_9_gram39_checked box12134_9_gram58_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
