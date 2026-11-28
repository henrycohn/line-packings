module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12134Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12134Box11.Bounds

/-! # Gram checks for row 12134 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box12134_11_gram35_run : box12134_11_gram1_right.bind (run row12134Orientation.signs 0 0x0) = box12134_11_gram1_right :=
  run_from_zero row12134Orientation.signs 0 box12134_11_gram1_right

private def box12134_11_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_11_gram1_right 0 0 9 10 (116858542213402) false).map Grid.toRows)
private def box12134_11_gram35_left : Option (Grid 12) := box12134_11_gram35_leftRows.map Grid.ofRows
private theorem box12134_11_gram35_left_eq : splitChild? row12134Orientation.signs box12134_11_gram1_right 0 0 9 10 (116858542213402) false = box12134_11_gram35_left := by decide +kernel

private def box12134_11_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_11_gram1_right 0 0 9 10 (116858542213402) true).map Grid.toRows)
private def box12134_11_gram35_right : Option (Grid 12) := box12134_11_gram35_rightRows.map Grid.ofRows
private theorem box12134_11_gram35_right_eq : splitChild? row12134Orientation.signs box12134_11_gram1_right 0 0 9 10 (116858542213402) true = box12134_11_gram35_right := by decide +kernel

private def box12134_11_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_11_gram35_left.bind (run row12134Orientation.signs 2 0xb4a997a4))).map Grid.toRows)
private def box12134_11_gram36_run0 : Option (Grid 12) := box12134_11_gram36_run0Rows.map Grid.ofRows
private theorem box12134_11_gram36_run0_eq : (box12134_11_gram35_left.bind (run row12134Orientation.signs 2 0xb4a997a4)) = box12134_11_gram36_run0 := by decide +kernel

private theorem box12134_11_gram36_run : box12134_11_gram35_left.bind (run row12134Orientation.signs 2 0xb4a997a4) = box12134_11_gram36_run0 :=
  box12134_11_gram36_run0_eq

private def box12134_11_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_11_gram36_run0 0 0 3 10 (-71177256309251) false).map Grid.toRows)
private def box12134_11_gram36_left : Option (Grid 12) := box12134_11_gram36_leftRows.map Grid.ofRows
private theorem box12134_11_gram36_left_eq : splitChild? row12134Orientation.signs box12134_11_gram36_run0 0 0 3 10 (-71177256309251) false = box12134_11_gram36_left := by decide +kernel

private def box12134_11_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_11_gram36_run0 0 0 3 10 (-71177256309251) true).map Grid.toRows)
private def box12134_11_gram36_right : Option (Grid 12) := box12134_11_gram36_rightRows.map Grid.ofRows
private theorem box12134_11_gram36_right_eq : splitChild? row12134Orientation.signs box12134_11_gram36_run0 0 0 3 10 (-71177256309251) true = box12134_11_gram36_right := by decide +kernel

private def box12134_11_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_11_gram36_left.bind (run row12134Orientation.signs 1 0xb3a7))).map Grid.toRows)
private def box12134_11_gram37_run0 : Option (Grid 12) := box12134_11_gram37_run0Rows.map Grid.ofRows
private theorem box12134_11_gram37_run0_eq : (box12134_11_gram36_left.bind (run row12134Orientation.signs 1 0xb3a7)) = box12134_11_gram37_run0 := by decide +kernel

private theorem box12134_11_gram37_run : box12134_11_gram36_left.bind (run row12134Orientation.signs 1 0xb3a7) = box12134_11_gram37_run0 :=
  box12134_11_gram37_run0_eq

private def box12134_11_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_11_gram37_run0 0 0 3 9 (71177256309250) false).map Grid.toRows)
private def box12134_11_gram37_left : Option (Grid 12) := box12134_11_gram37_leftRows.map Grid.ofRows
private theorem box12134_11_gram37_left_eq : splitChild? row12134Orientation.signs box12134_11_gram37_run0 0 0 3 9 (71177256309250) false = box12134_11_gram37_left := by decide +kernel

private def box12134_11_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_11_gram37_run0 0 0 3 9 (71177256309250) true).map Grid.toRows)
private def box12134_11_gram37_right : Option (Grid 12) := box12134_11_gram37_rightRows.map Grid.ofRows
private theorem box12134_11_gram37_right_eq : splitChild? row12134Orientation.signs box12134_11_gram37_run0 0 0 3 9 (71177256309250) true = box12134_11_gram37_right := by decide +kernel

private def box12134_11_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_11_gram37_left.bind (run row12134Orientation.signs 2 0x43b9b398))).map Grid.toRows)
private def box12134_11_gram38_run0 : Option (Grid 12) := box12134_11_gram38_run0Rows.map Grid.ofRows
private theorem box12134_11_gram38_run0_eq : (box12134_11_gram37_left.bind (run row12134Orientation.signs 2 0x43b9b398)) = box12134_11_gram38_run0 := by decide +kernel

private theorem box12134_11_gram38_run : box12134_11_gram37_left.bind (run row12134Orientation.signs 2 0x43b9b398) = box12134_11_gram38_run0 :=
  box12134_11_gram38_run0_eq

private def box12134_11_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_11_gram38_run0 0 0 9 10 (71177256309250) false).map Grid.toRows)
private def box12134_11_gram38_left : Option (Grid 12) := box12134_11_gram38_leftRows.map Grid.ofRows
private theorem box12134_11_gram38_left_eq : splitChild? row12134Orientation.signs box12134_11_gram38_run0 0 0 9 10 (71177256309250) false = box12134_11_gram38_left := by decide +kernel

private def box12134_11_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_11_gram38_run0 0 0 9 10 (71177256309250) true).map Grid.toRows)
private def box12134_11_gram38_right : Option (Grid 12) := box12134_11_gram38_rightRows.map Grid.ofRows
private theorem box12134_11_gram38_right_eq : splitChild? row12134Orientation.signs box12134_11_gram38_run0 0 0 9 10 (71177256309250) true = box12134_11_gram38_right := by decide +kernel

private def box12134_11_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_11_gram38_left.bind (run row12134Orientation.signs 20 0x97a39783874093ba84b9a3b9a9b4b89487a3a89384934031b4a943a9a9b4b39484b9b4a943a997a4))).map Grid.toRows)
private def box12134_11_gram39_run0 : Option (Grid 12) := box12134_11_gram39_run0Rows.map Grid.ofRows
private theorem box12134_11_gram39_run0_eq : (box12134_11_gram38_left.bind (run row12134Orientation.signs 20 0x97a39783874093ba84b9a3b9a9b4b89487a3a89384934031b4a943a9a9b4b39484b9b4a943a997a4)) = box12134_11_gram39_run0 := by decide +kernel

private theorem box12134_11_gram39_run : box12134_11_gram38_left.bind (run row12134Orientation.signs 20 0x97a39783874093ba84b9a3b9a9b4b89487a3a89384934031b4a943a9a9b4b39484b9b4a943a997a4) = box12134_11_gram39_run0 :=
  box12134_11_gram39_run0_eq

def box12134_11_gram39 : Tree 12 := .close 20 0x97a39783874093ba84b9a3b9a9b4b89487a3a89384934031b4a943a9a9b4b39484b9b4a943a997a4
private theorem box12134_11_gram39_checked : box12134_11_gram39.checkToFrom row12134Orientation.signs (fun _ => false) box12134_11_gram38_left = true :=
  Tree.checkToFrom_close_eq box12134_11_gram39_run (by decide +kernel)

private def box12134_11_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_11_gram38_right.bind (run row12134Orientation.signs 7 0xb39443104031431087a3a8934031))).map Grid.toRows)
private def box12134_11_gram40_run0 : Option (Grid 12) := box12134_11_gram40_run0Rows.map Grid.ofRows
private theorem box12134_11_gram40_run0_eq : (box12134_11_gram38_right.bind (run row12134Orientation.signs 7 0xb39443104031431087a3a8934031)) = box12134_11_gram40_run0 := by decide +kernel

private theorem box12134_11_gram40_run : box12134_11_gram38_right.bind (run row12134Orientation.signs 7 0xb39443104031431087a3a8934031) = box12134_11_gram40_run0 :=
  box12134_11_gram40_run0_eq

private def box12134_11_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_11_gram40_run0 0 0 3 9 (48336613357174) false).map Grid.toRows)
private def box12134_11_gram40_left : Option (Grid 12) := box12134_11_gram40_leftRows.map Grid.ofRows
private theorem box12134_11_gram40_left_eq : splitChild? row12134Orientation.signs box12134_11_gram40_run0 0 0 3 9 (48336613357174) false = box12134_11_gram40_left := by decide +kernel

private def box12134_11_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_11_gram40_run0 0 0 3 9 (48336613357174) true).map Grid.toRows)
private def box12134_11_gram40_right : Option (Grid 12) := box12134_11_gram40_rightRows.map Grid.ofRows
private theorem box12134_11_gram40_right_eq : splitChild? row12134Orientation.signs box12134_11_gram40_run0 0 0 3 9 (48336613357174) true = box12134_11_gram40_right := by decide +kernel

private def box12134_11_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_11_gram40_left.bind (run row12134Orientation.signs 3 0xa3b9b3a9b394))).map Grid.toRows)
private def box12134_11_gram41_run0 : Option (Grid 12) := box12134_11_gram41_run0Rows.map Grid.ofRows
private theorem box12134_11_gram41_run0_eq : (box12134_11_gram40_left.bind (run row12134Orientation.signs 3 0xa3b9b3a9b394)) = box12134_11_gram41_run0 := by decide +kernel

private theorem box12134_11_gram41_run : box12134_11_gram40_left.bind (run row12134Orientation.signs 3 0xa3b9b3a9b394) = box12134_11_gram41_run0 :=
  box12134_11_gram41_run0_eq

def box12134_11_gram41 : Tree 12 := .close 3 0xa3b9b3a9b394
private theorem box12134_11_gram41_checked : box12134_11_gram41.checkToFrom row12134Orientation.signs (fun _ => false) box12134_11_gram40_left = true :=
  Tree.checkToFrom_close_eq box12134_11_gram41_run (by decide +kernel)

private def box12134_11_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_11_gram40_right.bind (run row12134Orientation.signs 7 0xa3b9b3a9b3a7b794b394b4939783))).map Grid.toRows)
private def box12134_11_gram42_run0 : Option (Grid 12) := box12134_11_gram42_run0Rows.map Grid.ofRows
private theorem box12134_11_gram42_run0_eq : (box12134_11_gram40_right.bind (run row12134Orientation.signs 7 0xa3b9b3a9b3a7b794b394b4939783)) = box12134_11_gram42_run0 := by decide +kernel

private theorem box12134_11_gram42_run : box12134_11_gram40_right.bind (run row12134Orientation.signs 7 0xa3b9b3a9b3a7b794b394b4939783) = box12134_11_gram42_run0 :=
  box12134_11_gram42_run0_eq

def box12134_11_gram42 : Tree 12 := .close 7 0xa3b9b3a9b3a7b794b394b4939783
private theorem box12134_11_gram42_checked : box12134_11_gram42.checkToFrom row12134Orientation.signs (fun _ => false) box12134_11_gram40_right = true :=
  Tree.checkToFrom_close_eq box12134_11_gram42_run (by decide +kernel)

def box12134_11_gram40 : Tree 12 := .split 7 0xb39443104031431087a3a8934031 3 9 (48336613357174) box12134_11_gram41 box12134_11_gram42
private theorem box12134_11_gram40_checked : box12134_11_gram40.checkToFrom row12134Orientation.signs (fun _ => false) box12134_11_gram38_right = true :=
  Tree.checkToFrom_split_eq box12134_11_gram40_run box12134_11_gram40_left_eq box12134_11_gram40_right_eq box12134_11_gram41_checked box12134_11_gram42_checked

def box12134_11_gram38 : Tree 12 := .split 2 0x43b9b398 9 10 (71177256309250) box12134_11_gram39 box12134_11_gram40
private theorem box12134_11_gram38_checked : box12134_11_gram38.checkToFrom row12134Orientation.signs (fun _ => false) box12134_11_gram37_left = true :=
  Tree.checkToFrom_split_eq box12134_11_gram38_run box12134_11_gram38_left_eq box12134_11_gram38_right_eq box12134_11_gram39_checked box12134_11_gram40_checked

private theorem box12134_11_gram43_run : box12134_11_gram37_right.bind (run row12134Orientation.signs 0 0x0) = box12134_11_gram37_right :=
  run_from_zero row12134Orientation.signs 0 box12134_11_gram37_right

private def box12134_11_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_11_gram37_right 0 0 9 10 (71177256309250) false).map Grid.toRows)
private def box12134_11_gram43_left : Option (Grid 12) := box12134_11_gram43_leftRows.map Grid.ofRows
private theorem box12134_11_gram43_left_eq : splitChild? row12134Orientation.signs box12134_11_gram37_right 0 0 9 10 (71177256309250) false = box12134_11_gram43_left := by decide +kernel

private def box12134_11_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_11_gram37_right 0 0 9 10 (71177256309250) true).map Grid.toRows)
private def box12134_11_gram43_right : Option (Grid 12) := box12134_11_gram43_rightRows.map Grid.ofRows
private theorem box12134_11_gram43_right_eq : splitChild? row12134Orientation.signs box12134_11_gram37_right 0 0 9 10 (71177256309250) true = box12134_11_gram43_right := by decide +kernel

private def box12134_11_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_11_gram43_left.bind (run row12134Orientation.signs 17 0xb4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9))).map Grid.toRows)
private def box12134_11_gram44_run0 : Option (Grid 12) := box12134_11_gram44_run0Rows.map Grid.ofRows
private theorem box12134_11_gram44_run0_eq : (box12134_11_gram43_left.bind (run row12134Orientation.signs 17 0xb4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9)) = box12134_11_gram44_run0 := by decide +kernel

private theorem box12134_11_gram44_run : box12134_11_gram43_left.bind (run row12134Orientation.signs 17 0xb4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9) = box12134_11_gram44_run0 :=
  box12134_11_gram44_run0_eq

def box12134_11_gram44 : Tree 12 := .close 17 0xb4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9
private theorem box12134_11_gram44_checked : box12134_11_gram44.checkToFrom row12134Orientation.signs (fun _ => false) box12134_11_gram43_left = true :=
  Tree.checkToFrom_close_eq box12134_11_gram44_run (by decide +kernel)

private def box12134_11_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_11_gram43_right.bind (run row12134Orientation.signs 1 0xb4a9))).map Grid.toRows)
private def box12134_11_gram45_run0 : Option (Grid 12) := box12134_11_gram45_run0Rows.map Grid.ofRows
private theorem box12134_11_gram45_run0_eq : (box12134_11_gram43_right.bind (run row12134Orientation.signs 1 0xb4a9)) = box12134_11_gram45_run0 := by decide +kernel

private theorem box12134_11_gram45_run : box12134_11_gram43_right.bind (run row12134Orientation.signs 1 0xb4a9) = box12134_11_gram45_run0 :=
  box12134_11_gram45_run0_eq

private def box12134_11_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_11_gram45_run0 0 0 3 9 (94017899261326) false).map Grid.toRows)
private def box12134_11_gram45_left : Option (Grid 12) := box12134_11_gram45_leftRows.map Grid.ofRows
private theorem box12134_11_gram45_left_eq : splitChild? row12134Orientation.signs box12134_11_gram45_run0 0 0 3 9 (94017899261326) false = box12134_11_gram45_left := by decide +kernel

private def box12134_11_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_11_gram45_run0 0 0 3 9 (94017899261326) true).map Grid.toRows)
private def box12134_11_gram45_right : Option (Grid 12) := box12134_11_gram45_rightRows.map Grid.ofRows
private theorem box12134_11_gram45_right_eq : splitChild? row12134Orientation.signs box12134_11_gram45_run0 0 0 3 9 (94017899261326) true = box12134_11_gram45_right := by decide +kernel

private def box12134_11_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_11_gram45_left.bind (run row12134Orientation.signs 1 0xb394))).map Grid.toRows)
private def box12134_11_gram46_run0 : Option (Grid 12) := box12134_11_gram46_run0Rows.map Grid.ofRows
private theorem box12134_11_gram46_run0_eq : (box12134_11_gram45_left.bind (run row12134Orientation.signs 1 0xb394)) = box12134_11_gram46_run0 := by decide +kernel

private theorem box12134_11_gram46_run : box12134_11_gram45_left.bind (run row12134Orientation.signs 1 0xb394) = box12134_11_gram46_run0 :=
  box12134_11_gram46_run0_eq

private def box12134_11_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_11_gram46_run0 0 0 3 10 (-94017899261327) false).map Grid.toRows)
private def box12134_11_gram46_left : Option (Grid 12) := box12134_11_gram46_leftRows.map Grid.ofRows
private theorem box12134_11_gram46_left_eq : splitChild? row12134Orientation.signs box12134_11_gram46_run0 0 0 3 10 (-94017899261327) false = box12134_11_gram46_left := by decide +kernel

private def box12134_11_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_11_gram46_run0 0 0 3 10 (-94017899261327) true).map Grid.toRows)
private def box12134_11_gram46_right : Option (Grid 12) := box12134_11_gram46_rightRows.map Grid.ofRows
private theorem box12134_11_gram46_right_eq : splitChild? row12134Orientation.signs box12134_11_gram46_run0 0 0 3 10 (-94017899261327) true = box12134_11_gram46_right := by decide +kernel

private def box12134_11_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_11_gram46_left.bind (run row12134Orientation.signs 13 0x93baa3b9b3a7b794b394a97497a3978343b943a9b3a787a3a893))).map Grid.toRows)
private def box12134_11_gram47_run0 : Option (Grid 12) := box12134_11_gram47_run0Rows.map Grid.ofRows
private theorem box12134_11_gram47_run0_eq : (box12134_11_gram46_left.bind (run row12134Orientation.signs 13 0x93baa3b9b3a7b794b394a97497a3978343b943a9b3a787a3a893)) = box12134_11_gram47_run0 := by decide +kernel

private theorem box12134_11_gram47_run : box12134_11_gram46_left.bind (run row12134Orientation.signs 13 0x93baa3b9b3a7b794b394a97497a3978343b943a9b3a787a3a893) = box12134_11_gram47_run0 :=
  box12134_11_gram47_run0_eq

def box12134_11_gram47 : Tree 12 := .close 13 0x93baa3b9b3a7b794b394a97497a3978343b943a9b3a787a3a893
private theorem box12134_11_gram47_checked : box12134_11_gram47.checkToFrom row12134Orientation.signs (fun _ => false) box12134_11_gram46_left = true :=
  Tree.checkToFrom_close_eq box12134_11_gram47_run (by decide +kernel)

private def box12134_11_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_11_gram46_right.bind (run row12134Orientation.signs 7 0x304143b9b3a7b794978387a3a893))).map Grid.toRows)
private def box12134_11_gram48_run0 : Option (Grid 12) := box12134_11_gram48_run0Rows.map Grid.ofRows
private theorem box12134_11_gram48_run0_eq : (box12134_11_gram46_right.bind (run row12134Orientation.signs 7 0x304143b9b3a7b794978387a3a893)) = box12134_11_gram48_run0 := by decide +kernel

private theorem box12134_11_gram48_run : box12134_11_gram46_right.bind (run row12134Orientation.signs 7 0x304143b9b3a7b794978387a3a893) = box12134_11_gram48_run0 :=
  box12134_11_gram48_run0_eq

def box12134_11_gram48 : Tree 12 := .close 7 0x304143b9b3a7b794978387a3a893
private theorem box12134_11_gram48_checked : box12134_11_gram48.checkToFrom row12134Orientation.signs (fun _ => false) box12134_11_gram46_right = true :=
  Tree.checkToFrom_close_eq box12134_11_gram48_run (by decide +kernel)

def box12134_11_gram46 : Tree 12 := .split 1 0xb394 3 10 (-94017899261327) box12134_11_gram47 box12134_11_gram48
private theorem box12134_11_gram46_checked : box12134_11_gram46.checkToFrom row12134Orientation.signs (fun _ => false) box12134_11_gram45_left = true :=
  Tree.checkToFrom_split_eq box12134_11_gram46_run box12134_11_gram46_left_eq box12134_11_gram46_right_eq box12134_11_gram47_checked box12134_11_gram48_checked

private theorem box12134_11_gram49_run : box12134_11_gram45_right.bind (run row12134Orientation.signs 0 0x0) = box12134_11_gram45_right :=
  run_from_zero row12134Orientation.signs 0 box12134_11_gram45_right

private def box12134_11_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_11_gram45_right 0 0 3 10 (-94017899261327) false).map Grid.toRows)
private def box12134_11_gram49_left : Option (Grid 12) := box12134_11_gram49_leftRows.map Grid.ofRows
private theorem box12134_11_gram49_left_eq : splitChild? row12134Orientation.signs box12134_11_gram45_right 0 0 3 10 (-94017899261327) false = box12134_11_gram49_left := by decide +kernel

private def box12134_11_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_11_gram45_right 0 0 3 10 (-94017899261327) true).map Grid.toRows)
private def box12134_11_gram49_right : Option (Grid 12) := box12134_11_gram49_rightRows.map Grid.ofRows
private theorem box12134_11_gram49_right_eq : splitChild? row12134Orientation.signs box12134_11_gram45_right 0 0 3 10 (-94017899261327) true = box12134_11_gram49_right := by decide +kernel

private def box12134_11_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_11_gram49_left.bind (run row12134Orientation.signs 4 0xb794978387a3a893))).map Grid.toRows)
private def box12134_11_gram50_run0 : Option (Grid 12) := box12134_11_gram50_run0Rows.map Grid.ofRows
private theorem box12134_11_gram50_run0_eq : (box12134_11_gram49_left.bind (run row12134Orientation.signs 4 0xb794978387a3a893)) = box12134_11_gram50_run0 := by decide +kernel

private theorem box12134_11_gram50_run : box12134_11_gram49_left.bind (run row12134Orientation.signs 4 0xb794978387a3a893) = box12134_11_gram50_run0 :=
  box12134_11_gram50_run0_eq

private def box12134_11_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_11_gram50_run0 0 0 9 10 (94017899261326) false).map Grid.toRows)
private def box12134_11_gram50_left : Option (Grid 12) := box12134_11_gram50_leftRows.map Grid.ofRows
private theorem box12134_11_gram50_left_eq : splitChild? row12134Orientation.signs box12134_11_gram50_run0 0 0 9 10 (94017899261326) false = box12134_11_gram50_left := by decide +kernel

private def box12134_11_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_11_gram50_run0 0 0 9 10 (94017899261326) true).map Grid.toRows)
private def box12134_11_gram50_right : Option (Grid 12) := box12134_11_gram50_rightRows.map Grid.ofRows
private theorem box12134_11_gram50_right_eq : splitChild? row12134Orientation.signs box12134_11_gram50_run0 0 0 9 10 (94017899261326) true = box12134_11_gram50_right := by decide +kernel

private def box12134_11_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_11_gram50_left.bind (run row12134Orientation.signs 7 0xb3a9b3a793a7a39797a4b79497a3))).map Grid.toRows)
private def box12134_11_gram51_run0 : Option (Grid 12) := box12134_11_gram51_run0Rows.map Grid.ofRows
private theorem box12134_11_gram51_run0_eq : (box12134_11_gram50_left.bind (run row12134Orientation.signs 7 0xb3a9b3a793a7a39797a4b79497a3)) = box12134_11_gram51_run0 := by decide +kernel

private theorem box12134_11_gram51_run : box12134_11_gram50_left.bind (run row12134Orientation.signs 7 0xb3a9b3a793a7a39797a4b79497a3) = box12134_11_gram51_run0 :=
  box12134_11_gram51_run0_eq

def box12134_11_gram51 : Tree 12 := .close 7 0xb3a9b3a793a7a39797a4b79497a3
private theorem box12134_11_gram51_checked : box12134_11_gram51.checkToFrom row12134Orientation.signs (fun _ => false) box12134_11_gram50_left = true :=
  Tree.checkToFrom_close_eq box12134_11_gram51_run (by decide +kernel)

private def box12134_11_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_11_gram50_right.bind (run row12134Orientation.signs 10 0x91a7a194917497a397839183817397ba87a3a893))).map Grid.toRows)
private def box12134_11_gram52_run0 : Option (Grid 12) := box12134_11_gram52_run0Rows.map Grid.ofRows
private theorem box12134_11_gram52_run0_eq : (box12134_11_gram50_right.bind (run row12134Orientation.signs 10 0x91a7a194917497a397839183817397ba87a3a893)) = box12134_11_gram52_run0 := by decide +kernel

private theorem box12134_11_gram52_run : box12134_11_gram50_right.bind (run row12134Orientation.signs 10 0x91a7a194917497a397839183817397ba87a3a893) = box12134_11_gram52_run0 :=
  box12134_11_gram52_run0_eq

def box12134_11_gram52 : Tree 12 := .close 10 0x91a7a194917497a397839183817397ba87a3a893
private theorem box12134_11_gram52_checked : box12134_11_gram52.checkToFrom row12134Orientation.signs (fun _ => false) box12134_11_gram50_right = true :=
  Tree.checkToFrom_close_eq box12134_11_gram52_run (by decide +kernel)

def box12134_11_gram50 : Tree 12 := .split 4 0xb794978387a3a893 9 10 (94017899261326) box12134_11_gram51 box12134_11_gram52
private theorem box12134_11_gram50_checked : box12134_11_gram50.checkToFrom row12134Orientation.signs (fun _ => false) box12134_11_gram49_left = true :=
  Tree.checkToFrom_split_eq box12134_11_gram50_run box12134_11_gram50_left_eq box12134_11_gram50_right_eq box12134_11_gram51_checked box12134_11_gram52_checked

private def box12134_11_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_11_gram49_right.bind (run row12134Orientation.signs 16 0xa3b9b3a7b794b394b4934310b394403143b9b3a7b794b394978343a987a3a893))).map Grid.toRows)
private def box12134_11_gram53_run0 : Option (Grid 12) := box12134_11_gram53_run0Rows.map Grid.ofRows
private theorem box12134_11_gram53_run0_eq : (box12134_11_gram49_right.bind (run row12134Orientation.signs 16 0xa3b9b3a7b794b394b4934310b394403143b9b3a7b794b394978343a987a3a893)) = box12134_11_gram53_run0 := by decide +kernel

private theorem box12134_11_gram53_run : box12134_11_gram49_right.bind (run row12134Orientation.signs 16 0xa3b9b3a7b794b394b4934310b394403143b9b3a7b794b394978343a987a3a893) = box12134_11_gram53_run0 :=
  box12134_11_gram53_run0_eq

def box12134_11_gram53 : Tree 12 := .close 16 0xa3b9b3a7b794b394b4934310b394403143b9b3a7b794b394978343a987a3a893
private theorem box12134_11_gram53_checked : box12134_11_gram53.checkToFrom row12134Orientation.signs (fun _ => false) box12134_11_gram49_right = true :=
  Tree.checkToFrom_close_eq box12134_11_gram53_run (by decide +kernel)

def box12134_11_gram49 : Tree 12 := .split 0 0x0 3 10 (-94017899261327) box12134_11_gram50 box12134_11_gram53
private theorem box12134_11_gram49_checked : box12134_11_gram49.checkToFrom row12134Orientation.signs (fun _ => false) box12134_11_gram45_right = true :=
  Tree.checkToFrom_split_eq box12134_11_gram49_run box12134_11_gram49_left_eq box12134_11_gram49_right_eq box12134_11_gram50_checked box12134_11_gram53_checked

def box12134_11_gram45 : Tree 12 := .split 1 0xb4a9 3 9 (94017899261326) box12134_11_gram46 box12134_11_gram49
private theorem box12134_11_gram45_checked : box12134_11_gram45.checkToFrom row12134Orientation.signs (fun _ => false) box12134_11_gram43_right = true :=
  Tree.checkToFrom_split_eq box12134_11_gram45_run box12134_11_gram45_left_eq box12134_11_gram45_right_eq box12134_11_gram46_checked box12134_11_gram49_checked

def box12134_11_gram43 : Tree 12 := .split 0 0x0 9 10 (71177256309250) box12134_11_gram44 box12134_11_gram45
private theorem box12134_11_gram43_checked : box12134_11_gram43.checkToFrom row12134Orientation.signs (fun _ => false) box12134_11_gram37_right = true :=
  Tree.checkToFrom_split_eq box12134_11_gram43_run box12134_11_gram43_left_eq box12134_11_gram43_right_eq box12134_11_gram44_checked box12134_11_gram45_checked

def box12134_11_gram37 : Tree 12 := .split 1 0xb3a7 3 9 (71177256309250) box12134_11_gram38 box12134_11_gram43
private theorem box12134_11_gram37_checked : box12134_11_gram37.checkToFrom row12134Orientation.signs (fun _ => false) box12134_11_gram36_left = true :=
  Tree.checkToFrom_split_eq box12134_11_gram37_run box12134_11_gram37_left_eq box12134_11_gram37_right_eq box12134_11_gram38_checked box12134_11_gram43_checked

private theorem box12134_11_gram54_run : box12134_11_gram36_right.bind (run row12134Orientation.signs 0 0x0) = box12134_11_gram36_right :=
  run_from_zero row12134Orientation.signs 0 box12134_11_gram36_right

private def box12134_11_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_11_gram36_right 0 0 3 9 (71177256309250) false).map Grid.toRows)
private def box12134_11_gram54_left : Option (Grid 12) := box12134_11_gram54_leftRows.map Grid.ofRows
private theorem box12134_11_gram54_left_eq : splitChild? row12134Orientation.signs box12134_11_gram36_right 0 0 3 9 (71177256309250) false = box12134_11_gram54_left := by decide +kernel

private def box12134_11_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_11_gram36_right 0 0 3 9 (71177256309250) true).map Grid.toRows)
private def box12134_11_gram54_right : Option (Grid 12) := box12134_11_gram54_rightRows.map Grid.ofRows
private theorem box12134_11_gram54_right_eq : splitChild? row12134Orientation.signs box12134_11_gram36_right 0 0 3 9 (71177256309250) true = box12134_11_gram54_right := by decide +kernel

private def box12134_11_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_11_gram54_left.bind (run row12134Orientation.signs 1 0x5398))).map Grid.toRows)
private def box12134_11_gram55_run0 : Option (Grid 12) := box12134_11_gram55_run0Rows.map Grid.ofRows
private theorem box12134_11_gram55_run0_eq : (box12134_11_gram54_left.bind (run row12134Orientation.signs 1 0x5398)) = box12134_11_gram55_run0 := by decide +kernel

private theorem box12134_11_gram55_run : box12134_11_gram54_left.bind (run row12134Orientation.signs 1 0x5398) = box12134_11_gram55_run0 :=
  box12134_11_gram55_run0_eq

private def box12134_11_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_11_gram55_run0 0 0 9 10 (71177256309250) false).map Grid.toRows)
private def box12134_11_gram55_left : Option (Grid 12) := box12134_11_gram55_leftRows.map Grid.ofRows
private theorem box12134_11_gram55_left_eq : splitChild? row12134Orientation.signs box12134_11_gram55_run0 0 0 9 10 (71177256309250) false = box12134_11_gram55_left := by decide +kernel

private def box12134_11_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_11_gram55_run0 0 0 9 10 (71177256309250) true).map Grid.toRows)
private def box12134_11_gram55_right : Option (Grid 12) := box12134_11_gram55_rightRows.map Grid.ofRows
private theorem box12134_11_gram55_right_eq : splitChild? row12134Orientation.signs box12134_11_gram55_run0 0 0 9 10 (71177256309250) true = box12134_11_gram55_right := by decide +kernel

private def box12134_11_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_11_gram55_left.bind (run row12134Orientation.signs 17 0xb4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9))).map Grid.toRows)
private def box12134_11_gram56_run0 : Option (Grid 12) := box12134_11_gram56_run0Rows.map Grid.ofRows
private theorem box12134_11_gram56_run0_eq : (box12134_11_gram55_left.bind (run row12134Orientation.signs 17 0xb4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9)) = box12134_11_gram56_run0 := by decide +kernel

private theorem box12134_11_gram56_run : box12134_11_gram55_left.bind (run row12134Orientation.signs 17 0xb4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9) = box12134_11_gram56_run0 :=
  box12134_11_gram56_run0_eq

def box12134_11_gram56 : Tree 12 := .close 17 0xb4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9
private theorem box12134_11_gram56_checked : box12134_11_gram56.checkToFrom row12134Orientation.signs (fun _ => false) box12134_11_gram55_left = true :=
  Tree.checkToFrom_close_eq box12134_11_gram56_run (by decide +kernel)

private def box12134_11_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_11_gram55_right.bind (run row12134Orientation.signs 4 0xb394439884b9b4a9))).map Grid.toRows)
private def box12134_11_gram57_run0 : Option (Grid 12) := box12134_11_gram57_run0Rows.map Grid.ofRows
private theorem box12134_11_gram57_run0_eq : (box12134_11_gram55_right.bind (run row12134Orientation.signs 4 0xb394439884b9b4a9)) = box12134_11_gram57_run0 := by decide +kernel

private theorem box12134_11_gram57_run : box12134_11_gram55_right.bind (run row12134Orientation.signs 4 0xb394439884b9b4a9) = box12134_11_gram57_run0 :=
  box12134_11_gram57_run0_eq

private def box12134_11_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_11_gram57_run0 0 0 3 10 (-48336613357175) false).map Grid.toRows)
private def box12134_11_gram57_left : Option (Grid 12) := box12134_11_gram57_leftRows.map Grid.ofRows
private theorem box12134_11_gram57_left_eq : splitChild? row12134Orientation.signs box12134_11_gram57_run0 0 0 3 10 (-48336613357175) false = box12134_11_gram57_left := by decide +kernel

private def box12134_11_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_11_gram57_run0 0 0 3 10 (-48336613357175) true).map Grid.toRows)
private def box12134_11_gram57_right : Option (Grid 12) := box12134_11_gram57_rightRows.map Grid.ofRows
private theorem box12134_11_gram57_right_eq : splitChild? row12134Orientation.signs box12134_11_gram57_run0 0 0 3 10 (-48336613357175) true = box12134_11_gram57_right := by decide +kernel

private def box12134_11_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_11_gram57_left.bind (run row12134Orientation.signs 15 0xa3b9b3a7b394431093bab765b39475a3403143b953a8b3a7b76575a3a893))).map Grid.toRows)
private def box12134_11_gram58_run0 : Option (Grid 12) := box12134_11_gram58_run0Rows.map Grid.ofRows
private theorem box12134_11_gram58_run0_eq : (box12134_11_gram57_left.bind (run row12134Orientation.signs 15 0xa3b9b3a7b394431093bab765b39475a3403143b953a8b3a7b76575a3a893)) = box12134_11_gram58_run0 := by decide +kernel

private theorem box12134_11_gram58_run : box12134_11_gram57_left.bind (run row12134Orientation.signs 15 0xa3b9b3a7b394431093bab765b39475a3403143b953a8b3a7b76575a3a893) = box12134_11_gram58_run0 :=
  box12134_11_gram58_run0_eq

def box12134_11_gram58 : Tree 12 := .close 15 0xa3b9b3a7b394431093bab765b39475a3403143b953a8b3a7b76575a3a893
private theorem box12134_11_gram58_checked : box12134_11_gram58.checkToFrom row12134Orientation.signs (fun _ => false) box12134_11_gram57_left = true :=
  Tree.checkToFrom_close_eq box12134_11_gram58_run (by decide +kernel)

private def box12134_11_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_11_gram57_right.bind (run row12134Orientation.signs 27 0x84b995b8b394b8a3b4a390434310b3944031431090314031431040314310b08391434031431043bab3a9b39440314310403143bab3a7))).map Grid.toRows)
private def box12134_11_gram59_run0 : Option (Grid 12) := box12134_11_gram59_run0Rows.map Grid.ofRows
private theorem box12134_11_gram59_run0_eq : (box12134_11_gram57_right.bind (run row12134Orientation.signs 27 0x84b995b8b394b8a3b4a390434310b3944031431090314031431040314310b08391434031431043bab3a9b39440314310403143bab3a7)) = box12134_11_gram59_run0 := by decide +kernel

private theorem box12134_11_gram59_run : box12134_11_gram57_right.bind (run row12134Orientation.signs 27 0x84b995b8b394b8a3b4a390434310b3944031431090314031431040314310b08391434031431043bab3a9b39440314310403143bab3a7) = box12134_11_gram59_run0 :=
  box12134_11_gram59_run0_eq

private def box12134_11_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_11_gram59_run0 0 0 3 9 (48336613357174) false).map Grid.toRows)
private def box12134_11_gram59_left : Option (Grid 12) := box12134_11_gram59_leftRows.map Grid.ofRows
private theorem box12134_11_gram59_left_eq : splitChild? row12134Orientation.signs box12134_11_gram59_run0 0 0 3 9 (48336613357174) false = box12134_11_gram59_left := by decide +kernel

private def box12134_11_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_11_gram59_run0 0 0 3 9 (48336613357174) true).map Grid.toRows)
private def box12134_11_gram59_right : Option (Grid 12) := box12134_11_gram59_rightRows.map Grid.ofRows
private theorem box12134_11_gram59_right_eq : splitChild? row12134Orientation.signs box12134_11_gram59_run0 0 0 3 9 (48336613357174) true = box12134_11_gram59_right := by decide +kernel

private def box12134_11_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_11_gram59_left.bind (run row12134Orientation.signs 32 0x7420421042a770b6b07672a5b765b084607470546054b4a354a375938493748397438043704350434031548097ba53ba84b964b995b853984398509896b5b894b394b7a387a375a3a893b49384939580))).map Grid.toRows)
private def box12134_11_gram60_run0 : Option (Grid 12) := box12134_11_gram60_run0Rows.map Grid.ofRows
private theorem box12134_11_gram60_run0_eq : (box12134_11_gram59_left.bind (run row12134Orientation.signs 32 0x7420421042a770b6b07672a5b765b084607470546054b4a354a375938493748397438043704350434031548097ba53ba84b964b995b853984398509896b5b894b394b7a387a375a3a893b49384939580)) = box12134_11_gram60_run0 := by decide +kernel

private def box12134_11_gram60_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_11_gram60_run0.bind (run row12134Orientation.signs 8 0x7420421042a770b6b07672a5b765b084))).map Grid.toRows)
private def box12134_11_gram60_run32 : Option (Grid 12) := box12134_11_gram60_run32Rows.map Grid.ofRows
private theorem box12134_11_gram60_run32_eq : (box12134_11_gram60_run0.bind (run row12134Orientation.signs 8 0x7420421042a770b6b07672a5b765b084)) = box12134_11_gram60_run32 := by decide +kernel

private theorem box12134_11_gram60_run : box12134_11_gram59_left.bind (run row12134Orientation.signs 40 0x7420421042a770b6b07672a5b765b084607470546054b4a354a375938493748397438043704350434031548097ba53ba84b964b995b853984398509896b5b894b394b7a387a375a3a893b49384939580) = box12134_11_gram60_run32 :=
  run_from_eq row12134Orientation.signs 32 8 0x7420421042a770b6b07672a5b765b084607470546054b4a354a375938493748397438043704350434031548097ba53ba84b964b995b853984398509896b5b894b394b7a387a375a3a893b49384939580 box12134_11_gram60_run0_eq (box12134_11_gram60_run32_eq)

def box12134_11_gram60 : Tree 12 := .close 40 0x7420421042a770b6b07672a5b765b084607470546054b4a354a375938493748397438043704350434031548097ba53ba84b964b995b853984398509896b5b894b394b7a387a375a3a893b49384939580
private theorem box12134_11_gram60_checked : box12134_11_gram60.checkToFrom row12134Orientation.signs (fun _ => false) box12134_11_gram59_left = true :=
  Tree.checkToFrom_close_eq box12134_11_gram60_run (by decide +kernel)

private def box12134_11_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_11_gram59_right.bind (run row12134Orientation.signs 6 0x9783a041b7a387a3a1939143))).map Grid.toRows)
private def box12134_11_gram61_run0 : Option (Grid 12) := box12134_11_gram61_run0Rows.map Grid.ofRows
private theorem box12134_11_gram61_run0_eq : (box12134_11_gram59_right.bind (run row12134Orientation.signs 6 0x9783a041b7a387a3a1939143)) = box12134_11_gram61_run0 := by decide +kernel

private theorem box12134_11_gram61_run : box12134_11_gram59_right.bind (run row12134Orientation.signs 6 0x9783a041b7a387a3a1939143) = box12134_11_gram61_run0 :=
  box12134_11_gram61_run0_eq

private def box12134_11_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_11_gram61_run0 0 0 9 10 (91952297196029) false).map Grid.toRows)
private def box12134_11_gram61_left : Option (Grid 12) := box12134_11_gram61_leftRows.map Grid.ofRows
private theorem box12134_11_gram61_left_eq : splitChild? row12134Orientation.signs box12134_11_gram61_run0 0 0 9 10 (91952297196029) false = box12134_11_gram61_left := by decide +kernel

private def box12134_11_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_11_gram61_run0 0 0 9 10 (91952297196029) true).map Grid.toRows)
private def box12134_11_gram61_right : Option (Grid 12) := box12134_11_gram61_rightRows.map Grid.ofRows
private theorem box12134_11_gram61_right_eq : splitChild? row12134Orientation.signs box12134_11_gram61_run0 0 0 9 10 (91952297196029) true = box12134_11_gram61_right := by decide +kernel

private def box12134_11_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_11_gram61_left.bind (run row12134Orientation.signs 28 0x53ba7193403143105398a29791a4b3948493a19392714031431095b891a4b8a372a3a19371934031431091a4b394403197bab4a943a9a193))).map Grid.toRows)
private def box12134_11_gram62_run0 : Option (Grid 12) := box12134_11_gram62_run0Rows.map Grid.ofRows
private theorem box12134_11_gram62_run0_eq : (box12134_11_gram61_left.bind (run row12134Orientation.signs 28 0x53ba7193403143105398a29791a4b3948493a19392714031431095b891a4b8a372a3a19371934031431091a4b394403197bab4a943a9a193)) = box12134_11_gram62_run0 := by decide +kernel

private theorem box12134_11_gram62_run : box12134_11_gram61_left.bind (run row12134Orientation.signs 28 0x53ba7193403143105398a29791a4b3948493a19392714031431095b891a4b8a372a3a19371934031431091a4b394403197bab4a943a9a193) = box12134_11_gram62_run0 :=
  box12134_11_gram62_run0_eq

private def box12134_11_gram62_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_11_gram62_run0 0 0 3 10 (-36916291881137) false).map Grid.toRows)
private def box12134_11_gram62_left : Option (Grid 12) := box12134_11_gram62_leftRows.map Grid.ofRows
private theorem box12134_11_gram62_left_eq : splitChild? row12134Orientation.signs box12134_11_gram62_run0 0 0 3 10 (-36916291881137) false = box12134_11_gram62_left := by decide +kernel

private def box12134_11_gram62_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_11_gram62_run0 0 0 3 10 (-36916291881137) true).map Grid.toRows)
private def box12134_11_gram62_right : Option (Grid 12) := box12134_11_gram62_rightRows.map Grid.ofRows
private theorem box12134_11_gram62_right_eq : splitChild? row12134Orientation.signs box12134_11_gram62_run0 0 0 3 10 (-36916291881137) true = box12134_11_gram62_right := by decide +kernel

private def box12134_11_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_11_gram62_left.bind (run row12134Orientation.signs 2 0xa3b9b3a7))).map Grid.toRows)
private def box12134_11_gram63_run0 : Option (Grid 12) := box12134_11_gram63_run0Rows.map Grid.ofRows
private theorem box12134_11_gram63_run0_eq : (box12134_11_gram62_left.bind (run row12134Orientation.signs 2 0xa3b9b3a7)) = box12134_11_gram63_run0 := by decide +kernel

private theorem box12134_11_gram63_run : box12134_11_gram62_left.bind (run row12134Orientation.signs 2 0xa3b9b3a7) = box12134_11_gram63_run0 :=
  box12134_11_gram63_run0_eq

def box12134_11_gram63 : Tree 12 := .close 2 0xa3b9b3a7
private theorem box12134_11_gram63_checked : box12134_11_gram63.checkToFrom row12134Orientation.signs (fun _ => false) box12134_11_gram62_left = true :=
  Tree.checkToFrom_close_eq box12134_11_gram63_run (by decide +kernel)

private def box12134_11_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_11_gram62_right.bind (run row12134Orientation.signs 32 0xb062b271217072b6b276b1a4b08460746054b7a3b4a354a38493a193719380437043b271403154a0213053ba43ba84b964b9509865a7b3a796b572a532a5b3a4b1a491a4b8a375a3b4a370a3a193a043903195804310))).map Grid.toRows)
private def box12134_11_gram64_run0 : Option (Grid 12) := box12134_11_gram64_run0Rows.map Grid.ofRows
private theorem box12134_11_gram64_run0_eq : (box12134_11_gram62_right.bind (run row12134Orientation.signs 32 0xb062b271217072b6b276b1a4b08460746054b7a3b4a354a38493a193719380437043b271403154a0213053ba43ba84b964b9509865a7b3a796b572a532a5b3a4b1a491a4b8a375a3b4a370a3a193a043903195804310)) = box12134_11_gram64_run0 := by decide +kernel

private def box12134_11_gram64_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_11_gram64_run0.bind (run row12134Orientation.signs 11 0xb062b271217072b6b276b1a4b08460746054b7a3b4a3))).map Grid.toRows)
private def box12134_11_gram64_run32 : Option (Grid 12) := box12134_11_gram64_run32Rows.map Grid.ofRows
private theorem box12134_11_gram64_run32_eq : (box12134_11_gram64_run0.bind (run row12134Orientation.signs 11 0xb062b271217072b6b276b1a4b08460746054b7a3b4a3)) = box12134_11_gram64_run32 := by decide +kernel

private theorem box12134_11_gram64_run : box12134_11_gram62_right.bind (run row12134Orientation.signs 43 0xb062b271217072b6b276b1a4b08460746054b7a3b4a354a38493a193719380437043b271403154a0213053ba43ba84b964b9509865a7b3a796b572a532a5b3a4b1a491a4b8a375a3b4a370a3a193a043903195804310) = box12134_11_gram64_run32 :=
  run_from_eq row12134Orientation.signs 32 11 0xb062b271217072b6b276b1a4b08460746054b7a3b4a354a38493a193719380437043b271403154a0213053ba43ba84b964b9509865a7b3a796b572a532a5b3a4b1a491a4b8a375a3b4a370a3a193a043903195804310 box12134_11_gram64_run0_eq (box12134_11_gram64_run32_eq)

def box12134_11_gram64 : Tree 12 := .close 43 0xb062b271217072b6b276b1a4b08460746054b7a3b4a354a38493a193719380437043b271403154a0213053ba43ba84b964b9509865a7b3a796b572a532a5b3a4b1a491a4b8a375a3b4a370a3a193a043903195804310
private theorem box12134_11_gram64_checked : box12134_11_gram64.checkToFrom row12134Orientation.signs (fun _ => false) box12134_11_gram62_right = true :=
  Tree.checkToFrom_close_eq box12134_11_gram64_run (by decide +kernel)

def box12134_11_gram62 : Tree 12 := .split 28 0x53ba7193403143105398a29791a4b3948493a19392714031431095b891a4b8a372a3a19371934031431091a4b394403197bab4a943a9a193 3 10 (-36916291881137) box12134_11_gram63 box12134_11_gram64
private theorem box12134_11_gram62_checked : box12134_11_gram62.checkToFrom row12134Orientation.signs (fun _ => false) box12134_11_gram61_left = true :=
  Tree.checkToFrom_split_eq box12134_11_gram62_run box12134_11_gram62_left_eq box12134_11_gram62_right_eq box12134_11_gram63_checked box12134_11_gram64_checked

private def box12134_11_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_11_gram61_right.bind (run row12134Orientation.signs 3 0xb3a9b3a7a394))).map Grid.toRows)
private def box12134_11_gram65_run0 : Option (Grid 12) := box12134_11_gram65_run0Rows.map Grid.ofRows
private theorem box12134_11_gram65_run0_eq : (box12134_11_gram61_right.bind (run row12134Orientation.signs 3 0xb3a9b3a7a394)) = box12134_11_gram65_run0 := by decide +kernel

private theorem box12134_11_gram65_run : box12134_11_gram61_right.bind (run row12134Orientation.signs 3 0xb3a9b3a7a394) = box12134_11_gram65_run0 :=
  box12134_11_gram65_run0_eq

def box12134_11_gram65 : Tree 12 := .close 3 0xb3a9b3a7a394
private theorem box12134_11_gram65_checked : box12134_11_gram65.checkToFrom row12134Orientation.signs (fun _ => false) box12134_11_gram61_right = true :=
  Tree.checkToFrom_close_eq box12134_11_gram65_run (by decide +kernel)

def box12134_11_gram61 : Tree 12 := .split 6 0x9783a041b7a387a3a1939143 9 10 (91952297196029) box12134_11_gram62 box12134_11_gram65
private theorem box12134_11_gram61_checked : box12134_11_gram61.checkToFrom row12134Orientation.signs (fun _ => false) box12134_11_gram59_right = true :=
  Tree.checkToFrom_split_eq box12134_11_gram61_run box12134_11_gram61_left_eq box12134_11_gram61_right_eq box12134_11_gram62_checked box12134_11_gram65_checked

def box12134_11_gram59 : Tree 12 := .split 27 0x84b995b8b394b8a3b4a390434310b3944031431090314031431040314310b08391434031431043bab3a9b39440314310403143bab3a7 3 9 (48336613357174) box12134_11_gram60 box12134_11_gram61
private theorem box12134_11_gram59_checked : box12134_11_gram59.checkToFrom row12134Orientation.signs (fun _ => false) box12134_11_gram57_right = true :=
  Tree.checkToFrom_split_eq box12134_11_gram59_run box12134_11_gram59_left_eq box12134_11_gram59_right_eq box12134_11_gram60_checked box12134_11_gram61_checked

def box12134_11_gram57 : Tree 12 := .split 4 0xb394439884b9b4a9 3 10 (-48336613357175) box12134_11_gram58 box12134_11_gram59
private theorem box12134_11_gram57_checked : box12134_11_gram57.checkToFrom row12134Orientation.signs (fun _ => false) box12134_11_gram55_right = true :=
  Tree.checkToFrom_split_eq box12134_11_gram57_run box12134_11_gram57_left_eq box12134_11_gram57_right_eq box12134_11_gram58_checked box12134_11_gram59_checked

def box12134_11_gram55 : Tree 12 := .split 1 0x5398 9 10 (71177256309250) box12134_11_gram56 box12134_11_gram57
private theorem box12134_11_gram55_checked : box12134_11_gram55.checkToFrom row12134Orientation.signs (fun _ => false) box12134_11_gram54_left = true :=
  Tree.checkToFrom_split_eq box12134_11_gram55_run box12134_11_gram55_left_eq box12134_11_gram55_right_eq box12134_11_gram56_checked box12134_11_gram57_checked

private theorem box12134_11_gram66_run : box12134_11_gram54_right.bind (run row12134Orientation.signs 0 0x0) = box12134_11_gram54_right :=
  run_from_zero row12134Orientation.signs 0 box12134_11_gram54_right

private def box12134_11_gram66_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_11_gram54_right 0 0 9 10 (71177256309250) false).map Grid.toRows)
private def box12134_11_gram66_left : Option (Grid 12) := box12134_11_gram66_leftRows.map Grid.ofRows
private theorem box12134_11_gram66_left_eq : splitChild? row12134Orientation.signs box12134_11_gram54_right 0 0 9 10 (71177256309250) false = box12134_11_gram66_left := by decide +kernel

private def box12134_11_gram66_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_11_gram54_right 0 0 9 10 (71177256309250) true).map Grid.toRows)
private def box12134_11_gram66_right : Option (Grid 12) := box12134_11_gram66_rightRows.map Grid.ofRows
private theorem box12134_11_gram66_right_eq : splitChild? row12134Orientation.signs box12134_11_gram54_right 0 0 9 10 (71177256309250) true = box12134_11_gram66_right := by decide +kernel

private def box12134_11_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_11_gram66_left.bind (run row12134Orientation.signs 17 0xb4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9))).map Grid.toRows)
private def box12134_11_gram67_run0 : Option (Grid 12) := box12134_11_gram67_run0Rows.map Grid.ofRows
private theorem box12134_11_gram67_run0_eq : (box12134_11_gram66_left.bind (run row12134Orientation.signs 17 0xb4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9)) = box12134_11_gram67_run0 := by decide +kernel

private theorem box12134_11_gram67_run : box12134_11_gram66_left.bind (run row12134Orientation.signs 17 0xb4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9) = box12134_11_gram67_run0 :=
  box12134_11_gram67_run0_eq

def box12134_11_gram67 : Tree 12 := .close 17 0xb4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9
private theorem box12134_11_gram67_checked : box12134_11_gram67.checkToFrom row12134Orientation.signs (fun _ => false) box12134_11_gram66_left = true :=
  Tree.checkToFrom_close_eq box12134_11_gram67_run (by decide +kernel)

private def box12134_11_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_11_gram66_right.bind (run row12134Orientation.signs 3 0x4031b4a943a9))).map Grid.toRows)
private def box12134_11_gram68_run0 : Option (Grid 12) := box12134_11_gram68_run0Rows.map Grid.ofRows
private theorem box12134_11_gram68_run0_eq : (box12134_11_gram66_right.bind (run row12134Orientation.signs 3 0x4031b4a943a9)) = box12134_11_gram68_run0 := by decide +kernel

private theorem box12134_11_gram68_run : box12134_11_gram66_right.bind (run row12134Orientation.signs 3 0x4031b4a943a9) = box12134_11_gram68_run0 :=
  box12134_11_gram68_run0_eq

private def box12134_11_gram68_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_11_gram68_run0 0 0 3 10 (-48336613357175) false).map Grid.toRows)
private def box12134_11_gram68_left : Option (Grid 12) := box12134_11_gram68_leftRows.map Grid.ofRows
private theorem box12134_11_gram68_left_eq : splitChild? row12134Orientation.signs box12134_11_gram68_run0 0 0 3 10 (-48336613357175) false = box12134_11_gram68_left := by decide +kernel

private def box12134_11_gram68_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_11_gram68_run0 0 0 3 10 (-48336613357175) true).map Grid.toRows)
private def box12134_11_gram68_right : Option (Grid 12) := box12134_11_gram68_rightRows.map Grid.ofRows
private theorem box12134_11_gram68_right_eq : splitChild? row12134Orientation.signs box12134_11_gram68_run0 0 0 3 10 (-48336613357175) true = box12134_11_gram68_right := by decide +kernel

private def box12134_11_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_11_gram68_left.bind (run row12134Orientation.signs 4 0x431040314310b3a7))).map Grid.toRows)
private def box12134_11_gram69_run0 : Option (Grid 12) := box12134_11_gram69_run0Rows.map Grid.ofRows
private theorem box12134_11_gram69_run0_eq : (box12134_11_gram68_left.bind (run row12134Orientation.signs 4 0x431040314310b3a7)) = box12134_11_gram69_run0 := by decide +kernel

private theorem box12134_11_gram69_run : box12134_11_gram68_left.bind (run row12134Orientation.signs 4 0x431040314310b3a7) = box12134_11_gram69_run0 :=
  box12134_11_gram69_run0_eq

private def box12134_11_gram69_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_11_gram69_run0 0 0 3 9 (94017899261326) false).map Grid.toRows)
private def box12134_11_gram69_left : Option (Grid 12) := box12134_11_gram69_leftRows.map Grid.ofRows
private theorem box12134_11_gram69_left_eq : splitChild? row12134Orientation.signs box12134_11_gram69_run0 0 0 3 9 (94017899261326) false = box12134_11_gram69_left := by decide +kernel

private def box12134_11_gram69_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_11_gram69_run0 0 0 3 9 (94017899261326) true).map Grid.toRows)
private def box12134_11_gram69_right : Option (Grid 12) := box12134_11_gram69_rightRows.map Grid.ofRows
private theorem box12134_11_gram69_right_eq : splitChild? row12134Orientation.signs box12134_11_gram69_run0 0 0 3 9 (94017899261326) true = box12134_11_gram69_right := by decide +kernel

private def box12134_11_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_11_gram69_left.bind (run row12134Orientation.signs 10 0xa3b9b3a9b3a7b794b394978343b9b39487a3a893))).map Grid.toRows)
private def box12134_11_gram70_run0 : Option (Grid 12) := box12134_11_gram70_run0Rows.map Grid.ofRows
private theorem box12134_11_gram70_run0_eq : (box12134_11_gram69_left.bind (run row12134Orientation.signs 10 0xa3b9b3a9b3a7b794b394978343b9b39487a3a893)) = box12134_11_gram70_run0 := by decide +kernel

private theorem box12134_11_gram70_run : box12134_11_gram69_left.bind (run row12134Orientation.signs 10 0xa3b9b3a9b3a7b794b394978343b9b39487a3a893) = box12134_11_gram70_run0 :=
  box12134_11_gram70_run0_eq

def box12134_11_gram70 : Tree 12 := .close 10 0xa3b9b3a9b3a7b794b394978343b9b39487a3a893
private theorem box12134_11_gram70_checked : box12134_11_gram70.checkToFrom row12134Orientation.signs (fun _ => false) box12134_11_gram69_left = true :=
  Tree.checkToFrom_close_eq box12134_11_gram70_run (by decide +kernel)

private def box12134_11_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_11_gram69_right.bind (run row12134Orientation.signs 25 0xa09490a3a073a943a04390437043403143104031431043bab3a9b3944031431043b9b3a7b794b3949783403143a987a3a893))).map Grid.toRows)
private def box12134_11_gram71_run0 : Option (Grid 12) := box12134_11_gram71_run0Rows.map Grid.ofRows
private theorem box12134_11_gram71_run0_eq : (box12134_11_gram69_right.bind (run row12134Orientation.signs 25 0xa09490a3a073a943a04390437043403143104031431043bab3a9b3944031431043b9b3a7b794b3949783403143a987a3a893)) = box12134_11_gram71_run0 := by decide +kernel

private theorem box12134_11_gram71_run : box12134_11_gram69_right.bind (run row12134Orientation.signs 25 0xa09490a3a073a943a04390437043403143104031431043bab3a9b3944031431043b9b3a7b794b3949783403143a987a3a893) = box12134_11_gram71_run0 :=
  box12134_11_gram71_run0_eq

def box12134_11_gram71 : Tree 12 := .close 25 0xa09490a3a073a943a04390437043403143104031431043bab3a9b3944031431043b9b3a7b794b3949783403143a987a3a893
private theorem box12134_11_gram71_checked : box12134_11_gram71.checkToFrom row12134Orientation.signs (fun _ => false) box12134_11_gram69_right = true :=
  Tree.checkToFrom_close_eq box12134_11_gram71_run (by decide +kernel)

def box12134_11_gram69 : Tree 12 := .split 4 0x431040314310b3a7 3 9 (94017899261326) box12134_11_gram70 box12134_11_gram71
private theorem box12134_11_gram69_checked : box12134_11_gram69.checkToFrom row12134Orientation.signs (fun _ => false) box12134_11_gram68_left = true :=
  Tree.checkToFrom_split_eq box12134_11_gram69_run box12134_11_gram69_left_eq box12134_11_gram69_right_eq box12134_11_gram70_checked box12134_11_gram71_checked

private def box12134_11_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_11_gram68_right.bind (run row12134Orientation.signs 32 0xb3a7b3a4a394b7a3431043bab3a7b3a493a4a3944031431043bab3a793a4a3944031431043ba93a4a394b7a340314310b3a493a440314310403143104031431043bab3a9b394403143104031431043a9b3a740314310))).map Grid.toRows)
private def box12134_11_gram72_run0 : Option (Grid 12) := box12134_11_gram72_run0Rows.map Grid.ofRows
private theorem box12134_11_gram72_run0_eq : (box12134_11_gram68_right.bind (run row12134Orientation.signs 32 0xb3a7b3a4a394b7a3431043bab3a7b3a493a4a3944031431043bab3a793a4a3944031431043ba93a4a394b7a340314310b3a493a440314310403143104031431043bab3a9b394403143104031431043a9b3a740314310)) = box12134_11_gram72_run0 := by decide +kernel

private def box12134_11_gram72_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_11_gram72_run0.bind (run row12134Orientation.signs 11 0xb3a7b3a4a394b7a3431043bab3a7b3a493a4a3944031))).map Grid.toRows)
private def box12134_11_gram72_run32 : Option (Grid 12) := box12134_11_gram72_run32Rows.map Grid.ofRows
private theorem box12134_11_gram72_run32_eq : (box12134_11_gram72_run0.bind (run row12134Orientation.signs 11 0xb3a7b3a4a394b7a3431043bab3a7b3a493a4a3944031)) = box12134_11_gram72_run32 := by decide +kernel

private theorem box12134_11_gram72_run : box12134_11_gram68_right.bind (run row12134Orientation.signs 43 0xb3a7b3a4a394b7a3431043bab3a7b3a493a4a3944031431043bab3a793a4a3944031431043ba93a4a394b7a340314310b3a493a440314310403143104031431043bab3a9b394403143104031431043a9b3a740314310) = box12134_11_gram72_run32 :=
  run_from_eq row12134Orientation.signs 32 11 0xb3a7b3a4a394b7a3431043bab3a7b3a493a4a3944031431043bab3a793a4a3944031431043ba93a4a394b7a340314310b3a493a440314310403143104031431043bab3a9b394403143104031431043a9b3a740314310 box12134_11_gram72_run0_eq (box12134_11_gram72_run32_eq)

def box12134_11_gram72 : Tree 12 := .close 43 0xb3a7b3a4a394b7a3431043bab3a7b3a493a4a3944031431043bab3a793a4a3944031431043ba93a4a394b7a340314310b3a493a440314310403143104031431043bab3a9b394403143104031431043a9b3a740314310
private theorem box12134_11_gram72_checked : box12134_11_gram72.checkToFrom row12134Orientation.signs (fun _ => false) box12134_11_gram68_right = true :=
  Tree.checkToFrom_close_eq box12134_11_gram72_run (by decide +kernel)

def box12134_11_gram68 : Tree 12 := .split 3 0x4031b4a943a9 3 10 (-48336613357175) box12134_11_gram69 box12134_11_gram72
private theorem box12134_11_gram68_checked : box12134_11_gram68.checkToFrom row12134Orientation.signs (fun _ => false) box12134_11_gram66_right = true :=
  Tree.checkToFrom_split_eq box12134_11_gram68_run box12134_11_gram68_left_eq box12134_11_gram68_right_eq box12134_11_gram69_checked box12134_11_gram72_checked

def box12134_11_gram66 : Tree 12 := .split 0 0x0 9 10 (71177256309250) box12134_11_gram67 box12134_11_gram68
private theorem box12134_11_gram66_checked : box12134_11_gram66.checkToFrom row12134Orientation.signs (fun _ => false) box12134_11_gram54_right = true :=
  Tree.checkToFrom_split_eq box12134_11_gram66_run box12134_11_gram66_left_eq box12134_11_gram66_right_eq box12134_11_gram67_checked box12134_11_gram68_checked

def box12134_11_gram54 : Tree 12 := .split 0 0x0 3 9 (71177256309250) box12134_11_gram55 box12134_11_gram66
private theorem box12134_11_gram54_checked : box12134_11_gram54.checkToFrom row12134Orientation.signs (fun _ => false) box12134_11_gram36_right = true :=
  Tree.checkToFrom_split_eq box12134_11_gram54_run box12134_11_gram54_left_eq box12134_11_gram54_right_eq box12134_11_gram55_checked box12134_11_gram66_checked

def box12134_11_gram36 : Tree 12 := .split 2 0xb4a997a4 3 10 (-71177256309251) box12134_11_gram37 box12134_11_gram54
private theorem box12134_11_gram36_checked : box12134_11_gram36.checkToFrom row12134Orientation.signs (fun _ => false) box12134_11_gram35_left = true :=
  Tree.checkToFrom_split_eq box12134_11_gram36_run box12134_11_gram36_left_eq box12134_11_gram36_right_eq box12134_11_gram37_checked box12134_11_gram54_checked

private def box12134_11_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_11_gram35_right.bind (run row12134Orientation.signs 3 0x539895ba91a4))).map Grid.toRows)
private def box12134_11_gram73_run0 : Option (Grid 12) := box12134_11_gram73_run0Rows.map Grid.ofRows
private theorem box12134_11_gram73_run0_eq : (box12134_11_gram35_right.bind (run row12134Orientation.signs 3 0x539895ba91a4)) = box12134_11_gram73_run0 := by decide +kernel

private theorem box12134_11_gram73_run : box12134_11_gram35_right.bind (run row12134Orientation.signs 3 0x539895ba91a4) = box12134_11_gram73_run0 :=
  box12134_11_gram73_run0_eq

private def box12134_11_gram73_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_11_gram73_run0 0 0 3 10 (-71177256309251) false).map Grid.toRows)
private def box12134_11_gram73_left : Option (Grid 12) := box12134_11_gram73_leftRows.map Grid.ofRows
private theorem box12134_11_gram73_left_eq : splitChild? row12134Orientation.signs box12134_11_gram73_run0 0 0 3 10 (-71177256309251) false = box12134_11_gram73_left := by decide +kernel

private def box12134_11_gram73_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_11_gram73_run0 0 0 3 10 (-71177256309251) true).map Grid.toRows)
private def box12134_11_gram73_right : Option (Grid 12) := box12134_11_gram73_rightRows.map Grid.ofRows
private theorem box12134_11_gram73_right_eq : splitChild? row12134Orientation.signs box12134_11_gram73_run0 0 0 3 10 (-71177256309251) true = box12134_11_gram73_right := by decide +kernel

private def box12134_11_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_11_gram73_left.bind (run row12134Orientation.signs 1 0xb3a7))).map Grid.toRows)
private def box12134_11_gram74_run0 : Option (Grid 12) := box12134_11_gram74_run0Rows.map Grid.ofRows
private theorem box12134_11_gram74_run0_eq : (box12134_11_gram73_left.bind (run row12134Orientation.signs 1 0xb3a7)) = box12134_11_gram74_run0 := by decide +kernel

private theorem box12134_11_gram74_run : box12134_11_gram73_left.bind (run row12134Orientation.signs 1 0xb3a7) = box12134_11_gram74_run0 :=
  box12134_11_gram74_run0_eq

private def box12134_11_gram74_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_11_gram74_run0 0 0 9 10 (162539828117554) false).map Grid.toRows)
private def box12134_11_gram74_left : Option (Grid 12) := box12134_11_gram74_leftRows.map Grid.ofRows
private theorem box12134_11_gram74_left_eq : splitChild? row12134Orientation.signs box12134_11_gram74_run0 0 0 9 10 (162539828117554) false = box12134_11_gram74_left := by decide +kernel

private def box12134_11_gram74_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_11_gram74_run0 0 0 9 10 (162539828117554) true).map Grid.toRows)
private def box12134_11_gram74_right : Option (Grid 12) := box12134_11_gram74_rightRows.map Grid.ofRows
private theorem box12134_11_gram74_right_eq : splitChild? row12134Orientation.signs box12134_11_gram74_run0 0 0 9 10 (162539828117554) true = box12134_11_gram74_right := by decide +kernel

private def box12134_11_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_11_gram74_left.bind (run row12134Orientation.signs 2 0x97bab4a9))).map Grid.toRows)
private def box12134_11_gram75_run0 : Option (Grid 12) := box12134_11_gram75_run0Rows.map Grid.ofRows
private theorem box12134_11_gram75_run0_eq : (box12134_11_gram74_left.bind (run row12134Orientation.signs 2 0x97bab4a9)) = box12134_11_gram75_run0 := by decide +kernel

private theorem box12134_11_gram75_run : box12134_11_gram74_left.bind (run row12134Orientation.signs 2 0x97bab4a9) = box12134_11_gram75_run0 :=
  box12134_11_gram75_run0_eq

private def box12134_11_gram75_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_11_gram75_run0 0 0 3 9 (71177256309250) false).map Grid.toRows)
private def box12134_11_gram75_left : Option (Grid 12) := box12134_11_gram75_leftRows.map Grid.ofRows
private theorem box12134_11_gram75_left_eq : splitChild? row12134Orientation.signs box12134_11_gram75_run0 0 0 3 9 (71177256309250) false = box12134_11_gram75_left := by decide +kernel

private def box12134_11_gram75_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_11_gram75_run0 0 0 3 9 (71177256309250) true).map Grid.toRows)
private def box12134_11_gram75_right : Option (Grid 12) := box12134_11_gram75_rightRows.map Grid.ofRows
private theorem box12134_11_gram75_right_eq : splitChild? row12134Orientation.signs box12134_11_gram75_run0 0 0 3 9 (71177256309250) true = box12134_11_gram75_right := by decide +kernel

private def box12134_11_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_11_gram75_left.bind (run row12134Orientation.signs 3 0x43bab3985398))).map Grid.toRows)
private def box12134_11_gram76_run0 : Option (Grid 12) := box12134_11_gram76_run0Rows.map Grid.ofRows
private theorem box12134_11_gram76_run0_eq : (box12134_11_gram75_left.bind (run row12134Orientation.signs 3 0x43bab3985398)) = box12134_11_gram76_run0 := by decide +kernel

private theorem box12134_11_gram76_run : box12134_11_gram75_left.bind (run row12134Orientation.signs 3 0x43bab3985398) = box12134_11_gram76_run0 :=
  box12134_11_gram76_run0_eq

private def box12134_11_gram76_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_11_gram76_run0 0 0 3 9 (48336613357174) false).map Grid.toRows)
private def box12134_11_gram76_left : Option (Grid 12) := box12134_11_gram76_leftRows.map Grid.ofRows
private theorem box12134_11_gram76_left_eq : splitChild? row12134Orientation.signs box12134_11_gram76_run0 0 0 3 9 (48336613357174) false = box12134_11_gram76_left := by decide +kernel

private def box12134_11_gram76_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_11_gram76_run0 0 0 3 9 (48336613357174) true).map Grid.toRows)
private def box12134_11_gram76_right : Option (Grid 12) := box12134_11_gram76_rightRows.map Grid.ofRows
private theorem box12134_11_gram76_right_eq : splitChild? row12134Orientation.signs box12134_11_gram76_run0 0 0 3 9 (48336613357174) true = box12134_11_gram76_right := by decide +kernel

private def box12134_11_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_11_gram76_left.bind (run row12134Orientation.signs 13 0x43b9b3a9b4a8b3a7b794b3948493978343ba43b9b39487a3a893))).map Grid.toRows)
private def box12134_11_gram77_run0 : Option (Grid 12) := box12134_11_gram77_run0Rows.map Grid.ofRows
private theorem box12134_11_gram77_run0_eq : (box12134_11_gram76_left.bind (run row12134Orientation.signs 13 0x43b9b3a9b4a8b3a7b794b3948493978343ba43b9b39487a3a893)) = box12134_11_gram77_run0 := by decide +kernel

private theorem box12134_11_gram77_run : box12134_11_gram76_left.bind (run row12134Orientation.signs 13 0x43b9b3a9b4a8b3a7b794b3948493978343ba43b9b39487a3a893) = box12134_11_gram77_run0 :=
  box12134_11_gram77_run0_eq

def box12134_11_gram77 : Tree 12 := .close 13 0x43b9b3a9b4a8b3a7b794b3948493978343ba43b9b39487a3a893
private theorem box12134_11_gram77_checked : box12134_11_gram77.checkToFrom row12134Orientation.signs (fun _ => false) box12134_11_gram76_left = true :=
  Tree.checkToFrom_close_eq box12134_11_gram77_run (by decide +kernel)

private theorem box12134_11_gram78_run : box12134_11_gram76_right.bind (run row12134Orientation.signs 0 0x0) = box12134_11_gram76_right :=
  run_from_zero row12134Orientation.signs 0 box12134_11_gram76_right

private def box12134_11_gram78_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_11_gram76_right 0 0 3 10 (-94017899261327) false).map Grid.toRows)
private def box12134_11_gram78_left : Option (Grid 12) := box12134_11_gram78_leftRows.map Grid.ofRows
private theorem box12134_11_gram78_left_eq : splitChild? row12134Orientation.signs box12134_11_gram76_right 0 0 3 10 (-94017899261327) false = box12134_11_gram78_left := by decide +kernel

private def box12134_11_gram78_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_11_gram76_right 0 0 3 10 (-94017899261327) true).map Grid.toRows)
private def box12134_11_gram78_right : Option (Grid 12) := box12134_11_gram78_rightRows.map Grid.ofRows
private theorem box12134_11_gram78_right_eq : splitChild? row12134Orientation.signs box12134_11_gram76_right 0 0 3 10 (-94017899261327) true = box12134_11_gram78_right := by decide +kernel

private def box12134_11_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_11_gram78_left.bind (run row12134Orientation.signs 11 0x43b9b3a943a9b3a793a7a397b79497a3978387a3a893))).map Grid.toRows)
private def box12134_11_gram79_run0 : Option (Grid 12) := box12134_11_gram79_run0Rows.map Grid.ofRows
private theorem box12134_11_gram79_run0_eq : (box12134_11_gram78_left.bind (run row12134Orientation.signs 11 0x43b9b3a943a9b3a793a7a397b79497a3978387a3a893)) = box12134_11_gram79_run0 := by decide +kernel

private theorem box12134_11_gram79_run : box12134_11_gram78_left.bind (run row12134Orientation.signs 11 0x43b9b3a943a9b3a793a7a397b79497a3978387a3a893) = box12134_11_gram79_run0 :=
  box12134_11_gram79_run0_eq

def box12134_11_gram79 : Tree 12 := .close 11 0x43b9b3a943a9b3a793a7a397b79497a3978387a3a893
private theorem box12134_11_gram79_checked : box12134_11_gram79.checkToFrom row12134Orientation.signs (fun _ => false) box12134_11_gram78_left = true :=
  Tree.checkToFrom_close_eq box12134_11_gram79_run (by decide +kernel)

private def box12134_11_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_11_gram78_right.bind (run row12134Orientation.signs 7 0x304143b943a9b3a7b765b39475a3))).map Grid.toRows)
private def box12134_11_gram80_run0 : Option (Grid 12) := box12134_11_gram80_run0Rows.map Grid.ofRows
private theorem box12134_11_gram80_run0_eq : (box12134_11_gram78_right.bind (run row12134Orientation.signs 7 0x304143b943a9b3a7b765b39475a3)) = box12134_11_gram80_run0 := by decide +kernel

private theorem box12134_11_gram80_run : box12134_11_gram78_right.bind (run row12134Orientation.signs 7 0x304143b943a9b3a7b765b39475a3) = box12134_11_gram80_run0 :=
  box12134_11_gram80_run0_eq

def box12134_11_gram80 : Tree 12 := .close 7 0x304143b943a9b3a7b765b39475a3
private theorem box12134_11_gram80_checked : box12134_11_gram80.checkToFrom row12134Orientation.signs (fun _ => false) box12134_11_gram78_right = true :=
  Tree.checkToFrom_close_eq box12134_11_gram80_run (by decide +kernel)

def box12134_11_gram78 : Tree 12 := .split 0 0x0 3 10 (-94017899261327) box12134_11_gram79 box12134_11_gram80
private theorem box12134_11_gram78_checked : box12134_11_gram78.checkToFrom row12134Orientation.signs (fun _ => false) box12134_11_gram76_right = true :=
  Tree.checkToFrom_split_eq box12134_11_gram78_run box12134_11_gram78_left_eq box12134_11_gram78_right_eq box12134_11_gram79_checked box12134_11_gram80_checked

def box12134_11_gram76 : Tree 12 := .split 3 0x43bab3985398 3 9 (48336613357174) box12134_11_gram77 box12134_11_gram78
private theorem box12134_11_gram76_checked : box12134_11_gram76.checkToFrom row12134Orientation.signs (fun _ => false) box12134_11_gram75_left = true :=
  Tree.checkToFrom_split_eq box12134_11_gram76_run box12134_11_gram76_left_eq box12134_11_gram76_right_eq box12134_11_gram77_checked box12134_11_gram78_checked

private theorem box12134_11_gram81_run : box12134_11_gram75_right.bind (run row12134Orientation.signs 0 0x0) = box12134_11_gram75_right :=
  run_from_zero row12134Orientation.signs 0 box12134_11_gram75_right

private def box12134_11_gram81_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_11_gram75_right 0 0 3 9 (94017899261326) false).map Grid.toRows)
private def box12134_11_gram81_left : Option (Grid 12) := box12134_11_gram81_leftRows.map Grid.ofRows
private theorem box12134_11_gram81_left_eq : splitChild? row12134Orientation.signs box12134_11_gram75_right 0 0 3 9 (94017899261326) false = box12134_11_gram81_left := by decide +kernel

private def box12134_11_gram81_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_11_gram75_right 0 0 3 9 (94017899261326) true).map Grid.toRows)
private def box12134_11_gram81_right : Option (Grid 12) := box12134_11_gram81_rightRows.map Grid.ofRows
private theorem box12134_11_gram81_right_eq : splitChild? row12134Orientation.signs box12134_11_gram75_right 0 0 3 9 (94017899261326) true = box12134_11_gram81_right := by decide +kernel

private theorem box12134_11_gram82_run : box12134_11_gram81_left.bind (run row12134Orientation.signs 0 0x0) = box12134_11_gram81_left :=
  run_from_zero row12134Orientation.signs 0 box12134_11_gram81_left

private def box12134_11_gram82_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_11_gram81_left 0 0 3 10 (-94017899261327) false).map Grid.toRows)
private def box12134_11_gram82_left : Option (Grid 12) := box12134_11_gram82_leftRows.map Grid.ofRows
private theorem box12134_11_gram82_left_eq : splitChild? row12134Orientation.signs box12134_11_gram81_left 0 0 3 10 (-94017899261327) false = box12134_11_gram82_left := by decide +kernel

private def box12134_11_gram82_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_11_gram81_left 0 0 3 10 (-94017899261327) true).map Grid.toRows)
private def box12134_11_gram82_right : Option (Grid 12) := box12134_11_gram82_rightRows.map Grid.ofRows
private theorem box12134_11_gram82_right_eq : splitChild? row12134Orientation.signs box12134_11_gram81_left 0 0 3 10 (-94017899261327) true = box12134_11_gram82_right := by decide +kernel

private def box12134_11_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_11_gram82_left.bind (run row12134Orientation.signs 3 0x978387a3a893))).map Grid.toRows)
private def box12134_11_gram83_run0 : Option (Grid 12) := box12134_11_gram83_run0Rows.map Grid.ofRows
private theorem box12134_11_gram83_run0_eq : (box12134_11_gram82_left.bind (run row12134Orientation.signs 3 0x978387a3a893)) = box12134_11_gram83_run0 := by decide +kernel

private theorem box12134_11_gram83_run : box12134_11_gram82_left.bind (run row12134Orientation.signs 3 0x978387a3a893) = box12134_11_gram83_run0 :=
  box12134_11_gram83_run0_eq

private def box12134_11_gram83_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_11_gram83_run0 0 0 9 10 (139699185165478) false).map Grid.toRows)
private def box12134_11_gram83_left : Option (Grid 12) := box12134_11_gram83_leftRows.map Grid.ofRows
private theorem box12134_11_gram83_left_eq : splitChild? row12134Orientation.signs box12134_11_gram83_run0 0 0 9 10 (139699185165478) false = box12134_11_gram83_left := by decide +kernel

private def box12134_11_gram83_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_11_gram83_run0 0 0 9 10 (139699185165478) true).map Grid.toRows)
private def box12134_11_gram83_right : Option (Grid 12) := box12134_11_gram83_rightRows.map Grid.ofRows
private theorem box12134_11_gram83_right_eq : splitChild? row12134Orientation.signs box12134_11_gram83_run0 0 0 9 10 (139699185165478) true = box12134_11_gram83_right := by decide +kernel

private def box12134_11_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_11_gram83_left.bind (run row12134Orientation.signs 6 0x43b9b4a9b3a9b3a7b79497a3))).map Grid.toRows)
private def box12134_11_gram84_run0 : Option (Grid 12) := box12134_11_gram84_run0Rows.map Grid.ofRows
private theorem box12134_11_gram84_run0_eq : (box12134_11_gram83_left.bind (run row12134Orientation.signs 6 0x43b9b4a9b3a9b3a7b79497a3)) = box12134_11_gram84_run0 := by decide +kernel

private theorem box12134_11_gram84_run : box12134_11_gram83_left.bind (run row12134Orientation.signs 6 0x43b9b4a9b3a9b3a7b79497a3) = box12134_11_gram84_run0 :=
  box12134_11_gram84_run0_eq

def box12134_11_gram84 : Tree 12 := .close 6 0x43b9b4a9b3a9b3a7b79497a3
private theorem box12134_11_gram84_checked : box12134_11_gram84.checkToFrom row12134Orientation.signs (fun _ => false) box12134_11_gram83_left = true :=
  Tree.checkToFrom_close_eq box12134_11_gram84_run (by decide +kernel)

private def box12134_11_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_11_gram83_right.bind (run row12134Orientation.signs 9 0x91a7a194917497839183817391a487a3a893))).map Grid.toRows)
private def box12134_11_gram85_run0 : Option (Grid 12) := box12134_11_gram85_run0Rows.map Grid.ofRows
private theorem box12134_11_gram85_run0_eq : (box12134_11_gram83_right.bind (run row12134Orientation.signs 9 0x91a7a194917497839183817391a487a3a893)) = box12134_11_gram85_run0 := by decide +kernel

private theorem box12134_11_gram85_run : box12134_11_gram83_right.bind (run row12134Orientation.signs 9 0x91a7a194917497839183817391a487a3a893) = box12134_11_gram85_run0 :=
  box12134_11_gram85_run0_eq

def box12134_11_gram85 : Tree 12 := .close 9 0x91a7a194917497839183817391a487a3a893
private theorem box12134_11_gram85_checked : box12134_11_gram85.checkToFrom row12134Orientation.signs (fun _ => false) box12134_11_gram83_right = true :=
  Tree.checkToFrom_close_eq box12134_11_gram85_run (by decide +kernel)

def box12134_11_gram83 : Tree 12 := .split 3 0x978387a3a893 9 10 (139699185165478) box12134_11_gram84 box12134_11_gram85
private theorem box12134_11_gram83_checked : box12134_11_gram83.checkToFrom row12134Orientation.signs (fun _ => false) box12134_11_gram82_left = true :=
  Tree.checkToFrom_split_eq box12134_11_gram83_run box12134_11_gram83_left_eq box12134_11_gram83_right_eq box12134_11_gram84_checked box12134_11_gram85_checked

private def box12134_11_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_11_gram82_right.bind (run row12134Orientation.signs 17 0x304143b94398b3a7b79497818471b3948193917491a49783a183817343ba87a3a893))).map Grid.toRows)
private def box12134_11_gram86_run0 : Option (Grid 12) := box12134_11_gram86_run0Rows.map Grid.ofRows
private theorem box12134_11_gram86_run0_eq : (box12134_11_gram82_right.bind (run row12134Orientation.signs 17 0x304143b94398b3a7b79497818471b3948193917491a49783a183817343ba87a3a893)) = box12134_11_gram86_run0 := by decide +kernel

private theorem box12134_11_gram86_run : box12134_11_gram82_right.bind (run row12134Orientation.signs 17 0x304143b94398b3a7b79497818471b3948193917491a49783a183817343ba87a3a893) = box12134_11_gram86_run0 :=
  box12134_11_gram86_run0_eq

def box12134_11_gram86 : Tree 12 := .close 17 0x304143b94398b3a7b79497818471b3948193917491a49783a183817343ba87a3a893
private theorem box12134_11_gram86_checked : box12134_11_gram86.checkToFrom row12134Orientation.signs (fun _ => false) box12134_11_gram82_right = true :=
  Tree.checkToFrom_close_eq box12134_11_gram86_run (by decide +kernel)

def box12134_11_gram82 : Tree 12 := .split 0 0x0 3 10 (-94017899261327) box12134_11_gram83 box12134_11_gram86
private theorem box12134_11_gram82_checked : box12134_11_gram82.checkToFrom row12134Orientation.signs (fun _ => false) box12134_11_gram81_left = true :=
  Tree.checkToFrom_split_eq box12134_11_gram82_run box12134_11_gram82_left_eq box12134_11_gram82_right_eq box12134_11_gram83_checked box12134_11_gram86_checked

private def box12134_11_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_11_gram81_right.bind (run row12134Orientation.signs 1 0x8193))).map Grid.toRows)
private def box12134_11_gram87_run0 : Option (Grid 12) := box12134_11_gram87_run0Rows.map Grid.ofRows
private theorem box12134_11_gram87_run0_eq : (box12134_11_gram81_right.bind (run row12134Orientation.signs 1 0x8193)) = box12134_11_gram87_run0 := by decide +kernel

private theorem box12134_11_gram87_run : box12134_11_gram81_right.bind (run row12134Orientation.signs 1 0x8193) = box12134_11_gram87_run0 :=
  box12134_11_gram87_run0_eq

private def box12134_11_gram87_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_11_gram87_run0 0 0 3 10 (-94017899261327) false).map Grid.toRows)
private def box12134_11_gram87_left : Option (Grid 12) := box12134_11_gram87_leftRows.map Grid.ofRows
private theorem box12134_11_gram87_left_eq : splitChild? row12134Orientation.signs box12134_11_gram87_run0 0 0 3 10 (-94017899261327) false = box12134_11_gram87_left := by decide +kernel

private def box12134_11_gram87_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_11_gram87_run0 0 0 3 10 (-94017899261327) true).map Grid.toRows)
private def box12134_11_gram87_right : Option (Grid 12) := box12134_11_gram87_rightRows.map Grid.ofRows
private theorem box12134_11_gram87_right_eq : splitChild? row12134Orientation.signs box12134_11_gram87_run0 0 0 3 10 (-94017899261327) true = box12134_11_gram87_right := by decide +kernel

private def box12134_11_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_11_gram87_left.bind (run row12134Orientation.signs 10 0x90a3a093a0739031a19491837083817387a3a893))).map Grid.toRows)
private def box12134_11_gram88_run0 : Option (Grid 12) := box12134_11_gram88_run0Rows.map Grid.ofRows
private theorem box12134_11_gram88_run0_eq : (box12134_11_gram87_left.bind (run row12134Orientation.signs 10 0x90a3a093a0739031a19491837083817387a3a893)) = box12134_11_gram88_run0 := by decide +kernel

private theorem box12134_11_gram88_run : box12134_11_gram87_left.bind (run row12134Orientation.signs 10 0x90a3a093a0739031a19491837083817387a3a893) = box12134_11_gram88_run0 :=
  box12134_11_gram88_run0_eq

private def box12134_11_gram88_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_11_gram88_run0 0 0 9 10 (139699185165478) false).map Grid.toRows)
private def box12134_11_gram88_left : Option (Grid 12) := box12134_11_gram88_leftRows.map Grid.ofRows
private theorem box12134_11_gram88_left_eq : splitChild? row12134Orientation.signs box12134_11_gram88_run0 0 0 9 10 (139699185165478) false = box12134_11_gram88_left := by decide +kernel

private def box12134_11_gram88_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_11_gram88_run0 0 0 9 10 (139699185165478) true).map Grid.toRows)
private def box12134_11_gram88_right : Option (Grid 12) := box12134_11_gram88_rightRows.map Grid.ofRows
private theorem box12134_11_gram88_right_eq : splitChild? row12134Orientation.signs box12134_11_gram88_run0 0 0 9 10 (139699185165478) true = box12134_11_gram88_right := by decide +kernel

private def box12134_11_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_11_gram88_left.bind (run row12134Orientation.signs 6 0x43b9b3a7b7949783b4a943a9))).map Grid.toRows)
private def box12134_11_gram89_run0 : Option (Grid 12) := box12134_11_gram89_run0Rows.map Grid.ofRows
private theorem box12134_11_gram89_run0_eq : (box12134_11_gram88_left.bind (run row12134Orientation.signs 6 0x43b9b3a7b7949783b4a943a9)) = box12134_11_gram89_run0 := by decide +kernel

private theorem box12134_11_gram89_run : box12134_11_gram88_left.bind (run row12134Orientation.signs 6 0x43b9b3a7b7949783b4a943a9) = box12134_11_gram89_run0 :=
  box12134_11_gram89_run0_eq

def box12134_11_gram89 : Tree 12 := .close 6 0x43b9b3a7b7949783b4a943a9
private theorem box12134_11_gram89_checked : box12134_11_gram89.checkToFrom row12134Orientation.signs (fun _ => false) box12134_11_gram88_left = true :=
  Tree.checkToFrom_close_eq box12134_11_gram89_run (by decide +kernel)

private def box12134_11_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_11_gram88_right.bind (run row12134Orientation.signs 7 0xa83181a7a19487a3918381a0a890))).map Grid.toRows)
private def box12134_11_gram90_run0 : Option (Grid 12) := box12134_11_gram90_run0Rows.map Grid.ofRows
private theorem box12134_11_gram90_run0_eq : (box12134_11_gram88_right.bind (run row12134Orientation.signs 7 0xa83181a7a19487a3918381a0a890)) = box12134_11_gram90_run0 := by decide +kernel

private theorem box12134_11_gram90_run : box12134_11_gram88_right.bind (run row12134Orientation.signs 7 0xa83181a7a19487a3918381a0a890) = box12134_11_gram90_run0 :=
  box12134_11_gram90_run0_eq

def box12134_11_gram90 : Tree 12 := .close 7 0xa83181a7a19487a3918381a0a890
private theorem box12134_11_gram90_checked : box12134_11_gram90.checkToFrom row12134Orientation.signs (fun _ => false) box12134_11_gram88_right = true :=
  Tree.checkToFrom_close_eq box12134_11_gram90_run (by decide +kernel)

def box12134_11_gram88 : Tree 12 := .split 10 0x90a3a093a0739031a19491837083817387a3a893 9 10 (139699185165478) box12134_11_gram89 box12134_11_gram90
private theorem box12134_11_gram88_checked : box12134_11_gram88.checkToFrom row12134Orientation.signs (fun _ => false) box12134_11_gram87_left = true :=
  Tree.checkToFrom_split_eq box12134_11_gram88_run box12134_11_gram88_left_eq box12134_11_gram88_right_eq box12134_11_gram89_checked box12134_11_gram90_checked

private def box12134_11_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_11_gram87_right.bind (run row12134Orientation.signs 3 0x978387a3a893))).map Grid.toRows)
private def box12134_11_gram91_run0 : Option (Grid 12) := box12134_11_gram91_run0Rows.map Grid.ofRows
private theorem box12134_11_gram91_run0_eq : (box12134_11_gram87_right.bind (run row12134Orientation.signs 3 0x978387a3a893)) = box12134_11_gram91_run0 := by decide +kernel

private theorem box12134_11_gram91_run : box12134_11_gram87_right.bind (run row12134Orientation.signs 3 0x978387a3a893) = box12134_11_gram91_run0 :=
  box12134_11_gram91_run0_eq

private def box12134_11_gram91_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_11_gram91_run0 0 0 9 10 (139699185165478) false).map Grid.toRows)
private def box12134_11_gram91_left : Option (Grid 12) := box12134_11_gram91_leftRows.map Grid.ofRows
private theorem box12134_11_gram91_left_eq : splitChild? row12134Orientation.signs box12134_11_gram91_run0 0 0 9 10 (139699185165478) false = box12134_11_gram91_left := by decide +kernel

private def box12134_11_gram91_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_11_gram91_run0 0 0 9 10 (139699185165478) true).map Grid.toRows)
private def box12134_11_gram91_right : Option (Grid 12) := box12134_11_gram91_rightRows.map Grid.ofRows
private theorem box12134_11_gram91_right_eq : splitChild? row12134Orientation.signs box12134_11_gram91_run0 0 0 9 10 (139699185165478) true = box12134_11_gram91_right := by decide +kernel

private def box12134_11_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_11_gram91_left.bind (run row12134Orientation.signs 7 0x43b9b3a7b794b39497ba43bab4a9))).map Grid.toRows)
private def box12134_11_gram92_run0 : Option (Grid 12) := box12134_11_gram92_run0Rows.map Grid.ofRows
private theorem box12134_11_gram92_run0_eq : (box12134_11_gram91_left.bind (run row12134Orientation.signs 7 0x43b9b3a7b794b39497ba43bab4a9)) = box12134_11_gram92_run0 := by decide +kernel

private theorem box12134_11_gram92_run : box12134_11_gram91_left.bind (run row12134Orientation.signs 7 0x43b9b3a7b794b39497ba43bab4a9) = box12134_11_gram92_run0 :=
  box12134_11_gram92_run0_eq

def box12134_11_gram92 : Tree 12 := .close 7 0x43b9b3a7b794b39497ba43bab4a9
private theorem box12134_11_gram92_checked : box12134_11_gram92.checkToFrom row12134Orientation.signs (fun _ => false) box12134_11_gram91_left = true :=
  Tree.checkToFrom_close_eq box12134_11_gram92_run (by decide +kernel)

private def box12134_11_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_11_gram91_right.bind (run row12134Orientation.signs 15 0x319891a781a7a1947194917481939783a1839183817397ba91a487a3a893))).map Grid.toRows)
private def box12134_11_gram93_run0 : Option (Grid 12) := box12134_11_gram93_run0Rows.map Grid.ofRows
private theorem box12134_11_gram93_run0_eq : (box12134_11_gram91_right.bind (run row12134Orientation.signs 15 0x319891a781a7a1947194917481939783a1839183817397ba91a487a3a893)) = box12134_11_gram93_run0 := by decide +kernel

private theorem box12134_11_gram93_run : box12134_11_gram91_right.bind (run row12134Orientation.signs 15 0x319891a781a7a1947194917481939783a1839183817397ba91a487a3a893) = box12134_11_gram93_run0 :=
  box12134_11_gram93_run0_eq

def box12134_11_gram93 : Tree 12 := .close 15 0x319891a781a7a1947194917481939783a1839183817397ba91a487a3a893
private theorem box12134_11_gram93_checked : box12134_11_gram93.checkToFrom row12134Orientation.signs (fun _ => false) box12134_11_gram91_right = true :=
  Tree.checkToFrom_close_eq box12134_11_gram93_run (by decide +kernel)

def box12134_11_gram91 : Tree 12 := .split 3 0x978387a3a893 9 10 (139699185165478) box12134_11_gram92 box12134_11_gram93
private theorem box12134_11_gram91_checked : box12134_11_gram91.checkToFrom row12134Orientation.signs (fun _ => false) box12134_11_gram87_right = true :=
  Tree.checkToFrom_split_eq box12134_11_gram91_run box12134_11_gram91_left_eq box12134_11_gram91_right_eq box12134_11_gram92_checked box12134_11_gram93_checked

def box12134_11_gram87 : Tree 12 := .split 1 0x8193 3 10 (-94017899261327) box12134_11_gram88 box12134_11_gram91
private theorem box12134_11_gram87_checked : box12134_11_gram87.checkToFrom row12134Orientation.signs (fun _ => false) box12134_11_gram81_right = true :=
  Tree.checkToFrom_split_eq box12134_11_gram87_run box12134_11_gram87_left_eq box12134_11_gram87_right_eq box12134_11_gram88_checked box12134_11_gram91_checked

def box12134_11_gram81 : Tree 12 := .split 0 0x0 3 9 (94017899261326) box12134_11_gram82 box12134_11_gram87
private theorem box12134_11_gram81_checked : box12134_11_gram81.checkToFrom row12134Orientation.signs (fun _ => false) box12134_11_gram75_right = true :=
  Tree.checkToFrom_split_eq box12134_11_gram81_run box12134_11_gram81_left_eq box12134_11_gram81_right_eq box12134_11_gram82_checked box12134_11_gram87_checked

def box12134_11_gram75 : Tree 12 := .split 2 0x97bab4a9 3 9 (71177256309250) box12134_11_gram76 box12134_11_gram81
private theorem box12134_11_gram75_checked : box12134_11_gram75.checkToFrom row12134Orientation.signs (fun _ => false) box12134_11_gram74_left = true :=
  Tree.checkToFrom_split_eq box12134_11_gram75_run box12134_11_gram75_left_eq box12134_11_gram75_right_eq box12134_11_gram76_checked box12134_11_gram81_checked

private def box12134_11_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_11_gram74_right.bind (run row12134Orientation.signs 32 0x951095a890a850a85198a09881a75197a895a085a194917487a351839031958097ba95a853a891a8a18797a5a895b7658194917487a381739031958097ba75a995a897a5a895b765917487a39031958075a997a895a8a89591749031958097ba91a85098b76591748173903175a997a8917487a397ba97a8a895b76575b487a395ba54ba54b9b4a984a9a89595a491a4a194))).map Grid.toRows)
private def box12134_11_gram94_run0 : Option (Grid 12) := box12134_11_gram94_run0Rows.map Grid.ofRows
private theorem box12134_11_gram94_run0_eq : (box12134_11_gram74_right.bind (run row12134Orientation.signs 32 0x951095a890a850a85198a09881a75197a895a085a194917487a351839031958097ba95a853a891a8a18797a5a895b7658194917487a381739031958097ba75a995a897a5a895b765917487a39031958075a997a895a8a89591749031958097ba91a85098b76591748173903175a997a8917487a397ba97a8a895b76575b487a395ba54ba54b9b4a984a9a89595a491a4a194)) = box12134_11_gram94_run0 := by decide +kernel

private def box12134_11_gram94_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_11_gram94_run0.bind (run row12134Orientation.signs 32 0x951095a890a850a85198a09881a75197a895a085a194917487a351839031958097ba95a853a891a8a18797a5a895b7658194917487a381739031958097ba75a995a897a5a895b765917487a39031958075a9))).map Grid.toRows)
private def box12134_11_gram94_run32 : Option (Grid 12) := box12134_11_gram94_run32Rows.map Grid.ofRows
private theorem box12134_11_gram94_run32_eq : (box12134_11_gram94_run0.bind (run row12134Orientation.signs 32 0x951095a890a850a85198a09881a75197a895a085a194917487a351839031958097ba95a853a891a8a18797a5a895b7658194917487a381739031958097ba75a995a897a5a895b765917487a39031958075a9)) = box12134_11_gram94_run32 := by decide +kernel

private def box12134_11_gram94_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_11_gram94_run32.bind (run row12134Orientation.signs 9 0x951095a890a850a85198a09881a75197a895))).map Grid.toRows)
private def box12134_11_gram94_run64 : Option (Grid 12) := box12134_11_gram94_run64Rows.map Grid.ofRows
private theorem box12134_11_gram94_run64_eq : (box12134_11_gram94_run32.bind (run row12134Orientation.signs 9 0x951095a890a850a85198a09881a75197a895)) = box12134_11_gram94_run64 := by decide +kernel

private theorem box12134_11_gram94_run : box12134_11_gram74_right.bind (run row12134Orientation.signs 73 0x951095a890a850a85198a09881a75197a895a085a194917487a351839031958097ba95a853a891a8a18797a5a895b7658194917487a381739031958097ba75a995a897a5a895b765917487a39031958075a997a895a8a89591749031958097ba91a85098b76591748173903175a997a8917487a397ba97a8a895b76575b487a395ba54ba54b9b4a984a9a89595a491a4a194) = box12134_11_gram94_run64 :=
  run_from_eq row12134Orientation.signs 32 41 0x951095a890a850a85198a09881a75197a895a085a194917487a351839031958097ba95a853a891a8a18797a5a895b7658194917487a381739031958097ba75a995a897a5a895b765917487a39031958075a997a895a8a89591749031958097ba91a85098b76591748173903175a997a8917487a397ba97a8a895b76575b487a395ba54ba54b9b4a984a9a89595a491a4a194 box12134_11_gram94_run0_eq (run_from_eq row12134Orientation.signs 32 9 0x951095a890a850a85198a09881a75197a895a085a194917487a351839031958097ba95a853a891a8a18797a5a895b7658194917487a381739031958097ba75a995a897a5a895b765917487a39031958075a9 box12134_11_gram94_run32_eq (box12134_11_gram94_run64_eq))

def box12134_11_gram94 : Tree 12 := .close 73 0x951095a890a850a85198a09881a75197a895a085a194917487a351839031958097ba95a853a891a8a18797a5a895b7658194917487a381739031958097ba75a995a897a5a895b765917487a39031958075a997a895a8a89591749031958097ba91a85098b76591748173903175a997a8917487a397ba97a8a895b76575b487a395ba54ba54b9b4a984a9a89595a491a4a194
private theorem box12134_11_gram94_checked : box12134_11_gram94.checkToFrom row12134Orientation.signs (fun _ => false) box12134_11_gram74_right = true :=
  Tree.checkToFrom_close_eq box12134_11_gram94_run (by decide +kernel)

def box12134_11_gram74 : Tree 12 := .split 1 0xb3a7 9 10 (162539828117554) box12134_11_gram75 box12134_11_gram94
private theorem box12134_11_gram74_checked : box12134_11_gram74.checkToFrom row12134Orientation.signs (fun _ => false) box12134_11_gram73_left = true :=
  Tree.checkToFrom_split_eq box12134_11_gram74_run box12134_11_gram74_left_eq box12134_11_gram74_right_eq box12134_11_gram75_checked box12134_11_gram94_checked

private theorem box12134_11_gram95_run : box12134_11_gram73_right.bind (run row12134Orientation.signs 0 0x0) = box12134_11_gram73_right :=
  run_from_zero row12134Orientation.signs 0 box12134_11_gram73_right

private def box12134_11_gram95_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_11_gram73_right 0 0 9 10 (162539828117554) false).map Grid.toRows)
private def box12134_11_gram95_left : Option (Grid 12) := box12134_11_gram95_leftRows.map Grid.ofRows
private theorem box12134_11_gram95_left_eq : splitChild? row12134Orientation.signs box12134_11_gram73_right 0 0 9 10 (162539828117554) false = box12134_11_gram95_left := by decide +kernel

private def box12134_11_gram95_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_11_gram73_right 0 0 9 10 (162539828117554) true).map Grid.toRows)
private def box12134_11_gram95_right : Option (Grid 12) := box12134_11_gram95_rightRows.map Grid.ofRows
private theorem box12134_11_gram95_right_eq : splitChild? row12134Orientation.signs box12134_11_gram73_right 0 0 9 10 (162539828117554) true = box12134_11_gram95_right := by decide +kernel

private def box12134_11_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_11_gram95_left.bind (run row12134Orientation.signs 1 0xb4a9))).map Grid.toRows)
private def box12134_11_gram96_run0 : Option (Grid 12) := box12134_11_gram96_run0Rows.map Grid.ofRows
private theorem box12134_11_gram96_run0_eq : (box12134_11_gram95_left.bind (run row12134Orientation.signs 1 0xb4a9)) = box12134_11_gram96_run0 := by decide +kernel

private theorem box12134_11_gram96_run : box12134_11_gram95_left.bind (run row12134Orientation.signs 1 0xb4a9) = box12134_11_gram96_run0 :=
  box12134_11_gram96_run0_eq

private def box12134_11_gram96_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_11_gram96_run0 0 0 3 9 (71177256309250) false).map Grid.toRows)
private def box12134_11_gram96_left : Option (Grid 12) := box12134_11_gram96_leftRows.map Grid.ofRows
private theorem box12134_11_gram96_left_eq : splitChild? row12134Orientation.signs box12134_11_gram96_run0 0 0 3 9 (71177256309250) false = box12134_11_gram96_left := by decide +kernel

private def box12134_11_gram96_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_11_gram96_run0 0 0 3 9 (71177256309250) true).map Grid.toRows)
private def box12134_11_gram96_right : Option (Grid 12) := box12134_11_gram96_rightRows.map Grid.ofRows
private theorem box12134_11_gram96_right_eq : splitChild? row12134Orientation.signs box12134_11_gram96_run0 0 0 3 9 (71177256309250) true = box12134_11_gram96_right := by decide +kernel

private def box12134_11_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_11_gram96_left.bind (run row12134Orientation.signs 7 0x4031431040314310403143a95398))).map Grid.toRows)
private def box12134_11_gram97_run0 : Option (Grid 12) := box12134_11_gram97_run0Rows.map Grid.ofRows
private theorem box12134_11_gram97_run0_eq : (box12134_11_gram96_left.bind (run row12134Orientation.signs 7 0x4031431040314310403143a95398)) = box12134_11_gram97_run0 := by decide +kernel

private theorem box12134_11_gram97_run : box12134_11_gram96_left.bind (run row12134Orientation.signs 7 0x4031431040314310403143a95398) = box12134_11_gram97_run0 :=
  box12134_11_gram97_run0_eq

private def box12134_11_gram97_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_11_gram97_run0 0 0 3 10 (-48336613357175) false).map Grid.toRows)
private def box12134_11_gram97_left : Option (Grid 12) := box12134_11_gram97_leftRows.map Grid.ofRows
private theorem box12134_11_gram97_left_eq : splitChild? row12134Orientation.signs box12134_11_gram97_run0 0 0 3 10 (-48336613357175) false = box12134_11_gram97_left := by decide +kernel

private def box12134_11_gram97_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_11_gram97_run0 0 0 3 10 (-48336613357175) true).map Grid.toRows)
private def box12134_11_gram97_right : Option (Grid 12) := box12134_11_gram97_rightRows.map Grid.ofRows
private theorem box12134_11_gram97_right_eq : splitChild? row12134Orientation.signs box12134_11_gram97_run0 0 0 3 10 (-48336613357175) true = box12134_11_gram97_right := by decide +kernel

private def box12134_11_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_11_gram97_left.bind (run row12134Orientation.signs 7 0xa9b393bab3a7b765b39475a34310))).map Grid.toRows)
private def box12134_11_gram98_run0 : Option (Grid 12) := box12134_11_gram98_run0Rows.map Grid.ofRows
private theorem box12134_11_gram98_run0_eq : (box12134_11_gram97_left.bind (run row12134Orientation.signs 7 0xa9b393bab3a7b765b39475a34310)) = box12134_11_gram98_run0 := by decide +kernel

private theorem box12134_11_gram98_run : box12134_11_gram97_left.bind (run row12134Orientation.signs 7 0xa9b393bab3a7b765b39475a34310) = box12134_11_gram98_run0 :=
  box12134_11_gram98_run0_eq

def box12134_11_gram98 : Tree 12 := .close 7 0xa9b393bab3a7b765b39475a34310
private theorem box12134_11_gram98_checked : box12134_11_gram98.checkToFrom row12134Orientation.signs (fun _ => false) box12134_11_gram97_left = true :=
  Tree.checkToFrom_close_eq box12134_11_gram98_run (by decide +kernel)

private def box12134_11_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_11_gram97_right.bind (run row12134Orientation.signs 11 0x304143bab4a9a9b3b3a993a8b3a7b394a893a9834310))).map Grid.toRows)
private def box12134_11_gram99_run0 : Option (Grid 12) := box12134_11_gram99_run0Rows.map Grid.ofRows
private theorem box12134_11_gram99_run0_eq : (box12134_11_gram97_right.bind (run row12134Orientation.signs 11 0x304143bab4a9a9b3b3a993a8b3a7b394a893a9834310)) = box12134_11_gram99_run0 := by decide +kernel

private theorem box12134_11_gram99_run : box12134_11_gram97_right.bind (run row12134Orientation.signs 11 0x304143bab4a9a9b3b3a993a8b3a7b394a893a9834310) = box12134_11_gram99_run0 :=
  box12134_11_gram99_run0_eq

def box12134_11_gram99 : Tree 12 := .close 11 0x304143bab4a9a9b3b3a993a8b3a7b394a893a9834310
private theorem box12134_11_gram99_checked : box12134_11_gram99.checkToFrom row12134Orientation.signs (fun _ => false) box12134_11_gram97_right = true :=
  Tree.checkToFrom_close_eq box12134_11_gram99_run (by decide +kernel)

def box12134_11_gram97 : Tree 12 := .split 7 0x4031431040314310403143a95398 3 10 (-48336613357175) box12134_11_gram98 box12134_11_gram99
private theorem box12134_11_gram97_checked : box12134_11_gram97.checkToFrom row12134Orientation.signs (fun _ => false) box12134_11_gram96_left = true :=
  Tree.checkToFrom_split_eq box12134_11_gram97_run box12134_11_gram97_left_eq box12134_11_gram97_right_eq box12134_11_gram98_checked box12134_11_gram99_checked

private def box12134_11_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_11_gram96_right.bind (run row12134Orientation.signs 2 0x403143a9))).map Grid.toRows)
private def box12134_11_gram100_run0 : Option (Grid 12) := box12134_11_gram100_run0Rows.map Grid.ofRows
private theorem box12134_11_gram100_run0_eq : (box12134_11_gram96_right.bind (run row12134Orientation.signs 2 0x403143a9)) = box12134_11_gram100_run0 := by decide +kernel

private theorem box12134_11_gram100_run : box12134_11_gram96_right.bind (run row12134Orientation.signs 2 0x403143a9) = box12134_11_gram100_run0 :=
  box12134_11_gram100_run0_eq

private def box12134_11_gram100_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_11_gram100_run0 0 0 3 10 (-48336613357175) false).map Grid.toRows)
private def box12134_11_gram100_left : Option (Grid 12) := box12134_11_gram100_leftRows.map Grid.ofRows
private theorem box12134_11_gram100_left_eq : splitChild? row12134Orientation.signs box12134_11_gram100_run0 0 0 3 10 (-48336613357175) false = box12134_11_gram100_left := by decide +kernel

private def box12134_11_gram100_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_11_gram100_run0 0 0 3 10 (-48336613357175) true).map Grid.toRows)
private def box12134_11_gram100_right : Option (Grid 12) := box12134_11_gram100_rightRows.map Grid.ofRows
private theorem box12134_11_gram100_right_eq : splitChild? row12134Orientation.signs box12134_11_gram100_run0 0 0 3 10 (-48336613357175) true = box12134_11_gram100_right := by decide +kernel

private def box12134_11_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_11_gram100_left.bind (run row12134Orientation.signs 3 0x431040314310))).map Grid.toRows)
private def box12134_11_gram101_run0 : Option (Grid 12) := box12134_11_gram101_run0Rows.map Grid.ofRows
private theorem box12134_11_gram101_run0_eq : (box12134_11_gram100_left.bind (run row12134Orientation.signs 3 0x431040314310)) = box12134_11_gram101_run0 := by decide +kernel

private theorem box12134_11_gram101_run : box12134_11_gram100_left.bind (run row12134Orientation.signs 3 0x431040314310) = box12134_11_gram101_run0 :=
  box12134_11_gram101_run0_eq

private def box12134_11_gram101_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_11_gram101_run0 0 0 3 9 (94017899261326) false).map Grid.toRows)
private def box12134_11_gram101_left : Option (Grid 12) := box12134_11_gram101_leftRows.map Grid.ofRows
private theorem box12134_11_gram101_left_eq : splitChild? row12134Orientation.signs box12134_11_gram101_run0 0 0 3 9 (94017899261326) false = box12134_11_gram101_left := by decide +kernel

private def box12134_11_gram101_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_11_gram101_run0 0 0 3 9 (94017899261326) true).map Grid.toRows)
private def box12134_11_gram101_right : Option (Grid 12) := box12134_11_gram101_rightRows.map Grid.ofRows
private theorem box12134_11_gram101_right_eq : splitChild? row12134Orientation.signs box12134_11_gram101_run0 0 0 3 9 (94017899261326) true = box12134_11_gram101_right := by decide +kernel

private def box12134_11_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_11_gram101_left.bind (run row12134Orientation.signs 5 0xa3b9b3a9b3a7b39443a9))).map Grid.toRows)
private def box12134_11_gram102_run0 : Option (Grid 12) := box12134_11_gram102_run0Rows.map Grid.ofRows
private theorem box12134_11_gram102_run0_eq : (box12134_11_gram101_left.bind (run row12134Orientation.signs 5 0xa3b9b3a9b3a7b39443a9)) = box12134_11_gram102_run0 := by decide +kernel

private theorem box12134_11_gram102_run : box12134_11_gram101_left.bind (run row12134Orientation.signs 5 0xa3b9b3a9b3a7b39443a9) = box12134_11_gram102_run0 :=
  box12134_11_gram102_run0_eq

def box12134_11_gram102 : Tree 12 := .close 5 0xa3b9b3a9b3a7b39443a9
private theorem box12134_11_gram102_checked : box12134_11_gram102.checkToFrom row12134Orientation.signs (fun _ => false) box12134_11_gram101_left = true :=
  Tree.checkToFrom_close_eq box12134_11_gram102_run (by decide +kernel)

private def box12134_11_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_11_gram101_right.bind (run row12134Orientation.signs 32 0xa3b9b3a9b3a7b794a3949783a9408740431097ba708487a390a380a3a8938493a07340318490431043bab3a9b3a7b76590a4a394a094708475a390a38493a073403184904310539890a47084a093a07340319580431043bab3a9b3a7b76590a4b394708475a38493a073a043403143107083403143a953a887a3a893))).map Grid.toRows)
private def box12134_11_gram103_run0 : Option (Grid 12) := box12134_11_gram103_run0Rows.map Grid.ofRows
private theorem box12134_11_gram103_run0_eq : (box12134_11_gram101_right.bind (run row12134Orientation.signs 32 0xa3b9b3a9b3a7b794a3949783a9408740431097ba708487a390a380a3a8938493a07340318490431043bab3a9b3a7b76590a4a394a094708475a390a38493a073403184904310539890a47084a093a07340319580431043bab3a9b3a7b76590a4b394708475a38493a073a043403143107083403143a953a887a3a893)) = box12134_11_gram103_run0 := by decide +kernel

private def box12134_11_gram103_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_11_gram103_run0.bind (run row12134Orientation.signs 30 0xa3b9b3a9b3a7b794a3949783a9408740431097ba708487a390a380a3a8938493a07340318490431043bab3a9b3a7b76590a4a394a094708475a390a3))).map Grid.toRows)
private def box12134_11_gram103_run32 : Option (Grid 12) := box12134_11_gram103_run32Rows.map Grid.ofRows
private theorem box12134_11_gram103_run32_eq : (box12134_11_gram103_run0.bind (run row12134Orientation.signs 30 0xa3b9b3a9b3a7b794a3949783a9408740431097ba708487a390a380a3a8938493a07340318490431043bab3a9b3a7b76590a4a394a094708475a390a3)) = box12134_11_gram103_run32 := by decide +kernel

private theorem box12134_11_gram103_run : box12134_11_gram101_right.bind (run row12134Orientation.signs 62 0xa3b9b3a9b3a7b794a3949783a9408740431097ba708487a390a380a3a8938493a07340318490431043bab3a9b3a7b76590a4a394a094708475a390a38493a073403184904310539890a47084a093a07340319580431043bab3a9b3a7b76590a4b394708475a38493a073a043403143107083403143a953a887a3a893) = box12134_11_gram103_run32 :=
  run_from_eq row12134Orientation.signs 32 30 0xa3b9b3a9b3a7b794a3949783a9408740431097ba708487a390a380a3a8938493a07340318490431043bab3a9b3a7b76590a4a394a094708475a390a38493a073403184904310539890a47084a093a07340319580431043bab3a9b3a7b76590a4b394708475a38493a073a043403143107083403143a953a887a3a893 box12134_11_gram103_run0_eq (box12134_11_gram103_run32_eq)

def box12134_11_gram103 : Tree 12 := .close 62 0xa3b9b3a9b3a7b794a3949783a9408740431097ba708487a390a380a3a8938493a07340318490431043bab3a9b3a7b76590a4a394a094708475a390a38493a073403184904310539890a47084a093a07340319580431043bab3a9b3a7b76590a4b394708475a38493a073a043403143107083403143a953a887a3a893
private theorem box12134_11_gram103_checked : box12134_11_gram103.checkToFrom row12134Orientation.signs (fun _ => false) box12134_11_gram101_right = true :=
  Tree.checkToFrom_close_eq box12134_11_gram103_run (by decide +kernel)

def box12134_11_gram101 : Tree 12 := .split 3 0x431040314310 3 9 (94017899261326) box12134_11_gram102 box12134_11_gram103
private theorem box12134_11_gram101_checked : box12134_11_gram101.checkToFrom row12134Orientation.signs (fun _ => false) box12134_11_gram100_left = true :=
  Tree.checkToFrom_split_eq box12134_11_gram101_run box12134_11_gram101_left_eq box12134_11_gram101_right_eq box12134_11_gram102_checked box12134_11_gram103_checked

private def box12134_11_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_11_gram100_right.bind (run row12134Orientation.signs 17 0xa394431093ba43bab3a9b3a7b394a39440314310b76575a34031431043a940314310))).map Grid.toRows)
private def box12134_11_gram104_run0 : Option (Grid 12) := box12134_11_gram104_run0Rows.map Grid.ofRows
private theorem box12134_11_gram104_run0_eq : (box12134_11_gram100_right.bind (run row12134Orientation.signs 17 0xa394431093ba43bab3a9b3a7b394a39440314310b76575a34031431043a940314310)) = box12134_11_gram104_run0 := by decide +kernel

private theorem box12134_11_gram104_run : box12134_11_gram100_right.bind (run row12134Orientation.signs 17 0xa394431093ba43bab3a9b3a7b394a39440314310b76575a34031431043a940314310) = box12134_11_gram104_run0 :=
  box12134_11_gram104_run0_eq

def box12134_11_gram104 : Tree 12 := .close 17 0xa394431093ba43bab3a9b3a7b394a39440314310b76575a34031431043a940314310
private theorem box12134_11_gram104_checked : box12134_11_gram104.checkToFrom row12134Orientation.signs (fun _ => false) box12134_11_gram100_right = true :=
  Tree.checkToFrom_close_eq box12134_11_gram104_run (by decide +kernel)

def box12134_11_gram100 : Tree 12 := .split 2 0x403143a9 3 10 (-48336613357175) box12134_11_gram101 box12134_11_gram104
private theorem box12134_11_gram100_checked : box12134_11_gram100.checkToFrom row12134Orientation.signs (fun _ => false) box12134_11_gram96_right = true :=
  Tree.checkToFrom_split_eq box12134_11_gram100_run box12134_11_gram100_left_eq box12134_11_gram100_right_eq box12134_11_gram101_checked box12134_11_gram104_checked

def box12134_11_gram96 : Tree 12 := .split 1 0xb4a9 3 9 (71177256309250) box12134_11_gram97 box12134_11_gram100
private theorem box12134_11_gram96_checked : box12134_11_gram96.checkToFrom row12134Orientation.signs (fun _ => false) box12134_11_gram95_left = true :=
  Tree.checkToFrom_split_eq box12134_11_gram96_run box12134_11_gram96_left_eq box12134_11_gram96_right_eq box12134_11_gram97_checked box12134_11_gram100_checked

private def box12134_11_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_11_gram95_right.bind (run row12134Orientation.signs 17 0xa09595809031917497ba93a897a5a895b76575a395ba53a8539895a491a4a894a194))).map Grid.toRows)
private def box12134_11_gram105_run0 : Option (Grid 12) := box12134_11_gram105_run0Rows.map Grid.ofRows
private theorem box12134_11_gram105_run0_eq : (box12134_11_gram95_right.bind (run row12134Orientation.signs 17 0xa09595809031917497ba93a897a5a895b76575a395ba53a8539895a491a4a894a194)) = box12134_11_gram105_run0 := by decide +kernel

private theorem box12134_11_gram105_run : box12134_11_gram95_right.bind (run row12134Orientation.signs 17 0xa09595809031917497ba93a897a5a895b76575a395ba53a8539895a491a4a894a194) = box12134_11_gram105_run0 :=
  box12134_11_gram105_run0_eq

def box12134_11_gram105 : Tree 12 := .close 17 0xa09595809031917497ba93a897a5a895b76575a395ba53a8539895a491a4a894a194
private theorem box12134_11_gram105_checked : box12134_11_gram105.checkToFrom row12134Orientation.signs (fun _ => false) box12134_11_gram95_right = true :=
  Tree.checkToFrom_close_eq box12134_11_gram105_run (by decide +kernel)

def box12134_11_gram95 : Tree 12 := .split 0 0x0 9 10 (162539828117554) box12134_11_gram96 box12134_11_gram105
private theorem box12134_11_gram95_checked : box12134_11_gram95.checkToFrom row12134Orientation.signs (fun _ => false) box12134_11_gram73_right = true :=
  Tree.checkToFrom_split_eq box12134_11_gram95_run box12134_11_gram95_left_eq box12134_11_gram95_right_eq box12134_11_gram96_checked box12134_11_gram105_checked

def box12134_11_gram73 : Tree 12 := .split 3 0x539895ba91a4 3 10 (-71177256309251) box12134_11_gram74 box12134_11_gram95
private theorem box12134_11_gram73_checked : box12134_11_gram73.checkToFrom row12134Orientation.signs (fun _ => false) box12134_11_gram35_right = true :=
  Tree.checkToFrom_split_eq box12134_11_gram73_run box12134_11_gram73_left_eq box12134_11_gram73_right_eq box12134_11_gram74_checked box12134_11_gram95_checked

def box12134_11_gram35 : Tree 12 := .split 0 0x0 9 10 (116858542213402) box12134_11_gram36 box12134_11_gram73
theorem box12134_11_gram35_checked : box12134_11_gram35.checkToFrom row12134Orientation.signs (fun _ => false) box12134_11_gram1_right = true :=
  Tree.checkToFrom_split_eq box12134_11_gram35_run box12134_11_gram35_left_eq box12134_11_gram35_right_eq box12134_11_gram36_checked box12134_11_gram73_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
