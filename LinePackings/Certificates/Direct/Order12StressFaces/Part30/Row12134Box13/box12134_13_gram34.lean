module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12134Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12134Box13.Bounds

/-! # Gram checks for row 12134 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12134_13_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_13_gram33_left.bind (run row12134Orientation.signs 2 0xb4a997a4))).map Grid.toRows)
private def box12134_13_gram34_run0 : Option (Grid 12) := box12134_13_gram34_run0Rows.map Grid.ofRows
private theorem box12134_13_gram34_run0_eq : (box12134_13_gram33_left.bind (run row12134Orientation.signs 2 0xb4a997a4)) = box12134_13_gram34_run0 := by decide +kernel

private theorem box12134_13_gram34_run : box12134_13_gram33_left.bind (run row12134Orientation.signs 2 0xb4a997a4) = box12134_13_gram34_run0 :=
  box12134_13_gram34_run0_eq

private def box12134_13_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_13_gram34_run0 0 0 3 10 (-73001715535640) false).map Grid.toRows)
private def box12134_13_gram34_left : Option (Grid 12) := box12134_13_gram34_leftRows.map Grid.ofRows
private theorem box12134_13_gram34_left_eq : splitChild? row12134Orientation.signs box12134_13_gram34_run0 0 0 3 10 (-73001715535640) false = box12134_13_gram34_left := by decide +kernel

private def box12134_13_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_13_gram34_run0 0 0 3 10 (-73001715535640) true).map Grid.toRows)
private def box12134_13_gram34_right : Option (Grid 12) := box12134_13_gram34_rightRows.map Grid.ofRows
private theorem box12134_13_gram34_right_eq : splitChild? row12134Orientation.signs box12134_13_gram34_run0 0 0 3 10 (-73001715535640) true = box12134_13_gram34_right := by decide +kernel

private def box12134_13_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_13_gram34_left.bind (run row12134Orientation.signs 1 0xb3a7))).map Grid.toRows)
private def box12134_13_gram35_run0 : Option (Grid 12) := box12134_13_gram35_run0Rows.map Grid.ofRows
private theorem box12134_13_gram35_run0_eq : (box12134_13_gram34_left.bind (run row12134Orientation.signs 1 0xb3a7)) = box12134_13_gram35_run0 := by decide +kernel

private theorem box12134_13_gram35_run : box12134_13_gram34_left.bind (run row12134Orientation.signs 1 0xb3a7) = box12134_13_gram35_run0 :=
  box12134_13_gram35_run0_eq

private def box12134_13_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_13_gram35_run0 0 0 3 9 (73001715535639) false).map Grid.toRows)
private def box12134_13_gram35_left : Option (Grid 12) := box12134_13_gram35_leftRows.map Grid.ofRows
private theorem box12134_13_gram35_left_eq : splitChild? row12134Orientation.signs box12134_13_gram35_run0 0 0 3 9 (73001715535639) false = box12134_13_gram35_left := by decide +kernel

private def box12134_13_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_13_gram35_run0 0 0 3 9 (73001715535639) true).map Grid.toRows)
private def box12134_13_gram35_right : Option (Grid 12) := box12134_13_gram35_rightRows.map Grid.ofRows
private theorem box12134_13_gram35_right_eq : splitChild? row12134Orientation.signs box12134_13_gram35_run0 0 0 3 9 (73001715535639) true = box12134_13_gram35_right := by decide +kernel

private def box12134_13_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_13_gram35_left.bind (run row12134Orientation.signs 2 0x43b9b398))).map Grid.toRows)
private def box12134_13_gram36_run0 : Option (Grid 12) := box12134_13_gram36_run0Rows.map Grid.ofRows
private theorem box12134_13_gram36_run0_eq : (box12134_13_gram35_left.bind (run row12134Orientation.signs 2 0x43b9b398)) = box12134_13_gram36_run0 := by decide +kernel

private theorem box12134_13_gram36_run : box12134_13_gram35_left.bind (run row12134Orientation.signs 2 0x43b9b398) = box12134_13_gram36_run0 :=
  box12134_13_gram36_run0_eq

private def box12134_13_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_13_gram36_run0 0 0 9 10 (73001715535639) false).map Grid.toRows)
private def box12134_13_gram36_left : Option (Grid 12) := box12134_13_gram36_leftRows.map Grid.ofRows
private theorem box12134_13_gram36_left_eq : splitChild? row12134Orientation.signs box12134_13_gram36_run0 0 0 9 10 (73001715535639) false = box12134_13_gram36_left := by decide +kernel

private def box12134_13_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_13_gram36_run0 0 0 9 10 (73001715535639) true).map Grid.toRows)
private def box12134_13_gram36_right : Option (Grid 12) := box12134_13_gram36_rightRows.map Grid.ofRows
private theorem box12134_13_gram36_right_eq : splitChild? row12134Orientation.signs box12134_13_gram36_run0 0 0 9 10 (73001715535639) true = box12134_13_gram36_right := by decide +kernel

private def box12134_13_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_13_gram36_left.bind (run row12134Orientation.signs 23 0xa7939783874093ba84b9a3b9b3a7a9b4b894b79497a387a3a8938493403184b9a3b9b4a9a9b4b394b4a943a997a4))).map Grid.toRows)
private def box12134_13_gram37_run0 : Option (Grid 12) := box12134_13_gram37_run0Rows.map Grid.ofRows
private theorem box12134_13_gram37_run0_eq : (box12134_13_gram36_left.bind (run row12134Orientation.signs 23 0xa7939783874093ba84b9a3b9b3a7a9b4b894b79497a387a3a8938493403184b9a3b9b4a9a9b4b394b4a943a997a4)) = box12134_13_gram37_run0 := by decide +kernel

private theorem box12134_13_gram37_run : box12134_13_gram36_left.bind (run row12134Orientation.signs 23 0xa7939783874093ba84b9a3b9b3a7a9b4b894b79497a387a3a8938493403184b9a3b9b4a9a9b4b394b4a943a997a4) = box12134_13_gram37_run0 :=
  box12134_13_gram37_run0_eq

def box12134_13_gram37 : Tree 12 := .close 23 0xa7939783874093ba84b9a3b9b3a7a9b4b894b79497a387a3a8938493403184b9a3b9b4a9a9b4b394b4a943a997a4
private theorem box12134_13_gram37_checked : box12134_13_gram37.checkToFrom row12134Orientation.signs (fun _ => false) box12134_13_gram36_left = true :=
  Tree.checkToFrom_close_eq box12134_13_gram37_run (by decide +kernel)

private def box12134_13_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_13_gram36_right.bind (run row12134Orientation.signs 6 0x431040314310403143104031))).map Grid.toRows)
private def box12134_13_gram38_run0 : Option (Grid 12) := box12134_13_gram38_run0Rows.map Grid.ofRows
private theorem box12134_13_gram38_run0_eq : (box12134_13_gram36_right.bind (run row12134Orientation.signs 6 0x431040314310403143104031)) = box12134_13_gram38_run0 := by decide +kernel

private theorem box12134_13_gram38_run : box12134_13_gram36_right.bind (run row12134Orientation.signs 6 0x431040314310403143104031) = box12134_13_gram38_run0 :=
  box12134_13_gram38_run0_eq

private def box12134_13_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_13_gram38_run0 0 0 3 9 (50342003818983) false).map Grid.toRows)
private def box12134_13_gram38_left : Option (Grid 12) := box12134_13_gram38_leftRows.map Grid.ofRows
private theorem box12134_13_gram38_left_eq : splitChild? row12134Orientation.signs box12134_13_gram38_run0 0 0 3 9 (50342003818983) false = box12134_13_gram38_left := by decide +kernel

private def box12134_13_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_13_gram38_run0 0 0 3 9 (50342003818983) true).map Grid.toRows)
private def box12134_13_gram38_right : Option (Grid 12) := box12134_13_gram38_rightRows.map Grid.ofRows
private theorem box12134_13_gram38_right_eq : splitChild? row12134Orientation.signs box12134_13_gram38_run0 0 0 3 9 (50342003818983) true = box12134_13_gram38_right := by decide +kernel

private def box12134_13_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_13_gram38_left.bind (run row12134Orientation.signs 3 0xa3b9b3a9b394))).map Grid.toRows)
private def box12134_13_gram39_run0 : Option (Grid 12) := box12134_13_gram39_run0Rows.map Grid.ofRows
private theorem box12134_13_gram39_run0_eq : (box12134_13_gram38_left.bind (run row12134Orientation.signs 3 0xa3b9b3a9b394)) = box12134_13_gram39_run0 := by decide +kernel

private theorem box12134_13_gram39_run : box12134_13_gram38_left.bind (run row12134Orientation.signs 3 0xa3b9b3a9b394) = box12134_13_gram39_run0 :=
  box12134_13_gram39_run0_eq

def box12134_13_gram39 : Tree 12 := .close 3 0xa3b9b3a9b394
private theorem box12134_13_gram39_checked : box12134_13_gram39.checkToFrom row12134Orientation.signs (fun _ => false) box12134_13_gram38_left = true :=
  Tree.checkToFrom_close_eq box12134_13_gram39_run (by decide +kernel)

private def box12134_13_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_13_gram38_right.bind (run row12134Orientation.signs 11 0xb3a9b3a7b794a9b3b4939783a3b9b3a9b39487a3a893))).map Grid.toRows)
private def box12134_13_gram40_run0 : Option (Grid 12) := box12134_13_gram40_run0Rows.map Grid.ofRows
private theorem box12134_13_gram40_run0_eq : (box12134_13_gram38_right.bind (run row12134Orientation.signs 11 0xb3a9b3a7b794a9b3b4939783a3b9b3a9b39487a3a893)) = box12134_13_gram40_run0 := by decide +kernel

private theorem box12134_13_gram40_run : box12134_13_gram38_right.bind (run row12134Orientation.signs 11 0xb3a9b3a7b794a9b3b4939783a3b9b3a9b39487a3a893) = box12134_13_gram40_run0 :=
  box12134_13_gram40_run0_eq

def box12134_13_gram40 : Tree 12 := .close 11 0xb3a9b3a7b794a9b3b4939783a3b9b3a9b39487a3a893
private theorem box12134_13_gram40_checked : box12134_13_gram40.checkToFrom row12134Orientation.signs (fun _ => false) box12134_13_gram38_right = true :=
  Tree.checkToFrom_close_eq box12134_13_gram40_run (by decide +kernel)

def box12134_13_gram38 : Tree 12 := .split 6 0x431040314310403143104031 3 9 (50342003818983) box12134_13_gram39 box12134_13_gram40
private theorem box12134_13_gram38_checked : box12134_13_gram38.checkToFrom row12134Orientation.signs (fun _ => false) box12134_13_gram36_right = true :=
  Tree.checkToFrom_split_eq box12134_13_gram38_run box12134_13_gram38_left_eq box12134_13_gram38_right_eq box12134_13_gram39_checked box12134_13_gram40_checked

def box12134_13_gram36 : Tree 12 := .split 2 0x43b9b398 9 10 (73001715535639) box12134_13_gram37 box12134_13_gram38
private theorem box12134_13_gram36_checked : box12134_13_gram36.checkToFrom row12134Orientation.signs (fun _ => false) box12134_13_gram35_left = true :=
  Tree.checkToFrom_split_eq box12134_13_gram36_run box12134_13_gram36_left_eq box12134_13_gram36_right_eq box12134_13_gram37_checked box12134_13_gram38_checked

private theorem box12134_13_gram41_run : box12134_13_gram35_right.bind (run row12134Orientation.signs 0 0x0) = box12134_13_gram35_right :=
  run_from_zero row12134Orientation.signs 0 box12134_13_gram35_right

private def box12134_13_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_13_gram35_right 0 0 9 10 (73001715535639) false).map Grid.toRows)
private def box12134_13_gram41_left : Option (Grid 12) := box12134_13_gram41_leftRows.map Grid.ofRows
private theorem box12134_13_gram41_left_eq : splitChild? row12134Orientation.signs box12134_13_gram35_right 0 0 9 10 (73001715535639) false = box12134_13_gram41_left := by decide +kernel

private def box12134_13_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_13_gram35_right 0 0 9 10 (73001715535639) true).map Grid.toRows)
private def box12134_13_gram41_right : Option (Grid 12) := box12134_13_gram41_rightRows.map Grid.ofRows
private theorem box12134_13_gram41_right_eq : splitChild? row12134Orientation.signs box12134_13_gram35_right 0 0 9 10 (73001715535639) true = box12134_13_gram41_right := by decide +kernel

private def box12134_13_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_13_gram41_left.bind (run row12134Orientation.signs 11 0xb4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9))).map Grid.toRows)
private def box12134_13_gram42_run0 : Option (Grid 12) := box12134_13_gram42_run0Rows.map Grid.ofRows
private theorem box12134_13_gram42_run0_eq : (box12134_13_gram41_left.bind (run row12134Orientation.signs 11 0xb4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9)) = box12134_13_gram42_run0 := by decide +kernel

private theorem box12134_13_gram42_run : box12134_13_gram41_left.bind (run row12134Orientation.signs 11 0xb4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9) = box12134_13_gram42_run0 :=
  box12134_13_gram42_run0_eq

def box12134_13_gram42 : Tree 12 := .close 11 0xb4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9
private theorem box12134_13_gram42_checked : box12134_13_gram42.checkToFrom row12134Orientation.signs (fun _ => false) box12134_13_gram41_left = true :=
  Tree.checkToFrom_close_eq box12134_13_gram42_run (by decide +kernel)

private def box12134_13_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_13_gram41_right.bind (run row12134Orientation.signs 1 0xb4a9))).map Grid.toRows)
private def box12134_13_gram43_run0 : Option (Grid 12) := box12134_13_gram43_run0Rows.map Grid.ofRows
private theorem box12134_13_gram43_run0_eq : (box12134_13_gram41_right.bind (run row12134Orientation.signs 1 0xb4a9)) = box12134_13_gram43_run0 := by decide +kernel

private theorem box12134_13_gram43_run : box12134_13_gram41_right.bind (run row12134Orientation.signs 1 0xb4a9) = box12134_13_gram43_run0 :=
  box12134_13_gram43_run0_eq

private def box12134_13_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_13_gram43_run0 0 0 3 9 (95661427252294) false).map Grid.toRows)
private def box12134_13_gram43_left : Option (Grid 12) := box12134_13_gram43_leftRows.map Grid.ofRows
private theorem box12134_13_gram43_left_eq : splitChild? row12134Orientation.signs box12134_13_gram43_run0 0 0 3 9 (95661427252294) false = box12134_13_gram43_left := by decide +kernel

private def box12134_13_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_13_gram43_run0 0 0 3 9 (95661427252294) true).map Grid.toRows)
private def box12134_13_gram43_right : Option (Grid 12) := box12134_13_gram43_rightRows.map Grid.ofRows
private theorem box12134_13_gram43_right_eq : splitChild? row12134Orientation.signs box12134_13_gram43_run0 0 0 3 9 (95661427252294) true = box12134_13_gram43_right := by decide +kernel

private theorem box12134_13_gram44_run : box12134_13_gram43_left.bind (run row12134Orientation.signs 0 0x0) = box12134_13_gram43_left :=
  run_from_zero row12134Orientation.signs 0 box12134_13_gram43_left

private def box12134_13_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_13_gram43_left 0 0 3 10 (-95661427252296) false).map Grid.toRows)
private def box12134_13_gram44_left : Option (Grid 12) := box12134_13_gram44_leftRows.map Grid.ofRows
private theorem box12134_13_gram44_left_eq : splitChild? row12134Orientation.signs box12134_13_gram43_left 0 0 3 10 (-95661427252296) false = box12134_13_gram44_left := by decide +kernel

private def box12134_13_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_13_gram43_left 0 0 3 10 (-95661427252296) true).map Grid.toRows)
private def box12134_13_gram44_right : Option (Grid 12) := box12134_13_gram44_rightRows.map Grid.ofRows
private theorem box12134_13_gram44_right_eq : splitChild? row12134Orientation.signs box12134_13_gram43_left 0 0 3 10 (-95661427252296) true = box12134_13_gram44_right := by decide +kernel

private def box12134_13_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_13_gram44_left.bind (run row12134Orientation.signs 7 0x304143b9b3a7b794978387a3a893))).map Grid.toRows)
private def box12134_13_gram45_run0 : Option (Grid 12) := box12134_13_gram45_run0Rows.map Grid.ofRows
private theorem box12134_13_gram45_run0_eq : (box12134_13_gram44_left.bind (run row12134Orientation.signs 7 0x304143b9b3a7b794978387a3a893)) = box12134_13_gram45_run0 := by decide +kernel

private theorem box12134_13_gram45_run : box12134_13_gram44_left.bind (run row12134Orientation.signs 7 0x304143b9b3a7b794978387a3a893) = box12134_13_gram45_run0 :=
  box12134_13_gram45_run0_eq

def box12134_13_gram45 : Tree 12 := .close 7 0x304143b9b3a7b794978387a3a893
private theorem box12134_13_gram45_checked : box12134_13_gram45.checkToFrom row12134Orientation.signs (fun _ => false) box12134_13_gram44_left = true :=
  Tree.checkToFrom_close_eq box12134_13_gram45_run (by decide +kernel)

private def box12134_13_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_13_gram44_right.bind (run row12134Orientation.signs 7 0x304143b9b3a7b794978387a3a893))).map Grid.toRows)
private def box12134_13_gram46_run0 : Option (Grid 12) := box12134_13_gram46_run0Rows.map Grid.ofRows
private theorem box12134_13_gram46_run0_eq : (box12134_13_gram44_right.bind (run row12134Orientation.signs 7 0x304143b9b3a7b794978387a3a893)) = box12134_13_gram46_run0 := by decide +kernel

private theorem box12134_13_gram46_run : box12134_13_gram44_right.bind (run row12134Orientation.signs 7 0x304143b9b3a7b794978387a3a893) = box12134_13_gram46_run0 :=
  box12134_13_gram46_run0_eq

def box12134_13_gram46 : Tree 12 := .close 7 0x304143b9b3a7b794978387a3a893
private theorem box12134_13_gram46_checked : box12134_13_gram46.checkToFrom row12134Orientation.signs (fun _ => false) box12134_13_gram44_right = true :=
  Tree.checkToFrom_close_eq box12134_13_gram46_run (by decide +kernel)

def box12134_13_gram44 : Tree 12 := .split 0 0x0 3 10 (-95661427252296) box12134_13_gram45 box12134_13_gram46
private theorem box12134_13_gram44_checked : box12134_13_gram44.checkToFrom row12134Orientation.signs (fun _ => false) box12134_13_gram43_left = true :=
  Tree.checkToFrom_split_eq box12134_13_gram44_run box12134_13_gram44_left_eq box12134_13_gram44_right_eq box12134_13_gram45_checked box12134_13_gram46_checked

private theorem box12134_13_gram47_run : box12134_13_gram43_right.bind (run row12134Orientation.signs 0 0x0) = box12134_13_gram43_right :=
  run_from_zero row12134Orientation.signs 0 box12134_13_gram43_right

private def box12134_13_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_13_gram43_right 0 0 3 10 (-95661427252296) false).map Grid.toRows)
private def box12134_13_gram47_left : Option (Grid 12) := box12134_13_gram47_leftRows.map Grid.ofRows
private theorem box12134_13_gram47_left_eq : splitChild? row12134Orientation.signs box12134_13_gram43_right 0 0 3 10 (-95661427252296) false = box12134_13_gram47_left := by decide +kernel

private def box12134_13_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_13_gram43_right 0 0 3 10 (-95661427252296) true).map Grid.toRows)
private def box12134_13_gram47_right : Option (Grid 12) := box12134_13_gram47_rightRows.map Grid.ofRows
private theorem box12134_13_gram47_right_eq : splitChild? row12134Orientation.signs box12134_13_gram43_right 0 0 3 10 (-95661427252296) true = box12134_13_gram47_right := by decide +kernel

private def box12134_13_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_13_gram47_left.bind (run row12134Orientation.signs 3 0x978387a3a893))).map Grid.toRows)
private def box12134_13_gram48_run0 : Option (Grid 12) := box12134_13_gram48_run0Rows.map Grid.ofRows
private theorem box12134_13_gram48_run0_eq : (box12134_13_gram47_left.bind (run row12134Orientation.signs 3 0x978387a3a893)) = box12134_13_gram48_run0 := by decide +kernel

private theorem box12134_13_gram48_run : box12134_13_gram47_left.bind (run row12134Orientation.signs 3 0x978387a3a893) = box12134_13_gram48_run0 :=
  box12134_13_gram48_run0_eq

private def box12134_13_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_13_gram48_run0 0 0 9 10 (95661427252294) false).map Grid.toRows)
private def box12134_13_gram48_left : Option (Grid 12) := box12134_13_gram48_leftRows.map Grid.ofRows
private theorem box12134_13_gram48_left_eq : splitChild? row12134Orientation.signs box12134_13_gram48_run0 0 0 9 10 (95661427252294) false = box12134_13_gram48_left := by decide +kernel

private def box12134_13_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_13_gram48_run0 0 0 9 10 (95661427252294) true).map Grid.toRows)
private def box12134_13_gram48_right : Option (Grid 12) := box12134_13_gram48_rightRows.map Grid.ofRows
private theorem box12134_13_gram48_right_eq : splitChild? row12134Orientation.signs box12134_13_gram48_run0 0 0 9 10 (95661427252294) true = box12134_13_gram48_right := by decide +kernel

private def box12134_13_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_13_gram48_left.bind (run row12134Orientation.signs 7 0x43b943a9b3a793a797a4b79497a3))).map Grid.toRows)
private def box12134_13_gram49_run0 : Option (Grid 12) := box12134_13_gram49_run0Rows.map Grid.ofRows
private theorem box12134_13_gram49_run0_eq : (box12134_13_gram48_left.bind (run row12134Orientation.signs 7 0x43b943a9b3a793a797a4b79497a3)) = box12134_13_gram49_run0 := by decide +kernel

private theorem box12134_13_gram49_run : box12134_13_gram48_left.bind (run row12134Orientation.signs 7 0x43b943a9b3a793a797a4b79497a3) = box12134_13_gram49_run0 :=
  box12134_13_gram49_run0_eq

def box12134_13_gram49 : Tree 12 := .close 7 0x43b943a9b3a793a797a4b79497a3
private theorem box12134_13_gram49_checked : box12134_13_gram49.checkToFrom row12134Orientation.signs (fun _ => false) box12134_13_gram48_left = true :=
  Tree.checkToFrom_close_eq box12134_13_gram49_run (by decide +kernel)

private def box12134_13_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_13_gram48_right.bind (run row12134Orientation.signs 7 0xa3b9b3a9b3a7b794b394b4a943a9))).map Grid.toRows)
private def box12134_13_gram50_run0 : Option (Grid 12) := box12134_13_gram50_run0Rows.map Grid.ofRows
private theorem box12134_13_gram50_run0_eq : (box12134_13_gram48_right.bind (run row12134Orientation.signs 7 0xa3b9b3a9b3a7b794b394b4a943a9)) = box12134_13_gram50_run0 := by decide +kernel

private theorem box12134_13_gram50_run : box12134_13_gram48_right.bind (run row12134Orientation.signs 7 0xa3b9b3a9b3a7b794b394b4a943a9) = box12134_13_gram50_run0 :=
  box12134_13_gram50_run0_eq

def box12134_13_gram50 : Tree 12 := .close 7 0xa3b9b3a9b3a7b794b394b4a943a9
private theorem box12134_13_gram50_checked : box12134_13_gram50.checkToFrom row12134Orientation.signs (fun _ => false) box12134_13_gram48_right = true :=
  Tree.checkToFrom_close_eq box12134_13_gram50_run (by decide +kernel)

def box12134_13_gram48 : Tree 12 := .split 3 0x978387a3a893 9 10 (95661427252294) box12134_13_gram49 box12134_13_gram50
private theorem box12134_13_gram48_checked : box12134_13_gram48.checkToFrom row12134Orientation.signs (fun _ => false) box12134_13_gram47_left = true :=
  Tree.checkToFrom_split_eq box12134_13_gram48_run box12134_13_gram48_left_eq box12134_13_gram48_right_eq box12134_13_gram49_checked box12134_13_gram50_checked

private def box12134_13_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_13_gram47_right.bind (run row12134Orientation.signs 5 0xb3a7b794978387a3a893))).map Grid.toRows)
private def box12134_13_gram51_run0 : Option (Grid 12) := box12134_13_gram51_run0Rows.map Grid.ofRows
private theorem box12134_13_gram51_run0_eq : (box12134_13_gram47_right.bind (run row12134Orientation.signs 5 0xb3a7b794978387a3a893)) = box12134_13_gram51_run0 := by decide +kernel

private theorem box12134_13_gram51_run : box12134_13_gram47_right.bind (run row12134Orientation.signs 5 0xb3a7b794978387a3a893) = box12134_13_gram51_run0 :=
  box12134_13_gram51_run0_eq

private def box12134_13_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_13_gram51_run0 0 0 9 10 (95661427252294) false).map Grid.toRows)
private def box12134_13_gram51_left : Option (Grid 12) := box12134_13_gram51_leftRows.map Grid.ofRows
private theorem box12134_13_gram51_left_eq : splitChild? row12134Orientation.signs box12134_13_gram51_run0 0 0 9 10 (95661427252294) false = box12134_13_gram51_left := by decide +kernel

private def box12134_13_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_13_gram51_run0 0 0 9 10 (95661427252294) true).map Grid.toRows)
private def box12134_13_gram51_right : Option (Grid 12) := box12134_13_gram51_rightRows.map Grid.ofRows
private theorem box12134_13_gram51_right_eq : splitChild? row12134Orientation.signs box12134_13_gram51_run0 0 0 9 10 (95661427252294) true = box12134_13_gram51_right := by decide +kernel

private def box12134_13_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_13_gram51_left.bind (run row12134Orientation.signs 5 0x304143b9b3a7b79497a3))).map Grid.toRows)
private def box12134_13_gram52_run0 : Option (Grid 12) := box12134_13_gram52_run0Rows.map Grid.ofRows
private theorem box12134_13_gram52_run0_eq : (box12134_13_gram51_left.bind (run row12134Orientation.signs 5 0x304143b9b3a7b79497a3)) = box12134_13_gram52_run0 := by decide +kernel

private theorem box12134_13_gram52_run : box12134_13_gram51_left.bind (run row12134Orientation.signs 5 0x304143b9b3a7b79497a3) = box12134_13_gram52_run0 :=
  box12134_13_gram52_run0_eq

def box12134_13_gram52 : Tree 12 := .close 5 0x304143b9b3a7b79497a3
private theorem box12134_13_gram52_checked : box12134_13_gram52.checkToFrom row12134Orientation.signs (fun _ => false) box12134_13_gram51_left = true :=
  Tree.checkToFrom_close_eq box12134_13_gram52_run (by decide +kernel)

private def box12134_13_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_13_gram51_right.bind (run row12134Orientation.signs 4 0x304143b9b4a943a9))).map Grid.toRows)
private def box12134_13_gram53_run0 : Option (Grid 12) := box12134_13_gram53_run0Rows.map Grid.ofRows
private theorem box12134_13_gram53_run0_eq : (box12134_13_gram51_right.bind (run row12134Orientation.signs 4 0x304143b9b4a943a9)) = box12134_13_gram53_run0 := by decide +kernel

private theorem box12134_13_gram53_run : box12134_13_gram51_right.bind (run row12134Orientation.signs 4 0x304143b9b4a943a9) = box12134_13_gram53_run0 :=
  box12134_13_gram53_run0_eq

def box12134_13_gram53 : Tree 12 := .close 4 0x304143b9b4a943a9
private theorem box12134_13_gram53_checked : box12134_13_gram53.checkToFrom row12134Orientation.signs (fun _ => false) box12134_13_gram51_right = true :=
  Tree.checkToFrom_close_eq box12134_13_gram53_run (by decide +kernel)

def box12134_13_gram51 : Tree 12 := .split 5 0xb3a7b794978387a3a893 9 10 (95661427252294) box12134_13_gram52 box12134_13_gram53
private theorem box12134_13_gram51_checked : box12134_13_gram51.checkToFrom row12134Orientation.signs (fun _ => false) box12134_13_gram47_right = true :=
  Tree.checkToFrom_split_eq box12134_13_gram51_run box12134_13_gram51_left_eq box12134_13_gram51_right_eq box12134_13_gram52_checked box12134_13_gram53_checked

def box12134_13_gram47 : Tree 12 := .split 0 0x0 3 10 (-95661427252296) box12134_13_gram48 box12134_13_gram51
private theorem box12134_13_gram47_checked : box12134_13_gram47.checkToFrom row12134Orientation.signs (fun _ => false) box12134_13_gram43_right = true :=
  Tree.checkToFrom_split_eq box12134_13_gram47_run box12134_13_gram47_left_eq box12134_13_gram47_right_eq box12134_13_gram48_checked box12134_13_gram51_checked

def box12134_13_gram43 : Tree 12 := .split 1 0xb4a9 3 9 (95661427252294) box12134_13_gram44 box12134_13_gram47
private theorem box12134_13_gram43_checked : box12134_13_gram43.checkToFrom row12134Orientation.signs (fun _ => false) box12134_13_gram41_right = true :=
  Tree.checkToFrom_split_eq box12134_13_gram43_run box12134_13_gram43_left_eq box12134_13_gram43_right_eq box12134_13_gram44_checked box12134_13_gram47_checked

def box12134_13_gram41 : Tree 12 := .split 0 0x0 9 10 (73001715535639) box12134_13_gram42 box12134_13_gram43
private theorem box12134_13_gram41_checked : box12134_13_gram41.checkToFrom row12134Orientation.signs (fun _ => false) box12134_13_gram35_right = true :=
  Tree.checkToFrom_split_eq box12134_13_gram41_run box12134_13_gram41_left_eq box12134_13_gram41_right_eq box12134_13_gram42_checked box12134_13_gram43_checked

def box12134_13_gram35 : Tree 12 := .split 1 0xb3a7 3 9 (73001715535639) box12134_13_gram36 box12134_13_gram41
private theorem box12134_13_gram35_checked : box12134_13_gram35.checkToFrom row12134Orientation.signs (fun _ => false) box12134_13_gram34_left = true :=
  Tree.checkToFrom_split_eq box12134_13_gram35_run box12134_13_gram35_left_eq box12134_13_gram35_right_eq box12134_13_gram36_checked box12134_13_gram41_checked

private theorem box12134_13_gram54_run : box12134_13_gram34_right.bind (run row12134Orientation.signs 0 0x0) = box12134_13_gram34_right :=
  run_from_zero row12134Orientation.signs 0 box12134_13_gram34_right

private def box12134_13_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_13_gram34_right 0 0 3 9 (73001715535639) false).map Grid.toRows)
private def box12134_13_gram54_left : Option (Grid 12) := box12134_13_gram54_leftRows.map Grid.ofRows
private theorem box12134_13_gram54_left_eq : splitChild? row12134Orientation.signs box12134_13_gram34_right 0 0 3 9 (73001715535639) false = box12134_13_gram54_left := by decide +kernel

private def box12134_13_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_13_gram34_right 0 0 3 9 (73001715535639) true).map Grid.toRows)
private def box12134_13_gram54_right : Option (Grid 12) := box12134_13_gram54_rightRows.map Grid.ofRows
private theorem box12134_13_gram54_right_eq : splitChild? row12134Orientation.signs box12134_13_gram34_right 0 0 3 9 (73001715535639) true = box12134_13_gram54_right := by decide +kernel

private def box12134_13_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_13_gram54_left.bind (run row12134Orientation.signs 1 0x5398))).map Grid.toRows)
private def box12134_13_gram55_run0 : Option (Grid 12) := box12134_13_gram55_run0Rows.map Grid.ofRows
private theorem box12134_13_gram55_run0_eq : (box12134_13_gram54_left.bind (run row12134Orientation.signs 1 0x5398)) = box12134_13_gram55_run0 := by decide +kernel

private theorem box12134_13_gram55_run : box12134_13_gram54_left.bind (run row12134Orientation.signs 1 0x5398) = box12134_13_gram55_run0 :=
  box12134_13_gram55_run0_eq

private def box12134_13_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_13_gram55_run0 0 0 9 10 (73001715535639) false).map Grid.toRows)
private def box12134_13_gram55_left : Option (Grid 12) := box12134_13_gram55_leftRows.map Grid.ofRows
private theorem box12134_13_gram55_left_eq : splitChild? row12134Orientation.signs box12134_13_gram55_run0 0 0 9 10 (73001715535639) false = box12134_13_gram55_left := by decide +kernel

private def box12134_13_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_13_gram55_run0 0 0 9 10 (73001715535639) true).map Grid.toRows)
private def box12134_13_gram55_right : Option (Grid 12) := box12134_13_gram55_rightRows.map Grid.ofRows
private theorem box12134_13_gram55_right_eq : splitChild? row12134Orientation.signs box12134_13_gram55_run0 0 0 9 10 (73001715535639) true = box12134_13_gram55_right := by decide +kernel

private def box12134_13_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_13_gram55_left.bind (run row12134Orientation.signs 11 0xb4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9))).map Grid.toRows)
private def box12134_13_gram56_run0 : Option (Grid 12) := box12134_13_gram56_run0Rows.map Grid.ofRows
private theorem box12134_13_gram56_run0_eq : (box12134_13_gram55_left.bind (run row12134Orientation.signs 11 0xb4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9)) = box12134_13_gram56_run0 := by decide +kernel

private theorem box12134_13_gram56_run : box12134_13_gram55_left.bind (run row12134Orientation.signs 11 0xb4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9) = box12134_13_gram56_run0 :=
  box12134_13_gram56_run0_eq

def box12134_13_gram56 : Tree 12 := .close 11 0xb4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9
private theorem box12134_13_gram56_checked : box12134_13_gram56.checkToFrom row12134Orientation.signs (fun _ => false) box12134_13_gram55_left = true :=
  Tree.checkToFrom_close_eq box12134_13_gram56_run (by decide +kernel)

private def box12134_13_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_13_gram55_right.bind (run row12134Orientation.signs 4 0xb394439884b9b4a9))).map Grid.toRows)
private def box12134_13_gram57_run0 : Option (Grid 12) := box12134_13_gram57_run0Rows.map Grid.ofRows
private theorem box12134_13_gram57_run0_eq : (box12134_13_gram55_right.bind (run row12134Orientation.signs 4 0xb394439884b9b4a9)) = box12134_13_gram57_run0 := by decide +kernel

private theorem box12134_13_gram57_run : box12134_13_gram55_right.bind (run row12134Orientation.signs 4 0xb394439884b9b4a9) = box12134_13_gram57_run0 :=
  box12134_13_gram57_run0_eq

private def box12134_13_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_13_gram57_run0 0 0 3 10 (-50342003818984) false).map Grid.toRows)
private def box12134_13_gram57_left : Option (Grid 12) := box12134_13_gram57_leftRows.map Grid.ofRows
private theorem box12134_13_gram57_left_eq : splitChild? row12134Orientation.signs box12134_13_gram57_run0 0 0 3 10 (-50342003818984) false = box12134_13_gram57_left := by decide +kernel

private def box12134_13_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_13_gram57_run0 0 0 3 10 (-50342003818984) true).map Grid.toRows)
private def box12134_13_gram57_right : Option (Grid 12) := box12134_13_gram57_rightRows.map Grid.ofRows
private theorem box12134_13_gram57_right_eq : splitChild? row12134Orientation.signs box12134_13_gram57_run0 0 0 3 10 (-50342003818984) true = box12134_13_gram57_right := by decide +kernel

private def box12134_13_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_13_gram57_left.bind (run row12134Orientation.signs 16 0xa3b9b3a7b794b394b4939783431093bab394403143b9b3a7b76587a375a3a893))).map Grid.toRows)
private def box12134_13_gram58_run0 : Option (Grid 12) := box12134_13_gram58_run0Rows.map Grid.ofRows
private theorem box12134_13_gram58_run0_eq : (box12134_13_gram57_left.bind (run row12134Orientation.signs 16 0xa3b9b3a7b794b394b4939783431093bab394403143b9b3a7b76587a375a3a893)) = box12134_13_gram58_run0 := by decide +kernel

private theorem box12134_13_gram58_run : box12134_13_gram57_left.bind (run row12134Orientation.signs 16 0xa3b9b3a7b794b394b4939783431093bab394403143b9b3a7b76587a375a3a893) = box12134_13_gram58_run0 :=
  box12134_13_gram58_run0_eq

def box12134_13_gram58 : Tree 12 := .close 16 0xa3b9b3a7b794b394b4939783431093bab394403143b9b3a7b76587a375a3a893
private theorem box12134_13_gram58_checked : box12134_13_gram58.checkToFrom row12134Orientation.signs (fun _ => false) box12134_13_gram57_left = true :=
  Tree.checkToFrom_close_eq box12134_13_gram58_run (by decide +kernel)

private def box12134_13_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_13_gram57_right.bind (run row12134Orientation.signs 25 0x4031431084b9b394b8a3b4a3403143104031431040314310b0834031431043bab3a9b3944031431043bab394403143bab3a7))).map Grid.toRows)
private def box12134_13_gram59_run0 : Option (Grid 12) := box12134_13_gram59_run0Rows.map Grid.ofRows
private theorem box12134_13_gram59_run0_eq : (box12134_13_gram57_right.bind (run row12134Orientation.signs 25 0x4031431084b9b394b8a3b4a3403143104031431040314310b0834031431043bab3a9b3944031431043bab394403143bab3a7)) = box12134_13_gram59_run0 := by decide +kernel

private theorem box12134_13_gram59_run : box12134_13_gram57_right.bind (run row12134Orientation.signs 25 0x4031431084b9b394b8a3b4a3403143104031431040314310b0834031431043bab3a9b3944031431043bab394403143bab3a7) = box12134_13_gram59_run0 :=
  box12134_13_gram59_run0_eq

private def box12134_13_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_13_gram59_run0 0 0 3 9 (50342003818983) false).map Grid.toRows)
private def box12134_13_gram59_left : Option (Grid 12) := box12134_13_gram59_leftRows.map Grid.ofRows
private theorem box12134_13_gram59_left_eq : splitChild? row12134Orientation.signs box12134_13_gram59_run0 0 0 3 9 (50342003818983) false = box12134_13_gram59_left := by decide +kernel

private def box12134_13_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_13_gram59_run0 0 0 3 9 (50342003818983) true).map Grid.toRows)
private def box12134_13_gram59_right : Option (Grid 12) := box12134_13_gram59_rightRows.map Grid.ofRows
private theorem box12134_13_gram59_right_eq : splitChild? row12134Orientation.signs box12134_13_gram59_run0 0 0 3 9 (50342003818983) true = box12134_13_gram59_right := by decide +kernel

private def box12134_13_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_13_gram59_left.bind (run row12134Orientation.signs 32 0x7420421042a770b6b07672a5b765b084607470546054b8a3b4a354a37593a2539743704350434031213084b964b995b8439896b532a570a3b493a0439580548097ba53ba84b953984398b894b394b7a3b49384939043804350439031403184b995b853984398a085b894b39475a3a893b493849391434310))).map Grid.toRows)
private def box12134_13_gram60_run0 : Option (Grid 12) := box12134_13_gram60_run0Rows.map Grid.ofRows
private theorem box12134_13_gram60_run0_eq : (box12134_13_gram59_left.bind (run row12134Orientation.signs 32 0x7420421042a770b6b07672a5b765b084607470546054b8a3b4a354a37593a2539743704350434031213084b964b995b8439896b532a570a3b493a0439580548097ba53ba84b953984398b894b394b7a3b49384939043804350439031403184b995b853984398a085b894b39475a3a893b493849391434310)) = box12134_13_gram60_run0 := by decide +kernel

private def box12134_13_gram60_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_13_gram60_run0.bind (run row12134Orientation.signs 28 0x7420421042a770b6b07672a5b765b084607470546054b8a3b4a354a37593a2539743704350434031213084b964b995b8439896b532a570a3))).map Grid.toRows)
private def box12134_13_gram60_run32 : Option (Grid 12) := box12134_13_gram60_run32Rows.map Grid.ofRows
private theorem box12134_13_gram60_run32_eq : (box12134_13_gram60_run0.bind (run row12134Orientation.signs 28 0x7420421042a770b6b07672a5b765b084607470546054b8a3b4a354a37593a2539743704350434031213084b964b995b8439896b532a570a3)) = box12134_13_gram60_run32 := by decide +kernel

private theorem box12134_13_gram60_run : box12134_13_gram59_left.bind (run row12134Orientation.signs 60 0x7420421042a770b6b07672a5b765b084607470546054b8a3b4a354a37593a2539743704350434031213084b964b995b8439896b532a570a3b493a0439580548097ba53ba84b953984398b894b394b7a3b49384939043804350439031403184b995b853984398a085b894b39475a3a893b493849391434310) = box12134_13_gram60_run32 :=
  run_from_eq row12134Orientation.signs 32 28 0x7420421042a770b6b07672a5b765b084607470546054b8a3b4a354a37593a2539743704350434031213084b964b995b8439896b532a570a3b493a0439580548097ba53ba84b953984398b894b394b7a3b49384939043804350439031403184b995b853984398a085b894b39475a3a893b493849391434310 box12134_13_gram60_run0_eq (box12134_13_gram60_run32_eq)

def box12134_13_gram60 : Tree 12 := .close 60 0x7420421042a770b6b07672a5b765b084607470546054b8a3b4a354a37593a2539743704350434031213084b964b995b8439896b532a570a3b493a0439580548097ba53ba84b953984398b894b394b7a3b49384939043804350439031403184b995b853984398a085b894b39475a3a893b493849391434310
private theorem box12134_13_gram60_checked : box12134_13_gram60.checkToFrom row12134Orientation.signs (fun _ => false) box12134_13_gram59_left = true :=
  Tree.checkToFrom_close_eq box12134_13_gram60_run (by decide +kernel)

private def box12134_13_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_13_gram59_right.bind (run row12134Orientation.signs 5 0x9783b76587a375a39143))).map Grid.toRows)
private def box12134_13_gram61_run0 : Option (Grid 12) := box12134_13_gram61_run0Rows.map Grid.ofRows
private theorem box12134_13_gram61_run0_eq : (box12134_13_gram59_right.bind (run row12134Orientation.signs 5 0x9783b76587a375a39143)) = box12134_13_gram61_run0 := by decide +kernel

private theorem box12134_13_gram61_run : box12134_13_gram59_right.bind (run row12134Orientation.signs 5 0x9783b76587a375a39143) = box12134_13_gram61_run0 :=
  box12134_13_gram61_run0_eq

private def box12134_13_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_13_gram61_run0 0 0 9 10 (95661427252294) false).map Grid.toRows)
private def box12134_13_gram61_left : Option (Grid 12) := box12134_13_gram61_leftRows.map Grid.ofRows
private theorem box12134_13_gram61_left_eq : splitChild? row12134Orientation.signs box12134_13_gram61_run0 0 0 9 10 (95661427252294) false = box12134_13_gram61_left := by decide +kernel

private def box12134_13_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_13_gram61_run0 0 0 9 10 (95661427252294) true).map Grid.toRows)
private def box12134_13_gram61_right : Option (Grid 12) := box12134_13_gram61_rightRows.map Grid.ofRows
private theorem box12134_13_gram61_right_eq : splitChild? row12134Orientation.signs box12134_13_gram61_run0 0 0 9 10 (95661427252294) true = box12134_13_gram61_right := by decide +kernel

private def box12134_13_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_13_gram61_left.bind (run row12134Orientation.signs 27 0x32a591a4a1935398a29791a4a193927197ba84b995b8509872a591a4b8a3b7a375a3a193a041903140315340b4a9b3a943a991a4a193))).map Grid.toRows)
private def box12134_13_gram62_run0 : Option (Grid 12) := box12134_13_gram62_run0Rows.map Grid.ofRows
private theorem box12134_13_gram62_run0_eq : (box12134_13_gram61_left.bind (run row12134Orientation.signs 27 0x32a591a4a1935398a29791a4a193927197ba84b995b8509872a591a4b8a3b7a375a3a193a041903140315340b4a9b3a943a991a4a193)) = box12134_13_gram62_run0 := by decide +kernel

private theorem box12134_13_gram62_run : box12134_13_gram61_left.bind (run row12134Orientation.signs 27 0x32a591a4a1935398a29791a4a193927197ba84b995b8509872a591a4b8a3b7a375a3a193a041903140315340b4a9b3a943a991a4a193) = box12134_13_gram62_run0 :=
  box12134_13_gram62_run0_eq

private def box12134_13_gram62_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_13_gram62_run0 0 0 3 9 (61671859677311) false).map Grid.toRows)
private def box12134_13_gram62_left : Option (Grid 12) := box12134_13_gram62_leftRows.map Grid.ofRows
private theorem box12134_13_gram62_left_eq : splitChild? row12134Orientation.signs box12134_13_gram62_run0 0 0 3 9 (61671859677311) false = box12134_13_gram62_left := by decide +kernel

private def box12134_13_gram62_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_13_gram62_run0 0 0 3 9 (61671859677311) true).map Grid.toRows)
private def box12134_13_gram62_right : Option (Grid 12) := box12134_13_gram62_rightRows.map Grid.ofRows
private theorem box12134_13_gram62_right_eq : splitChild? row12134Orientation.signs box12134_13_gram62_run0 0 0 3 9 (61671859677311) true = box12134_13_gram62_right := by decide +kernel

private def box12134_13_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_13_gram62_left.bind (run row12134Orientation.signs 32 0xb062b27172b66095b2656084657490a396526452b2719271427121304210321064b9219772b696b5b76591a4b0847593a1937193a043804365b2b2714031958054805340213043105398509872a532a5b1a491a475938493a19371939031403154805340431097ba95b853985098a29772a5b76591a47593a193978392719031403153402130431084b9b8a943a995b85398509886a732a591a4b89487a372a3a8938493a193719397839031403153404310))).map Grid.toRows)
private def box12134_13_gram63_run0 : Option (Grid 12) := box12134_13_gram63_run0Rows.map Grid.ofRows
private theorem box12134_13_gram63_run0_eq : (box12134_13_gram62_left.bind (run row12134Orientation.signs 32 0xb062b27172b66095b2656084657490a396526452b2719271427121304210321064b9219772b696b5b76591a4b0847593a1937193a043804365b2b2714031958054805340213043105398509872a532a5b1a491a475938493a19371939031403154805340431097ba95b853985098a29772a5b76591a47593a193978392719031403153402130431084b9b8a943a995b85398509886a732a591a4b89487a372a3a8938493a193719397839031403153404310)) = box12134_13_gram63_run0 := by decide +kernel

private def box12134_13_gram63_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_13_gram63_run0.bind (run row12134Orientation.signs 32 0xb062b27172b66095b2656084657490a396526452b2719271427121304210321064b9219772b696b5b76591a4b0847593a1937193a043804365b2b2714031958054805340213043105398509872a532a5b1a491a475938493a19371939031403154805340431097ba95b853985098a29772a5))).map Grid.toRows)
private def box12134_13_gram63_run32 : Option (Grid 12) := box12134_13_gram63_run32Rows.map Grid.ofRows
private theorem box12134_13_gram63_run32_eq : (box12134_13_gram63_run0.bind (run row12134Orientation.signs 32 0xb062b27172b66095b2656084657490a396526452b2719271427121304210321064b9219772b696b5b76591a4b0847593a1937193a043804365b2b2714031958054805340213043105398509872a532a5b1a491a475938493a19371939031403154805340431097ba95b853985098a29772a5)) = box12134_13_gram63_run32 := by decide +kernel

private def box12134_13_gram63_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_13_gram63_run32.bind (run row12134Orientation.signs 25 0xb062b27172b66095b2656084657490a396526452b2719271427121304210321064b9219772b696b5b76591a4b0847593a193))).map Grid.toRows)
private def box12134_13_gram63_run64 : Option (Grid 12) := box12134_13_gram63_run64Rows.map Grid.ofRows
private theorem box12134_13_gram63_run64_eq : (box12134_13_gram63_run32.bind (run row12134Orientation.signs 25 0xb062b27172b66095b2656084657490a396526452b2719271427121304210321064b9219772b696b5b76591a4b0847593a193)) = box12134_13_gram63_run64 := by decide +kernel

private theorem box12134_13_gram63_run : box12134_13_gram62_left.bind (run row12134Orientation.signs 89 0xb062b27172b66095b2656084657490a396526452b2719271427121304210321064b9219772b696b5b76591a4b0847593a1937193a043804365b2b2714031958054805340213043105398509872a532a5b1a491a475938493a19371939031403154805340431097ba95b853985098a29772a5b76591a47593a193978392719031403153402130431084b9b8a943a995b85398509886a732a591a4b89487a372a3a8938493a193719397839031403153404310) = box12134_13_gram63_run64 :=
  run_from_eq row12134Orientation.signs 32 57 0xb062b27172b66095b2656084657490a396526452b2719271427121304210321064b9219772b696b5b76591a4b0847593a1937193a043804365b2b2714031958054805340213043105398509872a532a5b1a491a475938493a19371939031403154805340431097ba95b853985098a29772a5b76591a47593a193978392719031403153402130431084b9b8a943a995b85398509886a732a591a4b89487a372a3a8938493a193719397839031403153404310 box12134_13_gram63_run0_eq (run_from_eq row12134Orientation.signs 32 25 0xb062b27172b66095b2656084657490a396526452b2719271427121304210321064b9219772b696b5b76591a4b0847593a1937193a043804365b2b2714031958054805340213043105398509872a532a5b1a491a475938493a19371939031403154805340431097ba95b853985098a29772a5 box12134_13_gram63_run32_eq (box12134_13_gram63_run64_eq))

def box12134_13_gram63 : Tree 12 := .close 89 0xb062b27172b66095b2656084657490a396526452b2719271427121304210321064b9219772b696b5b76591a4b0847593a1937193a043804365b2b2714031958054805340213043105398509872a532a5b1a491a475938493a19371939031403154805340431097ba95b853985098a29772a5b76591a47593a193978392719031403153402130431084b9b8a943a995b85398509886a732a591a4b89487a372a3a8938493a193719397839031403153404310
private theorem box12134_13_gram63_checked : box12134_13_gram63.checkToFrom row12134Orientation.signs (fun _ => false) box12134_13_gram62_left = true :=
  Tree.checkToFrom_close_eq box12134_13_gram63_run (by decide +kernel)

private def box12134_13_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_13_gram62_right.bind (run row12134Orientation.signs 32 0x9143324021304310421042a7b276b7a372a39031403132402130421095b842a7324021304310b394b8a372a3403132404310421040312130431032a5403153404310b3a943a942a7a29772a397839271))).map Grid.toRows)
private def box12134_13_gram64_run0 : Option (Grid 12) := box12134_13_gram64_run0Rows.map Grid.ofRows
private theorem box12134_13_gram64_run0_eq : (box12134_13_gram62_right.bind (run row12134Orientation.signs 32 0x9143324021304310421042a7b276b7a372a39031403132402130421095b842a7324021304310b394b8a372a3403132404310421040312130431032a5403153404310b3a943a942a7a29772a397839271)) = box12134_13_gram64_run0 := by decide +kernel

private def box12134_13_gram64_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_13_gram64_run0.bind (run row12134Orientation.signs 8 0x9143324021304310421042a7b276b7a3))).map Grid.toRows)
private def box12134_13_gram64_run32 : Option (Grid 12) := box12134_13_gram64_run32Rows.map Grid.ofRows
private theorem box12134_13_gram64_run32_eq : (box12134_13_gram64_run0.bind (run row12134Orientation.signs 8 0x9143324021304310421042a7b276b7a3)) = box12134_13_gram64_run32 := by decide +kernel

private theorem box12134_13_gram64_run : box12134_13_gram62_right.bind (run row12134Orientation.signs 40 0x9143324021304310421042a7b276b7a372a39031403132402130421095b842a7324021304310b394b8a372a3403132404310421040312130431032a5403153404310b3a943a942a7a29772a397839271) = box12134_13_gram64_run32 :=
  run_from_eq row12134Orientation.signs 32 8 0x9143324021304310421042a7b276b7a372a39031403132402130421095b842a7324021304310b394b8a372a3403132404310421040312130431032a5403153404310b3a943a942a7a29772a397839271 box12134_13_gram64_run0_eq (box12134_13_gram64_run32_eq)

private def box12134_13_gram64_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_13_gram64_run32 0 0 9 10 (84331571393966) false).map Grid.toRows)
private def box12134_13_gram64_left : Option (Grid 12) := box12134_13_gram64_leftRows.map Grid.ofRows
private theorem box12134_13_gram64_left_eq : splitChild? row12134Orientation.signs box12134_13_gram64_run32 0 0 9 10 (84331571393966) false = box12134_13_gram64_left := by decide +kernel

private def box12134_13_gram64_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_13_gram64_run32 0 0 9 10 (84331571393966) true).map Grid.toRows)
private def box12134_13_gram64_right : Option (Grid 12) := box12134_13_gram64_rightRows.map Grid.ofRows
private theorem box12134_13_gram64_right_eq : splitChild? row12134Orientation.signs box12134_13_gram64_run32 0 0 9 10 (84331571393966) true = box12134_13_gram64_right := by decide +kernel

private def box12134_13_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_13_gram64_left.bind (run row12134Orientation.signs 32 0xb062b271213072a56095b265b1a4b08460846574a27442a390a375938493a1937193748397439143a04380436452427142319031403154a095805340324021304310421084b964b9b8a9b4a943a995b85398509886a742a796b591a4a394b8a387a372a3a8938493a1937193a04365b2903140319580324021304210))).map Grid.toRows)
private def box12134_13_gram65_run0 : Option (Grid 12) := box12134_13_gram65_run0Rows.map Grid.ofRows
private theorem box12134_13_gram65_run0_eq : (box12134_13_gram64_left.bind (run row12134Orientation.signs 32 0xb062b271213072a56095b265b1a4b08460846574a27442a390a375938493a1937193748397439143a04380436452427142319031403154a095805340324021304310421084b964b9b8a9b4a943a995b85398509886a742a796b591a4a394b8a387a372a3a8938493a1937193a04365b2903140319580324021304210)) = box12134_13_gram65_run0 := by decide +kernel

private def box12134_13_gram65_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_13_gram65_run0.bind (run row12134Orientation.signs 30 0xb062b271213072a56095b265b1a4b08460846574a27442a390a375938493a1937193748397439143a04380436452427142319031403154a095805340))).map Grid.toRows)
private def box12134_13_gram65_run32 : Option (Grid 12) := box12134_13_gram65_run32Rows.map Grid.ofRows
private theorem box12134_13_gram65_run32_eq : (box12134_13_gram65_run0.bind (run row12134Orientation.signs 30 0xb062b271213072a56095b265b1a4b08460846574a27442a390a375938493a1937193748397439143a04380436452427142319031403154a095805340)) = box12134_13_gram65_run32 := by decide +kernel

private theorem box12134_13_gram65_run : box12134_13_gram64_left.bind (run row12134Orientation.signs 62 0xb062b271213072a56095b265b1a4b08460846574a27442a390a375938493a1937193748397439143a04380436452427142319031403154a095805340324021304310421084b964b9b8a9b4a943a995b85398509886a742a796b591a4a394b8a387a372a3a8938493a1937193a04365b2903140319580324021304210) = box12134_13_gram65_run32 :=
  run_from_eq row12134Orientation.signs 32 30 0xb062b271213072a56095b265b1a4b08460846574a27442a390a375938493a1937193748397439143a04380436452427142319031403154a095805340324021304310421084b964b9b8a9b4a943a995b85398509886a742a796b591a4a394b8a387a372a3a8938493a1937193a04365b2903140319580324021304210 box12134_13_gram65_run0_eq (box12134_13_gram65_run32_eq)

def box12134_13_gram65 : Tree 12 := .close 62 0xb062b271213072a56095b265b1a4b08460846574a27442a390a375938493a1937193748397439143a04380436452427142319031403154a095805340324021304310421084b964b9b8a9b4a943a995b85398509886a742a796b591a4a394b8a387a372a3a8938493a1937193a04365b2903140319580324021304210
private theorem box12134_13_gram65_checked : box12134_13_gram65.checkToFrom row12134Orientation.signs (fun _ => false) box12134_13_gram64_left = true :=
  Tree.checkToFrom_close_eq box12134_13_gram65_run (by decide +kernel)

private def box12134_13_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_13_gram64_right.bind (run row12134Orientation.signs 3 0xb3a9b3a7a394))).map Grid.toRows)
private def box12134_13_gram66_run0 : Option (Grid 12) := box12134_13_gram66_run0Rows.map Grid.ofRows
private theorem box12134_13_gram66_run0_eq : (box12134_13_gram64_right.bind (run row12134Orientation.signs 3 0xb3a9b3a7a394)) = box12134_13_gram66_run0 := by decide +kernel

private theorem box12134_13_gram66_run : box12134_13_gram64_right.bind (run row12134Orientation.signs 3 0xb3a9b3a7a394) = box12134_13_gram66_run0 :=
  box12134_13_gram66_run0_eq

def box12134_13_gram66 : Tree 12 := .close 3 0xb3a9b3a7a394
private theorem box12134_13_gram66_checked : box12134_13_gram66.checkToFrom row12134Orientation.signs (fun _ => false) box12134_13_gram64_right = true :=
  Tree.checkToFrom_close_eq box12134_13_gram66_run (by decide +kernel)

def box12134_13_gram64 : Tree 12 := .split 40 0x9143324021304310421042a7b276b7a372a39031403132402130421095b842a7324021304310b394b8a372a3403132404310421040312130431032a5403153404310b3a943a942a7a29772a397839271 9 10 (84331571393966) box12134_13_gram65 box12134_13_gram66
private theorem box12134_13_gram64_checked : box12134_13_gram64.checkToFrom row12134Orientation.signs (fun _ => false) box12134_13_gram62_right = true :=
  Tree.checkToFrom_split_eq box12134_13_gram64_run box12134_13_gram64_left_eq box12134_13_gram64_right_eq box12134_13_gram65_checked box12134_13_gram66_checked

def box12134_13_gram62 : Tree 12 := .split 27 0x32a591a4a1935398a29791a4a193927197ba84b995b8509872a591a4b8a3b7a375a3a193a041903140315340b4a9b3a943a991a4a193 3 9 (61671859677311) box12134_13_gram63 box12134_13_gram64
private theorem box12134_13_gram62_checked : box12134_13_gram62.checkToFrom row12134Orientation.signs (fun _ => false) box12134_13_gram61_left = true :=
  Tree.checkToFrom_split_eq box12134_13_gram62_run box12134_13_gram62_left_eq box12134_13_gram62_right_eq box12134_13_gram63_checked box12134_13_gram64_checked

private def box12134_13_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_13_gram61_right.bind (run row12134Orientation.signs 3 0xa3b9b3a7a394))).map Grid.toRows)
private def box12134_13_gram67_run0 : Option (Grid 12) := box12134_13_gram67_run0Rows.map Grid.ofRows
private theorem box12134_13_gram67_run0_eq : (box12134_13_gram61_right.bind (run row12134Orientation.signs 3 0xa3b9b3a7a394)) = box12134_13_gram67_run0 := by decide +kernel

private theorem box12134_13_gram67_run : box12134_13_gram61_right.bind (run row12134Orientation.signs 3 0xa3b9b3a7a394) = box12134_13_gram67_run0 :=
  box12134_13_gram67_run0_eq

def box12134_13_gram67 : Tree 12 := .close 3 0xa3b9b3a7a394
private theorem box12134_13_gram67_checked : box12134_13_gram67.checkToFrom row12134Orientation.signs (fun _ => false) box12134_13_gram61_right = true :=
  Tree.checkToFrom_close_eq box12134_13_gram67_run (by decide +kernel)

def box12134_13_gram61 : Tree 12 := .split 5 0x9783b76587a375a39143 9 10 (95661427252294) box12134_13_gram62 box12134_13_gram67
private theorem box12134_13_gram61_checked : box12134_13_gram61.checkToFrom row12134Orientation.signs (fun _ => false) box12134_13_gram59_right = true :=
  Tree.checkToFrom_split_eq box12134_13_gram61_run box12134_13_gram61_left_eq box12134_13_gram61_right_eq box12134_13_gram62_checked box12134_13_gram67_checked

def box12134_13_gram59 : Tree 12 := .split 25 0x4031431084b9b394b8a3b4a3403143104031431040314310b0834031431043bab3a9b3944031431043bab394403143bab3a7 3 9 (50342003818983) box12134_13_gram60 box12134_13_gram61
private theorem box12134_13_gram59_checked : box12134_13_gram59.checkToFrom row12134Orientation.signs (fun _ => false) box12134_13_gram57_right = true :=
  Tree.checkToFrom_split_eq box12134_13_gram59_run box12134_13_gram59_left_eq box12134_13_gram59_right_eq box12134_13_gram60_checked box12134_13_gram61_checked

def box12134_13_gram57 : Tree 12 := .split 4 0xb394439884b9b4a9 3 10 (-50342003818984) box12134_13_gram58 box12134_13_gram59
private theorem box12134_13_gram57_checked : box12134_13_gram57.checkToFrom row12134Orientation.signs (fun _ => false) box12134_13_gram55_right = true :=
  Tree.checkToFrom_split_eq box12134_13_gram57_run box12134_13_gram57_left_eq box12134_13_gram57_right_eq box12134_13_gram58_checked box12134_13_gram59_checked

def box12134_13_gram55 : Tree 12 := .split 1 0x5398 9 10 (73001715535639) box12134_13_gram56 box12134_13_gram57
private theorem box12134_13_gram55_checked : box12134_13_gram55.checkToFrom row12134Orientation.signs (fun _ => false) box12134_13_gram54_left = true :=
  Tree.checkToFrom_split_eq box12134_13_gram55_run box12134_13_gram55_left_eq box12134_13_gram55_right_eq box12134_13_gram56_checked box12134_13_gram57_checked

private theorem box12134_13_gram68_run : box12134_13_gram54_right.bind (run row12134Orientation.signs 0 0x0) = box12134_13_gram54_right :=
  run_from_zero row12134Orientation.signs 0 box12134_13_gram54_right

private def box12134_13_gram68_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_13_gram54_right 0 0 9 10 (73001715535639) false).map Grid.toRows)
private def box12134_13_gram68_left : Option (Grid 12) := box12134_13_gram68_leftRows.map Grid.ofRows
private theorem box12134_13_gram68_left_eq : splitChild? row12134Orientation.signs box12134_13_gram54_right 0 0 9 10 (73001715535639) false = box12134_13_gram68_left := by decide +kernel

private def box12134_13_gram68_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_13_gram54_right 0 0 9 10 (73001715535639) true).map Grid.toRows)
private def box12134_13_gram68_right : Option (Grid 12) := box12134_13_gram68_rightRows.map Grid.ofRows
private theorem box12134_13_gram68_right_eq : splitChild? row12134Orientation.signs box12134_13_gram54_right 0 0 9 10 (73001715535639) true = box12134_13_gram68_right := by decide +kernel

private def box12134_13_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_13_gram68_left.bind (run row12134Orientation.signs 11 0xb4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9))).map Grid.toRows)
private def box12134_13_gram69_run0 : Option (Grid 12) := box12134_13_gram69_run0Rows.map Grid.ofRows
private theorem box12134_13_gram69_run0_eq : (box12134_13_gram68_left.bind (run row12134Orientation.signs 11 0xb4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9)) = box12134_13_gram69_run0 := by decide +kernel

private theorem box12134_13_gram69_run : box12134_13_gram68_left.bind (run row12134Orientation.signs 11 0xb4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9) = box12134_13_gram69_run0 :=
  box12134_13_gram69_run0_eq

def box12134_13_gram69 : Tree 12 := .close 11 0xb4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9
private theorem box12134_13_gram69_checked : box12134_13_gram69.checkToFrom row12134Orientation.signs (fun _ => false) box12134_13_gram68_left = true :=
  Tree.checkToFrom_close_eq box12134_13_gram69_run (by decide +kernel)

private def box12134_13_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_13_gram68_right.bind (run row12134Orientation.signs 2 0xb4a943a9))).map Grid.toRows)
private def box12134_13_gram70_run0 : Option (Grid 12) := box12134_13_gram70_run0Rows.map Grid.ofRows
private theorem box12134_13_gram70_run0_eq : (box12134_13_gram68_right.bind (run row12134Orientation.signs 2 0xb4a943a9)) = box12134_13_gram70_run0 := by decide +kernel

private theorem box12134_13_gram70_run : box12134_13_gram68_right.bind (run row12134Orientation.signs 2 0xb4a943a9) = box12134_13_gram70_run0 :=
  box12134_13_gram70_run0_eq

private def box12134_13_gram70_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_13_gram70_run0 0 0 3 10 (-50342003818984) false).map Grid.toRows)
private def box12134_13_gram70_left : Option (Grid 12) := box12134_13_gram70_leftRows.map Grid.ofRows
private theorem box12134_13_gram70_left_eq : splitChild? row12134Orientation.signs box12134_13_gram70_run0 0 0 3 10 (-50342003818984) false = box12134_13_gram70_left := by decide +kernel

private def box12134_13_gram70_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_13_gram70_run0 0 0 3 10 (-50342003818984) true).map Grid.toRows)
private def box12134_13_gram70_right : Option (Grid 12) := box12134_13_gram70_rightRows.map Grid.ofRows
private theorem box12134_13_gram70_right_eq : splitChild? row12134Orientation.signs box12134_13_gram70_run0 0 0 3 10 (-50342003818984) true = box12134_13_gram70_right := by decide +kernel

private def box12134_13_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_13_gram70_left.bind (run row12134Orientation.signs 2 0x43104031))).map Grid.toRows)
private def box12134_13_gram71_run0 : Option (Grid 12) := box12134_13_gram71_run0Rows.map Grid.ofRows
private theorem box12134_13_gram71_run0_eq : (box12134_13_gram70_left.bind (run row12134Orientation.signs 2 0x43104031)) = box12134_13_gram71_run0 := by decide +kernel

private theorem box12134_13_gram71_run : box12134_13_gram70_left.bind (run row12134Orientation.signs 2 0x43104031) = box12134_13_gram71_run0 :=
  box12134_13_gram71_run0_eq

private def box12134_13_gram71_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_13_gram71_run0 0 0 3 9 (95661427252294) false).map Grid.toRows)
private def box12134_13_gram71_left : Option (Grid 12) := box12134_13_gram71_leftRows.map Grid.ofRows
private theorem box12134_13_gram71_left_eq : splitChild? row12134Orientation.signs box12134_13_gram71_run0 0 0 3 9 (95661427252294) false = box12134_13_gram71_left := by decide +kernel

private def box12134_13_gram71_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_13_gram71_run0 0 0 3 9 (95661427252294) true).map Grid.toRows)
private def box12134_13_gram71_right : Option (Grid 12) := box12134_13_gram71_rightRows.map Grid.ofRows
private theorem box12134_13_gram71_right_eq : splitChild? row12134Orientation.signs box12134_13_gram71_run0 0 0 3 9 (95661427252294) true = box12134_13_gram71_right := by decide +kernel

private def box12134_13_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_13_gram71_left.bind (run row12134Orientation.signs 13 0x304143baa3b9b394431043b9b3a7b7949783403143a987a3a893))).map Grid.toRows)
private def box12134_13_gram72_run0 : Option (Grid 12) := box12134_13_gram72_run0Rows.map Grid.ofRows
private theorem box12134_13_gram72_run0_eq : (box12134_13_gram71_left.bind (run row12134Orientation.signs 13 0x304143baa3b9b394431043b9b3a7b7949783403143a987a3a893)) = box12134_13_gram72_run0 := by decide +kernel

private theorem box12134_13_gram72_run : box12134_13_gram71_left.bind (run row12134Orientation.signs 13 0x304143baa3b9b394431043b9b3a7b7949783403143a987a3a893) = box12134_13_gram72_run0 :=
  box12134_13_gram72_run0_eq

def box12134_13_gram72 : Tree 12 := .close 13 0x304143baa3b9b394431043b9b3a7b7949783403143a987a3a893
private theorem box12134_13_gram72_checked : box12134_13_gram72.checkToFrom row12134Orientation.signs (fun _ => false) box12134_13_gram71_left = true :=
  Tree.checkToFrom_close_eq box12134_13_gram72_run (by decide +kernel)

private def box12134_13_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_13_gram71_right.bind (run row12134Orientation.signs 32 0x907497a390a397837483a073a943a04370438740431043bab3a7b794b3947084849397837483804340318740431043bab3947084849380434031431084934031431043bab3a9b3944031431043bab39440314310b3a7b7949783403143a987a3a893))).map Grid.toRows)
private def box12134_13_gram73_run0 : Option (Grid 12) := box12134_13_gram73_run0Rows.map Grid.ofRows
private theorem box12134_13_gram73_run0_eq : (box12134_13_gram71_right.bind (run row12134Orientation.signs 32 0x907497a390a397837483a073a943a04370438740431043bab3a7b794b3947084849397837483804340318740431043bab3947084849380434031431084934031431043bab3a9b3944031431043bab39440314310b3a7b7949783403143a987a3a893)) = box12134_13_gram73_run0 := by decide +kernel

private def box12134_13_gram73_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_13_gram73_run0.bind (run row12134Orientation.signs 17 0x907497a390a397837483a073a943a04370438740431043bab3a7b794b39470848493))).map Grid.toRows)
private def box12134_13_gram73_run32 : Option (Grid 12) := box12134_13_gram73_run32Rows.map Grid.ofRows
private theorem box12134_13_gram73_run32_eq : (box12134_13_gram73_run0.bind (run row12134Orientation.signs 17 0x907497a390a397837483a073a943a04370438740431043bab3a7b794b39470848493)) = box12134_13_gram73_run32 := by decide +kernel

private theorem box12134_13_gram73_run : box12134_13_gram71_right.bind (run row12134Orientation.signs 49 0x907497a390a397837483a073a943a04370438740431043bab3a7b794b3947084849397837483804340318740431043bab3947084849380434031431084934031431043bab3a9b3944031431043bab39440314310b3a7b7949783403143a987a3a893) = box12134_13_gram73_run32 :=
  run_from_eq row12134Orientation.signs 32 17 0x907497a390a397837483a073a943a04370438740431043bab3a7b794b3947084849397837483804340318740431043bab3947084849380434031431084934031431043bab3a9b3944031431043bab39440314310b3a7b7949783403143a987a3a893 box12134_13_gram73_run0_eq (box12134_13_gram73_run32_eq)

def box12134_13_gram73 : Tree 12 := .close 49 0x907497a390a397837483a073a943a04370438740431043bab3a7b794b3947084849397837483804340318740431043bab3947084849380434031431084934031431043bab3a9b3944031431043bab39440314310b3a7b7949783403143a987a3a893
private theorem box12134_13_gram73_checked : box12134_13_gram73.checkToFrom row12134Orientation.signs (fun _ => false) box12134_13_gram71_right = true :=
  Tree.checkToFrom_close_eq box12134_13_gram73_run (by decide +kernel)

def box12134_13_gram71 : Tree 12 := .split 2 0x43104031 3 9 (95661427252294) box12134_13_gram72 box12134_13_gram73
private theorem box12134_13_gram71_checked : box12134_13_gram71.checkToFrom row12134Orientation.signs (fun _ => false) box12134_13_gram70_left = true :=
  Tree.checkToFrom_split_eq box12134_13_gram71_run box12134_13_gram71_left_eq box12134_13_gram71_right_eq box12134_13_gram72_checked box12134_13_gram73_checked

private def box12134_13_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_13_gram70_right.bind (run row12134Orientation.signs 30 0x4031431043ba40314310b765b39475a3b4a3903140315340431053984031431043bab3a9b3944031431043bab394403143104031431043a9b3a74031))).map Grid.toRows)
private def box12134_13_gram74_run0 : Option (Grid 12) := box12134_13_gram74_run0Rows.map Grid.ofRows
private theorem box12134_13_gram74_run0_eq : (box12134_13_gram70_right.bind (run row12134Orientation.signs 30 0x4031431043ba40314310b765b39475a3b4a3903140315340431053984031431043bab3a9b3944031431043bab394403143104031431043a9b3a74031)) = box12134_13_gram74_run0 := by decide +kernel

private theorem box12134_13_gram74_run : box12134_13_gram70_right.bind (run row12134Orientation.signs 30 0x4031431043ba40314310b765b39475a3b4a3903140315340431053984031431043bab3a9b3944031431043bab394403143104031431043a9b3a74031) = box12134_13_gram74_run0 :=
  box12134_13_gram74_run0_eq

private def box12134_13_gram74_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_13_gram74_run0 0 0 9 10 (95661427252294) false).map Grid.toRows)
private def box12134_13_gram74_left : Option (Grid 12) := box12134_13_gram74_leftRows.map Grid.ofRows
private theorem box12134_13_gram74_left_eq : splitChild? row12134Orientation.signs box12134_13_gram74_run0 0 0 9 10 (95661427252294) false = box12134_13_gram74_left := by decide +kernel

private def box12134_13_gram74_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_13_gram74_run0 0 0 9 10 (95661427252294) true).map Grid.toRows)
private def box12134_13_gram74_right : Option (Grid 12) := box12134_13_gram74_rightRows.map Grid.ofRows
private theorem box12134_13_gram74_right_eq : splitChild? row12134Orientation.signs box12134_13_gram74_run0 0 0 9 10 (95661427252294) true = box12134_13_gram74_right := by decide +kernel

private def box12134_13_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_13_gram74_left.bind (run row12134Orientation.signs 32 0xb076b0a4a09460746054b7a3b4a354a370436052403154a05340431043ba64b953985098b3a796b593a490a4a394b7a3b4a3a04340319580431043ba95b8b3a7b3a493a490a4a394a094b8a3b7a390a3a893a043a0414031431043a9b3a493a4a394a19391434031431043a993a44031431043a993a44031431043a993a44031431043a993a44031431043a993a440314310))).map Grid.toRows)
private def box12134_13_gram75_run0 : Option (Grid 12) := box12134_13_gram75_run0Rows.map Grid.ofRows
private theorem box12134_13_gram75_run0_eq : (box12134_13_gram74_left.bind (run row12134Orientation.signs 32 0xb076b0a4a09460746054b7a3b4a354a370436052403154a05340431043ba64b953985098b3a796b593a490a4a394b7a3b4a3a04340319580431043ba95b8b3a7b3a493a490a4a394a094b8a3b7a390a3a893a043a0414031431043a9b3a493a4a394a19391434031431043a993a44031431043a993a44031431043a993a44031431043a993a44031431043a993a440314310)) = box12134_13_gram75_run0 := by decide +kernel

private def box12134_13_gram75_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_13_gram75_run0.bind (run row12134Orientation.signs 32 0xb076b0a4a09460746054b7a3b4a354a370436052403154a05340431043ba64b953985098b3a796b593a490a4a394b7a3b4a3a04340319580431043ba95b8b3a7b3a493a490a4a394a094b8a3b7a390a3a893))).map Grid.toRows)
private def box12134_13_gram75_run32 : Option (Grid 12) := box12134_13_gram75_run32Rows.map Grid.ofRows
private theorem box12134_13_gram75_run32_eq : (box12134_13_gram75_run0.bind (run row12134Orientation.signs 32 0xb076b0a4a09460746054b7a3b4a354a370436052403154a05340431043ba64b953985098b3a796b593a490a4a394b7a3b4a3a04340319580431043ba95b8b3a7b3a493a490a4a394a094b8a3b7a390a3a893)) = box12134_13_gram75_run32 := by decide +kernel

private def box12134_13_gram75_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_13_gram75_run32.bind (run row12134Orientation.signs 9 0xb076b0a4a09460746054b7a3b4a354a37043))).map Grid.toRows)
private def box12134_13_gram75_run64 : Option (Grid 12) := box12134_13_gram75_run64Rows.map Grid.ofRows
private theorem box12134_13_gram75_run64_eq : (box12134_13_gram75_run32.bind (run row12134Orientation.signs 9 0xb076b0a4a09460746054b7a3b4a354a37043)) = box12134_13_gram75_run64 := by decide +kernel

private theorem box12134_13_gram75_run : box12134_13_gram74_left.bind (run row12134Orientation.signs 73 0xb076b0a4a09460746054b7a3b4a354a370436052403154a05340431043ba64b953985098b3a796b593a490a4a394b7a3b4a3a04340319580431043ba95b8b3a7b3a493a490a4a394a094b8a3b7a390a3a893a043a0414031431043a9b3a493a4a394a19391434031431043a993a44031431043a993a44031431043a993a44031431043a993a44031431043a993a440314310) = box12134_13_gram75_run64 :=
  run_from_eq row12134Orientation.signs 32 41 0xb076b0a4a09460746054b7a3b4a354a370436052403154a05340431043ba64b953985098b3a796b593a490a4a394b7a3b4a3a04340319580431043ba95b8b3a7b3a493a490a4a394a094b8a3b7a390a3a893a043a0414031431043a9b3a493a4a394a19391434031431043a993a44031431043a993a44031431043a993a44031431043a993a44031431043a993a440314310 box12134_13_gram75_run0_eq (run_from_eq row12134Orientation.signs 32 9 0xb076b0a4a09460746054b7a3b4a354a370436052403154a05340431043ba64b953985098b3a796b593a490a4a394b7a3b4a3a04340319580431043ba95b8b3a7b3a493a490a4a394a094b8a3b7a390a3a893 box12134_13_gram75_run32_eq (box12134_13_gram75_run64_eq))

def box12134_13_gram75 : Tree 12 := .close 73 0xb076b0a4a09460746054b7a3b4a354a370436052403154a05340431043ba64b953985098b3a796b593a490a4a394b7a3b4a3a04340319580431043ba95b8b3a7b3a493a490a4a394a094b8a3b7a390a3a893a043a0414031431043a9b3a493a4a394a19391434031431043a993a44031431043a993a44031431043a993a44031431043a993a44031431043a993a440314310
private theorem box12134_13_gram75_checked : box12134_13_gram75.checkToFrom row12134Orientation.signs (fun _ => false) box12134_13_gram74_left = true :=
  Tree.checkToFrom_close_eq box12134_13_gram75_run (by decide +kernel)

private def box12134_13_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_13_gram74_right.bind (run row12134Orientation.signs 6 0x43b9b4a9b3a793a4a3944310))).map Grid.toRows)
private def box12134_13_gram76_run0 : Option (Grid 12) := box12134_13_gram76_run0Rows.map Grid.ofRows
private theorem box12134_13_gram76_run0_eq : (box12134_13_gram74_right.bind (run row12134Orientation.signs 6 0x43b9b4a9b3a793a4a3944310)) = box12134_13_gram76_run0 := by decide +kernel

private theorem box12134_13_gram76_run : box12134_13_gram74_right.bind (run row12134Orientation.signs 6 0x43b9b4a9b3a793a4a3944310) = box12134_13_gram76_run0 :=
  box12134_13_gram76_run0_eq

def box12134_13_gram76 : Tree 12 := .close 6 0x43b9b4a9b3a793a4a3944310
private theorem box12134_13_gram76_checked : box12134_13_gram76.checkToFrom row12134Orientation.signs (fun _ => false) box12134_13_gram74_right = true :=
  Tree.checkToFrom_close_eq box12134_13_gram76_run (by decide +kernel)

def box12134_13_gram74 : Tree 12 := .split 30 0x4031431043ba40314310b765b39475a3b4a3903140315340431053984031431043bab3a9b3944031431043bab394403143104031431043a9b3a74031 9 10 (95661427252294) box12134_13_gram75 box12134_13_gram76
private theorem box12134_13_gram74_checked : box12134_13_gram74.checkToFrom row12134Orientation.signs (fun _ => false) box12134_13_gram70_right = true :=
  Tree.checkToFrom_split_eq box12134_13_gram74_run box12134_13_gram74_left_eq box12134_13_gram74_right_eq box12134_13_gram75_checked box12134_13_gram76_checked

def box12134_13_gram70 : Tree 12 := .split 2 0xb4a943a9 3 10 (-50342003818984) box12134_13_gram71 box12134_13_gram74
private theorem box12134_13_gram70_checked : box12134_13_gram70.checkToFrom row12134Orientation.signs (fun _ => false) box12134_13_gram68_right = true :=
  Tree.checkToFrom_split_eq box12134_13_gram70_run box12134_13_gram70_left_eq box12134_13_gram70_right_eq box12134_13_gram71_checked box12134_13_gram74_checked

def box12134_13_gram68 : Tree 12 := .split 0 0x0 9 10 (73001715535639) box12134_13_gram69 box12134_13_gram70
private theorem box12134_13_gram68_checked : box12134_13_gram68.checkToFrom row12134Orientation.signs (fun _ => false) box12134_13_gram54_right = true :=
  Tree.checkToFrom_split_eq box12134_13_gram68_run box12134_13_gram68_left_eq box12134_13_gram68_right_eq box12134_13_gram69_checked box12134_13_gram70_checked

def box12134_13_gram54 : Tree 12 := .split 0 0x0 3 9 (73001715535639) box12134_13_gram55 box12134_13_gram68
private theorem box12134_13_gram54_checked : box12134_13_gram54.checkToFrom row12134Orientation.signs (fun _ => false) box12134_13_gram34_right = true :=
  Tree.checkToFrom_split_eq box12134_13_gram54_run box12134_13_gram54_left_eq box12134_13_gram54_right_eq box12134_13_gram55_checked box12134_13_gram68_checked

def box12134_13_gram34 : Tree 12 := .split 2 0xb4a997a4 3 10 (-73001715535640) box12134_13_gram35 box12134_13_gram54
theorem box12134_13_gram34_checked : box12134_13_gram34.checkToFrom row12134Orientation.signs (fun _ => false) box12134_13_gram33_left = true :=
  Tree.checkToFrom_split_eq box12134_13_gram34_run box12134_13_gram34_left_eq box12134_13_gram34_right_eq box12134_13_gram35_checked box12134_13_gram54_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
