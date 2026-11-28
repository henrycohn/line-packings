module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12134Box01.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12134Box01.Bounds

/-! # Gram checks for row 12134 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box12134_1_gram39_run : box12134_1_gram1_right.bind (run row12134Orientation.signs 0 0x0) = box12134_1_gram1_right :=
  run_from_zero row12134Orientation.signs 0 box12134_1_gram1_right

private def box12134_1_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_1_gram1_right 0 0 9 10 (109603744591009) false).map Grid.toRows)
private def box12134_1_gram39_left : Option (Grid 12) := box12134_1_gram39_leftRows.map Grid.ofRows
private theorem box12134_1_gram39_left_eq : splitChild? row12134Orientation.signs box12134_1_gram1_right 0 0 9 10 (109603744591009) false = box12134_1_gram39_left := by decide +kernel

private def box12134_1_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_1_gram1_right 0 0 9 10 (109603744591009) true).map Grid.toRows)
private def box12134_1_gram39_right : Option (Grid 12) := box12134_1_gram39_rightRows.map Grid.ofRows
private theorem box12134_1_gram39_right_eq : splitChild? row12134Orientation.signs box12134_1_gram1_right 0 0 9 10 (109603744591009) true = box12134_1_gram39_right := by decide +kernel

private def box12134_1_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_1_gram39_left.bind (run row12134Orientation.signs 2 0xb4a997a4))).map Grid.toRows)
private def box12134_1_gram40_run0 : Option (Grid 12) := box12134_1_gram40_run0Rows.map Grid.ofRows
private theorem box12134_1_gram40_run0_eq : (box12134_1_gram39_left.bind (run row12134Orientation.signs 2 0xb4a997a4)) = box12134_1_gram40_run0 := by decide +kernel

private theorem box12134_1_gram40_run : box12134_1_gram39_left.bind (run row12134Orientation.signs 2 0xb4a997a4) = box12134_1_gram40_run0 :=
  box12134_1_gram40_run0_eq

private def box12134_1_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_1_gram40_run0 0 0 3 10 (-62142239410325) false).map Grid.toRows)
private def box12134_1_gram40_left : Option (Grid 12) := box12134_1_gram40_leftRows.map Grid.ofRows
private theorem box12134_1_gram40_left_eq : splitChild? row12134Orientation.signs box12134_1_gram40_run0 0 0 3 10 (-62142239410325) false = box12134_1_gram40_left := by decide +kernel

private def box12134_1_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_1_gram40_run0 0 0 3 10 (-62142239410325) true).map Grid.toRows)
private def box12134_1_gram40_right : Option (Grid 12) := box12134_1_gram40_rightRows.map Grid.ofRows
private theorem box12134_1_gram40_right_eq : splitChild? row12134Orientation.signs box12134_1_gram40_run0 0 0 3 10 (-62142239410325) true = box12134_1_gram40_right := by decide +kernel

private def box12134_1_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_1_gram40_left.bind (run row12134Orientation.signs 1 0xb3a7))).map Grid.toRows)
private def box12134_1_gram41_run0 : Option (Grid 12) := box12134_1_gram41_run0Rows.map Grid.ofRows
private theorem box12134_1_gram41_run0_eq : (box12134_1_gram40_left.bind (run row12134Orientation.signs 1 0xb3a7)) = box12134_1_gram41_run0 := by decide +kernel

private theorem box12134_1_gram41_run : box12134_1_gram40_left.bind (run row12134Orientation.signs 1 0xb3a7) = box12134_1_gram41_run0 :=
  box12134_1_gram41_run0_eq

private def box12134_1_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_1_gram41_run0 0 0 3 9 (62142239410324) false).map Grid.toRows)
private def box12134_1_gram41_left : Option (Grid 12) := box12134_1_gram41_leftRows.map Grid.ofRows
private theorem box12134_1_gram41_left_eq : splitChild? row12134Orientation.signs box12134_1_gram41_run0 0 0 3 9 (62142239410324) false = box12134_1_gram41_left := by decide +kernel

private def box12134_1_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_1_gram41_run0 0 0 3 9 (62142239410324) true).map Grid.toRows)
private def box12134_1_gram41_right : Option (Grid 12) := box12134_1_gram41_rightRows.map Grid.ofRows
private theorem box12134_1_gram41_right_eq : splitChild? row12134Orientation.signs box12134_1_gram41_run0 0 0 3 9 (62142239410324) true = box12134_1_gram41_right := by decide +kernel

private def box12134_1_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_1_gram41_left.bind (run row12134Orientation.signs 10 0xb394403143109783403143b9b39887a3a8939083))).map Grid.toRows)
private def box12134_1_gram42_run0 : Option (Grid 12) := box12134_1_gram42_run0Rows.map Grid.ofRows
private theorem box12134_1_gram42_run0_eq : (box12134_1_gram41_left.bind (run row12134Orientation.signs 10 0xb394403143109783403143b9b39887a3a8939083)) = box12134_1_gram42_run0 := by decide +kernel

private theorem box12134_1_gram42_run : box12134_1_gram41_left.bind (run row12134Orientation.signs 10 0xb394403143109783403143b9b39887a3a8939083) = box12134_1_gram42_run0 :=
  box12134_1_gram42_run0_eq

private def box12134_1_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_1_gram42_run0 0 0 9 10 (62142239410324) false).map Grid.toRows)
private def box12134_1_gram42_left : Option (Grid 12) := box12134_1_gram42_leftRows.map Grid.ofRows
private theorem box12134_1_gram42_left_eq : splitChild? row12134Orientation.signs box12134_1_gram42_run0 0 0 9 10 (62142239410324) false = box12134_1_gram42_left := by decide +kernel

private def box12134_1_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_1_gram42_run0 0 0 9 10 (62142239410324) true).map Grid.toRows)
private def box12134_1_gram42_right : Option (Grid 12) := box12134_1_gram42_rightRows.map Grid.ofRows
private theorem box12134_1_gram42_right_eq : splitChild? row12134Orientation.signs box12134_1_gram42_run0 0 0 9 10 (62142239410324) true = box12134_1_gram42_right := by decide +kernel

private def box12134_1_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_1_gram42_left.bind (run row12134Orientation.signs 18 0x304143baa3b9b3a7b765a9b4b7a975a9b4a9a9b4b39497a39580b4a997a4904340314310))).map Grid.toRows)
private def box12134_1_gram43_run0 : Option (Grid 12) := box12134_1_gram43_run0Rows.map Grid.ofRows
private theorem box12134_1_gram43_run0_eq : (box12134_1_gram42_left.bind (run row12134Orientation.signs 18 0x304143baa3b9b3a7b765a9b4b7a975a9b4a9a9b4b39497a39580b4a997a4904340314310)) = box12134_1_gram43_run0 := by decide +kernel

private theorem box12134_1_gram43_run : box12134_1_gram42_left.bind (run row12134Orientation.signs 18 0x304143baa3b9b3a7b765a9b4b7a975a9b4a9a9b4b39497a39580b4a997a4904340314310) = box12134_1_gram43_run0 :=
  box12134_1_gram43_run0_eq

def box12134_1_gram43 : Tree 12 := .close 18 0x304143baa3b9b3a7b765a9b4b7a975a9b4a9a9b4b39497a39580b4a997a4904340314310
private theorem box12134_1_gram43_checked : box12134_1_gram43.checkToFrom row12134Orientation.signs (fun _ => false) box12134_1_gram42_left = true :=
  Tree.checkToFrom_close_eq box12134_1_gram43_run (by decide +kernel)

private def box12134_1_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_1_gram42_right.bind (run row12134Orientation.signs 16 0xb3a7b794b49397838740431093ba84b9a3b9b3a9b39487a3a893b49340314310))).map Grid.toRows)
private def box12134_1_gram44_run0 : Option (Grid 12) := box12134_1_gram44_run0Rows.map Grid.ofRows
private theorem box12134_1_gram44_run0_eq : (box12134_1_gram42_right.bind (run row12134Orientation.signs 16 0xb3a7b794b49397838740431093ba84b9a3b9b3a9b39487a3a893b49340314310)) = box12134_1_gram44_run0 := by decide +kernel

private theorem box12134_1_gram44_run : box12134_1_gram42_right.bind (run row12134Orientation.signs 16 0xb3a7b794b49397838740431093ba84b9a3b9b3a9b39487a3a893b49340314310) = box12134_1_gram44_run0 :=
  box12134_1_gram44_run0_eq

def box12134_1_gram44 : Tree 12 := .close 16 0xb3a7b794b49397838740431093ba84b9a3b9b3a9b39487a3a893b49340314310
private theorem box12134_1_gram44_checked : box12134_1_gram44.checkToFrom row12134Orientation.signs (fun _ => false) box12134_1_gram42_right = true :=
  Tree.checkToFrom_close_eq box12134_1_gram44_run (by decide +kernel)

def box12134_1_gram42 : Tree 12 := .split 10 0xb394403143109783403143b9b39887a3a8939083 9 10 (62142239410324) box12134_1_gram43 box12134_1_gram44
private theorem box12134_1_gram42_checked : box12134_1_gram42.checkToFrom row12134Orientation.signs (fun _ => false) box12134_1_gram41_left = true :=
  Tree.checkToFrom_split_eq box12134_1_gram42_run box12134_1_gram42_left_eq box12134_1_gram42_right_eq box12134_1_gram43_checked box12134_1_gram44_checked

private theorem box12134_1_gram45_run : box12134_1_gram41_right.bind (run row12134Orientation.signs 0 0x0) = box12134_1_gram41_right :=
  run_from_zero row12134Orientation.signs 0 box12134_1_gram41_right

private def box12134_1_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_1_gram41_right 0 0 9 10 (62142239410324) false).map Grid.toRows)
private def box12134_1_gram45_left : Option (Grid 12) := box12134_1_gram45_leftRows.map Grid.ofRows
private theorem box12134_1_gram45_left_eq : splitChild? row12134Orientation.signs box12134_1_gram41_right 0 0 9 10 (62142239410324) false = box12134_1_gram45_left := by decide +kernel

private def box12134_1_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_1_gram41_right 0 0 9 10 (62142239410324) true).map Grid.toRows)
private def box12134_1_gram45_right : Option (Grid 12) := box12134_1_gram45_rightRows.map Grid.ofRows
private theorem box12134_1_gram45_right_eq : splitChild? row12134Orientation.signs box12134_1_gram41_right 0 0 9 10 (62142239410324) true = box12134_1_gram45_right := by decide +kernel

private def box12134_1_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_1_gram45_left.bind (run row12134Orientation.signs 17 0x93a7a397a9b49783874084b9403143bab8a9b4a9b3a9b394a89343a9a9b4b4a997a4))).map Grid.toRows)
private def box12134_1_gram46_run0 : Option (Grid 12) := box12134_1_gram46_run0Rows.map Grid.ofRows
private theorem box12134_1_gram46_run0_eq : (box12134_1_gram45_left.bind (run row12134Orientation.signs 17 0x93a7a397a9b49783874084b9403143bab8a9b4a9b3a9b394a89343a9a9b4b4a997a4)) = box12134_1_gram46_run0 := by decide +kernel

private theorem box12134_1_gram46_run : box12134_1_gram45_left.bind (run row12134Orientation.signs 17 0x93a7a397a9b49783874084b9403143bab8a9b4a9b3a9b394a89343a9a9b4b4a997a4) = box12134_1_gram46_run0 :=
  box12134_1_gram46_run0_eq

def box12134_1_gram46 : Tree 12 := .close 17 0x93a7a397a9b49783874084b9403143bab8a9b4a9b3a9b394a89343a9a9b4b4a997a4
private theorem box12134_1_gram46_checked : box12134_1_gram46.checkToFrom row12134Orientation.signs (fun _ => false) box12134_1_gram45_left = true :=
  Tree.checkToFrom_close_eq box12134_1_gram46_run (by decide +kernel)

private def box12134_1_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_1_gram45_right.bind (run row12134Orientation.signs 1 0xb4a9))).map Grid.toRows)
private def box12134_1_gram47_run0 : Option (Grid 12) := box12134_1_gram47_run0Rows.map Grid.ofRows
private theorem box12134_1_gram47_run0_eq : (box12134_1_gram45_right.bind (run row12134Orientation.signs 1 0xb4a9)) = box12134_1_gram47_run0 := by decide +kernel

private theorem box12134_1_gram47_run : box12134_1_gram45_right.bind (run row12134Orientation.signs 1 0xb4a9) = box12134_1_gram47_run0 :=
  box12134_1_gram47_run0_eq

private def box12134_1_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_1_gram47_run0 0 0 3 9 (85872992000666) false).map Grid.toRows)
private def box12134_1_gram47_left : Option (Grid 12) := box12134_1_gram47_leftRows.map Grid.ofRows
private theorem box12134_1_gram47_left_eq : splitChild? row12134Orientation.signs box12134_1_gram47_run0 0 0 3 9 (85872992000666) false = box12134_1_gram47_left := by decide +kernel

private def box12134_1_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_1_gram47_run0 0 0 3 9 (85872992000666) true).map Grid.toRows)
private def box12134_1_gram47_right : Option (Grid 12) := box12134_1_gram47_rightRows.map Grid.ofRows
private theorem box12134_1_gram47_right_eq : splitChild? row12134Orientation.signs box12134_1_gram47_run0 0 0 3 9 (85872992000666) true = box12134_1_gram47_right := by decide +kernel

private def box12134_1_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_1_gram47_left.bind (run row12134Orientation.signs 16 0x43b9b3a7b79497838740431084b9403143b9b3a7b794b394978343a987a3a893))).map Grid.toRows)
private def box12134_1_gram48_run0 : Option (Grid 12) := box12134_1_gram48_run0Rows.map Grid.ofRows
private theorem box12134_1_gram48_run0_eq : (box12134_1_gram47_left.bind (run row12134Orientation.signs 16 0x43b9b3a7b79497838740431084b9403143b9b3a7b794b394978343a987a3a893)) = box12134_1_gram48_run0 := by decide +kernel

private theorem box12134_1_gram48_run : box12134_1_gram47_left.bind (run row12134Orientation.signs 16 0x43b9b3a7b79497838740431084b9403143b9b3a7b794b394978343a987a3a893) = box12134_1_gram48_run0 :=
  box12134_1_gram48_run0_eq

def box12134_1_gram48 : Tree 12 := .close 16 0x43b9b3a7b79497838740431084b9403143b9b3a7b794b394978343a987a3a893
private theorem box12134_1_gram48_checked : box12134_1_gram48.checkToFrom row12134Orientation.signs (fun _ => false) box12134_1_gram47_left = true :=
  Tree.checkToFrom_close_eq box12134_1_gram48_run (by decide +kernel)

private theorem box12134_1_gram49_run : box12134_1_gram47_right.bind (run row12134Orientation.signs 0 0x0) = box12134_1_gram47_right :=
  run_from_zero row12134Orientation.signs 0 box12134_1_gram47_right

private def box12134_1_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_1_gram47_right 0 0 3 10 (-85872992000668) false).map Grid.toRows)
private def box12134_1_gram49_left : Option (Grid 12) := box12134_1_gram49_leftRows.map Grid.ofRows
private theorem box12134_1_gram49_left_eq : splitChild? row12134Orientation.signs box12134_1_gram47_right 0 0 3 10 (-85872992000668) false = box12134_1_gram49_left := by decide +kernel

private def box12134_1_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_1_gram47_right 0 0 3 10 (-85872992000668) true).map Grid.toRows)
private def box12134_1_gram49_right : Option (Grid 12) := box12134_1_gram49_rightRows.map Grid.ofRows
private theorem box12134_1_gram49_right_eq : splitChild? row12134Orientation.signs box12134_1_gram47_right 0 0 3 10 (-85872992000668) true = box12134_1_gram49_right := by decide +kernel

private def box12134_1_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_1_gram49_left.bind (run row12134Orientation.signs 7 0x304143b9b3a7b794978387a3a893))).map Grid.toRows)
private def box12134_1_gram50_run0 : Option (Grid 12) := box12134_1_gram50_run0Rows.map Grid.ofRows
private theorem box12134_1_gram50_run0_eq : (box12134_1_gram49_left.bind (run row12134Orientation.signs 7 0x304143b9b3a7b794978387a3a893)) = box12134_1_gram50_run0 := by decide +kernel

private theorem box12134_1_gram50_run : box12134_1_gram49_left.bind (run row12134Orientation.signs 7 0x304143b9b3a7b794978387a3a893) = box12134_1_gram50_run0 :=
  box12134_1_gram50_run0_eq

def box12134_1_gram50 : Tree 12 := .close 7 0x304143b9b3a7b794978387a3a893
private theorem box12134_1_gram50_checked : box12134_1_gram50.checkToFrom row12134Orientation.signs (fun _ => false) box12134_1_gram49_left = true :=
  Tree.checkToFrom_close_eq box12134_1_gram50_run (by decide +kernel)

private def box12134_1_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_1_gram49_right.bind (run row12134Orientation.signs 7 0x304143b9b3a7b794978387a3a893))).map Grid.toRows)
private def box12134_1_gram51_run0 : Option (Grid 12) := box12134_1_gram51_run0Rows.map Grid.ofRows
private theorem box12134_1_gram51_run0_eq : (box12134_1_gram49_right.bind (run row12134Orientation.signs 7 0x304143b9b3a7b794978387a3a893)) = box12134_1_gram51_run0 := by decide +kernel

private theorem box12134_1_gram51_run : box12134_1_gram49_right.bind (run row12134Orientation.signs 7 0x304143b9b3a7b794978387a3a893) = box12134_1_gram51_run0 :=
  box12134_1_gram51_run0_eq

def box12134_1_gram51 : Tree 12 := .close 7 0x304143b9b3a7b794978387a3a893
private theorem box12134_1_gram51_checked : box12134_1_gram51.checkToFrom row12134Orientation.signs (fun _ => false) box12134_1_gram49_right = true :=
  Tree.checkToFrom_close_eq box12134_1_gram51_run (by decide +kernel)

def box12134_1_gram49 : Tree 12 := .split 0 0x0 3 10 (-85872992000668) box12134_1_gram50 box12134_1_gram51
private theorem box12134_1_gram49_checked : box12134_1_gram49.checkToFrom row12134Orientation.signs (fun _ => false) box12134_1_gram47_right = true :=
  Tree.checkToFrom_split_eq box12134_1_gram49_run box12134_1_gram49_left_eq box12134_1_gram49_right_eq box12134_1_gram50_checked box12134_1_gram51_checked

def box12134_1_gram47 : Tree 12 := .split 1 0xb4a9 3 9 (85872992000666) box12134_1_gram48 box12134_1_gram49
private theorem box12134_1_gram47_checked : box12134_1_gram47.checkToFrom row12134Orientation.signs (fun _ => false) box12134_1_gram45_right = true :=
  Tree.checkToFrom_split_eq box12134_1_gram47_run box12134_1_gram47_left_eq box12134_1_gram47_right_eq box12134_1_gram48_checked box12134_1_gram49_checked

def box12134_1_gram45 : Tree 12 := .split 0 0x0 9 10 (62142239410324) box12134_1_gram46 box12134_1_gram47
private theorem box12134_1_gram45_checked : box12134_1_gram45.checkToFrom row12134Orientation.signs (fun _ => false) box12134_1_gram41_right = true :=
  Tree.checkToFrom_split_eq box12134_1_gram45_run box12134_1_gram45_left_eq box12134_1_gram45_right_eq box12134_1_gram46_checked box12134_1_gram47_checked

def box12134_1_gram41 : Tree 12 := .split 1 0xb3a7 3 9 (62142239410324) box12134_1_gram42 box12134_1_gram45
private theorem box12134_1_gram41_checked : box12134_1_gram41.checkToFrom row12134Orientation.signs (fun _ => false) box12134_1_gram40_left = true :=
  Tree.checkToFrom_split_eq box12134_1_gram41_run box12134_1_gram41_left_eq box12134_1_gram41_right_eq box12134_1_gram42_checked box12134_1_gram45_checked

private def box12134_1_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_1_gram40_right.bind (run row12134Orientation.signs 1 0xb3a7))).map Grid.toRows)
private def box12134_1_gram52_run0 : Option (Grid 12) := box12134_1_gram52_run0Rows.map Grid.ofRows
private theorem box12134_1_gram52_run0_eq : (box12134_1_gram40_right.bind (run row12134Orientation.signs 1 0xb3a7)) = box12134_1_gram52_run0 := by decide +kernel

private theorem box12134_1_gram52_run : box12134_1_gram40_right.bind (run row12134Orientation.signs 1 0xb3a7) = box12134_1_gram52_run0 :=
  box12134_1_gram52_run0_eq

private def box12134_1_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_1_gram52_run0 0 0 3 9 (62142239410324) false).map Grid.toRows)
private def box12134_1_gram52_left : Option (Grid 12) := box12134_1_gram52_leftRows.map Grid.ofRows
private theorem box12134_1_gram52_left_eq : splitChild? row12134Orientation.signs box12134_1_gram52_run0 0 0 3 9 (62142239410324) false = box12134_1_gram52_left := by decide +kernel

private def box12134_1_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_1_gram52_run0 0 0 3 9 (62142239410324) true).map Grid.toRows)
private def box12134_1_gram52_right : Option (Grid 12) := box12134_1_gram52_rightRows.map Grid.ofRows
private theorem box12134_1_gram52_right_eq : splitChild? row12134Orientation.signs box12134_1_gram52_run0 0 0 3 9 (62142239410324) true = box12134_1_gram52_right := by decide +kernel

private def box12134_1_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_1_gram52_left.bind (run row12134Orientation.signs 14 0xb3944031431043bab3944031431043bab39440314310403143b9b398))).map Grid.toRows)
private def box12134_1_gram53_run0 : Option (Grid 12) := box12134_1_gram53_run0Rows.map Grid.ofRows
private theorem box12134_1_gram53_run0_eq : (box12134_1_gram52_left.bind (run row12134Orientation.signs 14 0xb3944031431043bab3944031431043bab39440314310403143b9b398)) = box12134_1_gram53_run0 := by decide +kernel

private theorem box12134_1_gram53_run : box12134_1_gram52_left.bind (run row12134Orientation.signs 14 0xb3944031431043bab3944031431043bab39440314310403143b9b398) = box12134_1_gram53_run0 :=
  box12134_1_gram53_run0_eq

private def box12134_1_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_1_gram53_run0 0 0 9 10 (62142239410324) false).map Grid.toRows)
private def box12134_1_gram53_left : Option (Grid 12) := box12134_1_gram53_leftRows.map Grid.ofRows
private theorem box12134_1_gram53_left_eq : splitChild? row12134Orientation.signs box12134_1_gram53_run0 0 0 9 10 (62142239410324) false = box12134_1_gram53_left := by decide +kernel

private def box12134_1_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_1_gram53_run0 0 0 9 10 (62142239410324) true).map Grid.toRows)
private def box12134_1_gram53_right : Option (Grid 12) := box12134_1_gram53_rightRows.map Grid.ofRows
private theorem box12134_1_gram53_right_eq : splitChild? row12134Orientation.signs box12134_1_gram53_run0 0 0 9 10 (62142239410324) true = box12134_1_gram53_right := by decide +kernel

private def box12134_1_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_1_gram53_left.bind (run row12134Orientation.signs 32 0xb3a7a385a894b75384b9b4a953a995b853a8b398a9b4b894a894b7a3a8938493958084b9b4a9a9b4b894b39490439031431084b9b4a95398b8a38493914340314310))).map Grid.toRows)
private def box12134_1_gram54_run0 : Option (Grid 12) := box12134_1_gram54_run0Rows.map Grid.ofRows
private theorem box12134_1_gram54_run0_eq : (box12134_1_gram53_left.bind (run row12134Orientation.signs 32 0xb3a7a385a894b75384b9b4a953a995b853a8b398a9b4b894a894b7a3a8938493958084b9b4a9a9b4b894b39490439031431084b9b4a95398b8a38493914340314310)) = box12134_1_gram54_run0 := by decide +kernel

private def box12134_1_gram54_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_1_gram54_run0.bind (run row12134Orientation.signs 1 0xb3a7))).map Grid.toRows)
private def box12134_1_gram54_run32 : Option (Grid 12) := box12134_1_gram54_run32Rows.map Grid.ofRows
private theorem box12134_1_gram54_run32_eq : (box12134_1_gram54_run0.bind (run row12134Orientation.signs 1 0xb3a7)) = box12134_1_gram54_run32 := by decide +kernel

private theorem box12134_1_gram54_run : box12134_1_gram53_left.bind (run row12134Orientation.signs 33 0xb3a7a385a894b75384b9b4a953a995b853a8b398a9b4b894a894b7a3a8938493958084b9b4a9a9b4b894b39490439031431084b9b4a95398b8a38493914340314310) = box12134_1_gram54_run32 :=
  run_from_eq row12134Orientation.signs 32 1 0xb3a7a385a894b75384b9b4a953a995b853a8b398a9b4b894a894b7a3a8938493958084b9b4a9a9b4b894b39490439031431084b9b4a95398b8a38493914340314310 box12134_1_gram54_run0_eq (box12134_1_gram54_run32_eq)

def box12134_1_gram54 : Tree 12 := .close 33 0xb3a7a385a894b75384b9b4a953a995b853a8b398a9b4b894a894b7a3a8938493958084b9b4a9a9b4b894b39490439031431084b9b4a95398b8a38493914340314310
private theorem box12134_1_gram54_checked : box12134_1_gram54.checkToFrom row12134Orientation.signs (fun _ => false) box12134_1_gram53_left = true :=
  Tree.checkToFrom_close_eq box12134_1_gram54_run (by decide +kernel)

private def box12134_1_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_1_gram53_right.bind (run row12134Orientation.signs 3 0x431040314310))).map Grid.toRows)
private def box12134_1_gram55_run0 : Option (Grid 12) := box12134_1_gram55_run0Rows.map Grid.ofRows
private theorem box12134_1_gram55_run0_eq : (box12134_1_gram53_right.bind (run row12134Orientation.signs 3 0x431040314310)) = box12134_1_gram55_run0 := by decide +kernel

private theorem box12134_1_gram55_run : box12134_1_gram53_right.bind (run row12134Orientation.signs 3 0x431040314310) = box12134_1_gram55_run0 :=
  box12134_1_gram55_run0_eq

private def box12134_1_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_1_gram55_run0 0 0 3 10 (-38411486819983) false).map Grid.toRows)
private def box12134_1_gram55_left : Option (Grid 12) := box12134_1_gram55_leftRows.map Grid.ofRows
private theorem box12134_1_gram55_left_eq : splitChild? row12134Orientation.signs box12134_1_gram55_run0 0 0 3 10 (-38411486819983) false = box12134_1_gram55_left := by decide +kernel

private def box12134_1_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_1_gram55_run0 0 0 3 10 (-38411486819983) true).map Grid.toRows)
private def box12134_1_gram55_right : Option (Grid 12) := box12134_1_gram55_rightRows.map Grid.ofRows
private theorem box12134_1_gram55_right_eq : splitChild? row12134Orientation.signs box12134_1_gram55_run0 0 0 3 10 (-38411486819983) true = box12134_1_gram55_right := by decide +kernel

private def box12134_1_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_1_gram55_left.bind (run row12134Orientation.signs 3 0xa3b9b3a7b7a3))).map Grid.toRows)
private def box12134_1_gram56_run0 : Option (Grid 12) := box12134_1_gram56_run0Rows.map Grid.ofRows
private theorem box12134_1_gram56_run0_eq : (box12134_1_gram55_left.bind (run row12134Orientation.signs 3 0xa3b9b3a7b7a3)) = box12134_1_gram56_run0 := by decide +kernel

private theorem box12134_1_gram56_run : box12134_1_gram55_left.bind (run row12134Orientation.signs 3 0xa3b9b3a7b7a3) = box12134_1_gram56_run0 :=
  box12134_1_gram56_run0_eq

def box12134_1_gram56 : Tree 12 := .close 3 0xa3b9b3a7b7a3
private theorem box12134_1_gram56_checked : box12134_1_gram56.checkToFrom row12134Orientation.signs (fun _ => false) box12134_1_gram55_left = true :=
  Tree.checkToFrom_close_eq box12134_1_gram56_run (by decide +kernel)

private def box12134_1_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_1_gram55_right.bind (run row12134Orientation.signs 20 0x80b4b08480434031431084b9b076b0a4b894b7a3b4a384937043403143ba84b9b3a7b3a4b8a3b4a3))).map Grid.toRows)
private def box12134_1_gram57_run0 : Option (Grid 12) := box12134_1_gram57_run0Rows.map Grid.ofRows
private theorem box12134_1_gram57_run0_eq : (box12134_1_gram55_right.bind (run row12134Orientation.signs 20 0x80b4b08480434031431084b9b076b0a4b894b7a3b4a384937043403143ba84b9b3a7b3a4b8a3b4a3)) = box12134_1_gram57_run0 := by decide +kernel

private theorem box12134_1_gram57_run : box12134_1_gram55_right.bind (run row12134Orientation.signs 20 0x80b4b08480434031431084b9b076b0a4b894b7a3b4a384937043403143ba84b9b3a7b3a4b8a3b4a3) = box12134_1_gram57_run0 :=
  box12134_1_gram57_run0_eq

def box12134_1_gram57 : Tree 12 := .close 20 0x80b4b08480434031431084b9b076b0a4b894b7a3b4a384937043403143ba84b9b3a7b3a4b8a3b4a3
private theorem box12134_1_gram57_checked : box12134_1_gram57.checkToFrom row12134Orientation.signs (fun _ => false) box12134_1_gram55_right = true :=
  Tree.checkToFrom_close_eq box12134_1_gram57_run (by decide +kernel)

def box12134_1_gram55 : Tree 12 := .split 3 0x431040314310 3 10 (-38411486819983) box12134_1_gram56 box12134_1_gram57
private theorem box12134_1_gram55_checked : box12134_1_gram55.checkToFrom row12134Orientation.signs (fun _ => false) box12134_1_gram53_right = true :=
  Tree.checkToFrom_split_eq box12134_1_gram55_run box12134_1_gram55_left_eq box12134_1_gram55_right_eq box12134_1_gram56_checked box12134_1_gram57_checked

def box12134_1_gram53 : Tree 12 := .split 14 0xb3944031431043bab3944031431043bab39440314310403143b9b398 9 10 (62142239410324) box12134_1_gram54 box12134_1_gram55
private theorem box12134_1_gram53_checked : box12134_1_gram53.checkToFrom row12134Orientation.signs (fun _ => false) box12134_1_gram52_left = true :=
  Tree.checkToFrom_split_eq box12134_1_gram53_run box12134_1_gram53_left_eq box12134_1_gram53_right_eq box12134_1_gram54_checked box12134_1_gram55_checked

private theorem box12134_1_gram58_run : box12134_1_gram52_right.bind (run row12134Orientation.signs 0 0x0) = box12134_1_gram52_right :=
  run_from_zero row12134Orientation.signs 0 box12134_1_gram52_right

private def box12134_1_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_1_gram52_right 0 0 9 10 (62142239410324) false).map Grid.toRows)
private def box12134_1_gram58_left : Option (Grid 12) := box12134_1_gram58_leftRows.map Grid.ofRows
private theorem box12134_1_gram58_left_eq : splitChild? row12134Orientation.signs box12134_1_gram52_right 0 0 9 10 (62142239410324) false = box12134_1_gram58_left := by decide +kernel

private def box12134_1_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_1_gram52_right 0 0 9 10 (62142239410324) true).map Grid.toRows)
private def box12134_1_gram58_right : Option (Grid 12) := box12134_1_gram58_rightRows.map Grid.ofRows
private theorem box12134_1_gram58_right_eq : splitChild? row12134Orientation.signs box12134_1_gram52_right 0 0 9 10 (62142239410324) true = box12134_1_gram58_right := by decide +kernel

private def box12134_1_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_1_gram58_left.bind (run row12134Orientation.signs 21 0x304143bab3a7b794b394a39497838740431084b9a9b440314310b4a943a9a9b44031b4a943a9a9b4b4a9))).map Grid.toRows)
private def box12134_1_gram59_run0 : Option (Grid 12) := box12134_1_gram59_run0Rows.map Grid.ofRows
private theorem box12134_1_gram59_run0_eq : (box12134_1_gram58_left.bind (run row12134Orientation.signs 21 0x304143bab3a7b794b394a39497838740431084b9a9b440314310b4a943a9a9b44031b4a943a9a9b4b4a9)) = box12134_1_gram59_run0 := by decide +kernel

private theorem box12134_1_gram59_run : box12134_1_gram58_left.bind (run row12134Orientation.signs 21 0x304143bab3a7b794b394a39497838740431084b9a9b440314310b4a943a9a9b44031b4a943a9a9b4b4a9) = box12134_1_gram59_run0 :=
  box12134_1_gram59_run0_eq

def box12134_1_gram59 : Tree 12 := .close 21 0x304143bab3a7b794b394a39497838740431084b9a9b440314310b4a943a9a9b44031b4a943a9a9b4b4a9
private theorem box12134_1_gram59_checked : box12134_1_gram59.checkToFrom row12134Orientation.signs (fun _ => false) box12134_1_gram58_left = true :=
  Tree.checkToFrom_close_eq box12134_1_gram59_run (by decide +kernel)

private def box12134_1_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_1_gram58_right.bind (run row12134Orientation.signs 32 0x431043bab3a7b3a4b794a394b4a3978340318740431043ba84b9b3a7b3a4b794b394a394b8a3b4a39783403187404310a3948493403143104031431043bab3a9b394403143104031b4a943a9))).map Grid.toRows)
private def box12134_1_gram60_run0 : Option (Grid 12) := box12134_1_gram60_run0Rows.map Grid.ofRows
private theorem box12134_1_gram60_run0_eq : (box12134_1_gram58_right.bind (run row12134Orientation.signs 32 0x431043bab3a7b3a4b794a394b4a3978340318740431043ba84b9b3a7b3a4b794b394a394b8a3b4a39783403187404310a3948493403143104031431043bab3a9b394403143104031b4a943a9)) = box12134_1_gram60_run0 := by decide +kernel

private def box12134_1_gram60_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_1_gram60_run0.bind (run row12134Orientation.signs 6 0x431043bab3a7b3a4b794a394))).map Grid.toRows)
private def box12134_1_gram60_run32 : Option (Grid 12) := box12134_1_gram60_run32Rows.map Grid.ofRows
private theorem box12134_1_gram60_run32_eq : (box12134_1_gram60_run0.bind (run row12134Orientation.signs 6 0x431043bab3a7b3a4b794a394)) = box12134_1_gram60_run32 := by decide +kernel

private theorem box12134_1_gram60_run : box12134_1_gram58_right.bind (run row12134Orientation.signs 38 0x431043bab3a7b3a4b794a394b4a3978340318740431043ba84b9b3a7b3a4b794b394a394b8a3b4a39783403187404310a3948493403143104031431043bab3a9b394403143104031b4a943a9) = box12134_1_gram60_run32 :=
  run_from_eq row12134Orientation.signs 32 6 0x431043bab3a7b3a4b794a394b4a3978340318740431043ba84b9b3a7b3a4b794b394a394b8a3b4a39783403187404310a3948493403143104031431043bab3a9b394403143104031b4a943a9 box12134_1_gram60_run0_eq (box12134_1_gram60_run32_eq)

def box12134_1_gram60 : Tree 12 := .close 38 0x431043bab3a7b3a4b794a394b4a3978340318740431043ba84b9b3a7b3a4b794b394a394b8a3b4a39783403187404310a3948493403143104031431043bab3a9b394403143104031b4a943a9
private theorem box12134_1_gram60_checked : box12134_1_gram60.checkToFrom row12134Orientation.signs (fun _ => false) box12134_1_gram58_right = true :=
  Tree.checkToFrom_close_eq box12134_1_gram60_run (by decide +kernel)

def box12134_1_gram58 : Tree 12 := .split 0 0x0 9 10 (62142239410324) box12134_1_gram59 box12134_1_gram60
private theorem box12134_1_gram58_checked : box12134_1_gram58.checkToFrom row12134Orientation.signs (fun _ => false) box12134_1_gram52_right = true :=
  Tree.checkToFrom_split_eq box12134_1_gram58_run box12134_1_gram58_left_eq box12134_1_gram58_right_eq box12134_1_gram59_checked box12134_1_gram60_checked

def box12134_1_gram52 : Tree 12 := .split 1 0xb3a7 3 9 (62142239410324) box12134_1_gram53 box12134_1_gram58
private theorem box12134_1_gram52_checked : box12134_1_gram52.checkToFrom row12134Orientation.signs (fun _ => false) box12134_1_gram40_right = true :=
  Tree.checkToFrom_split_eq box12134_1_gram52_run box12134_1_gram52_left_eq box12134_1_gram52_right_eq box12134_1_gram53_checked box12134_1_gram58_checked

def box12134_1_gram40 : Tree 12 := .split 2 0xb4a997a4 3 10 (-62142239410325) box12134_1_gram41 box12134_1_gram52
private theorem box12134_1_gram40_checked : box12134_1_gram40.checkToFrom row12134Orientation.signs (fun _ => false) box12134_1_gram39_left = true :=
  Tree.checkToFrom_split_eq box12134_1_gram40_run box12134_1_gram40_left_eq box12134_1_gram40_right_eq box12134_1_gram41_checked box12134_1_gram52_checked

private def box12134_1_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_1_gram39_right.bind (run row12134Orientation.signs 1 0x91a4))).map Grid.toRows)
private def box12134_1_gram61_run0 : Option (Grid 12) := box12134_1_gram61_run0Rows.map Grid.ofRows
private theorem box12134_1_gram61_run0_eq : (box12134_1_gram39_right.bind (run row12134Orientation.signs 1 0x91a4)) = box12134_1_gram61_run0 := by decide +kernel

private theorem box12134_1_gram61_run : box12134_1_gram39_right.bind (run row12134Orientation.signs 1 0x91a4) = box12134_1_gram61_run0 :=
  box12134_1_gram61_run0_eq

private def box12134_1_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_1_gram61_run0 0 0 3 10 (-62142239410325) false).map Grid.toRows)
private def box12134_1_gram61_left : Option (Grid 12) := box12134_1_gram61_leftRows.map Grid.ofRows
private theorem box12134_1_gram61_left_eq : splitChild? row12134Orientation.signs box12134_1_gram61_run0 0 0 3 10 (-62142239410325) false = box12134_1_gram61_left := by decide +kernel

private def box12134_1_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_1_gram61_run0 0 0 3 10 (-62142239410325) true).map Grid.toRows)
private def box12134_1_gram61_right : Option (Grid 12) := box12134_1_gram61_rightRows.map Grid.ofRows
private theorem box12134_1_gram61_right_eq : splitChild? row12134Orientation.signs box12134_1_gram61_run0 0 0 3 10 (-62142239410325) true = box12134_1_gram61_right := by decide +kernel

private theorem box12134_1_gram62_run : box12134_1_gram61_left.bind (run row12134Orientation.signs 0 0x0) = box12134_1_gram61_left :=
  run_from_zero row12134Orientation.signs 0 box12134_1_gram61_left

private def box12134_1_gram62_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_1_gram61_left 0 0 9 10 (157065249771694) false).map Grid.toRows)
private def box12134_1_gram62_left : Option (Grid 12) := box12134_1_gram62_leftRows.map Grid.ofRows
private theorem box12134_1_gram62_left_eq : splitChild? row12134Orientation.signs box12134_1_gram61_left 0 0 9 10 (157065249771694) false = box12134_1_gram62_left := by decide +kernel

private def box12134_1_gram62_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_1_gram61_left 0 0 9 10 (157065249771694) true).map Grid.toRows)
private def box12134_1_gram62_right : Option (Grid 12) := box12134_1_gram62_rightRows.map Grid.ofRows
private theorem box12134_1_gram62_right_eq : splitChild? row12134Orientation.signs box12134_1_gram61_left 0 0 9 10 (157065249771694) true = box12134_1_gram62_right := by decide +kernel

private def box12134_1_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_1_gram62_left.bind (run row12134Orientation.signs 2 0x97bab4a9))).map Grid.toRows)
private def box12134_1_gram63_run0 : Option (Grid 12) := box12134_1_gram63_run0Rows.map Grid.ofRows
private theorem box12134_1_gram63_run0_eq : (box12134_1_gram62_left.bind (run row12134Orientation.signs 2 0x97bab4a9)) = box12134_1_gram63_run0 := by decide +kernel

private theorem box12134_1_gram63_run : box12134_1_gram62_left.bind (run row12134Orientation.signs 2 0x97bab4a9) = box12134_1_gram63_run0 :=
  box12134_1_gram63_run0_eq

private def box12134_1_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_1_gram63_run0 0 0 3 9 (62142239410324) false).map Grid.toRows)
private def box12134_1_gram63_left : Option (Grid 12) := box12134_1_gram63_leftRows.map Grid.ofRows
private theorem box12134_1_gram63_left_eq : splitChild? row12134Orientation.signs box12134_1_gram63_run0 0 0 3 9 (62142239410324) false = box12134_1_gram63_left := by decide +kernel

private def box12134_1_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_1_gram63_run0 0 0 3 9 (62142239410324) true).map Grid.toRows)
private def box12134_1_gram63_right : Option (Grid 12) := box12134_1_gram63_rightRows.map Grid.ofRows
private theorem box12134_1_gram63_right_eq : splitChild? row12134Orientation.signs box12134_1_gram63_run0 0 0 3 9 (62142239410324) true = box12134_1_gram63_right := by decide +kernel

private def box12134_1_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_1_gram63_left.bind (run row12134Orientation.signs 2 0xb3985398))).map Grid.toRows)
private def box12134_1_gram64_run0 : Option (Grid 12) := box12134_1_gram64_run0Rows.map Grid.ofRows
private theorem box12134_1_gram64_run0_eq : (box12134_1_gram63_left.bind (run row12134Orientation.signs 2 0xb3985398)) = box12134_1_gram64_run0 := by decide +kernel

private theorem box12134_1_gram64_run : box12134_1_gram63_left.bind (run row12134Orientation.signs 2 0xb3985398) = box12134_1_gram64_run0 :=
  box12134_1_gram64_run0_eq

private def box12134_1_gram64_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_1_gram64_run0 0 0 3 10 (-85872992000668) false).map Grid.toRows)
private def box12134_1_gram64_left : Option (Grid 12) := box12134_1_gram64_leftRows.map Grid.ofRows
private theorem box12134_1_gram64_left_eq : splitChild? row12134Orientation.signs box12134_1_gram64_run0 0 0 3 10 (-85872992000668) false = box12134_1_gram64_left := by decide +kernel

private def box12134_1_gram64_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_1_gram64_run0 0 0 3 10 (-85872992000668) true).map Grid.toRows)
private def box12134_1_gram64_right : Option (Grid 12) := box12134_1_gram64_rightRows.map Grid.ofRows
private theorem box12134_1_gram64_right_eq : splitChild? row12134Orientation.signs box12134_1_gram64_run0 0 0 3 10 (-85872992000668) true = box12134_1_gram64_right := by decide +kernel

private def box12134_1_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_1_gram64_left.bind (run row12134Orientation.signs 32 0xb1a993a7a197917497a3978393bab39487a3a893439193ba43bab1a4b39491749783439193ba43bab3949174978393ba43bab39487a3a89393ba43bab39493ba43bab39493ba43bab39443bab39443bab39443ba91a4b394a183817343bab3a787a3a893))).map Grid.toRows)
private def box12134_1_gram65_run0 : Option (Grid 12) := box12134_1_gram65_run0Rows.map Grid.ofRows
private theorem box12134_1_gram65_run0_eq : (box12134_1_gram64_left.bind (run row12134Orientation.signs 32 0xb1a993a7a197917497a3978393bab39487a3a893439193ba43bab1a4b39491749783439193ba43bab3949174978393ba43bab39487a3a89393ba43bab39493ba43bab39493ba43bab39443bab39443bab39443ba91a4b394a183817343bab3a787a3a893)) = box12134_1_gram65_run0 := by decide +kernel

private def box12134_1_gram65_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_1_gram65_run0.bind (run row12134Orientation.signs 18 0xb1a993a7a197917497a3978393bab39487a3a893439193ba43bab1a4b394917497834391))).map Grid.toRows)
private def box12134_1_gram65_run32 : Option (Grid 12) := box12134_1_gram65_run32Rows.map Grid.ofRows
private theorem box12134_1_gram65_run32_eq : (box12134_1_gram65_run0.bind (run row12134Orientation.signs 18 0xb1a993a7a197917497a3978393bab39487a3a893439193ba43bab1a4b394917497834391)) = box12134_1_gram65_run32 := by decide +kernel

private theorem box12134_1_gram65_run : box12134_1_gram64_left.bind (run row12134Orientation.signs 50 0xb1a993a7a197917497a3978393bab39487a3a893439193ba43bab1a4b39491749783439193ba43bab3949174978393ba43bab39487a3a89393ba43bab39493ba43bab39493ba43bab39443bab39443bab39443ba91a4b394a183817343bab3a787a3a893) = box12134_1_gram65_run32 :=
  run_from_eq row12134Orientation.signs 32 18 0xb1a993a7a197917497a3978393bab39487a3a893439193ba43bab1a4b39491749783439193ba43bab3949174978393ba43bab39487a3a89393ba43bab39493ba43bab39493ba43bab39443bab39443bab39443ba91a4b394a183817343bab3a787a3a893 box12134_1_gram65_run0_eq (box12134_1_gram65_run32_eq)

private def box12134_1_gram65_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_1_gram65_run32 0 0 9 10 (133334497181351) false).map Grid.toRows)
private def box12134_1_gram65_left : Option (Grid 12) := box12134_1_gram65_leftRows.map Grid.ofRows
private theorem box12134_1_gram65_left_eq : splitChild? row12134Orientation.signs box12134_1_gram65_run32 0 0 9 10 (133334497181351) false = box12134_1_gram65_left := by decide +kernel

private def box12134_1_gram65_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_1_gram65_run32 0 0 9 10 (133334497181351) true).map Grid.toRows)
private def box12134_1_gram65_right : Option (Grid 12) := box12134_1_gram65_rightRows.map Grid.ofRows
private theorem box12134_1_gram65_right_eq : splitChild? row12134Orientation.signs box12134_1_gram65_run32 0 0 9 10 (133334497181351) true = box12134_1_gram65_right := by decide +kernel

private def box12134_1_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_1_gram65_left.bind (run row12134Orientation.signs 4 0xa39797a4a9b3b3a1))).map Grid.toRows)
private def box12134_1_gram66_run0 : Option (Grid 12) := box12134_1_gram66_run0Rows.map Grid.ofRows
private theorem box12134_1_gram66_run0_eq : (box12134_1_gram65_left.bind (run row12134Orientation.signs 4 0xa39797a4a9b3b3a1)) = box12134_1_gram66_run0 := by decide +kernel

private theorem box12134_1_gram66_run : box12134_1_gram65_left.bind (run row12134Orientation.signs 4 0xa39797a4a9b3b3a1) = box12134_1_gram66_run0 :=
  box12134_1_gram66_run0_eq

def box12134_1_gram66 : Tree 12 := .close 4 0xa39797a4a9b3b3a1
private theorem box12134_1_gram66_checked : box12134_1_gram66.checkToFrom row12134Orientation.signs (fun _ => false) box12134_1_gram65_left = true :=
  Tree.checkToFrom_close_eq box12134_1_gram66_run (by decide +kernel)

private def box12134_1_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_1_gram65_right.bind (run row12134Orientation.signs 3 0x91a797a3a193))).map Grid.toRows)
private def box12134_1_gram67_run0 : Option (Grid 12) := box12134_1_gram67_run0Rows.map Grid.ofRows
private theorem box12134_1_gram67_run0_eq : (box12134_1_gram65_right.bind (run row12134Orientation.signs 3 0x91a797a3a193)) = box12134_1_gram67_run0 := by decide +kernel

private theorem box12134_1_gram67_run : box12134_1_gram65_right.bind (run row12134Orientation.signs 3 0x91a797a3a193) = box12134_1_gram67_run0 :=
  box12134_1_gram67_run0_eq

def box12134_1_gram67 : Tree 12 := .close 3 0x91a797a3a193
private theorem box12134_1_gram67_checked : box12134_1_gram67.checkToFrom row12134Orientation.signs (fun _ => false) box12134_1_gram65_right = true :=
  Tree.checkToFrom_close_eq box12134_1_gram67_run (by decide +kernel)

def box12134_1_gram65 : Tree 12 := .split 50 0xb1a993a7a197917497a3978393bab39487a3a893439193ba43bab1a4b39491749783439193ba43bab3949174978393ba43bab39487a3a89393ba43bab39493ba43bab39493ba43bab39443bab39443bab39443ba91a4b394a183817343bab3a787a3a893 9 10 (133334497181351) box12134_1_gram66 box12134_1_gram67
private theorem box12134_1_gram65_checked : box12134_1_gram65.checkToFrom row12134Orientation.signs (fun _ => false) box12134_1_gram64_left = true :=
  Tree.checkToFrom_split_eq box12134_1_gram65_run box12134_1_gram65_left_eq box12134_1_gram65_right_eq box12134_1_gram66_checked box12134_1_gram67_checked

private def box12134_1_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_1_gram64_right.bind (run row12134Orientation.signs 11 0xb3a9a9b393bab3944310403143ba43a9b3a7b76575a3))).map Grid.toRows)
private def box12134_1_gram68_run0 : Option (Grid 12) := box12134_1_gram68_run0Rows.map Grid.ofRows
private theorem box12134_1_gram68_run0_eq : (box12134_1_gram64_right.bind (run row12134Orientation.signs 11 0xb3a9a9b393bab3944310403143ba43a9b3a7b76575a3)) = box12134_1_gram68_run0 := by decide +kernel

private theorem box12134_1_gram68_run : box12134_1_gram64_right.bind (run row12134Orientation.signs 11 0xb3a9a9b393bab3944310403143ba43a9b3a7b76575a3) = box12134_1_gram68_run0 :=
  box12134_1_gram68_run0_eq

def box12134_1_gram68 : Tree 12 := .close 11 0xb3a9a9b393bab3944310403143ba43a9b3a7b76575a3
private theorem box12134_1_gram68_checked : box12134_1_gram68.checkToFrom row12134Orientation.signs (fun _ => false) box12134_1_gram64_right = true :=
  Tree.checkToFrom_close_eq box12134_1_gram68_run (by decide +kernel)

def box12134_1_gram64 : Tree 12 := .split 2 0xb3985398 3 10 (-85872992000668) box12134_1_gram65 box12134_1_gram68
private theorem box12134_1_gram64_checked : box12134_1_gram64.checkToFrom row12134Orientation.signs (fun _ => false) box12134_1_gram63_left = true :=
  Tree.checkToFrom_split_eq box12134_1_gram64_run box12134_1_gram64_left_eq box12134_1_gram64_right_eq box12134_1_gram65_checked box12134_1_gram68_checked

private theorem box12134_1_gram69_run : box12134_1_gram63_right.bind (run row12134Orientation.signs 0 0x0) = box12134_1_gram63_right :=
  run_from_zero row12134Orientation.signs 0 box12134_1_gram63_right

private def box12134_1_gram69_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_1_gram63_right 0 0 3 9 (85872992000666) false).map Grid.toRows)
private def box12134_1_gram69_left : Option (Grid 12) := box12134_1_gram69_leftRows.map Grid.ofRows
private theorem box12134_1_gram69_left_eq : splitChild? row12134Orientation.signs box12134_1_gram63_right 0 0 3 9 (85872992000666) false = box12134_1_gram69_left := by decide +kernel

private def box12134_1_gram69_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_1_gram63_right 0 0 3 9 (85872992000666) true).map Grid.toRows)
private def box12134_1_gram69_right : Option (Grid 12) := box12134_1_gram69_rightRows.map Grid.ofRows
private theorem box12134_1_gram69_right_eq : splitChild? row12134Orientation.signs box12134_1_gram63_right 0 0 3 9 (85872992000666) true = box12134_1_gram69_right := by decide +kernel

private def box12134_1_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_1_gram69_left.bind (run row12134Orientation.signs 2 0x403143a9))).map Grid.toRows)
private def box12134_1_gram70_run0 : Option (Grid 12) := box12134_1_gram70_run0Rows.map Grid.ofRows
private theorem box12134_1_gram70_run0_eq : (box12134_1_gram69_left.bind (run row12134Orientation.signs 2 0x403143a9)) = box12134_1_gram70_run0 := by decide +kernel

private theorem box12134_1_gram70_run : box12134_1_gram69_left.bind (run row12134Orientation.signs 2 0x403143a9) = box12134_1_gram70_run0 :=
  box12134_1_gram70_run0_eq

private def box12134_1_gram70_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_1_gram70_run0 0 0 3 10 (-85872992000668) false).map Grid.toRows)
private def box12134_1_gram70_left : Option (Grid 12) := box12134_1_gram70_leftRows.map Grid.ofRows
private theorem box12134_1_gram70_left_eq : splitChild? row12134Orientation.signs box12134_1_gram70_run0 0 0 3 10 (-85872992000668) false = box12134_1_gram70_left := by decide +kernel

private def box12134_1_gram70_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_1_gram70_run0 0 0 3 10 (-85872992000668) true).map Grid.toRows)
private def box12134_1_gram70_right : Option (Grid 12) := box12134_1_gram70_rightRows.map Grid.ofRows
private theorem box12134_1_gram70_right_eq : splitChild? row12134Orientation.signs box12134_1_gram70_run0 0 0 3 10 (-85872992000668) true = box12134_1_gram70_right := by decide +kernel

private def box12134_1_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_1_gram70_left.bind (run row12134Orientation.signs 11 0x917491a791a4a19497a39783a1839183817387a3a893))).map Grid.toRows)
private def box12134_1_gram71_run0 : Option (Grid 12) := box12134_1_gram71_run0Rows.map Grid.ofRows
private theorem box12134_1_gram71_run0_eq : (box12134_1_gram70_left.bind (run row12134Orientation.signs 11 0x917491a791a4a19497a39783a1839183817387a3a893)) = box12134_1_gram71_run0 := by decide +kernel

private theorem box12134_1_gram71_run : box12134_1_gram70_left.bind (run row12134Orientation.signs 11 0x917491a791a4a19497a39783a1839183817387a3a893) = box12134_1_gram71_run0 :=
  box12134_1_gram71_run0_eq

def box12134_1_gram71 : Tree 12 := .close 11 0x917491a791a4a19497a39783a1839183817387a3a893
private theorem box12134_1_gram71_checked : box12134_1_gram71.checkToFrom row12134Orientation.signs (fun _ => false) box12134_1_gram70_left = true :=
  Tree.checkToFrom_close_eq box12134_1_gram71_run (by decide +kernel)

private def box12134_1_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_1_gram70_right.bind (run row12134Orientation.signs 8 0xa3b9b3a9b394431043a9b3a740314310))).map Grid.toRows)
private def box12134_1_gram72_run0 : Option (Grid 12) := box12134_1_gram72_run0Rows.map Grid.ofRows
private theorem box12134_1_gram72_run0_eq : (box12134_1_gram70_right.bind (run row12134Orientation.signs 8 0xa3b9b3a9b394431043a9b3a740314310)) = box12134_1_gram72_run0 := by decide +kernel

private theorem box12134_1_gram72_run : box12134_1_gram70_right.bind (run row12134Orientation.signs 8 0xa3b9b3a9b394431043a9b3a740314310) = box12134_1_gram72_run0 :=
  box12134_1_gram72_run0_eq

def box12134_1_gram72 : Tree 12 := .close 8 0xa3b9b3a9b394431043a9b3a740314310
private theorem box12134_1_gram72_checked : box12134_1_gram72.checkToFrom row12134Orientation.signs (fun _ => false) box12134_1_gram70_right = true :=
  Tree.checkToFrom_close_eq box12134_1_gram72_run (by decide +kernel)

def box12134_1_gram70 : Tree 12 := .split 2 0x403143a9 3 10 (-85872992000668) box12134_1_gram71 box12134_1_gram72
private theorem box12134_1_gram70_checked : box12134_1_gram70.checkToFrom row12134Orientation.signs (fun _ => false) box12134_1_gram69_left = true :=
  Tree.checkToFrom_split_eq box12134_1_gram70_run box12134_1_gram70_left_eq box12134_1_gram70_right_eq box12134_1_gram71_checked box12134_1_gram72_checked

private def box12134_1_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_1_gram69_right.bind (run row12134Orientation.signs 4 0x403143a981939031))).map Grid.toRows)
private def box12134_1_gram73_run0 : Option (Grid 12) := box12134_1_gram73_run0Rows.map Grid.ofRows
private theorem box12134_1_gram73_run0_eq : (box12134_1_gram69_right.bind (run row12134Orientation.signs 4 0x403143a981939031)) = box12134_1_gram73_run0 := by decide +kernel

private theorem box12134_1_gram73_run : box12134_1_gram69_right.bind (run row12134Orientation.signs 4 0x403143a981939031) = box12134_1_gram73_run0 :=
  box12134_1_gram73_run0_eq

private def box12134_1_gram73_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_1_gram73_run0 0 0 3 10 (-85872992000668) false).map Grid.toRows)
private def box12134_1_gram73_left : Option (Grid 12) := box12134_1_gram73_leftRows.map Grid.ofRows
private theorem box12134_1_gram73_left_eq : splitChild? row12134Orientation.signs box12134_1_gram73_run0 0 0 3 10 (-85872992000668) false = box12134_1_gram73_left := by decide +kernel

private def box12134_1_gram73_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_1_gram73_run0 0 0 3 10 (-85872992000668) true).map Grid.toRows)
private def box12134_1_gram73_right : Option (Grid 12) := box12134_1_gram73_rightRows.map Grid.ofRows
private theorem box12134_1_gram73_right_eq : splitChild? row12134Orientation.signs box12134_1_gram73_run0 0 0 3 10 (-85872992000668) true = box12134_1_gram73_right := by decide +kernel

private def box12134_1_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_1_gram73_left.bind (run row12134Orientation.signs 17 0xa09490a3a09340a1a031403143bab394a19491838173a073708143bab3a787a3a893))).map Grid.toRows)
private def box12134_1_gram74_run0 : Option (Grid 12) := box12134_1_gram74_run0Rows.map Grid.ofRows
private theorem box12134_1_gram74_run0_eq : (box12134_1_gram73_left.bind (run row12134Orientation.signs 17 0xa09490a3a09340a1a031403143bab394a19491838173a073708143bab3a787a3a893)) = box12134_1_gram74_run0 := by decide +kernel

private theorem box12134_1_gram74_run : box12134_1_gram73_left.bind (run row12134Orientation.signs 17 0xa09490a3a09340a1a031403143bab394a19491838173a073708143bab3a787a3a893) = box12134_1_gram74_run0 :=
  box12134_1_gram74_run0_eq

def box12134_1_gram74 : Tree 12 := .close 17 0xa09490a3a09340a1a031403143bab394a19491838173a073708143bab3a787a3a893
private theorem box12134_1_gram74_checked : box12134_1_gram74.checkToFrom row12134Orientation.signs (fun _ => false) box12134_1_gram73_left = true :=
  Tree.checkToFrom_close_eq box12134_1_gram74_run (by decide +kernel)

private def box12134_1_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_1_gram73_right.bind (run row12134Orientation.signs 32 0x30a7a09490a370a3a073a0314031a1304310a094708490a38493a093a0734031431090a4a194918370838173a07370814031431043a987a3a893a09340314310))).map Grid.toRows)
private def box12134_1_gram75_run0 : Option (Grid 12) := box12134_1_gram75_run0Rows.map Grid.ofRows
private theorem box12134_1_gram75_run0_eq : (box12134_1_gram73_right.bind (run row12134Orientation.signs 32 0x30a7a09490a370a3a073a0314031a1304310a094708490a38493a093a0734031431090a4a194918370838173a07370814031431043a987a3a893a09340314310)) = box12134_1_gram75_run0 := by decide +kernel

private theorem box12134_1_gram75_run : box12134_1_gram73_right.bind (run row12134Orientation.signs 32 0x30a7a09490a370a3a073a0314031a1304310a094708490a38493a093a0734031431090a4a194918370838173a07370814031431043a987a3a893a09340314310) = box12134_1_gram75_run0 :=
  box12134_1_gram75_run0_eq

def box12134_1_gram75 : Tree 12 := .close 32 0x30a7a09490a370a3a073a0314031a1304310a094708490a38493a093a0734031431090a4a194918370838173a07370814031431043a987a3a893a09340314310
private theorem box12134_1_gram75_checked : box12134_1_gram75.checkToFrom row12134Orientation.signs (fun _ => false) box12134_1_gram73_right = true :=
  Tree.checkToFrom_close_eq box12134_1_gram75_run (by decide +kernel)

def box12134_1_gram73 : Tree 12 := .split 4 0x403143a981939031 3 10 (-85872992000668) box12134_1_gram74 box12134_1_gram75
private theorem box12134_1_gram73_checked : box12134_1_gram73.checkToFrom row12134Orientation.signs (fun _ => false) box12134_1_gram69_right = true :=
  Tree.checkToFrom_split_eq box12134_1_gram73_run box12134_1_gram73_left_eq box12134_1_gram73_right_eq box12134_1_gram74_checked box12134_1_gram75_checked

def box12134_1_gram69 : Tree 12 := .split 0 0x0 3 9 (85872992000666) box12134_1_gram70 box12134_1_gram73
private theorem box12134_1_gram69_checked : box12134_1_gram69.checkToFrom row12134Orientation.signs (fun _ => false) box12134_1_gram63_right = true :=
  Tree.checkToFrom_split_eq box12134_1_gram69_run box12134_1_gram69_left_eq box12134_1_gram69_right_eq box12134_1_gram70_checked box12134_1_gram73_checked

def box12134_1_gram63 : Tree 12 := .split 2 0x97bab4a9 3 9 (62142239410324) box12134_1_gram64 box12134_1_gram69
private theorem box12134_1_gram63_checked : box12134_1_gram63.checkToFrom row12134Orientation.signs (fun _ => false) box12134_1_gram62_left = true :=
  Tree.checkToFrom_split_eq box12134_1_gram63_run box12134_1_gram63_left_eq box12134_1_gram63_right_eq box12134_1_gram64_checked box12134_1_gram69_checked

private def box12134_1_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_1_gram62_right.bind (run row12134Orientation.signs 23 0x817397bab76575b487a354b9a895958090319174978397bab76575b487a3a89595ba84ba54ba54b9b4a991a4a194))).map Grid.toRows)
private def box12134_1_gram76_run0 : Option (Grid 12) := box12134_1_gram76_run0Rows.map Grid.ofRows
private theorem box12134_1_gram76_run0_eq : (box12134_1_gram62_right.bind (run row12134Orientation.signs 23 0x817397bab76575b487a354b9a895958090319174978397bab76575b487a3a89595ba84ba54ba54b9b4a991a4a194)) = box12134_1_gram76_run0 := by decide +kernel

private theorem box12134_1_gram76_run : box12134_1_gram62_right.bind (run row12134Orientation.signs 23 0x817397bab76575b487a354b9a895958090319174978397bab76575b487a3a89595ba84ba54ba54b9b4a991a4a194) = box12134_1_gram76_run0 :=
  box12134_1_gram76_run0_eq

private def box12134_1_gram76_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_1_gram76_run0 0 0 3 9 (62142239410324) false).map Grid.toRows)
private def box12134_1_gram76_left : Option (Grid 12) := box12134_1_gram76_leftRows.map Grid.ofRows
private theorem box12134_1_gram76_left_eq : splitChild? row12134Orientation.signs box12134_1_gram76_run0 0 0 3 9 (62142239410324) false = box12134_1_gram76_left := by decide +kernel

private def box12134_1_gram76_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_1_gram76_run0 0 0 3 9 (62142239410324) true).map Grid.toRows)
private def box12134_1_gram76_right : Option (Grid 12) := box12134_1_gram76_rightRows.map Grid.ofRows
private theorem box12134_1_gram76_right_eq : splitChild? row12134Orientation.signs box12134_1_gram76_run0 0 0 3 9 (62142239410324) true = box12134_1_gram76_right := by decide +kernel

private def box12134_1_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_1_gram76_left.bind (run row12134Orientation.signs 25 0xa3b9b3a793b5b395b75493ba54b9a3b953b9b398b3a7b895b76575b4958054b990319580917497839031917487a3a8939783))).map Grid.toRows)
private def box12134_1_gram77_run0 : Option (Grid 12) := box12134_1_gram77_run0Rows.map Grid.ofRows
private theorem box12134_1_gram77_run0_eq : (box12134_1_gram76_left.bind (run row12134Orientation.signs 25 0xa3b9b3a793b5b395b75493ba54b9a3b953b9b398b3a7b895b76575b4958054b990319580917497839031917487a3a8939783)) = box12134_1_gram77_run0 := by decide +kernel

private theorem box12134_1_gram77_run : box12134_1_gram76_left.bind (run row12134Orientation.signs 25 0xa3b9b3a793b5b395b75493ba54b9a3b953b9b398b3a7b895b76575b4958054b990319580917497839031917487a3a8939783) = box12134_1_gram77_run0 :=
  box12134_1_gram77_run0_eq

def box12134_1_gram77 : Tree 12 := .close 25 0xa3b9b3a793b5b395b75493ba54b9a3b953b9b398b3a7b895b76575b4958054b990319580917497839031917487a3a8939783
private theorem box12134_1_gram77_checked : box12134_1_gram77.checkToFrom row12134Orientation.signs (fun _ => false) box12134_1_gram76_left = true :=
  Tree.checkToFrom_close_eq box12134_1_gram77_run (by decide +kernel)

private def box12134_1_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_1_gram76_right.bind (run row12134Orientation.signs 32 0x817487a384938173a39193a0a18043104398a09891a490a4817487a390a3a093a073847190314031a18043bab4a870a84398b3a7a894a19491748193a093a0739781708184719031917481939783))).map Grid.toRows)
private def box12134_1_gram78_run0 : Option (Grid 12) := box12134_1_gram78_run0Rows.map Grid.ofRows
private theorem box12134_1_gram78_run0_eq : (box12134_1_gram76_right.bind (run row12134Orientation.signs 32 0x817487a384938173a39193a0a18043104398a09891a490a4817487a390a3a093a073847190314031a18043bab4a870a84398b3a7a894a19491748193a093a0739781708184719031917481939783)) = box12134_1_gram78_run0 := by decide +kernel

private def box12134_1_gram78_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_1_gram78_run0.bind (run row12134Orientation.signs 7 0x817487a384938173a39193a0a180))).map Grid.toRows)
private def box12134_1_gram78_run32 : Option (Grid 12) := box12134_1_gram78_run32Rows.map Grid.ofRows
private theorem box12134_1_gram78_run32_eq : (box12134_1_gram78_run0.bind (run row12134Orientation.signs 7 0x817487a384938173a39193a0a180)) = box12134_1_gram78_run32 := by decide +kernel

private theorem box12134_1_gram78_run : box12134_1_gram76_right.bind (run row12134Orientation.signs 39 0x817487a384938173a39193a0a18043104398a09891a490a4817487a390a3a093a073847190314031a18043bab4a870a84398b3a7a894a19491748193a093a0739781708184719031917481939783) = box12134_1_gram78_run32 :=
  run_from_eq row12134Orientation.signs 32 7 0x817487a384938173a39193a0a18043104398a09891a490a4817487a390a3a093a073847190314031a18043bab4a870a84398b3a7a894a19491748193a093a0739781708184719031917481939783 box12134_1_gram78_run0_eq (box12134_1_gram78_run32_eq)

def box12134_1_gram78 : Tree 12 := .close 39 0x817487a384938173a39193a0a18043104398a09891a490a4817487a390a3a093a073847190314031a18043bab4a870a84398b3a7a894a19491748193a093a0739781708184719031917481939783
private theorem box12134_1_gram78_checked : box12134_1_gram78.checkToFrom row12134Orientation.signs (fun _ => false) box12134_1_gram76_right = true :=
  Tree.checkToFrom_close_eq box12134_1_gram78_run (by decide +kernel)

def box12134_1_gram76 : Tree 12 := .split 23 0x817397bab76575b487a354b9a895958090319174978397bab76575b487a3a89595ba84ba54ba54b9b4a991a4a194 3 9 (62142239410324) box12134_1_gram77 box12134_1_gram78
private theorem box12134_1_gram76_checked : box12134_1_gram76.checkToFrom row12134Orientation.signs (fun _ => false) box12134_1_gram62_right = true :=
  Tree.checkToFrom_split_eq box12134_1_gram76_run box12134_1_gram76_left_eq box12134_1_gram76_right_eq box12134_1_gram77_checked box12134_1_gram78_checked

def box12134_1_gram62 : Tree 12 := .split 0 0x0 9 10 (157065249771694) box12134_1_gram63 box12134_1_gram76
private theorem box12134_1_gram62_checked : box12134_1_gram62.checkToFrom row12134Orientation.signs (fun _ => false) box12134_1_gram61_left = true :=
  Tree.checkToFrom_split_eq box12134_1_gram62_run box12134_1_gram62_left_eq box12134_1_gram62_right_eq box12134_1_gram63_checked box12134_1_gram76_checked

private def box12134_1_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_1_gram61_right.bind (run row12134Orientation.signs 2 0xb3a787a3))).map Grid.toRows)
private def box12134_1_gram79_run0 : Option (Grid 12) := box12134_1_gram79_run0Rows.map Grid.ofRows
private theorem box12134_1_gram79_run0_eq : (box12134_1_gram61_right.bind (run row12134Orientation.signs 2 0xb3a787a3)) = box12134_1_gram79_run0 := by decide +kernel

private theorem box12134_1_gram79_run : box12134_1_gram61_right.bind (run row12134Orientation.signs 2 0xb3a787a3) = box12134_1_gram79_run0 :=
  box12134_1_gram79_run0_eq

private def box12134_1_gram79_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_1_gram79_run0 0 0 9 10 (157065249771694) false).map Grid.toRows)
private def box12134_1_gram79_left : Option (Grid 12) := box12134_1_gram79_leftRows.map Grid.ofRows
private theorem box12134_1_gram79_left_eq : splitChild? row12134Orientation.signs box12134_1_gram79_run0 0 0 9 10 (157065249771694) false = box12134_1_gram79_left := by decide +kernel

private def box12134_1_gram79_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_1_gram79_run0 0 0 9 10 (157065249771694) true).map Grid.toRows)
private def box12134_1_gram79_right : Option (Grid 12) := box12134_1_gram79_rightRows.map Grid.ofRows
private theorem box12134_1_gram79_right_eq : splitChild? row12134Orientation.signs box12134_1_gram79_run0 0 0 9 10 (157065249771694) true = box12134_1_gram79_right := by decide +kernel

private def box12134_1_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_1_gram79_left.bind (run row12134Orientation.signs 2 0xb4a943a9))).map Grid.toRows)
private def box12134_1_gram80_run0 : Option (Grid 12) := box12134_1_gram80_run0Rows.map Grid.ofRows
private theorem box12134_1_gram80_run0_eq : (box12134_1_gram79_left.bind (run row12134Orientation.signs 2 0xb4a943a9)) = box12134_1_gram80_run0 := by decide +kernel

private theorem box12134_1_gram80_run : box12134_1_gram79_left.bind (run row12134Orientation.signs 2 0xb4a943a9) = box12134_1_gram80_run0 :=
  box12134_1_gram80_run0_eq

private def box12134_1_gram80_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_1_gram80_run0 0 0 3 9 (62142239410324) false).map Grid.toRows)
private def box12134_1_gram80_left : Option (Grid 12) := box12134_1_gram80_leftRows.map Grid.ofRows
private theorem box12134_1_gram80_left_eq : splitChild? row12134Orientation.signs box12134_1_gram80_run0 0 0 3 9 (62142239410324) false = box12134_1_gram80_left := by decide +kernel

private def box12134_1_gram80_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_1_gram80_run0 0 0 3 9 (62142239410324) true).map Grid.toRows)
private def box12134_1_gram80_right : Option (Grid 12) := box12134_1_gram80_rightRows.map Grid.ofRows
private theorem box12134_1_gram80_right_eq : splitChild? row12134Orientation.signs box12134_1_gram80_run0 0 0 3 9 (62142239410324) true = box12134_1_gram80_right := by decide +kernel

private def box12134_1_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_1_gram80_left.bind (run row12134Orientation.signs 12 0xb3a7a394b7a3431093baa3b9b3a9b39440314310403143a9))).map Grid.toRows)
private def box12134_1_gram81_run0 : Option (Grid 12) := box12134_1_gram81_run0Rows.map Grid.ofRows
private theorem box12134_1_gram81_run0_eq : (box12134_1_gram80_left.bind (run row12134Orientation.signs 12 0xb3a7a394b7a3431093baa3b9b3a9b39440314310403143a9)) = box12134_1_gram81_run0 := by decide +kernel

private theorem box12134_1_gram81_run : box12134_1_gram80_left.bind (run row12134Orientation.signs 12 0xb3a7a394b7a3431093baa3b9b3a9b39440314310403143a9) = box12134_1_gram81_run0 :=
  box12134_1_gram81_run0_eq

def box12134_1_gram81 : Tree 12 := .close 12 0xb3a7a394b7a3431093baa3b9b3a9b39440314310403143a9
private theorem box12134_1_gram81_checked : box12134_1_gram81.checkToFrom row12134Orientation.signs (fun _ => false) box12134_1_gram80_left = true :=
  Tree.checkToFrom_close_eq box12134_1_gram81_run (by decide +kernel)

private def box12134_1_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_1_gram80_right.bind (run row12134Orientation.signs 12 0x93a4431043bab3a9b394a394403143104031431043a94031))).map Grid.toRows)
private def box12134_1_gram82_run0 : Option (Grid 12) := box12134_1_gram82_run0Rows.map Grid.ofRows
private theorem box12134_1_gram82_run0_eq : (box12134_1_gram80_right.bind (run row12134Orientation.signs 12 0x93a4431043bab3a9b394a394403143104031431043a94031)) = box12134_1_gram82_run0 := by decide +kernel

private theorem box12134_1_gram82_run : box12134_1_gram80_right.bind (run row12134Orientation.signs 12 0x93a4431043bab3a9b394a394403143104031431043a94031) = box12134_1_gram82_run0 :=
  box12134_1_gram82_run0_eq

def box12134_1_gram82 : Tree 12 := .close 12 0x93a4431043bab3a9b394a394403143104031431043a94031
private theorem box12134_1_gram82_checked : box12134_1_gram82.checkToFrom row12134Orientation.signs (fun _ => false) box12134_1_gram80_right = true :=
  Tree.checkToFrom_close_eq box12134_1_gram82_run (by decide +kernel)

def box12134_1_gram80 : Tree 12 := .split 2 0xb4a943a9 3 9 (62142239410324) box12134_1_gram81 box12134_1_gram82
private theorem box12134_1_gram80_checked : box12134_1_gram80.checkToFrom row12134Orientation.signs (fun _ => false) box12134_1_gram79_left = true :=
  Tree.checkToFrom_split_eq box12134_1_gram80_run box12134_1_gram80_left_eq box12134_1_gram80_right_eq box12134_1_gram81_checked box12134_1_gram82_checked

private def box12134_1_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_1_gram79_right.bind (run row12134Orientation.signs 6 0x5398b89595ba54bab4a991a4))).map Grid.toRows)
private def box12134_1_gram83_run0 : Option (Grid 12) := box12134_1_gram83_run0Rows.map Grid.ofRows
private theorem box12134_1_gram83_run0_eq : (box12134_1_gram79_right.bind (run row12134Orientation.signs 6 0x5398b89595ba54bab4a991a4)) = box12134_1_gram83_run0 := by decide +kernel

private theorem box12134_1_gram83_run : box12134_1_gram79_right.bind (run row12134Orientation.signs 6 0x5398b89595ba54bab4a991a4) = box12134_1_gram83_run0 :=
  box12134_1_gram83_run0_eq

private def box12134_1_gram83_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_1_gram83_run0 0 0 3 9 (62142239410324) false).map Grid.toRows)
private def box12134_1_gram83_left : Option (Grid 12) := box12134_1_gram83_leftRows.map Grid.ofRows
private theorem box12134_1_gram83_left_eq : splitChild? row12134Orientation.signs box12134_1_gram83_run0 0 0 3 9 (62142239410324) false = box12134_1_gram83_left := by decide +kernel

private def box12134_1_gram83_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_1_gram83_run0 0 0 3 9 (62142239410324) true).map Grid.toRows)
private def box12134_1_gram83_right : Option (Grid 12) := box12134_1_gram83_rightRows.map Grid.ofRows
private theorem box12134_1_gram83_right_eq : splitChild? row12134Orientation.signs box12134_1_gram83_run0 0 0 3 9 (62142239410324) true = box12134_1_gram83_right := by decide +kernel

private def box12134_1_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_1_gram83_left.bind (run row12134Orientation.signs 4 0xa3b9b3a9b398a983))).map Grid.toRows)
private def box12134_1_gram84_run0 : Option (Grid 12) := box12134_1_gram84_run0Rows.map Grid.ofRows
private theorem box12134_1_gram84_run0_eq : (box12134_1_gram83_left.bind (run row12134Orientation.signs 4 0xa3b9b3a9b398a983)) = box12134_1_gram84_run0 := by decide +kernel

private theorem box12134_1_gram84_run : box12134_1_gram83_left.bind (run row12134Orientation.signs 4 0xa3b9b3a9b398a983) = box12134_1_gram84_run0 :=
  box12134_1_gram84_run0_eq

def box12134_1_gram84 : Tree 12 := .close 4 0xa3b9b3a9b398a983
private theorem box12134_1_gram84_checked : box12134_1_gram84.checkToFrom row12134Orientation.signs (fun _ => false) box12134_1_gram83_left = true :=
  Tree.checkToFrom_close_eq box12134_1_gram84_run (by decide +kernel)

private def box12134_1_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_1_gram83_right.bind (run row12134Orientation.signs 19 0x4031958043109031403143109174403143104031431097bab76575a3403143a953a897a3a893))).map Grid.toRows)
private def box12134_1_gram85_run0 : Option (Grid 12) := box12134_1_gram85_run0Rows.map Grid.ofRows
private theorem box12134_1_gram85_run0_eq : (box12134_1_gram83_right.bind (run row12134Orientation.signs 19 0x4031958043109031403143109174403143104031431097bab76575a3403143a953a897a3a893)) = box12134_1_gram85_run0 := by decide +kernel

private theorem box12134_1_gram85_run : box12134_1_gram83_right.bind (run row12134Orientation.signs 19 0x4031958043109031403143109174403143104031431097bab76575a3403143a953a897a3a893) = box12134_1_gram85_run0 :=
  box12134_1_gram85_run0_eq

private def box12134_1_gram85_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_1_gram85_run0 0 0 3 9 (85872992000666) false).map Grid.toRows)
private def box12134_1_gram85_left : Option (Grid 12) := box12134_1_gram85_leftRows.map Grid.ofRows
private theorem box12134_1_gram85_left_eq : splitChild? row12134Orientation.signs box12134_1_gram85_run0 0 0 3 9 (85872992000666) false = box12134_1_gram85_left := by decide +kernel

private def box12134_1_gram85_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_1_gram85_run0 0 0 3 9 (85872992000666) true).map Grid.toRows)
private def box12134_1_gram85_right : Option (Grid 12) := box12134_1_gram85_rightRows.map Grid.ofRows
private theorem box12134_1_gram85_right_eq : splitChild? row12134Orientation.signs box12134_1_gram85_run0 0 0 3 9 (85872992000666) true = box12134_1_gram85_right := by decide +kernel

private def box12134_1_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_1_gram85_left.bind (run row12134Orientation.signs 9 0xa3b9b3a7b395b394a3944310b495403143a9))).map Grid.toRows)
private def box12134_1_gram86_run0 : Option (Grid 12) := box12134_1_gram86_run0Rows.map Grid.ofRows
private theorem box12134_1_gram86_run0_eq : (box12134_1_gram85_left.bind (run row12134Orientation.signs 9 0xa3b9b3a7b395b394a3944310b495403143a9)) = box12134_1_gram86_run0 := by decide +kernel

private theorem box12134_1_gram86_run : box12134_1_gram85_left.bind (run row12134Orientation.signs 9 0xa3b9b3a7b395b394a3944310b495403143a9) = box12134_1_gram86_run0 :=
  box12134_1_gram86_run0_eq

def box12134_1_gram86 : Tree 12 := .close 9 0xa3b9b3a7b395b394a3944310b495403143a9
private theorem box12134_1_gram86_checked : box12134_1_gram86.checkToFrom row12134Orientation.signs (fun _ => false) box12134_1_gram85_left = true :=
  Tree.checkToFrom_close_eq box12134_1_gram86_run (by decide +kernel)

private def box12134_1_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_1_gram85_right.bind (run row12134Orientation.signs 32 0xa09490a3a04343914031431091a4a394a194a0734391708187414031a18091a4a394a19487a380a3a89384938193a0734391a08170818740a130431091a4a39487a3a89384938193a073a08170814031a1804310a394a194917487a3a89381939783a073a08170819731403187404310a394a194917484938193978340318740431097bab765917475a3849397837081847187314031431097ba5398b76575a3819340319580431043a95398917487a3a893a0939783903140314310))).map Grid.toRows)
private def box12134_1_gram87_run0 : Option (Grid 12) := box12134_1_gram87_run0Rows.map Grid.ofRows
private theorem box12134_1_gram87_run0_eq : (box12134_1_gram85_right.bind (run row12134Orientation.signs 32 0xa09490a3a04343914031431091a4a394a194a0734391708187414031a18091a4a394a19487a380a3a89384938193a0734391a08170818740a130431091a4a39487a3a89384938193a073a08170814031a1804310a394a194917487a3a89381939783a073a08170819731403187404310a394a194917484938193978340318740431097bab765917475a3849397837081847187314031431097ba5398b76575a3819340319580431043a95398917487a3a893a0939783903140314310)) = box12134_1_gram87_run0 := by decide +kernel

private def box12134_1_gram87_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_1_gram87_run0.bind (run row12134Orientation.signs 32 0xa09490a3a04343914031431091a4a394a194a0734391708187414031a18091a4a394a19487a380a3a89384938193a0734391a08170818740a130431091a4a39487a3a89384938193a073a08170814031a1804310a394a194917487a3a89381939783a073a08170819731403187404310a394a1949174849381939783))).map Grid.toRows)
private def box12134_1_gram87_run32 : Option (Grid 12) := box12134_1_gram87_run32Rows.map Grid.ofRows
private theorem box12134_1_gram87_run32_eq : (box12134_1_gram87_run0.bind (run row12134Orientation.signs 32 0xa09490a3a04343914031431091a4a394a194a0734391708187414031a18091a4a394a19487a380a3a89384938193a0734391a08170818740a130431091a4a39487a3a89384938193a073a08170814031a1804310a394a194917487a3a89381939783a073a08170819731403187404310a394a1949174849381939783)) = box12134_1_gram87_run32 := by decide +kernel

private def box12134_1_gram87_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_1_gram87_run32.bind (run row12134Orientation.signs 30 0xa09490a3a04343914031431091a4a394a194a0734391708187414031a18091a4a394a19487a380a3a89384938193a0734391a08170818740a1304310))).map Grid.toRows)
private def box12134_1_gram87_run64 : Option (Grid 12) := box12134_1_gram87_run64Rows.map Grid.ofRows
private theorem box12134_1_gram87_run64_eq : (box12134_1_gram87_run32.bind (run row12134Orientation.signs 30 0xa09490a3a04343914031431091a4a394a194a0734391708187414031a18091a4a394a19487a380a3a89384938193a0734391a08170818740a1304310)) = box12134_1_gram87_run64 := by decide +kernel

private theorem box12134_1_gram87_run : box12134_1_gram85_right.bind (run row12134Orientation.signs 94 0xa09490a3a04343914031431091a4a394a194a0734391708187414031a18091a4a394a19487a380a3a89384938193a0734391a08170818740a130431091a4a39487a3a89384938193a073a08170814031a1804310a394a194917487a3a89381939783a073a08170819731403187404310a394a194917484938193978340318740431097bab765917475a3849397837081847187314031431097ba5398b76575a3819340319580431043a95398917487a3a893a0939783903140314310) = box12134_1_gram87_run64 :=
  run_from_eq row12134Orientation.signs 32 62 0xa09490a3a04343914031431091a4a394a194a0734391708187414031a18091a4a394a19487a380a3a89384938193a0734391a08170818740a130431091a4a39487a3a89384938193a073a08170814031a1804310a394a194917487a3a89381939783a073a08170819731403187404310a394a194917484938193978340318740431097bab765917475a3849397837081847187314031431097ba5398b76575a3819340319580431043a95398917487a3a893a0939783903140314310 box12134_1_gram87_run0_eq (run_from_eq row12134Orientation.signs 32 30 0xa09490a3a04343914031431091a4a394a194a0734391708187414031a18091a4a394a19487a380a3a89384938193a0734391a08170818740a130431091a4a39487a3a89384938193a073a08170814031a1804310a394a194917487a3a89381939783a073a08170819731403187404310a394a1949174849381939783 box12134_1_gram87_run32_eq (box12134_1_gram87_run64_eq))

def box12134_1_gram87 : Tree 12 := .close 94 0xa09490a3a04343914031431091a4a394a194a0734391708187414031a18091a4a394a19487a380a3a89384938193a0734391a08170818740a130431091a4a39487a3a89384938193a073a08170814031a1804310a394a194917487a3a89381939783a073a08170819731403187404310a394a194917484938193978340318740431097bab765917475a3849397837081847187314031431097ba5398b76575a3819340319580431043a95398917487a3a893a0939783903140314310
private theorem box12134_1_gram87_checked : box12134_1_gram87.checkToFrom row12134Orientation.signs (fun _ => false) box12134_1_gram85_right = true :=
  Tree.checkToFrom_close_eq box12134_1_gram87_run (by decide +kernel)

def box12134_1_gram85 : Tree 12 := .split 19 0x4031958043109031403143109174403143104031431097bab76575a3403143a953a897a3a893 3 9 (85872992000666) box12134_1_gram86 box12134_1_gram87
private theorem box12134_1_gram85_checked : box12134_1_gram85.checkToFrom row12134Orientation.signs (fun _ => false) box12134_1_gram83_right = true :=
  Tree.checkToFrom_split_eq box12134_1_gram85_run box12134_1_gram85_left_eq box12134_1_gram85_right_eq box12134_1_gram86_checked box12134_1_gram87_checked

def box12134_1_gram83 : Tree 12 := .split 6 0x5398b89595ba54bab4a991a4 3 9 (62142239410324) box12134_1_gram84 box12134_1_gram85
private theorem box12134_1_gram83_checked : box12134_1_gram83.checkToFrom row12134Orientation.signs (fun _ => false) box12134_1_gram79_right = true :=
  Tree.checkToFrom_split_eq box12134_1_gram83_run box12134_1_gram83_left_eq box12134_1_gram83_right_eq box12134_1_gram84_checked box12134_1_gram85_checked

def box12134_1_gram79 : Tree 12 := .split 2 0xb3a787a3 9 10 (157065249771694) box12134_1_gram80 box12134_1_gram83
private theorem box12134_1_gram79_checked : box12134_1_gram79.checkToFrom row12134Orientation.signs (fun _ => false) box12134_1_gram61_right = true :=
  Tree.checkToFrom_split_eq box12134_1_gram79_run box12134_1_gram79_left_eq box12134_1_gram79_right_eq box12134_1_gram80_checked box12134_1_gram83_checked

def box12134_1_gram61 : Tree 12 := .split 1 0x91a4 3 10 (-62142239410325) box12134_1_gram62 box12134_1_gram79
private theorem box12134_1_gram61_checked : box12134_1_gram61.checkToFrom row12134Orientation.signs (fun _ => false) box12134_1_gram39_right = true :=
  Tree.checkToFrom_split_eq box12134_1_gram61_run box12134_1_gram61_left_eq box12134_1_gram61_right_eq box12134_1_gram62_checked box12134_1_gram79_checked

def box12134_1_gram39 : Tree 12 := .split 0 0x0 9 10 (109603744591009) box12134_1_gram40 box12134_1_gram61
theorem box12134_1_gram39_checked : box12134_1_gram39.checkToFrom row12134Orientation.signs (fun _ => false) box12134_1_gram1_right = true :=
  Tree.checkToFrom_split_eq box12134_1_gram39_run box12134_1_gram39_left_eq box12134_1_gram39_right_eq box12134_1_gram40_checked box12134_1_gram61_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
