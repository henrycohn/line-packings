module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12134Box04.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12134Box04.Bounds

/-! # Gram checks for row 12134 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box12134_4_gram39_run : box12134_4_gram1_right.bind (run row12134Orientation.signs 0 0x0) = box12134_4_gram1_right :=
  run_from_zero row12134Orientation.signs 0 box12134_4_gram1_right

private def box12134_4_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_4_gram1_right 0 0 9 10 (111770001300543) false).map Grid.toRows)
private def box12134_4_gram39_left : Option (Grid 12) := box12134_4_gram39_leftRows.map Grid.ofRows
private theorem box12134_4_gram39_left_eq : splitChild? row12134Orientation.signs box12134_4_gram1_right 0 0 9 10 (111770001300543) false = box12134_4_gram39_left := by decide +kernel

private def box12134_4_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_4_gram1_right 0 0 9 10 (111770001300543) true).map Grid.toRows)
private def box12134_4_gram39_right : Option (Grid 12) := box12134_4_gram39_rightRows.map Grid.ofRows
private theorem box12134_4_gram39_right_eq : splitChild? row12134Orientation.signs box12134_4_gram1_right 0 0 9 10 (111770001300543) true = box12134_4_gram39_right := by decide +kernel

private def box12134_4_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_4_gram39_left.bind (run row12134Orientation.signs 2 0xb4a997a4))).map Grid.toRows)
private def box12134_4_gram40_run0 : Option (Grid 12) := box12134_4_gram40_run0Rows.map Grid.ofRows
private theorem box12134_4_gram40_run0_eq : (box12134_4_gram39_left.bind (run row12134Orientation.signs 2 0xb4a997a4)) = box12134_4_gram40_run0 := by decide +kernel

private theorem box12134_4_gram40_run : box12134_4_gram39_left.bind (run row12134Orientation.signs 2 0xb4a997a4) = box12134_4_gram40_run0 :=
  box12134_4_gram40_run0_eq

private def box12134_4_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_4_gram40_run0 0 0 3 10 (-64837470614227) false).map Grid.toRows)
private def box12134_4_gram40_left : Option (Grid 12) := box12134_4_gram40_leftRows.map Grid.ofRows
private theorem box12134_4_gram40_left_eq : splitChild? row12134Orientation.signs box12134_4_gram40_run0 0 0 3 10 (-64837470614227) false = box12134_4_gram40_left := by decide +kernel

private def box12134_4_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_4_gram40_run0 0 0 3 10 (-64837470614227) true).map Grid.toRows)
private def box12134_4_gram40_right : Option (Grid 12) := box12134_4_gram40_rightRows.map Grid.ofRows
private theorem box12134_4_gram40_right_eq : splitChild? row12134Orientation.signs box12134_4_gram40_run0 0 0 3 10 (-64837470614227) true = box12134_4_gram40_right := by decide +kernel

private def box12134_4_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_4_gram40_left.bind (run row12134Orientation.signs 1 0xb3a7))).map Grid.toRows)
private def box12134_4_gram41_run0 : Option (Grid 12) := box12134_4_gram41_run0Rows.map Grid.ofRows
private theorem box12134_4_gram41_run0_eq : (box12134_4_gram40_left.bind (run row12134Orientation.signs 1 0xb3a7)) = box12134_4_gram41_run0 := by decide +kernel

private theorem box12134_4_gram41_run : box12134_4_gram40_left.bind (run row12134Orientation.signs 1 0xb3a7) = box12134_4_gram41_run0 :=
  box12134_4_gram41_run0_eq

private def box12134_4_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_4_gram41_run0 0 0 3 9 (64837470614226) false).map Grid.toRows)
private def box12134_4_gram41_left : Option (Grid 12) := box12134_4_gram41_leftRows.map Grid.ofRows
private theorem box12134_4_gram41_left_eq : splitChild? row12134Orientation.signs box12134_4_gram41_run0 0 0 3 9 (64837470614226) false = box12134_4_gram41_left := by decide +kernel

private def box12134_4_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_4_gram41_run0 0 0 3 9 (64837470614226) true).map Grid.toRows)
private def box12134_4_gram41_right : Option (Grid 12) := box12134_4_gram41_rightRows.map Grid.ofRows
private theorem box12134_4_gram41_right_eq : splitChild? row12134Orientation.signs box12134_4_gram41_run0 0 0 3 9 (64837470614226) true = box12134_4_gram41_right := by decide +kernel

private def box12134_4_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_4_gram41_left.bind (run row12134Orientation.signs 10 0x40314310b394403143109783403143b943a99083))).map Grid.toRows)
private def box12134_4_gram42_run0 : Option (Grid 12) := box12134_4_gram42_run0Rows.map Grid.ofRows
private theorem box12134_4_gram42_run0_eq : (box12134_4_gram41_left.bind (run row12134Orientation.signs 10 0x40314310b394403143109783403143b943a99083)) = box12134_4_gram42_run0 := by decide +kernel

private theorem box12134_4_gram42_run : box12134_4_gram41_left.bind (run row12134Orientation.signs 10 0x40314310b394403143109783403143b943a99083) = box12134_4_gram42_run0 :=
  box12134_4_gram42_run0_eq

private def box12134_4_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_4_gram42_run0 0 0 9 10 (64837470614226) false).map Grid.toRows)
private def box12134_4_gram42_left : Option (Grid 12) := box12134_4_gram42_leftRows.map Grid.ofRows
private theorem box12134_4_gram42_left_eq : splitChild? row12134Orientation.signs box12134_4_gram42_run0 0 0 9 10 (64837470614226) false = box12134_4_gram42_left := by decide +kernel

private def box12134_4_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_4_gram42_run0 0 0 9 10 (64837470614226) true).map Grid.toRows)
private def box12134_4_gram42_right : Option (Grid 12) := box12134_4_gram42_rightRows.map Grid.ofRows
private theorem box12134_4_gram42_right_eq : splitChild? row12134Orientation.signs box12134_4_gram42_run0 0 0 9 10 (64837470614226) true = box12134_4_gram42_right := by decide +kernel

private def box12134_4_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_4_gram42_left.bind (run row12134Orientation.signs 15 0x93baa3b9b3a9b3a7b765a9b4b7a975a9b4a9a9b497a39580b4a997a49043))).map Grid.toRows)
private def box12134_4_gram43_run0 : Option (Grid 12) := box12134_4_gram43_run0Rows.map Grid.ofRows
private theorem box12134_4_gram43_run0_eq : (box12134_4_gram42_left.bind (run row12134Orientation.signs 15 0x93baa3b9b3a9b3a7b765a9b4b7a975a9b4a9a9b497a39580b4a997a49043)) = box12134_4_gram43_run0 := by decide +kernel

private theorem box12134_4_gram43_run : box12134_4_gram42_left.bind (run row12134Orientation.signs 15 0x93baa3b9b3a9b3a7b765a9b4b7a975a9b4a9a9b497a39580b4a997a49043) = box12134_4_gram43_run0 :=
  box12134_4_gram43_run0_eq

def box12134_4_gram43 : Tree 12 := .close 15 0x93baa3b9b3a9b3a7b765a9b4b7a975a9b4a9a9b497a39580b4a997a49043
private theorem box12134_4_gram43_checked : box12134_4_gram43.checkToFrom row12134Orientation.signs (fun _ => false) box12134_4_gram42_left = true :=
  Tree.checkToFrom_close_eq box12134_4_gram43_run (by decide +kernel)

private def box12134_4_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_4_gram42_right.bind (run row12134Orientation.signs 16 0xb3a7b794b4939783874093ba84b9a3b9b3a9b894b39487a3a893b49384934310))).map Grid.toRows)
private def box12134_4_gram44_run0 : Option (Grid 12) := box12134_4_gram44_run0Rows.map Grid.ofRows
private theorem box12134_4_gram44_run0_eq : (box12134_4_gram42_right.bind (run row12134Orientation.signs 16 0xb3a7b794b4939783874093ba84b9a3b9b3a9b894b39487a3a893b49384934310)) = box12134_4_gram44_run0 := by decide +kernel

private theorem box12134_4_gram44_run : box12134_4_gram42_right.bind (run row12134Orientation.signs 16 0xb3a7b794b4939783874093ba84b9a3b9b3a9b894b39487a3a893b49384934310) = box12134_4_gram44_run0 :=
  box12134_4_gram44_run0_eq

def box12134_4_gram44 : Tree 12 := .close 16 0xb3a7b794b4939783874093ba84b9a3b9b3a9b894b39487a3a893b49384934310
private theorem box12134_4_gram44_checked : box12134_4_gram44.checkToFrom row12134Orientation.signs (fun _ => false) box12134_4_gram42_right = true :=
  Tree.checkToFrom_close_eq box12134_4_gram44_run (by decide +kernel)

def box12134_4_gram42 : Tree 12 := .split 10 0x40314310b394403143109783403143b943a99083 9 10 (64837470614226) box12134_4_gram43 box12134_4_gram44
private theorem box12134_4_gram42_checked : box12134_4_gram42.checkToFrom row12134Orientation.signs (fun _ => false) box12134_4_gram41_left = true :=
  Tree.checkToFrom_split_eq box12134_4_gram42_run box12134_4_gram42_left_eq box12134_4_gram42_right_eq box12134_4_gram43_checked box12134_4_gram44_checked

private theorem box12134_4_gram45_run : box12134_4_gram41_right.bind (run row12134Orientation.signs 0 0x0) = box12134_4_gram41_right :=
  run_from_zero row12134Orientation.signs 0 box12134_4_gram41_right

private def box12134_4_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_4_gram41_right 0 0 9 10 (64837470614226) false).map Grid.toRows)
private def box12134_4_gram45_left : Option (Grid 12) := box12134_4_gram45_leftRows.map Grid.ofRows
private theorem box12134_4_gram45_left_eq : splitChild? row12134Orientation.signs box12134_4_gram41_right 0 0 9 10 (64837470614226) false = box12134_4_gram45_left := by decide +kernel

private def box12134_4_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_4_gram41_right 0 0 9 10 (64837470614226) true).map Grid.toRows)
private def box12134_4_gram45_right : Option (Grid 12) := box12134_4_gram45_rightRows.map Grid.ofRows
private theorem box12134_4_gram45_right_eq : splitChild? row12134Orientation.signs box12134_4_gram41_right 0 0 9 10 (64837470614226) true = box12134_4_gram45_right := by decide +kernel

private def box12134_4_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_4_gram45_left.bind (run row12134Orientation.signs 23 0xb3a9b3a793a7a397a9b4b7949783874084b9b4a9b8a3a893403143bab3a943a9a9b4b394b4a943a9a9b4b4a997a4))).map Grid.toRows)
private def box12134_4_gram46_run0 : Option (Grid 12) := box12134_4_gram46_run0Rows.map Grid.ofRows
private theorem box12134_4_gram46_run0_eq : (box12134_4_gram45_left.bind (run row12134Orientation.signs 23 0xb3a9b3a793a7a397a9b4b7949783874084b9b4a9b8a3a893403143bab3a943a9a9b4b394b4a943a9a9b4b4a997a4)) = box12134_4_gram46_run0 := by decide +kernel

private theorem box12134_4_gram46_run : box12134_4_gram45_left.bind (run row12134Orientation.signs 23 0xb3a9b3a793a7a397a9b4b7949783874084b9b4a9b8a3a893403143bab3a943a9a9b4b394b4a943a9a9b4b4a997a4) = box12134_4_gram46_run0 :=
  box12134_4_gram46_run0_eq

def box12134_4_gram46 : Tree 12 := .close 23 0xb3a9b3a793a7a397a9b4b7949783874084b9b4a9b8a3a893403143bab3a943a9a9b4b394b4a943a9a9b4b4a997a4
private theorem box12134_4_gram46_checked : box12134_4_gram46.checkToFrom row12134Orientation.signs (fun _ => false) box12134_4_gram45_left = true :=
  Tree.checkToFrom_close_eq box12134_4_gram46_run (by decide +kernel)

private theorem box12134_4_gram47_run : box12134_4_gram45_right.bind (run row12134Orientation.signs 0 0x0) = box12134_4_gram45_right :=
  run_from_zero row12134Orientation.signs 0 box12134_4_gram45_right

private def box12134_4_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_4_gram45_right 0 0 3 9 (88303735957384) false).map Grid.toRows)
private def box12134_4_gram47_left : Option (Grid 12) := box12134_4_gram47_leftRows.map Grid.ofRows
private theorem box12134_4_gram47_left_eq : splitChild? row12134Orientation.signs box12134_4_gram45_right 0 0 3 9 (88303735957384) false = box12134_4_gram47_left := by decide +kernel

private def box12134_4_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_4_gram45_right 0 0 3 9 (88303735957384) true).map Grid.toRows)
private def box12134_4_gram47_right : Option (Grid 12) := box12134_4_gram47_rightRows.map Grid.ofRows
private theorem box12134_4_gram47_right_eq : splitChild? row12134Orientation.signs box12134_4_gram45_right 0 0 3 9 (88303735957384) true = box12134_4_gram47_right := by decide +kernel

private theorem box12134_4_gram48_run : box12134_4_gram47_left.bind (run row12134Orientation.signs 0 0x0) = box12134_4_gram47_left :=
  run_from_zero row12134Orientation.signs 0 box12134_4_gram47_left

private def box12134_4_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_4_gram47_left 0 0 3 10 (-88303735957386) false).map Grid.toRows)
private def box12134_4_gram48_left : Option (Grid 12) := box12134_4_gram48_leftRows.map Grid.ofRows
private theorem box12134_4_gram48_left_eq : splitChild? row12134Orientation.signs box12134_4_gram47_left 0 0 3 10 (-88303735957386) false = box12134_4_gram48_left := by decide +kernel

private def box12134_4_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_4_gram47_left 0 0 3 10 (-88303735957386) true).map Grid.toRows)
private def box12134_4_gram48_right : Option (Grid 12) := box12134_4_gram48_rightRows.map Grid.ofRows
private theorem box12134_4_gram48_right_eq : splitChild? row12134Orientation.signs box12134_4_gram47_left 0 0 3 10 (-88303735957386) true = box12134_4_gram48_right := by decide +kernel

private def box12134_4_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_4_gram48_left.bind (run row12134Orientation.signs 9 0xb3a9b3a7a397b794a97497a3978387a3a893))).map Grid.toRows)
private def box12134_4_gram49_run0 : Option (Grid 12) := box12134_4_gram49_run0Rows.map Grid.ofRows
private theorem box12134_4_gram49_run0_eq : (box12134_4_gram48_left.bind (run row12134Orientation.signs 9 0xb3a9b3a7a397b794a97497a3978387a3a893)) = box12134_4_gram49_run0 := by decide +kernel

private theorem box12134_4_gram49_run : box12134_4_gram48_left.bind (run row12134Orientation.signs 9 0xb3a9b3a7a397b794a97497a3978387a3a893) = box12134_4_gram49_run0 :=
  box12134_4_gram49_run0_eq

def box12134_4_gram49 : Tree 12 := .close 9 0xb3a9b3a7a397b794a97497a3978387a3a893
private theorem box12134_4_gram49_checked : box12134_4_gram49.checkToFrom row12134Orientation.signs (fun _ => false) box12134_4_gram48_left = true :=
  Tree.checkToFrom_close_eq box12134_4_gram49_run (by decide +kernel)

private def box12134_4_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_4_gram48_right.bind (run row12134Orientation.signs 12 0xb3a9b3a7b794b394a97497a3978343b943a9b3a787a3a893))).map Grid.toRows)
private def box12134_4_gram50_run0 : Option (Grid 12) := box12134_4_gram50_run0Rows.map Grid.ofRows
private theorem box12134_4_gram50_run0_eq : (box12134_4_gram48_right.bind (run row12134Orientation.signs 12 0xb3a9b3a7b794b394a97497a3978343b943a9b3a787a3a893)) = box12134_4_gram50_run0 := by decide +kernel

private theorem box12134_4_gram50_run : box12134_4_gram48_right.bind (run row12134Orientation.signs 12 0xb3a9b3a7b794b394a97497a3978343b943a9b3a787a3a893) = box12134_4_gram50_run0 :=
  box12134_4_gram50_run0_eq

def box12134_4_gram50 : Tree 12 := .close 12 0xb3a9b3a7b794b394a97497a3978343b943a9b3a787a3a893
private theorem box12134_4_gram50_checked : box12134_4_gram50.checkToFrom row12134Orientation.signs (fun _ => false) box12134_4_gram48_right = true :=
  Tree.checkToFrom_close_eq box12134_4_gram50_run (by decide +kernel)

def box12134_4_gram48 : Tree 12 := .split 0 0x0 3 10 (-88303735957386) box12134_4_gram49 box12134_4_gram50
private theorem box12134_4_gram48_checked : box12134_4_gram48.checkToFrom row12134Orientation.signs (fun _ => false) box12134_4_gram47_left = true :=
  Tree.checkToFrom_split_eq box12134_4_gram48_run box12134_4_gram48_left_eq box12134_4_gram48_right_eq box12134_4_gram49_checked box12134_4_gram50_checked

private theorem box12134_4_gram51_run : box12134_4_gram47_right.bind (run row12134Orientation.signs 0 0x0) = box12134_4_gram47_right :=
  run_from_zero row12134Orientation.signs 0 box12134_4_gram47_right

private def box12134_4_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_4_gram47_right 0 0 3 10 (-88303735957386) false).map Grid.toRows)
private def box12134_4_gram51_left : Option (Grid 12) := box12134_4_gram51_leftRows.map Grid.ofRows
private theorem box12134_4_gram51_left_eq : splitChild? row12134Orientation.signs box12134_4_gram47_right 0 0 3 10 (-88303735957386) false = box12134_4_gram51_left := by decide +kernel

private def box12134_4_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_4_gram47_right 0 0 3 10 (-88303735957386) true).map Grid.toRows)
private def box12134_4_gram51_right : Option (Grid 12) := box12134_4_gram51_rightRows.map Grid.ofRows
private theorem box12134_4_gram51_right_eq : splitChild? row12134Orientation.signs box12134_4_gram47_right 0 0 3 10 (-88303735957386) true = box12134_4_gram51_right := by decide +kernel

private def box12134_4_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_4_gram51_left.bind (run row12134Orientation.signs 7 0x304143b9b3a7b794978387a3a893))).map Grid.toRows)
private def box12134_4_gram52_run0 : Option (Grid 12) := box12134_4_gram52_run0Rows.map Grid.ofRows
private theorem box12134_4_gram52_run0_eq : (box12134_4_gram51_left.bind (run row12134Orientation.signs 7 0x304143b9b3a7b794978387a3a893)) = box12134_4_gram52_run0 := by decide +kernel

private theorem box12134_4_gram52_run : box12134_4_gram51_left.bind (run row12134Orientation.signs 7 0x304143b9b3a7b794978387a3a893) = box12134_4_gram52_run0 :=
  box12134_4_gram52_run0_eq

def box12134_4_gram52 : Tree 12 := .close 7 0x304143b9b3a7b794978387a3a893
private theorem box12134_4_gram52_checked : box12134_4_gram52.checkToFrom row12134Orientation.signs (fun _ => false) box12134_4_gram51_left = true :=
  Tree.checkToFrom_close_eq box12134_4_gram52_run (by decide +kernel)

private def box12134_4_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_4_gram51_right.bind (run row12134Orientation.signs 7 0x304143b9b3a7b794978387a3a893))).map Grid.toRows)
private def box12134_4_gram53_run0 : Option (Grid 12) := box12134_4_gram53_run0Rows.map Grid.ofRows
private theorem box12134_4_gram53_run0_eq : (box12134_4_gram51_right.bind (run row12134Orientation.signs 7 0x304143b9b3a7b794978387a3a893)) = box12134_4_gram53_run0 := by decide +kernel

private theorem box12134_4_gram53_run : box12134_4_gram51_right.bind (run row12134Orientation.signs 7 0x304143b9b3a7b794978387a3a893) = box12134_4_gram53_run0 :=
  box12134_4_gram53_run0_eq

def box12134_4_gram53 : Tree 12 := .close 7 0x304143b9b3a7b794978387a3a893
private theorem box12134_4_gram53_checked : box12134_4_gram53.checkToFrom row12134Orientation.signs (fun _ => false) box12134_4_gram51_right = true :=
  Tree.checkToFrom_close_eq box12134_4_gram53_run (by decide +kernel)

def box12134_4_gram51 : Tree 12 := .split 0 0x0 3 10 (-88303735957386) box12134_4_gram52 box12134_4_gram53
private theorem box12134_4_gram51_checked : box12134_4_gram51.checkToFrom row12134Orientation.signs (fun _ => false) box12134_4_gram47_right = true :=
  Tree.checkToFrom_split_eq box12134_4_gram51_run box12134_4_gram51_left_eq box12134_4_gram51_right_eq box12134_4_gram52_checked box12134_4_gram53_checked

def box12134_4_gram47 : Tree 12 := .split 0 0x0 3 9 (88303735957384) box12134_4_gram48 box12134_4_gram51
private theorem box12134_4_gram47_checked : box12134_4_gram47.checkToFrom row12134Orientation.signs (fun _ => false) box12134_4_gram45_right = true :=
  Tree.checkToFrom_split_eq box12134_4_gram47_run box12134_4_gram47_left_eq box12134_4_gram47_right_eq box12134_4_gram48_checked box12134_4_gram51_checked

def box12134_4_gram45 : Tree 12 := .split 0 0x0 9 10 (64837470614226) box12134_4_gram46 box12134_4_gram47
private theorem box12134_4_gram45_checked : box12134_4_gram45.checkToFrom row12134Orientation.signs (fun _ => false) box12134_4_gram41_right = true :=
  Tree.checkToFrom_split_eq box12134_4_gram45_run box12134_4_gram45_left_eq box12134_4_gram45_right_eq box12134_4_gram46_checked box12134_4_gram47_checked

def box12134_4_gram41 : Tree 12 := .split 1 0xb3a7 3 9 (64837470614226) box12134_4_gram42 box12134_4_gram45
private theorem box12134_4_gram41_checked : box12134_4_gram41.checkToFrom row12134Orientation.signs (fun _ => false) box12134_4_gram40_left = true :=
  Tree.checkToFrom_split_eq box12134_4_gram41_run box12134_4_gram41_left_eq box12134_4_gram41_right_eq box12134_4_gram42_checked box12134_4_gram45_checked

private def box12134_4_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_4_gram40_right.bind (run row12134Orientation.signs 1 0xb3a7))).map Grid.toRows)
private def box12134_4_gram54_run0 : Option (Grid 12) := box12134_4_gram54_run0Rows.map Grid.ofRows
private theorem box12134_4_gram54_run0_eq : (box12134_4_gram40_right.bind (run row12134Orientation.signs 1 0xb3a7)) = box12134_4_gram54_run0 := by decide +kernel

private theorem box12134_4_gram54_run : box12134_4_gram40_right.bind (run row12134Orientation.signs 1 0xb3a7) = box12134_4_gram54_run0 :=
  box12134_4_gram54_run0_eq

private def box12134_4_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_4_gram54_run0 0 0 3 9 (64837470614226) false).map Grid.toRows)
private def box12134_4_gram54_left : Option (Grid 12) := box12134_4_gram54_leftRows.map Grid.ofRows
private theorem box12134_4_gram54_left_eq : splitChild? row12134Orientation.signs box12134_4_gram54_run0 0 0 3 9 (64837470614226) false = box12134_4_gram54_left := by decide +kernel

private def box12134_4_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_4_gram54_run0 0 0 3 9 (64837470614226) true).map Grid.toRows)
private def box12134_4_gram54_right : Option (Grid 12) := box12134_4_gram54_rightRows.map Grid.ofRows
private theorem box12134_4_gram54_right_eq : splitChild? row12134Orientation.signs box12134_4_gram54_run0 0 0 3 9 (64837470614226) true = box12134_4_gram54_right := by decide +kernel

private def box12134_4_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_4_gram54_left.bind (run row12134Orientation.signs 22 0xb39443104031431043bab3944031431043bab3944031431043bab3944031431043bab39440314310403143b9))).map Grid.toRows)
private def box12134_4_gram55_run0 : Option (Grid 12) := box12134_4_gram55_run0Rows.map Grid.ofRows
private theorem box12134_4_gram55_run0_eq : (box12134_4_gram54_left.bind (run row12134Orientation.signs 22 0xb39443104031431043bab3944031431043bab3944031431043bab3944031431043bab39440314310403143b9)) = box12134_4_gram55_run0 := by decide +kernel

private theorem box12134_4_gram55_run : box12134_4_gram54_left.bind (run row12134Orientation.signs 22 0xb39443104031431043bab3944031431043bab3944031431043bab3944031431043bab39440314310403143b9) = box12134_4_gram55_run0 :=
  box12134_4_gram55_run0_eq

private def box12134_4_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_4_gram55_run0 0 0 9 10 (64837470614226) false).map Grid.toRows)
private def box12134_4_gram55_left : Option (Grid 12) := box12134_4_gram55_leftRows.map Grid.ofRows
private theorem box12134_4_gram55_left_eq : splitChild? row12134Orientation.signs box12134_4_gram55_run0 0 0 9 10 (64837470614226) false = box12134_4_gram55_left := by decide +kernel

private def box12134_4_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_4_gram55_run0 0 0 9 10 (64837470614226) true).map Grid.toRows)
private def box12134_4_gram55_right : Option (Grid 12) := box12134_4_gram55_rightRows.map Grid.ofRows
private theorem box12134_4_gram55_right_eq : splitChild? row12134Orientation.signs box12134_4_gram55_run0 0 0 9 10 (64837470614226) true = box12134_4_gram55_right := by decide +kernel

private def box12134_4_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_4_gram55_left.bind (run row12134Orientation.signs 32 0x94b343ba4398b3a7a385b765a894b394759375838473874084b9b8a9b4a953a995b853a84398a9b4b894a894708497a3a89384934031958084b9b4a953984398a9b4b89484939043431084b9b4a9a9b4b894849390314031431084b9b4a995b897a4b8a391434031))).map Grid.toRows)
private def box12134_4_gram56_run0 : Option (Grid 12) := box12134_4_gram56_run0Rows.map Grid.ofRows
private theorem box12134_4_gram56_run0_eq : (box12134_4_gram55_left.bind (run row12134Orientation.signs 32 0x94b343ba4398b3a7a385b765a894b394759375838473874084b9b8a9b4a953a995b853a84398a9b4b894a894708497a3a89384934031958084b9b4a953984398a9b4b89484939043431084b9b4a9a9b4b894849390314031431084b9b4a995b897a4b8a391434031)) = box12134_4_gram56_run0 := by decide +kernel

private def box12134_4_gram56_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_4_gram56_run0.bind (run row12134Orientation.signs 20 0x94b343ba4398b3a7a385b765a894b394759375838473874084b9b8a9b4a953a995b853a84398a9b4))).map Grid.toRows)
private def box12134_4_gram56_run32 : Option (Grid 12) := box12134_4_gram56_run32Rows.map Grid.ofRows
private theorem box12134_4_gram56_run32_eq : (box12134_4_gram56_run0.bind (run row12134Orientation.signs 20 0x94b343ba4398b3a7a385b765a894b394759375838473874084b9b8a9b4a953a995b853a84398a9b4)) = box12134_4_gram56_run32 := by decide +kernel

private theorem box12134_4_gram56_run : box12134_4_gram55_left.bind (run row12134Orientation.signs 52 0x94b343ba4398b3a7a385b765a894b394759375838473874084b9b8a9b4a953a995b853a84398a9b4b894a894708497a3a89384934031958084b9b4a953984398a9b4b89484939043431084b9b4a9a9b4b894849390314031431084b9b4a995b897a4b8a391434031) = box12134_4_gram56_run32 :=
  run_from_eq row12134Orientation.signs 32 20 0x94b343ba4398b3a7a385b765a894b394759375838473874084b9b8a9b4a953a995b853a84398a9b4b894a894708497a3a89384934031958084b9b4a953984398a9b4b89484939043431084b9b4a9a9b4b894849390314031431084b9b4a995b897a4b8a391434031 box12134_4_gram56_run0_eq (box12134_4_gram56_run32_eq)

def box12134_4_gram56 : Tree 12 := .close 52 0x94b343ba4398b3a7a385b765a894b394759375838473874084b9b8a9b4a953a995b853a84398a9b4b894a894708497a3a89384934031958084b9b4a953984398a9b4b89484939043431084b9b4a9a9b4b894849390314031431084b9b4a995b897a4b8a391434031
private theorem box12134_4_gram56_checked : box12134_4_gram56.checkToFrom row12134Orientation.signs (fun _ => false) box12134_4_gram55_left = true :=
  Tree.checkToFrom_close_eq box12134_4_gram56_run (by decide +kernel)

private def box12134_4_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_4_gram55_right.bind (run row12134Orientation.signs 2 0x43104031))).map Grid.toRows)
private def box12134_4_gram57_run0 : Option (Grid 12) := box12134_4_gram57_run0Rows.map Grid.ofRows
private theorem box12134_4_gram57_run0_eq : (box12134_4_gram55_right.bind (run row12134Orientation.signs 2 0x43104031)) = box12134_4_gram57_run0 := by decide +kernel

private theorem box12134_4_gram57_run : box12134_4_gram55_right.bind (run row12134Orientation.signs 2 0x43104031) = box12134_4_gram57_run0 :=
  box12134_4_gram57_run0_eq

private def box12134_4_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_4_gram57_run0 0 0 3 10 (-41371205271069) false).map Grid.toRows)
private def box12134_4_gram57_left : Option (Grid 12) := box12134_4_gram57_leftRows.map Grid.ofRows
private theorem box12134_4_gram57_left_eq : splitChild? row12134Orientation.signs box12134_4_gram57_run0 0 0 3 10 (-41371205271069) false = box12134_4_gram57_left := by decide +kernel

private def box12134_4_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_4_gram57_run0 0 0 3 10 (-41371205271069) true).map Grid.toRows)
private def box12134_4_gram57_right : Option (Grid 12) := box12134_4_gram57_rightRows.map Grid.ofRows
private theorem box12134_4_gram57_right_eq : splitChild? row12134Orientation.signs box12134_4_gram57_run0 0 0 3 10 (-41371205271069) true = box12134_4_gram57_right := by decide +kernel

private def box12134_4_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_4_gram57_left.bind (run row12134Orientation.signs 3 0xa3b9b3a7b7a3))).map Grid.toRows)
private def box12134_4_gram58_run0 : Option (Grid 12) := box12134_4_gram58_run0Rows.map Grid.ofRows
private theorem box12134_4_gram58_run0_eq : (box12134_4_gram57_left.bind (run row12134Orientation.signs 3 0xa3b9b3a7b7a3)) = box12134_4_gram58_run0 := by decide +kernel

private theorem box12134_4_gram58_run : box12134_4_gram57_left.bind (run row12134Orientation.signs 3 0xa3b9b3a7b7a3) = box12134_4_gram58_run0 :=
  box12134_4_gram58_run0_eq

def box12134_4_gram58 : Tree 12 := .close 3 0xa3b9b3a7b7a3
private theorem box12134_4_gram58_checked : box12134_4_gram58.checkToFrom row12134Orientation.signs (fun _ => false) box12134_4_gram57_left = true :=
  Tree.checkToFrom_close_eq box12134_4_gram58_run (by decide +kernel)

private def box12134_4_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_4_gram57_right.bind (run row12134Orientation.signs 32 0xb076b084705454a375837483874380437043403184b0b4805480b840431053ba84b953985098b076b3a493a4b0a490a4b894b7a3b4a38473a0738743a0438043704340318740431084b995b8b894b394b4a38493403143ba84b9b3a7b8a3b4a3))).map Grid.toRows)
private def box12134_4_gram59_run0 : Option (Grid 12) := box12134_4_gram59_run0Rows.map Grid.ofRows
private theorem box12134_4_gram59_run0_eq : (box12134_4_gram57_right.bind (run row12134Orientation.signs 32 0xb076b084705454a375837483874380437043403184b0b4805480b840431053ba84b953985098b076b3a493a4b0a490a4b894b7a3b4a38473a0738743a0438043704340318740431084b995b8b894b394b4a38493403143ba84b9b3a7b8a3b4a3)) = box12134_4_gram59_run0 := by decide +kernel

private def box12134_4_gram59_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_4_gram59_run0.bind (run row12134Orientation.signs 16 0xb076b084705454a375837483874380437043403184b0b4805480b840431053ba))).map Grid.toRows)
private def box12134_4_gram59_run32 : Option (Grid 12) := box12134_4_gram59_run32Rows.map Grid.ofRows
private theorem box12134_4_gram59_run32_eq : (box12134_4_gram59_run0.bind (run row12134Orientation.signs 16 0xb076b084705454a375837483874380437043403184b0b4805480b840431053ba)) = box12134_4_gram59_run32 := by decide +kernel

private theorem box12134_4_gram59_run : box12134_4_gram57_right.bind (run row12134Orientation.signs 48 0xb076b084705454a375837483874380437043403184b0b4805480b840431053ba84b953985098b076b3a493a4b0a490a4b894b7a3b4a38473a0738743a0438043704340318740431084b995b8b894b394b4a38493403143ba84b9b3a7b8a3b4a3) = box12134_4_gram59_run32 :=
  run_from_eq row12134Orientation.signs 32 16 0xb076b084705454a375837483874380437043403184b0b4805480b840431053ba84b953985098b076b3a493a4b0a490a4b894b7a3b4a38473a0738743a0438043704340318740431084b995b8b894b394b4a38493403143ba84b9b3a7b8a3b4a3 box12134_4_gram59_run0_eq (box12134_4_gram59_run32_eq)

def box12134_4_gram59 : Tree 12 := .close 48 0xb076b084705454a375837483874380437043403184b0b4805480b840431053ba84b953985098b076b3a493a4b0a490a4b894b7a3b4a38473a0738743a0438043704340318740431084b995b8b894b394b4a38493403143ba84b9b3a7b8a3b4a3
private theorem box12134_4_gram59_checked : box12134_4_gram59.checkToFrom row12134Orientation.signs (fun _ => false) box12134_4_gram57_right = true :=
  Tree.checkToFrom_close_eq box12134_4_gram59_run (by decide +kernel)

def box12134_4_gram57 : Tree 12 := .split 2 0x43104031 3 10 (-41371205271069) box12134_4_gram58 box12134_4_gram59
private theorem box12134_4_gram57_checked : box12134_4_gram57.checkToFrom row12134Orientation.signs (fun _ => false) box12134_4_gram55_right = true :=
  Tree.checkToFrom_split_eq box12134_4_gram57_run box12134_4_gram57_left_eq box12134_4_gram57_right_eq box12134_4_gram58_checked box12134_4_gram59_checked

def box12134_4_gram55 : Tree 12 := .split 22 0xb39443104031431043bab3944031431043bab3944031431043bab3944031431043bab39440314310403143b9 9 10 (64837470614226) box12134_4_gram56 box12134_4_gram57
private theorem box12134_4_gram55_checked : box12134_4_gram55.checkToFrom row12134Orientation.signs (fun _ => false) box12134_4_gram54_left = true :=
  Tree.checkToFrom_split_eq box12134_4_gram55_run box12134_4_gram55_left_eq box12134_4_gram55_right_eq box12134_4_gram56_checked box12134_4_gram57_checked

private theorem box12134_4_gram60_run : box12134_4_gram54_right.bind (run row12134Orientation.signs 0 0x0) = box12134_4_gram54_right :=
  run_from_zero row12134Orientation.signs 0 box12134_4_gram54_right

private def box12134_4_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_4_gram54_right 0 0 9 10 (64837470614226) false).map Grid.toRows)
private def box12134_4_gram60_left : Option (Grid 12) := box12134_4_gram60_leftRows.map Grid.ofRows
private theorem box12134_4_gram60_left_eq : splitChild? row12134Orientation.signs box12134_4_gram54_right 0 0 9 10 (64837470614226) false = box12134_4_gram60_left := by decide +kernel

private def box12134_4_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_4_gram54_right 0 0 9 10 (64837470614226) true).map Grid.toRows)
private def box12134_4_gram60_right : Option (Grid 12) := box12134_4_gram60_rightRows.map Grid.ofRows
private theorem box12134_4_gram60_right_eq : splitChild? row12134Orientation.signs box12134_4_gram54_right 0 0 9 10 (64837470614226) true = box12134_4_gram60_right := by decide +kernel

private def box12134_4_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_4_gram60_left.bind (run row12134Orientation.signs 28 0x304143bab3a7b794b394a39497838740431043a9a9b44031431084b9b4a943a9a9b440314310b4a943a9a9b44031b8a9b4a943a9a9b4b4a9))).map Grid.toRows)
private def box12134_4_gram61_run0 : Option (Grid 12) := box12134_4_gram61_run0Rows.map Grid.ofRows
private theorem box12134_4_gram61_run0_eq : (box12134_4_gram60_left.bind (run row12134Orientation.signs 28 0x304143bab3a7b794b394a39497838740431043a9a9b44031431084b9b4a943a9a9b440314310b4a943a9a9b44031b8a9b4a943a9a9b4b4a9)) = box12134_4_gram61_run0 := by decide +kernel

private theorem box12134_4_gram61_run : box12134_4_gram60_left.bind (run row12134Orientation.signs 28 0x304143bab3a7b794b394a39497838740431043a9a9b44031431084b9b4a943a9a9b440314310b4a943a9a9b44031b8a9b4a943a9a9b4b4a9) = box12134_4_gram61_run0 :=
  box12134_4_gram61_run0_eq

def box12134_4_gram61 : Tree 12 := .close 28 0x304143bab3a7b794b394a39497838740431043a9a9b44031431084b9b4a943a9a9b440314310b4a943a9a9b44031b8a9b4a943a9a9b4b4a9
private theorem box12134_4_gram61_checked : box12134_4_gram61.checkToFrom row12134Orientation.signs (fun _ => false) box12134_4_gram60_left = true :=
  Tree.checkToFrom_close_eq box12134_4_gram61_run (by decide +kernel)

private def box12134_4_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_4_gram60_right.bind (run row12134Orientation.signs 20 0x403143104031431040314310403143104031431043bab3a9b39440314310403143104031b4a943a9))).map Grid.toRows)
private def box12134_4_gram62_run0 : Option (Grid 12) := box12134_4_gram62_run0Rows.map Grid.ofRows
private theorem box12134_4_gram62_run0_eq : (box12134_4_gram60_right.bind (run row12134Orientation.signs 20 0x403143104031431040314310403143104031431043bab3a9b39440314310403143104031b4a943a9)) = box12134_4_gram62_run0 := by decide +kernel

private theorem box12134_4_gram62_run : box12134_4_gram60_right.bind (run row12134Orientation.signs 20 0x403143104031431040314310403143104031431043bab3a9b39440314310403143104031b4a943a9) = box12134_4_gram62_run0 :=
  box12134_4_gram62_run0_eq

private def box12134_4_gram62_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_4_gram62_run0 0 0 3 9 (88303735957384) false).map Grid.toRows)
private def box12134_4_gram62_left : Option (Grid 12) := box12134_4_gram62_leftRows.map Grid.ofRows
private theorem box12134_4_gram62_left_eq : splitChild? row12134Orientation.signs box12134_4_gram62_run0 0 0 3 9 (88303735957384) false = box12134_4_gram62_left := by decide +kernel

private def box12134_4_gram62_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_4_gram62_run0 0 0 3 9 (88303735957384) true).map Grid.toRows)
private def box12134_4_gram62_right : Option (Grid 12) := box12134_4_gram62_rightRows.map Grid.ofRows
private theorem box12134_4_gram62_right_eq : splitChild? row12134Orientation.signs box12134_4_gram62_run0 0 0 3 9 (88303735957384) true = box12134_4_gram62_right := by decide +kernel

private def box12134_4_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_4_gram62_left.bind (run row12134Orientation.signs 32 0x43b9b3a7b794a394b49397838740431043bab3a7b794b394a394b4a3978340318740431043bab3a7b794a3948493978340318740431043bab3a7b794a3948493978340318740431043baa39470814031431043baa394849381934031431043baa3944031431043baa3949174978340318740431043baa3948493403143104031431043bab394914340314310))).map Grid.toRows)
private def box12134_4_gram63_run0 : Option (Grid 12) := box12134_4_gram63_run0Rows.map Grid.ofRows
private theorem box12134_4_gram63_run0_eq : (box12134_4_gram62_left.bind (run row12134Orientation.signs 32 0x43b9b3a7b794a394b49397838740431043bab3a7b794b394a394b4a3978340318740431043bab3a7b794a3948493978340318740431043bab3a7b794a3948493978340318740431043baa39470814031431043baa394849381934031431043baa3944031431043baa3949174978340318740431043baa3948493403143104031431043bab394914340314310)) = box12134_4_gram63_run0 := by decide +kernel

private def box12134_4_gram63_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_4_gram63_run0.bind (run row12134Orientation.signs 32 0x43b9b3a7b794a394b49397838740431043bab3a7b794b394a394b4a3978340318740431043bab3a7b794a3948493978340318740431043bab3a7b794a3948493978340318740431043baa394))).map Grid.toRows)
private def box12134_4_gram63_run32 : Option (Grid 12) := box12134_4_gram63_run32Rows.map Grid.ofRows
private theorem box12134_4_gram63_run32_eq : (box12134_4_gram63_run0.bind (run row12134Orientation.signs 32 0x43b9b3a7b794a394b49397838740431043bab3a7b794b394a394b4a3978340318740431043bab3a7b794a3948493978340318740431043bab3a7b794a3948493978340318740431043baa394)) = box12134_4_gram63_run32 := by decide +kernel

private def box12134_4_gram63_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_4_gram63_run32.bind (run row12134Orientation.signs 6 0x43b9b3a7b794a394b4939783))).map Grid.toRows)
private def box12134_4_gram63_run64 : Option (Grid 12) := box12134_4_gram63_run64Rows.map Grid.ofRows
private theorem box12134_4_gram63_run64_eq : (box12134_4_gram63_run32.bind (run row12134Orientation.signs 6 0x43b9b3a7b794a394b4939783)) = box12134_4_gram63_run64 := by decide +kernel

private theorem box12134_4_gram63_run : box12134_4_gram62_left.bind (run row12134Orientation.signs 70 0x43b9b3a7b794a394b49397838740431043bab3a7b794b394a394b4a3978340318740431043bab3a7b794a3948493978340318740431043bab3a7b794a3948493978340318740431043baa39470814031431043baa394849381934031431043baa3944031431043baa3949174978340318740431043baa3948493403143104031431043bab394914340314310) = box12134_4_gram63_run64 :=
  run_from_eq row12134Orientation.signs 32 38 0x43b9b3a7b794a394b49397838740431043bab3a7b794b394a394b4a3978340318740431043bab3a7b794a3948493978340318740431043bab3a7b794a3948493978340318740431043baa39470814031431043baa394849381934031431043baa3944031431043baa3949174978340318740431043baa3948493403143104031431043bab394914340314310 box12134_4_gram63_run0_eq (run_from_eq row12134Orientation.signs 32 6 0x43b9b3a7b794a394b49397838740431043bab3a7b794b394a394b4a3978340318740431043bab3a7b794a3948493978340318740431043bab3a7b794a3948493978340318740431043baa394 box12134_4_gram63_run32_eq (box12134_4_gram63_run64_eq))

def box12134_4_gram63 : Tree 12 := .close 70 0x43b9b3a7b794a394b49397838740431043bab3a7b794b394a394b4a3978340318740431043bab3a7b794a3948493978340318740431043bab3a7b794a3948493978340318740431043baa39470814031431043baa394849381934031431043baa3944031431043baa3949174978340318740431043baa3948493403143104031431043bab394914340314310
private theorem box12134_4_gram63_checked : box12134_4_gram63.checkToFrom row12134Orientation.signs (fun _ => false) box12134_4_gram62_left = true :=
  Tree.checkToFrom_close_eq box12134_4_gram63_run (by decide +kernel)

private def box12134_4_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_4_gram62_right.bind (run row12134Orientation.signs 8 0x304143bab3a7b794a394978387408493))).map Grid.toRows)
private def box12134_4_gram64_run0 : Option (Grid 12) := box12134_4_gram64_run0Rows.map Grid.ofRows
private theorem box12134_4_gram64_run0_eq : (box12134_4_gram62_right.bind (run row12134Orientation.signs 8 0x304143bab3a7b794a394978387408493)) = box12134_4_gram64_run0 := by decide +kernel

private theorem box12134_4_gram64_run : box12134_4_gram62_right.bind (run row12134Orientation.signs 8 0x304143bab3a7b794a394978387408493) = box12134_4_gram64_run0 :=
  box12134_4_gram64_run0_eq

def box12134_4_gram64 : Tree 12 := .close 8 0x304143bab3a7b794a394978387408493
private theorem box12134_4_gram64_checked : box12134_4_gram64.checkToFrom row12134Orientation.signs (fun _ => false) box12134_4_gram62_right = true :=
  Tree.checkToFrom_close_eq box12134_4_gram64_run (by decide +kernel)

def box12134_4_gram62 : Tree 12 := .split 20 0x403143104031431040314310403143104031431043bab3a9b39440314310403143104031b4a943a9 3 9 (88303735957384) box12134_4_gram63 box12134_4_gram64
private theorem box12134_4_gram62_checked : box12134_4_gram62.checkToFrom row12134Orientation.signs (fun _ => false) box12134_4_gram60_right = true :=
  Tree.checkToFrom_split_eq box12134_4_gram62_run box12134_4_gram62_left_eq box12134_4_gram62_right_eq box12134_4_gram63_checked box12134_4_gram64_checked

def box12134_4_gram60 : Tree 12 := .split 0 0x0 9 10 (64837470614226) box12134_4_gram61 box12134_4_gram62
private theorem box12134_4_gram60_checked : box12134_4_gram60.checkToFrom row12134Orientation.signs (fun _ => false) box12134_4_gram54_right = true :=
  Tree.checkToFrom_split_eq box12134_4_gram60_run box12134_4_gram60_left_eq box12134_4_gram60_right_eq box12134_4_gram61_checked box12134_4_gram62_checked

def box12134_4_gram54 : Tree 12 := .split 1 0xb3a7 3 9 (64837470614226) box12134_4_gram55 box12134_4_gram60
private theorem box12134_4_gram54_checked : box12134_4_gram54.checkToFrom row12134Orientation.signs (fun _ => false) box12134_4_gram40_right = true :=
  Tree.checkToFrom_split_eq box12134_4_gram54_run box12134_4_gram54_left_eq box12134_4_gram54_right_eq box12134_4_gram55_checked box12134_4_gram60_checked

def box12134_4_gram40 : Tree 12 := .split 2 0xb4a997a4 3 10 (-64837470614227) box12134_4_gram41 box12134_4_gram54
private theorem box12134_4_gram40_checked : box12134_4_gram40.checkToFrom row12134Orientation.signs (fun _ => false) box12134_4_gram39_left = true :=
  Tree.checkToFrom_split_eq box12134_4_gram40_run box12134_4_gram40_left_eq box12134_4_gram40_right_eq box12134_4_gram41_checked box12134_4_gram54_checked

private def box12134_4_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_4_gram39_right.bind (run row12134Orientation.signs 1 0x91a4))).map Grid.toRows)
private def box12134_4_gram65_run0 : Option (Grid 12) := box12134_4_gram65_run0Rows.map Grid.ofRows
private theorem box12134_4_gram65_run0_eq : (box12134_4_gram39_right.bind (run row12134Orientation.signs 1 0x91a4)) = box12134_4_gram65_run0 := by decide +kernel

private theorem box12134_4_gram65_run : box12134_4_gram39_right.bind (run row12134Orientation.signs 1 0x91a4) = box12134_4_gram65_run0 :=
  box12134_4_gram65_run0_eq

private def box12134_4_gram65_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_4_gram65_run0 0 0 3 10 (-64837470614227) false).map Grid.toRows)
private def box12134_4_gram65_left : Option (Grid 12) := box12134_4_gram65_leftRows.map Grid.ofRows
private theorem box12134_4_gram65_left_eq : splitChild? row12134Orientation.signs box12134_4_gram65_run0 0 0 3 10 (-64837470614227) false = box12134_4_gram65_left := by decide +kernel

private def box12134_4_gram65_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_4_gram65_run0 0 0 3 10 (-64837470614227) true).map Grid.toRows)
private def box12134_4_gram65_right : Option (Grid 12) := box12134_4_gram65_rightRows.map Grid.ofRows
private theorem box12134_4_gram65_right_eq : splitChild? row12134Orientation.signs box12134_4_gram65_run0 0 0 3 10 (-64837470614227) true = box12134_4_gram65_right := by decide +kernel

private theorem box12134_4_gram66_run : box12134_4_gram65_left.bind (run row12134Orientation.signs 0 0x0) = box12134_4_gram65_left :=
  run_from_zero row12134Orientation.signs 0 box12134_4_gram65_left

private def box12134_4_gram66_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_4_gram65_left 0 0 9 10 (158702531986860) false).map Grid.toRows)
private def box12134_4_gram66_left : Option (Grid 12) := box12134_4_gram66_leftRows.map Grid.ofRows
private theorem box12134_4_gram66_left_eq : splitChild? row12134Orientation.signs box12134_4_gram65_left 0 0 9 10 (158702531986860) false = box12134_4_gram66_left := by decide +kernel

private def box12134_4_gram66_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_4_gram65_left 0 0 9 10 (158702531986860) true).map Grid.toRows)
private def box12134_4_gram66_right : Option (Grid 12) := box12134_4_gram66_rightRows.map Grid.ofRows
private theorem box12134_4_gram66_right_eq : splitChild? row12134Orientation.signs box12134_4_gram65_left 0 0 9 10 (158702531986860) true = box12134_4_gram66_right := by decide +kernel

private def box12134_4_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_4_gram66_left.bind (run row12134Orientation.signs 2 0x97bab4a9))).map Grid.toRows)
private def box12134_4_gram67_run0 : Option (Grid 12) := box12134_4_gram67_run0Rows.map Grid.ofRows
private theorem box12134_4_gram67_run0_eq : (box12134_4_gram66_left.bind (run row12134Orientation.signs 2 0x97bab4a9)) = box12134_4_gram67_run0 := by decide +kernel

private theorem box12134_4_gram67_run : box12134_4_gram66_left.bind (run row12134Orientation.signs 2 0x97bab4a9) = box12134_4_gram67_run0 :=
  box12134_4_gram67_run0_eq

private def box12134_4_gram67_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_4_gram67_run0 0 0 3 9 (64837470614226) false).map Grid.toRows)
private def box12134_4_gram67_left : Option (Grid 12) := box12134_4_gram67_leftRows.map Grid.ofRows
private theorem box12134_4_gram67_left_eq : splitChild? row12134Orientation.signs box12134_4_gram67_run0 0 0 3 9 (64837470614226) false = box12134_4_gram67_left := by decide +kernel

private def box12134_4_gram67_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_4_gram67_run0 0 0 3 9 (64837470614226) true).map Grid.toRows)
private def box12134_4_gram67_right : Option (Grid 12) := box12134_4_gram67_rightRows.map Grid.ofRows
private theorem box12134_4_gram67_right_eq : splitChild? row12134Orientation.signs box12134_4_gram67_run0 0 0 3 9 (64837470614226) true = box12134_4_gram67_right := by decide +kernel

private def box12134_4_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_4_gram67_left.bind (run row12134Orientation.signs 1 0x5398))).map Grid.toRows)
private def box12134_4_gram68_run0 : Option (Grid 12) := box12134_4_gram68_run0Rows.map Grid.ofRows
private theorem box12134_4_gram68_run0_eq : (box12134_4_gram67_left.bind (run row12134Orientation.signs 1 0x5398)) = box12134_4_gram68_run0 := by decide +kernel

private theorem box12134_4_gram68_run : box12134_4_gram67_left.bind (run row12134Orientation.signs 1 0x5398) = box12134_4_gram68_run0 :=
  box12134_4_gram68_run0_eq

private def box12134_4_gram68_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_4_gram68_run0 0 0 3 10 (-88303735957386) false).map Grid.toRows)
private def box12134_4_gram68_left : Option (Grid 12) := box12134_4_gram68_leftRows.map Grid.ofRows
private theorem box12134_4_gram68_left_eq : splitChild? row12134Orientation.signs box12134_4_gram68_run0 0 0 3 10 (-88303735957386) false = box12134_4_gram68_left := by decide +kernel

private def box12134_4_gram68_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_4_gram68_run0 0 0 3 10 (-88303735957386) true).map Grid.toRows)
private def box12134_4_gram68_right : Option (Grid 12) := box12134_4_gram68_rightRows.map Grid.ofRows
private theorem box12134_4_gram68_right_eq : splitChild? row12134Orientation.signs box12134_4_gram68_run0 0 0 3 10 (-88303735957386) true = box12134_4_gram68_right := by decide +kernel

private def box12134_4_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_4_gram68_left.bind (run row12134Orientation.signs 10 0x43bab39487a3a89343bab39443bab394b3a743a7))).map Grid.toRows)
private def box12134_4_gram69_run0 : Option (Grid 12) := box12134_4_gram69_run0Rows.map Grid.ofRows
private theorem box12134_4_gram69_run0_eq : (box12134_4_gram68_left.bind (run row12134Orientation.signs 10 0x43bab39487a3a89343bab39443bab394b3a743a7)) = box12134_4_gram69_run0 := by decide +kernel

private theorem box12134_4_gram69_run : box12134_4_gram68_left.bind (run row12134Orientation.signs 10 0x43bab39487a3a89343bab39443bab394b3a743a7) = box12134_4_gram69_run0 :=
  box12134_4_gram69_run0_eq

private def box12134_4_gram69_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_4_gram69_run0 0 0 9 10 (135236266643701) false).map Grid.toRows)
private def box12134_4_gram69_left : Option (Grid 12) := box12134_4_gram69_leftRows.map Grid.ofRows
private theorem box12134_4_gram69_left_eq : splitChild? row12134Orientation.signs box12134_4_gram69_run0 0 0 9 10 (135236266643701) false = box12134_4_gram69_left := by decide +kernel

private def box12134_4_gram69_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_4_gram69_run0 0 0 9 10 (135236266643701) true).map Grid.toRows)
private def box12134_4_gram69_right : Option (Grid 12) := box12134_4_gram69_rightRows.map Grid.ofRows
private theorem box12134_4_gram69_right_eq : splitChild? row12134Orientation.signs box12134_4_gram69_run0 0 0 9 10 (135236266643701) true = box12134_4_gram69_right := by decide +kernel

private def box12134_4_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_4_gram69_left.bind (run row12134Orientation.signs 6 0xb3a9b3a793a7a39797a39783))).map Grid.toRows)
private def box12134_4_gram70_run0 : Option (Grid 12) := box12134_4_gram70_run0Rows.map Grid.ofRows
private theorem box12134_4_gram70_run0_eq : (box12134_4_gram69_left.bind (run row12134Orientation.signs 6 0xb3a9b3a793a7a39797a39783)) = box12134_4_gram70_run0 := by decide +kernel

private theorem box12134_4_gram70_run : box12134_4_gram69_left.bind (run row12134Orientation.signs 6 0xb3a9b3a793a7a39797a39783) = box12134_4_gram70_run0 :=
  box12134_4_gram70_run0_eq

def box12134_4_gram70 : Tree 12 := .close 6 0xb3a9b3a793a7a39797a39783
private theorem box12134_4_gram70_checked : box12134_4_gram70.checkToFrom row12134Orientation.signs (fun _ => false) box12134_4_gram69_left = true :=
  Tree.checkToFrom_close_eq box12134_4_gram70_run (by decide +kernel)

private def box12134_4_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_4_gram69_right.bind (run row12134Orientation.signs 5 0x304143b9b4a943a9b394))).map Grid.toRows)
private def box12134_4_gram71_run0 : Option (Grid 12) := box12134_4_gram71_run0Rows.map Grid.ofRows
private theorem box12134_4_gram71_run0_eq : (box12134_4_gram69_right.bind (run row12134Orientation.signs 5 0x304143b9b4a943a9b394)) = box12134_4_gram71_run0 := by decide +kernel

private theorem box12134_4_gram71_run : box12134_4_gram69_right.bind (run row12134Orientation.signs 5 0x304143b9b4a943a9b394) = box12134_4_gram71_run0 :=
  box12134_4_gram71_run0_eq

def box12134_4_gram71 : Tree 12 := .close 5 0x304143b9b4a943a9b394
private theorem box12134_4_gram71_checked : box12134_4_gram71.checkToFrom row12134Orientation.signs (fun _ => false) box12134_4_gram69_right = true :=
  Tree.checkToFrom_close_eq box12134_4_gram71_run (by decide +kernel)

def box12134_4_gram69 : Tree 12 := .split 10 0x43bab39487a3a89343bab39443bab394b3a743a7 9 10 (135236266643701) box12134_4_gram70 box12134_4_gram71
private theorem box12134_4_gram69_checked : box12134_4_gram69.checkToFrom row12134Orientation.signs (fun _ => false) box12134_4_gram68_left = true :=
  Tree.checkToFrom_split_eq box12134_4_gram69_run box12134_4_gram69_left_eq box12134_4_gram69_right_eq box12134_4_gram70_checked box12134_4_gram71_checked

private def box12134_4_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_4_gram68_right.bind (run row12134Orientation.signs 32 0xb3a9a9b3b3a7b765b39475a3431093ba43a9b3944031431093ba43a95398b3a7b765b39475a34031431093ba43a995b85398b895b39440319580431093ba95b8b895b3949031403195804310917490314031431091a49783a1838173403143ba43a9b3a7b76587a375a3a893))).map Grid.toRows)
private def box12134_4_gram72_run0 : Option (Grid 12) := box12134_4_gram72_run0Rows.map Grid.ofRows
private theorem box12134_4_gram72_run0_eq : (box12134_4_gram68_right.bind (run row12134Orientation.signs 32 0xb3a9a9b3b3a7b765b39475a3431093ba43a9b3944031431093ba43a95398b3a7b765b39475a34031431093ba43a995b85398b895b39440319580431093ba95b8b895b3949031403195804310917490314031431091a49783a1838173403143ba43a9b3a7b76587a375a3a893)) = box12134_4_gram72_run0 := by decide +kernel

private def box12134_4_gram72_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_4_gram72_run0.bind (run row12134Orientation.signs 22 0xb3a9a9b3b3a7b765b39475a3431093ba43a9b3944031431093ba43a95398b3a7b765b39475a34031431093ba))).map Grid.toRows)
private def box12134_4_gram72_run32 : Option (Grid 12) := box12134_4_gram72_run32Rows.map Grid.ofRows
private theorem box12134_4_gram72_run32_eq : (box12134_4_gram72_run0.bind (run row12134Orientation.signs 22 0xb3a9a9b3b3a7b765b39475a3431093ba43a9b3944031431093ba43a95398b3a7b765b39475a34031431093ba)) = box12134_4_gram72_run32 := by decide +kernel

private theorem box12134_4_gram72_run : box12134_4_gram68_right.bind (run row12134Orientation.signs 54 0xb3a9a9b3b3a7b765b39475a3431093ba43a9b3944031431093ba43a95398b3a7b765b39475a34031431093ba43a995b85398b895b39440319580431093ba95b8b895b3949031403195804310917490314031431091a49783a1838173403143ba43a9b3a7b76587a375a3a893) = box12134_4_gram72_run32 :=
  run_from_eq row12134Orientation.signs 32 22 0xb3a9a9b3b3a7b765b39475a3431093ba43a9b3944031431093ba43a95398b3a7b765b39475a34031431093ba43a995b85398b895b39440319580431093ba95b8b895b3949031403195804310917490314031431091a49783a1838173403143ba43a9b3a7b76587a375a3a893 box12134_4_gram72_run0_eq (box12134_4_gram72_run32_eq)

def box12134_4_gram72 : Tree 12 := .close 54 0xb3a9a9b3b3a7b765b39475a3431093ba43a9b3944031431093ba43a95398b3a7b765b39475a34031431093ba43a995b85398b895b39440319580431093ba95b8b895b3949031403195804310917490314031431091a49783a1838173403143ba43a9b3a7b76587a375a3a893
private theorem box12134_4_gram72_checked : box12134_4_gram72.checkToFrom row12134Orientation.signs (fun _ => false) box12134_4_gram68_right = true :=
  Tree.checkToFrom_close_eq box12134_4_gram72_run (by decide +kernel)

def box12134_4_gram68 : Tree 12 := .split 1 0x5398 3 10 (-88303735957386) box12134_4_gram69 box12134_4_gram72
private theorem box12134_4_gram68_checked : box12134_4_gram68.checkToFrom row12134Orientation.signs (fun _ => false) box12134_4_gram67_left = true :=
  Tree.checkToFrom_split_eq box12134_4_gram68_run box12134_4_gram68_left_eq box12134_4_gram68_right_eq box12134_4_gram69_checked box12134_4_gram72_checked

private theorem box12134_4_gram73_run : box12134_4_gram67_right.bind (run row12134Orientation.signs 0 0x0) = box12134_4_gram67_right :=
  run_from_zero row12134Orientation.signs 0 box12134_4_gram67_right

private def box12134_4_gram73_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_4_gram67_right 0 0 3 9 (88303735957384) false).map Grid.toRows)
private def box12134_4_gram73_left : Option (Grid 12) := box12134_4_gram73_leftRows.map Grid.ofRows
private theorem box12134_4_gram73_left_eq : splitChild? row12134Orientation.signs box12134_4_gram67_right 0 0 3 9 (88303735957384) false = box12134_4_gram73_left := by decide +kernel

private def box12134_4_gram73_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_4_gram67_right 0 0 3 9 (88303735957384) true).map Grid.toRows)
private def box12134_4_gram73_right : Option (Grid 12) := box12134_4_gram73_rightRows.map Grid.ofRows
private theorem box12134_4_gram73_right_eq : splitChild? row12134Orientation.signs box12134_4_gram67_right 0 0 3 9 (88303735957384) true = box12134_4_gram73_right := by decide +kernel

private theorem box12134_4_gram74_run : box12134_4_gram73_left.bind (run row12134Orientation.signs 0 0x0) = box12134_4_gram73_left :=
  run_from_zero row12134Orientation.signs 0 box12134_4_gram73_left

private def box12134_4_gram74_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_4_gram73_left 0 0 3 10 (-88303735957386) false).map Grid.toRows)
private def box12134_4_gram74_left : Option (Grid 12) := box12134_4_gram74_leftRows.map Grid.ofRows
private theorem box12134_4_gram74_left_eq : splitChild? row12134Orientation.signs box12134_4_gram73_left 0 0 3 10 (-88303735957386) false = box12134_4_gram74_left := by decide +kernel

private def box12134_4_gram74_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_4_gram73_left 0 0 3 10 (-88303735957386) true).map Grid.toRows)
private def box12134_4_gram74_right : Option (Grid 12) := box12134_4_gram74_rightRows.map Grid.ofRows
private theorem box12134_4_gram74_right_eq : splitChild? row12134Orientation.signs box12134_4_gram73_left 0 0 3 10 (-88303735957386) true = box12134_4_gram74_right := by decide +kernel

private def box12134_4_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_4_gram74_left.bind (run row12134Orientation.signs 1 0xb3a7))).map Grid.toRows)
private def box12134_4_gram75_run0 : Option (Grid 12) := box12134_4_gram75_run0Rows.map Grid.ofRows
private theorem box12134_4_gram75_run0_eq : (box12134_4_gram74_left.bind (run row12134Orientation.signs 1 0xb3a7)) = box12134_4_gram75_run0 := by decide +kernel

private theorem box12134_4_gram75_run : box12134_4_gram74_left.bind (run row12134Orientation.signs 1 0xb3a7) = box12134_4_gram75_run0 :=
  box12134_4_gram75_run0_eq

private def box12134_4_gram75_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_4_gram75_run0 0 0 9 10 (135236266643701) false).map Grid.toRows)
private def box12134_4_gram75_left : Option (Grid 12) := box12134_4_gram75_leftRows.map Grid.ofRows
private theorem box12134_4_gram75_left_eq : splitChild? row12134Orientation.signs box12134_4_gram75_run0 0 0 9 10 (135236266643701) false = box12134_4_gram75_left := by decide +kernel

private def box12134_4_gram75_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_4_gram75_run0 0 0 9 10 (135236266643701) true).map Grid.toRows)
private def box12134_4_gram75_right : Option (Grid 12) := box12134_4_gram75_rightRows.map Grid.ofRows
private theorem box12134_4_gram75_right_eq : splitChild? row12134Orientation.signs box12134_4_gram75_run0 0 0 9 10 (135236266643701) true = box12134_4_gram75_right := by decide +kernel

private def box12134_4_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_4_gram75_left.bind (run row12134Orientation.signs 4 0x304143b9b4a943a9))).map Grid.toRows)
private def box12134_4_gram76_run0 : Option (Grid 12) := box12134_4_gram76_run0Rows.map Grid.ofRows
private theorem box12134_4_gram76_run0_eq : (box12134_4_gram75_left.bind (run row12134Orientation.signs 4 0x304143b9b4a943a9)) = box12134_4_gram76_run0 := by decide +kernel

private theorem box12134_4_gram76_run : box12134_4_gram75_left.bind (run row12134Orientation.signs 4 0x304143b9b4a943a9) = box12134_4_gram76_run0 :=
  box12134_4_gram76_run0_eq

def box12134_4_gram76 : Tree 12 := .close 4 0x304143b9b4a943a9
private theorem box12134_4_gram76_checked : box12134_4_gram76.checkToFrom row12134Orientation.signs (fun _ => false) box12134_4_gram75_left = true :=
  Tree.checkToFrom_close_eq box12134_4_gram76_run (by decide +kernel)

private def box12134_4_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_4_gram75_right.bind (run row12134Orientation.signs 9 0x7194917497a397839183817391a487a3a893))).map Grid.toRows)
private def box12134_4_gram77_run0 : Option (Grid 12) := box12134_4_gram77_run0Rows.map Grid.ofRows
private theorem box12134_4_gram77_run0_eq : (box12134_4_gram75_right.bind (run row12134Orientation.signs 9 0x7194917497a397839183817391a487a3a893)) = box12134_4_gram77_run0 := by decide +kernel

private theorem box12134_4_gram77_run : box12134_4_gram75_right.bind (run row12134Orientation.signs 9 0x7194917497a397839183817391a487a3a893) = box12134_4_gram77_run0 :=
  box12134_4_gram77_run0_eq

def box12134_4_gram77 : Tree 12 := .close 9 0x7194917497a397839183817391a487a3a893
private theorem box12134_4_gram77_checked : box12134_4_gram77.checkToFrom row12134Orientation.signs (fun _ => false) box12134_4_gram75_right = true :=
  Tree.checkToFrom_close_eq box12134_4_gram77_run (by decide +kernel)

def box12134_4_gram75 : Tree 12 := .split 1 0xb3a7 9 10 (135236266643701) box12134_4_gram76 box12134_4_gram77
private theorem box12134_4_gram75_checked : box12134_4_gram75.checkToFrom row12134Orientation.signs (fun _ => false) box12134_4_gram74_left = true :=
  Tree.checkToFrom_split_eq box12134_4_gram75_run box12134_4_gram75_left_eq box12134_4_gram75_right_eq box12134_4_gram76_checked box12134_4_gram77_checked

private def box12134_4_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_4_gram74_right.bind (run row12134Orientation.signs 7 0xa3b9b3a9b3944310403143a9b3a7))).map Grid.toRows)
private def box12134_4_gram78_run0 : Option (Grid 12) := box12134_4_gram78_run0Rows.map Grid.ofRows
private theorem box12134_4_gram78_run0_eq : (box12134_4_gram74_right.bind (run row12134Orientation.signs 7 0xa3b9b3a9b3944310403143a9b3a7)) = box12134_4_gram78_run0 := by decide +kernel

private theorem box12134_4_gram78_run : box12134_4_gram74_right.bind (run row12134Orientation.signs 7 0xa3b9b3a9b3944310403143a9b3a7) = box12134_4_gram78_run0 :=
  box12134_4_gram78_run0_eq

def box12134_4_gram78 : Tree 12 := .close 7 0xa3b9b3a9b3944310403143a9b3a7
private theorem box12134_4_gram78_checked : box12134_4_gram78.checkToFrom row12134Orientation.signs (fun _ => false) box12134_4_gram74_right = true :=
  Tree.checkToFrom_close_eq box12134_4_gram78_run (by decide +kernel)

def box12134_4_gram74 : Tree 12 := .split 0 0x0 3 10 (-88303735957386) box12134_4_gram75 box12134_4_gram78
private theorem box12134_4_gram74_checked : box12134_4_gram74.checkToFrom row12134Orientation.signs (fun _ => false) box12134_4_gram73_left = true :=
  Tree.checkToFrom_split_eq box12134_4_gram74_run box12134_4_gram74_left_eq box12134_4_gram74_right_eq box12134_4_gram75_checked box12134_4_gram78_checked

private def box12134_4_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_4_gram73_right.bind (run row12134Orientation.signs 1 0x8193))).map Grid.toRows)
private def box12134_4_gram79_run0 : Option (Grid 12) := box12134_4_gram79_run0Rows.map Grid.ofRows
private theorem box12134_4_gram79_run0_eq : (box12134_4_gram73_right.bind (run row12134Orientation.signs 1 0x8193)) = box12134_4_gram79_run0 := by decide +kernel

private theorem box12134_4_gram79_run : box12134_4_gram73_right.bind (run row12134Orientation.signs 1 0x8193) = box12134_4_gram79_run0 :=
  box12134_4_gram79_run0_eq

private def box12134_4_gram79_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_4_gram79_run0 0 0 3 10 (-88303735957386) false).map Grid.toRows)
private def box12134_4_gram79_left : Option (Grid 12) := box12134_4_gram79_leftRows.map Grid.ofRows
private theorem box12134_4_gram79_left_eq : splitChild? row12134Orientation.signs box12134_4_gram79_run0 0 0 3 10 (-88303735957386) false = box12134_4_gram79_left := by decide +kernel

private def box12134_4_gram79_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_4_gram79_run0 0 0 3 10 (-88303735957386) true).map Grid.toRows)
private def box12134_4_gram79_right : Option (Grid 12) := box12134_4_gram79_rightRows.map Grid.ofRows
private theorem box12134_4_gram79_right_eq : splitChild? row12134Orientation.signs box12134_4_gram79_run0 0 0 3 10 (-88303735957386) true = box12134_4_gram79_right := by decide +kernel

private def box12134_4_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_4_gram79_left.bind (run row12134Orientation.signs 16 0x9310917490a3a031903191a4a183a073a871a194978391837083817387a3a893))).map Grid.toRows)
private def box12134_4_gram80_run0 : Option (Grid 12) := box12134_4_gram80_run0Rows.map Grid.ofRows
private theorem box12134_4_gram80_run0_eq : (box12134_4_gram79_left.bind (run row12134Orientation.signs 16 0x9310917490a3a031903191a4a183a073a871a194978391837083817387a3a893)) = box12134_4_gram80_run0 := by decide +kernel

private theorem box12134_4_gram80_run : box12134_4_gram79_left.bind (run row12134Orientation.signs 16 0x9310917490a3a031903191a4a183a073a871a194978391837083817387a3a893) = box12134_4_gram80_run0 :=
  box12134_4_gram80_run0_eq

def box12134_4_gram80 : Tree 12 := .close 16 0x9310917490a3a031903191a4a183a073a871a194978391837083817387a3a893
private theorem box12134_4_gram80_checked : box12134_4_gram80.checkToFrom row12134Orientation.signs (fun _ => false) box12134_4_gram79_left = true :=
  Tree.checkToFrom_close_eq box12134_4_gram80_run (by decide +kernel)

private def box12134_4_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_4_gram79_right.bind (run row12134Orientation.signs 32 0xa91091a7917497a39783a073a0318740a130913090a4a094708490a38493a093a0734031431090a470848493a073a04140314310a194918370838173403143ba43a9b3a787a3a893))).map Grid.toRows)
private def box12134_4_gram81_run0 : Option (Grid 12) := box12134_4_gram81_run0Rows.map Grid.ofRows
private theorem box12134_4_gram81_run0_eq : (box12134_4_gram79_right.bind (run row12134Orientation.signs 32 0xa91091a7917497a39783a073a0318740a130913090a4a094708490a38493a093a0734031431090a470848493a073a04140314310a194918370838173403143ba43a9b3a787a3a893)) = box12134_4_gram81_run0 := by decide +kernel

private def box12134_4_gram81_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_4_gram81_run0.bind (run row12134Orientation.signs 4 0xa91091a7917497a3))).map Grid.toRows)
private def box12134_4_gram81_run32 : Option (Grid 12) := box12134_4_gram81_run32Rows.map Grid.ofRows
private theorem box12134_4_gram81_run32_eq : (box12134_4_gram81_run0.bind (run row12134Orientation.signs 4 0xa91091a7917497a3)) = box12134_4_gram81_run32 := by decide +kernel

private theorem box12134_4_gram81_run : box12134_4_gram79_right.bind (run row12134Orientation.signs 36 0xa91091a7917497a39783a073a0318740a130913090a4a094708490a38493a093a0734031431090a470848493a073a04140314310a194918370838173403143ba43a9b3a787a3a893) = box12134_4_gram81_run32 :=
  run_from_eq row12134Orientation.signs 32 4 0xa91091a7917497a39783a073a0318740a130913090a4a094708490a38493a093a0734031431090a470848493a073a04140314310a194918370838173403143ba43a9b3a787a3a893 box12134_4_gram81_run0_eq (box12134_4_gram81_run32_eq)

def box12134_4_gram81 : Tree 12 := .close 36 0xa91091a7917497a39783a073a0318740a130913090a4a094708490a38493a093a0734031431090a470848493a073a04140314310a194918370838173403143ba43a9b3a787a3a893
private theorem box12134_4_gram81_checked : box12134_4_gram81.checkToFrom row12134Orientation.signs (fun _ => false) box12134_4_gram79_right = true :=
  Tree.checkToFrom_close_eq box12134_4_gram81_run (by decide +kernel)

def box12134_4_gram79 : Tree 12 := .split 1 0x8193 3 10 (-88303735957386) box12134_4_gram80 box12134_4_gram81
private theorem box12134_4_gram79_checked : box12134_4_gram79.checkToFrom row12134Orientation.signs (fun _ => false) box12134_4_gram73_right = true :=
  Tree.checkToFrom_split_eq box12134_4_gram79_run box12134_4_gram79_left_eq box12134_4_gram79_right_eq box12134_4_gram80_checked box12134_4_gram81_checked

def box12134_4_gram73 : Tree 12 := .split 0 0x0 3 9 (88303735957384) box12134_4_gram74 box12134_4_gram79
private theorem box12134_4_gram73_checked : box12134_4_gram73.checkToFrom row12134Orientation.signs (fun _ => false) box12134_4_gram67_right = true :=
  Tree.checkToFrom_split_eq box12134_4_gram73_run box12134_4_gram73_left_eq box12134_4_gram73_right_eq box12134_4_gram74_checked box12134_4_gram79_checked

def box12134_4_gram67 : Tree 12 := .split 2 0x97bab4a9 3 9 (64837470614226) box12134_4_gram68 box12134_4_gram73
private theorem box12134_4_gram67_checked : box12134_4_gram67.checkToFrom row12134Orientation.signs (fun _ => false) box12134_4_gram66_left = true :=
  Tree.checkToFrom_split_eq box12134_4_gram67_run box12134_4_gram67_left_eq box12134_4_gram67_right_eq box12134_4_gram68_checked box12134_4_gram73_checked

private def box12134_4_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_4_gram66_right.bind (run row12134Orientation.signs 32 0x54b987a3a89595809031917497ba97a8b76575b487a354b9a895b4959580903150989174903197ba97a8917487a3a895b76575b497ba95ba84ba54ba54b9b4a997a491a4a194))).map Grid.toRows)
private def box12134_4_gram82_run0 : Option (Grid 12) := box12134_4_gram82_run0Rows.map Grid.ofRows
private theorem box12134_4_gram82_run0_eq : (box12134_4_gram66_right.bind (run row12134Orientation.signs 32 0x54b987a3a89595809031917497ba97a8b76575b487a354b9a895b4959580903150989174903197ba97a8917487a3a895b76575b497ba95ba84ba54ba54b9b4a997a491a4a194)) = box12134_4_gram82_run0 := by decide +kernel

private def box12134_4_gram82_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_4_gram82_run0.bind (run row12134Orientation.signs 3 0x54b987a3a895))).map Grid.toRows)
private def box12134_4_gram82_run32 : Option (Grid 12) := box12134_4_gram82_run32Rows.map Grid.ofRows
private theorem box12134_4_gram82_run32_eq : (box12134_4_gram82_run0.bind (run row12134Orientation.signs 3 0x54b987a3a895)) = box12134_4_gram82_run32 := by decide +kernel

private theorem box12134_4_gram82_run : box12134_4_gram66_right.bind (run row12134Orientation.signs 35 0x54b987a3a89595809031917497ba97a8b76575b487a354b9a895b4959580903150989174903197ba97a8917487a3a895b76575b497ba95ba84ba54ba54b9b4a997a491a4a194) = box12134_4_gram82_run32 :=
  run_from_eq row12134Orientation.signs 32 3 0x54b987a3a89595809031917497ba97a8b76575b487a354b9a895b4959580903150989174903197ba97a8917487a3a895b76575b497ba95ba84ba54ba54b9b4a997a491a4a194 box12134_4_gram82_run0_eq (box12134_4_gram82_run32_eq)

private def box12134_4_gram82_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_4_gram82_run32 0 0 3 9 (64837470614226) false).map Grid.toRows)
private def box12134_4_gram82_left : Option (Grid 12) := box12134_4_gram82_leftRows.map Grid.ofRows
private theorem box12134_4_gram82_left_eq : splitChild? row12134Orientation.signs box12134_4_gram82_run32 0 0 3 9 (64837470614226) false = box12134_4_gram82_left := by decide +kernel

private def box12134_4_gram82_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_4_gram82_run32 0 0 3 9 (64837470614226) true).map Grid.toRows)
private def box12134_4_gram82_right : Option (Grid 12) := box12134_4_gram82_rightRows.map Grid.ofRows
private theorem box12134_4_gram82_right_eq : splitChild? row12134Orientation.signs box12134_4_gram82_run32 0 0 3 9 (64837470614226) true = box12134_4_gram82_right := by decide +kernel

private def box12134_4_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_4_gram82_left.bind (run row12134Orientation.signs 26 0xa3b9b3a793b5b395b75493ba54b9a3b953b9b398b3a7b895b765759195809174519397835183817390315398917487a3a8939783))).map Grid.toRows)
private def box12134_4_gram83_run0 : Option (Grid 12) := box12134_4_gram83_run0Rows.map Grid.ofRows
private theorem box12134_4_gram83_run0_eq : (box12134_4_gram82_left.bind (run row12134Orientation.signs 26 0xa3b9b3a793b5b395b75493ba54b9a3b953b9b398b3a7b895b765759195809174519397835183817390315398917487a3a8939783)) = box12134_4_gram83_run0 := by decide +kernel

private theorem box12134_4_gram83_run : box12134_4_gram82_left.bind (run row12134Orientation.signs 26 0xa3b9b3a793b5b395b75493ba54b9a3b953b9b398b3a7b895b765759195809174519397835183817390315398917487a3a8939783) = box12134_4_gram83_run0 :=
  box12134_4_gram83_run0_eq

def box12134_4_gram83 : Tree 12 := .close 26 0xa3b9b3a793b5b395b75493ba54b9a3b953b9b398b3a7b895b765759195809174519397835183817390315398917487a3a8939783
private theorem box12134_4_gram83_checked : box12134_4_gram83.checkToFrom row12134Orientation.signs (fun _ => false) box12134_4_gram82_left = true :=
  Tree.checkToFrom_close_eq box12134_4_gram83_run (by decide +kernel)

private def box12134_4_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_4_gram82_right.bind (run row12134Orientation.signs 32 0x407370434031431070a8a09890a4a89487a3a093a0737081847187419031403143bab4a84398b3a7a89491748174819371839781847197bab76575b49174819397838173))).map Grid.toRows)
private def box12134_4_gram84_run0 : Option (Grid 12) := box12134_4_gram84_run0Rows.map Grid.ofRows
private theorem box12134_4_gram84_run0_eq : (box12134_4_gram82_right.bind (run row12134Orientation.signs 32 0x407370434031431070a8a09890a4a89487a3a093a0737081847187419031403143bab4a84398b3a7a89491748174819371839781847197bab76575b49174819397838173)) = box12134_4_gram84_run0 := by decide +kernel

private def box12134_4_gram84_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_4_gram84_run0.bind (run row12134Orientation.signs 2 0x40737043))).map Grid.toRows)
private def box12134_4_gram84_run32 : Option (Grid 12) := box12134_4_gram84_run32Rows.map Grid.ofRows
private theorem box12134_4_gram84_run32_eq : (box12134_4_gram84_run0.bind (run row12134Orientation.signs 2 0x40737043)) = box12134_4_gram84_run32 := by decide +kernel

private theorem box12134_4_gram84_run : box12134_4_gram82_right.bind (run row12134Orientation.signs 34 0x407370434031431070a8a09890a4a89487a3a093a0737081847187419031403143bab4a84398b3a7a89491748174819371839781847197bab76575b49174819397838173) = box12134_4_gram84_run32 :=
  run_from_eq row12134Orientation.signs 32 2 0x407370434031431070a8a09890a4a89487a3a093a0737081847187419031403143bab4a84398b3a7a89491748174819371839781847197bab76575b49174819397838173 box12134_4_gram84_run0_eq (box12134_4_gram84_run32_eq)

def box12134_4_gram84 : Tree 12 := .close 34 0x407370434031431070a8a09890a4a89487a3a093a0737081847187419031403143bab4a84398b3a7a89491748174819371839781847197bab76575b49174819397838173
private theorem box12134_4_gram84_checked : box12134_4_gram84.checkToFrom row12134Orientation.signs (fun _ => false) box12134_4_gram82_right = true :=
  Tree.checkToFrom_close_eq box12134_4_gram84_run (by decide +kernel)

def box12134_4_gram82 : Tree 12 := .split 35 0x54b987a3a89595809031917497ba97a8b76575b487a354b9a895b4959580903150989174903197ba97a8917487a3a895b76575b497ba95ba84ba54ba54b9b4a997a491a4a194 3 9 (64837470614226) box12134_4_gram83 box12134_4_gram84
private theorem box12134_4_gram82_checked : box12134_4_gram82.checkToFrom row12134Orientation.signs (fun _ => false) box12134_4_gram66_right = true :=
  Tree.checkToFrom_split_eq box12134_4_gram82_run box12134_4_gram82_left_eq box12134_4_gram82_right_eq box12134_4_gram83_checked box12134_4_gram84_checked

def box12134_4_gram66 : Tree 12 := .split 0 0x0 9 10 (158702531986860) box12134_4_gram67 box12134_4_gram82
private theorem box12134_4_gram66_checked : box12134_4_gram66.checkToFrom row12134Orientation.signs (fun _ => false) box12134_4_gram65_left = true :=
  Tree.checkToFrom_split_eq box12134_4_gram66_run box12134_4_gram66_left_eq box12134_4_gram66_right_eq box12134_4_gram67_checked box12134_4_gram82_checked

private def box12134_4_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_4_gram65_right.bind (run row12134Orientation.signs 1 0xb3a7))).map Grid.toRows)
private def box12134_4_gram85_run0 : Option (Grid 12) := box12134_4_gram85_run0Rows.map Grid.ofRows
private theorem box12134_4_gram85_run0_eq : (box12134_4_gram65_right.bind (run row12134Orientation.signs 1 0xb3a7)) = box12134_4_gram85_run0 := by decide +kernel

private theorem box12134_4_gram85_run : box12134_4_gram65_right.bind (run row12134Orientation.signs 1 0xb3a7) = box12134_4_gram85_run0 :=
  box12134_4_gram85_run0_eq

private def box12134_4_gram85_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_4_gram85_run0 0 0 9 10 (158702531986860) false).map Grid.toRows)
private def box12134_4_gram85_left : Option (Grid 12) := box12134_4_gram85_leftRows.map Grid.ofRows
private theorem box12134_4_gram85_left_eq : splitChild? row12134Orientation.signs box12134_4_gram85_run0 0 0 9 10 (158702531986860) false = box12134_4_gram85_left := by decide +kernel

private def box12134_4_gram85_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_4_gram85_run0 0 0 9 10 (158702531986860) true).map Grid.toRows)
private def box12134_4_gram85_right : Option (Grid 12) := box12134_4_gram85_rightRows.map Grid.ofRows
private theorem box12134_4_gram85_right_eq : splitChild? row12134Orientation.signs box12134_4_gram85_run0 0 0 9 10 (158702531986860) true = box12134_4_gram85_right := by decide +kernel

private def box12134_4_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_4_gram85_left.bind (run row12134Orientation.signs 1 0xb4a9))).map Grid.toRows)
private def box12134_4_gram86_run0 : Option (Grid 12) := box12134_4_gram86_run0Rows.map Grid.ofRows
private theorem box12134_4_gram86_run0_eq : (box12134_4_gram85_left.bind (run row12134Orientation.signs 1 0xb4a9)) = box12134_4_gram86_run0 := by decide +kernel

private theorem box12134_4_gram86_run : box12134_4_gram85_left.bind (run row12134Orientation.signs 1 0xb4a9) = box12134_4_gram86_run0 :=
  box12134_4_gram86_run0_eq

private def box12134_4_gram86_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_4_gram86_run0 0 0 3 9 (64837470614226) false).map Grid.toRows)
private def box12134_4_gram86_left : Option (Grid 12) := box12134_4_gram86_leftRows.map Grid.ofRows
private theorem box12134_4_gram86_left_eq : splitChild? row12134Orientation.signs box12134_4_gram86_run0 0 0 3 9 (64837470614226) false = box12134_4_gram86_left := by decide +kernel

private def box12134_4_gram86_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_4_gram86_run0 0 0 3 9 (64837470614226) true).map Grid.toRows)
private def box12134_4_gram86_right : Option (Grid 12) := box12134_4_gram86_rightRows.map Grid.ofRows
private theorem box12134_4_gram86_right_eq : splitChild? row12134Orientation.signs box12134_4_gram86_run0 0 0 3 9 (64837470614226) true = box12134_4_gram86_right := by decide +kernel

private def box12134_4_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_4_gram86_left.bind (run row12134Orientation.signs 9 0x304143bab4a9a9b3b3a9b3944310403143a9))).map Grid.toRows)
private def box12134_4_gram87_run0 : Option (Grid 12) := box12134_4_gram87_run0Rows.map Grid.ofRows
private theorem box12134_4_gram87_run0_eq : (box12134_4_gram86_left.bind (run row12134Orientation.signs 9 0x304143bab4a9a9b3b3a9b3944310403143a9)) = box12134_4_gram87_run0 := by decide +kernel

private theorem box12134_4_gram87_run : box12134_4_gram86_left.bind (run row12134Orientation.signs 9 0x304143bab4a9a9b3b3a9b3944310403143a9) = box12134_4_gram87_run0 :=
  box12134_4_gram87_run0_eq

def box12134_4_gram87 : Tree 12 := .close 9 0x304143bab4a9a9b3b3a9b3944310403143a9
private theorem box12134_4_gram87_checked : box12134_4_gram87.checkToFrom row12134Orientation.signs (fun _ => false) box12134_4_gram86_left = true :=
  Tree.checkToFrom_close_eq box12134_4_gram87_run (by decide +kernel)

private def box12134_4_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_4_gram86_right.bind (run row12134Orientation.signs 17 0xa3b9b3a9b3a7a394b7a343bab3a9b3a7b3944310a3944031431040314310403143a9))).map Grid.toRows)
private def box12134_4_gram88_run0 : Option (Grid 12) := box12134_4_gram88_run0Rows.map Grid.ofRows
private theorem box12134_4_gram88_run0_eq : (box12134_4_gram86_right.bind (run row12134Orientation.signs 17 0xa3b9b3a9b3a7a394b7a343bab3a9b3a7b3944310a3944031431040314310403143a9)) = box12134_4_gram88_run0 := by decide +kernel

private theorem box12134_4_gram88_run : box12134_4_gram86_right.bind (run row12134Orientation.signs 17 0xa3b9b3a9b3a7a394b7a343bab3a9b3a7b3944310a3944031431040314310403143a9) = box12134_4_gram88_run0 :=
  box12134_4_gram88_run0_eq

def box12134_4_gram88 : Tree 12 := .close 17 0xa3b9b3a9b3a7a394b7a343bab3a9b3a7b3944310a3944031431040314310403143a9
private theorem box12134_4_gram88_checked : box12134_4_gram88.checkToFrom row12134Orientation.signs (fun _ => false) box12134_4_gram86_right = true :=
  Tree.checkToFrom_close_eq box12134_4_gram88_run (by decide +kernel)

def box12134_4_gram86 : Tree 12 := .split 1 0xb4a9 3 9 (64837470614226) box12134_4_gram87 box12134_4_gram88
private theorem box12134_4_gram86_checked : box12134_4_gram86.checkToFrom row12134Orientation.signs (fun _ => false) box12134_4_gram85_left = true :=
  Tree.checkToFrom_split_eq box12134_4_gram86_run box12134_4_gram86_left_eq box12134_4_gram86_right_eq box12134_4_gram87_checked box12134_4_gram88_checked

private def box12134_4_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_4_gram85_right.bind (run row12134Orientation.signs 7 0x95ba84bab4a9539895a491a4a194))).map Grid.toRows)
private def box12134_4_gram89_run0 : Option (Grid 12) := box12134_4_gram89_run0Rows.map Grid.ofRows
private theorem box12134_4_gram89_run0_eq : (box12134_4_gram85_right.bind (run row12134Orientation.signs 7 0x95ba84bab4a9539895a491a4a194)) = box12134_4_gram89_run0 := by decide +kernel

private theorem box12134_4_gram89_run : box12134_4_gram85_right.bind (run row12134Orientation.signs 7 0x95ba84bab4a9539895a491a4a194) = box12134_4_gram89_run0 :=
  box12134_4_gram89_run0_eq

private def box12134_4_gram89_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_4_gram89_run0 0 0 3 9 (69896853955427) false).map Grid.toRows)
private def box12134_4_gram89_left : Option (Grid 12) := box12134_4_gram89_leftRows.map Grid.ofRows
private theorem box12134_4_gram89_left_eq : splitChild? row12134Orientation.signs box12134_4_gram89_run0 0 0 3 9 (69896853955427) false = box12134_4_gram89_left := by decide +kernel

private def box12134_4_gram89_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_4_gram89_run0 0 0 3 9 (69896853955427) true).map Grid.toRows)
private def box12134_4_gram89_right : Option (Grid 12) := box12134_4_gram89_rightRows.map Grid.ofRows
private theorem box12134_4_gram89_right_eq : splitChild? row12134Orientation.signs box12134_4_gram89_run0 0 0 3 9 (69896853955427) true = box12134_4_gram89_right := by decide +kernel

private def box12134_4_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_4_gram89_left.bind (run row12134Orientation.signs 7 0xa3b9b3a993a8b398b895a893a983))).map Grid.toRows)
private def box12134_4_gram90_run0 : Option (Grid 12) := box12134_4_gram90_run0Rows.map Grid.ofRows
private theorem box12134_4_gram90_run0_eq : (box12134_4_gram89_left.bind (run row12134Orientation.signs 7 0xa3b9b3a993a8b398b895a893a983)) = box12134_4_gram90_run0 := by decide +kernel

private theorem box12134_4_gram90_run : box12134_4_gram89_left.bind (run row12134Orientation.signs 7 0xa3b9b3a993a8b398b895a893a983) = box12134_4_gram90_run0 :=
  box12134_4_gram90_run0_eq

def box12134_4_gram90 : Tree 12 := .close 7 0xa3b9b3a993a8b398b895a893a983
private theorem box12134_4_gram90_checked : box12134_4_gram90.checkToFrom row12134Orientation.signs (fun _ => false) box12134_4_gram89_left = true :=
  Tree.checkToFrom_close_eq box12134_4_gram90_run (by decide +kernel)

private def box12134_4_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_4_gram89_right.bind (run row12134Orientation.signs 14 0x97ba97a5b76575a3958053a8a8959031917497ba43a997a5b76575a3))).map Grid.toRows)
private def box12134_4_gram91_run0 : Option (Grid 12) := box12134_4_gram91_run0Rows.map Grid.ofRows
private theorem box12134_4_gram91_run0_eq : (box12134_4_gram89_right.bind (run row12134Orientation.signs 14 0x97ba97a5b76575a3958053a8a8959031917497ba43a997a5b76575a3)) = box12134_4_gram91_run0 := by decide +kernel

private theorem box12134_4_gram91_run : box12134_4_gram89_right.bind (run row12134Orientation.signs 14 0x97ba97a5b76575a3958053a8a8959031917497ba43a997a5b76575a3) = box12134_4_gram91_run0 :=
  box12134_4_gram91_run0_eq

private def box12134_4_gram91_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_4_gram91_run0 0 0 3 10 (-41371205271069) false).map Grid.toRows)
private def box12134_4_gram91_left : Option (Grid 12) := box12134_4_gram91_leftRows.map Grid.ofRows
private theorem box12134_4_gram91_left_eq : splitChild? row12134Orientation.signs box12134_4_gram91_run0 0 0 3 10 (-41371205271069) false = box12134_4_gram91_left := by decide +kernel

private def box12134_4_gram91_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_4_gram91_run0 0 0 3 10 (-41371205271069) true).map Grid.toRows)
private def box12134_4_gram91_right : Option (Grid 12) := box12134_4_gram91_rightRows.map Grid.ofRows
private theorem box12134_4_gram91_right_eq : splitChild? row12134Orientation.signs box12134_4_gram91_run0 0 0 3 10 (-41371205271069) true = box12134_4_gram91_right := by decide +kernel

private def box12134_4_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_4_gram91_left.bind (run row12134Orientation.signs 31 0x90baa098b0a490a4a09490a3a073a081708140314310b4a8a894a1948193439140818471403191a4a19491748193a0939783a1838173917487a3a8938193))).map Grid.toRows)
private def box12134_4_gram92_run0 : Option (Grid 12) := box12134_4_gram92_run0Rows.map Grid.ofRows
private theorem box12134_4_gram92_run0_eq : (box12134_4_gram91_left.bind (run row12134Orientation.signs 31 0x90baa098b0a490a4a09490a3a073a081708140314310b4a8a894a1948193439140818471403191a4a19491748193a0939783a1838173917487a3a8938193)) = box12134_4_gram92_run0 := by decide +kernel

private theorem box12134_4_gram92_run : box12134_4_gram91_left.bind (run row12134Orientation.signs 31 0x90baa098b0a490a4a09490a3a073a081708140314310b4a8a894a1948193439140818471403191a4a19491748193a0939783a1838173917487a3a8938193) = box12134_4_gram92_run0 :=
  box12134_4_gram92_run0_eq

def box12134_4_gram92 : Tree 12 := .close 31 0x90baa098b0a490a4a09490a3a073a081708140314310b4a8a894a1948193439140818471403191a4a19491748193a0939783a1838173917487a3a8938193
private theorem box12134_4_gram92_checked : box12134_4_gram92.checkToFrom row12134Orientation.signs (fun _ => false) box12134_4_gram91_left = true :=
  Tree.checkToFrom_close_eq box12134_4_gram92_run (by decide +kernel)

private def box12134_4_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_4_gram91_right.bind (run row12134Orientation.signs 15 0xa3b9b3a9b3a793a4b394a3944310b495b76575a34031431043a9a9834031))).map Grid.toRows)
private def box12134_4_gram93_run0 : Option (Grid 12) := box12134_4_gram93_run0Rows.map Grid.ofRows
private theorem box12134_4_gram93_run0_eq : (box12134_4_gram91_right.bind (run row12134Orientation.signs 15 0xa3b9b3a9b3a793a4b394a3944310b495b76575a34031431043a9a9834031)) = box12134_4_gram93_run0 := by decide +kernel

private theorem box12134_4_gram93_run : box12134_4_gram91_right.bind (run row12134Orientation.signs 15 0xa3b9b3a9b3a793a4b394a3944310b495b76575a34031431043a9a9834031) = box12134_4_gram93_run0 :=
  box12134_4_gram93_run0_eq

def box12134_4_gram93 : Tree 12 := .close 15 0xa3b9b3a9b3a793a4b394a3944310b495b76575a34031431043a9a9834031
private theorem box12134_4_gram93_checked : box12134_4_gram93.checkToFrom row12134Orientation.signs (fun _ => false) box12134_4_gram91_right = true :=
  Tree.checkToFrom_close_eq box12134_4_gram93_run (by decide +kernel)

def box12134_4_gram91 : Tree 12 := .split 14 0x97ba97a5b76575a3958053a8a8959031917497ba43a997a5b76575a3 3 10 (-41371205271069) box12134_4_gram92 box12134_4_gram93
private theorem box12134_4_gram91_checked : box12134_4_gram91.checkToFrom row12134Orientation.signs (fun _ => false) box12134_4_gram89_right = true :=
  Tree.checkToFrom_split_eq box12134_4_gram91_run box12134_4_gram91_left_eq box12134_4_gram91_right_eq box12134_4_gram92_checked box12134_4_gram93_checked

def box12134_4_gram89 : Tree 12 := .split 7 0x95ba84bab4a9539895a491a4a194 3 9 (69896853955427) box12134_4_gram90 box12134_4_gram91
private theorem box12134_4_gram89_checked : box12134_4_gram89.checkToFrom row12134Orientation.signs (fun _ => false) box12134_4_gram85_right = true :=
  Tree.checkToFrom_split_eq box12134_4_gram89_run box12134_4_gram89_left_eq box12134_4_gram89_right_eq box12134_4_gram90_checked box12134_4_gram91_checked

def box12134_4_gram85 : Tree 12 := .split 1 0xb3a7 9 10 (158702531986860) box12134_4_gram86 box12134_4_gram89
private theorem box12134_4_gram85_checked : box12134_4_gram85.checkToFrom row12134Orientation.signs (fun _ => false) box12134_4_gram65_right = true :=
  Tree.checkToFrom_split_eq box12134_4_gram85_run box12134_4_gram85_left_eq box12134_4_gram85_right_eq box12134_4_gram86_checked box12134_4_gram89_checked

def box12134_4_gram65 : Tree 12 := .split 1 0x91a4 3 10 (-64837470614227) box12134_4_gram66 box12134_4_gram85
private theorem box12134_4_gram65_checked : box12134_4_gram65.checkToFrom row12134Orientation.signs (fun _ => false) box12134_4_gram39_right = true :=
  Tree.checkToFrom_split_eq box12134_4_gram65_run box12134_4_gram65_left_eq box12134_4_gram65_right_eq box12134_4_gram66_checked box12134_4_gram85_checked

def box12134_4_gram39 : Tree 12 := .split 0 0x0 9 10 (111770001300543) box12134_4_gram40 box12134_4_gram65
theorem box12134_4_gram39_checked : box12134_4_gram39.checkToFrom row12134Orientation.signs (fun _ => false) box12134_4_gram1_right = true :=
  Tree.checkToFrom_split_eq box12134_4_gram39_run box12134_4_gram39_left_eq box12134_4_gram39_right_eq box12134_4_gram40_checked box12134_4_gram65_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
