module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12134Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12134Box15.Bounds

/-! # Gram checks for row 12134 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12134_15_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_15_gram40_left.bind (run row12134Orientation.signs 1 0xb3a7))).map Grid.toRows)
private def box12134_15_gram41_run0 : Option (Grid 12) := box12134_15_gram41_run0Rows.map Grid.ofRows
private theorem box12134_15_gram41_run0_eq : (box12134_15_gram40_left.bind (run row12134Orientation.signs 1 0xb3a7)) = box12134_15_gram41_run0 := by decide +kernel

private theorem box12134_15_gram41_run : box12134_15_gram40_left.bind (run row12134Orientation.signs 1 0xb3a7) = box12134_15_gram41_run0 :=
  box12134_15_gram41_run0_eq

private def box12134_15_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_15_gram41_run0 0 0 3 9 (74831993377561) false).map Grid.toRows)
private def box12134_15_gram41_left : Option (Grid 12) := box12134_15_gram41_leftRows.map Grid.ofRows
private theorem box12134_15_gram41_left_eq : splitChild? row12134Orientation.signs box12134_15_gram41_run0 0 0 3 9 (74831993377561) false = box12134_15_gram41_left := by decide +kernel

private def box12134_15_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_15_gram41_run0 0 0 3 9 (74831993377561) true).map Grid.toRows)
private def box12134_15_gram41_right : Option (Grid 12) := box12134_15_gram41_rightRows.map Grid.ofRows
private theorem box12134_15_gram41_right_eq : splitChild? row12134Orientation.signs box12134_15_gram41_run0 0 0 3 9 (74831993377561) true = box12134_15_gram41_right := by decide +kernel

private def box12134_15_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_15_gram41_left.bind (run row12134Orientation.signs 2 0x43b9b398))).map Grid.toRows)
private def box12134_15_gram42_run0 : Option (Grid 12) := box12134_15_gram42_run0Rows.map Grid.ofRows
private theorem box12134_15_gram42_run0_eq : (box12134_15_gram41_left.bind (run row12134Orientation.signs 2 0x43b9b398)) = box12134_15_gram42_run0 := by decide +kernel

private theorem box12134_15_gram42_run : box12134_15_gram41_left.bind (run row12134Orientation.signs 2 0x43b9b398) = box12134_15_gram42_run0 :=
  box12134_15_gram42_run0_eq

private def box12134_15_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_15_gram42_run0 0 0 9 10 (74831993377561) false).map Grid.toRows)
private def box12134_15_gram42_left : Option (Grid 12) := box12134_15_gram42_leftRows.map Grid.ofRows
private theorem box12134_15_gram42_left_eq : splitChild? row12134Orientation.signs box12134_15_gram42_run0 0 0 9 10 (74831993377561) false = box12134_15_gram42_left := by decide +kernel

private def box12134_15_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_15_gram42_run0 0 0 9 10 (74831993377561) true).map Grid.toRows)
private def box12134_15_gram42_right : Option (Grid 12) := box12134_15_gram42_rightRows.map Grid.ofRows
private theorem box12134_15_gram42_right_eq : splitChild? row12134Orientation.signs box12134_15_gram42_run0 0 0 9 10 (74831993377561) true = box12134_15_gram42_right := by decide +kernel

private def box12134_15_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_15_gram42_left.bind (run row12134Orientation.signs 23 0xa7939783874093ba84b9a3b9b3a7a9b4b894b79497a387a3a89384b9a3b9b4a9a9b4b39484934031b4a943a997a4))).map Grid.toRows)
private def box12134_15_gram43_run0 : Option (Grid 12) := box12134_15_gram43_run0Rows.map Grid.ofRows
private theorem box12134_15_gram43_run0_eq : (box12134_15_gram42_left.bind (run row12134Orientation.signs 23 0xa7939783874093ba84b9a3b9b3a7a9b4b894b79497a387a3a89384b9a3b9b4a9a9b4b39484934031b4a943a997a4)) = box12134_15_gram43_run0 := by decide +kernel

private theorem box12134_15_gram43_run : box12134_15_gram42_left.bind (run row12134Orientation.signs 23 0xa7939783874093ba84b9a3b9b3a7a9b4b894b79497a387a3a89384b9a3b9b4a9a9b4b39484934031b4a943a997a4) = box12134_15_gram43_run0 :=
  box12134_15_gram43_run0_eq

def box12134_15_gram43 : Tree 12 := .close 23 0xa7939783874093ba84b9a3b9b3a7a9b4b894b79497a387a3a89384b9a3b9b4a9a9b4b39484934031b4a943a997a4
private theorem box12134_15_gram43_checked : box12134_15_gram43.checkToFrom row12134Orientation.signs (fun _ => false) box12134_15_gram42_left = true :=
  Tree.checkToFrom_close_eq box12134_15_gram43_run (by decide +kernel)

private def box12134_15_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_15_gram42_right.bind (run row12134Orientation.signs 10 0xb394431040314310403143104031431097ba4031))).map Grid.toRows)
private def box12134_15_gram44_run0 : Option (Grid 12) := box12134_15_gram44_run0Rows.map Grid.ofRows
private theorem box12134_15_gram44_run0_eq : (box12134_15_gram42_right.bind (run row12134Orientation.signs 10 0xb394431040314310403143104031431097ba4031)) = box12134_15_gram44_run0 := by decide +kernel

private theorem box12134_15_gram44_run : box12134_15_gram42_right.bind (run row12134Orientation.signs 10 0xb394431040314310403143104031431097ba4031) = box12134_15_gram44_run0 :=
  box12134_15_gram44_run0_eq

private def box12134_15_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_15_gram44_run0 0 0 3 9 (52354182665581) false).map Grid.toRows)
private def box12134_15_gram44_left : Option (Grid 12) := box12134_15_gram44_leftRows.map Grid.ofRows
private theorem box12134_15_gram44_left_eq : splitChild? row12134Orientation.signs box12134_15_gram44_run0 0 0 3 9 (52354182665581) false = box12134_15_gram44_left := by decide +kernel

private def box12134_15_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_15_gram44_run0 0 0 3 9 (52354182665581) true).map Grid.toRows)
private def box12134_15_gram44_right : Option (Grid 12) := box12134_15_gram44_rightRows.map Grid.ofRows
private theorem box12134_15_gram44_right_eq : splitChild? row12134Orientation.signs box12134_15_gram44_run0 0 0 3 9 (52354182665581) true = box12134_15_gram44_right := by decide +kernel

private def box12134_15_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_15_gram44_left.bind (run row12134Orientation.signs 3 0xa3b9b3a9b394))).map Grid.toRows)
private def box12134_15_gram45_run0 : Option (Grid 12) := box12134_15_gram45_run0Rows.map Grid.ofRows
private theorem box12134_15_gram45_run0_eq : (box12134_15_gram44_left.bind (run row12134Orientation.signs 3 0xa3b9b3a9b394)) = box12134_15_gram45_run0 := by decide +kernel

private theorem box12134_15_gram45_run : box12134_15_gram44_left.bind (run row12134Orientation.signs 3 0xa3b9b3a9b394) = box12134_15_gram45_run0 :=
  box12134_15_gram45_run0_eq

def box12134_15_gram45 : Tree 12 := .close 3 0xa3b9b3a9b394
private theorem box12134_15_gram45_checked : box12134_15_gram45.checkToFrom row12134Orientation.signs (fun _ => false) box12134_15_gram44_left = true :=
  Tree.checkToFrom_close_eq box12134_15_gram45_run (by decide +kernel)

private def box12134_15_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_15_gram44_right.bind (run row12134Orientation.signs 13 0xb3a9b3a7b794a9b3b493978393baa3b9b3a9b39487a3a893b493))).map Grid.toRows)
private def box12134_15_gram46_run0 : Option (Grid 12) := box12134_15_gram46_run0Rows.map Grid.ofRows
private theorem box12134_15_gram46_run0_eq : (box12134_15_gram44_right.bind (run row12134Orientation.signs 13 0xb3a9b3a7b794a9b3b493978393baa3b9b3a9b39487a3a893b493)) = box12134_15_gram46_run0 := by decide +kernel

private theorem box12134_15_gram46_run : box12134_15_gram44_right.bind (run row12134Orientation.signs 13 0xb3a9b3a7b794a9b3b493978393baa3b9b3a9b39487a3a893b493) = box12134_15_gram46_run0 :=
  box12134_15_gram46_run0_eq

def box12134_15_gram46 : Tree 12 := .close 13 0xb3a9b3a7b794a9b3b493978393baa3b9b3a9b39487a3a893b493
private theorem box12134_15_gram46_checked : box12134_15_gram46.checkToFrom row12134Orientation.signs (fun _ => false) box12134_15_gram44_right = true :=
  Tree.checkToFrom_close_eq box12134_15_gram46_run (by decide +kernel)

def box12134_15_gram44 : Tree 12 := .split 10 0xb394431040314310403143104031431097ba4031 3 9 (52354182665581) box12134_15_gram45 box12134_15_gram46
private theorem box12134_15_gram44_checked : box12134_15_gram44.checkToFrom row12134Orientation.signs (fun _ => false) box12134_15_gram42_right = true :=
  Tree.checkToFrom_split_eq box12134_15_gram44_run box12134_15_gram44_left_eq box12134_15_gram44_right_eq box12134_15_gram45_checked box12134_15_gram46_checked

def box12134_15_gram42 : Tree 12 := .split 2 0x43b9b398 9 10 (74831993377561) box12134_15_gram43 box12134_15_gram44
private theorem box12134_15_gram42_checked : box12134_15_gram42.checkToFrom row12134Orientation.signs (fun _ => false) box12134_15_gram41_left = true :=
  Tree.checkToFrom_split_eq box12134_15_gram42_run box12134_15_gram42_left_eq box12134_15_gram42_right_eq box12134_15_gram43_checked box12134_15_gram44_checked

private theorem box12134_15_gram47_run : box12134_15_gram41_right.bind (run row12134Orientation.signs 0 0x0) = box12134_15_gram41_right :=
  run_from_zero row12134Orientation.signs 0 box12134_15_gram41_right

private def box12134_15_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_15_gram41_right 0 0 9 10 (74831993377561) false).map Grid.toRows)
private def box12134_15_gram47_left : Option (Grid 12) := box12134_15_gram47_leftRows.map Grid.ofRows
private theorem box12134_15_gram47_left_eq : splitChild? row12134Orientation.signs box12134_15_gram41_right 0 0 9 10 (74831993377561) false = box12134_15_gram47_left := by decide +kernel

private def box12134_15_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_15_gram41_right 0 0 9 10 (74831993377561) true).map Grid.toRows)
private def box12134_15_gram47_right : Option (Grid 12) := box12134_15_gram47_rightRows.map Grid.ofRows
private theorem box12134_15_gram47_right_eq : splitChild? row12134Orientation.signs box12134_15_gram41_right 0 0 9 10 (74831993377561) true = box12134_15_gram47_right := by decide +kernel

private def box12134_15_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_15_gram47_left.bind (run row12134Orientation.signs 9 0xb4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9))).map Grid.toRows)
private def box12134_15_gram48_run0 : Option (Grid 12) := box12134_15_gram48_run0Rows.map Grid.ofRows
private theorem box12134_15_gram48_run0_eq : (box12134_15_gram47_left.bind (run row12134Orientation.signs 9 0xb4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9)) = box12134_15_gram48_run0 := by decide +kernel

private theorem box12134_15_gram48_run : box12134_15_gram47_left.bind (run row12134Orientation.signs 9 0xb4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9) = box12134_15_gram48_run0 :=
  box12134_15_gram48_run0_eq

def box12134_15_gram48 : Tree 12 := .close 9 0xb4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9
private theorem box12134_15_gram48_checked : box12134_15_gram48.checkToFrom row12134Orientation.signs (fun _ => false) box12134_15_gram47_left = true :=
  Tree.checkToFrom_close_eq box12134_15_gram48_run (by decide +kernel)

private def box12134_15_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_15_gram47_right.bind (run row12134Orientation.signs 1 0x97ba))).map Grid.toRows)
private def box12134_15_gram49_run0 : Option (Grid 12) := box12134_15_gram49_run0Rows.map Grid.ofRows
private theorem box12134_15_gram49_run0_eq : (box12134_15_gram47_right.bind (run row12134Orientation.signs 1 0x97ba)) = box12134_15_gram49_run0 := by decide +kernel

private theorem box12134_15_gram49_run : box12134_15_gram47_right.bind (run row12134Orientation.signs 1 0x97ba) = box12134_15_gram49_run0 :=
  box12134_15_gram49_run0_eq

private def box12134_15_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_15_gram49_run0 0 0 3 9 (97309804089540) false).map Grid.toRows)
private def box12134_15_gram49_left : Option (Grid 12) := box12134_15_gram49_leftRows.map Grid.ofRows
private theorem box12134_15_gram49_left_eq : splitChild? row12134Orientation.signs box12134_15_gram49_run0 0 0 3 9 (97309804089540) false = box12134_15_gram49_left := by decide +kernel

private def box12134_15_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_15_gram49_run0 0 0 3 9 (97309804089540) true).map Grid.toRows)
private def box12134_15_gram49_right : Option (Grid 12) := box12134_15_gram49_rightRows.map Grid.ofRows
private theorem box12134_15_gram49_right_eq : splitChild? row12134Orientation.signs box12134_15_gram49_run0 0 0 3 9 (97309804089540) true = box12134_15_gram49_right := by decide +kernel

private theorem box12134_15_gram50_run : box12134_15_gram49_left.bind (run row12134Orientation.signs 0 0x0) = box12134_15_gram49_left :=
  run_from_zero row12134Orientation.signs 0 box12134_15_gram49_left

private def box12134_15_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_15_gram49_left 0 0 3 10 (-97309804089542) false).map Grid.toRows)
private def box12134_15_gram50_left : Option (Grid 12) := box12134_15_gram50_leftRows.map Grid.ofRows
private theorem box12134_15_gram50_left_eq : splitChild? row12134Orientation.signs box12134_15_gram49_left 0 0 3 10 (-97309804089542) false = box12134_15_gram50_left := by decide +kernel

private def box12134_15_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_15_gram49_left 0 0 3 10 (-97309804089542) true).map Grid.toRows)
private def box12134_15_gram50_right : Option (Grid 12) := box12134_15_gram50_rightRows.map Grid.ofRows
private theorem box12134_15_gram50_right_eq : splitChild? row12134Orientation.signs box12134_15_gram49_left 0 0 3 10 (-97309804089542) true = box12134_15_gram50_right := by decide +kernel

private def box12134_15_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_15_gram50_left.bind (run row12134Orientation.signs 7 0x304143b9b3a7b794978387a3a893))).map Grid.toRows)
private def box12134_15_gram51_run0 : Option (Grid 12) := box12134_15_gram51_run0Rows.map Grid.ofRows
private theorem box12134_15_gram51_run0_eq : (box12134_15_gram50_left.bind (run row12134Orientation.signs 7 0x304143b9b3a7b794978387a3a893)) = box12134_15_gram51_run0 := by decide +kernel

private theorem box12134_15_gram51_run : box12134_15_gram50_left.bind (run row12134Orientation.signs 7 0x304143b9b3a7b794978387a3a893) = box12134_15_gram51_run0 :=
  box12134_15_gram51_run0_eq

def box12134_15_gram51 : Tree 12 := .close 7 0x304143b9b3a7b794978387a3a893
private theorem box12134_15_gram51_checked : box12134_15_gram51.checkToFrom row12134Orientation.signs (fun _ => false) box12134_15_gram50_left = true :=
  Tree.checkToFrom_close_eq box12134_15_gram51_run (by decide +kernel)

private def box12134_15_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_15_gram50_right.bind (run row12134Orientation.signs 7 0x304143b9b3a7b794978387a3a893))).map Grid.toRows)
private def box12134_15_gram52_run0 : Option (Grid 12) := box12134_15_gram52_run0Rows.map Grid.ofRows
private theorem box12134_15_gram52_run0_eq : (box12134_15_gram50_right.bind (run row12134Orientation.signs 7 0x304143b9b3a7b794978387a3a893)) = box12134_15_gram52_run0 := by decide +kernel

private theorem box12134_15_gram52_run : box12134_15_gram50_right.bind (run row12134Orientation.signs 7 0x304143b9b3a7b794978387a3a893) = box12134_15_gram52_run0 :=
  box12134_15_gram52_run0_eq

def box12134_15_gram52 : Tree 12 := .close 7 0x304143b9b3a7b794978387a3a893
private theorem box12134_15_gram52_checked : box12134_15_gram52.checkToFrom row12134Orientation.signs (fun _ => false) box12134_15_gram50_right = true :=
  Tree.checkToFrom_close_eq box12134_15_gram52_run (by decide +kernel)

def box12134_15_gram50 : Tree 12 := .split 0 0x0 3 10 (-97309804089542) box12134_15_gram51 box12134_15_gram52
private theorem box12134_15_gram50_checked : box12134_15_gram50.checkToFrom row12134Orientation.signs (fun _ => false) box12134_15_gram49_left = true :=
  Tree.checkToFrom_split_eq box12134_15_gram50_run box12134_15_gram50_left_eq box12134_15_gram50_right_eq box12134_15_gram51_checked box12134_15_gram52_checked

private theorem box12134_15_gram53_run : box12134_15_gram49_right.bind (run row12134Orientation.signs 0 0x0) = box12134_15_gram49_right :=
  run_from_zero row12134Orientation.signs 0 box12134_15_gram49_right

private def box12134_15_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_15_gram49_right 0 0 3 10 (-97309804089542) false).map Grid.toRows)
private def box12134_15_gram53_left : Option (Grid 12) := box12134_15_gram53_leftRows.map Grid.ofRows
private theorem box12134_15_gram53_left_eq : splitChild? row12134Orientation.signs box12134_15_gram49_right 0 0 3 10 (-97309804089542) false = box12134_15_gram53_left := by decide +kernel

private def box12134_15_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_15_gram49_right 0 0 3 10 (-97309804089542) true).map Grid.toRows)
private def box12134_15_gram53_right : Option (Grid 12) := box12134_15_gram53_rightRows.map Grid.ofRows
private theorem box12134_15_gram53_right_eq : splitChild? row12134Orientation.signs box12134_15_gram49_right 0 0 3 10 (-97309804089542) true = box12134_15_gram53_right := by decide +kernel

private def box12134_15_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_15_gram53_left.bind (run row12134Orientation.signs 3 0x978387a3a893))).map Grid.toRows)
private def box12134_15_gram54_run0 : Option (Grid 12) := box12134_15_gram54_run0Rows.map Grid.ofRows
private theorem box12134_15_gram54_run0_eq : (box12134_15_gram53_left.bind (run row12134Orientation.signs 3 0x978387a3a893)) = box12134_15_gram54_run0 := by decide +kernel

private theorem box12134_15_gram54_run : box12134_15_gram53_left.bind (run row12134Orientation.signs 3 0x978387a3a893) = box12134_15_gram54_run0 :=
  box12134_15_gram54_run0_eq

private def box12134_15_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_15_gram54_run0 0 0 9 10 (97309804089540) false).map Grid.toRows)
private def box12134_15_gram54_left : Option (Grid 12) := box12134_15_gram54_leftRows.map Grid.ofRows
private theorem box12134_15_gram54_left_eq : splitChild? row12134Orientation.signs box12134_15_gram54_run0 0 0 9 10 (97309804089540) false = box12134_15_gram54_left := by decide +kernel

private def box12134_15_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_15_gram54_run0 0 0 9 10 (97309804089540) true).map Grid.toRows)
private def box12134_15_gram54_right : Option (Grid 12) := box12134_15_gram54_rightRows.map Grid.ofRows
private theorem box12134_15_gram54_right_eq : splitChild? row12134Orientation.signs box12134_15_gram54_run0 0 0 9 10 (97309804089540) true = box12134_15_gram54_right := by decide +kernel

private def box12134_15_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_15_gram54_left.bind (run row12134Orientation.signs 5 0x304143b9b3a7b79497a3))).map Grid.toRows)
private def box12134_15_gram55_run0 : Option (Grid 12) := box12134_15_gram55_run0Rows.map Grid.ofRows
private theorem box12134_15_gram55_run0_eq : (box12134_15_gram54_left.bind (run row12134Orientation.signs 5 0x304143b9b3a7b79497a3)) = box12134_15_gram55_run0 := by decide +kernel

private theorem box12134_15_gram55_run : box12134_15_gram54_left.bind (run row12134Orientation.signs 5 0x304143b9b3a7b79497a3) = box12134_15_gram55_run0 :=
  box12134_15_gram55_run0_eq

def box12134_15_gram55 : Tree 12 := .close 5 0x304143b9b3a7b79497a3
private theorem box12134_15_gram55_checked : box12134_15_gram55.checkToFrom row12134Orientation.signs (fun _ => false) box12134_15_gram54_left = true :=
  Tree.checkToFrom_close_eq box12134_15_gram55_run (by decide +kernel)

private def box12134_15_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_15_gram54_right.bind (run row12134Orientation.signs 10 0xa3b9b3a9b3a7b794b3949783b4a943a987a3a893))).map Grid.toRows)
private def box12134_15_gram56_run0 : Option (Grid 12) := box12134_15_gram56_run0Rows.map Grid.ofRows
private theorem box12134_15_gram56_run0_eq : (box12134_15_gram54_right.bind (run row12134Orientation.signs 10 0xa3b9b3a9b3a7b794b3949783b4a943a987a3a893)) = box12134_15_gram56_run0 := by decide +kernel

private theorem box12134_15_gram56_run : box12134_15_gram54_right.bind (run row12134Orientation.signs 10 0xa3b9b3a9b3a7b794b3949783b4a943a987a3a893) = box12134_15_gram56_run0 :=
  box12134_15_gram56_run0_eq

def box12134_15_gram56 : Tree 12 := .close 10 0xa3b9b3a9b3a7b794b3949783b4a943a987a3a893
private theorem box12134_15_gram56_checked : box12134_15_gram56.checkToFrom row12134Orientation.signs (fun _ => false) box12134_15_gram54_right = true :=
  Tree.checkToFrom_close_eq box12134_15_gram56_run (by decide +kernel)

def box12134_15_gram54 : Tree 12 := .split 3 0x978387a3a893 9 10 (97309804089540) box12134_15_gram55 box12134_15_gram56
private theorem box12134_15_gram54_checked : box12134_15_gram54.checkToFrom row12134Orientation.signs (fun _ => false) box12134_15_gram53_left = true :=
  Tree.checkToFrom_split_eq box12134_15_gram54_run box12134_15_gram54_left_eq box12134_15_gram54_right_eq box12134_15_gram55_checked box12134_15_gram56_checked

private def box12134_15_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_15_gram53_right.bind (run row12134Orientation.signs 3 0x978387a3a893))).map Grid.toRows)
private def box12134_15_gram57_run0 : Option (Grid 12) := box12134_15_gram57_run0Rows.map Grid.ofRows
private theorem box12134_15_gram57_run0_eq : (box12134_15_gram53_right.bind (run row12134Orientation.signs 3 0x978387a3a893)) = box12134_15_gram57_run0 := by decide +kernel

private theorem box12134_15_gram57_run : box12134_15_gram53_right.bind (run row12134Orientation.signs 3 0x978387a3a893) = box12134_15_gram57_run0 :=
  box12134_15_gram57_run0_eq

private def box12134_15_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_15_gram57_run0 0 0 9 10 (97309804089540) false).map Grid.toRows)
private def box12134_15_gram57_left : Option (Grid 12) := box12134_15_gram57_leftRows.map Grid.ofRows
private theorem box12134_15_gram57_left_eq : splitChild? row12134Orientation.signs box12134_15_gram57_run0 0 0 9 10 (97309804089540) false = box12134_15_gram57_left := by decide +kernel

private def box12134_15_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_15_gram57_run0 0 0 9 10 (97309804089540) true).map Grid.toRows)
private def box12134_15_gram57_right : Option (Grid 12) := box12134_15_gram57_rightRows.map Grid.ofRows
private theorem box12134_15_gram57_right_eq : splitChild? row12134Orientation.signs box12134_15_gram57_run0 0 0 9 10 (97309804089540) true = box12134_15_gram57_right := by decide +kernel

private def box12134_15_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_15_gram57_left.bind (run row12134Orientation.signs 5 0x304143b9b3a7b79497a3))).map Grid.toRows)
private def box12134_15_gram58_run0 : Option (Grid 12) := box12134_15_gram58_run0Rows.map Grid.ofRows
private theorem box12134_15_gram58_run0_eq : (box12134_15_gram57_left.bind (run row12134Orientation.signs 5 0x304143b9b3a7b79497a3)) = box12134_15_gram58_run0 := by decide +kernel

private theorem box12134_15_gram58_run : box12134_15_gram57_left.bind (run row12134Orientation.signs 5 0x304143b9b3a7b79497a3) = box12134_15_gram58_run0 :=
  box12134_15_gram58_run0_eq

def box12134_15_gram58 : Tree 12 := .close 5 0x304143b9b3a7b79497a3
private theorem box12134_15_gram58_checked : box12134_15_gram58.checkToFrom row12134Orientation.signs (fun _ => false) box12134_15_gram57_left = true :=
  Tree.checkToFrom_close_eq box12134_15_gram58_run (by decide +kernel)

private def box12134_15_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_15_gram57_right.bind (run row12134Orientation.signs 9 0xa3b9b3a9b3a7b794b394978343a987a3a893))).map Grid.toRows)
private def box12134_15_gram59_run0 : Option (Grid 12) := box12134_15_gram59_run0Rows.map Grid.ofRows
private theorem box12134_15_gram59_run0_eq : (box12134_15_gram57_right.bind (run row12134Orientation.signs 9 0xa3b9b3a9b3a7b794b394978343a987a3a893)) = box12134_15_gram59_run0 := by decide +kernel

private theorem box12134_15_gram59_run : box12134_15_gram57_right.bind (run row12134Orientation.signs 9 0xa3b9b3a9b3a7b794b394978343a987a3a893) = box12134_15_gram59_run0 :=
  box12134_15_gram59_run0_eq

def box12134_15_gram59 : Tree 12 := .close 9 0xa3b9b3a9b3a7b794b394978343a987a3a893
private theorem box12134_15_gram59_checked : box12134_15_gram59.checkToFrom row12134Orientation.signs (fun _ => false) box12134_15_gram57_right = true :=
  Tree.checkToFrom_close_eq box12134_15_gram59_run (by decide +kernel)

def box12134_15_gram57 : Tree 12 := .split 3 0x978387a3a893 9 10 (97309804089540) box12134_15_gram58 box12134_15_gram59
private theorem box12134_15_gram57_checked : box12134_15_gram57.checkToFrom row12134Orientation.signs (fun _ => false) box12134_15_gram53_right = true :=
  Tree.checkToFrom_split_eq box12134_15_gram57_run box12134_15_gram57_left_eq box12134_15_gram57_right_eq box12134_15_gram58_checked box12134_15_gram59_checked

def box12134_15_gram53 : Tree 12 := .split 0 0x0 3 10 (-97309804089542) box12134_15_gram54 box12134_15_gram57
private theorem box12134_15_gram53_checked : box12134_15_gram53.checkToFrom row12134Orientation.signs (fun _ => false) box12134_15_gram49_right = true :=
  Tree.checkToFrom_split_eq box12134_15_gram53_run box12134_15_gram53_left_eq box12134_15_gram53_right_eq box12134_15_gram54_checked box12134_15_gram57_checked

def box12134_15_gram49 : Tree 12 := .split 1 0x97ba 3 9 (97309804089540) box12134_15_gram50 box12134_15_gram53
private theorem box12134_15_gram49_checked : box12134_15_gram49.checkToFrom row12134Orientation.signs (fun _ => false) box12134_15_gram47_right = true :=
  Tree.checkToFrom_split_eq box12134_15_gram49_run box12134_15_gram49_left_eq box12134_15_gram49_right_eq box12134_15_gram50_checked box12134_15_gram53_checked

def box12134_15_gram47 : Tree 12 := .split 0 0x0 9 10 (74831993377561) box12134_15_gram48 box12134_15_gram49
private theorem box12134_15_gram47_checked : box12134_15_gram47.checkToFrom row12134Orientation.signs (fun _ => false) box12134_15_gram41_right = true :=
  Tree.checkToFrom_split_eq box12134_15_gram47_run box12134_15_gram47_left_eq box12134_15_gram47_right_eq box12134_15_gram48_checked box12134_15_gram49_checked

def box12134_15_gram41 : Tree 12 := .split 1 0xb3a7 3 9 (74831993377561) box12134_15_gram42 box12134_15_gram47
theorem box12134_15_gram41_checked : box12134_15_gram41.checkToFrom row12134Orientation.signs (fun _ => false) box12134_15_gram40_left = true :=
  Tree.checkToFrom_split_eq box12134_15_gram41_run box12134_15_gram41_left_eq box12134_15_gram41_right_eq box12134_15_gram42_checked box12134_15_gram47_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
