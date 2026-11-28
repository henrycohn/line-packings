module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part24.Row11156Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part24.Row11156Box13.Bounds

/-! # Gram checks for row 11156 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box11156_13_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_13_gram0_right.bind (run row11156Orientation.signs 3 0x436565434365))).map Grid.toRows)
private def box11156_13_gram66_run0 : Option (Grid 12) := box11156_13_gram66_run0Rows.map Grid.ofRows
private theorem box11156_13_gram66_run0_eq : (box11156_13_gram0_right.bind (run row11156Orientation.signs 3 0x436565434365)) = box11156_13_gram66_run0 := by decide +kernel

private theorem box11156_13_gram66_run : box11156_13_gram0_right.bind (run row11156Orientation.signs 3 0x436565434365) = box11156_13_gram66_run0 :=
  box11156_13_gram66_run0_eq

private def box11156_13_gram66_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_13_gram66_run0 0 0 3 4 (57892006674525) false).map Grid.toRows)
private def box11156_13_gram66_left : Option (Grid 12) := box11156_13_gram66_leftRows.map Grid.ofRows
private theorem box11156_13_gram66_left_eq : splitChild? row11156Orientation.signs box11156_13_gram66_run0 0 0 3 4 (57892006674525) false = box11156_13_gram66_left := by decide +kernel

private def box11156_13_gram66_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_13_gram66_run0 0 0 3 4 (57892006674525) true).map Grid.toRows)
private def box11156_13_gram66_right : Option (Grid 12) := box11156_13_gram66_rightRows.map Grid.ofRows
private theorem box11156_13_gram66_right_eq : splitChild? row11156Orientation.signs box11156_13_gram66_run0 0 0 3 4 (57892006674525) true = box11156_13_gram66_right := by decide +kernel

private def box11156_13_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_13_gram66_left.bind (run row11156Orientation.signs 6 0x321021303210213063943264))).map Grid.toRows)
private def box11156_13_gram67_run0 : Option (Grid 12) := box11156_13_gram67_run0Rows.map Grid.ofRows
private theorem box11156_13_gram67_run0_eq : (box11156_13_gram66_left.bind (run row11156Orientation.signs 6 0x321021303210213063943264)) = box11156_13_gram67_run0 := by decide +kernel

private theorem box11156_13_gram67_run : box11156_13_gram66_left.bind (run row11156Orientation.signs 6 0x321021303210213063943264) = box11156_13_gram67_run0 :=
  box11156_13_gram67_run0_eq

private def box11156_13_gram67_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_13_gram67_run0 0 0 3 6 (134908458823335) false).map Grid.toRows)
private def box11156_13_gram67_left : Option (Grid 12) := box11156_13_gram67_leftRows.map Grid.ofRows
private theorem box11156_13_gram67_left_eq : splitChild? row11156Orientation.signs box11156_13_gram67_run0 0 0 3 6 (134908458823335) false = box11156_13_gram67_left := by decide +kernel

private def box11156_13_gram67_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_13_gram67_run0 0 0 3 6 (134908458823335) true).map Grid.toRows)
private def box11156_13_gram67_right : Option (Grid 12) := box11156_13_gram67_rightRows.map Grid.ofRows
private theorem box11156_13_gram67_right_eq : splitChild? row11156Orientation.signs box11156_13_gram67_run0 0 0 3 6 (134908458823335) true = box11156_13_gram67_right := by decide +kernel

private theorem box11156_13_gram68_run : box11156_13_gram67_left.bind (run row11156Orientation.signs 0 0x0) = box11156_13_gram67_left :=
  run_from_zero row11156Orientation.signs 0 box11156_13_gram67_left

private def box11156_13_gram68_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_13_gram67_left 0 0 3 4 (42787149388426) false).map Grid.toRows)
private def box11156_13_gram68_left : Option (Grid 12) := box11156_13_gram68_leftRows.map Grid.ofRows
private theorem box11156_13_gram68_left_eq : splitChild? row11156Orientation.signs box11156_13_gram67_left 0 0 3 4 (42787149388426) false = box11156_13_gram68_left := by decide +kernel

private def box11156_13_gram68_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_13_gram67_left 0 0 3 4 (42787149388426) true).map Grid.toRows)
private def box11156_13_gram68_right : Option (Grid 12) := box11156_13_gram68_rightRows.map Grid.ofRows
private theorem box11156_13_gram68_right_eq : splitChild? row11156Orientation.signs box11156_13_gram67_left 0 0 3 4 (42787149388426) true = box11156_13_gram68_right := by decide +kernel

private def box11156_13_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_13_gram68_left.bind (run row11156Orientation.signs 8 0x74323210726321303210213032648431))).map Grid.toRows)
private def box11156_13_gram69_run0 : Option (Grid 12) := box11156_13_gram69_run0Rows.map Grid.ofRows
private theorem box11156_13_gram69_run0_eq : (box11156_13_gram68_left.bind (run row11156Orientation.signs 8 0x74323210726321303210213032648431)) = box11156_13_gram69_run0 := by decide +kernel

private theorem box11156_13_gram69_run : box11156_13_gram68_left.bind (run row11156Orientation.signs 8 0x74323210726321303210213032648431) = box11156_13_gram69_run0 :=
  box11156_13_gram69_run0_eq

private def box11156_13_gram69_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_13_gram69_run0 0 0 3 6 (123673979520556) false).map Grid.toRows)
private def box11156_13_gram69_left : Option (Grid 12) := box11156_13_gram69_leftRows.map Grid.ofRows
private theorem box11156_13_gram69_left_eq : splitChild? row11156Orientation.signs box11156_13_gram69_run0 0 0 3 6 (123673979520556) false = box11156_13_gram69_left := by decide +kernel

private def box11156_13_gram69_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_13_gram69_run0 0 0 3 6 (123673979520556) true).map Grid.toRows)
private def box11156_13_gram69_right : Option (Grid 12) := box11156_13_gram69_rightRows.map Grid.ofRows
private theorem box11156_13_gram69_right_eq : splitChild? row11156Orientation.signs box11156_13_gram69_run0 0 0 3 6 (123673979520556) true = box11156_13_gram69_right := by decide +kernel

private def box11156_13_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_13_gram69_left.bind (run row11156Orientation.signs 2 0x93648163))).map Grid.toRows)
private def box11156_13_gram70_run0 : Option (Grid 12) := box11156_13_gram70_run0Rows.map Grid.ofRows
private theorem box11156_13_gram70_run0_eq : (box11156_13_gram69_left.bind (run row11156Orientation.signs 2 0x93648163)) = box11156_13_gram70_run0 := by decide +kernel

private theorem box11156_13_gram70_run : box11156_13_gram69_left.bind (run row11156Orientation.signs 2 0x93648163) = box11156_13_gram70_run0 :=
  box11156_13_gram70_run0_eq

private def box11156_13_gram70_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_13_gram70_run0 0 0 3 4 (35234720745377) false).map Grid.toRows)
private def box11156_13_gram70_left : Option (Grid 12) := box11156_13_gram70_leftRows.map Grid.ofRows
private theorem box11156_13_gram70_left_eq : splitChild? row11156Orientation.signs box11156_13_gram70_run0 0 0 3 4 (35234720745377) false = box11156_13_gram70_left := by decide +kernel

private def box11156_13_gram70_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_13_gram70_run0 0 0 3 4 (35234720745377) true).map Grid.toRows)
private def box11156_13_gram70_right : Option (Grid 12) := box11156_13_gram70_rightRows.map Grid.ofRows
private theorem box11156_13_gram70_right_eq : splitChild? row11156Orientation.signs box11156_13_gram70_run0 0 0 3 4 (35234720745377) true = box11156_13_gram70_right := by decide +kernel

private def box11156_13_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_13_gram70_left.bind (run row11156Orientation.signs 11 0x71439062726121707463706365439243614360434031))).map Grid.toRows)
private def box11156_13_gram71_run0 : Option (Grid 12) := box11156_13_gram71_run0Rows.map Grid.ofRows
private theorem box11156_13_gram71_run0_eq : (box11156_13_gram70_left.bind (run row11156Orientation.signs 11 0x71439062726121707463706365439243614360434031)) = box11156_13_gram71_run0 := by decide +kernel

private theorem box11156_13_gram71_run : box11156_13_gram70_left.bind (run row11156Orientation.signs 11 0x71439062726121707463706365439243614360434031) = box11156_13_gram71_run0 :=
  box11156_13_gram71_run0_eq

private def box11156_13_gram71_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_13_gram71_run0 0 0 3 6 (118056739869167) false).map Grid.toRows)
private def box11156_13_gram71_left : Option (Grid 12) := box11156_13_gram71_leftRows.map Grid.ofRows
private theorem box11156_13_gram71_left_eq : splitChild? row11156Orientation.signs box11156_13_gram71_run0 0 0 3 6 (118056739869167) false = box11156_13_gram71_left := by decide +kernel

private def box11156_13_gram71_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_13_gram71_run0 0 0 3 6 (118056739869167) true).map Grid.toRows)
private def box11156_13_gram71_right : Option (Grid 12) := box11156_13_gram71_rightRows.map Grid.ofRows
private theorem box11156_13_gram71_right_eq : splitChild? row11156Orientation.signs box11156_13_gram71_run0 0 0 3 6 (118056739869167) true = box11156_13_gram71_right := by decide +kernel

private def box11156_13_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_13_gram71_left.bind (run row11156Orientation.signs 28 0x704374b2b47242b7b476b685b873876372638643b34272618790321061948493914390432170b4a597649364746354637263706360433210))).map Grid.toRows)
private def box11156_13_gram72_run0 : Option (Grid 12) := box11156_13_gram72_run0Rows.map Grid.ofRows
private theorem box11156_13_gram72_run0_eq : (box11156_13_gram71_left.bind (run row11156Orientation.signs 28 0x704374b2b47242b7b476b685b873876372638643b34272618790321061948493914390432170b4a597649364746354637263706360433210)) = box11156_13_gram72_run0 := by decide +kernel

private theorem box11156_13_gram72_run : box11156_13_gram71_left.bind (run row11156Orientation.signs 28 0x704374b2b47242b7b476b685b873876372638643b34272618790321061948493914390432170b4a597649364746354637263706360433210) = box11156_13_gram72_run0 :=
  box11156_13_gram72_run0_eq

def box11156_13_gram72 : Tree 12 := .close 28 0x704374b2b47242b7b476b685b873876372638643b34272618790321061948493914390432170b4a597649364746354637263706360433210
private theorem box11156_13_gram72_checked : box11156_13_gram72.checkToFrom row11156Orientation.signs (fun _ => false) box11156_13_gram71_left = true :=
  Tree.checkToFrom_close_eq box11156_13_gram72_run (by decide +kernel)

private def box11156_13_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_13_gram71_right.bind (run row11156Orientation.signs 25 0x32b7b376b685b873b673876372638643b34287903210849390432170b4a59764936432647463546372634263706360433210))).map Grid.toRows)
private def box11156_13_gram73_run0 : Option (Grid 12) := box11156_13_gram73_run0Rows.map Grid.ofRows
private theorem box11156_13_gram73_run0_eq : (box11156_13_gram71_right.bind (run row11156Orientation.signs 25 0x32b7b376b685b873b673876372638643b34287903210849390432170b4a59764936432647463546372634263706360433210)) = box11156_13_gram73_run0 := by decide +kernel

private theorem box11156_13_gram73_run : box11156_13_gram71_right.bind (run row11156Orientation.signs 25 0x32b7b376b685b873b673876372638643b34287903210849390432170b4a59764936432647463546372634263706360433210) = box11156_13_gram73_run0 :=
  box11156_13_gram73_run0_eq

def box11156_13_gram73 : Tree 12 := .close 25 0x32b7b376b685b873b673876372638643b34287903210849390432170b4a59764936432647463546372634263706360433210
private theorem box11156_13_gram73_checked : box11156_13_gram73.checkToFrom row11156Orientation.signs (fun _ => false) box11156_13_gram71_right = true :=
  Tree.checkToFrom_close_eq box11156_13_gram73_run (by decide +kernel)

def box11156_13_gram71 : Tree 12 := .split 11 0x71439062726121707463706365439243614360434031 3 6 (118056739869167) box11156_13_gram72 box11156_13_gram73
private theorem box11156_13_gram71_checked : box11156_13_gram71.checkToFrom row11156Orientation.signs (fun _ => false) box11156_13_gram70_left = true :=
  Tree.checkToFrom_split_eq box11156_13_gram71_run box11156_13_gram71_left_eq box11156_13_gram71_right_eq box11156_13_gram72_checked box11156_13_gram73_checked

private def box11156_13_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_13_gram70_right.bind (run row11156Orientation.signs 13 0xa2b5a285a254b2737263b342823132402130b4a5326454634031))).map Grid.toRows)
private def box11156_13_gram74_run0 : Option (Grid 12) := box11156_13_gram74_run0Rows.map Grid.ofRows
private theorem box11156_13_gram74_run0_eq : (box11156_13_gram70_right.bind (run row11156Orientation.signs 13 0xa2b5a285a254b2737263b342823132402130b4a5326454634031)) = box11156_13_gram74_run0 := by decide +kernel

private theorem box11156_13_gram74_run : box11156_13_gram70_right.bind (run row11156Orientation.signs 13 0xa2b5a285a254b2737263b342823132402130b4a5326454634031) = box11156_13_gram74_run0 :=
  box11156_13_gram74_run0_eq

def box11156_13_gram74 : Tree 12 := .close 13 0xa2b5a285a254b2737263b342823132402130b4a5326454634031
private theorem box11156_13_gram74_checked : box11156_13_gram74.checkToFrom row11156Orientation.signs (fun _ => false) box11156_13_gram70_right = true :=
  Tree.checkToFrom_close_eq box11156_13_gram74_run (by decide +kernel)

def box11156_13_gram70 : Tree 12 := .split 2 0x93648163 3 4 (35234720745377) box11156_13_gram71 box11156_13_gram74
private theorem box11156_13_gram70_checked : box11156_13_gram70.checkToFrom row11156Orientation.signs (fun _ => false) box11156_13_gram69_left = true :=
  Tree.checkToFrom_split_eq box11156_13_gram70_run box11156_13_gram70_left_eq box11156_13_gram70_right_eq box11156_13_gram71_checked box11156_13_gram74_checked

private def box11156_13_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_13_gram69_right.bind (run row11156Orientation.signs 32 0x42b7b4a7a7b5b2a575a4a254a79372634263a24375213210a397a3865186a376a7b575a48694a674514275212130321084965186a7b58694726342635142713275212130321084965186869472634263213032108496869461949143514221308496b4a5869493643264846374635463426381636543))).map Grid.toRows)
private def box11156_13_gram75_run0 : Option (Grid 12) := box11156_13_gram75_run0Rows.map Grid.ofRows
private theorem box11156_13_gram75_run0_eq : (box11156_13_gram69_right.bind (run row11156Orientation.signs 32 0x42b7b4a7a7b5b2a575a4a254a79372634263a24375213210a397a3865186a376a7b575a48694a674514275212130321084965186a7b58694726342635142713275212130321084965186869472634263213032108496869461949143514221308496b4a5869493643264846374635463426381636543)) = box11156_13_gram75_run0 := by decide +kernel

private def box11156_13_gram75_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_13_gram75_run0.bind (run row11156Orientation.signs 27 0x42b7b4a7a7b5b2a575a4a254a79372634263a24375213210a397a3865186a376a7b575a48694a674514275212130321084965186a7b5))).map Grid.toRows)
private def box11156_13_gram75_run32 : Option (Grid 12) := box11156_13_gram75_run32Rows.map Grid.ofRows
private theorem box11156_13_gram75_run32_eq : (box11156_13_gram75_run0.bind (run row11156Orientation.signs 27 0x42b7b4a7a7b5b2a575a4a254a79372634263a24375213210a397a3865186a376a7b575a48694a674514275212130321084965186a7b5)) = box11156_13_gram75_run32 := by decide +kernel

private theorem box11156_13_gram75_run : box11156_13_gram69_right.bind (run row11156Orientation.signs 59 0x42b7b4a7a7b5b2a575a4a254a79372634263a24375213210a397a3865186a376a7b575a48694a674514275212130321084965186a7b58694726342635142713275212130321084965186869472634263213032108496869461949143514221308496b4a5869493643264846374635463426381636543) = box11156_13_gram75_run32 :=
  run_from_eq row11156Orientation.signs 32 27 0x42b7b4a7a7b5b2a575a4a254a79372634263a24375213210a397a3865186a376a7b575a48694a674514275212130321084965186a7b58694726342635142713275212130321084965186869472634263213032108496869461949143514221308496b4a5869493643264846374635463426381636543 box11156_13_gram75_run0_eq (box11156_13_gram75_run32_eq)

def box11156_13_gram75 : Tree 12 := .close 59 0x42b7b4a7a7b5b2a575a4a254a79372634263a24375213210a397a3865186a376a7b575a48694a674514275212130321084965186a7b58694726342635142713275212130321084965186869472634263213032108496869461949143514221308496b4a5869493643264846374635463426381636543
private theorem box11156_13_gram75_checked : box11156_13_gram75.checkToFrom row11156Orientation.signs (fun _ => false) box11156_13_gram69_right = true :=
  Tree.checkToFrom_close_eq box11156_13_gram75_run (by decide +kernel)

def box11156_13_gram69 : Tree 12 := .split 8 0x74323210726321303210213032648431 3 6 (123673979520556) box11156_13_gram70 box11156_13_gram75
private theorem box11156_13_gram69_checked : box11156_13_gram69.checkToFrom row11156Orientation.signs (fun _ => false) box11156_13_gram68_left = true :=
  Tree.checkToFrom_split_eq box11156_13_gram69_run box11156_13_gram69_left_eq box11156_13_gram69_right_eq box11156_13_gram70_checked box11156_13_gram75_checked

private def box11156_13_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_13_gram68_right.bind (run row11156Orientation.signs 3 0x432032644031))).map Grid.toRows)
private def box11156_13_gram76_run0 : Option (Grid 12) := box11156_13_gram76_run0Rows.map Grid.ofRows
private theorem box11156_13_gram76_run0_eq : (box11156_13_gram68_right.bind (run row11156Orientation.signs 3 0x432032644031)) = box11156_13_gram76_run0 := by decide +kernel

private theorem box11156_13_gram76_run : box11156_13_gram68_right.bind (run row11156Orientation.signs 3 0x432032644031) = box11156_13_gram76_run0 :=
  box11156_13_gram76_run0_eq

def box11156_13_gram76 : Tree 12 := .close 3 0x432032644031
private theorem box11156_13_gram76_checked : box11156_13_gram76.checkToFrom row11156Orientation.signs (fun _ => false) box11156_13_gram68_right = true :=
  Tree.checkToFrom_close_eq box11156_13_gram76_run (by decide +kernel)

def box11156_13_gram68 : Tree 12 := .split 0 0x0 3 4 (42787149388426) box11156_13_gram69 box11156_13_gram76
private theorem box11156_13_gram68_checked : box11156_13_gram68.checkToFrom row11156Orientation.signs (fun _ => false) box11156_13_gram67_left = true :=
  Tree.checkToFrom_split_eq box11156_13_gram68_run box11156_13_gram68_left_eq box11156_13_gram68_right_eq box11156_13_gram69_checked box11156_13_gram76_checked

private def box11156_13_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_13_gram67_right.bind (run row11156Orientation.signs 28 0x32b7b376b2a5b685a2858694b354a254b673546372636543b8a2b3428231213084965386b4a553643264a254825484635463816365438631))).map Grid.toRows)
private def box11156_13_gram77_run0 : Option (Grid 12) := box11156_13_gram77_run0Rows.map Grid.ofRows
private theorem box11156_13_gram77_run0_eq : (box11156_13_gram67_right.bind (run row11156Orientation.signs 28 0x32b7b376b2a5b685a2858694b354a254b673546372636543b8a2b3428231213084965386b4a553643264a254825484635463816365438631)) = box11156_13_gram77_run0 := by decide +kernel

private theorem box11156_13_gram77_run : box11156_13_gram67_right.bind (run row11156Orientation.signs 28 0x32b7b376b2a5b685a2858694b354a254b673546372636543b8a2b3428231213084965386b4a553643264a254825484635463816365438631) = box11156_13_gram77_run0 :=
  box11156_13_gram77_run0_eq

def box11156_13_gram77 : Tree 12 := .close 28 0x32b7b376b2a5b685a2858694b354a254b673546372636543b8a2b3428231213084965386b4a553643264a254825484635463816365438631
private theorem box11156_13_gram77_checked : box11156_13_gram77.checkToFrom row11156Orientation.signs (fun _ => false) box11156_13_gram67_right = true :=
  Tree.checkToFrom_close_eq box11156_13_gram77_run (by decide +kernel)

def box11156_13_gram67 : Tree 12 := .split 6 0x321021303210213063943264 3 6 (134908458823335) box11156_13_gram68 box11156_13_gram77
private theorem box11156_13_gram67_checked : box11156_13_gram67.checkToFrom row11156Orientation.signs (fun _ => false) box11156_13_gram66_left = true :=
  Tree.checkToFrom_split_eq box11156_13_gram67_run box11156_13_gram67_left_eq box11156_13_gram67_right_eq box11156_13_gram68_checked box11156_13_gram77_checked

private def box11156_13_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_13_gram66_right.bind (run row11156Orientation.signs 3 0x432032644031))).map Grid.toRows)
private def box11156_13_gram78_run0 : Option (Grid 12) := box11156_13_gram78_run0Rows.map Grid.ofRows
private theorem box11156_13_gram78_run0_eq : (box11156_13_gram66_right.bind (run row11156Orientation.signs 3 0x432032644031)) = box11156_13_gram78_run0 := by decide +kernel

private theorem box11156_13_gram78_run : box11156_13_gram66_right.bind (run row11156Orientation.signs 3 0x432032644031) = box11156_13_gram78_run0 :=
  box11156_13_gram78_run0_eq

def box11156_13_gram78 : Tree 12 := .close 3 0x432032644031
private theorem box11156_13_gram78_checked : box11156_13_gram78.checkToFrom row11156Orientation.signs (fun _ => false) box11156_13_gram66_right = true :=
  Tree.checkToFrom_close_eq box11156_13_gram78_run (by decide +kernel)

def box11156_13_gram66 : Tree 12 := .split 3 0x436565434365 3 4 (57892006674525) box11156_13_gram67 box11156_13_gram78
theorem box11156_13_gram66_checked : box11156_13_gram66.checkToFrom row11156Orientation.signs (fun _ => false) box11156_13_gram0_right = true :=
  Tree.checkToFrom_split_eq box11156_13_gram66_run box11156_13_gram66_left_eq box11156_13_gram66_right_eq box11156_13_gram67_checked box11156_13_gram78_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
