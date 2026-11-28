module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part24.Row11156Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part24.Row11156Box12.Bounds

/-! # Gram checks for row 11156 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box11156_12_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_12_gram0_right.bind (run row11156Orientation.signs 3 0x436565434365))).map Grid.toRows)
private def box11156_12_gram62_run0 : Option (Grid 12) := box11156_12_gram62_run0Rows.map Grid.ofRows
private theorem box11156_12_gram62_run0_eq : (box11156_12_gram0_right.bind (run row11156Orientation.signs 3 0x436565434365)) = box11156_12_gram62_run0 := by decide +kernel

private theorem box11156_12_gram62_run : box11156_12_gram0_right.bind (run row11156Orientation.signs 3 0x436565434365) = box11156_12_gram62_run0 :=
  box11156_12_gram62_run0_eq

private def box11156_12_gram62_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_12_gram62_run0 0 0 3 4 (58765128407510) false).map Grid.toRows)
private def box11156_12_gram62_left : Option (Grid 12) := box11156_12_gram62_leftRows.map Grid.ofRows
private theorem box11156_12_gram62_left_eq : splitChild? row11156Orientation.signs box11156_12_gram62_run0 0 0 3 4 (58765128407510) false = box11156_12_gram62_left := by decide +kernel

private def box11156_12_gram62_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_12_gram62_run0 0 0 3 4 (58765128407510) true).map Grid.toRows)
private def box11156_12_gram62_right : Option (Grid 12) := box11156_12_gram62_rightRows.map Grid.ofRows
private theorem box11156_12_gram62_right_eq : splitChild? row11156Orientation.signs box11156_12_gram62_run0 0 0 3 4 (58765128407510) true = box11156_12_gram62_right := by decide +kernel

private def box11156_12_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_12_gram62_left.bind (run row11156Orientation.signs 8 0x32102130321021303210213063943264))).map Grid.toRows)
private def box11156_12_gram63_run0 : Option (Grid 12) := box11156_12_gram63_run0Rows.map Grid.ofRows
private theorem box11156_12_gram63_run0_eq : (box11156_12_gram62_left.bind (run row11156Orientation.signs 8 0x32102130321021303210213063943264)) = box11156_12_gram63_run0 := by decide +kernel

private theorem box11156_12_gram63_run : box11156_12_gram62_left.bind (run row11156Orientation.signs 8 0x32102130321021303210213063943264) = box11156_12_gram63_run0 :=
  box11156_12_gram63_run0_eq

private def box11156_12_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_12_gram63_run0 0 0 3 6 (136063474119001) false).map Grid.toRows)
private def box11156_12_gram63_left : Option (Grid 12) := box11156_12_gram63_leftRows.map Grid.ofRows
private theorem box11156_12_gram63_left_eq : splitChild? row11156Orientation.signs box11156_12_gram63_run0 0 0 3 6 (136063474119001) false = box11156_12_gram63_left := by decide +kernel

private def box11156_12_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_12_gram63_run0 0 0 3 6 (136063474119001) true).map Grid.toRows)
private def box11156_12_gram63_right : Option (Grid 12) := box11156_12_gram63_rightRows.map Grid.ofRows
private theorem box11156_12_gram63_right_eq : splitChild? row11156Orientation.signs box11156_12_gram63_run0 0 0 3 6 (136063474119001) true = box11156_12_gram63_right := by decide +kernel

private theorem box11156_12_gram64_run : box11156_12_gram63_left.bind (run row11156Orientation.signs 0 0x0) = box11156_12_gram63_left :=
  run_from_zero row11156Orientation.signs 0 box11156_12_gram63_left

private def box11156_12_gram64_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_12_gram63_left 0 0 3 4 (42676644945984) false).map Grid.toRows)
private def box11156_12_gram64_left : Option (Grid 12) := box11156_12_gram64_leftRows.map Grid.ofRows
private theorem box11156_12_gram64_left_eq : splitChild? row11156Orientation.signs box11156_12_gram63_left 0 0 3 4 (42676644945984) false = box11156_12_gram64_left := by decide +kernel

private def box11156_12_gram64_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_12_gram63_left 0 0 3 4 (42676644945984) true).map Grid.toRows)
private def box11156_12_gram64_right : Option (Grid 12) := box11156_12_gram64_rightRows.map Grid.ofRows
private theorem box11156_12_gram64_right_eq : splitChild? row11156Orientation.signs box11156_12_gram63_left 0 0 3 4 (42676644945984) true = box11156_12_gram64_right := by decide +kernel

private def box11156_12_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_12_gram64_left.bind (run row11156Orientation.signs 8 0x74323210726321303210213032648431))).map Grid.toRows)
private def box11156_12_gram65_run0 : Option (Grid 12) := box11156_12_gram65_run0Rows.map Grid.ofRows
private theorem box11156_12_gram65_run0_eq : (box11156_12_gram64_left.bind (run row11156Orientation.signs 8 0x74323210726321303210213032648431)) = box11156_12_gram65_run0 := by decide +kernel

private theorem box11156_12_gram65_run : box11156_12_gram64_left.bind (run row11156Orientation.signs 8 0x74323210726321303210213032648431) = box11156_12_gram65_run0 :=
  box11156_12_gram65_run0_eq

private def box11156_12_gram65_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_12_gram65_run0 0 0 3 6 (124396629498507) false).map Grid.toRows)
private def box11156_12_gram65_left : Option (Grid 12) := box11156_12_gram65_leftRows.map Grid.ofRows
private theorem box11156_12_gram65_left_eq : splitChild? row11156Orientation.signs box11156_12_gram65_run0 0 0 3 6 (124396629498507) false = box11156_12_gram65_left := by decide +kernel

private def box11156_12_gram65_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_12_gram65_run0 0 0 3 6 (124396629498507) true).map Grid.toRows)
private def box11156_12_gram65_right : Option (Grid 12) := box11156_12_gram65_rightRows.map Grid.ofRows
private theorem box11156_12_gram65_right_eq : splitChild? row11156Orientation.signs box11156_12_gram65_run0 0 0 3 6 (124396629498507) true = box11156_12_gram65_right := by decide +kernel

private theorem box11156_12_gram66_run : box11156_12_gram65_left.bind (run row11156Orientation.signs 0 0x0) = box11156_12_gram65_left :=
  run_from_zero row11156Orientation.signs 0 box11156_12_gram65_left

private def box11156_12_gram66_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_12_gram65_left 0 0 3 4 (34632403215221) false).map Grid.toRows)
private def box11156_12_gram66_left : Option (Grid 12) := box11156_12_gram66_leftRows.map Grid.ofRows
private theorem box11156_12_gram66_left_eq : splitChild? row11156Orientation.signs box11156_12_gram65_left 0 0 3 4 (34632403215221) false = box11156_12_gram66_left := by decide +kernel

private def box11156_12_gram66_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_12_gram65_left 0 0 3 4 (34632403215221) true).map Grid.toRows)
private def box11156_12_gram66_right : Option (Grid 12) := box11156_12_gram66_rightRows.map Grid.ofRows
private theorem box11156_12_gram66_right_eq : splitChild? row11156Orientation.signs box11156_12_gram65_left 0 0 3 4 (34632403215221) true = box11156_12_gram66_right := by decide +kernel

private def box11156_12_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_12_gram66_left.bind (run row11156Orientation.signs 4 0x9364326465434031))).map Grid.toRows)
private def box11156_12_gram67_run0 : Option (Grid 12) := box11156_12_gram67_run0Rows.map Grid.ofRows
private theorem box11156_12_gram67_run0_eq : (box11156_12_gram66_left.bind (run row11156Orientation.signs 4 0x9364326465434031)) = box11156_12_gram67_run0 := by decide +kernel

private theorem box11156_12_gram67_run : box11156_12_gram66_left.bind (run row11156Orientation.signs 4 0x9364326465434031) = box11156_12_gram67_run0 :=
  box11156_12_gram67_run0_eq

private def box11156_12_gram67_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_12_gram67_run0 0 0 3 6 (118563207188260) false).map Grid.toRows)
private def box11156_12_gram67_left : Option (Grid 12) := box11156_12_gram67_leftRows.map Grid.ofRows
private theorem box11156_12_gram67_left_eq : splitChild? row11156Orientation.signs box11156_12_gram67_run0 0 0 3 6 (118563207188260) false = box11156_12_gram67_left := by decide +kernel

private def box11156_12_gram67_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_12_gram67_run0 0 0 3 6 (118563207188260) true).map Grid.toRows)
private def box11156_12_gram67_right : Option (Grid 12) := box11156_12_gram67_rightRows.map Grid.ofRows
private theorem box11156_12_gram67_right_eq : splitChild? row11156Orientation.signs box11156_12_gram67_run0 0 0 3 6 (118563207188260) true = box11156_12_gram67_right := by decide +kernel

private def box11156_12_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_12_gram67_left.bind (run row11156Orientation.signs 28 0x74b2b47242b7b476b685b873876372638643b342726187903210619484939143904390622170b4a597649364746354637263706392436043))).map Grid.toRows)
private def box11156_12_gram68_run0 : Option (Grid 12) := box11156_12_gram68_run0Rows.map Grid.ofRows
private theorem box11156_12_gram68_run0_eq : (box11156_12_gram67_left.bind (run row11156Orientation.signs 28 0x74b2b47242b7b476b685b873876372638643b342726187903210619484939143904390622170b4a597649364746354637263706392436043)) = box11156_12_gram68_run0 := by decide +kernel

private theorem box11156_12_gram68_run : box11156_12_gram67_left.bind (run row11156Orientation.signs 28 0x74b2b47242b7b476b685b873876372638643b342726187903210619484939143904390622170b4a597649364746354637263706392436043) = box11156_12_gram68_run0 :=
  box11156_12_gram68_run0_eq

def box11156_12_gram68 : Tree 12 := .close 28 0x74b2b47242b7b476b685b873876372638643b342726187903210619484939143904390622170b4a597649364746354637263706392436043
private theorem box11156_12_gram68_checked : box11156_12_gram68.checkToFrom row11156Orientation.signs (fun _ => false) box11156_12_gram67_left = true :=
  Tree.checkToFrom_close_eq box11156_12_gram68_run (by decide +kernel)

private def box11156_12_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_12_gram67_right.bind (run row11156Orientation.signs 25 0x32b7b376b685b873b673876372638643b342879032108493904390622170b4a5976493643264746354637263706392436043))).map Grid.toRows)
private def box11156_12_gram69_run0 : Option (Grid 12) := box11156_12_gram69_run0Rows.map Grid.ofRows
private theorem box11156_12_gram69_run0_eq : (box11156_12_gram67_right.bind (run row11156Orientation.signs 25 0x32b7b376b685b873b673876372638643b342879032108493904390622170b4a5976493643264746354637263706392436043)) = box11156_12_gram69_run0 := by decide +kernel

private theorem box11156_12_gram69_run : box11156_12_gram67_right.bind (run row11156Orientation.signs 25 0x32b7b376b685b873b673876372638643b342879032108493904390622170b4a5976493643264746354637263706392436043) = box11156_12_gram69_run0 :=
  box11156_12_gram69_run0_eq

def box11156_12_gram69 : Tree 12 := .close 25 0x32b7b376b685b873b673876372638643b342879032108493904390622170b4a5976493643264746354637263706392436043
private theorem box11156_12_gram69_checked : box11156_12_gram69.checkToFrom row11156Orientation.signs (fun _ => false) box11156_12_gram67_right = true :=
  Tree.checkToFrom_close_eq box11156_12_gram69_run (by decide +kernel)

def box11156_12_gram67 : Tree 12 := .split 4 0x9364326465434031 3 6 (118563207188260) box11156_12_gram68 box11156_12_gram69
private theorem box11156_12_gram67_checked : box11156_12_gram67.checkToFrom row11156Orientation.signs (fun _ => false) box11156_12_gram66_left = true :=
  Tree.checkToFrom_split_eq box11156_12_gram67_run box11156_12_gram67_left_eq box11156_12_gram67_right_eq box11156_12_gram68_checked box11156_12_gram69_checked

private def box11156_12_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_12_gram66_right.bind (run row11156Orientation.signs 8 0xb2737263b3423240b4a5326454634031))).map Grid.toRows)
private def box11156_12_gram70_run0 : Option (Grid 12) := box11156_12_gram70_run0Rows.map Grid.ofRows
private theorem box11156_12_gram70_run0_eq : (box11156_12_gram66_right.bind (run row11156Orientation.signs 8 0xb2737263b3423240b4a5326454634031)) = box11156_12_gram70_run0 := by decide +kernel

private theorem box11156_12_gram70_run : box11156_12_gram66_right.bind (run row11156Orientation.signs 8 0xb2737263b3423240b4a5326454634031) = box11156_12_gram70_run0 :=
  box11156_12_gram70_run0_eq

def box11156_12_gram70 : Tree 12 := .close 8 0xb2737263b3423240b4a5326454634031
private theorem box11156_12_gram70_checked : box11156_12_gram70.checkToFrom row11156Orientation.signs (fun _ => false) box11156_12_gram66_right = true :=
  Tree.checkToFrom_close_eq box11156_12_gram70_run (by decide +kernel)

def box11156_12_gram66 : Tree 12 := .split 0 0x0 3 4 (34632403215221) box11156_12_gram67 box11156_12_gram70
private theorem box11156_12_gram66_checked : box11156_12_gram66.checkToFrom row11156Orientation.signs (fun _ => false) box11156_12_gram65_left = true :=
  Tree.checkToFrom_split_eq box11156_12_gram66_run box11156_12_gram66_left_eq box11156_12_gram66_right_eq box11156_12_gram67_checked box11156_12_gram70_checked

private def box11156_12_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_12_gram65_right.bind (run row11156Orientation.signs 32 0x217575a451a474b2a17254bab4a75186a7b575a48694a793726342637521213032108496a3865186a376a7b575a48694a674a2545142713275212130321084965186a7b5869472634263514271327521213032108496518686946194726342639162213032108496869492439143514221308496b4a5869493643264846374635463426381636543))).map Grid.toRows)
private def box11156_12_gram71_run0 : Option (Grid 12) := box11156_12_gram71_run0Rows.map Grid.ofRows
private theorem box11156_12_gram71_run0_eq : (box11156_12_gram65_right.bind (run row11156Orientation.signs 32 0x217575a451a474b2a17254bab4a75186a7b575a48694a793726342637521213032108496a3865186a376a7b575a48694a674a2545142713275212130321084965186a7b5869472634263514271327521213032108496518686946194726342639162213032108496869492439143514221308496b4a5869493643264846374635463426381636543)) = box11156_12_gram71_run0 := by decide +kernel

private def box11156_12_gram71_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_12_gram71_run0.bind (run row11156Orientation.signs 32 0x217575a451a474b2a17254bab4a75186a7b575a48694a793726342637521213032108496a3865186a376a7b575a48694a674a2545142713275212130321084965186a7b586947263))).map Grid.toRows)
private def box11156_12_gram71_run32 : Option (Grid 12) := box11156_12_gram71_run32Rows.map Grid.ofRows
private theorem box11156_12_gram71_run32_eq : (box11156_12_gram71_run0.bind (run row11156Orientation.signs 32 0x217575a451a474b2a17254bab4a75186a7b575a48694a793726342637521213032108496a3865186a376a7b575a48694a674a2545142713275212130321084965186a7b586947263)) = box11156_12_gram71_run32 := by decide +kernel

private def box11156_12_gram71_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_12_gram71_run32.bind (run row11156Orientation.signs 4 0x217575a451a474b2))).map Grid.toRows)
private def box11156_12_gram71_run64 : Option (Grid 12) := box11156_12_gram71_run64Rows.map Grid.ofRows
private theorem box11156_12_gram71_run64_eq : (box11156_12_gram71_run32.bind (run row11156Orientation.signs 4 0x217575a451a474b2)) = box11156_12_gram71_run64 := by decide +kernel

private theorem box11156_12_gram71_run : box11156_12_gram65_right.bind (run row11156Orientation.signs 68 0x217575a451a474b2a17254bab4a75186a7b575a48694a793726342637521213032108496a3865186a376a7b575a48694a674a2545142713275212130321084965186a7b5869472634263514271327521213032108496518686946194726342639162213032108496869492439143514221308496b4a5869493643264846374635463426381636543) = box11156_12_gram71_run64 :=
  run_from_eq row11156Orientation.signs 32 36 0x217575a451a474b2a17254bab4a75186a7b575a48694a793726342637521213032108496a3865186a376a7b575a48694a674a2545142713275212130321084965186a7b5869472634263514271327521213032108496518686946194726342639162213032108496869492439143514221308496b4a5869493643264846374635463426381636543 box11156_12_gram71_run0_eq (run_from_eq row11156Orientation.signs 32 4 0x217575a451a474b2a17254bab4a75186a7b575a48694a793726342637521213032108496a3865186a376a7b575a48694a674a2545142713275212130321084965186a7b586947263 box11156_12_gram71_run32_eq (box11156_12_gram71_run64_eq))

def box11156_12_gram71 : Tree 12 := .close 68 0x217575a451a474b2a17254bab4a75186a7b575a48694a793726342637521213032108496a3865186a376a7b575a48694a674a2545142713275212130321084965186a7b5869472634263514271327521213032108496518686946194726342639162213032108496869492439143514221308496b4a5869493643264846374635463426381636543
private theorem box11156_12_gram71_checked : box11156_12_gram71.checkToFrom row11156Orientation.signs (fun _ => false) box11156_12_gram65_right = true :=
  Tree.checkToFrom_close_eq box11156_12_gram71_run (by decide +kernel)

def box11156_12_gram65 : Tree 12 := .split 8 0x74323210726321303210213032648431 3 6 (124396629498507) box11156_12_gram66 box11156_12_gram71
private theorem box11156_12_gram65_checked : box11156_12_gram65.checkToFrom row11156Orientation.signs (fun _ => false) box11156_12_gram64_left = true :=
  Tree.checkToFrom_split_eq box11156_12_gram65_run box11156_12_gram65_left_eq box11156_12_gram65_right_eq box11156_12_gram66_checked box11156_12_gram71_checked

private def box11156_12_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_12_gram64_right.bind (run row11156Orientation.signs 3 0x432032644031))).map Grid.toRows)
private def box11156_12_gram72_run0 : Option (Grid 12) := box11156_12_gram72_run0Rows.map Grid.ofRows
private theorem box11156_12_gram72_run0_eq : (box11156_12_gram64_right.bind (run row11156Orientation.signs 3 0x432032644031)) = box11156_12_gram72_run0 := by decide +kernel

private theorem box11156_12_gram72_run : box11156_12_gram64_right.bind (run row11156Orientation.signs 3 0x432032644031) = box11156_12_gram72_run0 :=
  box11156_12_gram72_run0_eq

def box11156_12_gram72 : Tree 12 := .close 3 0x432032644031
private theorem box11156_12_gram72_checked : box11156_12_gram72.checkToFrom row11156Orientation.signs (fun _ => false) box11156_12_gram64_right = true :=
  Tree.checkToFrom_close_eq box11156_12_gram72_run (by decide +kernel)

def box11156_12_gram64 : Tree 12 := .split 0 0x0 3 4 (42676644945984) box11156_12_gram65 box11156_12_gram72
private theorem box11156_12_gram64_checked : box11156_12_gram64.checkToFrom row11156Orientation.signs (fun _ => false) box11156_12_gram63_left = true :=
  Tree.checkToFrom_split_eq box11156_12_gram64_run box11156_12_gram64_left_eq box11156_12_gram64_right_eq box11156_12_gram65_checked box11156_12_gram72_checked

private def box11156_12_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_12_gram63_right.bind (run row11156Orientation.signs 30 0x32b7b376b2a5b685a2858694b354a254b673546372636543b8a2b3428231213084965386b4a5436553643264a2548254846354634263816365438631))).map Grid.toRows)
private def box11156_12_gram73_run0 : Option (Grid 12) := box11156_12_gram73_run0Rows.map Grid.ofRows
private theorem box11156_12_gram73_run0_eq : (box11156_12_gram63_right.bind (run row11156Orientation.signs 30 0x32b7b376b2a5b685a2858694b354a254b673546372636543b8a2b3428231213084965386b4a5436553643264a2548254846354634263816365438631)) = box11156_12_gram73_run0 := by decide +kernel

private theorem box11156_12_gram73_run : box11156_12_gram63_right.bind (run row11156Orientation.signs 30 0x32b7b376b2a5b685a2858694b354a254b673546372636543b8a2b3428231213084965386b4a5436553643264a2548254846354634263816365438631) = box11156_12_gram73_run0 :=
  box11156_12_gram73_run0_eq

def box11156_12_gram73 : Tree 12 := .close 30 0x32b7b376b2a5b685a2858694b354a254b673546372636543b8a2b3428231213084965386b4a5436553643264a2548254846354634263816365438631
private theorem box11156_12_gram73_checked : box11156_12_gram73.checkToFrom row11156Orientation.signs (fun _ => false) box11156_12_gram63_right = true :=
  Tree.checkToFrom_close_eq box11156_12_gram73_run (by decide +kernel)

def box11156_12_gram63 : Tree 12 := .split 8 0x32102130321021303210213063943264 3 6 (136063474119001) box11156_12_gram64 box11156_12_gram73
private theorem box11156_12_gram63_checked : box11156_12_gram63.checkToFrom row11156Orientation.signs (fun _ => false) box11156_12_gram62_left = true :=
  Tree.checkToFrom_split_eq box11156_12_gram63_run box11156_12_gram63_left_eq box11156_12_gram63_right_eq box11156_12_gram64_checked box11156_12_gram73_checked

private def box11156_12_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_12_gram62_right.bind (run row11156Orientation.signs 3 0x432032644031))).map Grid.toRows)
private def box11156_12_gram74_run0 : Option (Grid 12) := box11156_12_gram74_run0Rows.map Grid.ofRows
private theorem box11156_12_gram74_run0_eq : (box11156_12_gram62_right.bind (run row11156Orientation.signs 3 0x432032644031)) = box11156_12_gram74_run0 := by decide +kernel

private theorem box11156_12_gram74_run : box11156_12_gram62_right.bind (run row11156Orientation.signs 3 0x432032644031) = box11156_12_gram74_run0 :=
  box11156_12_gram74_run0_eq

def box11156_12_gram74 : Tree 12 := .close 3 0x432032644031
private theorem box11156_12_gram74_checked : box11156_12_gram74.checkToFrom row11156Orientation.signs (fun _ => false) box11156_12_gram62_right = true :=
  Tree.checkToFrom_close_eq box11156_12_gram74_run (by decide +kernel)

def box11156_12_gram62 : Tree 12 := .split 3 0x436565434365 3 4 (58765128407510) box11156_12_gram63 box11156_12_gram74
theorem box11156_12_gram62_checked : box11156_12_gram62.checkToFrom row11156Orientation.signs (fun _ => false) box11156_12_gram0_right = true :=
  Tree.checkToFrom_split_eq box11156_12_gram62_run box11156_12_gram62_left_eq box11156_12_gram62_right_eq box11156_12_gram63_checked box11156_12_gram74_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
