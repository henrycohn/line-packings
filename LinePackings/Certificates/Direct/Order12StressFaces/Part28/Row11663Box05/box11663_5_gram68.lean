module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11663Box05.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11663Box05.Bounds

/-! # Gram checks for row 11663 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box11663_5_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_5_gram54_right.bind (run row11663Orientation.signs 2 0xb263b130))).map Grid.toRows)
private def box11663_5_gram68_run0 : Option (Grid 12) := box11663_5_gram68_run0Rows.map Grid.ofRows
private theorem box11663_5_gram68_run0_eq : (box11663_5_gram54_right.bind (run row11663Orientation.signs 2 0xb263b130)) = box11663_5_gram68_run0 := by decide +kernel

private theorem box11663_5_gram68_run : box11663_5_gram54_right.bind (run row11663Orientation.signs 2 0xb263b130) = box11663_5_gram68_run0 :=
  box11663_5_gram68_run0_eq

private def box11663_5_gram68_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_5_gram68_run0 0 0 8 11 (-65738790323292) false).map Grid.toRows)
private def box11663_5_gram68_left : Option (Grid 12) := box11663_5_gram68_leftRows.map Grid.ofRows
private theorem box11663_5_gram68_left_eq : splitChild? row11663Orientation.signs box11663_5_gram68_run0 0 0 8 11 (-65738790323292) false = box11663_5_gram68_left := by decide +kernel

private def box11663_5_gram68_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_5_gram68_run0 0 0 8 11 (-65738790323292) true).map Grid.toRows)
private def box11663_5_gram68_right : Option (Grid 12) := box11663_5_gram68_rightRows.map Grid.ofRows
private theorem box11663_5_gram68_right_eq : splitChild? row11663Orientation.signs box11663_5_gram68_run0 0 0 8 11 (-65738790323292) true = box11663_5_gram68_right := by decide +kernel

private def box11663_5_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_5_gram68_left.bind (run row11663Orientation.signs 2 0x96b882b6))).map Grid.toRows)
private def box11663_5_gram69_run0 : Option (Grid 12) := box11663_5_gram69_run0Rows.map Grid.ofRows
private theorem box11663_5_gram69_run0_eq : (box11663_5_gram68_left.bind (run row11663Orientation.signs 2 0x96b882b6)) = box11663_5_gram69_run0 := by decide +kernel

private theorem box11663_5_gram69_run : box11663_5_gram68_left.bind (run row11663Orientation.signs 2 0x96b882b6) = box11663_5_gram69_run0 :=
  box11663_5_gram69_run0_eq

private def box11663_5_gram69_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_5_gram69_run0 0 0 0 11 (93160502090557) false).map Grid.toRows)
private def box11663_5_gram69_left : Option (Grid 12) := box11663_5_gram69_leftRows.map Grid.ofRows
private theorem box11663_5_gram69_left_eq : splitChild? row11663Orientation.signs box11663_5_gram69_run0 0 0 0 11 (93160502090557) false = box11663_5_gram69_left := by decide +kernel

private def box11663_5_gram69_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_5_gram69_run0 0 0 0 11 (93160502090557) true).map Grid.toRows)
private def box11663_5_gram69_right : Option (Grid 12) := box11663_5_gram69_rightRows.map Grid.ofRows
private theorem box11663_5_gram69_right_eq : splitChild? row11663Orientation.signs box11663_5_gram69_run0 0 0 0 11 (93160502090557) true = box11663_5_gram69_right := by decide +kernel

private def box11663_5_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_5_gram69_left.bind (run row11663Orientation.signs 1 0x90b6))).map Grid.toRows)
private def box11663_5_gram70_run0 : Option (Grid 12) := box11663_5_gram70_run0Rows.map Grid.ofRows
private theorem box11663_5_gram70_run0_eq : (box11663_5_gram69_left.bind (run row11663Orientation.signs 1 0x90b6)) = box11663_5_gram70_run0 := by decide +kernel

private theorem box11663_5_gram70_run : box11663_5_gram69_left.bind (run row11663Orientation.signs 1 0x90b6) = box11663_5_gram70_run0 :=
  box11663_5_gram70_run0_eq

private def box11663_5_gram70_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_5_gram70_run0 0 0 3 11 (89116408366095) false).map Grid.toRows)
private def box11663_5_gram70_left : Option (Grid 12) := box11663_5_gram70_leftRows.map Grid.ofRows
private theorem box11663_5_gram70_left_eq : splitChild? row11663Orientation.signs box11663_5_gram70_run0 0 0 3 11 (89116408366095) false = box11663_5_gram70_left := by decide +kernel

private def box11663_5_gram70_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_5_gram70_run0 0 0 3 11 (89116408366095) true).map Grid.toRows)
private def box11663_5_gram70_right : Option (Grid 12) := box11663_5_gram70_rightRows.map Grid.ofRows
private theorem box11663_5_gram70_right_eq : splitChild? row11663Orientation.signs box11663_5_gram70_run0 0 0 3 11 (89116408366095) true = box11663_5_gram70_right := by decide +kernel

private def box11663_5_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_5_gram70_left.bind (run row11663Orientation.signs 3 0x81b361b3b130))).map Grid.toRows)
private def box11663_5_gram71_run0 : Option (Grid 12) := box11663_5_gram71_run0Rows.map Grid.ofRows
private theorem box11663_5_gram71_run0_eq : (box11663_5_gram70_left.bind (run row11663Orientation.signs 3 0x81b361b3b130)) = box11663_5_gram71_run0 := by decide +kernel

private theorem box11663_5_gram71_run : box11663_5_gram70_left.bind (run row11663Orientation.signs 3 0x81b361b3b130) = box11663_5_gram71_run0 :=
  box11663_5_gram71_run0_eq

private def box11663_5_gram71_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_5_gram71_run0 0 0 8 11 (-89116408366095) false).map Grid.toRows)
private def box11663_5_gram71_left : Option (Grid 12) := box11663_5_gram71_leftRows.map Grid.ofRows
private theorem box11663_5_gram71_left_eq : splitChild? row11663Orientation.signs box11663_5_gram71_run0 0 0 8 11 (-89116408366095) false = box11663_5_gram71_left := by decide +kernel

private def box11663_5_gram71_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_5_gram71_run0 0 0 8 11 (-89116408366095) true).map Grid.toRows)
private def box11663_5_gram71_right : Option (Grid 12) := box11663_5_gram71_rightRows.map Grid.ofRows
private theorem box11663_5_gram71_right_eq : splitChild? row11663Orientation.signs box11663_5_gram71_run0 0 0 8 11 (-89116408366095) true = box11663_5_gram71_right := by decide +kernel

private def box11663_5_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_5_gram71_left.bind (run row11663Orientation.signs 9 0x81b991b891b6b19861989183938090b881b3))).map Grid.toRows)
private def box11663_5_gram72_run0 : Option (Grid 12) := box11663_5_gram72_run0Rows.map Grid.ofRows
private theorem box11663_5_gram72_run0_eq : (box11663_5_gram71_left.bind (run row11663Orientation.signs 9 0x81b991b891b6b19861989183938090b881b3)) = box11663_5_gram72_run0 := by decide +kernel

private theorem box11663_5_gram72_run : box11663_5_gram71_left.bind (run row11663Orientation.signs 9 0x81b991b891b6b19861989183938090b881b3) = box11663_5_gram72_run0 :=
  box11663_5_gram72_run0_eq

def box11663_5_gram72 : Tree 12 := .close 9 0x81b991b891b6b19861989183938090b881b3
private theorem box11663_5_gram72_checked : box11663_5_gram72.checkToFrom row11663Orientation.signs (fun _ => false) box11663_5_gram71_left = true :=
  Tree.checkToFrom_close_eq box11663_5_gram72_run (by decide +kernel)

private def box11663_5_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_5_gram71_right.bind (run row11663Orientation.signs 32 0x6198b2869132923182b032b02130b2869286913282b032b02130b286928682b0b28682b0b28682b0b28682b0b28682b0b28682b0b28682b0b286918382b093b6b26332b0b26096b893b863b860b8))).map Grid.toRows)
private def box11663_5_gram73_run0 : Option (Grid 12) := box11663_5_gram73_run0Rows.map Grid.ofRows
private theorem box11663_5_gram73_run0_eq : (box11663_5_gram71_right.bind (run row11663Orientation.signs 32 0x6198b2869132923182b032b02130b2869286913282b032b02130b286928682b0b28682b0b28682b0b28682b0b28682b0b28682b0b28682b0b286918382b093b6b26332b0b26096b893b863b860b8)) = box11663_5_gram73_run0 := by decide +kernel

private def box11663_5_gram73_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_5_gram73_run0.bind (run row11663Orientation.signs 7 0x6198b2869132923182b032b02130))).map Grid.toRows)
private def box11663_5_gram73_run32 : Option (Grid 12) := box11663_5_gram73_run32Rows.map Grid.ofRows
private theorem box11663_5_gram73_run32_eq : (box11663_5_gram73_run0.bind (run row11663Orientation.signs 7 0x6198b2869132923182b032b02130)) = box11663_5_gram73_run32 := by decide +kernel

private theorem box11663_5_gram73_run : box11663_5_gram71_right.bind (run row11663Orientation.signs 39 0x6198b2869132923182b032b02130b2869286913282b032b02130b286928682b0b28682b0b28682b0b28682b0b28682b0b28682b0b28682b0b286918382b093b6b26332b0b26096b893b863b860b8) = box11663_5_gram73_run32 :=
  run_from_eq row11663Orientation.signs 32 7 0x6198b2869132923182b032b02130b2869286913282b032b02130b286928682b0b28682b0b28682b0b28682b0b28682b0b28682b0b28682b0b286918382b093b6b26332b0b26096b893b863b860b8 box11663_5_gram73_run0_eq (box11663_5_gram73_run32_eq)

private def box11663_5_gram73_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_5_gram73_run32 0 0 0 11 (74353169342298) false).map Grid.toRows)
private def box11663_5_gram73_left : Option (Grid 12) := box11663_5_gram73_leftRows.map Grid.ofRows
private theorem box11663_5_gram73_left_eq : splitChild? row11663Orientation.signs box11663_5_gram73_run32 0 0 0 11 (74353169342298) false = box11663_5_gram73_left := by decide +kernel

private def box11663_5_gram73_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_5_gram73_run32 0 0 0 11 (74353169342298) true).map Grid.toRows)
private def box11663_5_gram73_right : Option (Grid 12) := box11663_5_gram73_rightRows.map Grid.ofRows
private theorem box11663_5_gram73_right_eq : splitChild? row11663Orientation.signs box11663_5_gram73_run32 0 0 0 11 (74353169342298) true = box11663_5_gram73_right := by decide +kernel

private def box11663_5_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_5_gram73_left.bind (run row11663Orientation.signs 14 0x623163212130321061b921b991b6b286928661b3923182b0b1302130))).map Grid.toRows)
private def box11663_5_gram74_run0 : Option (Grid 12) := box11663_5_gram74_run0Rows.map Grid.ofRows
private theorem box11663_5_gram74_run0_eq : (box11663_5_gram73_left.bind (run row11663Orientation.signs 14 0x623163212130321061b921b991b6b286928661b3923182b0b1302130)) = box11663_5_gram74_run0 := by decide +kernel

private theorem box11663_5_gram74_run : box11663_5_gram73_left.bind (run row11663Orientation.signs 14 0x623163212130321061b921b991b6b286928661b3923182b0b1302130) = box11663_5_gram74_run0 :=
  box11663_5_gram74_run0_eq

def box11663_5_gram74 : Tree 12 := .close 14 0x623163212130321061b921b991b6b286928661b3923182b0b1302130
private theorem box11663_5_gram74_checked : box11663_5_gram74.checkToFrom row11663Orientation.signs (fun _ => false) box11663_5_gram73_left = true :=
  Tree.checkToFrom_close_eq box11663_5_gram74_run (by decide +kernel)

private def box11663_5_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_5_gram73_right.bind (run row11663Orientation.signs 21 0x916393b29632613292b1b2613261923193216321213061b921b9619891b6b2869286613282b032b0b130))).map Grid.toRows)
private def box11663_5_gram75_run0 : Option (Grid 12) := box11663_5_gram75_run0Rows.map Grid.ofRows
private theorem box11663_5_gram75_run0_eq : (box11663_5_gram73_right.bind (run row11663Orientation.signs 21 0x916393b29632613292b1b2613261923193216321213061b921b9619891b6b2869286613282b032b0b130)) = box11663_5_gram75_run0 := by decide +kernel

private theorem box11663_5_gram75_run : box11663_5_gram73_right.bind (run row11663Orientation.signs 21 0x916393b29632613292b1b2613261923193216321213061b921b9619891b6b2869286613282b032b0b130) = box11663_5_gram75_run0 :=
  box11663_5_gram75_run0_eq

def box11663_5_gram75 : Tree 12 := .close 21 0x916393b29632613292b1b2613261923193216321213061b921b9619891b6b2869286613282b032b0b130
private theorem box11663_5_gram75_checked : box11663_5_gram75.checkToFrom row11663Orientation.signs (fun _ => false) box11663_5_gram73_right = true :=
  Tree.checkToFrom_close_eq box11663_5_gram75_run (by decide +kernel)

def box11663_5_gram73 : Tree 12 := .split 39 0x6198b2869132923182b032b02130b2869286913282b032b02130b286928682b0b28682b0b28682b0b28682b0b28682b0b28682b0b28682b0b286918382b093b6b26332b0b26096b893b863b860b8 0 11 (74353169342298) box11663_5_gram74 box11663_5_gram75
private theorem box11663_5_gram73_checked : box11663_5_gram73.checkToFrom row11663Orientation.signs (fun _ => false) box11663_5_gram71_right = true :=
  Tree.checkToFrom_split_eq box11663_5_gram73_run box11663_5_gram73_left_eq box11663_5_gram73_right_eq box11663_5_gram74_checked box11663_5_gram75_checked

def box11663_5_gram71 : Tree 12 := .split 3 0x81b361b3b130 8 11 (-89116408366095) box11663_5_gram72 box11663_5_gram73
private theorem box11663_5_gram71_checked : box11663_5_gram71.checkToFrom row11663Orientation.signs (fun _ => false) box11663_5_gram70_left = true :=
  Tree.checkToFrom_split_eq box11663_5_gram71_run box11663_5_gram71_left_eq box11663_5_gram71_right_eq box11663_5_gram72_checked box11663_5_gram73_checked

private def box11663_5_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_5_gram70_right.bind (run row11663Orientation.signs 32 0x40b990b8b498b491b4819081408184319031803184b981b991b8b198b4818431b48081b9b19891b68491617081b9619891b660714031617081b996b86198609891b67183603243919031938061703260b830873081b996b893b890b891b680b37183708360326071903193803260b830873096b893b8619891b680b391837183908370839380b830873093b890b860b8619887b376b391b381b361b380b370b3b130))).map Grid.toRows)
private def box11663_5_gram76_run0 : Option (Grid 12) := box11663_5_gram76_run0Rows.map Grid.ofRows
private theorem box11663_5_gram76_run0_eq : (box11663_5_gram70_right.bind (run row11663Orientation.signs 32 0x40b990b8b498b491b4819081408184319031803184b981b991b8b198b4818431b48081b9b19891b68491617081b9619891b660714031617081b996b86198609891b67183603243919031938061703260b830873081b996b893b890b891b680b37183708360326071903193803260b830873096b893b8619891b680b391837183908370839380b830873093b890b860b8619887b376b391b381b361b380b370b3b130)) = box11663_5_gram76_run0 := by decide +kernel

private def box11663_5_gram76_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_5_gram76_run0.bind (run row11663Orientation.signs 32 0x40b990b8b498b491b4819081408184319031803184b981b991b8b198b4818431b48081b9b19891b68491617081b9619891b660714031617081b996b86198609891b67183603243919031938061703260b830873081b996b893b890b891b680b37183))).map Grid.toRows)
private def box11663_5_gram76_run32 : Option (Grid 12) := box11663_5_gram76_run32Rows.map Grid.ofRows
private theorem box11663_5_gram76_run32_eq : (box11663_5_gram76_run0.bind (run row11663Orientation.signs 32 0x40b990b8b498b491b4819081408184319031803184b981b991b8b198b4818431b48081b9b19891b68491617081b9619891b660714031617081b996b86198609891b67183603243919031938061703260b830873081b996b893b890b891b680b37183)) = box11663_5_gram76_run32 := by decide +kernel

private def box11663_5_gram76_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_5_gram76_run32.bind (run row11663Orientation.signs 17 0x40b990b8b498b491b4819081408184319031803184b981b991b8b198b4818431b480))).map Grid.toRows)
private def box11663_5_gram76_run64 : Option (Grid 12) := box11663_5_gram76_run64Rows.map Grid.ofRows
private theorem box11663_5_gram76_run64_eq : (box11663_5_gram76_run32.bind (run row11663Orientation.signs 17 0x40b990b8b498b491b4819081408184319031803184b981b991b8b198b4818431b480)) = box11663_5_gram76_run64 := by decide +kernel

private theorem box11663_5_gram76_run : box11663_5_gram70_right.bind (run row11663Orientation.signs 81 0x40b990b8b498b491b4819081408184319031803184b981b991b8b198b4818431b48081b9b19891b68491617081b9619891b660714031617081b996b86198609891b67183603243919031938061703260b830873081b996b893b890b891b680b37183708360326071903193803260b830873096b893b8619891b680b391837183908370839380b830873093b890b860b8619887b376b391b381b361b380b370b3b130) = box11663_5_gram76_run64 :=
  run_from_eq row11663Orientation.signs 32 49 0x40b990b8b498b491b4819081408184319031803184b981b991b8b198b4818431b48081b9b19891b68491617081b9619891b660714031617081b996b86198609891b67183603243919031938061703260b830873081b996b893b890b891b680b37183708360326071903193803260b830873096b893b8619891b680b391837183908370839380b830873093b890b860b8619887b376b391b381b361b380b370b3b130 box11663_5_gram76_run0_eq (run_from_eq row11663Orientation.signs 32 17 0x40b990b8b498b491b4819081408184319031803184b981b991b8b198b4818431b48081b9b19891b68491617081b9619891b660714031617081b996b86198609891b67183603243919031938061703260b830873081b996b893b890b891b680b37183 box11663_5_gram76_run32_eq (box11663_5_gram76_run64_eq))

def box11663_5_gram76 : Tree 12 := .close 81 0x40b990b8b498b491b4819081408184319031803184b981b991b8b198b4818431b48081b9b19891b68491617081b9619891b660714031617081b996b86198609891b67183603243919031938061703260b830873081b996b893b890b891b680b37183708360326071903193803260b830873096b893b8619891b680b391837183908370839380b830873093b890b860b8619887b376b391b381b361b380b370b3b130
private theorem box11663_5_gram76_checked : box11663_5_gram76.checkToFrom row11663Orientation.signs (fun _ => false) box11663_5_gram70_right = true :=
  Tree.checkToFrom_close_eq box11663_5_gram76_run (by decide +kernel)

def box11663_5_gram70 : Tree 12 := .split 1 0x90b6 3 11 (89116408366095) box11663_5_gram71 box11663_5_gram76
private theorem box11663_5_gram70_checked : box11663_5_gram70.checkToFrom row11663Orientation.signs (fun _ => false) box11663_5_gram69_left = true :=
  Tree.checkToFrom_split_eq box11663_5_gram70_run box11663_5_gram70_left_eq box11663_5_gram70_right_eq box11663_5_gram71_checked box11663_5_gram76_checked

private def box11663_5_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_5_gram69_right.bind (run row11663Orientation.signs 2 0x603232b0))).map Grid.toRows)
private def box11663_5_gram77_run0 : Option (Grid 12) := box11663_5_gram77_run0Rows.map Grid.ofRows
private theorem box11663_5_gram77_run0_eq : (box11663_5_gram69_right.bind (run row11663Orientation.signs 2 0x603232b0)) = box11663_5_gram77_run0 := by decide +kernel

private theorem box11663_5_gram77_run : box11663_5_gram69_right.bind (run row11663Orientation.signs 2 0x603232b0) = box11663_5_gram77_run0 :=
  box11663_5_gram77_run0_eq

private def box11663_5_gram77_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_5_gram77_run0 0 0 3 11 (89116408366095) false).map Grid.toRows)
private def box11663_5_gram77_left : Option (Grid 12) := box11663_5_gram77_leftRows.map Grid.ofRows
private theorem box11663_5_gram77_left_eq : splitChild? row11663Orientation.signs box11663_5_gram77_run0 0 0 3 11 (89116408366095) false = box11663_5_gram77_left := by decide +kernel

private def box11663_5_gram77_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_5_gram77_run0 0 0 3 11 (89116408366095) true).map Grid.toRows)
private def box11663_5_gram77_right : Option (Grid 12) := box11663_5_gram77_rightRows.map Grid.ofRows
private theorem box11663_5_gram77_right_eq : splitChild? row11663Orientation.signs box11663_5_gram77_run0 0 0 3 11 (89116408366095) true = box11663_5_gram77_right := by decide +kernel

private def box11663_5_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_5_gram77_left.bind (run row11663Orientation.signs 15 0x603232b0b26332b0b26332b0b26332b082b690b676b360b3b26332b0b230))).map Grid.toRows)
private def box11663_5_gram78_run0 : Option (Grid 12) := box11663_5_gram78_run0Rows.map Grid.ofRows
private theorem box11663_5_gram78_run0_eq : (box11663_5_gram77_left.bind (run row11663Orientation.signs 15 0x603232b0b26332b0b26332b0b26332b082b690b676b360b3b26332b0b230)) = box11663_5_gram78_run0 := by decide +kernel

private theorem box11663_5_gram78_run : box11663_5_gram77_left.bind (run row11663Orientation.signs 15 0x603232b0b26332b0b26332b0b26332b082b690b676b360b3b26332b0b230) = box11663_5_gram78_run0 :=
  box11663_5_gram78_run0_eq

private def box11663_5_gram78_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_5_gram78_run0 0 0 8 11 (-89116408366095) false).map Grid.toRows)
private def box11663_5_gram78_left : Option (Grid 12) := box11663_5_gram78_leftRows.map Grid.ofRows
private theorem box11663_5_gram78_left_eq : splitChild? row11663Orientation.signs box11663_5_gram78_run0 0 0 8 11 (-89116408366095) false = box11663_5_gram78_left := by decide +kernel

private def box11663_5_gram78_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_5_gram78_run0 0 0 8 11 (-89116408366095) true).map Grid.toRows)
private def box11663_5_gram78_right : Option (Grid 12) := box11663_5_gram78_rightRows.map Grid.ofRows
private theorem box11663_5_gram78_right_eq : splitChild? row11663Orientation.signs box11663_5_gram78_run0 0 0 8 11 (-89116408366095) true = box11663_5_gram78_right := by decide +kernel

private def box11663_5_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_5_gram78_left.bind (run row11663Orientation.signs 30 0x904393814381908140818431803181b990b8b19891b6613232b0b1308130b198619880b6b086918393808130613096b890b860b880b681b3b2632130))).map Grid.toRows)
private def box11663_5_gram79_run0 : Option (Grid 12) := box11663_5_gram79_run0Rows.map Grid.ofRows
private theorem box11663_5_gram79_run0_eq : (box11663_5_gram78_left.bind (run row11663Orientation.signs 30 0x904393814381908140818431803181b990b8b19891b6613232b0b1308130b198619880b6b086918393808130613096b890b860b880b681b3b2632130)) = box11663_5_gram79_run0 := by decide +kernel

private theorem box11663_5_gram79_run : box11663_5_gram78_left.bind (run row11663Orientation.signs 30 0x904393814381908140818431803181b990b8b19891b6613232b0b1308130b198619880b6b086918393808130613096b890b860b880b681b3b2632130) = box11663_5_gram79_run0 :=
  box11663_5_gram79_run0_eq

def box11663_5_gram79 : Tree 12 := .close 30 0x904393814381908140818431803181b990b8b19891b6613232b0b1308130b198619880b6b086918393808130613096b890b860b880b681b3b2632130
private theorem box11663_5_gram79_checked : box11663_5_gram79.checkToFrom row11663Orientation.signs (fun _ => false) box11663_5_gram78_left = true :=
  Tree.checkToFrom_close_eq box11663_5_gram79_run (by decide +kernel)

private def box11663_5_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_5_gram78_right.bind (run row11663Orientation.signs 19 0x92319132213092b6b263917232b097b693b692b6928676b382b3b263726396b893b863b82130))).map Grid.toRows)
private def box11663_5_gram80_run0 : Option (Grid 12) := box11663_5_gram80_run0Rows.map Grid.ofRows
private theorem box11663_5_gram80_run0_eq : (box11663_5_gram78_right.bind (run row11663Orientation.signs 19 0x92319132213092b6b263917232b097b693b692b6928676b382b3b263726396b893b863b82130)) = box11663_5_gram80_run0 := by decide +kernel

private theorem box11663_5_gram80_run : box11663_5_gram78_right.bind (run row11663Orientation.signs 19 0x92319132213092b6b263917232b097b693b692b6928676b382b3b263726396b893b863b82130) = box11663_5_gram80_run0 :=
  box11663_5_gram80_run0_eq

private def box11663_5_gram80_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_5_gram80_run0 0 0 0 11 (111967834838816) false).map Grid.toRows)
private def box11663_5_gram80_left : Option (Grid 12) := box11663_5_gram80_leftRows.map Grid.ofRows
private theorem box11663_5_gram80_left_eq : splitChild? row11663Orientation.signs box11663_5_gram80_run0 0 0 0 11 (111967834838816) false = box11663_5_gram80_left := by decide +kernel

private def box11663_5_gram80_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_5_gram80_run0 0 0 0 11 (111967834838816) true).map Grid.toRows)
private def box11663_5_gram80_right : Option (Grid 12) := box11663_5_gram80_rightRows.map Grid.ofRows
private theorem box11663_5_gram80_right_eq : splitChild? row11663Orientation.signs box11663_5_gram80_run0 0 0 0 11 (111967834838816) true = box11663_5_gram80_right := by decide +kernel

private def box11663_5_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_5_gram80_left.bind (run row11663Orientation.signs 12 0x21b992b3b263913292319321213021b9928682b032b0b130))).map Grid.toRows)
private def box11663_5_gram81_run0 : Option (Grid 12) := box11663_5_gram81_run0Rows.map Grid.ofRows
private theorem box11663_5_gram81_run0_eq : (box11663_5_gram80_left.bind (run row11663Orientation.signs 12 0x21b992b3b263913292319321213021b9928682b032b0b130)) = box11663_5_gram81_run0 := by decide +kernel

private theorem box11663_5_gram81_run : box11663_5_gram80_left.bind (run row11663Orientation.signs 12 0x21b992b3b263913292319321213021b9928682b032b0b130) = box11663_5_gram81_run0 :=
  box11663_5_gram81_run0_eq

def box11663_5_gram81 : Tree 12 := .close 12 0x21b992b3b263913292319321213021b9928682b032b0b130
private theorem box11663_5_gram81_checked : box11663_5_gram81.checkToFrom row11663Orientation.signs (fun _ => false) box11663_5_gram80_left = true :=
  Tree.checkToFrom_close_eq box11663_5_gram81_run (by decide +kernel)

private def box11663_5_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_5_gram80_right.bind (run row11663Orientation.signs 17 0xb093908393b290b2b39292319321213021b992b6b28682b3b26393b232b0b230b130))).map Grid.toRows)
private def box11663_5_gram82_run0 : Option (Grid 12) := box11663_5_gram82_run0Rows.map Grid.ofRows
private theorem box11663_5_gram82_run0_eq : (box11663_5_gram80_right.bind (run row11663Orientation.signs 17 0xb093908393b290b2b39292319321213021b992b6b28682b3b26393b232b0b230b130)) = box11663_5_gram82_run0 := by decide +kernel

private theorem box11663_5_gram82_run : box11663_5_gram80_right.bind (run row11663Orientation.signs 17 0xb093908393b290b2b39292319321213021b992b6b28682b3b26393b232b0b230b130) = box11663_5_gram82_run0 :=
  box11663_5_gram82_run0_eq

def box11663_5_gram82 : Tree 12 := .close 17 0xb093908393b290b2b39292319321213021b992b6b28682b3b26393b232b0b230b130
private theorem box11663_5_gram82_checked : box11663_5_gram82.checkToFrom row11663Orientation.signs (fun _ => false) box11663_5_gram80_right = true :=
  Tree.checkToFrom_close_eq box11663_5_gram82_run (by decide +kernel)

def box11663_5_gram80 : Tree 12 := .split 19 0x92319132213092b6b263917232b097b693b692b6928676b382b3b263726396b893b863b82130 0 11 (111967834838816) box11663_5_gram81 box11663_5_gram82
private theorem box11663_5_gram80_checked : box11663_5_gram80.checkToFrom row11663Orientation.signs (fun _ => false) box11663_5_gram78_right = true :=
  Tree.checkToFrom_split_eq box11663_5_gram80_run box11663_5_gram80_left_eq box11663_5_gram80_right_eq box11663_5_gram81_checked box11663_5_gram82_checked

def box11663_5_gram78 : Tree 12 := .split 15 0x603232b0b26332b0b26332b0b26332b082b690b676b360b3b26332b0b230 8 11 (-89116408366095) box11663_5_gram79 box11663_5_gram80
private theorem box11663_5_gram78_checked : box11663_5_gram78.checkToFrom row11663Orientation.signs (fun _ => false) box11663_5_gram77_left = true :=
  Tree.checkToFrom_split_eq box11663_5_gram78_run box11663_5_gram78_left_eq box11663_5_gram78_right_eq box11663_5_gram79_checked box11663_5_gram80_checked

private def box11663_5_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_5_gram77_right.bind (run row11663Orientation.signs 4 0x82b690b6b263b130))).map Grid.toRows)
private def box11663_5_gram83_run0 : Option (Grid 12) := box11663_5_gram83_run0Rows.map Grid.ofRows
private theorem box11663_5_gram83_run0_eq : (box11663_5_gram77_right.bind (run row11663Orientation.signs 4 0x82b690b6b263b130)) = box11663_5_gram83_run0 := by decide +kernel

private theorem box11663_5_gram83_run : box11663_5_gram77_right.bind (run row11663Orientation.signs 4 0x82b690b6b263b130) = box11663_5_gram83_run0 :=
  box11663_5_gram83_run0_eq

private def box11663_5_gram83_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_5_gram83_run0 0 0 8 11 (-89116408366095) false).map Grid.toRows)
private def box11663_5_gram83_left : Option (Grid 12) := box11663_5_gram83_leftRows.map Grid.ofRows
private theorem box11663_5_gram83_left_eq : splitChild? row11663Orientation.signs box11663_5_gram83_run0 0 0 8 11 (-89116408366095) false = box11663_5_gram83_left := by decide +kernel

private def box11663_5_gram83_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_5_gram83_run0 0 0 8 11 (-89116408366095) true).map Grid.toRows)
private def box11663_5_gram83_right : Option (Grid 12) := box11663_5_gram83_rightRows.map Grid.ofRows
private theorem box11663_5_gram83_right_eq : splitChild? row11663Orientation.signs box11663_5_gram83_run0 0 0 8 11 (-89116408366095) true = box11663_5_gram83_right := by decide +kernel

private def box11663_5_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_5_gram83_left.bind (run row11663Orientation.signs 32 0x60b9b09890b680b69041403143106098409343919031403193219380213091b890b892b680b6b28660324391903182b032b09380b2809130813090b880b6b2869083603282b032b09380b26096b893b890b860b882b680b681b3))).map Grid.toRows)
private def box11663_5_gram84_run0 : Option (Grid 12) := box11663_5_gram84_run0Rows.map Grid.ofRows
private theorem box11663_5_gram84_run0_eq : (box11663_5_gram83_left.bind (run row11663Orientation.signs 32 0x60b9b09890b680b69041403143106098409343919031403193219380213091b890b892b680b6b28660324391903182b032b09380b2809130813090b880b6b2869083603282b032b09380b26096b893b890b860b882b680b681b3)) = box11663_5_gram84_run0 := by decide +kernel

private def box11663_5_gram84_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_5_gram84_run0.bind (run row11663Orientation.signs 13 0x60b9b09890b680b6904140314310609840934391903140319321))).map Grid.toRows)
private def box11663_5_gram84_run32 : Option (Grid 12) := box11663_5_gram84_run32Rows.map Grid.ofRows
private theorem box11663_5_gram84_run32_eq : (box11663_5_gram84_run0.bind (run row11663Orientation.signs 13 0x60b9b09890b680b6904140314310609840934391903140319321)) = box11663_5_gram84_run32 := by decide +kernel

private theorem box11663_5_gram84_run : box11663_5_gram83_left.bind (run row11663Orientation.signs 45 0x60b9b09890b680b69041403143106098409343919031403193219380213091b890b892b680b6b28660324391903182b032b09380b2809130813090b880b6b2869083603282b032b09380b26096b893b890b860b882b680b681b3) = box11663_5_gram84_run32 :=
  run_from_eq row11663Orientation.signs 32 13 0x60b9b09890b680b69041403143106098409343919031403193219380213091b890b892b680b6b28660324391903182b032b09380b2809130813090b880b6b2869083603282b032b09380b26096b893b890b860b882b680b681b3 box11663_5_gram84_run0_eq (box11663_5_gram84_run32_eq)

def box11663_5_gram84 : Tree 12 := .close 45 0x60b9b09890b680b69041403143106098409343919031403193219380213091b890b892b680b6b28660324391903182b032b09380b2809130813090b880b6b2869083603282b032b09380b26096b893b890b860b882b680b681b3
private theorem box11663_5_gram84_checked : box11663_5_gram84.checkToFrom row11663Orientation.signs (fun _ => false) box11663_5_gram83_left = true :=
  Tree.checkToFrom_close_eq box11663_5_gram84_run (by decide +kernel)

private def box11663_5_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_5_gram83_right.bind (run row11663Orientation.signs 18 0xb28682b0b28682b0b28682b0b28682b0b28682b0b28682b0b260613096b8a3b893b860b8))).map Grid.toRows)
private def box11663_5_gram85_run0 : Option (Grid 12) := box11663_5_gram85_run0Rows.map Grid.ofRows
private theorem box11663_5_gram85_run0_eq : (box11663_5_gram83_right.bind (run row11663Orientation.signs 18 0xb28682b0b28682b0b28682b0b28682b0b28682b0b28682b0b260613096b8a3b893b860b8)) = box11663_5_gram85_run0 := by decide +kernel

private theorem box11663_5_gram85_run : box11663_5_gram83_right.bind (run row11663Orientation.signs 18 0xb28682b0b28682b0b28682b0b28682b0b28682b0b28682b0b260613096b8a3b893b860b8) = box11663_5_gram85_run0 :=
  box11663_5_gram85_run0_eq

private def box11663_5_gram85_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_5_gram85_run0 0 0 0 11 (111967834838816) false).map Grid.toRows)
private def box11663_5_gram85_left : Option (Grid 12) := box11663_5_gram85_leftRows.map Grid.ofRows
private theorem box11663_5_gram85_left_eq : splitChild? row11663Orientation.signs box11663_5_gram85_run0 0 0 0 11 (111967834838816) false = box11663_5_gram85_left := by decide +kernel

private def box11663_5_gram85_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_5_gram85_run0 0 0 0 11 (111967834838816) true).map Grid.toRows)
private def box11663_5_gram85_right : Option (Grid 12) := box11663_5_gram85_rightRows.map Grid.ofRows
private theorem box11663_5_gram85_right_eq : splitChild? row11663Orientation.signs box11663_5_gram85_run0 0 0 0 11 (111967834838816) true = box11663_5_gram85_right := by decide +kernel

private def box11663_5_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_5_gram85_left.bind (run row11663Orientation.signs 32 0x605464934093906393b25062504296326532603292b14361b261326140319321632192b091302130431061b921b9619853a790b6b286928642a56493a29342934093643291326132439190419231403175219321402182b032b0938091302130609890b6b286928642a5519472b36493a29342937183603243919031932187b082b072b032b09380213091b890b680b6b28692869132603282b032b09380213090b860b880b6b286928681b370b3603282b032b0b130))).map Grid.toRows)
private def box11663_5_gram86_run0 : Option (Grid 12) := box11663_5_gram86_run0Rows.map Grid.ofRows
private theorem box11663_5_gram86_run0_eq : (box11663_5_gram85_left.bind (run row11663Orientation.signs 32 0x605464934093906393b25062504296326532603292b14361b261326140319321632192b091302130431061b921b9619853a790b6b286928642a56493a29342934093643291326132439190419231403175219321402182b032b0938091302130609890b6b286928642a5519472b36493a29342937183603243919031932187b082b072b032b09380213091b890b680b6b28692869132603282b032b09380213090b860b880b6b286928681b370b3603282b032b0b130)) = box11663_5_gram86_run0 := by decide +kernel

private def box11663_5_gram86_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_5_gram86_run0.bind (run row11663Orientation.signs 32 0x605464934093906393b25062504296326532603292b14361b261326140319321632192b091302130431061b921b9619853a790b6b286928642a56493a29342934093643291326132439190419231403175219321402182b032b0938091302130609890b6b286928642a5519472b36493a29342937183))).map Grid.toRows)
private def box11663_5_gram86_run32 : Option (Grid 12) := box11663_5_gram86_run32Rows.map Grid.ofRows
private theorem box11663_5_gram86_run32_eq : (box11663_5_gram86_run0.bind (run row11663Orientation.signs 32 0x605464934093906393b25062504296326532603292b14361b261326140319321632192b091302130431061b921b9619853a790b6b286928642a56493a29342934093643291326132439190419231403175219321402182b032b0938091302130609890b6b286928642a5519472b36493a29342937183)) = box11663_5_gram86_run32 := by decide +kernel

private def box11663_5_gram86_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_5_gram86_run32.bind (run row11663Orientation.signs 27 0x605464934093906393b25062504296326532603292b14361b261326140319321632192b091302130431061b921b9619853a790b6b286))).map Grid.toRows)
private def box11663_5_gram86_run64 : Option (Grid 12) := box11663_5_gram86_run64Rows.map Grid.ofRows
private theorem box11663_5_gram86_run64_eq : (box11663_5_gram86_run32.bind (run row11663Orientation.signs 27 0x605464934093906393b25062504296326532603292b14361b261326140319321632192b091302130431061b921b9619853a790b6b286)) = box11663_5_gram86_run64 := by decide +kernel

private theorem box11663_5_gram86_run : box11663_5_gram85_left.bind (run row11663Orientation.signs 91 0x605464934093906393b25062504296326532603292b14361b261326140319321632192b091302130431061b921b9619853a790b6b286928642a56493a29342934093643291326132439190419231403175219321402182b032b0938091302130609890b6b286928642a5519472b36493a29342937183603243919031932187b082b072b032b09380213091b890b680b6b28692869132603282b032b09380213090b860b880b6b286928681b370b3603282b032b0b130) = box11663_5_gram86_run64 :=
  run_from_eq row11663Orientation.signs 32 59 0x605464934093906393b25062504296326532603292b14361b261326140319321632192b091302130431061b921b9619853a790b6b286928642a56493a29342934093643291326132439190419231403175219321402182b032b0938091302130609890b6b286928642a5519472b36493a29342937183603243919031932187b082b072b032b09380213091b890b680b6b28692869132603282b032b09380213090b860b880b6b286928681b370b3603282b032b0b130 box11663_5_gram86_run0_eq (run_from_eq row11663Orientation.signs 32 27 0x605464934093906393b25062504296326532603292b14361b261326140319321632192b091302130431061b921b9619853a790b6b286928642a56493a29342934093643291326132439190419231403175219321402182b032b0938091302130609890b6b286928642a5519472b36493a29342937183 box11663_5_gram86_run32_eq (box11663_5_gram86_run64_eq))

def box11663_5_gram86 : Tree 12 := .close 91 0x605464934093906393b25062504296326532603292b14361b261326140319321632192b091302130431061b921b9619853a790b6b286928642a56493a29342934093643291326132439190419231403175219321402182b032b0938091302130609890b6b286928642a5519472b36493a29342937183603243919031932187b082b072b032b09380213091b890b680b6b28692869132603282b032b09380213090b860b880b6b286928681b370b3603282b032b0b130
private theorem box11663_5_gram86_checked : box11663_5_gram86.checkToFrom row11663Orientation.signs (fun _ => false) box11663_5_gram85_left = true :=
  Tree.checkToFrom_close_eq box11663_5_gram86_run (by decide +kernel)

private def box11663_5_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_5_gram85_right.bind (run row11663Orientation.signs 32 0x643242a5a2546493a2934293a490938063204310609890b64093a092643290419231403193804310421060984093439190414031932140219380213091b8429390834391932132b093808130213091b890b680b6b2869286a273a0739132603282b072b032b081302130a0b890b860b880b6b286928681b370b3603282b032b0b130))).map Grid.toRows)
private def box11663_5_gram87_run0 : Option (Grid 12) := box11663_5_gram87_run0Rows.map Grid.ofRows
private theorem box11663_5_gram87_run0_eq : (box11663_5_gram85_right.bind (run row11663Orientation.signs 32 0x643242a5a2546493a2934293a490938063204310609890b64093a092643290419231403193804310421060984093439190414031932140219380213091b8429390834391932132b093808130213091b890b680b6b2869286a273a0739132603282b072b032b081302130a0b890b860b880b6b286928681b370b3603282b032b0b130)) = box11663_5_gram87_run0 := by decide +kernel

private def box11663_5_gram87_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_5_gram87_run0.bind (run row11663Orientation.signs 32 0x643242a5a2546493a2934293a490938063204310609890b64093a092643290419231403193804310421060984093439190414031932140219380213091b842939083))).map Grid.toRows)
private def box11663_5_gram87_run32 : Option (Grid 12) := box11663_5_gram87_run32Rows.map Grid.ofRows
private theorem box11663_5_gram87_run32_eq : (box11663_5_gram87_run0.bind (run row11663Orientation.signs 32 0x643242a5a2546493a2934293a490938063204310609890b64093a092643290419231403193804310421060984093439190414031932140219380213091b842939083)) = box11663_5_gram87_run32 := by decide +kernel

private def box11663_5_gram87_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_5_gram87_run32.bind (run row11663Orientation.signs 1 0x6432))).map Grid.toRows)
private def box11663_5_gram87_run64 : Option (Grid 12) := box11663_5_gram87_run64Rows.map Grid.ofRows
private theorem box11663_5_gram87_run64_eq : (box11663_5_gram87_run32.bind (run row11663Orientation.signs 1 0x6432)) = box11663_5_gram87_run64 := by decide +kernel

private theorem box11663_5_gram87_run : box11663_5_gram85_right.bind (run row11663Orientation.signs 65 0x643242a5a2546493a2934293a490938063204310609890b64093a092643290419231403193804310421060984093439190414031932140219380213091b8429390834391932132b093808130213091b890b680b6b2869286a273a0739132603282b072b032b081302130a0b890b860b880b6b286928681b370b3603282b032b0b130) = box11663_5_gram87_run64 :=
  run_from_eq row11663Orientation.signs 32 33 0x643242a5a2546493a2934293a490938063204310609890b64093a092643290419231403193804310421060984093439190414031932140219380213091b8429390834391932132b093808130213091b890b680b6b2869286a273a0739132603282b072b032b081302130a0b890b860b880b6b286928681b370b3603282b032b0b130 box11663_5_gram87_run0_eq (run_from_eq row11663Orientation.signs 32 1 0x643242a5a2546493a2934293a490938063204310609890b64093a092643290419231403193804310421060984093439190414031932140219380213091b842939083 box11663_5_gram87_run32_eq (box11663_5_gram87_run64_eq))

def box11663_5_gram87 : Tree 12 := .close 65 0x643242a5a2546493a2934293a490938063204310609890b64093a092643290419231403193804310421060984093439190414031932140219380213091b8429390834391932132b093808130213091b890b680b6b2869286a273a0739132603282b072b032b081302130a0b890b860b880b6b286928681b370b3603282b032b0b130
private theorem box11663_5_gram87_checked : box11663_5_gram87.checkToFrom row11663Orientation.signs (fun _ => false) box11663_5_gram85_right = true :=
  Tree.checkToFrom_close_eq box11663_5_gram87_run (by decide +kernel)

def box11663_5_gram85 : Tree 12 := .split 18 0xb28682b0b28682b0b28682b0b28682b0b28682b0b28682b0b260613096b8a3b893b860b8 0 11 (111967834838816) box11663_5_gram86 box11663_5_gram87
private theorem box11663_5_gram85_checked : box11663_5_gram85.checkToFrom row11663Orientation.signs (fun _ => false) box11663_5_gram83_right = true :=
  Tree.checkToFrom_split_eq box11663_5_gram85_run box11663_5_gram85_left_eq box11663_5_gram85_right_eq box11663_5_gram86_checked box11663_5_gram87_checked

def box11663_5_gram83 : Tree 12 := .split 4 0x82b690b6b263b130 8 11 (-89116408366095) box11663_5_gram84 box11663_5_gram85
private theorem box11663_5_gram83_checked : box11663_5_gram83.checkToFrom row11663Orientation.signs (fun _ => false) box11663_5_gram77_right = true :=
  Tree.checkToFrom_split_eq box11663_5_gram83_run box11663_5_gram83_left_eq box11663_5_gram83_right_eq box11663_5_gram84_checked box11663_5_gram85_checked

def box11663_5_gram77 : Tree 12 := .split 2 0x603232b0 3 11 (89116408366095) box11663_5_gram78 box11663_5_gram83
private theorem box11663_5_gram77_checked : box11663_5_gram77.checkToFrom row11663Orientation.signs (fun _ => false) box11663_5_gram69_right = true :=
  Tree.checkToFrom_split_eq box11663_5_gram77_run box11663_5_gram77_left_eq box11663_5_gram77_right_eq box11663_5_gram78_checked box11663_5_gram83_checked

def box11663_5_gram69 : Tree 12 := .split 2 0x96b882b6 0 11 (93160502090557) box11663_5_gram70 box11663_5_gram77
private theorem box11663_5_gram69_checked : box11663_5_gram69.checkToFrom row11663Orientation.signs (fun _ => false) box11663_5_gram68_left = true :=
  Tree.checkToFrom_split_eq box11663_5_gram69_run box11663_5_gram69_left_eq box11663_5_gram69_right_eq box11663_5_gram70_checked box11663_5_gram77_checked

private def box11663_5_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_5_gram68_right.bind (run row11663Orientation.signs 32 0x96b893b8b098609890b69263603292319031326091302130609890b6b896603290313260913096b893b86398609890b6b896603290313260913096b893b890b86398609890319130b896918396b893b890b893b663b892b6b89681b396b8b89696b8b89696b8b89696b890b6b89696b8))).map Grid.toRows)
private def box11663_5_gram88_run0 : Option (Grid 12) := box11663_5_gram88_run0Rows.map Grid.ofRows
private theorem box11663_5_gram88_run0_eq : (box11663_5_gram68_right.bind (run row11663Orientation.signs 32 0x96b893b8b098609890b69263603292319031326091302130609890b6b896603290313260913096b893b86398609890b6b896603290313260913096b893b890b86398609890319130b896918396b893b890b893b663b892b6b89681b396b8b89696b8b89696b8b89696b890b6b89696b8)) = box11663_5_gram88_run0 := by decide +kernel

private def box11663_5_gram88_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_5_gram88_run0.bind (run row11663Orientation.signs 24 0x96b893b8b098609890b69263603292319031326091302130609890b6b896603290313260913096b893b86398609890b6))).map Grid.toRows)
private def box11663_5_gram88_run32 : Option (Grid 12) := box11663_5_gram88_run32Rows.map Grid.ofRows
private theorem box11663_5_gram88_run32_eq : (box11663_5_gram88_run0.bind (run row11663Orientation.signs 24 0x96b893b8b098609890b69263603292319031326091302130609890b6b896603290313260913096b893b86398609890b6)) = box11663_5_gram88_run32 := by decide +kernel

private theorem box11663_5_gram88_run : box11663_5_gram68_right.bind (run row11663Orientation.signs 56 0x96b893b8b098609890b69263603292319031326091302130609890b6b896603290313260913096b893b86398609890b6b896603290313260913096b893b890b86398609890319130b896918396b893b890b893b663b892b6b89681b396b8b89696b8b89696b8b89696b890b6b89696b8) = box11663_5_gram88_run32 :=
  run_from_eq row11663Orientation.signs 32 24 0x96b893b8b098609890b69263603292319031326091302130609890b6b896603290313260913096b893b86398609890b6b896603290313260913096b893b890b86398609890319130b896918396b893b890b893b663b892b6b89681b396b8b89696b8b89696b8b89696b890b6b89696b8 box11663_5_gram88_run0_eq (box11663_5_gram88_run32_eq)

private def box11663_5_gram88_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_5_gram88_run32 0 0 0 11 (96205528756906) false).map Grid.toRows)
private def box11663_5_gram88_left : Option (Grid 12) := box11663_5_gram88_leftRows.map Grid.ofRows
private theorem box11663_5_gram88_left_eq : splitChild? row11663Orientation.signs box11663_5_gram88_run32 0 0 0 11 (96205528756906) false = box11663_5_gram88_left := by decide +kernel

private def box11663_5_gram88_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_5_gram88_run32 0 0 0 11 (96205528756906) true).map Grid.toRows)
private def box11663_5_gram88_right : Option (Grid 12) := box11663_5_gram88_rightRows.map Grid.ofRows
private theorem box11663_5_gram88_right_eq : splitChild? row11663Orientation.signs box11663_5_gram88_run32 0 0 0 11 (96205528756906) true = box11663_5_gram88_right := by decide +kernel

private def box11663_5_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_5_gram88_left.bind (run row11663Orientation.signs 9 0x931090b6b0966032903132b0b290b2609130))).map Grid.toRows)
private def box11663_5_gram89_run0 : Option (Grid 12) := box11663_5_gram89_run0Rows.map Grid.ofRows
private theorem box11663_5_gram89_run0_eq : (box11663_5_gram88_left.bind (run row11663Orientation.signs 9 0x931090b6b0966032903132b0b290b2609130)) = box11663_5_gram89_run0 := by decide +kernel

private theorem box11663_5_gram89_run : box11663_5_gram88_left.bind (run row11663Orientation.signs 9 0x931090b6b0966032903132b0b290b2609130) = box11663_5_gram89_run0 :=
  box11663_5_gram89_run0_eq

def box11663_5_gram89 : Tree 12 := .close 9 0x931090b6b0966032903132b0b290b2609130
private theorem box11663_5_gram89_checked : box11663_5_gram89.checkToFrom row11663Orientation.signs (fun _ => false) box11663_5_gram88_left = true :=
  Tree.checkToFrom_close_eq box11663_5_gram89_run (by decide +kernel)

private def box11663_5_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_5_gram88_right.bind (run row11663Orientation.signs 15 0x9321213092b6b2963296926393629231932132b02130b263926332b0b260))).map Grid.toRows)
private def box11663_5_gram90_run0 : Option (Grid 12) := box11663_5_gram90_run0Rows.map Grid.ofRows
private theorem box11663_5_gram90_run0_eq : (box11663_5_gram88_right.bind (run row11663Orientation.signs 15 0x9321213092b6b2963296926393629231932132b02130b263926332b0b260)) = box11663_5_gram90_run0 := by decide +kernel

private theorem box11663_5_gram90_run : box11663_5_gram88_right.bind (run row11663Orientation.signs 15 0x9321213092b6b2963296926393629231932132b02130b263926332b0b260) = box11663_5_gram90_run0 :=
  box11663_5_gram90_run0_eq

def box11663_5_gram90 : Tree 12 := .close 15 0x9321213092b6b2963296926393629231932132b02130b263926332b0b260
private theorem box11663_5_gram90_checked : box11663_5_gram90.checkToFrom row11663Orientation.signs (fun _ => false) box11663_5_gram88_right = true :=
  Tree.checkToFrom_close_eq box11663_5_gram90_run (by decide +kernel)

def box11663_5_gram88 : Tree 12 := .split 56 0x96b893b8b098609890b69263603292319031326091302130609890b6b896603290313260913096b893b86398609890b6b896603290313260913096b893b890b86398609890319130b896918396b893b890b893b663b892b6b89681b396b8b89696b8b89696b8b89696b890b6b89696b8 0 11 (96205528756906) box11663_5_gram89 box11663_5_gram90
private theorem box11663_5_gram88_checked : box11663_5_gram88.checkToFrom row11663Orientation.signs (fun _ => false) box11663_5_gram68_right = true :=
  Tree.checkToFrom_split_eq box11663_5_gram88_run box11663_5_gram88_left_eq box11663_5_gram88_right_eq box11663_5_gram89_checked box11663_5_gram90_checked

def box11663_5_gram68 : Tree 12 := .split 2 0xb263b130 8 11 (-65738790323292) box11663_5_gram69 box11663_5_gram88
theorem box11663_5_gram68_checked : box11663_5_gram68.checkToFrom row11663Orientation.signs (fun _ => false) box11663_5_gram54_right = true :=
  Tree.checkToFrom_split_eq box11663_5_gram68_run box11663_5_gram68_left_eq box11663_5_gram68_right_eq box11663_5_gram69_checked box11663_5_gram88_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
