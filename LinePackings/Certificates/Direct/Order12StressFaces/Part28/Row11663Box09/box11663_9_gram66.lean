module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11663Box09.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11663Box09.Bounds

/-! # Gram checks for row 11663 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box11663_9_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_9_gram65_left.bind (run row11663Orientation.signs 1 0x90b6))).map Grid.toRows)
private def box11663_9_gram66_run0 : Option (Grid 12) := box11663_9_gram66_run0Rows.map Grid.ofRows
private theorem box11663_9_gram66_run0_eq : (box11663_9_gram65_left.bind (run row11663Orientation.signs 1 0x90b6)) = box11663_9_gram66_run0 := by decide +kernel

private theorem box11663_9_gram66_run : box11663_9_gram65_left.bind (run row11663Orientation.signs 1 0x90b6) = box11663_9_gram66_run0 :=
  box11663_9_gram66_run0_eq

private def box11663_9_gram66_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_9_gram66_run0 0 0 3 11 (92379220116636) false).map Grid.toRows)
private def box11663_9_gram66_left : Option (Grid 12) := box11663_9_gram66_leftRows.map Grid.ofRows
private theorem box11663_9_gram66_left_eq : splitChild? row11663Orientation.signs box11663_9_gram66_run0 0 0 3 11 (92379220116636) false = box11663_9_gram66_left := by decide +kernel

private def box11663_9_gram66_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_9_gram66_run0 0 0 3 11 (92379220116636) true).map Grid.toRows)
private def box11663_9_gram66_right : Option (Grid 12) := box11663_9_gram66_rightRows.map Grid.ofRows
private theorem box11663_9_gram66_right_eq : splitChild? row11663Orientation.signs box11663_9_gram66_run0 0 0 3 11 (92379220116636) true = box11663_9_gram66_right := by decide +kernel

private def box11663_9_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_9_gram66_left.bind (run row11663Orientation.signs 4 0x76b381b370b3b130))).map Grid.toRows)
private def box11663_9_gram67_run0 : Option (Grid 12) := box11663_9_gram67_run0Rows.map Grid.ofRows
private theorem box11663_9_gram67_run0_eq : (box11663_9_gram66_left.bind (run row11663Orientation.signs 4 0x76b381b370b3b130)) = box11663_9_gram67_run0 := by decide +kernel

private theorem box11663_9_gram67_run : box11663_9_gram66_left.bind (run row11663Orientation.signs 4 0x76b381b370b3b130) = box11663_9_gram67_run0 :=
  box11663_9_gram67_run0_eq

private def box11663_9_gram67_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_9_gram67_run0 0 0 8 11 (-91983619744444) false).map Grid.toRows)
private def box11663_9_gram67_left : Option (Grid 12) := box11663_9_gram67_leftRows.map Grid.ofRows
private theorem box11663_9_gram67_left_eq : splitChild? row11663Orientation.signs box11663_9_gram67_run0 0 0 8 11 (-91983619744444) false = box11663_9_gram67_left := by decide +kernel

private def box11663_9_gram67_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_9_gram67_run0 0 0 8 11 (-91983619744444) true).map Grid.toRows)
private def box11663_9_gram67_right : Option (Grid 12) := box11663_9_gram67_rightRows.map Grid.ofRows
private theorem box11663_9_gram67_right_eq : splitChild? row11663Orientation.signs box11663_9_gram67_run0 0 0 8 11 (-91983619744444) true = box11663_9_gram67_right := by decide +kernel

private def box11663_9_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_9_gram67_left.bind (run row11663Orientation.signs 25 0x90434091938143819081408184319031803181b991b891b6617090b860b8b19861989183708380736032938090b887b381b3))).map Grid.toRows)
private def box11663_9_gram68_run0 : Option (Grid 12) := box11663_9_gram68_run0Rows.map Grid.ofRows
private theorem box11663_9_gram68_run0_eq : (box11663_9_gram67_left.bind (run row11663Orientation.signs 25 0x90434091938143819081408184319031803181b991b891b6617090b860b8b19861989183708380736032938090b887b381b3)) = box11663_9_gram68_run0 := by decide +kernel

private theorem box11663_9_gram68_run : box11663_9_gram67_left.bind (run row11663Orientation.signs 25 0x90434091938143819081408184319031803181b991b891b6617090b860b8b19861989183708380736032938090b887b381b3) = box11663_9_gram68_run0 :=
  box11663_9_gram68_run0_eq

def box11663_9_gram68 : Tree 12 := .close 25 0x90434091938143819081408184319031803181b991b891b6617090b860b8b19861989183708380736032938090b887b381b3
private theorem box11663_9_gram68_checked : box11663_9_gram68.checkToFrom row11663Orientation.signs (fun _ => false) box11663_9_gram67_left = true :=
  Tree.checkToFrom_close_eq box11663_9_gram68_run (by decide +kernel)

private def box11663_9_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_9_gram67_right.bind (run row11663Orientation.signs 5 0x6198918393b696b863b8))).map Grid.toRows)
private def box11663_9_gram69_run0 : Option (Grid 12) := box11663_9_gram69_run0Rows.map Grid.ofRows
private theorem box11663_9_gram69_run0_eq : (box11663_9_gram67_right.bind (run row11663Orientation.signs 5 0x6198918393b696b863b8)) = box11663_9_gram69_run0 := by decide +kernel

private theorem box11663_9_gram69_run : box11663_9_gram67_right.bind (run row11663Orientation.signs 5 0x6198918393b696b863b8) = box11663_9_gram69_run0 :=
  box11663_9_gram69_run0_eq

private def box11663_9_gram69_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_9_gram69_run0 0 0 0 11 (81108830984913) false).map Grid.toRows)
private def box11663_9_gram69_left : Option (Grid 12) := box11663_9_gram69_leftRows.map Grid.ofRows
private theorem box11663_9_gram69_left_eq : splitChild? row11663Orientation.signs box11663_9_gram69_run0 0 0 0 11 (81108830984913) false = box11663_9_gram69_left := by decide +kernel

private def box11663_9_gram69_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_9_gram69_run0 0 0 0 11 (81108830984913) true).map Grid.toRows)
private def box11663_9_gram69_right : Option (Grid 12) := box11663_9_gram69_rightRows.map Grid.ofRows
private theorem box11663_9_gram69_right_eq : splitChild? row11663Orientation.signs box11663_9_gram69_run0 0 0 0 11 (81108830984913) true = box11663_9_gram69_right := by decide +kernel

private def box11663_9_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_9_gram69_left.bind (run row11663Orientation.signs 10 0x61b9b19891b681b961b9619891b681b361b3b130))).map Grid.toRows)
private def box11663_9_gram70_run0 : Option (Grid 12) := box11663_9_gram70_run0Rows.map Grid.ofRows
private theorem box11663_9_gram70_run0_eq : (box11663_9_gram69_left.bind (run row11663Orientation.signs 10 0x61b9b19891b681b961b9619891b681b361b3b130)) = box11663_9_gram70_run0 := by decide +kernel

private theorem box11663_9_gram70_run : box11663_9_gram69_left.bind (run row11663Orientation.signs 10 0x61b9b19891b681b961b9619891b681b361b3b130) = box11663_9_gram70_run0 :=
  box11663_9_gram70_run0_eq

def box11663_9_gram70 : Tree 12 := .close 10 0x61b9b19891b681b961b9619891b681b361b3b130
private theorem box11663_9_gram70_checked : box11663_9_gram70.checkToFrom row11663Orientation.signs (fun _ => false) box11663_9_gram69_left = true :=
  Tree.checkToFrom_close_eq box11663_9_gram70_run (by decide +kernel)

private def box11663_9_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_9_gram69_right.bind (run row11663Orientation.signs 12 0x81b991b891b681b9619891b681b9619891b681b361b3b130))).map Grid.toRows)
private def box11663_9_gram71_run0 : Option (Grid 12) := box11663_9_gram71_run0Rows.map Grid.ofRows
private theorem box11663_9_gram71_run0_eq : (box11663_9_gram69_right.bind (run row11663Orientation.signs 12 0x81b991b891b681b9619891b681b9619891b681b361b3b130)) = box11663_9_gram71_run0 := by decide +kernel

private theorem box11663_9_gram71_run : box11663_9_gram69_right.bind (run row11663Orientation.signs 12 0x81b991b891b681b9619891b681b9619891b681b361b3b130) = box11663_9_gram71_run0 :=
  box11663_9_gram71_run0_eq

def box11663_9_gram71 : Tree 12 := .close 12 0x81b991b891b681b9619891b681b9619891b681b361b3b130
private theorem box11663_9_gram71_checked : box11663_9_gram71.checkToFrom row11663Orientation.signs (fun _ => false) box11663_9_gram69_right = true :=
  Tree.checkToFrom_close_eq box11663_9_gram71_run (by decide +kernel)

def box11663_9_gram69 : Tree 12 := .split 5 0x6198918393b696b863b8 0 11 (81108830984913) box11663_9_gram70 box11663_9_gram71
private theorem box11663_9_gram69_checked : box11663_9_gram69.checkToFrom row11663Orientation.signs (fun _ => false) box11663_9_gram67_right = true :=
  Tree.checkToFrom_split_eq box11663_9_gram69_run box11663_9_gram69_left_eq box11663_9_gram69_right_eq box11663_9_gram70_checked box11663_9_gram71_checked

def box11663_9_gram67 : Tree 12 := .split 4 0x76b381b370b3b130 8 11 (-91983619744444) box11663_9_gram68 box11663_9_gram69
private theorem box11663_9_gram67_checked : box11663_9_gram67.checkToFrom row11663Orientation.signs (fun _ => false) box11663_9_gram66_left = true :=
  Tree.checkToFrom_split_eq box11663_9_gram67_run box11663_9_gram67_left_eq box11663_9_gram67_right_eq box11663_9_gram68_checked box11663_9_gram69_checked

private def box11663_9_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_9_gram66_right.bind (run row11663Orientation.signs 12 0x619891b6b130619891b381b361b370b360b3b083b263b130))).map Grid.toRows)
private def box11663_9_gram72_run0 : Option (Grid 12) := box11663_9_gram72_run0Rows.map Grid.ofRows
private theorem box11663_9_gram72_run0_eq : (box11663_9_gram66_right.bind (run row11663Orientation.signs 12 0x619891b6b130619891b381b361b370b360b3b083b263b130)) = box11663_9_gram72_run0 := by decide +kernel

private theorem box11663_9_gram72_run : box11663_9_gram66_right.bind (run row11663Orientation.signs 12 0x619891b6b130619891b381b361b370b360b3b083b263b130) = box11663_9_gram72_run0 :=
  box11663_9_gram72_run0_eq

private def box11663_9_gram72_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_9_gram72_run0 0 0 8 11 (-88698427148658) false).map Grid.toRows)
private def box11663_9_gram72_left : Option (Grid 12) := box11663_9_gram72_leftRows.map Grid.ofRows
private theorem box11663_9_gram72_left_eq : splitChild? row11663Orientation.signs box11663_9_gram72_run0 0 0 8 11 (-88698427148658) false = box11663_9_gram72_left := by decide +kernel

private def box11663_9_gram72_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_9_gram72_run0 0 0 8 11 (-88698427148658) true).map Grid.toRows)
private def box11663_9_gram72_right : Option (Grid 12) := box11663_9_gram72_rightRows.map Grid.ofRows
private theorem box11663_9_gram72_right_eq : splitChild? row11663Orientation.signs box11663_9_gram72_run0 0 0 8 11 (-88698427148658) true = box11663_9_gram72_right := by decide +kernel

private def box11663_9_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_9_gram72_left.bind (run row11663Orientation.signs 4 0x81b991b8b19881b3))).map Grid.toRows)
private def box11663_9_gram73_run0 : Option (Grid 12) := box11663_9_gram73_run0Rows.map Grid.ofRows
private theorem box11663_9_gram73_run0_eq : (box11663_9_gram72_left.bind (run row11663Orientation.signs 4 0x81b991b8b19881b3)) = box11663_9_gram73_run0 := by decide +kernel

private theorem box11663_9_gram73_run : box11663_9_gram72_left.bind (run row11663Orientation.signs 4 0x81b991b8b19881b3) = box11663_9_gram73_run0 :=
  box11663_9_gram73_run0_eq

def box11663_9_gram73 : Tree 12 := .close 4 0x81b991b8b19881b3
private theorem box11663_9_gram73_checked : box11663_9_gram73.checkToFrom row11663Orientation.signs (fun _ => false) box11663_9_gram72_left = true :=
  Tree.checkToFrom_close_eq box11663_9_gram73_run (by decide +kernel)

private def box11663_9_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_9_gram72_right.bind (run row11663Orientation.signs 32 0x761061b991b676b3b1637063603232616031632163b02130321061b991b621b6b286b163213061b961986098903182b032b0938091b891b6b286903182b09380b26096b893b890b860b880b3))).map Grid.toRows)
private def box11663_9_gram74_run0 : Option (Grid 12) := box11663_9_gram74_run0Rows.map Grid.ofRows
private theorem box11663_9_gram74_run0_eq : (box11663_9_gram72_right.bind (run row11663Orientation.signs 32 0x761061b991b676b3b1637063603232616031632163b02130321061b991b621b6b286b163213061b961986098903182b032b0938091b891b6b286903182b09380b26096b893b890b860b880b3)) = box11663_9_gram74_run0 := by decide +kernel

private def box11663_9_gram74_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_9_gram74_run0.bind (run row11663Orientation.signs 6 0x761061b991b676b3b1637063))).map Grid.toRows)
private def box11663_9_gram74_run32 : Option (Grid 12) := box11663_9_gram74_run32Rows.map Grid.ofRows
private theorem box11663_9_gram74_run32_eq : (box11663_9_gram74_run0.bind (run row11663Orientation.signs 6 0x761061b991b676b3b1637063)) = box11663_9_gram74_run32 := by decide +kernel

private theorem box11663_9_gram74_run : box11663_9_gram72_right.bind (run row11663Orientation.signs 38 0x761061b991b676b3b1637063603232616031632163b02130321061b991b621b6b286b163213061b961986098903182b032b0938091b891b6b286903182b09380b26096b893b890b860b880b3) = box11663_9_gram74_run32 :=
  run_from_eq row11663Orientation.signs 32 6 0x761061b991b676b3b1637063603232616031632163b02130321061b991b621b6b286b163213061b961986098903182b032b0938091b891b6b286903182b09380b26096b893b890b860b880b3 box11663_9_gram74_run0_eq (box11663_9_gram74_run32_eq)

def box11663_9_gram74 : Tree 12 := .close 38 0x761061b991b676b3b1637063603232616031632163b02130321061b991b621b6b286b163213061b961986098903182b032b0938091b891b6b286903182b09380b26096b893b890b860b880b3
private theorem box11663_9_gram74_checked : box11663_9_gram74.checkToFrom row11663Orientation.signs (fun _ => false) box11663_9_gram72_right = true :=
  Tree.checkToFrom_close_eq box11663_9_gram74_run (by decide +kernel)

def box11663_9_gram72 : Tree 12 := .split 12 0x619891b6b130619891b381b361b370b360b3b083b263b130 8 11 (-88698427148658) box11663_9_gram73 box11663_9_gram74
private theorem box11663_9_gram72_checked : box11663_9_gram72.checkToFrom row11663Orientation.signs (fun _ => false) box11663_9_gram66_right = true :=
  Tree.checkToFrom_split_eq box11663_9_gram72_run box11663_9_gram72_left_eq box11663_9_gram72_right_eq box11663_9_gram73_checked box11663_9_gram74_checked

def box11663_9_gram66 : Tree 12 := .split 1 0x90b6 3 11 (92379220116636) box11663_9_gram67 box11663_9_gram72
theorem box11663_9_gram66_checked : box11663_9_gram66.checkToFrom row11663Orientation.signs (fun _ => false) box11663_9_gram65_left = true :=
  Tree.checkToFrom_split_eq box11663_9_gram66_run box11663_9_gram66_left_eq box11663_9_gram66_right_eq box11663_9_gram67_checked box11663_9_gram72_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
