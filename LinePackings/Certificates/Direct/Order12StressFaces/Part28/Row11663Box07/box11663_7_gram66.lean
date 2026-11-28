module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11663Box07.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11663Box07.Bounds

/-! # Gram checks for row 11663 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box11663_7_gram66_run : box11663_7_gram50_right.bind (run row11663Orientation.signs 0 0x0) = box11663_7_gram50_right :=
  run_from_zero row11663Orientation.signs 0 box11663_7_gram50_right

private def box11663_7_gram66_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_7_gram50_right 0 0 8 11 (-67545793703079) false).map Grid.toRows)
private def box11663_7_gram66_left : Option (Grid 12) := box11663_7_gram66_leftRows.map Grid.ofRows
private theorem box11663_7_gram66_left_eq : splitChild? row11663Orientation.signs box11663_7_gram50_right 0 0 8 11 (-67545793703079) false = box11663_7_gram66_left := by decide +kernel

private def box11663_7_gram66_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_7_gram50_right 0 0 8 11 (-67545793703079) true).map Grid.toRows)
private def box11663_7_gram66_right : Option (Grid 12) := box11663_7_gram66_rightRows.map Grid.ofRows
private theorem box11663_7_gram66_right_eq : splitChild? row11663Orientation.signs box11663_7_gram50_right 0 0 8 11 (-67545793703079) true = box11663_7_gram66_right := by decide +kernel

private def box11663_7_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_7_gram66_left.bind (run row11663Orientation.signs 1 0x96b8))).map Grid.toRows)
private def box11663_7_gram67_run0 : Option (Grid 12) := box11663_7_gram67_run0Rows.map Grid.ofRows
private theorem box11663_7_gram67_run0_eq : (box11663_7_gram66_left.bind (run row11663Orientation.signs 1 0x96b8)) = box11663_7_gram67_run0 := by decide +kernel

private theorem box11663_7_gram67_run : box11663_7_gram66_left.bind (run row11663Orientation.signs 1 0x96b8) = box11663_7_gram67_run0 :=
  box11663_7_gram67_run0_eq

private def box11663_7_gram67_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_7_gram67_run0 0 0 0 11 (96117658226418) false).map Grid.toRows)
private def box11663_7_gram67_left : Option (Grid 12) := box11663_7_gram67_leftRows.map Grid.ofRows
private theorem box11663_7_gram67_left_eq : splitChild? row11663Orientation.signs box11663_7_gram67_run0 0 0 0 11 (96117658226418) false = box11663_7_gram67_left := by decide +kernel

private def box11663_7_gram67_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_7_gram67_run0 0 0 0 11 (96117658226418) true).map Grid.toRows)
private def box11663_7_gram67_right : Option (Grid 12) := box11663_7_gram67_rightRows.map Grid.ofRows
private theorem box11663_7_gram67_right_eq : splitChild? row11663Orientation.signs box11663_7_gram67_run0 0 0 0 11 (96117658226418) true = box11663_7_gram67_right := by decide +kernel

private def box11663_7_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_7_gram67_left.bind (run row11663Orientation.signs 2 0x603290b6))).map Grid.toRows)
private def box11663_7_gram68_run0 : Option (Grid 12) := box11663_7_gram68_run0Rows.map Grid.ofRows
private theorem box11663_7_gram68_run0_eq : (box11663_7_gram67_left.bind (run row11663Orientation.signs 2 0x603290b6)) = box11663_7_gram68_run0 := by decide +kernel

private theorem box11663_7_gram68_run : box11663_7_gram67_left.bind (run row11663Orientation.signs 2 0x603290b6) = box11663_7_gram68_run0 :=
  box11663_7_gram68_run0_eq

private def box11663_7_gram68_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_7_gram68_run0 0 0 3 11 (90745389818228) false).map Grid.toRows)
private def box11663_7_gram68_left : Option (Grid 12) := box11663_7_gram68_leftRows.map Grid.ofRows
private theorem box11663_7_gram68_left_eq : splitChild? row11663Orientation.signs box11663_7_gram68_run0 0 0 3 11 (90745389818228) false = box11663_7_gram68_left := by decide +kernel

private def box11663_7_gram68_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_7_gram68_run0 0 0 3 11 (90745389818228) true).map Grid.toRows)
private def box11663_7_gram68_right : Option (Grid 12) := box11663_7_gram68_rightRows.map Grid.ofRows
private theorem box11663_7_gram68_right_eq : splitChild? row11663Orientation.signs box11663_7_gram68_run0 0 0 3 11 (90745389818228) true = box11663_7_gram68_right := by decide +kernel

private def box11663_7_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_7_gram68_left.bind (run row11663Orientation.signs 4 0x76b381b370b3b130))).map Grid.toRows)
private def box11663_7_gram69_run0 : Option (Grid 12) := box11663_7_gram69_run0Rows.map Grid.ofRows
private theorem box11663_7_gram69_run0_eq : (box11663_7_gram68_left.bind (run row11663Orientation.signs 4 0x76b381b370b3b130)) = box11663_7_gram69_run0 := by decide +kernel

private theorem box11663_7_gram69_run : box11663_7_gram68_left.bind (run row11663Orientation.signs 4 0x76b381b370b3b130) = box11663_7_gram69_run0 :=
  box11663_7_gram69_run0_eq

private def box11663_7_gram69_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_7_gram69_run0 0 0 8 11 (-90745389818229) false).map Grid.toRows)
private def box11663_7_gram69_left : Option (Grid 12) := box11663_7_gram69_leftRows.map Grid.ofRows
private theorem box11663_7_gram69_left_eq : splitChild? row11663Orientation.signs box11663_7_gram69_run0 0 0 8 11 (-90745389818229) false = box11663_7_gram69_left := by decide +kernel

private def box11663_7_gram69_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_7_gram69_run0 0 0 8 11 (-90745389818229) true).map Grid.toRows)
private def box11663_7_gram69_right : Option (Grid 12) := box11663_7_gram69_rightRows.map Grid.ofRows
private theorem box11663_7_gram69_right_eq : splitChild? row11663Orientation.signs box11663_7_gram69_run0 0 0 8 11 (-90745389818229) true = box11663_7_gram69_right := by decide +kernel

private def box11663_7_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_7_gram69_left.bind (run row11663Orientation.signs 17 0x81b991b8b19891b6617060b8b198619891837083603232b0938096b890b887b381b3))).map Grid.toRows)
private def box11663_7_gram70_run0 : Option (Grid 12) := box11663_7_gram70_run0Rows.map Grid.ofRows
private theorem box11663_7_gram70_run0_eq : (box11663_7_gram69_left.bind (run row11663Orientation.signs 17 0x81b991b8b19891b6617060b8b198619891837083603232b0938096b890b887b381b3)) = box11663_7_gram70_run0 := by decide +kernel

private theorem box11663_7_gram70_run : box11663_7_gram69_left.bind (run row11663Orientation.signs 17 0x81b991b8b19891b6617060b8b198619891837083603232b0938096b890b887b381b3) = box11663_7_gram70_run0 :=
  box11663_7_gram70_run0_eq

def box11663_7_gram70 : Tree 12 := .close 17 0x81b991b8b19891b6617060b8b198619891837083603232b0938096b890b887b381b3
private theorem box11663_7_gram70_checked : box11663_7_gram70.checkToFrom row11663Orientation.signs (fun _ => false) box11663_7_gram69_left = true :=
  Tree.checkToFrom_close_eq box11663_7_gram70_run (by decide +kernel)

private def box11663_7_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_7_gram69_right.bind (run row11663Orientation.signs 20 0x32b06170b28682b0b28682b0b28682b0b26332b061989183b26332b09380b26096b863b890b860b8))).map Grid.toRows)
private def box11663_7_gram71_run0 : Option (Grid 12) := box11663_7_gram71_run0Rows.map Grid.ofRows
private theorem box11663_7_gram71_run0_eq : (box11663_7_gram69_right.bind (run row11663Orientation.signs 20 0x32b06170b28682b0b28682b0b28682b0b26332b061989183b26332b09380b26096b863b890b860b8)) = box11663_7_gram71_run0 := by decide +kernel

private theorem box11663_7_gram71_run : box11663_7_gram69_right.bind (run row11663Orientation.signs 20 0x32b06170b28682b0b28682b0b28682b0b26332b061989183b26332b09380b26096b863b890b860b8) = box11663_7_gram71_run0 :=
  box11663_7_gram71_run0_eq

private def box11663_7_gram71_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_7_gram71_run0 0 0 0 11 (77680039531825) false).map Grid.toRows)
private def box11663_7_gram71_left : Option (Grid 12) := box11663_7_gram71_leftRows.map Grid.ofRows
private theorem box11663_7_gram71_left_eq : splitChild? row11663Orientation.signs box11663_7_gram71_run0 0 0 0 11 (77680039531825) false = box11663_7_gram71_left := by decide +kernel

private def box11663_7_gram71_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_7_gram71_run0 0 0 0 11 (77680039531825) true).map Grid.toRows)
private def box11663_7_gram71_right : Option (Grid 12) := box11663_7_gram71_rightRows.map Grid.ofRows
private theorem box11663_7_gram71_right_eq : splitChild? row11663Orientation.signs box11663_7_gram71_run0 0 0 0 11 (77680039531825) true = box11663_7_gram71_right := by decide +kernel

private def box11663_7_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_7_gram71_left.bind (run row11663Orientation.signs 8 0xb19881b681b961b9619891b661b3b130))).map Grid.toRows)
private def box11663_7_gram72_run0 : Option (Grid 12) := box11663_7_gram72_run0Rows.map Grid.ofRows
private theorem box11663_7_gram72_run0_eq : (box11663_7_gram71_left.bind (run row11663Orientation.signs 8 0xb19881b681b961b9619891b661b3b130)) = box11663_7_gram72_run0 := by decide +kernel

private theorem box11663_7_gram72_run : box11663_7_gram71_left.bind (run row11663Orientation.signs 8 0xb19881b681b961b9619891b661b3b130) = box11663_7_gram72_run0 :=
  box11663_7_gram72_run0_eq

def box11663_7_gram72 : Tree 12 := .close 8 0xb19881b681b961b9619891b661b3b130
private theorem box11663_7_gram72_checked : box11663_7_gram72.checkToFrom row11663Orientation.signs (fun _ => false) box11663_7_gram71_left = true :=
  Tree.checkToFrom_close_eq box11663_7_gram72_run (by decide +kernel)

private def box11663_7_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_7_gram71_right.bind (run row11663Orientation.signs 16 0x81b991b891b6613232b0213081b9619891b6b28681b3613282b032b0b1302130))).map Grid.toRows)
private def box11663_7_gram73_run0 : Option (Grid 12) := box11663_7_gram73_run0Rows.map Grid.ofRows
private theorem box11663_7_gram73_run0_eq : (box11663_7_gram71_right.bind (run row11663Orientation.signs 16 0x81b991b891b6613232b0213081b9619891b6b28681b3613282b032b0b1302130)) = box11663_7_gram73_run0 := by decide +kernel

private theorem box11663_7_gram73_run : box11663_7_gram71_right.bind (run row11663Orientation.signs 16 0x81b991b891b6613232b0213081b9619891b6b28681b3613282b032b0b1302130) = box11663_7_gram73_run0 :=
  box11663_7_gram73_run0_eq

def box11663_7_gram73 : Tree 12 := .close 16 0x81b991b891b6613232b0213081b9619891b6b28681b3613282b032b0b1302130
private theorem box11663_7_gram73_checked : box11663_7_gram73.checkToFrom row11663Orientation.signs (fun _ => false) box11663_7_gram71_right = true :=
  Tree.checkToFrom_close_eq box11663_7_gram73_run (by decide +kernel)

def box11663_7_gram71 : Tree 12 := .split 20 0x32b06170b28682b0b28682b0b28682b0b26332b061989183b26332b09380b26096b863b890b860b8 0 11 (77680039531825) box11663_7_gram72 box11663_7_gram73
private theorem box11663_7_gram71_checked : box11663_7_gram71.checkToFrom row11663Orientation.signs (fun _ => false) box11663_7_gram69_right = true :=
  Tree.checkToFrom_split_eq box11663_7_gram71_run box11663_7_gram71_left_eq box11663_7_gram71_right_eq box11663_7_gram72_checked box11663_7_gram73_checked

def box11663_7_gram69 : Tree 12 := .split 4 0x76b381b370b3b130 8 11 (-90745389818229) box11663_7_gram70 box11663_7_gram71
private theorem box11663_7_gram69_checked : box11663_7_gram69.checkToFrom row11663Orientation.signs (fun _ => false) box11663_7_gram68_left = true :=
  Tree.checkToFrom_split_eq box11663_7_gram69_run box11663_7_gram69_left_eq box11663_7_gram69_right_eq box11663_7_gram70_checked box11663_7_gram71_checked

private def box11663_7_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_7_gram68_right.bind (run row11663Orientation.signs 12 0x619891b69183938090b8619891b381b361b380b3b830b130))).map Grid.toRows)
private def box11663_7_gram74_run0 : Option (Grid 12) := box11663_7_gram74_run0Rows.map Grid.ofRows
private theorem box11663_7_gram74_run0_eq : (box11663_7_gram68_right.bind (run row11663Orientation.signs 12 0x619891b69183938090b8619891b381b361b380b3b830b130)) = box11663_7_gram74_run0 := by decide +kernel

private theorem box11663_7_gram74_run : box11663_7_gram68_right.bind (run row11663Orientation.signs 12 0x619891b69183938090b8619891b381b361b380b3b830b130) = box11663_7_gram74_run0 :=
  box11663_7_gram74_run0_eq

private def box11663_7_gram74_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_7_gram74_run0 0 0 8 11 (-88476995927769) false).map Grid.toRows)
private def box11663_7_gram74_left : Option (Grid 12) := box11663_7_gram74_leftRows.map Grid.ofRows
private theorem box11663_7_gram74_left_eq : splitChild? row11663Orientation.signs box11663_7_gram74_run0 0 0 8 11 (-88476995927769) false = box11663_7_gram74_left := by decide +kernel

private def box11663_7_gram74_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_7_gram74_run0 0 0 8 11 (-88476995927769) true).map Grid.toRows)
private def box11663_7_gram74_right : Option (Grid 12) := box11663_7_gram74_rightRows.map Grid.ofRows
private theorem box11663_7_gram74_right_eq : splitChild? row11663Orientation.signs box11663_7_gram74_run0 0 0 8 11 (-88476995927769) true = box11663_7_gram74_right := by decide +kernel

private def box11663_7_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_7_gram74_left.bind (run row11663Orientation.signs 6 0x61b996b891b861b8b19881b3))).map Grid.toRows)
private def box11663_7_gram75_run0 : Option (Grid 12) := box11663_7_gram75_run0Rows.map Grid.ofRows
private theorem box11663_7_gram75_run0_eq : (box11663_7_gram74_left.bind (run row11663Orientation.signs 6 0x61b996b891b861b8b19881b3)) = box11663_7_gram75_run0 := by decide +kernel

private theorem box11663_7_gram75_run : box11663_7_gram74_left.bind (run row11663Orientation.signs 6 0x61b996b891b861b8b19881b3) = box11663_7_gram75_run0 :=
  box11663_7_gram75_run0_eq

def box11663_7_gram75 : Tree 12 := .close 6 0x61b996b891b861b8b19881b3
private theorem box11663_7_gram75_checked : box11663_7_gram75.checkToFrom row11663Orientation.signs (fun _ => false) box11663_7_gram74_left = true :=
  Tree.checkToFrom_close_eq box11663_7_gram75_run (by decide +kernel)

private def box11663_7_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_7_gram74_right.bind (run row11663Orientation.signs 10 0x803181b991b6b16361b9619891b891b696b880b3))).map Grid.toRows)
private def box11663_7_gram76_run0 : Option (Grid 12) := box11663_7_gram76_run0Rows.map Grid.ofRows
private theorem box11663_7_gram76_run0_eq : (box11663_7_gram74_right.bind (run row11663Orientation.signs 10 0x803181b991b6b16361b9619891b891b696b880b3)) = box11663_7_gram76_run0 := by decide +kernel

private theorem box11663_7_gram76_run : box11663_7_gram74_right.bind (run row11663Orientation.signs 10 0x803181b991b6b16361b9619891b891b696b880b3) = box11663_7_gram76_run0 :=
  box11663_7_gram76_run0_eq

def box11663_7_gram76 : Tree 12 := .close 10 0x803181b991b6b16361b9619891b891b696b880b3
private theorem box11663_7_gram76_checked : box11663_7_gram76.checkToFrom row11663Orientation.signs (fun _ => false) box11663_7_gram74_right = true :=
  Tree.checkToFrom_close_eq box11663_7_gram76_run (by decide +kernel)

def box11663_7_gram74 : Tree 12 := .split 12 0x619891b69183938090b8619891b381b361b380b3b830b130 8 11 (-88476995927769) box11663_7_gram75 box11663_7_gram76
private theorem box11663_7_gram74_checked : box11663_7_gram74.checkToFrom row11663Orientation.signs (fun _ => false) box11663_7_gram68_right = true :=
  Tree.checkToFrom_split_eq box11663_7_gram74_run box11663_7_gram74_left_eq box11663_7_gram74_right_eq box11663_7_gram75_checked box11663_7_gram76_checked

def box11663_7_gram68 : Tree 12 := .split 2 0x603290b6 3 11 (90745389818228) box11663_7_gram69 box11663_7_gram74
private theorem box11663_7_gram68_checked : box11663_7_gram68.checkToFrom row11663Orientation.signs (fun _ => false) box11663_7_gram67_left = true :=
  Tree.checkToFrom_split_eq box11663_7_gram68_run box11663_7_gram68_left_eq box11663_7_gram68_right_eq box11663_7_gram69_checked box11663_7_gram74_checked

private def box11663_7_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_7_gram67_right.bind (run row11663Orientation.signs 1 0x90b6))).map Grid.toRows)
private def box11663_7_gram77_run0 : Option (Grid 12) := box11663_7_gram77_run0Rows.map Grid.ofRows
private theorem box11663_7_gram77_run0_eq : (box11663_7_gram67_right.bind (run row11663Orientation.signs 1 0x90b6)) = box11663_7_gram77_run0 := by decide +kernel

private theorem box11663_7_gram77_run : box11663_7_gram67_right.bind (run row11663Orientation.signs 1 0x90b6) = box11663_7_gram77_run0 :=
  box11663_7_gram77_run0_eq

private def box11663_7_gram77_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_7_gram77_run0 0 0 3 11 (90745389818228) false).map Grid.toRows)
private def box11663_7_gram77_left : Option (Grid 12) := box11663_7_gram77_leftRows.map Grid.ofRows
private theorem box11663_7_gram77_left_eq : splitChild? row11663Orientation.signs box11663_7_gram77_run0 0 0 3 11 (90745389818228) false = box11663_7_gram77_left := by decide +kernel

private def box11663_7_gram77_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_7_gram77_run0 0 0 3 11 (90745389818228) true).map Grid.toRows)
private def box11663_7_gram77_right : Option (Grid 12) := box11663_7_gram77_rightRows.map Grid.ofRows
private theorem box11663_7_gram77_right_eq : splitChild? row11663Orientation.signs box11663_7_gram77_run0 0 0 3 11 (90745389818228) true = box11663_7_gram77_right := by decide +kernel

private def box11663_7_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_7_gram77_left.bind (run row11663Orientation.signs 8 0x82b676b361b360b3b26332b0b230b130))).map Grid.toRows)
private def box11663_7_gram78_run0 : Option (Grid 12) := box11663_7_gram78_run0Rows.map Grid.ofRows
private theorem box11663_7_gram78_run0_eq : (box11663_7_gram77_left.bind (run row11663Orientation.signs 8 0x82b676b361b360b3b26332b0b230b130)) = box11663_7_gram78_run0 := by decide +kernel

private theorem box11663_7_gram78_run : box11663_7_gram77_left.bind (run row11663Orientation.signs 8 0x82b676b361b360b3b26332b0b230b130) = box11663_7_gram78_run0 :=
  box11663_7_gram78_run0_eq

private def box11663_7_gram78_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_7_gram78_run0 0 0 8 11 (-90745389818229) false).map Grid.toRows)
private def box11663_7_gram78_left : Option (Grid 12) := box11663_7_gram78_leftRows.map Grid.ofRows
private theorem box11663_7_gram78_left_eq : splitChild? row11663Orientation.signs box11663_7_gram78_run0 0 0 8 11 (-90745389818229) false = box11663_7_gram78_left := by decide +kernel

private def box11663_7_gram78_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_7_gram78_run0 0 0 8 11 (-90745389818229) true).map Grid.toRows)
private def box11663_7_gram78_right : Option (Grid 12) := box11663_7_gram78_rightRows.map Grid.ofRows
private theorem box11663_7_gram78_right_eq : splitChild? row11663Orientation.signs box11663_7_gram78_run0 0 0 8 11 (-90745389818229) true = box11663_7_gram78_right := by decide +kernel

private def box11663_7_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_7_gram78_left.bind (run row11663Orientation.signs 20 0x81b991b8b19881b991b891b6613232b061989183b26332b08130213096b880b681b3b263603232b0))).map Grid.toRows)
private def box11663_7_gram79_run0 : Option (Grid 12) := box11663_7_gram79_run0Rows.map Grid.ofRows
private theorem box11663_7_gram79_run0_eq : (box11663_7_gram78_left.bind (run row11663Orientation.signs 20 0x81b991b8b19881b991b891b6613232b061989183b26332b08130213096b880b681b3b263603232b0)) = box11663_7_gram79_run0 := by decide +kernel

private theorem box11663_7_gram79_run : box11663_7_gram78_left.bind (run row11663Orientation.signs 20 0x81b991b8b19881b991b891b6613232b061989183b26332b08130213096b880b681b3b263603232b0) = box11663_7_gram79_run0 :=
  box11663_7_gram79_run0_eq

def box11663_7_gram79 : Tree 12 := .close 20 0x81b991b8b19881b991b891b6613232b061989183b26332b08130213096b880b681b3b263603232b0
private theorem box11663_7_gram79_checked : box11663_7_gram79.checkToFrom row11663Orientation.signs (fun _ => false) box11663_7_gram78_left = true :=
  Tree.checkToFrom_close_eq box11663_7_gram79_run (by decide +kernel)

private def box11663_7_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_7_gram78_right.bind (run row11663Orientation.signs 16 0x9172213092b6b26332b097b693b676b3b263726332b096b893b863b8b26332b0))).map Grid.toRows)
private def box11663_7_gram80_run0 : Option (Grid 12) := box11663_7_gram80_run0Rows.map Grid.ofRows
private theorem box11663_7_gram80_run0_eq : (box11663_7_gram78_right.bind (run row11663Orientation.signs 16 0x9172213092b6b26332b097b693b676b3b263726332b096b893b863b8b26332b0)) = box11663_7_gram80_run0 := by decide +kernel

private theorem box11663_7_gram80_run : box11663_7_gram78_right.bind (run row11663Orientation.signs 16 0x9172213092b6b26332b097b693b676b3b263726332b096b893b863b8b26332b0) = box11663_7_gram80_run0 :=
  box11663_7_gram80_run0_eq

private def box11663_7_gram80_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_7_gram80_run0 0 0 0 11 (114555276921011) false).map Grid.toRows)
private def box11663_7_gram80_left : Option (Grid 12) := box11663_7_gram80_leftRows.map Grid.ofRows
private theorem box11663_7_gram80_left_eq : splitChild? row11663Orientation.signs box11663_7_gram80_run0 0 0 0 11 (114555276921011) false = box11663_7_gram80_left := by decide +kernel

private def box11663_7_gram80_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_7_gram80_run0 0 0 0 11 (114555276921011) true).map Grid.toRows)
private def box11663_7_gram80_right : Option (Grid 12) := box11663_7_gram80_rightRows.map Grid.ofRows
private theorem box11663_7_gram80_right_eq : splitChild? row11663Orientation.signs box11663_7_gram80_run0 0 0 0 11 (114555276921011) true = box11663_7_gram80_right := by decide +kernel

private def box11663_7_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_7_gram80_left.bind (run row11663Orientation.signs 30 0x10636321213061b921b9619892b391329231932132b08130213021b980b69286b26391326032923182b032b02130928681b3b263913282b032b0b130))).map Grid.toRows)
private def box11663_7_gram81_run0 : Option (Grid 12) := box11663_7_gram81_run0Rows.map Grid.ofRows
private theorem box11663_7_gram81_run0_eq : (box11663_7_gram80_left.bind (run row11663Orientation.signs 30 0x10636321213061b921b9619892b391329231932132b08130213021b980b69286b26391326032923182b032b02130928681b3b263913282b032b0b130)) = box11663_7_gram81_run0 := by decide +kernel

private theorem box11663_7_gram81_run : box11663_7_gram80_left.bind (run row11663Orientation.signs 30 0x10636321213061b921b9619892b391329231932132b08130213021b980b69286b26391326032923182b032b02130928681b3b263913282b032b0b130) = box11663_7_gram81_run0 :=
  box11663_7_gram81_run0_eq

def box11663_7_gram81 : Tree 12 := .close 30 0x10636321213061b921b9619892b391329231932132b08130213021b980b69286b26391326032923182b032b02130928681b3b263913282b032b0b130
private theorem box11663_7_gram81_checked : box11663_7_gram81.checkToFrom row11663Orientation.signs (fun _ => false) box11663_7_gram80_left = true :=
  Tree.checkToFrom_close_eq box11663_7_gram81_run (by decide +kernel)

private def box11663_7_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_7_gram80_right.bind (run row11663Orientation.signs 18 0x61b991b8619896b3913281326132932132b0213092b682b681b3b263913232b0b230b130))).map Grid.toRows)
private def box11663_7_gram82_run0 : Option (Grid 12) := box11663_7_gram82_run0Rows.map Grid.ofRows
private theorem box11663_7_gram82_run0_eq : (box11663_7_gram80_right.bind (run row11663Orientation.signs 18 0x61b991b8619896b3913281326132932132b0213092b682b681b3b263913232b0b230b130)) = box11663_7_gram82_run0 := by decide +kernel

private theorem box11663_7_gram82_run : box11663_7_gram80_right.bind (run row11663Orientation.signs 18 0x61b991b8619896b3913281326132932132b0213092b682b681b3b263913232b0b230b130) = box11663_7_gram82_run0 :=
  box11663_7_gram82_run0_eq

def box11663_7_gram82 : Tree 12 := .close 18 0x61b991b8619896b3913281326132932132b0213092b682b681b3b263913232b0b230b130
private theorem box11663_7_gram82_checked : box11663_7_gram82.checkToFrom row11663Orientation.signs (fun _ => false) box11663_7_gram80_right = true :=
  Tree.checkToFrom_close_eq box11663_7_gram82_run (by decide +kernel)

def box11663_7_gram80 : Tree 12 := .split 16 0x9172213092b6b26332b097b693b676b3b263726332b096b893b863b8b26332b0 0 11 (114555276921011) box11663_7_gram81 box11663_7_gram82
private theorem box11663_7_gram80_checked : box11663_7_gram80.checkToFrom row11663Orientation.signs (fun _ => false) box11663_7_gram78_right = true :=
  Tree.checkToFrom_split_eq box11663_7_gram80_run box11663_7_gram80_left_eq box11663_7_gram80_right_eq box11663_7_gram81_checked box11663_7_gram82_checked

def box11663_7_gram78 : Tree 12 := .split 8 0x82b676b361b360b3b26332b0b230b130 8 11 (-90745389818229) box11663_7_gram79 box11663_7_gram80
private theorem box11663_7_gram78_checked : box11663_7_gram78.checkToFrom row11663Orientation.signs (fun _ => false) box11663_7_gram77_left = true :=
  Tree.checkToFrom_split_eq box11663_7_gram78_run box11663_7_gram78_left_eq box11663_7_gram78_right_eq box11663_7_gram79_checked box11663_7_gram80_checked

private def box11663_7_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_7_gram77_right.bind (run row11663Orientation.signs 3 0x82b6b263b130))).map Grid.toRows)
private def box11663_7_gram83_run0 : Option (Grid 12) := box11663_7_gram83_run0Rows.map Grid.ofRows
private theorem box11663_7_gram83_run0_eq : (box11663_7_gram77_right.bind (run row11663Orientation.signs 3 0x82b6b263b130)) = box11663_7_gram83_run0 := by decide +kernel

private theorem box11663_7_gram83_run : box11663_7_gram77_right.bind (run row11663Orientation.signs 3 0x82b6b263b130) = box11663_7_gram83_run0 :=
  box11663_7_gram83_run0_eq

private def box11663_7_gram83_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_7_gram83_run0 0 0 8 11 (-90745389818229) false).map Grid.toRows)
private def box11663_7_gram83_left : Option (Grid 12) := box11663_7_gram83_leftRows.map Grid.ofRows
private theorem box11663_7_gram83_left_eq : splitChild? row11663Orientation.signs box11663_7_gram83_run0 0 0 8 11 (-90745389818229) false = box11663_7_gram83_left := by decide +kernel

private def box11663_7_gram83_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_7_gram83_run0 0 0 8 11 (-90745389818229) true).map Grid.toRows)
private def box11663_7_gram83_right : Option (Grid 12) := box11663_7_gram83_rightRows.map Grid.ofRows
private theorem box11663_7_gram83_right_eq : splitChild? row11663Orientation.signs box11663_7_gram83_run0 0 0 8 11 (-90745389818229) true = box11663_7_gram83_right := by decide +kernel

private def box11663_7_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_7_gram83_left.bind (run row11663Orientation.signs 32 0x826080b9609880b6603290418231403132b0b26043106098409343919031403193214021938042932163613243919031932193802130632090b8609892b680b621636032903132b09380b2806170b26091b890b8609880b66032903182b032b09380b2609130713090b860b8619880b681b3918390837083603232b09380b260b13096b893b890b860b882b687b381b380b370b3b083))).map Grid.toRows)
private def box11663_7_gram84_run0 : Option (Grid 12) := box11663_7_gram84_run0Rows.map Grid.ofRows
private theorem box11663_7_gram84_run0_eq : (box11663_7_gram83_left.bind (run row11663Orientation.signs 32 0x826080b9609880b6603290418231403132b0b26043106098409343919031403193214021938042932163613243919031932193802130632090b8609892b680b621636032903132b09380b2806170b26091b890b8609880b66032903182b032b09380b2609130713090b860b8619880b681b3918390837083603232b09380b260b13096b893b890b860b882b687b381b380b370b3b083)) = box11663_7_gram84_run0 := by decide +kernel

private def box11663_7_gram84_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_7_gram84_run0.bind (run row11663Orientation.signs 32 0x826080b9609880b6603290418231403132b0b26043106098409343919031403193214021938042932163613243919031932193802130632090b8609892b680b621636032903132b09380b2806170b26091b890b86098))).map Grid.toRows)
private def box11663_7_gram84_run32 : Option (Grid 12) := box11663_7_gram84_run32Rows.map Grid.ofRows
private theorem box11663_7_gram84_run32_eq : (box11663_7_gram84_run0.bind (run row11663Orientation.signs 32 0x826080b9609880b6603290418231403132b0b26043106098409343919031403193214021938042932163613243919031932193802130632090b8609892b680b621636032903132b09380b2806170b26091b890b86098)) = box11663_7_gram84_run32 := by decide +kernel

private def box11663_7_gram84_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_7_gram84_run32.bind (run row11663Orientation.signs 11 0x826080b9609880b6603290418231403132b0b2604310))).map Grid.toRows)
private def box11663_7_gram84_run64 : Option (Grid 12) := box11663_7_gram84_run64Rows.map Grid.ofRows
private theorem box11663_7_gram84_run64_eq : (box11663_7_gram84_run32.bind (run row11663Orientation.signs 11 0x826080b9609880b6603290418231403132b0b2604310)) = box11663_7_gram84_run64 := by decide +kernel

private theorem box11663_7_gram84_run : box11663_7_gram83_left.bind (run row11663Orientation.signs 75 0x826080b9609880b6603290418231403132b0b26043106098409343919031403193214021938042932163613243919031932193802130632090b8609892b680b621636032903132b09380b2806170b26091b890b8609880b66032903182b032b09380b2609130713090b860b8619880b681b3918390837083603232b09380b260b13096b893b890b860b882b687b381b380b370b3b083) = box11663_7_gram84_run64 :=
  run_from_eq row11663Orientation.signs 32 43 0x826080b9609880b6603290418231403132b0b26043106098409343919031403193214021938042932163613243919031932193802130632090b8609892b680b621636032903132b09380b2806170b26091b890b8609880b66032903182b032b09380b2609130713090b860b8619880b681b3918390837083603232b09380b260b13096b893b890b860b882b687b381b380b370b3b083 box11663_7_gram84_run0_eq (run_from_eq row11663Orientation.signs 32 11 0x826080b9609880b6603290418231403132b0b26043106098409343919031403193214021938042932163613243919031932193802130632090b8609892b680b621636032903132b09380b2806170b26091b890b86098 box11663_7_gram84_run32_eq (box11663_7_gram84_run64_eq))

def box11663_7_gram84 : Tree 12 := .close 75 0x826080b9609880b6603290418231403132b0b26043106098409343919031403193214021938042932163613243919031932193802130632090b8609892b680b621636032903132b09380b2806170b26091b890b8609880b66032903182b032b09380b2609130713090b860b8619880b681b3918390837083603232b09380b260b13096b893b890b860b882b687b381b380b370b3b083
private theorem box11663_7_gram84_checked : box11663_7_gram84.checkToFrom row11663Orientation.signs (fun _ => false) box11663_7_gram83_left = true :=
  Tree.checkToFrom_close_eq box11663_7_gram84_run (by decide +kernel)

private def box11663_7_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_7_gram83_right.bind (run row11663Orientation.signs 8 0x603232b0b260603296b8a3b893b860b8))).map Grid.toRows)
private def box11663_7_gram85_run0 : Option (Grid 12) := box11663_7_gram85_run0Rows.map Grid.ofRows
private theorem box11663_7_gram85_run0_eq : (box11663_7_gram83_right.bind (run row11663Orientation.signs 8 0x603232b0b260603296b8a3b893b860b8)) = box11663_7_gram85_run0 := by decide +kernel

private theorem box11663_7_gram85_run : box11663_7_gram83_right.bind (run row11663Orientation.signs 8 0x603232b0b260603296b8a3b893b860b8) = box11663_7_gram85_run0 :=
  box11663_7_gram85_run0_eq

private def box11663_7_gram85_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_7_gram85_run0 0 0 0 11 (114555276921011) false).map Grid.toRows)
private def box11663_7_gram85_left : Option (Grid 12) := box11663_7_gram85_leftRows.map Grid.ofRows
private theorem box11663_7_gram85_left_eq : splitChild? row11663Orientation.signs box11663_7_gram85_run0 0 0 0 11 (114555276921011) false = box11663_7_gram85_left := by decide +kernel

private def box11663_7_gram85_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_7_gram85_run0 0 0 0 11 (114555276921011) true).map Grid.toRows)
private def box11663_7_gram85_right : Option (Grid 12) := box11663_7_gram85_rightRows.map Grid.ofRows
private theorem box11663_7_gram85_right_eq : splitChild? row11663Orientation.signs box11663_7_gram85_run0 0 0 0 11 (114555276921011) true = box11663_7_gram85_right := by decide +kernel

private def box11663_7_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_7_gram85_left.bind (run row11663Orientation.signs 32 0x42a5a490a29342934093a092904192314031932193802130431090b692864093a27360324391904140319321402182b072b032b09380213090b680b6b28692864293908360324391932182b032b09380213091b890b860b891b690b680b6b2869286a073603282b032b061b860b86198b28691b381b361b370b382b0b260b130))).map Grid.toRows)
private def box11663_7_gram86_run0 : Option (Grid 12) := box11663_7_gram86_run0Rows.map Grid.ofRows
private theorem box11663_7_gram86_run0_eq : (box11663_7_gram85_left.bind (run row11663Orientation.signs 32 0x42a5a490a29342934093a092904192314031932193802130431090b692864093a27360324391904140319321402182b072b032b09380213090b680b6b28692864293908360324391932182b032b09380213091b890b860b891b690b680b6b2869286a073603282b032b061b860b86198b28691b381b361b370b382b0b260b130)) = box11663_7_gram86_run0 := by decide +kernel

private def box11663_7_gram86_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_7_gram86_run0.bind (run row11663Orientation.signs 32 0x42a5a490a29342934093a092904192314031932193802130431090b692864093a27360324391904140319321402182b072b032b09380213090b680b6b2869286))).map Grid.toRows)
private def box11663_7_gram86_run32 : Option (Grid 12) := box11663_7_gram86_run32Rows.map Grid.ofRows
private theorem box11663_7_gram86_run32_eq : (box11663_7_gram86_run0.bind (run row11663Orientation.signs 32 0x42a5a490a29342934093a092904192314031932193802130431090b692864093a27360324391904140319321402182b072b032b09380213090b680b6b2869286)) = box11663_7_gram86_run32 := by decide +kernel

private theorem box11663_7_gram86_run : box11663_7_gram85_left.bind (run row11663Orientation.signs 64 0x42a5a490a29342934093a092904192314031932193802130431090b692864093a27360324391904140319321402182b072b032b09380213090b680b6b28692864293908360324391932182b032b09380213091b890b860b891b690b680b6b2869286a073603282b032b061b860b86198b28691b381b361b370b382b0b260b130) = box11663_7_gram86_run32 :=
  run_from_eq row11663Orientation.signs 32 32 0x42a5a490a29342934093a092904192314031932193802130431090b692864093a27360324391904140319321402182b072b032b09380213090b680b6b28692864293908360324391932182b032b09380213091b890b860b891b690b680b6b2869286a073603282b032b061b860b86198b28691b381b361b370b382b0b260b130 box11663_7_gram86_run0_eq (box11663_7_gram86_run32_eq)

def box11663_7_gram86 : Tree 12 := .close 64 0x42a5a490a29342934093a092904192314031932193802130431090b692864093a27360324391904140319321402182b072b032b09380213090b680b6b28692864293908360324391932182b032b09380213091b890b860b891b690b680b6b2869286a073603282b032b061b860b86198b28691b381b361b370b382b0b260b130
private theorem box11663_7_gram86_checked : box11663_7_gram86.checkToFrom row11663Orientation.signs (fun _ => false) box11663_7_gram85_left = true :=
  Tree.checkToFrom_close_eq box11663_7_gram86_run (by decide +kernel)

private def box11663_7_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_7_gram85_right.bind (run row11663Orientation.signs 32 0x84b9609890b6b286928642a5a49595a472b342934093a273a092603290414031932182b032b0a4909380b43021304310609890b680b6b286928672b340939243a0926032904192314031932182b032b0938043104210609890b680b6b28692864093603290414031932182b093802130431040934361904140319321402132b09380213060b8619890b680b6b286928642936432613260324361904140319321402182b032b09380421091b8a0b860b86198429364326132436181302130421064b991b8619890b680b6b286928642939083a27364326132603243914031932182b032b09380b43081302130421091b890b680b6b2869286603243914031932182b032b093808130213091b890b860b890b680b6b28692866493429360324391932182b072b032b093808130213091b861b890b860b890b680b6b28692869132603282b032b08130213060b880b6b2869286a073603282b032b0b28681b370b382b0b260b130))).map Grid.toRows)
private def box11663_7_gram87_run0 : Option (Grid 12) := box11663_7_gram87_run0Rows.map Grid.ofRows
private theorem box11663_7_gram87_run0_eq : (box11663_7_gram85_right.bind (run row11663Orientation.signs 32 0x84b9609890b6b286928642a5a49595a472b342934093a273a092603290414031932182b032b0a4909380b43021304310609890b680b6b286928672b340939243a0926032904192314031932182b032b0938043104210609890b680b6b28692864093603290414031932182b093802130431040934361904140319321402132b09380213060b8619890b680b6b286928642936432613260324361904140319321402182b032b09380421091b8a0b860b86198429364326132436181302130421064b991b8619890b680b6b286928642939083a27364326132603243914031932182b032b09380b43081302130421091b890b680b6b2869286603243914031932182b032b093808130213091b890b860b890b680b6b28692866493429360324391932182b072b032b093808130213091b861b890b860b890b680b6b28692869132603282b032b08130213060b880b6b2869286a073603282b032b0b28681b370b382b0b260b130)) = box11663_7_gram87_run0 := by decide +kernel

private def box11663_7_gram87_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_7_gram87_run0.bind (run row11663Orientation.signs 32 0x84b9609890b6b286928642a5a49595a472b342934093a273a092603290414031932182b032b0a4909380b43021304310609890b680b6b286928672b340939243a0926032904192314031932182b032b0938043104210609890b680b6b28692864093603290414031932182b093802130431040934361904140319321402132b09380213060b8619890b680b6b286928642936432613260324361904140319321402182b032b09380421091b8a0b860b86198429364326132436181302130421064b991b8619890b680b6b286928642939083a27364326132603243914031932182b032b09380b43081302130421091b890b680b6b2869286603243914031932182b032b093808130213091b890b860b890b680b6b28692866493429360324391932182b072b0))).map Grid.toRows)
private def box11663_7_gram87_run32 : Option (Grid 12) := box11663_7_gram87_run32Rows.map Grid.ofRows
private theorem box11663_7_gram87_run32_eq : (box11663_7_gram87_run0.bind (run row11663Orientation.signs 32 0x84b9609890b6b286928642a5a49595a472b342934093a273a092603290414031932182b032b0a4909380b43021304310609890b680b6b286928672b340939243a0926032904192314031932182b032b0938043104210609890b680b6b28692864093603290414031932182b093802130431040934361904140319321402132b09380213060b8619890b680b6b286928642936432613260324361904140319321402182b032b09380421091b8a0b860b86198429364326132436181302130421064b991b8619890b680b6b286928642939083a27364326132603243914031932182b032b09380b43081302130421091b890b680b6b2869286603243914031932182b032b093808130213091b890b860b890b680b6b28692866493429360324391932182b072b0)) = box11663_7_gram87_run32 := by decide +kernel

private def box11663_7_gram87_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_7_gram87_run32.bind (run row11663Orientation.signs 32 0x84b9609890b6b286928642a5a49595a472b342934093a273a092603290414031932182b032b0a4909380b43021304310609890b680b6b286928672b340939243a0926032904192314031932182b032b0938043104210609890b680b6b28692864093603290414031932182b093802130431040934361904140319321402132b09380213060b8619890b680b6b286928642936432613260324361904140319321402182b032b09380421091b8a0b860b86198429364326132436181302130421064b991b8619890b680b6b286928642939083a27364326132603243914031932182b032b09380))).map Grid.toRows)
private def box11663_7_gram87_run64 : Option (Grid 12) := box11663_7_gram87_run64Rows.map Grid.ofRows
private theorem box11663_7_gram87_run64_eq : (box11663_7_gram87_run32.bind (run row11663Orientation.signs 32 0x84b9609890b6b286928642a5a49595a472b342934093a273a092603290414031932182b032b0a4909380b43021304310609890b680b6b286928672b340939243a0926032904192314031932182b032b0938043104210609890b680b6b28692864093603290414031932182b093802130431040934361904140319321402132b09380213060b8619890b680b6b286928642936432613260324361904140319321402182b032b09380421091b8a0b860b86198429364326132436181302130421064b991b8619890b680b6b286928642939083a27364326132603243914031932182b032b09380)) = box11663_7_gram87_run64 := by decide +kernel

private def box11663_7_gram87_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_7_gram87_run64.bind (run row11663Orientation.signs 32 0x84b9609890b6b286928642a5a49595a472b342934093a273a092603290414031932182b032b0a4909380b43021304310609890b680b6b286928672b340939243a0926032904192314031932182b032b0938043104210609890b680b6b28692864093603290414031932182b093802130431040934361904140319321402132b09380213060b8619890b680b6b286928642936432613260324361904140319321402182b032b0))).map Grid.toRows)
private def box11663_7_gram87_run96 : Option (Grid 12) := box11663_7_gram87_run96Rows.map Grid.ofRows
private theorem box11663_7_gram87_run96_eq : (box11663_7_gram87_run64.bind (run row11663Orientation.signs 32 0x84b9609890b6b286928642a5a49595a472b342934093a273a092603290414031932182b032b0a4909380b43021304310609890b680b6b286928672b340939243a0926032904192314031932182b032b0938043104210609890b680b6b28692864093603290414031932182b093802130431040934361904140319321402132b09380213060b8619890b680b6b286928642936432613260324361904140319321402182b032b0)) = box11663_7_gram87_run96 := by decide +kernel

private def box11663_7_gram87_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_7_gram87_run96.bind (run row11663Orientation.signs 32 0x84b9609890b6b286928642a5a49595a472b342934093a273a092603290414031932182b032b0a4909380b43021304310609890b680b6b286928672b340939243a0926032904192314031932182b032b0938043104210609890b680b6b2869286409360329041))).map Grid.toRows)
private def box11663_7_gram87_run128 : Option (Grid 12) := box11663_7_gram87_run128Rows.map Grid.ofRows
private theorem box11663_7_gram87_run128_eq : (box11663_7_gram87_run96.bind (run row11663Orientation.signs 32 0x84b9609890b6b286928642a5a49595a472b342934093a273a092603290414031932182b032b0a4909380b43021304310609890b680b6b286928672b340939243a0926032904192314031932182b032b0938043104210609890b680b6b2869286409360329041)) = box11663_7_gram87_run128 := by decide +kernel

private def box11663_7_gram87_run160Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_7_gram87_run128.bind (run row11663Orientation.signs 19 0x84b9609890b6b286928642a5a49595a472b342934093a273a092603290414031932182b032b0))).map Grid.toRows)
private def box11663_7_gram87_run160 : Option (Grid 12) := box11663_7_gram87_run160Rows.map Grid.ofRows
private theorem box11663_7_gram87_run160_eq : (box11663_7_gram87_run128.bind (run row11663Orientation.signs 19 0x84b9609890b6b286928642a5a49595a472b342934093a273a092603290414031932182b032b0)) = box11663_7_gram87_run160 := by decide +kernel

private theorem box11663_7_gram87_run : box11663_7_gram85_right.bind (run row11663Orientation.signs 179 0x84b9609890b6b286928642a5a49595a472b342934093a273a092603290414031932182b032b0a4909380b43021304310609890b680b6b286928672b340939243a0926032904192314031932182b032b0938043104210609890b680b6b28692864093603290414031932182b093802130431040934361904140319321402132b09380213060b8619890b680b6b286928642936432613260324361904140319321402182b032b09380421091b8a0b860b86198429364326132436181302130421064b991b8619890b680b6b286928642939083a27364326132603243914031932182b032b09380b43081302130421091b890b680b6b2869286603243914031932182b032b093808130213091b890b860b890b680b6b28692866493429360324391932182b072b032b093808130213091b861b890b860b890b680b6b28692869132603282b032b08130213060b880b6b2869286a073603282b032b0b28681b370b382b0b260b130) = box11663_7_gram87_run160 :=
  run_from_eq row11663Orientation.signs 32 147 0x84b9609890b6b286928642a5a49595a472b342934093a273a092603290414031932182b032b0a4909380b43021304310609890b680b6b286928672b340939243a0926032904192314031932182b032b0938043104210609890b680b6b28692864093603290414031932182b093802130431040934361904140319321402132b09380213060b8619890b680b6b286928642936432613260324361904140319321402182b032b09380421091b8a0b860b86198429364326132436181302130421064b991b8619890b680b6b286928642939083a27364326132603243914031932182b032b09380b43081302130421091b890b680b6b2869286603243914031932182b032b093808130213091b890b860b890b680b6b28692866493429360324391932182b072b032b093808130213091b861b890b860b890b680b6b28692869132603282b032b08130213060b880b6b2869286a073603282b032b0b28681b370b382b0b260b130 box11663_7_gram87_run0_eq (run_from_eq row11663Orientation.signs 32 115 0x84b9609890b6b286928642a5a49595a472b342934093a273a092603290414031932182b032b0a4909380b43021304310609890b680b6b286928672b340939243a0926032904192314031932182b032b0938043104210609890b680b6b28692864093603290414031932182b093802130431040934361904140319321402132b09380213060b8619890b680b6b286928642936432613260324361904140319321402182b032b09380421091b8a0b860b86198429364326132436181302130421064b991b8619890b680b6b286928642939083a27364326132603243914031932182b032b09380b43081302130421091b890b680b6b2869286603243914031932182b032b093808130213091b890b860b890b680b6b28692866493429360324391932182b072b0 box11663_7_gram87_run32_eq (run_from_eq row11663Orientation.signs 32 83 0x84b9609890b6b286928642a5a49595a472b342934093a273a092603290414031932182b032b0a4909380b43021304310609890b680b6b286928672b340939243a0926032904192314031932182b032b0938043104210609890b680b6b28692864093603290414031932182b093802130431040934361904140319321402132b09380213060b8619890b680b6b286928642936432613260324361904140319321402182b032b09380421091b8a0b860b86198429364326132436181302130421064b991b8619890b680b6b286928642939083a27364326132603243914031932182b032b09380 box11663_7_gram87_run64_eq (run_from_eq row11663Orientation.signs 32 51 0x84b9609890b6b286928642a5a49595a472b342934093a273a092603290414031932182b032b0a4909380b43021304310609890b680b6b286928672b340939243a0926032904192314031932182b032b0938043104210609890b680b6b28692864093603290414031932182b093802130431040934361904140319321402132b09380213060b8619890b680b6b286928642936432613260324361904140319321402182b032b0 box11663_7_gram87_run96_eq (run_from_eq row11663Orientation.signs 32 19 0x84b9609890b6b286928642a5a49595a472b342934093a273a092603290414031932182b032b0a4909380b43021304310609890b680b6b286928672b340939243a0926032904192314031932182b032b0938043104210609890b680b6b2869286409360329041 box11663_7_gram87_run128_eq (box11663_7_gram87_run160_eq)))))

private def box11663_7_gram87_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_7_gram87_run160 0 0 3 11 (102345187875803) false).map Grid.toRows)
private def box11663_7_gram87_left : Option (Grid 12) := box11663_7_gram87_leftRows.map Grid.ofRows
private theorem box11663_7_gram87_left_eq : splitChild? row11663Orientation.signs box11663_7_gram87_run160 0 0 3 11 (102345187875803) false = box11663_7_gram87_left := by decide +kernel

private def box11663_7_gram87_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_7_gram87_run160 0 0 3 11 (102345187875803) true).map Grid.toRows)
private def box11663_7_gram87_right : Option (Grid 12) := box11663_7_gram87_rightRows.map Grid.ofRows
private theorem box11663_7_gram87_right_eq : splitChild? row11663Orientation.signs box11663_7_gram87_run160 0 0 3 11 (102345187875803) true = box11663_7_gram87_right := by decide +kernel

private def box11663_7_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_7_gram87_left.bind (run row11663Orientation.signs 26 0x4392932132b0213021b991b892b6b28642a5a2544293a273726392438143932182b032b0a4909380b230b1308130213063204310))).map Grid.toRows)
private def box11663_7_gram88_run0 : Option (Grid 12) := box11663_7_gram88_run0Rows.map Grid.ofRows
private theorem box11663_7_gram88_run0_eq : (box11663_7_gram87_left.bind (run row11663Orientation.signs 26 0x4392932132b0213021b991b892b6b28642a5a2544293a273726392438143932182b032b0a4909380b230b1308130213063204310)) = box11663_7_gram88_run0 := by decide +kernel

private theorem box11663_7_gram88_run : box11663_7_gram87_left.bind (run row11663Orientation.signs 26 0x4392932132b0213021b991b892b6b28642a5a2544293a273726392438143932182b032b0a4909380b230b1308130213063204310) = box11663_7_gram88_run0 :=
  box11663_7_gram88_run0_eq

def box11663_7_gram88 : Tree 12 := .close 26 0x4392932132b0213021b991b892b6b28642a5a2544293a273726392438143932182b032b0a4909380b230b1308130213063204310
private theorem box11663_7_gram88_checked : box11663_7_gram88.checkToFrom row11663Orientation.signs (fun _ => false) box11663_7_gram87_left = true :=
  Tree.checkToFrom_close_eq box11663_7_gram88_run (by decide +kernel)

private def box11663_7_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_7_gram87_right.bind (run row11663Orientation.signs 15 0xa2544293a483a2734392a452934284b9a3b8a3b742a5a25472b3a490b430))).map Grid.toRows)
private def box11663_7_gram89_run0 : Option (Grid 12) := box11663_7_gram89_run0Rows.map Grid.ofRows
private theorem box11663_7_gram89_run0_eq : (box11663_7_gram87_right.bind (run row11663Orientation.signs 15 0xa2544293a483a2734392a452934284b9a3b8a3b742a5a25472b3a490b430)) = box11663_7_gram89_run0 := by decide +kernel

private theorem box11663_7_gram89_run : box11663_7_gram87_right.bind (run row11663Orientation.signs 15 0xa2544293a483a2734392a452934284b9a3b8a3b742a5a25472b3a490b430) = box11663_7_gram89_run0 :=
  box11663_7_gram89_run0_eq

def box11663_7_gram89 : Tree 12 := .close 15 0xa2544293a483a2734392a452934284b9a3b8a3b742a5a25472b3a490b430
private theorem box11663_7_gram89_checked : box11663_7_gram89.checkToFrom row11663Orientation.signs (fun _ => false) box11663_7_gram87_right = true :=
  Tree.checkToFrom_close_eq box11663_7_gram89_run (by decide +kernel)

def box11663_7_gram87 : Tree 12 := .split 179 0x84b9609890b6b286928642a5a49595a472b342934093a273a092603290414031932182b032b0a4909380b43021304310609890b680b6b286928672b340939243a0926032904192314031932182b032b0938043104210609890b680b6b28692864093603290414031932182b093802130431040934361904140319321402132b09380213060b8619890b680b6b286928642936432613260324361904140319321402182b032b09380421091b8a0b860b86198429364326132436181302130421064b991b8619890b680b6b286928642939083a27364326132603243914031932182b032b09380b43081302130421091b890b680b6b2869286603243914031932182b032b093808130213091b890b860b890b680b6b28692866493429360324391932182b072b032b093808130213091b861b890b860b890b680b6b28692869132603282b032b08130213060b880b6b2869286a073603282b032b0b28681b370b382b0b260b130 3 11 (102345187875803) box11663_7_gram88 box11663_7_gram89
private theorem box11663_7_gram87_checked : box11663_7_gram87.checkToFrom row11663Orientation.signs (fun _ => false) box11663_7_gram85_right = true :=
  Tree.checkToFrom_split_eq box11663_7_gram87_run box11663_7_gram87_left_eq box11663_7_gram87_right_eq box11663_7_gram88_checked box11663_7_gram89_checked

def box11663_7_gram85 : Tree 12 := .split 8 0x603232b0b260603296b8a3b893b860b8 0 11 (114555276921011) box11663_7_gram86 box11663_7_gram87
private theorem box11663_7_gram85_checked : box11663_7_gram85.checkToFrom row11663Orientation.signs (fun _ => false) box11663_7_gram83_right = true :=
  Tree.checkToFrom_split_eq box11663_7_gram85_run box11663_7_gram85_left_eq box11663_7_gram85_right_eq box11663_7_gram86_checked box11663_7_gram87_checked

def box11663_7_gram83 : Tree 12 := .split 3 0x82b6b263b130 8 11 (-90745389818229) box11663_7_gram84 box11663_7_gram85
private theorem box11663_7_gram83_checked : box11663_7_gram83.checkToFrom row11663Orientation.signs (fun _ => false) box11663_7_gram77_right = true :=
  Tree.checkToFrom_split_eq box11663_7_gram83_run box11663_7_gram83_left_eq box11663_7_gram83_right_eq box11663_7_gram84_checked box11663_7_gram85_checked

def box11663_7_gram77 : Tree 12 := .split 1 0x90b6 3 11 (90745389818228) box11663_7_gram78 box11663_7_gram83
private theorem box11663_7_gram77_checked : box11663_7_gram77.checkToFrom row11663Orientation.signs (fun _ => false) box11663_7_gram67_right = true :=
  Tree.checkToFrom_split_eq box11663_7_gram77_run box11663_7_gram77_left_eq box11663_7_gram77_right_eq box11663_7_gram78_checked box11663_7_gram83_checked

def box11663_7_gram67 : Tree 12 := .split 1 0x96b8 0 11 (96117658226418) box11663_7_gram68 box11663_7_gram77
private theorem box11663_7_gram67_checked : box11663_7_gram67.checkToFrom row11663Orientation.signs (fun _ => false) box11663_7_gram66_left = true :=
  Tree.checkToFrom_split_eq box11663_7_gram67_run box11663_7_gram67_left_eq box11663_7_gram67_right_eq box11663_7_gram68_checked box11663_7_gram77_checked

private def box11663_7_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_7_gram66_right.bind (run row11663Orientation.signs 32 0x96b860b893b6b896b263603290313260913096b893b863b890b893b6b8966032326096b8b89696b863b860b8b89696b8b89696b8b89696b8b89696b8b89696b890b6b89696b8))).map Grid.toRows)
private def box11663_7_gram90_run0 : Option (Grid 12) := box11663_7_gram90_run0Rows.map Grid.ofRows
private theorem box11663_7_gram90_run0_eq : (box11663_7_gram66_right.bind (run row11663Orientation.signs 32 0x96b860b893b6b896b263603290313260913096b893b863b890b893b6b8966032326096b8b89696b863b860b8b89696b8b89696b8b89696b8b89696b8b89696b890b6b89696b8)) = box11663_7_gram90_run0 := by decide +kernel

private def box11663_7_gram90_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_7_gram90_run0.bind (run row11663Orientation.signs 3 0x96b860b893b6))).map Grid.toRows)
private def box11663_7_gram90_run32 : Option (Grid 12) := box11663_7_gram90_run32Rows.map Grid.ofRows
private theorem box11663_7_gram90_run32_eq : (box11663_7_gram90_run0.bind (run row11663Orientation.signs 3 0x96b860b893b6)) = box11663_7_gram90_run32 := by decide +kernel

private theorem box11663_7_gram90_run : box11663_7_gram66_right.bind (run row11663Orientation.signs 35 0x96b860b893b6b896b263603290313260913096b893b863b890b893b6b8966032326096b8b89696b863b860b8b89696b8b89696b8b89696b8b89696b8b89696b890b6b89696b8) = box11663_7_gram90_run32 :=
  run_from_eq row11663Orientation.signs 32 3 0x96b860b893b6b896b263603290313260913096b893b863b890b893b6b8966032326096b8b89696b863b860b8b89696b8b89696b8b89696b8b89696b8b89696b890b6b89696b8 box11663_7_gram90_run0_eq (box11663_7_gram90_run32_eq)

private def box11663_7_gram90_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_7_gram90_run32 0 0 0 11 (96117658226418) false).map Grid.toRows)
private def box11663_7_gram90_left : Option (Grid 12) := box11663_7_gram90_leftRows.map Grid.ofRows
private theorem box11663_7_gram90_left_eq : splitChild? row11663Orientation.signs box11663_7_gram90_run32 0 0 0 11 (96117658226418) false = box11663_7_gram90_left := by decide +kernel

private def box11663_7_gram90_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_7_gram90_run32 0 0 0 11 (96117658226418) true).map Grid.toRows)
private def box11663_7_gram90_right : Option (Grid 12) := box11663_7_gram90_rightRows.map Grid.ofRows
private theorem box11663_7_gram90_right_eq : splitChild? row11663Orientation.signs box11663_7_gram90_run32 0 0 0 11 (96117658226418) true = box11663_7_gram90_right := by decide +kernel

private def box11663_7_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_7_gram90_left.bind (run row11663Orientation.signs 32 0x986080b960b960329031932191302130321093b890b8b89692862163903182b032b0938091306130213061b996b863b890b8619882b6b896b28681b3903182b032b09380913096b893b890b893b6b896b286903182b0b260b1309130))).map Grid.toRows)
private def box11663_7_gram91_run0 : Option (Grid 12) := box11663_7_gram91_run0Rows.map Grid.ofRows
private theorem box11663_7_gram91_run0_eq : (box11663_7_gram90_left.bind (run row11663Orientation.signs 32 0x986080b960b960329031932191302130321093b890b8b89692862163903182b032b0938091306130213061b996b863b890b8619882b6b896b28681b3903182b032b09380913096b893b890b893b6b896b286903182b0b260b1309130)) = box11663_7_gram91_run0 := by decide +kernel

private def box11663_7_gram91_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_7_gram91_run0.bind (run row11663Orientation.signs 14 0x986080b960b960329031932191302130321093b890b8b89692862163))).map Grid.toRows)
private def box11663_7_gram91_run32 : Option (Grid 12) := box11663_7_gram91_run32Rows.map Grid.ofRows
private theorem box11663_7_gram91_run32_eq : (box11663_7_gram91_run0.bind (run row11663Orientation.signs 14 0x986080b960b960329031932191302130321093b890b8b89692862163)) = box11663_7_gram91_run32 := by decide +kernel

private theorem box11663_7_gram91_run : box11663_7_gram90_left.bind (run row11663Orientation.signs 46 0x986080b960b960329031932191302130321093b890b8b89692862163903182b032b0938091306130213061b996b863b890b8619882b6b896b28681b3903182b032b09380913096b893b890b893b6b896b286903182b0b260b1309130) = box11663_7_gram91_run32 :=
  run_from_eq row11663Orientation.signs 32 14 0x986080b960b960329031932191302130321093b890b8b89692862163903182b032b0938091306130213061b996b863b890b8619882b6b896b28681b3903182b032b09380913096b893b890b893b6b896b286903182b0b260b1309130 box11663_7_gram91_run0_eq (box11663_7_gram91_run32_eq)

def box11663_7_gram91 : Tree 12 := .close 46 0x986080b960b960329031932191302130321093b890b8b89692862163903182b032b0938091306130213061b996b863b890b8619882b6b896b28681b3903182b032b09380913096b893b890b893b6b896b286903182b0b260b1309130
private theorem box11663_7_gram91_checked : box11663_7_gram91.checkToFrom row11663Orientation.signs (fun _ => false) box11663_7_gram90_left = true :=
  Tree.checkToFrom_close_eq box11663_7_gram91_run (by decide +kernel)

private def box11663_7_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_7_gram90_right.bind (run row11663Orientation.signs 10 0x82b6b28682b0b896b28682b0b26060b8603232b0))).map Grid.toRows)
private def box11663_7_gram92_run0 : Option (Grid 12) := box11663_7_gram92_run0Rows.map Grid.ofRows
private theorem box11663_7_gram92_run0_eq : (box11663_7_gram90_right.bind (run row11663Orientation.signs 10 0x82b6b28682b0b896b28682b0b26060b8603232b0)) = box11663_7_gram92_run0 := by decide +kernel

private theorem box11663_7_gram92_run : box11663_7_gram90_right.bind (run row11663Orientation.signs 10 0x82b6b28682b0b896b28682b0b26060b8603232b0) = box11663_7_gram92_run0 :=
  box11663_7_gram92_run0_eq

private def box11663_7_gram92_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_7_gram92_run0 0 0 3 11 (90745389818228) false).map Grid.toRows)
private def box11663_7_gram92_left : Option (Grid 12) := box11663_7_gram92_leftRows.map Grid.ofRows
private theorem box11663_7_gram92_left_eq : splitChild? row11663Orientation.signs box11663_7_gram92_run0 0 0 3 11 (90745389818228) false = box11663_7_gram92_left := by decide +kernel

private def box11663_7_gram92_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_7_gram92_run0 0 0 3 11 (90745389818228) true).map Grid.toRows)
private def box11663_7_gram92_right : Option (Grid 12) := box11663_7_gram92_rightRows.map Grid.ofRows
private theorem box11663_7_gram92_right_eq : splitChild? row11663Orientation.signs box11663_7_gram92_run0 0 0 3 11 (90745389818228) true = box11663_7_gram92_right := by decide +kernel

private def box11663_7_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_7_gram92_left.bind (run row11663Orientation.signs 12 0x906260329231903193219130213093b890b8928682b332b0))).map Grid.toRows)
private def box11663_7_gram93_run0 : Option (Grid 12) := box11663_7_gram93_run0Rows.map Grid.ofRows
private theorem box11663_7_gram93_run0_eq : (box11663_7_gram92_left.bind (run row11663Orientation.signs 12 0x906260329231903193219130213093b890b8928682b332b0)) = box11663_7_gram93_run0 := by decide +kernel

private theorem box11663_7_gram93_run : box11663_7_gram92_left.bind (run row11663Orientation.signs 12 0x906260329231903193219130213093b890b8928682b332b0) = box11663_7_gram93_run0 :=
  box11663_7_gram93_run0_eq

def box11663_7_gram93 : Tree 12 := .close 12 0x906260329231903193219130213093b890b8928682b332b0
private theorem box11663_7_gram93_checked : box11663_7_gram93.checkToFrom row11663Orientation.signs (fun _ => false) box11663_7_gram92_left = true :=
  Tree.checkToFrom_close_eq box11663_7_gram93_run (by decide +kernel)

private def box11663_7_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_7_gram92_right.bind (run row11663Orientation.signs 21 0x9231213092b6b29632969263923193212130321063982193b263926332b0213093b863b8b28682b032b0))).map Grid.toRows)
private def box11663_7_gram94_run0 : Option (Grid 12) := box11663_7_gram94_run0Rows.map Grid.ofRows
private theorem box11663_7_gram94_run0_eq : (box11663_7_gram92_right.bind (run row11663Orientation.signs 21 0x9231213092b6b29632969263923193212130321063982193b263926332b0213093b863b8b28682b032b0)) = box11663_7_gram94_run0 := by decide +kernel

private theorem box11663_7_gram94_run : box11663_7_gram92_right.bind (run row11663Orientation.signs 21 0x9231213092b6b29632969263923193212130321063982193b263926332b0213093b863b8b28682b032b0) = box11663_7_gram94_run0 :=
  box11663_7_gram94_run0_eq

def box11663_7_gram94 : Tree 12 := .close 21 0x9231213092b6b29632969263923193212130321063982193b263926332b0213093b863b8b28682b032b0
private theorem box11663_7_gram94_checked : box11663_7_gram94.checkToFrom row11663Orientation.signs (fun _ => false) box11663_7_gram92_right = true :=
  Tree.checkToFrom_close_eq box11663_7_gram94_run (by decide +kernel)

def box11663_7_gram92 : Tree 12 := .split 10 0x82b6b28682b0b896b28682b0b26060b8603232b0 3 11 (90745389818228) box11663_7_gram93 box11663_7_gram94
private theorem box11663_7_gram92_checked : box11663_7_gram92.checkToFrom row11663Orientation.signs (fun _ => false) box11663_7_gram90_right = true :=
  Tree.checkToFrom_split_eq box11663_7_gram92_run box11663_7_gram92_left_eq box11663_7_gram92_right_eq box11663_7_gram93_checked box11663_7_gram94_checked

def box11663_7_gram90 : Tree 12 := .split 35 0x96b860b893b6b896b263603290313260913096b893b863b890b893b6b8966032326096b8b89696b863b860b8b89696b8b89696b8b89696b8b89696b8b89696b890b6b89696b8 0 11 (96117658226418) box11663_7_gram91 box11663_7_gram92
private theorem box11663_7_gram90_checked : box11663_7_gram90.checkToFrom row11663Orientation.signs (fun _ => false) box11663_7_gram66_right = true :=
  Tree.checkToFrom_split_eq box11663_7_gram90_run box11663_7_gram90_left_eq box11663_7_gram90_right_eq box11663_7_gram91_checked box11663_7_gram92_checked

def box11663_7_gram66 : Tree 12 := .split 0 0x0 8 11 (-67545793703079) box11663_7_gram67 box11663_7_gram90
theorem box11663_7_gram66_checked : box11663_7_gram66.checkToFrom row11663Orientation.signs (fun _ => false) box11663_7_gram50_right = true :=
  Tree.checkToFrom_split_eq box11663_7_gram66_run box11663_7_gram66_left_eq box11663_7_gram66_right_eq box11663_7_gram67_checked box11663_7_gram90_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
