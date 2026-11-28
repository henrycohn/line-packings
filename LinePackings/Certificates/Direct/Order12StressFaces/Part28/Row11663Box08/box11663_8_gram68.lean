module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11663Box08.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11663Box08.Bounds

/-! # Gram checks for row 11663 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box11663_8_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_8_gram67_left.bind (run row11663Orientation.signs 1 0x90b6))).map Grid.toRows)
private def box11663_8_gram68_run0 : Option (Grid 12) := box11663_8_gram68_run0Rows.map Grid.ofRows
private theorem box11663_8_gram68_run0_eq : (box11663_8_gram67_left.bind (run row11663Orientation.signs 1 0x90b6)) = box11663_8_gram68_run0 := by decide +kernel

private theorem box11663_8_gram68_run : box11663_8_gram67_left.bind (run row11663Orientation.signs 1 0x90b6) = box11663_8_gram68_run0 :=
  box11663_8_gram68_run0_eq

private def box11663_8_gram68_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_8_gram68_run0 0 0 3 11 (91561698861648) false).map Grid.toRows)
private def box11663_8_gram68_left : Option (Grid 12) := box11663_8_gram68_leftRows.map Grid.ofRows
private theorem box11663_8_gram68_left_eq : splitChild? row11663Orientation.signs box11663_8_gram68_run0 0 0 3 11 (91561698861648) false = box11663_8_gram68_left := by decide +kernel

private def box11663_8_gram68_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_8_gram68_run0 0 0 3 11 (91561698861648) true).map Grid.toRows)
private def box11663_8_gram68_right : Option (Grid 12) := box11663_8_gram68_rightRows.map Grid.ofRows
private theorem box11663_8_gram68_right_eq : splitChild? row11663Orientation.signs box11663_8_gram68_run0 0 0 3 11 (91561698861648) true = box11663_8_gram68_right := by decide +kernel

private def box11663_8_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_8_gram68_left.bind (run row11663Orientation.signs 4 0x76b381b370b3b130))).map Grid.toRows)
private def box11663_8_gram69_run0 : Option (Grid 12) := box11663_8_gram69_run0Rows.map Grid.ofRows
private theorem box11663_8_gram69_run0_eq : (box11663_8_gram68_left.bind (run row11663Orientation.signs 4 0x76b381b370b3b130)) = box11663_8_gram69_run0 := by decide +kernel

private theorem box11663_8_gram69_run : box11663_8_gram68_left.bind (run row11663Orientation.signs 4 0x76b381b370b3b130) = box11663_8_gram69_run0 :=
  box11663_8_gram69_run0_eq

private def box11663_8_gram69_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_8_gram69_run0 0 0 8 11 (-91561698861648) false).map Grid.toRows)
private def box11663_8_gram69_left : Option (Grid 12) := box11663_8_gram69_leftRows.map Grid.ofRows
private theorem box11663_8_gram69_left_eq : splitChild? row11663Orientation.signs box11663_8_gram69_run0 0 0 8 11 (-91561698861648) false = box11663_8_gram69_left := by decide +kernel

private def box11663_8_gram69_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_8_gram69_run0 0 0 8 11 (-91561698861648) true).map Grid.toRows)
private def box11663_8_gram69_right : Option (Grid 12) := box11663_8_gram69_rightRows.map Grid.ofRows
private theorem box11663_8_gram69_right_eq : splitChild? row11663Orientation.signs box11663_8_gram69_run0 0 0 8 11 (-91561698861648) true = box11663_8_gram69_right := by decide +kernel

private def box11663_8_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_8_gram69_left.bind (run row11663Orientation.signs 25 0x761061b991b8b198619891b6603232b06170b1986198b28691837083603282b032b09380b26096b890b860b887b381b380b3))).map Grid.toRows)
private def box11663_8_gram70_run0 : Option (Grid 12) := box11663_8_gram70_run0Rows.map Grid.ofRows
private theorem box11663_8_gram70_run0_eq : (box11663_8_gram69_left.bind (run row11663Orientation.signs 25 0x761061b991b8b198619891b6603232b06170b1986198b28691837083603282b032b09380b26096b890b860b887b381b380b3)) = box11663_8_gram70_run0 := by decide +kernel

private theorem box11663_8_gram70_run : box11663_8_gram69_left.bind (run row11663Orientation.signs 25 0x761061b991b8b198619891b6603232b06170b1986198b28691837083603282b032b09380b26096b890b860b887b381b380b3) = box11663_8_gram70_run0 :=
  box11663_8_gram70_run0_eq

def box11663_8_gram70 : Tree 12 := .close 25 0x761061b991b8b198619891b6603232b06170b1986198b28691837083603282b032b09380b26096b890b860b887b381b380b3
private theorem box11663_8_gram70_checked : box11663_8_gram70.checkToFrom row11663Orientation.signs (fun _ => false) box11663_8_gram69_left = true :=
  Tree.checkToFrom_close_eq box11663_8_gram70_run (by decide +kernel)

private def box11663_8_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_8_gram69_right.bind (run row11663Orientation.signs 30 0xb28682b032b0b28682b0b28682b06170b28682b0b26332b0b26332b0b26332b09183b26332b0619893b69183b26332b09380b26096b863b890b860b8))).map Grid.toRows)
private def box11663_8_gram71_run0 : Option (Grid 12) := box11663_8_gram71_run0Rows.map Grid.ofRows
private theorem box11663_8_gram71_run0_eq : (box11663_8_gram69_right.bind (run row11663Orientation.signs 30 0xb28682b032b0b28682b0b28682b06170b28682b0b26332b0b26332b0b26332b09183b26332b0619893b69183b26332b09380b26096b863b890b860b8)) = box11663_8_gram71_run0 := by decide +kernel

private theorem box11663_8_gram71_run : box11663_8_gram69_right.bind (run row11663Orientation.signs 30 0xb28682b032b0b28682b0b28682b06170b28682b0b26332b0b26332b0b26332b09183b26332b0619893b69183b26332b09380b26096b863b890b860b8) = box11663_8_gram71_run0 :=
  box11663_8_gram71_run0_eq

private def box11663_8_gram71_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_8_gram71_run0 0 0 0 11 (79381479311589) false).map Grid.toRows)
private def box11663_8_gram71_left : Option (Grid 12) := box11663_8_gram71_leftRows.map Grid.ofRows
private theorem box11663_8_gram71_left_eq : splitChild? row11663Orientation.signs box11663_8_gram71_run0 0 0 0 11 (79381479311589) false = box11663_8_gram71_left := by decide +kernel

private def box11663_8_gram71_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_8_gram71_run0 0 0 0 11 (79381479311589) true).map Grid.toRows)
private def box11663_8_gram71_right : Option (Grid 12) := box11663_8_gram71_rightRows.map Grid.ofRows
private theorem box11663_8_gram71_right_eq : splitChild? row11663Orientation.signs box11663_8_gram71_run0 0 0 0 11 (79381479311589) true = box11663_8_gram71_right := by decide +kernel

private def box11663_8_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_8_gram71_left.bind (run row11663Orientation.signs 10 0xb19891b681b681b961b9619891b681b361b3b130))).map Grid.toRows)
private def box11663_8_gram72_run0 : Option (Grid 12) := box11663_8_gram72_run0Rows.map Grid.ofRows
private theorem box11663_8_gram72_run0_eq : (box11663_8_gram71_left.bind (run row11663Orientation.signs 10 0xb19891b681b681b961b9619891b681b361b3b130)) = box11663_8_gram72_run0 := by decide +kernel

private theorem box11663_8_gram72_run : box11663_8_gram71_left.bind (run row11663Orientation.signs 10 0xb19891b681b681b961b9619891b681b361b3b130) = box11663_8_gram72_run0 :=
  box11663_8_gram72_run0_eq

def box11663_8_gram72 : Tree 12 := .close 10 0xb19891b681b681b961b9619891b681b361b3b130
private theorem box11663_8_gram72_checked : box11663_8_gram72.checkToFrom row11663Orientation.signs (fun _ => false) box11663_8_gram71_left = true :=
  Tree.checkToFrom_close_eq box11663_8_gram72_run (by decide +kernel)

private def box11663_8_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_8_gram71_right.bind (run row11663Orientation.signs 16 0x81b991b891b6613232b0213081b9619891b6b28681b3613282b032b0b1302130))).map Grid.toRows)
private def box11663_8_gram73_run0 : Option (Grid 12) := box11663_8_gram73_run0Rows.map Grid.ofRows
private theorem box11663_8_gram73_run0_eq : (box11663_8_gram71_right.bind (run row11663Orientation.signs 16 0x81b991b891b6613232b0213081b9619891b6b28681b3613282b032b0b1302130)) = box11663_8_gram73_run0 := by decide +kernel

private theorem box11663_8_gram73_run : box11663_8_gram71_right.bind (run row11663Orientation.signs 16 0x81b991b891b6613232b0213081b9619891b6b28681b3613282b032b0b1302130) = box11663_8_gram73_run0 :=
  box11663_8_gram73_run0_eq

def box11663_8_gram73 : Tree 12 := .close 16 0x81b991b891b6613232b0213081b9619891b6b28681b3613282b032b0b1302130
private theorem box11663_8_gram73_checked : box11663_8_gram73.checkToFrom row11663Orientation.signs (fun _ => false) box11663_8_gram71_right = true :=
  Tree.checkToFrom_close_eq box11663_8_gram73_run (by decide +kernel)

def box11663_8_gram71 : Tree 12 := .split 30 0xb28682b032b0b28682b0b28682b06170b28682b0b26332b0b26332b0b26332b09183b26332b0619893b69183b26332b09380b26096b863b890b860b8 0 11 (79381479311589) box11663_8_gram72 box11663_8_gram73
private theorem box11663_8_gram71_checked : box11663_8_gram71.checkToFrom row11663Orientation.signs (fun _ => false) box11663_8_gram69_right = true :=
  Tree.checkToFrom_split_eq box11663_8_gram71_run box11663_8_gram71_left_eq box11663_8_gram71_right_eq box11663_8_gram72_checked box11663_8_gram73_checked

def box11663_8_gram69 : Tree 12 := .split 4 0x76b381b370b3b130 8 11 (-91561698861648) box11663_8_gram70 box11663_8_gram71
private theorem box11663_8_gram69_checked : box11663_8_gram69.checkToFrom row11663Orientation.signs (fun _ => false) box11663_8_gram68_left = true :=
  Tree.checkToFrom_split_eq box11663_8_gram69_run box11663_8_gram69_left_eq box11663_8_gram69_right_eq box11663_8_gram70_checked box11663_8_gram71_checked

private def box11663_8_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_8_gram68_right.bind (run row11663Orientation.signs 10 0x619891839380b83090b881b361b380b3b830b130))).map Grid.toRows)
private def box11663_8_gram74_run0 : Option (Grid 12) := box11663_8_gram74_run0Rows.map Grid.ofRows
private theorem box11663_8_gram74_run0_eq : (box11663_8_gram68_right.bind (run row11663Orientation.signs 10 0x619891839380b83090b881b361b380b3b830b130)) = box11663_8_gram74_run0 := by decide +kernel

private theorem box11663_8_gram74_run : box11663_8_gram68_right.bind (run row11663Orientation.signs 10 0x619891839380b83090b881b361b380b3b830b130) = box11663_8_gram74_run0 :=
  box11663_8_gram74_run0_eq

private def box11663_8_gram74_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_8_gram74_run0 0 0 8 11 (-88687373620610) false).map Grid.toRows)
private def box11663_8_gram74_left : Option (Grid 12) := box11663_8_gram74_leftRows.map Grid.ofRows
private theorem box11663_8_gram74_left_eq : splitChild? row11663Orientation.signs box11663_8_gram74_run0 0 0 8 11 (-88687373620610) false = box11663_8_gram74_left := by decide +kernel

private def box11663_8_gram74_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_8_gram74_run0 0 0 8 11 (-88687373620610) true).map Grid.toRows)
private def box11663_8_gram74_right : Option (Grid 12) := box11663_8_gram74_rightRows.map Grid.ofRows
private theorem box11663_8_gram74_right_eq : splitChild? row11663Orientation.signs box11663_8_gram74_run0 0 0 8 11 (-88687373620610) true = box11663_8_gram74_right := by decide +kernel

private def box11663_8_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_8_gram74_left.bind (run row11663Orientation.signs 7 0x61b996b891b8b198619891b681b3))).map Grid.toRows)
private def box11663_8_gram75_run0 : Option (Grid 12) := box11663_8_gram75_run0Rows.map Grid.ofRows
private theorem box11663_8_gram75_run0_eq : (box11663_8_gram74_left.bind (run row11663Orientation.signs 7 0x61b996b891b8b198619891b681b3)) = box11663_8_gram75_run0 := by decide +kernel

private theorem box11663_8_gram75_run : box11663_8_gram74_left.bind (run row11663Orientation.signs 7 0x61b996b891b8b198619891b681b3) = box11663_8_gram75_run0 :=
  box11663_8_gram75_run0_eq

def box11663_8_gram75 : Tree 12 := .close 7 0x61b996b891b8b198619891b681b3
private theorem box11663_8_gram75_checked : box11663_8_gram75.checkToFrom row11663Orientation.signs (fun _ => false) box11663_8_gram74_left = true :=
  Tree.checkToFrom_close_eq box11663_8_gram75_run (by decide +kernel)

private def box11663_8_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_8_gram74_right.bind (run row11663Orientation.signs 18 0x9081803181b991b6b16363b061b9b198619860989031938091b891b696b893b890b880b3))).map Grid.toRows)
private def box11663_8_gram76_run0 : Option (Grid 12) := box11663_8_gram76_run0Rows.map Grid.ofRows
private theorem box11663_8_gram76_run0_eq : (box11663_8_gram74_right.bind (run row11663Orientation.signs 18 0x9081803181b991b6b16363b061b9b198619860989031938091b891b696b893b890b880b3)) = box11663_8_gram76_run0 := by decide +kernel

private theorem box11663_8_gram76_run : box11663_8_gram74_right.bind (run row11663Orientation.signs 18 0x9081803181b991b6b16363b061b9b198619860989031938091b891b696b893b890b880b3) = box11663_8_gram76_run0 :=
  box11663_8_gram76_run0_eq

def box11663_8_gram76 : Tree 12 := .close 18 0x9081803181b991b6b16363b061b9b198619860989031938091b891b696b893b890b880b3
private theorem box11663_8_gram76_checked : box11663_8_gram76.checkToFrom row11663Orientation.signs (fun _ => false) box11663_8_gram74_right = true :=
  Tree.checkToFrom_close_eq box11663_8_gram76_run (by decide +kernel)

def box11663_8_gram74 : Tree 12 := .split 10 0x619891839380b83090b881b361b380b3b830b130 8 11 (-88687373620610) box11663_8_gram75 box11663_8_gram76
private theorem box11663_8_gram74_checked : box11663_8_gram74.checkToFrom row11663Orientation.signs (fun _ => false) box11663_8_gram68_right = true :=
  Tree.checkToFrom_split_eq box11663_8_gram74_run box11663_8_gram74_left_eq box11663_8_gram74_right_eq box11663_8_gram75_checked box11663_8_gram76_checked

def box11663_8_gram68 : Tree 12 := .split 1 0x90b6 3 11 (91561698861648) box11663_8_gram69 box11663_8_gram74
theorem box11663_8_gram68_checked : box11663_8_gram68.checkToFrom row11663Orientation.signs (fun _ => false) box11663_8_gram67_left = true :=
  Tree.checkToFrom_split_eq box11663_8_gram68_run box11663_8_gram68_left_eq box11663_8_gram68_right_eq box11663_8_gram69_checked box11663_8_gram74_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
