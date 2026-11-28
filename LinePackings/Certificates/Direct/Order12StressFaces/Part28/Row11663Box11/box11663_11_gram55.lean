module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11663Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11663Box11.Bounds

/-! # Gram checks for row 11663 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box11663_11_gram55_run : box11663_11_gram54_left.bind (run row11663Orientation.signs 0 0x0) = box11663_11_gram54_left :=
  run_from_zero row11663Orientation.signs 0 box11663_11_gram54_left

private def box11663_11_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_11_gram54_left 0 0 8 11 (-70274246969372) false).map Grid.toRows)
private def box11663_11_gram55_left : Option (Grid 12) := box11663_11_gram55_leftRows.map Grid.ofRows
private theorem box11663_11_gram55_left_eq : splitChild? row11663Orientation.signs box11663_11_gram54_left 0 0 8 11 (-70274246969372) false = box11663_11_gram55_left := by decide +kernel

private def box11663_11_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_11_gram54_left 0 0 8 11 (-70274246969372) true).map Grid.toRows)
private def box11663_11_gram55_right : Option (Grid 12) := box11663_11_gram55_rightRows.map Grid.ofRows
private theorem box11663_11_gram55_right_eq : splitChild? row11663Orientation.signs box11663_11_gram54_left 0 0 8 11 (-70274246969372) true = box11663_11_gram55_right := by decide +kernel

private def box11663_11_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_11_gram55_left.bind (run row11663Orientation.signs 1 0x96b8))).map Grid.toRows)
private def box11663_11_gram56_run0 : Option (Grid 12) := box11663_11_gram56_run0Rows.map Grid.ofRows
private theorem box11663_11_gram56_run0_eq : (box11663_11_gram55_left.bind (run row11663Orientation.signs 1 0x96b8)) = box11663_11_gram56_run0 := by decide +kernel

private theorem box11663_11_gram56_run : box11663_11_gram55_left.bind (run row11663Orientation.signs 1 0x96b8) = box11663_11_gram56_run0 :=
  box11663_11_gram56_run0_eq

private def box11663_11_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_11_gram56_run0 0 0 0 11 (102297059168270) false).map Grid.toRows)
private def box11663_11_gram56_left : Option (Grid 12) := box11663_11_gram56_leftRows.map Grid.ofRows
private theorem box11663_11_gram56_left_eq : splitChild? row11663Orientation.signs box11663_11_gram56_run0 0 0 0 11 (102297059168270) false = box11663_11_gram56_left := by decide +kernel

private def box11663_11_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_11_gram56_run0 0 0 0 11 (102297059168270) true).map Grid.toRows)
private def box11663_11_gram56_right : Option (Grid 12) := box11663_11_gram56_rightRows.map Grid.ofRows
private theorem box11663_11_gram56_right_eq : splitChild? row11663Orientation.signs box11663_11_gram56_run0 0 0 0 11 (102297059168270) true = box11663_11_gram56_right := by decide +kernel

private def box11663_11_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_11_gram56_left.bind (run row11663Orientation.signs 1 0x90b6))).map Grid.toRows)
private def box11663_11_gram57_run0 : Option (Grid 12) := box11663_11_gram57_run0Rows.map Grid.ofRows
private theorem box11663_11_gram57_run0_eq : (box11663_11_gram56_left.bind (run row11663Orientation.signs 1 0x90b6)) = box11663_11_gram57_run0 := by decide +kernel

private theorem box11663_11_gram57_run : box11663_11_gram56_left.bind (run row11663Orientation.signs 1 0x90b6) = box11663_11_gram57_run0 :=
  box11663_11_gram57_run0_eq

private def box11663_11_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_11_gram57_run0 0 0 3 11 (48336613357174) false).map Grid.toRows)
private def box11663_11_gram57_left : Option (Grid 12) := box11663_11_gram57_leftRows.map Grid.ofRows
private theorem box11663_11_gram57_left_eq : splitChild? row11663Orientation.signs box11663_11_gram57_run0 0 0 3 11 (48336613357174) false = box11663_11_gram57_left := by decide +kernel

private def box11663_11_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_11_gram57_run0 0 0 3 11 (48336613357174) true).map Grid.toRows)
private def box11663_11_gram57_right : Option (Grid 12) := box11663_11_gram57_rightRows.map Grid.ofRows
private theorem box11663_11_gram57_right_eq : splitChild? row11663Orientation.signs box11663_11_gram57_run0 0 0 3 11 (48336613357174) true = box11663_11_gram57_right := by decide +kernel

private def box11663_11_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_11_gram57_left.bind (run row11663Orientation.signs 14 0x32b082b6b263b23032b0b26332b0b26332b0b23093b6b26332b0b130))).map Grid.toRows)
private def box11663_11_gram58_run0 : Option (Grid 12) := box11663_11_gram58_run0Rows.map Grid.ofRows
private theorem box11663_11_gram58_run0_eq : (box11663_11_gram57_left.bind (run row11663Orientation.signs 14 0x32b082b6b263b23032b0b26332b0b26332b0b23093b6b26332b0b130)) = box11663_11_gram58_run0 := by decide +kernel

private theorem box11663_11_gram58_run : box11663_11_gram57_left.bind (run row11663Orientation.signs 14 0x32b082b6b263b23032b0b26332b0b26332b0b23093b6b26332b0b130) = box11663_11_gram58_run0 :=
  box11663_11_gram58_run0_eq

private def box11663_11_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_11_gram58_run0 0 0 8 11 (-92663385251509) false).map Grid.toRows)
private def box11663_11_gram58_left : Option (Grid 12) := box11663_11_gram58_leftRows.map Grid.ofRows
private theorem box11663_11_gram58_left_eq : splitChild? row11663Orientation.signs box11663_11_gram58_run0 0 0 8 11 (-92663385251509) false = box11663_11_gram58_left := by decide +kernel

private def box11663_11_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_11_gram58_run0 0 0 8 11 (-92663385251509) true).map Grid.toRows)
private def box11663_11_gram58_right : Option (Grid 12) := box11663_11_gram58_rightRows.map Grid.ofRows
private theorem box11663_11_gram58_right_eq : splitChild? row11663Orientation.signs box11663_11_gram58_run0 0 0 8 11 (-92663385251509) true = box11663_11_gram58_right := by decide +kernel

private def box11663_11_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_11_gram58_left.bind (run row11663Orientation.signs 13 0x9231932132b02130928682b3918396b893b882b6b28682b381b3))).map Grid.toRows)
private def box11663_11_gram59_run0 : Option (Grid 12) := box11663_11_gram59_run0Rows.map Grid.ofRows
private theorem box11663_11_gram59_run0_eq : (box11663_11_gram58_left.bind (run row11663Orientation.signs 13 0x9231932132b02130928682b3918396b893b882b6b28682b381b3)) = box11663_11_gram59_run0 := by decide +kernel

private theorem box11663_11_gram59_run : box11663_11_gram58_left.bind (run row11663Orientation.signs 13 0x9231932132b02130928682b3918396b893b882b6b28682b381b3) = box11663_11_gram59_run0 :=
  box11663_11_gram59_run0_eq

def box11663_11_gram59 : Tree 12 := .close 13 0x9231932132b02130928682b3918396b893b882b6b28682b381b3
private theorem box11663_11_gram59_checked : box11663_11_gram59.checkToFrom row11663Orientation.signs (fun _ => false) box11663_11_gram58_left = true :=
  Tree.checkToFrom_close_eq box11663_11_gram59_run (by decide +kernel)

private def box11663_11_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_11_gram58_right.bind (run row11663Orientation.signs 32 0x60212130321061b921b9619860b3b263b192913261329231932132b0b23021306398928682b321939183b26332b0613093b893b6928682b3b263603232b096b863b8b28682b381b3))).map Grid.toRows)
private def box11663_11_gram60_run0 : Option (Grid 12) := box11663_11_gram60_run0Rows.map Grid.ofRows
private theorem box11663_11_gram60_run0_eq : (box11663_11_gram58_right.bind (run row11663Orientation.signs 32 0x60212130321061b921b9619860b3b263b192913261329231932132b0b23021306398928682b321939183b26332b0613093b893b6928682b3b263603232b096b863b8b28682b381b3)) = box11663_11_gram60_run0 := by decide +kernel

private def box11663_11_gram60_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_11_gram60_run0.bind (run row11663Orientation.signs 4 0x60212130321061b9))).map Grid.toRows)
private def box11663_11_gram60_run32 : Option (Grid 12) := box11663_11_gram60_run32Rows.map Grid.ofRows
private theorem box11663_11_gram60_run32_eq : (box11663_11_gram60_run0.bind (run row11663Orientation.signs 4 0x60212130321061b9)) = box11663_11_gram60_run32 := by decide +kernel

private theorem box11663_11_gram60_run : box11663_11_gram58_right.bind (run row11663Orientation.signs 36 0x60212130321061b921b9619860b3b263b192913261329231932132b0b23021306398928682b321939183b26332b0613093b893b6928682b3b263603232b096b863b8b28682b381b3) = box11663_11_gram60_run32 :=
  run_from_eq row11663Orientation.signs 32 4 0x60212130321061b921b9619860b3b263b192913261329231932132b0b23021306398928682b321939183b26332b0613093b893b6928682b3b263603232b096b863b8b28682b381b3 box11663_11_gram60_run0_eq (box11663_11_gram60_run32_eq)

def box11663_11_gram60 : Tree 12 := .close 36 0x60212130321061b921b9619860b3b263b192913261329231932132b0b23021306398928682b321939183b26332b0613093b893b6928682b3b263603232b096b863b8b28682b381b3
private theorem box11663_11_gram60_checked : box11663_11_gram60.checkToFrom row11663Orientation.signs (fun _ => false) box11663_11_gram58_right = true :=
  Tree.checkToFrom_close_eq box11663_11_gram60_run (by decide +kernel)

def box11663_11_gram58 : Tree 12 := .split 14 0x32b082b6b263b23032b0b26332b0b26332b0b23093b6b26332b0b130 8 11 (-92663385251509) box11663_11_gram59 box11663_11_gram60
private theorem box11663_11_gram58_checked : box11663_11_gram58.checkToFrom row11663Orientation.signs (fun _ => false) box11663_11_gram57_left = true :=
  Tree.checkToFrom_split_eq box11663_11_gram58_run box11663_11_gram58_left_eq box11663_11_gram58_right_eq box11663_11_gram59_checked box11663_11_gram60_checked

private def box11663_11_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_11_gram57_right.bind (run row11663Orientation.signs 17 0xb26332b0b26332b0b26332b0b26332b0b26332b0b26332b082b681b3b26332b0b130))).map Grid.toRows)
private def box11663_11_gram61_run0 : Option (Grid 12) := box11663_11_gram61_run0Rows.map Grid.ofRows
private theorem box11663_11_gram61_run0_eq : (box11663_11_gram57_right.bind (run row11663Orientation.signs 17 0xb26332b0b26332b0b26332b0b26332b0b26332b0b26332b082b681b3b26332b0b130)) = box11663_11_gram61_run0 := by decide +kernel

private theorem box11663_11_gram61_run : box11663_11_gram57_right.bind (run row11663Orientation.signs 17 0xb26332b0b26332b0b26332b0b26332b0b26332b0b26332b082b681b3b26332b0b130) = box11663_11_gram61_run0 :=
  box11663_11_gram61_run0_eq

private def box11663_11_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_11_gram61_run0 0 0 8 11 (-92663385251509) false).map Grid.toRows)
private def box11663_11_gram61_left : Option (Grid 12) := box11663_11_gram61_leftRows.map Grid.ofRows
private theorem box11663_11_gram61_left_eq : splitChild? row11663Orientation.signs box11663_11_gram61_run0 0 0 8 11 (-92663385251509) false = box11663_11_gram61_left := by decide +kernel

private def box11663_11_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_11_gram61_run0 0 0 8 11 (-92663385251509) true).map Grid.toRows)
private def box11663_11_gram61_right : Option (Grid 12) := box11663_11_gram61_rightRows.map Grid.ofRows
private theorem box11663_11_gram61_right_eq : splitChild? row11663Orientation.signs box11663_11_gram61_run0 0 0 8 11 (-92663385251509) true = box11663_11_gram61_right := by decide +kernel

private def box11663_11_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_11_gram61_left.bind (run row11663Orientation.signs 27 0x61b991b8b1986198613232b0213081b991b6b263613232b0213061989183b26332b09380613096b863b890b860b8b28681b3603282b0))).map Grid.toRows)
private def box11663_11_gram62_run0 : Option (Grid 12) := box11663_11_gram62_run0Rows.map Grid.ofRows
private theorem box11663_11_gram62_run0_eq : (box11663_11_gram61_left.bind (run row11663Orientation.signs 27 0x61b991b8b1986198613232b0213081b991b6b263613232b0213061989183b26332b09380613096b863b890b860b8b28681b3603282b0)) = box11663_11_gram62_run0 := by decide +kernel

private theorem box11663_11_gram62_run : box11663_11_gram61_left.bind (run row11663Orientation.signs 27 0x61b991b8b1986198613232b0213081b991b6b263613232b0213061989183b26332b09380613096b863b890b860b8b28681b3603282b0) = box11663_11_gram62_run0 :=
  box11663_11_gram62_run0_eq

def box11663_11_gram62 : Tree 12 := .close 27 0x61b991b8b1986198613232b0213081b991b6b263613232b0213061989183b26332b09380613096b863b890b860b8b28681b3603282b0
private theorem box11663_11_gram62_checked : box11663_11_gram62.checkToFrom row11663Orientation.signs (fun _ => false) box11663_11_gram61_left = true :=
  Tree.checkToFrom_close_eq box11663_11_gram62_run (by decide +kernel)

private def box11663_11_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_11_gram61_right.bind (run row11663Orientation.signs 23 0x9362963292319321213021b99286913232b082b992b6b263923121306398918332b093b893b6b263926396b863b8))).map Grid.toRows)
private def box11663_11_gram63_run0 : Option (Grid 12) := box11663_11_gram63_run0Rows.map Grid.ofRows
private theorem box11663_11_gram63_run0_eq : (box11663_11_gram61_right.bind (run row11663Orientation.signs 23 0x9362963292319321213021b99286913232b082b992b6b263923121306398918332b093b893b6b263926396b863b8)) = box11663_11_gram63_run0 := by decide +kernel

private theorem box11663_11_gram63_run : box11663_11_gram61_right.bind (run row11663Orientation.signs 23 0x9362963292319321213021b99286913232b082b992b6b263923121306398918332b093b893b6b263926396b863b8) = box11663_11_gram63_run0 :=
  box11663_11_gram63_run0_eq

def box11663_11_gram63 : Tree 12 := .close 23 0x9362963292319321213021b99286913232b082b992b6b263923121306398918332b093b893b6b263926396b863b8
private theorem box11663_11_gram63_checked : box11663_11_gram63.checkToFrom row11663Orientation.signs (fun _ => false) box11663_11_gram61_right = true :=
  Tree.checkToFrom_close_eq box11663_11_gram63_run (by decide +kernel)

def box11663_11_gram61 : Tree 12 := .split 17 0xb26332b0b26332b0b26332b0b26332b0b26332b0b26332b082b681b3b26332b0b130 8 11 (-92663385251509) box11663_11_gram62 box11663_11_gram63
private theorem box11663_11_gram61_checked : box11663_11_gram61.checkToFrom row11663Orientation.signs (fun _ => false) box11663_11_gram57_right = true :=
  Tree.checkToFrom_split_eq box11663_11_gram61_run box11663_11_gram61_left_eq box11663_11_gram61_right_eq box11663_11_gram62_checked box11663_11_gram63_checked

def box11663_11_gram57 : Tree 12 := .split 1 0x90b6 3 11 (48336613357174) box11663_11_gram58 box11663_11_gram61
private theorem box11663_11_gram57_checked : box11663_11_gram57.checkToFrom row11663Orientation.signs (fun _ => false) box11663_11_gram56_left = true :=
  Tree.checkToFrom_split_eq box11663_11_gram57_run box11663_11_gram57_left_eq box11663_11_gram57_right_eq box11663_11_gram58_checked box11663_11_gram61_checked

private def box11663_11_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_11_gram56_right.bind (run row11663Orientation.signs 6 0x32b0b26332b0b26332b0b230))).map Grid.toRows)
private def box11663_11_gram64_run0 : Option (Grid 12) := box11663_11_gram64_run0Rows.map Grid.ofRows
private theorem box11663_11_gram64_run0_eq : (box11663_11_gram56_right.bind (run row11663Orientation.signs 6 0x32b0b26332b0b26332b0b230)) = box11663_11_gram64_run0 := by decide +kernel

private theorem box11663_11_gram64_run : box11663_11_gram56_right.bind (run row11663Orientation.signs 6 0x32b0b26332b0b26332b0b230) = box11663_11_gram64_run0 :=
  box11663_11_gram64_run0_eq

private def box11663_11_gram64_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_11_gram64_run0 0 0 3 11 (48336613357174) false).map Grid.toRows)
private def box11663_11_gram64_left : Option (Grid 12) := box11663_11_gram64_leftRows.map Grid.ofRows
private theorem box11663_11_gram64_left_eq : splitChild? row11663Orientation.signs box11663_11_gram64_run0 0 0 3 11 (48336613357174) false = box11663_11_gram64_left := by decide +kernel

private def box11663_11_gram64_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_11_gram64_run0 0 0 3 11 (48336613357174) true).map Grid.toRows)
private def box11663_11_gram64_right : Option (Grid 12) := box11663_11_gram64_rightRows.map Grid.ofRows
private theorem box11663_11_gram64_right_eq : splitChild? row11663Orientation.signs box11663_11_gram64_run0 0 0 3 11 (48336613357174) true = box11663_11_gram64_right := by decide +kernel

private def box11663_11_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_11_gram64_left.bind (run row11663Orientation.signs 4 0xb32032b6b263b230))).map Grid.toRows)
private def box11663_11_gram65_run0 : Option (Grid 12) := box11663_11_gram65_run0Rows.map Grid.ofRows
private theorem box11663_11_gram65_run0_eq : (box11663_11_gram64_left.bind (run row11663Orientation.signs 4 0xb32032b6b263b230)) = box11663_11_gram65_run0 := by decide +kernel

private theorem box11663_11_gram65_run : box11663_11_gram64_left.bind (run row11663Orientation.signs 4 0xb32032b6b263b230) = box11663_11_gram65_run0 :=
  box11663_11_gram65_run0_eq

def box11663_11_gram65 : Tree 12 := .close 4 0xb32032b6b263b230
private theorem box11663_11_gram65_checked : box11663_11_gram65.checkToFrom row11663Orientation.signs (fun _ => false) box11663_11_gram64_left = true :=
  Tree.checkToFrom_close_eq box11663_11_gram65_run (by decide +kernel)

private def box11663_11_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_11_gram64_right.bind (run row11663Orientation.signs 12 0xb230213082b672b3b26372b032b070b3b26332b0b230b130))).map Grid.toRows)
private def box11663_11_gram66_run0 : Option (Grid 12) := box11663_11_gram66_run0Rows.map Grid.ofRows
private theorem box11663_11_gram66_run0_eq : (box11663_11_gram64_right.bind (run row11663Orientation.signs 12 0xb230213082b672b3b26372b032b070b3b26332b0b230b130)) = box11663_11_gram66_run0 := by decide +kernel

private theorem box11663_11_gram66_run : box11663_11_gram64_right.bind (run row11663Orientation.signs 12 0xb230213082b672b3b26372b032b070b3b26332b0b230b130) = box11663_11_gram66_run0 :=
  box11663_11_gram66_run0_eq

private def box11663_11_gram66_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_11_gram66_run0 0 0 8 11 (-92663385251509) false).map Grid.toRows)
private def box11663_11_gram66_left : Option (Grid 12) := box11663_11_gram66_leftRows.map Grid.ofRows
private theorem box11663_11_gram66_left_eq : splitChild? row11663Orientation.signs box11663_11_gram66_run0 0 0 8 11 (-92663385251509) false = box11663_11_gram66_left := by decide +kernel

private def box11663_11_gram66_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_11_gram66_run0 0 0 8 11 (-92663385251509) true).map Grid.toRows)
private def box11663_11_gram66_right : Option (Grid 12) := box11663_11_gram66_rightRows.map Grid.ofRows
private theorem box11663_11_gram66_right_eq : splitChild? row11663Orientation.signs box11663_11_gram66_run0 0 0 8 11 (-92663385251509) true = box11663_11_gram66_right := by decide +kernel

private def box11663_11_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_11_gram66_left.bind (run row11663Orientation.signs 28 0x61b991b8b198619896b3b1836132932181b991b8b1986198b132913281322130321092b691832183813232b0b28096b893b882b682b381b3))).map Grid.toRows)
private def box11663_11_gram67_run0 : Option (Grid 12) := box11663_11_gram67_run0Rows.map Grid.ofRows
private theorem box11663_11_gram67_run0_eq : (box11663_11_gram66_left.bind (run row11663Orientation.signs 28 0x61b991b8b198619896b3b1836132932181b991b8b1986198b132913281322130321092b691832183813232b0b28096b893b882b682b381b3)) = box11663_11_gram67_run0 := by decide +kernel

private theorem box11663_11_gram67_run : box11663_11_gram66_left.bind (run row11663Orientation.signs 28 0x61b991b8b198619896b3b1836132932181b991b8b1986198b132913281322130321092b691832183813232b0b28096b893b882b682b381b3) = box11663_11_gram67_run0 :=
  box11663_11_gram67_run0_eq

def box11663_11_gram67 : Tree 12 := .close 28 0x61b991b8b198619896b3b1836132932181b991b8b1986198b132913281322130321092b691832183813232b0b28096b893b882b682b381b3
private theorem box11663_11_gram67_checked : box11663_11_gram67.checkToFrom row11663Orientation.signs (fun _ => false) box11663_11_gram66_left = true :=
  Tree.checkToFrom_close_eq box11663_11_gram67_run (by decide +kernel)

private def box11663_11_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_11_gram66_right.bind (run row11663Orientation.signs 20 0x92b6b29692312130913232b0213093b893b692b6b2639172973232b096b863b892b892b6b28682b3))).map Grid.toRows)
private def box11663_11_gram68_run0 : Option (Grid 12) := box11663_11_gram68_run0Rows.map Grid.ofRows
private theorem box11663_11_gram68_run0_eq : (box11663_11_gram66_right.bind (run row11663Orientation.signs 20 0x92b6b29692312130913232b0213093b893b692b6b2639172973232b096b863b892b892b6b28682b3)) = box11663_11_gram68_run0 := by decide +kernel

private theorem box11663_11_gram68_run : box11663_11_gram66_right.bind (run row11663Orientation.signs 20 0x92b6b29692312130913232b0213093b893b692b6b2639172973232b096b863b892b892b6b28682b3) = box11663_11_gram68_run0 :=
  box11663_11_gram68_run0_eq

def box11663_11_gram68 : Tree 12 := .close 20 0x92b6b29692312130913232b0213093b893b692b6b2639172973232b096b863b892b892b6b28682b3
private theorem box11663_11_gram68_checked : box11663_11_gram68.checkToFrom row11663Orientation.signs (fun _ => false) box11663_11_gram66_right = true :=
  Tree.checkToFrom_close_eq box11663_11_gram68_run (by decide +kernel)

def box11663_11_gram66 : Tree 12 := .split 12 0xb230213082b672b3b26372b032b070b3b26332b0b230b130 8 11 (-92663385251509) box11663_11_gram67 box11663_11_gram68
private theorem box11663_11_gram66_checked : box11663_11_gram66.checkToFrom row11663Orientation.signs (fun _ => false) box11663_11_gram64_right = true :=
  Tree.checkToFrom_split_eq box11663_11_gram66_run box11663_11_gram66_left_eq box11663_11_gram66_right_eq box11663_11_gram67_checked box11663_11_gram68_checked

def box11663_11_gram64 : Tree 12 := .split 6 0x32b0b26332b0b26332b0b230 3 11 (48336613357174) box11663_11_gram65 box11663_11_gram66
private theorem box11663_11_gram64_checked : box11663_11_gram64.checkToFrom row11663Orientation.signs (fun _ => false) box11663_11_gram56_right = true :=
  Tree.checkToFrom_split_eq box11663_11_gram64_run box11663_11_gram64_left_eq box11663_11_gram64_right_eq box11663_11_gram65_checked box11663_11_gram66_checked

def box11663_11_gram56 : Tree 12 := .split 1 0x96b8 0 11 (102297059168270) box11663_11_gram57 box11663_11_gram64
private theorem box11663_11_gram56_checked : box11663_11_gram56.checkToFrom row11663Orientation.signs (fun _ => false) box11663_11_gram55_left = true :=
  Tree.checkToFrom_split_eq box11663_11_gram56_run box11663_11_gram56_left_eq box11663_11_gram56_right_eq box11663_11_gram57_checked box11663_11_gram64_checked

private def box11663_11_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_11_gram55_right.bind (run row11663Orientation.signs 5 0x96b8b89696b8b89696b8))).map Grid.toRows)
private def box11663_11_gram69_run0 : Option (Grid 12) := box11663_11_gram69_run0Rows.map Grid.ofRows
private theorem box11663_11_gram69_run0_eq : (box11663_11_gram55_right.bind (run row11663Orientation.signs 5 0x96b8b89696b8b89696b8)) = box11663_11_gram69_run0 := by decide +kernel

private theorem box11663_11_gram69_run : box11663_11_gram55_right.bind (run row11663Orientation.signs 5 0x96b8b89696b8b89696b8) = box11663_11_gram69_run0 :=
  box11663_11_gram69_run0_eq

def box11663_11_gram69 : Tree 12 := .close 5 0x96b8b89696b8b89696b8
private theorem box11663_11_gram69_checked : box11663_11_gram69.checkToFrom row11663Orientation.signs (fun _ => false) box11663_11_gram55_right = true :=
  Tree.checkToFrom_close_eq box11663_11_gram69_run (by decide +kernel)

def box11663_11_gram55 : Tree 12 := .split 0 0x0 8 11 (-70274246969372) box11663_11_gram56 box11663_11_gram69
theorem box11663_11_gram55_checked : box11663_11_gram55.checkToFrom row11663Orientation.signs (fun _ => false) box11663_11_gram54_left = true :=
  Tree.checkToFrom_split_eq box11663_11_gram55_run box11663_11_gram55_left_eq box11663_11_gram55_right_eq box11663_11_gram56_checked box11663_11_gram69_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
