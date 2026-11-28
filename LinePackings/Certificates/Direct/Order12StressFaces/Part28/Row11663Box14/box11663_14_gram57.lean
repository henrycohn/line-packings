module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11663Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11663Box14.Bounds

/-! # Gram checks for row 11663 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box11663_14_gram57_run : box11663_14_gram56_left.bind (run row11663Orientation.signs 0 0x0) = box11663_14_gram56_left :=
  run_from_zero row11663Orientation.signs 0 box11663_14_gram56_left

private def box11663_14_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_14_gram56_left 0 0 8 11 (-72029283308754) false).map Grid.toRows)
private def box11663_14_gram57_left : Option (Grid 12) := box11663_14_gram57_leftRows.map Grid.ofRows
private theorem box11663_14_gram57_left_eq : splitChild? row11663Orientation.signs box11663_14_gram56_left 0 0 8 11 (-72029283308754) false = box11663_14_gram57_left := by decide +kernel

private def box11663_14_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_14_gram56_left 0 0 8 11 (-72029283308754) true).map Grid.toRows)
private def box11663_14_gram57_right : Option (Grid 12) := box11663_14_gram57_rightRows.map Grid.ofRows
private theorem box11663_14_gram57_right_eq : splitChild? row11663Orientation.signs box11663_14_gram56_left 0 0 8 11 (-72029283308754) true = box11663_14_gram57_right := by decide +kernel

private def box11663_14_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_14_gram57_left.bind (run row11663Orientation.signs 1 0x96b8))).map Grid.toRows)
private def box11663_14_gram58_run0 : Option (Grid 12) := box11663_14_gram58_run0Rows.map Grid.ofRows
private theorem box11663_14_gram58_run0_eq : (box11663_14_gram57_left.bind (run row11663Orientation.signs 1 0x96b8)) = box11663_14_gram58_run0 := by decide +kernel

private theorem box11663_14_gram58_run : box11663_14_gram57_left.bind (run row11663Orientation.signs 1 0x96b8) = box11663_14_gram58_run0 :=
  box11663_14_gram58_run0_eq

private def box11663_14_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_14_gram58_run0 0 0 0 11 (107175707698616) false).map Grid.toRows)
private def box11663_14_gram58_left : Option (Grid 12) := box11663_14_gram58_leftRows.map Grid.ofRows
private theorem box11663_14_gram58_left_eq : splitChild? row11663Orientation.signs box11663_14_gram58_run0 0 0 0 11 (107175707698616) false = box11663_14_gram58_left := by decide +kernel

private def box11663_14_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_14_gram58_run0 0 0 0 11 (107175707698616) true).map Grid.toRows)
private def box11663_14_gram58_right : Option (Grid 12) := box11663_14_gram58_rightRows.map Grid.ofRows
private theorem box11663_14_gram58_right_eq : splitChild? row11663Orientation.signs box11663_14_gram58_run0 0 0 0 11 (107175707698616) true = box11663_14_gram58_right := by decide +kernel

private def box11663_14_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_14_gram58_left.bind (run row11663Orientation.signs 1 0x90b6))).map Grid.toRows)
private def box11663_14_gram59_run0 : Option (Grid 12) := box11663_14_gram59_run0Rows.map Grid.ofRows
private theorem box11663_14_gram59_run0_eq : (box11663_14_gram58_left.bind (run row11663Orientation.signs 1 0x90b6)) = box11663_14_gram59_run0 := by decide +kernel

private theorem box11663_14_gram59_run : box11663_14_gram58_left.bind (run row11663Orientation.signs 1 0x90b6) = box11663_14_gram59_run0 :=
  box11663_14_gram59_run0_eq

private def box11663_14_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_14_gram59_run0 0 0 3 11 (51347244694184) false).map Grid.toRows)
private def box11663_14_gram59_left : Option (Grid 12) := box11663_14_gram59_leftRows.map Grid.ofRows
private theorem box11663_14_gram59_left_eq : splitChild? row11663Orientation.signs box11663_14_gram59_run0 0 0 3 11 (51347244694184) false = box11663_14_gram59_left := by decide +kernel

private def box11663_14_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_14_gram59_run0 0 0 3 11 (51347244694184) true).map Grid.toRows)
private def box11663_14_gram59_right : Option (Grid 12) := box11663_14_gram59_rightRows.map Grid.ofRows
private theorem box11663_14_gram59_right_eq : splitChild? row11663Orientation.signs box11663_14_gram59_run0 0 0 3 11 (51347244694184) true = box11663_14_gram59_right := by decide +kernel

private def box11663_14_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_14_gram59_left.bind (run row11663Orientation.signs 3 0xb26332b0b130))).map Grid.toRows)
private def box11663_14_gram60_run0 : Option (Grid 12) := box11663_14_gram60_run0Rows.map Grid.ofRows
private theorem box11663_14_gram60_run0_eq : (box11663_14_gram59_left.bind (run row11663Orientation.signs 3 0xb26332b0b130)) = box11663_14_gram60_run0 := by decide +kernel

private theorem box11663_14_gram60_run : box11663_14_gram59_left.bind (run row11663Orientation.signs 3 0xb26332b0b130) = box11663_14_gram60_run0 :=
  box11663_14_gram60_run0_eq

private def box11663_14_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_14_gram60_run0 0 0 8 11 (-93654743833776) false).map Grid.toRows)
private def box11663_14_gram60_left : Option (Grid 12) := box11663_14_gram60_leftRows.map Grid.ofRows
private theorem box11663_14_gram60_left_eq : splitChild? row11663Orientation.signs box11663_14_gram60_run0 0 0 8 11 (-93654743833776) false = box11663_14_gram60_left := by decide +kernel

private def box11663_14_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_14_gram60_run0 0 0 8 11 (-93654743833776) true).map Grid.toRows)
private def box11663_14_gram60_right : Option (Grid 12) := box11663_14_gram60_rightRows.map Grid.ofRows
private theorem box11663_14_gram60_right_eq : splitChild? row11663Orientation.signs box11663_14_gram60_run0 0 0 8 11 (-93654743833776) true = box11663_14_gram60_right := by decide +kernel

private def box11663_14_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_14_gram60_left.bind (run row11663Orientation.signs 24 0x93212130321021b992b6b2639132923132b0b23021306398918393b893b692b6b26332b096b863b881b3b26332b0b230))).map Grid.toRows)
private def box11663_14_gram61_run0 : Option (Grid 12) := box11663_14_gram61_run0Rows.map Grid.ofRows
private theorem box11663_14_gram61_run0_eq : (box11663_14_gram60_left.bind (run row11663Orientation.signs 24 0x93212130321021b992b6b2639132923132b0b23021306398918393b893b692b6b26332b096b863b881b3b26332b0b230)) = box11663_14_gram61_run0 := by decide +kernel

private theorem box11663_14_gram61_run : box11663_14_gram60_left.bind (run row11663Orientation.signs 24 0x93212130321021b992b6b2639132923132b0b23021306398918393b893b692b6b26332b096b863b881b3b26332b0b230) = box11663_14_gram61_run0 :=
  box11663_14_gram61_run0_eq

def box11663_14_gram61 : Tree 12 := .close 24 0x93212130321021b992b6b2639132923132b0b23021306398918393b893b692b6b26332b096b863b881b3b26332b0b230
private theorem box11663_14_gram61_checked : box11663_14_gram61.checkToFrom row11663Orientation.signs (fun _ => false) box11663_14_gram60_left = true :=
  Tree.checkToFrom_close_eq box11663_14_gram61_run (by decide +kernel)

private def box11663_14_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_14_gram60_right.bind (run row11663Orientation.signs 32 0x63212130321061b921b991b6b192913261329231213061b921b96198928682b3b2639132923132b0213021b992b682b6b2639132923132b0b2302130639892869183b26332b093b893b682b3b26332b0613096b863b860b882b681b3b263603232b0b230))).map Grid.toRows)
private def box11663_14_gram62_run0 : Option (Grid 12) := box11663_14_gram62_run0Rows.map Grid.ofRows
private theorem box11663_14_gram62_run0_eq : (box11663_14_gram60_right.bind (run row11663Orientation.signs 32 0x63212130321061b921b991b6b192913261329231213061b921b96198928682b3b2639132923132b0213021b992b682b6b2639132923132b0b2302130639892869183b26332b093b893b682b3b26332b0613096b863b860b882b681b3b263603232b0b230)) = box11663_14_gram62_run0 := by decide +kernel

private def box11663_14_gram62_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_14_gram62_run0.bind (run row11663Orientation.signs 18 0x63212130321061b921b991b6b192913261329231213061b921b96198928682b3b2639132))).map Grid.toRows)
private def box11663_14_gram62_run32 : Option (Grid 12) := box11663_14_gram62_run32Rows.map Grid.ofRows
private theorem box11663_14_gram62_run32_eq : (box11663_14_gram62_run0.bind (run row11663Orientation.signs 18 0x63212130321061b921b991b6b192913261329231213061b921b96198928682b3b2639132)) = box11663_14_gram62_run32 := by decide +kernel

private theorem box11663_14_gram62_run : box11663_14_gram60_right.bind (run row11663Orientation.signs 50 0x63212130321061b921b991b6b192913261329231213061b921b96198928682b3b2639132923132b0213021b992b682b6b2639132923132b0b2302130639892869183b26332b093b893b682b3b26332b0613096b863b860b882b681b3b263603232b0b230) = box11663_14_gram62_run32 :=
  run_from_eq row11663Orientation.signs 32 18 0x63212130321061b921b991b6b192913261329231213061b921b96198928682b3b2639132923132b0213021b992b682b6b2639132923132b0b2302130639892869183b26332b093b893b682b3b26332b0613096b863b860b882b681b3b263603232b0b230 box11663_14_gram62_run0_eq (box11663_14_gram62_run32_eq)

def box11663_14_gram62 : Tree 12 := .close 50 0x63212130321061b921b991b6b192913261329231213061b921b96198928682b3b2639132923132b0213021b992b682b6b2639132923132b0b2302130639892869183b26332b093b893b682b3b26332b0613096b863b860b882b681b3b263603232b0b230
private theorem box11663_14_gram62_checked : box11663_14_gram62.checkToFrom row11663Orientation.signs (fun _ => false) box11663_14_gram60_right = true :=
  Tree.checkToFrom_close_eq box11663_14_gram62_run (by decide +kernel)

def box11663_14_gram60 : Tree 12 := .split 3 0xb26332b0b130 8 11 (-93654743833776) box11663_14_gram61 box11663_14_gram62
private theorem box11663_14_gram60_checked : box11663_14_gram60.checkToFrom row11663Orientation.signs (fun _ => false) box11663_14_gram59_left = true :=
  Tree.checkToFrom_split_eq box11663_14_gram60_run box11663_14_gram60_left_eq box11663_14_gram60_right_eq box11663_14_gram61_checked box11663_14_gram62_checked

private def box11663_14_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_14_gram59_right.bind (run row11663Orientation.signs 3 0x81b361b3b130))).map Grid.toRows)
private def box11663_14_gram63_run0 : Option (Grid 12) := box11663_14_gram63_run0Rows.map Grid.ofRows
private theorem box11663_14_gram63_run0_eq : (box11663_14_gram59_right.bind (run row11663Orientation.signs 3 0x81b361b3b130)) = box11663_14_gram63_run0 := by decide +kernel

private theorem box11663_14_gram63_run : box11663_14_gram59_right.bind (run row11663Orientation.signs 3 0x81b361b3b130) = box11663_14_gram63_run0 :=
  box11663_14_gram63_run0_eq

private def box11663_14_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_14_gram63_run0 0 0 8 11 (-93654743833776) false).map Grid.toRows)
private def box11663_14_gram63_left : Option (Grid 12) := box11663_14_gram63_leftRows.map Grid.ofRows
private theorem box11663_14_gram63_left_eq : splitChild? row11663Orientation.signs box11663_14_gram63_run0 0 0 8 11 (-93654743833776) false = box11663_14_gram63_left := by decide +kernel

private def box11663_14_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_14_gram63_run0 0 0 8 11 (-93654743833776) true).map Grid.toRows)
private def box11663_14_gram63_right : Option (Grid 12) := box11663_14_gram63_rightRows.map Grid.ofRows
private theorem box11663_14_gram63_right_eq : splitChild? row11663Orientation.signs box11663_14_gram63_run0 0 0 8 11 (-93654743833776) true = box11663_14_gram63_right := by decide +kernel

private def box11663_14_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_14_gram63_left.bind (run row11663Orientation.signs 20 0x61b861989183938090b880b6603232b0b26332b0b26332b0b26332b0b26096b893b863b860b881b3))).map Grid.toRows)
private def box11663_14_gram64_run0 : Option (Grid 12) := box11663_14_gram64_run0Rows.map Grid.ofRows
private theorem box11663_14_gram64_run0_eq : (box11663_14_gram63_left.bind (run row11663Orientation.signs 20 0x61b861989183938090b880b6603232b0b26332b0b26332b0b26332b0b26096b893b863b860b881b3)) = box11663_14_gram64_run0 := by decide +kernel

private theorem box11663_14_gram64_run : box11663_14_gram63_left.bind (run row11663Orientation.signs 20 0x61b861989183938090b880b6603232b0b26332b0b26332b0b26332b0b26096b893b863b860b881b3) = box11663_14_gram64_run0 :=
  box11663_14_gram64_run0_eq

private def box11663_14_gram64_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_14_gram64_run0 0 0 0 11 (90150088691301) false).map Grid.toRows)
private def box11663_14_gram64_left : Option (Grid 12) := box11663_14_gram64_leftRows.map Grid.ofRows
private theorem box11663_14_gram64_left_eq : splitChild? row11663Orientation.signs box11663_14_gram64_run0 0 0 0 11 (90150088691301) false = box11663_14_gram64_left := by decide +kernel

private def box11663_14_gram64_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_14_gram64_run0 0 0 0 11 (90150088691301) true).map Grid.toRows)
private def box11663_14_gram64_right : Option (Grid 12) := box11663_14_gram64_rightRows.map Grid.ofRows
private theorem box11663_14_gram64_right_eq : splitChild? row11663Orientation.signs box11663_14_gram64_run0 0 0 0 11 (90150088691301) true = box11663_14_gram64_right := by decide +kernel

private def box11663_14_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_14_gram64_left.bind (run row11663Orientation.signs 6 0x81b991b891b681b361b3b130))).map Grid.toRows)
private def box11663_14_gram65_run0 : Option (Grid 12) := box11663_14_gram65_run0Rows.map Grid.ofRows
private theorem box11663_14_gram65_run0_eq : (box11663_14_gram64_left.bind (run row11663Orientation.signs 6 0x81b991b891b681b361b3b130)) = box11663_14_gram65_run0 := by decide +kernel

private theorem box11663_14_gram65_run : box11663_14_gram64_left.bind (run row11663Orientation.signs 6 0x81b991b891b681b361b3b130) = box11663_14_gram65_run0 :=
  box11663_14_gram65_run0_eq

def box11663_14_gram65 : Tree 12 := .close 6 0x81b991b891b681b361b3b130
private theorem box11663_14_gram65_checked : box11663_14_gram65.checkToFrom row11663Orientation.signs (fun _ => false) box11663_14_gram64_left = true :=
  Tree.checkToFrom_close_eq box11663_14_gram65_run (by decide +kernel)

private def box11663_14_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_14_gram64_right.bind (run row11663Orientation.signs 20 0x809440939381438190814081843190318031938081b991b890b891b680b681b3613232b0b1302130))).map Grid.toRows)
private def box11663_14_gram66_run0 : Option (Grid 12) := box11663_14_gram66_run0Rows.map Grid.ofRows
private theorem box11663_14_gram66_run0_eq : (box11663_14_gram64_right.bind (run row11663Orientation.signs 20 0x809440939381438190814081843190318031938081b991b890b891b680b681b3613232b0b1302130)) = box11663_14_gram66_run0 := by decide +kernel

private theorem box11663_14_gram66_run : box11663_14_gram64_right.bind (run row11663Orientation.signs 20 0x809440939381438190814081843190318031938081b991b890b891b680b681b3613232b0b1302130) = box11663_14_gram66_run0 :=
  box11663_14_gram66_run0_eq

def box11663_14_gram66 : Tree 12 := .close 20 0x809440939381438190814081843190318031938081b991b890b891b680b681b3613232b0b1302130
private theorem box11663_14_gram66_checked : box11663_14_gram66.checkToFrom row11663Orientation.signs (fun _ => false) box11663_14_gram64_right = true :=
  Tree.checkToFrom_close_eq box11663_14_gram66_run (by decide +kernel)

def box11663_14_gram64 : Tree 12 := .split 20 0x61b861989183938090b880b6603232b0b26332b0b26332b0b26332b0b26096b893b863b860b881b3 0 11 (90150088691301) box11663_14_gram65 box11663_14_gram66
private theorem box11663_14_gram64_checked : box11663_14_gram64.checkToFrom row11663Orientation.signs (fun _ => false) box11663_14_gram63_left = true :=
  Tree.checkToFrom_split_eq box11663_14_gram64_run box11663_14_gram64_left_eq box11663_14_gram64_right_eq box11663_14_gram65_checked box11663_14_gram66_checked

private def box11663_14_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_14_gram63_right.bind (run row11663Orientation.signs 19 0x92b6b263913232b0213092b6b26332b0b26332b0b26332b09183b26332b093b696b893b863b8))).map Grid.toRows)
private def box11663_14_gram67_run0 : Option (Grid 12) := box11663_14_gram67_run0Rows.map Grid.ofRows
private theorem box11663_14_gram67_run0_eq : (box11663_14_gram63_right.bind (run row11663Orientation.signs 19 0x92b6b263913232b0213092b6b26332b0b26332b0b26332b09183b26332b093b696b893b863b8)) = box11663_14_gram67_run0 := by decide +kernel

private theorem box11663_14_gram67_run : box11663_14_gram63_right.bind (run row11663Orientation.signs 19 0x92b6b263913232b0213092b6b26332b0b26332b0b26332b09183b26332b093b696b893b863b8) = box11663_14_gram67_run0 :=
  box11663_14_gram67_run0_eq

private def box11663_14_gram67_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_14_gram67_run0 0 0 0 11 (90150088691301) false).map Grid.toRows)
private def box11663_14_gram67_left : Option (Grid 12) := box11663_14_gram67_leftRows.map Grid.ofRows
private theorem box11663_14_gram67_left_eq : splitChild? row11663Orientation.signs box11663_14_gram67_run0 0 0 0 11 (90150088691301) false = box11663_14_gram67_left := by decide +kernel

private def box11663_14_gram67_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_14_gram67_run0 0 0 0 11 (90150088691301) true).map Grid.toRows)
private def box11663_14_gram67_right : Option (Grid 12) := box11663_14_gram67_rightRows.map Grid.ofRows
private theorem box11663_14_gram67_right_eq : splitChild? row11663Orientation.signs box11663_14_gram67_run0 0 0 0 11 (90150088691301) true = box11663_14_gram67_right := by decide +kernel

private def box11663_14_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_14_gram67_left.bind (run row11663Orientation.signs 19 0x81b991b891b6613232b081b9619891b6b2636132213081b9619881b39132923132b0b1302130))).map Grid.toRows)
private def box11663_14_gram68_run0 : Option (Grid 12) := box11663_14_gram68_run0Rows.map Grid.ofRows
private theorem box11663_14_gram68_run0_eq : (box11663_14_gram67_left.bind (run row11663Orientation.signs 19 0x81b991b891b6613232b081b9619891b6b2636132213081b9619881b39132923132b0b1302130)) = box11663_14_gram68_run0 := by decide +kernel

private theorem box11663_14_gram68_run : box11663_14_gram67_left.bind (run row11663Orientation.signs 19 0x81b991b891b6613232b081b9619891b6b2636132213081b9619881b39132923132b0b1302130) = box11663_14_gram68_run0 :=
  box11663_14_gram68_run0_eq

def box11663_14_gram68 : Tree 12 := .close 19 0x81b991b891b6613232b081b9619891b6b2636132213081b9619881b39132923132b0b1302130
private theorem box11663_14_gram68_checked : box11663_14_gram68.checkToFrom row11663Orientation.signs (fun _ => false) box11663_14_gram67_left = true :=
  Tree.checkToFrom_close_eq box11663_14_gram68_run (by decide +kernel)

private def box11663_14_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_14_gram67_right.bind (run row11663Orientation.signs 11 0x619892b6b2639132923132b0213092b6b26332b0b230))).map Grid.toRows)
private def box11663_14_gram69_run0 : Option (Grid 12) := box11663_14_gram69_run0Rows.map Grid.ofRows
private theorem box11663_14_gram69_run0_eq : (box11663_14_gram67_right.bind (run row11663Orientation.signs 11 0x619892b6b2639132923132b0213092b6b26332b0b230)) = box11663_14_gram69_run0 := by decide +kernel

private theorem box11663_14_gram69_run : box11663_14_gram67_right.bind (run row11663Orientation.signs 11 0x619892b6b2639132923132b0213092b6b26332b0b230) = box11663_14_gram69_run0 :=
  box11663_14_gram69_run0_eq

private def box11663_14_gram69_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_14_gram69_run0 0 0 3 11 (62631685911921) false).map Grid.toRows)
private def box11663_14_gram69_left : Option (Grid 12) := box11663_14_gram69_leftRows.map Grid.ofRows
private theorem box11663_14_gram69_left_eq : splitChild? row11663Orientation.signs box11663_14_gram69_run0 0 0 3 11 (62631685911921) false = box11663_14_gram69_left := by decide +kernel

private def box11663_14_gram69_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_14_gram69_run0 0 0 3 11 (62631685911921) true).map Grid.toRows)
private def box11663_14_gram69_right : Option (Grid 12) := box11663_14_gram69_rightRows.map Grid.ofRows
private theorem box11663_14_gram69_right_eq : splitChild? row11663Orientation.signs box11663_14_gram69_run0 0 0 3 11 (62631685911921) true = box11663_14_gram69_right := by decide +kernel

private def box11663_14_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_14_gram69_left.bind (run row11663Orientation.signs 13 0x9321213021b993b892b691b6b28682b361b3b26332b0b230b130))).map Grid.toRows)
private def box11663_14_gram70_run0 : Option (Grid 12) := box11663_14_gram70_run0Rows.map Grid.ofRows
private theorem box11663_14_gram70_run0_eq : (box11663_14_gram69_left.bind (run row11663Orientation.signs 13 0x9321213021b993b892b691b6b28682b361b3b26332b0b230b130)) = box11663_14_gram70_run0 := by decide +kernel

private theorem box11663_14_gram70_run : box11663_14_gram69_left.bind (run row11663Orientation.signs 13 0x9321213021b993b892b691b6b28682b361b3b26332b0b230b130) = box11663_14_gram70_run0 :=
  box11663_14_gram70_run0_eq

def box11663_14_gram70 : Tree 12 := .close 13 0x9321213021b993b892b691b6b28682b361b3b26332b0b230b130
private theorem box11663_14_gram70_checked : box11663_14_gram70.checkToFrom row11663Orientation.signs (fun _ => false) box11663_14_gram69_left = true :=
  Tree.checkToFrom_close_eq box11663_14_gram70_run (by decide +kernel)

private def box11663_14_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_14_gram69_right.bind (run row11663Orientation.signs 13 0x63929362963292319321213021b993b891b661b3613232b0b130))).map Grid.toRows)
private def box11663_14_gram71_run0 : Option (Grid 12) := box11663_14_gram71_run0Rows.map Grid.ofRows
private theorem box11663_14_gram71_run0_eq : (box11663_14_gram69_right.bind (run row11663Orientation.signs 13 0x63929362963292319321213021b993b891b661b3613232b0b130)) = box11663_14_gram71_run0 := by decide +kernel

private theorem box11663_14_gram71_run : box11663_14_gram69_right.bind (run row11663Orientation.signs 13 0x63929362963292319321213021b993b891b661b3613232b0b130) = box11663_14_gram71_run0 :=
  box11663_14_gram71_run0_eq

def box11663_14_gram71 : Tree 12 := .close 13 0x63929362963292319321213021b993b891b661b3613232b0b130
private theorem box11663_14_gram71_checked : box11663_14_gram71.checkToFrom row11663Orientation.signs (fun _ => false) box11663_14_gram69_right = true :=
  Tree.checkToFrom_close_eq box11663_14_gram71_run (by decide +kernel)

def box11663_14_gram69 : Tree 12 := .split 11 0x619892b6b2639132923132b0213092b6b26332b0b230 3 11 (62631685911921) box11663_14_gram70 box11663_14_gram71
private theorem box11663_14_gram69_checked : box11663_14_gram69.checkToFrom row11663Orientation.signs (fun _ => false) box11663_14_gram67_right = true :=
  Tree.checkToFrom_split_eq box11663_14_gram69_run box11663_14_gram69_left_eq box11663_14_gram69_right_eq box11663_14_gram70_checked box11663_14_gram71_checked

def box11663_14_gram67 : Tree 12 := .split 19 0x92b6b263913232b0213092b6b26332b0b26332b0b26332b09183b26332b093b696b893b863b8 0 11 (90150088691301) box11663_14_gram68 box11663_14_gram69
private theorem box11663_14_gram67_checked : box11663_14_gram67.checkToFrom row11663Orientation.signs (fun _ => false) box11663_14_gram63_right = true :=
  Tree.checkToFrom_split_eq box11663_14_gram67_run box11663_14_gram67_left_eq box11663_14_gram67_right_eq box11663_14_gram68_checked box11663_14_gram69_checked

def box11663_14_gram63 : Tree 12 := .split 3 0x81b361b3b130 8 11 (-93654743833776) box11663_14_gram64 box11663_14_gram67
private theorem box11663_14_gram63_checked : box11663_14_gram63.checkToFrom row11663Orientation.signs (fun _ => false) box11663_14_gram59_right = true :=
  Tree.checkToFrom_split_eq box11663_14_gram63_run box11663_14_gram63_left_eq box11663_14_gram63_right_eq box11663_14_gram64_checked box11663_14_gram67_checked

def box11663_14_gram59 : Tree 12 := .split 1 0x90b6 3 11 (51347244694184) box11663_14_gram60 box11663_14_gram63
private theorem box11663_14_gram59_checked : box11663_14_gram59.checkToFrom row11663Orientation.signs (fun _ => false) box11663_14_gram58_left = true :=
  Tree.checkToFrom_split_eq box11663_14_gram59_run box11663_14_gram59_left_eq box11663_14_gram59_right_eq box11663_14_gram60_checked box11663_14_gram63_checked

private def box11663_14_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_14_gram58_right.bind (run row11663Orientation.signs 9 0xb26332b0b26332b0b26332b0b26332b0b230))).map Grid.toRows)
private def box11663_14_gram72_run0 : Option (Grid 12) := box11663_14_gram72_run0Rows.map Grid.ofRows
private theorem box11663_14_gram72_run0_eq : (box11663_14_gram58_right.bind (run row11663Orientation.signs 9 0xb26332b0b26332b0b26332b0b26332b0b230)) = box11663_14_gram72_run0 := by decide +kernel

private theorem box11663_14_gram72_run : box11663_14_gram58_right.bind (run row11663Orientation.signs 9 0xb26332b0b26332b0b26332b0b26332b0b230) = box11663_14_gram72_run0 :=
  box11663_14_gram72_run0_eq

private def box11663_14_gram72_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_14_gram72_run0 0 0 3 11 (51347244694184) false).map Grid.toRows)
private def box11663_14_gram72_left : Option (Grid 12) := box11663_14_gram72_leftRows.map Grid.ofRows
private theorem box11663_14_gram72_left_eq : splitChild? row11663Orientation.signs box11663_14_gram72_run0 0 0 3 11 (51347244694184) false = box11663_14_gram72_left := by decide +kernel

private def box11663_14_gram72_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_14_gram72_run0 0 0 3 11 (51347244694184) true).map Grid.toRows)
private def box11663_14_gram72_right : Option (Grid 12) := box11663_14_gram72_rightRows.map Grid.ofRows
private theorem box11663_14_gram72_right_eq : splitChild? row11663Orientation.signs box11663_14_gram72_run0 0 0 3 11 (51347244694184) true = box11663_14_gram72_right := by decide +kernel

private def box11663_14_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_14_gram72_left.bind (run row11663Orientation.signs 32 0x81b991b8b19881b3b1839183b832813232b0b230b1302130b32093b893b682b682b381b321b3b28381b2b832b13232b02130b32082b682b321b3b28332b0b230b130b32082b6b28332b0b23082b682b3b26332b0b230b26332b0b230b26332b0b230))).map Grid.toRows)
private def box11663_14_gram73_run0 : Option (Grid 12) := box11663_14_gram73_run0Rows.map Grid.ofRows
private theorem box11663_14_gram73_run0_eq : (box11663_14_gram72_left.bind (run row11663Orientation.signs 32 0x81b991b8b19881b3b1839183b832813232b0b230b1302130b32093b893b682b682b381b321b3b28381b2b832b13232b02130b32082b682b321b3b28332b0b230b130b32082b6b28332b0b23082b682b3b26332b0b230b26332b0b230b26332b0b230)) = box11663_14_gram73_run0 := by decide +kernel

private def box11663_14_gram73_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_14_gram73_run0.bind (run row11663Orientation.signs 17 0x81b991b8b19881b3b1839183b832813232b0b230b1302130b32093b893b682b682b3))).map Grid.toRows)
private def box11663_14_gram73_run32 : Option (Grid 12) := box11663_14_gram73_run32Rows.map Grid.ofRows
private theorem box11663_14_gram73_run32_eq : (box11663_14_gram73_run0.bind (run row11663Orientation.signs 17 0x81b991b8b19881b3b1839183b832813232b0b230b1302130b32093b893b682b682b3)) = box11663_14_gram73_run32 := by decide +kernel

private theorem box11663_14_gram73_run : box11663_14_gram72_left.bind (run row11663Orientation.signs 49 0x81b991b8b19881b3b1839183b832813232b0b230b1302130b32093b893b682b682b381b321b3b28381b2b832b13232b02130b32082b682b321b3b28332b0b230b130b32082b6b28332b0b23082b682b3b26332b0b230b26332b0b230b26332b0b230) = box11663_14_gram73_run32 :=
  run_from_eq row11663Orientation.signs 32 17 0x81b991b8b19881b3b1839183b832813232b0b230b1302130b32093b893b682b682b381b321b3b28381b2b832b13232b02130b32082b682b321b3b28332b0b230b130b32082b6b28332b0b23082b682b3b26332b0b230b26332b0b230b26332b0b230 box11663_14_gram73_run0_eq (box11663_14_gram73_run32_eq)

def box11663_14_gram73 : Tree 12 := .close 49 0x81b991b8b19881b3b1839183b832813232b0b230b1302130b32093b893b682b682b381b321b3b28381b2b832b13232b02130b32082b682b321b3b28332b0b230b130b32082b6b28332b0b23082b682b3b26332b0b230b26332b0b230b26332b0b230
private theorem box11663_14_gram73_checked : box11663_14_gram73.checkToFrom row11663Orientation.signs (fun _ => false) box11663_14_gram72_left = true :=
  Tree.checkToFrom_close_eq box11663_14_gram73_run (by decide +kernel)

private def box11663_14_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_14_gram72_right.bind (run row11663Orientation.signs 4 0x60b36032b230b130))).map Grid.toRows)
private def box11663_14_gram74_run0 : Option (Grid 12) := box11663_14_gram74_run0Rows.map Grid.ofRows
private theorem box11663_14_gram74_run0_eq : (box11663_14_gram72_right.bind (run row11663Orientation.signs 4 0x60b36032b230b130)) = box11663_14_gram74_run0 := by decide +kernel

private theorem box11663_14_gram74_run : box11663_14_gram72_right.bind (run row11663Orientation.signs 4 0x60b36032b230b130) = box11663_14_gram74_run0 :=
  box11663_14_gram74_run0_eq

private def box11663_14_gram74_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_14_gram74_run0 0 0 8 11 (-93654743833776) false).map Grid.toRows)
private def box11663_14_gram74_left : Option (Grid 12) := box11663_14_gram74_leftRows.map Grid.ofRows
private theorem box11663_14_gram74_left_eq : splitChild? row11663Orientation.signs box11663_14_gram74_run0 0 0 8 11 (-93654743833776) false = box11663_14_gram74_left := by decide +kernel

private def box11663_14_gram74_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_14_gram74_run0 0 0 8 11 (-93654743833776) true).map Grid.toRows)
private def box11663_14_gram74_right : Option (Grid 12) := box11663_14_gram74_rightRows.map Grid.ofRows
private theorem box11663_14_gram74_right_eq : splitChild? row11663Orientation.signs box11663_14_gram74_run0 0 0 8 11 (-93654743833776) true = box11663_14_gram74_right := by decide +kernel

private def box11663_14_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_14_gram74_left.bind (run row11663Orientation.signs 14 0x61b8619891832183813232b0b2808130213082b680b681b3b26332b0))).map Grid.toRows)
private def box11663_14_gram75_run0 : Option (Grid 12) := box11663_14_gram75_run0Rows.map Grid.ofRows
private theorem box11663_14_gram75_run0_eq : (box11663_14_gram74_left.bind (run row11663Orientation.signs 14 0x61b8619891832183813232b0b2808130213082b680b681b3b26332b0)) = box11663_14_gram75_run0 := by decide +kernel

private theorem box11663_14_gram75_run : box11663_14_gram74_left.bind (run row11663Orientation.signs 14 0x61b8619891832183813232b0b2808130213082b680b681b3b26332b0) = box11663_14_gram75_run0 :=
  box11663_14_gram75_run0_eq

private def box11663_14_gram75_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_14_gram75_run0 0 0 0 11 (124201326705931) false).map Grid.toRows)
private def box11663_14_gram75_left : Option (Grid 12) := box11663_14_gram75_leftRows.map Grid.ofRows
private theorem box11663_14_gram75_left_eq : splitChild? row11663Orientation.signs box11663_14_gram75_run0 0 0 0 11 (124201326705931) false = box11663_14_gram75_left := by decide +kernel

private def box11663_14_gram75_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_14_gram75_run0 0 0 0 11 (124201326705931) true).map Grid.toRows)
private def box11663_14_gram75_right : Option (Grid 12) := box11663_14_gram75_rightRows.map Grid.ofRows
private theorem box11663_14_gram75_right_eq : splitChild? row11663Orientation.signs box11663_14_gram75_run0 0 0 0 11 (124201326705931) true = box11663_14_gram75_right := by decide +kernel

private def box11663_14_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_14_gram75_left.bind (run row11663Orientation.signs 8 0x81b991b891b68132613232b0b280b130))).map Grid.toRows)
private def box11663_14_gram76_run0 : Option (Grid 12) := box11663_14_gram76_run0Rows.map Grid.ofRows
private theorem box11663_14_gram76_run0_eq : (box11663_14_gram75_left.bind (run row11663Orientation.signs 8 0x81b991b891b68132613232b0b280b130)) = box11663_14_gram76_run0 := by decide +kernel

private theorem box11663_14_gram76_run : box11663_14_gram75_left.bind (run row11663Orientation.signs 8 0x81b991b891b68132613232b0b280b130) = box11663_14_gram76_run0 :=
  box11663_14_gram76_run0_eq

def box11663_14_gram76 : Tree 12 := .close 8 0x81b991b891b68132613232b0b280b130
private theorem box11663_14_gram76_checked : box11663_14_gram76.checkToFrom row11663Orientation.signs (fun _ => false) box11663_14_gram75_left = true :=
  Tree.checkToFrom_close_eq box11663_14_gram76_run (by decide +kernel)

private def box11663_14_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_14_gram75_right.bind (run row11663Orientation.signs 6 0xb32032b882b6b28682b0b230))).map Grid.toRows)
private def box11663_14_gram77_run0 : Option (Grid 12) := box11663_14_gram77_run0Rows.map Grid.ofRows
private theorem box11663_14_gram77_run0_eq : (box11663_14_gram75_right.bind (run row11663Orientation.signs 6 0xb32032b882b6b28682b0b230)) = box11663_14_gram77_run0 := by decide +kernel

private theorem box11663_14_gram77_run : box11663_14_gram75_right.bind (run row11663Orientation.signs 6 0xb32032b882b6b28682b0b230) = box11663_14_gram77_run0 :=
  box11663_14_gram77_run0_eq

def box11663_14_gram77 : Tree 12 := .close 6 0xb32032b882b6b28682b0b230
private theorem box11663_14_gram77_checked : box11663_14_gram77.checkToFrom row11663Orientation.signs (fun _ => false) box11663_14_gram75_right = true :=
  Tree.checkToFrom_close_eq box11663_14_gram77_run (by decide +kernel)

def box11663_14_gram75 : Tree 12 := .split 14 0x61b8619891832183813232b0b2808130213082b680b681b3b26332b0 0 11 (124201326705931) box11663_14_gram76 box11663_14_gram77
private theorem box11663_14_gram75_checked : box11663_14_gram75.checkToFrom row11663Orientation.signs (fun _ => false) box11663_14_gram74_left = true :=
  Tree.checkToFrom_split_eq box11663_14_gram75_run box11663_14_gram75_left_eq box11663_14_gram75_right_eq box11663_14_gram76_checked box11663_14_gram77_checked

private def box11663_14_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_14_gram74_right.bind (run row11663Orientation.signs 17 0x82b6213092b6b26332b0b2306130b26332b0b26332b093b6b26332b096b893b863b8))).map Grid.toRows)
private def box11663_14_gram78_run0 : Option (Grid 12) := box11663_14_gram78_run0Rows.map Grid.ofRows
private theorem box11663_14_gram78_run0_eq : (box11663_14_gram74_right.bind (run row11663Orientation.signs 17 0x82b6213092b6b26332b0b2306130b26332b0b26332b093b6b26332b096b893b863b8)) = box11663_14_gram78_run0 := by decide +kernel

private theorem box11663_14_gram78_run : box11663_14_gram74_right.bind (run row11663Orientation.signs 17 0x82b6213092b6b26332b0b2306130b26332b0b26332b093b6b26332b096b893b863b8) = box11663_14_gram78_run0 :=
  box11663_14_gram78_run0_eq

private def box11663_14_gram78_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_14_gram78_run0 0 0 0 11 (124201326705931) false).map Grid.toRows)
private def box11663_14_gram78_left : Option (Grid 12) := box11663_14_gram78_leftRows.map Grid.ofRows
private theorem box11663_14_gram78_left_eq : splitChild? row11663Orientation.signs box11663_14_gram78_run0 0 0 0 11 (124201326705931) false = box11663_14_gram78_left := by decide +kernel

private def box11663_14_gram78_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_14_gram78_run0 0 0 0 11 (124201326705931) true).map Grid.toRows)
private def box11663_14_gram78_right : Option (Grid 12) := box11663_14_gram78_rightRows.map Grid.ofRows
private theorem box11663_14_gram78_right_eq : splitChild? row11663Orientation.signs box11663_14_gram78_run0 0 0 0 11 (124201326705931) true = box11663_14_gram78_right := by decide +kernel

private def box11663_14_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_14_gram78_left.bind (run row11663Orientation.signs 25 0x93b8b89696b393216321213061b921b991b86198928682b381326132923132b0b230213082b381b321b3b263913232b0b130))).map Grid.toRows)
private def box11663_14_gram79_run0 : Option (Grid 12) := box11663_14_gram79_run0Rows.map Grid.ofRows
private theorem box11663_14_gram79_run0_eq : (box11663_14_gram78_left.bind (run row11663Orientation.signs 25 0x93b8b89696b393216321213061b921b991b86198928682b381326132923132b0b230213082b381b321b3b263913232b0b130)) = box11663_14_gram79_run0 := by decide +kernel

private theorem box11663_14_gram79_run : box11663_14_gram78_left.bind (run row11663Orientation.signs 25 0x93b8b89696b393216321213061b921b991b86198928682b381326132923132b0b230213082b381b321b3b263913232b0b130) = box11663_14_gram79_run0 :=
  box11663_14_gram79_run0_eq

def box11663_14_gram79 : Tree 12 := .close 25 0x93b8b89696b393216321213061b921b991b86198928682b381326132923132b0b230213082b381b321b3b263913232b0b130
private theorem box11663_14_gram79_checked : box11663_14_gram79.checkToFrom row11663Orientation.signs (fun _ => false) box11663_14_gram78_left = true :=
  Tree.checkToFrom_close_eq box11663_14_gram79_run (by decide +kernel)

private def box11663_14_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_14_gram78_right.bind (run row11663Orientation.signs 9 0x312032b821b882b6b28682b381b3b230b130))).map Grid.toRows)
private def box11663_14_gram80_run0 : Option (Grid 12) := box11663_14_gram80_run0Rows.map Grid.ofRows
private theorem box11663_14_gram80_run0_eq : (box11663_14_gram78_right.bind (run row11663Orientation.signs 9 0x312032b821b882b6b28682b381b3b230b130)) = box11663_14_gram80_run0 := by decide +kernel

private theorem box11663_14_gram80_run : box11663_14_gram78_right.bind (run row11663Orientation.signs 9 0x312032b821b882b6b28682b381b3b230b130) = box11663_14_gram80_run0 :=
  box11663_14_gram80_run0_eq

def box11663_14_gram80 : Tree 12 := .close 9 0x312032b821b882b6b28682b381b3b230b130
private theorem box11663_14_gram80_checked : box11663_14_gram80.checkToFrom row11663Orientation.signs (fun _ => false) box11663_14_gram78_right = true :=
  Tree.checkToFrom_close_eq box11663_14_gram80_run (by decide +kernel)

def box11663_14_gram78 : Tree 12 := .split 17 0x82b6213092b6b26332b0b2306130b26332b0b26332b093b6b26332b096b893b863b8 0 11 (124201326705931) box11663_14_gram79 box11663_14_gram80
private theorem box11663_14_gram78_checked : box11663_14_gram78.checkToFrom row11663Orientation.signs (fun _ => false) box11663_14_gram74_right = true :=
  Tree.checkToFrom_split_eq box11663_14_gram78_run box11663_14_gram78_left_eq box11663_14_gram78_right_eq box11663_14_gram79_checked box11663_14_gram80_checked

def box11663_14_gram74 : Tree 12 := .split 4 0x60b36032b230b130 8 11 (-93654743833776) box11663_14_gram75 box11663_14_gram78
private theorem box11663_14_gram74_checked : box11663_14_gram74.checkToFrom row11663Orientation.signs (fun _ => false) box11663_14_gram72_right = true :=
  Tree.checkToFrom_split_eq box11663_14_gram74_run box11663_14_gram74_left_eq box11663_14_gram74_right_eq box11663_14_gram75_checked box11663_14_gram78_checked

def box11663_14_gram72 : Tree 12 := .split 9 0xb26332b0b26332b0b26332b0b26332b0b230 3 11 (51347244694184) box11663_14_gram73 box11663_14_gram74
private theorem box11663_14_gram72_checked : box11663_14_gram72.checkToFrom row11663Orientation.signs (fun _ => false) box11663_14_gram58_right = true :=
  Tree.checkToFrom_split_eq box11663_14_gram72_run box11663_14_gram72_left_eq box11663_14_gram72_right_eq box11663_14_gram73_checked box11663_14_gram74_checked

def box11663_14_gram58 : Tree 12 := .split 1 0x96b8 0 11 (107175707698616) box11663_14_gram59 box11663_14_gram72
private theorem box11663_14_gram58_checked : box11663_14_gram58.checkToFrom row11663Orientation.signs (fun _ => false) box11663_14_gram57_left = true :=
  Tree.checkToFrom_split_eq box11663_14_gram58_run box11663_14_gram58_left_eq box11663_14_gram58_right_eq box11663_14_gram59_checked box11663_14_gram72_checked

private def box11663_14_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_14_gram57_right.bind (run row11663Orientation.signs 3 0x96b8b89696b8))).map Grid.toRows)
private def box11663_14_gram81_run0 : Option (Grid 12) := box11663_14_gram81_run0Rows.map Grid.ofRows
private theorem box11663_14_gram81_run0_eq : (box11663_14_gram57_right.bind (run row11663Orientation.signs 3 0x96b8b89696b8)) = box11663_14_gram81_run0 := by decide +kernel

private theorem box11663_14_gram81_run : box11663_14_gram57_right.bind (run row11663Orientation.signs 3 0x96b8b89696b8) = box11663_14_gram81_run0 :=
  box11663_14_gram81_run0_eq

def box11663_14_gram81 : Tree 12 := .close 3 0x96b8b89696b8
private theorem box11663_14_gram81_checked : box11663_14_gram81.checkToFrom row11663Orientation.signs (fun _ => false) box11663_14_gram57_right = true :=
  Tree.checkToFrom_close_eq box11663_14_gram81_run (by decide +kernel)

def box11663_14_gram57 : Tree 12 := .split 0 0x0 8 11 (-72029283308754) box11663_14_gram58 box11663_14_gram81
theorem box11663_14_gram57_checked : box11663_14_gram57.checkToFrom row11663Orientation.signs (fun _ => false) box11663_14_gram56_left = true :=
  Tree.checkToFrom_split_eq box11663_14_gram57_run box11663_14_gram57_left_eq box11663_14_gram57_right_eq box11663_14_gram58_checked box11663_14_gram81_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
