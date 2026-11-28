module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11663Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11663Box12.Bounds

/-! # Gram checks for row 11663 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box11663_12_gram55_run : box11663_12_gram54_left.bind (run row11663Orientation.signs 0 0x0) = box11663_12_gram54_left :=
  run_from_zero row11663Orientation.signs 0 box11663_12_gram54_left

private def box11663_12_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_12_gram54_left 0 0 8 11 (-70861200318567) false).map Grid.toRows)
private def box11663_12_gram55_left : Option (Grid 12) := box11663_12_gram55_leftRows.map Grid.ofRows
private theorem box11663_12_gram55_left_eq : splitChild? row11663Orientation.signs box11663_12_gram54_left 0 0 8 11 (-70861200318567) false = box11663_12_gram55_left := by decide +kernel

private def box11663_12_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_12_gram54_left 0 0 8 11 (-70861200318567) true).map Grid.toRows)
private def box11663_12_gram55_right : Option (Grid 12) := box11663_12_gram55_rightRows.map Grid.ofRows
private theorem box11663_12_gram55_right_eq : splitChild? row11663Orientation.signs box11663_12_gram54_left 0 0 8 11 (-70861200318567) true = box11663_12_gram55_right := by decide +kernel

private def box11663_12_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_12_gram55_left.bind (run row11663Orientation.signs 1 0x96b8))).map Grid.toRows)
private def box11663_12_gram56_run0 : Option (Grid 12) := box11663_12_gram56_run0Rows.map Grid.ofRows
private theorem box11663_12_gram56_run0_eq : (box11663_12_gram55_left.bind (run row11663Orientation.signs 1 0x96b8)) = box11663_12_gram56_run0 := by decide +kernel

private theorem box11663_12_gram56_run : box11663_12_gram55_left.bind (run row11663Orientation.signs 1 0x96b8) = box11663_12_gram56_run0 :=
  box11663_12_gram56_run0_eq

private def box11663_12_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_12_gram56_run0 0 0 0 11 (103899361910063) false).map Grid.toRows)
private def box11663_12_gram56_left : Option (Grid 12) := box11663_12_gram56_leftRows.map Grid.ofRows
private theorem box11663_12_gram56_left_eq : splitChild? row11663Orientation.signs box11663_12_gram56_run0 0 0 0 11 (103899361910063) false = box11663_12_gram56_left := by decide +kernel

private def box11663_12_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_12_gram56_run0 0 0 0 11 (103899361910063) true).map Grid.toRows)
private def box11663_12_gram56_right : Option (Grid 12) := box11663_12_gram56_rightRows.map Grid.ofRows
private theorem box11663_12_gram56_right_eq : splitChild? row11663Orientation.signs box11663_12_gram56_run0 0 0 0 11 (103899361910063) true = box11663_12_gram56_right := by decide +kernel

private def box11663_12_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_12_gram56_left.bind (run row11663Orientation.signs 1 0x90b6))).map Grid.toRows)
private def box11663_12_gram57_run0 : Option (Grid 12) := box11663_12_gram57_run0Rows.map Grid.ofRows
private theorem box11663_12_gram57_run0_eq : (box11663_12_gram56_left.bind (run row11663Orientation.signs 1 0x90b6)) = box11663_12_gram57_run0 := by decide +kernel

private theorem box11663_12_gram57_run : box11663_12_gram56_left.bind (run row11663Orientation.signs 1 0x90b6) = box11663_12_gram57_run0 :=
  box11663_12_gram57_run0_eq

private def box11663_12_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_12_gram57_run0 0 0 3 11 (49338460039980) false).map Grid.toRows)
private def box11663_12_gram57_left : Option (Grid 12) := box11663_12_gram57_leftRows.map Grid.ofRows
private theorem box11663_12_gram57_left_eq : splitChild? row11663Orientation.signs box11663_12_gram57_run0 0 0 3 11 (49338460039980) false = box11663_12_gram57_left := by decide +kernel

private def box11663_12_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_12_gram57_run0 0 0 3 11 (49338460039980) true).map Grid.toRows)
private def box11663_12_gram57_right : Option (Grid 12) := box11663_12_gram57_rightRows.map Grid.ofRows
private theorem box11663_12_gram57_right_eq : splitChild? row11663Orientation.signs box11663_12_gram57_run0 0 0 3 11 (49338460039980) true = box11663_12_gram57_right := by decide +kernel

private def box11663_12_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_12_gram57_left.bind (run row11663Orientation.signs 10 0x32b092b6b26332b0b230b26332b0b26332b0b130))).map Grid.toRows)
private def box11663_12_gram58_run0 : Option (Grid 12) := box11663_12_gram58_run0Rows.map Grid.ofRows
private theorem box11663_12_gram58_run0_eq : (box11663_12_gram57_left.bind (run row11663Orientation.signs 10 0x32b092b6b26332b0b230b26332b0b26332b0b130)) = box11663_12_gram58_run0 := by decide +kernel

private theorem box11663_12_gram58_run : box11663_12_gram57_left.bind (run row11663Orientation.signs 10 0x32b092b6b26332b0b230b26332b0b26332b0b130) = box11663_12_gram58_run0 :=
  box11663_12_gram58_run0_eq

private def box11663_12_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_12_gram58_run0 0 0 8 11 (-92997719735622) false).map Grid.toRows)
private def box11663_12_gram58_left : Option (Grid 12) := box11663_12_gram58_leftRows.map Grid.ofRows
private theorem box11663_12_gram58_left_eq : splitChild? row11663Orientation.signs box11663_12_gram58_run0 0 0 8 11 (-92997719735622) false = box11663_12_gram58_left := by decide +kernel

private def box11663_12_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_12_gram58_run0 0 0 8 11 (-92997719735622) true).map Grid.toRows)
private def box11663_12_gram58_right : Option (Grid 12) := box11663_12_gram58_rightRows.map Grid.ofRows
private theorem box11663_12_gram58_right_eq : splitChild? row11663Orientation.signs box11663_12_gram58_run0 0 0 8 11 (-92997719735622) true = box11663_12_gram58_right := by decide +kernel

private def box11663_12_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_12_gram58_left.bind (run row11663Orientation.signs 14 0x81b9b1989183813093b893b680b660b3603232b063b8b28682b381b3))).map Grid.toRows)
private def box11663_12_gram59_run0 : Option (Grid 12) := box11663_12_gram59_run0Rows.map Grid.ofRows
private theorem box11663_12_gram59_run0_eq : (box11663_12_gram58_left.bind (run row11663Orientation.signs 14 0x81b9b1989183813093b893b680b660b3603232b063b8b28682b381b3)) = box11663_12_gram59_run0 := by decide +kernel

private theorem box11663_12_gram59_run : box11663_12_gram58_left.bind (run row11663Orientation.signs 14 0x81b9b1989183813093b893b680b660b3603232b063b8b28682b381b3) = box11663_12_gram59_run0 :=
  box11663_12_gram59_run0_eq

def box11663_12_gram59 : Tree 12 := .close 14 0x81b9b1989183813093b893b680b660b3603232b063b8b28682b381b3
private theorem box11663_12_gram59_checked : box11663_12_gram59.checkToFrom row11663Orientation.signs (fun _ => false) box11663_12_gram58_left = true :=
  Tree.checkToFrom_close_eq box11663_12_gram59_run (by decide +kernel)

private def box11663_12_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_12_gram58_right.bind (run row11663Orientation.signs 24 0x92319321213021b9928682b3b2639132923132b02130639882b692869183b26332b0b23093b893b6b26396b863b881b3))).map Grid.toRows)
private def box11663_12_gram60_run0 : Option (Grid 12) := box11663_12_gram60_run0Rows.map Grid.ofRows
private theorem box11663_12_gram60_run0_eq : (box11663_12_gram58_right.bind (run row11663Orientation.signs 24 0x92319321213021b9928682b3b2639132923132b02130639882b692869183b26332b0b23093b893b6b26396b863b881b3)) = box11663_12_gram60_run0 := by decide +kernel

private theorem box11663_12_gram60_run : box11663_12_gram58_right.bind (run row11663Orientation.signs 24 0x92319321213021b9928682b3b2639132923132b02130639882b692869183b26332b0b23093b893b6b26396b863b881b3) = box11663_12_gram60_run0 :=
  box11663_12_gram60_run0_eq

def box11663_12_gram60 : Tree 12 := .close 24 0x92319321213021b9928682b3b2639132923132b02130639882b692869183b26332b0b23093b893b6b26396b863b881b3
private theorem box11663_12_gram60_checked : box11663_12_gram60.checkToFrom row11663Orientation.signs (fun _ => false) box11663_12_gram58_right = true :=
  Tree.checkToFrom_close_eq box11663_12_gram60_run (by decide +kernel)

def box11663_12_gram58 : Tree 12 := .split 10 0x32b092b6b26332b0b230b26332b0b26332b0b130 8 11 (-92997719735622) box11663_12_gram59 box11663_12_gram60
private theorem box11663_12_gram58_checked : box11663_12_gram58.checkToFrom row11663Orientation.signs (fun _ => false) box11663_12_gram57_left = true :=
  Tree.checkToFrom_split_eq box11663_12_gram58_run box11663_12_gram58_left_eq box11663_12_gram58_right_eq box11663_12_gram59_checked box11663_12_gram60_checked

private def box11663_12_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_12_gram57_right.bind (run row11663Orientation.signs 12 0xb26332b0b26332b0b26332b082b681b361b3b26332b0b130))).map Grid.toRows)
private def box11663_12_gram61_run0 : Option (Grid 12) := box11663_12_gram61_run0Rows.map Grid.ofRows
private theorem box11663_12_gram61_run0_eq : (box11663_12_gram57_right.bind (run row11663Orientation.signs 12 0xb26332b0b26332b0b26332b082b681b361b3b26332b0b130)) = box11663_12_gram61_run0 := by decide +kernel

private theorem box11663_12_gram61_run : box11663_12_gram57_right.bind (run row11663Orientation.signs 12 0xb26332b0b26332b0b26332b082b681b361b3b26332b0b130) = box11663_12_gram61_run0 :=
  box11663_12_gram61_run0_eq

private def box11663_12_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_12_gram61_run0 0 0 8 11 (-92997719735622) false).map Grid.toRows)
private def box11663_12_gram61_left : Option (Grid 12) := box11663_12_gram61_leftRows.map Grid.ofRows
private theorem box11663_12_gram61_left_eq : splitChild? row11663Orientation.signs box11663_12_gram61_run0 0 0 8 11 (-92997719735622) false = box11663_12_gram61_left := by decide +kernel

private def box11663_12_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_12_gram61_run0 0 0 8 11 (-92997719735622) true).map Grid.toRows)
private def box11663_12_gram61_right : Option (Grid 12) := box11663_12_gram61_rightRows.map Grid.ofRows
private theorem box11663_12_gram61_right_eq : splitChild? row11663Orientation.signs box11663_12_gram61_run0 0 0 8 11 (-92997719735622) true = box11663_12_gram61_right := by decide +kernel

private def box11663_12_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_12_gram61_left.bind (run row11663Orientation.signs 24 0x81b991b8b19891b66132213081b991b69183613232b02130619893b69183b26332b0938096b863b890b881b3b26332b0))).map Grid.toRows)
private def box11663_12_gram62_run0 : Option (Grid 12) := box11663_12_gram62_run0Rows.map Grid.ofRows
private theorem box11663_12_gram62_run0_eq : (box11663_12_gram61_left.bind (run row11663Orientation.signs 24 0x81b991b8b19891b66132213081b991b69183613232b02130619893b69183b26332b0938096b863b890b881b3b26332b0)) = box11663_12_gram62_run0 := by decide +kernel

private theorem box11663_12_gram62_run : box11663_12_gram61_left.bind (run row11663Orientation.signs 24 0x81b991b8b19891b66132213081b991b69183613232b02130619893b69183b26332b0938096b863b890b881b3b26332b0) = box11663_12_gram62_run0 :=
  box11663_12_gram62_run0_eq

def box11663_12_gram62 : Tree 12 := .close 24 0x81b991b8b19891b66132213081b991b69183613232b02130619893b69183b26332b0938096b863b890b881b3b26332b0
private theorem box11663_12_gram62_checked : box11663_12_gram62.checkToFrom row11663Orientation.signs (fun _ => false) box11663_12_gram61_left = true :=
  Tree.checkToFrom_close_eq box11663_12_gram62_run (by decide +kernel)

private def box11663_12_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_12_gram61_right.bind (run row11663Orientation.signs 32 0x93629632923193212130321021b9b296928691329231213082b9b2639132923132b0213092b6b2639132923132b02130639892b69183b26332b093b893b6b26332b096b863b8))).map Grid.toRows)
private def box11663_12_gram63_run0 : Option (Grid 12) := box11663_12_gram63_run0Rows.map Grid.ofRows
private theorem box11663_12_gram63_run0_eq : (box11663_12_gram61_right.bind (run row11663Orientation.signs 32 0x93629632923193212130321021b9b296928691329231213082b9b2639132923132b0213092b6b2639132923132b02130639892b69183b26332b093b893b6b26332b096b863b8)) = box11663_12_gram63_run0 := by decide +kernel

private def box11663_12_gram63_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_12_gram63_run0.bind (run row11663Orientation.signs 3 0x936296329231))).map Grid.toRows)
private def box11663_12_gram63_run32 : Option (Grid 12) := box11663_12_gram63_run32Rows.map Grid.ofRows
private theorem box11663_12_gram63_run32_eq : (box11663_12_gram63_run0.bind (run row11663Orientation.signs 3 0x936296329231)) = box11663_12_gram63_run32 := by decide +kernel

private theorem box11663_12_gram63_run : box11663_12_gram61_right.bind (run row11663Orientation.signs 35 0x93629632923193212130321021b9b296928691329231213082b9b2639132923132b0213092b6b2639132923132b02130639892b69183b26332b093b893b6b26332b096b863b8) = box11663_12_gram63_run32 :=
  run_from_eq row11663Orientation.signs 32 3 0x93629632923193212130321021b9b296928691329231213082b9b2639132923132b0213092b6b2639132923132b02130639892b69183b26332b093b893b6b26332b096b863b8 box11663_12_gram63_run0_eq (box11663_12_gram63_run32_eq)

def box11663_12_gram63 : Tree 12 := .close 35 0x93629632923193212130321021b9b296928691329231213082b9b2639132923132b0213092b6b2639132923132b02130639892b69183b26332b093b893b6b26332b096b863b8
private theorem box11663_12_gram63_checked : box11663_12_gram63.checkToFrom row11663Orientation.signs (fun _ => false) box11663_12_gram61_right = true :=
  Tree.checkToFrom_close_eq box11663_12_gram63_run (by decide +kernel)

def box11663_12_gram61 : Tree 12 := .split 12 0xb26332b0b26332b0b26332b082b681b361b3b26332b0b130 8 11 (-92997719735622) box11663_12_gram62 box11663_12_gram63
private theorem box11663_12_gram61_checked : box11663_12_gram61.checkToFrom row11663Orientation.signs (fun _ => false) box11663_12_gram57_right = true :=
  Tree.checkToFrom_split_eq box11663_12_gram61_run box11663_12_gram61_left_eq box11663_12_gram61_right_eq box11663_12_gram62_checked box11663_12_gram63_checked

def box11663_12_gram57 : Tree 12 := .split 1 0x90b6 3 11 (49338460039980) box11663_12_gram58 box11663_12_gram61
private theorem box11663_12_gram57_checked : box11663_12_gram57.checkToFrom row11663Orientation.signs (fun _ => false) box11663_12_gram56_left = true :=
  Tree.checkToFrom_split_eq box11663_12_gram57_run box11663_12_gram57_left_eq box11663_12_gram57_right_eq box11663_12_gram58_checked box11663_12_gram61_checked

private def box11663_12_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_12_gram56_right.bind (run row11663Orientation.signs 10 0xb26332b0b26332b0b230b26332b0b26332b0b230))).map Grid.toRows)
private def box11663_12_gram64_run0 : Option (Grid 12) := box11663_12_gram64_run0Rows.map Grid.ofRows
private theorem box11663_12_gram64_run0_eq : (box11663_12_gram56_right.bind (run row11663Orientation.signs 10 0xb26332b0b26332b0b230b26332b0b26332b0b230)) = box11663_12_gram64_run0 := by decide +kernel

private theorem box11663_12_gram64_run : box11663_12_gram56_right.bind (run row11663Orientation.signs 10 0xb26332b0b26332b0b230b26332b0b26332b0b230) = box11663_12_gram64_run0 :=
  box11663_12_gram64_run0_eq

private def box11663_12_gram64_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_12_gram64_run0 0 0 3 11 (49338460039980) false).map Grid.toRows)
private def box11663_12_gram64_left : Option (Grid 12) := box11663_12_gram64_leftRows.map Grid.ofRows
private theorem box11663_12_gram64_left_eq : splitChild? row11663Orientation.signs box11663_12_gram64_run0 0 0 3 11 (49338460039980) false = box11663_12_gram64_left := by decide +kernel

private def box11663_12_gram64_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_12_gram64_run0 0 0 3 11 (49338460039980) true).map Grid.toRows)
private def box11663_12_gram64_right : Option (Grid 12) := box11663_12_gram64_rightRows.map Grid.ofRows
private theorem box11663_12_gram64_right_eq : splitChild? row11663Orientation.signs box11663_12_gram64_run0 0 0 3 11 (49338460039980) true = box11663_12_gram64_right := by decide +kernel

private def box11663_12_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_12_gram64_left.bind (run row11663Orientation.signs 8 0xb32032b6b26332b0b230b26332b0b230))).map Grid.toRows)
private def box11663_12_gram65_run0 : Option (Grid 12) := box11663_12_gram65_run0Rows.map Grid.ofRows
private theorem box11663_12_gram65_run0_eq : (box11663_12_gram64_left.bind (run row11663Orientation.signs 8 0xb32032b6b26332b0b230b26332b0b230)) = box11663_12_gram65_run0 := by decide +kernel

private theorem box11663_12_gram65_run : box11663_12_gram64_left.bind (run row11663Orientation.signs 8 0xb32032b6b26332b0b230b26332b0b230) = box11663_12_gram65_run0 :=
  box11663_12_gram65_run0_eq

def box11663_12_gram65 : Tree 12 := .close 8 0xb32032b6b26332b0b230b26332b0b230
private theorem box11663_12_gram65_checked : box11663_12_gram65.checkToFrom row11663Orientation.signs (fun _ => false) box11663_12_gram64_left = true :=
  Tree.checkToFrom_close_eq box11663_12_gram65_run (by decide +kernel)

private def box11663_12_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_12_gram64_right.bind (run row11663Orientation.signs 11 0x72b090b6b26332b070b360b3b263603232b0b230b130))).map Grid.toRows)
private def box11663_12_gram66_run0 : Option (Grid 12) := box11663_12_gram66_run0Rows.map Grid.ofRows
private theorem box11663_12_gram66_run0_eq : (box11663_12_gram64_right.bind (run row11663Orientation.signs 11 0x72b090b6b26332b070b360b3b263603232b0b230b130)) = box11663_12_gram66_run0 := by decide +kernel

private theorem box11663_12_gram66_run : box11663_12_gram64_right.bind (run row11663Orientation.signs 11 0x72b090b6b26332b070b360b3b263603232b0b230b130) = box11663_12_gram66_run0 :=
  box11663_12_gram66_run0_eq

private def box11663_12_gram66_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_12_gram66_run0 0 0 8 11 (-92997719735622) false).map Grid.toRows)
private def box11663_12_gram66_left : Option (Grid 12) := box11663_12_gram66_leftRows.map Grid.ofRows
private theorem box11663_12_gram66_left_eq : splitChild? row11663Orientation.signs box11663_12_gram66_run0 0 0 8 11 (-92997719735622) false = box11663_12_gram66_left := by decide +kernel

private def box11663_12_gram66_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_12_gram66_run0 0 0 8 11 (-92997719735622) true).map Grid.toRows)
private def box11663_12_gram66_right : Option (Grid 12) := box11663_12_gram66_rightRows.map Grid.ofRows
private theorem box11663_12_gram66_right_eq : splitChild? row11663Orientation.signs box11663_12_gram66_run0 0 0 8 11 (-92997719735622) true = box11663_12_gram66_right := by decide +kernel

private def box11663_12_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_12_gram66_left.bind (run row11663Orientation.signs 32 0xb98696b3932121306320609892b680b696b39083932132b0b280b230213091b892b682b691b621836132603232b0b23021306198918321839380b2808130613096b893b863b890b882b680b681b3))).map Grid.toRows)
private def box11663_12_gram67_run0 : Option (Grid 12) := box11663_12_gram67_run0Rows.map Grid.ofRows
private theorem box11663_12_gram67_run0_eq : (box11663_12_gram66_left.bind (run row11663Orientation.signs 32 0xb98696b3932121306320609892b680b696b39083932132b0b280b230213091b892b682b691b621836132603232b0b23021306198918321839380b2808130613096b893b863b890b882b680b681b3)) = box11663_12_gram67_run0 := by decide +kernel

private def box11663_12_gram67_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_12_gram67_run0.bind (run row11663Orientation.signs 7 0xb98696b3932121306320609892b6))).map Grid.toRows)
private def box11663_12_gram67_run32 : Option (Grid 12) := box11663_12_gram67_run32Rows.map Grid.ofRows
private theorem box11663_12_gram67_run32_eq : (box11663_12_gram67_run0.bind (run row11663Orientation.signs 7 0xb98696b3932121306320609892b6)) = box11663_12_gram67_run32 := by decide +kernel

private theorem box11663_12_gram67_run : box11663_12_gram66_left.bind (run row11663Orientation.signs 39 0xb98696b3932121306320609892b680b696b39083932132b0b280b230213091b892b682b691b621836132603232b0b23021306198918321839380b2808130613096b893b863b890b882b680b681b3) = box11663_12_gram67_run32 :=
  run_from_eq row11663Orientation.signs 32 7 0xb98696b3932121306320609892b680b696b39083932132b0b280b230213091b892b682b691b621836132603232b0b23021306198918321839380b2808130613096b893b863b890b882b680b681b3 box11663_12_gram67_run0_eq (box11663_12_gram67_run32_eq)

def box11663_12_gram67 : Tree 12 := .close 39 0xb98696b3932121306320609892b680b696b39083932132b0b280b230213091b892b682b691b621836132603232b0b23021306198918321839380b2808130613096b893b863b890b882b680b681b3
private theorem box11663_12_gram67_checked : box11663_12_gram67.checkToFrom row11663Orientation.signs (fun _ => false) box11663_12_gram66_left = true :=
  Tree.checkToFrom_close_eq box11663_12_gram67_run (by decide +kernel)

private def box11663_12_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_12_gram66_right.bind (run row11663Orientation.signs 29 0x9362963232919231932132b0213092b62193b2639132923132b0b2302130639892b6b2639172973232b0213093b893b692b672b3b26396b863b8))).map Grid.toRows)
private def box11663_12_gram68_run0 : Option (Grid 12) := box11663_12_gram68_run0Rows.map Grid.ofRows
private theorem box11663_12_gram68_run0_eq : (box11663_12_gram66_right.bind (run row11663Orientation.signs 29 0x9362963232919231932132b0213092b62193b2639132923132b0b2302130639892b6b2639172973232b0213093b893b692b672b3b26396b863b8)) = box11663_12_gram68_run0 := by decide +kernel

private theorem box11663_12_gram68_run : box11663_12_gram66_right.bind (run row11663Orientation.signs 29 0x9362963232919231932132b0213092b62193b2639132923132b0b2302130639892b6b2639172973232b0213093b893b692b672b3b26396b863b8) = box11663_12_gram68_run0 :=
  box11663_12_gram68_run0_eq

def box11663_12_gram68 : Tree 12 := .close 29 0x9362963232919231932132b0213092b62193b2639132923132b0b2302130639892b6b2639172973232b0213093b893b692b672b3b26396b863b8
private theorem box11663_12_gram68_checked : box11663_12_gram68.checkToFrom row11663Orientation.signs (fun _ => false) box11663_12_gram66_right = true :=
  Tree.checkToFrom_close_eq box11663_12_gram68_run (by decide +kernel)

def box11663_12_gram66 : Tree 12 := .split 11 0x72b090b6b26332b070b360b3b263603232b0b230b130 8 11 (-92997719735622) box11663_12_gram67 box11663_12_gram68
private theorem box11663_12_gram66_checked : box11663_12_gram66.checkToFrom row11663Orientation.signs (fun _ => false) box11663_12_gram64_right = true :=
  Tree.checkToFrom_split_eq box11663_12_gram66_run box11663_12_gram66_left_eq box11663_12_gram66_right_eq box11663_12_gram67_checked box11663_12_gram68_checked

def box11663_12_gram64 : Tree 12 := .split 10 0xb26332b0b26332b0b230b26332b0b26332b0b230 3 11 (49338460039980) box11663_12_gram65 box11663_12_gram66
private theorem box11663_12_gram64_checked : box11663_12_gram64.checkToFrom row11663Orientation.signs (fun _ => false) box11663_12_gram56_right = true :=
  Tree.checkToFrom_split_eq box11663_12_gram64_run box11663_12_gram64_left_eq box11663_12_gram64_right_eq box11663_12_gram65_checked box11663_12_gram66_checked

def box11663_12_gram56 : Tree 12 := .split 1 0x96b8 0 11 (103899361910063) box11663_12_gram57 box11663_12_gram64
private theorem box11663_12_gram56_checked : box11663_12_gram56.checkToFrom row11663Orientation.signs (fun _ => false) box11663_12_gram55_left = true :=
  Tree.checkToFrom_split_eq box11663_12_gram56_run box11663_12_gram56_left_eq box11663_12_gram56_right_eq box11663_12_gram57_checked box11663_12_gram64_checked

private def box11663_12_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_12_gram55_right.bind (run row11663Orientation.signs 4 0x86b996b8b89696b8))).map Grid.toRows)
private def box11663_12_gram69_run0 : Option (Grid 12) := box11663_12_gram69_run0Rows.map Grid.ofRows
private theorem box11663_12_gram69_run0_eq : (box11663_12_gram55_right.bind (run row11663Orientation.signs 4 0x86b996b8b89696b8)) = box11663_12_gram69_run0 := by decide +kernel

private theorem box11663_12_gram69_run : box11663_12_gram55_right.bind (run row11663Orientation.signs 4 0x86b996b8b89696b8) = box11663_12_gram69_run0 :=
  box11663_12_gram69_run0_eq

def box11663_12_gram69 : Tree 12 := .close 4 0x86b996b8b89696b8
private theorem box11663_12_gram69_checked : box11663_12_gram69.checkToFrom row11663Orientation.signs (fun _ => false) box11663_12_gram55_right = true :=
  Tree.checkToFrom_close_eq box11663_12_gram69_run (by decide +kernel)

def box11663_12_gram55 : Tree 12 := .split 0 0x0 8 11 (-70861200318567) box11663_12_gram56 box11663_12_gram69
theorem box11663_12_gram55_checked : box11663_12_gram55.checkToFrom row11663Orientation.signs (fun _ => false) box11663_12_gram54_left = true :=
  Tree.checkToFrom_split_eq box11663_12_gram55_run box11663_12_gram55_left_eq box11663_12_gram55_right_eq box11663_12_gram56_checked box11663_12_gram69_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
