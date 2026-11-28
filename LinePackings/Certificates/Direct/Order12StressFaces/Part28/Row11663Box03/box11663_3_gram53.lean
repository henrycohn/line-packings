module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11663Box03.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11663Box03.Bounds

/-! # Gram checks for row 11663 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box11663_3_gram53_run : box11663_3_gram33_right.bind (run row11663Orientation.signs 0 0x0) = box11663_3_gram33_right :=
  run_from_zero row11663Orientation.signs 0 box11663_3_gram33_right

private def box11663_3_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_3_gram33_right 0 0 0 11 (128613756509692) false).map Grid.toRows)
private def box11663_3_gram53_left : Option (Grid 12) := box11663_3_gram53_leftRows.map Grid.ofRows
private theorem box11663_3_gram53_left_eq : splitChild? row11663Orientation.signs box11663_3_gram33_right 0 0 0 11 (128613756509692) false = box11663_3_gram53_left := by decide +kernel

private def box11663_3_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_3_gram33_right 0 0 0 11 (128613756509692) true).map Grid.toRows)
private def box11663_3_gram53_right : Option (Grid 12) := box11663_3_gram53_rightRows.map Grid.ofRows
private theorem box11663_3_gram53_right_eq : splitChild? row11663Orientation.signs box11663_3_gram33_right 0 0 0 11 (128613756509692) true = box11663_3_gram53_right := by decide +kernel

private theorem box11663_3_gram54_run : box11663_3_gram53_left.bind (run row11663Orientation.signs 0 0x0) = box11663_3_gram53_left :=
  run_from_zero row11663Orientation.signs 0 box11663_3_gram53_left

private def box11663_3_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_3_gram53_left 0 0 8 11 (-63937605559043) false).map Grid.toRows)
private def box11663_3_gram54_left : Option (Grid 12) := box11663_3_gram54_leftRows.map Grid.ofRows
private theorem box11663_3_gram54_left_eq : splitChild? row11663Orientation.signs box11663_3_gram53_left 0 0 8 11 (-63937605559043) false = box11663_3_gram54_left := by decide +kernel

private def box11663_3_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_3_gram53_left 0 0 8 11 (-63937605559043) true).map Grid.toRows)
private def box11663_3_gram54_right : Option (Grid 12) := box11663_3_gram54_rightRows.map Grid.ofRows
private theorem box11663_3_gram54_right_eq : splitChild? row11663Orientation.signs box11663_3_gram53_left 0 0 8 11 (-63937605559043) true = box11663_3_gram54_right := by decide +kernel

private def box11663_3_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_3_gram54_left.bind (run row11663Orientation.signs 1 0x96b8))).map Grid.toRows)
private def box11663_3_gram55_run0 : Option (Grid 12) := box11663_3_gram55_run0Rows.map Grid.ofRows
private theorem box11663_3_gram55_run0_eq : (box11663_3_gram54_left.bind (run row11663Orientation.signs 1 0x96b8)) = box11663_3_gram55_run0 := by decide +kernel

private theorem box11663_3_gram55_run : box11663_3_gram54_left.bind (run row11663Orientation.signs 1 0x96b8) = box11663_3_gram55_run0 :=
  box11663_3_gram55_run0_eq

private def box11663_3_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_3_gram55_run0 0 0 3 11 (63937605559042) false).map Grid.toRows)
private def box11663_3_gram55_left : Option (Grid 12) := box11663_3_gram55_leftRows.map Grid.ofRows
private theorem box11663_3_gram55_left_eq : splitChild? row11663Orientation.signs box11663_3_gram55_run0 0 0 3 11 (63937605559042) false = box11663_3_gram55_left := by decide +kernel

private def box11663_3_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_3_gram55_run0 0 0 3 11 (63937605559042) true).map Grid.toRows)
private def box11663_3_gram55_right : Option (Grid 12) := box11663_3_gram55_rightRows.map Grid.ofRows
private theorem box11663_3_gram55_right_eq : splitChild? row11663Orientation.signs box11663_3_gram55_run0 0 0 3 11 (63937605559042) true = box11663_3_gram55_right := by decide +kernel

private theorem box11663_3_gram56_run : box11663_3_gram55_left.bind (run row11663Orientation.signs 0 0x0) = box11663_3_gram55_left :=
  run_from_zero row11663Orientation.signs 0 box11663_3_gram55_left

private def box11663_3_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_3_gram55_left 0 0 0 11 (90287821381416) false).map Grid.toRows)
private def box11663_3_gram56_left : Option (Grid 12) := box11663_3_gram56_leftRows.map Grid.ofRows
private theorem box11663_3_gram56_left_eq : splitChild? row11663Orientation.signs box11663_3_gram55_left 0 0 0 11 (90287821381416) false = box11663_3_gram56_left := by decide +kernel

private def box11663_3_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_3_gram55_left 0 0 0 11 (90287821381416) true).map Grid.toRows)
private def box11663_3_gram56_right : Option (Grid 12) := box11663_3_gram56_rightRows.map Grid.ofRows
private theorem box11663_3_gram56_right_eq : splitChild? row11663Orientation.signs box11663_3_gram55_left 0 0 0 11 (90287821381416) true = box11663_3_gram56_right := by decide +kernel

private def box11663_3_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_3_gram56_left.bind (run row11663Orientation.signs 10 0x32b02130b26332b0b26332b081b3b26332b0b130))).map Grid.toRows)
private def box11663_3_gram57_run0 : Option (Grid 12) := box11663_3_gram57_run0Rows.map Grid.ofRows
private theorem box11663_3_gram57_run0_eq : (box11663_3_gram56_left.bind (run row11663Orientation.signs 10 0x32b02130b26332b0b26332b081b3b26332b0b130)) = box11663_3_gram57_run0 := by decide +kernel

private theorem box11663_3_gram57_run : box11663_3_gram56_left.bind (run row11663Orientation.signs 10 0x32b02130b26332b0b26332b081b3b26332b0b130) = box11663_3_gram57_run0 :=
  box11663_3_gram57_run0_eq

private def box11663_3_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_3_gram57_run0 0 0 8 11 (-87492275760244) false).map Grid.toRows)
private def box11663_3_gram57_left : Option (Grid 12) := box11663_3_gram57_leftRows.map Grid.ofRows
private theorem box11663_3_gram57_left_eq : splitChild? row11663Orientation.signs box11663_3_gram57_run0 0 0 8 11 (-87492275760244) false = box11663_3_gram57_left := by decide +kernel

private def box11663_3_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_3_gram57_run0 0 0 8 11 (-87492275760244) true).map Grid.toRows)
private def box11663_3_gram57_right : Option (Grid 12) := box11663_3_gram57_rightRows.map Grid.ofRows
private theorem box11663_3_gram57_right_eq : splitChild? row11663Orientation.signs box11663_3_gram57_run0 0 0 8 11 (-87492275760244) true = box11663_3_gram57_right := by decide +kernel

private def box11663_3_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_3_gram57_left.bind (run row11663Orientation.signs 5 0x613060b893b6603296b8))).map Grid.toRows)
private def box11663_3_gram58_run0 : Option (Grid 12) := box11663_3_gram58_run0Rows.map Grid.ofRows
private theorem box11663_3_gram58_run0_eq : (box11663_3_gram57_left.bind (run row11663Orientation.signs 5 0x613060b893b6603296b8)) = box11663_3_gram58_run0 := by decide +kernel

private theorem box11663_3_gram58_run : box11663_3_gram57_left.bind (run row11663Orientation.signs 5 0x613060b893b6603296b8) = box11663_3_gram58_run0 :=
  box11663_3_gram58_run0_eq

private def box11663_3_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_3_gram58_run0 0 0 3 11 (40382935357842) false).map Grid.toRows)
private def box11663_3_gram58_left : Option (Grid 12) := box11663_3_gram58_leftRows.map Grid.ofRows
private theorem box11663_3_gram58_left_eq : splitChild? row11663Orientation.signs box11663_3_gram58_run0 0 0 3 11 (40382935357842) false = box11663_3_gram58_left := by decide +kernel

private def box11663_3_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_3_gram58_run0 0 0 3 11 (40382935357842) true).map Grid.toRows)
private def box11663_3_gram58_right : Option (Grid 12) := box11663_3_gram58_rightRows.map Grid.ofRows
private theorem box11663_3_gram58_right_eq : splitChild? row11663Orientation.signs box11663_3_gram58_run0 0 0 3 11 (40382935357842) true = box11663_3_gram58_right := by decide +kernel

private def box11663_3_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_3_gram58_left.bind (run row11663Orientation.signs 11 0xb19881939183b132813093b880b6b28682b381b380b3))).map Grid.toRows)
private def box11663_3_gram59_run0 : Option (Grid 12) := box11663_3_gram59_run0Rows.map Grid.ofRows
private theorem box11663_3_gram59_run0_eq : (box11663_3_gram58_left.bind (run row11663Orientation.signs 11 0xb19881939183b132813093b880b6b28682b381b380b3)) = box11663_3_gram59_run0 := by decide +kernel

private theorem box11663_3_gram59_run : box11663_3_gram58_left.bind (run row11663Orientation.signs 11 0xb19881939183b132813093b880b6b28682b381b380b3) = box11663_3_gram59_run0 :=
  box11663_3_gram59_run0_eq

def box11663_3_gram59 : Tree 12 := .close 11 0xb19881939183b132813093b880b6b28682b381b380b3
private theorem box11663_3_gram59_checked : box11663_3_gram59.checkToFrom row11663Orientation.signs (fun _ => false) box11663_3_gram58_left = true :=
  Tree.checkToFrom_close_eq box11663_3_gram59_run (by decide +kernel)

private def box11663_3_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_3_gram58_right.bind (run row11663Orientation.signs 9 0x61b9b198619891836132813093b880b681b3))).map Grid.toRows)
private def box11663_3_gram60_run0 : Option (Grid 12) := box11663_3_gram60_run0Rows.map Grid.ofRows
private theorem box11663_3_gram60_run0_eq : (box11663_3_gram58_right.bind (run row11663Orientation.signs 9 0x61b9b198619891836132813093b880b681b3)) = box11663_3_gram60_run0 := by decide +kernel

private theorem box11663_3_gram60_run : box11663_3_gram58_right.bind (run row11663Orientation.signs 9 0x61b9b198619891836132813093b880b681b3) = box11663_3_gram60_run0 :=
  box11663_3_gram60_run0_eq

def box11663_3_gram60 : Tree 12 := .close 9 0x61b9b198619891836132813093b880b681b3
private theorem box11663_3_gram60_checked : box11663_3_gram60.checkToFrom row11663Orientation.signs (fun _ => false) box11663_3_gram58_right = true :=
  Tree.checkToFrom_close_eq box11663_3_gram60_run (by decide +kernel)

def box11663_3_gram58 : Tree 12 := .split 5 0x613060b893b6603296b8 3 11 (40382935357842) box11663_3_gram59 box11663_3_gram60
private theorem box11663_3_gram58_checked : box11663_3_gram58.checkToFrom row11663Orientation.signs (fun _ => false) box11663_3_gram57_left = true :=
  Tree.checkToFrom_split_eq box11663_3_gram58_run box11663_3_gram58_left_eq box11663_3_gram58_right_eq box11663_3_gram59_checked box11663_3_gram60_checked

private def box11663_3_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_3_gram57_right.bind (run row11663Orientation.signs 32 0xb194b463b163643261324361326163212130321064b961b921b991b6b194b432436161b96198b263913261324391923132b0213021b9928682b3b2639132923132b0b263913261306398918393b893b6928664b996b860b882b3))).map Grid.toRows)
private def box11663_3_gram61_run0 : Option (Grid 12) := box11663_3_gram61_run0Rows.map Grid.ofRows
private theorem box11663_3_gram61_run0_eq : (box11663_3_gram57_right.bind (run row11663Orientation.signs 32 0xb194b463b163643261324361326163212130321064b961b921b991b6b194b432436161b96198b263913261324391923132b0213021b9928682b3b2639132923132b0b263913261306398918393b893b6928664b996b860b882b3)) = box11663_3_gram61_run0 := by decide +kernel

private def box11663_3_gram61_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_3_gram61_run0.bind (run row11663Orientation.signs 13 0xb194b463b163643261324361326163212130321064b961b921b9))).map Grid.toRows)
private def box11663_3_gram61_run32 : Option (Grid 12) := box11663_3_gram61_run32Rows.map Grid.ofRows
private theorem box11663_3_gram61_run32_eq : (box11663_3_gram61_run0.bind (run row11663Orientation.signs 13 0xb194b463b163643261324361326163212130321064b961b921b9)) = box11663_3_gram61_run32 := by decide +kernel

private theorem box11663_3_gram61_run : box11663_3_gram57_right.bind (run row11663Orientation.signs 45 0xb194b463b163643261324361326163212130321064b961b921b991b6b194b432436161b96198b263913261324391923132b0213021b9928682b3b2639132923132b0b263913261306398918393b893b6928664b996b860b882b3) = box11663_3_gram61_run32 :=
  run_from_eq row11663Orientation.signs 32 13 0xb194b463b163643261324361326163212130321064b961b921b991b6b194b432436161b96198b263913261324391923132b0213021b9928682b3b2639132923132b0b263913261306398918393b893b6928664b996b860b882b3 box11663_3_gram61_run0_eq (box11663_3_gram61_run32_eq)

def box11663_3_gram61 : Tree 12 := .close 45 0xb194b463b163643261324361326163212130321064b961b921b991b6b194b432436161b96198b263913261324391923132b0213021b9928682b3b2639132923132b0b263913261306398918393b893b6928664b996b860b882b3
private theorem box11663_3_gram61_checked : box11663_3_gram61.checkToFrom row11663Orientation.signs (fun _ => false) box11663_3_gram57_right = true :=
  Tree.checkToFrom_close_eq box11663_3_gram61_run (by decide +kernel)

def box11663_3_gram57 : Tree 12 := .split 10 0x32b02130b26332b0b26332b081b3b26332b0b130 8 11 (-87492275760244) box11663_3_gram58 box11663_3_gram61
private theorem box11663_3_gram57_checked : box11663_3_gram57.checkToFrom row11663Orientation.signs (fun _ => false) box11663_3_gram56_left = true :=
  Tree.checkToFrom_split_eq box11663_3_gram57_run box11663_3_gram57_left_eq box11663_3_gram57_right_eq box11663_3_gram58_checked box11663_3_gram61_checked

private def box11663_3_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_3_gram56_right.bind (run row11663Orientation.signs 7 0xb26332b0b26332b0b26332b0b230))).map Grid.toRows)
private def box11663_3_gram62_run0 : Option (Grid 12) := box11663_3_gram62_run0Rows.map Grid.ofRows
private theorem box11663_3_gram62_run0_eq : (box11663_3_gram56_right.bind (run row11663Orientation.signs 7 0xb26332b0b26332b0b26332b0b230)) = box11663_3_gram62_run0 := by decide +kernel

private theorem box11663_3_gram62_run : box11663_3_gram56_right.bind (run row11663Orientation.signs 7 0xb26332b0b26332b0b26332b0b230) = box11663_3_gram62_run0 :=
  box11663_3_gram62_run0_eq

private def box11663_3_gram62_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_3_gram62_run0 0 0 8 11 (-87492275760244) false).map Grid.toRows)
private def box11663_3_gram62_left : Option (Grid 12) := box11663_3_gram62_leftRows.map Grid.ofRows
private theorem box11663_3_gram62_left_eq : splitChild? row11663Orientation.signs box11663_3_gram62_run0 0 0 8 11 (-87492275760244) false = box11663_3_gram62_left := by decide +kernel

private def box11663_3_gram62_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_3_gram62_run0 0 0 8 11 (-87492275760244) true).map Grid.toRows)
private def box11663_3_gram62_right : Option (Grid 12) := box11663_3_gram62_rightRows.map Grid.ofRows
private theorem box11663_3_gram62_right_eq : splitChild? row11663Orientation.signs box11663_3_gram62_run0 0 0 8 11 (-87492275760244) true = box11663_3_gram62_right := by decide +kernel

private def box11663_3_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_3_gram62_left.bind (run row11663Orientation.signs 13 0x632032b860b882b680b6b28682b360b3b263603232b0b230b320))).map Grid.toRows)
private def box11663_3_gram63_run0 : Option (Grid 12) := box11663_3_gram63_run0Rows.map Grid.ofRows
private theorem box11663_3_gram63_run0_eq : (box11663_3_gram62_left.bind (run row11663Orientation.signs 13 0x632032b860b882b680b6b28682b360b3b263603232b0b230b320)) = box11663_3_gram63_run0 := by decide +kernel

private theorem box11663_3_gram63_run : box11663_3_gram62_left.bind (run row11663Orientation.signs 13 0x632032b860b882b680b6b28682b360b3b263603232b0b230b320) = box11663_3_gram63_run0 :=
  box11663_3_gram63_run0_eq

def box11663_3_gram63 : Tree 12 := .close 13 0x632032b860b882b680b6b28682b360b3b263603232b0b230b320
private theorem box11663_3_gram63_checked : box11663_3_gram63.checkToFrom row11663Orientation.signs (fun _ => false) box11663_3_gram62_left = true :=
  Tree.checkToFrom_close_eq box11663_3_gram63_run (by decide +kernel)

private def box11663_3_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_3_gram62_right.bind (run row11663Orientation.signs 3 0xb32032b882b6))).map Grid.toRows)
private def box11663_3_gram64_run0 : Option (Grid 12) := box11663_3_gram64_run0Rows.map Grid.ofRows
private theorem box11663_3_gram64_run0_eq : (box11663_3_gram62_right.bind (run row11663Orientation.signs 3 0xb32032b882b6)) = box11663_3_gram64_run0 := by decide +kernel

private theorem box11663_3_gram64_run : box11663_3_gram62_right.bind (run row11663Orientation.signs 3 0xb32032b882b6) = box11663_3_gram64_run0 :=
  box11663_3_gram64_run0_eq

def box11663_3_gram64 : Tree 12 := .close 3 0xb32032b882b6
private theorem box11663_3_gram64_checked : box11663_3_gram64.checkToFrom row11663Orientation.signs (fun _ => false) box11663_3_gram62_right = true :=
  Tree.checkToFrom_close_eq box11663_3_gram64_run (by decide +kernel)

def box11663_3_gram62 : Tree 12 := .split 7 0xb26332b0b26332b0b26332b0b230 8 11 (-87492275760244) box11663_3_gram63 box11663_3_gram64
private theorem box11663_3_gram62_checked : box11663_3_gram62.checkToFrom row11663Orientation.signs (fun _ => false) box11663_3_gram56_right = true :=
  Tree.checkToFrom_split_eq box11663_3_gram62_run box11663_3_gram62_left_eq box11663_3_gram62_right_eq box11663_3_gram63_checked box11663_3_gram64_checked

def box11663_3_gram56 : Tree 12 := .split 0 0x0 0 11 (90287821381416) box11663_3_gram57 box11663_3_gram62
private theorem box11663_3_gram56_checked : box11663_3_gram56.checkToFrom row11663Orientation.signs (fun _ => false) box11663_3_gram55_left = true :=
  Tree.checkToFrom_split_eq box11663_3_gram56_run box11663_3_gram56_left_eq box11663_3_gram56_right_eq box11663_3_gram57_checked box11663_3_gram62_checked

private def box11663_3_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_3_gram55_right.bind (run row11663Orientation.signs 2 0x82b6b263))).map Grid.toRows)
private def box11663_3_gram65_run0 : Option (Grid 12) := box11663_3_gram65_run0Rows.map Grid.ofRows
private theorem box11663_3_gram65_run0_eq : (box11663_3_gram55_right.bind (run row11663Orientation.signs 2 0x82b6b263)) = box11663_3_gram65_run0 := by decide +kernel

private theorem box11663_3_gram65_run : box11663_3_gram55_right.bind (run row11663Orientation.signs 2 0x82b6b263) = box11663_3_gram65_run0 :=
  box11663_3_gram65_run0_eq

private def box11663_3_gram65_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_3_gram65_run0 0 0 0 11 (90287821381416) false).map Grid.toRows)
private def box11663_3_gram65_left : Option (Grid 12) := box11663_3_gram65_leftRows.map Grid.ofRows
private theorem box11663_3_gram65_left_eq : splitChild? row11663Orientation.signs box11663_3_gram65_run0 0 0 0 11 (90287821381416) false = box11663_3_gram65_left := by decide +kernel

private def box11663_3_gram65_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_3_gram65_run0 0 0 0 11 (90287821381416) true).map Grid.toRows)
private def box11663_3_gram65_right : Option (Grid 12) := box11663_3_gram65_rightRows.map Grid.ofRows
private theorem box11663_3_gram65_right_eq : splitChild? row11663Orientation.signs box11663_3_gram65_run0 0 0 0 11 (90287821381416) true = box11663_3_gram65_right := by decide +kernel

private def box11663_3_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_3_gram65_left.bind (run row11663Orientation.signs 1 0x90b6))).map Grid.toRows)
private def box11663_3_gram66_run0 : Option (Grid 12) := box11663_3_gram66_run0Rows.map Grid.ofRows
private theorem box11663_3_gram66_run0_eq : (box11663_3_gram65_left.bind (run row11663Orientation.signs 1 0x90b6)) = box11663_3_gram66_run0 := by decide +kernel

private theorem box11663_3_gram66_run : box11663_3_gram65_left.bind (run row11663Orientation.signs 1 0x90b6) = box11663_3_gram66_run0 :=
  box11663_3_gram66_run0_eq

private def box11663_3_gram66_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_3_gram66_run0 0 0 3 11 (87492275760242) false).map Grid.toRows)
private def box11663_3_gram66_left : Option (Grid 12) := box11663_3_gram66_leftRows.map Grid.ofRows
private theorem box11663_3_gram66_left_eq : splitChild? row11663Orientation.signs box11663_3_gram66_run0 0 0 3 11 (87492275760242) false = box11663_3_gram66_left := by decide +kernel

private def box11663_3_gram66_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_3_gram66_run0 0 0 3 11 (87492275760242) true).map Grid.toRows)
private def box11663_3_gram66_right : Option (Grid 12) := box11663_3_gram66_rightRows.map Grid.ofRows
private theorem box11663_3_gram66_right_eq : splitChild? row11663Orientation.signs box11663_3_gram66_run0 0 0 3 11 (87492275760242) true = box11663_3_gram66_right := by decide +kernel

private def box11663_3_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_3_gram66_left.bind (run row11663Orientation.signs 3 0x81b361b3b130))).map Grid.toRows)
private def box11663_3_gram67_run0 : Option (Grid 12) := box11663_3_gram67_run0Rows.map Grid.ofRows
private theorem box11663_3_gram67_run0_eq : (box11663_3_gram66_left.bind (run row11663Orientation.signs 3 0x81b361b3b130)) = box11663_3_gram67_run0 := by decide +kernel

private theorem box11663_3_gram67_run : box11663_3_gram66_left.bind (run row11663Orientation.signs 3 0x81b361b3b130) = box11663_3_gram67_run0 :=
  box11663_3_gram67_run0_eq

private def box11663_3_gram67_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_3_gram67_run0 0 0 8 11 (-87492275760244) false).map Grid.toRows)
private def box11663_3_gram67_left : Option (Grid 12) := box11663_3_gram67_leftRows.map Grid.ofRows
private theorem box11663_3_gram67_left_eq : splitChild? row11663Orientation.signs box11663_3_gram67_run0 0 0 8 11 (-87492275760244) false = box11663_3_gram67_left := by decide +kernel

private def box11663_3_gram67_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_3_gram67_run0 0 0 8 11 (-87492275760244) true).map Grid.toRows)
private def box11663_3_gram67_right : Option (Grid 12) := box11663_3_gram67_rightRows.map Grid.ofRows
private theorem box11663_3_gram67_right_eq : splitChild? row11663Orientation.signs box11663_3_gram67_run0 0 0 8 11 (-87492275760244) true = box11663_3_gram67_right := by decide +kernel

private def box11663_3_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_3_gram67_left.bind (run row11663Orientation.signs 10 0x81b991b8b19891b661989183938096b890b881b3))).map Grid.toRows)
private def box11663_3_gram68_run0 : Option (Grid 12) := box11663_3_gram68_run0Rows.map Grid.ofRows
private theorem box11663_3_gram68_run0_eq : (box11663_3_gram67_left.bind (run row11663Orientation.signs 10 0x81b991b8b19891b661989183938096b890b881b3)) = box11663_3_gram68_run0 := by decide +kernel

private theorem box11663_3_gram68_run : box11663_3_gram67_left.bind (run row11663Orientation.signs 10 0x81b991b8b19891b661989183938096b890b881b3) = box11663_3_gram68_run0 :=
  box11663_3_gram68_run0_eq

def box11663_3_gram68 : Tree 12 := .close 10 0x81b991b8b19891b661989183938096b890b881b3
private theorem box11663_3_gram68_checked : box11663_3_gram68.checkToFrom row11663Orientation.signs (fun _ => false) box11663_3_gram67_left = true :=
  Tree.checkToFrom_close_eq box11663_3_gram68_run (by decide +kernel)

private def box11663_3_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_3_gram67_right.bind (run row11663Orientation.signs 32 0x93629632923193219130213021b993b8928693b291329231903182b032b091302130b2869286903182b032b0b28682b0b286918382b093b6b26332b0b26096b893b863b890b860b8))).map Grid.toRows)
private def box11663_3_gram69_run0 : Option (Grid 12) := box11663_3_gram69_run0Rows.map Grid.ofRows
private theorem box11663_3_gram69_run0_eq : (box11663_3_gram67_right.bind (run row11663Orientation.signs 32 0x93629632923193219130213021b993b8928693b291329231903182b032b091302130b2869286903182b032b0b28682b0b286918382b093b6b26332b0b26096b893b863b890b860b8)) = box11663_3_gram69_run0 := by decide +kernel

private def box11663_3_gram69_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_3_gram69_run0.bind (run row11663Orientation.signs 4 0x9362963292319321))).map Grid.toRows)
private def box11663_3_gram69_run32 : Option (Grid 12) := box11663_3_gram69_run32Rows.map Grid.ofRows
private theorem box11663_3_gram69_run32_eq : (box11663_3_gram69_run0.bind (run row11663Orientation.signs 4 0x9362963292319321)) = box11663_3_gram69_run32 := by decide +kernel

private theorem box11663_3_gram69_run : box11663_3_gram67_right.bind (run row11663Orientation.signs 36 0x93629632923193219130213021b993b8928693b291329231903182b032b091302130b2869286903182b032b0b28682b0b286918382b093b6b26332b0b26096b893b863b890b860b8) = box11663_3_gram69_run32 :=
  run_from_eq row11663Orientation.signs 32 4 0x93629632923193219130213021b993b8928693b291329231903182b032b091302130b2869286903182b032b0b28682b0b286918382b093b6b26332b0b26096b893b863b890b860b8 box11663_3_gram69_run0_eq (box11663_3_gram69_run32_eq)

def box11663_3_gram69 : Tree 12 := .close 36 0x93629632923193219130213021b993b8928693b291329231903182b032b091302130b2869286903182b032b0b28682b0b286918382b093b6b26332b0b26096b893b863b890b860b8
private theorem box11663_3_gram69_checked : box11663_3_gram69.checkToFrom row11663Orientation.signs (fun _ => false) box11663_3_gram67_right = true :=
  Tree.checkToFrom_close_eq box11663_3_gram69_run (by decide +kernel)

def box11663_3_gram67 : Tree 12 := .split 3 0x81b361b3b130 8 11 (-87492275760244) box11663_3_gram68 box11663_3_gram69
private theorem box11663_3_gram67_checked : box11663_3_gram67.checkToFrom row11663Orientation.signs (fun _ => false) box11663_3_gram66_left = true :=
  Tree.checkToFrom_split_eq box11663_3_gram67_run box11663_3_gram67_left_eq box11663_3_gram67_right_eq box11663_3_gram68_checked box11663_3_gram69_checked

private def box11663_3_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_3_gram66_right.bind (run row11663Orientation.signs 32 0x761061b991b8b198619870836032803132b0b26081b9b19891b66071617081b9b198619891b6718360326170326081b991b671836071617087306198918371837083603293803260873090b860b887b376b381b380b370b3b130))).map Grid.toRows)
private def box11663_3_gram70_run0 : Option (Grid 12) := box11663_3_gram70_run0Rows.map Grid.ofRows
private theorem box11663_3_gram70_run0_eq : (box11663_3_gram66_right.bind (run row11663Orientation.signs 32 0x761061b991b8b198619870836032803132b0b26081b9b19891b66071617081b9b198619891b6718360326170326081b991b671836071617087306198918371837083603293803260873090b860b887b376b381b380b370b3b130)) = box11663_3_gram70_run0 := by decide +kernel

private def box11663_3_gram70_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_3_gram70_run0.bind (run row11663Orientation.signs 13 0x761061b991b8b198619870836032803132b0b26081b9b19891b6))).map Grid.toRows)
private def box11663_3_gram70_run32 : Option (Grid 12) := box11663_3_gram70_run32Rows.map Grid.ofRows
private theorem box11663_3_gram70_run32_eq : (box11663_3_gram70_run0.bind (run row11663Orientation.signs 13 0x761061b991b8b198619870836032803132b0b26081b9b19891b6)) = box11663_3_gram70_run32 := by decide +kernel

private theorem box11663_3_gram70_run : box11663_3_gram66_right.bind (run row11663Orientation.signs 45 0x761061b991b8b198619870836032803132b0b26081b9b19891b66071617081b9b198619891b6718360326170326081b991b671836071617087306198918371837083603293803260873090b860b887b376b381b380b370b3b130) = box11663_3_gram70_run32 :=
  run_from_eq row11663Orientation.signs 32 13 0x761061b991b8b198619870836032803132b0b26081b9b19891b66071617081b9b198619891b6718360326170326081b991b671836071617087306198918371837083603293803260873090b860b887b376b381b380b370b3b130 box11663_3_gram70_run0_eq (box11663_3_gram70_run32_eq)

def box11663_3_gram70 : Tree 12 := .close 45 0x761061b991b8b198619870836032803132b0b26081b9b19891b66071617081b9b198619891b6718360326170326081b991b671836071617087306198918371837083603293803260873090b860b887b376b381b380b370b3b130
private theorem box11663_3_gram70_checked : box11663_3_gram70.checkToFrom row11663Orientation.signs (fun _ => false) box11663_3_gram66_right = true :=
  Tree.checkToFrom_close_eq box11663_3_gram70_run (by decide +kernel)

def box11663_3_gram66 : Tree 12 := .split 1 0x90b6 3 11 (87492275760242) box11663_3_gram67 box11663_3_gram70
private theorem box11663_3_gram66_checked : box11663_3_gram66.checkToFrom row11663Orientation.signs (fun _ => false) box11663_3_gram65_left = true :=
  Tree.checkToFrom_split_eq box11663_3_gram66_run box11663_3_gram66_left_eq box11663_3_gram66_right_eq box11663_3_gram67_checked box11663_3_gram70_checked

private theorem box11663_3_gram71_run : box11663_3_gram65_right.bind (run row11663Orientation.signs 0 0x0) = box11663_3_gram65_right :=
  run_from_zero row11663Orientation.signs 0 box11663_3_gram65_right

private def box11663_3_gram71_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_3_gram65_right 0 0 3 11 (87492275760242) false).map Grid.toRows)
private def box11663_3_gram71_left : Option (Grid 12) := box11663_3_gram71_leftRows.map Grid.ofRows
private theorem box11663_3_gram71_left_eq : splitChild? row11663Orientation.signs box11663_3_gram65_right 0 0 3 11 (87492275760242) false = box11663_3_gram71_left := by decide +kernel

private def box11663_3_gram71_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_3_gram65_right 0 0 3 11 (87492275760242) true).map Grid.toRows)
private def box11663_3_gram71_right : Option (Grid 12) := box11663_3_gram71_rightRows.map Grid.ofRows
private theorem box11663_3_gram71_right_eq : splitChild? row11663Orientation.signs box11663_3_gram65_right 0 0 3 11 (87492275760242) true = box11663_3_gram71_right := by decide +kernel

private def box11663_3_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_3_gram71_left.bind (run row11663Orientation.signs 12 0x603232b0b26332b082b690b681b360b3b26332b0b230b130))).map Grid.toRows)
private def box11663_3_gram72_run0 : Option (Grid 12) := box11663_3_gram72_run0Rows.map Grid.ofRows
private theorem box11663_3_gram72_run0_eq : (box11663_3_gram71_left.bind (run row11663Orientation.signs 12 0x603232b0b26332b082b690b681b360b3b26332b0b230b130)) = box11663_3_gram72_run0 := by decide +kernel

private theorem box11663_3_gram72_run : box11663_3_gram71_left.bind (run row11663Orientation.signs 12 0x603232b0b26332b082b690b681b360b3b26332b0b230b130) = box11663_3_gram72_run0 :=
  box11663_3_gram72_run0_eq

private def box11663_3_gram72_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_3_gram72_run0 0 0 8 11 (-87492275760244) false).map Grid.toRows)
private def box11663_3_gram72_left : Option (Grid 12) := box11663_3_gram72_leftRows.map Grid.ofRows
private theorem box11663_3_gram72_left_eq : splitChild? row11663Orientation.signs box11663_3_gram72_run0 0 0 8 11 (-87492275760244) false = box11663_3_gram72_left := by decide +kernel

private def box11663_3_gram72_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_3_gram72_run0 0 0 8 11 (-87492275760244) true).map Grid.toRows)
private def box11663_3_gram72_right : Option (Grid 12) := box11663_3_gram72_rightRows.map Grid.ofRows
private theorem box11663_3_gram72_right_eq : splitChild? row11663Orientation.signs box11663_3_gram72_run0 0 0 8 11 (-87492275760244) true = box11663_3_gram72_right := by decide +kernel

private def box11663_3_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_3_gram72_left.bind (run row11663Orientation.signs 8 0x81b991b8b19891839380813090b880b6))).map Grid.toRows)
private def box11663_3_gram73_run0 : Option (Grid 12) := box11663_3_gram73_run0Rows.map Grid.ofRows
private theorem box11663_3_gram73_run0_eq : (box11663_3_gram72_left.bind (run row11663Orientation.signs 8 0x81b991b8b19891839380813090b880b6)) = box11663_3_gram73_run0 := by decide +kernel

private theorem box11663_3_gram73_run : box11663_3_gram72_left.bind (run row11663Orientation.signs 8 0x81b991b8b19891839380813090b880b6) = box11663_3_gram73_run0 :=
  box11663_3_gram73_run0_eq

def box11663_3_gram73 : Tree 12 := .close 8 0x81b991b8b19891839380813090b880b6
private theorem box11663_3_gram73_checked : box11663_3_gram73.checkToFrom row11663Orientation.signs (fun _ => false) box11663_3_gram72_left = true :=
  Tree.checkToFrom_close_eq box11663_3_gram73_run (by decide +kernel)

private def box11663_3_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_3_gram72_right.bind (run row11663Orientation.signs 30 0x63212130321061b921b992b6b29661b36392b1929132923121b993b8619893b29132923191322130928682b39183b26332b093b6b26396b893b863b8))).map Grid.toRows)
private def box11663_3_gram74_run0 : Option (Grid 12) := box11663_3_gram74_run0Rows.map Grid.ofRows
private theorem box11663_3_gram74_run0_eq : (box11663_3_gram72_right.bind (run row11663Orientation.signs 30 0x63212130321061b921b992b6b29661b36392b1929132923121b993b8619893b29132923191322130928682b39183b26332b093b6b26396b893b863b8)) = box11663_3_gram74_run0 := by decide +kernel

private theorem box11663_3_gram74_run : box11663_3_gram72_right.bind (run row11663Orientation.signs 30 0x63212130321061b921b992b6b29661b36392b1929132923121b993b8619893b29132923191322130928682b39183b26332b093b6b26396b893b863b8) = box11663_3_gram74_run0 :=
  box11663_3_gram74_run0_eq

def box11663_3_gram74 : Tree 12 := .close 30 0x63212130321061b921b992b6b29661b36392b1929132923121b993b8619893b29132923191322130928682b39183b26332b093b6b26396b893b863b8
private theorem box11663_3_gram74_checked : box11663_3_gram74.checkToFrom row11663Orientation.signs (fun _ => false) box11663_3_gram72_right = true :=
  Tree.checkToFrom_close_eq box11663_3_gram74_run (by decide +kernel)

def box11663_3_gram72 : Tree 12 := .split 12 0x603232b0b26332b082b690b681b360b3b26332b0b230b130 8 11 (-87492275760244) box11663_3_gram73 box11663_3_gram74
private theorem box11663_3_gram72_checked : box11663_3_gram72.checkToFrom row11663Orientation.signs (fun _ => false) box11663_3_gram71_left = true :=
  Tree.checkToFrom_split_eq box11663_3_gram72_run box11663_3_gram72_left_eq box11663_3_gram72_right_eq box11663_3_gram73_checked box11663_3_gram74_checked

private def box11663_3_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_3_gram71_right.bind (run row11663Orientation.signs 4 0x82b661b3b263b130))).map Grid.toRows)
private def box11663_3_gram75_run0 : Option (Grid 12) := box11663_3_gram75_run0Rows.map Grid.ofRows
private theorem box11663_3_gram75_run0_eq : (box11663_3_gram71_right.bind (run row11663Orientation.signs 4 0x82b661b3b263b130)) = box11663_3_gram75_run0 := by decide +kernel

private theorem box11663_3_gram75_run : box11663_3_gram71_right.bind (run row11663Orientation.signs 4 0x82b661b3b263b130) = box11663_3_gram75_run0 :=
  box11663_3_gram75_run0_eq

private def box11663_3_gram75_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_3_gram75_run0 0 0 8 11 (-87492275760244) false).map Grid.toRows)
private def box11663_3_gram75_left : Option (Grid 12) := box11663_3_gram75_leftRows.map Grid.ofRows
private theorem box11663_3_gram75_left_eq : splitChild? row11663Orientation.signs box11663_3_gram75_run0 0 0 8 11 (-87492275760244) false = box11663_3_gram75_left := by decide +kernel

private def box11663_3_gram75_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_3_gram75_run0 0 0 8 11 (-87492275760244) true).map Grid.toRows)
private def box11663_3_gram75_right : Option (Grid 12) := box11663_3_gram75_rightRows.map Grid.ofRows
private theorem box11663_3_gram75_right_eq : splitChild? row11663Orientation.signs box11663_3_gram75_run0 0 0 8 11 (-87492275760244) true = box11663_3_gram75_right := by decide +kernel

private def box11663_3_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_3_gram75_left.bind (run row11663Orientation.signs 23 0x81b991b8b198b13081b991b8b19891b6b086603232b08130619880b6b2869183603282b032b0b26096b860b881b3))).map Grid.toRows)
private def box11663_3_gram76_run0 : Option (Grid 12) := box11663_3_gram76_run0Rows.map Grid.ofRows
private theorem box11663_3_gram76_run0_eq : (box11663_3_gram75_left.bind (run row11663Orientation.signs 23 0x81b991b8b198b13081b991b8b19891b6b086603232b08130619880b6b2869183603282b032b0b26096b860b881b3)) = box11663_3_gram76_run0 := by decide +kernel

private theorem box11663_3_gram76_run : box11663_3_gram75_left.bind (run row11663Orientation.signs 23 0x81b991b8b198b13081b991b8b19891b6b086603232b08130619880b6b2869183603282b032b0b26096b860b881b3) = box11663_3_gram76_run0 :=
  box11663_3_gram76_run0_eq

def box11663_3_gram76 : Tree 12 := .close 23 0x81b991b8b198b13081b991b8b19891b6b086603232b08130619880b6b2869183603282b032b0b26096b860b881b3
private theorem box11663_3_gram76_checked : box11663_3_gram76.checkToFrom row11663Orientation.signs (fun _ => false) box11663_3_gram75_left = true :=
  Tree.checkToFrom_close_eq box11663_3_gram76_run (by decide +kernel)

private def box11663_3_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_3_gram75_right.bind (run row11663Orientation.signs 24 0x90b6b286928682b032b0b28682b0b28682b0b286603282b032b0b28682b0b28682b090b8b28682b0b26096b893b860b8))).map Grid.toRows)
private def box11663_3_gram77_run0 : Option (Grid 12) := box11663_3_gram77_run0Rows.map Grid.ofRows
private theorem box11663_3_gram77_run0_eq : (box11663_3_gram75_right.bind (run row11663Orientation.signs 24 0x90b6b286928682b032b0b28682b0b28682b0b286603282b032b0b28682b0b28682b090b8b28682b0b26096b893b860b8)) = box11663_3_gram77_run0 := by decide +kernel

private theorem box11663_3_gram77_run : box11663_3_gram75_right.bind (run row11663Orientation.signs 24 0x90b6b286928682b032b0b28682b0b28682b0b286603282b032b0b28682b0b28682b090b8b28682b0b26096b893b860b8) = box11663_3_gram77_run0 :=
  box11663_3_gram77_run0_eq

private def box11663_3_gram77_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_3_gram77_run0 0 0 0 11 (109450788945554) false).map Grid.toRows)
private def box11663_3_gram77_left : Option (Grid 12) := box11663_3_gram77_leftRows.map Grid.ofRows
private theorem box11663_3_gram77_left_eq : splitChild? row11663Orientation.signs box11663_3_gram77_run0 0 0 0 11 (109450788945554) false = box11663_3_gram77_left := by decide +kernel

private def box11663_3_gram77_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_3_gram77_run0 0 0 0 11 (109450788945554) true).map Grid.toRows)
private def box11663_3_gram77_right : Option (Grid 12) := box11663_3_gram77_rightRows.map Grid.ofRows
private theorem box11663_3_gram77_right_eq : splitChild? row11663Orientation.signs box11663_3_gram77_run0 0 0 0 11 (109450788945554) true = box11663_3_gram77_right := by decide +kernel

private def box11663_3_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_3_gram77_left.bind (run row11663Orientation.signs 24 0x1063603232616321213061b961989132932132b09380213090b880b6b286928681b391326132603282b032b0b1302130))).map Grid.toRows)
private def box11663_3_gram78_run0 : Option (Grid 12) := box11663_3_gram78_run0Rows.map Grid.ofRows
private theorem box11663_3_gram78_run0_eq : (box11663_3_gram77_left.bind (run row11663Orientation.signs 24 0x1063603232616321213061b961989132932132b09380213090b880b6b286928681b391326132603282b032b0b1302130)) = box11663_3_gram78_run0 := by decide +kernel

private theorem box11663_3_gram78_run : box11663_3_gram77_left.bind (run row11663Orientation.signs 24 0x1063603232616321213061b961989132932132b09380213090b880b6b286928681b391326132603282b032b0b1302130) = box11663_3_gram78_run0 :=
  box11663_3_gram78_run0_eq

def box11663_3_gram78 : Tree 12 := .close 24 0x1063603232616321213061b961989132932132b09380213090b880b6b286928681b391326132603282b032b0b1302130
private theorem box11663_3_gram78_checked : box11663_3_gram78.checkToFrom row11663Orientation.signs (fun _ => false) box11663_3_gram77_left = true :=
  Tree.checkToFrom_close_eq box11663_3_gram78_run (by decide +kernel)

private def box11663_3_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_3_gram77_right.bind (run row11663Orientation.signs 32 0x964343929342634264324361932132b0b2602140642063206198609891b690b642a56493a2934293409390414031a49093804310619860984093a0926432613243919041923140319321432140219380213091b8a0b890b680b6928642a5a29342939083a073a392913260324391932132b093808130213090b860b882b680b6b286928681b370b39132603282b032b09380b230b1302130))).map Grid.toRows)
private def box11663_3_gram79_run0 : Option (Grid 12) := box11663_3_gram79_run0Rows.map Grid.ofRows
private theorem box11663_3_gram79_run0_eq : (box11663_3_gram77_right.bind (run row11663Orientation.signs 32 0x964343929342634264324361932132b0b2602140642063206198609891b690b642a56493a2934293409390414031a49093804310619860984093a0926432613243919041923140319321432140219380213091b8a0b890b680b6928642a5a29342939083a073a392913260324391932132b093808130213090b860b882b680b6b286928681b370b39132603282b032b09380b230b1302130)) = box11663_3_gram79_run0 := by decide +kernel

private def box11663_3_gram79_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_3_gram79_run0.bind (run row11663Orientation.signs 32 0x964343929342634264324361932132b0b2602140642063206198609891b690b642a56493a2934293409390414031a49093804310619860984093a0926432613243919041923140319321432140219380213091b8a0b890b6))).map Grid.toRows)
private def box11663_3_gram79_run32 : Option (Grid 12) := box11663_3_gram79_run32Rows.map Grid.ofRows
private theorem box11663_3_gram79_run32_eq : (box11663_3_gram79_run0.bind (run row11663Orientation.signs 32 0x964343929342634264324361932132b0b2602140642063206198609891b690b642a56493a2934293409390414031a49093804310619860984093a0926432613243919041923140319321432140219380213091b8a0b890b6)) = box11663_3_gram79_run32 := by decide +kernel

private def box11663_3_gram79_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_3_gram79_run32.bind (run row11663Orientation.signs 12 0x964343929342634264324361932132b0b260214064206320))).map Grid.toRows)
private def box11663_3_gram79_run64 : Option (Grid 12) := box11663_3_gram79_run64Rows.map Grid.ofRows
private theorem box11663_3_gram79_run64_eq : (box11663_3_gram79_run32.bind (run row11663Orientation.signs 12 0x964343929342634264324361932132b0b260214064206320)) = box11663_3_gram79_run64 := by decide +kernel

private theorem box11663_3_gram79_run : box11663_3_gram77_right.bind (run row11663Orientation.signs 76 0x964343929342634264324361932132b0b2602140642063206198609891b690b642a56493a2934293409390414031a49093804310619860984093a0926432613243919041923140319321432140219380213091b8a0b890b680b6928642a5a29342939083a073a392913260324391932132b093808130213090b860b882b680b6b286928681b370b39132603282b032b09380b230b1302130) = box11663_3_gram79_run64 :=
  run_from_eq row11663Orientation.signs 32 44 0x964343929342634264324361932132b0b2602140642063206198609891b690b642a56493a2934293409390414031a49093804310619860984093a0926432613243919041923140319321432140219380213091b8a0b890b680b6928642a5a29342939083a073a392913260324391932132b093808130213090b860b882b680b6b286928681b370b39132603282b032b09380b230b1302130 box11663_3_gram79_run0_eq (run_from_eq row11663Orientation.signs 32 12 0x964343929342634264324361932132b0b2602140642063206198609891b690b642a56493a2934293409390414031a49093804310619860984093a0926432613243919041923140319321432140219380213091b8a0b890b6 box11663_3_gram79_run32_eq (box11663_3_gram79_run64_eq))

def box11663_3_gram79 : Tree 12 := .close 76 0x964343929342634264324361932132b0b2602140642063206198609891b690b642a56493a2934293409390414031a49093804310619860984093a0926432613243919041923140319321432140219380213091b8a0b890b680b6928642a5a29342939083a073a392913260324391932132b093808130213090b860b882b680b6b286928681b370b39132603282b032b09380b230b1302130
private theorem box11663_3_gram79_checked : box11663_3_gram79.checkToFrom row11663Orientation.signs (fun _ => false) box11663_3_gram77_right = true :=
  Tree.checkToFrom_close_eq box11663_3_gram79_run (by decide +kernel)

def box11663_3_gram77 : Tree 12 := .split 24 0x90b6b286928682b032b0b28682b0b28682b0b286603282b032b0b28682b0b28682b090b8b28682b0b26096b893b860b8 0 11 (109450788945554) box11663_3_gram78 box11663_3_gram79
private theorem box11663_3_gram77_checked : box11663_3_gram77.checkToFrom row11663Orientation.signs (fun _ => false) box11663_3_gram75_right = true :=
  Tree.checkToFrom_split_eq box11663_3_gram77_run box11663_3_gram77_left_eq box11663_3_gram77_right_eq box11663_3_gram78_checked box11663_3_gram79_checked

def box11663_3_gram75 : Tree 12 := .split 4 0x82b661b3b263b130 8 11 (-87492275760244) box11663_3_gram76 box11663_3_gram77
private theorem box11663_3_gram75_checked : box11663_3_gram75.checkToFrom row11663Orientation.signs (fun _ => false) box11663_3_gram71_right = true :=
  Tree.checkToFrom_split_eq box11663_3_gram75_run box11663_3_gram75_left_eq box11663_3_gram75_right_eq box11663_3_gram76_checked box11663_3_gram77_checked

def box11663_3_gram71 : Tree 12 := .split 0 0x0 3 11 (87492275760242) box11663_3_gram72 box11663_3_gram75
private theorem box11663_3_gram71_checked : box11663_3_gram71.checkToFrom row11663Orientation.signs (fun _ => false) box11663_3_gram65_right = true :=
  Tree.checkToFrom_split_eq box11663_3_gram71_run box11663_3_gram71_left_eq box11663_3_gram71_right_eq box11663_3_gram72_checked box11663_3_gram75_checked

def box11663_3_gram65 : Tree 12 := .split 2 0x82b6b263 0 11 (90287821381416) box11663_3_gram66 box11663_3_gram71
private theorem box11663_3_gram65_checked : box11663_3_gram65.checkToFrom row11663Orientation.signs (fun _ => false) box11663_3_gram55_right = true :=
  Tree.checkToFrom_split_eq box11663_3_gram65_run box11663_3_gram65_left_eq box11663_3_gram65_right_eq box11663_3_gram66_checked box11663_3_gram71_checked

def box11663_3_gram55 : Tree 12 := .split 1 0x96b8 3 11 (63937605559042) box11663_3_gram56 box11663_3_gram65
private theorem box11663_3_gram55_checked : box11663_3_gram55.checkToFrom row11663Orientation.signs (fun _ => false) box11663_3_gram54_left = true :=
  Tree.checkToFrom_split_eq box11663_3_gram55_run box11663_3_gram55_left_eq box11663_3_gram55_right_eq box11663_3_gram56_checked box11663_3_gram65_checked

private def box11663_3_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_3_gram54_right.bind (run row11663Orientation.signs 16 0x6032326096b8b89696b893b860b8b89696b8b89696b8b89696b890b6b89696b8))).map Grid.toRows)
private def box11663_3_gram80_run0 : Option (Grid 12) := box11663_3_gram80_run0Rows.map Grid.ofRows
private theorem box11663_3_gram80_run0_eq : (box11663_3_gram54_right.bind (run row11663Orientation.signs 16 0x6032326096b8b89696b893b860b8b89696b8b89696b8b89696b890b6b89696b8)) = box11663_3_gram80_run0 := by decide +kernel

private theorem box11663_3_gram80_run : box11663_3_gram54_right.bind (run row11663Orientation.signs 16 0x6032326096b8b89696b893b860b8b89696b8b89696b8b89696b890b6b89696b8) = box11663_3_gram80_run0 :=
  box11663_3_gram80_run0_eq

private def box11663_3_gram80_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_3_gram80_run0 0 0 3 11 (63937605559042) false).map Grid.toRows)
private def box11663_3_gram80_left : Option (Grid 12) := box11663_3_gram80_leftRows.map Grid.ofRows
private theorem box11663_3_gram80_left_eq : splitChild? row11663Orientation.signs box11663_3_gram80_run0 0 0 3 11 (63937605559042) false = box11663_3_gram80_left := by decide +kernel

private def box11663_3_gram80_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_3_gram80_run0 0 0 3 11 (63937605559042) true).map Grid.toRows)
private def box11663_3_gram80_right : Option (Grid 12) := box11663_3_gram80_rightRows.map Grid.ofRows
private theorem box11663_3_gram80_right_eq : splitChild? row11663Orientation.signs box11663_3_gram80_run0 0 0 3 11 (63937605559042) true = box11663_3_gram80_right := by decide +kernel

private def box11663_3_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_3_gram80_left.bind (run row11663Orientation.signs 32 0x923193212130321093b8b896928682b3b26382632163913292312130321096b893b863986198b896928681938163216332b06130213096b893b860b86398619882b6b89681939183b2638163b063603232b0613096b893b860b86398b896b263603232b096b893b8639893b6b896b2633260))).map Grid.toRows)
private def box11663_3_gram81_run0 : Option (Grid 12) := box11663_3_gram81_run0Rows.map Grid.ofRows
private theorem box11663_3_gram81_run0_eq : (box11663_3_gram80_left.bind (run row11663Orientation.signs 32 0x923193212130321093b8b896928682b3b26382632163913292312130321096b893b863986198b896928681938163216332b06130213096b893b860b86398619882b6b89681939183b2638163b063603232b0613096b893b860b86398b896b263603232b096b893b8639893b6b896b2633260)) = box11663_3_gram81_run0 := by decide +kernel

private def box11663_3_gram81_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_3_gram81_run0.bind (run row11663Orientation.signs 25 0x923193212130321093b8b896928682b3b26382632163913292312130321096b893b863986198b896928681938163216332b0))).map Grid.toRows)
private def box11663_3_gram81_run32 : Option (Grid 12) := box11663_3_gram81_run32Rows.map Grid.ofRows
private theorem box11663_3_gram81_run32_eq : (box11663_3_gram81_run0.bind (run row11663Orientation.signs 25 0x923193212130321093b8b896928682b3b26382632163913292312130321096b893b863986198b896928681938163216332b0)) = box11663_3_gram81_run32 := by decide +kernel

private theorem box11663_3_gram81_run : box11663_3_gram80_left.bind (run row11663Orientation.signs 57 0x923193212130321093b8b896928682b3b26382632163913292312130321096b893b863986198b896928681938163216332b06130213096b893b860b86398619882b6b89681939183b2638163b063603232b0613096b893b860b86398b896b263603232b096b893b8639893b6b896b2633260) = box11663_3_gram81_run32 :=
  run_from_eq row11663Orientation.signs 32 25 0x923193212130321093b8b896928682b3b26382632163913292312130321096b893b863986198b896928681938163216332b06130213096b893b860b86398619882b6b89681939183b2638163b063603232b0613096b893b860b86398b896b263603232b096b893b8639893b6b896b2633260 box11663_3_gram81_run0_eq (box11663_3_gram81_run32_eq)

def box11663_3_gram81 : Tree 12 := .close 57 0x923193212130321093b8b896928682b3b26382632163913292312130321096b893b863986198b896928681938163216332b06130213096b893b860b86398619882b6b89681939183b2638163b063603232b0613096b893b860b86398b896b263603232b096b893b8639893b6b896b2633260
private theorem box11663_3_gram81_checked : box11663_3_gram81.checkToFrom row11663Orientation.signs (fun _ => false) box11663_3_gram80_left = true :=
  Tree.checkToFrom_close_eq box11663_3_gram81_run (by decide +kernel)

private def box11663_3_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_3_gram80_right.bind (run row11663Orientation.signs 32 0x93212130931090b63296928621939263603292319031932132b09130213082b9609892b682b690b6b896b296b0962193b263926360329231903132609130213096b893b8609890b6b896903132609130609890b6603290313260913096b893b890b8639860986032903132609130b896918396b893b860b893b692b6b89681b363b890b8b130))).map Grid.toRows)
private def box11663_3_gram82_run0 : Option (Grid 12) := box11663_3_gram82_run0Rows.map Grid.ofRows
private theorem box11663_3_gram82_run0_eq : (box11663_3_gram80_right.bind (run row11663Orientation.signs 32 0x93212130931090b63296928621939263603292319031932132b09130213082b9609892b682b690b6b896b296b0962193b263926360329231903132609130213096b893b8609890b6b896903132609130609890b6603290313260913096b893b890b8639860986032903132609130b896918396b893b860b893b692b6b89681b363b890b8b130)) = box11663_3_gram82_run0 := by decide +kernel

private def box11663_3_gram82_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_3_gram82_run0.bind (run row11663Orientation.signs 32 0x93212130931090b63296928621939263603292319031932132b09130213082b9609892b682b690b6b896b296b0962193b263926360329231903132609130213096b893b86098))).map Grid.toRows)
private def box11663_3_gram82_run32 : Option (Grid 12) := box11663_3_gram82_run32Rows.map Grid.ofRows
private theorem box11663_3_gram82_run32_eq : (box11663_3_gram82_run0.bind (run row11663Orientation.signs 32 0x93212130931090b63296928621939263603292319031932132b09130213082b9609892b682b690b6b896b296b0962193b263926360329231903132609130213096b893b86098)) = box11663_3_gram82_run32 := by decide +kernel

private def box11663_3_gram82_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_3_gram82_run32.bind (run row11663Orientation.signs 3 0x932121309310))).map Grid.toRows)
private def box11663_3_gram82_run64 : Option (Grid 12) := box11663_3_gram82_run64Rows.map Grid.ofRows
private theorem box11663_3_gram82_run64_eq : (box11663_3_gram82_run32.bind (run row11663Orientation.signs 3 0x932121309310)) = box11663_3_gram82_run64 := by decide +kernel

private theorem box11663_3_gram82_run : box11663_3_gram80_right.bind (run row11663Orientation.signs 67 0x93212130931090b63296928621939263603292319031932132b09130213082b9609892b682b690b6b896b296b0962193b263926360329231903132609130213096b893b8609890b6b896903132609130609890b6603290313260913096b893b890b8639860986032903132609130b896918396b893b860b893b692b6b89681b363b890b8b130) = box11663_3_gram82_run64 :=
  run_from_eq row11663Orientation.signs 32 35 0x93212130931090b63296928621939263603292319031932132b09130213082b9609892b682b690b6b896b296b0962193b263926360329231903132609130213096b893b8609890b6b896903132609130609890b6603290313260913096b893b890b8639860986032903132609130b896918396b893b860b893b692b6b89681b363b890b8b130 box11663_3_gram82_run0_eq (run_from_eq row11663Orientation.signs 32 3 0x93212130931090b63296928621939263603292319031932132b09130213082b9609892b682b690b6b896b296b0962193b263926360329231903132609130213096b893b86098 box11663_3_gram82_run32_eq (box11663_3_gram82_run64_eq))

def box11663_3_gram82 : Tree 12 := .close 67 0x93212130931090b63296928621939263603292319031932132b09130213082b9609892b682b690b6b896b296b0962193b263926360329231903132609130213096b893b8609890b6b896903132609130609890b6603290313260913096b893b890b8639860986032903132609130b896918396b893b860b893b692b6b89681b363b890b8b130
private theorem box11663_3_gram82_checked : box11663_3_gram82.checkToFrom row11663Orientation.signs (fun _ => false) box11663_3_gram80_right = true :=
  Tree.checkToFrom_close_eq box11663_3_gram82_run (by decide +kernel)

def box11663_3_gram80 : Tree 12 := .split 16 0x6032326096b8b89696b893b860b8b89696b8b89696b8b89696b890b6b89696b8 3 11 (63937605559042) box11663_3_gram81 box11663_3_gram82
private theorem box11663_3_gram80_checked : box11663_3_gram80.checkToFrom row11663Orientation.signs (fun _ => false) box11663_3_gram54_right = true :=
  Tree.checkToFrom_split_eq box11663_3_gram80_run box11663_3_gram80_left_eq box11663_3_gram80_right_eq box11663_3_gram81_checked box11663_3_gram82_checked

def box11663_3_gram54 : Tree 12 := .split 0 0x0 8 11 (-63937605559043) box11663_3_gram55 box11663_3_gram80
private theorem box11663_3_gram54_checked : box11663_3_gram54.checkToFrom row11663Orientation.signs (fun _ => false) box11663_3_gram53_left = true :=
  Tree.checkToFrom_split_eq box11663_3_gram54_run box11663_3_gram54_left_eq box11663_3_gram54_right_eq box11663_3_gram55_checked box11663_3_gram80_checked

private def box11663_3_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_3_gram53_right.bind (run row11663Orientation.signs 1 0xb230))).map Grid.toRows)
private def box11663_3_gram83_run0 : Option (Grid 12) := box11663_3_gram83_run0Rows.map Grid.ofRows
private theorem box11663_3_gram83_run0_eq : (box11663_3_gram53_right.bind (run row11663Orientation.signs 1 0xb230)) = box11663_3_gram83_run0 := by decide +kernel

private theorem box11663_3_gram83_run : box11663_3_gram53_right.bind (run row11663Orientation.signs 1 0xb230) = box11663_3_gram83_run0 :=
  box11663_3_gram83_run0_eq

private def box11663_3_gram83_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_3_gram83_run0 0 0 8 11 (-63937605559043) false).map Grid.toRows)
private def box11663_3_gram83_left : Option (Grid 12) := box11663_3_gram83_leftRows.map Grid.ofRows
private theorem box11663_3_gram83_left_eq : splitChild? row11663Orientation.signs box11663_3_gram83_run0 0 0 8 11 (-63937605559043) false = box11663_3_gram83_left := by decide +kernel

private def box11663_3_gram83_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_3_gram83_run0 0 0 8 11 (-63937605559043) true).map Grid.toRows)
private def box11663_3_gram83_right : Option (Grid 12) := box11663_3_gram83_rightRows.map Grid.ofRows
private theorem box11663_3_gram83_right_eq : splitChild? row11663Orientation.signs box11663_3_gram83_run0 0 0 8 11 (-63937605559043) true = box11663_3_gram83_right := by decide +kernel

private def box11663_3_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_3_gram83_left.bind (run row11663Orientation.signs 1 0x82b6))).map Grid.toRows)
private def box11663_3_gram84_run0 : Option (Grid 12) := box11663_3_gram84_run0Rows.map Grid.ofRows
private theorem box11663_3_gram84_run0_eq : (box11663_3_gram83_left.bind (run row11663Orientation.signs 1 0x82b6)) = box11663_3_gram84_run0 := by decide +kernel

private theorem box11663_3_gram84_run : box11663_3_gram83_left.bind (run row11663Orientation.signs 1 0x82b6) = box11663_3_gram84_run0 :=
  box11663_3_gram84_run0_eq

private def box11663_3_gram84_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_3_gram84_run0 0 0 3 11 (63937605559042) false).map Grid.toRows)
private def box11663_3_gram84_left : Option (Grid 12) := box11663_3_gram84_leftRows.map Grid.ofRows
private theorem box11663_3_gram84_left_eq : splitChild? row11663Orientation.signs box11663_3_gram84_run0 0 0 3 11 (63937605559042) false = box11663_3_gram84_left := by decide +kernel

private def box11663_3_gram84_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_3_gram84_run0 0 0 3 11 (63937605559042) true).map Grid.toRows)
private def box11663_3_gram84_right : Option (Grid 12) := box11663_3_gram84_rightRows.map Grid.ofRows
private theorem box11663_3_gram84_right_eq : splitChild? row11663Orientation.signs box11663_3_gram84_run0 0 0 3 11 (63937605559042) true = box11663_3_gram84_right := by decide +kernel

private def box11663_3_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_3_gram84_left.bind (run row11663Orientation.signs 9 0xb36232b0b230b320632032b660b3b063b230))).map Grid.toRows)
private def box11663_3_gram85_run0 : Option (Grid 12) := box11663_3_gram85_run0Rows.map Grid.ofRows
private theorem box11663_3_gram85_run0_eq : (box11663_3_gram84_left.bind (run row11663Orientation.signs 9 0xb36232b0b230b320632032b660b3b063b230)) = box11663_3_gram85_run0 := by decide +kernel

private theorem box11663_3_gram85_run : box11663_3_gram84_left.bind (run row11663Orientation.signs 9 0xb36232b0b230b320632032b660b3b063b230) = box11663_3_gram85_run0 :=
  box11663_3_gram85_run0_eq

def box11663_3_gram85 : Tree 12 := .close 9 0xb36232b0b230b320632032b660b3b063b230
private theorem box11663_3_gram85_checked : box11663_3_gram85.checkToFrom row11663Orientation.signs (fun _ => false) box11663_3_gram84_left = true :=
  Tree.checkToFrom_close_eq box11663_3_gram85_run (by decide +kernel)

private theorem box11663_3_gram86_run : box11663_3_gram84_right.bind (run row11663Orientation.signs 0 0x0) = box11663_3_gram84_right :=
  run_from_zero row11663Orientation.signs 0 box11663_3_gram84_right

private def box11663_3_gram86_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_3_gram84_right 0 0 0 11 (166939691637968) false).map Grid.toRows)
private def box11663_3_gram86_left : Option (Grid 12) := box11663_3_gram86_leftRows.map Grid.ofRows
private theorem box11663_3_gram86_left_eq : splitChild? row11663Orientation.signs box11663_3_gram84_right 0 0 0 11 (166939691637968) false = box11663_3_gram86_left := by decide +kernel

private def box11663_3_gram86_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_3_gram84_right 0 0 0 11 (166939691637968) true).map Grid.toRows)
private def box11663_3_gram86_right : Option (Grid 12) := box11663_3_gram86_rightRows.map Grid.ofRows
private theorem box11663_3_gram86_right_eq : splitChild? row11663Orientation.signs box11663_3_gram84_right 0 0 0 11 (166939691637968) true = box11663_3_gram86_right := by decide +kernel

private def box11663_3_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_3_gram86_left.bind (run row11663Orientation.signs 9 0xb26332b0b26332b0b26332b070b3b26332b0))).map Grid.toRows)
private def box11663_3_gram87_run0 : Option (Grid 12) := box11663_3_gram87_run0Rows.map Grid.ofRows
private theorem box11663_3_gram87_run0_eq : (box11663_3_gram86_left.bind (run row11663Orientation.signs 9 0xb26332b0b26332b0b26332b070b3b26332b0)) = box11663_3_gram87_run0 := by decide +kernel

private theorem box11663_3_gram87_run : box11663_3_gram86_left.bind (run row11663Orientation.signs 9 0xb26332b0b26332b0b26332b070b3b26332b0) = box11663_3_gram87_run0 :=
  box11663_3_gram87_run0_eq

private def box11663_3_gram87_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_3_gram87_run0 0 0 3 11 (87492275760242) false).map Grid.toRows)
private def box11663_3_gram87_left : Option (Grid 12) := box11663_3_gram87_leftRows.map Grid.ofRows
private theorem box11663_3_gram87_left_eq : splitChild? row11663Orientation.signs box11663_3_gram87_run0 0 0 3 11 (87492275760242) false = box11663_3_gram87_left := by decide +kernel

private def box11663_3_gram87_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_3_gram87_run0 0 0 3 11 (87492275760242) true).map Grid.toRows)
private def box11663_3_gram87_right : Option (Grid 12) := box11663_3_gram87_rightRows.map Grid.ofRows
private theorem box11663_3_gram87_right_eq : splitChild? row11663Orientation.signs box11663_3_gram87_run0 0 0 3 11 (87492275760242) true = box11663_3_gram87_right := by decide +kernel

private def box11663_3_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_3_gram87_left.bind (run row11663Orientation.signs 23 0x321032b821b882b681728732b13282b032b0b280b23072302130b82082b632b672b370b3b26372b032b0b230b130))).map Grid.toRows)
private def box11663_3_gram88_run0 : Option (Grid 12) := box11663_3_gram88_run0Rows.map Grid.ofRows
private theorem box11663_3_gram88_run0_eq : (box11663_3_gram87_left.bind (run row11663Orientation.signs 23 0x321032b821b882b681728732b13282b032b0b280b23072302130b82082b632b672b370b3b26372b032b0b230b130)) = box11663_3_gram88_run0 := by decide +kernel

private theorem box11663_3_gram88_run : box11663_3_gram87_left.bind (run row11663Orientation.signs 23 0x321032b821b882b681728732b13282b032b0b280b23072302130b82082b632b672b370b3b26372b032b0b230b130) = box11663_3_gram88_run0 :=
  box11663_3_gram88_run0_eq

def box11663_3_gram88 : Tree 12 := .close 23 0x321032b821b882b681728732b13282b032b0b280b23072302130b82082b632b672b370b3b26372b032b0b230b130
private theorem box11663_3_gram88_checked : box11663_3_gram88.checkToFrom row11663Orientation.signs (fun _ => false) box11663_3_gram87_left = true :=
  Tree.checkToFrom_close_eq box11663_3_gram88_run (by decide +kernel)

private def box11663_3_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_3_gram87_right.bind (run row11663Orientation.signs 8 0x2130b26332b060b3b263603232b0b130))).map Grid.toRows)
private def box11663_3_gram89_run0 : Option (Grid 12) := box11663_3_gram89_run0Rows.map Grid.ofRows
private theorem box11663_3_gram89_run0_eq : (box11663_3_gram87_right.bind (run row11663Orientation.signs 8 0x2130b26332b060b3b263603232b0b130)) = box11663_3_gram89_run0 := by decide +kernel

private theorem box11663_3_gram89_run : box11663_3_gram87_right.bind (run row11663Orientation.signs 8 0x2130b26332b060b3b263603232b0b130) = box11663_3_gram89_run0 :=
  box11663_3_gram89_run0_eq

private def box11663_3_gram89_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_3_gram89_run0 0 0 8 11 (-87492275760244) false).map Grid.toRows)
private def box11663_3_gram89_left : Option (Grid 12) := box11663_3_gram89_leftRows.map Grid.ofRows
private theorem box11663_3_gram89_left_eq : splitChild? row11663Orientation.signs box11663_3_gram89_run0 0 0 8 11 (-87492275760244) false = box11663_3_gram89_left := by decide +kernel

private def box11663_3_gram89_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_3_gram89_run0 0 0 8 11 (-87492275760244) true).map Grid.toRows)
private def box11663_3_gram89_right : Option (Grid 12) := box11663_3_gram89_rightRows.map Grid.ofRows
private theorem box11663_3_gram89_right_eq : splitChild? row11663Orientation.signs box11663_3_gram89_run0 0 0 8 11 (-87492275760244) true = box11663_3_gram89_right := by decide +kernel

private def box11663_3_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_3_gram89_left.bind (run row11663Orientation.signs 18 0x218081302130321080b6b086218360826032823132b0b280813021b860b882b680b681b3))).map Grid.toRows)
private def box11663_3_gram90_run0 : Option (Grid 12) := box11663_3_gram90_run0Rows.map Grid.ofRows
private theorem box11663_3_gram90_run0_eq : (box11663_3_gram89_left.bind (run row11663Orientation.signs 18 0x218081302130321080b6b086218360826032823132b0b280813021b860b882b680b681b3)) = box11663_3_gram90_run0 := by decide +kernel

private theorem box11663_3_gram90_run : box11663_3_gram89_left.bind (run row11663Orientation.signs 18 0x218081302130321080b6b086218360826032823132b0b280813021b860b882b680b681b3) = box11663_3_gram90_run0 :=
  box11663_3_gram90_run0_eq

def box11663_3_gram90 : Tree 12 := .close 18 0x218081302130321080b6b086218360826032823132b0b280813021b860b882b680b681b3
private theorem box11663_3_gram90_checked : box11663_3_gram90.checkToFrom row11663Orientation.signs (fun _ => false) box11663_3_gram89_left = true :=
  Tree.checkToFrom_close_eq box11663_3_gram90_run (by decide +kernel)

private def box11663_3_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_3_gram89_right.bind (run row11663Orientation.signs 5 0x92b696b893b881b2b280))).map Grid.toRows)
private def box11663_3_gram91_run0 : Option (Grid 12) := box11663_3_gram91_run0Rows.map Grid.ofRows
private theorem box11663_3_gram91_run0_eq : (box11663_3_gram89_right.bind (run row11663Orientation.signs 5 0x92b696b893b881b2b280)) = box11663_3_gram91_run0 := by decide +kernel

private theorem box11663_3_gram91_run : box11663_3_gram89_right.bind (run row11663Orientation.signs 5 0x92b696b893b881b2b280) = box11663_3_gram91_run0 :=
  box11663_3_gram91_run0_eq

private def box11663_3_gram91_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_3_gram91_run0 0 0 0 11 (147776724073830) false).map Grid.toRows)
private def box11663_3_gram91_left : Option (Grid 12) := box11663_3_gram91_leftRows.map Grid.ofRows
private theorem box11663_3_gram91_left_eq : splitChild? row11663Orientation.signs box11663_3_gram91_run0 0 0 0 11 (147776724073830) false = box11663_3_gram91_left := by decide +kernel

private def box11663_3_gram91_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_3_gram91_run0 0 0 0 11 (147776724073830) true).map Grid.toRows)
private def box11663_3_gram91_right : Option (Grid 12) := box11663_3_gram91_rightRows.map Grid.ofRows
private theorem box11663_3_gram91_right_eq : splitChild? row11663Orientation.signs box11663_3_gram91_run0 0 0 0 11 (147776724073830) true = box11663_3_gram91_right := by decide +kernel

private def box11663_3_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_3_gram91_left.bind (run row11663Orientation.signs 23 0x42a5a493a2934293a392934193214321213091b8928642a5a2832183a273a3929132813282b072b032b0b280b130))).map Grid.toRows)
private def box11663_3_gram92_run0 : Option (Grid 12) := box11663_3_gram92_run0Rows.map Grid.ofRows
private theorem box11663_3_gram92_run0_eq : (box11663_3_gram91_left.bind (run row11663Orientation.signs 23 0x42a5a493a2934293a392934193214321213091b8928642a5a2832183a273a3929132813282b072b032b0b280b130)) = box11663_3_gram92_run0 := by decide +kernel

private theorem box11663_3_gram92_run : box11663_3_gram91_left.bind (run row11663Orientation.signs 23 0x42a5a493a2934293a392934193214321213091b8928642a5a2832183a273a3929132813282b072b032b0b280b130) = box11663_3_gram92_run0 :=
  box11663_3_gram92_run0_eq

def box11663_3_gram92 : Tree 12 := .close 23 0x42a5a493a2934293a392934193214321213091b8928642a5a2832183a273a3929132813282b072b032b0b280b130
private theorem box11663_3_gram92_checked : box11663_3_gram92.checkToFrom row11663Orientation.signs (fun _ => false) box11663_3_gram91_left = true :=
  Tree.checkToFrom_close_eq box11663_3_gram92_run (by decide +kernel)

private def box11663_3_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_3_gram91_right.bind (run row11663Orientation.signs 6 0x312032b821b882b6b230b130))).map Grid.toRows)
private def box11663_3_gram93_run0 : Option (Grid 12) := box11663_3_gram93_run0Rows.map Grid.ofRows
private theorem box11663_3_gram93_run0_eq : (box11663_3_gram91_right.bind (run row11663Orientation.signs 6 0x312032b821b882b6b230b130)) = box11663_3_gram93_run0 := by decide +kernel

private theorem box11663_3_gram93_run : box11663_3_gram91_right.bind (run row11663Orientation.signs 6 0x312032b821b882b6b230b130) = box11663_3_gram93_run0 :=
  box11663_3_gram93_run0_eq

def box11663_3_gram93 : Tree 12 := .close 6 0x312032b821b882b6b230b130
private theorem box11663_3_gram93_checked : box11663_3_gram93.checkToFrom row11663Orientation.signs (fun _ => false) box11663_3_gram91_right = true :=
  Tree.checkToFrom_close_eq box11663_3_gram93_run (by decide +kernel)

def box11663_3_gram91 : Tree 12 := .split 5 0x92b696b893b881b2b280 0 11 (147776724073830) box11663_3_gram92 box11663_3_gram93
private theorem box11663_3_gram91_checked : box11663_3_gram91.checkToFrom row11663Orientation.signs (fun _ => false) box11663_3_gram89_right = true :=
  Tree.checkToFrom_split_eq box11663_3_gram91_run box11663_3_gram91_left_eq box11663_3_gram91_right_eq box11663_3_gram92_checked box11663_3_gram93_checked

def box11663_3_gram89 : Tree 12 := .split 8 0x2130b26332b060b3b263603232b0b130 8 11 (-87492275760244) box11663_3_gram90 box11663_3_gram91
private theorem box11663_3_gram89_checked : box11663_3_gram89.checkToFrom row11663Orientation.signs (fun _ => false) box11663_3_gram87_right = true :=
  Tree.checkToFrom_split_eq box11663_3_gram89_run box11663_3_gram89_left_eq box11663_3_gram89_right_eq box11663_3_gram90_checked box11663_3_gram91_checked

def box11663_3_gram87 : Tree 12 := .split 9 0xb26332b0b26332b0b26332b070b3b26332b0 3 11 (87492275760242) box11663_3_gram88 box11663_3_gram89
private theorem box11663_3_gram87_checked : box11663_3_gram87.checkToFrom row11663Orientation.signs (fun _ => false) box11663_3_gram86_left = true :=
  Tree.checkToFrom_split_eq box11663_3_gram87_run box11663_3_gram87_left_eq box11663_3_gram87_right_eq box11663_3_gram88_checked box11663_3_gram89_checked

private def box11663_3_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_3_gram86_right.bind (run row11663Orientation.signs 10 0xb26332b0b230b26332b0b23032b0b26332b0b230))).map Grid.toRows)
private def box11663_3_gram94_run0 : Option (Grid 12) := box11663_3_gram94_run0Rows.map Grid.ofRows
private theorem box11663_3_gram94_run0_eq : (box11663_3_gram86_right.bind (run row11663Orientation.signs 10 0xb26332b0b230b26332b0b23032b0b26332b0b230)) = box11663_3_gram94_run0 := by decide +kernel

private theorem box11663_3_gram94_run : box11663_3_gram86_right.bind (run row11663Orientation.signs 10 0xb26332b0b230b26332b0b23032b0b26332b0b230) = box11663_3_gram94_run0 :=
  box11663_3_gram94_run0_eq

private def box11663_3_gram94_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_3_gram94_run0 0 0 3 11 (87492275760242) false).map Grid.toRows)
private def box11663_3_gram94_left : Option (Grid 12) := box11663_3_gram94_leftRows.map Grid.ofRows
private theorem box11663_3_gram94_left_eq : splitChild? row11663Orientation.signs box11663_3_gram94_run0 0 0 3 11 (87492275760242) false = box11663_3_gram94_left := by decide +kernel

private def box11663_3_gram94_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_3_gram94_run0 0 0 3 11 (87492275760242) true).map Grid.toRows)
private def box11663_3_gram94_right : Option (Grid 12) := box11663_3_gram94_rightRows.map Grid.ofRows
private theorem box11663_3_gram94_right_eq : splitChild? row11663Orientation.signs box11663_3_gram94_run0 0 0 3 11 (87492275760242) true = box11663_3_gram94_right := by decide +kernel

private def box11663_3_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_3_gram94_left.bind (run row11663Orientation.signs 8 0x321032b621b3b26332b0b230b1302130))).map Grid.toRows)
private def box11663_3_gram95_run0 : Option (Grid 12) := box11663_3_gram95_run0Rows.map Grid.ofRows
private theorem box11663_3_gram95_run0_eq : (box11663_3_gram94_left.bind (run row11663Orientation.signs 8 0x321032b621b3b26332b0b230b1302130)) = box11663_3_gram95_run0 := by decide +kernel

private theorem box11663_3_gram95_run : box11663_3_gram94_left.bind (run row11663Orientation.signs 8 0x321032b621b3b26332b0b230b1302130) = box11663_3_gram95_run0 :=
  box11663_3_gram95_run0_eq

def box11663_3_gram95 : Tree 12 := .close 8 0x321032b621b3b26332b0b230b1302130
private theorem box11663_3_gram95_checked : box11663_3_gram95.checkToFrom row11663Orientation.signs (fun _ => false) box11663_3_gram94_left = true :=
  Tree.checkToFrom_close_eq box11663_3_gram95_run (by decide +kernel)

private def box11663_3_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_3_gram94_right.bind (run row11663Orientation.signs 15 0x7182873272b172b032b0b280b230213082b672b632b6b26332b0b230b130))).map Grid.toRows)
private def box11663_3_gram96_run0 : Option (Grid 12) := box11663_3_gram96_run0Rows.map Grid.ofRows
private theorem box11663_3_gram96_run0_eq : (box11663_3_gram94_right.bind (run row11663Orientation.signs 15 0x7182873272b172b032b0b280b230213082b672b632b6b26332b0b230b130)) = box11663_3_gram96_run0 := by decide +kernel

private theorem box11663_3_gram96_run : box11663_3_gram94_right.bind (run row11663Orientation.signs 15 0x7182873272b172b032b0b280b230213082b672b632b6b26332b0b230b130) = box11663_3_gram96_run0 :=
  box11663_3_gram96_run0_eq

def box11663_3_gram96 : Tree 12 := .close 15 0x7182873272b172b032b0b280b230213082b672b632b6b26332b0b230b130
private theorem box11663_3_gram96_checked : box11663_3_gram96.checkToFrom row11663Orientation.signs (fun _ => false) box11663_3_gram94_right = true :=
  Tree.checkToFrom_close_eq box11663_3_gram96_run (by decide +kernel)

def box11663_3_gram94 : Tree 12 := .split 10 0xb26332b0b230b26332b0b23032b0b26332b0b230 3 11 (87492275760242) box11663_3_gram95 box11663_3_gram96
private theorem box11663_3_gram94_checked : box11663_3_gram94.checkToFrom row11663Orientation.signs (fun _ => false) box11663_3_gram86_right = true :=
  Tree.checkToFrom_split_eq box11663_3_gram94_run box11663_3_gram94_left_eq box11663_3_gram94_right_eq box11663_3_gram95_checked box11663_3_gram96_checked

def box11663_3_gram86 : Tree 12 := .split 0 0x0 0 11 (166939691637968) box11663_3_gram87 box11663_3_gram94
private theorem box11663_3_gram86_checked : box11663_3_gram86.checkToFrom row11663Orientation.signs (fun _ => false) box11663_3_gram84_right = true :=
  Tree.checkToFrom_split_eq box11663_3_gram86_run box11663_3_gram86_left_eq box11663_3_gram86_right_eq box11663_3_gram87_checked box11663_3_gram94_checked

def box11663_3_gram84 : Tree 12 := .split 1 0x82b6 3 11 (63937605559042) box11663_3_gram85 box11663_3_gram86
private theorem box11663_3_gram84_checked : box11663_3_gram84.checkToFrom row11663Orientation.signs (fun _ => false) box11663_3_gram83_left = true :=
  Tree.checkToFrom_split_eq box11663_3_gram84_run box11663_3_gram84_left_eq box11663_3_gram84_right_eq box11663_3_gram85_checked box11663_3_gram86_checked

private def box11663_3_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_3_gram83_right.bind (run row11663Orientation.signs 16 0x96b890b8b89696b8b89696b8b89696b8b89696b8b89696b8b89696b8b89696b8))).map Grid.toRows)
private def box11663_3_gram97_run0 : Option (Grid 12) := box11663_3_gram97_run0Rows.map Grid.ofRows
private theorem box11663_3_gram97_run0_eq : (box11663_3_gram83_right.bind (run row11663Orientation.signs 16 0x96b890b8b89696b8b89696b8b89696b8b89696b8b89696b8b89696b8b89696b8)) = box11663_3_gram97_run0 := by decide +kernel

private theorem box11663_3_gram97_run : box11663_3_gram83_right.bind (run row11663Orientation.signs 16 0x96b890b8b89696b8b89696b8b89696b8b89696b8b89696b8b89696b8b89696b8) = box11663_3_gram97_run0 :=
  box11663_3_gram97_run0_eq

private def box11663_3_gram97_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_3_gram97_run0 0 0 3 11 (63937605559042) false).map Grid.toRows)
private def box11663_3_gram97_left : Option (Grid 12) := box11663_3_gram97_leftRows.map Grid.ofRows
private theorem box11663_3_gram97_left_eq : splitChild? row11663Orientation.signs box11663_3_gram97_run0 0 0 3 11 (63937605559042) false = box11663_3_gram97_left := by decide +kernel

private def box11663_3_gram97_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_3_gram97_run0 0 0 3 11 (63937605559042) true).map Grid.toRows)
private def box11663_3_gram97_right : Option (Grid 12) := box11663_3_gram97_rightRows.map Grid.ofRows
private theorem box11663_3_gram97_right_eq : splitChild? row11663Orientation.signs box11663_3_gram97_run0 0 0 3 11 (63937605559042) true = box11663_3_gram97_right := by decide +kernel

private def box11663_3_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_3_gram97_left.bind (run row11663Orientation.signs 10 0x63203298609893b692b682b690b660b3b063b230))).map Grid.toRows)
private def box11663_3_gram98_run0 : Option (Grid 12) := box11663_3_gram98_run0Rows.map Grid.ofRows
private theorem box11663_3_gram98_run0_eq : (box11663_3_gram97_left.bind (run row11663Orientation.signs 10 0x63203298609893b692b682b690b660b3b063b230)) = box11663_3_gram98_run0 := by decide +kernel

private theorem box11663_3_gram98_run : box11663_3_gram97_left.bind (run row11663Orientation.signs 10 0x63203298609893b692b682b690b660b3b063b230) = box11663_3_gram98_run0 :=
  box11663_3_gram98_run0_eq

def box11663_3_gram98 : Tree 12 := .close 10 0x63203298609893b692b682b690b660b3b063b230
private theorem box11663_3_gram98_checked : box11663_3_gram98.checkToFrom row11663Orientation.signs (fun _ => false) box11663_3_gram97_left = true :=
  Tree.checkToFrom_close_eq box11663_3_gram98_run (by decide +kernel)

private def box11663_3_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_3_gram97_right.bind (run row11663Orientation.signs 32 0xb296b26392313260213093b860b892b680b6b263b063913260323260213060b8639892b680b6b896b263b0636032326096b893b863b860b8609893b690b6b89660b3b0636032326096b863b8b89660b3))).map Grid.toRows)
private def box11663_3_gram99_run0 : Option (Grid 12) := box11663_3_gram99_run0Rows.map Grid.ofRows
private theorem box11663_3_gram99_run0_eq : (box11663_3_gram97_right.bind (run row11663Orientation.signs 32 0xb296b26392313260213093b860b892b680b6b263b063913260323260213060b8639892b680b6b896b263b0636032326096b893b863b860b8609893b690b6b89660b3b0636032326096b863b8b89660b3)) = box11663_3_gram99_run0 := by decide +kernel

private def box11663_3_gram99_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_3_gram99_run0.bind (run row11663Orientation.signs 8 0xb296b26392313260213093b860b892b6))).map Grid.toRows)
private def box11663_3_gram99_run32 : Option (Grid 12) := box11663_3_gram99_run32Rows.map Grid.ofRows
private theorem box11663_3_gram99_run32_eq : (box11663_3_gram99_run0.bind (run row11663Orientation.signs 8 0xb296b26392313260213093b860b892b6)) = box11663_3_gram99_run32 := by decide +kernel

private theorem box11663_3_gram99_run : box11663_3_gram97_right.bind (run row11663Orientation.signs 40 0xb296b26392313260213093b860b892b680b6b263b063913260323260213060b8639892b680b6b896b263b0636032326096b893b863b860b8609893b690b6b89660b3b0636032326096b863b8b89660b3) = box11663_3_gram99_run32 :=
  run_from_eq row11663Orientation.signs 32 8 0xb296b26392313260213093b860b892b680b6b263b063913260323260213060b8639892b680b6b896b263b0636032326096b893b863b860b8609893b690b6b89660b3b0636032326096b863b8b89660b3 box11663_3_gram99_run0_eq (box11663_3_gram99_run32_eq)

def box11663_3_gram99 : Tree 12 := .close 40 0xb296b26392313260213093b860b892b680b6b263b063913260323260213060b8639892b680b6b896b263b0636032326096b893b863b860b8609893b690b6b89660b3b0636032326096b863b8b89660b3
private theorem box11663_3_gram99_checked : box11663_3_gram99.checkToFrom row11663Orientation.signs (fun _ => false) box11663_3_gram97_right = true :=
  Tree.checkToFrom_close_eq box11663_3_gram99_run (by decide +kernel)

def box11663_3_gram97 : Tree 12 := .split 16 0x96b890b8b89696b8b89696b8b89696b8b89696b8b89696b8b89696b8b89696b8 3 11 (63937605559042) box11663_3_gram98 box11663_3_gram99
private theorem box11663_3_gram97_checked : box11663_3_gram97.checkToFrom row11663Orientation.signs (fun _ => false) box11663_3_gram83_right = true :=
  Tree.checkToFrom_split_eq box11663_3_gram97_run box11663_3_gram97_left_eq box11663_3_gram97_right_eq box11663_3_gram98_checked box11663_3_gram99_checked

def box11663_3_gram83 : Tree 12 := .split 1 0xb230 8 11 (-63937605559043) box11663_3_gram84 box11663_3_gram97
private theorem box11663_3_gram83_checked : box11663_3_gram83.checkToFrom row11663Orientation.signs (fun _ => false) box11663_3_gram53_right = true :=
  Tree.checkToFrom_split_eq box11663_3_gram83_run box11663_3_gram83_left_eq box11663_3_gram83_right_eq box11663_3_gram84_checked box11663_3_gram97_checked

def box11663_3_gram53 : Tree 12 := .split 0 0x0 0 11 (128613756509692) box11663_3_gram54 box11663_3_gram83
theorem box11663_3_gram53_checked : box11663_3_gram53.checkToFrom row11663Orientation.signs (fun _ => false) box11663_3_gram33_right = true :=
  Tree.checkToFrom_split_eq box11663_3_gram53_run box11663_3_gram53_left_eq box11663_3_gram53_right_eq box11663_3_gram54_checked box11663_3_gram83_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
