module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11663Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11663Box13.Bounds

/-! # Gram checks for row 11663 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box11663_13_gram53_run : box11663_13_gram52_left.bind (run row11663Orientation.signs 0 0x0) = box11663_13_gram52_left :=
  run_from_zero row11663Orientation.signs 0 box11663_13_gram52_left

private def box11663_13_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_13_gram52_left 0 0 8 11 (-71446237879839) false).map Grid.toRows)
private def box11663_13_gram53_left : Option (Grid 12) := box11663_13_gram53_leftRows.map Grid.ofRows
private theorem box11663_13_gram53_left_eq : splitChild? row11663Orientation.signs box11663_13_gram52_left 0 0 8 11 (-71446237879839) false = box11663_13_gram53_left := by decide +kernel

private def box11663_13_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_13_gram52_left 0 0 8 11 (-71446237879839) true).map Grid.toRows)
private def box11663_13_gram53_right : Option (Grid 12) := box11663_13_gram53_rightRows.map Grid.ofRows
private theorem box11663_13_gram53_right_eq : splitChild? row11663Orientation.signs box11663_13_gram52_left 0 0 8 11 (-71446237879839) true = box11663_13_gram53_right := by decide +kernel

private def box11663_13_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_13_gram53_left.bind (run row11663Orientation.signs 1 0x96b8))).map Grid.toRows)
private def box11663_13_gram54_run0 : Option (Grid 12) := box11663_13_gram54_run0Rows.map Grid.ofRows
private theorem box11663_13_gram54_run0_eq : (box11663_13_gram53_left.bind (run row11663Orientation.signs 1 0x96b8)) = box11663_13_gram54_run0 := by decide +kernel

private theorem box11663_13_gram54_run : box11663_13_gram53_left.bind (run row11663Orientation.signs 1 0x96b8) = box11663_13_gram54_run0 :=
  box11663_13_gram54_run0_eq

private def box11663_13_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_13_gram54_run0 0 0 0 11 (105525440703540) false).map Grid.toRows)
private def box11663_13_gram54_left : Option (Grid 12) := box11663_13_gram54_leftRows.map Grid.ofRows
private theorem box11663_13_gram54_left_eq : splitChild? row11663Orientation.signs box11663_13_gram54_run0 0 0 0 11 (105525440703540) false = box11663_13_gram54_left := by decide +kernel

private def box11663_13_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_13_gram54_run0 0 0 0 11 (105525440703540) true).map Grid.toRows)
private def box11663_13_gram54_right : Option (Grid 12) := box11663_13_gram54_rightRows.map Grid.ofRows
private theorem box11663_13_gram54_right_eq : splitChild? row11663Orientation.signs box11663_13_gram54_run0 0 0 0 11 (105525440703540) true = box11663_13_gram54_right := by decide +kernel

private def box11663_13_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_13_gram54_left.bind (run row11663Orientation.signs 1 0x90b6))).map Grid.toRows)
private def box11663_13_gram55_run0 : Option (Grid 12) := box11663_13_gram55_run0Rows.map Grid.ofRows
private theorem box11663_13_gram55_run0_eq : (box11663_13_gram54_left.bind (run row11663Orientation.signs 1 0x90b6)) = box11663_13_gram55_run0 := by decide +kernel

private theorem box11663_13_gram55_run : box11663_13_gram54_left.bind (run row11663Orientation.signs 1 0x90b6) = box11663_13_gram55_run0 :=
  box11663_13_gram55_run0_eq

private def box11663_13_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_13_gram55_run0 0 0 3 11 (50342003818983) false).map Grid.toRows)
private def box11663_13_gram55_left : Option (Grid 12) := box11663_13_gram55_leftRows.map Grid.ofRows
private theorem box11663_13_gram55_left_eq : splitChild? row11663Orientation.signs box11663_13_gram55_run0 0 0 3 11 (50342003818983) false = box11663_13_gram55_left := by decide +kernel

private def box11663_13_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_13_gram55_run0 0 0 3 11 (50342003818983) true).map Grid.toRows)
private def box11663_13_gram55_right : Option (Grid 12) := box11663_13_gram55_rightRows.map Grid.ofRows
private theorem box11663_13_gram55_right_eq : splitChild? row11663Orientation.signs box11663_13_gram55_run0 0 0 3 11 (50342003818983) true = box11663_13_gram55_right := by decide +kernel

private def box11663_13_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_13_gram55_left.bind (run row11663Orientation.signs 10 0xb26332b0b230b26332b0b26332b0b26332b0b130))).map Grid.toRows)
private def box11663_13_gram56_run0 : Option (Grid 12) := box11663_13_gram56_run0Rows.map Grid.ofRows
private theorem box11663_13_gram56_run0_eq : (box11663_13_gram55_left.bind (run row11663Orientation.signs 10 0xb26332b0b230b26332b0b26332b0b26332b0b130)) = box11663_13_gram56_run0 := by decide +kernel

private theorem box11663_13_gram56_run : box11663_13_gram55_left.bind (run row11663Orientation.signs 10 0xb26332b0b230b26332b0b26332b0b26332b0b130) = box11663_13_gram56_run0 :=
  box11663_13_gram56_run0_eq

private def box11663_13_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_13_gram56_run0 0 0 8 11 (-93328210768595) false).map Grid.toRows)
private def box11663_13_gram56_left : Option (Grid 12) := box11663_13_gram56_leftRows.map Grid.ofRows
private theorem box11663_13_gram56_left_eq : splitChild? row11663Orientation.signs box11663_13_gram56_run0 0 0 8 11 (-93328210768595) false = box11663_13_gram56_left := by decide +kernel

private def box11663_13_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_13_gram56_run0 0 0 8 11 (-93328210768595) true).map Grid.toRows)
private def box11663_13_gram56_right : Option (Grid 12) := box11663_13_gram56_rightRows.map Grid.ofRows
private theorem box11663_13_gram56_right_eq : splitChild? row11663Orientation.signs box11663_13_gram56_run0 0 0 8 11 (-93328210768595) true = box11663_13_gram56_right := by decide +kernel

private def box11663_13_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_13_gram56_left.bind (run row11663Orientation.signs 24 0x92319321928682b32193918332b08130213093b893b680b6928660b3b263603232b096b863b882b6b28682b381b332b0))).map Grid.toRows)
private def box11663_13_gram57_run0 : Option (Grid 12) := box11663_13_gram57_run0Rows.map Grid.ofRows
private theorem box11663_13_gram57_run0_eq : (box11663_13_gram56_left.bind (run row11663Orientation.signs 24 0x92319321928682b32193918332b08130213093b893b680b6928660b3b263603232b096b863b882b6b28682b381b332b0)) = box11663_13_gram57_run0 := by decide +kernel

private theorem box11663_13_gram57_run : box11663_13_gram56_left.bind (run row11663Orientation.signs 24 0x92319321928682b32193918332b08130213093b893b680b6928660b3b263603232b096b863b882b6b28682b381b332b0) = box11663_13_gram57_run0 :=
  box11663_13_gram57_run0_eq

def box11663_13_gram57 : Tree 12 := .close 24 0x92319321928682b32193918332b08130213093b893b680b6928660b3b263603232b096b863b882b6b28682b381b332b0
private theorem box11663_13_gram57_checked : box11663_13_gram57.checkToFrom row11663Orientation.signs (fun _ => false) box11663_13_gram56_left = true :=
  Tree.checkToFrom_close_eq box11663_13_gram57_run (by decide +kernel)

private def box11663_13_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_13_gram56_right.bind (run row11663Orientation.signs 32 0x93212130321021b9928682b3b263b1329132923132b0b230213021b9928682b3b2639132923132b02130639882b6928682b39183b26332b0b23093b893b6b26332b096b863b881b3b26332b0))).map Grid.toRows)
private def box11663_13_gram58_run0 : Option (Grid 12) := box11663_13_gram58_run0Rows.map Grid.ofRows
private theorem box11663_13_gram58_run0_eq : (box11663_13_gram56_right.bind (run row11663Orientation.signs 32 0x93212130321021b9928682b3b263b1329132923132b0b230213021b9928682b3b2639132923132b02130639882b6928682b39183b26332b0b23093b893b6b26332b096b863b881b3b26332b0)) = box11663_13_gram58_run0 := by decide +kernel

private def box11663_13_gram58_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_13_gram58_run0.bind (run row11663Orientation.signs 6 0x93212130321021b9928682b3))).map Grid.toRows)
private def box11663_13_gram58_run32 : Option (Grid 12) := box11663_13_gram58_run32Rows.map Grid.ofRows
private theorem box11663_13_gram58_run32_eq : (box11663_13_gram58_run0.bind (run row11663Orientation.signs 6 0x93212130321021b9928682b3)) = box11663_13_gram58_run32 := by decide +kernel

private theorem box11663_13_gram58_run : box11663_13_gram56_right.bind (run row11663Orientation.signs 38 0x93212130321021b9928682b3b263b1329132923132b0b230213021b9928682b3b2639132923132b02130639882b6928682b39183b26332b0b23093b893b6b26332b096b863b881b3b26332b0) = box11663_13_gram58_run32 :=
  run_from_eq row11663Orientation.signs 32 6 0x93212130321021b9928682b3b263b1329132923132b0b230213021b9928682b3b2639132923132b02130639882b6928682b39183b26332b0b23093b893b6b26332b096b863b881b3b26332b0 box11663_13_gram58_run0_eq (box11663_13_gram58_run32_eq)

def box11663_13_gram58 : Tree 12 := .close 38 0x93212130321021b9928682b3b263b1329132923132b0b230213021b9928682b3b2639132923132b02130639882b6928682b39183b26332b0b23093b893b6b26332b096b863b881b3b26332b0
private theorem box11663_13_gram58_checked : box11663_13_gram58.checkToFrom row11663Orientation.signs (fun _ => false) box11663_13_gram56_right = true :=
  Tree.checkToFrom_close_eq box11663_13_gram58_run (by decide +kernel)

def box11663_13_gram56 : Tree 12 := .split 10 0xb26332b0b230b26332b0b26332b0b26332b0b130 8 11 (-93328210768595) box11663_13_gram57 box11663_13_gram58
private theorem box11663_13_gram56_checked : box11663_13_gram56.checkToFrom row11663Orientation.signs (fun _ => false) box11663_13_gram55_left = true :=
  Tree.checkToFrom_split_eq box11663_13_gram56_run box11663_13_gram56_left_eq box11663_13_gram56_right_eq box11663_13_gram57_checked box11663_13_gram58_checked

private def box11663_13_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_13_gram55_right.bind (run row11663Orientation.signs 5 0x81b361b3603232b0b130))).map Grid.toRows)
private def box11663_13_gram59_run0 : Option (Grid 12) := box11663_13_gram59_run0Rows.map Grid.ofRows
private theorem box11663_13_gram59_run0_eq : (box11663_13_gram55_right.bind (run row11663Orientation.signs 5 0x81b361b3603232b0b130)) = box11663_13_gram59_run0 := by decide +kernel

private theorem box11663_13_gram59_run : box11663_13_gram55_right.bind (run row11663Orientation.signs 5 0x81b361b3603232b0b130) = box11663_13_gram59_run0 :=
  box11663_13_gram59_run0_eq

private def box11663_13_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_13_gram59_run0 0 0 8 11 (-93328210768595) false).map Grid.toRows)
private def box11663_13_gram59_left : Option (Grid 12) := box11663_13_gram59_leftRows.map Grid.ofRows
private theorem box11663_13_gram59_left_eq : splitChild? row11663Orientation.signs box11663_13_gram59_run0 0 0 8 11 (-93328210768595) false = box11663_13_gram59_left := by decide +kernel

private def box11663_13_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_13_gram59_run0 0 0 8 11 (-93328210768595) true).map Grid.toRows)
private def box11663_13_gram59_right : Option (Grid 12) := box11663_13_gram59_rightRows.map Grid.ofRows
private theorem box11663_13_gram59_right_eq : splitChild? row11663Orientation.signs box11663_13_gram59_run0 0 0 8 11 (-93328210768595) true = box11663_13_gram59_right := by decide +kernel

private def box11663_13_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_13_gram59_left.bind (run row11663Orientation.signs 32 0xb0939043938143819081408184318031938081b991b890b8b19891b681b9b198619891b66132903132b0213081b991b680b6b2636132603232b02130b26332b061989183b26332b093b6b26332b0b26084b996b893b863b860b881b3))).map Grid.toRows)
private def box11663_13_gram60_run0 : Option (Grid 12) := box11663_13_gram60_run0Rows.map Grid.ofRows
private theorem box11663_13_gram60_run0_eq : (box11663_13_gram59_left.bind (run row11663Orientation.signs 32 0xb0939043938143819081408184318031938081b991b890b8b19891b681b9b198619891b66132903132b0213081b991b680b6b2636132603232b02130b26332b061989183b26332b093b6b26332b0b26084b996b893b863b860b881b3)) = box11663_13_gram60_run0 := by decide +kernel

private def box11663_13_gram60_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_13_gram60_run0.bind (run row11663Orientation.signs 14 0xb0939043938143819081408184318031938081b991b890b8b19891b6))).map Grid.toRows)
private def box11663_13_gram60_run32 : Option (Grid 12) := box11663_13_gram60_run32Rows.map Grid.ofRows
private theorem box11663_13_gram60_run32_eq : (box11663_13_gram60_run0.bind (run row11663Orientation.signs 14 0xb0939043938143819081408184318031938081b991b890b8b19891b6)) = box11663_13_gram60_run32 := by decide +kernel

private theorem box11663_13_gram60_run : box11663_13_gram59_left.bind (run row11663Orientation.signs 46 0xb0939043938143819081408184318031938081b991b890b8b19891b681b9b198619891b66132903132b0213081b991b680b6b2636132603232b02130b26332b061989183b26332b093b6b26332b0b26084b996b893b863b860b881b3) = box11663_13_gram60_run32 :=
  run_from_eq row11663Orientation.signs 32 14 0xb0939043938143819081408184318031938081b991b890b8b19891b681b9b198619891b66132903132b0213081b991b680b6b2636132603232b02130b26332b061989183b26332b093b6b26332b0b26084b996b893b863b860b881b3 box11663_13_gram60_run0_eq (box11663_13_gram60_run32_eq)

def box11663_13_gram60 : Tree 12 := .close 46 0xb0939043938143819081408184318031938081b991b890b8b19891b681b9b198619891b66132903132b0213081b991b680b6b2636132603232b02130b26332b061989183b26332b093b6b26332b0b26084b996b893b863b860b881b3
private theorem box11663_13_gram60_checked : box11663_13_gram60.checkToFrom row11663Orientation.signs (fun _ => false) box11663_13_gram59_left = true :=
  Tree.checkToFrom_close_eq box11663_13_gram60_run (by decide +kernel)

private def box11663_13_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_13_gram59_right.bind (run row11663Orientation.signs 17 0x92b6b26332b0b26332b0b26332b0b26332b09183b26332b093b6b26396b893b863b8))).map Grid.toRows)
private def box11663_13_gram61_run0 : Option (Grid 12) := box11663_13_gram61_run0Rows.map Grid.ofRows
private theorem box11663_13_gram61_run0_eq : (box11663_13_gram59_right.bind (run row11663Orientation.signs 17 0x92b6b26332b0b26332b0b26332b0b26332b09183b26332b093b6b26396b893b863b8)) = box11663_13_gram61_run0 := by decide +kernel

private theorem box11663_13_gram61_run : box11663_13_gram59_right.bind (run row11663Orientation.signs 17 0x92b6b26332b0b26332b0b26332b0b26332b09183b26332b093b6b26396b893b863b8) = box11663_13_gram61_run0 :=
  box11663_13_gram61_run0_eq

private def box11663_13_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_13_gram61_run0 0 0 0 11 (88286349848201) false).map Grid.toRows)
private def box11663_13_gram61_left : Option (Grid 12) := box11663_13_gram61_leftRows.map Grid.ofRows
private theorem box11663_13_gram61_left_eq : splitChild? row11663Orientation.signs box11663_13_gram61_run0 0 0 0 11 (88286349848201) false = box11663_13_gram61_left := by decide +kernel

private def box11663_13_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_13_gram61_run0 0 0 0 11 (88286349848201) true).map Grid.toRows)
private def box11663_13_gram61_right : Option (Grid 12) := box11663_13_gram61_rightRows.map Grid.ofRows
private theorem box11663_13_gram61_right_eq : splitChild? row11663Orientation.signs box11663_13_gram61_run0 0 0 0 11 (88286349848201) true = box11663_13_gram61_right := by decide +kernel

private def box11663_13_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_13_gram61_left.bind (run row11663Orientation.signs 14 0x81b991b891b681b9619891b681b9619881b39132613232b0b1302130))).map Grid.toRows)
private def box11663_13_gram62_run0 : Option (Grid 12) := box11663_13_gram62_run0Rows.map Grid.ofRows
private theorem box11663_13_gram62_run0_eq : (box11663_13_gram61_left.bind (run row11663Orientation.signs 14 0x81b991b891b681b9619891b681b9619881b39132613232b0b1302130)) = box11663_13_gram62_run0 := by decide +kernel

private theorem box11663_13_gram62_run : box11663_13_gram61_left.bind (run row11663Orientation.signs 14 0x81b991b891b681b9619891b681b9619881b39132613232b0b1302130) = box11663_13_gram62_run0 :=
  box11663_13_gram62_run0_eq

def box11663_13_gram62 : Tree 12 := .close 14 0x81b991b891b681b9619891b681b9619881b39132613232b0b1302130
private theorem box11663_13_gram62_checked : box11663_13_gram62.checkToFrom row11663Orientation.signs (fun _ => false) box11663_13_gram61_left = true :=
  Tree.checkToFrom_close_eq box11663_13_gram62_run (by decide +kernel)

private def box11663_13_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_13_gram61_right.bind (run row11663Orientation.signs 32 0x9632936132619631923193216321213061b921b96198b19291326132923132b0213021b993b8928682b3b26393b29132923132b0213092b682b6b263913232b0b230b1302130))).map Grid.toRows)
private def box11663_13_gram63_run0 : Option (Grid 12) := box11663_13_gram63_run0Rows.map Grid.ofRows
private theorem box11663_13_gram63_run0_eq : (box11663_13_gram61_right.bind (run row11663Orientation.signs 32 0x9632936132619631923193216321213061b921b96198b19291326132923132b0213021b993b8928682b3b26393b29132923132b0213092b682b6b263913232b0b230b1302130)) = box11663_13_gram63_run0 := by decide +kernel

private def box11663_13_gram63_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_13_gram63_run0.bind (run row11663Orientation.signs 3 0x963293613261))).map Grid.toRows)
private def box11663_13_gram63_run32 : Option (Grid 12) := box11663_13_gram63_run32Rows.map Grid.ofRows
private theorem box11663_13_gram63_run32_eq : (box11663_13_gram63_run0.bind (run row11663Orientation.signs 3 0x963293613261)) = box11663_13_gram63_run32 := by decide +kernel

private theorem box11663_13_gram63_run : box11663_13_gram61_right.bind (run row11663Orientation.signs 35 0x9632936132619631923193216321213061b921b96198b19291326132923132b0213021b993b8928682b3b26393b29132923132b0213092b682b6b263913232b0b230b1302130) = box11663_13_gram63_run32 :=
  run_from_eq row11663Orientation.signs 32 3 0x9632936132619631923193216321213061b921b96198b19291326132923132b0213021b993b8928682b3b26393b29132923132b0213092b682b6b263913232b0b230b1302130 box11663_13_gram63_run0_eq (box11663_13_gram63_run32_eq)

def box11663_13_gram63 : Tree 12 := .close 35 0x9632936132619631923193216321213061b921b96198b19291326132923132b0213021b993b8928682b3b26393b29132923132b0213092b682b6b263913232b0b230b1302130
private theorem box11663_13_gram63_checked : box11663_13_gram63.checkToFrom row11663Orientation.signs (fun _ => false) box11663_13_gram61_right = true :=
  Tree.checkToFrom_close_eq box11663_13_gram63_run (by decide +kernel)

def box11663_13_gram61 : Tree 12 := .split 17 0x92b6b26332b0b26332b0b26332b0b26332b09183b26332b093b6b26396b893b863b8 0 11 (88286349848201) box11663_13_gram62 box11663_13_gram63
private theorem box11663_13_gram61_checked : box11663_13_gram61.checkToFrom row11663Orientation.signs (fun _ => false) box11663_13_gram59_right = true :=
  Tree.checkToFrom_split_eq box11663_13_gram61_run box11663_13_gram61_left_eq box11663_13_gram61_right_eq box11663_13_gram62_checked box11663_13_gram63_checked

def box11663_13_gram59 : Tree 12 := .split 5 0x81b361b3603232b0b130 8 11 (-93328210768595) box11663_13_gram60 box11663_13_gram61
private theorem box11663_13_gram59_checked : box11663_13_gram59.checkToFrom row11663Orientation.signs (fun _ => false) box11663_13_gram55_right = true :=
  Tree.checkToFrom_split_eq box11663_13_gram59_run box11663_13_gram59_left_eq box11663_13_gram59_right_eq box11663_13_gram60_checked box11663_13_gram61_checked

def box11663_13_gram55 : Tree 12 := .split 1 0x90b6 3 11 (50342003818983) box11663_13_gram56 box11663_13_gram59
private theorem box11663_13_gram55_checked : box11663_13_gram55.checkToFrom row11663Orientation.signs (fun _ => false) box11663_13_gram54_left = true :=
  Tree.checkToFrom_split_eq box11663_13_gram55_run box11663_13_gram55_left_eq box11663_13_gram55_right_eq box11663_13_gram56_checked box11663_13_gram59_checked

private def box11663_13_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_13_gram54_right.bind (run row11663Orientation.signs 12 0xb26332b0b230b26332b0b26332b0b26332b0b26332b0b230))).map Grid.toRows)
private def box11663_13_gram64_run0 : Option (Grid 12) := box11663_13_gram64_run0Rows.map Grid.ofRows
private theorem box11663_13_gram64_run0_eq : (box11663_13_gram54_right.bind (run row11663Orientation.signs 12 0xb26332b0b230b26332b0b26332b0b26332b0b26332b0b230)) = box11663_13_gram64_run0 := by decide +kernel

private theorem box11663_13_gram64_run : box11663_13_gram54_right.bind (run row11663Orientation.signs 12 0xb26332b0b230b26332b0b26332b0b26332b0b26332b0b230) = box11663_13_gram64_run0 :=
  box11663_13_gram64_run0_eq

private def box11663_13_gram64_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_13_gram64_run0 0 0 3 11 (50342003818983) false).map Grid.toRows)
private def box11663_13_gram64_left : Option (Grid 12) := box11663_13_gram64_leftRows.map Grid.ofRows
private theorem box11663_13_gram64_left_eq : splitChild? row11663Orientation.signs box11663_13_gram64_run0 0 0 3 11 (50342003818983) false = box11663_13_gram64_left := by decide +kernel

private def box11663_13_gram64_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_13_gram64_run0 0 0 3 11 (50342003818983) true).map Grid.toRows)
private def box11663_13_gram64_right : Option (Grid 12) := box11663_13_gram64_rightRows.map Grid.ofRows
private theorem box11663_13_gram64_right_eq : splitChild? row11663Orientation.signs box11663_13_gram64_run0 0 0 3 11 (50342003818983) true = box11663_13_gram64_right := by decide +kernel

private def box11663_13_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_13_gram64_left.bind (run row11663Orientation.signs 29 0x312032b882b6b283218381b2b832b13232b0b230b1302130b32082b632b682b381b3b28332b0b230b130b32082b6b26332b0b230b26332b0b230))).map Grid.toRows)
private def box11663_13_gram65_run0 : Option (Grid 12) := box11663_13_gram65_run0Rows.map Grid.ofRows
private theorem box11663_13_gram65_run0_eq : (box11663_13_gram64_left.bind (run row11663Orientation.signs 29 0x312032b882b6b283218381b2b832b13232b0b230b1302130b32082b632b682b381b3b28332b0b230b130b32082b6b26332b0b230b26332b0b230)) = box11663_13_gram65_run0 := by decide +kernel

private theorem box11663_13_gram65_run : box11663_13_gram64_left.bind (run row11663Orientation.signs 29 0x312032b882b6b283218381b2b832b13232b0b230b1302130b32082b632b682b381b3b28332b0b230b130b32082b6b26332b0b230b26332b0b230) = box11663_13_gram65_run0 :=
  box11663_13_gram65_run0_eq

def box11663_13_gram65 : Tree 12 := .close 29 0x312032b882b6b283218381b2b832b13232b0b230b1302130b32082b632b682b381b3b28332b0b230b130b32082b6b26332b0b230b26332b0b230
private theorem box11663_13_gram65_checked : box11663_13_gram65.checkToFrom row11663Orientation.signs (fun _ => false) box11663_13_gram64_left = true :=
  Tree.checkToFrom_close_eq box11663_13_gram65_run (by decide +kernel)

private def box11663_13_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_13_gram64_right.bind (run row11663Orientation.signs 5 0x70b3b263603232b0b130))).map Grid.toRows)
private def box11663_13_gram66_run0 : Option (Grid 12) := box11663_13_gram66_run0Rows.map Grid.ofRows
private theorem box11663_13_gram66_run0_eq : (box11663_13_gram64_right.bind (run row11663Orientation.signs 5 0x70b3b263603232b0b130)) = box11663_13_gram66_run0 := by decide +kernel

private theorem box11663_13_gram66_run : box11663_13_gram64_right.bind (run row11663Orientation.signs 5 0x70b3b263603232b0b130) = box11663_13_gram66_run0 :=
  box11663_13_gram66_run0_eq

private def box11663_13_gram66_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_13_gram66_run0 0 0 8 11 (-93328210768595) false).map Grid.toRows)
private def box11663_13_gram66_left : Option (Grid 12) := box11663_13_gram66_leftRows.map Grid.ofRows
private theorem box11663_13_gram66_left_eq : splitChild? row11663Orientation.signs box11663_13_gram66_run0 0 0 8 11 (-93328210768595) false = box11663_13_gram66_left := by decide +kernel

private def box11663_13_gram66_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_13_gram66_run0 0 0 8 11 (-93328210768595) true).map Grid.toRows)
private def box11663_13_gram66_right : Option (Grid 12) := box11663_13_gram66_rightRows.map Grid.ofRows
private theorem box11663_13_gram66_right_eq : splitChild? row11663Orientation.signs box11663_13_gram66_run0 0 0 8 11 (-93328210768595) true = box11663_13_gram66_right := by decide +kernel

private def box11663_13_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_13_gram66_left.bind (run row11663Orientation.signs 32 0xb98696b393216320609892b690b696b39083b26393216320609892b690b696b390839321213092b696b3932132b0b280213091b860b892b682b680b62183913232b0b280b230213093b692b682b691838132603232b0b280b230813096b893b863b860b882b680b681b332b02130))).map Grid.toRows)
private def box11663_13_gram67_run0 : Option (Grid 12) := box11663_13_gram67_run0Rows.map Grid.ofRows
private theorem box11663_13_gram67_run0_eq : (box11663_13_gram66_left.bind (run row11663Orientation.signs 32 0xb98696b393216320609892b690b696b39083b26393216320609892b690b696b390839321213092b696b3932132b0b280213091b860b892b682b680b62183913232b0b280b230213093b692b682b691838132603232b0b280b230813096b893b863b860b882b680b681b332b02130)) = box11663_13_gram67_run0 := by decide +kernel

private def box11663_13_gram67_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_13_gram67_run0.bind (run row11663Orientation.signs 23 0xb98696b393216320609892b690b696b39083b26393216320609892b690b696b390839321213092b696b3932132b0))).map Grid.toRows)
private def box11663_13_gram67_run32 : Option (Grid 12) := box11663_13_gram67_run32Rows.map Grid.ofRows
private theorem box11663_13_gram67_run32_eq : (box11663_13_gram67_run0.bind (run row11663Orientation.signs 23 0xb98696b393216320609892b690b696b39083b26393216320609892b690b696b390839321213092b696b3932132b0)) = box11663_13_gram67_run32 := by decide +kernel

private theorem box11663_13_gram67_run : box11663_13_gram66_left.bind (run row11663Orientation.signs 55 0xb98696b393216320609892b690b696b39083b26393216320609892b690b696b390839321213092b696b3932132b0b280213091b860b892b682b680b62183913232b0b280b230213093b692b682b691838132603232b0b280b230813096b893b863b860b882b680b681b332b02130) = box11663_13_gram67_run32 :=
  run_from_eq row11663Orientation.signs 32 23 0xb98696b393216320609892b690b696b39083b26393216320609892b690b696b390839321213092b696b3932132b0b280213091b860b892b682b680b62183913232b0b280b230213093b692b682b691838132603232b0b280b230813096b893b863b860b882b680b681b332b02130 box11663_13_gram67_run0_eq (box11663_13_gram67_run32_eq)

def box11663_13_gram67 : Tree 12 := .close 55 0xb98696b393216320609892b690b696b39083b26393216320609892b690b696b390839321213092b696b3932132b0b280213091b860b892b682b680b62183913232b0b280b230213093b692b682b691838132603232b0b280b230813096b893b863b860b882b680b681b332b02130
private theorem box11663_13_gram67_checked : box11663_13_gram67.checkToFrom row11663Orientation.signs (fun _ => false) box11663_13_gram66_left = true :=
  Tree.checkToFrom_close_eq box11663_13_gram67_run (by decide +kernel)

private def box11663_13_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_13_gram66_right.bind (run row11663Orientation.signs 21 0xb263923132b02130b26391329172973272b032b06130213093b692b682b6b26332b0b23096b893b863b8))).map Grid.toRows)
private def box11663_13_gram68_run0 : Option (Grid 12) := box11663_13_gram68_run0Rows.map Grid.ofRows
private theorem box11663_13_gram68_run0_eq : (box11663_13_gram66_right.bind (run row11663Orientation.signs 21 0xb263923132b02130b26391329172973272b032b06130213093b692b682b6b26332b0b23096b893b863b8)) = box11663_13_gram68_run0 := by decide +kernel

private theorem box11663_13_gram68_run : box11663_13_gram66_right.bind (run row11663Orientation.signs 21 0xb263923132b02130b26391329172973272b032b06130213093b692b682b6b26332b0b23096b893b863b8) = box11663_13_gram68_run0 :=
  box11663_13_gram68_run0_eq

private def box11663_13_gram68_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_13_gram68_run0 0 0 0 11 (122764531558879) false).map Grid.toRows)
private def box11663_13_gram68_left : Option (Grid 12) := box11663_13_gram68_leftRows.map Grid.ofRows
private theorem box11663_13_gram68_left_eq : splitChild? row11663Orientation.signs box11663_13_gram68_run0 0 0 0 11 (122764531558879) false = box11663_13_gram68_left := by decide +kernel

private def box11663_13_gram68_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_13_gram68_run0 0 0 0 11 (122764531558879) true).map Grid.toRows)
private def box11663_13_gram68_right : Option (Grid 12) := box11663_13_gram68_rightRows.map Grid.ofRows
private theorem box11663_13_gram68_right_eq : splitChild? row11663Orientation.signs box11663_13_gram68_run0 0 0 0 11 (122764531558879) true = box11663_13_gram68_right := by decide +kernel

private def box11663_13_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_13_gram68_left.bind (run row11663Orientation.signs 18 0x61b991b86198b89696b381326132932132b0213021b9928682b381b3b263913232b0b130))).map Grid.toRows)
private def box11663_13_gram69_run0 : Option (Grid 12) := box11663_13_gram69_run0Rows.map Grid.ofRows
private theorem box11663_13_gram69_run0_eq : (box11663_13_gram68_left.bind (run row11663Orientation.signs 18 0x61b991b86198b89696b381326132932132b0213021b9928682b381b3b263913232b0b130)) = box11663_13_gram69_run0 := by decide +kernel

private theorem box11663_13_gram69_run : box11663_13_gram68_left.bind (run row11663Orientation.signs 18 0x61b991b86198b89696b381326132932132b0213021b9928682b381b3b263913232b0b130) = box11663_13_gram69_run0 :=
  box11663_13_gram69_run0_eq

def box11663_13_gram69 : Tree 12 := .close 18 0x61b991b86198b89696b381326132932132b0213021b9928682b381b3b263913232b0b130
private theorem box11663_13_gram69_checked : box11663_13_gram69.checkToFrom row11663Orientation.signs (fun _ => false) box11663_13_gram68_left = true :=
  Tree.checkToFrom_close_eq box11663_13_gram69_run (by decide +kernel)

private def box11663_13_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_13_gram68_right.bind (run row11663Orientation.signs 13 0x321032b821b882b6b28682b381b3b26381b232b0b230b130b320))).map Grid.toRows)
private def box11663_13_gram70_run0 : Option (Grid 12) := box11663_13_gram70_run0Rows.map Grid.ofRows
private theorem box11663_13_gram70_run0_eq : (box11663_13_gram68_right.bind (run row11663Orientation.signs 13 0x321032b821b882b6b28682b381b3b26381b232b0b230b130b320)) = box11663_13_gram70_run0 := by decide +kernel

private theorem box11663_13_gram70_run : box11663_13_gram68_right.bind (run row11663Orientation.signs 13 0x321032b821b882b6b28682b381b3b26381b232b0b230b130b320) = box11663_13_gram70_run0 :=
  box11663_13_gram70_run0_eq

def box11663_13_gram70 : Tree 12 := .close 13 0x321032b821b882b6b28682b381b3b26381b232b0b230b130b320
private theorem box11663_13_gram70_checked : box11663_13_gram70.checkToFrom row11663Orientation.signs (fun _ => false) box11663_13_gram68_right = true :=
  Tree.checkToFrom_close_eq box11663_13_gram70_run (by decide +kernel)

def box11663_13_gram68 : Tree 12 := .split 21 0xb263923132b02130b26391329172973272b032b06130213093b692b682b6b26332b0b23096b893b863b8 0 11 (122764531558879) box11663_13_gram69 box11663_13_gram70
private theorem box11663_13_gram68_checked : box11663_13_gram68.checkToFrom row11663Orientation.signs (fun _ => false) box11663_13_gram66_right = true :=
  Tree.checkToFrom_split_eq box11663_13_gram68_run box11663_13_gram68_left_eq box11663_13_gram68_right_eq box11663_13_gram69_checked box11663_13_gram70_checked

def box11663_13_gram66 : Tree 12 := .split 5 0x70b3b263603232b0b130 8 11 (-93328210768595) box11663_13_gram67 box11663_13_gram68
private theorem box11663_13_gram66_checked : box11663_13_gram66.checkToFrom row11663Orientation.signs (fun _ => false) box11663_13_gram64_right = true :=
  Tree.checkToFrom_split_eq box11663_13_gram66_run box11663_13_gram66_left_eq box11663_13_gram66_right_eq box11663_13_gram67_checked box11663_13_gram68_checked

def box11663_13_gram64 : Tree 12 := .split 12 0xb26332b0b230b26332b0b26332b0b26332b0b26332b0b230 3 11 (50342003818983) box11663_13_gram65 box11663_13_gram66
private theorem box11663_13_gram64_checked : box11663_13_gram64.checkToFrom row11663Orientation.signs (fun _ => false) box11663_13_gram54_right = true :=
  Tree.checkToFrom_split_eq box11663_13_gram64_run box11663_13_gram64_left_eq box11663_13_gram64_right_eq box11663_13_gram65_checked box11663_13_gram66_checked

def box11663_13_gram54 : Tree 12 := .split 1 0x96b8 0 11 (105525440703540) box11663_13_gram55 box11663_13_gram64
private theorem box11663_13_gram54_checked : box11663_13_gram54.checkToFrom row11663Orientation.signs (fun _ => false) box11663_13_gram53_left = true :=
  Tree.checkToFrom_split_eq box11663_13_gram54_run box11663_13_gram54_left_eq box11663_13_gram54_right_eq box11663_13_gram55_checked box11663_13_gram64_checked

private def box11663_13_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_13_gram53_right.bind (run row11663Orientation.signs 4 0x86b996b8b89696b8))).map Grid.toRows)
private def box11663_13_gram71_run0 : Option (Grid 12) := box11663_13_gram71_run0Rows.map Grid.ofRows
private theorem box11663_13_gram71_run0_eq : (box11663_13_gram53_right.bind (run row11663Orientation.signs 4 0x86b996b8b89696b8)) = box11663_13_gram71_run0 := by decide +kernel

private theorem box11663_13_gram71_run : box11663_13_gram53_right.bind (run row11663Orientation.signs 4 0x86b996b8b89696b8) = box11663_13_gram71_run0 :=
  box11663_13_gram71_run0_eq

def box11663_13_gram71 : Tree 12 := .close 4 0x86b996b8b89696b8
private theorem box11663_13_gram71_checked : box11663_13_gram71.checkToFrom row11663Orientation.signs (fun _ => false) box11663_13_gram53_right = true :=
  Tree.checkToFrom_close_eq box11663_13_gram71_run (by decide +kernel)

def box11663_13_gram53 : Tree 12 := .split 0 0x0 8 11 (-71446237879839) box11663_13_gram54 box11663_13_gram71
theorem box11663_13_gram53_checked : box11663_13_gram53.checkToFrom row11663Orientation.signs (fun _ => false) box11663_13_gram52_left = true :=
  Tree.checkToFrom_split_eq box11663_13_gram53_run box11663_13_gram53_left_eq box11663_13_gram53_right_eq box11663_13_gram54_checked box11663_13_gram71_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
