module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11663Box06.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11663Box06.Bounds

/-! # Gram checks for row 11663 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box11663_6_gram52_run : box11663_6_gram51_left.bind (run row11663Orientation.signs 0 0x0) = box11663_6_gram51_left :=
  run_from_zero row11663Orientation.signs 0 box11663_6_gram51_left

private def box11663_6_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_6_gram51_left 0 0 8 11 (-66641564686245) false).map Grid.toRows)
private def box11663_6_gram52_left : Option (Grid 12) := box11663_6_gram52_leftRows.map Grid.ofRows
private theorem box11663_6_gram52_left_eq : splitChild? row11663Orientation.signs box11663_6_gram51_left 0 0 8 11 (-66641564686245) false = box11663_6_gram52_left := by decide +kernel

private def box11663_6_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_6_gram51_left 0 0 8 11 (-66641564686245) true).map Grid.toRows)
private def box11663_6_gram52_right : Option (Grid 12) := box11663_6_gram52_rightRows.map Grid.ofRows
private theorem box11663_6_gram52_right_eq : splitChild? row11663Orientation.signs box11663_6_gram51_left 0 0 8 11 (-66641564686245) true = box11663_6_gram52_right := by decide +kernel

private def box11663_6_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_6_gram52_left.bind (run row11663Orientation.signs 1 0x96b8))).map Grid.toRows)
private def box11663_6_gram53_run0 : Option (Grid 12) := box11663_6_gram53_run0Rows.map Grid.ofRows
private theorem box11663_6_gram53_run0_eq : (box11663_6_gram52_left.bind (run row11663Orientation.signs 1 0x96b8)) = box11663_6_gram53_run0 := by decide +kernel

private theorem box11663_6_gram53_run : box11663_6_gram52_left.bind (run row11663Orientation.signs 1 0x96b8) = box11663_6_gram53_run0 :=
  box11663_6_gram53_run0_eq

private def box11663_6_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_6_gram53_run0 0 0 3 11 (66641564686244) false).map Grid.toRows)
private def box11663_6_gram53_left : Option (Grid 12) := box11663_6_gram53_leftRows.map Grid.ofRows
private theorem box11663_6_gram53_left_eq : splitChild? row11663Orientation.signs box11663_6_gram53_run0 0 0 3 11 (66641564686244) false = box11663_6_gram53_left := by decide +kernel

private def box11663_6_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_6_gram53_run0 0 0 3 11 (66641564686244) true).map Grid.toRows)
private def box11663_6_gram53_right : Option (Grid 12) := box11663_6_gram53_rightRows.map Grid.ofRows
private theorem box11663_6_gram53_right_eq : splitChild? row11663Orientation.signs box11663_6_gram53_run0 0 0 3 11 (66641564686244) true = box11663_6_gram53_right := by decide +kernel

private theorem box11663_6_gram54_run : box11663_6_gram53_left.bind (run row11663Orientation.signs 0 0x0) = box11663_6_gram53_left :=
  run_from_zero row11663Orientation.signs 0 box11663_6_gram53_left

private def box11663_6_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_6_gram53_left 0 0 0 11 (94628343114332) false).map Grid.toRows)
private def box11663_6_gram54_left : Option (Grid 12) := box11663_6_gram54_leftRows.map Grid.ofRows
private theorem box11663_6_gram54_left_eq : splitChild? row11663Orientation.signs box11663_6_gram53_left 0 0 0 11 (94628343114332) false = box11663_6_gram54_left := by decide +kernel

private def box11663_6_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_6_gram53_left 0 0 0 11 (94628343114332) true).map Grid.toRows)
private def box11663_6_gram54_right : Option (Grid 12) := box11663_6_gram54_rightRows.map Grid.ofRows
private theorem box11663_6_gram54_right_eq : splitChild? row11663Orientation.signs box11663_6_gram53_left 0 0 0 11 (94628343114332) true = box11663_6_gram54_right := by decide +kernel

private def box11663_6_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_6_gram54_left.bind (run row11663Orientation.signs 1 0x90b6))).map Grid.toRows)
private def box11663_6_gram55_run0 : Option (Grid 12) := box11663_6_gram55_run0Rows.map Grid.ofRows
private theorem box11663_6_gram55_run0_eq : (box11663_6_gram54_left.bind (run row11663Orientation.signs 1 0x90b6)) = box11663_6_gram55_run0 := by decide +kernel

private theorem box11663_6_gram55_run : box11663_6_gram54_left.bind (run row11663Orientation.signs 1 0x90b6) = box11663_6_gram55_run0 :=
  box11663_6_gram55_run0_eq

private def box11663_6_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_6_gram55_run0 0 0 3 11 (43352836386111) false).map Grid.toRows)
private def box11663_6_gram55_left : Option (Grid 12) := box11663_6_gram55_leftRows.map Grid.ofRows
private theorem box11663_6_gram55_left_eq : splitChild? row11663Orientation.signs box11663_6_gram55_run0 0 0 3 11 (43352836386111) false = box11663_6_gram55_left := by decide +kernel

private def box11663_6_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_6_gram55_run0 0 0 3 11 (43352836386111) true).map Grid.toRows)
private def box11663_6_gram55_right : Option (Grid 12) := box11663_6_gram55_rightRows.map Grid.ofRows
private theorem box11663_6_gram55_right_eq : splitChild? row11663Orientation.signs box11663_6_gram55_run0 0 0 3 11 (43352836386111) true = box11663_6_gram55_right := by decide +kernel

private def box11663_6_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_6_gram55_left.bind (run row11663Orientation.signs 13 0xb263213032b0b263603232b093b682b660b3b26332b0b230b130))).map Grid.toRows)
private def box11663_6_gram56_run0 : Option (Grid 12) := box11663_6_gram56_run0Rows.map Grid.ofRows
private theorem box11663_6_gram56_run0_eq : (box11663_6_gram55_left.bind (run row11663Orientation.signs 13 0xb263213032b0b263603232b093b682b660b3b26332b0b230b130)) = box11663_6_gram56_run0 := by decide +kernel

private theorem box11663_6_gram56_run : box11663_6_gram55_left.bind (run row11663Orientation.signs 13 0xb263213032b0b263603232b093b682b660b3b26332b0b230b130) = box11663_6_gram56_run0 :=
  box11663_6_gram56_run0_eq

private def box11663_6_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_6_gram56_run0 0 0 8 11 (-89930292986378) false).map Grid.toRows)
private def box11663_6_gram56_left : Option (Grid 12) := box11663_6_gram56_leftRows.map Grid.ofRows
private theorem box11663_6_gram56_left_eq : splitChild? row11663Orientation.signs box11663_6_gram56_run0 0 0 8 11 (-89930292986378) false = box11663_6_gram56_left := by decide +kernel

private def box11663_6_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_6_gram56_run0 0 0 8 11 (-89930292986378) true).map Grid.toRows)
private def box11663_6_gram56_right : Option (Grid 12) := box11663_6_gram56_rightRows.map Grid.ofRows
private theorem box11663_6_gram56_right_eq : splitChild? row11663Orientation.signs box11663_6_gram56_run0 0 0 8 11 (-89930292986378) true = box11663_6_gram56_right := by decide +kernel

private def box11663_6_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_6_gram56_left.bind (run row11663Orientation.signs 13 0xb19881939183b132813232b0813093b882b680b6b28682b381b3))).map Grid.toRows)
private def box11663_6_gram57_run0 : Option (Grid 12) := box11663_6_gram57_run0Rows.map Grid.ofRows
private theorem box11663_6_gram57_run0_eq : (box11663_6_gram56_left.bind (run row11663Orientation.signs 13 0xb19881939183b132813232b0813093b882b680b6b28682b381b3)) = box11663_6_gram57_run0 := by decide +kernel

private theorem box11663_6_gram57_run : box11663_6_gram56_left.bind (run row11663Orientation.signs 13 0xb19881939183b132813232b0813093b882b680b6b28682b381b3) = box11663_6_gram57_run0 :=
  box11663_6_gram57_run0_eq

def box11663_6_gram57 : Tree 12 := .close 13 0xb19881939183b132813232b0813093b882b680b6b28682b381b3
private theorem box11663_6_gram57_checked : box11663_6_gram57.checkToFrom row11663Orientation.signs (fun _ => false) box11663_6_gram56_left = true :=
  Tree.checkToFrom_close_eq box11663_6_gram57_run (by decide +kernel)

private def box11663_6_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_6_gram56_right.bind (run row11663Orientation.signs 11 0x9231932132b021b9b286928682b3918396b893b881b3))).map Grid.toRows)
private def box11663_6_gram58_run0 : Option (Grid 12) := box11663_6_gram58_run0Rows.map Grid.ofRows
private theorem box11663_6_gram58_run0_eq : (box11663_6_gram56_right.bind (run row11663Orientation.signs 11 0x9231932132b021b9b286928682b3918396b893b881b3)) = box11663_6_gram58_run0 := by decide +kernel

private theorem box11663_6_gram58_run : box11663_6_gram56_right.bind (run row11663Orientation.signs 11 0x9231932132b021b9b286928682b3918396b893b881b3) = box11663_6_gram58_run0 :=
  box11663_6_gram58_run0_eq

def box11663_6_gram58 : Tree 12 := .close 11 0x9231932132b021b9b286928682b3918396b893b881b3
private theorem box11663_6_gram58_checked : box11663_6_gram58.checkToFrom row11663Orientation.signs (fun _ => false) box11663_6_gram56_right = true :=
  Tree.checkToFrom_close_eq box11663_6_gram58_run (by decide +kernel)

def box11663_6_gram56 : Tree 12 := .split 13 0xb263213032b0b263603232b093b682b660b3b26332b0b230b130 8 11 (-89930292986378) box11663_6_gram57 box11663_6_gram58
private theorem box11663_6_gram56_checked : box11663_6_gram56.checkToFrom row11663Orientation.signs (fun _ => false) box11663_6_gram55_left = true :=
  Tree.checkToFrom_split_eq box11663_6_gram56_run box11663_6_gram56_left_eq box11663_6_gram56_right_eq box11663_6_gram57_checked box11663_6_gram58_checked

private def box11663_6_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_6_gram55_right.bind (run row11663Orientation.signs 17 0x603282b032b0b26332b0b26332b0b26332b0b26332b082b681b360b3b26332b0b130))).map Grid.toRows)
private def box11663_6_gram59_run0 : Option (Grid 12) := box11663_6_gram59_run0Rows.map Grid.ofRows
private theorem box11663_6_gram59_run0_eq : (box11663_6_gram55_right.bind (run row11663Orientation.signs 17 0x603282b032b0b26332b0b26332b0b26332b0b26332b082b681b360b3b26332b0b130)) = box11663_6_gram59_run0 := by decide +kernel

private theorem box11663_6_gram59_run : box11663_6_gram55_right.bind (run row11663Orientation.signs 17 0x603282b032b0b26332b0b26332b0b26332b0b26332b082b681b360b3b26332b0b130) = box11663_6_gram59_run0 :=
  box11663_6_gram59_run0_eq

private def box11663_6_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_6_gram59_run0 0 0 8 11 (-89930292986378) false).map Grid.toRows)
private def box11663_6_gram59_left : Option (Grid 12) := box11663_6_gram59_leftRows.map Grid.ofRows
private theorem box11663_6_gram59_left_eq : splitChild? row11663Orientation.signs box11663_6_gram59_run0 0 0 8 11 (-89930292986378) false = box11663_6_gram59_left := by decide +kernel

private def box11663_6_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_6_gram59_run0 0 0 8 11 (-89930292986378) true).map Grid.toRows)
private def box11663_6_gram59_right : Option (Grid 12) := box11663_6_gram59_rightRows.map Grid.ofRows
private theorem box11663_6_gram59_right_eq : splitChild? row11663Orientation.signs box11663_6_gram59_run0 0 0 8 11 (-89930292986378) true = box11663_6_gram59_right := by decide +kernel

private def box11663_6_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_6_gram59_left.bind (run row11663Orientation.signs 21 0x923193219130213093b890b893b680b692869183603232b09380813096b863b890b860b882b680b6b286))).map Grid.toRows)
private def box11663_6_gram60_run0 : Option (Grid 12) := box11663_6_gram60_run0Rows.map Grid.ofRows
private theorem box11663_6_gram60_run0_eq : (box11663_6_gram59_left.bind (run row11663Orientation.signs 21 0x923193219130213093b890b893b680b692869183603232b09380813096b863b890b860b882b680b6b286)) = box11663_6_gram60_run0 := by decide +kernel

private theorem box11663_6_gram60_run : box11663_6_gram59_left.bind (run row11663Orientation.signs 21 0x923193219130213093b890b893b680b692869183603232b09380813096b863b890b860b882b680b6b286) = box11663_6_gram60_run0 :=
  box11663_6_gram60_run0_eq

def box11663_6_gram60 : Tree 12 := .close 21 0x923193219130213093b890b893b680b692869183603232b09380813096b863b890b860b882b680b6b286
private theorem box11663_6_gram60_checked : box11663_6_gram60.checkToFrom row11663Orientation.signs (fun _ => false) box11663_6_gram59_left = true :=
  Tree.checkToFrom_close_eq box11663_6_gram60_run (by decide +kernel)

private def box11663_6_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_6_gram59_right.bind (run row11663Orientation.signs 18 0x61b96198b19291326132923121306398928682b3918332b093b893b6b263613096b863b8))).map Grid.toRows)
private def box11663_6_gram61_run0 : Option (Grid 12) := box11663_6_gram61_run0Rows.map Grid.ofRows
private theorem box11663_6_gram61_run0_eq : (box11663_6_gram59_right.bind (run row11663Orientation.signs 18 0x61b96198b19291326132923121306398928682b3918332b093b893b6b263613096b863b8)) = box11663_6_gram61_run0 := by decide +kernel

private theorem box11663_6_gram61_run : box11663_6_gram59_right.bind (run row11663Orientation.signs 18 0x61b96198b19291326132923121306398928682b3918332b093b893b6b263613096b863b8) = box11663_6_gram61_run0 :=
  box11663_6_gram61_run0_eq

def box11663_6_gram61 : Tree 12 := .close 18 0x61b96198b19291326132923121306398928682b3918332b093b893b6b263613096b863b8
private theorem box11663_6_gram61_checked : box11663_6_gram61.checkToFrom row11663Orientation.signs (fun _ => false) box11663_6_gram59_right = true :=
  Tree.checkToFrom_close_eq box11663_6_gram61_run (by decide +kernel)

def box11663_6_gram59 : Tree 12 := .split 17 0x603282b032b0b26332b0b26332b0b26332b0b26332b082b681b360b3b26332b0b130 8 11 (-89930292986378) box11663_6_gram60 box11663_6_gram61
private theorem box11663_6_gram59_checked : box11663_6_gram59.checkToFrom row11663Orientation.signs (fun _ => false) box11663_6_gram55_right = true :=
  Tree.checkToFrom_split_eq box11663_6_gram59_run box11663_6_gram59_left_eq box11663_6_gram59_right_eq box11663_6_gram60_checked box11663_6_gram61_checked

def box11663_6_gram55 : Tree 12 := .split 1 0x90b6 3 11 (43352836386111) box11663_6_gram56 box11663_6_gram59
private theorem box11663_6_gram55_checked : box11663_6_gram55.checkToFrom row11663Orientation.signs (fun _ => false) box11663_6_gram54_left = true :=
  Tree.checkToFrom_split_eq box11663_6_gram55_run box11663_6_gram55_left_eq box11663_6_gram55_right_eq box11663_6_gram56_checked box11663_6_gram59_checked

private def box11663_6_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_6_gram54_right.bind (run row11663Orientation.signs 4 0x32b0b26332b0b230))).map Grid.toRows)
private def box11663_6_gram62_run0 : Option (Grid 12) := box11663_6_gram62_run0Rows.map Grid.ofRows
private theorem box11663_6_gram62_run0_eq : (box11663_6_gram54_right.bind (run row11663Orientation.signs 4 0x32b0b26332b0b230)) = box11663_6_gram62_run0 := by decide +kernel

private theorem box11663_6_gram62_run : box11663_6_gram54_right.bind (run row11663Orientation.signs 4 0x32b0b26332b0b230) = box11663_6_gram62_run0 :=
  box11663_6_gram62_run0_eq

private def box11663_6_gram62_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_6_gram62_run0 0 0 3 11 (43352836386111) false).map Grid.toRows)
private def box11663_6_gram62_left : Option (Grid 12) := box11663_6_gram62_leftRows.map Grid.ofRows
private theorem box11663_6_gram62_left_eq : splitChild? row11663Orientation.signs box11663_6_gram62_run0 0 0 3 11 (43352836386111) false = box11663_6_gram62_left := by decide +kernel

private def box11663_6_gram62_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_6_gram62_run0 0 0 3 11 (43352836386111) true).map Grid.toRows)
private def box11663_6_gram62_right : Option (Grid 12) := box11663_6_gram62_rightRows.map Grid.ofRows
private theorem box11663_6_gram62_right_eq : splitChild? row11663Orientation.signs box11663_6_gram62_run0 0 0 3 11 (43352836386111) true = box11663_6_gram62_right := by decide +kernel

private def box11663_6_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_6_gram62_left.bind (run row11663Orientation.signs 6 0x312032b621b3b263b230b130))).map Grid.toRows)
private def box11663_6_gram63_run0 : Option (Grid 12) := box11663_6_gram63_run0Rows.map Grid.ofRows
private theorem box11663_6_gram63_run0_eq : (box11663_6_gram62_left.bind (run row11663Orientation.signs 6 0x312032b621b3b263b230b130)) = box11663_6_gram63_run0 := by decide +kernel

private theorem box11663_6_gram63_run : box11663_6_gram62_left.bind (run row11663Orientation.signs 6 0x312032b621b3b263b230b130) = box11663_6_gram63_run0 :=
  box11663_6_gram63_run0_eq

def box11663_6_gram63 : Tree 12 := .close 6 0x312032b621b3b263b230b130
private theorem box11663_6_gram63_checked : box11663_6_gram63.checkToFrom row11663Orientation.signs (fun _ => false) box11663_6_gram62_left = true :=
  Tree.checkToFrom_close_eq box11663_6_gram63_run (by decide +kernel)

private def box11663_6_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_6_gram62_right.bind (run row11663Orientation.signs 7 0x32b082b6b26332b0b230b26332b0))).map Grid.toRows)
private def box11663_6_gram64_run0 : Option (Grid 12) := box11663_6_gram64_run0Rows.map Grid.ofRows
private theorem box11663_6_gram64_run0_eq : (box11663_6_gram62_right.bind (run row11663Orientation.signs 7 0x32b082b6b26332b0b230b26332b0)) = box11663_6_gram64_run0 := by decide +kernel

private theorem box11663_6_gram64_run : box11663_6_gram62_right.bind (run row11663Orientation.signs 7 0x32b082b6b26332b0b230b26332b0) = box11663_6_gram64_run0 :=
  box11663_6_gram64_run0_eq

private def box11663_6_gram64_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_6_gram64_run0 0 0 8 11 (-89930292986378) false).map Grid.toRows)
private def box11663_6_gram64_left : Option (Grid 12) := box11663_6_gram64_leftRows.map Grid.ofRows
private theorem box11663_6_gram64_left_eq : splitChild? row11663Orientation.signs box11663_6_gram64_run0 0 0 8 11 (-89930292986378) false = box11663_6_gram64_left := by decide +kernel

private def box11663_6_gram64_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_6_gram64_run0 0 0 8 11 (-89930292986378) true).map Grid.toRows)
private def box11663_6_gram64_right : Option (Grid 12) := box11663_6_gram64_rightRows.map Grid.ofRows
private theorem box11663_6_gram64_right_eq : splitChild? row11663Orientation.signs box11663_6_gram64_run0 0 0 8 11 (-89930292986378) true = box11663_6_gram64_right := by decide +kernel

private def box11663_6_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_6_gram64_left.bind (run row11663Orientation.signs 5 0xb32032b882b6b28682b3))).map Grid.toRows)
private def box11663_6_gram65_run0 : Option (Grid 12) := box11663_6_gram65_run0Rows.map Grid.ofRows
private theorem box11663_6_gram65_run0_eq : (box11663_6_gram64_left.bind (run row11663Orientation.signs 5 0xb32032b882b6b28682b3)) = box11663_6_gram65_run0 := by decide +kernel

private theorem box11663_6_gram65_run : box11663_6_gram64_left.bind (run row11663Orientation.signs 5 0xb32032b882b6b28682b3) = box11663_6_gram65_run0 :=
  box11663_6_gram65_run0_eq

def box11663_6_gram65 : Tree 12 := .close 5 0xb32032b882b6b28682b3
private theorem box11663_6_gram65_checked : box11663_6_gram65.checkToFrom row11663Orientation.signs (fun _ => false) box11663_6_gram64_left = true :=
  Tree.checkToFrom_close_eq box11663_6_gram65_run (by decide +kernel)

private def box11663_6_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_6_gram64_right.bind (run row11663Orientation.signs 4 0xb32032b8b28682b3))).map Grid.toRows)
private def box11663_6_gram66_run0 : Option (Grid 12) := box11663_6_gram66_run0Rows.map Grid.ofRows
private theorem box11663_6_gram66_run0_eq : (box11663_6_gram64_right.bind (run row11663Orientation.signs 4 0xb32032b8b28682b3)) = box11663_6_gram66_run0 := by decide +kernel

private theorem box11663_6_gram66_run : box11663_6_gram64_right.bind (run row11663Orientation.signs 4 0xb32032b8b28682b3) = box11663_6_gram66_run0 :=
  box11663_6_gram66_run0_eq

def box11663_6_gram66 : Tree 12 := .close 4 0xb32032b8b28682b3
private theorem box11663_6_gram66_checked : box11663_6_gram66.checkToFrom row11663Orientation.signs (fun _ => false) box11663_6_gram64_right = true :=
  Tree.checkToFrom_close_eq box11663_6_gram66_run (by decide +kernel)

def box11663_6_gram64 : Tree 12 := .split 7 0x32b082b6b26332b0b230b26332b0 8 11 (-89930292986378) box11663_6_gram65 box11663_6_gram66
private theorem box11663_6_gram64_checked : box11663_6_gram64.checkToFrom row11663Orientation.signs (fun _ => false) box11663_6_gram62_right = true :=
  Tree.checkToFrom_split_eq box11663_6_gram64_run box11663_6_gram64_left_eq box11663_6_gram64_right_eq box11663_6_gram65_checked box11663_6_gram66_checked

def box11663_6_gram62 : Tree 12 := .split 4 0x32b0b26332b0b230 3 11 (43352836386111) box11663_6_gram63 box11663_6_gram64
private theorem box11663_6_gram62_checked : box11663_6_gram62.checkToFrom row11663Orientation.signs (fun _ => false) box11663_6_gram54_right = true :=
  Tree.checkToFrom_split_eq box11663_6_gram62_run box11663_6_gram62_left_eq box11663_6_gram62_right_eq box11663_6_gram63_checked box11663_6_gram64_checked

def box11663_6_gram54 : Tree 12 := .split 0 0x0 0 11 (94628343114332) box11663_6_gram55 box11663_6_gram62
private theorem box11663_6_gram54_checked : box11663_6_gram54.checkToFrom row11663Orientation.signs (fun _ => false) box11663_6_gram53_left = true :=
  Tree.checkToFrom_split_eq box11663_6_gram54_run box11663_6_gram54_left_eq box11663_6_gram54_right_eq box11663_6_gram55_checked box11663_6_gram62_checked

private def box11663_6_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_6_gram53_right.bind (run row11663Orientation.signs 2 0x82b6b263))).map Grid.toRows)
private def box11663_6_gram67_run0 : Option (Grid 12) := box11663_6_gram67_run0Rows.map Grid.ofRows
private theorem box11663_6_gram67_run0_eq : (box11663_6_gram53_right.bind (run row11663Orientation.signs 2 0x82b6b263)) = box11663_6_gram67_run0 := by decide +kernel

private theorem box11663_6_gram67_run : box11663_6_gram53_right.bind (run row11663Orientation.signs 2 0x82b6b263) = box11663_6_gram67_run0 :=
  box11663_6_gram67_run0_eq

private def box11663_6_gram67_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_6_gram67_run0 0 0 0 11 (94628343114332) false).map Grid.toRows)
private def box11663_6_gram67_left : Option (Grid 12) := box11663_6_gram67_leftRows.map Grid.ofRows
private theorem box11663_6_gram67_left_eq : splitChild? row11663Orientation.signs box11663_6_gram67_run0 0 0 0 11 (94628343114332) false = box11663_6_gram67_left := by decide +kernel

private def box11663_6_gram67_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_6_gram67_run0 0 0 0 11 (94628343114332) true).map Grid.toRows)
private def box11663_6_gram67_right : Option (Grid 12) := box11663_6_gram67_rightRows.map Grid.ofRows
private theorem box11663_6_gram67_right_eq : splitChild? row11663Orientation.signs box11663_6_gram67_run0 0 0 0 11 (94628343114332) true = box11663_6_gram67_right := by decide +kernel

private def box11663_6_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_6_gram67_left.bind (run row11663Orientation.signs 2 0x603290b6))).map Grid.toRows)
private def box11663_6_gram68_run0 : Option (Grid 12) := box11663_6_gram68_run0Rows.map Grid.ofRows
private theorem box11663_6_gram68_run0_eq : (box11663_6_gram67_left.bind (run row11663Orientation.signs 2 0x603290b6)) = box11663_6_gram68_run0 := by decide +kernel

private theorem box11663_6_gram68_run : box11663_6_gram67_left.bind (run row11663Orientation.signs 2 0x603290b6) = box11663_6_gram68_run0 :=
  box11663_6_gram68_run0_eq

private def box11663_6_gram68_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_6_gram68_run0 0 0 3 11 (89930292986377) false).map Grid.toRows)
private def box11663_6_gram68_left : Option (Grid 12) := box11663_6_gram68_leftRows.map Grid.ofRows
private theorem box11663_6_gram68_left_eq : splitChild? row11663Orientation.signs box11663_6_gram68_run0 0 0 3 11 (89930292986377) false = box11663_6_gram68_left := by decide +kernel

private def box11663_6_gram68_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_6_gram68_run0 0 0 3 11 (89930292986377) true).map Grid.toRows)
private def box11663_6_gram68_right : Option (Grid 12) := box11663_6_gram68_rightRows.map Grid.ofRows
private theorem box11663_6_gram68_right_eq : splitChild? row11663Orientation.signs box11663_6_gram68_run0 0 0 3 11 (89930292986377) true = box11663_6_gram68_right := by decide +kernel

private def box11663_6_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_6_gram68_left.bind (run row11663Orientation.signs 3 0x81b361b3b130))).map Grid.toRows)
private def box11663_6_gram69_run0 : Option (Grid 12) := box11663_6_gram69_run0Rows.map Grid.ofRows
private theorem box11663_6_gram69_run0_eq : (box11663_6_gram68_left.bind (run row11663Orientation.signs 3 0x81b361b3b130)) = box11663_6_gram69_run0 := by decide +kernel

private theorem box11663_6_gram69_run : box11663_6_gram68_left.bind (run row11663Orientation.signs 3 0x81b361b3b130) = box11663_6_gram69_run0 :=
  box11663_6_gram69_run0_eq

private def box11663_6_gram69_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_6_gram69_run0 0 0 8 11 (-89930292986378) false).map Grid.toRows)
private def box11663_6_gram69_left : Option (Grid 12) := box11663_6_gram69_leftRows.map Grid.ofRows
private theorem box11663_6_gram69_left_eq : splitChild? row11663Orientation.signs box11663_6_gram69_run0 0 0 8 11 (-89930292986378) false = box11663_6_gram69_left := by decide +kernel

private def box11663_6_gram69_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_6_gram69_run0 0 0 8 11 (-89930292986378) true).map Grid.toRows)
private def box11663_6_gram69_right : Option (Grid 12) := box11663_6_gram69_rightRows.map Grid.ofRows
private theorem box11663_6_gram69_right_eq : splitChild? row11663Orientation.signs box11663_6_gram69_run0 0 0 8 11 (-89930292986378) true = box11663_6_gram69_right := by decide +kernel

private def box11663_6_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_6_gram69_left.bind (run row11663Orientation.signs 11 0x81b991b8b19891b6b19861989183938096b890b881b3))).map Grid.toRows)
private def box11663_6_gram70_run0 : Option (Grid 12) := box11663_6_gram70_run0Rows.map Grid.ofRows
private theorem box11663_6_gram70_run0_eq : (box11663_6_gram69_left.bind (run row11663Orientation.signs 11 0x81b991b8b19891b6b19861989183938096b890b881b3)) = box11663_6_gram70_run0 := by decide +kernel

private theorem box11663_6_gram70_run : box11663_6_gram69_left.bind (run row11663Orientation.signs 11 0x81b991b8b19891b6b19861989183938096b890b881b3) = box11663_6_gram70_run0 :=
  box11663_6_gram70_run0_eq

def box11663_6_gram70 : Tree 12 := .close 11 0x81b991b8b19891b6b19861989183938096b890b881b3
private theorem box11663_6_gram70_checked : box11663_6_gram70.checkToFrom row11663Orientation.signs (fun _ => false) box11663_6_gram69_left = true :=
  Tree.checkToFrom_close_eq box11663_6_gram70_run (by decide +kernel)

private def box11663_6_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_6_gram69_right.bind (run row11663Orientation.signs 32 0xb286913282b032b0b2869286923182b02130b28682b0b286913282b032b02130b28682b0b286928682b0b28682b0b28682b0b26332b0619893b69183b26332b09380b26096b893b863b890b860b8))).map Grid.toRows)
private def box11663_6_gram71_run0 : Option (Grid 12) := box11663_6_gram71_run0Rows.map Grid.ofRows
private theorem box11663_6_gram71_run0_eq : (box11663_6_gram69_right.bind (run row11663Orientation.signs 32 0xb286913282b032b0b2869286923182b02130b28682b0b286913282b032b02130b28682b0b286928682b0b28682b0b28682b0b26332b0619893b69183b26332b09380b26096b893b863b890b860b8)) = box11663_6_gram71_run0 := by decide +kernel

private def box11663_6_gram71_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_6_gram71_run0.bind (run row11663Orientation.signs 7 0xb286913282b032b0b28692869231))).map Grid.toRows)
private def box11663_6_gram71_run32 : Option (Grid 12) := box11663_6_gram71_run32Rows.map Grid.ofRows
private theorem box11663_6_gram71_run32_eq : (box11663_6_gram71_run0.bind (run row11663Orientation.signs 7 0xb286913282b032b0b28692869231)) = box11663_6_gram71_run32 := by decide +kernel

private theorem box11663_6_gram71_run : box11663_6_gram69_right.bind (run row11663Orientation.signs 39 0xb286913282b032b0b2869286923182b02130b28682b0b286913282b032b02130b28682b0b286928682b0b28682b0b28682b0b26332b0619893b69183b26332b09380b26096b893b863b890b860b8) = box11663_6_gram71_run32 :=
  run_from_eq row11663Orientation.signs 32 7 0xb286913282b032b0b2869286923182b02130b28682b0b286913282b032b02130b28682b0b286928682b0b28682b0b28682b0b26332b0619893b69183b26332b09380b26096b893b863b890b860b8 box11663_6_gram71_run0_eq (box11663_6_gram71_run32_eq)

private def box11663_6_gram71_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_6_gram71_run32 0 0 0 11 (76004077885547) false).map Grid.toRows)
private def box11663_6_gram71_left : Option (Grid 12) := box11663_6_gram71_leftRows.map Grid.ofRows
private theorem box11663_6_gram71_left_eq : splitChild? row11663Orientation.signs box11663_6_gram71_run32 0 0 0 11 (76004077885547) false = box11663_6_gram71_left := by decide +kernel

private def box11663_6_gram71_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_6_gram71_run32 0 0 0 11 (76004077885547) true).map Grid.toRows)
private def box11663_6_gram71_right : Option (Grid 12) := box11663_6_gram71_rightRows.map Grid.ofRows
private theorem box11663_6_gram71_right_eq : splitChild? row11663Orientation.signs box11663_6_gram71_run32 0 0 0 11 (76004077885547) true = box11663_6_gram71_right := by decide +kernel

private def box11663_6_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_6_gram71_left.bind (run row11663Orientation.signs 27 0xb19696b3916393b26132b261326192319321632193802130321061b921b990b8619891b6b286928661b380b39231903182b0b1302130))).map Grid.toRows)
private def box11663_6_gram72_run0 : Option (Grid 12) := box11663_6_gram72_run0Rows.map Grid.ofRows
private theorem box11663_6_gram72_run0_eq : (box11663_6_gram71_left.bind (run row11663Orientation.signs 27 0xb19696b3916393b26132b261326192319321632193802130321061b921b990b8619891b6b286928661b380b39231903182b0b1302130)) = box11663_6_gram72_run0 := by decide +kernel

private theorem box11663_6_gram72_run : box11663_6_gram71_left.bind (run row11663Orientation.signs 27 0xb19696b3916393b26132b261326192319321632193802130321061b921b990b8619891b6b286928661b380b39231903182b0b1302130) = box11663_6_gram72_run0 :=
  box11663_6_gram72_run0_eq

def box11663_6_gram72 : Tree 12 := .close 27 0xb19696b3916393b26132b261326192319321632193802130321061b921b990b8619891b6b286928661b380b39231903182b0b1302130
private theorem box11663_6_gram72_checked : box11663_6_gram72.checkToFrom row11663Orientation.signs (fun _ => false) box11663_6_gram71_left = true :=
  Tree.checkToFrom_close_eq box11663_6_gram72_run (by decide +kernel)

private def box11663_6_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_6_gram71_right.bind (run row11663Orientation.signs 14 0x61b991b8b19891326132213081b991b6928681b3613282b032b0b130))).map Grid.toRows)
private def box11663_6_gram73_run0 : Option (Grid 12) := box11663_6_gram73_run0Rows.map Grid.ofRows
private theorem box11663_6_gram73_run0_eq : (box11663_6_gram71_right.bind (run row11663Orientation.signs 14 0x61b991b8b19891326132213081b991b6928681b3613282b032b0b130)) = box11663_6_gram73_run0 := by decide +kernel

private theorem box11663_6_gram73_run : box11663_6_gram71_right.bind (run row11663Orientation.signs 14 0x61b991b8b19891326132213081b991b6928681b3613282b032b0b130) = box11663_6_gram73_run0 :=
  box11663_6_gram73_run0_eq

def box11663_6_gram73 : Tree 12 := .close 14 0x61b991b8b19891326132213081b991b6928681b3613282b032b0b130
private theorem box11663_6_gram73_checked : box11663_6_gram73.checkToFrom row11663Orientation.signs (fun _ => false) box11663_6_gram71_right = true :=
  Tree.checkToFrom_close_eq box11663_6_gram73_run (by decide +kernel)

def box11663_6_gram71 : Tree 12 := .split 39 0xb286913282b032b0b2869286923182b02130b28682b0b286913282b032b02130b28682b0b286928682b0b28682b0b28682b0b26332b0619893b69183b26332b09380b26096b893b863b890b860b8 0 11 (76004077885547) box11663_6_gram72 box11663_6_gram73
private theorem box11663_6_gram71_checked : box11663_6_gram71.checkToFrom row11663Orientation.signs (fun _ => false) box11663_6_gram69_right = true :=
  Tree.checkToFrom_split_eq box11663_6_gram71_run box11663_6_gram71_left_eq box11663_6_gram71_right_eq box11663_6_gram72_checked box11663_6_gram73_checked

def box11663_6_gram69 : Tree 12 := .split 3 0x81b361b3b130 8 11 (-89930292986378) box11663_6_gram70 box11663_6_gram71
private theorem box11663_6_gram69_checked : box11663_6_gram69.checkToFrom row11663Orientation.signs (fun _ => false) box11663_6_gram68_left = true :=
  Tree.checkToFrom_split_eq box11663_6_gram69_run box11663_6_gram69_left_eq box11663_6_gram69_right_eq box11663_6_gram70_checked box11663_6_gram71_checked

private def box11663_6_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_6_gram68_right.bind (run row11663Orientation.signs 27 0x81b991b8b19881b991b8b19881b991b6619881b991b6619881b991b696b8619891b691839380b83090b8619891b381b361b380b3b130))).map Grid.toRows)
private def box11663_6_gram74_run0 : Option (Grid 12) := box11663_6_gram74_run0Rows.map Grid.ofRows
private theorem box11663_6_gram74_run0_eq : (box11663_6_gram68_right.bind (run row11663Orientation.signs 27 0x81b991b8b19881b991b8b19881b991b6619881b991b6619881b991b696b8619891b691839380b83090b8619891b381b361b380b3b130)) = box11663_6_gram74_run0 := by decide +kernel

private theorem box11663_6_gram74_run : box11663_6_gram68_right.bind (run row11663Orientation.signs 27 0x81b991b8b19881b991b8b19881b991b6619881b991b6619881b991b696b8619891b691839380b83090b8619891b381b361b380b3b130) = box11663_6_gram74_run0 :=
  box11663_6_gram74_run0_eq

def box11663_6_gram74 : Tree 12 := .close 27 0x81b991b8b19881b991b8b19881b991b6619881b991b6619881b991b696b8619891b691839380b83090b8619891b381b361b380b3b130
private theorem box11663_6_gram74_checked : box11663_6_gram74.checkToFrom row11663Orientation.signs (fun _ => false) box11663_6_gram68_right = true :=
  Tree.checkToFrom_close_eq box11663_6_gram74_run (by decide +kernel)

def box11663_6_gram68 : Tree 12 := .split 2 0x603290b6 3 11 (89930292986377) box11663_6_gram69 box11663_6_gram74
private theorem box11663_6_gram68_checked : box11663_6_gram68.checkToFrom row11663Orientation.signs (fun _ => false) box11663_6_gram67_left = true :=
  Tree.checkToFrom_split_eq box11663_6_gram68_run box11663_6_gram68_left_eq box11663_6_gram68_right_eq box11663_6_gram69_checked box11663_6_gram74_checked

private def box11663_6_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_6_gram67_right.bind (run row11663Orientation.signs 3 0x90b6603232b0))).map Grid.toRows)
private def box11663_6_gram75_run0 : Option (Grid 12) := box11663_6_gram75_run0Rows.map Grid.ofRows
private theorem box11663_6_gram75_run0_eq : (box11663_6_gram67_right.bind (run row11663Orientation.signs 3 0x90b6603232b0)) = box11663_6_gram75_run0 := by decide +kernel

private theorem box11663_6_gram75_run : box11663_6_gram67_right.bind (run row11663Orientation.signs 3 0x90b6603232b0) = box11663_6_gram75_run0 :=
  box11663_6_gram75_run0_eq

private def box11663_6_gram75_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_6_gram75_run0 0 0 3 11 (89930292986377) false).map Grid.toRows)
private def box11663_6_gram75_left : Option (Grid 12) := box11663_6_gram75_leftRows.map Grid.ofRows
private theorem box11663_6_gram75_left_eq : splitChild? row11663Orientation.signs box11663_6_gram75_run0 0 0 3 11 (89930292986377) false = box11663_6_gram75_left := by decide +kernel

private def box11663_6_gram75_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_6_gram75_run0 0 0 3 11 (89930292986377) true).map Grid.toRows)
private def box11663_6_gram75_right : Option (Grid 12) := box11663_6_gram75_rightRows.map Grid.ofRows
private theorem box11663_6_gram75_right_eq : splitChild? row11663Orientation.signs box11663_6_gram75_run0 0 0 3 11 (89930292986377) true = box11663_6_gram75_right := by decide +kernel

private def box11663_6_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_6_gram75_left.bind (run row11663Orientation.signs 9 0x603232b081b361b360b3b26332b0b230b130))).map Grid.toRows)
private def box11663_6_gram76_run0 : Option (Grid 12) := box11663_6_gram76_run0Rows.map Grid.ofRows
private theorem box11663_6_gram76_run0_eq : (box11663_6_gram75_left.bind (run row11663Orientation.signs 9 0x603232b081b361b360b3b26332b0b230b130)) = box11663_6_gram76_run0 := by decide +kernel

private theorem box11663_6_gram76_run : box11663_6_gram75_left.bind (run row11663Orientation.signs 9 0x603232b081b361b360b3b26332b0b230b130) = box11663_6_gram76_run0 :=
  box11663_6_gram76_run0_eq

private def box11663_6_gram76_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_6_gram76_run0 0 0 8 11 (-89930292986378) false).map Grid.toRows)
private def box11663_6_gram76_left : Option (Grid 12) := box11663_6_gram76_leftRows.map Grid.ofRows
private theorem box11663_6_gram76_left_eq : splitChild? row11663Orientation.signs box11663_6_gram76_run0 0 0 8 11 (-89930292986378) false = box11663_6_gram76_left := by decide +kernel

private def box11663_6_gram76_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_6_gram76_run0 0 0 8 11 (-89930292986378) true).map Grid.toRows)
private def box11663_6_gram76_right : Option (Grid 12) := box11663_6_gram76_rightRows.map Grid.ofRows
private theorem box11663_6_gram76_right_eq : splitChild? row11663Orientation.signs box11663_6_gram76_run0 0 0 8 11 (-89930292986378) true = box11663_6_gram76_right := by decide +kernel

private def box11663_6_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_6_gram76_left.bind (run row11663Orientation.signs 18 0x41b991b8b498b1988491b481843181b991b891b6b198619891839380813096b890b880b6))).map Grid.toRows)
private def box11663_6_gram77_run0 : Option (Grid 12) := box11663_6_gram77_run0Rows.map Grid.ofRows
private theorem box11663_6_gram77_run0_eq : (box11663_6_gram76_left.bind (run row11663Orientation.signs 18 0x41b991b8b498b1988491b481843181b991b891b6b198619891839380813096b890b880b6)) = box11663_6_gram77_run0 := by decide +kernel

private theorem box11663_6_gram77_run : box11663_6_gram76_left.bind (run row11663Orientation.signs 18 0x41b991b8b498b1988491b481843181b991b891b6b198619891839380813096b890b880b6) = box11663_6_gram77_run0 :=
  box11663_6_gram77_run0_eq

def box11663_6_gram77 : Tree 12 := .close 18 0x41b991b8b498b1988491b481843181b991b891b6b198619891839380813096b890b880b6
private theorem box11663_6_gram77_checked : box11663_6_gram77.checkToFrom row11663Orientation.signs (fun _ => false) box11663_6_gram76_left = true :=
  Tree.checkToFrom_close_eq box11663_6_gram77_run (by decide +kernel)

private def box11663_6_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_6_gram76_right.bind (run row11663Orientation.signs 17 0x92b692319286b263913282b032b0213092b69183b26332b093b6b26396b893b863b8))).map Grid.toRows)
private def box11663_6_gram78_run0 : Option (Grid 12) := box11663_6_gram78_run0Rows.map Grid.ofRows
private theorem box11663_6_gram78_run0_eq : (box11663_6_gram76_right.bind (run row11663Orientation.signs 17 0x92b692319286b263913282b032b0213092b69183b26332b093b6b26396b893b863b8)) = box11663_6_gram78_run0 := by decide +kernel

private theorem box11663_6_gram78_run : box11663_6_gram76_right.bind (run row11663Orientation.signs 17 0x92b692319286b263913282b032b0213092b69183b26332b093b6b26396b893b863b8) = box11663_6_gram78_run0 :=
  box11663_6_gram78_run0_eq

private def box11663_6_gram78_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_6_gram78_run0 0 0 0 11 (113252608343117) false).map Grid.toRows)
private def box11663_6_gram78_left : Option (Grid 12) := box11663_6_gram78_leftRows.map Grid.ofRows
private theorem box11663_6_gram78_left_eq : splitChild? row11663Orientation.signs box11663_6_gram78_run0 0 0 0 11 (113252608343117) false = box11663_6_gram78_left := by decide +kernel

private def box11663_6_gram78_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_6_gram78_run0 0 0 0 11 (113252608343117) true).map Grid.toRows)
private def box11663_6_gram78_right : Option (Grid 12) := box11663_6_gram78_rightRows.map Grid.ofRows
private theorem box11663_6_gram78_right_eq : splitChild? row11663Orientation.signs box11663_6_gram78_run0 0 0 0 11 (113252608343117) true = box11663_6_gram78_right := by decide +kernel

private def box11663_6_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_6_gram78_left.bind (run row11663Orientation.signs 16 0x632161b921b96198913292319321213021b9928681b3b263913282b032b0b130))).map Grid.toRows)
private def box11663_6_gram79_run0 : Option (Grid 12) := box11663_6_gram79_run0Rows.map Grid.ofRows
private theorem box11663_6_gram79_run0_eq : (box11663_6_gram78_left.bind (run row11663Orientation.signs 16 0x632161b921b96198913292319321213021b9928681b3b263913282b032b0b130)) = box11663_6_gram79_run0 := by decide +kernel

private theorem box11663_6_gram79_run : box11663_6_gram78_left.bind (run row11663Orientation.signs 16 0x632161b921b96198913292319321213021b9928681b3b263913282b032b0b130) = box11663_6_gram79_run0 :=
  box11663_6_gram79_run0_eq

def box11663_6_gram79 : Tree 12 := .close 16 0x632161b921b96198913292319321213021b9928681b3b263913282b032b0b130
private theorem box11663_6_gram79_checked : box11663_6_gram79.checkToFrom row11663Orientation.signs (fun _ => false) box11663_6_gram78_left = true :=
  Tree.checkToFrom_close_eq box11663_6_gram79_run (by decide +kernel)

private def box11663_6_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_6_gram78_right.bind (run row11663Orientation.signs 13 0x21b992b393b291329231932132b0213092b6b26332b0b230b130))).map Grid.toRows)
private def box11663_6_gram80_run0 : Option (Grid 12) := box11663_6_gram80_run0Rows.map Grid.ofRows
private theorem box11663_6_gram80_run0_eq : (box11663_6_gram78_right.bind (run row11663Orientation.signs 13 0x21b992b393b291329231932132b0213092b6b26332b0b230b130)) = box11663_6_gram80_run0 := by decide +kernel

private theorem box11663_6_gram80_run : box11663_6_gram78_right.bind (run row11663Orientation.signs 13 0x21b992b393b291329231932132b0213092b6b26332b0b230b130) = box11663_6_gram80_run0 :=
  box11663_6_gram80_run0_eq

def box11663_6_gram80 : Tree 12 := .close 13 0x21b992b393b291329231932132b0213092b6b26332b0b230b130
private theorem box11663_6_gram80_checked : box11663_6_gram80.checkToFrom row11663Orientation.signs (fun _ => false) box11663_6_gram78_right = true :=
  Tree.checkToFrom_close_eq box11663_6_gram80_run (by decide +kernel)

def box11663_6_gram78 : Tree 12 := .split 17 0x92b692319286b263913282b032b0213092b69183b26332b093b6b26396b893b863b8 0 11 (113252608343117) box11663_6_gram79 box11663_6_gram80
private theorem box11663_6_gram78_checked : box11663_6_gram78.checkToFrom row11663Orientation.signs (fun _ => false) box11663_6_gram76_right = true :=
  Tree.checkToFrom_split_eq box11663_6_gram78_run box11663_6_gram78_left_eq box11663_6_gram78_right_eq box11663_6_gram79_checked box11663_6_gram80_checked

def box11663_6_gram76 : Tree 12 := .split 9 0x603232b081b361b360b3b26332b0b230b130 8 11 (-89930292986378) box11663_6_gram77 box11663_6_gram78
private theorem box11663_6_gram76_checked : box11663_6_gram76.checkToFrom row11663Orientation.signs (fun _ => false) box11663_6_gram75_left = true :=
  Tree.checkToFrom_split_eq box11663_6_gram76_run box11663_6_gram76_left_eq box11663_6_gram76_right_eq box11663_6_gram77_checked box11663_6_gram78_checked

private def box11663_6_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_6_gram75_right.bind (run row11663Orientation.signs 4 0x82b670b3b263b130))).map Grid.toRows)
private def box11663_6_gram81_run0 : Option (Grid 12) := box11663_6_gram81_run0Rows.map Grid.ofRows
private theorem box11663_6_gram81_run0_eq : (box11663_6_gram75_right.bind (run row11663Orientation.signs 4 0x82b670b3b263b130)) = box11663_6_gram81_run0 := by decide +kernel

private theorem box11663_6_gram81_run : box11663_6_gram75_right.bind (run row11663Orientation.signs 4 0x82b670b3b263b130) = box11663_6_gram81_run0 :=
  box11663_6_gram81_run0_eq

private def box11663_6_gram81_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_6_gram81_run0 0 0 8 11 (-89930292986378) false).map Grid.toRows)
private def box11663_6_gram81_left : Option (Grid 12) := box11663_6_gram81_leftRows.map Grid.ofRows
private theorem box11663_6_gram81_left_eq : splitChild? row11663Orientation.signs box11663_6_gram81_run0 0 0 8 11 (-89930292986378) false = box11663_6_gram81_left := by decide +kernel

private def box11663_6_gram81_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_6_gram81_run0 0 0 8 11 (-89930292986378) true).map Grid.toRows)
private def box11663_6_gram81_right : Option (Grid 12) := box11663_6_gram81_rightRows.map Grid.ofRows
private theorem box11663_6_gram81_right_eq : splitChild? row11663Orientation.signs box11663_6_gram81_run0 0 0 8 11 (-89930292986378) true = box11663_6_gram81_right := by decide +kernel

private def box11663_6_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_6_gram81_left.bind (run row11663Orientation.signs 32 0x80b99041403143104093439190314031932140219380213090b892b680b6b28642932163603243919031932182b032b09380b2806170213091b890b8609892b680b6b2866032903182b032b09380913090b8619880b6b28691839083708382b09380b26096b893b890b860b882b680b687b381b3))).map Grid.toRows)
private def box11663_6_gram82_run0 : Option (Grid 12) := box11663_6_gram82_run0Rows.map Grid.ofRows
private theorem box11663_6_gram82_run0_eq : (box11663_6_gram81_left.bind (run row11663Orientation.signs 32 0x80b99041403143104093439190314031932140219380213090b892b680b6b28642932163603243919031932182b032b09380b2806170213091b890b8609892b680b6b2866032903182b032b09380913090b8619880b6b28691839083708382b09380b26096b893b890b860b882b680b687b381b3)) = box11663_6_gram82_run0 := by decide +kernel

private def box11663_6_gram82_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_6_gram82_run0.bind (run row11663Orientation.signs 26 0x80b99041403143104093439190314031932140219380213090b892b680b6b28642932163603243919031932182b032b09380b280))).map Grid.toRows)
private def box11663_6_gram82_run32 : Option (Grid 12) := box11663_6_gram82_run32Rows.map Grid.ofRows
private theorem box11663_6_gram82_run32_eq : (box11663_6_gram82_run0.bind (run row11663Orientation.signs 26 0x80b99041403143104093439190314031932140219380213090b892b680b6b28642932163603243919031932182b032b09380b280)) = box11663_6_gram82_run32 := by decide +kernel

private theorem box11663_6_gram82_run : box11663_6_gram81_left.bind (run row11663Orientation.signs 58 0x80b99041403143104093439190314031932140219380213090b892b680b6b28642932163603243919031932182b032b09380b2806170213091b890b8609892b680b6b2866032903182b032b09380913090b8619880b6b28691839083708382b09380b26096b893b890b860b882b680b687b381b3) = box11663_6_gram82_run32 :=
  run_from_eq row11663Orientation.signs 32 26 0x80b99041403143104093439190314031932140219380213090b892b680b6b28642932163603243919031932182b032b09380b2806170213091b890b8609892b680b6b2866032903182b032b09380913090b8619880b6b28691839083708382b09380b26096b893b890b860b882b680b687b381b3 box11663_6_gram82_run0_eq (box11663_6_gram82_run32_eq)

def box11663_6_gram82 : Tree 12 := .close 58 0x80b99041403143104093439190314031932140219380213090b892b680b6b28642932163603243919031932182b032b09380b2806170213091b890b8609892b680b6b2866032903182b032b09380913090b8619880b6b28691839083708382b09380b26096b893b890b860b882b680b687b381b3
private theorem box11663_6_gram82_checked : box11663_6_gram82.checkToFrom row11663Orientation.signs (fun _ => false) box11663_6_gram81_left = true :=
  Tree.checkToFrom_close_eq box11663_6_gram82_run (by decide +kernel)

private def box11663_6_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_6_gram81_right.bind (run row11663Orientation.signs 23 0xb28682b0b28682b0b28682b0b28682b0b28682b0b28682b0b28682b0b28682b0b28682b0b26096b8a3b893b860b8))).map Grid.toRows)
private def box11663_6_gram83_run0 : Option (Grid 12) := box11663_6_gram83_run0Rows.map Grid.ofRows
private theorem box11663_6_gram83_run0_eq : (box11663_6_gram81_right.bind (run row11663Orientation.signs 23 0xb28682b0b28682b0b28682b0b28682b0b28682b0b28682b0b28682b0b28682b0b28682b0b26096b8a3b893b860b8)) = box11663_6_gram83_run0 := by decide +kernel

private theorem box11663_6_gram83_run : box11663_6_gram81_right.bind (run row11663Orientation.signs 23 0xb28682b0b28682b0b28682b0b28682b0b28682b0b28682b0b28682b0b28682b0b28682b0b26096b8a3b893b860b8) = box11663_6_gram83_run0 :=
  box11663_6_gram83_run0_eq

private def box11663_6_gram83_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_6_gram83_run0 0 0 0 11 (113252608343117) false).map Grid.toRows)
private def box11663_6_gram83_left : Option (Grid 12) := box11663_6_gram83_leftRows.map Grid.ofRows
private theorem box11663_6_gram83_left_eq : splitChild? row11663Orientation.signs box11663_6_gram83_run0 0 0 0 11 (113252608343117) false = box11663_6_gram83_left := by decide +kernel

private def box11663_6_gram83_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_6_gram83_run0 0 0 0 11 (113252608343117) true).map Grid.toRows)
private def box11663_6_gram83_right : Option (Grid 12) := box11663_6_gram83_rightRows.map Grid.ofRows
private theorem box11663_6_gram83_right_eq : splitChild? row11663Orientation.signs box11663_6_gram83_run0 0 0 0 11 (113252608343117) true = box11663_6_gram83_right := by decide +kernel

private def box11663_6_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_6_gram83_left.bind (run row11663Orientation.signs 32 0x986080b960b990b680b660329041403132b043106098b286409343919041403193214021938021309286429343919031932182b032b09380213091b890b680b6b28692869132603282b032b09380213090b860b880b6b286928681b3603282b032b0b130))).map Grid.toRows)
private def box11663_6_gram84_run0 : Option (Grid 12) := box11663_6_gram84_run0Rows.map Grid.ofRows
private theorem box11663_6_gram84_run0_eq : (box11663_6_gram83_left.bind (run row11663Orientation.signs 32 0x986080b960b990b680b660329041403132b043106098b286409343919041403193214021938021309286429343919031932182b032b09380213091b890b680b6b28692869132603282b032b09380213090b860b880b6b286928681b3603282b032b0b130)) = box11663_6_gram84_run0 := by decide +kernel

private def box11663_6_gram84_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_6_gram84_run0.bind (run row11663Orientation.signs 18 0x986080b960b990b680b660329041403132b043106098b286409343919041403193214021))).map Grid.toRows)
private def box11663_6_gram84_run32 : Option (Grid 12) := box11663_6_gram84_run32Rows.map Grid.ofRows
private theorem box11663_6_gram84_run32_eq : (box11663_6_gram84_run0.bind (run row11663Orientation.signs 18 0x986080b960b990b680b660329041403132b043106098b286409343919041403193214021)) = box11663_6_gram84_run32 := by decide +kernel

private theorem box11663_6_gram84_run : box11663_6_gram83_left.bind (run row11663Orientation.signs 50 0x986080b960b990b680b660329041403132b043106098b286409343919041403193214021938021309286429343919031932182b032b09380213091b890b680b6b28692869132603282b032b09380213090b860b880b6b286928681b3603282b032b0b130) = box11663_6_gram84_run32 :=
  run_from_eq row11663Orientation.signs 32 18 0x986080b960b990b680b660329041403132b043106098b286409343919041403193214021938021309286429343919031932182b032b09380213091b890b680b6b28692869132603282b032b09380213090b860b880b6b286928681b3603282b032b0b130 box11663_6_gram84_run0_eq (box11663_6_gram84_run32_eq)

def box11663_6_gram84 : Tree 12 := .close 50 0x986080b960b990b680b660329041403132b043106098b286409343919041403193214021938021309286429343919031932182b032b09380213091b890b680b6b28692869132603282b032b09380213090b860b880b6b286928681b3603282b032b0b130
private theorem box11663_6_gram84_checked : box11663_6_gram84.checkToFrom row11663Orientation.signs (fun _ => false) box11663_6_gram83_left = true :=
  Tree.checkToFrom_close_eq box11663_6_gram84_run (by decide +kernel)

private def box11663_6_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_6_gram83_right.bind (run row11663Orientation.signs 32 0x42a5a2544293a483a2737263a3924392934292419321432132b0b26021409130632084b9609890b642a542934093a273726390414031a4909380b4304310609890b64093a0929041923140319380431060984093904140319321402193802130431072b342934391904140319321402132b09380213091b890b680b6b286928642939083a27360324391932182b072b032b093808130213091b8a0b890b860b890b680b6b2869286a0739132603282b032b08130213060b880b6b286928672b381b370b3603282b032b0b130))).map Grid.toRows)
private def box11663_6_gram85_run0 : Option (Grid 12) := box11663_6_gram85_run0Rows.map Grid.ofRows
private theorem box11663_6_gram85_run0_eq : (box11663_6_gram83_right.bind (run row11663Orientation.signs 32 0x42a5a2544293a483a2737263a3924392934292419321432132b0b26021409130632084b9609890b642a542934093a273726390414031a4909380b4304310609890b64093a0929041923140319380431060984093904140319321402193802130431072b342934391904140319321402132b09380213091b890b680b6b286928642939083a27360324391932182b072b032b093808130213091b8a0b890b860b890b680b6b2869286a0739132603282b032b08130213060b880b6b286928672b381b370b3603282b032b0b130)) = box11663_6_gram85_run0 := by decide +kernel

private def box11663_6_gram85_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_6_gram85_run0.bind (run row11663Orientation.signs 32 0x42a5a2544293a483a2737263a3924392934292419321432132b0b26021409130632084b9609890b642a542934093a273726390414031a4909380b4304310609890b64093a0929041923140319380431060984093904140319321402193802130431072b342934391904140319321402132b09380213091b890b680b6b286928642939083a273603243919321))).map Grid.toRows)
private def box11663_6_gram85_run32 : Option (Grid 12) := box11663_6_gram85_run32Rows.map Grid.ofRows
private theorem box11663_6_gram85_run32_eq : (box11663_6_gram85_run0.bind (run row11663Orientation.signs 32 0x42a5a2544293a483a2737263a3924392934292419321432132b0b26021409130632084b9609890b642a542934093a273726390414031a4909380b4304310609890b64093a0929041923140319380431060984093904140319321402193802130431072b342934391904140319321402132b09380213091b890b680b6b286928642939083a273603243919321)) = box11663_6_gram85_run32 := by decide +kernel

private def box11663_6_gram85_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_6_gram85_run32.bind (run row11663Orientation.signs 32 0x42a5a2544293a483a2737263a3924392934292419321432132b0b26021409130632084b9609890b642a542934093a273726390414031a4909380b4304310609890b64093a092904192314031))).map Grid.toRows)
private def box11663_6_gram85_run64 : Option (Grid 12) := box11663_6_gram85_run64Rows.map Grid.ofRows
private theorem box11663_6_gram85_run64_eq : (box11663_6_gram85_run32.bind (run row11663Orientation.signs 32 0x42a5a2544293a483a2737263a3924392934292419321432132b0b26021409130632084b9609890b642a542934093a273726390414031a4909380b4304310609890b64093a092904192314031)) = box11663_6_gram85_run64 := by decide +kernel

private def box11663_6_gram85_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_6_gram85_run64.bind (run row11663Orientation.signs 6 0x42a5a2544293a483a2737263))).map Grid.toRows)
private def box11663_6_gram85_run96 : Option (Grid 12) := box11663_6_gram85_run96Rows.map Grid.ofRows
private theorem box11663_6_gram85_run96_eq : (box11663_6_gram85_run64.bind (run row11663Orientation.signs 6 0x42a5a2544293a483a2737263)) = box11663_6_gram85_run96 := by decide +kernel

private theorem box11663_6_gram85_run : box11663_6_gram83_right.bind (run row11663Orientation.signs 102 0x42a5a2544293a483a2737263a3924392934292419321432132b0b26021409130632084b9609890b642a542934093a273726390414031a4909380b4304310609890b64093a0929041923140319380431060984093904140319321402193802130431072b342934391904140319321402132b09380213091b890b680b6b286928642939083a27360324391932182b072b032b093808130213091b8a0b890b860b890b680b6b2869286a0739132603282b032b08130213060b880b6b286928672b381b370b3603282b032b0b130) = box11663_6_gram85_run96 :=
  run_from_eq row11663Orientation.signs 32 70 0x42a5a2544293a483a2737263a3924392934292419321432132b0b26021409130632084b9609890b642a542934093a273726390414031a4909380b4304310609890b64093a0929041923140319380431060984093904140319321402193802130431072b342934391904140319321402132b09380213091b890b680b6b286928642939083a27360324391932182b072b032b093808130213091b8a0b890b860b890b680b6b2869286a0739132603282b032b08130213060b880b6b286928672b381b370b3603282b032b0b130 box11663_6_gram85_run0_eq (run_from_eq row11663Orientation.signs 32 38 0x42a5a2544293a483a2737263a3924392934292419321432132b0b26021409130632084b9609890b642a542934093a273726390414031a4909380b4304310609890b64093a0929041923140319380431060984093904140319321402193802130431072b342934391904140319321402132b09380213091b890b680b6b286928642939083a273603243919321 box11663_6_gram85_run32_eq (run_from_eq row11663Orientation.signs 32 6 0x42a5a2544293a483a2737263a3924392934292419321432132b0b26021409130632084b9609890b642a542934093a273726390414031a4909380b4304310609890b64093a092904192314031 box11663_6_gram85_run64_eq (box11663_6_gram85_run96_eq)))

def box11663_6_gram85 : Tree 12 := .close 102 0x42a5a2544293a483a2737263a3924392934292419321432132b0b26021409130632084b9609890b642a542934093a273726390414031a4909380b4304310609890b64093a0929041923140319380431060984093904140319321402193802130431072b342934391904140319321402132b09380213091b890b680b6b286928642939083a27360324391932182b072b032b093808130213091b8a0b890b860b890b680b6b2869286a0739132603282b032b08130213060b880b6b286928672b381b370b3603282b032b0b130
private theorem box11663_6_gram85_checked : box11663_6_gram85.checkToFrom row11663Orientation.signs (fun _ => false) box11663_6_gram83_right = true :=
  Tree.checkToFrom_close_eq box11663_6_gram85_run (by decide +kernel)

def box11663_6_gram83 : Tree 12 := .split 23 0xb28682b0b28682b0b28682b0b28682b0b28682b0b28682b0b28682b0b28682b0b28682b0b26096b8a3b893b860b8 0 11 (113252608343117) box11663_6_gram84 box11663_6_gram85
private theorem box11663_6_gram83_checked : box11663_6_gram83.checkToFrom row11663Orientation.signs (fun _ => false) box11663_6_gram81_right = true :=
  Tree.checkToFrom_split_eq box11663_6_gram83_run box11663_6_gram83_left_eq box11663_6_gram83_right_eq box11663_6_gram84_checked box11663_6_gram85_checked

def box11663_6_gram81 : Tree 12 := .split 4 0x82b670b3b263b130 8 11 (-89930292986378) box11663_6_gram82 box11663_6_gram83
private theorem box11663_6_gram81_checked : box11663_6_gram81.checkToFrom row11663Orientation.signs (fun _ => false) box11663_6_gram75_right = true :=
  Tree.checkToFrom_split_eq box11663_6_gram81_run box11663_6_gram81_left_eq box11663_6_gram81_right_eq box11663_6_gram82_checked box11663_6_gram83_checked

def box11663_6_gram75 : Tree 12 := .split 3 0x90b6603232b0 3 11 (89930292986377) box11663_6_gram76 box11663_6_gram81
private theorem box11663_6_gram75_checked : box11663_6_gram75.checkToFrom row11663Orientation.signs (fun _ => false) box11663_6_gram67_right = true :=
  Tree.checkToFrom_split_eq box11663_6_gram75_run box11663_6_gram75_left_eq box11663_6_gram75_right_eq box11663_6_gram76_checked box11663_6_gram81_checked

def box11663_6_gram67 : Tree 12 := .split 2 0x82b6b263 0 11 (94628343114332) box11663_6_gram68 box11663_6_gram75
private theorem box11663_6_gram67_checked : box11663_6_gram67.checkToFrom row11663Orientation.signs (fun _ => false) box11663_6_gram53_right = true :=
  Tree.checkToFrom_split_eq box11663_6_gram67_run box11663_6_gram67_left_eq box11663_6_gram67_right_eq box11663_6_gram68_checked box11663_6_gram75_checked

def box11663_6_gram53 : Tree 12 := .split 1 0x96b8 3 11 (66641564686244) box11663_6_gram54 box11663_6_gram67
private theorem box11663_6_gram53_checked : box11663_6_gram53.checkToFrom row11663Orientation.signs (fun _ => false) box11663_6_gram52_left = true :=
  Tree.checkToFrom_split_eq box11663_6_gram53_run box11663_6_gram53_left_eq box11663_6_gram53_right_eq box11663_6_gram54_checked box11663_6_gram67_checked

private def box11663_6_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_6_gram52_right.bind (run row11663Orientation.signs 12 0x96b893b8b89696b8b89696b8b89696b8b89696b8b89696b8))).map Grid.toRows)
private def box11663_6_gram86_run0 : Option (Grid 12) := box11663_6_gram86_run0Rows.map Grid.ofRows
private theorem box11663_6_gram86_run0_eq : (box11663_6_gram52_right.bind (run row11663Orientation.signs 12 0x96b893b8b89696b8b89696b8b89696b8b89696b8b89696b8)) = box11663_6_gram86_run0 := by decide +kernel

private theorem box11663_6_gram86_run : box11663_6_gram52_right.bind (run row11663Orientation.signs 12 0x96b893b8b89696b8b89696b8b89696b8b89696b8b89696b8) = box11663_6_gram86_run0 :=
  box11663_6_gram86_run0_eq

private def box11663_6_gram86_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_6_gram86_run0 0 0 3 11 (66641564686244) false).map Grid.toRows)
private def box11663_6_gram86_left : Option (Grid 12) := box11663_6_gram86_leftRows.map Grid.ofRows
private theorem box11663_6_gram86_left_eq : splitChild? row11663Orientation.signs box11663_6_gram86_run0 0 0 3 11 (66641564686244) false = box11663_6_gram86_left := by decide +kernel

private def box11663_6_gram86_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_6_gram86_run0 0 0 3 11 (66641564686244) true).map Grid.toRows)
private def box11663_6_gram86_right : Option (Grid 12) := box11663_6_gram86_rightRows.map Grid.ofRows
private theorem box11663_6_gram86_right_eq : splitChild? row11663Orientation.signs box11663_6_gram86_run0 0 0 3 11 (66641564686244) true = box11663_6_gram86_right := by decide +kernel

private def box11663_6_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_6_gram86_left.bind (run row11663Orientation.signs 32 0x9321213093b832b891b6b29682969286b194b38484b382b38493b483b2638263b1632163613243619231849061302130321064b996b893b8619890b6b89692868493b463916381632163b06360324361903160314031b13061302130321064b996b863986198819391638163216360324391603132b06130213093b860b863986198b89681939183b2638163603232b0613096b893b86398b896b2636032326096b893b860b8639893b6b8966032))).map Grid.toRows)
private def box11663_6_gram87_run0 : Option (Grid 12) := box11663_6_gram87_run0Rows.map Grid.ofRows
private theorem box11663_6_gram87_run0_eq : (box11663_6_gram86_left.bind (run row11663Orientation.signs 32 0x9321213093b832b891b6b29682969286b194b38484b382b38493b483b2638263b1632163613243619231849061302130321064b996b893b8619890b6b89692868493b463916381632163b06360324361903160314031b13061302130321064b996b863986198819391638163216360324391603132b06130213093b860b863986198b89681939183b2638163603232b0613096b893b86398b896b2636032326096b893b860b8639893b6b8966032)) = box11663_6_gram87_run0 := by decide +kernel

private def box11663_6_gram87_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_6_gram87_run0.bind (run row11663Orientation.signs 32 0x9321213093b832b891b6b29682969286b194b38484b382b38493b483b2638263b1632163613243619231849061302130321064b996b893b8619890b6b89692868493b463916381632163b06360324361903160314031b13061302130321064b996b8639861988193916381632163))).map Grid.toRows)
private def box11663_6_gram87_run32 : Option (Grid 12) := box11663_6_gram87_run32Rows.map Grid.ofRows
private theorem box11663_6_gram87_run32_eq : (box11663_6_gram87_run0.bind (run row11663Orientation.signs 32 0x9321213093b832b891b6b29682969286b194b38484b382b38493b483b2638263b1632163613243619231849061302130321064b996b893b8619890b6b89692868493b463916381632163b06360324361903160314031b13061302130321064b996b8639861988193916381632163)) = box11663_6_gram87_run32 := by decide +kernel

private def box11663_6_gram87_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_6_gram87_run32.bind (run row11663Orientation.signs 23 0x9321213093b832b891b6b29682969286b194b38484b382b38493b483b2638263b163216361324361923184906130))).map Grid.toRows)
private def box11663_6_gram87_run64 : Option (Grid 12) := box11663_6_gram87_run64Rows.map Grid.ofRows
private theorem box11663_6_gram87_run64_eq : (box11663_6_gram87_run32.bind (run row11663Orientation.signs 23 0x9321213093b832b891b6b29682969286b194b38484b382b38493b483b2638263b163216361324361923184906130)) = box11663_6_gram87_run64 := by decide +kernel

private theorem box11663_6_gram87_run : box11663_6_gram86_left.bind (run row11663Orientation.signs 87 0x9321213093b832b891b6b29682969286b194b38484b382b38493b483b2638263b1632163613243619231849061302130321064b996b893b8619890b6b89692868493b463916381632163b06360324361903160314031b13061302130321064b996b863986198819391638163216360324391603132b06130213093b860b863986198b89681939183b2638163603232b0613096b893b86398b896b2636032326096b893b860b8639893b6b8966032) = box11663_6_gram87_run64 :=
  run_from_eq row11663Orientation.signs 32 55 0x9321213093b832b891b6b29682969286b194b38484b382b38493b483b2638263b1632163613243619231849061302130321064b996b893b8619890b6b89692868493b463916381632163b06360324361903160314031b13061302130321064b996b863986198819391638163216360324391603132b06130213093b860b863986198b89681939183b2638163603232b0613096b893b86398b896b2636032326096b893b860b8639893b6b8966032 box11663_6_gram87_run0_eq (run_from_eq row11663Orientation.signs 32 23 0x9321213093b832b891b6b29682969286b194b38484b382b38493b483b2638263b1632163613243619231849061302130321064b996b893b8619890b6b89692868493b463916381632163b06360324361903160314031b13061302130321064b996b8639861988193916381632163 box11663_6_gram87_run32_eq (box11663_6_gram87_run64_eq))

def box11663_6_gram87 : Tree 12 := .close 87 0x9321213093b832b891b6b29682969286b194b38484b382b38493b483b2638263b1632163613243619231849061302130321064b996b893b8619890b6b89692868493b463916381632163b06360324361903160314031b13061302130321064b996b863986198819391638163216360324391603132b06130213093b860b863986198b89681939183b2638163603232b0613096b893b86398b896b2636032326096b893b860b8639893b6b8966032
private theorem box11663_6_gram87_checked : box11663_6_gram87.checkToFrom row11663Orientation.signs (fun _ => false) box11663_6_gram86_left = true :=
  Tree.checkToFrom_close_eq box11663_6_gram87_run (by decide +kernel)

private def box11663_6_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_6_gram86_right.bind (run row11663Orientation.signs 10 0x60b893b682b6b896b263603296b893b863b8b896))).map Grid.toRows)
private def box11663_6_gram88_run0 : Option (Grid 12) := box11663_6_gram88_run0Rows.map Grid.ofRows
private theorem box11663_6_gram88_run0_eq : (box11663_6_gram86_right.bind (run row11663Orientation.signs 10 0x60b893b682b6b896b263603296b893b863b8b896)) = box11663_6_gram88_run0 := by decide +kernel

private theorem box11663_6_gram88_run : box11663_6_gram86_right.bind (run row11663Orientation.signs 10 0x60b893b682b6b896b263603296b893b863b8b896) = box11663_6_gram88_run0 :=
  box11663_6_gram88_run0_eq

private def box11663_6_gram88_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_6_gram88_run0 0 0 0 11 (94628343114332) false).map Grid.toRows)
private def box11663_6_gram88_left : Option (Grid 12) := box11663_6_gram88_leftRows.map Grid.ofRows
private theorem box11663_6_gram88_left_eq : splitChild? row11663Orientation.signs box11663_6_gram88_run0 0 0 0 11 (94628343114332) false = box11663_6_gram88_left := by decide +kernel

private def box11663_6_gram88_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_6_gram88_run0 0 0 0 11 (94628343114332) true).map Grid.toRows)
private def box11663_6_gram88_right : Option (Grid 12) := box11663_6_gram88_rightRows.map Grid.ofRows
private theorem box11663_6_gram88_right_eq : splitChild? row11663Orientation.signs box11663_6_gram88_run0 0 0 0 11 (94628343114332) true = box11663_6_gram88_right := by decide +kernel

private def box11663_6_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_6_gram88_left.bind (run row11663Orientation.signs 28 0x93109031932191302130321093b89286216382b032b093806130213061b96198b286903182b032b0913090b890b6b28681b382b0b260b130))).map Grid.toRows)
private def box11663_6_gram89_run0 : Option (Grid 12) := box11663_6_gram89_run0Rows.map Grid.ofRows
private theorem box11663_6_gram89_run0_eq : (box11663_6_gram88_left.bind (run row11663Orientation.signs 28 0x93109031932191302130321093b89286216382b032b093806130213061b96198b286903182b032b0913090b890b6b28681b382b0b260b130)) = box11663_6_gram89_run0 := by decide +kernel

private theorem box11663_6_gram89_run : box11663_6_gram88_left.bind (run row11663Orientation.signs 28 0x93109031932191302130321093b89286216382b032b093806130213061b96198b286903182b032b0913090b890b6b28681b382b0b260b130) = box11663_6_gram89_run0 :=
  box11663_6_gram89_run0_eq

def box11663_6_gram89 : Tree 12 := .close 28 0x93109031932191302130321093b89286216382b032b093806130213061b96198b286903182b032b0913090b890b6b28681b382b0b260b130
private theorem box11663_6_gram89_checked : box11663_6_gram89.checkToFrom row11663Orientation.signs (fun _ => false) box11663_6_gram88_left = true :=
  Tree.checkToFrom_close_eq box11663_6_gram89_run (by decide +kernel)

private def box11663_6_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_6_gram88_right.bind (run row11663Orientation.signs 14 0xb28682b0b28682b0b28682b0b28682b0b28682b0b28682b0b26060b8))).map Grid.toRows)
private def box11663_6_gram90_run0 : Option (Grid 12) := box11663_6_gram90_run0Rows.map Grid.ofRows
private theorem box11663_6_gram90_run0_eq : (box11663_6_gram88_right.bind (run row11663Orientation.signs 14 0xb28682b0b28682b0b28682b0b28682b0b28682b0b28682b0b26060b8)) = box11663_6_gram90_run0 := by decide +kernel

private theorem box11663_6_gram90_run : box11663_6_gram88_right.bind (run row11663Orientation.signs 14 0xb28682b0b28682b0b28682b0b28682b0b28682b0b28682b0b26060b8) = box11663_6_gram90_run0 :=
  box11663_6_gram90_run0_eq

private def box11663_6_gram90_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_6_gram90_run0 0 0 3 11 (89930292986377) false).map Grid.toRows)
private def box11663_6_gram90_left : Option (Grid 12) := box11663_6_gram90_leftRows.map Grid.ofRows
private theorem box11663_6_gram90_left_eq : splitChild? row11663Orientation.signs box11663_6_gram90_run0 0 0 3 11 (89930292986377) false = box11663_6_gram90_left := by decide +kernel

private def box11663_6_gram90_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_6_gram90_run0 0 0 3 11 (89930292986377) true).map Grid.toRows)
private def box11663_6_gram90_right : Option (Grid 12) := box11663_6_gram90_rightRows.map Grid.ofRows
private theorem box11663_6_gram90_right_eq : splitChild? row11663Orientation.signs box11663_6_gram90_run0 0 0 3 11 (89930292986377) true = box11663_6_gram90_right := by decide +kernel

private def box11663_6_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_6_gram90_left.bind (run row11663Orientation.signs 9 0x92319130213093b890b6928682b3b26332b0))).map Grid.toRows)
private def box11663_6_gram91_run0 : Option (Grid 12) := box11663_6_gram91_run0Rows.map Grid.ofRows
private theorem box11663_6_gram91_run0_eq : (box11663_6_gram90_left.bind (run row11663Orientation.signs 9 0x92319130213093b890b6928682b3b26332b0)) = box11663_6_gram91_run0 := by decide +kernel

private theorem box11663_6_gram91_run : box11663_6_gram90_left.bind (run row11663Orientation.signs 9 0x92319130213093b890b6928682b3b26332b0) = box11663_6_gram91_run0 :=
  box11663_6_gram91_run0_eq

def box11663_6_gram91 : Tree 12 := .close 9 0x92319130213093b890b6928682b3b26332b0
private theorem box11663_6_gram91_checked : box11663_6_gram91.checkToFrom row11663Orientation.signs (fun _ => false) box11663_6_gram90_left = true :=
  Tree.checkToFrom_close_eq box11663_6_gram91_run (by decide +kernel)

private def box11663_6_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_6_gram90_right.bind (run row11663Orientation.signs 15 0x9231213092b6b2963296b263926392319130213093b863b890b6928632b0))).map Grid.toRows)
private def box11663_6_gram92_run0 : Option (Grid 12) := box11663_6_gram92_run0Rows.map Grid.ofRows
private theorem box11663_6_gram92_run0_eq : (box11663_6_gram90_right.bind (run row11663Orientation.signs 15 0x9231213092b6b2963296b263926392319130213093b863b890b6928632b0)) = box11663_6_gram92_run0 := by decide +kernel

private theorem box11663_6_gram92_run : box11663_6_gram90_right.bind (run row11663Orientation.signs 15 0x9231213092b6b2963296b263926392319130213093b863b890b6928632b0) = box11663_6_gram92_run0 :=
  box11663_6_gram92_run0_eq

def box11663_6_gram92 : Tree 12 := .close 15 0x9231213092b6b2963296b263926392319130213093b863b890b6928632b0
private theorem box11663_6_gram92_checked : box11663_6_gram92.checkToFrom row11663Orientation.signs (fun _ => false) box11663_6_gram90_right = true :=
  Tree.checkToFrom_close_eq box11663_6_gram92_run (by decide +kernel)

def box11663_6_gram90 : Tree 12 := .split 14 0xb28682b0b28682b0b28682b0b28682b0b28682b0b28682b0b26060b8 3 11 (89930292986377) box11663_6_gram91 box11663_6_gram92
private theorem box11663_6_gram90_checked : box11663_6_gram90.checkToFrom row11663Orientation.signs (fun _ => false) box11663_6_gram88_right = true :=
  Tree.checkToFrom_split_eq box11663_6_gram90_run box11663_6_gram90_left_eq box11663_6_gram90_right_eq box11663_6_gram91_checked box11663_6_gram92_checked

def box11663_6_gram88 : Tree 12 := .split 10 0x60b893b682b6b896b263603296b893b863b8b896 0 11 (94628343114332) box11663_6_gram89 box11663_6_gram90
private theorem box11663_6_gram88_checked : box11663_6_gram88.checkToFrom row11663Orientation.signs (fun _ => false) box11663_6_gram86_right = true :=
  Tree.checkToFrom_split_eq box11663_6_gram88_run box11663_6_gram88_left_eq box11663_6_gram88_right_eq box11663_6_gram89_checked box11663_6_gram90_checked

def box11663_6_gram86 : Tree 12 := .split 12 0x96b893b8b89696b8b89696b8b89696b8b89696b8b89696b8 3 11 (66641564686244) box11663_6_gram87 box11663_6_gram88
private theorem box11663_6_gram86_checked : box11663_6_gram86.checkToFrom row11663Orientation.signs (fun _ => false) box11663_6_gram52_right = true :=
  Tree.checkToFrom_split_eq box11663_6_gram86_run box11663_6_gram86_left_eq box11663_6_gram86_right_eq box11663_6_gram87_checked box11663_6_gram88_checked

def box11663_6_gram52 : Tree 12 := .split 0 0x0 8 11 (-66641564686245) box11663_6_gram53 box11663_6_gram86
theorem box11663_6_gram52_checked : box11663_6_gram52.checkToFrom row11663Orientation.signs (fun _ => false) box11663_6_gram51_left = true :=
  Tree.checkToFrom_split_eq box11663_6_gram52_run box11663_6_gram52_left_eq box11663_6_gram52_right_eq box11663_6_gram53_checked box11663_6_gram86_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
