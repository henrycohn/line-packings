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
private theorem box11663_8_gram51_run : box11663_8_gram50_left.bind (run row11663Orientation.signs 0 0x0) = box11663_8_gram50_left :=
  run_from_zero row11663Orientation.signs 0 box11663_8_gram50_left

private def box11663_8_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_8_gram50_left 0 0 8 11 (-68451477373796) false).map Grid.toRows)
private def box11663_8_gram51_left : Option (Grid 12) := box11663_8_gram51_leftRows.map Grid.ofRows
private theorem box11663_8_gram51_left_eq : splitChild? row11663Orientation.signs box11663_8_gram50_left 0 0 8 11 (-68451477373796) false = box11663_8_gram51_left := by decide +kernel

private def box11663_8_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_8_gram50_left 0 0 8 11 (-68451477373796) true).map Grid.toRows)
private def box11663_8_gram51_right : Option (Grid 12) := box11663_8_gram51_rightRows.map Grid.ofRows
private theorem box11663_8_gram51_right_eq : splitChild? row11663Orientation.signs box11663_8_gram50_left 0 0 8 11 (-68451477373796) true = box11663_8_gram51_right := by decide +kernel

private def box11663_8_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_8_gram51_left.bind (run row11663Orientation.signs 1 0x96b8))).map Grid.toRows)
private def box11663_8_gram52_run0 : Option (Grid 12) := box11663_8_gram52_run0Rows.map Grid.ofRows
private theorem box11663_8_gram52_run0_eq : (box11663_8_gram51_left.bind (run row11663Orientation.signs 1 0x96b8)) = box11663_8_gram52_run0 := by decide +kernel

private theorem box11663_8_gram52_run : box11663_8_gram51_left.bind (run row11663Orientation.signs 1 0x96b8) = box11663_8_gram52_run0 :=
  box11663_8_gram52_run0_eq

private def box11663_8_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_8_gram52_run0 0 0 0 11 (97628811738635) false).map Grid.toRows)
private def box11663_8_gram52_left : Option (Grid 12) := box11663_8_gram52_leftRows.map Grid.ofRows
private theorem box11663_8_gram52_left_eq : splitChild? row11663Orientation.signs box11663_8_gram52_run0 0 0 0 11 (97628811738635) false = box11663_8_gram52_left := by decide +kernel

private def box11663_8_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_8_gram52_run0 0 0 0 11 (97628811738635) true).map Grid.toRows)
private def box11663_8_gram52_right : Option (Grid 12) := box11663_8_gram52_rightRows.map Grid.ofRows
private theorem box11663_8_gram52_right_eq : splitChild? row11663Orientation.signs box11663_8_gram52_run0 0 0 0 11 (97628811738635) true = box11663_8_gram52_right := by decide +kernel

private def box11663_8_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_8_gram52_left.bind (run row11663Orientation.signs 1 0x90b6))).map Grid.toRows)
private def box11663_8_gram53_run0 : Option (Grid 12) := box11663_8_gram53_run0Rows.map Grid.ofRows
private theorem box11663_8_gram53_run0_eq : (box11663_8_gram52_left.bind (run row11663Orientation.signs 1 0x90b6)) = box11663_8_gram53_run0 := by decide +kernel

private theorem box11663_8_gram53_run : box11663_8_gram52_left.bind (run row11663Orientation.signs 1 0x90b6) = box11663_8_gram53_run0 :=
  box11663_8_gram53_run0_eq

private def box11663_8_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_8_gram53_run0 0 0 3 11 (45341255885944) false).map Grid.toRows)
private def box11663_8_gram53_left : Option (Grid 12) := box11663_8_gram53_leftRows.map Grid.ofRows
private theorem box11663_8_gram53_left_eq : splitChild? row11663Orientation.signs box11663_8_gram53_run0 0 0 3 11 (45341255885944) false = box11663_8_gram53_left := by decide +kernel

private def box11663_8_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_8_gram53_run0 0 0 3 11 (45341255885944) true).map Grid.toRows)
private def box11663_8_gram53_right : Option (Grid 12) := box11663_8_gram53_rightRows.map Grid.ofRows
private theorem box11663_8_gram53_right_eq : splitChild? row11663Orientation.signs box11663_8_gram53_run0 0 0 3 11 (45341255885944) true = box11663_8_gram53_right := by decide +kernel

private def box11663_8_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_8_gram53_left.bind (run row11663Orientation.signs 15 0x60322130b26332b0b26332b0b26332b093b682b660b3b26332b0b230b130))).map Grid.toRows)
private def box11663_8_gram54_run0 : Option (Grid 12) := box11663_8_gram54_run0Rows.map Grid.ofRows
private theorem box11663_8_gram54_run0_eq : (box11663_8_gram53_left.bind (run row11663Orientation.signs 15 0x60322130b26332b0b26332b0b26332b093b682b660b3b26332b0b230b130)) = box11663_8_gram54_run0 := by decide +kernel

private theorem box11663_8_gram54_run : box11663_8_gram53_left.bind (run row11663Orientation.signs 15 0x60322130b26332b0b26332b0b26332b093b682b660b3b26332b0b230b130) = box11663_8_gram54_run0 :=
  box11663_8_gram54_run0_eq

private def box11663_8_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_8_gram54_run0 0 0 8 11 (-91561698861648) false).map Grid.toRows)
private def box11663_8_gram54_left : Option (Grid 12) := box11663_8_gram54_leftRows.map Grid.ofRows
private theorem box11663_8_gram54_left_eq : splitChild? row11663Orientation.signs box11663_8_gram54_run0 0 0 8 11 (-91561698861648) false = box11663_8_gram54_left := by decide +kernel

private def box11663_8_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_8_gram54_run0 0 0 8 11 (-91561698861648) true).map Grid.toRows)
private def box11663_8_gram54_right : Option (Grid 12) := box11663_8_gram54_rightRows.map Grid.ofRows
private theorem box11663_8_gram54_right_eq : splitChild? row11663Orientation.signs box11663_8_gram54_run0 0 0 8 11 (-91561698861648) true = box11663_8_gram54_right := by decide +kernel

private def box11663_8_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_8_gram54_left.bind (run row11663Orientation.signs 11 0x61b9b1986198918361328130613096b893b880b681b3))).map Grid.toRows)
private def box11663_8_gram55_run0 : Option (Grid 12) := box11663_8_gram55_run0Rows.map Grid.ofRows
private theorem box11663_8_gram55_run0_eq : (box11663_8_gram54_left.bind (run row11663Orientation.signs 11 0x61b9b1986198918361328130613096b893b880b681b3)) = box11663_8_gram55_run0 := by decide +kernel

private theorem box11663_8_gram55_run : box11663_8_gram54_left.bind (run row11663Orientation.signs 11 0x61b9b1986198918361328130613096b893b880b681b3) = box11663_8_gram55_run0 :=
  box11663_8_gram55_run0_eq

def box11663_8_gram55 : Tree 12 := .close 11 0x61b9b1986198918361328130613096b893b880b681b3
private theorem box11663_8_gram55_checked : box11663_8_gram55.checkToFrom row11663Orientation.signs (fun _ => false) box11663_8_gram54_left = true :=
  Tree.checkToFrom_close_eq box11663_8_gram55_run (by decide +kernel)

private def box11663_8_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_8_gram54_right.bind (run row11663Orientation.signs 19 0xb192b13291329231932132b0213021b9b286928682b39183b13232b096b893b8b28682b381b3))).map Grid.toRows)
private def box11663_8_gram56_run0 : Option (Grid 12) := box11663_8_gram56_run0Rows.map Grid.ofRows
private theorem box11663_8_gram56_run0_eq : (box11663_8_gram54_right.bind (run row11663Orientation.signs 19 0xb192b13291329231932132b0213021b9b286928682b39183b13232b096b893b8b28682b381b3)) = box11663_8_gram56_run0 := by decide +kernel

private theorem box11663_8_gram56_run : box11663_8_gram54_right.bind (run row11663Orientation.signs 19 0xb192b13291329231932132b0213021b9b286928682b39183b13232b096b893b8b28682b381b3) = box11663_8_gram56_run0 :=
  box11663_8_gram56_run0_eq

def box11663_8_gram56 : Tree 12 := .close 19 0xb192b13291329231932132b0213021b9b286928682b39183b13232b096b893b8b28682b381b3
private theorem box11663_8_gram56_checked : box11663_8_gram56.checkToFrom row11663Orientation.signs (fun _ => false) box11663_8_gram54_right = true :=
  Tree.checkToFrom_close_eq box11663_8_gram56_run (by decide +kernel)

def box11663_8_gram54 : Tree 12 := .split 15 0x60322130b26332b0b26332b0b26332b093b682b660b3b26332b0b230b130 8 11 (-91561698861648) box11663_8_gram55 box11663_8_gram56
private theorem box11663_8_gram54_checked : box11663_8_gram54.checkToFrom row11663Orientation.signs (fun _ => false) box11663_8_gram53_left = true :=
  Tree.checkToFrom_split_eq box11663_8_gram54_run box11663_8_gram54_left_eq box11663_8_gram54_right_eq box11663_8_gram55_checked box11663_8_gram56_checked

private def box11663_8_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_8_gram53_right.bind (run row11663Orientation.signs 14 0xb263603232b0b26332b0b26332b0b26332b082b681b3b26332b0b130))).map Grid.toRows)
private def box11663_8_gram57_run0 : Option (Grid 12) := box11663_8_gram57_run0Rows.map Grid.ofRows
private theorem box11663_8_gram57_run0_eq : (box11663_8_gram53_right.bind (run row11663Orientation.signs 14 0xb263603232b0b26332b0b26332b0b26332b082b681b3b26332b0b130)) = box11663_8_gram57_run0 := by decide +kernel

private theorem box11663_8_gram57_run : box11663_8_gram53_right.bind (run row11663Orientation.signs 14 0xb263603232b0b26332b0b26332b0b26332b082b681b3b26332b0b130) = box11663_8_gram57_run0 :=
  box11663_8_gram57_run0_eq

private def box11663_8_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_8_gram57_run0 0 0 8 11 (-91561698861648) false).map Grid.toRows)
private def box11663_8_gram57_left : Option (Grid 12) := box11663_8_gram57_leftRows.map Grid.ofRows
private theorem box11663_8_gram57_left_eq : splitChild? row11663Orientation.signs box11663_8_gram57_run0 0 0 8 11 (-91561698861648) false = box11663_8_gram57_left := by decide +kernel

private def box11663_8_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_8_gram57_run0 0 0 8 11 (-91561698861648) true).map Grid.toRows)
private def box11663_8_gram57_right : Option (Grid 12) := box11663_8_gram57_rightRows.map Grid.ofRows
private theorem box11663_8_gram57_right_eq : splitChild? row11663Orientation.signs box11663_8_gram57_run0 0 0 8 11 (-91561698861648) true = box11663_8_gram57_right := by decide +kernel

private def box11663_8_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_8_gram57_left.bind (run row11663Orientation.signs 16 0xb19881b991b661322130619832b091b0613096b863b890b880b6b28681b382b0))).map Grid.toRows)
private def box11663_8_gram58_run0 : Option (Grid 12) := box11663_8_gram58_run0Rows.map Grid.ofRows
private theorem box11663_8_gram58_run0_eq : (box11663_8_gram57_left.bind (run row11663Orientation.signs 16 0xb19881b991b661322130619832b091b0613096b863b890b880b6b28681b382b0)) = box11663_8_gram58_run0 := by decide +kernel

private theorem box11663_8_gram58_run : box11663_8_gram57_left.bind (run row11663Orientation.signs 16 0xb19881b991b661322130619832b091b0613096b863b890b880b6b28681b382b0) = box11663_8_gram58_run0 :=
  box11663_8_gram58_run0_eq

def box11663_8_gram58 : Tree 12 := .close 16 0xb19881b991b661322130619832b091b0613096b863b890b880b6b28681b382b0
private theorem box11663_8_gram58_checked : box11663_8_gram58.checkToFrom row11663Orientation.signs (fun _ => false) box11663_8_gram57_left = true :=
  Tree.checkToFrom_close_eq box11663_8_gram58_run (by decide +kernel)

private def box11663_8_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_8_gram57_right.bind (run row11663Orientation.signs 29 0x6391932163212130321061b921b96198928682b3b26391326132923132b021306398928682b39183b26332b093b893b6b263613096b863b832b0))).map Grid.toRows)
private def box11663_8_gram59_run0 : Option (Grid 12) := box11663_8_gram59_run0Rows.map Grid.ofRows
private theorem box11663_8_gram59_run0_eq : (box11663_8_gram57_right.bind (run row11663Orientation.signs 29 0x6391932163212130321061b921b96198928682b3b26391326132923132b021306398928682b39183b26332b093b893b6b263613096b863b832b0)) = box11663_8_gram59_run0 := by decide +kernel

private theorem box11663_8_gram59_run : box11663_8_gram57_right.bind (run row11663Orientation.signs 29 0x6391932163212130321061b921b96198928682b3b26391326132923132b021306398928682b39183b26332b093b893b6b263613096b863b832b0) = box11663_8_gram59_run0 :=
  box11663_8_gram59_run0_eq

def box11663_8_gram59 : Tree 12 := .close 29 0x6391932163212130321061b921b96198928682b3b26391326132923132b021306398928682b39183b26332b093b893b6b263613096b863b832b0
private theorem box11663_8_gram59_checked : box11663_8_gram59.checkToFrom row11663Orientation.signs (fun _ => false) box11663_8_gram57_right = true :=
  Tree.checkToFrom_close_eq box11663_8_gram59_run (by decide +kernel)

def box11663_8_gram57 : Tree 12 := .split 14 0xb263603232b0b26332b0b26332b0b26332b082b681b3b26332b0b130 8 11 (-91561698861648) box11663_8_gram58 box11663_8_gram59
private theorem box11663_8_gram57_checked : box11663_8_gram57.checkToFrom row11663Orientation.signs (fun _ => false) box11663_8_gram53_right = true :=
  Tree.checkToFrom_split_eq box11663_8_gram57_run box11663_8_gram57_left_eq box11663_8_gram57_right_eq box11663_8_gram58_checked box11663_8_gram59_checked

def box11663_8_gram53 : Tree 12 := .split 1 0x90b6 3 11 (45341255885944) box11663_8_gram54 box11663_8_gram57
private theorem box11663_8_gram53_checked : box11663_8_gram53.checkToFrom row11663Orientation.signs (fun _ => false) box11663_8_gram52_left = true :=
  Tree.checkToFrom_split_eq box11663_8_gram53_run box11663_8_gram53_left_eq box11663_8_gram53_right_eq box11663_8_gram54_checked box11663_8_gram57_checked

private def box11663_8_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_8_gram52_right.bind (run row11663Orientation.signs 6 0x32b0b26332b0b26332b0b230))).map Grid.toRows)
private def box11663_8_gram60_run0 : Option (Grid 12) := box11663_8_gram60_run0Rows.map Grid.ofRows
private theorem box11663_8_gram60_run0_eq : (box11663_8_gram52_right.bind (run row11663Orientation.signs 6 0x32b0b26332b0b26332b0b230)) = box11663_8_gram60_run0 := by decide +kernel

private theorem box11663_8_gram60_run : box11663_8_gram52_right.bind (run row11663Orientation.signs 6 0x32b0b26332b0b26332b0b230) = box11663_8_gram60_run0 :=
  box11663_8_gram60_run0_eq

private def box11663_8_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_8_gram60_run0 0 0 3 11 (45341255885944) false).map Grid.toRows)
private def box11663_8_gram60_left : Option (Grid 12) := box11663_8_gram60_leftRows.map Grid.ofRows
private theorem box11663_8_gram60_left_eq : splitChild? row11663Orientation.signs box11663_8_gram60_run0 0 0 3 11 (45341255885944) false = box11663_8_gram60_left := by decide +kernel

private def box11663_8_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_8_gram60_run0 0 0 3 11 (45341255885944) true).map Grid.toRows)
private def box11663_8_gram60_right : Option (Grid 12) := box11663_8_gram60_rightRows.map Grid.ofRows
private theorem box11663_8_gram60_right_eq : splitChild? row11663Orientation.signs box11663_8_gram60_run0 0 0 3 11 (45341255885944) true = box11663_8_gram60_right := by decide +kernel

private def box11663_8_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_8_gram60_left.bind (run row11663Orientation.signs 7 0x312032b621b3b26332b0b230b130))).map Grid.toRows)
private def box11663_8_gram61_run0 : Option (Grid 12) := box11663_8_gram61_run0Rows.map Grid.ofRows
private theorem box11663_8_gram61_run0_eq : (box11663_8_gram60_left.bind (run row11663Orientation.signs 7 0x312032b621b3b26332b0b230b130)) = box11663_8_gram61_run0 := by decide +kernel

private theorem box11663_8_gram61_run : box11663_8_gram60_left.bind (run row11663Orientation.signs 7 0x312032b621b3b26332b0b230b130) = box11663_8_gram61_run0 :=
  box11663_8_gram61_run0_eq

def box11663_8_gram61 : Tree 12 := .close 7 0x312032b621b3b26332b0b230b130
private theorem box11663_8_gram61_checked : box11663_8_gram61.checkToFrom row11663Orientation.signs (fun _ => false) box11663_8_gram60_left = true :=
  Tree.checkToFrom_close_eq box11663_8_gram61_run (by decide +kernel)

private def box11663_8_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_8_gram60_right.bind (run row11663Orientation.signs 13 0x213082b690b672b032b0b23093b670b360b3b263603232b0b130))).map Grid.toRows)
private def box11663_8_gram62_run0 : Option (Grid 12) := box11663_8_gram62_run0Rows.map Grid.ofRows
private theorem box11663_8_gram62_run0_eq : (box11663_8_gram60_right.bind (run row11663Orientation.signs 13 0x213082b690b672b032b0b23093b670b360b3b263603232b0b130)) = box11663_8_gram62_run0 := by decide +kernel

private theorem box11663_8_gram62_run : box11663_8_gram60_right.bind (run row11663Orientation.signs 13 0x213082b690b672b032b0b23093b670b360b3b263603232b0b130) = box11663_8_gram62_run0 :=
  box11663_8_gram62_run0_eq

private def box11663_8_gram62_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_8_gram62_run0 0 0 8 11 (-91561698861648) false).map Grid.toRows)
private def box11663_8_gram62_left : Option (Grid 12) := box11663_8_gram62_leftRows.map Grid.ofRows
private theorem box11663_8_gram62_left_eq : splitChild? row11663Orientation.signs box11663_8_gram62_run0 0 0 8 11 (-91561698861648) false = box11663_8_gram62_left := by decide +kernel

private def box11663_8_gram62_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_8_gram62_run0 0 0 8 11 (-91561698861648) true).map Grid.toRows)
private def box11663_8_gram62_right : Option (Grid 12) := box11663_8_gram62_rightRows.map Grid.ofRows
private theorem box11663_8_gram62_right_eq : splitChild? row11663Orientation.signs box11663_8_gram62_run0 0 0 8 11 (-91561698861648) true = box11663_8_gram62_right := by decide +kernel

private def box11663_8_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_8_gram62_left.bind (run row11663Orientation.signs 20 0x61b991b8b19861989183b1328132613232b09380b280613096b893b863b890b882b680b682b381b3))).map Grid.toRows)
private def box11663_8_gram63_run0 : Option (Grid 12) := box11663_8_gram63_run0Rows.map Grid.ofRows
private theorem box11663_8_gram63_run0_eq : (box11663_8_gram62_left.bind (run row11663Orientation.signs 20 0x61b991b8b19861989183b1328132613232b09380b280613096b893b863b890b882b680b682b381b3)) = box11663_8_gram63_run0 := by decide +kernel

private theorem box11663_8_gram63_run : box11663_8_gram62_left.bind (run row11663Orientation.signs 20 0x61b991b8b19861989183b1328132613232b09380b280613096b893b863b890b882b680b682b381b3) = box11663_8_gram63_run0 :=
  box11663_8_gram63_run0_eq

def box11663_8_gram63 : Tree 12 := .close 20 0x61b991b8b19861989183b1328132613232b09380b280613096b893b863b890b882b680b682b381b3
private theorem box11663_8_gram63_checked : box11663_8_gram63.checkToFrom row11663Orientation.signs (fun _ => false) box11663_8_gram62_left = true :=
  Tree.checkToFrom_close_eq box11663_8_gram63_run (by decide +kernel)

private def box11663_8_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_8_gram62_right.bind (run row11663Orientation.signs 23 0x938292319321213093b893b6928682b3218391b281b29172973232b096b892b8b286928682b372b381b3b28382b0))).map Grid.toRows)
private def box11663_8_gram64_run0 : Option (Grid 12) := box11663_8_gram64_run0Rows.map Grid.ofRows
private theorem box11663_8_gram64_run0_eq : (box11663_8_gram62_right.bind (run row11663Orientation.signs 23 0x938292319321213093b893b6928682b3218391b281b29172973232b096b892b8b286928682b372b381b3b28382b0)) = box11663_8_gram64_run0 := by decide +kernel

private theorem box11663_8_gram64_run : box11663_8_gram62_right.bind (run row11663Orientation.signs 23 0x938292319321213093b893b6928682b3218391b281b29172973232b096b892b8b286928682b372b381b3b28382b0) = box11663_8_gram64_run0 :=
  box11663_8_gram64_run0_eq

def box11663_8_gram64 : Tree 12 := .close 23 0x938292319321213093b893b6928682b3218391b281b29172973232b096b892b8b286928682b372b381b3b28382b0
private theorem box11663_8_gram64_checked : box11663_8_gram64.checkToFrom row11663Orientation.signs (fun _ => false) box11663_8_gram62_right = true :=
  Tree.checkToFrom_close_eq box11663_8_gram64_run (by decide +kernel)

def box11663_8_gram62 : Tree 12 := .split 13 0x213082b690b672b032b0b23093b670b360b3b263603232b0b130 8 11 (-91561698861648) box11663_8_gram63 box11663_8_gram64
private theorem box11663_8_gram62_checked : box11663_8_gram62.checkToFrom row11663Orientation.signs (fun _ => false) box11663_8_gram60_right = true :=
  Tree.checkToFrom_split_eq box11663_8_gram62_run box11663_8_gram62_left_eq box11663_8_gram62_right_eq box11663_8_gram63_checked box11663_8_gram64_checked

def box11663_8_gram60 : Tree 12 := .split 6 0x32b0b26332b0b26332b0b230 3 11 (45341255885944) box11663_8_gram61 box11663_8_gram62
private theorem box11663_8_gram60_checked : box11663_8_gram60.checkToFrom row11663Orientation.signs (fun _ => false) box11663_8_gram52_right = true :=
  Tree.checkToFrom_split_eq box11663_8_gram60_run box11663_8_gram60_left_eq box11663_8_gram60_right_eq box11663_8_gram61_checked box11663_8_gram62_checked

def box11663_8_gram52 : Tree 12 := .split 1 0x96b8 0 11 (97628811738635) box11663_8_gram53 box11663_8_gram60
private theorem box11663_8_gram52_checked : box11663_8_gram52.checkToFrom row11663Orientation.signs (fun _ => false) box11663_8_gram51_left = true :=
  Tree.checkToFrom_split_eq box11663_8_gram52_run box11663_8_gram52_left_eq box11663_8_gram52_right_eq box11663_8_gram53_checked box11663_8_gram60_checked

private def box11663_8_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_8_gram51_right.bind (run row11663Orientation.signs 32 0x9321213093b832b891b6b896b29682969286b194b38484b361324361923161302130321064b996b893b86398619882b6b896928684938193b463b263b163916381632163b1326132603243612130321064b996b893b863986198b8968193b463816321634361603132b06130213064b996b893b860b86398b1986198b8968193b26381636032439132b0613096b893b860b86398b8969183b2638163603232b0613096b893b860b86398b896b263603232b096b893b86398b896b263326096b893b860b86398b8966032326096b893b893b6b89696b8))).map Grid.toRows)
private def box11663_8_gram65_run0 : Option (Grid 12) := box11663_8_gram65_run0Rows.map Grid.ofRows
private theorem box11663_8_gram65_run0_eq : (box11663_8_gram51_right.bind (run row11663Orientation.signs 32 0x9321213093b832b891b6b896b29682969286b194b38484b361324361923161302130321064b996b893b86398619882b6b896928684938193b463b263b163916381632163b1326132603243612130321064b996b893b863986198b8968193b463816321634361603132b06130213064b996b893b860b86398b1986198b8968193b26381636032439132b0613096b893b860b86398b8969183b2638163603232b0613096b893b860b86398b896b263603232b096b893b86398b896b263326096b893b860b86398b8966032326096b893b893b6b89696b8)) = box11663_8_gram65_run0 := by decide +kernel

private def box11663_8_gram65_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_8_gram65_run0.bind (run row11663Orientation.signs 32 0x9321213093b832b891b6b896b29682969286b194b38484b361324361923161302130321064b996b893b86398619882b6b896928684938193b463b263b163916381632163b1326132603243612130321064b996b893b863986198b8968193b463816321634361603132b06130213064b996b893b860b86398b1986198b8968193b26381636032439132b0613096b893b860b86398b896))).map Grid.toRows)
private def box11663_8_gram65_run32 : Option (Grid 12) := box11663_8_gram65_run32Rows.map Grid.ofRows
private theorem box11663_8_gram65_run32_eq : (box11663_8_gram65_run0.bind (run row11663Orientation.signs 32 0x9321213093b832b891b6b896b29682969286b194b38484b361324361923161302130321064b996b893b86398619882b6b896928684938193b463b263b163916381632163b1326132603243612130321064b996b893b863986198b8968193b463816321634361603132b06130213064b996b893b860b86398b1986198b8968193b26381636032439132b0613096b893b860b86398b896)) = box11663_8_gram65_run32 := by decide +kernel

private def box11663_8_gram65_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_8_gram65_run32.bind (run row11663Orientation.signs 32 0x9321213093b832b891b6b896b29682969286b194b38484b361324361923161302130321064b996b893b86398619882b6b896928684938193b463b263b163916381632163b1326132603243612130321064b996b893b8))).map Grid.toRows)
private def box11663_8_gram65_run64 : Option (Grid 12) := box11663_8_gram65_run64Rows.map Grid.ofRows
private theorem box11663_8_gram65_run64_eq : (box11663_8_gram65_run32.bind (run row11663Orientation.signs 32 0x9321213093b832b891b6b896b29682969286b194b38484b361324361923161302130321064b996b893b86398619882b6b896928684938193b463b263b163916381632163b1326132603243612130321064b996b893b8)) = box11663_8_gram65_run64 := by decide +kernel

private def box11663_8_gram65_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_8_gram65_run64.bind (run row11663Orientation.signs 11 0x9321213093b832b891b6b896b29682969286b194b384))).map Grid.toRows)
private def box11663_8_gram65_run96 : Option (Grid 12) := box11663_8_gram65_run96Rows.map Grid.ofRows
private theorem box11663_8_gram65_run96_eq : (box11663_8_gram65_run64.bind (run row11663Orientation.signs 11 0x9321213093b832b891b6b896b29682969286b194b384)) = box11663_8_gram65_run96 := by decide +kernel

private theorem box11663_8_gram65_run : box11663_8_gram51_right.bind (run row11663Orientation.signs 107 0x9321213093b832b891b6b896b29682969286b194b38484b361324361923161302130321064b996b893b86398619882b6b896928684938193b463b263b163916381632163b1326132603243612130321064b996b893b863986198b8968193b463816321634361603132b06130213064b996b893b860b86398b1986198b8968193b26381636032439132b0613096b893b860b86398b8969183b2638163603232b0613096b893b860b86398b896b263603232b096b893b86398b896b263326096b893b860b86398b8966032326096b893b893b6b89696b8) = box11663_8_gram65_run96 :=
  run_from_eq row11663Orientation.signs 32 75 0x9321213093b832b891b6b896b29682969286b194b38484b361324361923161302130321064b996b893b86398619882b6b896928684938193b463b263b163916381632163b1326132603243612130321064b996b893b863986198b8968193b463816321634361603132b06130213064b996b893b860b86398b1986198b8968193b26381636032439132b0613096b893b860b86398b8969183b2638163603232b0613096b893b860b86398b896b263603232b096b893b86398b896b263326096b893b860b86398b8966032326096b893b893b6b89696b8 box11663_8_gram65_run0_eq (run_from_eq row11663Orientation.signs 32 43 0x9321213093b832b891b6b896b29682969286b194b38484b361324361923161302130321064b996b893b86398619882b6b896928684938193b463b263b163916381632163b1326132603243612130321064b996b893b863986198b8968193b463816321634361603132b06130213064b996b893b860b86398b1986198b8968193b26381636032439132b0613096b893b860b86398b896 box11663_8_gram65_run32_eq (run_from_eq row11663Orientation.signs 32 11 0x9321213093b832b891b6b896b29682969286b194b38484b361324361923161302130321064b996b893b86398619882b6b896928684938193b463b263b163916381632163b1326132603243612130321064b996b893b8 box11663_8_gram65_run64_eq (box11663_8_gram65_run96_eq)))

def box11663_8_gram65 : Tree 12 := .close 107 0x9321213093b832b891b6b896b29682969286b194b38484b361324361923161302130321064b996b893b86398619882b6b896928684938193b463b263b163916381632163b1326132603243612130321064b996b893b863986198b8968193b463816321634361603132b06130213064b996b893b860b86398b1986198b8968193b26381636032439132b0613096b893b860b86398b8969183b2638163603232b0613096b893b860b86398b896b263603232b096b893b86398b896b263326096b893b860b86398b8966032326096b893b893b6b89696b8
private theorem box11663_8_gram65_checked : box11663_8_gram65.checkToFrom row11663Orientation.signs (fun _ => false) box11663_8_gram51_right = true :=
  Tree.checkToFrom_close_eq box11663_8_gram65_run (by decide +kernel)

def box11663_8_gram51 : Tree 12 := .split 0 0x0 8 11 (-68451477373796) box11663_8_gram52 box11663_8_gram65
theorem box11663_8_gram51_checked : box11663_8_gram51.checkToFrom row11663Orientation.signs (fun _ => false) box11663_8_gram50_left = true :=
  Tree.checkToFrom_split_eq box11663_8_gram51_run box11663_8_gram51_left_eq box11663_8_gram51_right_eq box11663_8_gram52_checked box11663_8_gram65_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
