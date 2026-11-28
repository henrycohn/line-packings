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
private theorem box11663_9_gram49_run : box11663_9_gram48_left.bind (run row11663Orientation.signs 0 0x0) = box11663_9_gram48_left :=
  run_from_zero row11663Orientation.signs 0 box11663_9_gram48_left

private def box11663_9_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_9_gram48_left 0 0 8 11 (-69094882116934) false).map Grid.toRows)
private def box11663_9_gram49_left : Option (Grid 12) := box11663_9_gram49_leftRows.map Grid.ofRows
private theorem box11663_9_gram49_left_eq : splitChild? row11663Orientation.signs box11663_9_gram48_left 0 0 8 11 (-69094882116934) false = box11663_9_gram49_left := by decide +kernel

private def box11663_9_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_9_gram48_left 0 0 8 11 (-69094882116934) true).map Grid.toRows)
private def box11663_9_gram49_right : Option (Grid 12) := box11663_9_gram49_rightRows.map Grid.ofRows
private theorem box11663_9_gram49_right_eq : splitChild? row11663Orientation.signs box11663_9_gram48_left 0 0 8 11 (-69094882116934) true = box11663_9_gram49_right := by decide +kernel

private def box11663_9_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_9_gram49_left.bind (run row11663Orientation.signs 1 0x96b8))).map Grid.toRows)
private def box11663_9_gram50_run0 : Option (Grid 12) := box11663_9_gram50_run0Rows.map Grid.ofRows
private theorem box11663_9_gram50_run0_eq : (box11663_9_gram49_left.bind (run row11663Orientation.signs 1 0x96b8)) = box11663_9_gram50_run0 := by decide +kernel

private theorem box11663_9_gram50_run : box11663_9_gram49_left.bind (run row11663Orientation.signs 1 0x96b8) = box11663_9_gram50_run0 :=
  box11663_9_gram50_run0_eq

private def box11663_9_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_9_gram50_run0 0 0 0 11 (99162175445331) false).map Grid.toRows)
private def box11663_9_gram50_left : Option (Grid 12) := box11663_9_gram50_leftRows.map Grid.ofRows
private theorem box11663_9_gram50_left_eq : splitChild? row11663Orientation.signs box11663_9_gram50_run0 0 0 0 11 (99162175445331) false = box11663_9_gram50_left := by decide +kernel

private def box11663_9_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_9_gram50_run0 0 0 0 11 (99162175445331) true).map Grid.toRows)
private def box11663_9_gram50_right : Option (Grid 12) := box11663_9_gram50_rightRows.map Grid.ofRows
private theorem box11663_9_gram50_right_eq : splitChild? row11663Orientation.signs box11663_9_gram50_run0 0 0 0 11 (99162175445331) true = box11663_9_gram50_right := by decide +kernel

private def box11663_9_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_9_gram50_left.bind (run row11663Orientation.signs 1 0x90b6))).map Grid.toRows)
private def box11663_9_gram51_run0 : Option (Grid 12) := box11663_9_gram51_run0Rows.map Grid.ofRows
private theorem box11663_9_gram51_run0_eq : (box11663_9_gram50_left.bind (run row11663Orientation.signs 1 0x90b6)) = box11663_9_gram51_run0 := by decide +kernel

private theorem box11663_9_gram51_run : box11663_9_gram50_left.bind (run row11663Orientation.signs 1 0x90b6) = box11663_9_gram51_run0 :=
  box11663_9_gram51_run0_eq

private def box11663_9_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_9_gram51_run0 0 0 3 11 (46338011280154) false).map Grid.toRows)
private def box11663_9_gram51_left : Option (Grid 12) := box11663_9_gram51_leftRows.map Grid.ofRows
private theorem box11663_9_gram51_left_eq : splitChild? row11663Orientation.signs box11663_9_gram51_run0 0 0 3 11 (46338011280154) false = box11663_9_gram51_left := by decide +kernel

private def box11663_9_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_9_gram51_run0 0 0 3 11 (46338011280154) true).map Grid.toRows)
private def box11663_9_gram51_right : Option (Grid 12) := box11663_9_gram51_rightRows.map Grid.ofRows
private theorem box11663_9_gram51_right_eq : splitChild? row11663Orientation.signs box11663_9_gram51_run0 0 0 3 11 (46338011280154) true = box11663_9_gram51_right := by decide +kernel

private def box11663_9_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_9_gram51_left.bind (run row11663Orientation.signs 21 0x213032b082b6b26332b0b230b263603232b0b26332b0b26332b0b230b26332b093b660b3b26332b0b130))).map Grid.toRows)
private def box11663_9_gram52_run0 : Option (Grid 12) := box11663_9_gram52_run0Rows.map Grid.ofRows
private theorem box11663_9_gram52_run0_eq : (box11663_9_gram51_left.bind (run row11663Orientation.signs 21 0x213032b082b6b26332b0b230b263603232b0b26332b0b26332b0b230b26332b093b660b3b26332b0b130)) = box11663_9_gram52_run0 := by decide +kernel

private theorem box11663_9_gram52_run : box11663_9_gram51_left.bind (run row11663Orientation.signs 21 0x213032b082b6b26332b0b230b263603232b0b26332b0b26332b0b230b26332b093b660b3b26332b0b130) = box11663_9_gram52_run0 :=
  box11663_9_gram52_run0_eq

private def box11663_9_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_9_gram52_run0 0 0 8 11 (-91983619744444) false).map Grid.toRows)
private def box11663_9_gram52_left : Option (Grid 12) := box11663_9_gram52_leftRows.map Grid.ofRows
private theorem box11663_9_gram52_left_eq : splitChild? row11663Orientation.signs box11663_9_gram52_run0 0 0 8 11 (-91983619744444) false = box11663_9_gram52_left := by decide +kernel

private def box11663_9_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_9_gram52_run0 0 0 8 11 (-91983619744444) true).map Grid.toRows)
private def box11663_9_gram52_right : Option (Grid 12) := box11663_9_gram52_rightRows.map Grid.ofRows
private theorem box11663_9_gram52_right_eq : splitChild? row11663Orientation.signs box11663_9_gram52_run0 0 0 8 11 (-91983619744444) true = box11663_9_gram52_right := by decide +kernel

private def box11663_9_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_9_gram52_left.bind (run row11663Orientation.signs 12 0x61b9b1986198918361328130613096b893b863b880b681b3))).map Grid.toRows)
private def box11663_9_gram53_run0 : Option (Grid 12) := box11663_9_gram53_run0Rows.map Grid.ofRows
private theorem box11663_9_gram53_run0_eq : (box11663_9_gram52_left.bind (run row11663Orientation.signs 12 0x61b9b1986198918361328130613096b893b863b880b681b3)) = box11663_9_gram53_run0 := by decide +kernel

private theorem box11663_9_gram53_run : box11663_9_gram52_left.bind (run row11663Orientation.signs 12 0x61b9b1986198918361328130613096b893b863b880b681b3) = box11663_9_gram53_run0 :=
  box11663_9_gram53_run0_eq

def box11663_9_gram53 : Tree 12 := .close 12 0x61b9b1986198918361328130613096b893b863b880b681b3
private theorem box11663_9_gram53_checked : box11663_9_gram53.checkToFrom row11663Orientation.signs (fun _ => false) box11663_9_gram52_left = true :=
  Tree.checkToFrom_close_eq box11663_9_gram53_run (by decide +kernel)

private def box11663_9_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_9_gram52_right.bind (run row11663Orientation.signs 30 0x319891b681b681b361b3b192b132913261329231932132b0213021b963986198b286928682b39183b263b13232b0613096b893b863b8b28682b381b3))).map Grid.toRows)
private def box11663_9_gram54_run0 : Option (Grid 12) := box11663_9_gram54_run0Rows.map Grid.ofRows
private theorem box11663_9_gram54_run0_eq : (box11663_9_gram52_right.bind (run row11663Orientation.signs 30 0x319891b681b681b361b3b192b132913261329231932132b0213021b963986198b286928682b39183b263b13232b0613096b893b863b8b28682b381b3)) = box11663_9_gram54_run0 := by decide +kernel

private theorem box11663_9_gram54_run : box11663_9_gram52_right.bind (run row11663Orientation.signs 30 0x319891b681b681b361b3b192b132913261329231932132b0213021b963986198b286928682b39183b263b13232b0613096b893b863b8b28682b381b3) = box11663_9_gram54_run0 :=
  box11663_9_gram54_run0_eq

def box11663_9_gram54 : Tree 12 := .close 30 0x319891b681b681b361b3b192b132913261329231932132b0213021b963986198b286928682b39183b263b13232b0613096b893b863b8b28682b381b3
private theorem box11663_9_gram54_checked : box11663_9_gram54.checkToFrom row11663Orientation.signs (fun _ => false) box11663_9_gram52_right = true :=
  Tree.checkToFrom_close_eq box11663_9_gram54_run (by decide +kernel)

def box11663_9_gram52 : Tree 12 := .split 21 0x213032b082b6b26332b0b230b263603232b0b26332b0b26332b0b230b26332b093b660b3b26332b0b130 8 11 (-91983619744444) box11663_9_gram53 box11663_9_gram54
private theorem box11663_9_gram52_checked : box11663_9_gram52.checkToFrom row11663Orientation.signs (fun _ => false) box11663_9_gram51_left = true :=
  Tree.checkToFrom_split_eq box11663_9_gram52_run box11663_9_gram52_left_eq box11663_9_gram52_right_eq box11663_9_gram53_checked box11663_9_gram54_checked

private def box11663_9_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_9_gram51_right.bind (run row11663Orientation.signs 9 0xb26332b0b26332b082b681b3b26332b0b130))).map Grid.toRows)
private def box11663_9_gram55_run0 : Option (Grid 12) := box11663_9_gram55_run0Rows.map Grid.ofRows
private theorem box11663_9_gram55_run0_eq : (box11663_9_gram51_right.bind (run row11663Orientation.signs 9 0xb26332b0b26332b082b681b3b26332b0b130)) = box11663_9_gram55_run0 := by decide +kernel

private theorem box11663_9_gram55_run : box11663_9_gram51_right.bind (run row11663Orientation.signs 9 0xb26332b0b26332b082b681b3b26332b0b130) = box11663_9_gram55_run0 :=
  box11663_9_gram55_run0_eq

private def box11663_9_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_9_gram55_run0 0 0 8 11 (-91983619744444) false).map Grid.toRows)
private def box11663_9_gram55_left : Option (Grid 12) := box11663_9_gram55_leftRows.map Grid.ofRows
private theorem box11663_9_gram55_left_eq : splitChild? row11663Orientation.signs box11663_9_gram55_run0 0 0 8 11 (-91983619744444) false = box11663_9_gram55_left := by decide +kernel

private def box11663_9_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_9_gram55_run0 0 0 8 11 (-91983619744444) true).map Grid.toRows)
private def box11663_9_gram55_right : Option (Grid 12) := box11663_9_gram55_rightRows.map Grid.ofRows
private theorem box11663_9_gram55_right_eq : splitChild? row11663Orientation.signs box11663_9_gram55_run0 0 0 8 11 (-91983619744444) true = box11663_9_gram55_right := by decide +kernel

private def box11663_9_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_9_gram55_left.bind (run row11663Orientation.signs 21 0x61b991b8b198619881b991b6613232b0213061989183b26332b09380613096b863b890b860b881b36032))).map Grid.toRows)
private def box11663_9_gram56_run0 : Option (Grid 12) := box11663_9_gram56_run0Rows.map Grid.ofRows
private theorem box11663_9_gram56_run0_eq : (box11663_9_gram55_left.bind (run row11663Orientation.signs 21 0x61b991b8b198619881b991b6613232b0213061989183b26332b09380613096b863b890b860b881b36032)) = box11663_9_gram56_run0 := by decide +kernel

private theorem box11663_9_gram56_run : box11663_9_gram55_left.bind (run row11663Orientation.signs 21 0x61b991b8b198619881b991b6613232b0213061989183b26332b09380613096b863b890b860b881b36032) = box11663_9_gram56_run0 :=
  box11663_9_gram56_run0_eq

def box11663_9_gram56 : Tree 12 := .close 21 0x61b991b8b198619881b991b6613232b0213061989183b26332b09380613096b863b890b860b881b36032
private theorem box11663_9_gram56_checked : box11663_9_gram56.checkToFrom row11663Orientation.signs (fun _ => false) box11663_9_gram55_left = true :=
  Tree.checkToFrom_close_eq box11663_9_gram56_run (by decide +kernel)

private def box11663_9_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_9_gram55_right.bind (run row11663Orientation.signs 32 0x9062963292319031603193212130321061b921b96198928682b3b26391326132923132b021306398928682b39183b26332b093b893b6b263613096b863b8603232b0))).map Grid.toRows)
private def box11663_9_gram57_run0 : Option (Grid 12) := box11663_9_gram57_run0Rows.map Grid.ofRows
private theorem box11663_9_gram57_run0_eq : (box11663_9_gram55_right.bind (run row11663Orientation.signs 32 0x9062963292319031603193212130321061b921b96198928682b3b26391326132923132b021306398928682b39183b26332b093b893b6b263613096b863b8603232b0)) = box11663_9_gram57_run0 := by decide +kernel

private def box11663_9_gram57_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_9_gram57_run0.bind (run row11663Orientation.signs 1 0x9062))).map Grid.toRows)
private def box11663_9_gram57_run32 : Option (Grid 12) := box11663_9_gram57_run32Rows.map Grid.ofRows
private theorem box11663_9_gram57_run32_eq : (box11663_9_gram57_run0.bind (run row11663Orientation.signs 1 0x9062)) = box11663_9_gram57_run32 := by decide +kernel

private theorem box11663_9_gram57_run : box11663_9_gram55_right.bind (run row11663Orientation.signs 33 0x9062963292319031603193212130321061b921b96198928682b3b26391326132923132b021306398928682b39183b26332b093b893b6b263613096b863b8603232b0) = box11663_9_gram57_run32 :=
  run_from_eq row11663Orientation.signs 32 1 0x9062963292319031603193212130321061b921b96198928682b3b26391326132923132b021306398928682b39183b26332b093b893b6b263613096b863b8603232b0 box11663_9_gram57_run0_eq (box11663_9_gram57_run32_eq)

def box11663_9_gram57 : Tree 12 := .close 33 0x9062963292319031603193212130321061b921b96198928682b3b26391326132923132b021306398928682b39183b26332b093b893b6b263613096b863b8603232b0
private theorem box11663_9_gram57_checked : box11663_9_gram57.checkToFrom row11663Orientation.signs (fun _ => false) box11663_9_gram55_right = true :=
  Tree.checkToFrom_close_eq box11663_9_gram57_run (by decide +kernel)

def box11663_9_gram55 : Tree 12 := .split 9 0xb26332b0b26332b082b681b3b26332b0b130 8 11 (-91983619744444) box11663_9_gram56 box11663_9_gram57
private theorem box11663_9_gram55_checked : box11663_9_gram55.checkToFrom row11663Orientation.signs (fun _ => false) box11663_9_gram51_right = true :=
  Tree.checkToFrom_split_eq box11663_9_gram55_run box11663_9_gram55_left_eq box11663_9_gram55_right_eq box11663_9_gram56_checked box11663_9_gram57_checked

def box11663_9_gram51 : Tree 12 := .split 1 0x90b6 3 11 (46338011280154) box11663_9_gram52 box11663_9_gram55
private theorem box11663_9_gram51_checked : box11663_9_gram51.checkToFrom row11663Orientation.signs (fun _ => false) box11663_9_gram50_left = true :=
  Tree.checkToFrom_split_eq box11663_9_gram51_run box11663_9_gram51_left_eq box11663_9_gram51_right_eq box11663_9_gram52_checked box11663_9_gram55_checked

private def box11663_9_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_9_gram50_right.bind (run row11663Orientation.signs 5 0xb26332b0b230b26332b0))).map Grid.toRows)
private def box11663_9_gram58_run0 : Option (Grid 12) := box11663_9_gram58_run0Rows.map Grid.ofRows
private theorem box11663_9_gram58_run0_eq : (box11663_9_gram50_right.bind (run row11663Orientation.signs 5 0xb26332b0b230b26332b0)) = box11663_9_gram58_run0 := by decide +kernel

private theorem box11663_9_gram58_run : box11663_9_gram50_right.bind (run row11663Orientation.signs 5 0xb26332b0b230b26332b0) = box11663_9_gram58_run0 :=
  box11663_9_gram58_run0_eq

private def box11663_9_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_9_gram58_run0 0 0 3 11 (46338011280154) false).map Grid.toRows)
private def box11663_9_gram58_left : Option (Grid 12) := box11663_9_gram58_leftRows.map Grid.ofRows
private theorem box11663_9_gram58_left_eq : splitChild? row11663Orientation.signs box11663_9_gram58_run0 0 0 3 11 (46338011280154) false = box11663_9_gram58_left := by decide +kernel

private def box11663_9_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_9_gram58_run0 0 0 3 11 (46338011280154) true).map Grid.toRows)
private def box11663_9_gram58_right : Option (Grid 12) := box11663_9_gram58_rightRows.map Grid.ofRows
private theorem box11663_9_gram58_right_eq : splitChild? row11663Orientation.signs box11663_9_gram58_run0 0 0 3 11 (46338011280154) true = box11663_9_gram58_right := by decide +kernel

private def box11663_9_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_9_gram58_left.bind (run row11663Orientation.signs 4 0xb32032b6b263b230))).map Grid.toRows)
private def box11663_9_gram59_run0 : Option (Grid 12) := box11663_9_gram59_run0Rows.map Grid.ofRows
private theorem box11663_9_gram59_run0_eq : (box11663_9_gram58_left.bind (run row11663Orientation.signs 4 0xb32032b6b263b230)) = box11663_9_gram59_run0 := by decide +kernel

private theorem box11663_9_gram59_run : box11663_9_gram58_left.bind (run row11663Orientation.signs 4 0xb32032b6b263b230) = box11663_9_gram59_run0 :=
  box11663_9_gram59_run0_eq

def box11663_9_gram59 : Tree 12 := .close 4 0xb32032b6b263b230
private theorem box11663_9_gram59_checked : box11663_9_gram59.checkToFrom row11663Orientation.signs (fun _ => false) box11663_9_gram58_left = true :=
  Tree.checkToFrom_close_eq box11663_9_gram59_run (by decide +kernel)

private def box11663_9_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_9_gram58_right.bind (run row11663Orientation.signs 10 0x82b672b372b032b0b230213070b3b26332b0b130))).map Grid.toRows)
private def box11663_9_gram60_run0 : Option (Grid 12) := box11663_9_gram60_run0Rows.map Grid.ofRows
private theorem box11663_9_gram60_run0_eq : (box11663_9_gram58_right.bind (run row11663Orientation.signs 10 0x82b672b372b032b0b230213070b3b26332b0b130)) = box11663_9_gram60_run0 := by decide +kernel

private theorem box11663_9_gram60_run : box11663_9_gram58_right.bind (run row11663Orientation.signs 10 0x82b672b372b032b0b230213070b3b26332b0b130) = box11663_9_gram60_run0 :=
  box11663_9_gram60_run0_eq

private def box11663_9_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_9_gram60_run0 0 0 8 11 (-91983619744444) false).map Grid.toRows)
private def box11663_9_gram60_left : Option (Grid 12) := box11663_9_gram60_leftRows.map Grid.ofRows
private theorem box11663_9_gram60_left_eq : splitChild? row11663Orientation.signs box11663_9_gram60_run0 0 0 8 11 (-91983619744444) false = box11663_9_gram60_left := by decide +kernel

private def box11663_9_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_9_gram60_run0 0 0 8 11 (-91983619744444) true).map Grid.toRows)
private def box11663_9_gram60_right : Option (Grid 12) := box11663_9_gram60_rightRows.map Grid.ofRows
private theorem box11663_9_gram60_right_eq : splitChild? row11663Orientation.signs box11663_9_gram60_run0 0 0 8 11 (-91983619744444) true = box11663_9_gram60_right := by decide +kernel

private def box11663_9_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_9_gram60_left.bind (run row11663Orientation.signs 20 0x61b991b8b198619891b6b13281326132823121303210619891832183813232b0b28096b882b681b3))).map Grid.toRows)
private def box11663_9_gram61_run0 : Option (Grid 12) := box11663_9_gram61_run0Rows.map Grid.ofRows
private theorem box11663_9_gram61_run0_eq : (box11663_9_gram60_left.bind (run row11663Orientation.signs 20 0x61b991b8b198619891b6b13281326132823121303210619891832183813232b0b28096b882b681b3)) = box11663_9_gram61_run0 := by decide +kernel

private theorem box11663_9_gram61_run : box11663_9_gram60_left.bind (run row11663Orientation.signs 20 0x61b991b8b198619891b6b13281326132823121303210619891832183813232b0b28096b882b681b3) = box11663_9_gram61_run0 :=
  box11663_9_gram61_run0_eq

def box11663_9_gram61 : Tree 12 := .close 20 0x61b991b8b198619891b6b13281326132823121303210619891832183813232b0b28096b882b681b3
private theorem box11663_9_gram61_checked : box11663_9_gram61.checkToFrom row11663Orientation.signs (fun _ => false) box11663_9_gram60_left = true :=
  Tree.checkToFrom_close_eq box11663_9_gram61_run (by decide +kernel)

private def box11663_9_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_9_gram60_right.bind (run row11663Orientation.signs 17 0x93212130928682b32193913232b093b893b6b2639172973296b863b892b8928682b3))).map Grid.toRows)
private def box11663_9_gram62_run0 : Option (Grid 12) := box11663_9_gram62_run0Rows.map Grid.ofRows
private theorem box11663_9_gram62_run0_eq : (box11663_9_gram60_right.bind (run row11663Orientation.signs 17 0x93212130928682b32193913232b093b893b6b2639172973296b863b892b8928682b3)) = box11663_9_gram62_run0 := by decide +kernel

private theorem box11663_9_gram62_run : box11663_9_gram60_right.bind (run row11663Orientation.signs 17 0x93212130928682b32193913232b093b893b6b2639172973296b863b892b8928682b3) = box11663_9_gram62_run0 :=
  box11663_9_gram62_run0_eq

def box11663_9_gram62 : Tree 12 := .close 17 0x93212130928682b32193913232b093b893b6b2639172973296b863b892b8928682b3
private theorem box11663_9_gram62_checked : box11663_9_gram62.checkToFrom row11663Orientation.signs (fun _ => false) box11663_9_gram60_right = true :=
  Tree.checkToFrom_close_eq box11663_9_gram62_run (by decide +kernel)

def box11663_9_gram60 : Tree 12 := .split 10 0x82b672b372b032b0b230213070b3b26332b0b130 8 11 (-91983619744444) box11663_9_gram61 box11663_9_gram62
private theorem box11663_9_gram60_checked : box11663_9_gram60.checkToFrom row11663Orientation.signs (fun _ => false) box11663_9_gram58_right = true :=
  Tree.checkToFrom_split_eq box11663_9_gram60_run box11663_9_gram60_left_eq box11663_9_gram60_right_eq box11663_9_gram61_checked box11663_9_gram62_checked

def box11663_9_gram58 : Tree 12 := .split 5 0xb26332b0b230b26332b0 3 11 (46338011280154) box11663_9_gram59 box11663_9_gram60
private theorem box11663_9_gram58_checked : box11663_9_gram58.checkToFrom row11663Orientation.signs (fun _ => false) box11663_9_gram50_right = true :=
  Tree.checkToFrom_split_eq box11663_9_gram58_run box11663_9_gram58_left_eq box11663_9_gram58_right_eq box11663_9_gram59_checked box11663_9_gram60_checked

def box11663_9_gram50 : Tree 12 := .split 1 0x96b8 0 11 (99162175445331) box11663_9_gram51 box11663_9_gram58
private theorem box11663_9_gram50_checked : box11663_9_gram50.checkToFrom row11663Orientation.signs (fun _ => false) box11663_9_gram49_left = true :=
  Tree.checkToFrom_split_eq box11663_9_gram50_run box11663_9_gram50_left_eq box11663_9_gram50_right_eq box11663_9_gram51_checked box11663_9_gram58_checked

private def box11663_9_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_9_gram49_right.bind (run row11663Orientation.signs 11 0x96b8b89696b8b89696b8b89696b8b89696b8b89696b8))).map Grid.toRows)
private def box11663_9_gram63_run0 : Option (Grid 12) := box11663_9_gram63_run0Rows.map Grid.ofRows
private theorem box11663_9_gram63_run0_eq : (box11663_9_gram49_right.bind (run row11663Orientation.signs 11 0x96b8b89696b8b89696b8b89696b8b89696b8b89696b8)) = box11663_9_gram63_run0 := by decide +kernel

private theorem box11663_9_gram63_run : box11663_9_gram49_right.bind (run row11663Orientation.signs 11 0x96b8b89696b8b89696b8b89696b8b89696b8b89696b8) = box11663_9_gram63_run0 :=
  box11663_9_gram63_run0_eq

def box11663_9_gram63 : Tree 12 := .close 11 0x96b8b89696b8b89696b8b89696b8b89696b8b89696b8
private theorem box11663_9_gram63_checked : box11663_9_gram63.checkToFrom row11663Orientation.signs (fun _ => false) box11663_9_gram49_right = true :=
  Tree.checkToFrom_close_eq box11663_9_gram63_run (by decide +kernel)

def box11663_9_gram49 : Tree 12 := .split 0 0x0 8 11 (-69094882116934) box11663_9_gram50 box11663_9_gram63
theorem box11663_9_gram49_checked : box11663_9_gram49.checkToFrom row11663Orientation.signs (fun _ => false) box11663_9_gram48_left = true :=
  Tree.checkToFrom_split_eq box11663_9_gram49_run box11663_9_gram49_left_eq box11663_9_gram49_right_eq box11663_9_gram50_checked box11663_9_gram63_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
