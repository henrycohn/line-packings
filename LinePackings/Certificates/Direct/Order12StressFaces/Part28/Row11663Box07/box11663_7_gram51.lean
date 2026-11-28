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
private theorem box11663_7_gram51_run : box11663_7_gram50_left.bind (run row11663Orientation.signs 0 0x0) = box11663_7_gram50_left :=
  run_from_zero row11663Orientation.signs 0 box11663_7_gram50_left

private def box11663_7_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_7_gram50_left 0 0 8 11 (-67545793703079) false).map Grid.toRows)
private def box11663_7_gram51_left : Option (Grid 12) := box11663_7_gram51_leftRows.map Grid.ofRows
private theorem box11663_7_gram51_left_eq : splitChild? row11663Orientation.signs box11663_7_gram50_left 0 0 8 11 (-67545793703079) false = box11663_7_gram51_left := by decide +kernel

private def box11663_7_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_7_gram50_left 0 0 8 11 (-67545793703079) true).map Grid.toRows)
private def box11663_7_gram51_right : Option (Grid 12) := box11663_7_gram51_rightRows.map Grid.ofRows
private theorem box11663_7_gram51_right_eq : splitChild? row11663Orientation.signs box11663_7_gram50_left 0 0 8 11 (-67545793703079) true = box11663_7_gram51_right := by decide +kernel

private def box11663_7_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_7_gram51_left.bind (run row11663Orientation.signs 2 0x93b696b8))).map Grid.toRows)
private def box11663_7_gram52_run0 : Option (Grid 12) := box11663_7_gram52_run0Rows.map Grid.ofRows
private theorem box11663_7_gram52_run0_eq : (box11663_7_gram51_left.bind (run row11663Orientation.signs 2 0x93b696b8)) = box11663_7_gram52_run0 := by decide +kernel

private theorem box11663_7_gram52_run : box11663_7_gram51_left.bind (run row11663Orientation.signs 2 0x93b696b8) = box11663_7_gram52_run0 :=
  box11663_7_gram52_run0_eq

private def box11663_7_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_7_gram52_run0 0 0 0 11 (96117658226418) false).map Grid.toRows)
private def box11663_7_gram52_left : Option (Grid 12) := box11663_7_gram52_leftRows.map Grid.ofRows
private theorem box11663_7_gram52_left_eq : splitChild? row11663Orientation.signs box11663_7_gram52_run0 0 0 0 11 (96117658226418) false = box11663_7_gram52_left := by decide +kernel

private def box11663_7_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_7_gram52_run0 0 0 0 11 (96117658226418) true).map Grid.toRows)
private def box11663_7_gram52_right : Option (Grid 12) := box11663_7_gram52_rightRows.map Grid.ofRows
private theorem box11663_7_gram52_right_eq : splitChild? row11663Orientation.signs box11663_7_gram52_run0 0 0 0 11 (96117658226418) true = box11663_7_gram52_right := by decide +kernel

private theorem box11663_7_gram53_run : box11663_7_gram52_left.bind (run row11663Orientation.signs 0 0x0) = box11663_7_gram52_left :=
  run_from_zero row11663Orientation.signs 0 box11663_7_gram52_left

private def box11663_7_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_7_gram52_left 0 0 3 11 (44346197587929) false).map Grid.toRows)
private def box11663_7_gram53_left : Option (Grid 12) := box11663_7_gram53_leftRows.map Grid.ofRows
private theorem box11663_7_gram53_left_eq : splitChild? row11663Orientation.signs box11663_7_gram52_left 0 0 3 11 (44346197587929) false = box11663_7_gram53_left := by decide +kernel

private def box11663_7_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_7_gram52_left 0 0 3 11 (44346197587929) true).map Grid.toRows)
private def box11663_7_gram53_right : Option (Grid 12) := box11663_7_gram53_rightRows.map Grid.ofRows
private theorem box11663_7_gram53_right_eq : splitChild? row11663Orientation.signs box11663_7_gram52_left 0 0 3 11 (44346197587929) true = box11663_7_gram53_right := by decide +kernel

private def box11663_7_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_7_gram53_left.bind (run row11663Orientation.signs 14 0x32b0b26332b02130b263603232b093b682b660b3b26332b0b230b130))).map Grid.toRows)
private def box11663_7_gram54_run0 : Option (Grid 12) := box11663_7_gram54_run0Rows.map Grid.ofRows
private theorem box11663_7_gram54_run0_eq : (box11663_7_gram53_left.bind (run row11663Orientation.signs 14 0x32b0b26332b02130b263603232b093b682b660b3b26332b0b230b130)) = box11663_7_gram54_run0 := by decide +kernel

private theorem box11663_7_gram54_run : box11663_7_gram53_left.bind (run row11663Orientation.signs 14 0x32b0b26332b02130b263603232b093b682b660b3b26332b0b230b130) = box11663_7_gram54_run0 :=
  box11663_7_gram54_run0_eq

private def box11663_7_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_7_gram54_run0 0 0 8 11 (-90745389818229) false).map Grid.toRows)
private def box11663_7_gram54_left : Option (Grid 12) := box11663_7_gram54_leftRows.map Grid.ofRows
private theorem box11663_7_gram54_left_eq : splitChild? row11663Orientation.signs box11663_7_gram54_run0 0 0 8 11 (-90745389818229) false = box11663_7_gram54_left := by decide +kernel

private def box11663_7_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_7_gram54_run0 0 0 8 11 (-90745389818229) true).map Grid.toRows)
private def box11663_7_gram54_right : Option (Grid 12) := box11663_7_gram54_rightRows.map Grid.ofRows
private theorem box11663_7_gram54_right_eq : splitChild? row11663Orientation.signs box11663_7_gram54_run0 0 0 8 11 (-90745389818229) true = box11663_7_gram54_right := by decide +kernel

private def box11663_7_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_7_gram54_left.bind (run row11663Orientation.signs 12 0x61b9b1986198918361328130613096b893b863b880b681b3))).map Grid.toRows)
private def box11663_7_gram55_run0 : Option (Grid 12) := box11663_7_gram55_run0Rows.map Grid.ofRows
private theorem box11663_7_gram55_run0_eq : (box11663_7_gram54_left.bind (run row11663Orientation.signs 12 0x61b9b1986198918361328130613096b893b863b880b681b3)) = box11663_7_gram55_run0 := by decide +kernel

private theorem box11663_7_gram55_run : box11663_7_gram54_left.bind (run row11663Orientation.signs 12 0x61b9b1986198918361328130613096b893b863b880b681b3) = box11663_7_gram55_run0 :=
  box11663_7_gram55_run0_eq

def box11663_7_gram55 : Tree 12 := .close 12 0x61b9b1986198918361328130613096b893b863b880b681b3
private theorem box11663_7_gram55_checked : box11663_7_gram55.checkToFrom row11663Orientation.signs (fun _ => false) box11663_7_gram54_left = true :=
  Tree.checkToFrom_close_eq box11663_7_gram55_run (by decide +kernel)

private def box11663_7_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_7_gram54_right.bind (run row11663Orientation.signs 14 0x92319321213021b9b286928682b3918332b096b893b8b28682b381b3))).map Grid.toRows)
private def box11663_7_gram56_run0 : Option (Grid 12) := box11663_7_gram56_run0Rows.map Grid.ofRows
private theorem box11663_7_gram56_run0_eq : (box11663_7_gram54_right.bind (run row11663Orientation.signs 14 0x92319321213021b9b286928682b3918332b096b893b8b28682b381b3)) = box11663_7_gram56_run0 := by decide +kernel

private theorem box11663_7_gram56_run : box11663_7_gram54_right.bind (run row11663Orientation.signs 14 0x92319321213021b9b286928682b3918332b096b893b8b28682b381b3) = box11663_7_gram56_run0 :=
  box11663_7_gram56_run0_eq

def box11663_7_gram56 : Tree 12 := .close 14 0x92319321213021b9b286928682b3918332b096b893b8b28682b381b3
private theorem box11663_7_gram56_checked : box11663_7_gram56.checkToFrom row11663Orientation.signs (fun _ => false) box11663_7_gram54_right = true :=
  Tree.checkToFrom_close_eq box11663_7_gram56_run (by decide +kernel)

def box11663_7_gram54 : Tree 12 := .split 14 0x32b0b26332b02130b263603232b093b682b660b3b26332b0b230b130 8 11 (-90745389818229) box11663_7_gram55 box11663_7_gram56
private theorem box11663_7_gram54_checked : box11663_7_gram54.checkToFrom row11663Orientation.signs (fun _ => false) box11663_7_gram53_left = true :=
  Tree.checkToFrom_split_eq box11663_7_gram54_run box11663_7_gram54_left_eq box11663_7_gram54_right_eq box11663_7_gram55_checked box11663_7_gram56_checked

private def box11663_7_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_7_gram53_right.bind (run row11663Orientation.signs 12 0xb26332b0b26332b0b26332b082b681b361b3b26332b0b130))).map Grid.toRows)
private def box11663_7_gram57_run0 : Option (Grid 12) := box11663_7_gram57_run0Rows.map Grid.ofRows
private theorem box11663_7_gram57_run0_eq : (box11663_7_gram53_right.bind (run row11663Orientation.signs 12 0xb26332b0b26332b0b26332b082b681b361b3b26332b0b130)) = box11663_7_gram57_run0 := by decide +kernel

private theorem box11663_7_gram57_run : box11663_7_gram53_right.bind (run row11663Orientation.signs 12 0xb26332b0b26332b0b26332b082b681b361b3b26332b0b130) = box11663_7_gram57_run0 :=
  box11663_7_gram57_run0_eq

private def box11663_7_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_7_gram57_run0 0 0 8 11 (-90745389818229) false).map Grid.toRows)
private def box11663_7_gram57_left : Option (Grid 12) := box11663_7_gram57_leftRows.map Grid.ofRows
private theorem box11663_7_gram57_left_eq : splitChild? row11663Orientation.signs box11663_7_gram57_run0 0 0 8 11 (-90745389818229) false = box11663_7_gram57_left := by decide +kernel

private def box11663_7_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_7_gram57_run0 0 0 8 11 (-90745389818229) true).map Grid.toRows)
private def box11663_7_gram57_right : Option (Grid 12) := box11663_7_gram57_rightRows.map Grid.ofRows
private theorem box11663_7_gram57_right_eq : splitChild? row11663Orientation.signs box11663_7_gram57_run0 0 0 8 11 (-90745389818229) true = box11663_7_gram57_right := by decide +kernel

private def box11663_7_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_7_gram57_left.bind (run row11663Orientation.signs 18 0x632161b991b8b198619891b68130619880b691836132603232b096b863b860b881b32130))).map Grid.toRows)
private def box11663_7_gram58_run0 : Option (Grid 12) := box11663_7_gram58_run0Rows.map Grid.ofRows
private theorem box11663_7_gram58_run0_eq : (box11663_7_gram57_left.bind (run row11663Orientation.signs 18 0x632161b991b8b198619891b68130619880b691836132603232b096b863b860b881b32130)) = box11663_7_gram58_run0 := by decide +kernel

private theorem box11663_7_gram58_run : box11663_7_gram57_left.bind (run row11663Orientation.signs 18 0x632161b991b8b198619891b68130619880b691836132603232b096b863b860b881b32130) = box11663_7_gram58_run0 :=
  box11663_7_gram58_run0_eq

def box11663_7_gram58 : Tree 12 := .close 18 0x632161b991b8b198619891b68130619880b691836132603232b096b863b860b881b32130
private theorem box11663_7_gram58_checked : box11663_7_gram58.checkToFrom row11663Orientation.signs (fun _ => false) box11663_7_gram57_left = true :=
  Tree.checkToFrom_close_eq box11663_7_gram58_run (by decide +kernel)

private def box11663_7_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_7_gram57_right.bind (run row11663Orientation.signs 22 0x93212130321021b9928682b3b2639132923132b021306398928682b39183b26332b093b893b6b26396b863b8))).map Grid.toRows)
private def box11663_7_gram59_run0 : Option (Grid 12) := box11663_7_gram59_run0Rows.map Grid.ofRows
private theorem box11663_7_gram59_run0_eq : (box11663_7_gram57_right.bind (run row11663Orientation.signs 22 0x93212130321021b9928682b3b2639132923132b021306398928682b39183b26332b093b893b6b26396b863b8)) = box11663_7_gram59_run0 := by decide +kernel

private theorem box11663_7_gram59_run : box11663_7_gram57_right.bind (run row11663Orientation.signs 22 0x93212130321021b9928682b3b2639132923132b021306398928682b39183b26332b093b893b6b26396b863b8) = box11663_7_gram59_run0 :=
  box11663_7_gram59_run0_eq

def box11663_7_gram59 : Tree 12 := .close 22 0x93212130321021b9928682b3b2639132923132b021306398928682b39183b26332b093b893b6b26396b863b8
private theorem box11663_7_gram59_checked : box11663_7_gram59.checkToFrom row11663Orientation.signs (fun _ => false) box11663_7_gram57_right = true :=
  Tree.checkToFrom_close_eq box11663_7_gram59_run (by decide +kernel)

def box11663_7_gram57 : Tree 12 := .split 12 0xb26332b0b26332b0b26332b082b681b361b3b26332b0b130 8 11 (-90745389818229) box11663_7_gram58 box11663_7_gram59
private theorem box11663_7_gram57_checked : box11663_7_gram57.checkToFrom row11663Orientation.signs (fun _ => false) box11663_7_gram53_right = true :=
  Tree.checkToFrom_split_eq box11663_7_gram57_run box11663_7_gram57_left_eq box11663_7_gram57_right_eq box11663_7_gram58_checked box11663_7_gram59_checked

def box11663_7_gram53 : Tree 12 := .split 0 0x0 3 11 (44346197587929) box11663_7_gram54 box11663_7_gram57
private theorem box11663_7_gram53_checked : box11663_7_gram53.checkToFrom row11663Orientation.signs (fun _ => false) box11663_7_gram52_left = true :=
  Tree.checkToFrom_split_eq box11663_7_gram53_run box11663_7_gram53_left_eq box11663_7_gram53_right_eq box11663_7_gram54_checked box11663_7_gram57_checked

private def box11663_7_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_7_gram52_right.bind (run row11663Orientation.signs 5 0xb26332b0b26332b0b230))).map Grid.toRows)
private def box11663_7_gram60_run0 : Option (Grid 12) := box11663_7_gram60_run0Rows.map Grid.ofRows
private theorem box11663_7_gram60_run0_eq : (box11663_7_gram52_right.bind (run row11663Orientation.signs 5 0xb26332b0b26332b0b230)) = box11663_7_gram60_run0 := by decide +kernel

private theorem box11663_7_gram60_run : box11663_7_gram52_right.bind (run row11663Orientation.signs 5 0xb26332b0b26332b0b230) = box11663_7_gram60_run0 :=
  box11663_7_gram60_run0_eq

private def box11663_7_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_7_gram60_run0 0 0 3 11 (44346197587929) false).map Grid.toRows)
private def box11663_7_gram60_left : Option (Grid 12) := box11663_7_gram60_leftRows.map Grid.ofRows
private theorem box11663_7_gram60_left_eq : splitChild? row11663Orientation.signs box11663_7_gram60_run0 0 0 3 11 (44346197587929) false = box11663_7_gram60_left := by decide +kernel

private def box11663_7_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_7_gram60_run0 0 0 3 11 (44346197587929) true).map Grid.toRows)
private def box11663_7_gram60_right : Option (Grid 12) := box11663_7_gram60_rightRows.map Grid.ofRows
private theorem box11663_7_gram60_right_eq : splitChild? row11663Orientation.signs box11663_7_gram60_run0 0 0 3 11 (44346197587929) true = box11663_7_gram60_right := by decide +kernel

private def box11663_7_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_7_gram60_left.bind (run row11663Orientation.signs 7 0x312032b621b3b26332b0b230b130))).map Grid.toRows)
private def box11663_7_gram61_run0 : Option (Grid 12) := box11663_7_gram61_run0Rows.map Grid.ofRows
private theorem box11663_7_gram61_run0_eq : (box11663_7_gram60_left.bind (run row11663Orientation.signs 7 0x312032b621b3b26332b0b230b130)) = box11663_7_gram61_run0 := by decide +kernel

private theorem box11663_7_gram61_run : box11663_7_gram60_left.bind (run row11663Orientation.signs 7 0x312032b621b3b26332b0b230b130) = box11663_7_gram61_run0 :=
  box11663_7_gram61_run0_eq

def box11663_7_gram61 : Tree 12 := .close 7 0x312032b621b3b26332b0b230b130
private theorem box11663_7_gram61_checked : box11663_7_gram61.checkToFrom row11663Orientation.signs (fun _ => false) box11663_7_gram60_left = true :=
  Tree.checkToFrom_close_eq box11663_7_gram61_run (by decide +kernel)

private def box11663_7_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_7_gram60_right.bind (run row11663Orientation.signs 16 0x91729732213092b682b672b3b263603272b032b0b230723070b3b26332b0b130))).map Grid.toRows)
private def box11663_7_gram62_run0 : Option (Grid 12) := box11663_7_gram62_run0Rows.map Grid.ofRows
private theorem box11663_7_gram62_run0_eq : (box11663_7_gram60_right.bind (run row11663Orientation.signs 16 0x91729732213092b682b672b3b263603272b032b0b230723070b3b26332b0b130)) = box11663_7_gram62_run0 := by decide +kernel

private theorem box11663_7_gram62_run : box11663_7_gram60_right.bind (run row11663Orientation.signs 16 0x91729732213092b682b672b3b263603272b032b0b230723070b3b26332b0b130) = box11663_7_gram62_run0 :=
  box11663_7_gram62_run0_eq

private def box11663_7_gram62_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_7_gram62_run0 0 0 8 11 (-90745389818229) false).map Grid.toRows)
private def box11663_7_gram62_left : Option (Grid 12) := box11663_7_gram62_leftRows.map Grid.ofRows
private theorem box11663_7_gram62_left_eq : splitChild? row11663Orientation.signs box11663_7_gram62_run0 0 0 8 11 (-90745389818229) false = box11663_7_gram62_left := by decide +kernel

private def box11663_7_gram62_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_7_gram62_run0 0 0 8 11 (-90745389818229) true).map Grid.toRows)
private def box11663_7_gram62_right : Option (Grid 12) := box11663_7_gram62_rightRows.map Grid.ofRows
private theorem box11663_7_gram62_right_eq : splitChild? row11663Orientation.signs box11663_7_gram62_run0 0 0 8 11 (-90745389818229) true = box11663_7_gram62_right := by decide +kernel

private def box11663_7_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_7_gram62_left.bind (run row11663Orientation.signs 14 0x61b991b8b19861989183b13281326132b280613096b863b882b681b3))).map Grid.toRows)
private def box11663_7_gram63_run0 : Option (Grid 12) := box11663_7_gram63_run0Rows.map Grid.ofRows
private theorem box11663_7_gram63_run0_eq : (box11663_7_gram62_left.bind (run row11663Orientation.signs 14 0x61b991b8b19861989183b13281326132b280613096b863b882b681b3)) = box11663_7_gram63_run0 := by decide +kernel

private theorem box11663_7_gram63_run : box11663_7_gram62_left.bind (run row11663Orientation.signs 14 0x61b991b8b19861989183b13281326132b280613096b863b882b681b3) = box11663_7_gram63_run0 :=
  box11663_7_gram63_run0_eq

def box11663_7_gram63 : Tree 12 := .close 14 0x61b991b8b19861989183b13281326132b280613096b863b882b681b3
private theorem box11663_7_gram63_checked : box11663_7_gram63.checkToFrom row11663Orientation.signs (fun _ => false) box11663_7_gram62_left = true :=
  Tree.checkToFrom_close_eq box11663_7_gram63_run (by decide +kernel)

private def box11663_7_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_7_gram62_right.bind (run row11663Orientation.signs 13 0x9231932193b893b6913232b096b893b892b8b286928682b3b283))).map Grid.toRows)
private def box11663_7_gram64_run0 : Option (Grid 12) := box11663_7_gram64_run0Rows.map Grid.ofRows
private theorem box11663_7_gram64_run0_eq : (box11663_7_gram62_right.bind (run row11663Orientation.signs 13 0x9231932193b893b6913232b096b893b892b8b286928682b3b283)) = box11663_7_gram64_run0 := by decide +kernel

private theorem box11663_7_gram64_run : box11663_7_gram62_right.bind (run row11663Orientation.signs 13 0x9231932193b893b6913232b096b893b892b8b286928682b3b283) = box11663_7_gram64_run0 :=
  box11663_7_gram64_run0_eq

def box11663_7_gram64 : Tree 12 := .close 13 0x9231932193b893b6913232b096b893b892b8b286928682b3b283
private theorem box11663_7_gram64_checked : box11663_7_gram64.checkToFrom row11663Orientation.signs (fun _ => false) box11663_7_gram62_right = true :=
  Tree.checkToFrom_close_eq box11663_7_gram64_run (by decide +kernel)

def box11663_7_gram62 : Tree 12 := .split 16 0x91729732213092b682b672b3b263603272b032b0b230723070b3b26332b0b130 8 11 (-90745389818229) box11663_7_gram63 box11663_7_gram64
private theorem box11663_7_gram62_checked : box11663_7_gram62.checkToFrom row11663Orientation.signs (fun _ => false) box11663_7_gram60_right = true :=
  Tree.checkToFrom_split_eq box11663_7_gram62_run box11663_7_gram62_left_eq box11663_7_gram62_right_eq box11663_7_gram63_checked box11663_7_gram64_checked

def box11663_7_gram60 : Tree 12 := .split 5 0xb26332b0b26332b0b230 3 11 (44346197587929) box11663_7_gram61 box11663_7_gram62
private theorem box11663_7_gram60_checked : box11663_7_gram60.checkToFrom row11663Orientation.signs (fun _ => false) box11663_7_gram52_right = true :=
  Tree.checkToFrom_split_eq box11663_7_gram60_run box11663_7_gram60_left_eq box11663_7_gram60_right_eq box11663_7_gram61_checked box11663_7_gram62_checked

def box11663_7_gram52 : Tree 12 := .split 2 0x93b696b8 0 11 (96117658226418) box11663_7_gram53 box11663_7_gram60
private theorem box11663_7_gram52_checked : box11663_7_gram52.checkToFrom row11663Orientation.signs (fun _ => false) box11663_7_gram51_left = true :=
  Tree.checkToFrom_split_eq box11663_7_gram52_run box11663_7_gram52_left_eq box11663_7_gram52_right_eq box11663_7_gram53_checked box11663_7_gram60_checked

private def box11663_7_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_7_gram51_right.bind (run row11663Orientation.signs 32 0x32b8b896b29682969286b38484b382b38493b463b2638263436192312130321064b96198b4639163816321636132436161302130321064b9639861988193816321634391603132b06130213096b893b860b863986198b896928681939183b2638163603232b0613096b893b860b86398b896b263603232b096b893b86398b896b26332b096b893b86398b896b263326096b893b860b86398b896603296b893b893b6b89696b8))).map Grid.toRows)
private def box11663_7_gram65_run0 : Option (Grid 12) := box11663_7_gram65_run0Rows.map Grid.ofRows
private theorem box11663_7_gram65_run0_eq : (box11663_7_gram51_right.bind (run row11663Orientation.signs 32 0x32b8b896b29682969286b38484b382b38493b463b2638263436192312130321064b96198b4639163816321636132436161302130321064b9639861988193816321634391603132b06130213096b893b860b863986198b896928681939183b2638163603232b0613096b893b860b86398b896b263603232b096b893b86398b896b26332b096b893b86398b896b263326096b893b860b86398b896603296b893b893b6b89696b8)) = box11663_7_gram65_run0 := by decide +kernel

private def box11663_7_gram65_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_7_gram65_run0.bind (run row11663Orientation.signs 32 0x32b8b896b29682969286b38484b382b38493b463b2638263436192312130321064b96198b4639163816321636132436161302130321064b9639861988193816321634391603132b06130213096b893b860b863986198b896928681939183b2638163603232b0))).map Grid.toRows)
private def box11663_7_gram65_run32 : Option (Grid 12) := box11663_7_gram65_run32Rows.map Grid.ofRows
private theorem box11663_7_gram65_run32_eq : (box11663_7_gram65_run0.bind (run row11663Orientation.signs 32 0x32b8b896b29682969286b38484b382b38493b463b2638263436192312130321064b96198b4639163816321636132436161302130321064b9639861988193816321634391603132b06130213096b893b860b863986198b896928681939183b2638163603232b0)) = box11663_7_gram65_run32 := by decide +kernel

private def box11663_7_gram65_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_7_gram65_run32.bind (run row11663Orientation.signs 19 0x32b8b896b29682969286b38484b382b38493b463b2638263436192312130321064b96198b463))).map Grid.toRows)
private def box11663_7_gram65_run64 : Option (Grid 12) := box11663_7_gram65_run64Rows.map Grid.ofRows
private theorem box11663_7_gram65_run64_eq : (box11663_7_gram65_run32.bind (run row11663Orientation.signs 19 0x32b8b896b29682969286b38484b382b38493b463b2638263436192312130321064b96198b463)) = box11663_7_gram65_run64 := by decide +kernel

private theorem box11663_7_gram65_run : box11663_7_gram51_right.bind (run row11663Orientation.signs 83 0x32b8b896b29682969286b38484b382b38493b463b2638263436192312130321064b96198b4639163816321636132436161302130321064b9639861988193816321634391603132b06130213096b893b860b863986198b896928681939183b2638163603232b0613096b893b860b86398b896b263603232b096b893b86398b896b26332b096b893b86398b896b263326096b893b860b86398b896603296b893b893b6b89696b8) = box11663_7_gram65_run64 :=
  run_from_eq row11663Orientation.signs 32 51 0x32b8b896b29682969286b38484b382b38493b463b2638263436192312130321064b96198b4639163816321636132436161302130321064b9639861988193816321634391603132b06130213096b893b860b863986198b896928681939183b2638163603232b0613096b893b860b86398b896b263603232b096b893b86398b896b26332b096b893b86398b896b263326096b893b860b86398b896603296b893b893b6b89696b8 box11663_7_gram65_run0_eq (run_from_eq row11663Orientation.signs 32 19 0x32b8b896b29682969286b38484b382b38493b463b2638263436192312130321064b96198b4639163816321636132436161302130321064b9639861988193816321634391603132b06130213096b893b860b863986198b896928681939183b2638163603232b0 box11663_7_gram65_run32_eq (box11663_7_gram65_run64_eq))

def box11663_7_gram65 : Tree 12 := .close 83 0x32b8b896b29682969286b38484b382b38493b463b2638263436192312130321064b96198b4639163816321636132436161302130321064b9639861988193816321634391603132b06130213096b893b860b863986198b896928681939183b2638163603232b0613096b893b860b86398b896b263603232b096b893b86398b896b26332b096b893b86398b896b263326096b893b860b86398b896603296b893b893b6b89696b8
private theorem box11663_7_gram65_checked : box11663_7_gram65.checkToFrom row11663Orientation.signs (fun _ => false) box11663_7_gram51_right = true :=
  Tree.checkToFrom_close_eq box11663_7_gram65_run (by decide +kernel)

def box11663_7_gram51 : Tree 12 := .split 0 0x0 8 11 (-67545793703079) box11663_7_gram52 box11663_7_gram65
theorem box11663_7_gram51_checked : box11663_7_gram51.checkToFrom row11663Orientation.signs (fun _ => false) box11663_7_gram50_left = true :=
  Tree.checkToFrom_split_eq box11663_7_gram51_run box11663_7_gram51_left_eq box11663_7_gram51_right_eq box11663_7_gram52_checked box11663_7_gram65_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
