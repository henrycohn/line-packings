module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11663Box01.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11663Box01.Bounds

/-! # Gram checks for row 11663 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box11663_1_gram49_run : box11663_1_gram29_right.bind (run row11663Orientation.signs 0 0x0) = box11663_1_gram29_right :=
  run_from_zero row11663Orientation.signs 0 box11663_1_gram29_right

private def box11663_1_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_1_gram29_right 0 0 0 11 (126506814609015) false).map Grid.toRows)
private def box11663_1_gram49_left : Option (Grid 12) := box11663_1_gram49_leftRows.map Grid.ofRows
private theorem box11663_1_gram49_left_eq : splitChild? row11663Orientation.signs box11663_1_gram29_right 0 0 0 11 (126506814609015) false = box11663_1_gram49_left := by decide +kernel

private def box11663_1_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_1_gram29_right 0 0 0 11 (126506814609015) true).map Grid.toRows)
private def box11663_1_gram49_right : Option (Grid 12) := box11663_1_gram49_rightRows.map Grid.ofRows
private theorem box11663_1_gram49_right_eq : splitChild? row11663Orientation.signs box11663_1_gram29_right 0 0 0 11 (126506814609015) true = box11663_1_gram49_right := by decide +kernel

private theorem box11663_1_gram50_run : box11663_1_gram49_left.bind (run row11663Orientation.signs 0 0x0) = box11663_1_gram49_left :=
  run_from_zero row11663Orientation.signs 0 box11663_1_gram49_left

private def box11663_1_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_1_gram49_left 0 0 8 11 (-62142239410325) false).map Grid.toRows)
private def box11663_1_gram50_left : Option (Grid 12) := box11663_1_gram50_leftRows.map Grid.ofRows
private theorem box11663_1_gram50_left_eq : splitChild? row11663Orientation.signs box11663_1_gram49_left 0 0 8 11 (-62142239410325) false = box11663_1_gram50_left := by decide +kernel

private def box11663_1_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_1_gram49_left 0 0 8 11 (-62142239410325) true).map Grid.toRows)
private def box11663_1_gram50_right : Option (Grid 12) := box11663_1_gram50_rightRows.map Grid.ofRows
private theorem box11663_1_gram50_right_eq : splitChild? row11663Orientation.signs box11663_1_gram49_left 0 0 8 11 (-62142239410325) true = box11663_1_gram50_right := by decide +kernel

private def box11663_1_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_1_gram50_left.bind (run row11663Orientation.signs 1 0x96b8))).map Grid.toRows)
private def box11663_1_gram51_run0 : Option (Grid 12) := box11663_1_gram51_run0Rows.map Grid.ofRows
private theorem box11663_1_gram51_run0_eq : (box11663_1_gram50_left.bind (run row11663Orientation.signs 1 0x96b8)) = box11663_1_gram51_run0 := by decide +kernel

private theorem box11663_1_gram51_run : box11663_1_gram50_left.bind (run row11663Orientation.signs 1 0x96b8) = box11663_1_gram51_run0 :=
  box11663_1_gram51_run0_eq

private def box11663_1_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_1_gram51_run0 0 0 3 11 (62142239410324) false).map Grid.toRows)
private def box11663_1_gram51_left : Option (Grid 12) := box11663_1_gram51_leftRows.map Grid.ofRows
private theorem box11663_1_gram51_left_eq : splitChild? row11663Orientation.signs box11663_1_gram51_run0 0 0 3 11 (62142239410324) false = box11663_1_gram51_left := by decide +kernel

private def box11663_1_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_1_gram51_run0 0 0 3 11 (62142239410324) true).map Grid.toRows)
private def box11663_1_gram51_right : Option (Grid 12) := box11663_1_gram51_rightRows.map Grid.ofRows
private theorem box11663_1_gram51_right_eq : splitChild? row11663Orientation.signs box11663_1_gram51_run0 0 0 3 11 (62142239410324) true = box11663_1_gram51_right := by decide +kernel

private def box11663_1_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_1_gram51_left.bind (run row11663Orientation.signs 11 0xb26332b0b26332b0b26332b0b26332b0b263326060b3))).map Grid.toRows)
private def box11663_1_gram52_run0 : Option (Grid 12) := box11663_1_gram52_run0Rows.map Grid.ofRows
private theorem box11663_1_gram52_run0_eq : (box11663_1_gram51_left.bind (run row11663Orientation.signs 11 0xb26332b0b26332b0b26332b0b26332b0b263326060b3)) = box11663_1_gram52_run0 := by decide +kernel

private theorem box11663_1_gram52_run : box11663_1_gram51_left.bind (run row11663Orientation.signs 11 0xb26332b0b26332b0b26332b0b26332b0b263326060b3) = box11663_1_gram52_run0 :=
  box11663_1_gram52_run0_eq

private def box11663_1_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_1_gram52_run0 0 0 0 11 (87496844437333) false).map Grid.toRows)
private def box11663_1_gram52_left : Option (Grid 12) := box11663_1_gram52_leftRows.map Grid.ofRows
private theorem box11663_1_gram52_left_eq : splitChild? row11663Orientation.signs box11663_1_gram52_run0 0 0 0 11 (87496844437333) false = box11663_1_gram52_left := by decide +kernel

private def box11663_1_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_1_gram52_run0 0 0 0 11 (87496844437333) true).map Grid.toRows)
private def box11663_1_gram52_right : Option (Grid 12) := box11663_1_gram52_rightRows.map Grid.ofRows
private theorem box11663_1_gram52_right_eq : splitChild? row11663Orientation.signs box11663_1_gram52_run0 0 0 0 11 (87496844437333) true = box11663_1_gram52_right := by decide +kernel

private def box11663_1_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_1_gram52_left.bind (run row11663Orientation.signs 14 0x816332b02130b263613232b02130b26332b06130b263603232b0b130))).map Grid.toRows)
private def box11663_1_gram53_run0 : Option (Grid 12) := box11663_1_gram53_run0Rows.map Grid.ofRows
private theorem box11663_1_gram53_run0_eq : (box11663_1_gram52_left.bind (run row11663Orientation.signs 14 0x816332b02130b263613232b02130b26332b06130b263603232b0b130)) = box11663_1_gram53_run0 := by decide +kernel

private theorem box11663_1_gram53_run : box11663_1_gram52_left.bind (run row11663Orientation.signs 14 0x816332b02130b263613232b02130b26332b06130b263603232b0b130) = box11663_1_gram53_run0 :=
  box11663_1_gram53_run0_eq

private def box11663_1_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_1_gram53_run0 0 0 8 11 (-85872992000668) false).map Grid.toRows)
private def box11663_1_gram53_left : Option (Grid 12) := box11663_1_gram53_leftRows.map Grid.ofRows
private theorem box11663_1_gram53_left_eq : splitChild? row11663Orientation.signs box11663_1_gram53_run0 0 0 8 11 (-85872992000668) false = box11663_1_gram53_left := by decide +kernel

private def box11663_1_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_1_gram53_run0 0 0 8 11 (-85872992000668) true).map Grid.toRows)
private def box11663_1_gram53_right : Option (Grid 12) := box11663_1_gram53_rightRows.map Grid.ofRows
private theorem box11663_1_gram53_right_eq : splitChild? row11663Orientation.signs box11663_1_gram53_run0 0 0 8 11 (-85872992000668) true = box11663_1_gram53_right := by decide +kernel

private def box11663_1_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_1_gram53_left.bind (run row11663Orientation.signs 20 0x619881b681939132613293212130639861989286918382b032b093b893b6b28682b096b882b681b3))).map Grid.toRows)
private def box11663_1_gram54_run0 : Option (Grid 12) := box11663_1_gram54_run0Rows.map Grid.ofRows
private theorem box11663_1_gram54_run0_eq : (box11663_1_gram53_left.bind (run row11663Orientation.signs 20 0x619881b681939132613293212130639861989286918382b032b093b893b6b28682b096b882b681b3)) = box11663_1_gram54_run0 := by decide +kernel

private theorem box11663_1_gram54_run : box11663_1_gram53_left.bind (run row11663Orientation.signs 20 0x619881b681939132613293212130639861989286918382b032b093b893b6b28682b096b882b681b3) = box11663_1_gram54_run0 :=
  box11663_1_gram54_run0_eq

def box11663_1_gram54 : Tree 12 := .close 20 0x619881b681939132613293212130639861989286918382b032b093b893b6b28682b096b882b681b3
private theorem box11663_1_gram54_checked : box11663_1_gram54.checkToFrom row11663Orientation.signs (fun _ => false) box11663_1_gram53_left = true :=
  Tree.checkToFrom_close_eq box11663_1_gram54_run (by decide +kernel)

private def box11663_1_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_1_gram53_right.bind (run row11663Orientation.signs 17 0x923193212130321021b991b6923161b921b961989132918393b893b6928696b882b3))).map Grid.toRows)
private def box11663_1_gram55_run0 : Option (Grid 12) := box11663_1_gram55_run0Rows.map Grid.ofRows
private theorem box11663_1_gram55_run0_eq : (box11663_1_gram53_right.bind (run row11663Orientation.signs 17 0x923193212130321021b991b6923161b921b961989132918393b893b6928696b882b3)) = box11663_1_gram55_run0 := by decide +kernel

private theorem box11663_1_gram55_run : box11663_1_gram53_right.bind (run row11663Orientation.signs 17 0x923193212130321021b991b6923161b921b961989132918393b893b6928696b882b3) = box11663_1_gram55_run0 :=
  box11663_1_gram55_run0_eq

def box11663_1_gram55 : Tree 12 := .close 17 0x923193212130321021b991b6923161b921b961989132918393b893b6928696b882b3
private theorem box11663_1_gram55_checked : box11663_1_gram55.checkToFrom row11663Orientation.signs (fun _ => false) box11663_1_gram53_right = true :=
  Tree.checkToFrom_close_eq box11663_1_gram55_run (by decide +kernel)

def box11663_1_gram53 : Tree 12 := .split 14 0x816332b02130b263613232b02130b26332b06130b263603232b0b130 8 11 (-85872992000668) box11663_1_gram54 box11663_1_gram55
private theorem box11663_1_gram53_checked : box11663_1_gram53.checkToFrom row11663Orientation.signs (fun _ => false) box11663_1_gram52_left = true :=
  Tree.checkToFrom_split_eq box11663_1_gram53_run box11663_1_gram53_left_eq box11663_1_gram53_right_eq box11663_1_gram54_checked box11663_1_gram55_checked

private def box11663_1_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_1_gram52_right.bind (run row11663Orientation.signs 32 0x21b992b891b821b8b19892b682b6b28682b39183b832b132813232b02130b32093b682b682b3b26381b2b83232b0b230b1302130b32082b682b3b26332b0b230b320b26332b0b230))).map Grid.toRows)
private def box11663_1_gram56_run0 : Option (Grid 12) := box11663_1_gram56_run0Rows.map Grid.ofRows
private theorem box11663_1_gram56_run0_eq : (box11663_1_gram52_right.bind (run row11663Orientation.signs 32 0x21b992b891b821b8b19892b682b6b28682b39183b832b132813232b02130b32093b682b682b3b26381b2b83232b0b230b1302130b32082b682b3b26332b0b230b320b26332b0b230)) = box11663_1_gram56_run0 := by decide +kernel

private def box11663_1_gram56_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_1_gram56_run0.bind (run row11663Orientation.signs 4 0x21b992b891b821b8))).map Grid.toRows)
private def box11663_1_gram56_run32 : Option (Grid 12) := box11663_1_gram56_run32Rows.map Grid.ofRows
private theorem box11663_1_gram56_run32_eq : (box11663_1_gram56_run0.bind (run row11663Orientation.signs 4 0x21b992b891b821b8)) = box11663_1_gram56_run32 := by decide +kernel

private theorem box11663_1_gram56_run : box11663_1_gram52_right.bind (run row11663Orientation.signs 36 0x21b992b891b821b8b19892b682b6b28682b39183b832b132813232b02130b32093b682b682b3b26381b2b83232b0b230b1302130b32082b682b3b26332b0b230b320b26332b0b230) = box11663_1_gram56_run32 :=
  run_from_eq row11663Orientation.signs 32 4 0x21b992b891b821b8b19892b682b6b28682b39183b832b132813232b02130b32093b682b682b3b26381b2b83232b0b230b1302130b32082b682b3b26332b0b230b320b26332b0b230 box11663_1_gram56_run0_eq (box11663_1_gram56_run32_eq)

def box11663_1_gram56 : Tree 12 := .close 36 0x21b992b891b821b8b19892b682b6b28682b39183b832b132813232b02130b32093b682b682b3b26381b2b83232b0b230b1302130b32082b682b3b26332b0b230b320b26332b0b230
private theorem box11663_1_gram56_checked : box11663_1_gram56.checkToFrom row11663Orientation.signs (fun _ => false) box11663_1_gram52_right = true :=
  Tree.checkToFrom_close_eq box11663_1_gram56_run (by decide +kernel)

def box11663_1_gram52 : Tree 12 := .split 11 0xb26332b0b26332b0b26332b0b26332b0b263326060b3 0 11 (87496844437333) box11663_1_gram53 box11663_1_gram56
private theorem box11663_1_gram52_checked : box11663_1_gram52.checkToFrom row11663Orientation.signs (fun _ => false) box11663_1_gram51_left = true :=
  Tree.checkToFrom_split_eq box11663_1_gram52_run box11663_1_gram52_left_eq box11663_1_gram52_right_eq box11663_1_gram53_checked box11663_1_gram56_checked

private def box11663_1_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_1_gram51_right.bind (run row11663Orientation.signs 2 0x82b6b263))).map Grid.toRows)
private def box11663_1_gram57_run0 : Option (Grid 12) := box11663_1_gram57_run0Rows.map Grid.ofRows
private theorem box11663_1_gram57_run0_eq : (box11663_1_gram51_right.bind (run row11663Orientation.signs 2 0x82b6b263)) = box11663_1_gram57_run0 := by decide +kernel

private theorem box11663_1_gram57_run : box11663_1_gram51_right.bind (run row11663Orientation.signs 2 0x82b6b263) = box11663_1_gram57_run0 :=
  box11663_1_gram57_run0_eq

private def box11663_1_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_1_gram57_run0 0 0 0 11 (87496844437333) false).map Grid.toRows)
private def box11663_1_gram57_left : Option (Grid 12) := box11663_1_gram57_leftRows.map Grid.ofRows
private theorem box11663_1_gram57_left_eq : splitChild? row11663Orientation.signs box11663_1_gram57_run0 0 0 0 11 (87496844437333) false = box11663_1_gram57_left := by decide +kernel

private def box11663_1_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_1_gram57_run0 0 0 0 11 (87496844437333) true).map Grid.toRows)
private def box11663_1_gram57_right : Option (Grid 12) := box11663_1_gram57_rightRows.map Grid.ofRows
private theorem box11663_1_gram57_right_eq : splitChild? row11663Orientation.signs box11663_1_gram57_run0 0 0 0 11 (87496844437333) true = box11663_1_gram57_right := by decide +kernel

private def box11663_1_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_1_gram57_left.bind (run row11663Orientation.signs 5 0x9380326090b860b890b6))).map Grid.toRows)
private def box11663_1_gram58_run0 : Option (Grid 12) := box11663_1_gram58_run0Rows.map Grid.ofRows
private theorem box11663_1_gram58_run0_eq : (box11663_1_gram57_left.bind (run row11663Orientation.signs 5 0x9380326090b860b890b6)) = box11663_1_gram58_run0 := by decide +kernel

private theorem box11663_1_gram58_run : box11663_1_gram57_left.bind (run row11663Orientation.signs 5 0x9380326090b860b890b6) = box11663_1_gram58_run0 :=
  box11663_1_gram58_run0_eq

private def box11663_1_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_1_gram58_run0 0 0 3 11 (85872992000666) false).map Grid.toRows)
private def box11663_1_gram58_left : Option (Grid 12) := box11663_1_gram58_leftRows.map Grid.ofRows
private theorem box11663_1_gram58_left_eq : splitChild? row11663Orientation.signs box11663_1_gram58_run0 0 0 3 11 (85872992000666) false = box11663_1_gram58_left := by decide +kernel

private def box11663_1_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_1_gram58_run0 0 0 3 11 (85872992000666) true).map Grid.toRows)
private def box11663_1_gram58_right : Option (Grid 12) := box11663_1_gram58_rightRows.map Grid.ofRows
private theorem box11663_1_gram58_right_eq : splitChild? row11663Orientation.signs box11663_1_gram58_run0 0 0 3 11 (85872992000666) true = box11663_1_gram58_right := by decide +kernel

private def box11663_1_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_1_gram58_left.bind (run row11663Orientation.signs 22 0xb28682b0b28682b0b28682b0b28682b072b0b26332b0b26332b0b26332b0b26332b081b361b370b3b263b130))).map Grid.toRows)
private def box11663_1_gram59_run0 : Option (Grid 12) := box11663_1_gram59_run0Rows.map Grid.ofRows
private theorem box11663_1_gram59_run0_eq : (box11663_1_gram58_left.bind (run row11663Orientation.signs 22 0xb28682b0b28682b0b28682b0b28682b072b0b26332b0b26332b0b26332b0b26332b081b361b370b3b263b130)) = box11663_1_gram59_run0 := by decide +kernel

private theorem box11663_1_gram59_run : box11663_1_gram58_left.bind (run row11663Orientation.signs 22 0xb28682b0b28682b0b28682b0b28682b072b0b26332b0b26332b0b26332b0b26332b081b361b370b3b263b130) = box11663_1_gram59_run0 :=
  box11663_1_gram59_run0_eq

private def box11663_1_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_1_gram59_run0 0 0 8 11 (-85872992000668) false).map Grid.toRows)
private def box11663_1_gram59_left : Option (Grid 12) := box11663_1_gram59_leftRows.map Grid.ofRows
private theorem box11663_1_gram59_left_eq : splitChild? row11663Orientation.signs box11663_1_gram59_run0 0 0 8 11 (-85872992000668) false = box11663_1_gram59_left := by decide +kernel

private def box11663_1_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_1_gram59_run0 0 0 8 11 (-85872992000668) true).map Grid.toRows)
private def box11663_1_gram59_right : Option (Grid 12) := box11663_1_gram59_rightRows.map Grid.ofRows
private theorem box11663_1_gram59_right_eq : splitChild? row11663Orientation.signs box11663_1_gram59_run0 0 0 8 11 (-85872992000668) true = box11663_1_gram59_right := by decide +kernel

private def box11663_1_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_1_gram59_left.bind (run row11663Orientation.signs 24 0xb192913292319380213090b880b692869183603282b032b0938096b893b890b860b882b680b6b28681b3603282b032b0))).map Grid.toRows)
private def box11663_1_gram60_run0 : Option (Grid 12) := box11663_1_gram60_run0Rows.map Grid.ofRows
private theorem box11663_1_gram60_run0_eq : (box11663_1_gram59_left.bind (run row11663Orientation.signs 24 0xb192913292319380213090b880b692869183603282b032b0938096b893b890b860b882b680b6b28681b3603282b032b0)) = box11663_1_gram60_run0 := by decide +kernel

private theorem box11663_1_gram60_run : box11663_1_gram59_left.bind (run row11663Orientation.signs 24 0xb192913292319380213090b880b692869183603282b032b0938096b893b890b860b882b680b6b28681b3603282b032b0) = box11663_1_gram60_run0 :=
  box11663_1_gram60_run0_eq

def box11663_1_gram60 : Tree 12 := .close 24 0xb192913292319380213090b880b692869183603282b032b0938096b893b890b860b882b680b6b28681b3603282b032b0
private theorem box11663_1_gram60_checked : box11663_1_gram60.checkToFrom row11663Orientation.signs (fun _ => false) box11663_1_gram59_left = true :=
  Tree.checkToFrom_close_eq box11663_1_gram60_run (by decide +kernel)

private def box11663_1_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_1_gram59_right.bind (run row11663Orientation.signs 26 0x61b96198b1929132613292319130213093b893b69286917282b032b09780213096b863b892b890b8b286928687b387b082b032b0))).map Grid.toRows)
private def box11663_1_gram61_run0 : Option (Grid 12) := box11663_1_gram61_run0Rows.map Grid.ofRows
private theorem box11663_1_gram61_run0_eq : (box11663_1_gram59_right.bind (run row11663Orientation.signs 26 0x61b96198b1929132613292319130213093b893b69286917282b032b09780213096b863b892b890b8b286928687b387b082b032b0)) = box11663_1_gram61_run0 := by decide +kernel

private theorem box11663_1_gram61_run : box11663_1_gram59_right.bind (run row11663Orientation.signs 26 0x61b96198b1929132613292319130213093b893b69286917282b032b09780213096b863b892b890b8b286928687b387b082b032b0) = box11663_1_gram61_run0 :=
  box11663_1_gram61_run0_eq

def box11663_1_gram61 : Tree 12 := .close 26 0x61b96198b1929132613292319130213093b893b69286917282b032b09780213096b863b892b890b8b286928687b387b082b032b0
private theorem box11663_1_gram61_checked : box11663_1_gram61.checkToFrom row11663Orientation.signs (fun _ => false) box11663_1_gram59_right = true :=
  Tree.checkToFrom_close_eq box11663_1_gram61_run (by decide +kernel)

def box11663_1_gram59 : Tree 12 := .split 22 0xb28682b0b28682b0b28682b0b28682b072b0b26332b0b26332b0b26332b0b26332b081b361b370b3b263b130 8 11 (-85872992000668) box11663_1_gram60 box11663_1_gram61
private theorem box11663_1_gram59_checked : box11663_1_gram59.checkToFrom row11663Orientation.signs (fun _ => false) box11663_1_gram58_left = true :=
  Tree.checkToFrom_split_eq box11663_1_gram59_run box11663_1_gram59_left_eq box11663_1_gram59_right_eq box11663_1_gram60_checked box11663_1_gram61_checked

private def box11663_1_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_1_gram58_right.bind (run row11663Orientation.signs 32 0x761061b991b8b198619881b9b19891b66032326081b96198609891b67183903193806170873081b9619891b69183718390837083603293806170873093b890b860b8619887b376b391b381b380b370b3b130))).map Grid.toRows)
private def box11663_1_gram62_run0 : Option (Grid 12) := box11663_1_gram62_run0Rows.map Grid.ofRows
private theorem box11663_1_gram62_run0_eq : (box11663_1_gram58_right.bind (run row11663Orientation.signs 32 0x761061b991b8b198619881b9b19891b66032326081b96198609891b67183903193806170873081b9619891b69183718390837083603293806170873093b890b860b8619887b376b391b381b380b370b3b130)) = box11663_1_gram62_run0 := by decide +kernel

private def box11663_1_gram62_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_1_gram62_run0.bind (run row11663Orientation.signs 9 0x761061b991b8b198619881b9b19891b66032))).map Grid.toRows)
private def box11663_1_gram62_run32 : Option (Grid 12) := box11663_1_gram62_run32Rows.map Grid.ofRows
private theorem box11663_1_gram62_run32_eq : (box11663_1_gram62_run0.bind (run row11663Orientation.signs 9 0x761061b991b8b198619881b9b19891b66032)) = box11663_1_gram62_run32 := by decide +kernel

private theorem box11663_1_gram62_run : box11663_1_gram58_right.bind (run row11663Orientation.signs 41 0x761061b991b8b198619881b9b19891b66032326081b96198609891b67183903193806170873081b9619891b69183718390837083603293806170873093b890b860b8619887b376b391b381b380b370b3b130) = box11663_1_gram62_run32 :=
  run_from_eq row11663Orientation.signs 32 9 0x761061b991b8b198619881b9b19891b66032326081b96198609891b67183903193806170873081b9619891b69183718390837083603293806170873093b890b860b8619887b376b391b381b380b370b3b130 box11663_1_gram62_run0_eq (box11663_1_gram62_run32_eq)

def box11663_1_gram62 : Tree 12 := .close 41 0x761061b991b8b198619881b9b19891b66032326081b96198609891b67183903193806170873081b9619891b69183718390837083603293806170873093b890b860b8619887b376b391b381b380b370b3b130
private theorem box11663_1_gram62_checked : box11663_1_gram62.checkToFrom row11663Orientation.signs (fun _ => false) box11663_1_gram58_right = true :=
  Tree.checkToFrom_close_eq box11663_1_gram62_run (by decide +kernel)

def box11663_1_gram58 : Tree 12 := .split 5 0x9380326090b860b890b6 3 11 (85872992000666) box11663_1_gram59 box11663_1_gram62
private theorem box11663_1_gram58_checked : box11663_1_gram58.checkToFrom row11663Orientation.signs (fun _ => false) box11663_1_gram57_left = true :=
  Tree.checkToFrom_split_eq box11663_1_gram58_run box11663_1_gram58_left_eq box11663_1_gram58_right_eq box11663_1_gram59_checked box11663_1_gram62_checked

private def box11663_1_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_1_gram57_right.bind (run row11663Orientation.signs 11 0xb26332b0b26332b0b26332b090b670b360b3b26332b0))).map Grid.toRows)
private def box11663_1_gram63_run0 : Option (Grid 12) := box11663_1_gram63_run0Rows.map Grid.ofRows
private theorem box11663_1_gram63_run0_eq : (box11663_1_gram57_right.bind (run row11663Orientation.signs 11 0xb26332b0b26332b0b26332b090b670b360b3b26332b0)) = box11663_1_gram63_run0 := by decide +kernel

private theorem box11663_1_gram63_run : box11663_1_gram57_right.bind (run row11663Orientation.signs 11 0xb26332b0b26332b0b26332b090b670b360b3b26332b0) = box11663_1_gram63_run0 :=
  box11663_1_gram63_run0_eq

private def box11663_1_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_1_gram63_run0 0 0 3 11 (85872992000666) false).map Grid.toRows)
private def box11663_1_gram63_left : Option (Grid 12) := box11663_1_gram63_leftRows.map Grid.ofRows
private theorem box11663_1_gram63_left_eq : splitChild? row11663Orientation.signs box11663_1_gram63_run0 0 0 3 11 (85872992000666) false = box11663_1_gram63_left := by decide +kernel

private def box11663_1_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_1_gram63_run0 0 0 3 11 (85872992000666) true).map Grid.toRows)
private def box11663_1_gram63_right : Option (Grid 12) := box11663_1_gram63_rightRows.map Grid.ofRows
private theorem box11663_1_gram63_right_eq : splitChild? row11663Orientation.signs box11663_1_gram63_run0 0 0 3 11 (85872992000666) true = box11663_1_gram63_right := by decide +kernel

private def box11663_1_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_1_gram63_left.bind (run row11663Orientation.signs 14 0x213032b080b672b3b263603232b082b670b3b26372b032b0b230b130))).map Grid.toRows)
private def box11663_1_gram64_run0 : Option (Grid 12) := box11663_1_gram64_run0Rows.map Grid.ofRows
private theorem box11663_1_gram64_run0_eq : (box11663_1_gram63_left.bind (run row11663Orientation.signs 14 0x213032b080b672b3b263603232b082b670b3b26372b032b0b230b130)) = box11663_1_gram64_run0 := by decide +kernel

private theorem box11663_1_gram64_run : box11663_1_gram63_left.bind (run row11663Orientation.signs 14 0x213032b080b672b3b263603232b082b670b3b26372b032b0b230b130) = box11663_1_gram64_run0 :=
  box11663_1_gram64_run0_eq

private def box11663_1_gram64_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_1_gram64_run0 0 0 8 11 (-85872992000668) false).map Grid.toRows)
private def box11663_1_gram64_left : Option (Grid 12) := box11663_1_gram64_leftRows.map Grid.ofRows
private theorem box11663_1_gram64_left_eq : splitChild? row11663Orientation.signs box11663_1_gram64_run0 0 0 8 11 (-85872992000668) false = box11663_1_gram64_left := by decide +kernel

private def box11663_1_gram64_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_1_gram64_run0 0 0 8 11 (-85872992000668) true).map Grid.toRows)
private def box11663_1_gram64_right : Option (Grid 12) := box11663_1_gram64_rightRows.map Grid.ofRows
private theorem box11663_1_gram64_right_eq : splitChild? row11663Orientation.signs box11663_1_gram64_run0 0 0 8 11 (-85872992000668) true = box11663_1_gram64_right := by decide +kernel

private def box11663_1_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_1_gram64_left.bind (run row11663Orientation.signs 13 0x61b991b8b19861989183613293808130613096b890b880b681b3))).map Grid.toRows)
private def box11663_1_gram65_run0 : Option (Grid 12) := box11663_1_gram65_run0Rows.map Grid.ofRows
private theorem box11663_1_gram65_run0_eq : (box11663_1_gram64_left.bind (run row11663Orientation.signs 13 0x61b991b8b19861989183613293808130613096b890b880b681b3)) = box11663_1_gram65_run0 := by decide +kernel

private theorem box11663_1_gram65_run : box11663_1_gram64_left.bind (run row11663Orientation.signs 13 0x61b991b8b19861989183613293808130613096b890b880b681b3) = box11663_1_gram65_run0 :=
  box11663_1_gram65_run0_eq

def box11663_1_gram65 : Tree 12 := .close 13 0x61b991b8b19861989183613293808130613096b890b880b681b3
private theorem box11663_1_gram65_checked : box11663_1_gram65.checkToFrom row11663Orientation.signs (fun _ => false) box11663_1_gram64_left = true :=
  Tree.checkToFrom_close_eq box11663_1_gram65_run (by decide +kernel)

private def box11663_1_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_1_gram64_right.bind (run row11663Orientation.signs 19 0x96323291923193216398913293b893b6928682b3b2639172978096b863b890b8928682b387b0))).map Grid.toRows)
private def box11663_1_gram66_run0 : Option (Grid 12) := box11663_1_gram66_run0Rows.map Grid.ofRows
private theorem box11663_1_gram66_run0_eq : (box11663_1_gram64_right.bind (run row11663Orientation.signs 19 0x96323291923193216398913293b893b6928682b3b2639172978096b863b890b8928682b387b0)) = box11663_1_gram66_run0 := by decide +kernel

private theorem box11663_1_gram66_run : box11663_1_gram64_right.bind (run row11663Orientation.signs 19 0x96323291923193216398913293b893b6928682b3b2639172978096b863b890b8928682b387b0) = box11663_1_gram66_run0 :=
  box11663_1_gram66_run0_eq

def box11663_1_gram66 : Tree 12 := .close 19 0x96323291923193216398913293b893b6928682b3b2639172978096b863b890b8928682b387b0
private theorem box11663_1_gram66_checked : box11663_1_gram66.checkToFrom row11663Orientation.signs (fun _ => false) box11663_1_gram64_right = true :=
  Tree.checkToFrom_close_eq box11663_1_gram66_run (by decide +kernel)

def box11663_1_gram64 : Tree 12 := .split 14 0x213032b080b672b3b263603232b082b670b3b26372b032b0b230b130 8 11 (-85872992000668) box11663_1_gram65 box11663_1_gram66
private theorem box11663_1_gram64_checked : box11663_1_gram64.checkToFrom row11663Orientation.signs (fun _ => false) box11663_1_gram63_left = true :=
  Tree.checkToFrom_split_eq box11663_1_gram64_run box11663_1_gram64_left_eq box11663_1_gram64_right_eq box11663_1_gram65_checked box11663_1_gram66_checked

private def box11663_1_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_1_gram63_right.bind (run row11663Orientation.signs 4 0x82b6b26332b0b130))).map Grid.toRows)
private def box11663_1_gram67_run0 : Option (Grid 12) := box11663_1_gram67_run0Rows.map Grid.ofRows
private theorem box11663_1_gram67_run0_eq : (box11663_1_gram63_right.bind (run row11663Orientation.signs 4 0x82b6b26332b0b130)) = box11663_1_gram67_run0 := by decide +kernel

private theorem box11663_1_gram67_run : box11663_1_gram63_right.bind (run row11663Orientation.signs 4 0x82b6b26332b0b130) = box11663_1_gram67_run0 :=
  box11663_1_gram67_run0_eq

private def box11663_1_gram67_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_1_gram67_run0 0 0 8 11 (-85872992000668) false).map Grid.toRows)
private def box11663_1_gram67_left : Option (Grid 12) := box11663_1_gram67_leftRows.map Grid.ofRows
private theorem box11663_1_gram67_left_eq : splitChild? row11663Orientation.signs box11663_1_gram67_run0 0 0 8 11 (-85872992000668) false = box11663_1_gram67_left := by decide +kernel

private def box11663_1_gram67_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_1_gram67_run0 0 0 8 11 (-85872992000668) true).map Grid.toRows)
private def box11663_1_gram67_right : Option (Grid 12) := box11663_1_gram67_rightRows.map Grid.ofRows
private theorem box11663_1_gram67_right_eq : splitChild? row11663Orientation.signs box11663_1_gram67_run0 0 0 8 11 (-85872992000668) true = box11663_1_gram67_right := by decide +kernel

private def box11663_1_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_1_gram67_left.bind (run row11663Orientation.signs 32 0x80b9b086603290318031932132b09380213081b991b821b890b8b19880b6b2869286b08691839083603282b032b09380813096b893b890b860b882b680b6b28681b3603282b032b0))).map Grid.toRows)
private def box11663_1_gram68_run0 : Option (Grid 12) := box11663_1_gram68_run0Rows.map Grid.ofRows
private theorem box11663_1_gram68_run0_eq : (box11663_1_gram67_left.bind (run row11663Orientation.signs 32 0x80b9b086603290318031932132b09380213081b991b821b890b8b19880b6b2869286b08691839083603282b032b09380813096b893b890b860b882b680b6b28681b3603282b032b0)) = box11663_1_gram68_run0 := by decide +kernel

private def box11663_1_gram68_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_1_gram68_run0.bind (run row11663Orientation.signs 4 0x80b9b08660329031))).map Grid.toRows)
private def box11663_1_gram68_run32 : Option (Grid 12) := box11663_1_gram68_run32Rows.map Grid.ofRows
private theorem box11663_1_gram68_run32_eq : (box11663_1_gram68_run0.bind (run row11663Orientation.signs 4 0x80b9b08660329031)) = box11663_1_gram68_run32 := by decide +kernel

private theorem box11663_1_gram68_run : box11663_1_gram67_left.bind (run row11663Orientation.signs 36 0x80b9b086603290318031932132b09380213081b991b821b890b8b19880b6b2869286b08691839083603282b032b09380813096b893b890b860b882b680b6b28681b3603282b032b0) = box11663_1_gram68_run32 :=
  run_from_eq row11663Orientation.signs 32 4 0x80b9b086603290318031932132b09380213081b991b821b890b8b19880b6b2869286b08691839083603282b032b09380813096b893b890b860b882b680b6b28681b3603282b032b0 box11663_1_gram68_run0_eq (box11663_1_gram68_run32_eq)

def box11663_1_gram68 : Tree 12 := .close 36 0x80b9b086603290318031932132b09380213081b991b821b890b8b19880b6b2869286b08691839083603282b032b09380813096b893b890b860b882b680b6b28681b3603282b032b0
private theorem box11663_1_gram68_checked : box11663_1_gram68.checkToFrom row11663Orientation.signs (fun _ => false) box11663_1_gram67_left = true :=
  Tree.checkToFrom_close_eq box11663_1_gram68_run (by decide +kernel)

private def box11663_1_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_1_gram67_right.bind (run row11663Orientation.signs 10 0xb286928682b0b28682b096b893b863b8b28682b0))).map Grid.toRows)
private def box11663_1_gram69_run0 : Option (Grid 12) := box11663_1_gram69_run0Rows.map Grid.ofRows
private theorem box11663_1_gram69_run0_eq : (box11663_1_gram67_right.bind (run row11663Orientation.signs 10 0xb286928682b0b28682b096b893b863b8b28682b0)) = box11663_1_gram69_run0 := by decide +kernel

private theorem box11663_1_gram69_run : box11663_1_gram67_right.bind (run row11663Orientation.signs 10 0xb286928682b0b28682b096b893b863b8b28682b0) = box11663_1_gram69_run0 :=
  box11663_1_gram69_run0_eq

private def box11663_1_gram69_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_1_gram69_run0 0 0 0 11 (107001829523174) false).map Grid.toRows)
private def box11663_1_gram69_left : Option (Grid 12) := box11663_1_gram69_leftRows.map Grid.ofRows
private theorem box11663_1_gram69_left_eq : splitChild? row11663Orientation.signs box11663_1_gram69_run0 0 0 0 11 (107001829523174) false = box11663_1_gram69_left := by decide +kernel

private def box11663_1_gram69_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_1_gram69_run0 0 0 0 11 (107001829523174) true).map Grid.toRows)
private def box11663_1_gram69_right : Option (Grid 12) := box11663_1_gram69_rightRows.map Grid.ofRows
private theorem box11663_1_gram69_right_eq : splitChild? row11663Orientation.signs box11663_1_gram69_run0 0 0 0 11 (107001829523174) true = box11663_1_gram69_right := by decide +kernel

private def box11663_1_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_1_gram69_left.bind (run row11663Orientation.signs 23 0x761061b9619891326032932176b032b09380213090b860b880b6b286928681b370b39132603282b032b0b1302130))).map Grid.toRows)
private def box11663_1_gram70_run0 : Option (Grid 12) := box11663_1_gram70_run0Rows.map Grid.ofRows
private theorem box11663_1_gram70_run0_eq : (box11663_1_gram69_left.bind (run row11663Orientation.signs 23 0x761061b9619891326032932176b032b09380213090b860b880b6b286928681b370b39132603282b032b0b1302130)) = box11663_1_gram70_run0 := by decide +kernel

private theorem box11663_1_gram70_run : box11663_1_gram69_left.bind (run row11663Orientation.signs 23 0x761061b9619891326032932176b032b09380213090b860b880b6b286928681b370b39132603282b032b0b1302130) = box11663_1_gram70_run0 :=
  box11663_1_gram70_run0_eq

def box11663_1_gram70 : Tree 12 := .close 23 0x761061b9619891326032932176b032b09380213090b860b880b6b286928681b370b39132603282b032b0b1302130
private theorem box11663_1_gram70_checked : box11663_1_gram70.checkToFrom row11663Orientation.signs (fun _ => false) box11663_1_gram69_left = true :=
  Tree.checkToFrom_close_eq box11663_1_gram70_run (by decide +kernel)

private def box11663_1_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_1_gram69_right.bind (run row11663Orientation.signs 27 0x306160316321213061b991b8619891326132932132b093808130213061b890b880b6b286928681b39132603282b032b0b230b1302130))).map Grid.toRows)
private def box11663_1_gram71_run0 : Option (Grid 12) := box11663_1_gram71_run0Rows.map Grid.ofRows
private theorem box11663_1_gram71_run0_eq : (box11663_1_gram69_right.bind (run row11663Orientation.signs 27 0x306160316321213061b991b8619891326132932132b093808130213061b890b880b6b286928681b39132603282b032b0b230b1302130)) = box11663_1_gram71_run0 := by decide +kernel

private theorem box11663_1_gram71_run : box11663_1_gram69_right.bind (run row11663Orientation.signs 27 0x306160316321213061b991b8619891326132932132b093808130213061b890b880b6b286928681b39132603282b032b0b230b1302130) = box11663_1_gram71_run0 :=
  box11663_1_gram71_run0_eq

def box11663_1_gram71 : Tree 12 := .close 27 0x306160316321213061b991b8619891326132932132b093808130213061b890b880b6b286928681b39132603282b032b0b230b1302130
private theorem box11663_1_gram71_checked : box11663_1_gram71.checkToFrom row11663Orientation.signs (fun _ => false) box11663_1_gram69_right = true :=
  Tree.checkToFrom_close_eq box11663_1_gram71_run (by decide +kernel)

def box11663_1_gram69 : Tree 12 := .split 10 0xb286928682b0b28682b096b893b863b8b28682b0 0 11 (107001829523174) box11663_1_gram70 box11663_1_gram71
private theorem box11663_1_gram69_checked : box11663_1_gram69.checkToFrom row11663Orientation.signs (fun _ => false) box11663_1_gram67_right = true :=
  Tree.checkToFrom_split_eq box11663_1_gram69_run box11663_1_gram69_left_eq box11663_1_gram69_right_eq box11663_1_gram70_checked box11663_1_gram71_checked

def box11663_1_gram67 : Tree 12 := .split 4 0x82b6b26332b0b130 8 11 (-85872992000668) box11663_1_gram68 box11663_1_gram69
private theorem box11663_1_gram67_checked : box11663_1_gram67.checkToFrom row11663Orientation.signs (fun _ => false) box11663_1_gram63_right = true :=
  Tree.checkToFrom_split_eq box11663_1_gram67_run box11663_1_gram67_left_eq box11663_1_gram67_right_eq box11663_1_gram68_checked box11663_1_gram69_checked

def box11663_1_gram63 : Tree 12 := .split 11 0xb26332b0b26332b0b26332b090b670b360b3b26332b0 3 11 (85872992000666) box11663_1_gram64 box11663_1_gram67
private theorem box11663_1_gram63_checked : box11663_1_gram63.checkToFrom row11663Orientation.signs (fun _ => false) box11663_1_gram57_right = true :=
  Tree.checkToFrom_split_eq box11663_1_gram63_run box11663_1_gram63_left_eq box11663_1_gram63_right_eq box11663_1_gram64_checked box11663_1_gram67_checked

def box11663_1_gram57 : Tree 12 := .split 2 0x82b6b263 0 11 (87496844437333) box11663_1_gram58 box11663_1_gram63
private theorem box11663_1_gram57_checked : box11663_1_gram57.checkToFrom row11663Orientation.signs (fun _ => false) box11663_1_gram51_right = true :=
  Tree.checkToFrom_split_eq box11663_1_gram57_run box11663_1_gram57_left_eq box11663_1_gram57_right_eq box11663_1_gram58_checked box11663_1_gram63_checked

def box11663_1_gram51 : Tree 12 := .split 1 0x96b8 3 11 (62142239410324) box11663_1_gram52 box11663_1_gram57
private theorem box11663_1_gram51_checked : box11663_1_gram51.checkToFrom row11663Orientation.signs (fun _ => false) box11663_1_gram50_left = true :=
  Tree.checkToFrom_split_eq box11663_1_gram51_run box11663_1_gram51_left_eq box11663_1_gram51_right_eq box11663_1_gram52_checked box11663_1_gram57_checked

private def box11663_1_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_1_gram50_right.bind (run row11663Orientation.signs 12 0x96b893b860b8b89696b8b89696b8b89696b890b6b89696b8))).map Grid.toRows)
private def box11663_1_gram72_run0 : Option (Grid 12) := box11663_1_gram72_run0Rows.map Grid.ofRows
private theorem box11663_1_gram72_run0_eq : (box11663_1_gram50_right.bind (run row11663Orientation.signs 12 0x96b893b860b8b89696b8b89696b8b89696b890b6b89696b8)) = box11663_1_gram72_run0 := by decide +kernel

private theorem box11663_1_gram72_run : box11663_1_gram50_right.bind (run row11663Orientation.signs 12 0x96b893b860b8b89696b8b89696b8b89696b890b6b89696b8) = box11663_1_gram72_run0 :=
  box11663_1_gram72_run0_eq

private def box11663_1_gram72_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_1_gram72_run0 0 0 3 11 (62142239410324) false).map Grid.toRows)
private def box11663_1_gram72_left : Option (Grid 12) := box11663_1_gram72_leftRows.map Grid.ofRows
private theorem box11663_1_gram72_left_eq : splitChild? row11663Orientation.signs box11663_1_gram72_run0 0 0 3 11 (62142239410324) false = box11663_1_gram72_left := by decide +kernel

private def box11663_1_gram72_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_1_gram72_run0 0 0 3 11 (62142239410324) true).map Grid.toRows)
private def box11663_1_gram72_right : Option (Grid 12) := box11663_1_gram72_rightRows.map Grid.ofRows
private theorem box11663_1_gram72_right_eq : splitChild? row11663Orientation.signs box11663_1_gram72_run0 0 0 3 11 (62142239410324) true = box11663_1_gram72_right := by decide +kernel

private def box11663_1_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_1_gram72_left.bind (run row11663Orientation.signs 32 0x932121303210928682b3216391329231213032106198928682b38193b2638163216332b061302130639861989183b2638163b063603232b0613093b860b86398b89681939173b263603232b096b893b8639893b6b896b2633260))).map Grid.toRows)
private def box11663_1_gram73_run0 : Option (Grid 12) := box11663_1_gram73_run0Rows.map Grid.ofRows
private theorem box11663_1_gram73_run0_eq : (box11663_1_gram72_left.bind (run row11663Orientation.signs 32 0x932121303210928682b3216391329231213032106198928682b38193b2638163216332b061302130639861989183b2638163b063603232b0613093b860b86398b89681939173b263603232b096b893b8639893b6b896b2633260)) = box11663_1_gram73_run0 := by decide +kernel

private def box11663_1_gram73_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_1_gram73_run0.bind (run row11663Orientation.signs 13 0x932121303210928682b3216391329231213032106198928682b3))).map Grid.toRows)
private def box11663_1_gram73_run32 : Option (Grid 12) := box11663_1_gram73_run32Rows.map Grid.ofRows
private theorem box11663_1_gram73_run32_eq : (box11663_1_gram73_run0.bind (run row11663Orientation.signs 13 0x932121303210928682b3216391329231213032106198928682b3)) = box11663_1_gram73_run32 := by decide +kernel

private theorem box11663_1_gram73_run : box11663_1_gram72_left.bind (run row11663Orientation.signs 45 0x932121303210928682b3216391329231213032106198928682b38193b2638163216332b061302130639861989183b2638163b063603232b0613093b860b86398b89681939173b263603232b096b893b8639893b6b896b2633260) = box11663_1_gram73_run32 :=
  run_from_eq row11663Orientation.signs 32 13 0x932121303210928682b3216391329231213032106198928682b38193b2638163216332b061302130639861989183b2638163b063603232b0613093b860b86398b89681939173b263603232b096b893b8639893b6b896b2633260 box11663_1_gram73_run0_eq (box11663_1_gram73_run32_eq)

def box11663_1_gram73 : Tree 12 := .close 45 0x932121303210928682b3216391329231213032106198928682b38193b2638163216332b061302130639861989183b2638163b063603232b0613093b860b86398b89681939173b263603232b096b893b8639893b6b896b2633260
private theorem box11663_1_gram73_checked : box11663_1_gram73.checkToFrom row11663Orientation.signs (fun _ => false) box11663_1_gram72_left = true :=
  Tree.checkToFrom_close_eq box11663_1_gram73_run (by decide +kernel)

private def box11663_1_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_1_gram72_right.bind (run row11663Orientation.signs 32 0x923121309310329892b690b6b296829692866032923190318290326091302130609882b690b6b263926360329231903132609130213093b86098b896603290313260913096b893b890b86398b89691836032326096b893b893b692b6b89681b396b863b8b896b130))).map Grid.toRows)
private def box11663_1_gram74_run0 : Option (Grid 12) := box11663_1_gram74_run0Rows.map Grid.ofRows
private theorem box11663_1_gram74_run0_eq : (box11663_1_gram72_right.bind (run row11663Orientation.signs 32 0x923121309310329892b690b6b296829692866032923190318290326091302130609882b690b6b263926360329231903132609130213093b86098b896603290313260913096b893b890b86398b89691836032326096b893b893b692b6b89681b396b863b8b896b130)) = box11663_1_gram74_run0 := by decide +kernel

private def box11663_1_gram74_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_1_gram74_run0.bind (run row11663Orientation.signs 20 0x923121309310329892b690b6b296829692866032923190318290326091302130609882b690b6b263))).map Grid.toRows)
private def box11663_1_gram74_run32 : Option (Grid 12) := box11663_1_gram74_run32Rows.map Grid.ofRows
private theorem box11663_1_gram74_run32_eq : (box11663_1_gram74_run0.bind (run row11663Orientation.signs 20 0x923121309310329892b690b6b296829692866032923190318290326091302130609882b690b6b263)) = box11663_1_gram74_run32 := by decide +kernel

private theorem box11663_1_gram74_run : box11663_1_gram72_right.bind (run row11663Orientation.signs 52 0x923121309310329892b690b6b296829692866032923190318290326091302130609882b690b6b263926360329231903132609130213093b86098b896603290313260913096b893b890b86398b89691836032326096b893b893b692b6b89681b396b863b8b896b130) = box11663_1_gram74_run32 :=
  run_from_eq row11663Orientation.signs 32 20 0x923121309310329892b690b6b296829692866032923190318290326091302130609882b690b6b263926360329231903132609130213093b86098b896603290313260913096b893b890b86398b89691836032326096b893b893b692b6b89681b396b863b8b896b130 box11663_1_gram74_run0_eq (box11663_1_gram74_run32_eq)

def box11663_1_gram74 : Tree 12 := .close 52 0x923121309310329892b690b6b296829692866032923190318290326091302130609882b690b6b263926360329231903132609130213093b86098b896603290313260913096b893b890b86398b89691836032326096b893b893b692b6b89681b396b863b8b896b130
private theorem box11663_1_gram74_checked : box11663_1_gram74.checkToFrom row11663Orientation.signs (fun _ => false) box11663_1_gram72_right = true :=
  Tree.checkToFrom_close_eq box11663_1_gram74_run (by decide +kernel)

def box11663_1_gram72 : Tree 12 := .split 12 0x96b893b860b8b89696b8b89696b8b89696b890b6b89696b8 3 11 (62142239410324) box11663_1_gram73 box11663_1_gram74
private theorem box11663_1_gram72_checked : box11663_1_gram72.checkToFrom row11663Orientation.signs (fun _ => false) box11663_1_gram50_right = true :=
  Tree.checkToFrom_split_eq box11663_1_gram72_run box11663_1_gram72_left_eq box11663_1_gram72_right_eq box11663_1_gram73_checked box11663_1_gram74_checked

def box11663_1_gram50 : Tree 12 := .split 0 0x0 8 11 (-62142239410325) box11663_1_gram51 box11663_1_gram72
private theorem box11663_1_gram50_checked : box11663_1_gram50.checkToFrom row11663Orientation.signs (fun _ => false) box11663_1_gram49_left = true :=
  Tree.checkToFrom_split_eq box11663_1_gram50_run box11663_1_gram50_left_eq box11663_1_gram50_right_eq box11663_1_gram51_checked box11663_1_gram72_checked

private def box11663_1_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_1_gram49_right.bind (run row11663Orientation.signs 1 0xb230))).map Grid.toRows)
private def box11663_1_gram75_run0 : Option (Grid 12) := box11663_1_gram75_run0Rows.map Grid.ofRows
private theorem box11663_1_gram75_run0_eq : (box11663_1_gram49_right.bind (run row11663Orientation.signs 1 0xb230)) = box11663_1_gram75_run0 := by decide +kernel

private theorem box11663_1_gram75_run : box11663_1_gram49_right.bind (run row11663Orientation.signs 1 0xb230) = box11663_1_gram75_run0 :=
  box11663_1_gram75_run0_eq

private def box11663_1_gram75_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_1_gram75_run0 0 0 8 11 (-62142239410325) false).map Grid.toRows)
private def box11663_1_gram75_left : Option (Grid 12) := box11663_1_gram75_leftRows.map Grid.ofRows
private theorem box11663_1_gram75_left_eq : splitChild? row11663Orientation.signs box11663_1_gram75_run0 0 0 8 11 (-62142239410325) false = box11663_1_gram75_left := by decide +kernel

private def box11663_1_gram75_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_1_gram75_run0 0 0 8 11 (-62142239410325) true).map Grid.toRows)
private def box11663_1_gram75_right : Option (Grid 12) := box11663_1_gram75_rightRows.map Grid.ofRows
private theorem box11663_1_gram75_right_eq : splitChild? row11663Orientation.signs box11663_1_gram75_run0 0 0 8 11 (-62142239410325) true = box11663_1_gram75_right := by decide +kernel

private def box11663_1_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_1_gram75_left.bind (run row11663Orientation.signs 2 0x96b882b6))).map Grid.toRows)
private def box11663_1_gram76_run0 : Option (Grid 12) := box11663_1_gram76_run0Rows.map Grid.ofRows
private theorem box11663_1_gram76_run0_eq : (box11663_1_gram75_left.bind (run row11663Orientation.signs 2 0x96b882b6)) = box11663_1_gram76_run0 := by decide +kernel

private theorem box11663_1_gram76_run : box11663_1_gram75_left.bind (run row11663Orientation.signs 2 0x96b882b6) = box11663_1_gram76_run0 :=
  box11663_1_gram76_run0_eq

private def box11663_1_gram76_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_1_gram76_run0 0 0 3 11 (62142239410324) false).map Grid.toRows)
private def box11663_1_gram76_left : Option (Grid 12) := box11663_1_gram76_leftRows.map Grid.ofRows
private theorem box11663_1_gram76_left_eq : splitChild? row11663Orientation.signs box11663_1_gram76_run0 0 0 3 11 (62142239410324) false = box11663_1_gram76_left := by decide +kernel

private def box11663_1_gram76_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_1_gram76_run0 0 0 3 11 (62142239410324) true).map Grid.toRows)
private def box11663_1_gram76_right : Option (Grid 12) := box11663_1_gram76_rightRows.map Grid.ofRows
private theorem box11663_1_gram76_right_eq : splitChild? row11663Orientation.signs box11663_1_gram76_run0 0 0 3 11 (62142239410324) true = box11663_1_gram76_right := by decide +kernel

private def box11663_1_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_1_gram76_left.bind (run row11663Orientation.signs 5 0x632032b660b3b063b230))).map Grid.toRows)
private def box11663_1_gram77_run0 : Option (Grid 12) := box11663_1_gram77_run0Rows.map Grid.ofRows
private theorem box11663_1_gram77_run0_eq : (box11663_1_gram76_left.bind (run row11663Orientation.signs 5 0x632032b660b3b063b230)) = box11663_1_gram77_run0 := by decide +kernel

private theorem box11663_1_gram77_run : box11663_1_gram76_left.bind (run row11663Orientation.signs 5 0x632032b660b3b063b230) = box11663_1_gram77_run0 :=
  box11663_1_gram77_run0_eq

def box11663_1_gram77 : Tree 12 := .close 5 0x632032b660b3b063b230
private theorem box11663_1_gram77_checked : box11663_1_gram77.checkToFrom row11663Orientation.signs (fun _ => false) box11663_1_gram76_left = true :=
  Tree.checkToFrom_close_eq box11663_1_gram77_run (by decide +kernel)

private theorem box11663_1_gram78_run : box11663_1_gram76_right.bind (run row11663Orientation.signs 0 0x0) = box11663_1_gram76_right :=
  run_from_zero row11663Orientation.signs 0 box11663_1_gram76_right

private def box11663_1_gram78_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_1_gram76_right 0 0 0 11 (165516784780697) false).map Grid.toRows)
private def box11663_1_gram78_left : Option (Grid 12) := box11663_1_gram78_leftRows.map Grid.ofRows
private theorem box11663_1_gram78_left_eq : splitChild? row11663Orientation.signs box11663_1_gram76_right 0 0 0 11 (165516784780697) false = box11663_1_gram78_left := by decide +kernel

private def box11663_1_gram78_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_1_gram76_right 0 0 0 11 (165516784780697) true).map Grid.toRows)
private def box11663_1_gram78_right : Option (Grid 12) := box11663_1_gram78_rightRows.map Grid.ofRows
private theorem box11663_1_gram78_right_eq : splitChild? row11663Orientation.signs box11663_1_gram76_right 0 0 0 11 (165516784780697) true = box11663_1_gram78_right := by decide +kernel

private def box11663_1_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_1_gram78_left.bind (run row11663Orientation.signs 1 0x32b0))).map Grid.toRows)
private def box11663_1_gram79_run0 : Option (Grid 12) := box11663_1_gram79_run0Rows.map Grid.ofRows
private theorem box11663_1_gram79_run0_eq : (box11663_1_gram78_left.bind (run row11663Orientation.signs 1 0x32b0)) = box11663_1_gram79_run0 := by decide +kernel

private theorem box11663_1_gram79_run : box11663_1_gram78_left.bind (run row11663Orientation.signs 1 0x32b0) = box11663_1_gram79_run0 :=
  box11663_1_gram79_run0_eq

private def box11663_1_gram79_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_1_gram79_run0 0 0 3 11 (85872992000666) false).map Grid.toRows)
private def box11663_1_gram79_left : Option (Grid 12) := box11663_1_gram79_leftRows.map Grid.ofRows
private theorem box11663_1_gram79_left_eq : splitChild? row11663Orientation.signs box11663_1_gram79_run0 0 0 3 11 (85872992000666) false = box11663_1_gram79_left := by decide +kernel

private def box11663_1_gram79_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_1_gram79_run0 0 0 3 11 (85872992000666) true).map Grid.toRows)
private def box11663_1_gram79_right : Option (Grid 12) := box11663_1_gram79_rightRows.map Grid.ofRows
private theorem box11663_1_gram79_right_eq : splitChild? row11663Orientation.signs box11663_1_gram79_run0 0 0 3 11 (85872992000666) true = box11663_1_gram79_right := by decide +kernel

private def box11663_1_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_1_gram79_left.bind (run row11663Orientation.signs 4 0xb32032b6b263b230))).map Grid.toRows)
private def box11663_1_gram80_run0 : Option (Grid 12) := box11663_1_gram80_run0Rows.map Grid.ofRows
private theorem box11663_1_gram80_run0_eq : (box11663_1_gram79_left.bind (run row11663Orientation.signs 4 0xb32032b6b263b230)) = box11663_1_gram80_run0 := by decide +kernel

private theorem box11663_1_gram80_run : box11663_1_gram79_left.bind (run row11663Orientation.signs 4 0xb32032b6b263b230) = box11663_1_gram80_run0 :=
  box11663_1_gram80_run0_eq

def box11663_1_gram80 : Tree 12 := .close 4 0xb32032b6b263b230
private theorem box11663_1_gram80_checked : box11663_1_gram80.checkToFrom row11663Orientation.signs (fun _ => false) box11663_1_gram79_left = true :=
  Tree.checkToFrom_close_eq box11663_1_gram80_run (by decide +kernel)

private def box11663_1_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_1_gram79_right.bind (run row11663Orientation.signs 17 0x823181b232b021302183b26332b0b26332b0b26332b081b370b360b3b26332b0b130))).map Grid.toRows)
private def box11663_1_gram81_run0 : Option (Grid 12) := box11663_1_gram81_run0Rows.map Grid.ofRows
private theorem box11663_1_gram81_run0_eq : (box11663_1_gram79_right.bind (run row11663Orientation.signs 17 0x823181b232b021302183b26332b0b26332b0b26332b081b370b360b3b26332b0b130)) = box11663_1_gram81_run0 := by decide +kernel

private theorem box11663_1_gram81_run : box11663_1_gram79_right.bind (run row11663Orientation.signs 17 0x823181b232b021302183b26332b0b26332b0b26332b081b370b360b3b26332b0b130) = box11663_1_gram81_run0 :=
  box11663_1_gram81_run0_eq

private def box11663_1_gram81_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_1_gram81_run0 0 0 8 11 (-85872992000668) false).map Grid.toRows)
private def box11663_1_gram81_left : Option (Grid 12) := box11663_1_gram81_leftRows.map Grid.ofRows
private theorem box11663_1_gram81_left_eq : splitChild? row11663Orientation.signs box11663_1_gram81_run0 0 0 8 11 (-85872992000668) false = box11663_1_gram81_left := by decide +kernel

private def box11663_1_gram81_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_1_gram81_run0 0 0 8 11 (-85872992000668) true).map Grid.toRows)
private def box11663_1_gram81_right : Option (Grid 12) := box11663_1_gram81_rightRows.map Grid.ofRows
private theorem box11663_1_gram81_right_eq : splitChild? row11663Orientation.signs box11663_1_gram81_run0 0 0 8 11 (-85872992000668) true = box11663_1_gram81_right := by decide +kernel

private def box11663_1_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_1_gram81_left.bind (run row11663Orientation.signs 11 0x31828132823181302130321021b882b680b6b28681b3))).map Grid.toRows)
private def box11663_1_gram82_run0 : Option (Grid 12) := box11663_1_gram82_run0Rows.map Grid.ofRows
private theorem box11663_1_gram82_run0_eq : (box11663_1_gram81_left.bind (run row11663Orientation.signs 11 0x31828132823181302130321021b882b680b6b28681b3)) = box11663_1_gram82_run0 := by decide +kernel

private theorem box11663_1_gram82_run : box11663_1_gram81_left.bind (run row11663Orientation.signs 11 0x31828132823181302130321021b882b680b6b28681b3) = box11663_1_gram82_run0 :=
  box11663_1_gram82_run0_eq

def box11663_1_gram82 : Tree 12 := .close 11 0x31828132823181302130321021b882b680b6b28681b3
private theorem box11663_1_gram82_checked : box11663_1_gram82.checkToFrom row11663Orientation.signs (fun _ => false) box11663_1_gram81_left = true :=
  Tree.checkToFrom_close_eq box11663_1_gram82_run (by decide +kernel)

private def box11663_1_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_1_gram81_right.bind (run row11663Orientation.signs 32 0xa054a493a0934093a94343924092a4529342904250429241904140314321402142a5a49090b64293a09290414031402143206098429392434361904140314021432091b8619864934293643281324031432190b642a56493a2934293a073a39243919321a0b892b680b691322130612096b893b863b892b860b892b680b6218381b2603282b032b0b280))).map Grid.toRows)
private def box11663_1_gram83_run0 : Option (Grid 12) := box11663_1_gram83_run0Rows.map Grid.ofRows
private theorem box11663_1_gram83_run0_eq : (box11663_1_gram81_right.bind (run row11663Orientation.signs 32 0xa054a493a0934093a94343924092a4529342904250429241904140314321402142a5a49090b64293a09290414031402143206098429392434361904140314021432091b8619864934293643281324031432190b642a56493a2934293a073a39243919321a0b892b680b691322130612096b893b863b892b860b892b680b6218381b2603282b032b0b280)) = box11663_1_gram83_run0 := by decide +kernel

private def box11663_1_gram83_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_1_gram83_run0.bind (run row11663Orientation.signs 32 0xa054a493a0934093a94343924092a4529342904250429241904140314321402142a5a49090b64293a09290414031402143206098429392434361904140314021432091b8619864934293))).map Grid.toRows)
private def box11663_1_gram83_run32 : Option (Grid 12) := box11663_1_gram83_run32Rows.map Grid.ofRows
private theorem box11663_1_gram83_run32_eq : (box11663_1_gram83_run0.bind (run row11663Orientation.signs 32 0xa054a493a0934093a94343924092a4529342904250429241904140314321402142a5a49090b64293a09290414031402143206098429392434361904140314021432091b8619864934293)) = box11663_1_gram83_run32 := by decide +kernel

private def box11663_1_gram83_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_1_gram83_run32.bind (run row11663Orientation.signs 5 0xa054a493a0934093a943))).map Grid.toRows)
private def box11663_1_gram83_run64 : Option (Grid 12) := box11663_1_gram83_run64Rows.map Grid.ofRows
private theorem box11663_1_gram83_run64_eq : (box11663_1_gram83_run32.bind (run row11663Orientation.signs 5 0xa054a493a0934093a943)) = box11663_1_gram83_run64 := by decide +kernel

private theorem box11663_1_gram83_run : box11663_1_gram81_right.bind (run row11663Orientation.signs 69 0xa054a493a0934093a94343924092a4529342904250429241904140314321402142a5a49090b64293a09290414031402143206098429392434361904140314021432091b8619864934293643281324031432190b642a56493a2934293a073a39243919321a0b892b680b691322130612096b893b863b892b860b892b680b6218381b2603282b032b0b280) = box11663_1_gram83_run64 :=
  run_from_eq row11663Orientation.signs 32 37 0xa054a493a0934093a94343924092a4529342904250429241904140314321402142a5a49090b64293a09290414031402143206098429392434361904140314021432091b8619864934293643281324031432190b642a56493a2934293a073a39243919321a0b892b680b691322130612096b893b863b892b860b892b680b6218381b2603282b032b0b280 box11663_1_gram83_run0_eq (run_from_eq row11663Orientation.signs 32 5 0xa054a493a0934093a94343924092a4529342904250429241904140314321402142a5a49090b64293a09290414031402143206098429392434361904140314021432091b8619864934293 box11663_1_gram83_run32_eq (box11663_1_gram83_run64_eq))

def box11663_1_gram83 : Tree 12 := .close 69 0xa054a493a0934093a94343924092a4529342904250429241904140314321402142a5a49090b64293a09290414031402143206098429392434361904140314021432091b8619864934293643281324031432190b642a56493a2934293a073a39243919321a0b892b680b691322130612096b893b863b892b860b892b680b6218381b2603282b032b0b280
private theorem box11663_1_gram83_checked : box11663_1_gram83.checkToFrom row11663Orientation.signs (fun _ => false) box11663_1_gram81_right = true :=
  Tree.checkToFrom_close_eq box11663_1_gram83_run (by decide +kernel)

def box11663_1_gram81 : Tree 12 := .split 17 0x823181b232b021302183b26332b0b26332b0b26332b081b370b360b3b26332b0b130 8 11 (-85872992000668) box11663_1_gram82 box11663_1_gram83
private theorem box11663_1_gram81_checked : box11663_1_gram81.checkToFrom row11663Orientation.signs (fun _ => false) box11663_1_gram79_right = true :=
  Tree.checkToFrom_split_eq box11663_1_gram81_run box11663_1_gram81_left_eq box11663_1_gram81_right_eq box11663_1_gram82_checked box11663_1_gram83_checked

def box11663_1_gram79 : Tree 12 := .split 1 0x32b0 3 11 (85872992000666) box11663_1_gram80 box11663_1_gram81
private theorem box11663_1_gram79_checked : box11663_1_gram79.checkToFrom row11663Orientation.signs (fun _ => false) box11663_1_gram78_left = true :=
  Tree.checkToFrom_split_eq box11663_1_gram79_run box11663_1_gram79_left_eq box11663_1_gram79_right_eq box11663_1_gram80_checked box11663_1_gram81_checked

private def box11663_1_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_1_gram78_right.bind (run row11663Orientation.signs 11 0xb082b86282b0b280b230b32082b632b6b26332b0b230))).map Grid.toRows)
private def box11663_1_gram84_run0 : Option (Grid 12) := box11663_1_gram84_run0Rows.map Grid.ofRows
private theorem box11663_1_gram84_run0_eq : (box11663_1_gram78_right.bind (run row11663Orientation.signs 11 0xb082b86282b0b280b230b32082b632b6b26332b0b230)) = box11663_1_gram84_run0 := by decide +kernel

private theorem box11663_1_gram84_run : box11663_1_gram78_right.bind (run row11663Orientation.signs 11 0xb082b86282b0b280b230b32082b632b6b26332b0b230) = box11663_1_gram84_run0 :=
  box11663_1_gram84_run0_eq

def box11663_1_gram84 : Tree 12 := .close 11 0xb082b86282b0b280b230b32082b632b6b26332b0b230
private theorem box11663_1_gram84_checked : box11663_1_gram84.checkToFrom row11663Orientation.signs (fun _ => false) box11663_1_gram78_right = true :=
  Tree.checkToFrom_close_eq box11663_1_gram84_run (by decide +kernel)

def box11663_1_gram78 : Tree 12 := .split 0 0x0 0 11 (165516784780697) box11663_1_gram79 box11663_1_gram84
private theorem box11663_1_gram78_checked : box11663_1_gram78.checkToFrom row11663Orientation.signs (fun _ => false) box11663_1_gram76_right = true :=
  Tree.checkToFrom_split_eq box11663_1_gram78_run box11663_1_gram78_left_eq box11663_1_gram78_right_eq box11663_1_gram79_checked box11663_1_gram84_checked

def box11663_1_gram76 : Tree 12 := .split 2 0x96b882b6 3 11 (62142239410324) box11663_1_gram77 box11663_1_gram78
private theorem box11663_1_gram76_checked : box11663_1_gram76.checkToFrom row11663Orientation.signs (fun _ => false) box11663_1_gram75_left = true :=
  Tree.checkToFrom_split_eq box11663_1_gram76_run box11663_1_gram76_left_eq box11663_1_gram76_right_eq box11663_1_gram77_checked box11663_1_gram78_checked

private def box11663_1_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_1_gram75_right.bind (run row11663Orientation.signs 5 0x96b8b89696b8b89696b8))).map Grid.toRows)
private def box11663_1_gram85_run0 : Option (Grid 12) := box11663_1_gram85_run0Rows.map Grid.ofRows
private theorem box11663_1_gram85_run0_eq : (box11663_1_gram75_right.bind (run row11663Orientation.signs 5 0x96b8b89696b8b89696b8)) = box11663_1_gram85_run0 := by decide +kernel

private theorem box11663_1_gram85_run : box11663_1_gram75_right.bind (run row11663Orientation.signs 5 0x96b8b89696b8b89696b8) = box11663_1_gram85_run0 :=
  box11663_1_gram85_run0_eq

private def box11663_1_gram85_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_1_gram85_run0 0 0 3 11 (62142239410324) false).map Grid.toRows)
private def box11663_1_gram85_left : Option (Grid 12) := box11663_1_gram85_leftRows.map Grid.ofRows
private theorem box11663_1_gram85_left_eq : splitChild? row11663Orientation.signs box11663_1_gram85_run0 0 0 3 11 (62142239410324) false = box11663_1_gram85_left := by decide +kernel

private def box11663_1_gram85_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_1_gram85_run0 0 0 3 11 (62142239410324) true).map Grid.toRows)
private def box11663_1_gram85_right : Option (Grid 12) := box11663_1_gram85_rightRows.map Grid.ofRows
private theorem box11663_1_gram85_right_eq : splitChild? row11663Orientation.signs box11663_1_gram85_run0 0 0 3 11 (62142239410324) true = box11663_1_gram85_right := by decide +kernel

private def box11663_1_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_1_gram85_left.bind (run row11663Orientation.signs 5 0x632032b660b3b063b230))).map Grid.toRows)
private def box11663_1_gram86_run0 : Option (Grid 12) := box11663_1_gram86_run0Rows.map Grid.ofRows
private theorem box11663_1_gram86_run0_eq : (box11663_1_gram85_left.bind (run row11663Orientation.signs 5 0x632032b660b3b063b230)) = box11663_1_gram86_run0 := by decide +kernel

private theorem box11663_1_gram86_run : box11663_1_gram85_left.bind (run row11663Orientation.signs 5 0x632032b660b3b063b230) = box11663_1_gram86_run0 :=
  box11663_1_gram86_run0_eq

def box11663_1_gram86 : Tree 12 := .close 5 0x632032b660b3b063b230
private theorem box11663_1_gram86_checked : box11663_1_gram86.checkToFrom row11663Orientation.signs (fun _ => false) box11663_1_gram85_left = true :=
  Tree.checkToFrom_close_eq box11663_1_gram86_run (by decide +kernel)

private def box11663_1_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_1_gram85_right.bind (run row11663Orientation.signs 31 0xb280b230b32032b882b6b896b263b0636032326096b860b86398b896b0636032326096b893b863b860b8609893b690b6b89660b3b06396b863b890b8b896))).map Grid.toRows)
private def box11663_1_gram87_run0 : Option (Grid 12) := box11663_1_gram87_run0Rows.map Grid.ofRows
private theorem box11663_1_gram87_run0_eq : (box11663_1_gram85_right.bind (run row11663Orientation.signs 31 0xb280b230b32032b882b6b896b263b0636032326096b860b86398b896b0636032326096b893b863b860b8609893b690b6b89660b3b06396b863b890b8b896)) = box11663_1_gram87_run0 := by decide +kernel

private theorem box11663_1_gram87_run : box11663_1_gram85_right.bind (run row11663Orientation.signs 31 0xb280b230b32032b882b6b896b263b0636032326096b860b86398b896b0636032326096b893b863b860b8609893b690b6b89660b3b06396b863b890b8b896) = box11663_1_gram87_run0 :=
  box11663_1_gram87_run0_eq

def box11663_1_gram87 : Tree 12 := .close 31 0xb280b230b32032b882b6b896b263b0636032326096b860b86398b896b0636032326096b893b863b860b8609893b690b6b89660b3b06396b863b890b8b896
private theorem box11663_1_gram87_checked : box11663_1_gram87.checkToFrom row11663Orientation.signs (fun _ => false) box11663_1_gram85_right = true :=
  Tree.checkToFrom_close_eq box11663_1_gram87_run (by decide +kernel)

def box11663_1_gram85 : Tree 12 := .split 5 0x96b8b89696b8b89696b8 3 11 (62142239410324) box11663_1_gram86 box11663_1_gram87
private theorem box11663_1_gram85_checked : box11663_1_gram85.checkToFrom row11663Orientation.signs (fun _ => false) box11663_1_gram75_right = true :=
  Tree.checkToFrom_split_eq box11663_1_gram85_run box11663_1_gram85_left_eq box11663_1_gram85_right_eq box11663_1_gram86_checked box11663_1_gram87_checked

def box11663_1_gram75 : Tree 12 := .split 1 0xb230 8 11 (-62142239410325) box11663_1_gram76 box11663_1_gram85
private theorem box11663_1_gram75_checked : box11663_1_gram75.checkToFrom row11663Orientation.signs (fun _ => false) box11663_1_gram49_right = true :=
  Tree.checkToFrom_split_eq box11663_1_gram75_run box11663_1_gram75_left_eq box11663_1_gram75_right_eq box11663_1_gram76_checked box11663_1_gram85_checked

def box11663_1_gram49 : Tree 12 := .split 0 0x0 0 11 (126506814609015) box11663_1_gram50 box11663_1_gram75
theorem box11663_1_gram49_checked : box11663_1_gram49.checkToFrom row11663Orientation.signs (fun _ => false) box11663_1_gram29_right = true :=
  Tree.checkToFrom_split_eq box11663_1_gram49_run box11663_1_gram49_left_eq box11663_1_gram49_right_eq box11663_1_gram50_checked box11663_1_gram75_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
