module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11663Box00.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11663Box00.Bounds

/-! # Gram checks for row 11663 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box11663_0_gram49_run : box11663_0_gram29_right.bind (run row11663Orientation.signs 0 0x0) = box11663_0_gram29_right :=
  run_from_zero row11663Orientation.signs 0 box11663_0_gram29_right

private def box11663_0_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_0_gram29_right 0 0 0 11 (125473212053848) false).map Grid.toRows)
private def box11663_0_gram49_left : Option (Grid 12) := box11663_0_gram49_leftRows.map Grid.ofRows
private theorem box11663_0_gram49_left_eq : splitChild? row11663Orientation.signs box11663_0_gram29_right 0 0 0 11 (125473212053848) false = box11663_0_gram49_left := by decide +kernel

private def box11663_0_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_0_gram29_right 0 0 0 11 (125473212053848) true).map Grid.toRows)
private def box11663_0_gram49_right : Option (Grid 12) := box11663_0_gram49_rightRows.map Grid.ofRows
private theorem box11663_0_gram49_right_eq : splitChild? row11663Orientation.signs box11663_0_gram29_right 0 0 0 11 (125473212053848) true = box11663_0_gram49_right := by decide +kernel

private theorem box11663_0_gram50_run : box11663_0_gram49_left.bind (run row11663Orientation.signs 0 0x0) = box11663_0_gram49_left :=
  run_from_zero row11663Orientation.signs 0 box11663_0_gram49_left

private def box11663_0_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_0_gram49_left 0 0 3 11 (61246738316794) false).map Grid.toRows)
private def box11663_0_gram50_left : Option (Grid 12) := box11663_0_gram50_leftRows.map Grid.ofRows
private theorem box11663_0_gram50_left_eq : splitChild? row11663Orientation.signs box11663_0_gram49_left 0 0 3 11 (61246738316794) false = box11663_0_gram50_left := by decide +kernel

private def box11663_0_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_0_gram49_left 0 0 3 11 (61246738316794) true).map Grid.toRows)
private def box11663_0_gram50_right : Option (Grid 12) := box11663_0_gram50_rightRows.map Grid.ofRows
private theorem box11663_0_gram50_right_eq : splitChild? row11663Orientation.signs box11663_0_gram49_left 0 0 3 11 (61246738316794) true = box11663_0_gram50_right := by decide +kernel

private def box11663_0_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_0_gram50_left.bind (run row11663Orientation.signs 3 0xb263326060b3))).map Grid.toRows)
private def box11663_0_gram51_run0 : Option (Grid 12) := box11663_0_gram51_run0Rows.map Grid.ofRows
private theorem box11663_0_gram51_run0_eq : (box11663_0_gram50_left.bind (run row11663Orientation.signs 3 0xb263326060b3)) = box11663_0_gram51_run0 := by decide +kernel

private theorem box11663_0_gram51_run : box11663_0_gram50_left.bind (run row11663Orientation.signs 3 0xb263326060b3) = box11663_0_gram51_run0 :=
  box11663_0_gram51_run0_eq

private def box11663_0_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_0_gram51_run0 0 0 8 11 (-61246738316794) false).map Grid.toRows)
private def box11663_0_gram51_left : Option (Grid 12) := box11663_0_gram51_leftRows.map Grid.ofRows
private theorem box11663_0_gram51_left_eq : splitChild? row11663Orientation.signs box11663_0_gram51_run0 0 0 8 11 (-61246738316794) false = box11663_0_gram51_left := by decide +kernel

private def box11663_0_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_0_gram51_run0 0 0 8 11 (-61246738316794) true).map Grid.toRows)
private def box11663_0_gram51_right : Option (Grid 12) := box11663_0_gram51_rightRows.map Grid.ofRows
private theorem box11663_0_gram51_right_eq : splitChild? row11663Orientation.signs box11663_0_gram51_run0 0 0 8 11 (-61246738316794) true = box11663_0_gram51_right := by decide +kernel

private def box11663_0_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_0_gram51_left.bind (run row11663Orientation.signs 6 0x93b6b26332b096b8b26332b0))).map Grid.toRows)
private def box11663_0_gram52_run0 : Option (Grid 12) := box11663_0_gram52_run0Rows.map Grid.ofRows
private theorem box11663_0_gram52_run0_eq : (box11663_0_gram51_left.bind (run row11663Orientation.signs 6 0x93b6b26332b096b8b26332b0)) = box11663_0_gram52_run0 := by decide +kernel

private theorem box11663_0_gram52_run : box11663_0_gram51_left.bind (run row11663Orientation.signs 6 0x93b6b26332b096b8b26332b0) = box11663_0_gram52_run0 :=
  box11663_0_gram52_run0_eq

private def box11663_0_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_0_gram52_run0 0 0 0 11 (86131158558049) false).map Grid.toRows)
private def box11663_0_gram52_left : Option (Grid 12) := box11663_0_gram52_leftRows.map Grid.ofRows
private theorem box11663_0_gram52_left_eq : splitChild? row11663Orientation.signs box11663_0_gram52_run0 0 0 0 11 (86131158558049) false = box11663_0_gram52_left := by decide +kernel

private def box11663_0_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_0_gram52_run0 0 0 0 11 (86131158558049) true).map Grid.toRows)
private def box11663_0_gram52_right : Option (Grid 12) := box11663_0_gram52_rightRows.map Grid.ofRows
private theorem box11663_0_gram52_right_eq : splitChild? row11663Orientation.signs box11663_0_gram52_run0 0 0 0 11 (86131158558049) true = box11663_0_gram52_right := by decide +kernel

private def box11663_0_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_0_gram52_left.bind (run row11663Orientation.signs 1 0x6130))).map Grid.toRows)
private def box11663_0_gram53_run0 : Option (Grid 12) := box11663_0_gram53_run0Rows.map Grid.ofRows
private theorem box11663_0_gram53_run0_eq : (box11663_0_gram52_left.bind (run row11663Orientation.signs 1 0x6130)) = box11663_0_gram53_run0 := by decide +kernel

private theorem box11663_0_gram53_run : box11663_0_gram52_left.bind (run row11663Orientation.signs 1 0x6130) = box11663_0_gram53_run0 :=
  box11663_0_gram53_run0_eq

private def box11663_0_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_0_gram53_run0 0 0 3 11 (37428308195352) false).map Grid.toRows)
private def box11663_0_gram53_left : Option (Grid 12) := box11663_0_gram53_leftRows.map Grid.ofRows
private theorem box11663_0_gram53_left_eq : splitChild? row11663Orientation.signs box11663_0_gram53_run0 0 0 3 11 (37428308195352) false = box11663_0_gram53_left := by decide +kernel

private def box11663_0_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_0_gram53_run0 0 0 3 11 (37428308195352) true).map Grid.toRows)
private def box11663_0_gram53_right : Option (Grid 12) := box11663_0_gram53_rightRows.map Grid.ofRows
private theorem box11663_0_gram53_right_eq : splitChild? row11663Orientation.signs box11663_0_gram53_run0 0 0 3 11 (37428308195352) true = box11663_0_gram53_right := by decide +kernel

private def box11663_0_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_0_gram53_left.bind (run row11663Orientation.signs 20 0x81b981b38193b13291329321213092b6928682b39183b26332b093b893b681b3b26332b0b230b130))).map Grid.toRows)
private def box11663_0_gram54_run0 : Option (Grid 12) := box11663_0_gram54_run0Rows.map Grid.ofRows
private theorem box11663_0_gram54_run0_eq : (box11663_0_gram53_left.bind (run row11663Orientation.signs 20 0x81b981b38193b13291329321213092b6928682b39183b26332b093b893b681b3b26332b0b230b130)) = box11663_0_gram54_run0 := by decide +kernel

private theorem box11663_0_gram54_run : box11663_0_gram53_left.bind (run row11663Orientation.signs 20 0x81b981b38193b13291329321213092b6928682b39183b26332b093b893b681b3b26332b0b230b130) = box11663_0_gram54_run0 :=
  box11663_0_gram54_run0_eq

def box11663_0_gram54 : Tree 12 := .close 20 0x81b981b38193b13291329321213092b6928682b39183b26332b093b893b681b3b26332b0b230b130
private theorem box11663_0_gram54_checked : box11663_0_gram54.checkToFrom row11663Orientation.signs (fun _ => false) box11663_0_gram53_left = true :=
  Tree.checkToFrom_close_eq box11663_0_gram54_run (by decide +kernel)

private def box11663_0_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_0_gram53_right.bind (run row11663Orientation.signs 10 0x213032b09183b26332b082b681b3b26332b0b130))).map Grid.toRows)
private def box11663_0_gram55_run0 : Option (Grid 12) := box11663_0_gram55_run0Rows.map Grid.ofRows
private theorem box11663_0_gram55_run0_eq : (box11663_0_gram53_right.bind (run row11663Orientation.signs 10 0x213032b09183b26332b082b681b3b26332b0b130)) = box11663_0_gram55_run0 := by decide +kernel

private theorem box11663_0_gram55_run : box11663_0_gram53_right.bind (run row11663Orientation.signs 10 0x213032b09183b26332b082b681b3b26332b0b130) = box11663_0_gram55_run0 :=
  box11663_0_gram55_run0_eq

private def box11663_0_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_0_gram55_run0 0 0 8 11 (-85065168438236) false).map Grid.toRows)
private def box11663_0_gram55_left : Option (Grid 12) := box11663_0_gram55_leftRows.map Grid.ofRows
private theorem box11663_0_gram55_left_eq : splitChild? row11663Orientation.signs box11663_0_gram55_run0 0 0 8 11 (-85065168438236) false = box11663_0_gram55_left := by decide +kernel

private def box11663_0_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_0_gram55_run0 0 0 8 11 (-85065168438236) true).map Grid.toRows)
private def box11663_0_gram55_right : Option (Grid 12) := box11663_0_gram55_rightRows.map Grid.ofRows
private theorem box11663_0_gram55_right_eq : splitChild? row11663Orientation.signs box11663_0_gram55_run0 0 0 8 11 (-85065168438236) true = box11663_0_gram55_right := by decide +kernel

private def box11663_0_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_0_gram55_left.bind (run row11663Orientation.signs 7 0x61b9b19861989183613293b881b3))).map Grid.toRows)
private def box11663_0_gram56_run0 : Option (Grid 12) := box11663_0_gram56_run0Rows.map Grid.ofRows
private theorem box11663_0_gram56_run0_eq : (box11663_0_gram55_left.bind (run row11663Orientation.signs 7 0x61b9b19861989183613293b881b3)) = box11663_0_gram56_run0 := by decide +kernel

private theorem box11663_0_gram56_run : box11663_0_gram55_left.bind (run row11663Orientation.signs 7 0x61b9b19861989183613293b881b3) = box11663_0_gram56_run0 :=
  box11663_0_gram56_run0_eq

def box11663_0_gram56 : Tree 12 := .close 7 0x61b9b19861989183613293b881b3
private theorem box11663_0_gram56_checked : box11663_0_gram56.checkToFrom row11663Orientation.signs (fun _ => false) box11663_0_gram55_left = true :=
  Tree.checkToFrom_close_eq box11663_0_gram56_run (by decide +kernel)

private def box11663_0_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_0_gram55_right.bind (run row11663Orientation.signs 22 0x60212130321061b921b9b1986198928682b38193b26391326132603232b096b893b863b892b8b286928682b3))).map Grid.toRows)
private def box11663_0_gram57_run0 : Option (Grid 12) := box11663_0_gram57_run0Rows.map Grid.ofRows
private theorem box11663_0_gram57_run0_eq : (box11663_0_gram55_right.bind (run row11663Orientation.signs 22 0x60212130321061b921b9b1986198928682b38193b26391326132603232b096b893b863b892b8b286928682b3)) = box11663_0_gram57_run0 := by decide +kernel

private theorem box11663_0_gram57_run : box11663_0_gram55_right.bind (run row11663Orientation.signs 22 0x60212130321061b921b9b1986198928682b38193b26391326132603232b096b893b863b892b8b286928682b3) = box11663_0_gram57_run0 :=
  box11663_0_gram57_run0_eq

def box11663_0_gram57 : Tree 12 := .close 22 0x60212130321061b921b9b1986198928682b38193b26391326132603232b096b893b863b892b8b286928682b3
private theorem box11663_0_gram57_checked : box11663_0_gram57.checkToFrom row11663Orientation.signs (fun _ => false) box11663_0_gram55_right = true :=
  Tree.checkToFrom_close_eq box11663_0_gram57_run (by decide +kernel)

def box11663_0_gram55 : Tree 12 := .split 10 0x213032b09183b26332b082b681b3b26332b0b130 8 11 (-85065168438236) box11663_0_gram56 box11663_0_gram57
private theorem box11663_0_gram55_checked : box11663_0_gram55.checkToFrom row11663Orientation.signs (fun _ => false) box11663_0_gram53_right = true :=
  Tree.checkToFrom_split_eq box11663_0_gram55_run box11663_0_gram55_left_eq box11663_0_gram55_right_eq box11663_0_gram56_checked box11663_0_gram57_checked

def box11663_0_gram53 : Tree 12 := .split 1 0x6130 3 11 (37428308195352) box11663_0_gram54 box11663_0_gram55
private theorem box11663_0_gram53_checked : box11663_0_gram53.checkToFrom row11663Orientation.signs (fun _ => false) box11663_0_gram52_left = true :=
  Tree.checkToFrom_split_eq box11663_0_gram53_run box11663_0_gram53_left_eq box11663_0_gram53_right_eq box11663_0_gram54_checked box11663_0_gram55_checked

private def box11663_0_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_0_gram52_right.bind (run row11663Orientation.signs 30 0x21b992b891b8b19892b682b6b28682b39183b832b132813232b02130b32082b62183b26381b2b83282b032b0b230b1302130b32082b6b26332b0b230))).map Grid.toRows)
private def box11663_0_gram58_run0 : Option (Grid 12) := box11663_0_gram58_run0Rows.map Grid.ofRows
private theorem box11663_0_gram58_run0_eq : (box11663_0_gram52_right.bind (run row11663Orientation.signs 30 0x21b992b891b8b19892b682b6b28682b39183b832b132813232b02130b32082b62183b26381b2b83282b032b0b230b1302130b32082b6b26332b0b230)) = box11663_0_gram58_run0 := by decide +kernel

private theorem box11663_0_gram58_run : box11663_0_gram52_right.bind (run row11663Orientation.signs 30 0x21b992b891b8b19892b682b6b28682b39183b832b132813232b02130b32082b62183b26381b2b83282b032b0b230b1302130b32082b6b26332b0b230) = box11663_0_gram58_run0 :=
  box11663_0_gram58_run0_eq

def box11663_0_gram58 : Tree 12 := .close 30 0x21b992b891b8b19892b682b6b28682b39183b832b132813232b02130b32082b62183b26381b2b83282b032b0b230b1302130b32082b6b26332b0b230
private theorem box11663_0_gram58_checked : box11663_0_gram58.checkToFrom row11663Orientation.signs (fun _ => false) box11663_0_gram52_right = true :=
  Tree.checkToFrom_close_eq box11663_0_gram58_run (by decide +kernel)

def box11663_0_gram52 : Tree 12 := .split 6 0x93b6b26332b096b8b26332b0 0 11 (86131158558049) box11663_0_gram53 box11663_0_gram58
private theorem box11663_0_gram52_checked : box11663_0_gram52.checkToFrom row11663Orientation.signs (fun _ => false) box11663_0_gram51_left = true :=
  Tree.checkToFrom_split_eq box11663_0_gram52_run box11663_0_gram52_left_eq box11663_0_gram52_right_eq box11663_0_gram53_checked box11663_0_gram58_checked

private def box11663_0_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_0_gram51_right.bind (run row11663Orientation.signs 32 0x93212130321021b993b8b198b896928682b3b2638163b1329132613292312130321096b893b86398b1989286b263216332b0619882b6b8968193b26381639132613232b0213096b893b86398b896928682b39183b263816332b0613096b893b860b86398b896b263603232b096b893b893b6b896b26332b096b8b26332b0))).map Grid.toRows)
private def box11663_0_gram59_run0 : Option (Grid 12) := box11663_0_gram59_run0Rows.map Grid.ofRows
private theorem box11663_0_gram59_run0_eq : (box11663_0_gram51_right.bind (run row11663Orientation.signs 32 0x93212130321021b993b8b198b896928682b3b2638163b1329132613292312130321096b893b86398b1989286b263216332b0619882b6b8968193b26381639132613232b0213096b893b86398b896928682b39183b263816332b0613096b893b860b86398b896b263603232b096b893b893b6b896b26332b096b8b26332b0)) = box11663_0_gram59_run0 := by decide +kernel

private def box11663_0_gram59_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_0_gram59_run0.bind (run row11663Orientation.signs 31 0x93212130321021b993b8b198b896928682b3b2638163b1329132613292312130321096b893b86398b1989286b263216332b0619882b6b8968193b2638163))).map Grid.toRows)
private def box11663_0_gram59_run32 : Option (Grid 12) := box11663_0_gram59_run32Rows.map Grid.ofRows
private theorem box11663_0_gram59_run32_eq : (box11663_0_gram59_run0.bind (run row11663Orientation.signs 31 0x93212130321021b993b8b198b896928682b3b2638163b1329132613292312130321096b893b86398b1989286b263216332b0619882b6b8968193b2638163)) = box11663_0_gram59_run32 := by decide +kernel

private theorem box11663_0_gram59_run : box11663_0_gram51_right.bind (run row11663Orientation.signs 63 0x93212130321021b993b8b198b896928682b3b2638163b1329132613292312130321096b893b86398b1989286b263216332b0619882b6b8968193b26381639132613232b0213096b893b86398b896928682b39183b263816332b0613096b893b860b86398b896b263603232b096b893b893b6b896b26332b096b8b26332b0) = box11663_0_gram59_run32 :=
  run_from_eq row11663Orientation.signs 32 31 0x93212130321021b993b8b198b896928682b3b2638163b1329132613292312130321096b893b86398b1989286b263216332b0619882b6b8968193b26381639132613232b0213096b893b86398b896928682b39183b263816332b0613096b893b860b86398b896b263603232b096b893b893b6b896b26332b096b8b26332b0 box11663_0_gram59_run0_eq (box11663_0_gram59_run32_eq)

def box11663_0_gram59 : Tree 12 := .close 63 0x93212130321021b993b8b198b896928682b3b2638163b1329132613292312130321096b893b86398b1989286b263216332b0619882b6b8968193b26381639132613232b0213096b893b86398b896928682b39183b263816332b0613096b893b860b86398b896b263603232b096b893b893b6b896b26332b096b8b26332b0
private theorem box11663_0_gram59_checked : box11663_0_gram59.checkToFrom row11663Orientation.signs (fun _ => false) box11663_0_gram51_right = true :=
  Tree.checkToFrom_close_eq box11663_0_gram59_run (by decide +kernel)

def box11663_0_gram51 : Tree 12 := .split 3 0xb263326060b3 8 11 (-61246738316794) box11663_0_gram52 box11663_0_gram59
private theorem box11663_0_gram51_checked : box11663_0_gram51.checkToFrom row11663Orientation.signs (fun _ => false) box11663_0_gram50_left = true :=
  Tree.checkToFrom_split_eq box11663_0_gram51_run box11663_0_gram51_left_eq box11663_0_gram51_right_eq box11663_0_gram52_checked box11663_0_gram59_checked

private def box11663_0_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_0_gram50_right.bind (run row11663Orientation.signs 2 0xb263b130))).map Grid.toRows)
private def box11663_0_gram60_run0 : Option (Grid 12) := box11663_0_gram60_run0Rows.map Grid.ofRows
private theorem box11663_0_gram60_run0_eq : (box11663_0_gram50_right.bind (run row11663Orientation.signs 2 0xb263b130)) = box11663_0_gram60_run0 := by decide +kernel

private theorem box11663_0_gram60_run : box11663_0_gram50_right.bind (run row11663Orientation.signs 2 0xb263b130) = box11663_0_gram60_run0 :=
  box11663_0_gram60_run0_eq

private def box11663_0_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_0_gram60_run0 0 0 8 11 (-61246738316794) false).map Grid.toRows)
private def box11663_0_gram60_left : Option (Grid 12) := box11663_0_gram60_leftRows.map Grid.ofRows
private theorem box11663_0_gram60_left_eq : splitChild? row11663Orientation.signs box11663_0_gram60_run0 0 0 8 11 (-61246738316794) false = box11663_0_gram60_left := by decide +kernel

private def box11663_0_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_0_gram60_run0 0 0 8 11 (-61246738316794) true).map Grid.toRows)
private def box11663_0_gram60_right : Option (Grid 12) := box11663_0_gram60_rightRows.map Grid.ofRows
private theorem box11663_0_gram60_right_eq : splitChild? row11663Orientation.signs box11663_0_gram60_run0 0 0 8 11 (-61246738316794) true = box11663_0_gram60_right := by decide +kernel

private def box11663_0_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_0_gram60_left.bind (run row11663Orientation.signs 2 0x96b882b6))).map Grid.toRows)
private def box11663_0_gram61_run0 : Option (Grid 12) := box11663_0_gram61_run0Rows.map Grid.ofRows
private theorem box11663_0_gram61_run0_eq : (box11663_0_gram60_left.bind (run row11663Orientation.signs 2 0x96b882b6)) = box11663_0_gram61_run0 := by decide +kernel

private theorem box11663_0_gram61_run : box11663_0_gram60_left.bind (run row11663Orientation.signs 2 0x96b882b6) = box11663_0_gram61_run0 :=
  box11663_0_gram61_run0_eq

private def box11663_0_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_0_gram61_run0 0 0 0 11 (86131158558049) false).map Grid.toRows)
private def box11663_0_gram61_left : Option (Grid 12) := box11663_0_gram61_leftRows.map Grid.ofRows
private theorem box11663_0_gram61_left_eq : splitChild? row11663Orientation.signs box11663_0_gram61_run0 0 0 0 11 (86131158558049) false = box11663_0_gram61_left := by decide +kernel

private def box11663_0_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_0_gram61_run0 0 0 0 11 (86131158558049) true).map Grid.toRows)
private def box11663_0_gram61_right : Option (Grid 12) := box11663_0_gram61_rightRows.map Grid.ofRows
private theorem box11663_0_gram61_right_eq : splitChild? row11663Orientation.signs box11663_0_gram61_run0 0 0 0 11 (86131158558049) true = box11663_0_gram61_right := by decide +kernel

private def box11663_0_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_0_gram61_left.bind (run row11663Orientation.signs 5 0x9380326090b860b890b6))).map Grid.toRows)
private def box11663_0_gram62_run0 : Option (Grid 12) := box11663_0_gram62_run0Rows.map Grid.ofRows
private theorem box11663_0_gram62_run0_eq : (box11663_0_gram61_left.bind (run row11663Orientation.signs 5 0x9380326090b860b890b6)) = box11663_0_gram62_run0 := by decide +kernel

private theorem box11663_0_gram62_run : box11663_0_gram61_left.bind (run row11663Orientation.signs 5 0x9380326090b860b890b6) = box11663_0_gram62_run0 :=
  box11663_0_gram62_run0_eq

private def box11663_0_gram62_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_0_gram62_run0 0 0 3 11 (85065168438236) false).map Grid.toRows)
private def box11663_0_gram62_left : Option (Grid 12) := box11663_0_gram62_leftRows.map Grid.ofRows
private theorem box11663_0_gram62_left_eq : splitChild? row11663Orientation.signs box11663_0_gram62_run0 0 0 3 11 (85065168438236) false = box11663_0_gram62_left := by decide +kernel

private def box11663_0_gram62_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_0_gram62_run0 0 0 3 11 (85065168438236) true).map Grid.toRows)
private def box11663_0_gram62_right : Option (Grid 12) := box11663_0_gram62_rightRows.map Grid.ofRows
private theorem box11663_0_gram62_right_eq : splitChild? row11663Orientation.signs box11663_0_gram62_run0 0 0 3 11 (85065168438236) true = box11663_0_gram62_right := by decide +kernel

private def box11663_0_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_0_gram62_left.bind (run row11663Orientation.signs 15 0xb28682b0b28682b0b28682b072b0b26332b0b26332b0b263726370b3b130))).map Grid.toRows)
private def box11663_0_gram63_run0 : Option (Grid 12) := box11663_0_gram63_run0Rows.map Grid.ofRows
private theorem box11663_0_gram63_run0_eq : (box11663_0_gram62_left.bind (run row11663Orientation.signs 15 0xb28682b0b28682b0b28682b072b0b26332b0b26332b0b263726370b3b130)) = box11663_0_gram63_run0 := by decide +kernel

private theorem box11663_0_gram63_run : box11663_0_gram62_left.bind (run row11663Orientation.signs 15 0xb28682b0b28682b0b28682b072b0b26332b0b26332b0b263726370b3b130) = box11663_0_gram63_run0 :=
  box11663_0_gram63_run0_eq

private def box11663_0_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_0_gram63_run0 0 0 8 11 (-85065168438236) false).map Grid.toRows)
private def box11663_0_gram63_left : Option (Grid 12) := box11663_0_gram63_leftRows.map Grid.ofRows
private theorem box11663_0_gram63_left_eq : splitChild? row11663Orientation.signs box11663_0_gram63_run0 0 0 8 11 (-85065168438236) false = box11663_0_gram63_left := by decide +kernel

private def box11663_0_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_0_gram63_run0 0 0 8 11 (-85065168438236) true).map Grid.toRows)
private def box11663_0_gram63_right : Option (Grid 12) := box11663_0_gram63_rightRows.map Grid.ofRows
private theorem box11663_0_gram63_right_eq : splitChild? row11663Orientation.signs box11663_0_gram63_run0 0 0 8 11 (-85065168438236) true = box11663_0_gram63_right := by decide +kernel

private def box11663_0_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_0_gram63_left.bind (run row11663Orientation.signs 22 0xb19292319380213090b8b19880b6b28692869183603282b032b0938096b893b890b860b8b28681b380b382b0))).map Grid.toRows)
private def box11663_0_gram64_run0 : Option (Grid 12) := box11663_0_gram64_run0Rows.map Grid.ofRows
private theorem box11663_0_gram64_run0_eq : (box11663_0_gram63_left.bind (run row11663Orientation.signs 22 0xb19292319380213090b8b19880b6b28692869183603282b032b0938096b893b890b860b8b28681b380b382b0)) = box11663_0_gram64_run0 := by decide +kernel

private theorem box11663_0_gram64_run : box11663_0_gram63_left.bind (run row11663Orientation.signs 22 0xb19292319380213090b8b19880b6b28692869183603282b032b0938096b893b890b860b8b28681b380b382b0) = box11663_0_gram64_run0 :=
  box11663_0_gram64_run0_eq

def box11663_0_gram64 : Tree 12 := .close 22 0xb19292319380213090b8b19880b6b28692869183603282b032b0938096b893b890b860b8b28681b380b382b0
private theorem box11663_0_gram64_checked : box11663_0_gram64.checkToFrom row11663Orientation.signs (fun _ => false) box11663_0_gram63_left = true :=
  Tree.checkToFrom_close_eq box11663_0_gram64_run (by decide +kernel)

private def box11663_0_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_0_gram63_right.bind (run row11663Orientation.signs 27 0x21b9b2969286b1929132923182b09130213093b893b6b286917282b032b09780213096b863b890b8b286928687b372b387b082b032b0))).map Grid.toRows)
private def box11663_0_gram65_run0 : Option (Grid 12) := box11663_0_gram65_run0Rows.map Grid.ofRows
private theorem box11663_0_gram65_run0_eq : (box11663_0_gram63_right.bind (run row11663Orientation.signs 27 0x21b9b2969286b1929132923182b09130213093b893b6b286917282b032b09780213096b863b890b8b286928687b372b387b082b032b0)) = box11663_0_gram65_run0 := by decide +kernel

private theorem box11663_0_gram65_run : box11663_0_gram63_right.bind (run row11663Orientation.signs 27 0x21b9b2969286b1929132923182b09130213093b893b6b286917282b032b09780213096b863b890b8b286928687b372b387b082b032b0) = box11663_0_gram65_run0 :=
  box11663_0_gram65_run0_eq

def box11663_0_gram65 : Tree 12 := .close 27 0x21b9b2969286b1929132923182b09130213093b893b6b286917282b032b09780213096b863b890b8b286928687b372b387b082b032b0
private theorem box11663_0_gram65_checked : box11663_0_gram65.checkToFrom row11663Orientation.signs (fun _ => false) box11663_0_gram63_right = true :=
  Tree.checkToFrom_close_eq box11663_0_gram65_run (by decide +kernel)

def box11663_0_gram63 : Tree 12 := .split 15 0xb28682b0b28682b0b28682b072b0b26332b0b26332b0b263726370b3b130 8 11 (-85065168438236) box11663_0_gram64 box11663_0_gram65
private theorem box11663_0_gram63_checked : box11663_0_gram63.checkToFrom row11663Orientation.signs (fun _ => false) box11663_0_gram62_left = true :=
  Tree.checkToFrom_split_eq box11663_0_gram63_run box11663_0_gram63_left_eq box11663_0_gram63_right_eq box11663_0_gram64_checked box11663_0_gram65_checked

private def box11663_0_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_0_gram62_right.bind (run row11663Orientation.signs 32 0xb098908190318031938081b991b8b19891b681b9619891b69031617081b9619891b691837183708360329380873093b890b8619887b376b391b381b361b380b370b3b130))).map Grid.toRows)
private def box11663_0_gram66_run0 : Option (Grid 12) := box11663_0_gram66_run0Rows.map Grid.ofRows
private theorem box11663_0_gram66_run0_eq : (box11663_0_gram62_right.bind (run row11663Orientation.signs 32 0xb098908190318031938081b991b8b19891b681b9619891b69031617081b9619891b691837183708360329380873093b890b8619887b376b391b381b361b380b370b3b130)) = box11663_0_gram66_run0 := by decide +kernel

private def box11663_0_gram66_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_0_gram66_run0.bind (run row11663Orientation.signs 2 0xb0989081))).map Grid.toRows)
private def box11663_0_gram66_run32 : Option (Grid 12) := box11663_0_gram66_run32Rows.map Grid.ofRows
private theorem box11663_0_gram66_run32_eq : (box11663_0_gram66_run0.bind (run row11663Orientation.signs 2 0xb0989081)) = box11663_0_gram66_run32 := by decide +kernel

private theorem box11663_0_gram66_run : box11663_0_gram62_right.bind (run row11663Orientation.signs 34 0xb098908190318031938081b991b8b19891b681b9619891b69031617081b9619891b691837183708360329380873093b890b8619887b376b391b381b361b380b370b3b130) = box11663_0_gram66_run32 :=
  run_from_eq row11663Orientation.signs 32 2 0xb098908190318031938081b991b8b19891b681b9619891b69031617081b9619891b691837183708360329380873093b890b8619887b376b391b381b361b380b370b3b130 box11663_0_gram66_run0_eq (box11663_0_gram66_run32_eq)

def box11663_0_gram66 : Tree 12 := .close 34 0xb098908190318031938081b991b8b19891b681b9619891b69031617081b9619891b691837183708360329380873093b890b8619887b376b391b381b361b380b370b3b130
private theorem box11663_0_gram66_checked : box11663_0_gram66.checkToFrom row11663Orientation.signs (fun _ => false) box11663_0_gram62_right = true :=
  Tree.checkToFrom_close_eq box11663_0_gram66_run (by decide +kernel)

def box11663_0_gram62 : Tree 12 := .split 5 0x9380326090b860b890b6 3 11 (85065168438236) box11663_0_gram63 box11663_0_gram66
private theorem box11663_0_gram62_checked : box11663_0_gram62.checkToFrom row11663Orientation.signs (fun _ => false) box11663_0_gram61_left = true :=
  Tree.checkToFrom_split_eq box11663_0_gram62_run box11663_0_gram62_left_eq box11663_0_gram62_right_eq box11663_0_gram63_checked box11663_0_gram66_checked

private def box11663_0_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_0_gram61_right.bind (run row11663Orientation.signs 9 0xb26332b0b26332b090b670b360b3b26332b0))).map Grid.toRows)
private def box11663_0_gram67_run0 : Option (Grid 12) := box11663_0_gram67_run0Rows.map Grid.ofRows
private theorem box11663_0_gram67_run0_eq : (box11663_0_gram61_right.bind (run row11663Orientation.signs 9 0xb26332b0b26332b090b670b360b3b26332b0)) = box11663_0_gram67_run0 := by decide +kernel

private theorem box11663_0_gram67_run : box11663_0_gram61_right.bind (run row11663Orientation.signs 9 0xb26332b0b26332b090b670b360b3b26332b0) = box11663_0_gram67_run0 :=
  box11663_0_gram67_run0_eq

private def box11663_0_gram67_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_0_gram67_run0 0 0 3 11 (85065168438236) false).map Grid.toRows)
private def box11663_0_gram67_left : Option (Grid 12) := box11663_0_gram67_leftRows.map Grid.ofRows
private theorem box11663_0_gram67_left_eq : splitChild? row11663Orientation.signs box11663_0_gram67_run0 0 0 3 11 (85065168438236) false = box11663_0_gram67_left := by decide +kernel

private def box11663_0_gram67_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_0_gram67_run0 0 0 3 11 (85065168438236) true).map Grid.toRows)
private def box11663_0_gram67_right : Option (Grid 12) := box11663_0_gram67_rightRows.map Grid.ofRows
private theorem box11663_0_gram67_right_eq : splitChild? row11663Orientation.signs box11663_0_gram67_run0 0 0 3 11 (85065168438236) true = box11663_0_gram67_right := by decide +kernel

private def box11663_0_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_0_gram67_left.bind (run row11663Orientation.signs 11 0x213072b3603232b082b670b3b26372b032b0b230b130))).map Grid.toRows)
private def box11663_0_gram68_run0 : Option (Grid 12) := box11663_0_gram68_run0Rows.map Grid.ofRows
private theorem box11663_0_gram68_run0_eq : (box11663_0_gram67_left.bind (run row11663Orientation.signs 11 0x213072b3603232b082b670b3b26372b032b0b230b130)) = box11663_0_gram68_run0 := by decide +kernel

private theorem box11663_0_gram68_run : box11663_0_gram67_left.bind (run row11663Orientation.signs 11 0x213072b3603232b082b670b3b26372b032b0b230b130) = box11663_0_gram68_run0 :=
  box11663_0_gram68_run0_eq

private def box11663_0_gram68_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_0_gram68_run0 0 0 8 11 (-85065168438236) false).map Grid.toRows)
private def box11663_0_gram68_left : Option (Grid 12) := box11663_0_gram68_leftRows.map Grid.ofRows
private theorem box11663_0_gram68_left_eq : splitChild? row11663Orientation.signs box11663_0_gram68_run0 0 0 8 11 (-85065168438236) false = box11663_0_gram68_left := by decide +kernel

private def box11663_0_gram68_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_0_gram68_run0 0 0 8 11 (-85065168438236) true).map Grid.toRows)
private def box11663_0_gram68_right : Option (Grid 12) := box11663_0_gram68_rightRows.map Grid.ofRows
private theorem box11663_0_gram68_right_eq : splitChild? row11663Orientation.signs box11663_0_gram68_run0 0 0 8 11 (-85065168438236) true = box11663_0_gram68_right := by decide +kernel

private def box11663_0_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_0_gram68_left.bind (run row11663Orientation.signs 13 0x61b991b8b19861989183613293808130613096b890b880b681b3))).map Grid.toRows)
private def box11663_0_gram69_run0 : Option (Grid 12) := box11663_0_gram69_run0Rows.map Grid.ofRows
private theorem box11663_0_gram69_run0_eq : (box11663_0_gram68_left.bind (run row11663Orientation.signs 13 0x61b991b8b19861989183613293808130613096b890b880b681b3)) = box11663_0_gram69_run0 := by decide +kernel

private theorem box11663_0_gram69_run : box11663_0_gram68_left.bind (run row11663Orientation.signs 13 0x61b991b8b19861989183613293808130613096b890b880b681b3) = box11663_0_gram69_run0 :=
  box11663_0_gram69_run0_eq

def box11663_0_gram69 : Tree 12 := .close 13 0x61b991b8b19861989183613293808130613096b890b880b681b3
private theorem box11663_0_gram69_checked : box11663_0_gram69.checkToFrom row11663Orientation.signs (fun _ => false) box11663_0_gram68_left = true :=
  Tree.checkToFrom_close_eq box11663_0_gram69_run (by decide +kernel)

private def box11663_0_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_0_gram68_right.bind (run row11663Orientation.signs 26 0x316061b96398619881b2b1929132923193b893b691b6928682b3b263917261329780613096b863b890b860b8928687b382b387b0))).map Grid.toRows)
private def box11663_0_gram70_run0 : Option (Grid 12) := box11663_0_gram70_run0Rows.map Grid.ofRows
private theorem box11663_0_gram70_run0_eq : (box11663_0_gram68_right.bind (run row11663Orientation.signs 26 0x316061b96398619881b2b1929132923193b893b691b6928682b3b263917261329780613096b863b890b860b8928687b382b387b0)) = box11663_0_gram70_run0 := by decide +kernel

private theorem box11663_0_gram70_run : box11663_0_gram68_right.bind (run row11663Orientation.signs 26 0x316061b96398619881b2b1929132923193b893b691b6928682b3b263917261329780613096b863b890b860b8928687b382b387b0) = box11663_0_gram70_run0 :=
  box11663_0_gram70_run0_eq

def box11663_0_gram70 : Tree 12 := .close 26 0x316061b96398619881b2b1929132923193b893b691b6928682b3b263917261329780613096b863b890b860b8928687b382b387b0
private theorem box11663_0_gram70_checked : box11663_0_gram70.checkToFrom row11663Orientation.signs (fun _ => false) box11663_0_gram68_right = true :=
  Tree.checkToFrom_close_eq box11663_0_gram70_run (by decide +kernel)

def box11663_0_gram68 : Tree 12 := .split 11 0x213072b3603232b082b670b3b26372b032b0b230b130 8 11 (-85065168438236) box11663_0_gram69 box11663_0_gram70
private theorem box11663_0_gram68_checked : box11663_0_gram68.checkToFrom row11663Orientation.signs (fun _ => false) box11663_0_gram67_left = true :=
  Tree.checkToFrom_split_eq box11663_0_gram68_run box11663_0_gram68_left_eq box11663_0_gram68_right_eq box11663_0_gram69_checked box11663_0_gram70_checked

private def box11663_0_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_0_gram67_right.bind (run row11663Orientation.signs 6 0xb28682b082b6b26332b0b130))).map Grid.toRows)
private def box11663_0_gram71_run0 : Option (Grid 12) := box11663_0_gram71_run0Rows.map Grid.ofRows
private theorem box11663_0_gram71_run0_eq : (box11663_0_gram67_right.bind (run row11663Orientation.signs 6 0xb28682b082b6b26332b0b130)) = box11663_0_gram71_run0 := by decide +kernel

private theorem box11663_0_gram71_run : box11663_0_gram67_right.bind (run row11663Orientation.signs 6 0xb28682b082b6b26332b0b130) = box11663_0_gram71_run0 :=
  box11663_0_gram71_run0_eq

private def box11663_0_gram71_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_0_gram71_run0 0 0 8 11 (-85065168438236) false).map Grid.toRows)
private def box11663_0_gram71_left : Option (Grid 12) := box11663_0_gram71_leftRows.map Grid.ofRows
private theorem box11663_0_gram71_left_eq : splitChild? row11663Orientation.signs box11663_0_gram71_run0 0 0 8 11 (-85065168438236) false = box11663_0_gram71_left := by decide +kernel

private def box11663_0_gram71_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_0_gram71_run0 0 0 8 11 (-85065168438236) true).map Grid.toRows)
private def box11663_0_gram71_right : Option (Grid 12) := box11663_0_gram71_rightRows.map Grid.ofRows
private theorem box11663_0_gram71_right_eq : splitChild? row11663Orientation.signs box11663_0_gram71_run0 0 0 8 11 (-85065168438236) true = box11663_0_gram71_right := by decide +kernel

private def box11663_0_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_0_gram71_left.bind (run row11663Orientation.signs 32 0x904340914381908140818431903180319321213081b991b890b8b19880b6b08691839263603232b09380813096b893b890b860b892b680b6b28681b3603232b0))).map Grid.toRows)
private def box11663_0_gram72_run0 : Option (Grid 12) := box11663_0_gram72_run0Rows.map Grid.ofRows
private theorem box11663_0_gram72_run0_eq : (box11663_0_gram71_left.bind (run row11663Orientation.signs 32 0x904340914381908140818431903180319321213081b991b890b8b19880b6b08691839263603232b09380813096b893b890b860b892b680b6b28681b3603232b0)) = box11663_0_gram72_run0 := by decide +kernel

private theorem box11663_0_gram72_run : box11663_0_gram71_left.bind (run row11663Orientation.signs 32 0x904340914381908140818431903180319321213081b991b890b8b19880b6b08691839263603232b09380813096b893b890b860b892b680b6b28681b3603232b0) = box11663_0_gram72_run0 :=
  box11663_0_gram72_run0_eq

def box11663_0_gram72 : Tree 12 := .close 32 0x904340914381908140818431903180319321213081b991b890b8b19880b6b08691839263603232b09380813096b893b890b860b892b680b6b28681b3603232b0
private theorem box11663_0_gram72_checked : box11663_0_gram72.checkToFrom row11663Orientation.signs (fun _ => false) box11663_0_gram71_left = true :=
  Tree.checkToFrom_close_eq box11663_0_gram72_run (by decide +kernel)

private def box11663_0_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_0_gram71_right.bind (run row11663Orientation.signs 14 0x9380213090b8b286928682b032b0b28682b096b893b863b8b28682b0))).map Grid.toRows)
private def box11663_0_gram73_run0 : Option (Grid 12) := box11663_0_gram73_run0Rows.map Grid.ofRows
private theorem box11663_0_gram73_run0_eq : (box11663_0_gram71_right.bind (run row11663Orientation.signs 14 0x9380213090b8b286928682b032b0b28682b096b893b863b8b28682b0)) = box11663_0_gram73_run0 := by decide +kernel

private theorem box11663_0_gram73_run : box11663_0_gram71_right.bind (run row11663Orientation.signs 14 0x9380213090b8b286928682b032b0b28682b096b893b863b8b28682b0) = box11663_0_gram73_run0 :=
  box11663_0_gram73_run0_eq

private def box11663_0_gram73_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_0_gram73_run0 0 0 0 11 (105802185305948) false).map Grid.toRows)
private def box11663_0_gram73_left : Option (Grid 12) := box11663_0_gram73_leftRows.map Grid.ofRows
private theorem box11663_0_gram73_left_eq : splitChild? row11663Orientation.signs box11663_0_gram73_run0 0 0 0 11 (105802185305948) false = box11663_0_gram73_left := by decide +kernel

private def box11663_0_gram73_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_0_gram73_run0 0 0 0 11 (105802185305948) true).map Grid.toRows)
private def box11663_0_gram73_right : Option (Grid 12) := box11663_0_gram73_rightRows.map Grid.ofRows
private theorem box11663_0_gram73_right_eq : splitChild? row11663Orientation.signs box11663_0_gram73_run0 0 0 0 11 (105802185305948) true = box11663_0_gram73_right := by decide +kernel

private def box11663_0_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_0_gram73_left.bind (run row11663Orientation.signs 22 0x21b9b28692b393b2b19291329231932182b032b09380213021b990b880b6b28692869132603282b032b0b130))).map Grid.toRows)
private def box11663_0_gram74_run0 : Option (Grid 12) := box11663_0_gram74_run0Rows.map Grid.ofRows
private theorem box11663_0_gram74_run0_eq : (box11663_0_gram73_left.bind (run row11663Orientation.signs 22 0x21b9b28692b393b2b19291329231932182b032b09380213021b990b880b6b28692869132603282b032b0b130)) = box11663_0_gram74_run0 := by decide +kernel

private theorem box11663_0_gram74_run : box11663_0_gram73_left.bind (run row11663Orientation.signs 22 0x21b9b28692b393b2b19291329231932182b032b09380213021b990b880b6b28692869132603282b032b0b130) = box11663_0_gram74_run0 :=
  box11663_0_gram74_run0_eq

def box11663_0_gram74 : Tree 12 := .close 22 0x21b9b28692b393b2b19291329231932182b032b09380213021b990b880b6b28692869132603282b032b0b130
private theorem box11663_0_gram74_checked : box11663_0_gram74.checkToFrom row11663Orientation.signs (fun _ => false) box11663_0_gram73_left = true :=
  Tree.checkToFrom_close_eq box11663_0_gram74_run (by decide +kernel)

private def box11663_0_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_0_gram73_right.bind (run row11663Orientation.signs 26 0x63212130321061b921b991b86198928691329231932193808130213090b882b680b6b286928681b39132603282b032b0b230b130))).map Grid.toRows)
private def box11663_0_gram75_run0 : Option (Grid 12) := box11663_0_gram75_run0Rows.map Grid.ofRows
private theorem box11663_0_gram75_run0_eq : (box11663_0_gram73_right.bind (run row11663Orientation.signs 26 0x63212130321061b921b991b86198928691329231932193808130213090b882b680b6b286928681b39132603282b032b0b230b130)) = box11663_0_gram75_run0 := by decide +kernel

private theorem box11663_0_gram75_run : box11663_0_gram73_right.bind (run row11663Orientation.signs 26 0x63212130321061b921b991b86198928691329231932193808130213090b882b680b6b286928681b39132603282b032b0b230b130) = box11663_0_gram75_run0 :=
  box11663_0_gram75_run0_eq

def box11663_0_gram75 : Tree 12 := .close 26 0x63212130321061b921b991b86198928691329231932193808130213090b882b680b6b286928681b39132603282b032b0b230b130
private theorem box11663_0_gram75_checked : box11663_0_gram75.checkToFrom row11663Orientation.signs (fun _ => false) box11663_0_gram73_right = true :=
  Tree.checkToFrom_close_eq box11663_0_gram75_run (by decide +kernel)

def box11663_0_gram73 : Tree 12 := .split 14 0x9380213090b8b286928682b032b0b28682b096b893b863b8b28682b0 0 11 (105802185305948) box11663_0_gram74 box11663_0_gram75
private theorem box11663_0_gram73_checked : box11663_0_gram73.checkToFrom row11663Orientation.signs (fun _ => false) box11663_0_gram71_right = true :=
  Tree.checkToFrom_split_eq box11663_0_gram73_run box11663_0_gram73_left_eq box11663_0_gram73_right_eq box11663_0_gram74_checked box11663_0_gram75_checked

def box11663_0_gram71 : Tree 12 := .split 6 0xb28682b082b6b26332b0b130 8 11 (-85065168438236) box11663_0_gram72 box11663_0_gram73
private theorem box11663_0_gram71_checked : box11663_0_gram71.checkToFrom row11663Orientation.signs (fun _ => false) box11663_0_gram67_right = true :=
  Tree.checkToFrom_split_eq box11663_0_gram71_run box11663_0_gram71_left_eq box11663_0_gram71_right_eq box11663_0_gram72_checked box11663_0_gram73_checked

def box11663_0_gram67 : Tree 12 := .split 9 0xb26332b0b26332b090b670b360b3b26332b0 3 11 (85065168438236) box11663_0_gram68 box11663_0_gram71
private theorem box11663_0_gram67_checked : box11663_0_gram67.checkToFrom row11663Orientation.signs (fun _ => false) box11663_0_gram61_right = true :=
  Tree.checkToFrom_split_eq box11663_0_gram67_run box11663_0_gram67_left_eq box11663_0_gram67_right_eq box11663_0_gram68_checked box11663_0_gram71_checked

def box11663_0_gram61 : Tree 12 := .split 2 0x96b882b6 0 11 (86131158558049) box11663_0_gram62 box11663_0_gram67
private theorem box11663_0_gram61_checked : box11663_0_gram61.checkToFrom row11663Orientation.signs (fun _ => false) box11663_0_gram60_left = true :=
  Tree.checkToFrom_split_eq box11663_0_gram61_run box11663_0_gram61_left_eq box11663_0_gram61_right_eq box11663_0_gram62_checked box11663_0_gram67_checked

private def box11663_0_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_0_gram60_right.bind (run row11663Orientation.signs 32 0x932121309310329892b682b690b6b896b296829692862193b2639263603292319031829032609130213096b8609882b690b6926360329231903132609130213093b890b863986098b896603290313260913096b893b890b860b8639892b6b896918396b893b893b663b8b89681b396b890b6b89696b8))).map Grid.toRows)
private def box11663_0_gram76_run0 : Option (Grid 12) := box11663_0_gram76_run0Rows.map Grid.ofRows
private theorem box11663_0_gram76_run0_eq : (box11663_0_gram60_right.bind (run row11663Orientation.signs 32 0x932121309310329892b682b690b6b896b296829692862193b2639263603292319031829032609130213096b8609882b690b6926360329231903132609130213093b890b863986098b896603290313260913096b893b890b860b8639892b6b896918396b893b893b663b8b89681b396b890b6b89696b8)) = box11663_0_gram76_run0 := by decide +kernel

private def box11663_0_gram76_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_0_gram76_run0.bind (run row11663Orientation.signs 27 0x932121309310329892b682b690b6b896b296829692862193b2639263603292319031829032609130213096b8609882b690b692636032))).map Grid.toRows)
private def box11663_0_gram76_run32 : Option (Grid 12) := box11663_0_gram76_run32Rows.map Grid.ofRows
private theorem box11663_0_gram76_run32_eq : (box11663_0_gram76_run0.bind (run row11663Orientation.signs 27 0x932121309310329892b682b690b6b896b296829692862193b2639263603292319031829032609130213096b8609882b690b692636032)) = box11663_0_gram76_run32 := by decide +kernel

private theorem box11663_0_gram76_run : box11663_0_gram60_right.bind (run row11663Orientation.signs 59 0x932121309310329892b682b690b6b896b296829692862193b2639263603292319031829032609130213096b8609882b690b6926360329231903132609130213093b890b863986098b896603290313260913096b893b890b860b8639892b6b896918396b893b893b663b8b89681b396b890b6b89696b8) = box11663_0_gram76_run32 :=
  run_from_eq row11663Orientation.signs 32 27 0x932121309310329892b682b690b6b896b296829692862193b2639263603292319031829032609130213096b8609882b690b6926360329231903132609130213093b890b863986098b896603290313260913096b893b890b860b8639892b6b896918396b893b893b663b8b89681b396b890b6b89696b8 box11663_0_gram76_run0_eq (box11663_0_gram76_run32_eq)

def box11663_0_gram76 : Tree 12 := .close 59 0x932121309310329892b682b690b6b896b296829692862193b2639263603292319031829032609130213096b8609882b690b6926360329231903132609130213093b890b863986098b896603290313260913096b893b890b860b8639892b6b896918396b893b893b663b8b89681b396b890b6b89696b8
private theorem box11663_0_gram76_checked : box11663_0_gram76.checkToFrom row11663Orientation.signs (fun _ => false) box11663_0_gram60_right = true :=
  Tree.checkToFrom_close_eq box11663_0_gram76_run (by decide +kernel)

def box11663_0_gram60 : Tree 12 := .split 2 0xb263b130 8 11 (-61246738316794) box11663_0_gram61 box11663_0_gram76
private theorem box11663_0_gram60_checked : box11663_0_gram60.checkToFrom row11663Orientation.signs (fun _ => false) box11663_0_gram50_right = true :=
  Tree.checkToFrom_split_eq box11663_0_gram60_run box11663_0_gram60_left_eq box11663_0_gram60_right_eq box11663_0_gram61_checked box11663_0_gram76_checked

def box11663_0_gram50 : Tree 12 := .split 0 0x0 3 11 (61246738316794) box11663_0_gram51 box11663_0_gram60
private theorem box11663_0_gram50_checked : box11663_0_gram50.checkToFrom row11663Orientation.signs (fun _ => false) box11663_0_gram49_left = true :=
  Tree.checkToFrom_split_eq box11663_0_gram50_run box11663_0_gram50_left_eq box11663_0_gram50_right_eq box11663_0_gram51_checked box11663_0_gram60_checked

private def box11663_0_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_0_gram49_right.bind (run row11663Orientation.signs 1 0xb230))).map Grid.toRows)
private def box11663_0_gram77_run0 : Option (Grid 12) := box11663_0_gram77_run0Rows.map Grid.ofRows
private theorem box11663_0_gram77_run0_eq : (box11663_0_gram49_right.bind (run row11663Orientation.signs 1 0xb230)) = box11663_0_gram77_run0 := by decide +kernel

private theorem box11663_0_gram77_run : box11663_0_gram49_right.bind (run row11663Orientation.signs 1 0xb230) = box11663_0_gram77_run0 :=
  box11663_0_gram77_run0_eq

private def box11663_0_gram77_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_0_gram77_run0 0 0 3 11 (61246738316794) false).map Grid.toRows)
private def box11663_0_gram77_left : Option (Grid 12) := box11663_0_gram77_leftRows.map Grid.ofRows
private theorem box11663_0_gram77_left_eq : splitChild? row11663Orientation.signs box11663_0_gram77_run0 0 0 3 11 (61246738316794) false = box11663_0_gram77_left := by decide +kernel

private def box11663_0_gram77_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_0_gram77_run0 0 0 3 11 (61246738316794) true).map Grid.toRows)
private def box11663_0_gram77_right : Option (Grid 12) := box11663_0_gram77_rightRows.map Grid.ofRows
private theorem box11663_0_gram77_right_eq : splitChild? row11663Orientation.signs box11663_0_gram77_run0 0 0 3 11 (61246738316794) true = box11663_0_gram77_right := by decide +kernel

private def box11663_0_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_0_gram77_left.bind (run row11663Orientation.signs 5 0x632032b660b3b063b230))).map Grid.toRows)
private def box11663_0_gram78_run0 : Option (Grid 12) := box11663_0_gram78_run0Rows.map Grid.ofRows
private theorem box11663_0_gram78_run0_eq : (box11663_0_gram77_left.bind (run row11663Orientation.signs 5 0x632032b660b3b063b230)) = box11663_0_gram78_run0 := by decide +kernel

private theorem box11663_0_gram78_run : box11663_0_gram77_left.bind (run row11663Orientation.signs 5 0x632032b660b3b063b230) = box11663_0_gram78_run0 :=
  box11663_0_gram78_run0_eq

def box11663_0_gram78 : Tree 12 := .close 5 0x632032b660b3b063b230
private theorem box11663_0_gram78_checked : box11663_0_gram78.checkToFrom row11663Orientation.signs (fun _ => false) box11663_0_gram77_left = true :=
  Tree.checkToFrom_close_eq box11663_0_gram78_run (by decide +kernel)

private def box11663_0_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_0_gram77_right.bind (run row11663Orientation.signs 1 0x3260))).map Grid.toRows)
private def box11663_0_gram79_run0 : Option (Grid 12) := box11663_0_gram79_run0Rows.map Grid.ofRows
private theorem box11663_0_gram79_run0_eq : (box11663_0_gram77_right.bind (run row11663Orientation.signs 1 0x3260)) = box11663_0_gram79_run0 := by decide +kernel

private theorem box11663_0_gram79_run : box11663_0_gram77_right.bind (run row11663Orientation.signs 1 0x3260) = box11663_0_gram79_run0 :=
  box11663_0_gram79_run0_eq

private def box11663_0_gram79_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_0_gram79_run0 0 0 8 11 (-61246738316794) false).map Grid.toRows)
private def box11663_0_gram79_left : Option (Grid 12) := box11663_0_gram79_leftRows.map Grid.ofRows
private theorem box11663_0_gram79_left_eq : splitChild? row11663Orientation.signs box11663_0_gram79_run0 0 0 8 11 (-61246738316794) false = box11663_0_gram79_left := by decide +kernel

private def box11663_0_gram79_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_0_gram79_run0 0 0 8 11 (-61246738316794) true).map Grid.toRows)
private def box11663_0_gram79_right : Option (Grid 12) := box11663_0_gram79_rightRows.map Grid.ofRows
private theorem box11663_0_gram79_right_eq : splitChild? row11663Orientation.signs box11663_0_gram79_run0 0 0 8 11 (-61246738316794) true = box11663_0_gram79_right := by decide +kernel

private def box11663_0_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_0_gram79_left.bind (run row11663Orientation.signs 2 0x96b882b6))).map Grid.toRows)
private def box11663_0_gram80_run0 : Option (Grid 12) := box11663_0_gram80_run0Rows.map Grid.ofRows
private theorem box11663_0_gram80_run0_eq : (box11663_0_gram79_left.bind (run row11663Orientation.signs 2 0x96b882b6)) = box11663_0_gram80_run0 := by decide +kernel

private theorem box11663_0_gram80_run : box11663_0_gram79_left.bind (run row11663Orientation.signs 2 0x96b882b6) = box11663_0_gram80_run0 :=
  box11663_0_gram80_run0_eq

private def box11663_0_gram80_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_0_gram80_run0 0 0 0 11 (164815265549647) false).map Grid.toRows)
private def box11663_0_gram80_left : Option (Grid 12) := box11663_0_gram80_leftRows.map Grid.ofRows
private theorem box11663_0_gram80_left_eq : splitChild? row11663Orientation.signs box11663_0_gram80_run0 0 0 0 11 (164815265549647) false = box11663_0_gram80_left := by decide +kernel

private def box11663_0_gram80_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_0_gram80_run0 0 0 0 11 (164815265549647) true).map Grid.toRows)
private def box11663_0_gram80_right : Option (Grid 12) := box11663_0_gram80_rightRows.map Grid.ofRows
private theorem box11663_0_gram80_right_eq : splitChild? row11663Orientation.signs box11663_0_gram80_run0 0 0 0 11 (164815265549647) true = box11663_0_gram80_right := by decide +kernel

private def box11663_0_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_0_gram80_left.bind (run row11663Orientation.signs 7 0xb280b26372b032b070b3b26332b0))).map Grid.toRows)
private def box11663_0_gram81_run0 : Option (Grid 12) := box11663_0_gram81_run0Rows.map Grid.ofRows
private theorem box11663_0_gram81_run0_eq : (box11663_0_gram80_left.bind (run row11663Orientation.signs 7 0xb280b26372b032b070b3b26332b0)) = box11663_0_gram81_run0 := by decide +kernel

private theorem box11663_0_gram81_run : box11663_0_gram80_left.bind (run row11663Orientation.signs 7 0xb280b26372b032b070b3b26332b0) = box11663_0_gram81_run0 :=
  box11663_0_gram81_run0_eq

private def box11663_0_gram81_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_0_gram81_run0 0 0 3 11 (85065168438236) false).map Grid.toRows)
private def box11663_0_gram81_left : Option (Grid 12) := box11663_0_gram81_leftRows.map Grid.ofRows
private theorem box11663_0_gram81_left_eq : splitChild? row11663Orientation.signs box11663_0_gram81_run0 0 0 3 11 (85065168438236) false = box11663_0_gram81_left := by decide +kernel

private def box11663_0_gram81_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_0_gram81_run0 0 0 3 11 (85065168438236) true).map Grid.toRows)
private def box11663_0_gram81_right : Option (Grid 12) := box11663_0_gram81_rightRows.map Grid.ofRows
private theorem box11663_0_gram81_right_eq : splitChild? row11663Orientation.signs box11663_0_gram81_run0 0 0 3 11 (85065168438236) true = box11663_0_gram81_right := by decide +kernel

private def box11663_0_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_0_gram81_left.bind (run row11663Orientation.signs 3 0xb32032b6b230))).map Grid.toRows)
private def box11663_0_gram82_run0 : Option (Grid 12) := box11663_0_gram82_run0Rows.map Grid.ofRows
private theorem box11663_0_gram82_run0_eq : (box11663_0_gram81_left.bind (run row11663Orientation.signs 3 0xb32032b6b230)) = box11663_0_gram82_run0 := by decide +kernel

private theorem box11663_0_gram82_run : box11663_0_gram81_left.bind (run row11663Orientation.signs 3 0xb32032b6b230) = box11663_0_gram82_run0 :=
  box11663_0_gram82_run0_eq

def box11663_0_gram82 : Tree 12 := .close 3 0xb32032b6b230
private theorem box11663_0_gram82_checked : box11663_0_gram82.checkToFrom row11663Orientation.signs (fun _ => false) box11663_0_gram81_left = true :=
  Tree.checkToFrom_close_eq box11663_0_gram82_run (by decide +kernel)

private def box11663_0_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_0_gram81_right.bind (run row11663Orientation.signs 32 0x42a5a493a29342939243a39293829321432121303210928642a5a2934293218392438231932143212130321092b892b691b6b28642a5a2832183a2736132938143818431823121303210619891b672b32183813221303210619891b6b286218382312130321061989183218381326132823121303210218381b232b061302130a3b8b26332b0b130))).map Grid.toRows)
private def box11663_0_gram83_run0 : Option (Grid 12) := box11663_0_gram83_run0Rows.map Grid.ofRows
private theorem box11663_0_gram83_run0_eq : (box11663_0_gram81_right.bind (run row11663Orientation.signs 32 0x42a5a493a29342939243a39293829321432121303210928642a5a2934293218392438231932143212130321092b892b691b6b28642a5a2832183a2736132938143818431823121303210619891b672b32183813221303210619891b6b286218382312130321061989183218381326132823121303210218381b232b061302130a3b8b26332b0b130)) = box11663_0_gram83_run0 := by decide +kernel

private def box11663_0_gram83_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_0_gram83_run0.bind (run row11663Orientation.signs 32 0x42a5a493a29342939243a39293829321432121303210928642a5a2934293218392438231932143212130321092b892b691b6b28642a5a2832183a273613293814381843182312130))).map Grid.toRows)
private def box11663_0_gram83_run32 : Option (Grid 12) := box11663_0_gram83_run32Rows.map Grid.ofRows
private theorem box11663_0_gram83_run32_eq : (box11663_0_gram83_run0.bind (run row11663Orientation.signs 32 0x42a5a493a29342939243a39293829321432121303210928642a5a2934293218392438231932143212130321092b892b691b6b28642a5a2832183a273613293814381843182312130)) = box11663_0_gram83_run32 := by decide +kernel

private def box11663_0_gram83_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_0_gram83_run32.bind (run row11663Orientation.signs 4 0x42a5a493a2934293))).map Grid.toRows)
private def box11663_0_gram83_run64 : Option (Grid 12) := box11663_0_gram83_run64Rows.map Grid.ofRows
private theorem box11663_0_gram83_run64_eq : (box11663_0_gram83_run32.bind (run row11663Orientation.signs 4 0x42a5a493a2934293)) = box11663_0_gram83_run64 := by decide +kernel

private theorem box11663_0_gram83_run : box11663_0_gram81_right.bind (run row11663Orientation.signs 68 0x42a5a493a29342939243a39293829321432121303210928642a5a2934293218392438231932143212130321092b892b691b6b28642a5a2832183a2736132938143818431823121303210619891b672b32183813221303210619891b6b286218382312130321061989183218381326132823121303210218381b232b061302130a3b8b26332b0b130) = box11663_0_gram83_run64 :=
  run_from_eq row11663Orientation.signs 32 36 0x42a5a493a29342939243a39293829321432121303210928642a5a2934293218392438231932143212130321092b892b691b6b28642a5a2832183a2736132938143818431823121303210619891b672b32183813221303210619891b6b286218382312130321061989183218381326132823121303210218381b232b061302130a3b8b26332b0b130 box11663_0_gram83_run0_eq (run_from_eq row11663Orientation.signs 32 4 0x42a5a493a29342939243a39293829321432121303210928642a5a2934293218392438231932143212130321092b892b691b6b28642a5a2832183a273613293814381843182312130 box11663_0_gram83_run32_eq (box11663_0_gram83_run64_eq))

def box11663_0_gram83 : Tree 12 := .close 68 0x42a5a493a29342939243a39293829321432121303210928642a5a2934293218392438231932143212130321092b892b691b6b28642a5a2832183a2736132938143818431823121303210619891b672b32183813221303210619891b6b286218382312130321061989183218381326132823121303210218381b232b061302130a3b8b26332b0b130
private theorem box11663_0_gram83_checked : box11663_0_gram83.checkToFrom row11663Orientation.signs (fun _ => false) box11663_0_gram81_right = true :=
  Tree.checkToFrom_close_eq box11663_0_gram83_run (by decide +kernel)

def box11663_0_gram81 : Tree 12 := .split 7 0xb280b26372b032b070b3b26332b0 3 11 (85065168438236) box11663_0_gram82 box11663_0_gram83
private theorem box11663_0_gram81_checked : box11663_0_gram81.checkToFrom row11663Orientation.signs (fun _ => false) box11663_0_gram80_left = true :=
  Tree.checkToFrom_split_eq box11663_0_gram81_run box11663_0_gram81_left_eq box11663_0_gram81_right_eq box11663_0_gram82_checked box11663_0_gram83_checked

private def box11663_0_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_0_gram80_right.bind (run row11663Orientation.signs 13 0x82b1b82182b0b280b230b1302130b32082b632b6b26332b0b230))).map Grid.toRows)
private def box11663_0_gram84_run0 : Option (Grid 12) := box11663_0_gram84_run0Rows.map Grid.ofRows
private theorem box11663_0_gram84_run0_eq : (box11663_0_gram80_right.bind (run row11663Orientation.signs 13 0x82b1b82182b0b280b230b1302130b32082b632b6b26332b0b230)) = box11663_0_gram84_run0 := by decide +kernel

private theorem box11663_0_gram84_run : box11663_0_gram80_right.bind (run row11663Orientation.signs 13 0x82b1b82182b0b280b230b1302130b32082b632b6b26332b0b230) = box11663_0_gram84_run0 :=
  box11663_0_gram84_run0_eq

def box11663_0_gram84 : Tree 12 := .close 13 0x82b1b82182b0b280b230b1302130b32082b632b6b26332b0b230
private theorem box11663_0_gram84_checked : box11663_0_gram84.checkToFrom row11663Orientation.signs (fun _ => false) box11663_0_gram80_right = true :=
  Tree.checkToFrom_close_eq box11663_0_gram84_run (by decide +kernel)

def box11663_0_gram80 : Tree 12 := .split 2 0x96b882b6 0 11 (164815265549647) box11663_0_gram81 box11663_0_gram84
private theorem box11663_0_gram80_checked : box11663_0_gram80.checkToFrom row11663Orientation.signs (fun _ => false) box11663_0_gram79_left = true :=
  Tree.checkToFrom_split_eq box11663_0_gram80_run box11663_0_gram80_left_eq box11663_0_gram80_right_eq box11663_0_gram81_checked box11663_0_gram84_checked

private def box11663_0_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_0_gram79_right.bind (run row11663Orientation.signs 30 0x632032b860b882b680b6b896b263b0636032326096b860b863986098b89696b893b890b893b690b6b89660b3b063603296b863b8b89696b8b89696b8))).map Grid.toRows)
private def box11663_0_gram85_run0 : Option (Grid 12) := box11663_0_gram85_run0Rows.map Grid.ofRows
private theorem box11663_0_gram85_run0_eq : (box11663_0_gram79_right.bind (run row11663Orientation.signs 30 0x632032b860b882b680b6b896b263b0636032326096b860b863986098b89696b893b890b893b690b6b89660b3b063603296b863b8b89696b8b89696b8)) = box11663_0_gram85_run0 := by decide +kernel

private theorem box11663_0_gram85_run : box11663_0_gram79_right.bind (run row11663Orientation.signs 30 0x632032b860b882b680b6b896b263b0636032326096b860b863986098b89696b893b890b893b690b6b89660b3b063603296b863b8b89696b8b89696b8) = box11663_0_gram85_run0 :=
  box11663_0_gram85_run0_eq

def box11663_0_gram85 : Tree 12 := .close 30 0x632032b860b882b680b6b896b263b0636032326096b860b863986098b89696b893b890b893b690b6b89660b3b063603296b863b8b89696b8b89696b8
private theorem box11663_0_gram85_checked : box11663_0_gram85.checkToFrom row11663Orientation.signs (fun _ => false) box11663_0_gram79_right = true :=
  Tree.checkToFrom_close_eq box11663_0_gram85_run (by decide +kernel)

def box11663_0_gram79 : Tree 12 := .split 1 0x3260 8 11 (-61246738316794) box11663_0_gram80 box11663_0_gram85
private theorem box11663_0_gram79_checked : box11663_0_gram79.checkToFrom row11663Orientation.signs (fun _ => false) box11663_0_gram77_right = true :=
  Tree.checkToFrom_split_eq box11663_0_gram79_run box11663_0_gram79_left_eq box11663_0_gram79_right_eq box11663_0_gram80_checked box11663_0_gram85_checked

def box11663_0_gram77 : Tree 12 := .split 1 0xb230 3 11 (61246738316794) box11663_0_gram78 box11663_0_gram79
private theorem box11663_0_gram77_checked : box11663_0_gram77.checkToFrom row11663Orientation.signs (fun _ => false) box11663_0_gram49_right = true :=
  Tree.checkToFrom_split_eq box11663_0_gram77_run box11663_0_gram77_left_eq box11663_0_gram77_right_eq box11663_0_gram78_checked box11663_0_gram79_checked

def box11663_0_gram49 : Tree 12 := .split 0 0x0 0 11 (125473212053848) box11663_0_gram50 box11663_0_gram77
theorem box11663_0_gram49_checked : box11663_0_gram49.checkToFrom row11663Orientation.signs (fun _ => false) box11663_0_gram29_right = true :=
  Tree.checkToFrom_split_eq box11663_0_gram49_run box11663_0_gram49_left_eq box11663_0_gram49_right_eq box11663_0_gram50_checked box11663_0_gram77_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
