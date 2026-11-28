module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27031Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27031Box11.Bounds

/-! # Gram checks for row 27031 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27031_11_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_11_gram2_right.bind (run row27031Orientation.signs 1 0x7320))).map Grid.toRows)
private def box27031_11_gram60_run0 : Option (Grid 12) := box27031_11_gram60_run0Rows.map Grid.ofRows
private theorem box27031_11_gram60_run0_eq : (box27031_11_gram2_right.bind (run row27031Orientation.signs 1 0x7320)) = box27031_11_gram60_run0 := by decide +kernel

private theorem box27031_11_gram60_run : box27031_11_gram2_right.bind (run row27031Orientation.signs 1 0x7320) = box27031_11_gram60_run0 :=
  box27031_11_gram60_run0_eq

private def box27031_11_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_11_gram60_run0 0 0 4 7 (-116858542213403) false).map Grid.toRows)
private def box27031_11_gram60_left : Option (Grid 12) := box27031_11_gram60_leftRows.map Grid.ofRows
private theorem box27031_11_gram60_left_eq : splitChild? row27031Orientation.signs box27031_11_gram60_run0 0 0 4 7 (-116858542213403) false = box27031_11_gram60_left := by decide +kernel

private def box27031_11_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_11_gram60_run0 0 0 4 7 (-116858542213403) true).map Grid.toRows)
private def box27031_11_gram60_right : Option (Grid 12) := box27031_11_gram60_rightRows.map Grid.ofRows
private theorem box27031_11_gram60_right_eq : splitChild? row27031Orientation.signs box27031_11_gram60_run0 0 0 4 7 (-116858542213403) true = box27031_11_gram60_right := by decide +kernel

private def box27031_11_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_11_gram60_left.bind (run row27031Orientation.signs 1 0x7194))).map Grid.toRows)
private def box27031_11_gram61_run0 : Option (Grid 12) := box27031_11_gram61_run0Rows.map Grid.ofRows
private theorem box27031_11_gram61_run0_eq : (box27031_11_gram60_left.bind (run row27031Orientation.signs 1 0x7194)) = box27031_11_gram61_run0 := by decide +kernel

private theorem box27031_11_gram61_run : box27031_11_gram60_left.bind (run row27031Orientation.signs 1 0x7194) = box27031_11_gram61_run0 :=
  box27031_11_gram61_run0_eq

private def box27031_11_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_11_gram61_run0 0 0 0 10 (-161436592998150) false).map Grid.toRows)
private def box27031_11_gram61_left : Option (Grid 12) := box27031_11_gram61_leftRows.map Grid.ofRows
private theorem box27031_11_gram61_left_eq : splitChild? row27031Orientation.signs box27031_11_gram61_run0 0 0 0 10 (-161436592998150) false = box27031_11_gram61_left := by decide +kernel

private def box27031_11_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_11_gram61_run0 0 0 0 10 (-161436592998150) true).map Grid.toRows)
private def box27031_11_gram61_right : Option (Grid 12) := box27031_11_gram61_rightRows.map Grid.ofRows
private theorem box27031_11_gram61_right_eq : splitChild? row27031Orientation.signs box27031_11_gram61_run0 0 0 0 10 (-161436592998150) true = box27031_11_gram61_right := by decide +kernel

private def box27031_11_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_11_gram61_left.bind (run row27031Orientation.signs 23 0x21303250521050a1a130213032104231a35021502130321050a14230a13021303210a350215050a1a130a320a410))).map Grid.toRows)
private def box27031_11_gram62_run0 : Option (Grid 12) := box27031_11_gram62_run0Rows.map Grid.ofRows
private theorem box27031_11_gram62_run0_eq : (box27031_11_gram61_left.bind (run row27031Orientation.signs 23 0x21303250521050a1a130213032104231a35021502130321050a14230a13021303210a350215050a1a130a320a410)) = box27031_11_gram62_run0 := by decide +kernel

private theorem box27031_11_gram62_run : box27031_11_gram61_left.bind (run row27031Orientation.signs 23 0x21303250521050a1a130213032104231a35021502130321050a14230a13021303210a350215050a1a130a320a410) = box27031_11_gram62_run0 :=
  box27031_11_gram62_run0_eq

private def box27031_11_gram62_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_11_gram62_run0 0 0 0 7 (162539828117554) false).map Grid.toRows)
private def box27031_11_gram62_left : Option (Grid 12) := box27031_11_gram62_leftRows.map Grid.ofRows
private theorem box27031_11_gram62_left_eq : splitChild? row27031Orientation.signs box27031_11_gram62_run0 0 0 0 7 (162539828117554) false = box27031_11_gram62_left := by decide +kernel

private def box27031_11_gram62_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_11_gram62_run0 0 0 0 7 (162539828117554) true).map Grid.toRows)
private def box27031_11_gram62_right : Option (Grid 12) := box27031_11_gram62_rightRows.map Grid.ofRows
private theorem box27031_11_gram62_right_eq : splitChild? row27031Orientation.signs box27031_11_gram62_run0 0 0 0 7 (162539828117554) true = box27031_11_gram62_right := by decide +kernel

private def box27031_11_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_11_gram62_left.bind (run row27031Orientation.signs 23 0x31202140421042a7a431a37273a021503240a230213042a750a1a341a431a130a372a27032507340a21052104210))).map Grid.toRows)
private def box27031_11_gram63_run0 : Option (Grid 12) := box27031_11_gram63_run0Rows.map Grid.ofRows
private theorem box27031_11_gram63_run0_eq : (box27031_11_gram62_left.bind (run row27031Orientation.signs 23 0x31202140421042a7a431a37273a021503240a230213042a750a1a341a431a130a372a27032507340a21052104210)) = box27031_11_gram63_run0 := by decide +kernel

private theorem box27031_11_gram63_run : box27031_11_gram62_left.bind (run row27031Orientation.signs 23 0x31202140421042a7a431a37273a021503240a230213042a750a1a341a431a130a372a27032507340a21052104210) = box27031_11_gram63_run0 :=
  box27031_11_gram63_run0_eq

def box27031_11_gram63 : Tree 12 := .close 23 0x31202140421042a7a431a37273a021503240a230213042a750a1a341a431a130a372a27032507340a21052104210
private theorem box27031_11_gram63_checked : box27031_11_gram63.checkToFrom row27031Orientation.signs (fun _ => false) box27031_11_gram62_left = true :=
  Tree.checkToFrom_close_eq box27031_11_gram63_run (by decide +kernel)

private def box27031_11_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_11_gram62_right.bind (run row27031Orientation.signs 8 0xa043a372a270325073407320a2105210))).map Grid.toRows)
private def box27031_11_gram64_run0 : Option (Grid 12) := box27031_11_gram64_run0Rows.map Grid.ofRows
private theorem box27031_11_gram64_run0_eq : (box27031_11_gram62_right.bind (run row27031Orientation.signs 8 0xa043a372a270325073407320a2105210)) = box27031_11_gram64_run0 := by decide +kernel

private theorem box27031_11_gram64_run : box27031_11_gram62_right.bind (run row27031Orientation.signs 8 0xa043a372a270325073407320a2105210) = box27031_11_gram64_run0 :=
  box27031_11_gram64_run0_eq

def box27031_11_gram64 : Tree 12 := .close 8 0xa043a372a270325073407320a2105210
private theorem box27031_11_gram64_checked : box27031_11_gram64.checkToFrom row27031Orientation.signs (fun _ => false) box27031_11_gram62_right = true :=
  Tree.checkToFrom_close_eq box27031_11_gram64_run (by decide +kernel)

def box27031_11_gram62 : Tree 12 := .split 23 0x21303250521050a1a130213032104231a35021502130321050a14230a13021303210a350215050a1a130a320a410 0 7 (162539828117554) box27031_11_gram63 box27031_11_gram64
private theorem box27031_11_gram62_checked : box27031_11_gram62.checkToFrom row27031Orientation.signs (fun _ => false) box27031_11_gram61_left = true :=
  Tree.checkToFrom_split_eq box27031_11_gram62_run box27031_11_gram62_left_eq box27031_11_gram62_right_eq box27031_11_gram63_checked box27031_11_gram64_checked

private theorem box27031_11_gram65_run : box27031_11_gram61_right.bind (run row27031Orientation.signs 0 0x0) = box27031_11_gram61_right :=
  run_from_zero row27031Orientation.signs 0 box27031_11_gram61_right

private def box27031_11_gram65_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_11_gram61_right 0 0 0 7 (162539828117554) false).map Grid.toRows)
private def box27031_11_gram65_left : Option (Grid 12) := box27031_11_gram65_leftRows.map Grid.ofRows
private theorem box27031_11_gram65_left_eq : splitChild? row27031Orientation.signs box27031_11_gram61_right 0 0 0 7 (162539828117554) false = box27031_11_gram65_left := by decide +kernel

private def box27031_11_gram65_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_11_gram61_right 0 0 0 7 (162539828117554) true).map Grid.toRows)
private def box27031_11_gram65_right : Option (Grid 12) := box27031_11_gram65_rightRows.map Grid.ofRows
private theorem box27031_11_gram65_right_eq : splitChild? row27031Orientation.signs box27031_11_gram61_right 0 0 0 7 (162539828117554) true = box27031_11_gram65_right := by decide +kernel

private theorem box27031_11_gram66_run : box27031_11_gram65_left.bind (run row27031Orientation.signs 0 0x0) = box27031_11_gram65_left :=
  run_from_zero row27031Orientation.signs 0 box27031_11_gram65_left

private def box27031_11_gram66_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_11_gram65_left 0 0 4 7 (-162539828117555) false).map Grid.toRows)
private def box27031_11_gram66_left : Option (Grid 12) := box27031_11_gram66_leftRows.map Grid.ofRows
private theorem box27031_11_gram66_left_eq : splitChild? row27031Orientation.signs box27031_11_gram65_left 0 0 4 7 (-162539828117555) false = box27031_11_gram66_left := by decide +kernel

private def box27031_11_gram66_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_11_gram65_left 0 0 4 7 (-162539828117555) true).map Grid.toRows)
private def box27031_11_gram66_right : Option (Grid 12) := box27031_11_gram66_rightRows.map Grid.ofRows
private theorem box27031_11_gram66_right_eq : splitChild? row27031Orientation.signs box27031_11_gram65_left 0 0 4 7 (-162539828117555) true = box27031_11_gram66_right := by decide +kernel

private def box27031_11_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_11_gram66_left.bind (run row27031Orientation.signs 4 0x9174a49771947140))).map Grid.toRows)
private def box27031_11_gram67_run0 : Option (Grid 12) := box27031_11_gram67_run0Rows.map Grid.ofRows
private theorem box27031_11_gram67_run0_eq : (box27031_11_gram66_left.bind (run row27031Orientation.signs 4 0x9174a49771947140)) = box27031_11_gram67_run0 := by decide +kernel

private theorem box27031_11_gram67_run : box27031_11_gram66_left.bind (run row27031Orientation.signs 4 0x9174a49771947140) = box27031_11_gram67_run0 :=
  box27031_11_gram67_run0_eq

private def box27031_11_gram67_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_11_gram67_run0 0 0 0 10 (-138044332486372) false).map Grid.toRows)
private def box27031_11_gram67_left : Option (Grid 12) := box27031_11_gram67_leftRows.map Grid.ofRows
private theorem box27031_11_gram67_left_eq : splitChild? row27031Orientation.signs box27031_11_gram67_run0 0 0 0 10 (-138044332486372) false = box27031_11_gram67_left := by decide +kernel

private def box27031_11_gram67_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_11_gram67_run0 0 0 0 10 (-138044332486372) true).map Grid.toRows)
private def box27031_11_gram67_right : Option (Grid 12) := box27031_11_gram67_rightRows.map Grid.ofRows
private theorem box27031_11_gram67_right_eq : splitChild? row27031Orientation.signs box27031_11_gram67_run0 0 0 0 10 (-138044332486372) true = box27031_11_gram67_right := by decide +kernel

private def box27031_11_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_11_gram67_left.bind (run row27031Orientation.signs 1 0xa310))).map Grid.toRows)
private def box27031_11_gram68_run0 : Option (Grid 12) := box27031_11_gram68_run0Rows.map Grid.ofRows
private theorem box27031_11_gram68_run0_eq : (box27031_11_gram67_left.bind (run row27031Orientation.signs 1 0xa310)) = box27031_11_gram68_run0 := by decide +kernel

private theorem box27031_11_gram68_run : box27031_11_gram67_left.bind (run row27031Orientation.signs 1 0xa310) = box27031_11_gram68_run0 :=
  box27031_11_gram68_run0_eq

private def box27031_11_gram68_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_11_gram68_run0 0 0 0 7 (139699185165478) false).map Grid.toRows)
private def box27031_11_gram68_left : Option (Grid 12) := box27031_11_gram68_leftRows.map Grid.ofRows
private theorem box27031_11_gram68_left_eq : splitChild? row27031Orientation.signs box27031_11_gram68_run0 0 0 0 7 (139699185165478) false = box27031_11_gram68_left := by decide +kernel

private def box27031_11_gram68_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_11_gram68_run0 0 0 0 7 (139699185165478) true).map Grid.toRows)
private def box27031_11_gram68_right : Option (Grid 12) := box27031_11_gram68_rightRows.map Grid.ofRows
private theorem box27031_11_gram68_right_eq : splitChild? row27031Orientation.signs box27031_11_gram68_run0 0 0 0 7 (139699185165478) true = box27031_11_gram68_right := by decide +kernel

private def box27031_11_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_11_gram68_left.bind (run row27031Orientation.signs 30 0x2140213032104297214392a132402130429792a1a971423132402130429791a492a1a971423132a021a0a430a1302130a320429732a0a370a2707140))).map Grid.toRows)
private def box27031_11_gram69_run0 : Option (Grid 12) := box27031_11_gram69_run0Rows.map Grid.ofRows
private theorem box27031_11_gram69_run0_eq : (box27031_11_gram68_left.bind (run row27031Orientation.signs 30 0x2140213032104297214392a132402130429792a1a971423132402130429791a492a1a971423132a021a0a430a1302130a320429732a0a370a2707140)) = box27031_11_gram69_run0 := by decide +kernel

private theorem box27031_11_gram69_run : box27031_11_gram68_left.bind (run row27031Orientation.signs 30 0x2140213032104297214392a132402130429792a1a971423132402130429791a492a1a971423132a021a0a430a1302130a320429732a0a370a2707140) = box27031_11_gram69_run0 :=
  box27031_11_gram69_run0_eq

def box27031_11_gram69 : Tree 12 := .close 30 0x2140213032104297214392a132402130429792a1a971423132402130429791a492a1a971423132a021a0a430a1302130a320429732a0a370a2707140
private theorem box27031_11_gram69_checked : box27031_11_gram69.checkToFrom row27031Orientation.signs (fun _ => false) box27031_11_gram68_left = true :=
  Tree.checkToFrom_close_eq box27031_11_gram69_run (by decide +kernel)

private def box27031_11_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_11_gram68_right.bind (run row27031Orientation.signs 19 0x904393419340931091a490a4907292a1a971a430a1302130a3209174a2703270734071407320))).map Grid.toRows)
private def box27031_11_gram70_run0 : Option (Grid 12) := box27031_11_gram70_run0Rows.map Grid.ofRows
private theorem box27031_11_gram70_run0_eq : (box27031_11_gram68_right.bind (run row27031Orientation.signs 19 0x904393419340931091a490a4907292a1a971a430a1302130a3209174a2703270734071407320)) = box27031_11_gram70_run0 := by decide +kernel

private theorem box27031_11_gram70_run : box27031_11_gram68_right.bind (run row27031Orientation.signs 19 0x904393419340931091a490a4907292a1a971a430a1302130a3209174a2703270734071407320) = box27031_11_gram70_run0 :=
  box27031_11_gram70_run0_eq

def box27031_11_gram70 : Tree 12 := .close 19 0x904393419340931091a490a4907292a1a971a430a1302130a3209174a2703270734071407320
private theorem box27031_11_gram70_checked : box27031_11_gram70.checkToFrom row27031Orientation.signs (fun _ => false) box27031_11_gram68_right = true :=
  Tree.checkToFrom_close_eq box27031_11_gram70_run (by decide +kernel)

def box27031_11_gram68 : Tree 12 := .split 1 0xa310 0 7 (139699185165478) box27031_11_gram69 box27031_11_gram70
private theorem box27031_11_gram68_checked : box27031_11_gram68.checkToFrom row27031Orientation.signs (fun _ => false) box27031_11_gram67_left = true :=
  Tree.checkToFrom_split_eq box27031_11_gram68_run box27031_11_gram68_left_eq box27031_11_gram68_right_eq box27031_11_gram69_checked box27031_11_gram70_checked

private def box27031_11_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_11_gram67_right.bind (run row27031Orientation.signs 5 0x213032a0a270a340a130))).map Grid.toRows)
private def box27031_11_gram71_run0 : Option (Grid 12) := box27031_11_gram71_run0Rows.map Grid.ofRows
private theorem box27031_11_gram71_run0_eq : (box27031_11_gram67_right.bind (run row27031Orientation.signs 5 0x213032a0a270a340a130)) = box27031_11_gram71_run0 := by decide +kernel

private theorem box27031_11_gram71_run : box27031_11_gram67_right.bind (run row27031Orientation.signs 5 0x213032a0a270a340a130) = box27031_11_gram71_run0 :=
  box27031_11_gram71_run0_eq

private def box27031_11_gram71_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_11_gram71_run0 0 0 0 7 (139699185165478) false).map Grid.toRows)
private def box27031_11_gram71_left : Option (Grid 12) := box27031_11_gram71_leftRows.map Grid.ofRows
private theorem box27031_11_gram71_left_eq : splitChild? row27031Orientation.signs box27031_11_gram71_run0 0 0 0 7 (139699185165478) false = box27031_11_gram71_left := by decide +kernel

private def box27031_11_gram71_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_11_gram71_run0 0 0 0 7 (139699185165478) true).map Grid.toRows)
private def box27031_11_gram71_right : Option (Grid 12) := box27031_11_gram71_rightRows.map Grid.ofRows
private theorem box27031_11_gram71_right_eq : splitChild? row27031Orientation.signs box27031_11_gram71_run0 0 0 0 7 (139699185165478) true = box27031_11_gram71_right := by decide +kernel

private def box27031_11_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_11_gram71_left.bind (run row27031Orientation.signs 9 0x42312130429792a1a97132a0a130a320a270))).map Grid.toRows)
private def box27031_11_gram72_run0 : Option (Grid 12) := box27031_11_gram72_run0Rows.map Grid.ofRows
private theorem box27031_11_gram72_run0_eq : (box27031_11_gram71_left.bind (run row27031Orientation.signs 9 0x42312130429792a1a97132a0a130a320a270)) = box27031_11_gram72_run0 := by decide +kernel

private theorem box27031_11_gram72_run : box27031_11_gram71_left.bind (run row27031Orientation.signs 9 0x42312130429792a1a97132a0a130a320a270) = box27031_11_gram72_run0 :=
  box27031_11_gram72_run0_eq

private def box27031_11_gram72_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_11_gram72_run0 0 0 4 7 (-185380471069631) false).map Grid.toRows)
private def box27031_11_gram72_left : Option (Grid 12) := box27031_11_gram72_leftRows.map Grid.ofRows
private theorem box27031_11_gram72_left_eq : splitChild? row27031Orientation.signs box27031_11_gram72_run0 0 0 4 7 (-185380471069631) false = box27031_11_gram72_left := by decide +kernel

private def box27031_11_gram72_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_11_gram72_run0 0 0 4 7 (-185380471069631) true).map Grid.toRows)
private def box27031_11_gram72_right : Option (Grid 12) := box27031_11_gram72_rightRows.map Grid.ofRows
private theorem box27031_11_gram72_right_eq : splitChild? row27031Orientation.signs box27031_11_gram72_run0 0 0 4 7 (-185380471069631) true = box27031_11_gram72_right := by decide +kernel

private def box27031_11_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_11_gram72_left.bind (run row27031Orientation.signs 17 0x93419340914090439372907292a1a9719071934132a0a340a4977194917473407140))).map Grid.toRows)
private def box27031_11_gram73_run0 : Option (Grid 12) := box27031_11_gram73_run0Rows.map Grid.ofRows
private theorem box27031_11_gram73_run0_eq : (box27031_11_gram72_left.bind (run row27031Orientation.signs 17 0x93419340914090439372907292a1a9719071934132a0a340a4977194917473407140)) = box27031_11_gram73_run0 := by decide +kernel

private theorem box27031_11_gram73_run : box27031_11_gram72_left.bind (run row27031Orientation.signs 17 0x93419340914090439372907292a1a9719071934132a0a340a4977194917473407140) = box27031_11_gram73_run0 :=
  box27031_11_gram73_run0_eq

def box27031_11_gram73 : Tree 12 := .close 17 0x93419340914090439372907292a1a9719071934132a0a340a4977194917473407140
private theorem box27031_11_gram73_checked : box27031_11_gram73.checkToFrom row27031Orientation.signs (fun _ => false) box27031_11_gram72_left = true :=
  Tree.checkToFrom_close_eq box27031_11_gram73_run (by decide +kernel)

private def box27031_11_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_11_gram72_right.bind (run row27031Orientation.signs 7 0x429792a492a1a971a47142707140))).map Grid.toRows)
private def box27031_11_gram74_run0 : Option (Grid 12) := box27031_11_gram74_run0Rows.map Grid.ofRows
private theorem box27031_11_gram74_run0_eq : (box27031_11_gram72_right.bind (run row27031Orientation.signs 7 0x429792a492a1a971a47142707140)) = box27031_11_gram74_run0 := by decide +kernel

private theorem box27031_11_gram74_run : box27031_11_gram72_right.bind (run row27031Orientation.signs 7 0x429792a492a1a971a47142707140) = box27031_11_gram74_run0 :=
  box27031_11_gram74_run0_eq

def box27031_11_gram74 : Tree 12 := .close 7 0x429792a492a1a971a47142707140
private theorem box27031_11_gram74_checked : box27031_11_gram74.checkToFrom row27031Orientation.signs (fun _ => false) box27031_11_gram72_right = true :=
  Tree.checkToFrom_close_eq box27031_11_gram74_run (by decide +kernel)

def box27031_11_gram72 : Tree 12 := .split 9 0x42312130429792a1a97132a0a130a320a270 4 7 (-185380471069631) box27031_11_gram73 box27031_11_gram74
private theorem box27031_11_gram72_checked : box27031_11_gram72.checkToFrom row27031Orientation.signs (fun _ => false) box27031_11_gram71_left = true :=
  Tree.checkToFrom_split_eq box27031_11_gram72_run box27031_11_gram72_left_eq box27031_11_gram72_right_eq box27031_11_gram73_checked box27031_11_gram74_checked

private def box27031_11_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_11_gram71_right.bind (run row27031Orientation.signs 27 0x2140213032104297214392a13240429792a491a4a971423132a021a0a430a1302130a3204297917492a1a97132a0a370a27071407320))).map Grid.toRows)
private def box27031_11_gram75_run0 : Option (Grid 12) := box27031_11_gram75_run0Rows.map Grid.ofRows
private theorem box27031_11_gram75_run0_eq : (box27031_11_gram71_right.bind (run row27031Orientation.signs 27 0x2140213032104297214392a13240429792a491a4a971423132a021a0a430a1302130a3204297917492a1a97132a0a370a27071407320)) = box27031_11_gram75_run0 := by decide +kernel

private theorem box27031_11_gram75_run : box27031_11_gram71_right.bind (run row27031Orientation.signs 27 0x2140213032104297214392a13240429792a491a4a971423132a021a0a430a1302130a3204297917492a1a97132a0a370a27071407320) = box27031_11_gram75_run0 :=
  box27031_11_gram75_run0_eq

def box27031_11_gram75 : Tree 12 := .close 27 0x2140213032104297214392a13240429792a491a4a971423132a021a0a430a1302130a3204297917492a1a97132a0a370a27071407320
private theorem box27031_11_gram75_checked : box27031_11_gram75.checkToFrom row27031Orientation.signs (fun _ => false) box27031_11_gram71_right = true :=
  Tree.checkToFrom_close_eq box27031_11_gram75_run (by decide +kernel)

def box27031_11_gram71 : Tree 12 := .split 5 0x213032a0a270a340a130 0 7 (139699185165478) box27031_11_gram72 box27031_11_gram75
private theorem box27031_11_gram71_checked : box27031_11_gram71.checkToFrom row27031Orientation.signs (fun _ => false) box27031_11_gram67_right = true :=
  Tree.checkToFrom_split_eq box27031_11_gram71_run box27031_11_gram71_left_eq box27031_11_gram71_right_eq box27031_11_gram72_checked box27031_11_gram75_checked

def box27031_11_gram67 : Tree 12 := .split 4 0x9174a49771947140 0 10 (-138044332486372) box27031_11_gram68 box27031_11_gram71
private theorem box27031_11_gram67_checked : box27031_11_gram67.checkToFrom row27031Orientation.signs (fun _ => false) box27031_11_gram66_left = true :=
  Tree.checkToFrom_split_eq box27031_11_gram67_run box27031_11_gram67_left_eq box27031_11_gram67_right_eq box27031_11_gram68_checked box27031_11_gram71_checked

private theorem box27031_11_gram76_run : box27031_11_gram66_right.bind (run row27031Orientation.signs 0 0x0) = box27031_11_gram66_right :=
  run_from_zero row27031Orientation.signs 0 box27031_11_gram66_right

private def box27031_11_gram76_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_11_gram66_right 0 0 0 10 (-138044332486372) false).map Grid.toRows)
private def box27031_11_gram76_left : Option (Grid 12) := box27031_11_gram76_leftRows.map Grid.ofRows
private theorem box27031_11_gram76_left_eq : splitChild? row27031Orientation.signs box27031_11_gram66_right 0 0 0 10 (-138044332486372) false = box27031_11_gram76_left := by decide +kernel

private def box27031_11_gram76_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_11_gram66_right 0 0 0 10 (-138044332486372) true).map Grid.toRows)
private def box27031_11_gram76_right : Option (Grid 12) := box27031_11_gram76_rightRows.map Grid.ofRows
private theorem box27031_11_gram76_right_eq : splitChild? row27031Orientation.signs box27031_11_gram66_right 0 0 0 10 (-138044332486372) true = box27031_11_gram76_right := by decide +kernel

private def box27031_11_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_11_gram76_left.bind (run row27031Orientation.signs 11 0x4231213032a04230a32073a032a0a270a230a410a310))).map Grid.toRows)
private def box27031_11_gram77_run0 : Option (Grid 12) := box27031_11_gram77_run0Rows.map Grid.ofRows
private theorem box27031_11_gram77_run0_eq : (box27031_11_gram76_left.bind (run row27031Orientation.signs 11 0x4231213032a04230a32073a032a0a270a230a410a310)) = box27031_11_gram77_run0 := by decide +kernel

private theorem box27031_11_gram77_run : box27031_11_gram76_left.bind (run row27031Orientation.signs 11 0x4231213032a04230a32073a032a0a270a230a410a310) = box27031_11_gram77_run0 :=
  box27031_11_gram77_run0_eq

private def box27031_11_gram77_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_11_gram77_run0 0 0 0 7 (139699185165478) false).map Grid.toRows)
private def box27031_11_gram77_left : Option (Grid 12) := box27031_11_gram77_leftRows.map Grid.ofRows
private theorem box27031_11_gram77_left_eq : splitChild? row27031Orientation.signs box27031_11_gram77_run0 0 0 0 7 (139699185165478) false = box27031_11_gram77_left := by decide +kernel

private def box27031_11_gram77_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_11_gram77_run0 0 0 0 7 (139699185165478) true).map Grid.toRows)
private def box27031_11_gram77_right : Option (Grid 12) := box27031_11_gram77_rightRows.map Grid.ofRows
private theorem box27031_11_gram77_right_eq : splitChild? row27031Orientation.signs box27031_11_gram77_run0 0 0 0 7 (139699185165478) true = box27031_11_gram77_right := by decide +kernel

private def box27031_11_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_11_gram77_left.bind (run row27031Orientation.signs 4 0x42a7a470a2704270))).map Grid.toRows)
private def box27031_11_gram78_run0 : Option (Grid 12) := box27031_11_gram78_run0Rows.map Grid.ofRows
private theorem box27031_11_gram78_run0_eq : (box27031_11_gram77_left.bind (run row27031Orientation.signs 4 0x42a7a470a2704270)) = box27031_11_gram78_run0 := by decide +kernel

private theorem box27031_11_gram78_run : box27031_11_gram77_left.bind (run row27031Orientation.signs 4 0x42a7a470a2704270) = box27031_11_gram78_run0 :=
  box27031_11_gram78_run0_eq

def box27031_11_gram78 : Tree 12 := .close 4 0x42a7a470a2704270
private theorem box27031_11_gram78_checked : box27031_11_gram78.checkToFrom row27031Orientation.signs (fun _ => false) box27031_11_gram77_left = true :=
  Tree.checkToFrom_close_eq box27031_11_gram78_run (by decide +kernel)

private def box27031_11_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_11_gram77_right.bind (run row27031Orientation.signs 17 0x7420429792a1a971a13071302130a3203210917473a021a0a2704270714071307320))).map Grid.toRows)
private def box27031_11_gram79_run0 : Option (Grid 12) := box27031_11_gram79_run0Rows.map Grid.ofRows
private theorem box27031_11_gram79_run0_eq : (box27031_11_gram77_right.bind (run row27031Orientation.signs 17 0x7420429792a1a971a13071302130a3203210917473a021a0a2704270714071307320)) = box27031_11_gram79_run0 := by decide +kernel

private theorem box27031_11_gram79_run : box27031_11_gram77_right.bind (run row27031Orientation.signs 17 0x7420429792a1a971a13071302130a3203210917473a021a0a2704270714071307320) = box27031_11_gram79_run0 :=
  box27031_11_gram79_run0_eq

def box27031_11_gram79 : Tree 12 := .close 17 0x7420429792a1a971a13071302130a3203210917473a021a0a2704270714071307320
private theorem box27031_11_gram79_checked : box27031_11_gram79.checkToFrom row27031Orientation.signs (fun _ => false) box27031_11_gram77_right = true :=
  Tree.checkToFrom_close_eq box27031_11_gram79_run (by decide +kernel)

def box27031_11_gram77 : Tree 12 := .split 11 0x4231213032a04230a32073a032a0a270a230a410a310 0 7 (139699185165478) box27031_11_gram78 box27031_11_gram79
private theorem box27031_11_gram77_checked : box27031_11_gram77.checkToFrom row27031Orientation.signs (fun _ => false) box27031_11_gram76_left = true :=
  Tree.checkToFrom_split_eq box27031_11_gram77_run box27031_11_gram77_left_eq box27031_11_gram77_right_eq box27031_11_gram78_checked box27031_11_gram79_checked

private def box27031_11_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_11_gram76_right.bind (run row27031Orientation.signs 2 0xa410a310))).map Grid.toRows)
private def box27031_11_gram80_run0 : Option (Grid 12) := box27031_11_gram80_run0Rows.map Grid.ofRows
private theorem box27031_11_gram80_run0_eq : (box27031_11_gram76_right.bind (run row27031Orientation.signs 2 0xa410a310)) = box27031_11_gram80_run0 := by decide +kernel

private theorem box27031_11_gram80_run : box27031_11_gram76_right.bind (run row27031Orientation.signs 2 0xa410a310) = box27031_11_gram80_run0 :=
  box27031_11_gram80_run0_eq

private def box27031_11_gram80_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_11_gram80_run0 0 0 0 7 (139699185165478) false).map Grid.toRows)
private def box27031_11_gram80_left : Option (Grid 12) := box27031_11_gram80_leftRows.map Grid.ofRows
private theorem box27031_11_gram80_left_eq : splitChild? row27031Orientation.signs box27031_11_gram80_run0 0 0 0 7 (139699185165478) false = box27031_11_gram80_left := by decide +kernel

private def box27031_11_gram80_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_11_gram80_run0 0 0 0 7 (139699185165478) true).map Grid.toRows)
private def box27031_11_gram80_right : Option (Grid 12) := box27031_11_gram80_rightRows.map Grid.ofRows
private theorem box27031_11_gram80_right_eq : splitChild? row27031Orientation.signs box27031_11_gram80_run0 0 0 0 7 (139699185165478) true = box27031_11_gram80_right := by decide +kernel

private def box27031_11_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_11_gram80_left.bind (run row27031Orientation.signs 1 0xa270))).map Grid.toRows)
private def box27031_11_gram81_run0 : Option (Grid 12) := box27031_11_gram81_run0Rows.map Grid.ofRows
private theorem box27031_11_gram81_run0_eq : (box27031_11_gram80_left.bind (run row27031Orientation.signs 1 0xa270)) = box27031_11_gram81_run0 := by decide +kernel

private theorem box27031_11_gram81_run : box27031_11_gram80_left.bind (run row27031Orientation.signs 1 0xa270) = box27031_11_gram81_run0 :=
  box27031_11_gram81_run0_eq

private def box27031_11_gram81_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_11_gram81_run0 0 0 4 7 (-139699185165479) false).map Grid.toRows)
private def box27031_11_gram81_left : Option (Grid 12) := box27031_11_gram81_leftRows.map Grid.ofRows
private theorem box27031_11_gram81_left_eq : splitChild? row27031Orientation.signs box27031_11_gram81_run0 0 0 4 7 (-139699185165479) false = box27031_11_gram81_left := by decide +kernel

private def box27031_11_gram81_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_11_gram81_run0 0 0 4 7 (-139699185165479) true).map Grid.toRows)
private def box27031_11_gram81_right : Option (Grid 12) := box27031_11_gram81_rightRows.map Grid.ofRows
private theorem box27031_11_gram81_right_eq : splitChild? row27031Orientation.signs box27031_11_gram81_run0 0 0 4 7 (-139699185165479) true = box27031_11_gram81_right := by decide +kernel

private def box27031_11_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_11_gram81_left.bind (run row27031Orientation.signs 16 0xa094a9749074907292a1a971a470a430a13071302130917432a0a37073407140))).map Grid.toRows)
private def box27031_11_gram82_run0 : Option (Grid 12) := box27031_11_gram82_run0Rows.map Grid.ofRows
private theorem box27031_11_gram82_run0_eq : (box27031_11_gram81_left.bind (run row27031Orientation.signs 16 0xa094a9749074907292a1a971a470a430a13071302130917432a0a37073407140)) = box27031_11_gram82_run0 := by decide +kernel

private theorem box27031_11_gram82_run : box27031_11_gram81_left.bind (run row27031Orientation.signs 16 0xa094a9749074907292a1a971a470a430a13071302130917432a0a37073407140) = box27031_11_gram82_run0 :=
  box27031_11_gram82_run0_eq

def box27031_11_gram82 : Tree 12 := .close 16 0xa094a9749074907292a1a971a470a430a13071302130917432a0a37073407140
private theorem box27031_11_gram82_checked : box27031_11_gram82.checkToFrom row27031Orientation.signs (fun _ => false) box27031_11_gram81_left = true :=
  Tree.checkToFrom_close_eq box27031_11_gram82_run (by decide +kernel)

private def box27031_11_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_11_gram81_right.bind (run row27031Orientation.signs 4 0x43a0a470a3707340))).map Grid.toRows)
private def box27031_11_gram83_run0 : Option (Grid 12) := box27031_11_gram83_run0Rows.map Grid.ofRows
private theorem box27031_11_gram83_run0_eq : (box27031_11_gram81_right.bind (run row27031Orientation.signs 4 0x43a0a470a3707340)) = box27031_11_gram83_run0 := by decide +kernel

private theorem box27031_11_gram83_run : box27031_11_gram81_right.bind (run row27031Orientation.signs 4 0x43a0a470a3707340) = box27031_11_gram83_run0 :=
  box27031_11_gram83_run0_eq

def box27031_11_gram83 : Tree 12 := .close 4 0x43a0a470a3707340
private theorem box27031_11_gram83_checked : box27031_11_gram83.checkToFrom row27031Orientation.signs (fun _ => false) box27031_11_gram81_right = true :=
  Tree.checkToFrom_close_eq box27031_11_gram83_run (by decide +kernel)

def box27031_11_gram81 : Tree 12 := .split 1 0xa270 4 7 (-139699185165479) box27031_11_gram82 box27031_11_gram83
private theorem box27031_11_gram81_checked : box27031_11_gram81.checkToFrom row27031Orientation.signs (fun _ => false) box27031_11_gram80_left = true :=
  Tree.checkToFrom_split_eq box27031_11_gram81_run box27031_11_gram81_left_eq box27031_11_gram81_right_eq box27031_11_gram82_checked box27031_11_gram83_checked

private def box27031_11_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_11_gram80_right.bind (run row27031Orientation.signs 9 0x2130917432a0a430a130a320a27071407320))).map Grid.toRows)
private def box27031_11_gram84_run0 : Option (Grid 12) := box27031_11_gram84_run0Rows.map Grid.ofRows
private theorem box27031_11_gram84_run0_eq : (box27031_11_gram80_right.bind (run row27031Orientation.signs 9 0x2130917432a0a430a130a320a27071407320)) = box27031_11_gram84_run0 := by decide +kernel

private theorem box27031_11_gram84_run : box27031_11_gram80_right.bind (run row27031Orientation.signs 9 0x2130917432a0a430a130a320a27071407320) = box27031_11_gram84_run0 :=
  box27031_11_gram84_run0_eq

private def box27031_11_gram84_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_11_gram84_run0 0 0 4 7 (-139699185165479) false).map Grid.toRows)
private def box27031_11_gram84_left : Option (Grid 12) := box27031_11_gram84_leftRows.map Grid.ofRows
private theorem box27031_11_gram84_left_eq : splitChild? row27031Orientation.signs box27031_11_gram84_run0 0 0 4 7 (-139699185165479) false = box27031_11_gram84_left := by decide +kernel

private def box27031_11_gram84_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_11_gram84_run0 0 0 4 7 (-139699185165479) true).map Grid.toRows)
private def box27031_11_gram84_right : Option (Grid 12) := box27031_11_gram84_rightRows.map Grid.ofRows
private theorem box27031_11_gram84_right_eq : splitChild? row27031Orientation.signs box27031_11_gram84_run0 0 0 4 7 (-139699185165479) true = box27031_11_gram84_right := by decide +kernel

private def box27031_11_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_11_gram84_left.bind (run row27031Orientation.signs 17 0xa094a9749074907292a1a971a4707140a430a13021307194917432a0a37073407140))).map Grid.toRows)
private def box27031_11_gram85_run0 : Option (Grid 12) := box27031_11_gram85_run0Rows.map Grid.ofRows
private theorem box27031_11_gram85_run0_eq : (box27031_11_gram84_left.bind (run row27031Orientation.signs 17 0xa094a9749074907292a1a971a4707140a430a13021307194917432a0a37073407140)) = box27031_11_gram85_run0 := by decide +kernel

private theorem box27031_11_gram85_run : box27031_11_gram84_left.bind (run row27031Orientation.signs 17 0xa094a9749074907292a1a971a4707140a430a13021307194917432a0a37073407140) = box27031_11_gram85_run0 :=
  box27031_11_gram85_run0_eq

def box27031_11_gram85 : Tree 12 := .close 17 0xa094a9749074907292a1a971a4707140a430a13021307194917432a0a37073407140
private theorem box27031_11_gram85_checked : box27031_11_gram85.checkToFrom row27031Orientation.signs (fun _ => false) box27031_11_gram84_left = true :=
  Tree.checkToFrom_close_eq box27031_11_gram85_run (by decide +kernel)

private def box27031_11_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_11_gram84_right.bind (run row27031Orientation.signs 9 0xa094a9749074907292a1a971a041a4707140))).map Grid.toRows)
private def box27031_11_gram86_run0 : Option (Grid 12) := box27031_11_gram86_run0Rows.map Grid.ofRows
private theorem box27031_11_gram86_run0_eq : (box27031_11_gram84_right.bind (run row27031Orientation.signs 9 0xa094a9749074907292a1a971a041a4707140)) = box27031_11_gram86_run0 := by decide +kernel

private theorem box27031_11_gram86_run : box27031_11_gram84_right.bind (run row27031Orientation.signs 9 0xa094a9749074907292a1a971a041a4707140) = box27031_11_gram86_run0 :=
  box27031_11_gram86_run0_eq

def box27031_11_gram86 : Tree 12 := .close 9 0xa094a9749074907292a1a971a041a4707140
private theorem box27031_11_gram86_checked : box27031_11_gram86.checkToFrom row27031Orientation.signs (fun _ => false) box27031_11_gram84_right = true :=
  Tree.checkToFrom_close_eq box27031_11_gram86_run (by decide +kernel)

def box27031_11_gram84 : Tree 12 := .split 9 0x2130917432a0a430a130a320a27071407320 4 7 (-139699185165479) box27031_11_gram85 box27031_11_gram86
private theorem box27031_11_gram84_checked : box27031_11_gram84.checkToFrom row27031Orientation.signs (fun _ => false) box27031_11_gram80_right = true :=
  Tree.checkToFrom_split_eq box27031_11_gram84_run box27031_11_gram84_left_eq box27031_11_gram84_right_eq box27031_11_gram85_checked box27031_11_gram86_checked

def box27031_11_gram80 : Tree 12 := .split 2 0xa410a310 0 7 (139699185165478) box27031_11_gram81 box27031_11_gram84
private theorem box27031_11_gram80_checked : box27031_11_gram80.checkToFrom row27031Orientation.signs (fun _ => false) box27031_11_gram76_right = true :=
  Tree.checkToFrom_split_eq box27031_11_gram80_run box27031_11_gram80_left_eq box27031_11_gram80_right_eq box27031_11_gram81_checked box27031_11_gram84_checked

def box27031_11_gram76 : Tree 12 := .split 0 0x0 0 10 (-138044332486372) box27031_11_gram77 box27031_11_gram80
private theorem box27031_11_gram76_checked : box27031_11_gram76.checkToFrom row27031Orientation.signs (fun _ => false) box27031_11_gram66_right = true :=
  Tree.checkToFrom_split_eq box27031_11_gram76_run box27031_11_gram76_left_eq box27031_11_gram76_right_eq box27031_11_gram77_checked box27031_11_gram80_checked

def box27031_11_gram66 : Tree 12 := .split 0 0x0 4 7 (-162539828117555) box27031_11_gram67 box27031_11_gram76
private theorem box27031_11_gram66_checked : box27031_11_gram66.checkToFrom row27031Orientation.signs (fun _ => false) box27031_11_gram65_left = true :=
  Tree.checkToFrom_split_eq box27031_11_gram66_run box27031_11_gram66_left_eq box27031_11_gram66_right_eq box27031_11_gram67_checked box27031_11_gram76_checked

private def box27031_11_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_11_gram65_right.bind (run row27031Orientation.signs 1 0x7320))).map Grid.toRows)
private def box27031_11_gram87_run0 : Option (Grid 12) := box27031_11_gram87_run0Rows.map Grid.ofRows
private theorem box27031_11_gram87_run0_eq : (box27031_11_gram65_right.bind (run row27031Orientation.signs 1 0x7320)) = box27031_11_gram87_run0 := by decide +kernel

private theorem box27031_11_gram87_run : box27031_11_gram65_right.bind (run row27031Orientation.signs 1 0x7320) = box27031_11_gram87_run0 :=
  box27031_11_gram87_run0_eq

private def box27031_11_gram87_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_11_gram87_run0 0 0 4 7 (-162539828117555) false).map Grid.toRows)
private def box27031_11_gram87_left : Option (Grid 12) := box27031_11_gram87_leftRows.map Grid.ofRows
private theorem box27031_11_gram87_left_eq : splitChild? row27031Orientation.signs box27031_11_gram87_run0 0 0 4 7 (-162539828117555) false = box27031_11_gram87_left := by decide +kernel

private def box27031_11_gram87_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_11_gram87_run0 0 0 4 7 (-162539828117555) true).map Grid.toRows)
private def box27031_11_gram87_right : Option (Grid 12) := box27031_11_gram87_rightRows.map Grid.ofRows
private theorem box27031_11_gram87_right_eq : splitChild? row27031Orientation.signs box27031_11_gram87_run0 0 0 4 7 (-162539828117555) true = box27031_11_gram87_right := by decide +kernel

private def box27031_11_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_11_gram87_left.bind (run row27031Orientation.signs 20 0x90439372907270329271923132702170734071409374917474317031734071307194703232707340))).map Grid.toRows)
private def box27031_11_gram88_run0 : Option (Grid 12) := box27031_11_gram88_run0Rows.map Grid.ofRows
private theorem box27031_11_gram88_run0_eq : (box27031_11_gram87_left.bind (run row27031Orientation.signs 20 0x90439372907270329271923132702170734071409374917474317031734071307194703232707340)) = box27031_11_gram88_run0 := by decide +kernel

private theorem box27031_11_gram88_run : box27031_11_gram87_left.bind (run row27031Orientation.signs 20 0x90439372907270329271923132702170734071409374917474317031734071307194703232707340) = box27031_11_gram88_run0 :=
  box27031_11_gram88_run0_eq

def box27031_11_gram88 : Tree 12 := .close 20 0x90439372907270329271923132702170734071409374917474317031734071307194703232707340
private theorem box27031_11_gram88_checked : box27031_11_gram88.checkToFrom row27031Orientation.signs (fun _ => false) box27031_11_gram87_left = true :=
  Tree.checkToFrom_close_eq box27031_11_gram88_run (by decide +kernel)

private def box27031_11_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_11_gram87_right.bind (run row27031Orientation.signs 1 0x7140))).map Grid.toRows)
private def box27031_11_gram89_run0 : Option (Grid 12) := box27031_11_gram89_run0Rows.map Grid.ofRows
private theorem box27031_11_gram89_run0_eq : (box27031_11_gram87_right.bind (run row27031Orientation.signs 1 0x7140)) = box27031_11_gram89_run0 := by decide +kernel

private theorem box27031_11_gram89_run : box27031_11_gram87_right.bind (run row27031Orientation.signs 1 0x7140) = box27031_11_gram89_run0 :=
  box27031_11_gram89_run0_eq

private def box27031_11_gram89_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_11_gram89_run0 0 0 0 10 (-138044332486372) false).map Grid.toRows)
private def box27031_11_gram89_left : Option (Grid 12) := box27031_11_gram89_leftRows.map Grid.ofRows
private theorem box27031_11_gram89_left_eq : splitChild? row27031Orientation.signs box27031_11_gram89_run0 0 0 0 10 (-138044332486372) false = box27031_11_gram89_left := by decide +kernel

private def box27031_11_gram89_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_11_gram89_run0 0 0 0 10 (-138044332486372) true).map Grid.toRows)
private def box27031_11_gram89_right : Option (Grid 12) := box27031_11_gram89_rightRows.map Grid.ofRows
private theorem box27031_11_gram89_right_eq : splitChild? row27031Orientation.signs box27031_11_gram89_run0 0 0 0 10 (-138044332486372) true = box27031_11_gram89_right := by decide +kernel

private def box27031_11_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_11_gram89_left.bind (run row27031Orientation.signs 25 0x21402130421032104297214392a142312130429791a492a1a97132a0a230213091a4a97432a0a430a130a320a270a410a310))).map Grid.toRows)
private def box27031_11_gram90_run0 : Option (Grid 12) := box27031_11_gram90_run0Rows.map Grid.ofRows
private theorem box27031_11_gram90_run0_eq : (box27031_11_gram89_left.bind (run row27031Orientation.signs 25 0x21402130421032104297214392a142312130429791a492a1a97132a0a230213091a4a97432a0a430a130a320a270a410a310)) = box27031_11_gram90_run0 := by decide +kernel

private theorem box27031_11_gram90_run : box27031_11_gram89_left.bind (run row27031Orientation.signs 25 0x21402130421032104297214392a142312130429791a492a1a97132a0a230213091a4a97432a0a430a130a320a270a410a310) = box27031_11_gram90_run0 :=
  box27031_11_gram90_run0_eq

def box27031_11_gram90 : Tree 12 := .close 25 0x21402130421032104297214392a142312130429791a492a1a97132a0a230213091a4a97432a0a430a130a320a270a410a310
private theorem box27031_11_gram90_checked : box27031_11_gram90.checkToFrom row27031Orientation.signs (fun _ => false) box27031_11_gram89_left = true :=
  Tree.checkToFrom_close_eq box27031_11_gram90_run (by decide +kernel)

private def box27031_11_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_11_gram89_right.bind (run row27031Orientation.signs 4 0x213032a0a410a310))).map Grid.toRows)
private def box27031_11_gram91_run0 : Option (Grid 12) := box27031_11_gram91_run0Rows.map Grid.ofRows
private theorem box27031_11_gram91_run0_eq : (box27031_11_gram89_right.bind (run row27031Orientation.signs 4 0x213032a0a410a310)) = box27031_11_gram91_run0 := by decide +kernel

private theorem box27031_11_gram91_run : box27031_11_gram89_right.bind (run row27031Orientation.signs 4 0x213032a0a410a310) = box27031_11_gram91_run0 :=
  box27031_11_gram91_run0_eq

private def box27031_11_gram91_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_11_gram91_run0 0 0 0 7 (185380471069630) false).map Grid.toRows)
private def box27031_11_gram91_left : Option (Grid 12) := box27031_11_gram91_leftRows.map Grid.ofRows
private theorem box27031_11_gram91_left_eq : splitChild? row27031Orientation.signs box27031_11_gram91_run0 0 0 0 7 (185380471069630) false = box27031_11_gram91_left := by decide +kernel

private def box27031_11_gram91_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_11_gram91_run0 0 0 0 7 (185380471069630) true).map Grid.toRows)
private def box27031_11_gram91_right : Option (Grid 12) := box27031_11_gram91_rightRows.map Grid.ofRows
private theorem box27031_11_gram91_right_eq : splitChild? row27031Orientation.signs box27031_11_gram91_run0 0 0 0 7 (185380471069630) true = box27031_11_gram91_right := by decide +kernel

private def box27031_11_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_11_gram91_left.bind (run row27031Orientation.signs 14 0x429792a1423121304210a97432a021a0a430a130a3209174a2707140))).map Grid.toRows)
private def box27031_11_gram92_run0 : Option (Grid 12) := box27031_11_gram92_run0Rows.map Grid.ofRows
private theorem box27031_11_gram92_run0_eq : (box27031_11_gram91_left.bind (run row27031Orientation.signs 14 0x429792a1423121304210a97432a021a0a430a130a3209174a2707140)) = box27031_11_gram92_run0 := by decide +kernel

private theorem box27031_11_gram92_run : box27031_11_gram91_left.bind (run row27031Orientation.signs 14 0x429792a1423121304210a97432a021a0a430a130a3209174a2707140) = box27031_11_gram92_run0 :=
  box27031_11_gram92_run0_eq

private def box27031_11_gram92_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_11_gram92_run0 0 0 4 7 (-139699185165479) false).map Grid.toRows)
private def box27031_11_gram92_left : Option (Grid 12) := box27031_11_gram92_leftRows.map Grid.ofRows
private theorem box27031_11_gram92_left_eq : splitChild? row27031Orientation.signs box27031_11_gram92_run0 0 0 4 7 (-139699185165479) false = box27031_11_gram92_left := by decide +kernel

private def box27031_11_gram92_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_11_gram92_run0 0 0 4 7 (-139699185165479) true).map Grid.toRows)
private def box27031_11_gram92_right : Option (Grid 12) := box27031_11_gram92_rightRows.map Grid.ofRows
private theorem box27031_11_gram92_right_eq : splitChild? row27031Orientation.signs box27031_11_gram92_run0 0 0 4 7 (-139699185165479) true = box27031_11_gram92_right := by decide +kernel

private def box27031_11_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_11_gram92_left.bind (run row27031Orientation.signs 9 0x421042972197917492a1a971719491747140))).map Grid.toRows)
private def box27031_11_gram93_run0 : Option (Grid 12) := box27031_11_gram93_run0Rows.map Grid.ofRows
private theorem box27031_11_gram93_run0_eq : (box27031_11_gram92_left.bind (run row27031Orientation.signs 9 0x421042972197917492a1a971719491747140)) = box27031_11_gram93_run0 := by decide +kernel

private theorem box27031_11_gram93_run : box27031_11_gram92_left.bind (run row27031Orientation.signs 9 0x421042972197917492a1a971719491747140) = box27031_11_gram93_run0 :=
  box27031_11_gram93_run0_eq

def box27031_11_gram93 : Tree 12 := .close 9 0x421042972197917492a1a971719491747140
private theorem box27031_11_gram93_checked : box27031_11_gram93.checkToFrom row27031Orientation.signs (fun _ => false) box27031_11_gram92_left = true :=
  Tree.checkToFrom_close_eq box27031_11_gram93_run (by decide +kernel)

private def box27031_11_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_11_gram92_right.bind (run row27031Orientation.signs 8 0x429792a4a97492a1a971a47142707140))).map Grid.toRows)
private def box27031_11_gram94_run0 : Option (Grid 12) := box27031_11_gram94_run0Rows.map Grid.ofRows
private theorem box27031_11_gram94_run0_eq : (box27031_11_gram92_right.bind (run row27031Orientation.signs 8 0x429792a4a97492a1a971a47142707140)) = box27031_11_gram94_run0 := by decide +kernel

private theorem box27031_11_gram94_run : box27031_11_gram92_right.bind (run row27031Orientation.signs 8 0x429792a4a97492a1a971a47142707140) = box27031_11_gram94_run0 :=
  box27031_11_gram94_run0_eq

def box27031_11_gram94 : Tree 12 := .close 8 0x429792a4a97492a1a971a47142707140
private theorem box27031_11_gram94_checked : box27031_11_gram94.checkToFrom row27031Orientation.signs (fun _ => false) box27031_11_gram92_right = true :=
  Tree.checkToFrom_close_eq box27031_11_gram94_run (by decide +kernel)

def box27031_11_gram92 : Tree 12 := .split 14 0x429792a1423121304210a97432a021a0a430a130a3209174a2707140 4 7 (-139699185165479) box27031_11_gram93 box27031_11_gram94
private theorem box27031_11_gram92_checked : box27031_11_gram92.checkToFrom row27031Orientation.signs (fun _ => false) box27031_11_gram91_left = true :=
  Tree.checkToFrom_split_eq box27031_11_gram92_run box27031_11_gram92_left_eq box27031_11_gram92_right_eq box27031_11_gram93_checked box27031_11_gram94_checked

private def box27031_11_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_11_gram91_right.bind (run row27031Orientation.signs 17 0x43212140429792a1a9714231a1302130a3204210917432a021a0a370a27071307320))).map Grid.toRows)
private def box27031_11_gram95_run0 : Option (Grid 12) := box27031_11_gram95_run0Rows.map Grid.ofRows
private theorem box27031_11_gram95_run0_eq : (box27031_11_gram91_right.bind (run row27031Orientation.signs 17 0x43212140429792a1a9714231a1302130a3204210917432a021a0a370a27071307320)) = box27031_11_gram95_run0 := by decide +kernel

private theorem box27031_11_gram95_run : box27031_11_gram91_right.bind (run row27031Orientation.signs 17 0x43212140429792a1a9714231a1302130a3204210917432a021a0a370a27071307320) = box27031_11_gram95_run0 :=
  box27031_11_gram95_run0_eq

def box27031_11_gram95 : Tree 12 := .close 17 0x43212140429792a1a9714231a1302130a3204210917432a021a0a370a27071307320
private theorem box27031_11_gram95_checked : box27031_11_gram95.checkToFrom row27031Orientation.signs (fun _ => false) box27031_11_gram91_right = true :=
  Tree.checkToFrom_close_eq box27031_11_gram95_run (by decide +kernel)

def box27031_11_gram91 : Tree 12 := .split 4 0x213032a0a410a310 0 7 (185380471069630) box27031_11_gram92 box27031_11_gram95
private theorem box27031_11_gram91_checked : box27031_11_gram91.checkToFrom row27031Orientation.signs (fun _ => false) box27031_11_gram89_right = true :=
  Tree.checkToFrom_split_eq box27031_11_gram91_run box27031_11_gram91_left_eq box27031_11_gram91_right_eq box27031_11_gram92_checked box27031_11_gram95_checked

def box27031_11_gram89 : Tree 12 := .split 1 0x7140 0 10 (-138044332486372) box27031_11_gram90 box27031_11_gram91
private theorem box27031_11_gram89_checked : box27031_11_gram89.checkToFrom row27031Orientation.signs (fun _ => false) box27031_11_gram87_right = true :=
  Tree.checkToFrom_split_eq box27031_11_gram89_run box27031_11_gram89_left_eq box27031_11_gram89_right_eq box27031_11_gram90_checked box27031_11_gram91_checked

def box27031_11_gram87 : Tree 12 := .split 1 0x7320 4 7 (-162539828117555) box27031_11_gram88 box27031_11_gram89
private theorem box27031_11_gram87_checked : box27031_11_gram87.checkToFrom row27031Orientation.signs (fun _ => false) box27031_11_gram65_right = true :=
  Tree.checkToFrom_split_eq box27031_11_gram87_run box27031_11_gram87_left_eq box27031_11_gram87_right_eq box27031_11_gram88_checked box27031_11_gram89_checked

def box27031_11_gram65 : Tree 12 := .split 0 0x0 0 7 (162539828117554) box27031_11_gram66 box27031_11_gram87
private theorem box27031_11_gram65_checked : box27031_11_gram65.checkToFrom row27031Orientation.signs (fun _ => false) box27031_11_gram61_right = true :=
  Tree.checkToFrom_split_eq box27031_11_gram65_run box27031_11_gram65_left_eq box27031_11_gram65_right_eq box27031_11_gram66_checked box27031_11_gram87_checked

def box27031_11_gram61 : Tree 12 := .split 1 0x7194 0 10 (-161436592998150) box27031_11_gram62 box27031_11_gram65
private theorem box27031_11_gram61_checked : box27031_11_gram61.checkToFrom row27031Orientation.signs (fun _ => false) box27031_11_gram60_left = true :=
  Tree.checkToFrom_split_eq box27031_11_gram61_run box27031_11_gram61_left_eq box27031_11_gram61_right_eq box27031_11_gram62_checked box27031_11_gram65_checked

private theorem box27031_11_gram96_run : box27031_11_gram60_right.bind (run row27031Orientation.signs 0 0x0) = box27031_11_gram60_right :=
  run_from_zero row27031Orientation.signs 0 box27031_11_gram60_right

private def box27031_11_gram96_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_11_gram60_right 0 0 0 10 (-161436592998150) false).map Grid.toRows)
private def box27031_11_gram96_left : Option (Grid 12) := box27031_11_gram96_leftRows.map Grid.ofRows
private theorem box27031_11_gram96_left_eq : splitChild? row27031Orientation.signs box27031_11_gram60_right 0 0 0 10 (-161436592998150) false = box27031_11_gram96_left := by decide +kernel

private def box27031_11_gram96_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_11_gram60_right 0 0 0 10 (-161436592998150) true).map Grid.toRows)
private def box27031_11_gram96_right : Option (Grid 12) := box27031_11_gram96_rightRows.map Grid.ofRows
private theorem box27031_11_gram96_right_eq : splitChild? row27031Orientation.signs box27031_11_gram60_right 0 0 0 10 (-161436592998150) true = box27031_11_gram96_right := by decide +kernel

private def box27031_11_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_11_gram96_left.bind (run row27031Orientation.signs 32 0x50212140213042a7a4713240a1307120421042a771a4a472a4314231a35032502150a23021305210321042a750a1a341a4314230a13021303210a3502150a23050a1a341a130a320a410))).map Grid.toRows)
private def box27031_11_gram97_run0 : Option (Grid 12) := box27031_11_gram97_run0Rows.map Grid.ofRows
private theorem box27031_11_gram97_run0_eq : (box27031_11_gram96_left.bind (run row27031Orientation.signs 32 0x50212140213042a7a4713240a1307120421042a771a4a472a4314231a35032502150a23021305210321042a750a1a341a4314230a13021303210a3502150a23050a1a341a130a320a410)) = box27031_11_gram97_run0 := by decide +kernel

private def box27031_11_gram97_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_11_gram97_run0.bind (run row27031Orientation.signs 5 0x50212140213042a7a471))).map Grid.toRows)
private def box27031_11_gram97_run32 : Option (Grid 12) := box27031_11_gram97_run32Rows.map Grid.ofRows
private theorem box27031_11_gram97_run32_eq : (box27031_11_gram97_run0.bind (run row27031Orientation.signs 5 0x50212140213042a7a471)) = box27031_11_gram97_run32 := by decide +kernel

private theorem box27031_11_gram97_run : box27031_11_gram96_left.bind (run row27031Orientation.signs 37 0x50212140213042a7a4713240a1307120421042a771a4a472a4314231a35032502150a23021305210321042a750a1a341a4314230a13021303210a3502150a23050a1a341a130a320a410) = box27031_11_gram97_run32 :=
  run_from_eq row27031Orientation.signs 32 5 0x50212140213042a7a4713240a1307120421042a771a4a472a4314231a35032502150a23021305210321042a750a1a341a4314230a13021303210a3502150a23050a1a341a130a320a410 box27031_11_gram97_run0_eq (box27031_11_gram97_run32_eq)

def box27031_11_gram97 : Tree 12 := .close 37 0x50212140213042a7a4713240a1307120421042a771a4a472a4314231a35032502150a23021305210321042a750a1a341a4314230a13021303210a3502150a23050a1a341a130a320a410
private theorem box27031_11_gram97_checked : box27031_11_gram97.checkToFrom row27031Orientation.signs (fun _ => false) box27031_11_gram96_left = true :=
  Tree.checkToFrom_close_eq box27031_11_gram97_run (by decide +kernel)

private def box27031_11_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_11_gram96_right.bind (run row27031Orientation.signs 1 0xa410))).map Grid.toRows)
private def box27031_11_gram98_run0 : Option (Grid 12) := box27031_11_gram98_run0Rows.map Grid.ofRows
private theorem box27031_11_gram98_run0_eq : (box27031_11_gram96_right.bind (run row27031Orientation.signs 1 0xa410)) = box27031_11_gram98_run0 := by decide +kernel

private theorem box27031_11_gram98_run : box27031_11_gram96_right.bind (run row27031Orientation.signs 1 0xa410) = box27031_11_gram98_run0 :=
  box27031_11_gram98_run0_eq

private def box27031_11_gram98_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_11_gram98_run0 0 0 0 7 (162539828117554) false).map Grid.toRows)
private def box27031_11_gram98_left : Option (Grid 12) := box27031_11_gram98_leftRows.map Grid.ofRows
private theorem box27031_11_gram98_left_eq : splitChild? row27031Orientation.signs box27031_11_gram98_run0 0 0 0 7 (162539828117554) false = box27031_11_gram98_left := by decide +kernel

private def box27031_11_gram98_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_11_gram98_run0 0 0 0 7 (162539828117554) true).map Grid.toRows)
private def box27031_11_gram98_right : Option (Grid 12) := box27031_11_gram98_rightRows.map Grid.ofRows
private theorem box27031_11_gram98_right_eq : splitChild? row27031Orientation.signs box27031_11_gram98_run0 0 0 0 7 (162539828117554) true = box27031_11_gram98_right := by decide +kernel

private def box27031_11_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_11_gram98_left.bind (run row27031Orientation.signs 2 0x7120a270))).map Grid.toRows)
private def box27031_11_gram99_run0 : Option (Grid 12) := box27031_11_gram99_run0Rows.map Grid.ofRows
private theorem box27031_11_gram99_run0_eq : (box27031_11_gram98_left.bind (run row27031Orientation.signs 2 0x7120a270)) = box27031_11_gram99_run0 := by decide +kernel

private theorem box27031_11_gram99_run : box27031_11_gram98_left.bind (run row27031Orientation.signs 2 0x7120a270) = box27031_11_gram99_run0 :=
  box27031_11_gram99_run0_eq

private def box27031_11_gram99_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_11_gram99_run0 0 0 4 7 (-71177256309251) false).map Grid.toRows)
private def box27031_11_gram99_left : Option (Grid 12) := box27031_11_gram99_leftRows.map Grid.ofRows
private theorem box27031_11_gram99_left_eq : splitChild? row27031Orientation.signs box27031_11_gram99_run0 0 0 4 7 (-71177256309251) false = box27031_11_gram99_left := by decide +kernel

private def box27031_11_gram99_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_11_gram99_run0 0 0 4 7 (-71177256309251) true).map Grid.toRows)
private def box27031_11_gram99_right : Option (Grid 12) := box27031_11_gram99_rightRows.map Grid.ofRows
private theorem box27031_11_gram99_right_eq : splitChild? row27031Orientation.signs box27031_11_gram99_run0 0 0 4 7 (-71177256309251) true = box27031_11_gram99_right := by decide +kernel

private theorem box27031_11_gram100_run : box27031_11_gram99_left.bind (run row27031Orientation.signs 0 0x0) = box27031_11_gram99_left :=
  run_from_zero row27031Orientation.signs 0 box27031_11_gram99_left

private def box27031_11_gram100_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_11_gram99_left 0 0 0 10 (-138044332486372) false).map Grid.toRows)
private def box27031_11_gram100_left : Option (Grid 12) := box27031_11_gram100_leftRows.map Grid.ofRows
private theorem box27031_11_gram100_left_eq : splitChild? row27031Orientation.signs box27031_11_gram99_left 0 0 0 10 (-138044332486372) false = box27031_11_gram100_left := by decide +kernel

private def box27031_11_gram100_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_11_gram99_left 0 0 0 10 (-138044332486372) true).map Grid.toRows)
private def box27031_11_gram100_right : Option (Grid 12) := box27031_11_gram100_rightRows.map Grid.ofRows
private theorem box27031_11_gram100_right_eq : splitChild? row27031Orientation.signs box27031_11_gram99_left 0 0 0 10 (-138044332486372) true = box27031_11_gram100_right := by decide +kernel

private def box27031_11_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_11_gram100_left.bind (run row27031Orientation.signs 11 0x432132a0427042302130a32042a732a0a470a230a310))).map Grid.toRows)
private def box27031_11_gram101_run0 : Option (Grid 12) := box27031_11_gram101_run0Rows.map Grid.ofRows
private theorem box27031_11_gram101_run0_eq : (box27031_11_gram100_left.bind (run row27031Orientation.signs 11 0x432132a0427042302130a32042a732a0a470a230a310)) = box27031_11_gram101_run0 := by decide +kernel

private theorem box27031_11_gram101_run : box27031_11_gram100_left.bind (run row27031Orientation.signs 11 0x432132a0427042302130a32042a732a0a470a230a310) = box27031_11_gram101_run0 :=
  box27031_11_gram101_run0_eq

def box27031_11_gram101 : Tree 12 := .close 11 0x432132a0427042302130a32042a732a0a470a230a310
private theorem box27031_11_gram101_checked : box27031_11_gram101.checkToFrom row27031Orientation.signs (fun _ => false) box27031_11_gram100_left = true :=
  Tree.checkToFrom_close_eq box27031_11_gram101_run (by decide +kernel)

private def box27031_11_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_11_gram100_right.bind (run row27031Orientation.signs 12 0x7042423132a0a2304230213042a7a34132a0a470a270a130))).map Grid.toRows)
private def box27031_11_gram102_run0 : Option (Grid 12) := box27031_11_gram102_run0Rows.map Grid.ofRows
private theorem box27031_11_gram102_run0_eq : (box27031_11_gram100_right.bind (run row27031Orientation.signs 12 0x7042423132a0a2304230213042a7a34132a0a470a270a130)) = box27031_11_gram102_run0 := by decide +kernel

private theorem box27031_11_gram102_run : box27031_11_gram100_right.bind (run row27031Orientation.signs 12 0x7042423132a0a2304230213042a7a34132a0a470a270a130) = box27031_11_gram102_run0 :=
  box27031_11_gram102_run0_eq

def box27031_11_gram102 : Tree 12 := .close 12 0x7042423132a0a2304230213042a7a34132a0a470a270a130
private theorem box27031_11_gram102_checked : box27031_11_gram102.checkToFrom row27031Orientation.signs (fun _ => false) box27031_11_gram100_right = true :=
  Tree.checkToFrom_close_eq box27031_11_gram102_run (by decide +kernel)

def box27031_11_gram100 : Tree 12 := .split 0 0x0 0 10 (-138044332486372) box27031_11_gram101 box27031_11_gram102
private theorem box27031_11_gram100_checked : box27031_11_gram100.checkToFrom row27031Orientation.signs (fun _ => false) box27031_11_gram99_left = true :=
  Tree.checkToFrom_split_eq box27031_11_gram100_run box27031_11_gram100_left_eq box27031_11_gram100_right_eq box27031_11_gram101_checked box27031_11_gram102_checked

private def box27031_11_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_11_gram99_right.bind (run row27031Orientation.signs 10 0x721021a7a173714373407140a23073a0a340a470))).map Grid.toRows)
private def box27031_11_gram103_run0 : Option (Grid 12) := box27031_11_gram103_run0Rows.map Grid.ofRows
private theorem box27031_11_gram103_run0_eq : (box27031_11_gram99_right.bind (run row27031Orientation.signs 10 0x721021a7a173714373407140a23073a0a340a470)) = box27031_11_gram103_run0 := by decide +kernel

private theorem box27031_11_gram103_run : box27031_11_gram99_right.bind (run row27031Orientation.signs 10 0x721021a7a173714373407140a23073a0a340a470) = box27031_11_gram103_run0 :=
  box27031_11_gram103_run0_eq

def box27031_11_gram103 : Tree 12 := .close 10 0x721021a7a173714373407140a23073a0a340a470
private theorem box27031_11_gram103_checked : box27031_11_gram103.checkToFrom row27031Orientation.signs (fun _ => false) box27031_11_gram99_right = true :=
  Tree.checkToFrom_close_eq box27031_11_gram103_run (by decide +kernel)

def box27031_11_gram99 : Tree 12 := .split 2 0x7120a270 4 7 (-71177256309251) box27031_11_gram100 box27031_11_gram103
private theorem box27031_11_gram99_checked : box27031_11_gram99.checkToFrom row27031Orientation.signs (fun _ => false) box27031_11_gram98_left = true :=
  Tree.checkToFrom_split_eq box27031_11_gram99_run box27031_11_gram99_left_eq box27031_11_gram99_right_eq box27031_11_gram100_checked box27031_11_gram103_checked

private def box27031_11_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_11_gram98_right.bind (run row27031Orientation.signs 8 0x4230213032a0a341a130a320a2707320))).map Grid.toRows)
private def box27031_11_gram104_run0 : Option (Grid 12) := box27031_11_gram104_run0Rows.map Grid.ofRows
private theorem box27031_11_gram104_run0_eq : (box27031_11_gram98_right.bind (run row27031Orientation.signs 8 0x4230213032a0a341a130a320a2707320)) = box27031_11_gram104_run0 := by decide +kernel

private theorem box27031_11_gram104_run : box27031_11_gram98_right.bind (run row27031Orientation.signs 8 0x4230213032a0a341a130a320a2707320) = box27031_11_gram104_run0 :=
  box27031_11_gram104_run0_eq

private def box27031_11_gram104_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_11_gram104_run0 0 0 4 7 (-71177256309251) false).map Grid.toRows)
private def box27031_11_gram104_left : Option (Grid 12) := box27031_11_gram104_leftRows.map Grid.ofRows
private theorem box27031_11_gram104_left_eq : splitChild? row27031Orientation.signs box27031_11_gram104_run0 0 0 4 7 (-71177256309251) false = box27031_11_gram104_left := by decide +kernel

private def box27031_11_gram104_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_11_gram104_run0 0 0 4 7 (-71177256309251) true).map Grid.toRows)
private def box27031_11_gram104_right : Option (Grid 12) := box27031_11_gram104_rightRows.map Grid.ofRows
private theorem box27031_11_gram104_right_eq : splitChild? row27031Orientation.signs box27031_11_gram104_run0 0 0 4 7 (-71177256309251) true = box27031_11_gram104_right := by decide +kernel

private theorem box27031_11_gram105_run : box27031_11_gram104_left.bind (run row27031Orientation.signs 0 0x0) = box27031_11_gram104_left :=
  run_from_zero row27031Orientation.signs 0 box27031_11_gram104_left

private def box27031_11_gram105_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_11_gram104_left 0 0 0 10 (-138044332486372) false).map Grid.toRows)
private def box27031_11_gram105_left : Option (Grid 12) := box27031_11_gram105_leftRows.map Grid.ofRows
private theorem box27031_11_gram105_left_eq : splitChild? row27031Orientation.signs box27031_11_gram104_left 0 0 0 10 (-138044332486372) false = box27031_11_gram105_left := by decide +kernel

private def box27031_11_gram105_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_11_gram104_left 0 0 0 10 (-138044332486372) true).map Grid.toRows)
private def box27031_11_gram105_right : Option (Grid 12) := box27031_11_gram105_rightRows.map Grid.ofRows
private theorem box27031_11_gram105_right_eq : splitChild? row27031Orientation.signs box27031_11_gram104_left 0 0 0 10 (-138044332486372) true = box27031_11_gram105_right := by decide +kernel

private def box27031_11_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_11_gram105_left.bind (run row27031Orientation.signs 14 0x43212140213042a7423132a021a0a270a430a230a130a320a410a310))).map Grid.toRows)
private def box27031_11_gram106_run0 : Option (Grid 12) := box27031_11_gram106_run0Rows.map Grid.ofRows
private theorem box27031_11_gram106_run0_eq : (box27031_11_gram105_left.bind (run row27031Orientation.signs 14 0x43212140213042a7423132a021a0a270a430a230a130a320a410a310)) = box27031_11_gram106_run0 := by decide +kernel

private theorem box27031_11_gram106_run : box27031_11_gram105_left.bind (run row27031Orientation.signs 14 0x43212140213042a7423132a021a0a270a430a230a130a320a410a310) = box27031_11_gram106_run0 :=
  box27031_11_gram106_run0_eq

def box27031_11_gram106 : Tree 12 := .close 14 0x43212140213042a7423132a021a0a270a430a230a130a320a410a310
private theorem box27031_11_gram106_checked : box27031_11_gram106.checkToFrom row27031Orientation.signs (fun _ => false) box27031_11_gram105_left = true :=
  Tree.checkToFrom_close_eq box27031_11_gram106_run (by decide +kernel)

private def box27031_11_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_11_gram105_right.bind (run row27031Orientation.signs 3 0x73a0a410a310))).map Grid.toRows)
private def box27031_11_gram107_run0 : Option (Grid 12) := box27031_11_gram107_run0Rows.map Grid.ofRows
private theorem box27031_11_gram107_run0_eq : (box27031_11_gram105_right.bind (run row27031Orientation.signs 3 0x73a0a410a310)) = box27031_11_gram107_run0 := by decide +kernel

private theorem box27031_11_gram107_run : box27031_11_gram105_right.bind (run row27031Orientation.signs 3 0x73a0a410a310) = box27031_11_gram107_run0 :=
  box27031_11_gram107_run0_eq

private def box27031_11_gram107_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_11_gram107_run0 0 0 0 7 (185380471069630) false).map Grid.toRows)
private def box27031_11_gram107_left : Option (Grid 12) := box27031_11_gram107_leftRows.map Grid.ofRows
private theorem box27031_11_gram107_left_eq : splitChild? row27031Orientation.signs box27031_11_gram107_run0 0 0 0 7 (185380471069630) false = box27031_11_gram107_left := by decide +kernel

private def box27031_11_gram107_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_11_gram107_run0 0 0 0 7 (185380471069630) true).map Grid.toRows)
private def box27031_11_gram107_right : Option (Grid 12) := box27031_11_gram107_rightRows.map Grid.ofRows
private theorem box27031_11_gram107_right_eq : splitChild? row27031Orientation.signs box27031_11_gram107_run0 0 0 0 7 (185380471069630) true = box27031_11_gram107_right := by decide +kernel

private def box27031_11_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_11_gram107_left.bind (run row27031Orientation.signs 16 0x927492a1a97174a042a021a0a470a1309174a074a471a370a270734071407130))).map Grid.toRows)
private def box27031_11_gram108_run0 : Option (Grid 12) := box27031_11_gram108_run0Rows.map Grid.ofRows
private theorem box27031_11_gram108_run0_eq : (box27031_11_gram107_left.bind (run row27031Orientation.signs 16 0x927492a1a97174a042a021a0a470a1309174a074a471a370a270734071407130)) = box27031_11_gram108_run0 := by decide +kernel

private theorem box27031_11_gram108_run : box27031_11_gram107_left.bind (run row27031Orientation.signs 16 0x927492a1a97174a042a021a0a470a1309174a074a471a370a270734071407130) = box27031_11_gram108_run0 :=
  box27031_11_gram108_run0_eq

def box27031_11_gram108 : Tree 12 := .close 16 0x927492a1a97174a042a021a0a470a1309174a074a471a370a270734071407130
private theorem box27031_11_gram108_checked : box27031_11_gram108.checkToFrom row27031Orientation.signs (fun _ => false) box27031_11_gram107_left = true :=
  Tree.checkToFrom_close_eq box27031_11_gram108_run (by decide +kernel)

private def box27031_11_gram109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_11_gram107_right.bind (run row27031Orientation.signs 31 0x429792a4a974423132402130a4207420429792a142313240213042104297a97492a1423132a0a430a1302130a320917432a021a0a370a270714071307320))).map Grid.toRows)
private def box27031_11_gram109_run0 : Option (Grid 12) := box27031_11_gram109_run0Rows.map Grid.ofRows
private theorem box27031_11_gram109_run0_eq : (box27031_11_gram107_right.bind (run row27031Orientation.signs 31 0x429792a4a974423132402130a4207420429792a142313240213042104297a97492a1423132a0a430a1302130a320917432a021a0a370a270714071307320)) = box27031_11_gram109_run0 := by decide +kernel

private theorem box27031_11_gram109_run : box27031_11_gram107_right.bind (run row27031Orientation.signs 31 0x429792a4a974423132402130a4207420429792a142313240213042104297a97492a1423132a0a430a1302130a320917432a021a0a370a270714071307320) = box27031_11_gram109_run0 :=
  box27031_11_gram109_run0_eq

def box27031_11_gram109 : Tree 12 := .close 31 0x429792a4a974423132402130a4207420429792a142313240213042104297a97492a1423132a0a430a1302130a320917432a021a0a370a270714071307320
private theorem box27031_11_gram109_checked : box27031_11_gram109.checkToFrom row27031Orientation.signs (fun _ => false) box27031_11_gram107_right = true :=
  Tree.checkToFrom_close_eq box27031_11_gram109_run (by decide +kernel)

def box27031_11_gram107 : Tree 12 := .split 3 0x73a0a410a310 0 7 (185380471069630) box27031_11_gram108 box27031_11_gram109
private theorem box27031_11_gram107_checked : box27031_11_gram107.checkToFrom row27031Orientation.signs (fun _ => false) box27031_11_gram105_right = true :=
  Tree.checkToFrom_split_eq box27031_11_gram107_run box27031_11_gram107_left_eq box27031_11_gram107_right_eq box27031_11_gram108_checked box27031_11_gram109_checked

def box27031_11_gram105 : Tree 12 := .split 0 0x0 0 10 (-138044332486372) box27031_11_gram106 box27031_11_gram107
private theorem box27031_11_gram105_checked : box27031_11_gram105.checkToFrom row27031Orientation.signs (fun _ => false) box27031_11_gram104_left = true :=
  Tree.checkToFrom_split_eq box27031_11_gram105_run box27031_11_gram105_left_eq box27031_11_gram105_right_eq box27031_11_gram106_checked box27031_11_gram107_checked

private def box27031_11_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_11_gram104_right.bind (run row27031Orientation.signs 8 0x704242312140423042a732a0a340a470))).map Grid.toRows)
private def box27031_11_gram110_run0 : Option (Grid 12) := box27031_11_gram110_run0Rows.map Grid.ofRows
private theorem box27031_11_gram110_run0_eq : (box27031_11_gram104_right.bind (run row27031Orientation.signs 8 0x704242312140423042a732a0a340a470)) = box27031_11_gram110_run0 := by decide +kernel

private theorem box27031_11_gram110_run : box27031_11_gram104_right.bind (run row27031Orientation.signs 8 0x704242312140423042a732a0a340a470) = box27031_11_gram110_run0 :=
  box27031_11_gram110_run0_eq

def box27031_11_gram110 : Tree 12 := .close 8 0x704242312140423042a732a0a340a470
private theorem box27031_11_gram110_checked : box27031_11_gram110.checkToFrom row27031Orientation.signs (fun _ => false) box27031_11_gram104_right = true :=
  Tree.checkToFrom_close_eq box27031_11_gram110_run (by decide +kernel)

def box27031_11_gram104 : Tree 12 := .split 8 0x4230213032a0a341a130a320a2707320 4 7 (-71177256309251) box27031_11_gram105 box27031_11_gram110
private theorem box27031_11_gram104_checked : box27031_11_gram104.checkToFrom row27031Orientation.signs (fun _ => false) box27031_11_gram98_right = true :=
  Tree.checkToFrom_split_eq box27031_11_gram104_run box27031_11_gram104_left_eq box27031_11_gram104_right_eq box27031_11_gram105_checked box27031_11_gram110_checked

def box27031_11_gram98 : Tree 12 := .split 1 0xa410 0 7 (162539828117554) box27031_11_gram99 box27031_11_gram104
private theorem box27031_11_gram98_checked : box27031_11_gram98.checkToFrom row27031Orientation.signs (fun _ => false) box27031_11_gram96_right = true :=
  Tree.checkToFrom_split_eq box27031_11_gram98_run box27031_11_gram98_left_eq box27031_11_gram98_right_eq box27031_11_gram99_checked box27031_11_gram104_checked

def box27031_11_gram96 : Tree 12 := .split 0 0x0 0 10 (-161436592998150) box27031_11_gram97 box27031_11_gram98
private theorem box27031_11_gram96_checked : box27031_11_gram96.checkToFrom row27031Orientation.signs (fun _ => false) box27031_11_gram60_right = true :=
  Tree.checkToFrom_split_eq box27031_11_gram96_run box27031_11_gram96_left_eq box27031_11_gram96_right_eq box27031_11_gram97_checked box27031_11_gram98_checked

def box27031_11_gram60 : Tree 12 := .split 1 0x7320 4 7 (-116858542213403) box27031_11_gram61 box27031_11_gram96
theorem box27031_11_gram60_checked : box27031_11_gram60.checkToFrom row27031Orientation.signs (fun _ => false) box27031_11_gram2_right = true :=
  Tree.checkToFrom_split_eq box27031_11_gram60_run box27031_11_gram60_left_eq box27031_11_gram60_right_eq box27031_11_gram61_checked box27031_11_gram96_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
