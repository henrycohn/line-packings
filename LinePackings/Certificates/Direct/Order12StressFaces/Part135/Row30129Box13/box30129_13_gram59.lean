module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row30129Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row30129Box13.Bounds

/-! # Gram checks for row 30129 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box30129_13_gram59_run : box30129_13_gram3_right.bind (run row30129Orientation.signs 0 0x0) = box30129_13_gram3_right :=
  run_from_zero row30129Orientation.signs 0 box30129_13_gram3_right

private def box30129_13_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_13_gram3_right 0 0 4 5 (74447340409643) false).map Grid.toRows)
private def box30129_13_gram59_left : Option (Grid 12) := box30129_13_gram59_leftRows.map Grid.ofRows
private theorem box30129_13_gram59_left_eq : splitChild? row30129Orientation.signs box30129_13_gram3_right 0 0 4 5 (74447340409643) false = box30129_13_gram59_left := by decide +kernel

private def box30129_13_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_13_gram3_right 0 0 4 5 (74447340409643) true).map Grid.toRows)
private def box30129_13_gram59_right : Option (Grid 12) := box30129_13_gram59_rightRows.map Grid.ofRows
private theorem box30129_13_gram59_right_eq : splitChild? row30129Orientation.signs box30129_13_gram3_right 0 0 4 5 (74447340409643) true = box30129_13_gram59_right := by decide +kernel

private def box30129_13_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_13_gram59_left.bind (run row30129Orientation.signs 15 0xb087b7548754549174b9b487b784b754875491545491b495b48575949154))).map Grid.toRows)
private def box30129_13_gram60_run0 : Option (Grid 12) := box30129_13_gram60_run0Rows.map Grid.ofRows
private theorem box30129_13_gram60_run0_eq : (box30129_13_gram59_left.bind (run row30129Orientation.signs 15 0xb087b7548754549174b9b487b784b754875491545491b495b48575949154)) = box30129_13_gram60_run0 := by decide +kernel

private theorem box30129_13_gram60_run : box30129_13_gram59_left.bind (run row30129Orientation.signs 15 0xb087b7548754549174b9b487b784b754875491545491b495b48575949154) = box30129_13_gram60_run0 :=
  box30129_13_gram60_run0_eq

def box30129_13_gram60 : Tree 12 := .close 15 0xb087b7548754549174b9b487b784b754875491545491b495b48575949154
private theorem box30129_13_gram60_checked : box30129_13_gram60.checkToFrom row30129Orientation.signs (fun _ => false) box30129_13_gram59_left = true :=
  Tree.checkToFrom_close_eq box30129_13_gram60_run (by decide +kernel)

private theorem box30129_13_gram61_run : box30129_13_gram59_right.bind (run row30129Orientation.signs 0 0x0) = box30129_13_gram59_right :=
  run_from_zero row30129Orientation.signs 0 box30129_13_gram59_right

private def box30129_13_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_13_gram59_right 0 0 2 8 (-174481804124896) false).map Grid.toRows)
private def box30129_13_gram61_left : Option (Grid 12) := box30129_13_gram61_leftRows.map Grid.ofRows
private theorem box30129_13_gram61_left_eq : splitChild? row30129Orientation.signs box30129_13_gram59_right 0 0 2 8 (-174481804124896) false = box30129_13_gram61_left := by decide +kernel

private def box30129_13_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_13_gram59_right 0 0 2 8 (-174481804124896) true).map Grid.toRows)
private def box30129_13_gram61_right : Option (Grid 12) := box30129_13_gram61_rightRows.map Grid.ofRows
private theorem box30129_13_gram61_right_eq : splitChild? row30129Orientation.signs box30129_13_gram59_right 0 0 2 8 (-174481804124896) true = box30129_13_gram61_right := by decide +kernel

private def box30129_13_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_13_gram61_left.bind (run row30129Orientation.signs 1 0x8562))).map Grid.toRows)
private def box30129_13_gram62_run0 : Option (Grid 12) := box30129_13_gram62_run0Rows.map Grid.ofRows
private theorem box30129_13_gram62_run0_eq : (box30129_13_gram61_left.bind (run row30129Orientation.signs 1 0x8562)) = box30129_13_gram62_run0 := by decide +kernel

private theorem box30129_13_gram62_run : box30129_13_gram61_left.bind (run row30129Orientation.signs 1 0x8562) = box30129_13_gram62_run0 :=
  box30129_13_gram62_run0_eq

private def box30129_13_gram62_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_13_gram62_run0 0 0 4 5 (95829129543431) false).map Grid.toRows)
private def box30129_13_gram62_left : Option (Grid 12) := box30129_13_gram62_leftRows.map Grid.ofRows
private theorem box30129_13_gram62_left_eq : splitChild? row30129Orientation.signs box30129_13_gram62_run0 0 0 4 5 (95829129543431) false = box30129_13_gram62_left := by decide +kernel

private def box30129_13_gram62_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_13_gram62_run0 0 0 4 5 (95829129543431) true).map Grid.toRows)
private def box30129_13_gram62_right : Option (Grid 12) := box30129_13_gram62_rightRows.map Grid.ofRows
private theorem box30129_13_gram62_right_eq : splitChild? row30129Orientation.signs box30129_13_gram62_run0 0 0 4 5 (95829129543431) true = box30129_13_gram62_right := by decide +kernel

private theorem box30129_13_gram63_run : box30129_13_gram62_left.bind (run row30129Orientation.signs 0 0x0) = box30129_13_gram62_left :=
  run_from_zero row30129Orientation.signs 0 box30129_13_gram62_left

private def box30129_13_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_13_gram62_left 0 0 5 8 (-67759224896781) false).map Grid.toRows)
private def box30129_13_gram63_left : Option (Grid 12) := box30129_13_gram63_leftRows.map Grid.ofRows
private theorem box30129_13_gram63_left_eq : splitChild? row30129Orientation.signs box30129_13_gram62_left 0 0 5 8 (-67759224896781) false = box30129_13_gram63_left := by decide +kernel

private def box30129_13_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_13_gram62_left 0 0 5 8 (-67759224896781) true).map Grid.toRows)
private def box30129_13_gram63_right : Option (Grid 12) := box30129_13_gram63_rightRows.map Grid.ofRows
private theorem box30129_13_gram63_right_eq : splitChild? row30129Orientation.signs box30129_13_gram62_left 0 0 5 8 (-67759224896781) true = box30129_13_gram63_right := by decide +kernel

private def box30129_13_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_13_gram63_left.bind (run row30129Orientation.signs 3 0x865265828652))).map Grid.toRows)
private def box30129_13_gram64_run0 : Option (Grid 12) := box30129_13_gram64_run0Rows.map Grid.ofRows
private theorem box30129_13_gram64_run0_eq : (box30129_13_gram63_left.bind (run row30129Orientation.signs 3 0x865265828652)) = box30129_13_gram64_run0 := by decide +kernel

private theorem box30129_13_gram64_run : box30129_13_gram63_left.bind (run row30129Orientation.signs 3 0x865265828652) = box30129_13_gram64_run0 :=
  box30129_13_gram64_run0_eq

private def box30129_13_gram64_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_13_gram64_run0 0 0 2 8 (-191720894980235) false).map Grid.toRows)
private def box30129_13_gram64_left : Option (Grid 12) := box30129_13_gram64_leftRows.map Grid.ofRows
private theorem box30129_13_gram64_left_eq : splitChild? row30129Orientation.signs box30129_13_gram64_run0 0 0 2 8 (-191720894980235) false = box30129_13_gram64_left := by decide +kernel

private def box30129_13_gram64_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_13_gram64_run0 0 0 2 8 (-191720894980235) true).map Grid.toRows)
private def box30129_13_gram64_right : Option (Grid 12) := box30129_13_gram64_rightRows.map Grid.ofRows
private theorem box30129_13_gram64_right_eq : splitChild? row30129Orientation.signs box30129_13_gram64_run0 0 0 2 8 (-191720894980235) true = box30129_13_gram64_right := by decide +kernel

private def box30129_13_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_13_gram64_left.bind (run row30129Orientation.signs 5 0x865265b886b565828562))).map Grid.toRows)
private def box30129_13_gram65_run0 : Option (Grid 12) := box30129_13_gram65_run0Rows.map Grid.ofRows
private theorem box30129_13_gram65_run0_eq : (box30129_13_gram64_left.bind (run row30129Orientation.signs 5 0x865265b886b565828562)) = box30129_13_gram65_run0 := by decide +kernel

private theorem box30129_13_gram65_run : box30129_13_gram64_left.bind (run row30129Orientation.signs 5 0x865265b886b565828562) = box30129_13_gram65_run0 :=
  box30129_13_gram65_run0_eq

def box30129_13_gram65 : Tree 12 := .close 5 0x865265b886b565828562
private theorem box30129_13_gram65_checked : box30129_13_gram65.checkToFrom row30129Orientation.signs (fun _ => false) box30129_13_gram64_left = true :=
  Tree.checkToFrom_close_eq box30129_13_gram65_run (by decide +kernel)

private def box30129_13_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_13_gram64_right.bind (run row30129Orientation.signs 4 0x865265b886b56582))).map Grid.toRows)
private def box30129_13_gram66_run0 : Option (Grid 12) := box30129_13_gram66_run0Rows.map Grid.ofRows
private theorem box30129_13_gram66_run0_eq : (box30129_13_gram64_right.bind (run row30129Orientation.signs 4 0x865265b886b56582)) = box30129_13_gram66_run0 := by decide +kernel

private theorem box30129_13_gram66_run : box30129_13_gram64_right.bind (run row30129Orientation.signs 4 0x865265b886b56582) = box30129_13_gram66_run0 :=
  box30129_13_gram66_run0_eq

def box30129_13_gram66 : Tree 12 := .close 4 0x865265b886b56582
private theorem box30129_13_gram66_checked : box30129_13_gram66.checkToFrom row30129Orientation.signs (fun _ => false) box30129_13_gram64_right = true :=
  Tree.checkToFrom_close_eq box30129_13_gram66_run (by decide +kernel)

def box30129_13_gram64 : Tree 12 := .split 3 0x865265828652 2 8 (-191720894980235) box30129_13_gram65 box30129_13_gram66
private theorem box30129_13_gram64_checked : box30129_13_gram64.checkToFrom row30129Orientation.signs (fun _ => false) box30129_13_gram63_left = true :=
  Tree.checkToFrom_split_eq box30129_13_gram64_run box30129_13_gram64_left_eq box30129_13_gram64_right_eq box30129_13_gram65_checked box30129_13_gram66_checked

private def box30129_13_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_13_gram63_right.bind (run row30129Orientation.signs 3 0x856265b88652))).map Grid.toRows)
private def box30129_13_gram67_run0 : Option (Grid 12) := box30129_13_gram67_run0Rows.map Grid.ofRows
private theorem box30129_13_gram67_run0_eq : (box30129_13_gram63_right.bind (run row30129Orientation.signs 3 0x856265b88652)) = box30129_13_gram67_run0 := by decide +kernel

private theorem box30129_13_gram67_run : box30129_13_gram63_right.bind (run row30129Orientation.signs 3 0x856265b88652) = box30129_13_gram67_run0 :=
  box30129_13_gram67_run0_eq

def box30129_13_gram67 : Tree 12 := .close 3 0x856265b88652
private theorem box30129_13_gram67_checked : box30129_13_gram67.checkToFrom row30129Orientation.signs (fun _ => false) box30129_13_gram63_right = true :=
  Tree.checkToFrom_close_eq box30129_13_gram67_run (by decide +kernel)

def box30129_13_gram63 : Tree 12 := .split 0 0x0 5 8 (-67759224896781) box30129_13_gram64 box30129_13_gram67
private theorem box30129_13_gram63_checked : box30129_13_gram63.checkToFrom row30129Orientation.signs (fun _ => false) box30129_13_gram62_left = true :=
  Tree.checkToFrom_split_eq box30129_13_gram63_run box30129_13_gram63_left_eq box30129_13_gram63_right_eq box30129_13_gram64_checked box30129_13_gram67_checked

private theorem box30129_13_gram68_run : box30129_13_gram62_right.bind (run row30129Orientation.signs 0 0x0) = box30129_13_gram62_right :=
  run_from_zero row30129Orientation.signs 0 box30129_13_gram62_right

private def box30129_13_gram68_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_13_gram62_right 0 0 5 8 (-67759224896781) false).map Grid.toRows)
private def box30129_13_gram68_left : Option (Grid 12) := box30129_13_gram68_leftRows.map Grid.ofRows
private theorem box30129_13_gram68_left_eq : splitChild? row30129Orientation.signs box30129_13_gram62_right 0 0 5 8 (-67759224896781) false = box30129_13_gram68_left := by decide +kernel

private def box30129_13_gram68_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_13_gram62_right 0 0 5 8 (-67759224896781) true).map Grid.toRows)
private def box30129_13_gram68_right : Option (Grid 12) := box30129_13_gram68_rightRows.map Grid.ofRows
private theorem box30129_13_gram68_right_eq : splitChild? row30129Orientation.signs box30129_13_gram62_right 0 0 5 8 (-67759224896781) true = box30129_13_gram68_right := by decide +kernel

private def box30129_13_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_13_gram68_left.bind (run row30129Orientation.signs 3 0x865265828652))).map Grid.toRows)
private def box30129_13_gram69_run0 : Option (Grid 12) := box30129_13_gram69_run0Rows.map Grid.ofRows
private theorem box30129_13_gram69_run0_eq : (box30129_13_gram68_left.bind (run row30129Orientation.signs 3 0x865265828652)) = box30129_13_gram69_run0 := by decide +kernel

private theorem box30129_13_gram69_run : box30129_13_gram68_left.bind (run row30129Orientation.signs 3 0x865265828652) = box30129_13_gram69_run0 :=
  box30129_13_gram69_run0_eq

private def box30129_13_gram69_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_13_gram69_run0 0 0 2 8 (-191720894980235) false).map Grid.toRows)
private def box30129_13_gram69_left : Option (Grid 12) := box30129_13_gram69_leftRows.map Grid.ofRows
private theorem box30129_13_gram69_left_eq : splitChild? row30129Orientation.signs box30129_13_gram69_run0 0 0 2 8 (-191720894980235) false = box30129_13_gram69_left := by decide +kernel

private def box30129_13_gram69_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_13_gram69_run0 0 0 2 8 (-191720894980235) true).map Grid.toRows)
private def box30129_13_gram69_right : Option (Grid 12) := box30129_13_gram69_rightRows.map Grid.ofRows
private theorem box30129_13_gram69_right_eq : splitChild? row30129Orientation.signs box30129_13_gram69_run0 0 0 2 8 (-191720894980235) true = box30129_13_gram69_right := by decide +kernel

private def box30129_13_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_13_gram69_left.bind (run row30129Orientation.signs 5 0x865265b886b565828562))).map Grid.toRows)
private def box30129_13_gram70_run0 : Option (Grid 12) := box30129_13_gram70_run0Rows.map Grid.ofRows
private theorem box30129_13_gram70_run0_eq : (box30129_13_gram69_left.bind (run row30129Orientation.signs 5 0x865265b886b565828562)) = box30129_13_gram70_run0 := by decide +kernel

private theorem box30129_13_gram70_run : box30129_13_gram69_left.bind (run row30129Orientation.signs 5 0x865265b886b565828562) = box30129_13_gram70_run0 :=
  box30129_13_gram70_run0_eq

def box30129_13_gram70 : Tree 12 := .close 5 0x865265b886b565828562
private theorem box30129_13_gram70_checked : box30129_13_gram70.checkToFrom row30129Orientation.signs (fun _ => false) box30129_13_gram69_left = true :=
  Tree.checkToFrom_close_eq box30129_13_gram70_run (by decide +kernel)

private def box30129_13_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_13_gram69_right.bind (run row30129Orientation.signs 4 0x865265b886b56582))).map Grid.toRows)
private def box30129_13_gram71_run0 : Option (Grid 12) := box30129_13_gram71_run0Rows.map Grid.ofRows
private theorem box30129_13_gram71_run0_eq : (box30129_13_gram69_right.bind (run row30129Orientation.signs 4 0x865265b886b56582)) = box30129_13_gram71_run0 := by decide +kernel

private theorem box30129_13_gram71_run : box30129_13_gram69_right.bind (run row30129Orientation.signs 4 0x865265b886b56582) = box30129_13_gram71_run0 :=
  box30129_13_gram71_run0_eq

def box30129_13_gram71 : Tree 12 := .close 4 0x865265b886b56582
private theorem box30129_13_gram71_checked : box30129_13_gram71.checkToFrom row30129Orientation.signs (fun _ => false) box30129_13_gram69_right = true :=
  Tree.checkToFrom_close_eq box30129_13_gram71_run (by decide +kernel)

def box30129_13_gram69 : Tree 12 := .split 3 0x865265828652 2 8 (-191720894980235) box30129_13_gram70 box30129_13_gram71
private theorem box30129_13_gram69_checked : box30129_13_gram69.checkToFrom row30129Orientation.signs (fun _ => false) box30129_13_gram68_left = true :=
  Tree.checkToFrom_split_eq box30129_13_gram69_run box30129_13_gram69_left_eq box30129_13_gram69_right_eq box30129_13_gram70_checked box30129_13_gram71_checked

private def box30129_13_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_13_gram68_right.bind (run row30129Orientation.signs 3 0x856265b88652))).map Grid.toRows)
private def box30129_13_gram72_run0 : Option (Grid 12) := box30129_13_gram72_run0Rows.map Grid.ofRows
private theorem box30129_13_gram72_run0_eq : (box30129_13_gram68_right.bind (run row30129Orientation.signs 3 0x856265b88652)) = box30129_13_gram72_run0 := by decide +kernel

private theorem box30129_13_gram72_run : box30129_13_gram68_right.bind (run row30129Orientation.signs 3 0x856265b88652) = box30129_13_gram72_run0 :=
  box30129_13_gram72_run0_eq

def box30129_13_gram72 : Tree 12 := .close 3 0x856265b88652
private theorem box30129_13_gram72_checked : box30129_13_gram72.checkToFrom row30129Orientation.signs (fun _ => false) box30129_13_gram68_right = true :=
  Tree.checkToFrom_close_eq box30129_13_gram72_run (by decide +kernel)

def box30129_13_gram68 : Tree 12 := .split 0 0x0 5 8 (-67759224896781) box30129_13_gram69 box30129_13_gram72
private theorem box30129_13_gram68_checked : box30129_13_gram68.checkToFrom row30129Orientation.signs (fun _ => false) box30129_13_gram62_right = true :=
  Tree.checkToFrom_split_eq box30129_13_gram68_run box30129_13_gram68_left_eq box30129_13_gram68_right_eq box30129_13_gram69_checked box30129_13_gram72_checked

def box30129_13_gram62 : Tree 12 := .split 1 0x8562 4 5 (95829129543431) box30129_13_gram63 box30129_13_gram68
private theorem box30129_13_gram62_checked : box30129_13_gram62.checkToFrom row30129Orientation.signs (fun _ => false) box30129_13_gram61_left = true :=
  Tree.checkToFrom_split_eq box30129_13_gram62_run box30129_13_gram62_left_eq box30129_13_gram62_right_eq box30129_13_gram63_checked box30129_13_gram68_checked

private def box30129_13_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_13_gram61_right.bind (run row30129Orientation.signs 2 0x65828652))).map Grid.toRows)
private def box30129_13_gram73_run0 : Option (Grid 12) := box30129_13_gram73_run0Rows.map Grid.ofRows
private theorem box30129_13_gram73_run0_eq : (box30129_13_gram61_right.bind (run row30129Orientation.signs 2 0x65828652)) = box30129_13_gram73_run0 := by decide +kernel

private theorem box30129_13_gram73_run : box30129_13_gram61_right.bind (run row30129Orientation.signs 2 0x65828652) = box30129_13_gram73_run0 :=
  box30129_13_gram73_run0_eq

private def box30129_13_gram73_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_13_gram73_run0 0 0 5 8 (-57123958304348) false).map Grid.toRows)
private def box30129_13_gram73_left : Option (Grid 12) := box30129_13_gram73_leftRows.map Grid.ofRows
private theorem box30129_13_gram73_left_eq : splitChild? row30129Orientation.signs box30129_13_gram73_run0 0 0 5 8 (-57123958304348) false = box30129_13_gram73_left := by decide +kernel

private def box30129_13_gram73_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_13_gram73_run0 0 0 5 8 (-57123958304348) true).map Grid.toRows)
private def box30129_13_gram73_right : Option (Grid 12) := box30129_13_gram73_rightRows.map Grid.ofRows
private theorem box30129_13_gram73_right_eq : splitChild? row30129Orientation.signs box30129_13_gram73_run0 0 0 5 8 (-57123958304348) true = box30129_13_gram73_right := by decide +kernel

private def box30129_13_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_13_gram73_left.bind (run row30129Orientation.signs 4 0xa652ba85b285a285))).map Grid.toRows)
private def box30129_13_gram74_run0 : Option (Grid 12) := box30129_13_gram74_run0Rows.map Grid.ofRows
private theorem box30129_13_gram74_run0_eq : (box30129_13_gram73_left.bind (run row30129Orientation.signs 4 0xa652ba85b285a285)) = box30129_13_gram74_run0 := by decide +kernel

private theorem box30129_13_gram74_run : box30129_13_gram73_left.bind (run row30129Orientation.signs 4 0xa652ba85b285a285) = box30129_13_gram74_run0 :=
  box30129_13_gram74_run0_eq

private def box30129_13_gram74_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_13_gram74_run0 0 0 4 5 (95829129543431) false).map Grid.toRows)
private def box30129_13_gram74_left : Option (Grid 12) := box30129_13_gram74_leftRows.map Grid.ofRows
private theorem box30129_13_gram74_left_eq : splitChild? row30129Orientation.signs box30129_13_gram74_run0 0 0 4 5 (95829129543431) false = box30129_13_gram74_left := by decide +kernel

private def box30129_13_gram74_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_13_gram74_run0 0 0 4 5 (95829129543431) true).map Grid.toRows)
private def box30129_13_gram74_right : Option (Grid 12) := box30129_13_gram74_rightRows.map Grid.ofRows
private theorem box30129_13_gram74_right_eq : splitChild? row30129Orientation.signs box30129_13_gram74_run0 0 0 4 5 (95829129543431) true = box30129_13_gram74_right := by decide +kernel

private def box30129_13_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_13_gram74_left.bind (run row30129Orientation.signs 15 0x86b5658286b56582865286b56582865286b5b194658286b5b48591546582))).map Grid.toRows)
private def box30129_13_gram75_run0 : Option (Grid 12) := box30129_13_gram75_run0Rows.map Grid.ofRows
private theorem box30129_13_gram75_run0_eq : (box30129_13_gram74_left.bind (run row30129Orientation.signs 15 0x86b5658286b56582865286b56582865286b5b194658286b5b48591546582)) = box30129_13_gram75_run0 := by decide +kernel

private theorem box30129_13_gram75_run : box30129_13_gram74_left.bind (run row30129Orientation.signs 15 0x86b5658286b56582865286b56582865286b5b194658286b5b48591546582) = box30129_13_gram75_run0 :=
  box30129_13_gram75_run0_eq

private def box30129_13_gram75_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_13_gram75_run0 0 0 2 8 (-157242713269558) false).map Grid.toRows)
private def box30129_13_gram75_left : Option (Grid 12) := box30129_13_gram75_leftRows.map Grid.ofRows
private theorem box30129_13_gram75_left_eq : splitChild? row30129Orientation.signs box30129_13_gram75_run0 0 0 2 8 (-157242713269558) false = box30129_13_gram75_left := by decide +kernel

private def box30129_13_gram75_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_13_gram75_run0 0 0 2 8 (-157242713269558) true).map Grid.toRows)
private def box30129_13_gram75_right : Option (Grid 12) := box30129_13_gram75_rightRows.map Grid.ofRows
private theorem box30129_13_gram75_right_eq : splitChild? row30129Orientation.signs box30129_13_gram75_run0 0 0 2 8 (-157242713269558) true = box30129_13_gram75_right := by decide +kernel

private def box30129_13_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_13_gram75_left.bind (run row30129Orientation.signs 9 0x865265b886b565828562865286b565828652))).map Grid.toRows)
private def box30129_13_gram76_run0 : Option (Grid 12) := box30129_13_gram76_run0Rows.map Grid.ofRows
private theorem box30129_13_gram76_run0_eq : (box30129_13_gram75_left.bind (run row30129Orientation.signs 9 0x865265b886b565828562865286b565828652)) = box30129_13_gram76_run0 := by decide +kernel

private theorem box30129_13_gram76_run : box30129_13_gram75_left.bind (run row30129Orientation.signs 9 0x865265b886b565828562865286b565828652) = box30129_13_gram76_run0 :=
  box30129_13_gram76_run0_eq

def box30129_13_gram76 : Tree 12 := .close 9 0x865265b886b565828562865286b565828652
private theorem box30129_13_gram76_checked : box30129_13_gram76.checkToFrom row30129Orientation.signs (fun _ => false) box30129_13_gram75_left = true :=
  Tree.checkToFrom_close_eq box30129_13_gram76_run (by decide +kernel)

private def box30129_13_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_13_gram75_right.bind (run row30129Orientation.signs 32 0x60736042407170417120721064b842b8b28686b571956085b46576547254706365824062605250417564726476544062645161ba64b86487b1a686b5a685608575a4806286526152805260526142502187647654215465828652425164b886b564854285a4652194a6826582865264b842b886b5a285b2656582))).map Grid.toRows)
private def box30129_13_gram77_run0 : Option (Grid 12) := box30129_13_gram77_run0Rows.map Grid.ofRows
private theorem box30129_13_gram77_run0_eq : (box30129_13_gram75_right.bind (run row30129Orientation.signs 32 0x60736042407170417120721064b842b8b28686b571956085b46576547254706365824062605250417564726476544062645161ba64b86487b1a686b5a685608575a4806286526152805260526142502187647654215465828652425164b886b564854285a4652194a6826582865264b842b886b5a285b2656582)) = box30129_13_gram77_run0 := by decide +kernel

private def box30129_13_gram77_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_13_gram77_run0.bind (run row30129Orientation.signs 29 0x60736042407170417120721064b842b8b28686b571956085b46576547254706365824062605250417564726476544062645161ba64b86487b1a6))).map Grid.toRows)
private def box30129_13_gram77_run32 : Option (Grid 12) := box30129_13_gram77_run32Rows.map Grid.ofRows
private theorem box30129_13_gram77_run32_eq : (box30129_13_gram77_run0.bind (run row30129Orientation.signs 29 0x60736042407170417120721064b842b8b28686b571956085b46576547254706365824062605250417564726476544062645161ba64b86487b1a6)) = box30129_13_gram77_run32 := by decide +kernel

private theorem box30129_13_gram77_run : box30129_13_gram75_right.bind (run row30129Orientation.signs 61 0x60736042407170417120721064b842b8b28686b571956085b46576547254706365824062605250417564726476544062645161ba64b86487b1a686b5a685608575a4806286526152805260526142502187647654215465828652425164b886b564854285a4652194a6826582865264b842b886b5a285b2656582) = box30129_13_gram77_run32 :=
  run_from_eq row30129Orientation.signs 32 29 0x60736042407170417120721064b842b8b28686b571956085b46576547254706365824062605250417564726476544062645161ba64b86487b1a686b5a685608575a4806286526152805260526142502187647654215465828652425164b886b564854285a4652194a6826582865264b842b886b5a285b2656582 box30129_13_gram77_run0_eq (box30129_13_gram77_run32_eq)

def box30129_13_gram77 : Tree 12 := .close 61 0x60736042407170417120721064b842b8b28686b571956085b46576547254706365824062605250417564726476544062645161ba64b86487b1a686b5a685608575a4806286526152805260526142502187647654215465828652425164b886b564854285a4652194a6826582865264b842b886b5a285b2656582
private theorem box30129_13_gram77_checked : box30129_13_gram77.checkToFrom row30129Orientation.signs (fun _ => false) box30129_13_gram75_right = true :=
  Tree.checkToFrom_close_eq box30129_13_gram77_run (by decide +kernel)

def box30129_13_gram75 : Tree 12 := .split 15 0x86b5658286b56582865286b56582865286b5b194658286b5b48591546582 2 8 (-157242713269558) box30129_13_gram76 box30129_13_gram77
private theorem box30129_13_gram75_checked : box30129_13_gram75.checkToFrom row30129Orientation.signs (fun _ => false) box30129_13_gram74_left = true :=
  Tree.checkToFrom_split_eq box30129_13_gram75_run box30129_13_gram75_left_eq box30129_13_gram75_right_eq box30129_13_gram76_checked box30129_13_gram77_checked

private def box30129_13_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_13_gram74_right.bind (run row30129Orientation.signs 18 0x86b5658286b56582865286b56582425186b521946582865242b886b5b485b26591546582))).map Grid.toRows)
private def box30129_13_gram78_run0 : Option (Grid 12) := box30129_13_gram78_run0Rows.map Grid.ofRows
private theorem box30129_13_gram78_run0_eq : (box30129_13_gram74_right.bind (run row30129Orientation.signs 18 0x86b5658286b56582865286b56582425186b521946582865242b886b5b485b26591546582)) = box30129_13_gram78_run0 := by decide +kernel

private theorem box30129_13_gram78_run : box30129_13_gram74_right.bind (run row30129Orientation.signs 18 0x86b5658286b56582865286b56582425186b521946582865242b886b5b485b26591546582) = box30129_13_gram78_run0 :=
  box30129_13_gram78_run0_eq

private def box30129_13_gram78_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_13_gram78_run0 0 0 2 8 (-157242713269558) false).map Grid.toRows)
private def box30129_13_gram78_left : Option (Grid 12) := box30129_13_gram78_leftRows.map Grid.ofRows
private theorem box30129_13_gram78_left_eq : splitChild? row30129Orientation.signs box30129_13_gram78_run0 0 0 2 8 (-157242713269558) false = box30129_13_gram78_left := by decide +kernel

private def box30129_13_gram78_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_13_gram78_run0 0 0 2 8 (-157242713269558) true).map Grid.toRows)
private def box30129_13_gram78_right : Option (Grid 12) := box30129_13_gram78_rightRows.map Grid.ofRows
private theorem box30129_13_gram78_right_eq : splitChild? row30129Orientation.signs box30129_13_gram78_run0 0 0 2 8 (-157242713269558) true = box30129_13_gram78_right := by decide +kernel

private def box30129_13_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_13_gram78_left.bind (run row30129Orientation.signs 9 0x865265b886b565828562865286b565828652))).map Grid.toRows)
private def box30129_13_gram79_run0 : Option (Grid 12) := box30129_13_gram79_run0Rows.map Grid.ofRows
private theorem box30129_13_gram79_run0_eq : (box30129_13_gram78_left.bind (run row30129Orientation.signs 9 0x865265b886b565828562865286b565828652)) = box30129_13_gram79_run0 := by decide +kernel

private theorem box30129_13_gram79_run : box30129_13_gram78_left.bind (run row30129Orientation.signs 9 0x865265b886b565828562865286b565828652) = box30129_13_gram79_run0 :=
  box30129_13_gram79_run0_eq

def box30129_13_gram79 : Tree 12 := .close 9 0x865265b886b565828562865286b565828652
private theorem box30129_13_gram79_checked : box30129_13_gram79.checkToFrom row30129Orientation.signs (fun _ => false) box30129_13_gram78_left = true :=
  Tree.checkToFrom_close_eq box30129_13_gram79_run (by decide +kernel)

private def box30129_13_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_13_gram78_right.bind (run row30129Orientation.signs 28 0x6541612064b886b5608565825082806286528052504186b564856582406286526052502164b886b564852194658242b886b5b285b2656582))).map Grid.toRows)
private def box30129_13_gram80_run0 : Option (Grid 12) := box30129_13_gram80_run0Rows.map Grid.ofRows
private theorem box30129_13_gram80_run0_eq : (box30129_13_gram78_right.bind (run row30129Orientation.signs 28 0x6541612064b886b5608565825082806286528052504186b564856582406286526052502164b886b564852194658242b886b5b285b2656582)) = box30129_13_gram80_run0 := by decide +kernel

private theorem box30129_13_gram80_run : box30129_13_gram78_right.bind (run row30129Orientation.signs 28 0x6541612064b886b5608565825082806286528052504186b564856582406286526052502164b886b564852194658242b886b5b285b2656582) = box30129_13_gram80_run0 :=
  box30129_13_gram80_run0_eq

def box30129_13_gram80 : Tree 12 := .close 28 0x6541612064b886b5608565825082806286528052504186b564856582406286526052502164b886b564852194658242b886b5b285b2656582
private theorem box30129_13_gram80_checked : box30129_13_gram80.checkToFrom row30129Orientation.signs (fun _ => false) box30129_13_gram78_right = true :=
  Tree.checkToFrom_close_eq box30129_13_gram80_run (by decide +kernel)

def box30129_13_gram78 : Tree 12 := .split 18 0x86b5658286b56582865286b56582425186b521946582865242b886b5b485b26591546582 2 8 (-157242713269558) box30129_13_gram79 box30129_13_gram80
private theorem box30129_13_gram78_checked : box30129_13_gram78.checkToFrom row30129Orientation.signs (fun _ => false) box30129_13_gram74_right = true :=
  Tree.checkToFrom_split_eq box30129_13_gram78_run box30129_13_gram78_left_eq box30129_13_gram78_right_eq box30129_13_gram79_checked box30129_13_gram80_checked

def box30129_13_gram74 : Tree 12 := .split 4 0xa652ba85b285a285 4 5 (95829129543431) box30129_13_gram75 box30129_13_gram78
private theorem box30129_13_gram74_checked : box30129_13_gram74.checkToFrom row30129Orientation.signs (fun _ => false) box30129_13_gram73_left = true :=
  Tree.checkToFrom_split_eq box30129_13_gram74_run box30129_13_gram74_left_eq box30129_13_gram74_right_eq box30129_13_gram75_checked box30129_13_gram78_checked

private def box30129_13_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_13_gram73_right.bind (run row30129Orientation.signs 4 0x856265b886b58652))).map Grid.toRows)
private def box30129_13_gram81_run0 : Option (Grid 12) := box30129_13_gram81_run0Rows.map Grid.ofRows
private theorem box30129_13_gram81_run0_eq : (box30129_13_gram73_right.bind (run row30129Orientation.signs 4 0x856265b886b58652)) = box30129_13_gram81_run0 := by decide +kernel

private theorem box30129_13_gram81_run : box30129_13_gram73_right.bind (run row30129Orientation.signs 4 0x856265b886b58652) = box30129_13_gram81_run0 :=
  box30129_13_gram81_run0_eq

def box30129_13_gram81 : Tree 12 := .close 4 0x856265b886b58652
private theorem box30129_13_gram81_checked : box30129_13_gram81.checkToFrom row30129Orientation.signs (fun _ => false) box30129_13_gram73_right = true :=
  Tree.checkToFrom_close_eq box30129_13_gram81_run (by decide +kernel)

def box30129_13_gram73 : Tree 12 := .split 2 0x65828652 5 8 (-57123958304348) box30129_13_gram74 box30129_13_gram81
private theorem box30129_13_gram73_checked : box30129_13_gram73.checkToFrom row30129Orientation.signs (fun _ => false) box30129_13_gram61_right = true :=
  Tree.checkToFrom_split_eq box30129_13_gram73_run box30129_13_gram73_left_eq box30129_13_gram73_right_eq box30129_13_gram74_checked box30129_13_gram81_checked

def box30129_13_gram61 : Tree 12 := .split 0 0x0 2 8 (-174481804124896) box30129_13_gram62 box30129_13_gram73
private theorem box30129_13_gram61_checked : box30129_13_gram61.checkToFrom row30129Orientation.signs (fun _ => false) box30129_13_gram59_right = true :=
  Tree.checkToFrom_split_eq box30129_13_gram61_run box30129_13_gram61_left_eq box30129_13_gram61_right_eq box30129_13_gram62_checked box30129_13_gram73_checked

def box30129_13_gram59 : Tree 12 := .split 0 0x0 4 5 (74447340409643) box30129_13_gram60 box30129_13_gram61
theorem box30129_13_gram59_checked : box30129_13_gram59.checkToFrom row30129Orientation.signs (fun _ => false) box30129_13_gram3_right = true :=
  Tree.checkToFrom_split_eq box30129_13_gram59_run box30129_13_gram59_left_eq box30129_13_gram59_right_eq box30129_13_gram60_checked box30129_13_gram61_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
