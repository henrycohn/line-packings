module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box15.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box15.Bounds

/-! # Gram checks for row 17503 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box17503_15_gram762_run : box17503_15_gram761_left.bind (run row17503Orientation.signs 0 0x0) = box17503_15_gram761_left :=
  run_from_zero row17503Orientation.signs 0 box17503_15_gram761_left

private def box17503_15_gram762_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram761_left 0 0 1 10 (78309170554478) false).map Grid.toRows)
private def box17503_15_gram762_left : Option (Grid 11) := box17503_15_gram762_leftRows.map Grid.ofRows
private theorem box17503_15_gram762_left_eq : splitChild? row17503Orientation.signs box17503_15_gram761_left 0 0 1 10 (78309170554478) false = box17503_15_gram762_left := by decide +kernel

private def box17503_15_gram762_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram761_left 0 0 1 10 (78309170554478) true).map Grid.toRows)
private def box17503_15_gram762_right : Option (Grid 11) := box17503_15_gram762_rightRows.map Grid.ofRows
private theorem box17503_15_gram762_right_eq : splitChild? row17503Orientation.signs box17503_15_gram761_left 0 0 1 10 (78309170554478) true = box17503_15_gram762_right := by decide +kernel

private def box17503_15_gram763_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram762_left.bind (run row17503Orientation.signs 3 0xa87387a1a381))).map Grid.toRows)
private def box17503_15_gram763_run0 : Option (Grid 11) := box17503_15_gram763_run0Rows.map Grid.ofRows
private theorem box17503_15_gram763_run0_eq : (box17503_15_gram762_left.bind (run row17503Orientation.signs 3 0xa87387a1a381)) = box17503_15_gram763_run0 := by decide +kernel

private theorem box17503_15_gram763_run : box17503_15_gram762_left.bind (run row17503Orientation.signs 3 0xa87387a1a381) = box17503_15_gram763_run0 :=
  box17503_15_gram763_run0_eq

def box17503_15_gram763 : Tree 11 := .close 3 0xa87387a1a381
private theorem box17503_15_gram763_checked : box17503_15_gram763.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram762_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram763_run (by decide +kernel)

private theorem box17503_15_gram764_run : box17503_15_gram762_right.bind (run row17503Orientation.signs 0 0x0) = box17503_15_gram762_right :=
  run_from_zero row17503Orientation.signs 0 box17503_15_gram762_right

private def box17503_15_gram764_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram762_right 0 0 8 10 (-29194608781758) false).map Grid.toRows)
private def box17503_15_gram764_left : Option (Grid 11) := box17503_15_gram764_leftRows.map Grid.ofRows
private theorem box17503_15_gram764_left_eq : splitChild? row17503Orientation.signs box17503_15_gram762_right 0 0 8 10 (-29194608781758) false = box17503_15_gram764_left := by decide +kernel

private def box17503_15_gram764_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram762_right 0 0 8 10 (-29194608781758) true).map Grid.toRows)
private def box17503_15_gram764_right : Option (Grid 11) := box17503_15_gram764_rightRows.map Grid.ofRows
private theorem box17503_15_gram764_right_eq : splitChild? row17503Orientation.signs box17503_15_gram762_right 0 0 8 10 (-29194608781758) true = box17503_15_gram764_right := by decide +kernel

private theorem box17503_15_gram765_run : box17503_15_gram764_left.bind (run row17503Orientation.signs 0 0x0) = box17503_15_gram764_left :=
  run_from_zero row17503Orientation.signs 0 box17503_15_gram764_left

private def box17503_15_gram765_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram764_left 0 0 1 8 (129488755795221) false).map Grid.toRows)
private def box17503_15_gram765_left : Option (Grid 11) := box17503_15_gram765_leftRows.map Grid.ofRows
private theorem box17503_15_gram765_left_eq : splitChild? row17503Orientation.signs box17503_15_gram764_left 0 0 1 8 (129488755795221) false = box17503_15_gram765_left := by decide +kernel

private def box17503_15_gram765_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram764_left 0 0 1 8 (129488755795221) true).map Grid.toRows)
private def box17503_15_gram765_right : Option (Grid 11) := box17503_15_gram765_rightRows.map Grid.ofRows
private theorem box17503_15_gram765_right_eq : splitChild? row17503Orientation.signs box17503_15_gram764_left 0 0 1 8 (129488755795221) true = box17503_15_gram765_right := by decide +kernel

private def box17503_15_gram766_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram765_left.bind (run row17503Orientation.signs 3 0xa87387a1a381))).map Grid.toRows)
private def box17503_15_gram766_run0 : Option (Grid 11) := box17503_15_gram766_run0Rows.map Grid.ofRows
private theorem box17503_15_gram766_run0_eq : (box17503_15_gram765_left.bind (run row17503Orientation.signs 3 0xa87387a1a381)) = box17503_15_gram766_run0 := by decide +kernel

private theorem box17503_15_gram766_run : box17503_15_gram765_left.bind (run row17503Orientation.signs 3 0xa87387a1a381) = box17503_15_gram766_run0 :=
  box17503_15_gram766_run0_eq

def box17503_15_gram766 : Tree 11 := .close 3 0xa87387a1a381
private theorem box17503_15_gram766_checked : box17503_15_gram766.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram765_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram766_run (by decide +kernel)

private def box17503_15_gram767_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram765_right.bind (run row17503Orientation.signs 2 0x87a3a381))).map Grid.toRows)
private def box17503_15_gram767_run0 : Option (Grid 11) := box17503_15_gram767_run0Rows.map Grid.ofRows
private theorem box17503_15_gram767_run0_eq : (box17503_15_gram765_right.bind (run row17503Orientation.signs 2 0x87a3a381)) = box17503_15_gram767_run0 := by decide +kernel

private theorem box17503_15_gram767_run : box17503_15_gram765_right.bind (run row17503Orientation.signs 2 0x87a3a381) = box17503_15_gram767_run0 :=
  box17503_15_gram767_run0_eq

private def box17503_15_gram767_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram767_run0 0 0 1 10 (90587810997658) false).map Grid.toRows)
private def box17503_15_gram767_left : Option (Grid 11) := box17503_15_gram767_leftRows.map Grid.ofRows
private theorem box17503_15_gram767_left_eq : splitChild? row17503Orientation.signs box17503_15_gram767_run0 0 0 1 10 (90587810997658) false = box17503_15_gram767_left := by decide +kernel

private def box17503_15_gram767_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram767_run0 0 0 1 10 (90587810997658) true).map Grid.toRows)
private def box17503_15_gram767_right : Option (Grid 11) := box17503_15_gram767_rightRows.map Grid.ofRows
private theorem box17503_15_gram767_right_eq : splitChild? row17503Orientation.signs box17503_15_gram767_run0 0 0 1 10 (90587810997658) true = box17503_15_gram767_right := by decide +kernel

private def box17503_15_gram768_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram767_left.bind (run row17503Orientation.signs 1 0x87a1))).map Grid.toRows)
private def box17503_15_gram768_run0 : Option (Grid 11) := box17503_15_gram768_run0Rows.map Grid.ofRows
private theorem box17503_15_gram768_run0_eq : (box17503_15_gram767_left.bind (run row17503Orientation.signs 1 0x87a1)) = box17503_15_gram768_run0 := by decide +kernel

private theorem box17503_15_gram768_run : box17503_15_gram767_left.bind (run row17503Orientation.signs 1 0x87a1) = box17503_15_gram768_run0 :=
  box17503_15_gram768_run0_eq

def box17503_15_gram768 : Tree 11 := .close 1 0x87a1
private theorem box17503_15_gram768_checked : box17503_15_gram768.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram767_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram768_run (by decide +kernel)

private def box17503_15_gram769_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram767_right.bind (run row17503Orientation.signs 2 0x817387a1))).map Grid.toRows)
private def box17503_15_gram769_run0 : Option (Grid 11) := box17503_15_gram769_run0Rows.map Grid.ofRows
private theorem box17503_15_gram769_run0_eq : (box17503_15_gram767_right.bind (run row17503Orientation.signs 2 0x817387a1)) = box17503_15_gram769_run0 := by decide +kernel

private theorem box17503_15_gram769_run : box17503_15_gram767_right.bind (run row17503Orientation.signs 2 0x817387a1) = box17503_15_gram769_run0 :=
  box17503_15_gram769_run0_eq

def box17503_15_gram769 : Tree 11 := .close 2 0x817387a1
private theorem box17503_15_gram769_checked : box17503_15_gram769.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram767_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram769_run (by decide +kernel)

def box17503_15_gram767 : Tree 11 := .split 2 0x87a3a381 1 10 (90587810997658) box17503_15_gram768 box17503_15_gram769
private theorem box17503_15_gram767_checked : box17503_15_gram767.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram765_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram767_run box17503_15_gram767_left_eq box17503_15_gram767_right_eq box17503_15_gram768_checked box17503_15_gram769_checked

def box17503_15_gram765 : Tree 11 := .split 0 0x0 1 8 (129488755795221) box17503_15_gram766 box17503_15_gram767
private theorem box17503_15_gram765_checked : box17503_15_gram765.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram764_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram765_run box17503_15_gram765_left_eq box17503_15_gram765_right_eq box17503_15_gram766_checked box17503_15_gram767_checked

private def box17503_15_gram770_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram764_right.bind (run row17503Orientation.signs 3 0xa87387a1a381))).map Grid.toRows)
private def box17503_15_gram770_run0 : Option (Grid 11) := box17503_15_gram770_run0Rows.map Grid.ofRows
private theorem box17503_15_gram770_run0_eq : (box17503_15_gram764_right.bind (run row17503Orientation.signs 3 0xa87387a1a381)) = box17503_15_gram770_run0 := by decide +kernel

private theorem box17503_15_gram770_run : box17503_15_gram764_right.bind (run row17503Orientation.signs 3 0xa87387a1a381) = box17503_15_gram770_run0 :=
  box17503_15_gram770_run0_eq

def box17503_15_gram770 : Tree 11 := .close 3 0xa87387a1a381
private theorem box17503_15_gram770_checked : box17503_15_gram770.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram764_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram770_run (by decide +kernel)

def box17503_15_gram764 : Tree 11 := .split 0 0x0 8 10 (-29194608781758) box17503_15_gram765 box17503_15_gram770
private theorem box17503_15_gram764_checked : box17503_15_gram764.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram762_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram764_run box17503_15_gram764_left_eq box17503_15_gram764_right_eq box17503_15_gram765_checked box17503_15_gram770_checked

def box17503_15_gram762 : Tree 11 := .split 0 0x0 1 10 (78309170554478) box17503_15_gram763 box17503_15_gram764
theorem box17503_15_gram762_checked : box17503_15_gram762.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram761_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram762_run box17503_15_gram762_left_eq box17503_15_gram762_right_eq box17503_15_gram763_checked box17503_15_gram764_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
