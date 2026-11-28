module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30251Box05.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30251Box05.Bounds

/-! # Gram checks for row 30251 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30251_5_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_5_gram0_right.bind (run row30251Orientation.signs 2 0x60528051))).map Grid.toRows)
private def box30251_5_gram62_run0 : Option (Grid 12) := box30251_5_gram62_run0Rows.map Grid.ofRows
private theorem box30251_5_gram62_run0_eq : (box30251_5_gram0_right.bind (run row30251Orientation.signs 2 0x60528051)) = box30251_5_gram62_run0 := by decide +kernel

private theorem box30251_5_gram62_run : box30251_5_gram0_right.bind (run row30251Orientation.signs 2 0x60528051) = box30251_5_gram62_run0 :=
  box30251_5_gram62_run0_eq

private def box30251_5_gram62_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_5_gram62_run0 0 0 3 10 (-112494026408898) false).map Grid.toRows)
private def box30251_5_gram62_left : Option (Grid 12) := box30251_5_gram62_leftRows.map Grid.ofRows
private theorem box30251_5_gram62_left_eq : splitChild? row30251Orientation.signs box30251_5_gram62_run0 0 0 3 10 (-112494026408898) false = box30251_5_gram62_left := by decide +kernel

private def box30251_5_gram62_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_5_gram62_run0 0 0 3 10 (-112494026408898) true).map Grid.toRows)
private def box30251_5_gram62_right : Option (Grid 12) := box30251_5_gram62_rightRows.map Grid.ofRows
private theorem box30251_5_gram62_right_eq : splitChild? row30251Orientation.signs box30251_5_gram62_run0 0 0 3 10 (-112494026408898) true = box30251_5_gram62_right := by decide +kernel

private theorem box30251_5_gram63_run : box30251_5_gram62_left.bind (run row30251Orientation.signs 0 0x0) = box30251_5_gram62_left :=
  run_from_zero row30251Orientation.signs 0 box30251_5_gram62_left

private def box30251_5_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_5_gram62_left 0 0 3 5 (-96420370345150) false).map Grid.toRows)
private def box30251_5_gram63_left : Option (Grid 12) := box30251_5_gram63_leftRows.map Grid.ofRows
private theorem box30251_5_gram63_left_eq : splitChild? row30251Orientation.signs box30251_5_gram62_left 0 0 3 5 (-96420370345150) false = box30251_5_gram63_left := by decide +kernel

private def box30251_5_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_5_gram62_left 0 0 3 5 (-96420370345150) true).map Grid.toRows)
private def box30251_5_gram63_right : Option (Grid 12) := box30251_5_gram63_rightRows.map Grid.ofRows
private theorem box30251_5_gram63_right_eq : splitChild? row30251Orientation.signs box30251_5_gram62_left 0 0 3 5 (-96420370345150) true = box30251_5_gram63_right := by decide +kernel

private def box30251_5_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_5_gram63_left.bind (run row30251Orientation.signs 1 0x5130))).map Grid.toRows)
private def box30251_5_gram64_run0 : Option (Grid 12) := box30251_5_gram64_run0Rows.map Grid.ofRows
private theorem box30251_5_gram64_run0_eq : (box30251_5_gram63_left.bind (run row30251Orientation.signs 1 0x5130)) = box30251_5_gram64_run0 := by decide +kernel

private theorem box30251_5_gram64_run : box30251_5_gram63_left.bind (run row30251Orientation.signs 1 0x5130) = box30251_5_gram64_run0 :=
  box30251_5_gram64_run0_eq

def box30251_5_gram64 : Tree 12 := .close 1 0x5130
private theorem box30251_5_gram64_checked : box30251_5_gram64.checkToFrom row30251Orientation.signs (fun _ => false) box30251_5_gram63_left = true :=
  Tree.checkToFrom_close_eq box30251_5_gram64_run (by decide +kernel)

private def box30251_5_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_5_gram63_right.bind (run row30251Orientation.signs 1 0x6053))).map Grid.toRows)
private def box30251_5_gram65_run0 : Option (Grid 12) := box30251_5_gram65_run0Rows.map Grid.ofRows
private theorem box30251_5_gram65_run0_eq : (box30251_5_gram63_right.bind (run row30251Orientation.signs 1 0x6053)) = box30251_5_gram65_run0 := by decide +kernel

private theorem box30251_5_gram65_run : box30251_5_gram63_right.bind (run row30251Orientation.signs 1 0x6053) = box30251_5_gram65_run0 :=
  box30251_5_gram65_run0_eq

private def box30251_5_gram65_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_5_gram65_run0 0 0 0 5 (159249262494504) false).map Grid.toRows)
private def box30251_5_gram65_left : Option (Grid 12) := box30251_5_gram65_leftRows.map Grid.ofRows
private theorem box30251_5_gram65_left_eq : splitChild? row30251Orientation.signs box30251_5_gram65_run0 0 0 0 5 (159249262494504) false = box30251_5_gram65_left := by decide +kernel

private def box30251_5_gram65_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_5_gram65_run0 0 0 0 5 (159249262494504) true).map Grid.toRows)
private def box30251_5_gram65_right : Option (Grid 12) := box30251_5_gram65_rightRows.map Grid.ofRows
private theorem box30251_5_gram65_right_eq : splitChild? row30251Orientation.signs box30251_5_gram65_run0 0 0 0 5 (159249262494504) true = box30251_5_gram65_right := by decide +kernel

private def box30251_5_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_5_gram65_left.bind (run row30251Orientation.signs 3 0xa051a1822150))).map Grid.toRows)
private def box30251_5_gram66_run0 : Option (Grid 12) := box30251_5_gram66_run0Rows.map Grid.ofRows
private theorem box30251_5_gram66_run0_eq : (box30251_5_gram65_left.bind (run row30251Orientation.signs 3 0xa051a1822150)) = box30251_5_gram66_run0 := by decide +kernel

private theorem box30251_5_gram66_run : box30251_5_gram65_left.bind (run row30251Orientation.signs 3 0xa051a1822150) = box30251_5_gram66_run0 :=
  box30251_5_gram66_run0_eq

private def box30251_5_gram66_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_5_gram66_run0 0 0 3 10 (-159249262494504) false).map Grid.toRows)
private def box30251_5_gram66_left : Option (Grid 12) := box30251_5_gram66_leftRows.map Grid.ofRows
private theorem box30251_5_gram66_left_eq : splitChild? row30251Orientation.signs box30251_5_gram66_run0 0 0 3 10 (-159249262494504) false = box30251_5_gram66_left := by decide +kernel

private def box30251_5_gram66_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_5_gram66_run0 0 0 3 10 (-159249262494504) true).map Grid.toRows)
private def box30251_5_gram66_right : Option (Grid 12) := box30251_5_gram66_rightRows.map Grid.ofRows
private theorem box30251_5_gram66_right_eq : splitChild? row30251Orientation.signs box30251_5_gram66_run0 0 0 3 10 (-159249262494504) true = box30251_5_gram66_right := by decide +kernel

private def box30251_5_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_5_gram66_left.bind (run row30251Orientation.signs 2 0x87a3a853))).map Grid.toRows)
private def box30251_5_gram67_run0 : Option (Grid 12) := box30251_5_gram67_run0Rows.map Grid.ofRows
private theorem box30251_5_gram67_run0_eq : (box30251_5_gram66_left.bind (run row30251Orientation.signs 2 0x87a3a853)) = box30251_5_gram67_run0 := by decide +kernel

private theorem box30251_5_gram67_run : box30251_5_gram66_left.bind (run row30251Orientation.signs 2 0x87a3a853) = box30251_5_gram67_run0 :=
  box30251_5_gram67_run0_eq

private def box30251_5_gram67_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_5_gram67_run0 0 0 3 5 (-57701962291418) false).map Grid.toRows)
private def box30251_5_gram67_left : Option (Grid 12) := box30251_5_gram67_leftRows.map Grid.ofRows
private theorem box30251_5_gram67_left_eq : splitChild? row30251Orientation.signs box30251_5_gram67_run0 0 0 3 5 (-57701962291418) false = box30251_5_gram67_left := by decide +kernel

private def box30251_5_gram67_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_5_gram67_run0 0 0 3 5 (-57701962291418) true).map Grid.toRows)
private def box30251_5_gram67_right : Option (Grid 12) := box30251_5_gram67_rightRows.map Grid.ofRows
private theorem box30251_5_gram67_right_eq : splitChild? row30251Orientation.signs box30251_5_gram67_run0 0 0 3 5 (-57701962291418) true = box30251_5_gram67_right := by decide +kernel

private def box30251_5_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_5_gram67_left.bind (run row30251Orientation.signs 2 0x53a77530))).map Grid.toRows)
private def box30251_5_gram68_run0 : Option (Grid 12) := box30251_5_gram68_run0Rows.map Grid.ofRows
private theorem box30251_5_gram68_run0_eq : (box30251_5_gram67_left.bind (run row30251Orientation.signs 2 0x53a77530)) = box30251_5_gram68_run0 := by decide +kernel

private theorem box30251_5_gram68_run : box30251_5_gram67_left.bind (run row30251Orientation.signs 2 0x53a77530) = box30251_5_gram68_run0 :=
  box30251_5_gram68_run0_eq

def box30251_5_gram68 : Tree 12 := .close 2 0x53a77530
private theorem box30251_5_gram68_checked : box30251_5_gram68.checkToFrom row30251Orientation.signs (fun _ => false) box30251_5_gram67_left = true :=
  Tree.checkToFrom_close_eq box30251_5_gram68_run (by decide +kernel)

private def box30251_5_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_5_gram67_right.bind (run row30251Orientation.signs 16 0x815080a6a086a0838063a062605260877083a673657387537680758380536053))).map Grid.toRows)
private def box30251_5_gram69_run0 : Option (Grid 12) := box30251_5_gram69_run0Rows.map Grid.ofRows
private theorem box30251_5_gram69_run0_eq : (box30251_5_gram67_right.bind (run row30251Orientation.signs 16 0x815080a6a086a0838063a062605260877083a673657387537680758380536053)) = box30251_5_gram69_run0 := by decide +kernel

private theorem box30251_5_gram69_run : box30251_5_gram67_right.bind (run row30251Orientation.signs 16 0x815080a6a086a0838063a062605260877083a673657387537680758380536053) = box30251_5_gram69_run0 :=
  box30251_5_gram69_run0_eq

def box30251_5_gram69 : Tree 12 := .close 16 0x815080a6a086a0838063a062605260877083a673657387537680758380536053
private theorem box30251_5_gram69_checked : box30251_5_gram69.checkToFrom row30251Orientation.signs (fun _ => false) box30251_5_gram67_right = true :=
  Tree.checkToFrom_close_eq box30251_5_gram69_run (by decide +kernel)

def box30251_5_gram67 : Tree 12 := .split 2 0x87a3a853 3 5 (-57701962291418) box30251_5_gram68 box30251_5_gram69
private theorem box30251_5_gram67_checked : box30251_5_gram67.checkToFrom row30251Orientation.signs (fun _ => false) box30251_5_gram66_left = true :=
  Tree.checkToFrom_split_eq box30251_5_gram67_run box30251_5_gram67_left_eq box30251_5_gram67_right_eq box30251_5_gram68_checked box30251_5_gram69_checked

private def box30251_5_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_5_gram66_right.bind (run row30251Orientation.signs 3 0xa673768087a3))).map Grid.toRows)
private def box30251_5_gram70_run0 : Option (Grid 12) := box30251_5_gram70_run0Rows.map Grid.ofRows
private theorem box30251_5_gram70_run0_eq : (box30251_5_gram66_right.bind (run row30251Orientation.signs 3 0xa673768087a3)) = box30251_5_gram70_run0 := by decide +kernel

private theorem box30251_5_gram70_run : box30251_5_gram66_right.bind (run row30251Orientation.signs 3 0xa673768087a3) = box30251_5_gram70_run0 :=
  box30251_5_gram70_run0_eq

private def box30251_5_gram70_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_5_gram70_run0 0 0 3 5 (-57701962291418) false).map Grid.toRows)
private def box30251_5_gram70_left : Option (Grid 12) := box30251_5_gram70_leftRows.map Grid.ofRows
private theorem box30251_5_gram70_left_eq : splitChild? row30251Orientation.signs box30251_5_gram70_run0 0 0 3 5 (-57701962291418) false = box30251_5_gram70_left := by decide +kernel

private def box30251_5_gram70_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_5_gram70_run0 0 0 3 5 (-57701962291418) true).map Grid.toRows)
private def box30251_5_gram70_right : Option (Grid 12) := box30251_5_gram70_rightRows.map Grid.ofRows
private theorem box30251_5_gram70_right_eq : splitChild? row30251Orientation.signs box30251_5_gram70_run0 0 0 3 5 (-57701962291418) true = box30251_5_gram70_right := by decide +kernel

private def box30251_5_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_5_gram70_left.bind (run row30251Orientation.signs 11 0x80a780a3a0838073a8538753a06253a775a360537530))).map Grid.toRows)
private def box30251_5_gram71_run0 : Option (Grid 12) := box30251_5_gram71_run0Rows.map Grid.ofRows
private theorem box30251_5_gram71_run0_eq : (box30251_5_gram70_left.bind (run row30251Orientation.signs 11 0x80a780a3a0838073a8538753a06253a775a360537530)) = box30251_5_gram71_run0 := by decide +kernel

private theorem box30251_5_gram71_run : box30251_5_gram70_left.bind (run row30251Orientation.signs 11 0x80a780a3a0838073a8538753a06253a775a360537530) = box30251_5_gram71_run0 :=
  box30251_5_gram71_run0_eq

def box30251_5_gram71 : Tree 12 := .close 11 0x80a780a3a0838073a8538753a06253a775a360537530
private theorem box30251_5_gram71_checked : box30251_5_gram71.checkToFrom row30251Orientation.signs (fun _ => false) box30251_5_gram70_left = true :=
  Tree.checkToFrom_close_eq box30251_5_gram71_run (by decide +kernel)

private def box30251_5_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_5_gram70_right.bind (run row30251Orientation.signs 16 0xa6506520a083a0638063506360536052a6736573768075a3a853875380536053))).map Grid.toRows)
private def box30251_5_gram72_run0 : Option (Grid 12) := box30251_5_gram72_run0Rows.map Grid.ofRows
private theorem box30251_5_gram72_run0_eq : (box30251_5_gram70_right.bind (run row30251Orientation.signs 16 0xa6506520a083a0638063506360536052a6736573768075a3a853875380536053)) = box30251_5_gram72_run0 := by decide +kernel

private theorem box30251_5_gram72_run : box30251_5_gram70_right.bind (run row30251Orientation.signs 16 0xa6506520a083a0638063506360536052a6736573768075a3a853875380536053) = box30251_5_gram72_run0 :=
  box30251_5_gram72_run0_eq

def box30251_5_gram72 : Tree 12 := .close 16 0xa6506520a083a0638063506360536052a6736573768075a3a853875380536053
private theorem box30251_5_gram72_checked : box30251_5_gram72.checkToFrom row30251Orientation.signs (fun _ => false) box30251_5_gram70_right = true :=
  Tree.checkToFrom_close_eq box30251_5_gram72_run (by decide +kernel)

def box30251_5_gram70 : Tree 12 := .split 3 0xa673768087a3 3 5 (-57701962291418) box30251_5_gram71 box30251_5_gram72
private theorem box30251_5_gram70_checked : box30251_5_gram70.checkToFrom row30251Orientation.signs (fun _ => false) box30251_5_gram66_right = true :=
  Tree.checkToFrom_split_eq box30251_5_gram70_run box30251_5_gram70_left_eq box30251_5_gram70_right_eq box30251_5_gram71_checked box30251_5_gram72_checked

def box30251_5_gram66 : Tree 12 := .split 3 0xa051a1822150 3 10 (-159249262494504) box30251_5_gram67 box30251_5_gram70
private theorem box30251_5_gram66_checked : box30251_5_gram66.checkToFrom row30251Orientation.signs (fun _ => false) box30251_5_gram65_left = true :=
  Tree.checkToFrom_split_eq box30251_5_gram66_run box30251_5_gram66_left_eq box30251_5_gram66_right_eq box30251_5_gram67_checked box30251_5_gram70_checked

private def box30251_5_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_5_gram65_right.bind (run row30251Orientation.signs 3 0x108580636052))).map Grid.toRows)
private def box30251_5_gram73_run0 : Option (Grid 12) := box30251_5_gram73_run0Rows.map Grid.ofRows
private theorem box30251_5_gram73_run0_eq : (box30251_5_gram65_right.bind (run row30251Orientation.signs 3 0x108580636052)) = box30251_5_gram73_run0 := by decide +kernel

private theorem box30251_5_gram73_run : box30251_5_gram65_right.bind (run row30251Orientation.signs 3 0x108580636052) = box30251_5_gram73_run0 :=
  box30251_5_gram73_run0_eq

def box30251_5_gram73 : Tree 12 := .close 3 0x108580636052
private theorem box30251_5_gram73_checked : box30251_5_gram73.checkToFrom row30251Orientation.signs (fun _ => false) box30251_5_gram65_right = true :=
  Tree.checkToFrom_close_eq box30251_5_gram73_run (by decide +kernel)

def box30251_5_gram65 : Tree 12 := .split 1 0x6053 0 5 (159249262494504) box30251_5_gram66 box30251_5_gram73
private theorem box30251_5_gram65_checked : box30251_5_gram65.checkToFrom row30251Orientation.signs (fun _ => false) box30251_5_gram63_right = true :=
  Tree.checkToFrom_split_eq box30251_5_gram65_run box30251_5_gram65_left_eq box30251_5_gram65_right_eq box30251_5_gram66_checked box30251_5_gram73_checked

def box30251_5_gram63 : Tree 12 := .split 0 0x0 3 5 (-96420370345150) box30251_5_gram64 box30251_5_gram65
private theorem box30251_5_gram63_checked : box30251_5_gram63.checkToFrom row30251Orientation.signs (fun _ => false) box30251_5_gram62_left = true :=
  Tree.checkToFrom_split_eq box30251_5_gram63_run box30251_5_gram63_left_eq box30251_5_gram63_right_eq box30251_5_gram64_checked box30251_5_gram65_checked

private theorem box30251_5_gram74_run : box30251_5_gram62_right.bind (run row30251Orientation.signs 0 0x0) = box30251_5_gram62_right :=
  run_from_zero row30251Orientation.signs 0 box30251_5_gram62_right

private def box30251_5_gram74_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_5_gram62_right 0 0 3 5 (-96420370345150) false).map Grid.toRows)
private def box30251_5_gram74_left : Option (Grid 12) := box30251_5_gram74_leftRows.map Grid.ofRows
private theorem box30251_5_gram74_left_eq : splitChild? row30251Orientation.signs box30251_5_gram62_right 0 0 3 5 (-96420370345150) false = box30251_5_gram74_left := by decide +kernel

private def box30251_5_gram74_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_5_gram62_right 0 0 3 5 (-96420370345150) true).map Grid.toRows)
private def box30251_5_gram74_right : Option (Grid 12) := box30251_5_gram74_rightRows.map Grid.ofRows
private theorem box30251_5_gram74_right_eq : splitChild? row30251Orientation.signs box30251_5_gram62_right 0 0 3 5 (-96420370345150) true = box30251_5_gram74_right := by decide +kernel

private def box30251_5_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_5_gram74_left.bind (run row30251Orientation.signs 1 0x5130))).map Grid.toRows)
private def box30251_5_gram75_run0 : Option (Grid 12) := box30251_5_gram75_run0Rows.map Grid.ofRows
private theorem box30251_5_gram75_run0_eq : (box30251_5_gram74_left.bind (run row30251Orientation.signs 1 0x5130)) = box30251_5_gram75_run0 := by decide +kernel

private theorem box30251_5_gram75_run : box30251_5_gram74_left.bind (run row30251Orientation.signs 1 0x5130) = box30251_5_gram75_run0 :=
  box30251_5_gram75_run0_eq

def box30251_5_gram75 : Tree 12 := .close 1 0x5130
private theorem box30251_5_gram75_checked : box30251_5_gram75.checkToFrom row30251Orientation.signs (fun _ => false) box30251_5_gram74_left = true :=
  Tree.checkToFrom_close_eq box30251_5_gram75_run (by decide +kernel)

private def box30251_5_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_5_gram74_right.bind (run row30251Orientation.signs 1 0x6053))).map Grid.toRows)
private def box30251_5_gram76_run0 : Option (Grid 12) := box30251_5_gram76_run0Rows.map Grid.ofRows
private theorem box30251_5_gram76_run0_eq : (box30251_5_gram74_right.bind (run row30251Orientation.signs 1 0x6053)) = box30251_5_gram76_run0 := by decide +kernel

private theorem box30251_5_gram76_run : box30251_5_gram74_right.bind (run row30251Orientation.signs 1 0x6053) = box30251_5_gram76_run0 :=
  box30251_5_gram76_run0_eq

private def box30251_5_gram76_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_5_gram76_run0 0 0 0 5 (159249262494504) false).map Grid.toRows)
private def box30251_5_gram76_left : Option (Grid 12) := box30251_5_gram76_leftRows.map Grid.ofRows
private theorem box30251_5_gram76_left_eq : splitChild? row30251Orientation.signs box30251_5_gram76_run0 0 0 0 5 (159249262494504) false = box30251_5_gram76_left := by decide +kernel

private def box30251_5_gram76_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_5_gram76_run0 0 0 0 5 (159249262494504) true).map Grid.toRows)
private def box30251_5_gram76_right : Option (Grid 12) := box30251_5_gram76_rightRows.map Grid.ofRows
private theorem box30251_5_gram76_right_eq : splitChild? row30251Orientation.signs box30251_5_gram76_run0 0 0 0 5 (159249262494504) true = box30251_5_gram76_right := by decide +kernel

private def box30251_5_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_5_gram76_left.bind (run row30251Orientation.signs 4 0xa0516120a1822150))).map Grid.toRows)
private def box30251_5_gram77_run0 : Option (Grid 12) := box30251_5_gram77_run0Rows.map Grid.ofRows
private theorem box30251_5_gram77_run0_eq : (box30251_5_gram76_left.bind (run row30251Orientation.signs 4 0xa0516120a1822150)) = box30251_5_gram77_run0 := by decide +kernel

private theorem box30251_5_gram77_run : box30251_5_gram76_left.bind (run row30251Orientation.signs 4 0xa0516120a1822150) = box30251_5_gram77_run0 :=
  box30251_5_gram77_run0_eq

private def box30251_5_gram77_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_5_gram77_run0 0 0 3 10 (-65738790323292) false).map Grid.toRows)
private def box30251_5_gram77_left : Option (Grid 12) := box30251_5_gram77_leftRows.map Grid.ofRows
private theorem box30251_5_gram77_left_eq : splitChild? row30251Orientation.signs box30251_5_gram77_run0 0 0 3 10 (-65738790323292) false = box30251_5_gram77_left := by decide +kernel

private def box30251_5_gram77_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_5_gram77_run0 0 0 3 10 (-65738790323292) true).map Grid.toRows)
private def box30251_5_gram77_right : Option (Grid 12) := box30251_5_gram77_rightRows.map Grid.ofRows
private theorem box30251_5_gram77_right_eq : splitChild? row30251Orientation.signs box30251_5_gram77_run0 0 0 3 10 (-65738790323292) true = box30251_5_gram77_right := by decide +kernel

private def box30251_5_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_5_gram77_left.bind (run row30251Orientation.signs 2 0x75a3a673))).map Grid.toRows)
private def box30251_5_gram78_run0 : Option (Grid 12) := box30251_5_gram78_run0Rows.map Grid.ofRows
private theorem box30251_5_gram78_run0_eq : (box30251_5_gram77_left.bind (run row30251Orientation.signs 2 0x75a3a673)) = box30251_5_gram78_run0 := by decide +kernel

private theorem box30251_5_gram78_run : box30251_5_gram77_left.bind (run row30251Orientation.signs 2 0x75a3a673) = box30251_5_gram78_run0 :=
  box30251_5_gram78_run0_eq

private def box30251_5_gram78_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_5_gram78_run0 0 0 3 5 (-57701962291418) false).map Grid.toRows)
private def box30251_5_gram78_left : Option (Grid 12) := box30251_5_gram78_leftRows.map Grid.ofRows
private theorem box30251_5_gram78_left_eq : splitChild? row30251Orientation.signs box30251_5_gram78_run0 0 0 3 5 (-57701962291418) false = box30251_5_gram78_left := by decide +kernel

private def box30251_5_gram78_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_5_gram78_run0 0 0 3 5 (-57701962291418) true).map Grid.toRows)
private def box30251_5_gram78_right : Option (Grid 12) := box30251_5_gram78_rightRows.map Grid.ofRows
private theorem box30251_5_gram78_right_eq : splitChild? row30251Orientation.signs box30251_5_gram78_run0 0 0 3 5 (-57701962291418) true = box30251_5_gram78_right := by decide +kernel

private def box30251_5_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_5_gram78_left.bind (run row30251Orientation.signs 23 0x87a0a870a860873080a680a5a083a673807370638753a652a051768087306520a18680a575a3a853875361536053))).map Grid.toRows)
private def box30251_5_gram79_run0 : Option (Grid 12) := box30251_5_gram79_run0Rows.map Grid.ofRows
private theorem box30251_5_gram79_run0_eq : (box30251_5_gram78_left.bind (run row30251Orientation.signs 23 0x87a0a870a860873080a680a5a083a673807370638753a652a051768087306520a18680a575a3a853875361536053)) = box30251_5_gram79_run0 := by decide +kernel

private theorem box30251_5_gram79_run : box30251_5_gram78_left.bind (run row30251Orientation.signs 23 0x87a0a870a860873080a680a5a083a673807370638753a652a051768087306520a18680a575a3a853875361536053) = box30251_5_gram79_run0 :=
  box30251_5_gram79_run0_eq

def box30251_5_gram79 : Tree 12 := .close 23 0x87a0a870a860873080a680a5a083a673807370638753a652a051768087306520a18680a575a3a853875361536053
private theorem box30251_5_gram79_checked : box30251_5_gram79.checkToFrom row30251Orientation.signs (fun _ => false) box30251_5_gram78_left = true :=
  Tree.checkToFrom_close_eq box30251_5_gram79_run (by decide +kernel)

private def box30251_5_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_5_gram78_right.bind (run row30251Orientation.signs 5 0xa6737680a083a8538053))).map Grid.toRows)
private def box30251_5_gram80_run0 : Option (Grid 12) := box30251_5_gram80_run0Rows.map Grid.ofRows
private theorem box30251_5_gram80_run0_eq : (box30251_5_gram78_right.bind (run row30251Orientation.signs 5 0xa6737680a083a8538053)) = box30251_5_gram80_run0 := by decide +kernel

private theorem box30251_5_gram80_run : box30251_5_gram78_right.bind (run row30251Orientation.signs 5 0xa6737680a083a8538053) = box30251_5_gram80_run0 :=
  box30251_5_gram80_run0_eq

private def box30251_5_gram80_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_5_gram80_run0 0 0 0 5 (135871644451701) false).map Grid.toRows)
private def box30251_5_gram80_left : Option (Grid 12) := box30251_5_gram80_leftRows.map Grid.ofRows
private theorem box30251_5_gram80_left_eq : splitChild? row30251Orientation.signs box30251_5_gram80_run0 0 0 0 5 (135871644451701) false = box30251_5_gram80_left := by decide +kernel

private def box30251_5_gram80_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_5_gram80_run0 0 0 0 5 (135871644451701) true).map Grid.toRows)
private def box30251_5_gram80_right : Option (Grid 12) := box30251_5_gram80_rightRows.map Grid.ofRows
private theorem box30251_5_gram80_right_eq : splitChild? row30251Orientation.signs box30251_5_gram80_run0 0 0 0 5 (135871644451701) true = box30251_5_gram80_right := by decide +kernel

private def box30251_5_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_5_gram80_left.bind (run row30251Orientation.signs 9 0x603232a0a0626032321031a5a182a0512150))).map Grid.toRows)
private def box30251_5_gram81_run0 : Option (Grid 12) := box30251_5_gram81_run0Rows.map Grid.ofRows
private theorem box30251_5_gram81_run0_eq : (box30251_5_gram80_left.bind (run row30251Orientation.signs 9 0x603232a0a0626032321031a5a182a0512150)) = box30251_5_gram81_run0 := by decide +kernel

private theorem box30251_5_gram81_run : box30251_5_gram80_left.bind (run row30251Orientation.signs 9 0x603232a0a0626032321031a5a182a0512150) = box30251_5_gram81_run0 :=
  box30251_5_gram81_run0_eq

def box30251_5_gram81 : Tree 12 := .close 9 0x603232a0a0626032321031a5a182a0512150
private theorem box30251_5_gram81_checked : box30251_5_gram81.checkToFrom row30251Orientation.signs (fun _ => false) box30251_5_gram80_left = true :=
  Tree.checkToFrom_close_eq box30251_5_gram81_run (by decide +kernel)

private def box30251_5_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_5_gram80_right.bind (run row30251Orientation.signs 8 0x8051813031a5806360a2a18260522150))).map Grid.toRows)
private def box30251_5_gram82_run0 : Option (Grid 12) := box30251_5_gram82_run0Rows.map Grid.ofRows
private theorem box30251_5_gram82_run0_eq : (box30251_5_gram80_right.bind (run row30251Orientation.signs 8 0x8051813031a5806360a2a18260522150)) = box30251_5_gram82_run0 := by decide +kernel

private theorem box30251_5_gram82_run : box30251_5_gram80_right.bind (run row30251Orientation.signs 8 0x8051813031a5806360a2a18260522150) = box30251_5_gram82_run0 :=
  box30251_5_gram82_run0_eq

def box30251_5_gram82 : Tree 12 := .close 8 0x8051813031a5806360a2a18260522150
private theorem box30251_5_gram82_checked : box30251_5_gram82.checkToFrom row30251Orientation.signs (fun _ => false) box30251_5_gram80_right = true :=
  Tree.checkToFrom_close_eq box30251_5_gram82_run (by decide +kernel)

def box30251_5_gram80 : Tree 12 := .split 5 0xa6737680a083a8538053 0 5 (135871644451701) box30251_5_gram81 box30251_5_gram82
private theorem box30251_5_gram80_checked : box30251_5_gram80.checkToFrom row30251Orientation.signs (fun _ => false) box30251_5_gram78_right = true :=
  Tree.checkToFrom_split_eq box30251_5_gram80_run box30251_5_gram80_left_eq box30251_5_gram80_right_eq box30251_5_gram81_checked box30251_5_gram82_checked

def box30251_5_gram78 : Tree 12 := .split 2 0x75a3a673 3 5 (-57701962291418) box30251_5_gram79 box30251_5_gram80
private theorem box30251_5_gram78_checked : box30251_5_gram78.checkToFrom row30251Orientation.signs (fun _ => false) box30251_5_gram77_left = true :=
  Tree.checkToFrom_split_eq box30251_5_gram78_run box30251_5_gram78_left_eq box30251_5_gram78_right_eq box30251_5_gram79_checked box30251_5_gram80_checked

private def box30251_5_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_5_gram77_right.bind (run row30251Orientation.signs 11 0xa032a05132605062a132603232a0a051a12032a5a073))).map Grid.toRows)
private def box30251_5_gram83_run0 : Option (Grid 12) := box30251_5_gram83_run0Rows.map Grid.ofRows
private theorem box30251_5_gram83_run0_eq : (box30251_5_gram77_right.bind (run row30251Orientation.signs 11 0xa032a05132605062a132603232a0a051a12032a5a073)) = box30251_5_gram83_run0 := by decide +kernel

private theorem box30251_5_gram83_run : box30251_5_gram77_right.bind (run row30251Orientation.signs 11 0xa032a05132605062a132603232a0a051a12032a5a073) = box30251_5_gram83_run0 :=
  box30251_5_gram83_run0_eq

def box30251_5_gram83 : Tree 12 := .close 11 0xa032a05132605062a132603232a0a051a12032a5a073
private theorem box30251_5_gram83_checked : box30251_5_gram83.checkToFrom row30251Orientation.signs (fun _ => false) box30251_5_gram77_right = true :=
  Tree.checkToFrom_close_eq box30251_5_gram83_run (by decide +kernel)

def box30251_5_gram77 : Tree 12 := .split 4 0xa0516120a1822150 3 10 (-65738790323292) box30251_5_gram78 box30251_5_gram83
private theorem box30251_5_gram77_checked : box30251_5_gram77.checkToFrom row30251Orientation.signs (fun _ => false) box30251_5_gram76_left = true :=
  Tree.checkToFrom_split_eq box30251_5_gram77_run box30251_5_gram77_left_eq box30251_5_gram77_right_eq box30251_5_gram78_checked box30251_5_gram83_checked

private def box30251_5_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_5_gram76_right.bind (run row30251Orientation.signs 3 0x108580636052))).map Grid.toRows)
private def box30251_5_gram84_run0 : Option (Grid 12) := box30251_5_gram84_run0Rows.map Grid.ofRows
private theorem box30251_5_gram84_run0_eq : (box30251_5_gram76_right.bind (run row30251Orientation.signs 3 0x108580636052)) = box30251_5_gram84_run0 := by decide +kernel

private theorem box30251_5_gram84_run : box30251_5_gram76_right.bind (run row30251Orientation.signs 3 0x108580636052) = box30251_5_gram84_run0 :=
  box30251_5_gram84_run0_eq

def box30251_5_gram84 : Tree 12 := .close 3 0x108580636052
private theorem box30251_5_gram84_checked : box30251_5_gram84.checkToFrom row30251Orientation.signs (fun _ => false) box30251_5_gram76_right = true :=
  Tree.checkToFrom_close_eq box30251_5_gram84_run (by decide +kernel)

def box30251_5_gram76 : Tree 12 := .split 1 0x6053 0 5 (159249262494504) box30251_5_gram77 box30251_5_gram84
private theorem box30251_5_gram76_checked : box30251_5_gram76.checkToFrom row30251Orientation.signs (fun _ => false) box30251_5_gram74_right = true :=
  Tree.checkToFrom_split_eq box30251_5_gram76_run box30251_5_gram76_left_eq box30251_5_gram76_right_eq box30251_5_gram77_checked box30251_5_gram84_checked

def box30251_5_gram74 : Tree 12 := .split 0 0x0 3 5 (-96420370345150) box30251_5_gram75 box30251_5_gram76
private theorem box30251_5_gram74_checked : box30251_5_gram74.checkToFrom row30251Orientation.signs (fun _ => false) box30251_5_gram62_right = true :=
  Tree.checkToFrom_split_eq box30251_5_gram74_run box30251_5_gram74_left_eq box30251_5_gram74_right_eq box30251_5_gram75_checked box30251_5_gram76_checked

def box30251_5_gram62 : Tree 12 := .split 2 0x60528051 3 10 (-112494026408898) box30251_5_gram63 box30251_5_gram74
theorem box30251_5_gram62_checked : box30251_5_gram62.checkToFrom row30251Orientation.signs (fun _ => false) box30251_5_gram0_right = true :=
  Tree.checkToFrom_split_eq box30251_5_gram62_run box30251_5_gram62_left_eq box30251_5_gram62_right_eq box30251_5_gram63_checked box30251_5_gram74_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
