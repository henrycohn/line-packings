module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30251Box04.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30251Box04.Bounds

/-! # Gram checks for row 30251 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30251_4_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_4_gram0_right.bind (run row30251Orientation.signs 4 0x7130318060528051))).map Grid.toRows)
private def box30251_4_gram60_run0 : Option (Grid 12) := box30251_4_gram60_run0Rows.map Grid.ofRows
private theorem box30251_4_gram60_run0_eq : (box30251_4_gram0_right.bind (run row30251Orientation.signs 4 0x7130318060528051)) = box30251_4_gram60_run0 := by decide +kernel

private theorem box30251_4_gram60_run : box30251_4_gram0_right.bind (run row30251Orientation.signs 4 0x7130318060528051) = box30251_4_gram60_run0 :=
  box30251_4_gram60_run0_eq

private def box30251_4_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_4_gram60_run0 0 0 3 10 (-111770001300544) false).map Grid.toRows)
private def box30251_4_gram60_left : Option (Grid 12) := box30251_4_gram60_leftRows.map Grid.ofRows
private theorem box30251_4_gram60_left_eq : splitChild? row30251Orientation.signs box30251_4_gram60_run0 0 0 3 10 (-111770001300544) false = box30251_4_gram60_left := by decide +kernel

private def box30251_4_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_4_gram60_run0 0 0 3 10 (-111770001300544) true).map Grid.toRows)
private def box30251_4_gram60_right : Option (Grid 12) := box30251_4_gram60_rightRows.map Grid.ofRows
private theorem box30251_4_gram60_right_eq : splitChild? row30251Orientation.signs box30251_4_gram60_run0 0 0 3 10 (-111770001300544) true = box30251_4_gram60_right := by decide +kernel

private theorem box30251_4_gram61_run : box30251_4_gram60_left.bind (run row30251Orientation.signs 0 0x0) = box30251_4_gram60_left :=
  run_from_zero row30251Orientation.signs 0 box30251_4_gram60_left

private def box30251_4_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_4_gram60_left 0 0 3 5 (-96677721043421) false).map Grid.toRows)
private def box30251_4_gram61_left : Option (Grid 12) := box30251_4_gram61_leftRows.map Grid.ofRows
private theorem box30251_4_gram61_left_eq : splitChild? row30251Orientation.signs box30251_4_gram60_left 0 0 3 5 (-96677721043421) false = box30251_4_gram61_left := by decide +kernel

private def box30251_4_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_4_gram60_left 0 0 3 5 (-96677721043421) true).map Grid.toRows)
private def box30251_4_gram61_right : Option (Grid 12) := box30251_4_gram61_rightRows.map Grid.ofRows
private theorem box30251_4_gram61_right_eq : splitChild? row30251Orientation.signs box30251_4_gram60_left 0 0 3 5 (-96677721043421) true = box30251_4_gram61_right := by decide +kernel

private def box30251_4_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_4_gram61_left.bind (run row30251Orientation.signs 1 0x5130))).map Grid.toRows)
private def box30251_4_gram62_run0 : Option (Grid 12) := box30251_4_gram62_run0Rows.map Grid.ofRows
private theorem box30251_4_gram62_run0_eq : (box30251_4_gram61_left.bind (run row30251Orientation.signs 1 0x5130)) = box30251_4_gram62_run0 := by decide +kernel

private theorem box30251_4_gram62_run : box30251_4_gram61_left.bind (run row30251Orientation.signs 1 0x5130) = box30251_4_gram62_run0 :=
  box30251_4_gram62_run0_eq

def box30251_4_gram62 : Tree 12 := .close 1 0x5130
private theorem box30251_4_gram62_checked : box30251_4_gram62.checkToFrom row30251Orientation.signs (fun _ => false) box30251_4_gram61_left = true :=
  Tree.checkToFrom_close_eq box30251_4_gram62_run (by decide +kernel)

private def box30251_4_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_4_gram61_right.bind (run row30251Orientation.signs 1 0x6053))).map Grid.toRows)
private def box30251_4_gram63_run0 : Option (Grid 12) := box30251_4_gram63_run0Rows.map Grid.ofRows
private theorem box30251_4_gram63_run0_eq : (box30251_4_gram61_right.bind (run row30251Orientation.signs 1 0x6053)) = box30251_4_gram63_run0 := by decide +kernel

private theorem box30251_4_gram63_run : box30251_4_gram61_right.bind (run row30251Orientation.signs 1 0x6053) = box30251_4_gram63_run0 :=
  box30251_4_gram63_run0_eq

private def box30251_4_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_4_gram63_run0 0 0 0 5 (158702531986860) false).map Grid.toRows)
private def box30251_4_gram63_left : Option (Grid 12) := box30251_4_gram63_leftRows.map Grid.ofRows
private theorem box30251_4_gram63_left_eq : splitChild? row30251Orientation.signs box30251_4_gram63_run0 0 0 0 5 (158702531986860) false = box30251_4_gram63_left := by decide +kernel

private def box30251_4_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_4_gram63_run0 0 0 0 5 (158702531986860) true).map Grid.toRows)
private def box30251_4_gram63_right : Option (Grid 12) := box30251_4_gram63_rightRows.map Grid.ofRows
private theorem box30251_4_gram63_right_eq : splitChild? row30251Orientation.signs box30251_4_gram63_run0 0 0 0 5 (158702531986860) true = box30251_4_gram63_right := by decide +kernel

private def box30251_4_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_4_gram63_left.bind (run row30251Orientation.signs 3 0xa051a1822150))).map Grid.toRows)
private def box30251_4_gram64_run0 : Option (Grid 12) := box30251_4_gram64_run0Rows.map Grid.ofRows
private theorem box30251_4_gram64_run0_eq : (box30251_4_gram63_left.bind (run row30251Orientation.signs 3 0xa051a1822150)) = box30251_4_gram64_run0 := by decide +kernel

private theorem box30251_4_gram64_run : box30251_4_gram63_left.bind (run row30251Orientation.signs 3 0xa051a1822150) = box30251_4_gram64_run0 :=
  box30251_4_gram64_run0_eq

private def box30251_4_gram64_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_4_gram64_run0 0 0 3 10 (-158702531986861) false).map Grid.toRows)
private def box30251_4_gram64_left : Option (Grid 12) := box30251_4_gram64_leftRows.map Grid.ofRows
private theorem box30251_4_gram64_left_eq : splitChild? row30251Orientation.signs box30251_4_gram64_run0 0 0 3 10 (-158702531986861) false = box30251_4_gram64_left := by decide +kernel

private def box30251_4_gram64_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_4_gram64_run0 0 0 3 10 (-158702531986861) true).map Grid.toRows)
private def box30251_4_gram64_right : Option (Grid 12) := box30251_4_gram64_rightRows.map Grid.ofRows
private theorem box30251_4_gram64_right_eq : splitChild? row30251Orientation.signs box30251_4_gram64_run0 0 0 3 10 (-158702531986861) true = box30251_4_gram64_right := by decide +kernel

private def box30251_4_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_4_gram64_left.bind (run row30251Orientation.signs 2 0x87a3a853))).map Grid.toRows)
private def box30251_4_gram65_run0 : Option (Grid 12) := box30251_4_gram65_run0Rows.map Grid.ofRows
private theorem box30251_4_gram65_run0_eq : (box30251_4_gram64_left.bind (run row30251Orientation.signs 2 0x87a3a853)) = box30251_4_gram65_run0 := by decide +kernel

private theorem box30251_4_gram65_run : box30251_4_gram64_left.bind (run row30251Orientation.signs 2 0x87a3a853) = box30251_4_gram65_run0 :=
  box30251_4_gram65_run0_eq

private def box30251_4_gram65_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_4_gram65_run0 0 0 3 5 (-57291330485666) false).map Grid.toRows)
private def box30251_4_gram65_left : Option (Grid 12) := box30251_4_gram65_leftRows.map Grid.ofRows
private theorem box30251_4_gram65_left_eq : splitChild? row30251Orientation.signs box30251_4_gram65_run0 0 0 3 5 (-57291330485666) false = box30251_4_gram65_left := by decide +kernel

private def box30251_4_gram65_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_4_gram65_run0 0 0 3 5 (-57291330485666) true).map Grid.toRows)
private def box30251_4_gram65_right : Option (Grid 12) := box30251_4_gram65_rightRows.map Grid.ofRows
private theorem box30251_4_gram65_right_eq : splitChild? row30251Orientation.signs box30251_4_gram65_run0 0 0 3 5 (-57291330485666) true = box30251_4_gram65_right := by decide +kernel

private def box30251_4_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_4_gram65_left.bind (run row30251Orientation.signs 2 0x53a77530))).map Grid.toRows)
private def box30251_4_gram66_run0 : Option (Grid 12) := box30251_4_gram66_run0Rows.map Grid.ofRows
private theorem box30251_4_gram66_run0_eq : (box30251_4_gram65_left.bind (run row30251Orientation.signs 2 0x53a77530)) = box30251_4_gram66_run0 := by decide +kernel

private theorem box30251_4_gram66_run : box30251_4_gram65_left.bind (run row30251Orientation.signs 2 0x53a77530) = box30251_4_gram66_run0 :=
  box30251_4_gram66_run0_eq

def box30251_4_gram66 : Tree 12 := .close 2 0x53a77530
private theorem box30251_4_gram66_checked : box30251_4_gram66.checkToFrom row30251Orientation.signs (fun _ => false) box30251_4_gram65_left = true :=
  Tree.checkToFrom_close_eq box30251_4_gram66_run (by decide +kernel)

private def box30251_4_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_4_gram65_right.bind (run row30251Orientation.signs 14 0x815080a6a086a0838063a06260526087a67365738753768075838053))).map Grid.toRows)
private def box30251_4_gram67_run0 : Option (Grid 12) := box30251_4_gram67_run0Rows.map Grid.ofRows
private theorem box30251_4_gram67_run0_eq : (box30251_4_gram65_right.bind (run row30251Orientation.signs 14 0x815080a6a086a0838063a06260526087a67365738753768075838053)) = box30251_4_gram67_run0 := by decide +kernel

private theorem box30251_4_gram67_run : box30251_4_gram65_right.bind (run row30251Orientation.signs 14 0x815080a6a086a0838063a06260526087a67365738753768075838053) = box30251_4_gram67_run0 :=
  box30251_4_gram67_run0_eq

def box30251_4_gram67 : Tree 12 := .close 14 0x815080a6a086a0838063a06260526087a67365738753768075838053
private theorem box30251_4_gram67_checked : box30251_4_gram67.checkToFrom row30251Orientation.signs (fun _ => false) box30251_4_gram65_right = true :=
  Tree.checkToFrom_close_eq box30251_4_gram67_run (by decide +kernel)

def box30251_4_gram65 : Tree 12 := .split 2 0x87a3a853 3 5 (-57291330485666) box30251_4_gram66 box30251_4_gram67
private theorem box30251_4_gram65_checked : box30251_4_gram65.checkToFrom row30251Orientation.signs (fun _ => false) box30251_4_gram64_left = true :=
  Tree.checkToFrom_split_eq box30251_4_gram65_run box30251_4_gram65_left_eq box30251_4_gram65_right_eq box30251_4_gram66_checked box30251_4_gram67_checked

private def box30251_4_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_4_gram64_right.bind (run row30251Orientation.signs 4 0xa673768087a375a3))).map Grid.toRows)
private def box30251_4_gram68_run0 : Option (Grid 12) := box30251_4_gram68_run0Rows.map Grid.ofRows
private theorem box30251_4_gram68_run0_eq : (box30251_4_gram64_right.bind (run row30251Orientation.signs 4 0xa673768087a375a3)) = box30251_4_gram68_run0 := by decide +kernel

private theorem box30251_4_gram68_run : box30251_4_gram64_right.bind (run row30251Orientation.signs 4 0xa673768087a375a3) = box30251_4_gram68_run0 :=
  box30251_4_gram68_run0_eq

private def box30251_4_gram68_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_4_gram68_run0 0 0 3 5 (-57291330485666) false).map Grid.toRows)
private def box30251_4_gram68_left : Option (Grid 12) := box30251_4_gram68_leftRows.map Grid.ofRows
private theorem box30251_4_gram68_left_eq : splitChild? row30251Orientation.signs box30251_4_gram68_run0 0 0 3 5 (-57291330485666) false = box30251_4_gram68_left := by decide +kernel

private def box30251_4_gram68_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_4_gram68_run0 0 0 3 5 (-57291330485666) true).map Grid.toRows)
private def box30251_4_gram68_right : Option (Grid 12) := box30251_4_gram68_rightRows.map Grid.ofRows
private theorem box30251_4_gram68_right_eq : splitChild? row30251Orientation.signs box30251_4_gram68_run0 0 0 3 5 (-57291330485666) true = box30251_4_gram68_right := by decide +kernel

private def box30251_4_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_4_gram68_left.bind (run row30251Orientation.signs 20 0x80a780a3a0837083807370638753a06276818730612071a575a38073a85387536153805360537530))).map Grid.toRows)
private def box30251_4_gram69_run0 : Option (Grid 12) := box30251_4_gram69_run0Rows.map Grid.ofRows
private theorem box30251_4_gram69_run0_eq : (box30251_4_gram68_left.bind (run row30251Orientation.signs 20 0x80a780a3a0837083807370638753a06276818730612071a575a38073a85387536153805360537530)) = box30251_4_gram69_run0 := by decide +kernel

private theorem box30251_4_gram69_run : box30251_4_gram68_left.bind (run row30251Orientation.signs 20 0x80a780a3a0837083807370638753a06276818730612071a575a38073a85387536153805360537530) = box30251_4_gram69_run0 :=
  box30251_4_gram69_run0_eq

def box30251_4_gram69 : Tree 12 := .close 20 0x80a780a3a0837083807370638753a06276818730612071a575a38073a85387536153805360537530
private theorem box30251_4_gram69_checked : box30251_4_gram69.checkToFrom row30251Orientation.signs (fun _ => false) box30251_4_gram68_left = true :=
  Tree.checkToFrom_close_eq box30251_4_gram69_run (by decide +kernel)

private def box30251_4_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_4_gram68_right.bind (run row30251Orientation.signs 16 0xa062a052a260a630a083a0638063506360536052a6736573768075a3a8538053))).map Grid.toRows)
private def box30251_4_gram70_run0 : Option (Grid 12) := box30251_4_gram70_run0Rows.map Grid.ofRows
private theorem box30251_4_gram70_run0_eq : (box30251_4_gram68_right.bind (run row30251Orientation.signs 16 0xa062a052a260a630a083a0638063506360536052a6736573768075a3a8538053)) = box30251_4_gram70_run0 := by decide +kernel

private theorem box30251_4_gram70_run : box30251_4_gram68_right.bind (run row30251Orientation.signs 16 0xa062a052a260a630a083a0638063506360536052a6736573768075a3a8538053) = box30251_4_gram70_run0 :=
  box30251_4_gram70_run0_eq

def box30251_4_gram70 : Tree 12 := .close 16 0xa062a052a260a630a083a0638063506360536052a6736573768075a3a8538053
private theorem box30251_4_gram70_checked : box30251_4_gram70.checkToFrom row30251Orientation.signs (fun _ => false) box30251_4_gram68_right = true :=
  Tree.checkToFrom_close_eq box30251_4_gram70_run (by decide +kernel)

def box30251_4_gram68 : Tree 12 := .split 4 0xa673768087a375a3 3 5 (-57291330485666) box30251_4_gram69 box30251_4_gram70
private theorem box30251_4_gram68_checked : box30251_4_gram68.checkToFrom row30251Orientation.signs (fun _ => false) box30251_4_gram64_right = true :=
  Tree.checkToFrom_split_eq box30251_4_gram68_run box30251_4_gram68_left_eq box30251_4_gram68_right_eq box30251_4_gram69_checked box30251_4_gram70_checked

def box30251_4_gram64 : Tree 12 := .split 3 0xa051a1822150 3 10 (-158702531986861) box30251_4_gram65 box30251_4_gram68
private theorem box30251_4_gram64_checked : box30251_4_gram64.checkToFrom row30251Orientation.signs (fun _ => false) box30251_4_gram63_left = true :=
  Tree.checkToFrom_split_eq box30251_4_gram64_run box30251_4_gram64_left_eq box30251_4_gram64_right_eq box30251_4_gram65_checked box30251_4_gram68_checked

private def box30251_4_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_4_gram63_right.bind (run row30251Orientation.signs 3 0x108580636052))).map Grid.toRows)
private def box30251_4_gram71_run0 : Option (Grid 12) := box30251_4_gram71_run0Rows.map Grid.ofRows
private theorem box30251_4_gram71_run0_eq : (box30251_4_gram63_right.bind (run row30251Orientation.signs 3 0x108580636052)) = box30251_4_gram71_run0 := by decide +kernel

private theorem box30251_4_gram71_run : box30251_4_gram63_right.bind (run row30251Orientation.signs 3 0x108580636052) = box30251_4_gram71_run0 :=
  box30251_4_gram71_run0_eq

def box30251_4_gram71 : Tree 12 := .close 3 0x108580636052
private theorem box30251_4_gram71_checked : box30251_4_gram71.checkToFrom row30251Orientation.signs (fun _ => false) box30251_4_gram63_right = true :=
  Tree.checkToFrom_close_eq box30251_4_gram71_run (by decide +kernel)

def box30251_4_gram63 : Tree 12 := .split 1 0x6053 0 5 (158702531986860) box30251_4_gram64 box30251_4_gram71
private theorem box30251_4_gram63_checked : box30251_4_gram63.checkToFrom row30251Orientation.signs (fun _ => false) box30251_4_gram61_right = true :=
  Tree.checkToFrom_split_eq box30251_4_gram63_run box30251_4_gram63_left_eq box30251_4_gram63_right_eq box30251_4_gram64_checked box30251_4_gram71_checked

def box30251_4_gram61 : Tree 12 := .split 0 0x0 3 5 (-96677721043421) box30251_4_gram62 box30251_4_gram63
private theorem box30251_4_gram61_checked : box30251_4_gram61.checkToFrom row30251Orientation.signs (fun _ => false) box30251_4_gram60_left = true :=
  Tree.checkToFrom_split_eq box30251_4_gram61_run box30251_4_gram61_left_eq box30251_4_gram61_right_eq box30251_4_gram62_checked box30251_4_gram63_checked

private theorem box30251_4_gram72_run : box30251_4_gram60_right.bind (run row30251Orientation.signs 0 0x0) = box30251_4_gram60_right :=
  run_from_zero row30251Orientation.signs 0 box30251_4_gram60_right

private def box30251_4_gram72_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_4_gram60_right 0 0 3 5 (-96677721043421) false).map Grid.toRows)
private def box30251_4_gram72_left : Option (Grid 12) := box30251_4_gram72_leftRows.map Grid.ofRows
private theorem box30251_4_gram72_left_eq : splitChild? row30251Orientation.signs box30251_4_gram60_right 0 0 3 5 (-96677721043421) false = box30251_4_gram72_left := by decide +kernel

private def box30251_4_gram72_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_4_gram60_right 0 0 3 5 (-96677721043421) true).map Grid.toRows)
private def box30251_4_gram72_right : Option (Grid 12) := box30251_4_gram72_rightRows.map Grid.ofRows
private theorem box30251_4_gram72_right_eq : splitChild? row30251Orientation.signs box30251_4_gram60_right 0 0 3 5 (-96677721043421) true = box30251_4_gram72_right := by decide +kernel

private def box30251_4_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_4_gram72_left.bind (run row30251Orientation.signs 1 0x5130))).map Grid.toRows)
private def box30251_4_gram73_run0 : Option (Grid 12) := box30251_4_gram73_run0Rows.map Grid.ofRows
private theorem box30251_4_gram73_run0_eq : (box30251_4_gram72_left.bind (run row30251Orientation.signs 1 0x5130)) = box30251_4_gram73_run0 := by decide +kernel

private theorem box30251_4_gram73_run : box30251_4_gram72_left.bind (run row30251Orientation.signs 1 0x5130) = box30251_4_gram73_run0 :=
  box30251_4_gram73_run0_eq

def box30251_4_gram73 : Tree 12 := .close 1 0x5130
private theorem box30251_4_gram73_checked : box30251_4_gram73.checkToFrom row30251Orientation.signs (fun _ => false) box30251_4_gram72_left = true :=
  Tree.checkToFrom_close_eq box30251_4_gram73_run (by decide +kernel)

private theorem box30251_4_gram74_run : box30251_4_gram72_right.bind (run row30251Orientation.signs 0 0x0) = box30251_4_gram72_right :=
  run_from_zero row30251Orientation.signs 0 box30251_4_gram72_right

private def box30251_4_gram74_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_4_gram72_right 0 0 0 5 (158702531986860) false).map Grid.toRows)
private def box30251_4_gram74_left : Option (Grid 12) := box30251_4_gram74_leftRows.map Grid.ofRows
private theorem box30251_4_gram74_left_eq : splitChild? row30251Orientation.signs box30251_4_gram72_right 0 0 0 5 (158702531986860) false = box30251_4_gram74_left := by decide +kernel

private def box30251_4_gram74_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_4_gram72_right 0 0 0 5 (158702531986860) true).map Grid.toRows)
private def box30251_4_gram74_right : Option (Grid 12) := box30251_4_gram74_rightRows.map Grid.ofRows
private theorem box30251_4_gram74_right_eq : splitChild? row30251Orientation.signs box30251_4_gram72_right 0 0 0 5 (158702531986860) true = box30251_4_gram74_right := by decide +kernel

private def box30251_4_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_4_gram74_left.bind (run row30251Orientation.signs 4 0xa051a18261522150))).map Grid.toRows)
private def box30251_4_gram75_run0 : Option (Grid 12) := box30251_4_gram75_run0Rows.map Grid.ofRows
private theorem box30251_4_gram75_run0_eq : (box30251_4_gram74_left.bind (run row30251Orientation.signs 4 0xa051a18261522150)) = box30251_4_gram75_run0 := by decide +kernel

private theorem box30251_4_gram75_run : box30251_4_gram74_left.bind (run row30251Orientation.signs 4 0xa051a18261522150) = box30251_4_gram75_run0 :=
  box30251_4_gram75_run0_eq

private def box30251_4_gram75_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_4_gram75_run0 0 0 3 10 (-64837470614227) false).map Grid.toRows)
private def box30251_4_gram75_left : Option (Grid 12) := box30251_4_gram75_leftRows.map Grid.ofRows
private theorem box30251_4_gram75_left_eq : splitChild? row30251Orientation.signs box30251_4_gram75_run0 0 0 3 10 (-64837470614227) false = box30251_4_gram75_left := by decide +kernel

private def box30251_4_gram75_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_4_gram75_run0 0 0 3 10 (-64837470614227) true).map Grid.toRows)
private def box30251_4_gram75_right : Option (Grid 12) := box30251_4_gram75_rightRows.map Grid.ofRows
private theorem box30251_4_gram75_right_eq : splitChild? row30251Orientation.signs box30251_4_gram75_run0 0 0 3 10 (-64837470614227) true = box30251_4_gram75_right := by decide +kernel

private def box30251_4_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_4_gram75_left.bind (run row30251Orientation.signs 2 0x75a3a673))).map Grid.toRows)
private def box30251_4_gram76_run0 : Option (Grid 12) := box30251_4_gram76_run0Rows.map Grid.ofRows
private theorem box30251_4_gram76_run0_eq : (box30251_4_gram75_left.bind (run row30251Orientation.signs 2 0x75a3a673)) = box30251_4_gram76_run0 := by decide +kernel

private theorem box30251_4_gram76_run : box30251_4_gram75_left.bind (run row30251Orientation.signs 2 0x75a3a673) = box30251_4_gram76_run0 :=
  box30251_4_gram76_run0_eq

private def box30251_4_gram76_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_4_gram76_run0 0 0 3 5 (-57291330485666) false).map Grid.toRows)
private def box30251_4_gram76_left : Option (Grid 12) := box30251_4_gram76_leftRows.map Grid.ofRows
private theorem box30251_4_gram76_left_eq : splitChild? row30251Orientation.signs box30251_4_gram76_run0 0 0 3 5 (-57291330485666) false = box30251_4_gram76_left := by decide +kernel

private def box30251_4_gram76_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_4_gram76_run0 0 0 3 5 (-57291330485666) true).map Grid.toRows)
private def box30251_4_gram76_right : Option (Grid 12) := box30251_4_gram76_rightRows.map Grid.ofRows
private theorem box30251_4_gram76_right_eq : splitChild? row30251Orientation.signs box30251_4_gram76_run0 0 0 3 5 (-57291330485666) true = box30251_4_gram76_right := by decide +kernel

private def box30251_4_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_4_gram76_left.bind (run row30251Orientation.signs 23 0x87a0a870a860873080a680a5a083a673807370638753a652a05176806520a18680a575a3a85387536153a0536053))).map Grid.toRows)
private def box30251_4_gram77_run0 : Option (Grid 12) := box30251_4_gram77_run0Rows.map Grid.ofRows
private theorem box30251_4_gram77_run0_eq : (box30251_4_gram76_left.bind (run row30251Orientation.signs 23 0x87a0a870a860873080a680a5a083a673807370638753a652a05176806520a18680a575a3a85387536153a0536053)) = box30251_4_gram77_run0 := by decide +kernel

private theorem box30251_4_gram77_run : box30251_4_gram76_left.bind (run row30251Orientation.signs 23 0x87a0a870a860873080a680a5a083a673807370638753a652a05176806520a18680a575a3a85387536153a0536053) = box30251_4_gram77_run0 :=
  box30251_4_gram77_run0_eq

def box30251_4_gram77 : Tree 12 := .close 23 0x87a0a870a860873080a680a5a083a673807370638753a652a05176806520a18680a575a3a85387536153a0536053
private theorem box30251_4_gram77_checked : box30251_4_gram77.checkToFrom row30251Orientation.signs (fun _ => false) box30251_4_gram76_left = true :=
  Tree.checkToFrom_close_eq box30251_4_gram77_run (by decide +kernel)

private def box30251_4_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_4_gram76_right.bind (run row30251Orientation.signs 5 0xa6737680a083a8538053))).map Grid.toRows)
private def box30251_4_gram78_run0 : Option (Grid 12) := box30251_4_gram78_run0Rows.map Grid.ofRows
private theorem box30251_4_gram78_run0_eq : (box30251_4_gram76_right.bind (run row30251Orientation.signs 5 0xa6737680a083a8538053)) = box30251_4_gram78_run0 := by decide +kernel

private theorem box30251_4_gram78_run : box30251_4_gram76_right.bind (run row30251Orientation.signs 5 0xa6737680a083a8538053) = box30251_4_gram78_run0 :=
  box30251_4_gram78_run0_eq

private def box30251_4_gram78_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_4_gram78_run0 0 0 0 5 (135236266643701) false).map Grid.toRows)
private def box30251_4_gram78_left : Option (Grid 12) := box30251_4_gram78_leftRows.map Grid.ofRows
private theorem box30251_4_gram78_left_eq : splitChild? row30251Orientation.signs box30251_4_gram78_run0 0 0 0 5 (135236266643701) false = box30251_4_gram78_left := by decide +kernel

private def box30251_4_gram78_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_4_gram78_run0 0 0 0 5 (135236266643701) true).map Grid.toRows)
private def box30251_4_gram78_right : Option (Grid 12) := box30251_4_gram78_rightRows.map Grid.ofRows
private theorem box30251_4_gram78_right_eq : splitChild? row30251Orientation.signs box30251_4_gram78_run0 0 0 0 5 (135236266643701) true = box30251_4_gram78_right := by decide +kernel

private def box30251_4_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_4_gram78_left.bind (run row30251Orientation.signs 9 0x603232a0a0626032321031a5a182a0512150))).map Grid.toRows)
private def box30251_4_gram79_run0 : Option (Grid 12) := box30251_4_gram79_run0Rows.map Grid.ofRows
private theorem box30251_4_gram79_run0_eq : (box30251_4_gram78_left.bind (run row30251Orientation.signs 9 0x603232a0a0626032321031a5a182a0512150)) = box30251_4_gram79_run0 := by decide +kernel

private theorem box30251_4_gram79_run : box30251_4_gram78_left.bind (run row30251Orientation.signs 9 0x603232a0a0626032321031a5a182a0512150) = box30251_4_gram79_run0 :=
  box30251_4_gram79_run0_eq

def box30251_4_gram79 : Tree 12 := .close 9 0x603232a0a0626032321031a5a182a0512150
private theorem box30251_4_gram79_checked : box30251_4_gram79.checkToFrom row30251Orientation.signs (fun _ => false) box30251_4_gram78_left = true :=
  Tree.checkToFrom_close_eq box30251_4_gram79_run (by decide +kernel)

private def box30251_4_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_4_gram78_right.bind (run row30251Orientation.signs 8 0x8051813031a5806360a2a18260522150))).map Grid.toRows)
private def box30251_4_gram80_run0 : Option (Grid 12) := box30251_4_gram80_run0Rows.map Grid.ofRows
private theorem box30251_4_gram80_run0_eq : (box30251_4_gram78_right.bind (run row30251Orientation.signs 8 0x8051813031a5806360a2a18260522150)) = box30251_4_gram80_run0 := by decide +kernel

private theorem box30251_4_gram80_run : box30251_4_gram78_right.bind (run row30251Orientation.signs 8 0x8051813031a5806360a2a18260522150) = box30251_4_gram80_run0 :=
  box30251_4_gram80_run0_eq

def box30251_4_gram80 : Tree 12 := .close 8 0x8051813031a5806360a2a18260522150
private theorem box30251_4_gram80_checked : box30251_4_gram80.checkToFrom row30251Orientation.signs (fun _ => false) box30251_4_gram78_right = true :=
  Tree.checkToFrom_close_eq box30251_4_gram80_run (by decide +kernel)

def box30251_4_gram78 : Tree 12 := .split 5 0xa6737680a083a8538053 0 5 (135236266643701) box30251_4_gram79 box30251_4_gram80
private theorem box30251_4_gram78_checked : box30251_4_gram78.checkToFrom row30251Orientation.signs (fun _ => false) box30251_4_gram76_right = true :=
  Tree.checkToFrom_split_eq box30251_4_gram78_run box30251_4_gram78_left_eq box30251_4_gram78_right_eq box30251_4_gram79_checked box30251_4_gram80_checked

def box30251_4_gram76 : Tree 12 := .split 2 0x75a3a673 3 5 (-57291330485666) box30251_4_gram77 box30251_4_gram78
private theorem box30251_4_gram76_checked : box30251_4_gram76.checkToFrom row30251Orientation.signs (fun _ => false) box30251_4_gram75_left = true :=
  Tree.checkToFrom_split_eq box30251_4_gram76_run box30251_4_gram76_left_eq box30251_4_gram76_right_eq box30251_4_gram77_checked box30251_4_gram78_checked

private def box30251_4_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_4_gram75_right.bind (run row30251Orientation.signs 7 0x6320603232a0a051a12032a5a073))).map Grid.toRows)
private def box30251_4_gram81_run0 : Option (Grid 12) := box30251_4_gram81_run0Rows.map Grid.ofRows
private theorem box30251_4_gram81_run0_eq : (box30251_4_gram75_right.bind (run row30251Orientation.signs 7 0x6320603232a0a051a12032a5a073)) = box30251_4_gram81_run0 := by decide +kernel

private theorem box30251_4_gram81_run : box30251_4_gram75_right.bind (run row30251Orientation.signs 7 0x6320603232a0a051a12032a5a073) = box30251_4_gram81_run0 :=
  box30251_4_gram81_run0_eq

def box30251_4_gram81 : Tree 12 := .close 7 0x6320603232a0a051a12032a5a073
private theorem box30251_4_gram81_checked : box30251_4_gram81.checkToFrom row30251Orientation.signs (fun _ => false) box30251_4_gram75_right = true :=
  Tree.checkToFrom_close_eq box30251_4_gram81_run (by decide +kernel)

def box30251_4_gram75 : Tree 12 := .split 4 0xa051a18261522150 3 10 (-64837470614227) box30251_4_gram76 box30251_4_gram81
private theorem box30251_4_gram75_checked : box30251_4_gram75.checkToFrom row30251Orientation.signs (fun _ => false) box30251_4_gram74_left = true :=
  Tree.checkToFrom_split_eq box30251_4_gram75_run box30251_4_gram75_left_eq box30251_4_gram75_right_eq box30251_4_gram76_checked box30251_4_gram81_checked

private def box30251_4_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_4_gram74_right.bind (run row30251Orientation.signs 3 0x108580636052))).map Grid.toRows)
private def box30251_4_gram82_run0 : Option (Grid 12) := box30251_4_gram82_run0Rows.map Grid.ofRows
private theorem box30251_4_gram82_run0_eq : (box30251_4_gram74_right.bind (run row30251Orientation.signs 3 0x108580636052)) = box30251_4_gram82_run0 := by decide +kernel

private theorem box30251_4_gram82_run : box30251_4_gram74_right.bind (run row30251Orientation.signs 3 0x108580636052) = box30251_4_gram82_run0 :=
  box30251_4_gram82_run0_eq

def box30251_4_gram82 : Tree 12 := .close 3 0x108580636052
private theorem box30251_4_gram82_checked : box30251_4_gram82.checkToFrom row30251Orientation.signs (fun _ => false) box30251_4_gram74_right = true :=
  Tree.checkToFrom_close_eq box30251_4_gram82_run (by decide +kernel)

def box30251_4_gram74 : Tree 12 := .split 0 0x0 0 5 (158702531986860) box30251_4_gram75 box30251_4_gram82
private theorem box30251_4_gram74_checked : box30251_4_gram74.checkToFrom row30251Orientation.signs (fun _ => false) box30251_4_gram72_right = true :=
  Tree.checkToFrom_split_eq box30251_4_gram74_run box30251_4_gram74_left_eq box30251_4_gram74_right_eq box30251_4_gram75_checked box30251_4_gram82_checked

def box30251_4_gram72 : Tree 12 := .split 0 0x0 3 5 (-96677721043421) box30251_4_gram73 box30251_4_gram74
private theorem box30251_4_gram72_checked : box30251_4_gram72.checkToFrom row30251Orientation.signs (fun _ => false) box30251_4_gram60_right = true :=
  Tree.checkToFrom_split_eq box30251_4_gram72_run box30251_4_gram72_left_eq box30251_4_gram72_right_eq box30251_4_gram73_checked box30251_4_gram74_checked

def box30251_4_gram60 : Tree 12 := .split 4 0x7130318060528051 3 10 (-111770001300544) box30251_4_gram61 box30251_4_gram72
theorem box30251_4_gram60_checked : box30251_4_gram60.checkToFrom row30251Orientation.signs (fun _ => false) box30251_4_gram0_right = true :=
  Tree.checkToFrom_split_eq box30251_4_gram60_run box30251_4_gram60_left_eq box30251_4_gram60_right_eq box30251_4_gram61_checked box30251_4_gram72_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
