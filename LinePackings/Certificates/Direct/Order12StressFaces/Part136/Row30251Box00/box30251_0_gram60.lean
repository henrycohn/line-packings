module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30251Box00.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30251Box00.Bounds

/-! # Gram checks for row 30251 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30251_0_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_0_gram0_right.bind (run row30251Orientation.signs 3 0x608360528051))).map Grid.toRows)
private def box30251_0_gram60_run0 : Option (Grid 12) := box30251_0_gram60_run0Rows.map Grid.ofRows
private theorem box30251_0_gram60_run0_eq : (box30251_0_gram0_right.bind (run row30251Orientation.signs 3 0x608360528051)) = box30251_0_gram60_run0 := by decide +kernel

private theorem box30251_0_gram60_run : box30251_0_gram0_right.bind (run row30251Orientation.signs 3 0x608360528051) = box30251_0_gram60_run0 :=
  box30251_0_gram60_run0_eq

private def box30251_0_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_0_gram60_run0 0 0 3 10 (-108883598559678) false).map Grid.toRows)
private def box30251_0_gram60_left : Option (Grid 12) := box30251_0_gram60_leftRows.map Grid.ofRows
private theorem box30251_0_gram60_left_eq : splitChild? row30251Orientation.signs box30251_0_gram60_run0 0 0 3 10 (-108883598559678) false = box30251_0_gram60_left := by decide +kernel

private def box30251_0_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_0_gram60_run0 0 0 3 10 (-108883598559678) true).map Grid.toRows)
private def box30251_0_gram60_right : Option (Grid 12) := box30251_0_gram60_rightRows.map Grid.ofRows
private theorem box30251_0_gram60_right_eq : splitChild? row30251Orientation.signs box30251_0_gram60_run0 0 0 3 10 (-108883598559678) true = box30251_0_gram60_right := by decide +kernel

private theorem box30251_0_gram61_run : box30251_0_gram60_left.bind (run row30251Orientation.signs 0 0x0) = box30251_0_gram60_left :=
  run_from_zero row30251Orientation.signs 0 box30251_0_gram60_left

private def box30251_0_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_0_gram60_left 0 0 3 5 (-97652058811983) false).map Grid.toRows)
private def box30251_0_gram61_left : Option (Grid 12) := box30251_0_gram61_leftRows.map Grid.ofRows
private theorem box30251_0_gram61_left_eq : splitChild? row30251Orientation.signs box30251_0_gram60_left 0 0 3 5 (-97652058811983) false = box30251_0_gram61_left := by decide +kernel

private def box30251_0_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_0_gram60_left 0 0 3 5 (-97652058811983) true).map Grid.toRows)
private def box30251_0_gram61_right : Option (Grid 12) := box30251_0_gram61_rightRows.map Grid.ofRows
private theorem box30251_0_gram61_right_eq : splitChild? row30251Orientation.signs box30251_0_gram60_left 0 0 3 5 (-97652058811983) true = box30251_0_gram61_right := by decide +kernel

private def box30251_0_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_0_gram61_left.bind (run row30251Orientation.signs 1 0x6053))).map Grid.toRows)
private def box30251_0_gram62_run0 : Option (Grid 12) := box30251_0_gram62_run0Rows.map Grid.ofRows
private theorem box30251_0_gram62_run0_eq : (box30251_0_gram61_left.bind (run row30251Orientation.signs 1 0x6053)) = box30251_0_gram62_run0 := by decide +kernel

private theorem box30251_0_gram62_run : box30251_0_gram61_left.bind (run row30251Orientation.signs 1 0x6053) = box30251_0_gram62_run0 :=
  box30251_0_gram62_run0_eq

def box30251_0_gram62 : Tree 12 := .close 1 0x6053
private theorem box30251_0_gram62_checked : box30251_0_gram62.checkToFrom row30251Orientation.signs (fun _ => false) box30251_0_gram61_left = true :=
  Tree.checkToFrom_close_eq box30251_0_gram62_run (by decide +kernel)

private theorem box30251_0_gram63_run : box30251_0_gram61_right.bind (run row30251Orientation.signs 0 0x0) = box30251_0_gram61_right :=
  run_from_zero row30251Orientation.signs 0 box30251_0_gram61_right

private def box30251_0_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_0_gram61_right 0 0 0 5 (156520458802562) false).map Grid.toRows)
private def box30251_0_gram63_left : Option (Grid 12) := box30251_0_gram63_leftRows.map Grid.ofRows
private theorem box30251_0_gram63_left_eq : splitChild? row30251Orientation.signs box30251_0_gram61_right 0 0 0 5 (156520458802562) false = box30251_0_gram63_left := by decide +kernel

private def box30251_0_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_0_gram61_right 0 0 0 5 (156520458802562) true).map Grid.toRows)
private def box30251_0_gram63_right : Option (Grid 12) := box30251_0_gram63_rightRows.map Grid.ofRows
private theorem box30251_0_gram63_right_eq : splitChild? row30251Orientation.signs box30251_0_gram61_right 0 0 0 5 (156520458802562) true = box30251_0_gram63_right := by decide +kernel

private def box30251_0_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_0_gram63_left.bind (run row30251Orientation.signs 3 0xa051a1822150))).map Grid.toRows)
private def box30251_0_gram64_run0 : Option (Grid 12) := box30251_0_gram64_run0Rows.map Grid.ofRows
private theorem box30251_0_gram64_run0_eq : (box30251_0_gram63_left.bind (run row30251Orientation.signs 3 0xa051a1822150)) = box30251_0_gram64_run0 := by decide +kernel

private theorem box30251_0_gram64_run : box30251_0_gram63_left.bind (run row30251Orientation.signs 3 0xa051a1822150) = box30251_0_gram64_run0 :=
  box30251_0_gram64_run0_eq

private def box30251_0_gram64_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_0_gram64_run0 0 0 3 10 (-156520458802562) false).map Grid.toRows)
private def box30251_0_gram64_left : Option (Grid 12) := box30251_0_gram64_leftRows.map Grid.ofRows
private theorem box30251_0_gram64_left_eq : splitChild? row30251Orientation.signs box30251_0_gram64_run0 0 0 3 10 (-156520458802562) false = box30251_0_gram64_left := by decide +kernel

private def box30251_0_gram64_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_0_gram64_run0 0 0 3 10 (-156520458802562) true).map Grid.toRows)
private def box30251_0_gram64_right : Option (Grid 12) := box30251_0_gram64_rightRows.map Grid.ofRows
private theorem box30251_0_gram64_right_eq : splitChild? row30251Orientation.signs box30251_0_gram64_run0 0 0 3 10 (-156520458802562) true = box30251_0_gram64_right := by decide +kernel

private def box30251_0_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_0_gram64_left.bind (run row30251Orientation.signs 7 0xa673768061208073608787a3a853))).map Grid.toRows)
private def box30251_0_gram65_run0 : Option (Grid 12) := box30251_0_gram65_run0Rows.map Grid.ofRows
private theorem box30251_0_gram65_run0_eq : (box30251_0_gram64_left.bind (run row30251Orientation.signs 7 0xa673768061208073608787a3a853)) = box30251_0_gram65_run0 := by decide +kernel

private theorem box30251_0_gram65_run : box30251_0_gram64_left.bind (run row30251Orientation.signs 7 0xa673768061208073608787a3a853) = box30251_0_gram65_run0 :=
  box30251_0_gram65_run0_eq

private def box30251_0_gram65_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_0_gram65_run0 0 0 3 5 (-55846037240424) false).map Grid.toRows)
private def box30251_0_gram65_left : Option (Grid 12) := box30251_0_gram65_leftRows.map Grid.ofRows
private theorem box30251_0_gram65_left_eq : splitChild? row30251Orientation.signs box30251_0_gram65_run0 0 0 3 5 (-55846037240424) false = box30251_0_gram65_left := by decide +kernel

private def box30251_0_gram65_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_0_gram65_run0 0 0 3 5 (-55846037240424) true).map Grid.toRows)
private def box30251_0_gram65_right : Option (Grid 12) := box30251_0_gram65_rightRows.map Grid.ofRows
private theorem box30251_0_gram65_right_eq : splitChild? row30251Orientation.signs box30251_0_gram65_run0 0 0 3 5 (-55846037240424) true = box30251_0_gram65_right := by decide +kernel

private def box30251_0_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_0_gram65_left.bind (run row30251Orientation.signs 4 0x753053a775a37530))).map Grid.toRows)
private def box30251_0_gram66_run0 : Option (Grid 12) := box30251_0_gram66_run0Rows.map Grid.ofRows
private theorem box30251_0_gram66_run0_eq : (box30251_0_gram65_left.bind (run row30251Orientation.signs 4 0x753053a775a37530)) = box30251_0_gram66_run0 := by decide +kernel

private theorem box30251_0_gram66_run : box30251_0_gram65_left.bind (run row30251Orientation.signs 4 0x753053a775a37530) = box30251_0_gram66_run0 :=
  box30251_0_gram66_run0_eq

def box30251_0_gram66 : Tree 12 := .close 4 0x753053a775a37530
private theorem box30251_0_gram66_checked : box30251_0_gram66.checkToFrom row30251Orientation.signs (fun _ => false) box30251_0_gram65_left = true :=
  Tree.checkToFrom_close_eq box30251_0_gram66_run (by decide +kernel)

private def box30251_0_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_0_gram65_right.bind (run row30251Orientation.signs 28 0xa3757583756387a076a0a62065206087a086a685a6736573805360a2a062a051768053a76087a186a6857583a0837083a853875361538053))).map Grid.toRows)
private def box30251_0_gram67_run0 : Option (Grid 12) := box30251_0_gram67_run0Rows.map Grid.ofRows
private theorem box30251_0_gram67_run0_eq : (box30251_0_gram65_right.bind (run row30251Orientation.signs 28 0xa3757583756387a076a0a62065206087a086a685a6736573805360a2a062a051768053a76087a186a6857583a0837083a853875361538053)) = box30251_0_gram67_run0 := by decide +kernel

private theorem box30251_0_gram67_run : box30251_0_gram65_right.bind (run row30251Orientation.signs 28 0xa3757583756387a076a0a62065206087a086a685a6736573805360a2a062a051768053a76087a186a6857583a0837083a853875361538053) = box30251_0_gram67_run0 :=
  box30251_0_gram67_run0_eq

def box30251_0_gram67 : Tree 12 := .close 28 0xa3757583756387a076a0a62065206087a086a685a6736573805360a2a062a051768053a76087a186a6857583a0837083a853875361538053
private theorem box30251_0_gram67_checked : box30251_0_gram67.checkToFrom row30251Orientation.signs (fun _ => false) box30251_0_gram65_right = true :=
  Tree.checkToFrom_close_eq box30251_0_gram67_run (by decide +kernel)

def box30251_0_gram65 : Tree 12 := .split 7 0xa673768061208073608787a3a853 3 5 (-55846037240424) box30251_0_gram66 box30251_0_gram67
private theorem box30251_0_gram65_checked : box30251_0_gram65.checkToFrom row30251Orientation.signs (fun _ => false) box30251_0_gram64_left = true :=
  Tree.checkToFrom_split_eq box30251_0_gram65_run box30251_0_gram65_left_eq box30251_0_gram65_right_eq box30251_0_gram66_checked box30251_0_gram67_checked

private def box30251_0_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_0_gram64_right.bind (run row30251Orientation.signs 3 0xa673768087a3))).map Grid.toRows)
private def box30251_0_gram68_run0 : Option (Grid 12) := box30251_0_gram68_run0Rows.map Grid.ofRows
private theorem box30251_0_gram68_run0_eq : (box30251_0_gram64_right.bind (run row30251Orientation.signs 3 0xa673768087a3)) = box30251_0_gram68_run0 := by decide +kernel

private theorem box30251_0_gram68_run : box30251_0_gram64_right.bind (run row30251Orientation.signs 3 0xa673768087a3) = box30251_0_gram68_run0 :=
  box30251_0_gram68_run0_eq

private def box30251_0_gram68_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_0_gram68_run0 0 0 3 5 (-55630968442947) false).map Grid.toRows)
private def box30251_0_gram68_left : Option (Grid 12) := box30251_0_gram68_leftRows.map Grid.ofRows
private theorem box30251_0_gram68_left_eq : splitChild? row30251Orientation.signs box30251_0_gram68_run0 0 0 3 5 (-55630968442947) false = box30251_0_gram68_left := by decide +kernel

private def box30251_0_gram68_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_0_gram68_run0 0 0 3 5 (-55630968442947) true).map Grid.toRows)
private def box30251_0_gram68_right : Option (Grid 12) := box30251_0_gram68_rightRows.map Grid.ofRows
private theorem box30251_0_gram68_right_eq : splitChild? row30251Orientation.signs box30251_0_gram68_run0 0 0 3 5 (-55630968442947) true = box30251_0_gram68_right := by decide +kernel

private def box30251_0_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_0_gram68_left.bind (run row30251Orientation.signs 14 0x87a0a850873080a780a3a08380738753a062a652652075a3a8536053))).map Grid.toRows)
private def box30251_0_gram69_run0 : Option (Grid 12) := box30251_0_gram69_run0Rows.map Grid.ofRows
private theorem box30251_0_gram69_run0_eq : (box30251_0_gram68_left.bind (run row30251Orientation.signs 14 0x87a0a850873080a780a3a08380738753a062a652652075a3a8536053)) = box30251_0_gram69_run0 := by decide +kernel

private theorem box30251_0_gram69_run : box30251_0_gram68_left.bind (run row30251Orientation.signs 14 0x87a0a850873080a780a3a08380738753a062a652652075a3a8536053) = box30251_0_gram69_run0 :=
  box30251_0_gram69_run0_eq

def box30251_0_gram69 : Tree 12 := .close 14 0x87a0a850873080a780a3a08380738753a062a652652075a3a8536053
private theorem box30251_0_gram69_checked : box30251_0_gram69.checkToFrom row30251Orientation.signs (fun _ => false) box30251_0_gram68_left = true :=
  Tree.checkToFrom_close_eq box30251_0_gram69_run (by decide +kernel)

private def box30251_0_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_0_gram68_right.bind (run row30251Orientation.signs 24 0xa062a052a260a650a685a08380635063605365826052a051a18661858265a673657376806120a68575a36083a8538053))).map Grid.toRows)
private def box30251_0_gram70_run0 : Option (Grid 12) := box30251_0_gram70_run0Rows.map Grid.ofRows
private theorem box30251_0_gram70_run0_eq : (box30251_0_gram68_right.bind (run row30251Orientation.signs 24 0xa062a052a260a650a685a08380635063605365826052a051a18661858265a673657376806120a68575a36083a8538053)) = box30251_0_gram70_run0 := by decide +kernel

private theorem box30251_0_gram70_run : box30251_0_gram68_right.bind (run row30251Orientation.signs 24 0xa062a052a260a650a685a08380635063605365826052a051a18661858265a673657376806120a68575a36083a8538053) = box30251_0_gram70_run0 :=
  box30251_0_gram70_run0_eq

def box30251_0_gram70 : Tree 12 := .close 24 0xa062a052a260a650a685a08380635063605365826052a051a18661858265a673657376806120a68575a36083a8538053
private theorem box30251_0_gram70_checked : box30251_0_gram70.checkToFrom row30251Orientation.signs (fun _ => false) box30251_0_gram68_right = true :=
  Tree.checkToFrom_close_eq box30251_0_gram70_run (by decide +kernel)

def box30251_0_gram68 : Tree 12 := .split 3 0xa673768087a3 3 5 (-55630968442947) box30251_0_gram69 box30251_0_gram70
private theorem box30251_0_gram68_checked : box30251_0_gram68.checkToFrom row30251Orientation.signs (fun _ => false) box30251_0_gram64_right = true :=
  Tree.checkToFrom_split_eq box30251_0_gram68_run box30251_0_gram68_left_eq box30251_0_gram68_right_eq box30251_0_gram69_checked box30251_0_gram70_checked

def box30251_0_gram64 : Tree 12 := .split 3 0xa051a1822150 3 10 (-156520458802562) box30251_0_gram65 box30251_0_gram68
private theorem box30251_0_gram64_checked : box30251_0_gram64.checkToFrom row30251Orientation.signs (fun _ => false) box30251_0_gram63_left = true :=
  Tree.checkToFrom_split_eq box30251_0_gram64_run box30251_0_gram64_left_eq box30251_0_gram64_right_eq box30251_0_gram65_checked box30251_0_gram68_checked

private def box30251_0_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_0_gram63_right.bind (run row30251Orientation.signs 11 0xa865a873a673a6527680876065206083506360528051))).map Grid.toRows)
private def box30251_0_gram71_run0 : Option (Grid 12) := box30251_0_gram71_run0Rows.map Grid.ofRows
private theorem box30251_0_gram71_run0_eq : (box30251_0_gram63_right.bind (run row30251Orientation.signs 11 0xa865a873a673a6527680876065206083506360528051)) = box30251_0_gram71_run0 := by decide +kernel

private theorem box30251_0_gram71_run : box30251_0_gram63_right.bind (run row30251Orientation.signs 11 0xa865a873a673a6527680876065206083506360528051) = box30251_0_gram71_run0 :=
  box30251_0_gram71_run0_eq

def box30251_0_gram71 : Tree 12 := .close 11 0xa865a873a673a6527680876065206083506360528051
private theorem box30251_0_gram71_checked : box30251_0_gram71.checkToFrom row30251Orientation.signs (fun _ => false) box30251_0_gram63_right = true :=
  Tree.checkToFrom_close_eq box30251_0_gram71_run (by decide +kernel)

def box30251_0_gram63 : Tree 12 := .split 0 0x0 0 5 (156520458802562) box30251_0_gram64 box30251_0_gram71
private theorem box30251_0_gram63_checked : box30251_0_gram63.checkToFrom row30251Orientation.signs (fun _ => false) box30251_0_gram61_right = true :=
  Tree.checkToFrom_split_eq box30251_0_gram63_run box30251_0_gram63_left_eq box30251_0_gram63_right_eq box30251_0_gram64_checked box30251_0_gram71_checked

def box30251_0_gram61 : Tree 12 := .split 0 0x0 3 5 (-97652058811983) box30251_0_gram62 box30251_0_gram63
private theorem box30251_0_gram61_checked : box30251_0_gram61.checkToFrom row30251Orientation.signs (fun _ => false) box30251_0_gram60_left = true :=
  Tree.checkToFrom_split_eq box30251_0_gram61_run box30251_0_gram61_left_eq box30251_0_gram61_right_eq box30251_0_gram62_checked box30251_0_gram63_checked

private theorem box30251_0_gram72_run : box30251_0_gram60_right.bind (run row30251Orientation.signs 0 0x0) = box30251_0_gram60_right :=
  run_from_zero row30251Orientation.signs 0 box30251_0_gram60_right

private def box30251_0_gram72_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_0_gram60_right 0 0 3 5 (-97652058811983) false).map Grid.toRows)
private def box30251_0_gram72_left : Option (Grid 12) := box30251_0_gram72_leftRows.map Grid.ofRows
private theorem box30251_0_gram72_left_eq : splitChild? row30251Orientation.signs box30251_0_gram60_right 0 0 3 5 (-97652058811983) false = box30251_0_gram72_left := by decide +kernel

private def box30251_0_gram72_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_0_gram60_right 0 0 3 5 (-97652058811983) true).map Grid.toRows)
private def box30251_0_gram72_right : Option (Grid 12) := box30251_0_gram72_rightRows.map Grid.ofRows
private theorem box30251_0_gram72_right_eq : splitChild? row30251Orientation.signs box30251_0_gram60_right 0 0 3 5 (-97652058811983) true = box30251_0_gram72_right := by decide +kernel

private def box30251_0_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_0_gram72_left.bind (run row30251Orientation.signs 1 0x6053))).map Grid.toRows)
private def box30251_0_gram73_run0 : Option (Grid 12) := box30251_0_gram73_run0Rows.map Grid.ofRows
private theorem box30251_0_gram73_run0_eq : (box30251_0_gram72_left.bind (run row30251Orientation.signs 1 0x6053)) = box30251_0_gram73_run0 := by decide +kernel

private theorem box30251_0_gram73_run : box30251_0_gram72_left.bind (run row30251Orientation.signs 1 0x6053) = box30251_0_gram73_run0 :=
  box30251_0_gram73_run0_eq

def box30251_0_gram73 : Tree 12 := .close 1 0x6053
private theorem box30251_0_gram73_checked : box30251_0_gram73.checkToFrom row30251Orientation.signs (fun _ => false) box30251_0_gram72_left = true :=
  Tree.checkToFrom_close_eq box30251_0_gram73_run (by decide +kernel)

private theorem box30251_0_gram74_run : box30251_0_gram72_right.bind (run row30251Orientation.signs 0 0x0) = box30251_0_gram72_right :=
  run_from_zero row30251Orientation.signs 0 box30251_0_gram72_right

private def box30251_0_gram74_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_0_gram72_right 0 0 0 5 (156520458802562) false).map Grid.toRows)
private def box30251_0_gram74_left : Option (Grid 12) := box30251_0_gram74_leftRows.map Grid.ofRows
private theorem box30251_0_gram74_left_eq : splitChild? row30251Orientation.signs box30251_0_gram72_right 0 0 0 5 (156520458802562) false = box30251_0_gram74_left := by decide +kernel

private def box30251_0_gram74_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_0_gram72_right 0 0 0 5 (156520458802562) true).map Grid.toRows)
private def box30251_0_gram74_right : Option (Grid 12) := box30251_0_gram74_rightRows.map Grid.ofRows
private theorem box30251_0_gram74_right_eq : splitChild? row30251Orientation.signs box30251_0_gram72_right 0 0 0 5 (156520458802562) true = box30251_0_gram74_right := by decide +kernel

private def box30251_0_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_0_gram74_left.bind (run row30251Orientation.signs 4 0xa0516120a1822150))).map Grid.toRows)
private def box30251_0_gram75_run0 : Option (Grid 12) := box30251_0_gram75_run0Rows.map Grid.ofRows
private theorem box30251_0_gram75_run0_eq : (box30251_0_gram74_left.bind (run row30251Orientation.signs 4 0xa0516120a1822150)) = box30251_0_gram75_run0 := by decide +kernel

private theorem box30251_0_gram75_run : box30251_0_gram74_left.bind (run row30251Orientation.signs 4 0xa0516120a1822150) = box30251_0_gram75_run0 :=
  box30251_0_gram75_run0_eq

private def box30251_0_gram75_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_0_gram75_run0 0 0 3 10 (-61246738316794) false).map Grid.toRows)
private def box30251_0_gram75_left : Option (Grid 12) := box30251_0_gram75_leftRows.map Grid.ofRows
private theorem box30251_0_gram75_left_eq : splitChild? row30251Orientation.signs box30251_0_gram75_run0 0 0 3 10 (-61246738316794) false = box30251_0_gram75_left := by decide +kernel

private def box30251_0_gram75_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_0_gram75_run0 0 0 3 10 (-61246738316794) true).map Grid.toRows)
private def box30251_0_gram75_right : Option (Grid 12) := box30251_0_gram75_rightRows.map Grid.ofRows
private theorem box30251_0_gram75_right_eq : splitChild? row30251Orientation.signs box30251_0_gram75_run0 0 0 3 10 (-61246738316794) true = box30251_0_gram75_right := by decide +kernel

private def box30251_0_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_0_gram75_left.bind (run row30251Orientation.signs 1 0xa673))).map Grid.toRows)
private def box30251_0_gram76_run0 : Option (Grid 12) := box30251_0_gram76_run0Rows.map Grid.ofRows
private theorem box30251_0_gram76_run0_eq : (box30251_0_gram75_left.bind (run row30251Orientation.signs 1 0xa673)) = box30251_0_gram76_run0 := by decide +kernel

private theorem box30251_0_gram76_run : box30251_0_gram75_left.bind (run row30251Orientation.signs 1 0xa673) = box30251_0_gram76_run0 :=
  box30251_0_gram76_run0_eq

private def box30251_0_gram76_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_0_gram76_run0 0 0 3 5 (-55630968442947) false).map Grid.toRows)
private def box30251_0_gram76_left : Option (Grid 12) := box30251_0_gram76_leftRows.map Grid.ofRows
private theorem box30251_0_gram76_left_eq : splitChild? row30251Orientation.signs box30251_0_gram76_run0 0 0 3 5 (-55630968442947) false = box30251_0_gram76_left := by decide +kernel

private def box30251_0_gram76_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_0_gram76_run0 0 0 3 5 (-55630968442947) true).map Grid.toRows)
private def box30251_0_gram76_right : Option (Grid 12) := box30251_0_gram76_rightRows.map Grid.ofRows
private theorem box30251_0_gram76_right_eq : splitChild? row30251Orientation.signs box30251_0_gram76_run0 0 0 3 5 (-55630968442947) true = box30251_0_gram76_right := by decide +kernel

private def box30251_0_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_0_gram76_left.bind (run row30251Orientation.signs 14 0x87a0a870a85080a780a58753a0518730a18680a575a3a8536153a053))).map Grid.toRows)
private def box30251_0_gram77_run0 : Option (Grid 12) := box30251_0_gram77_run0Rows.map Grid.ofRows
private theorem box30251_0_gram77_run0_eq : (box30251_0_gram76_left.bind (run row30251Orientation.signs 14 0x87a0a870a85080a780a58753a0518730a18680a575a3a8536153a053)) = box30251_0_gram77_run0 := by decide +kernel

private theorem box30251_0_gram77_run : box30251_0_gram76_left.bind (run row30251Orientation.signs 14 0x87a0a870a85080a780a58753a0518730a18680a575a3a8536153a053) = box30251_0_gram77_run0 :=
  box30251_0_gram77_run0_eq

def box30251_0_gram77 : Tree 12 := .close 14 0x87a0a870a85080a780a58753a0518730a18680a575a3a8536153a053
private theorem box30251_0_gram77_checked : box30251_0_gram77.checkToFrom row30251Orientation.signs (fun _ => false) box30251_0_gram76_left = true :=
  Tree.checkToFrom_close_eq box30251_0_gram77_run (by decide +kernel)

private def box30251_0_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_0_gram76_right.bind (run row30251Orientation.signs 7 0xa673768075a3a0836083a8538053))).map Grid.toRows)
private def box30251_0_gram78_run0 : Option (Grid 12) := box30251_0_gram78_run0Rows.map Grid.ofRows
private theorem box30251_0_gram78_run0_eq : (box30251_0_gram76_right.bind (run row30251Orientation.signs 7 0xa673768075a3a0836083a8538053)) = box30251_0_gram78_run0 := by decide +kernel

private theorem box30251_0_gram78_run : box30251_0_gram76_right.bind (run row30251Orientation.signs 7 0xa673768075a3a0836083a8538053) = box30251_0_gram78_run0 :=
  box30251_0_gram78_run0_eq

private def box30251_0_gram78_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_0_gram78_run0 0 0 0 5 (132702028681120) false).map Grid.toRows)
private def box30251_0_gram78_left : Option (Grid 12) := box30251_0_gram78_leftRows.map Grid.ofRows
private theorem box30251_0_gram78_left_eq : splitChild? row30251Orientation.signs box30251_0_gram78_run0 0 0 0 5 (132702028681120) false = box30251_0_gram78_left := by decide +kernel

private def box30251_0_gram78_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_0_gram78_run0 0 0 0 5 (132702028681120) true).map Grid.toRows)
private def box30251_0_gram78_right : Option (Grid 12) := box30251_0_gram78_rightRows.map Grid.ofRows
private theorem box30251_0_gram78_right_eq : splitChild? row30251Orientation.signs box30251_0_gram78_run0 0 0 0 5 (132702028681120) true = box30251_0_gram78_right := by decide +kernel

private def box30251_0_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_0_gram78_left.bind (run row30251Orientation.signs 10 0xa62060a2a0626032321031a5a673a18276502150))).map Grid.toRows)
private def box30251_0_gram79_run0 : Option (Grid 12) := box30251_0_gram79_run0Rows.map Grid.ofRows
private theorem box30251_0_gram79_run0_eq : (box30251_0_gram78_left.bind (run row30251Orientation.signs 10 0xa62060a2a0626032321031a5a673a18276502150)) = box30251_0_gram79_run0 := by decide +kernel

private theorem box30251_0_gram79_run : box30251_0_gram78_left.bind (run row30251Orientation.signs 10 0xa62060a2a0626032321031a5a673a18276502150) = box30251_0_gram79_run0 :=
  box30251_0_gram79_run0_eq

def box30251_0_gram79 : Tree 12 := .close 10 0xa62060a2a0626032321031a5a673a18276502150
private theorem box30251_0_gram79_checked : box30251_0_gram79.checkToFrom row30251Orientation.signs (fun _ => false) box30251_0_gram78_left = true :=
  Tree.checkToFrom_close_eq box30251_0_gram79_run (by decide +kernel)

private def box30251_0_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_0_gram78_right.bind (run row30251Orientation.signs 7 0x6320321031a560a2a18260522150))).map Grid.toRows)
private def box30251_0_gram80_run0 : Option (Grid 12) := box30251_0_gram80_run0Rows.map Grid.ofRows
private theorem box30251_0_gram80_run0_eq : (box30251_0_gram78_right.bind (run row30251Orientation.signs 7 0x6320321031a560a2a18260522150)) = box30251_0_gram80_run0 := by decide +kernel

private theorem box30251_0_gram80_run : box30251_0_gram78_right.bind (run row30251Orientation.signs 7 0x6320321031a560a2a18260522150) = box30251_0_gram80_run0 :=
  box30251_0_gram80_run0_eq

def box30251_0_gram80 : Tree 12 := .close 7 0x6320321031a560a2a18260522150
private theorem box30251_0_gram80_checked : box30251_0_gram80.checkToFrom row30251Orientation.signs (fun _ => false) box30251_0_gram78_right = true :=
  Tree.checkToFrom_close_eq box30251_0_gram80_run (by decide +kernel)

def box30251_0_gram78 : Tree 12 := .split 7 0xa673768075a3a0836083a8538053 0 5 (132702028681120) box30251_0_gram79 box30251_0_gram80
private theorem box30251_0_gram78_checked : box30251_0_gram78.checkToFrom row30251Orientation.signs (fun _ => false) box30251_0_gram76_right = true :=
  Tree.checkToFrom_split_eq box30251_0_gram78_run box30251_0_gram78_left_eq box30251_0_gram78_right_eq box30251_0_gram79_checked box30251_0_gram80_checked

def box30251_0_gram76 : Tree 12 := .split 1 0xa673 3 5 (-55630968442947) box30251_0_gram77 box30251_0_gram78
private theorem box30251_0_gram76_checked : box30251_0_gram76.checkToFrom row30251Orientation.signs (fun _ => false) box30251_0_gram75_left = true :=
  Tree.checkToFrom_split_eq box30251_0_gram76_run box30251_0_gram76_left_eq box30251_0_gram76_right_eq box30251_0_gram77_checked box30251_0_gram78_checked

private def box30251_0_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_0_gram75_right.bind (run row30251Orientation.signs 10 0xa360a62060a26032a05132a0a12032a5a673a073))).map Grid.toRows)
private def box30251_0_gram81_run0 : Option (Grid 12) := box30251_0_gram81_run0Rows.map Grid.ofRows
private theorem box30251_0_gram81_run0_eq : (box30251_0_gram75_right.bind (run row30251Orientation.signs 10 0xa360a62060a26032a05132a0a12032a5a673a073)) = box30251_0_gram81_run0 := by decide +kernel

private theorem box30251_0_gram81_run : box30251_0_gram75_right.bind (run row30251Orientation.signs 10 0xa360a62060a26032a05132a0a12032a5a673a073) = box30251_0_gram81_run0 :=
  box30251_0_gram81_run0_eq

def box30251_0_gram81 : Tree 12 := .close 10 0xa360a62060a26032a05132a0a12032a5a673a073
private theorem box30251_0_gram81_checked : box30251_0_gram81.checkToFrom row30251Orientation.signs (fun _ => false) box30251_0_gram75_right = true :=
  Tree.checkToFrom_close_eq box30251_0_gram81_run (by decide +kernel)

def box30251_0_gram75 : Tree 12 := .split 4 0xa0516120a1822150 3 10 (-61246738316794) box30251_0_gram76 box30251_0_gram81
private theorem box30251_0_gram75_checked : box30251_0_gram75.checkToFrom row30251Orientation.signs (fun _ => false) box30251_0_gram74_left = true :=
  Tree.checkToFrom_split_eq box30251_0_gram75_run box30251_0_gram75_left_eq box30251_0_gram75_right_eq box30251_0_gram76_checked box30251_0_gram81_checked

private def box30251_0_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_0_gram74_right.bind (run row30251Orientation.signs 32 0x8731872172a071803180817082508130721071a531a52185a085826571837563726380637063a18260528251a0517680538031803260215087306520608380635063a182605280512150))).map Grid.toRows)
private def box30251_0_gram82_run0 : Option (Grid 12) := box30251_0_gram82_run0Rows.map Grid.ofRows
private theorem box30251_0_gram82_run0_eq : (box30251_0_gram74_right.bind (run row30251Orientation.signs 32 0x8731872172a071803180817082508130721071a531a52185a085826571837563726380637063a18260528251a0517680538031803260215087306520608380635063a182605280512150)) = box30251_0_gram82_run0 := by decide +kernel

private def box30251_0_gram82_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_0_gram82_run0.bind (run row30251Orientation.signs 5 0x8731872172a071803180))).map Grid.toRows)
private def box30251_0_gram82_run32 : Option (Grid 12) := box30251_0_gram82_run32Rows.map Grid.ofRows
private theorem box30251_0_gram82_run32_eq : (box30251_0_gram82_run0.bind (run row30251Orientation.signs 5 0x8731872172a071803180)) = box30251_0_gram82_run32 := by decide +kernel

private theorem box30251_0_gram82_run : box30251_0_gram74_right.bind (run row30251Orientation.signs 37 0x8731872172a071803180817082508130721071a531a52185a085826571837563726380637063a18260528251a0517680538031803260215087306520608380635063a182605280512150) = box30251_0_gram82_run32 :=
  run_from_eq row30251Orientation.signs 32 5 0x8731872172a071803180817082508130721071a531a52185a085826571837563726380637063a18260528251a0517680538031803260215087306520608380635063a182605280512150 box30251_0_gram82_run0_eq (box30251_0_gram82_run32_eq)

def box30251_0_gram82 : Tree 12 := .close 37 0x8731872172a071803180817082508130721071a531a52185a085826571837563726380637063a18260528251a0517680538031803260215087306520608380635063a182605280512150
private theorem box30251_0_gram82_checked : box30251_0_gram82.checkToFrom row30251Orientation.signs (fun _ => false) box30251_0_gram74_right = true :=
  Tree.checkToFrom_close_eq box30251_0_gram82_run (by decide +kernel)

def box30251_0_gram74 : Tree 12 := .split 0 0x0 0 5 (156520458802562) box30251_0_gram75 box30251_0_gram82
private theorem box30251_0_gram74_checked : box30251_0_gram74.checkToFrom row30251Orientation.signs (fun _ => false) box30251_0_gram72_right = true :=
  Tree.checkToFrom_split_eq box30251_0_gram74_run box30251_0_gram74_left_eq box30251_0_gram74_right_eq box30251_0_gram75_checked box30251_0_gram82_checked

def box30251_0_gram72 : Tree 12 := .split 0 0x0 3 5 (-97652058811983) box30251_0_gram73 box30251_0_gram74
private theorem box30251_0_gram72_checked : box30251_0_gram72.checkToFrom row30251Orientation.signs (fun _ => false) box30251_0_gram60_right = true :=
  Tree.checkToFrom_split_eq box30251_0_gram72_run box30251_0_gram72_left_eq box30251_0_gram72_right_eq box30251_0_gram73_checked box30251_0_gram74_checked

def box30251_0_gram60 : Tree 12 := .split 3 0x608360528051 3 10 (-108883598559678) box30251_0_gram61 box30251_0_gram72
theorem box30251_0_gram60_checked : box30251_0_gram60.checkToFrom row30251Orientation.signs (fun _ => false) box30251_0_gram0_right = true :=
  Tree.checkToFrom_split_eq box30251_0_gram60_run box30251_0_gram60_left_eq box30251_0_gram60_right_eq box30251_0_gram61_checked box30251_0_gram72_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
