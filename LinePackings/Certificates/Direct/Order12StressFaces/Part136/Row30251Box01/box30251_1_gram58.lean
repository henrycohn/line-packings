module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30251Box01.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30251Box01.Bounds

/-! # Gram checks for row 30251 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30251_1_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_1_gram0_right.bind (run row30251Orientation.signs 3 0x608360528051))).map Grid.toRows)
private def box30251_1_gram58_run0 : Option (Grid 12) := box30251_1_gram58_run0Rows.map Grid.ofRows
private theorem box30251_1_gram58_run0_eq : (box30251_1_gram0_right.bind (run row30251Orientation.signs 3 0x608360528051)) = box30251_1_gram58_run0 := by decide +kernel

private theorem box30251_1_gram58_run : box30251_1_gram0_right.bind (run row30251Orientation.signs 3 0x608360528051) = box30251_1_gram58_run0 :=
  box30251_1_gram58_run0_eq

private def box30251_1_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_1_gram58_run0 0 0 3 10 (-109603744591010) false).map Grid.toRows)
private def box30251_1_gram58_left : Option (Grid 12) := box30251_1_gram58_leftRows.map Grid.ofRows
private theorem box30251_1_gram58_left_eq : splitChild? row30251Orientation.signs box30251_1_gram58_run0 0 0 3 10 (-109603744591010) false = box30251_1_gram58_left := by decide +kernel

private def box30251_1_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_1_gram58_run0 0 0 3 10 (-109603744591010) true).map Grid.toRows)
private def box30251_1_gram58_right : Option (Grid 12) := box30251_1_gram58_rightRows.map Grid.ofRows
private theorem box30251_1_gram58_right_eq : splitChild? row30251Orientation.signs box30251_1_gram58_run0 0 0 3 10 (-109603744591010) true = box30251_1_gram58_right := by decide +kernel

private theorem box30251_1_gram59_run : box30251_1_gram58_left.bind (run row30251Orientation.signs 0 0x0) = box30251_1_gram58_left :=
  run_from_zero row30251Orientation.signs 0 box30251_1_gram58_left

private def box30251_1_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_1_gram58_left 0 0 3 5 (-97416274995970) false).map Grid.toRows)
private def box30251_1_gram59_left : Option (Grid 12) := box30251_1_gram59_leftRows.map Grid.ofRows
private theorem box30251_1_gram59_left_eq : splitChild? row30251Orientation.signs box30251_1_gram58_left 0 0 3 5 (-97416274995970) false = box30251_1_gram59_left := by decide +kernel

private def box30251_1_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_1_gram58_left 0 0 3 5 (-97416274995970) true).map Grid.toRows)
private def box30251_1_gram59_right : Option (Grid 12) := box30251_1_gram59_rightRows.map Grid.ofRows
private theorem box30251_1_gram59_right_eq : splitChild? row30251Orientation.signs box30251_1_gram58_left 0 0 3 5 (-97416274995970) true = box30251_1_gram59_right := by decide +kernel

private def box30251_1_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_1_gram59_left.bind (run row30251Orientation.signs 1 0x6053))).map Grid.toRows)
private def box30251_1_gram60_run0 : Option (Grid 12) := box30251_1_gram60_run0Rows.map Grid.ofRows
private theorem box30251_1_gram60_run0_eq : (box30251_1_gram59_left.bind (run row30251Orientation.signs 1 0x6053)) = box30251_1_gram60_run0 := by decide +kernel

private theorem box30251_1_gram60_run : box30251_1_gram59_left.bind (run row30251Orientation.signs 1 0x6053) = box30251_1_gram60_run0 :=
  box30251_1_gram60_run0_eq

def box30251_1_gram60 : Tree 12 := .close 1 0x6053
private theorem box30251_1_gram60_checked : box30251_1_gram60.checkToFrom row30251Orientation.signs (fun _ => false) box30251_1_gram59_left = true :=
  Tree.checkToFrom_close_eq box30251_1_gram60_run (by decide +kernel)

private theorem box30251_1_gram61_run : box30251_1_gram59_right.bind (run row30251Orientation.signs 0 0x0) = box30251_1_gram59_right :=
  run_from_zero row30251Orientation.signs 0 box30251_1_gram59_right

private def box30251_1_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_1_gram59_right 0 0 0 5 (157065249771694) false).map Grid.toRows)
private def box30251_1_gram61_left : Option (Grid 12) := box30251_1_gram61_leftRows.map Grid.ofRows
private theorem box30251_1_gram61_left_eq : splitChild? row30251Orientation.signs box30251_1_gram59_right 0 0 0 5 (157065249771694) false = box30251_1_gram61_left := by decide +kernel

private def box30251_1_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_1_gram59_right 0 0 0 5 (157065249771694) true).map Grid.toRows)
private def box30251_1_gram61_right : Option (Grid 12) := box30251_1_gram61_rightRows.map Grid.ofRows
private theorem box30251_1_gram61_right_eq : splitChild? row30251Orientation.signs box30251_1_gram59_right 0 0 0 5 (157065249771694) true = box30251_1_gram61_right := by decide +kernel

private def box30251_1_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_1_gram61_left.bind (run row30251Orientation.signs 3 0xa051a1822150))).map Grid.toRows)
private def box30251_1_gram62_run0 : Option (Grid 12) := box30251_1_gram62_run0Rows.map Grid.ofRows
private theorem box30251_1_gram62_run0_eq : (box30251_1_gram61_left.bind (run row30251Orientation.signs 3 0xa051a1822150)) = box30251_1_gram62_run0 := by decide +kernel

private theorem box30251_1_gram62_run : box30251_1_gram61_left.bind (run row30251Orientation.signs 3 0xa051a1822150) = box30251_1_gram62_run0 :=
  box30251_1_gram62_run0_eq

private def box30251_1_gram62_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_1_gram62_run0 0 0 3 10 (-157065249771695) false).map Grid.toRows)
private def box30251_1_gram62_left : Option (Grid 12) := box30251_1_gram62_leftRows.map Grid.ofRows
private theorem box30251_1_gram62_left_eq : splitChild? row30251Orientation.signs box30251_1_gram62_run0 0 0 3 10 (-157065249771695) false = box30251_1_gram62_left := by decide +kernel

private def box30251_1_gram62_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_1_gram62_run0 0 0 3 10 (-157065249771695) true).map Grid.toRows)
private def box30251_1_gram62_right : Option (Grid 12) := box30251_1_gram62_rightRows.map Grid.ofRows
private theorem box30251_1_gram62_right_eq : splitChild? row30251Orientation.signs box30251_1_gram62_run0 0 0 3 10 (-157065249771695) true = box30251_1_gram62_right := by decide +kernel

private def box30251_1_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_1_gram62_left.bind (run row30251Orientation.signs 6 0xa67376806120807387a3a853))).map Grid.toRows)
private def box30251_1_gram63_run0 : Option (Grid 12) := box30251_1_gram63_run0Rows.map Grid.ofRows
private theorem box30251_1_gram63_run0_eq : (box30251_1_gram62_left.bind (run row30251Orientation.signs 6 0xa67376806120807387a3a853)) = box30251_1_gram63_run0 := by decide +kernel

private theorem box30251_1_gram63_run : box30251_1_gram62_left.bind (run row30251Orientation.signs 6 0xa67376806120807387a3a853) = box30251_1_gram63_run0 :=
  box30251_1_gram63_run0_eq

private def box30251_1_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_1_gram63_run0 0 0 3 5 (-56155429355529) false).map Grid.toRows)
private def box30251_1_gram63_left : Option (Grid 12) := box30251_1_gram63_leftRows.map Grid.ofRows
private theorem box30251_1_gram63_left_eq : splitChild? row30251Orientation.signs box30251_1_gram63_run0 0 0 3 5 (-56155429355529) false = box30251_1_gram63_left := by decide +kernel

private def box30251_1_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_1_gram63_run0 0 0 3 5 (-56155429355529) true).map Grid.toRows)
private def box30251_1_gram63_right : Option (Grid 12) := box30251_1_gram63_rightRows.map Grid.ofRows
private theorem box30251_1_gram63_right_eq : splitChild? row30251Orientation.signs box30251_1_gram63_run0 0 0 3 5 (-56155429355529) true = box30251_1_gram63_right := by decide +kernel

private def box30251_1_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_1_gram63_left.bind (run row30251Orientation.signs 3 0x53a775a37530))).map Grid.toRows)
private def box30251_1_gram64_run0 : Option (Grid 12) := box30251_1_gram64_run0Rows.map Grid.ofRows
private theorem box30251_1_gram64_run0_eq : (box30251_1_gram63_left.bind (run row30251Orientation.signs 3 0x53a775a37530)) = box30251_1_gram64_run0 := by decide +kernel

private theorem box30251_1_gram64_run : box30251_1_gram63_left.bind (run row30251Orientation.signs 3 0x53a775a37530) = box30251_1_gram64_run0 :=
  box30251_1_gram64_run0_eq

def box30251_1_gram64 : Tree 12 := .close 3 0x53a775a37530
private theorem box30251_1_gram64_checked : box30251_1_gram64.checkToFrom row30251Orientation.signs (fun _ => false) box30251_1_gram63_left = true :=
  Tree.checkToFrom_close_eq box30251_1_gram64_run (by decide +kernel)

private def box30251_1_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_1_gram63_right.bind (run row30251Orientation.signs 21 0x10858063605286a0a620a086a673657360a2a062a05176806087a186a6857583a083a853875361538053))).map Grid.toRows)
private def box30251_1_gram65_run0 : Option (Grid 12) := box30251_1_gram65_run0Rows.map Grid.ofRows
private theorem box30251_1_gram65_run0_eq : (box30251_1_gram63_right.bind (run row30251Orientation.signs 21 0x10858063605286a0a620a086a673657360a2a062a05176806087a186a6857583a083a853875361538053)) = box30251_1_gram65_run0 := by decide +kernel

private theorem box30251_1_gram65_run : box30251_1_gram63_right.bind (run row30251Orientation.signs 21 0x10858063605286a0a620a086a673657360a2a062a05176806087a186a6857583a083a853875361538053) = box30251_1_gram65_run0 :=
  box30251_1_gram65_run0_eq

def box30251_1_gram65 : Tree 12 := .close 21 0x10858063605286a0a620a086a673657360a2a062a05176806087a186a6857583a083a853875361538053
private theorem box30251_1_gram65_checked : box30251_1_gram65.checkToFrom row30251Orientation.signs (fun _ => false) box30251_1_gram63_right = true :=
  Tree.checkToFrom_close_eq box30251_1_gram65_run (by decide +kernel)

def box30251_1_gram63 : Tree 12 := .split 6 0xa67376806120807387a3a853 3 5 (-56155429355529) box30251_1_gram64 box30251_1_gram65
private theorem box30251_1_gram63_checked : box30251_1_gram63.checkToFrom row30251Orientation.signs (fun _ => false) box30251_1_gram62_left = true :=
  Tree.checkToFrom_split_eq box30251_1_gram63_run box30251_1_gram63_left_eq box30251_1_gram63_right_eq box30251_1_gram64_checked box30251_1_gram65_checked

private def box30251_1_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_1_gram62_right.bind (run row30251Orientation.signs 3 0xa673768087a3))).map Grid.toRows)
private def box30251_1_gram66_run0 : Option (Grid 12) := box30251_1_gram66_run0Rows.map Grid.ofRows
private theorem box30251_1_gram66_run0_eq : (box30251_1_gram62_right.bind (run row30251Orientation.signs 3 0xa673768087a3)) = box30251_1_gram66_run0 := by decide +kernel

private theorem box30251_1_gram66_run : box30251_1_gram62_right.bind (run row30251Orientation.signs 3 0xa673768087a3) = box30251_1_gram66_run0 :=
  box30251_1_gram66_run0_eq

private def box30251_1_gram66_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_1_gram66_run0 0 0 3 5 (-56048504612805) false).map Grid.toRows)
private def box30251_1_gram66_left : Option (Grid 12) := box30251_1_gram66_leftRows.map Grid.ofRows
private theorem box30251_1_gram66_left_eq : splitChild? row30251Orientation.signs box30251_1_gram66_run0 0 0 3 5 (-56048504612805) false = box30251_1_gram66_left := by decide +kernel

private def box30251_1_gram66_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_1_gram66_run0 0 0 3 5 (-56048504612805) true).map Grid.toRows)
private def box30251_1_gram66_right : Option (Grid 12) := box30251_1_gram66_rightRows.map Grid.ofRows
private theorem box30251_1_gram66_right_eq : splitChild? row30251Orientation.signs box30251_1_gram66_run0 0 0 3 5 (-56048504612805) true = box30251_1_gram66_right := by decide +kernel

private def box30251_1_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_1_gram66_left.bind (run row30251Orientation.signs 15 0xa380a85080a780a3a08380738753a062a6528730652075a3a85380536053))).map Grid.toRows)
private def box30251_1_gram67_run0 : Option (Grid 12) := box30251_1_gram67_run0Rows.map Grid.ofRows
private theorem box30251_1_gram67_run0_eq : (box30251_1_gram66_left.bind (run row30251Orientation.signs 15 0xa380a85080a780a3a08380738753a062a6528730652075a3a85380536053)) = box30251_1_gram67_run0 := by decide +kernel

private theorem box30251_1_gram67_run : box30251_1_gram66_left.bind (run row30251Orientation.signs 15 0xa380a85080a780a3a08380738753a062a6528730652075a3a85380536053) = box30251_1_gram67_run0 :=
  box30251_1_gram67_run0_eq

def box30251_1_gram67 : Tree 12 := .close 15 0xa380a85080a780a3a08380738753a062a6528730652075a3a85380536053
private theorem box30251_1_gram67_checked : box30251_1_gram67.checkToFrom row30251Orientation.signs (fun _ => false) box30251_1_gram66_left = true :=
  Tree.checkToFrom_close_eq box30251_1_gram67_run (by decide +kernel)

private def box30251_1_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_1_gram66_right.bind (run row30251Orientation.signs 24 0xa062a052a260a650a685a08380635063605365826052a051a18661858265a673657376806120a68575a3a85380536053))).map Grid.toRows)
private def box30251_1_gram68_run0 : Option (Grid 12) := box30251_1_gram68_run0Rows.map Grid.ofRows
private theorem box30251_1_gram68_run0_eq : (box30251_1_gram66_right.bind (run row30251Orientation.signs 24 0xa062a052a260a650a685a08380635063605365826052a051a18661858265a673657376806120a68575a3a85380536053)) = box30251_1_gram68_run0 := by decide +kernel

private theorem box30251_1_gram68_run : box30251_1_gram66_right.bind (run row30251Orientation.signs 24 0xa062a052a260a650a685a08380635063605365826052a051a18661858265a673657376806120a68575a3a85380536053) = box30251_1_gram68_run0 :=
  box30251_1_gram68_run0_eq

def box30251_1_gram68 : Tree 12 := .close 24 0xa062a052a260a650a685a08380635063605365826052a051a18661858265a673657376806120a68575a3a85380536053
private theorem box30251_1_gram68_checked : box30251_1_gram68.checkToFrom row30251Orientation.signs (fun _ => false) box30251_1_gram66_right = true :=
  Tree.checkToFrom_close_eq box30251_1_gram68_run (by decide +kernel)

def box30251_1_gram66 : Tree 12 := .split 3 0xa673768087a3 3 5 (-56048504612805) box30251_1_gram67 box30251_1_gram68
private theorem box30251_1_gram66_checked : box30251_1_gram66.checkToFrom row30251Orientation.signs (fun _ => false) box30251_1_gram62_right = true :=
  Tree.checkToFrom_split_eq box30251_1_gram66_run box30251_1_gram66_left_eq box30251_1_gram66_right_eq box30251_1_gram67_checked box30251_1_gram68_checked

def box30251_1_gram62 : Tree 12 := .split 3 0xa051a1822150 3 10 (-157065249771695) box30251_1_gram63 box30251_1_gram66
private theorem box30251_1_gram62_checked : box30251_1_gram62.checkToFrom row30251Orientation.signs (fun _ => false) box30251_1_gram61_left = true :=
  Tree.checkToFrom_split_eq box30251_1_gram62_run box30251_1_gram62_left_eq box30251_1_gram62_right_eq box30251_1_gram63_checked box30251_1_gram66_checked

private def box30251_1_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_1_gram61_right.bind (run row30251Orientation.signs 13 0xa865a873a673a65276808760653053a750636053605280517530))).map Grid.toRows)
private def box30251_1_gram69_run0 : Option (Grid 12) := box30251_1_gram69_run0Rows.map Grid.ofRows
private theorem box30251_1_gram69_run0_eq : (box30251_1_gram61_right.bind (run row30251Orientation.signs 13 0xa865a873a673a65276808760653053a750636053605280517530)) = box30251_1_gram69_run0 := by decide +kernel

private theorem box30251_1_gram69_run : box30251_1_gram61_right.bind (run row30251Orientation.signs 13 0xa865a873a673a65276808760653053a750636053605280517530) = box30251_1_gram69_run0 :=
  box30251_1_gram69_run0_eq

def box30251_1_gram69 : Tree 12 := .close 13 0xa865a873a673a65276808760653053a750636053605280517530
private theorem box30251_1_gram69_checked : box30251_1_gram69.checkToFrom row30251Orientation.signs (fun _ => false) box30251_1_gram61_right = true :=
  Tree.checkToFrom_close_eq box30251_1_gram69_run (by decide +kernel)

def box30251_1_gram61 : Tree 12 := .split 0 0x0 0 5 (157065249771694) box30251_1_gram62 box30251_1_gram69
private theorem box30251_1_gram61_checked : box30251_1_gram61.checkToFrom row30251Orientation.signs (fun _ => false) box30251_1_gram59_right = true :=
  Tree.checkToFrom_split_eq box30251_1_gram61_run box30251_1_gram61_left_eq box30251_1_gram61_right_eq box30251_1_gram62_checked box30251_1_gram69_checked

def box30251_1_gram59 : Tree 12 := .split 0 0x0 3 5 (-97416274995970) box30251_1_gram60 box30251_1_gram61
private theorem box30251_1_gram59_checked : box30251_1_gram59.checkToFrom row30251Orientation.signs (fun _ => false) box30251_1_gram58_left = true :=
  Tree.checkToFrom_split_eq box30251_1_gram59_run box30251_1_gram59_left_eq box30251_1_gram59_right_eq box30251_1_gram60_checked box30251_1_gram61_checked

private theorem box30251_1_gram70_run : box30251_1_gram58_right.bind (run row30251Orientation.signs 0 0x0) = box30251_1_gram58_right :=
  run_from_zero row30251Orientation.signs 0 box30251_1_gram58_right

private def box30251_1_gram70_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_1_gram58_right 0 0 3 5 (-97416274995970) false).map Grid.toRows)
private def box30251_1_gram70_left : Option (Grid 12) := box30251_1_gram70_leftRows.map Grid.ofRows
private theorem box30251_1_gram70_left_eq : splitChild? row30251Orientation.signs box30251_1_gram58_right 0 0 3 5 (-97416274995970) false = box30251_1_gram70_left := by decide +kernel

private def box30251_1_gram70_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_1_gram58_right 0 0 3 5 (-97416274995970) true).map Grid.toRows)
private def box30251_1_gram70_right : Option (Grid 12) := box30251_1_gram70_rightRows.map Grid.ofRows
private theorem box30251_1_gram70_right_eq : splitChild? row30251Orientation.signs box30251_1_gram58_right 0 0 3 5 (-97416274995970) true = box30251_1_gram70_right := by decide +kernel

private def box30251_1_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_1_gram70_left.bind (run row30251Orientation.signs 1 0x6053))).map Grid.toRows)
private def box30251_1_gram71_run0 : Option (Grid 12) := box30251_1_gram71_run0Rows.map Grid.ofRows
private theorem box30251_1_gram71_run0_eq : (box30251_1_gram70_left.bind (run row30251Orientation.signs 1 0x6053)) = box30251_1_gram71_run0 := by decide +kernel

private theorem box30251_1_gram71_run : box30251_1_gram70_left.bind (run row30251Orientation.signs 1 0x6053) = box30251_1_gram71_run0 :=
  box30251_1_gram71_run0_eq

def box30251_1_gram71 : Tree 12 := .close 1 0x6053
private theorem box30251_1_gram71_checked : box30251_1_gram71.checkToFrom row30251Orientation.signs (fun _ => false) box30251_1_gram70_left = true :=
  Tree.checkToFrom_close_eq box30251_1_gram71_run (by decide +kernel)

private theorem box30251_1_gram72_run : box30251_1_gram70_right.bind (run row30251Orientation.signs 0 0x0) = box30251_1_gram70_right :=
  run_from_zero row30251Orientation.signs 0 box30251_1_gram70_right

private def box30251_1_gram72_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_1_gram70_right 0 0 0 5 (157065249771694) false).map Grid.toRows)
private def box30251_1_gram72_left : Option (Grid 12) := box30251_1_gram72_leftRows.map Grid.ofRows
private theorem box30251_1_gram72_left_eq : splitChild? row30251Orientation.signs box30251_1_gram70_right 0 0 0 5 (157065249771694) false = box30251_1_gram72_left := by decide +kernel

private def box30251_1_gram72_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_1_gram70_right 0 0 0 5 (157065249771694) true).map Grid.toRows)
private def box30251_1_gram72_right : Option (Grid 12) := box30251_1_gram72_rightRows.map Grid.ofRows
private theorem box30251_1_gram72_right_eq : splitChild? row30251Orientation.signs box30251_1_gram70_right 0 0 0 5 (157065249771694) true = box30251_1_gram72_right := by decide +kernel

private def box30251_1_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_1_gram72_left.bind (run row30251Orientation.signs 4 0xa0516120a1822150))).map Grid.toRows)
private def box30251_1_gram73_run0 : Option (Grid 12) := box30251_1_gram73_run0Rows.map Grid.ofRows
private theorem box30251_1_gram73_run0_eq : (box30251_1_gram72_left.bind (run row30251Orientation.signs 4 0xa0516120a1822150)) = box30251_1_gram73_run0 := by decide +kernel

private theorem box30251_1_gram73_run : box30251_1_gram72_left.bind (run row30251Orientation.signs 4 0xa0516120a1822150) = box30251_1_gram73_run0 :=
  box30251_1_gram73_run0_eq

private def box30251_1_gram73_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_1_gram73_run0 0 0 3 10 (-62142239410325) false).map Grid.toRows)
private def box30251_1_gram73_left : Option (Grid 12) := box30251_1_gram73_leftRows.map Grid.ofRows
private theorem box30251_1_gram73_left_eq : splitChild? row30251Orientation.signs box30251_1_gram73_run0 0 0 3 10 (-62142239410325) false = box30251_1_gram73_left := by decide +kernel

private def box30251_1_gram73_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_1_gram73_run0 0 0 3 10 (-62142239410325) true).map Grid.toRows)
private def box30251_1_gram73_right : Option (Grid 12) := box30251_1_gram73_rightRows.map Grid.ofRows
private theorem box30251_1_gram73_right_eq : splitChild? row30251Orientation.signs box30251_1_gram73_run0 0 0 3 10 (-62142239410325) true = box30251_1_gram73_right := by decide +kernel

private def box30251_1_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_1_gram73_left.bind (run row30251Orientation.signs 1 0xa673))).map Grid.toRows)
private def box30251_1_gram74_run0 : Option (Grid 12) := box30251_1_gram74_run0Rows.map Grid.ofRows
private theorem box30251_1_gram74_run0_eq : (box30251_1_gram73_left.bind (run row30251Orientation.signs 1 0xa673)) = box30251_1_gram74_run0 := by decide +kernel

private theorem box30251_1_gram74_run : box30251_1_gram73_left.bind (run row30251Orientation.signs 1 0xa673) = box30251_1_gram74_run0 :=
  box30251_1_gram74_run0_eq

private def box30251_1_gram74_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_1_gram74_run0 0 0 3 5 (-56048504612805) false).map Grid.toRows)
private def box30251_1_gram74_left : Option (Grid 12) := box30251_1_gram74_leftRows.map Grid.ofRows
private theorem box30251_1_gram74_left_eq : splitChild? row30251Orientation.signs box30251_1_gram74_run0 0 0 3 5 (-56048504612805) false = box30251_1_gram74_left := by decide +kernel

private def box30251_1_gram74_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_1_gram74_run0 0 0 3 5 (-56048504612805) true).map Grid.toRows)
private def box30251_1_gram74_right : Option (Grid 12) := box30251_1_gram74_rightRows.map Grid.ofRows
private theorem box30251_1_gram74_right_eq : splitChild? row30251Orientation.signs box30251_1_gram74_run0 0 0 3 5 (-56048504612805) true = box30251_1_gram74_right := by decide +kernel

private def box30251_1_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_1_gram74_left.bind (run row30251Orientation.signs 18 0x87a0a870a85080a780a570638753a05176808730a18680a587a375a3a8536153a0536053))).map Grid.toRows)
private def box30251_1_gram75_run0 : Option (Grid 12) := box30251_1_gram75_run0Rows.map Grid.ofRows
private theorem box30251_1_gram75_run0_eq : (box30251_1_gram74_left.bind (run row30251Orientation.signs 18 0x87a0a870a85080a780a570638753a05176808730a18680a587a375a3a8536153a0536053)) = box30251_1_gram75_run0 := by decide +kernel

private theorem box30251_1_gram75_run : box30251_1_gram74_left.bind (run row30251Orientation.signs 18 0x87a0a870a85080a780a570638753a05176808730a18680a587a375a3a8536153a0536053) = box30251_1_gram75_run0 :=
  box30251_1_gram75_run0_eq

def box30251_1_gram75 : Tree 12 := .close 18 0x87a0a870a85080a780a570638753a05176808730a18680a587a375a3a8536153a0536053
private theorem box30251_1_gram75_checked : box30251_1_gram75.checkToFrom row30251Orientation.signs (fun _ => false) box30251_1_gram74_left = true :=
  Tree.checkToFrom_close_eq box30251_1_gram75_run (by decide +kernel)

private def box30251_1_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_1_gram74_right.bind (run row30251Orientation.signs 7 0xa673768075a3a0836083a8538053))).map Grid.toRows)
private def box30251_1_gram76_run0 : Option (Grid 12) := box30251_1_gram76_run0Rows.map Grid.ofRows
private theorem box30251_1_gram76_run0_eq : (box30251_1_gram74_right.bind (run row30251Orientation.signs 7 0xa673768075a3a0836083a8538053)) = box30251_1_gram76_run0 := by decide +kernel

private theorem box30251_1_gram76_run : box30251_1_gram74_right.bind (run row30251Orientation.signs 7 0xa673768075a3a0836083a8538053) = box30251_1_gram76_run0 :=
  box30251_1_gram76_run0_eq

private def box30251_1_gram76_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_1_gram76_run0 0 0 0 5 (133334497181351) false).map Grid.toRows)
private def box30251_1_gram76_left : Option (Grid 12) := box30251_1_gram76_leftRows.map Grid.ofRows
private theorem box30251_1_gram76_left_eq : splitChild? row30251Orientation.signs box30251_1_gram76_run0 0 0 0 5 (133334497181351) false = box30251_1_gram76_left := by decide +kernel

private def box30251_1_gram76_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_1_gram76_run0 0 0 0 5 (133334497181351) true).map Grid.toRows)
private def box30251_1_gram76_right : Option (Grid 12) := box30251_1_gram76_rightRows.map Grid.ofRows
private theorem box30251_1_gram76_right_eq : splitChild? row30251Orientation.signs box30251_1_gram76_run0 0 0 0 5 (133334497181351) true = box30251_1_gram76_right := by decide +kernel

private def box30251_1_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_1_gram76_left.bind (run row30251Orientation.signs 10 0xa630a620a0626032321031a5a673a18276502150))).map Grid.toRows)
private def box30251_1_gram77_run0 : Option (Grid 12) := box30251_1_gram77_run0Rows.map Grid.ofRows
private theorem box30251_1_gram77_run0_eq : (box30251_1_gram76_left.bind (run row30251Orientation.signs 10 0xa630a620a0626032321031a5a673a18276502150)) = box30251_1_gram77_run0 := by decide +kernel

private theorem box30251_1_gram77_run : box30251_1_gram76_left.bind (run row30251Orientation.signs 10 0xa630a620a0626032321031a5a673a18276502150) = box30251_1_gram77_run0 :=
  box30251_1_gram77_run0_eq

def box30251_1_gram77 : Tree 12 := .close 10 0xa630a620a0626032321031a5a673a18276502150
private theorem box30251_1_gram77_checked : box30251_1_gram77.checkToFrom row30251Orientation.signs (fun _ => false) box30251_1_gram76_left = true :=
  Tree.checkToFrom_close_eq box30251_1_gram77_run (by decide +kernel)

private def box30251_1_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_1_gram76_right.bind (run row30251Orientation.signs 7 0x6320321031a560a2a18260522150))).map Grid.toRows)
private def box30251_1_gram78_run0 : Option (Grid 12) := box30251_1_gram78_run0Rows.map Grid.ofRows
private theorem box30251_1_gram78_run0_eq : (box30251_1_gram76_right.bind (run row30251Orientation.signs 7 0x6320321031a560a2a18260522150)) = box30251_1_gram78_run0 := by decide +kernel

private theorem box30251_1_gram78_run : box30251_1_gram76_right.bind (run row30251Orientation.signs 7 0x6320321031a560a2a18260522150) = box30251_1_gram78_run0 :=
  box30251_1_gram78_run0_eq

def box30251_1_gram78 : Tree 12 := .close 7 0x6320321031a560a2a18260522150
private theorem box30251_1_gram78_checked : box30251_1_gram78.checkToFrom row30251Orientation.signs (fun _ => false) box30251_1_gram76_right = true :=
  Tree.checkToFrom_close_eq box30251_1_gram78_run (by decide +kernel)

def box30251_1_gram76 : Tree 12 := .split 7 0xa673768075a3a0836083a8538053 0 5 (133334497181351) box30251_1_gram77 box30251_1_gram78
private theorem box30251_1_gram76_checked : box30251_1_gram76.checkToFrom row30251Orientation.signs (fun _ => false) box30251_1_gram74_right = true :=
  Tree.checkToFrom_split_eq box30251_1_gram76_run box30251_1_gram76_left_eq box30251_1_gram76_right_eq box30251_1_gram77_checked box30251_1_gram78_checked

def box30251_1_gram74 : Tree 12 := .split 1 0xa673 3 5 (-56048504612805) box30251_1_gram75 box30251_1_gram76
private theorem box30251_1_gram74_checked : box30251_1_gram74.checkToFrom row30251Orientation.signs (fun _ => false) box30251_1_gram73_left = true :=
  Tree.checkToFrom_split_eq box30251_1_gram74_run box30251_1_gram74_left_eq box30251_1_gram74_right_eq box30251_1_gram75_checked box30251_1_gram76_checked

private def box30251_1_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_1_gram73_right.bind (run row30251Orientation.signs 5 0x603232a0a051a120a073))).map Grid.toRows)
private def box30251_1_gram79_run0 : Option (Grid 12) := box30251_1_gram79_run0Rows.map Grid.ofRows
private theorem box30251_1_gram79_run0_eq : (box30251_1_gram73_right.bind (run row30251Orientation.signs 5 0x603232a0a051a120a073)) = box30251_1_gram79_run0 := by decide +kernel

private theorem box30251_1_gram79_run : box30251_1_gram73_right.bind (run row30251Orientation.signs 5 0x603232a0a051a120a073) = box30251_1_gram79_run0 :=
  box30251_1_gram79_run0_eq

def box30251_1_gram79 : Tree 12 := .close 5 0x603232a0a051a120a073
private theorem box30251_1_gram79_checked : box30251_1_gram79.checkToFrom row30251Orientation.signs (fun _ => false) box30251_1_gram73_right = true :=
  Tree.checkToFrom_close_eq box30251_1_gram79_run (by decide +kernel)

def box30251_1_gram73 : Tree 12 := .split 4 0xa0516120a1822150 3 10 (-62142239410325) box30251_1_gram74 box30251_1_gram79
private theorem box30251_1_gram73_checked : box30251_1_gram73.checkToFrom row30251Orientation.signs (fun _ => false) box30251_1_gram72_left = true :=
  Tree.checkToFrom_split_eq box30251_1_gram73_run box30251_1_gram73_left_eq box30251_1_gram73_right_eq box30251_1_gram74_checked box30251_1_gram79_checked

private def box30251_1_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_1_gram72_right.bind (run row30251Orientation.signs 6 0x108580636052652060536052))).map Grid.toRows)
private def box30251_1_gram80_run0 : Option (Grid 12) := box30251_1_gram80_run0Rows.map Grid.ofRows
private theorem box30251_1_gram80_run0_eq : (box30251_1_gram72_right.bind (run row30251Orientation.signs 6 0x108580636052652060536052)) = box30251_1_gram80_run0 := by decide +kernel

private theorem box30251_1_gram80_run : box30251_1_gram72_right.bind (run row30251Orientation.signs 6 0x108580636052652060536052) = box30251_1_gram80_run0 :=
  box30251_1_gram80_run0_eq

def box30251_1_gram80 : Tree 12 := .close 6 0x108580636052652060536052
private theorem box30251_1_gram80_checked : box30251_1_gram80.checkToFrom row30251Orientation.signs (fun _ => false) box30251_1_gram72_right = true :=
  Tree.checkToFrom_close_eq box30251_1_gram80_run (by decide +kernel)

def box30251_1_gram72 : Tree 12 := .split 0 0x0 0 5 (157065249771694) box30251_1_gram73 box30251_1_gram80
private theorem box30251_1_gram72_checked : box30251_1_gram72.checkToFrom row30251Orientation.signs (fun _ => false) box30251_1_gram70_right = true :=
  Tree.checkToFrom_split_eq box30251_1_gram72_run box30251_1_gram72_left_eq box30251_1_gram72_right_eq box30251_1_gram73_checked box30251_1_gram80_checked

def box30251_1_gram70 : Tree 12 := .split 0 0x0 3 5 (-97416274995970) box30251_1_gram71 box30251_1_gram72
private theorem box30251_1_gram70_checked : box30251_1_gram70.checkToFrom row30251Orientation.signs (fun _ => false) box30251_1_gram58_right = true :=
  Tree.checkToFrom_split_eq box30251_1_gram70_run box30251_1_gram70_left_eq box30251_1_gram70_right_eq box30251_1_gram71_checked box30251_1_gram72_checked

def box30251_1_gram58 : Tree 12 := .split 3 0x608360528051 3 10 (-109603744591010) box30251_1_gram59 box30251_1_gram70
theorem box30251_1_gram58_checked : box30251_1_gram58.checkToFrom row30251Orientation.signs (fun _ => false) box30251_1_gram0_right = true :=
  Tree.checkToFrom_split_eq box30251_1_gram58_run box30251_1_gram58_left_eq box30251_1_gram58_right_eq box30251_1_gram59_checked box30251_1_gram70_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
