module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30251Box02.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30251Box02.Bounds

/-! # Gram checks for row 30251 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30251_2_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_2_gram0_right.bind (run row30251Orientation.signs 4 0x7130318060528051))).map Grid.toRows)
private def box30251_2_gram60_run0 : Option (Grid 12) := box30251_2_gram60_run0Rows.map Grid.ofRows
private theorem box30251_2_gram60_run0_eq : (box30251_2_gram0_right.bind (run row30251Orientation.signs 4 0x7130318060528051)) = box30251_2_gram60_run0 := by decide +kernel

private theorem box30251_2_gram60_run : box30251_2_gram0_right.bind (run row30251Orientation.signs 4 0x7130318060528051) = box30251_2_gram60_run0 :=
  box30251_2_gram60_run0_eq

private def box30251_2_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_2_gram60_run0 0 0 3 10 (-110324860391599) false).map Grid.toRows)
private def box30251_2_gram60_left : Option (Grid 12) := box30251_2_gram60_leftRows.map Grid.ofRows
private theorem box30251_2_gram60_left_eq : splitChild? row30251Orientation.signs box30251_2_gram60_run0 0 0 3 10 (-110324860391599) false = box30251_2_gram60_left := by decide +kernel

private def box30251_2_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_2_gram60_run0 0 0 3 10 (-110324860391599) true).map Grid.toRows)
private def box30251_2_gram60_right : Option (Grid 12) := box30251_2_gram60_rightRows.map Grid.ofRows
private theorem box30251_2_gram60_right_eq : splitChild? row30251Orientation.signs box30251_2_gram60_run0 0 0 3 10 (-110324860391599) true = box30251_2_gram60_right := by decide +kernel

private theorem box30251_2_gram61_run : box30251_2_gram60_left.bind (run row30251Orientation.signs 0 0x0) = box30251_2_gram60_left :=
  run_from_zero row30251Orientation.signs 0 box30251_2_gram60_left

private def box30251_2_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_2_gram60_left 0 0 3 5 (-97175437274103) false).map Grid.toRows)
private def box30251_2_gram61_left : Option (Grid 12) := box30251_2_gram61_leftRows.map Grid.ofRows
private theorem box30251_2_gram61_left_eq : splitChild? row30251Orientation.signs box30251_2_gram60_left 0 0 3 5 (-97175437274103) false = box30251_2_gram61_left := by decide +kernel

private def box30251_2_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_2_gram60_left 0 0 3 5 (-97175437274103) true).map Grid.toRows)
private def box30251_2_gram61_right : Option (Grid 12) := box30251_2_gram61_rightRows.map Grid.ofRows
private theorem box30251_2_gram61_right_eq : splitChild? row30251Orientation.signs box30251_2_gram60_left 0 0 3 5 (-97175437274103) true = box30251_2_gram61_right := by decide +kernel

private def box30251_2_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_2_gram61_left.bind (run row30251Orientation.signs 1 0x6053))).map Grid.toRows)
private def box30251_2_gram62_run0 : Option (Grid 12) := box30251_2_gram62_run0Rows.map Grid.ofRows
private theorem box30251_2_gram62_run0_eq : (box30251_2_gram61_left.bind (run row30251Orientation.signs 1 0x6053)) = box30251_2_gram62_run0 := by decide +kernel

private theorem box30251_2_gram62_run : box30251_2_gram61_left.bind (run row30251Orientation.signs 1 0x6053) = box30251_2_gram62_run0 :=
  box30251_2_gram62_run0_eq

def box30251_2_gram62 : Tree 12 := .close 1 0x6053
private theorem box30251_2_gram62_checked : box30251_2_gram62.checkToFrom row30251Orientation.signs (fun _ => false) box30251_2_gram61_left = true :=
  Tree.checkToFrom_close_eq box30251_2_gram62_run (by decide +kernel)

private def box30251_2_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_2_gram61_right.bind (run row30251Orientation.signs 1 0x6053))).map Grid.toRows)
private def box30251_2_gram63_run0 : Option (Grid 12) := box30251_2_gram63_run0Rows.map Grid.ofRows
private theorem box30251_2_gram63_run0_eq : (box30251_2_gram61_right.bind (run row30251Orientation.signs 1 0x6053)) = box30251_2_gram63_run0 := by decide +kernel

private theorem box30251_2_gram63_run : box30251_2_gram61_right.bind (run row30251Orientation.signs 1 0x6053) = box30251_2_gram63_run0 :=
  box30251_2_gram63_run0_eq

private def box30251_2_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_2_gram63_run0 0 0 0 5 (157610525625455) false).map Grid.toRows)
private def box30251_2_gram63_left : Option (Grid 12) := box30251_2_gram63_leftRows.map Grid.ofRows
private theorem box30251_2_gram63_left_eq : splitChild? row30251Orientation.signs box30251_2_gram63_run0 0 0 0 5 (157610525625455) false = box30251_2_gram63_left := by decide +kernel

private def box30251_2_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_2_gram63_run0 0 0 0 5 (157610525625455) true).map Grid.toRows)
private def box30251_2_gram63_right : Option (Grid 12) := box30251_2_gram63_rightRows.map Grid.ofRows
private theorem box30251_2_gram63_right_eq : splitChild? row30251Orientation.signs box30251_2_gram63_run0 0 0 0 5 (157610525625455) true = box30251_2_gram63_right := by decide +kernel

private def box30251_2_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_2_gram63_left.bind (run row30251Orientation.signs 3 0xa051a1822150))).map Grid.toRows)
private def box30251_2_gram64_run0 : Option (Grid 12) := box30251_2_gram64_run0Rows.map Grid.ofRows
private theorem box30251_2_gram64_run0_eq : (box30251_2_gram63_left.bind (run row30251Orientation.signs 3 0xa051a1822150)) = box30251_2_gram64_run0 := by decide +kernel

private theorem box30251_2_gram64_run : box30251_2_gram63_left.bind (run row30251Orientation.signs 3 0xa051a1822150) = box30251_2_gram64_run0 :=
  box30251_2_gram64_run0_eq

private def box30251_2_gram64_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_2_gram64_run0 0 0 3 10 (-157610525625456) false).map Grid.toRows)
private def box30251_2_gram64_left : Option (Grid 12) := box30251_2_gram64_leftRows.map Grid.ofRows
private theorem box30251_2_gram64_left_eq : splitChild? row30251Orientation.signs box30251_2_gram64_run0 0 0 3 10 (-157610525625456) false = box30251_2_gram64_left := by decide +kernel

private def box30251_2_gram64_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_2_gram64_run0 0 0 3 10 (-157610525625456) true).map Grid.toRows)
private def box30251_2_gram64_right : Option (Grid 12) := box30251_2_gram64_rightRows.map Grid.ofRows
private theorem box30251_2_gram64_right_eq : splitChild? row30251Orientation.signs box30251_2_gram64_run0 0 0 3 10 (-157610525625456) true = box30251_2_gram64_right := by decide +kernel

private def box30251_2_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_2_gram64_left.bind (run row30251Orientation.signs 3 0x807387a3a853))).map Grid.toRows)
private def box30251_2_gram65_run0 : Option (Grid 12) := box30251_2_gram65_run0Rows.map Grid.ofRows
private theorem box30251_2_gram65_run0_eq : (box30251_2_gram64_left.bind (run row30251Orientation.signs 3 0x807387a3a853)) = box30251_2_gram65_run0 := by decide +kernel

private theorem box30251_2_gram65_run : box30251_2_gram64_left.bind (run row30251Orientation.signs 3 0x807387a3a853) = box30251_2_gram65_run0 :=
  box30251_2_gram65_run0_eq

private def box30251_2_gram65_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_2_gram65_run0 0 0 3 5 (-56465011181173) false).map Grid.toRows)
private def box30251_2_gram65_left : Option (Grid 12) := box30251_2_gram65_leftRows.map Grid.ofRows
private theorem box30251_2_gram65_left_eq : splitChild? row30251Orientation.signs box30251_2_gram65_run0 0 0 3 5 (-56465011181173) false = box30251_2_gram65_left := by decide +kernel

private def box30251_2_gram65_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_2_gram65_run0 0 0 3 5 (-56465011181173) true).map Grid.toRows)
private def box30251_2_gram65_right : Option (Grid 12) := box30251_2_gram65_rightRows.map Grid.ofRows
private theorem box30251_2_gram65_right_eq : splitChild? row30251Orientation.signs box30251_2_gram65_run0 0 0 3 5 (-56465011181173) true = box30251_2_gram65_right := by decide +kernel

private def box30251_2_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_2_gram65_left.bind (run row30251Orientation.signs 2 0x53a77530))).map Grid.toRows)
private def box30251_2_gram66_run0 : Option (Grid 12) := box30251_2_gram66_run0Rows.map Grid.ofRows
private theorem box30251_2_gram66_run0_eq : (box30251_2_gram65_left.bind (run row30251Orientation.signs 2 0x53a77530)) = box30251_2_gram66_run0 := by decide +kernel

private theorem box30251_2_gram66_run : box30251_2_gram65_left.bind (run row30251Orientation.signs 2 0x53a77530) = box30251_2_gram66_run0 :=
  box30251_2_gram66_run0_eq

def box30251_2_gram66 : Tree 12 := .close 2 0x53a77530
private theorem box30251_2_gram66_checked : box30251_2_gram66.checkToFrom row30251Orientation.signs (fun _ => false) box30251_2_gram65_left = true :=
  Tree.checkToFrom_close_eq box30251_2_gram66_run (by decide +kernel)

private def box30251_2_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_2_gram65_right.bind (run row30251Orientation.signs 20 0xa62060a880a6a086a06260526087a0837083a6736573a85387538053768053a76087758387538053))).map Grid.toRows)
private def box30251_2_gram67_run0 : Option (Grid 12) := box30251_2_gram67_run0Rows.map Grid.ofRows
private theorem box30251_2_gram67_run0_eq : (box30251_2_gram65_right.bind (run row30251Orientation.signs 20 0xa62060a880a6a086a06260526087a0837083a6736573a85387538053768053a76087758387538053)) = box30251_2_gram67_run0 := by decide +kernel

private theorem box30251_2_gram67_run : box30251_2_gram65_right.bind (run row30251Orientation.signs 20 0xa62060a880a6a086a06260526087a0837083a6736573a85387538053768053a76087758387538053) = box30251_2_gram67_run0 :=
  box30251_2_gram67_run0_eq

def box30251_2_gram67 : Tree 12 := .close 20 0xa62060a880a6a086a06260526087a0837083a6736573a85387538053768053a76087758387538053
private theorem box30251_2_gram67_checked : box30251_2_gram67.checkToFrom row30251Orientation.signs (fun _ => false) box30251_2_gram65_right = true :=
  Tree.checkToFrom_close_eq box30251_2_gram67_run (by decide +kernel)

def box30251_2_gram65 : Tree 12 := .split 3 0x807387a3a853 3 5 (-56465011181173) box30251_2_gram66 box30251_2_gram67
private theorem box30251_2_gram65_checked : box30251_2_gram65.checkToFrom row30251Orientation.signs (fun _ => false) box30251_2_gram64_left = true :=
  Tree.checkToFrom_split_eq box30251_2_gram65_run box30251_2_gram65_left_eq box30251_2_gram65_right_eq box30251_2_gram66_checked box30251_2_gram67_checked

private def box30251_2_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_2_gram64_right.bind (run row30251Orientation.signs 4 0xa673768087a375a3))).map Grid.toRows)
private def box30251_2_gram68_run0 : Option (Grid 12) := box30251_2_gram68_run0Rows.map Grid.ofRows
private theorem box30251_2_gram68_run0_eq : (box30251_2_gram64_right.bind (run row30251Orientation.signs 4 0xa673768087a375a3)) = box30251_2_gram68_run0 := by decide +kernel

private theorem box30251_2_gram68_run : box30251_2_gram64_right.bind (run row30251Orientation.signs 4 0xa673768087a375a3) = box30251_2_gram68_run0 :=
  box30251_2_gram68_run0_eq

private def box30251_2_gram68_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_2_gram68_run0 0 0 3 5 (-56464483598995) false).map Grid.toRows)
private def box30251_2_gram68_left : Option (Grid 12) := box30251_2_gram68_leftRows.map Grid.ofRows
private theorem box30251_2_gram68_left_eq : splitChild? row30251Orientation.signs box30251_2_gram68_run0 0 0 3 5 (-56464483598995) false = box30251_2_gram68_left := by decide +kernel

private def box30251_2_gram68_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_2_gram68_run0 0 0 3 5 (-56464483598995) true).map Grid.toRows)
private def box30251_2_gram68_right : Option (Grid 12) := box30251_2_gram68_rightRows.map Grid.ofRows
private theorem box30251_2_gram68_right_eq : splitChild? row30251Orientation.signs box30251_2_gram68_run0 0 0 3 5 (-56464483598995) true = box30251_2_gram68_right := by decide +kernel

private def box30251_2_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_2_gram68_left.bind (run row30251Orientation.signs 20 0xa85080a7a083807370638753a062a652768187306520612071a575a3a85387536153805360537530))).map Grid.toRows)
private def box30251_2_gram69_run0 : Option (Grid 12) := box30251_2_gram69_run0Rows.map Grid.ofRows
private theorem box30251_2_gram69_run0_eq : (box30251_2_gram68_left.bind (run row30251Orientation.signs 20 0xa85080a7a083807370638753a062a652768187306520612071a575a3a85387536153805360537530)) = box30251_2_gram69_run0 := by decide +kernel

private theorem box30251_2_gram69_run : box30251_2_gram68_left.bind (run row30251Orientation.signs 20 0xa85080a7a083807370638753a062a652768187306520612071a575a3a85387536153805360537530) = box30251_2_gram69_run0 :=
  box30251_2_gram69_run0_eq

def box30251_2_gram69 : Tree 12 := .close 20 0xa85080a7a083807370638753a062a652768187306520612071a575a3a85387536153805360537530
private theorem box30251_2_gram69_checked : box30251_2_gram69.checkToFrom row30251Orientation.signs (fun _ => false) box30251_2_gram68_left = true :=
  Tree.checkToFrom_close_eq box30251_2_gram69_run (by decide +kernel)

private def box30251_2_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_2_gram68_right.bind (run row30251Orientation.signs 21 0xa062a052a260a630a0838063506360536052a051a1866185a673657376806120a68575a36083a8538053))).map Grid.toRows)
private def box30251_2_gram70_run0 : Option (Grid 12) := box30251_2_gram70_run0Rows.map Grid.ofRows
private theorem box30251_2_gram70_run0_eq : (box30251_2_gram68_right.bind (run row30251Orientation.signs 21 0xa062a052a260a630a0838063506360536052a051a1866185a673657376806120a68575a36083a8538053)) = box30251_2_gram70_run0 := by decide +kernel

private theorem box30251_2_gram70_run : box30251_2_gram68_right.bind (run row30251Orientation.signs 21 0xa062a052a260a630a0838063506360536052a051a1866185a673657376806120a68575a36083a8538053) = box30251_2_gram70_run0 :=
  box30251_2_gram70_run0_eq

def box30251_2_gram70 : Tree 12 := .close 21 0xa062a052a260a630a0838063506360536052a051a1866185a673657376806120a68575a36083a8538053
private theorem box30251_2_gram70_checked : box30251_2_gram70.checkToFrom row30251Orientation.signs (fun _ => false) box30251_2_gram68_right = true :=
  Tree.checkToFrom_close_eq box30251_2_gram70_run (by decide +kernel)

def box30251_2_gram68 : Tree 12 := .split 4 0xa673768087a375a3 3 5 (-56464483598995) box30251_2_gram69 box30251_2_gram70
private theorem box30251_2_gram68_checked : box30251_2_gram68.checkToFrom row30251Orientation.signs (fun _ => false) box30251_2_gram64_right = true :=
  Tree.checkToFrom_split_eq box30251_2_gram68_run box30251_2_gram68_left_eq box30251_2_gram68_right_eq box30251_2_gram69_checked box30251_2_gram70_checked

def box30251_2_gram64 : Tree 12 := .split 3 0xa051a1822150 3 10 (-157610525625456) box30251_2_gram65 box30251_2_gram68
private theorem box30251_2_gram64_checked : box30251_2_gram64.checkToFrom row30251Orientation.signs (fun _ => false) box30251_2_gram63_left = true :=
  Tree.checkToFrom_split_eq box30251_2_gram64_run box30251_2_gram64_left_eq box30251_2_gram64_right_eq box30251_2_gram65_checked box30251_2_gram68_checked

private def box30251_2_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_2_gram63_right.bind (run row30251Orientation.signs 3 0x108580636052))).map Grid.toRows)
private def box30251_2_gram71_run0 : Option (Grid 12) := box30251_2_gram71_run0Rows.map Grid.ofRows
private theorem box30251_2_gram71_run0_eq : (box30251_2_gram63_right.bind (run row30251Orientation.signs 3 0x108580636052)) = box30251_2_gram71_run0 := by decide +kernel

private theorem box30251_2_gram71_run : box30251_2_gram63_right.bind (run row30251Orientation.signs 3 0x108580636052) = box30251_2_gram71_run0 :=
  box30251_2_gram71_run0_eq

def box30251_2_gram71 : Tree 12 := .close 3 0x108580636052
private theorem box30251_2_gram71_checked : box30251_2_gram71.checkToFrom row30251Orientation.signs (fun _ => false) box30251_2_gram63_right = true :=
  Tree.checkToFrom_close_eq box30251_2_gram71_run (by decide +kernel)

def box30251_2_gram63 : Tree 12 := .split 1 0x6053 0 5 (157610525625455) box30251_2_gram64 box30251_2_gram71
private theorem box30251_2_gram63_checked : box30251_2_gram63.checkToFrom row30251Orientation.signs (fun _ => false) box30251_2_gram61_right = true :=
  Tree.checkToFrom_split_eq box30251_2_gram63_run box30251_2_gram63_left_eq box30251_2_gram63_right_eq box30251_2_gram64_checked box30251_2_gram71_checked

def box30251_2_gram61 : Tree 12 := .split 0 0x0 3 5 (-97175437274103) box30251_2_gram62 box30251_2_gram63
private theorem box30251_2_gram61_checked : box30251_2_gram61.checkToFrom row30251Orientation.signs (fun _ => false) box30251_2_gram60_left = true :=
  Tree.checkToFrom_split_eq box30251_2_gram61_run box30251_2_gram61_left_eq box30251_2_gram61_right_eq box30251_2_gram62_checked box30251_2_gram63_checked

private theorem box30251_2_gram72_run : box30251_2_gram60_right.bind (run row30251Orientation.signs 0 0x0) = box30251_2_gram60_right :=
  run_from_zero row30251Orientation.signs 0 box30251_2_gram60_right

private def box30251_2_gram72_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_2_gram60_right 0 0 3 5 (-97175437274103) false).map Grid.toRows)
private def box30251_2_gram72_left : Option (Grid 12) := box30251_2_gram72_leftRows.map Grid.ofRows
private theorem box30251_2_gram72_left_eq : splitChild? row30251Orientation.signs box30251_2_gram60_right 0 0 3 5 (-97175437274103) false = box30251_2_gram72_left := by decide +kernel

private def box30251_2_gram72_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_2_gram60_right 0 0 3 5 (-97175437274103) true).map Grid.toRows)
private def box30251_2_gram72_right : Option (Grid 12) := box30251_2_gram72_rightRows.map Grid.ofRows
private theorem box30251_2_gram72_right_eq : splitChild? row30251Orientation.signs box30251_2_gram60_right 0 0 3 5 (-97175437274103) true = box30251_2_gram72_right := by decide +kernel

private def box30251_2_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_2_gram72_left.bind (run row30251Orientation.signs 1 0x6053))).map Grid.toRows)
private def box30251_2_gram73_run0 : Option (Grid 12) := box30251_2_gram73_run0Rows.map Grid.ofRows
private theorem box30251_2_gram73_run0_eq : (box30251_2_gram72_left.bind (run row30251Orientation.signs 1 0x6053)) = box30251_2_gram73_run0 := by decide +kernel

private theorem box30251_2_gram73_run : box30251_2_gram72_left.bind (run row30251Orientation.signs 1 0x6053) = box30251_2_gram73_run0 :=
  box30251_2_gram73_run0_eq

def box30251_2_gram73 : Tree 12 := .close 1 0x6053
private theorem box30251_2_gram73_checked : box30251_2_gram73.checkToFrom row30251Orientation.signs (fun _ => false) box30251_2_gram72_left = true :=
  Tree.checkToFrom_close_eq box30251_2_gram73_run (by decide +kernel)

private def box30251_2_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_2_gram72_right.bind (run row30251Orientation.signs 1 0x6053))).map Grid.toRows)
private def box30251_2_gram74_run0 : Option (Grid 12) := box30251_2_gram74_run0Rows.map Grid.ofRows
private theorem box30251_2_gram74_run0_eq : (box30251_2_gram72_right.bind (run row30251Orientation.signs 1 0x6053)) = box30251_2_gram74_run0 := by decide +kernel

private theorem box30251_2_gram74_run : box30251_2_gram72_right.bind (run row30251Orientation.signs 1 0x6053) = box30251_2_gram74_run0 :=
  box30251_2_gram74_run0_eq

private def box30251_2_gram74_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_2_gram74_run0 0 0 0 5 (157610525625455) false).map Grid.toRows)
private def box30251_2_gram74_left : Option (Grid 12) := box30251_2_gram74_leftRows.map Grid.ofRows
private theorem box30251_2_gram74_left_eq : splitChild? row30251Orientation.signs box30251_2_gram74_run0 0 0 0 5 (157610525625455) false = box30251_2_gram74_left := by decide +kernel

private def box30251_2_gram74_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_2_gram74_run0 0 0 0 5 (157610525625455) true).map Grid.toRows)
private def box30251_2_gram74_right : Option (Grid 12) := box30251_2_gram74_rightRows.map Grid.ofRows
private theorem box30251_2_gram74_right_eq : splitChild? row30251Orientation.signs box30251_2_gram74_run0 0 0 0 5 (157610525625455) true = box30251_2_gram74_right := by decide +kernel

private def box30251_2_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_2_gram74_left.bind (run row30251Orientation.signs 4 0xa0516120a1822150))).map Grid.toRows)
private def box30251_2_gram75_run0 : Option (Grid 12) := box30251_2_gram75_run0Rows.map Grid.ofRows
private theorem box30251_2_gram75_run0_eq : (box30251_2_gram74_left.bind (run row30251Orientation.signs 4 0xa0516120a1822150)) = box30251_2_gram75_run0 := by decide +kernel

private theorem box30251_2_gram75_run : box30251_2_gram74_left.bind (run row30251Orientation.signs 4 0xa0516120a1822150) = box30251_2_gram75_run0 :=
  box30251_2_gram75_run0_eq

private def box30251_2_gram75_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_2_gram75_run0 0 0 3 10 (-63039195157743) false).map Grid.toRows)
private def box30251_2_gram75_left : Option (Grid 12) := box30251_2_gram75_leftRows.map Grid.ofRows
private theorem box30251_2_gram75_left_eq : splitChild? row30251Orientation.signs box30251_2_gram75_run0 0 0 3 10 (-63039195157743) false = box30251_2_gram75_left := by decide +kernel

private def box30251_2_gram75_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_2_gram75_run0 0 0 3 10 (-63039195157743) true).map Grid.toRows)
private def box30251_2_gram75_right : Option (Grid 12) := box30251_2_gram75_rightRows.map Grid.ofRows
private theorem box30251_2_gram75_right_eq : splitChild? row30251Orientation.signs box30251_2_gram75_run0 0 0 3 10 (-63039195157743) true = box30251_2_gram75_right := by decide +kernel

private def box30251_2_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_2_gram75_left.bind (run row30251Orientation.signs 1 0xa673))).map Grid.toRows)
private def box30251_2_gram76_run0 : Option (Grid 12) := box30251_2_gram76_run0Rows.map Grid.ofRows
private theorem box30251_2_gram76_run0_eq : (box30251_2_gram75_left.bind (run row30251Orientation.signs 1 0xa673)) = box30251_2_gram76_run0 := by decide +kernel

private theorem box30251_2_gram76_run : box30251_2_gram75_left.bind (run row30251Orientation.signs 1 0xa673) = box30251_2_gram76_run0 :=
  box30251_2_gram76_run0_eq

private def box30251_2_gram76_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_2_gram76_run0 0 0 3 5 (-56464483598995) false).map Grid.toRows)
private def box30251_2_gram76_left : Option (Grid 12) := box30251_2_gram76_leftRows.map Grid.ofRows
private theorem box30251_2_gram76_left_eq : splitChild? row30251Orientation.signs box30251_2_gram76_run0 0 0 3 5 (-56464483598995) false = box30251_2_gram76_left := by decide +kernel

private def box30251_2_gram76_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_2_gram76_run0 0 0 3 5 (-56464483598995) true).map Grid.toRows)
private def box30251_2_gram76_right : Option (Grid 12) := box30251_2_gram76_rightRows.map Grid.ofRows
private theorem box30251_2_gram76_right_eq : splitChild? row30251Orientation.signs box30251_2_gram76_run0 0 0 3 5 (-56464483598995) true = box30251_2_gram76_right := by decide +kernel

private def box30251_2_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_2_gram76_left.bind (run row30251Orientation.signs 21 0x87a0a870a850873080a780a5a083807370638753a05176808730a18680a587a375a3a8536153a0536053))).map Grid.toRows)
private def box30251_2_gram77_run0 : Option (Grid 12) := box30251_2_gram77_run0Rows.map Grid.ofRows
private theorem box30251_2_gram77_run0_eq : (box30251_2_gram76_left.bind (run row30251Orientation.signs 21 0x87a0a870a850873080a780a5a083807370638753a05176808730a18680a587a375a3a8536153a0536053)) = box30251_2_gram77_run0 := by decide +kernel

private theorem box30251_2_gram77_run : box30251_2_gram76_left.bind (run row30251Orientation.signs 21 0x87a0a870a850873080a780a5a083807370638753a05176808730a18680a587a375a3a8536153a0536053) = box30251_2_gram77_run0 :=
  box30251_2_gram77_run0_eq

def box30251_2_gram77 : Tree 12 := .close 21 0x87a0a870a850873080a780a5a083807370638753a05176808730a18680a587a375a3a8536153a0536053
private theorem box30251_2_gram77_checked : box30251_2_gram77.checkToFrom row30251Orientation.signs (fun _ => false) box30251_2_gram76_left = true :=
  Tree.checkToFrom_close_eq box30251_2_gram77_run (by decide +kernel)

private def box30251_2_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_2_gram76_right.bind (run row30251Orientation.signs 7 0xa673768075a3a0836083a8538053))).map Grid.toRows)
private def box30251_2_gram78_run0 : Option (Grid 12) := box30251_2_gram78_run0Rows.map Grid.ofRows
private theorem box30251_2_gram78_run0_eq : (box30251_2_gram76_right.bind (run row30251Orientation.signs 7 0xa673768075a3a0836083a8538053)) = box30251_2_gram78_run0 := by decide +kernel

private theorem box30251_2_gram78_run : box30251_2_gram76_right.bind (run row30251Orientation.signs 7 0xa673768075a3a0836083a8538053) = box30251_2_gram78_run0 :=
  box30251_2_gram78_run0_eq

private def box30251_2_gram78_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_2_gram78_run0 0 0 0 5 (133967693008527) false).map Grid.toRows)
private def box30251_2_gram78_left : Option (Grid 12) := box30251_2_gram78_leftRows.map Grid.ofRows
private theorem box30251_2_gram78_left_eq : splitChild? row30251Orientation.signs box30251_2_gram78_run0 0 0 0 5 (133967693008527) false = box30251_2_gram78_left := by decide +kernel

private def box30251_2_gram78_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_2_gram78_run0 0 0 0 5 (133967693008527) true).map Grid.toRows)
private def box30251_2_gram78_right : Option (Grid 12) := box30251_2_gram78_rightRows.map Grid.ofRows
private theorem box30251_2_gram78_right_eq : splitChild? row30251Orientation.signs box30251_2_gram78_run0 0 0 0 5 (133967693008527) true = box30251_2_gram78_right := by decide +kernel

private def box30251_2_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_2_gram78_left.bind (run row30251Orientation.signs 17 0xa65161a0a6707650a150a6306520a1206120a0626032321031a5a673a18276502150))).map Grid.toRows)
private def box30251_2_gram79_run0 : Option (Grid 12) := box30251_2_gram79_run0Rows.map Grid.ofRows
private theorem box30251_2_gram79_run0_eq : (box30251_2_gram78_left.bind (run row30251Orientation.signs 17 0xa65161a0a6707650a150a6306520a1206120a0626032321031a5a673a18276502150)) = box30251_2_gram79_run0 := by decide +kernel

private theorem box30251_2_gram79_run : box30251_2_gram78_left.bind (run row30251Orientation.signs 17 0xa65161a0a6707650a150a6306520a1206120a0626032321031a5a673a18276502150) = box30251_2_gram79_run0 :=
  box30251_2_gram79_run0_eq

def box30251_2_gram79 : Tree 12 := .close 17 0xa65161a0a6707650a150a6306520a1206120a0626032321031a5a673a18276502150
private theorem box30251_2_gram79_checked : box30251_2_gram79.checkToFrom row30251Orientation.signs (fun _ => false) box30251_2_gram78_left = true :=
  Tree.checkToFrom_close_eq box30251_2_gram79_run (by decide +kernel)

private def box30251_2_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_2_gram78_right.bind (run row30251Orientation.signs 7 0x6320321031a560a2a18260522150))).map Grid.toRows)
private def box30251_2_gram80_run0 : Option (Grid 12) := box30251_2_gram80_run0Rows.map Grid.ofRows
private theorem box30251_2_gram80_run0_eq : (box30251_2_gram78_right.bind (run row30251Orientation.signs 7 0x6320321031a560a2a18260522150)) = box30251_2_gram80_run0 := by decide +kernel

private theorem box30251_2_gram80_run : box30251_2_gram78_right.bind (run row30251Orientation.signs 7 0x6320321031a560a2a18260522150) = box30251_2_gram80_run0 :=
  box30251_2_gram80_run0_eq

def box30251_2_gram80 : Tree 12 := .close 7 0x6320321031a560a2a18260522150
private theorem box30251_2_gram80_checked : box30251_2_gram80.checkToFrom row30251Orientation.signs (fun _ => false) box30251_2_gram78_right = true :=
  Tree.checkToFrom_close_eq box30251_2_gram80_run (by decide +kernel)

def box30251_2_gram78 : Tree 12 := .split 7 0xa673768075a3a0836083a8538053 0 5 (133967693008527) box30251_2_gram79 box30251_2_gram80
private theorem box30251_2_gram78_checked : box30251_2_gram78.checkToFrom row30251Orientation.signs (fun _ => false) box30251_2_gram76_right = true :=
  Tree.checkToFrom_split_eq box30251_2_gram78_run box30251_2_gram78_left_eq box30251_2_gram78_right_eq box30251_2_gram79_checked box30251_2_gram80_checked

def box30251_2_gram76 : Tree 12 := .split 1 0xa673 3 5 (-56464483598995) box30251_2_gram77 box30251_2_gram78
private theorem box30251_2_gram76_checked : box30251_2_gram76.checkToFrom row30251Orientation.signs (fun _ => false) box30251_2_gram75_left = true :=
  Tree.checkToFrom_split_eq box30251_2_gram76_run box30251_2_gram76_left_eq box30251_2_gram76_right_eq box30251_2_gram77_checked box30251_2_gram78_checked

private def box30251_2_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_2_gram75_right.bind (run row30251Orientation.signs 5 0x603232a0a051a120a073))).map Grid.toRows)
private def box30251_2_gram81_run0 : Option (Grid 12) := box30251_2_gram81_run0Rows.map Grid.ofRows
private theorem box30251_2_gram81_run0_eq : (box30251_2_gram75_right.bind (run row30251Orientation.signs 5 0x603232a0a051a120a073)) = box30251_2_gram81_run0 := by decide +kernel

private theorem box30251_2_gram81_run : box30251_2_gram75_right.bind (run row30251Orientation.signs 5 0x603232a0a051a120a073) = box30251_2_gram81_run0 :=
  box30251_2_gram81_run0_eq

def box30251_2_gram81 : Tree 12 := .close 5 0x603232a0a051a120a073
private theorem box30251_2_gram81_checked : box30251_2_gram81.checkToFrom row30251Orientation.signs (fun _ => false) box30251_2_gram75_right = true :=
  Tree.checkToFrom_close_eq box30251_2_gram81_run (by decide +kernel)

def box30251_2_gram75 : Tree 12 := .split 4 0xa0516120a1822150 3 10 (-63039195157743) box30251_2_gram76 box30251_2_gram81
private theorem box30251_2_gram75_checked : box30251_2_gram75.checkToFrom row30251Orientation.signs (fun _ => false) box30251_2_gram74_left = true :=
  Tree.checkToFrom_split_eq box30251_2_gram75_run box30251_2_gram75_left_eq box30251_2_gram75_right_eq box30251_2_gram76_checked box30251_2_gram81_checked

private def box30251_2_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_2_gram74_right.bind (run row30251Orientation.signs 3 0x108580636052))).map Grid.toRows)
private def box30251_2_gram82_run0 : Option (Grid 12) := box30251_2_gram82_run0Rows.map Grid.ofRows
private theorem box30251_2_gram82_run0_eq : (box30251_2_gram74_right.bind (run row30251Orientation.signs 3 0x108580636052)) = box30251_2_gram82_run0 := by decide +kernel

private theorem box30251_2_gram82_run : box30251_2_gram74_right.bind (run row30251Orientation.signs 3 0x108580636052) = box30251_2_gram82_run0 :=
  box30251_2_gram82_run0_eq

def box30251_2_gram82 : Tree 12 := .close 3 0x108580636052
private theorem box30251_2_gram82_checked : box30251_2_gram82.checkToFrom row30251Orientation.signs (fun _ => false) box30251_2_gram74_right = true :=
  Tree.checkToFrom_close_eq box30251_2_gram82_run (by decide +kernel)

def box30251_2_gram74 : Tree 12 := .split 1 0x6053 0 5 (157610525625455) box30251_2_gram75 box30251_2_gram82
private theorem box30251_2_gram74_checked : box30251_2_gram74.checkToFrom row30251Orientation.signs (fun _ => false) box30251_2_gram72_right = true :=
  Tree.checkToFrom_split_eq box30251_2_gram74_run box30251_2_gram74_left_eq box30251_2_gram74_right_eq box30251_2_gram75_checked box30251_2_gram82_checked

def box30251_2_gram72 : Tree 12 := .split 0 0x0 3 5 (-97175437274103) box30251_2_gram73 box30251_2_gram74
private theorem box30251_2_gram72_checked : box30251_2_gram72.checkToFrom row30251Orientation.signs (fun _ => false) box30251_2_gram60_right = true :=
  Tree.checkToFrom_split_eq box30251_2_gram72_run box30251_2_gram72_left_eq box30251_2_gram72_right_eq box30251_2_gram73_checked box30251_2_gram74_checked

def box30251_2_gram60 : Tree 12 := .split 4 0x7130318060528051 3 10 (-110324860391599) box30251_2_gram61 box30251_2_gram72
theorem box30251_2_gram60_checked : box30251_2_gram60.checkToFrom row30251Orientation.signs (fun _ => false) box30251_2_gram0_right = true :=
  Tree.checkToFrom_split_eq box30251_2_gram60_run box30251_2_gram60_left_eq box30251_2_gram60_right_eq box30251_2_gram61_checked box30251_2_gram72_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
