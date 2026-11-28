module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11439Box01.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11439Box01.Bounds

/-! # Gram checks for row 11439 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box11439_1_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_1_gram0_right.bind (run row11439Orientation.signs 3 0x327070526052))).map Grid.toRows)
private def box11439_1_gram58_run0 : Option (Grid 12) := box11439_1_gram58_run0Rows.map Grid.ofRows
private theorem box11439_1_gram58_run0_eq : (box11439_1_gram0_right.bind (run row11439Orientation.signs 3 0x327070526052)) = box11439_1_gram58_run0 := by decide +kernel

private theorem box11439_1_gram58_run : box11439_1_gram0_right.bind (run row11439Orientation.signs 3 0x327070526052) = box11439_1_gram58_run0 :=
  box11439_1_gram58_run0_eq

private def box11439_1_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_1_gram58_run0 0 0 3 10 (-109603744591010) false).map Grid.toRows)
private def box11439_1_gram58_left : Option (Grid 12) := box11439_1_gram58_leftRows.map Grid.ofRows
private theorem box11439_1_gram58_left_eq : splitChild? row11439Orientation.signs box11439_1_gram58_run0 0 0 3 10 (-109603744591010) false = box11439_1_gram58_left := by decide +kernel

private def box11439_1_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_1_gram58_run0 0 0 3 10 (-109603744591010) true).map Grid.toRows)
private def box11439_1_gram58_right : Option (Grid 12) := box11439_1_gram58_rightRows.map Grid.ofRows
private theorem box11439_1_gram58_right_eq : splitChild? row11439Orientation.signs box11439_1_gram58_run0 0 0 3 10 (-109603744591010) true = box11439_1_gram58_right := by decide +kernel

private theorem box11439_1_gram59_run : box11439_1_gram58_left.bind (run row11439Orientation.signs 0 0x0) = box11439_1_gram58_left :=
  run_from_zero row11439Orientation.signs 0 box11439_1_gram58_left

private def box11439_1_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_1_gram58_left 0 0 3 5 (-77507760610256) false).map Grid.toRows)
private def box11439_1_gram59_left : Option (Grid 12) := box11439_1_gram59_leftRows.map Grid.ofRows
private theorem box11439_1_gram59_left_eq : splitChild? row11439Orientation.signs box11439_1_gram58_left 0 0 3 5 (-77507760610256) false = box11439_1_gram59_left := by decide +kernel

private def box11439_1_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_1_gram58_left 0 0 3 5 (-77507760610256) true).map Grid.toRows)
private def box11439_1_gram59_right : Option (Grid 12) := box11439_1_gram59_rightRows.map Grid.ofRows
private theorem box11439_1_gram59_right_eq : splitChild? row11439Orientation.signs box11439_1_gram58_left 0 0 3 5 (-77507760610256) true = box11439_1_gram59_right := by decide +kernel

private def box11439_1_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_1_gram59_left.bind (run row11439Orientation.signs 3 0x513053a88530))).map Grid.toRows)
private def box11439_1_gram60_run0 : Option (Grid 12) := box11439_1_gram60_run0Rows.map Grid.ofRows
private theorem box11439_1_gram60_run0_eq : (box11439_1_gram59_left.bind (run row11439Orientation.signs 3 0x513053a88530)) = box11439_1_gram60_run0 := by decide +kernel

private theorem box11439_1_gram60_run : box11439_1_gram59_left.bind (run row11439Orientation.signs 3 0x513053a88530) = box11439_1_gram60_run0 :=
  box11439_1_gram60_run0_eq

def box11439_1_gram60 : Tree 12 := .close 3 0x513053a88530
private theorem box11439_1_gram60_checked : box11439_1_gram60.checkToFrom row11439Orientation.signs (fun _ => false) box11439_1_gram59_left = true :=
  Tree.checkToFrom_close_eq box11439_1_gram60_run (by decide +kernel)

private theorem box11439_1_gram61_run : box11439_1_gram59_right.bind (run row11439Orientation.signs 0 0x0) = box11439_1_gram59_right :=
  run_from_zero row11439Orientation.signs 0 box11439_1_gram59_right

private def box11439_1_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_1_gram59_right 0 0 0 5 (157065249771694) false).map Grid.toRows)
private def box11439_1_gram61_left : Option (Grid 12) := box11439_1_gram61_leftRows.map Grid.ofRows
private theorem box11439_1_gram61_left_eq : splitChild? row11439Orientation.signs box11439_1_gram59_right 0 0 0 5 (157065249771694) false = box11439_1_gram61_left := by decide +kernel

private def box11439_1_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_1_gram59_right 0 0 0 5 (157065249771694) true).map Grid.toRows)
private def box11439_1_gram61_right : Option (Grid 12) := box11439_1_gram61_rightRows.map Grid.ofRows
private theorem box11439_1_gram61_right_eq : splitChild? row11439Orientation.signs box11439_1_gram59_right 0 0 0 5 (157065249771694) true = box11439_1_gram61_right := by decide +kernel

private theorem box11439_1_gram62_run : box11439_1_gram61_left.bind (run row11439Orientation.signs 0 0x0) = box11439_1_gram61_left :=
  run_from_zero row11439Orientation.signs 0 box11439_1_gram61_left

private def box11439_1_gram62_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_1_gram61_left 0 0 3 10 (-157065249771695) false).map Grid.toRows)
private def box11439_1_gram62_left : Option (Grid 12) := box11439_1_gram62_leftRows.map Grid.ofRows
private theorem box11439_1_gram62_left_eq : splitChild? row11439Orientation.signs box11439_1_gram61_left 0 0 3 10 (-157065249771695) false = box11439_1_gram62_left := by decide +kernel

private def box11439_1_gram62_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_1_gram61_left 0 0 3 10 (-157065249771695) true).map Grid.toRows)
private def box11439_1_gram62_right : Option (Grid 12) := box11439_1_gram62_rightRows.map Grid.ofRows
private theorem box11439_1_gram62_right_eq : splitChild? row11439Orientation.signs box11439_1_gram61_left 0 0 3 10 (-157065249771695) true = box11439_1_gram62_right := by decide +kernel

private def box11439_1_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_1_gram62_left.bind (run row11439Orientation.signs 2 0x87a3a753))).map Grid.toRows)
private def box11439_1_gram63_run0 : Option (Grid 12) := box11439_1_gram63_run0Rows.map Grid.ofRows
private theorem box11439_1_gram63_run0_eq : (box11439_1_gram62_left.bind (run row11439Orientation.signs 2 0x87a3a753)) = box11439_1_gram63_run0 := by decide +kernel

private theorem box11439_1_gram63_run : box11439_1_gram62_left.bind (run row11439Orientation.signs 2 0x87a3a753) = box11439_1_gram63_run0 :=
  box11439_1_gram63_run0_eq

private def box11439_1_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_1_gram63_run0 0 0 3 5 (-46784242599337) false).map Grid.toRows)
private def box11439_1_gram63_left : Option (Grid 12) := box11439_1_gram63_leftRows.map Grid.ofRows
private theorem box11439_1_gram63_left_eq : splitChild? row11439Orientation.signs box11439_1_gram63_run0 0 0 3 5 (-46784242599337) false = box11439_1_gram63_left := by decide +kernel

private def box11439_1_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_1_gram63_run0 0 0 3 5 (-46784242599337) true).map Grid.toRows)
private def box11439_1_gram63_right : Option (Grid 12) := box11439_1_gram63_rightRows.map Grid.ofRows
private theorem box11439_1_gram63_right_eq : splitChild? row11439Orientation.signs box11439_1_gram63_run0 0 0 3 5 (-46784242599337) true = box11439_1_gram63_right := by decide +kernel

private def box11439_1_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_1_gram63_left.bind (run row11439Orientation.signs 1 0x85a3))).map Grid.toRows)
private def box11439_1_gram64_run0 : Option (Grid 12) := box11439_1_gram64_run0Rows.map Grid.ofRows
private theorem box11439_1_gram64_run0_eq : (box11439_1_gram63_left.bind (run row11439Orientation.signs 1 0x85a3)) = box11439_1_gram64_run0 := by decide +kernel

private theorem box11439_1_gram64_run : box11439_1_gram63_left.bind (run row11439Orientation.signs 1 0x85a3) = box11439_1_gram64_run0 :=
  box11439_1_gram64_run0_eq

private def box11439_1_gram64_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_1_gram64_run0 0 0 0 5 (133334497181351) false).map Grid.toRows)
private def box11439_1_gram64_left : Option (Grid 12) := box11439_1_gram64_leftRows.map Grid.ofRows
private theorem box11439_1_gram64_left_eq : splitChild? row11439Orientation.signs box11439_1_gram64_run0 0 0 0 5 (133334497181351) false = box11439_1_gram64_left := by decide +kernel

private def box11439_1_gram64_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_1_gram64_run0 0 0 0 5 (133334497181351) true).map Grid.toRows)
private def box11439_1_gram64_right : Option (Grid 12) := box11439_1_gram64_rightRows.map Grid.ofRows
private theorem box11439_1_gram64_right_eq : splitChild? row11439Orientation.signs box11439_1_gram64_run0 0 0 0 5 (133334497181351) true = box11439_1_gram64_right := by decide +kernel

private def box11439_1_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_1_gram64_left.bind (run row11439Orientation.signs 4 0xa385853053a88530))).map Grid.toRows)
private def box11439_1_gram65_run0 : Option (Grid 12) := box11439_1_gram65_run0Rows.map Grid.ofRows
private theorem box11439_1_gram65_run0_eq : (box11439_1_gram64_left.bind (run row11439Orientation.signs 4 0xa385853053a88530)) = box11439_1_gram65_run0 := by decide +kernel

private theorem box11439_1_gram65_run : box11439_1_gram64_left.bind (run row11439Orientation.signs 4 0xa385853053a88530) = box11439_1_gram65_run0 :=
  box11439_1_gram65_run0_eq

def box11439_1_gram65 : Tree 12 := .close 4 0xa385853053a88530
private theorem box11439_1_gram65_checked : box11439_1_gram65.checkToFrom row11439Orientation.signs (fun _ => false) box11439_1_gram64_left = true :=
  Tree.checkToFrom_close_eq box11439_1_gram65_run (by decide +kernel)

private def box11439_1_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_1_gram64_right.bind (run row11439Orientation.signs 2 0xa3858530))).map Grid.toRows)
private def box11439_1_gram66_run0 : Option (Grid 12) := box11439_1_gram66_run0Rows.map Grid.ofRows
private theorem box11439_1_gram66_run0_eq : (box11439_1_gram64_right.bind (run row11439Orientation.signs 2 0xa3858530)) = box11439_1_gram66_run0 := by decide +kernel

private theorem box11439_1_gram66_run : box11439_1_gram64_right.bind (run row11439Orientation.signs 2 0xa3858530) = box11439_1_gram66_run0 :=
  box11439_1_gram66_run0_eq

def box11439_1_gram66 : Tree 12 := .close 2 0xa3858530
private theorem box11439_1_gram66_checked : box11439_1_gram66.checkToFrom row11439Orientation.signs (fun _ => false) box11439_1_gram64_right = true :=
  Tree.checkToFrom_close_eq box11439_1_gram66_run (by decide +kernel)

def box11439_1_gram64 : Tree 12 := .split 1 0x85a3 0 5 (133334497181351) box11439_1_gram65 box11439_1_gram66
private theorem box11439_1_gram64_checked : box11439_1_gram64.checkToFrom row11439Orientation.signs (fun _ => false) box11439_1_gram63_left = true :=
  Tree.checkToFrom_split_eq box11439_1_gram64_run box11439_1_gram64_left_eq box11439_1_gram64_right_eq box11439_1_gram65_checked box11439_1_gram66_checked

private def box11439_1_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_1_gram63_right.bind (run row11439Orientation.signs 32 0x53a8a38570838573827376a187a061206072a052a071a183a073705332708130213053a8a276a385708385738073a753705387a3a385857387a353a8a38585733270817087a37083a3858573807376a587a353a8a3858573a75387537053))).map Grid.toRows)
private def box11439_1_gram67_run0 : Option (Grid 12) := box11439_1_gram67_run0Rows.map Grid.ofRows
private theorem box11439_1_gram67_run0_eq : (box11439_1_gram63_right.bind (run row11439Orientation.signs 32 0x53a8a38570838573827376a187a061206072a052a071a183a073705332708130213053a8a276a385708385738073a753705387a3a385857387a353a8a38585733270817087a37083a3858573807376a587a353a8a3858573a75387537053)) = box11439_1_gram67_run0 := by decide +kernel

private def box11439_1_gram67_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_1_gram67_run0.bind (run row11439Orientation.signs 15 0x53a8a38570838573827376a187a061206072a052a071a183a07370533270))).map Grid.toRows)
private def box11439_1_gram67_run32 : Option (Grid 12) := box11439_1_gram67_run32Rows.map Grid.ofRows
private theorem box11439_1_gram67_run32_eq : (box11439_1_gram67_run0.bind (run row11439Orientation.signs 15 0x53a8a38570838573827376a187a061206072a052a071a183a07370533270)) = box11439_1_gram67_run32 := by decide +kernel

private theorem box11439_1_gram67_run : box11439_1_gram63_right.bind (run row11439Orientation.signs 47 0x53a8a38570838573827376a187a061206072a052a071a183a073705332708130213053a8a276a385708385738073a753705387a3a385857387a353a8a38585733270817087a37083a3858573807376a587a353a8a3858573a75387537053) = box11439_1_gram67_run32 :=
  run_from_eq row11439Orientation.signs 32 15 0x53a8a38570838573827376a187a061206072a052a071a183a073705332708130213053a8a276a385708385738073a753705387a3a385857387a353a8a38585733270817087a37083a3858573807376a587a353a8a3858573a75387537053 box11439_1_gram67_run0_eq (box11439_1_gram67_run32_eq)

private def box11439_1_gram67_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_1_gram67_run32 0 0 0 5 (133334497181351) false).map Grid.toRows)
private def box11439_1_gram67_left : Option (Grid 12) := box11439_1_gram67_leftRows.map Grid.ofRows
private theorem box11439_1_gram67_left_eq : splitChild? row11439Orientation.signs box11439_1_gram67_run32 0 0 0 5 (133334497181351) false = box11439_1_gram67_left := by decide +kernel

private def box11439_1_gram67_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_1_gram67_run32 0 0 0 5 (133334497181351) true).map Grid.toRows)
private def box11439_1_gram67_right : Option (Grid 12) := box11439_1_gram67_rightRows.map Grid.ofRows
private theorem box11439_1_gram67_right_eq : splitChild? row11439Orientation.signs box11439_1_gram67_run32 0 0 0 5 (133334497181351) true = box11439_1_gram67_right := by decide +kernel

private def box11439_1_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_1_gram67_left.bind (run row11439Orientation.signs 22 0x805282a6867276a187a08250612082a6a1838073a7537253705361726072a052827186703250215051302130))).map Grid.toRows)
private def box11439_1_gram68_run0 : Option (Grid 12) := box11439_1_gram68_run0Rows.map Grid.ofRows
private theorem box11439_1_gram68_run0_eq : (box11439_1_gram67_left.bind (run row11439Orientation.signs 22 0x805282a6867276a187a08250612082a6a1838073a7537253705361726072a052827186703250215051302130)) = box11439_1_gram68_run0 := by decide +kernel

private theorem box11439_1_gram68_run : box11439_1_gram67_left.bind (run row11439Orientation.signs 22 0x805282a6867276a187a08250612082a6a1838073a7537253705361726072a052827186703250215051302130) = box11439_1_gram68_run0 :=
  box11439_1_gram68_run0_eq

def box11439_1_gram68 : Tree 12 := .close 22 0x805282a6867276a187a08250612082a6a1838073a7537253705361726072a052827186703250215051302130
private theorem box11439_1_gram68_checked : box11439_1_gram68.checkToFrom row11439Orientation.signs (fun _ => false) box11439_1_gram67_left = true :=
  Tree.checkToFrom_close_eq box11439_1_gram68_run (by decide +kernel)

private def box11439_1_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_1_gram67_right.bind (run row11439Orientation.signs 5 0x1075708387a07053a052))).map Grid.toRows)
private def box11439_1_gram69_run0 : Option (Grid 12) := box11439_1_gram69_run0Rows.map Grid.ofRows
private theorem box11439_1_gram69_run0_eq : (box11439_1_gram67_right.bind (run row11439Orientation.signs 5 0x1075708387a07053a052)) = box11439_1_gram69_run0 := by decide +kernel

private theorem box11439_1_gram69_run : box11439_1_gram67_right.bind (run row11439Orientation.signs 5 0x1075708387a07053a052) = box11439_1_gram69_run0 :=
  box11439_1_gram69_run0_eq

def box11439_1_gram69 : Tree 12 := .close 5 0x1075708387a07053a052
private theorem box11439_1_gram69_checked : box11439_1_gram69.checkToFrom row11439Orientation.signs (fun _ => false) box11439_1_gram67_right = true :=
  Tree.checkToFrom_close_eq box11439_1_gram69_run (by decide +kernel)

def box11439_1_gram67 : Tree 12 := .split 47 0x53a8a38570838573827376a187a061206072a052a071a183a073705332708130213053a8a276a385708385738073a753705387a3a385857387a353a8a38585733270817087a37083a3858573807376a587a353a8a3858573a75387537053 0 5 (133334497181351) box11439_1_gram68 box11439_1_gram69
private theorem box11439_1_gram67_checked : box11439_1_gram67.checkToFrom row11439Orientation.signs (fun _ => false) box11439_1_gram63_right = true :=
  Tree.checkToFrom_split_eq box11439_1_gram67_run box11439_1_gram67_left_eq box11439_1_gram67_right_eq box11439_1_gram68_checked box11439_1_gram69_checked

def box11439_1_gram63 : Tree 12 := .split 2 0x87a3a753 3 5 (-46784242599337) box11439_1_gram64 box11439_1_gram67
private theorem box11439_1_gram63_checked : box11439_1_gram63.checkToFrom row11439Orientation.signs (fun _ => false) box11439_1_gram62_left = true :=
  Tree.checkToFrom_split_eq box11439_1_gram63_run box11439_1_gram63_left_eq box11439_1_gram63_right_eq box11439_1_gram64_checked box11439_1_gram67_checked

private def box11439_1_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_1_gram62_right.bind (run row11439Orientation.signs 1 0x87a3))).map Grid.toRows)
private def box11439_1_gram70_run0 : Option (Grid 12) := box11439_1_gram70_run0Rows.map Grid.ofRows
private theorem box11439_1_gram70_run0_eq : (box11439_1_gram62_right.bind (run row11439Orientation.signs 1 0x87a3)) = box11439_1_gram70_run0 := by decide +kernel

private theorem box11439_1_gram70_run : box11439_1_gram62_right.bind (run row11439Orientation.signs 1 0x87a3) = box11439_1_gram70_run0 :=
  box11439_1_gram70_run0_eq

private def box11439_1_gram70_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_1_gram70_run0 0 0 3 5 (-46094247419948) false).map Grid.toRows)
private def box11439_1_gram70_left : Option (Grid 12) := box11439_1_gram70_leftRows.map Grid.ofRows
private theorem box11439_1_gram70_left_eq : splitChild? row11439Orientation.signs box11439_1_gram70_run0 0 0 3 5 (-46094247419948) false = box11439_1_gram70_left := by decide +kernel

private def box11439_1_gram70_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_1_gram70_run0 0 0 3 5 (-46094247419948) true).map Grid.toRows)
private def box11439_1_gram70_right : Option (Grid 12) := box11439_1_gram70_rightRows.map Grid.ofRows
private theorem box11439_1_gram70_right_eq : splitChild? row11439Orientation.signs box11439_1_gram70_run0 0 0 3 5 (-46094247419948) true = box11439_1_gram70_right := by decide +kernel

private def box11439_1_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_1_gram70_left.bind (run row11439Orientation.signs 32 0x82a542503240431040a14250a04340a14310a04340a14310a04340a14310a043a052a271a2414031425021304310a1835183a073a243403132708170425043107083807387534031431085a3a753425370534053403143508530))).map Grid.toRows)
private def box11439_1_gram71_run0 : Option (Grid 12) := box11439_1_gram71_run0Rows.map Grid.ofRows
private theorem box11439_1_gram71_run0_eq : (box11439_1_gram70_left.bind (run row11439Orientation.signs 32 0x82a542503240431040a14250a04340a14310a04340a14310a04340a14310a043a052a271a2414031425021304310a1835183a073a243403132708170425043107083807387534031431085a3a753425370534053403143508530)) = box11439_1_gram71_run0 := by decide +kernel

private def box11439_1_gram71_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_1_gram71_run0.bind (run row11439Orientation.signs 13 0x82a542503240431040a14250a04340a14310a04340a14310a043))).map Grid.toRows)
private def box11439_1_gram71_run32 : Option (Grid 12) := box11439_1_gram71_run32Rows.map Grid.ofRows
private theorem box11439_1_gram71_run32_eq : (box11439_1_gram71_run0.bind (run row11439Orientation.signs 13 0x82a542503240431040a14250a04340a14310a04340a14310a043)) = box11439_1_gram71_run32 := by decide +kernel

private theorem box11439_1_gram71_run : box11439_1_gram70_left.bind (run row11439Orientation.signs 45 0x82a542503240431040a14250a04340a14310a04340a14310a04340a14310a043a052a271a2414031425021304310a1835183a073a243403132708170425043107083807387534031431085a3a753425370534053403143508530) = box11439_1_gram71_run32 :=
  run_from_eq row11439Orientation.signs 32 13 0x82a542503240431040a14250a04340a14310a04340a14310a04340a14310a043a052a271a2414031425021304310a1835183a073a243403132708170425043107083807387534031431085a3a753425370534053403143508530 box11439_1_gram71_run0_eq (box11439_1_gram71_run32_eq)

private def box11439_1_gram71_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_1_gram71_run32 0 0 0 5 (133334497181351) false).map Grid.toRows)
private def box11439_1_gram71_left : Option (Grid 12) := box11439_1_gram71_leftRows.map Grid.ofRows
private theorem box11439_1_gram71_left_eq : splitChild? row11439Orientation.signs box11439_1_gram71_run32 0 0 0 5 (133334497181351) false = box11439_1_gram71_left := by decide +kernel

private def box11439_1_gram71_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_1_gram71_run32 0 0 0 5 (133334497181351) true).map Grid.toRows)
private def box11439_1_gram71_right : Option (Grid 12) := box11439_1_gram71_rightRows.map Grid.ofRows
private theorem box11439_1_gram71_right_eq : splitChild? row11439Orientation.signs box11439_1_gram71_run32 0 0 0 5 (133334497181351) true = box11439_1_gram71_right := by decide +kernel

private def box11439_1_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_1_gram71_left.bind (run row11439Orientation.signs 16 0xa0838052827187a0a780213082a532a58753a052a24142502150853082305130))).map Grid.toRows)
private def box11439_1_gram72_run0 : Option (Grid 12) := box11439_1_gram72_run0Rows.map Grid.ofRows
private theorem box11439_1_gram72_run0_eq : (box11439_1_gram71_left.bind (run row11439Orientation.signs 16 0xa0838052827187a0a780213082a532a58753a052a24142502150853082305130)) = box11439_1_gram72_run0 := by decide +kernel

private theorem box11439_1_gram72_run : box11439_1_gram71_left.bind (run row11439Orientation.signs 16 0xa0838052827187a0a780213082a532a58753a052a24142502150853082305130) = box11439_1_gram72_run0 :=
  box11439_1_gram72_run0_eq

def box11439_1_gram72 : Tree 12 := .close 16 0xa0838052827187a0a780213082a532a58753a052a24142502150853082305130
private theorem box11439_1_gram72_checked : box11439_1_gram72.checkToFrom row11439Orientation.signs (fun _ => false) box11439_1_gram71_left = true :=
  Tree.checkToFrom_close_eq box11439_1_gram72_run (by decide +kernel)

private def box11439_1_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_1_gram71_right.bind (run row11439Orientation.signs 11 0x80a5a083a04380528231815021503240853082305130))).map Grid.toRows)
private def box11439_1_gram73_run0 : Option (Grid 12) := box11439_1_gram73_run0Rows.map Grid.ofRows
private theorem box11439_1_gram73_run0_eq : (box11439_1_gram71_right.bind (run row11439Orientation.signs 11 0x80a5a083a04380528231815021503240853082305130)) = box11439_1_gram73_run0 := by decide +kernel

private theorem box11439_1_gram73_run : box11439_1_gram71_right.bind (run row11439Orientation.signs 11 0x80a5a083a04380528231815021503240853082305130) = box11439_1_gram73_run0 :=
  box11439_1_gram73_run0_eq

def box11439_1_gram73 : Tree 12 := .close 11 0x80a5a083a04380528231815021503240853082305130
private theorem box11439_1_gram73_checked : box11439_1_gram73.checkToFrom row11439Orientation.signs (fun _ => false) box11439_1_gram71_right = true :=
  Tree.checkToFrom_close_eq box11439_1_gram73_run (by decide +kernel)

def box11439_1_gram71 : Tree 12 := .split 45 0x82a542503240431040a14250a04340a14310a04340a14310a04340a14310a043a052a271a2414031425021304310a1835183a073a243403132708170425043107083807387534031431085a3a753425370534053403143508530 0 5 (133334497181351) box11439_1_gram72 box11439_1_gram73
private theorem box11439_1_gram71_checked : box11439_1_gram71.checkToFrom row11439Orientation.signs (fun _ => false) box11439_1_gram70_left = true :=
  Tree.checkToFrom_split_eq box11439_1_gram71_run box11439_1_gram71_left_eq box11439_1_gram71_right_eq box11439_1_gram72_checked box11439_1_gram73_checked

private def box11439_1_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_1_gram70_right.bind (run row11439Orientation.signs 4 0x82a585a3a7538753))).map Grid.toRows)
private def box11439_1_gram74_run0 : Option (Grid 12) := box11439_1_gram74_run0Rows.map Grid.ofRows
private theorem box11439_1_gram74_run0_eq : (box11439_1_gram70_right.bind (run row11439Orientation.signs 4 0x82a585a3a7538753)) = box11439_1_gram74_run0 := by decide +kernel

private theorem box11439_1_gram74_run : box11439_1_gram70_right.bind (run row11439Orientation.signs 4 0x82a585a3a7538753) = box11439_1_gram74_run0 :=
  box11439_1_gram74_run0_eq

private def box11439_1_gram74_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_1_gram74_run0 0 0 0 5 (133334497181351) false).map Grid.toRows)
private def box11439_1_gram74_left : Option (Grid 12) := box11439_1_gram74_leftRows.map Grid.ofRows
private theorem box11439_1_gram74_left_eq : splitChild? row11439Orientation.signs box11439_1_gram74_run0 0 0 0 5 (133334497181351) false = box11439_1_gram74_left := by decide +kernel

private def box11439_1_gram74_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_1_gram74_run0 0 0 0 5 (133334497181351) true).map Grid.toRows)
private def box11439_1_gram74_right : Option (Grid 12) := box11439_1_gram74_rightRows.map Grid.ofRows
private theorem box11439_1_gram74_right_eq : splitChild? row11439Orientation.signs box11439_1_gram74_run0 0 0 0 5 (133334497181351) true = box11439_1_gram74_right := by decide +kernel

private def box11439_1_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_1_gram74_left.bind (run row11439Orientation.signs 26 0x10a3a043a14240a1a2414321a130a120a183a2534253a0438172a05240314321213032a5a2738273425032503210405121505130))).map Grid.toRows)
private def box11439_1_gram75_run0 : Option (Grid 12) := box11439_1_gram75_run0Rows.map Grid.ofRows
private theorem box11439_1_gram75_run0_eq : (box11439_1_gram74_left.bind (run row11439Orientation.signs 26 0x10a3a043a14240a1a2414321a130a120a183a2534253a0438172a05240314321213032a5a2738273425032503210405121505130)) = box11439_1_gram75_run0 := by decide +kernel

private theorem box11439_1_gram75_run : box11439_1_gram74_left.bind (run row11439Orientation.signs 26 0x10a3a043a14240a1a2414321a130a120a183a2534253a0438172a05240314321213032a5a2738273425032503210405121505130) = box11439_1_gram75_run0 :=
  box11439_1_gram75_run0_eq

def box11439_1_gram75 : Tree 12 := .close 26 0x10a3a043a14240a1a2414321a130a120a183a2534253a0438172a05240314321213032a5a2738273425032503210405121505130
private theorem box11439_1_gram75_checked : box11439_1_gram75.checkToFrom row11439Orientation.signs (fun _ => false) box11439_1_gram74_left = true :=
  Tree.checkToFrom_close_eq box11439_1_gram75_run (by decide +kernel)

private def box11439_1_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_1_gram74_right.bind (run row11439Orientation.signs 30 0x1075708387a0a710a043a05240a14321324042504310a18340a1a241a0738170425070a8a052a241403142504310a183403181702170431070534053))).map Grid.toRows)
private def box11439_1_gram76_run0 : Option (Grid 12) := box11439_1_gram76_run0Rows.map Grid.ofRows
private theorem box11439_1_gram76_run0_eq : (box11439_1_gram74_right.bind (run row11439Orientation.signs 30 0x1075708387a0a710a043a05240a14321324042504310a18340a1a241a0738170425070a8a052a241403142504310a183403181702170431070534053)) = box11439_1_gram76_run0 := by decide +kernel

private theorem box11439_1_gram76_run : box11439_1_gram74_right.bind (run row11439Orientation.signs 30 0x1075708387a0a710a043a05240a14321324042504310a18340a1a241a0738170425070a8a052a241403142504310a183403181702170431070534053) = box11439_1_gram76_run0 :=
  box11439_1_gram76_run0_eq

def box11439_1_gram76 : Tree 12 := .close 30 0x1075708387a0a710a043a05240a14321324042504310a18340a1a241a0738170425070a8a052a241403142504310a183403181702170431070534053
private theorem box11439_1_gram76_checked : box11439_1_gram76.checkToFrom row11439Orientation.signs (fun _ => false) box11439_1_gram74_right = true :=
  Tree.checkToFrom_close_eq box11439_1_gram76_run (by decide +kernel)

def box11439_1_gram74 : Tree 12 := .split 4 0x82a585a3a7538753 0 5 (133334497181351) box11439_1_gram75 box11439_1_gram76
private theorem box11439_1_gram74_checked : box11439_1_gram74.checkToFrom row11439Orientation.signs (fun _ => false) box11439_1_gram70_right = true :=
  Tree.checkToFrom_split_eq box11439_1_gram74_run box11439_1_gram74_left_eq box11439_1_gram74_right_eq box11439_1_gram75_checked box11439_1_gram76_checked

def box11439_1_gram70 : Tree 12 := .split 1 0x87a3 3 5 (-46094247419948) box11439_1_gram71 box11439_1_gram74
private theorem box11439_1_gram70_checked : box11439_1_gram70.checkToFrom row11439Orientation.signs (fun _ => false) box11439_1_gram62_right = true :=
  Tree.checkToFrom_split_eq box11439_1_gram70_run box11439_1_gram70_left_eq box11439_1_gram70_right_eq box11439_1_gram71_checked box11439_1_gram74_checked

def box11439_1_gram62 : Tree 12 := .split 0 0x0 3 10 (-157065249771695) box11439_1_gram63 box11439_1_gram70
private theorem box11439_1_gram62_checked : box11439_1_gram62.checkToFrom row11439Orientation.signs (fun _ => false) box11439_1_gram61_left = true :=
  Tree.checkToFrom_split_eq box11439_1_gram62_run box11439_1_gram62_left_eq box11439_1_gram62_right_eq box11439_1_gram63_checked box11439_1_gram70_checked

private def box11439_1_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_1_gram61_right.bind (run row11439Orientation.signs 4 0x53a8853053a88530))).map Grid.toRows)
private def box11439_1_gram77_run0 : Option (Grid 12) := box11439_1_gram77_run0Rows.map Grid.ofRows
private theorem box11439_1_gram77_run0_eq : (box11439_1_gram61_right.bind (run row11439Orientation.signs 4 0x53a8853053a88530)) = box11439_1_gram77_run0 := by decide +kernel

private theorem box11439_1_gram77_run : box11439_1_gram61_right.bind (run row11439Orientation.signs 4 0x53a8853053a88530) = box11439_1_gram77_run0 :=
  box11439_1_gram77_run0_eq

def box11439_1_gram77 : Tree 12 := .close 4 0x53a8853053a88530
private theorem box11439_1_gram77_checked : box11439_1_gram77.checkToFrom row11439Orientation.signs (fun _ => false) box11439_1_gram61_right = true :=
  Tree.checkToFrom_close_eq box11439_1_gram77_run (by decide +kernel)

def box11439_1_gram61 : Tree 12 := .split 0 0x0 0 5 (157065249771694) box11439_1_gram62 box11439_1_gram77
private theorem box11439_1_gram61_checked : box11439_1_gram61.checkToFrom row11439Orientation.signs (fun _ => false) box11439_1_gram59_right = true :=
  Tree.checkToFrom_split_eq box11439_1_gram61_run box11439_1_gram61_left_eq box11439_1_gram61_right_eq box11439_1_gram62_checked box11439_1_gram77_checked

def box11439_1_gram59 : Tree 12 := .split 0 0x0 3 5 (-77507760610256) box11439_1_gram60 box11439_1_gram61
private theorem box11439_1_gram59_checked : box11439_1_gram59.checkToFrom row11439Orientation.signs (fun _ => false) box11439_1_gram58_left = true :=
  Tree.checkToFrom_split_eq box11439_1_gram59_run box11439_1_gram59_left_eq box11439_1_gram59_right_eq box11439_1_gram60_checked box11439_1_gram61_checked

private theorem box11439_1_gram78_run : box11439_1_gram58_right.bind (run row11439Orientation.signs 0 0x0) = box11439_1_gram58_right :=
  run_from_zero row11439Orientation.signs 0 box11439_1_gram58_right

private def box11439_1_gram78_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_1_gram58_right 0 0 3 5 (-77507760610256) false).map Grid.toRows)
private def box11439_1_gram78_left : Option (Grid 12) := box11439_1_gram78_leftRows.map Grid.ofRows
private theorem box11439_1_gram78_left_eq : splitChild? row11439Orientation.signs box11439_1_gram58_right 0 0 3 5 (-77507760610256) false = box11439_1_gram78_left := by decide +kernel

private def box11439_1_gram78_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_1_gram58_right 0 0 3 5 (-77507760610256) true).map Grid.toRows)
private def box11439_1_gram78_right : Option (Grid 12) := box11439_1_gram78_rightRows.map Grid.ofRows
private theorem box11439_1_gram78_right_eq : splitChild? row11439Orientation.signs box11439_1_gram58_right 0 0 3 5 (-77507760610256) true = box11439_1_gram78_right := by decide +kernel

private def box11439_1_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_1_gram78_left.bind (run row11439Orientation.signs 12 0xa052a243a04350434031324043104253a053405340314350))).map Grid.toRows)
private def box11439_1_gram79_run0 : Option (Grid 12) := box11439_1_gram79_run0Rows.map Grid.ofRows
private theorem box11439_1_gram79_run0_eq : (box11439_1_gram78_left.bind (run row11439Orientation.signs 12 0xa052a243a04350434031324043104253a053405340314350)) = box11439_1_gram79_run0 := by decide +kernel

private theorem box11439_1_gram79_run : box11439_1_gram78_left.bind (run row11439Orientation.signs 12 0xa052a243a04350434031324043104253a053405340314350) = box11439_1_gram79_run0 :=
  box11439_1_gram79_run0_eq

def box11439_1_gram79 : Tree 12 := .close 12 0xa052a243a04350434031324043104253a053405340314350
private theorem box11439_1_gram79_checked : box11439_1_gram79.checkToFrom row11439Orientation.signs (fun _ => false) box11439_1_gram78_left = true :=
  Tree.checkToFrom_close_eq box11439_1_gram79_run (by decide +kernel)

private theorem box11439_1_gram80_run : box11439_1_gram78_right.bind (run row11439Orientation.signs 0 0x0) = box11439_1_gram78_right :=
  run_from_zero row11439Orientation.signs 0 box11439_1_gram78_right

private def box11439_1_gram80_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_1_gram78_right 0 0 0 5 (157065249771694) false).map Grid.toRows)
private def box11439_1_gram80_left : Option (Grid 12) := box11439_1_gram80_leftRows.map Grid.ofRows
private theorem box11439_1_gram80_left_eq : splitChild? row11439Orientation.signs box11439_1_gram78_right 0 0 0 5 (157065249771694) false = box11439_1_gram80_left := by decide +kernel

private def box11439_1_gram80_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_1_gram78_right 0 0 0 5 (157065249771694) true).map Grid.toRows)
private def box11439_1_gram80_right : Option (Grid 12) := box11439_1_gram80_rightRows.map Grid.ofRows
private theorem box11439_1_gram80_right_eq : splitChild? row11439Orientation.signs box11439_1_gram78_right 0 0 0 5 (157065249771694) true = box11439_1_gram80_right := by decide +kernel

private theorem box11439_1_gram81_run : box11439_1_gram80_left.bind (run row11439Orientation.signs 0 0x0) = box11439_1_gram80_left :=
  run_from_zero row11439Orientation.signs 0 box11439_1_gram80_left

private def box11439_1_gram81_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_1_gram80_left 0 0 3 10 (-62142239410325) false).map Grid.toRows)
private def box11439_1_gram81_left : Option (Grid 12) := box11439_1_gram81_leftRows.map Grid.ofRows
private theorem box11439_1_gram81_left_eq : splitChild? row11439Orientation.signs box11439_1_gram80_left 0 0 3 10 (-62142239410325) false = box11439_1_gram81_left := by decide +kernel

private def box11439_1_gram81_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_1_gram80_left 0 0 3 10 (-62142239410325) true).map Grid.toRows)
private def box11439_1_gram81_right : Option (Grid 12) := box11439_1_gram81_rightRows.map Grid.ofRows
private theorem box11439_1_gram81_right_eq : splitChild? row11439Orientation.signs box11439_1_gram80_left 0 0 3 10 (-62142239410325) true = box11439_1_gram81_right := by decide +kernel

private theorem box11439_1_gram82_run : box11439_1_gram81_left.bind (run row11439Orientation.signs 0 0x0) = box11439_1_gram81_left :=
  run_from_zero row11439Orientation.signs 0 box11439_1_gram81_left

private def box11439_1_gram82_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_1_gram81_left 0 0 3 5 (-46094247419948) false).map Grid.toRows)
private def box11439_1_gram82_left : Option (Grid 12) := box11439_1_gram82_leftRows.map Grid.ofRows
private theorem box11439_1_gram82_left_eq : splitChild? row11439Orientation.signs box11439_1_gram81_left 0 0 3 5 (-46094247419948) false = box11439_1_gram82_left := by decide +kernel

private def box11439_1_gram82_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_1_gram81_left 0 0 3 5 (-46094247419948) true).map Grid.toRows)
private def box11439_1_gram82_right : Option (Grid 12) := box11439_1_gram82_rightRows.map Grid.ofRows
private theorem box11439_1_gram82_right_eq : splitChild? row11439Orientation.signs box11439_1_gram81_left 0 0 3 5 (-46094247419948) true = box11439_1_gram82_right := by decide +kernel

private def box11439_1_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_1_gram82_left.bind (run row11439Orientation.signs 29 0x107371a2a172a1525132a2713241213032a5a183a243327081704250431070a57083a0738753a05240314310a27585a3a7534253405340314350))).map Grid.toRows)
private def box11439_1_gram83_run0 : Option (Grid 12) := box11439_1_gram83_run0Rows.map Grid.ofRows
private theorem box11439_1_gram83_run0_eq : (box11439_1_gram82_left.bind (run row11439Orientation.signs 29 0x107371a2a172a1525132a2713241213032a5a183a243327081704250431070a57083a0738753a05240314310a27585a3a7534253405340314350)) = box11439_1_gram83_run0 := by decide +kernel

private theorem box11439_1_gram83_run : box11439_1_gram82_left.bind (run row11439Orientation.signs 29 0x107371a2a172a1525132a2713241213032a5a183a243327081704250431070a57083a0738753a05240314310a27585a3a7534253405340314350) = box11439_1_gram83_run0 :=
  box11439_1_gram83_run0_eq

def box11439_1_gram83 : Tree 12 := .close 29 0x107371a2a172a1525132a2713241213032a5a183a243327081704250431070a57083a0738753a05240314310a27585a3a7534253405340314350
private theorem box11439_1_gram83_checked : box11439_1_gram83.checkToFrom row11439Orientation.signs (fun _ => false) box11439_1_gram82_left = true :=
  Tree.checkToFrom_close_eq box11439_1_gram83_run (by decide +kernel)

private def box11439_1_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_1_gram82_right.bind (run row11439Orientation.signs 1 0xa753))).map Grid.toRows)
private def box11439_1_gram84_run0 : Option (Grid 12) := box11439_1_gram84_run0Rows.map Grid.ofRows
private theorem box11439_1_gram84_run0_eq : (box11439_1_gram82_right.bind (run row11439Orientation.signs 1 0xa753)) = box11439_1_gram84_run0 := by decide +kernel

private theorem box11439_1_gram84_run : box11439_1_gram82_right.bind (run row11439Orientation.signs 1 0xa753) = box11439_1_gram84_run0 :=
  box11439_1_gram84_run0_eq

private def box11439_1_gram84_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_1_gram84_run0 0 0 0 5 (133334497181351) false).map Grid.toRows)
private def box11439_1_gram84_left : Option (Grid 12) := box11439_1_gram84_leftRows.map Grid.ofRows
private theorem box11439_1_gram84_left_eq : splitChild? row11439Orientation.signs box11439_1_gram84_run0 0 0 0 5 (133334497181351) false = box11439_1_gram84_left := by decide +kernel

private def box11439_1_gram84_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_1_gram84_run0 0 0 0 5 (133334497181351) true).map Grid.toRows)
private def box11439_1_gram84_right : Option (Grid 12) := box11439_1_gram84_rightRows.map Grid.ofRows
private theorem box11439_1_gram84_right_eq : splitChild? row11439Orientation.signs box11439_1_gram84_run0 0 0 0 5 (133334497181351) true = box11439_1_gram84_right := by decide +kernel

private def box11439_1_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_1_gram84_left.bind (run row11439Orientation.signs 6 0xa273a2533250321021505130))).map Grid.toRows)
private def box11439_1_gram85_run0 : Option (Grid 12) := box11439_1_gram85_run0Rows.map Grid.ofRows
private theorem box11439_1_gram85_run0_eq : (box11439_1_gram84_left.bind (run row11439Orientation.signs 6 0xa273a2533250321021505130)) = box11439_1_gram85_run0 := by decide +kernel

private theorem box11439_1_gram85_run : box11439_1_gram84_left.bind (run row11439Orientation.signs 6 0xa273a2533250321021505130) = box11439_1_gram85_run0 :=
  box11439_1_gram85_run0_eq

def box11439_1_gram85 : Tree 12 := .close 6 0xa273a2533250321021505130
private theorem box11439_1_gram85_checked : box11439_1_gram85.checkToFrom row11439Orientation.signs (fun _ => false) box11439_1_gram84_left = true :=
  Tree.checkToFrom_close_eq box11439_1_gram85_run (by decide +kernel)

private def box11439_1_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_1_gram84_right.bind (run row11439Orientation.signs 21 0x4230432032a54253a243324140312130432032a5a2434250431032104031217043107053405340314350))).map Grid.toRows)
private def box11439_1_gram86_run0 : Option (Grid 12) := box11439_1_gram86_run0Rows.map Grid.ofRows
private theorem box11439_1_gram86_run0_eq : (box11439_1_gram84_right.bind (run row11439Orientation.signs 21 0x4230432032a54253a243324140312130432032a5a2434250431032104031217043107053405340314350)) = box11439_1_gram86_run0 := by decide +kernel

private theorem box11439_1_gram86_run : box11439_1_gram84_right.bind (run row11439Orientation.signs 21 0x4230432032a54253a243324140312130432032a5a2434250431032104031217043107053405340314350) = box11439_1_gram86_run0 :=
  box11439_1_gram86_run0_eq

def box11439_1_gram86 : Tree 12 := .close 21 0x4230432032a54253a243324140312130432032a5a2434250431032104031217043107053405340314350
private theorem box11439_1_gram86_checked : box11439_1_gram86.checkToFrom row11439Orientation.signs (fun _ => false) box11439_1_gram84_right = true :=
  Tree.checkToFrom_close_eq box11439_1_gram86_run (by decide +kernel)

def box11439_1_gram84 : Tree 12 := .split 1 0xa753 0 5 (133334497181351) box11439_1_gram85 box11439_1_gram86
private theorem box11439_1_gram84_checked : box11439_1_gram84.checkToFrom row11439Orientation.signs (fun _ => false) box11439_1_gram82_right = true :=
  Tree.checkToFrom_split_eq box11439_1_gram84_run box11439_1_gram84_left_eq box11439_1_gram84_right_eq box11439_1_gram85_checked box11439_1_gram86_checked

def box11439_1_gram82 : Tree 12 := .split 0 0x0 3 5 (-46094247419948) box11439_1_gram83 box11439_1_gram84
private theorem box11439_1_gram82_checked : box11439_1_gram82.checkToFrom row11439Orientation.signs (fun _ => false) box11439_1_gram81_left = true :=
  Tree.checkToFrom_split_eq box11439_1_gram82_run box11439_1_gram82_left_eq box11439_1_gram82_right_eq box11439_1_gram83_checked box11439_1_gram84_checked

private def box11439_1_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_1_gram81_right.bind (run row11439Orientation.signs 3 0x403143a5a183))).map Grid.toRows)
private def box11439_1_gram87_run0 : Option (Grid 12) := box11439_1_gram87_run0Rows.map Grid.ofRows
private theorem box11439_1_gram87_run0_eq : (box11439_1_gram81_right.bind (run row11439Orientation.signs 3 0x403143a5a183)) = box11439_1_gram87_run0 := by decide +kernel

private theorem box11439_1_gram87_run : box11439_1_gram81_right.bind (run row11439Orientation.signs 3 0x403143a5a183) = box11439_1_gram87_run0 :=
  box11439_1_gram87_run0_eq

private def box11439_1_gram87_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_1_gram87_run0 0 0 3 5 (-46094247419948) false).map Grid.toRows)
private def box11439_1_gram87_left : Option (Grid 12) := box11439_1_gram87_leftRows.map Grid.ofRows
private theorem box11439_1_gram87_left_eq : splitChild? row11439Orientation.signs box11439_1_gram87_run0 0 0 3 5 (-46094247419948) false = box11439_1_gram87_left := by decide +kernel

private def box11439_1_gram87_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_1_gram87_run0 0 0 3 5 (-46094247419948) true).map Grid.toRows)
private def box11439_1_gram87_right : Option (Grid 12) := box11439_1_gram87_rightRows.map Grid.ofRows
private theorem box11439_1_gram87_right_eq : splitChild? row11439Orientation.signs box11439_1_gram87_run0 0 0 3 5 (-46094247419948) true = box11439_1_gram87_right := by decide +kernel

private def box11439_1_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_1_gram87_left.bind (run row11439Orientation.signs 12 0xa372a352a2713241213043a532a5a275a154a75342535130))).map Grid.toRows)
private def box11439_1_gram88_run0 : Option (Grid 12) := box11439_1_gram88_run0Rows.map Grid.ofRows
private theorem box11439_1_gram88_run0_eq : (box11439_1_gram87_left.bind (run row11439Orientation.signs 12 0xa372a352a2713241213043a532a5a275a154a75342535130)) = box11439_1_gram88_run0 := by decide +kernel

private theorem box11439_1_gram88_run : box11439_1_gram87_left.bind (run row11439Orientation.signs 12 0xa372a352a2713241213043a532a5a275a154a75342535130) = box11439_1_gram88_run0 :=
  box11439_1_gram88_run0_eq

def box11439_1_gram88 : Tree 12 := .close 12 0xa372a352a2713241213043a532a5a275a154a75342535130
private theorem box11439_1_gram88_checked : box11439_1_gram88.checkToFrom row11439Orientation.signs (fun _ => false) box11439_1_gram87_left = true :=
  Tree.checkToFrom_close_eq box11439_1_gram88_run (by decide +kernel)

private theorem box11439_1_gram89_run : box11439_1_gram87_right.bind (run row11439Orientation.signs 0 0x0) = box11439_1_gram87_right :=
  run_from_zero row11439Orientation.signs 0 box11439_1_gram87_right

private def box11439_1_gram89_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_1_gram87_right 0 0 0 5 (133334497181351) false).map Grid.toRows)
private def box11439_1_gram89_left : Option (Grid 12) := box11439_1_gram89_leftRows.map Grid.ofRows
private theorem box11439_1_gram89_left_eq : splitChild? row11439Orientation.signs box11439_1_gram87_right 0 0 0 5 (133334497181351) false = box11439_1_gram89_left := by decide +kernel

private def box11439_1_gram89_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_1_gram87_right 0 0 0 5 (133334497181351) true).map Grid.toRows)
private def box11439_1_gram89_right : Option (Grid 12) := box11439_1_gram89_rightRows.map Grid.ofRows
private theorem box11439_1_gram89_right_eq : splitChild? row11439Orientation.signs box11439_1_gram87_right 0 0 0 5 (133334497181351) true = box11439_1_gram89_right := by decide +kernel

private def box11439_1_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_1_gram89_left.bind (run row11439Orientation.signs 7 0xa253a24342503250321021505130))).map Grid.toRows)
private def box11439_1_gram90_run0 : Option (Grid 12) := box11439_1_gram90_run0Rows.map Grid.ofRows
private theorem box11439_1_gram90_run0_eq : (box11439_1_gram89_left.bind (run row11439Orientation.signs 7 0xa253a24342503250321021505130)) = box11439_1_gram90_run0 := by decide +kernel

private theorem box11439_1_gram90_run : box11439_1_gram89_left.bind (run row11439Orientation.signs 7 0xa253a24342503250321021505130) = box11439_1_gram90_run0 :=
  box11439_1_gram90_run0_eq

def box11439_1_gram90 : Tree 12 := .close 7 0xa253a24342503250321021505130
private theorem box11439_1_gram90_checked : box11439_1_gram90.checkToFrom row11439Orientation.signs (fun _ => false) box11439_1_gram89_left = true :=
  Tree.checkToFrom_close_eq box11439_1_gram90_run (by decide +kernel)

private def box11439_1_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_1_gram89_right.bind (run row11439Orientation.signs 8 0xa253a2433241213032a5a24343504250))).map Grid.toRows)
private def box11439_1_gram91_run0 : Option (Grid 12) := box11439_1_gram91_run0Rows.map Grid.ofRows
private theorem box11439_1_gram91_run0_eq : (box11439_1_gram89_right.bind (run row11439Orientation.signs 8 0xa253a2433241213032a5a24343504250)) = box11439_1_gram91_run0 := by decide +kernel

private theorem box11439_1_gram91_run : box11439_1_gram89_right.bind (run row11439Orientation.signs 8 0xa253a2433241213032a5a24343504250) = box11439_1_gram91_run0 :=
  box11439_1_gram91_run0_eq

def box11439_1_gram91 : Tree 12 := .close 8 0xa253a2433241213032a5a24343504250
private theorem box11439_1_gram91_checked : box11439_1_gram91.checkToFrom row11439Orientation.signs (fun _ => false) box11439_1_gram89_right = true :=
  Tree.checkToFrom_close_eq box11439_1_gram91_run (by decide +kernel)

def box11439_1_gram89 : Tree 12 := .split 0 0x0 0 5 (133334497181351) box11439_1_gram90 box11439_1_gram91
private theorem box11439_1_gram89_checked : box11439_1_gram89.checkToFrom row11439Orientation.signs (fun _ => false) box11439_1_gram87_right = true :=
  Tree.checkToFrom_split_eq box11439_1_gram89_run box11439_1_gram89_left_eq box11439_1_gram89_right_eq box11439_1_gram90_checked box11439_1_gram91_checked

def box11439_1_gram87 : Tree 12 := .split 3 0x403143a5a183 3 5 (-46094247419948) box11439_1_gram88 box11439_1_gram89
private theorem box11439_1_gram87_checked : box11439_1_gram87.checkToFrom row11439Orientation.signs (fun _ => false) box11439_1_gram81_right = true :=
  Tree.checkToFrom_split_eq box11439_1_gram87_run box11439_1_gram87_left_eq box11439_1_gram87_right_eq box11439_1_gram88_checked box11439_1_gram89_checked

def box11439_1_gram81 : Tree 12 := .split 0 0x0 3 10 (-62142239410325) box11439_1_gram82 box11439_1_gram87
private theorem box11439_1_gram81_checked : box11439_1_gram81.checkToFrom row11439Orientation.signs (fun _ => false) box11439_1_gram80_left = true :=
  Tree.checkToFrom_split_eq box11439_1_gram81_run box11439_1_gram81_left_eq box11439_1_gram81_right_eq box11439_1_gram82_checked box11439_1_gram87_checked

private def box11439_1_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_1_gram80_right.bind (run row11439Orientation.signs 10 0x3241213032a5a243324121704250431040537052))).map Grid.toRows)
private def box11439_1_gram92_run0 : Option (Grid 12) := box11439_1_gram92_run0Rows.map Grid.ofRows
private theorem box11439_1_gram92_run0_eq : (box11439_1_gram80_right.bind (run row11439Orientation.signs 10 0x3241213032a5a243324121704250431040537052)) = box11439_1_gram92_run0 := by decide +kernel

private theorem box11439_1_gram92_run : box11439_1_gram80_right.bind (run row11439Orientation.signs 10 0x3241213032a5a243324121704250431040537052) = box11439_1_gram92_run0 :=
  box11439_1_gram92_run0_eq

def box11439_1_gram92 : Tree 12 := .close 10 0x3241213032a5a243324121704250431040537052
private theorem box11439_1_gram92_checked : box11439_1_gram92.checkToFrom row11439Orientation.signs (fun _ => false) box11439_1_gram80_right = true :=
  Tree.checkToFrom_close_eq box11439_1_gram92_run (by decide +kernel)

def box11439_1_gram80 : Tree 12 := .split 0 0x0 0 5 (157065249771694) box11439_1_gram81 box11439_1_gram92
private theorem box11439_1_gram80_checked : box11439_1_gram80.checkToFrom row11439Orientation.signs (fun _ => false) box11439_1_gram78_right = true :=
  Tree.checkToFrom_split_eq box11439_1_gram80_run box11439_1_gram80_left_eq box11439_1_gram80_right_eq box11439_1_gram81_checked box11439_1_gram92_checked

def box11439_1_gram78 : Tree 12 := .split 0 0x0 3 5 (-77507760610256) box11439_1_gram79 box11439_1_gram80
private theorem box11439_1_gram78_checked : box11439_1_gram78.checkToFrom row11439Orientation.signs (fun _ => false) box11439_1_gram58_right = true :=
  Tree.checkToFrom_split_eq box11439_1_gram78_run box11439_1_gram78_left_eq box11439_1_gram78_right_eq box11439_1_gram79_checked box11439_1_gram80_checked

def box11439_1_gram58 : Tree 12 := .split 3 0x327070526052 3 10 (-109603744591010) box11439_1_gram59 box11439_1_gram78
theorem box11439_1_gram58_checked : box11439_1_gram58.checkToFrom row11439Orientation.signs (fun _ => false) box11439_1_gram0_right = true :=
  Tree.checkToFrom_split_eq box11439_1_gram58_run box11439_1_gram58_left_eq box11439_1_gram58_right_eq box11439_1_gram59_checked box11439_1_gram78_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
