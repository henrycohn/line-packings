module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11439Box09.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11439Box09.Bounds

/-! # Gram checks for row 11439 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box11439_9_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_9_gram5_right.bind (run row11439Orientation.signs 1 0x6052))).map Grid.toRows)
private def box11439_9_gram51_run0 : Option (Grid 12) := box11439_9_gram51_run0Rows.map Grid.ofRows
private theorem box11439_9_gram51_run0_eq : (box11439_9_gram5_right.bind (run row11439Orientation.signs 1 0x6052)) = box11439_9_gram51_run0 := by decide +kernel

private theorem box11439_9_gram51_run : box11439_9_gram5_right.bind (run row11439Orientation.signs 1 0x6052) = box11439_9_gram51_run0 :=
  box11439_9_gram51_run0_eq

private def box11439_9_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_9_gram51_run0 0 0 3 5 (-69358615698396) false).map Grid.toRows)
private def box11439_9_gram51_left : Option (Grid 12) := box11439_9_gram51_leftRows.map Grid.ofRows
private theorem box11439_9_gram51_left_eq : splitChild? row11439Orientation.signs box11439_9_gram51_run0 0 0 3 5 (-69358615698396) false = box11439_9_gram51_left := by decide +kernel

private def box11439_9_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_9_gram51_run0 0 0 3 5 (-69358615698396) true).map Grid.toRows)
private def box11439_9_gram51_right : Option (Grid 12) := box11439_9_gram51_rightRows.map Grid.ofRows
private theorem box11439_9_gram51_right_eq : splitChild? row11439Orientation.signs box11439_9_gram51_run0 0 0 3 5 (-69358615698396) true = box11439_9_gram51_right := by decide +kernel

private def box11439_9_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_9_gram51_left.bind (run row11439Orientation.signs 5 0x40534031435053a88530))).map Grid.toRows)
private def box11439_9_gram52_run0 : Option (Grid 12) := box11439_9_gram52_run0Rows.map Grid.ofRows
private theorem box11439_9_gram52_run0_eq : (box11439_9_gram51_left.bind (run row11439Orientation.signs 5 0x40534031435053a88530)) = box11439_9_gram52_run0 := by decide +kernel

private theorem box11439_9_gram52_run : box11439_9_gram51_left.bind (run row11439Orientation.signs 5 0x40534031435053a88530) = box11439_9_gram52_run0 :=
  box11439_9_gram52_run0_eq

def box11439_9_gram52 : Tree 12 := .close 5 0x40534031435053a88530
private theorem box11439_9_gram52_checked : box11439_9_gram52.checkToFrom row11439Orientation.signs (fun _ => false) box11439_9_gram51_left = true :=
  Tree.checkToFrom_close_eq box11439_9_gram52_run (by decide +kernel)

private theorem box11439_9_gram53_run : box11439_9_gram51_right.bind (run row11439Orientation.signs 0 0x0) = box11439_9_gram51_right :=
  run_from_zero row11439Orientation.signs 0 box11439_9_gram51_right

private def box11439_9_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_9_gram51_right 0 0 3 10 (-161441033371360) false).map Grid.toRows)
private def box11439_9_gram53_left : Option (Grid 12) := box11439_9_gram53_leftRows.map Grid.ofRows
private theorem box11439_9_gram53_left_eq : splitChild? row11439Orientation.signs box11439_9_gram51_right 0 0 3 10 (-161441033371360) false = box11439_9_gram53_left := by decide +kernel

private def box11439_9_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_9_gram51_right 0 0 3 10 (-161441033371360) true).map Grid.toRows)
private def box11439_9_gram53_right : Option (Grid 12) := box11439_9_gram53_rightRows.map Grid.ofRows
private theorem box11439_9_gram53_right_eq : splitChild? row11439Orientation.signs box11439_9_gram51_right 0 0 3 10 (-161441033371360) true = box11439_9_gram53_right := by decide +kernel

private def box11439_9_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_9_gram53_left.bind (run row11439Orientation.signs 4 0x7083857387a3a753))).map Grid.toRows)
private def box11439_9_gram54_run0 : Option (Grid 12) := box11439_9_gram54_run0Rows.map Grid.ofRows
private theorem box11439_9_gram54_run0_eq : (box11439_9_gram53_left.bind (run row11439Orientation.signs 4 0x7083857387a3a753)) = box11439_9_gram54_run0 := by decide +kernel

private theorem box11439_9_gram54_run : box11439_9_gram53_left.bind (run row11439Orientation.signs 4 0x7083857387a3a753) = box11439_9_gram54_run0 :=
  box11439_9_gram54_run0_eq

private def box11439_9_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_9_gram54_run0 0 0 0 5 (148786202353686) false).map Grid.toRows)
private def box11439_9_gram54_left : Option (Grid 12) := box11439_9_gram54_leftRows.map Grid.ofRows
private theorem box11439_9_gram54_left_eq : splitChild? row11439Orientation.signs box11439_9_gram54_run0 0 0 0 5 (148786202353686) false = box11439_9_gram54_left := by decide +kernel

private def box11439_9_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_9_gram54_run0 0 0 0 5 (148786202353686) true).map Grid.toRows)
private def box11439_9_gram54_right : Option (Grid 12) := box11439_9_gram54_rightRows.map Grid.ofRows
private theorem box11439_9_gram54_right_eq : splitChild? row11439Orientation.signs box11439_9_gram54_run0 0 0 0 5 (148786202353686) true = box11439_9_gram54_right := by decide +kernel

private theorem box11439_9_gram55_run : box11439_9_gram54_left.bind (run row11439Orientation.signs 0 0x0) = box11439_9_gram54_left :=
  run_from_zero row11439Orientation.signs 0 box11439_9_gram54_left

private def box11439_9_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_9_gram54_left 0 0 3 10 (-184461637789601) false).map Grid.toRows)
private def box11439_9_gram55_left : Option (Grid 12) := box11439_9_gram55_leftRows.map Grid.ofRows
private theorem box11439_9_gram55_left_eq : splitChild? row11439Orientation.signs box11439_9_gram54_left 0 0 3 10 (-184461637789601) false = box11439_9_gram55_left := by decide +kernel

private def box11439_9_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_9_gram54_left 0 0 3 10 (-184461637789601) true).map Grid.toRows)
private def box11439_9_gram55_right : Option (Grid 12) := box11439_9_gram55_rightRows.map Grid.ofRows
private theorem box11439_9_gram55_right_eq : splitChild? row11439Orientation.signs box11439_9_gram54_left 0 0 3 10 (-184461637789601) true = box11439_9_gram55_right := by decide +kernel

private def box11439_9_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_9_gram55_left.bind (run row11439Orientation.signs 3 0xa076a75353a8))).map Grid.toRows)
private def box11439_9_gram56_run0 : Option (Grid 12) := box11439_9_gram56_run0Rows.map Grid.ofRows
private theorem box11439_9_gram56_run0_eq : (box11439_9_gram55_left.bind (run row11439Orientation.signs 3 0xa076a75353a8)) = box11439_9_gram56_run0 := by decide +kernel

private theorem box11439_9_gram56_run : box11439_9_gram55_left.bind (run row11439Orientation.signs 3 0xa076a75353a8) = box11439_9_gram56_run0 :=
  box11439_9_gram56_run0_eq

def box11439_9_gram56 : Tree 12 := .close 3 0xa076a75353a8
private theorem box11439_9_gram56_checked : box11439_9_gram56.checkToFrom row11439Orientation.signs (fun _ => false) box11439_9_gram55_left = true :=
  Tree.checkToFrom_close_eq box11439_9_gram56_run (by decide +kernel)

private theorem box11439_9_gram57_run : box11439_9_gram55_right.bind (run row11439Orientation.signs 0 0x0) = box11439_9_gram55_right :=
  run_from_zero row11439Orientation.signs 0 box11439_9_gram55_right

private def box11439_9_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_9_gram55_right 0 0 3 5 (-47844028349787) false).map Grid.toRows)
private def box11439_9_gram57_left : Option (Grid 12) := box11439_9_gram57_leftRows.map Grid.ofRows
private theorem box11439_9_gram57_left_eq : splitChild? row11439Orientation.signs box11439_9_gram55_right 0 0 3 5 (-47844028349787) false = box11439_9_gram57_left := by decide +kernel

private def box11439_9_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_9_gram55_right 0 0 3 5 (-47844028349787) true).map Grid.toRows)
private def box11439_9_gram57_right : Option (Grid 12) := box11439_9_gram57_rightRows.map Grid.ofRows
private theorem box11439_9_gram57_right_eq : splitChild? row11439Orientation.signs box11439_9_gram55_right 0 0 3 5 (-47844028349787) true = box11439_9_gram57_right := by decide +kernel

private def box11439_9_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_9_gram57_left.bind (run row11439Orientation.signs 2 0x53a88530))).map Grid.toRows)
private def box11439_9_gram58_run0 : Option (Grid 12) := box11439_9_gram58_run0Rows.map Grid.ofRows
private theorem box11439_9_gram58_run0_eq : (box11439_9_gram57_left.bind (run row11439Orientation.signs 2 0x53a88530)) = box11439_9_gram58_run0 := by decide +kernel

private theorem box11439_9_gram58_run : box11439_9_gram57_left.bind (run row11439Orientation.signs 2 0x53a88530) = box11439_9_gram58_run0 :=
  box11439_9_gram58_run0_eq

def box11439_9_gram58 : Tree 12 := .close 2 0x53a88530
private theorem box11439_9_gram58_checked : box11439_9_gram58.checkToFrom row11439Orientation.signs (fun _ => false) box11439_9_gram57_left = true :=
  Tree.checkToFrom_close_eq box11439_9_gram58_run (by decide +kernel)

private def box11439_9_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_9_gram57_right.bind (run row11439Orientation.signs 2 0xa076a753))).map Grid.toRows)
private def box11439_9_gram59_run0 : Option (Grid 12) := box11439_9_gram59_run0Rows.map Grid.ofRows
private theorem box11439_9_gram59_run0_eq : (box11439_9_gram57_right.bind (run row11439Orientation.signs 2 0xa076a753)) = box11439_9_gram59_run0 := by decide +kernel

private theorem box11439_9_gram59_run : box11439_9_gram57_right.bind (run row11439Orientation.signs 2 0xa076a753) = box11439_9_gram59_run0 :=
  box11439_9_gram59_run0_eq

def box11439_9_gram59 : Tree 12 := .close 2 0xa076a753
private theorem box11439_9_gram59_checked : box11439_9_gram59.checkToFrom row11439Orientation.signs (fun _ => false) box11439_9_gram57_right = true :=
  Tree.checkToFrom_close_eq box11439_9_gram59_run (by decide +kernel)

def box11439_9_gram57 : Tree 12 := .split 0 0x0 3 5 (-47844028349787) box11439_9_gram58 box11439_9_gram59
private theorem box11439_9_gram57_checked : box11439_9_gram57.checkToFrom row11439Orientation.signs (fun _ => false) box11439_9_gram55_right = true :=
  Tree.checkToFrom_split_eq box11439_9_gram57_run box11439_9_gram57_left_eq box11439_9_gram57_right_eq box11439_9_gram58_checked box11439_9_gram59_checked

def box11439_9_gram55 : Tree 12 := .split 0 0x0 3 10 (-184461637789601) box11439_9_gram56 box11439_9_gram57
private theorem box11439_9_gram55_checked : box11439_9_gram55.checkToFrom row11439Orientation.signs (fun _ => false) box11439_9_gram54_left = true :=
  Tree.checkToFrom_split_eq box11439_9_gram55_run box11439_9_gram55_left_eq box11439_9_gram55_right_eq box11439_9_gram56_checked box11439_9_gram57_checked

private def box11439_9_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_9_gram54_right.bind (run row11439Orientation.signs 1 0x7150))).map Grid.toRows)
private def box11439_9_gram60_run0 : Option (Grid 12) := box11439_9_gram60_run0Rows.map Grid.ofRows
private theorem box11439_9_gram60_run0_eq : (box11439_9_gram54_right.bind (run row11439Orientation.signs 1 0x7150)) = box11439_9_gram60_run0 := by decide +kernel

private theorem box11439_9_gram60_run : box11439_9_gram54_right.bind (run row11439Orientation.signs 1 0x7150) = box11439_9_gram60_run0 :=
  box11439_9_gram60_run0_eq

def box11439_9_gram60 : Tree 12 := .close 1 0x7150
private theorem box11439_9_gram60_checked : box11439_9_gram60.checkToFrom row11439Orientation.signs (fun _ => false) box11439_9_gram54_right = true :=
  Tree.checkToFrom_close_eq box11439_9_gram60_run (by decide +kernel)

def box11439_9_gram54 : Tree 12 := .split 4 0x7083857387a3a753 0 5 (148786202353686) box11439_9_gram55 box11439_9_gram60
private theorem box11439_9_gram54_checked : box11439_9_gram54.checkToFrom row11439Orientation.signs (fun _ => false) box11439_9_gram53_left = true :=
  Tree.checkToFrom_split_eq box11439_9_gram54_run box11439_9_gram54_left_eq box11439_9_gram54_right_eq box11439_9_gram55_checked box11439_9_gram60_checked

private theorem box11439_9_gram61_run : box11439_9_gram53_right.bind (run row11439Orientation.signs 0 0x0) = box11439_9_gram53_right :=
  run_from_zero row11439Orientation.signs 0 box11439_9_gram53_right

private def box11439_9_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_9_gram53_right 0 0 0 5 (158467059396349) false).map Grid.toRows)
private def box11439_9_gram61_left : Option (Grid 12) := box11439_9_gram61_leftRows.map Grid.ofRows
private theorem box11439_9_gram61_left_eq : splitChild? row11439Orientation.signs box11439_9_gram53_right 0 0 0 5 (158467059396349) false = box11439_9_gram61_left := by decide +kernel

private def box11439_9_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_9_gram53_right 0 0 0 5 (158467059396349) true).map Grid.toRows)
private def box11439_9_gram61_right : Option (Grid 12) := box11439_9_gram61_rightRows.map Grid.ofRows
private theorem box11439_9_gram61_right_eq : splitChild? row11439Orientation.signs box11439_9_gram53_right 0 0 0 5 (158467059396349) true = box11439_9_gram61_right := by decide +kernel

private theorem box11439_9_gram62_run : box11439_9_gram61_left.bind (run row11439Orientation.signs 0 0x0) = box11439_9_gram61_left :=
  run_from_zero row11439Orientation.signs 0 box11439_9_gram61_left

private def box11439_9_gram62_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_9_gram61_left 0 0 3 5 (-46338011280155) false).map Grid.toRows)
private def box11439_9_gram62_left : Option (Grid 12) := box11439_9_gram62_leftRows.map Grid.ofRows
private theorem box11439_9_gram62_left_eq : splitChild? row11439Orientation.signs box11439_9_gram61_left 0 0 3 5 (-46338011280155) false = box11439_9_gram62_left := by decide +kernel

private def box11439_9_gram62_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_9_gram61_left 0 0 3 5 (-46338011280155) true).map Grid.toRows)
private def box11439_9_gram62_right : Option (Grid 12) := box11439_9_gram62_rightRows.map Grid.ofRows
private theorem box11439_9_gram62_right_eq : splitChild? row11439Orientation.signs box11439_9_gram61_left 0 0 3 5 (-46338011280155) true = box11439_9_gram62_right := by decide +kernel

private def box11439_9_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_9_gram62_left.bind (run row11439Orientation.signs 32 0xa04340a14310a043a05240a1a253a243a043a05232404310a24340a1823142503240823021304310a05240a142503240a183a243a043a052a2414031817042503240213043104031425032404310a18370834031817042504310807387534031431085a3425370534053403143508530))).map Grid.toRows)
private def box11439_9_gram63_run0 : Option (Grid 12) := box11439_9_gram63_run0Rows.map Grid.ofRows
private theorem box11439_9_gram63_run0_eq : (box11439_9_gram62_left.bind (run row11439Orientation.signs 32 0xa04340a14310a043a05240a1a253a243a043a05232404310a24340a1823142503240823021304310a05240a142503240a183a243a043a052a2414031817042503240213043104031425032404310a18370834031817042504310807387534031431085a3425370534053403143508530)) = box11439_9_gram63_run0 := by decide +kernel

private def box11439_9_gram63_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_9_gram63_run0.bind (run row11439Orientation.signs 24 0xa04340a14310a043a05240a1a253a243a043a05232404310a24340a1823142503240823021304310a05240a142503240))).map Grid.toRows)
private def box11439_9_gram63_run32 : Option (Grid 12) := box11439_9_gram63_run32Rows.map Grid.ofRows
private theorem box11439_9_gram63_run32_eq : (box11439_9_gram63_run0.bind (run row11439Orientation.signs 24 0xa04340a14310a043a05240a1a253a243a043a05232404310a24340a1823142503240823021304310a05240a142503240)) = box11439_9_gram63_run32 := by decide +kernel

private theorem box11439_9_gram63_run : box11439_9_gram62_left.bind (run row11439Orientation.signs 56 0xa04340a14310a043a05240a1a253a243a043a05232404310a24340a1823142503240823021304310a05240a142503240a183a243a043a052a2414031817042503240213043104031425032404310a18370834031817042504310807387534031431085a3425370534053403143508530) = box11439_9_gram63_run32 :=
  run_from_eq row11439Orientation.signs 32 24 0xa04340a14310a043a05240a1a253a243a043a05232404310a24340a1823142503240823021304310a05240a142503240a183a243a043a052a2414031817042503240213043104031425032404310a18370834031817042504310807387534031431085a3425370534053403143508530 box11439_9_gram63_run0_eq (box11439_9_gram63_run32_eq)

private def box11439_9_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_9_gram63_run32 0 0 3 10 (-138420428953119) false).map Grid.toRows)
private def box11439_9_gram63_left : Option (Grid 12) := box11439_9_gram63_leftRows.map Grid.ofRows
private theorem box11439_9_gram63_left_eq : splitChild? row11439Orientation.signs box11439_9_gram63_run32 0 0 3 10 (-138420428953119) false = box11439_9_gram63_left := by decide +kernel

private def box11439_9_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_9_gram63_run32 0 0 3 10 (-138420428953119) true).map Grid.toRows)
private def box11439_9_gram63_right : Option (Grid 12) := box11439_9_gram63_rightRows.map Grid.ofRows
private theorem box11439_9_gram63_right_eq : splitChild? row11439Orientation.signs box11439_9_gram63_run32 0 0 3 10 (-138420428953119) true = box11439_9_gram63_right := by decide +kernel

private def box11439_9_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_9_gram63_left.bind (run row11439Orientation.signs 8 0x852082a5825085305083805282a585a3))).map Grid.toRows)
private def box11439_9_gram64_run0 : Option (Grid 12) := box11439_9_gram64_run0Rows.map Grid.ofRows
private theorem box11439_9_gram64_run0_eq : (box11439_9_gram63_left.bind (run row11439Orientation.signs 8 0x852082a5825085305083805282a585a3)) = box11439_9_gram64_run0 := by decide +kernel

private theorem box11439_9_gram64_run : box11439_9_gram63_left.bind (run row11439Orientation.signs 8 0x852082a5825085305083805282a585a3) = box11439_9_gram64_run0 :=
  box11439_9_gram64_run0_eq

def box11439_9_gram64 : Tree 12 := .close 8 0x852082a5825085305083805282a585a3
private theorem box11439_9_gram64_checked : box11439_9_gram64.checkToFrom row11439Orientation.signs (fun _ => false) box11439_9_gram63_left = true :=
  Tree.checkToFrom_close_eq box11439_9_gram64_run (by decide +kernel)

private def box11439_9_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_9_gram63_right.bind (run row11439Orientation.signs 4 0x403143a0a4304310))).map Grid.toRows)
private def box11439_9_gram65_run0 : Option (Grid 12) := box11439_9_gram65_run0Rows.map Grid.ofRows
private theorem box11439_9_gram65_run0_eq : (box11439_9_gram63_right.bind (run row11439Orientation.signs 4 0x403143a0a4304310)) = box11439_9_gram65_run0 := by decide +kernel

private theorem box11439_9_gram65_run : box11439_9_gram63_right.bind (run row11439Orientation.signs 4 0x403143a0a4304310) = box11439_9_gram65_run0 :=
  box11439_9_gram65_run0_eq

def box11439_9_gram65 : Tree 12 := .close 4 0x403143a0a4304310
private theorem box11439_9_gram65_checked : box11439_9_gram65.checkToFrom row11439Orientation.signs (fun _ => false) box11439_9_gram63_right = true :=
  Tree.checkToFrom_close_eq box11439_9_gram65_run (by decide +kernel)

def box11439_9_gram63 : Tree 12 := .split 56 0xa04340a14310a043a05240a1a253a243a043a05232404310a24340a1823142503240823021304310a05240a142503240a183a243a043a052a2414031817042503240213043104031425032404310a18370834031817042504310807387534031431085a3425370534053403143508530 3 10 (-138420428953119) box11439_9_gram64 box11439_9_gram65
private theorem box11439_9_gram63_checked : box11439_9_gram63.checkToFrom row11439Orientation.signs (fun _ => false) box11439_9_gram62_left = true :=
  Tree.checkToFrom_split_eq box11439_9_gram63_run box11439_9_gram63_left_eq box11439_9_gram63_right_eq box11439_9_gram64_checked box11439_9_gram65_checked

private def box11439_9_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_9_gram62_right.bind (run row11439Orientation.signs 7 0xa0523270a27676a5a75387537053))).map Grid.toRows)
private def box11439_9_gram66_run0 : Option (Grid 12) := box11439_9_gram66_run0Rows.map Grid.ofRows
private theorem box11439_9_gram66_run0_eq : (box11439_9_gram62_right.bind (run row11439Orientation.signs 7 0xa0523270a27676a5a75387537053)) = box11439_9_gram66_run0 := by decide +kernel

private theorem box11439_9_gram66_run : box11439_9_gram62_right.bind (run row11439Orientation.signs 7 0xa0523270a27676a5a75387537053) = box11439_9_gram66_run0 :=
  box11439_9_gram66_run0_eq

private def box11439_9_gram66_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_9_gram66_run0 0 0 3 10 (-138420428953119) false).map Grid.toRows)
private def box11439_9_gram66_left : Option (Grid 12) := box11439_9_gram66_leftRows.map Grid.ofRows
private theorem box11439_9_gram66_left_eq : splitChild? row11439Orientation.signs box11439_9_gram66_run0 0 0 3 10 (-138420428953119) false = box11439_9_gram66_left := by decide +kernel

private def box11439_9_gram66_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_9_gram66_run0 0 0 3 10 (-138420428953119) true).map Grid.toRows)
private def box11439_9_gram66_right : Option (Grid 12) := box11439_9_gram66_rightRows.map Grid.ofRows
private theorem box11439_9_gram66_right_eq : splitChild? row11439Orientation.signs box11439_9_gram66_run0 0 0 3 10 (-138420428953119) true = box11439_9_gram66_right := by decide +kernel

private def box11439_9_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_9_gram66_left.bind (run row11439Orientation.signs 32 0x852082a686a08670a0838052605276a165a0617060a861a782a686726072a05276a16170825076ba60a861a7ba76a1837183a08370838073865365a26152823187a082a032708130a27663a572a551837083807365a2a0528170217076baba76a27676a582a587a385a3a753))).map Grid.toRows)
private def box11439_9_gram67_run0 : Option (Grid 12) := box11439_9_gram67_run0Rows.map Grid.ofRows
private theorem box11439_9_gram67_run0_eq : (box11439_9_gram66_left.bind (run row11439Orientation.signs 32 0x852082a686a08670a0838052605276a165a0617060a861a782a686726072a05276a16170825076ba60a861a7ba76a1837183a08370838073865365a26152823187a082a032708130a27663a572a551837083807365a2a0528170217076baba76a27676a582a587a385a3a753)) = box11439_9_gram67_run0 := by decide +kernel

private def box11439_9_gram67_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_9_gram67_run0.bind (run row11439Orientation.signs 22 0x852082a686a08670a0838052605276a165a0617060a861a782a686726072a05276a16170825076ba60a861a7))).map Grid.toRows)
private def box11439_9_gram67_run32 : Option (Grid 12) := box11439_9_gram67_run32Rows.map Grid.ofRows
private theorem box11439_9_gram67_run32_eq : (box11439_9_gram67_run0.bind (run row11439Orientation.signs 22 0x852082a686a08670a0838052605276a165a0617060a861a782a686726072a05276a16170825076ba60a861a7)) = box11439_9_gram67_run32 := by decide +kernel

private theorem box11439_9_gram67_run : box11439_9_gram66_left.bind (run row11439Orientation.signs 54 0x852082a686a08670a0838052605276a165a0617060a861a782a686726072a05276a16170825076ba60a861a7ba76a1837183a08370838073865365a26152823187a082a032708130a27663a572a551837083807365a2a0528170217076baba76a27676a582a587a385a3a753) = box11439_9_gram67_run32 :=
  run_from_eq row11439Orientation.signs 32 22 0x852082a686a08670a0838052605276a165a0617060a861a782a686726072a05276a16170825076ba60a861a7ba76a1837183a08370838073865365a26152823187a082a032708130a27663a572a551837083807365a2a0528170217076baba76a27676a582a587a385a3a753 box11439_9_gram67_run0_eq (box11439_9_gram67_run32_eq)

def box11439_9_gram67 : Tree 12 := .close 54 0x852082a686a08670a0838052605276a165a0617060a861a782a686726072a05276a16170825076ba60a861a7ba76a1837183a08370838073865365a26152823187a082a032708130a27663a572a551837083807365a2a0528170217076baba76a27676a582a587a385a3a753
private theorem box11439_9_gram67_checked : box11439_9_gram67.checkToFrom row11439Orientation.signs (fun _ => false) box11439_9_gram66_left = true :=
  Tree.checkToFrom_close_eq box11439_9_gram67_run (by decide +kernel)

private def box11439_9_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_9_gram66_right.bind (run row11439Orientation.signs 25 0x5042503242a140a1425132412130431032102175a18351834253817251328231402182a08170213082a532a587a385a3a073))).map Grid.toRows)
private def box11439_9_gram68_run0 : Option (Grid 12) := box11439_9_gram68_run0Rows.map Grid.ofRows
private theorem box11439_9_gram68_run0_eq : (box11439_9_gram66_right.bind (run row11439Orientation.signs 25 0x5042503242a140a1425132412130431032102175a18351834253817251328231402182a08170213082a532a587a385a3a073)) = box11439_9_gram68_run0 := by decide +kernel

private theorem box11439_9_gram68_run : box11439_9_gram66_right.bind (run row11439Orientation.signs 25 0x5042503242a140a1425132412130431032102175a18351834253817251328231402182a08170213082a532a587a385a3a073) = box11439_9_gram68_run0 :=
  box11439_9_gram68_run0_eq

def box11439_9_gram68 : Tree 12 := .close 25 0x5042503242a140a1425132412130431032102175a18351834253817251328231402182a08170213082a532a587a385a3a073
private theorem box11439_9_gram68_checked : box11439_9_gram68.checkToFrom row11439Orientation.signs (fun _ => false) box11439_9_gram66_right = true :=
  Tree.checkToFrom_close_eq box11439_9_gram68_run (by decide +kernel)

def box11439_9_gram66 : Tree 12 := .split 7 0xa0523270a27676a5a75387537053 3 10 (-138420428953119) box11439_9_gram67 box11439_9_gram68
private theorem box11439_9_gram66_checked : box11439_9_gram66.checkToFrom row11439Orientation.signs (fun _ => false) box11439_9_gram62_right = true :=
  Tree.checkToFrom_split_eq box11439_9_gram66_run box11439_9_gram66_left_eq box11439_9_gram66_right_eq box11439_9_gram67_checked box11439_9_gram68_checked

def box11439_9_gram62 : Tree 12 := .split 0 0x0 3 5 (-46338011280155) box11439_9_gram63 box11439_9_gram66
private theorem box11439_9_gram62_checked : box11439_9_gram62.checkToFrom row11439Orientation.signs (fun _ => false) box11439_9_gram61_left = true :=
  Tree.checkToFrom_split_eq box11439_9_gram62_run box11439_9_gram62_left_eq box11439_9_gram62_right_eq box11439_9_gram63_checked box11439_9_gram66_checked

private def box11439_9_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_9_gram61_right.bind (run row11439Orientation.signs 2 0x53a88530))).map Grid.toRows)
private def box11439_9_gram69_run0 : Option (Grid 12) := box11439_9_gram69_run0Rows.map Grid.ofRows
private theorem box11439_9_gram69_run0_eq : (box11439_9_gram61_right.bind (run row11439Orientation.signs 2 0x53a88530)) = box11439_9_gram69_run0 := by decide +kernel

private theorem box11439_9_gram69_run : box11439_9_gram61_right.bind (run row11439Orientation.signs 2 0x53a88530) = box11439_9_gram69_run0 :=
  box11439_9_gram69_run0_eq

def box11439_9_gram69 : Tree 12 := .close 2 0x53a88530
private theorem box11439_9_gram69_checked : box11439_9_gram69.checkToFrom row11439Orientation.signs (fun _ => false) box11439_9_gram61_right = true :=
  Tree.checkToFrom_close_eq box11439_9_gram69_run (by decide +kernel)

def box11439_9_gram61 : Tree 12 := .split 0 0x0 0 5 (158467059396349) box11439_9_gram62 box11439_9_gram69
private theorem box11439_9_gram61_checked : box11439_9_gram61.checkToFrom row11439Orientation.signs (fun _ => false) box11439_9_gram53_right = true :=
  Tree.checkToFrom_split_eq box11439_9_gram61_run box11439_9_gram61_left_eq box11439_9_gram61_right_eq box11439_9_gram62_checked box11439_9_gram69_checked

def box11439_9_gram53 : Tree 12 := .split 0 0x0 3 10 (-161441033371360) box11439_9_gram54 box11439_9_gram61
private theorem box11439_9_gram53_checked : box11439_9_gram53.checkToFrom row11439Orientation.signs (fun _ => false) box11439_9_gram51_right = true :=
  Tree.checkToFrom_split_eq box11439_9_gram53_run box11439_9_gram53_left_eq box11439_9_gram53_right_eq box11439_9_gram54_checked box11439_9_gram61_checked

def box11439_9_gram51 : Tree 12 := .split 1 0x6052 3 5 (-69358615698396) box11439_9_gram52 box11439_9_gram53
theorem box11439_9_gram51_checked : box11439_9_gram51.checkToFrom row11439Orientation.signs (fun _ => false) box11439_9_gram5_right = true :=
  Tree.checkToFrom_split_eq box11439_9_gram51_run box11439_9_gram51_left_eq box11439_9_gram51_right_eq box11439_9_gram52_checked box11439_9_gram53_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
