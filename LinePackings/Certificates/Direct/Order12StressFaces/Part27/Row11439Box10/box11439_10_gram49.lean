module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11439Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11439Box10.Bounds

/-! # Gram checks for row 11439 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box11439_10_gram49_run : box11439_10_gram3_right.bind (run row11439Orientation.signs 0 0x0) = box11439_10_gram3_right :=
  run_from_zero row11439Orientation.signs 0 box11439_10_gram3_right

private def box11439_10_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_10_gram3_right 0 0 3 5 (-70267208676881) false).map Grid.toRows)
private def box11439_10_gram49_left : Option (Grid 12) := box11439_10_gram49_leftRows.map Grid.ofRows
private theorem box11439_10_gram49_left_eq : splitChild? row11439Orientation.signs box11439_10_gram3_right 0 0 3 5 (-70267208676881) false = box11439_10_gram49_left := by decide +kernel

private def box11439_10_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_10_gram3_right 0 0 3 5 (-70267208676881) true).map Grid.toRows)
private def box11439_10_gram49_right : Option (Grid 12) := box11439_10_gram49_rightRows.map Grid.ofRows
private theorem box11439_10_gram49_right_eq : splitChild? row11439Orientation.signs box11439_10_gram3_right 0 0 3 5 (-70267208676881) true = box11439_10_gram49_right := by decide +kernel

private def box11439_10_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_10_gram49_left.bind (run row11439Orientation.signs 3 0x513053a88530))).map Grid.toRows)
private def box11439_10_gram50_run0 : Option (Grid 12) := box11439_10_gram50_run0Rows.map Grid.ofRows
private theorem box11439_10_gram50_run0_eq : (box11439_10_gram49_left.bind (run row11439Orientation.signs 3 0x513053a88530)) = box11439_10_gram50_run0 := by decide +kernel

private theorem box11439_10_gram50_run : box11439_10_gram49_left.bind (run row11439Orientation.signs 3 0x513053a88530) = box11439_10_gram50_run0 :=
  box11439_10_gram50_run0_eq

def box11439_10_gram50 : Tree 12 := .close 3 0x513053a88530
private theorem box11439_10_gram50_checked : box11439_10_gram50.checkToFrom row11439Orientation.signs (fun _ => false) box11439_10_gram49_left = true :=
  Tree.checkToFrom_close_eq box11439_10_gram50_run (by decide +kernel)

private theorem box11439_10_gram51_run : box11439_10_gram49_right.bind (run row11439Orientation.signs 0 0x0) = box11439_10_gram49_right :=
  run_from_zero row11439Orientation.signs 0 box11439_10_gram49_right

private def box11439_10_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_10_gram49_right 0 0 3 10 (-161990188302143) false).map Grid.toRows)
private def box11439_10_gram51_left : Option (Grid 12) := box11439_10_gram51_leftRows.map Grid.ofRows
private theorem box11439_10_gram51_left_eq : splitChild? row11439Orientation.signs box11439_10_gram49_right 0 0 3 10 (-161990188302143) false = box11439_10_gram51_left := by decide +kernel

private def box11439_10_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_10_gram49_right 0 0 3 10 (-161990188302143) true).map Grid.toRows)
private def box11439_10_gram51_right : Option (Grid 12) := box11439_10_gram51_rightRows.map Grid.ofRows
private theorem box11439_10_gram51_right_eq : splitChild? row11439Orientation.signs box11439_10_gram49_right 0 0 3 10 (-161990188302143) true = box11439_10_gram51_right := by decide +kernel

private def box11439_10_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_10_gram51_left.bind (run row11439Orientation.signs 3 0x708387a3a753))).map Grid.toRows)
private def box11439_10_gram52_run0 : Option (Grid 12) := box11439_10_gram52_run0Rows.map Grid.ofRows
private theorem box11439_10_gram52_run0_eq : (box11439_10_gram51_left.bind (run row11439Orientation.signs 3 0x708387a3a753)) = box11439_10_gram52_run0 := by decide +kernel

private theorem box11439_10_gram52_run : box11439_10_gram51_left.bind (run row11439Orientation.signs 3 0x708387a3a753) = box11439_10_gram52_run0 :=
  box11439_10_gram52_run0_eq

private def box11439_10_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_10_gram52_run0 0 0 0 5 (148460458350314) false).map Grid.toRows)
private def box11439_10_gram52_left : Option (Grid 12) := box11439_10_gram52_leftRows.map Grid.ofRows
private theorem box11439_10_gram52_left_eq : splitChild? row11439Orientation.signs box11439_10_gram52_run0 0 0 0 5 (148460458350314) false = box11439_10_gram52_left := by decide +kernel

private def box11439_10_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_10_gram52_run0 0 0 0 5 (148460458350314) true).map Grid.toRows)
private def box11439_10_gram52_right : Option (Grid 12) := box11439_10_gram52_rightRows.map Grid.ofRows
private theorem box11439_10_gram52_right_eq : splitChild? row11439Orientation.signs box11439_10_gram52_run0 0 0 0 5 (148460458350314) true = box11439_10_gram52_right := by decide +kernel

private theorem box11439_10_gram53_run : box11439_10_gram52_left.bind (run row11439Orientation.signs 0 0x0) = box11439_10_gram52_left :=
  run_from_zero row11439Orientation.signs 0 box11439_10_gram52_left

private def box11439_10_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_10_gram52_left 0 0 3 10 (-184920933208459) false).map Grid.toRows)
private def box11439_10_gram53_left : Option (Grid 12) := box11439_10_gram53_leftRows.map Grid.ofRows
private theorem box11439_10_gram53_left_eq : splitChild? row11439Orientation.signs box11439_10_gram52_left 0 0 3 10 (-184920933208459) false = box11439_10_gram53_left := by decide +kernel

private def box11439_10_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_10_gram52_left 0 0 3 10 (-184920933208459) true).map Grid.toRows)
private def box11439_10_gram53_right : Option (Grid 12) := box11439_10_gram53_rightRows.map Grid.ofRows
private theorem box11439_10_gram53_right_eq : splitChild? row11439Orientation.signs box11439_10_gram52_left 0 0 3 10 (-184920933208459) true = box11439_10_gram53_right := by decide +kernel

private def box11439_10_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_10_gram53_left.bind (run row11439Orientation.signs 3 0xa076a75353a8))).map Grid.toRows)
private def box11439_10_gram54_run0 : Option (Grid 12) := box11439_10_gram54_run0Rows.map Grid.ofRows
private theorem box11439_10_gram54_run0_eq : (box11439_10_gram53_left.bind (run row11439Orientation.signs 3 0xa076a75353a8)) = box11439_10_gram54_run0 := by decide +kernel

private theorem box11439_10_gram54_run : box11439_10_gram53_left.bind (run row11439Orientation.signs 3 0xa076a75353a8) = box11439_10_gram54_run0 :=
  box11439_10_gram54_run0_eq

def box11439_10_gram54 : Tree 12 := .close 3 0xa076a75353a8
private theorem box11439_10_gram54_checked : box11439_10_gram54.checkToFrom row11439Orientation.signs (fun _ => false) box11439_10_gram53_left = true :=
  Tree.checkToFrom_close_eq box11439_10_gram54_run (by decide +kernel)

private theorem box11439_10_gram55_run : box11439_10_gram53_right.bind (run row11439Orientation.signs 0 0x0) = box11439_10_gram53_right :=
  run_from_zero row11439Orientation.signs 0 box11439_10_gram53_right

private def box11439_10_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_10_gram53_right 0 0 3 5 (-48713801166544) false).map Grid.toRows)
private def box11439_10_gram55_left : Option (Grid 12) := box11439_10_gram55_leftRows.map Grid.ofRows
private theorem box11439_10_gram55_left_eq : splitChild? row11439Orientation.signs box11439_10_gram53_right 0 0 3 5 (-48713801166544) false = box11439_10_gram55_left := by decide +kernel

private def box11439_10_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_10_gram53_right 0 0 3 5 (-48713801166544) true).map Grid.toRows)
private def box11439_10_gram55_right : Option (Grid 12) := box11439_10_gram55_rightRows.map Grid.ofRows
private theorem box11439_10_gram55_right_eq : splitChild? row11439Orientation.signs box11439_10_gram53_right 0 0 3 5 (-48713801166544) true = box11439_10_gram55_right := by decide +kernel

private def box11439_10_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_10_gram55_left.bind (run row11439Orientation.signs 2 0x53a88530))).map Grid.toRows)
private def box11439_10_gram56_run0 : Option (Grid 12) := box11439_10_gram56_run0Rows.map Grid.ofRows
private theorem box11439_10_gram56_run0_eq : (box11439_10_gram55_left.bind (run row11439Orientation.signs 2 0x53a88530)) = box11439_10_gram56_run0 := by decide +kernel

private theorem box11439_10_gram56_run : box11439_10_gram55_left.bind (run row11439Orientation.signs 2 0x53a88530) = box11439_10_gram56_run0 :=
  box11439_10_gram56_run0_eq

def box11439_10_gram56 : Tree 12 := .close 2 0x53a88530
private theorem box11439_10_gram56_checked : box11439_10_gram56.checkToFrom row11439Orientation.signs (fun _ => false) box11439_10_gram55_left = true :=
  Tree.checkToFrom_close_eq box11439_10_gram56_run (by decide +kernel)

private def box11439_10_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_10_gram55_right.bind (run row11439Orientation.signs 2 0xa076a753))).map Grid.toRows)
private def box11439_10_gram57_run0 : Option (Grid 12) := box11439_10_gram57_run0Rows.map Grid.ofRows
private theorem box11439_10_gram57_run0_eq : (box11439_10_gram55_right.bind (run row11439Orientation.signs 2 0xa076a753)) = box11439_10_gram57_run0 := by decide +kernel

private theorem box11439_10_gram57_run : box11439_10_gram55_right.bind (run row11439Orientation.signs 2 0xa076a753) = box11439_10_gram57_run0 :=
  box11439_10_gram57_run0_eq

def box11439_10_gram57 : Tree 12 := .close 2 0xa076a753
private theorem box11439_10_gram57_checked : box11439_10_gram57.checkToFrom row11439Orientation.signs (fun _ => false) box11439_10_gram55_right = true :=
  Tree.checkToFrom_close_eq box11439_10_gram57_run (by decide +kernel)

def box11439_10_gram55 : Tree 12 := .split 0 0x0 3 5 (-48713801166544) box11439_10_gram56 box11439_10_gram57
private theorem box11439_10_gram55_checked : box11439_10_gram55.checkToFrom row11439Orientation.signs (fun _ => false) box11439_10_gram53_right = true :=
  Tree.checkToFrom_split_eq box11439_10_gram55_run box11439_10_gram55_left_eq box11439_10_gram55_right_eq box11439_10_gram56_checked box11439_10_gram57_checked

def box11439_10_gram53 : Tree 12 := .split 0 0x0 3 10 (-184920933208459) box11439_10_gram54 box11439_10_gram55
private theorem box11439_10_gram53_checked : box11439_10_gram53.checkToFrom row11439Orientation.signs (fun _ => false) box11439_10_gram52_left = true :=
  Tree.checkToFrom_split_eq box11439_10_gram53_run box11439_10_gram53_left_eq box11439_10_gram53_right_eq box11439_10_gram54_checked box11439_10_gram55_checked

private def box11439_10_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_10_gram52_right.bind (run row11439Orientation.signs 1 0x7150))).map Grid.toRows)
private def box11439_10_gram58_run0 : Option (Grid 12) := box11439_10_gram58_run0Rows.map Grid.ofRows
private theorem box11439_10_gram58_run0_eq : (box11439_10_gram52_right.bind (run row11439Orientation.signs 1 0x7150)) = box11439_10_gram58_run0 := by decide +kernel

private theorem box11439_10_gram58_run : box11439_10_gram52_right.bind (run row11439Orientation.signs 1 0x7150) = box11439_10_gram58_run0 :=
  box11439_10_gram58_run0_eq

def box11439_10_gram58 : Tree 12 := .close 1 0x7150
private theorem box11439_10_gram58_checked : box11439_10_gram58.checkToFrom row11439Orientation.signs (fun _ => false) box11439_10_gram52_right = true :=
  Tree.checkToFrom_close_eq box11439_10_gram58_run (by decide +kernel)

def box11439_10_gram52 : Tree 12 := .split 3 0x708387a3a753 0 5 (148460458350314) box11439_10_gram53 box11439_10_gram58
private theorem box11439_10_gram52_checked : box11439_10_gram52.checkToFrom row11439Orientation.signs (fun _ => false) box11439_10_gram51_left = true :=
  Tree.checkToFrom_split_eq box11439_10_gram52_run box11439_10_gram52_left_eq box11439_10_gram52_right_eq box11439_10_gram53_checked box11439_10_gram58_checked

private theorem box11439_10_gram59_run : box11439_10_gram51_right.bind (run row11439Orientation.signs 0 0x0) = box11439_10_gram51_right :=
  run_from_zero row11439Orientation.signs 0 box11439_10_gram51_right

private def box11439_10_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_10_gram51_right 0 0 0 5 (158082319052708) false).map Grid.toRows)
private def box11439_10_gram59_left : Option (Grid 12) := box11439_10_gram59_leftRows.map Grid.ofRows
private theorem box11439_10_gram59_left_eq : splitChild? row11439Orientation.signs box11439_10_gram51_right 0 0 0 5 (158082319052708) false = box11439_10_gram59_left := by decide +kernel

private def box11439_10_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_10_gram51_right 0 0 0 5 (158082319052708) true).map Grid.toRows)
private def box11439_10_gram59_right : Option (Grid 12) := box11439_10_gram59_rightRows.map Grid.ofRows
private theorem box11439_10_gram59_right_eq : splitChild? row11439Orientation.signs box11439_10_gram51_right 0 0 0 5 (158082319052708) true = box11439_10_gram59_right := by decide +kernel

private theorem box11439_10_gram60_run : box11439_10_gram59_left.bind (run row11439Orientation.signs 0 0x0) = box11439_10_gram59_left :=
  run_from_zero row11439Orientation.signs 0 box11439_10_gram59_left

private def box11439_10_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_10_gram59_left 0 0 3 5 (-47336463770566) false).map Grid.toRows)
private def box11439_10_gram60_left : Option (Grid 12) := box11439_10_gram60_leftRows.map Grid.ofRows
private theorem box11439_10_gram60_left_eq : splitChild? row11439Orientation.signs box11439_10_gram59_left 0 0 3 5 (-47336463770566) false = box11439_10_gram60_left := by decide +kernel

private def box11439_10_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_10_gram59_left 0 0 3 5 (-47336463770566) true).map Grid.toRows)
private def box11439_10_gram60_right : Option (Grid 12) := box11439_10_gram60_rightRows.map Grid.ofRows
private theorem box11439_10_gram60_right_eq : splitChild? row11439Orientation.signs box11439_10_gram59_left 0 0 3 5 (-47336463770566) true = box11439_10_gram60_right := by decide +kernel

private def box11439_10_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_10_gram60_left.bind (run row11439Orientation.signs 32 0xa052a253324040a14250a043a0528250a1838073a2438271823140318170425032408230213043104031425032404310403142504310708387534031431085a3425370534053403143508530))).map Grid.toRows)
private def box11439_10_gram61_run0 : Option (Grid 12) := box11439_10_gram61_run0Rows.map Grid.ofRows
private theorem box11439_10_gram61_run0_eq : (box11439_10_gram60_left.bind (run row11439Orientation.signs 32 0xa052a253324040a14250a043a0528250a1838073a2438271823140318170425032408230213043104031425032404310403142504310708387534031431085a3425370534053403143508530)) = box11439_10_gram61_run0 := by decide +kernel

private def box11439_10_gram61_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_10_gram61_run0.bind (run row11439Orientation.signs 6 0xa052a253324040a14250a043))).map Grid.toRows)
private def box11439_10_gram61_run32 : Option (Grid 12) := box11439_10_gram61_run32Rows.map Grid.ofRows
private theorem box11439_10_gram61_run32_eq : (box11439_10_gram61_run0.bind (run row11439Orientation.signs 6 0xa052a253324040a14250a043)) = box11439_10_gram61_run32 := by decide +kernel

private theorem box11439_10_gram61_run : box11439_10_gram60_left.bind (run row11439Orientation.signs 38 0xa052a253324040a14250a043a0528250a1838073a2438271823140318170425032408230213043104031425032404310403142504310708387534031431085a3425370534053403143508530) = box11439_10_gram61_run32 :=
  run_from_eq row11439Orientation.signs 32 6 0xa052a253324040a14250a043a0528250a1838073a2438271823140318170425032408230213043104031425032404310403142504310708387534031431085a3425370534053403143508530 box11439_10_gram61_run0_eq (box11439_10_gram61_run32_eq)

private def box11439_10_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_10_gram61_run32 0 0 3 10 (-139059443395828) false).map Grid.toRows)
private def box11439_10_gram61_left : Option (Grid 12) := box11439_10_gram61_leftRows.map Grid.ofRows
private theorem box11439_10_gram61_left_eq : splitChild? row11439Orientation.signs box11439_10_gram61_run32 0 0 3 10 (-139059443395828) false = box11439_10_gram61_left := by decide +kernel

private def box11439_10_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_10_gram61_run32 0 0 3 10 (-139059443395828) true).map Grid.toRows)
private def box11439_10_gram61_right : Option (Grid 12) := box11439_10_gram61_rightRows.map Grid.ofRows
private theorem box11439_10_gram61_right_eq : splitChild? row11439Orientation.signs box11439_10_gram61_run32 0 0 3 10 (-139059443395828) true = box11439_10_gram61_right := by decide +kernel

private def box11439_10_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_10_gram61_left.bind (run row11439Orientation.signs 8 0x8530852082a550828052852082a585a3))).map Grid.toRows)
private def box11439_10_gram62_run0 : Option (Grid 12) := box11439_10_gram62_run0Rows.map Grid.ofRows
private theorem box11439_10_gram62_run0_eq : (box11439_10_gram61_left.bind (run row11439Orientation.signs 8 0x8530852082a550828052852082a585a3)) = box11439_10_gram62_run0 := by decide +kernel

private theorem box11439_10_gram62_run : box11439_10_gram61_left.bind (run row11439Orientation.signs 8 0x8530852082a550828052852082a585a3) = box11439_10_gram62_run0 :=
  box11439_10_gram62_run0_eq

def box11439_10_gram62 : Tree 12 := .close 8 0x8530852082a550828052852082a585a3
private theorem box11439_10_gram62_checked : box11439_10_gram62.checkToFrom row11439Orientation.signs (fun _ => false) box11439_10_gram61_left = true :=
  Tree.checkToFrom_close_eq box11439_10_gram62_run (by decide +kernel)

private def box11439_10_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_10_gram61_right.bind (run row11439Orientation.signs 4 0x432032a540a1a130))).map Grid.toRows)
private def box11439_10_gram63_run0 : Option (Grid 12) := box11439_10_gram63_run0Rows.map Grid.ofRows
private theorem box11439_10_gram63_run0_eq : (box11439_10_gram61_right.bind (run row11439Orientation.signs 4 0x432032a540a1a130)) = box11439_10_gram63_run0 := by decide +kernel

private theorem box11439_10_gram63_run : box11439_10_gram61_right.bind (run row11439Orientation.signs 4 0x432032a540a1a130) = box11439_10_gram63_run0 :=
  box11439_10_gram63_run0_eq

def box11439_10_gram63 : Tree 12 := .close 4 0x432032a540a1a130
private theorem box11439_10_gram63_checked : box11439_10_gram63.checkToFrom row11439Orientation.signs (fun _ => false) box11439_10_gram61_right = true :=
  Tree.checkToFrom_close_eq box11439_10_gram63_run (by decide +kernel)

def box11439_10_gram61 : Tree 12 := .split 38 0xa052a253324040a14250a043a0528250a1838073a2438271823140318170425032408230213043104031425032404310403142504310708387534031431085a3425370534053403143508530 3 10 (-139059443395828) box11439_10_gram62 box11439_10_gram63
private theorem box11439_10_gram61_checked : box11439_10_gram61.checkToFrom row11439Orientation.signs (fun _ => false) box11439_10_gram60_left = true :=
  Tree.checkToFrom_split_eq box11439_10_gram61_run box11439_10_gram61_left_eq box11439_10_gram61_right_eq box11439_10_gram62_checked box11439_10_gram63_checked

private def box11439_10_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_10_gram60_right.bind (run row11439Orientation.signs 14 0x40314350425040314350403143503270a27676a5a753705340314350))).map Grid.toRows)
private def box11439_10_gram64_run0 : Option (Grid 12) := box11439_10_gram64_run0Rows.map Grid.ofRows
private theorem box11439_10_gram64_run0_eq : (box11439_10_gram60_right.bind (run row11439Orientation.signs 14 0x40314350425040314350403143503270a27676a5a753705340314350)) = box11439_10_gram64_run0 := by decide +kernel

private theorem box11439_10_gram64_run : box11439_10_gram60_right.bind (run row11439Orientation.signs 14 0x40314350425040314350403143503270a27676a5a753705340314350) = box11439_10_gram64_run0 :=
  box11439_10_gram64_run0_eq

private def box11439_10_gram64_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_10_gram64_run0 0 0 3 10 (-139059443395828) false).map Grid.toRows)
private def box11439_10_gram64_left : Option (Grid 12) := box11439_10_gram64_leftRows.map Grid.ofRows
private theorem box11439_10_gram64_left_eq : splitChild? row11439Orientation.signs box11439_10_gram64_run0 0 0 3 10 (-139059443395828) false = box11439_10_gram64_left := by decide +kernel

private def box11439_10_gram64_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_10_gram64_run0 0 0 3 10 (-139059443395828) true).map Grid.toRows)
private def box11439_10_gram64_right : Option (Grid 12) := box11439_10_gram64_rightRows.map Grid.ofRows
private theorem box11439_10_gram64_right_eq : splitChild? row11439Orientation.signs box11439_10_gram64_run0 0 0 3 10 (-139059443395828) true = box11439_10_gram64_right := by decide +kernel

private def box11439_10_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_10_gram64_left.bind (run row11439Orientation.signs 32 0x605265a060a8a08350828052605265a0867060a882a6a0837083865365a28052605276a163a187a065a06170825076ba82ba60a861a782a6ba76b276a276a17672a5b853865365a261726072a05276a16170612076ba60a886a761a7ba76a27663a572a5b3752175a1835183a0837083807365a26072a0528170217076bab5a7ba76a27676a587a385a3a753))).map Grid.toRows)
private def box11439_10_gram65_run0 : Option (Grid 12) := box11439_10_gram65_run0Rows.map Grid.ofRows
private theorem box11439_10_gram65_run0_eq : (box11439_10_gram64_left.bind (run row11439Orientation.signs 32 0x605265a060a8a08350828052605265a0867060a882a6a0837083865365a28052605276a163a187a065a06170825076ba82ba60a861a782a6ba76b276a276a17672a5b853865365a261726072a05276a16170612076ba60a886a761a7ba76a27663a572a5b3752175a1835183a0837083807365a26072a0528170217076bab5a7ba76a27676a587a385a3a753)) = box11439_10_gram65_run0 := by decide +kernel

private def box11439_10_gram65_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_10_gram65_run0.bind (run row11439Orientation.signs 32 0x605265a060a8a08350828052605265a0867060a882a6a0837083865365a28052605276a163a187a065a06170825076ba82ba60a861a782a6ba76b276a276a17672a5b853865365a261726072))).map Grid.toRows)
private def box11439_10_gram65_run32 : Option (Grid 12) := box11439_10_gram65_run32Rows.map Grid.ofRows
private theorem box11439_10_gram65_run32_eq : (box11439_10_gram65_run0.bind (run row11439Orientation.signs 32 0x605265a060a8a08350828052605265a0867060a882a6a0837083865365a28052605276a163a187a065a06170825076ba82ba60a861a782a6ba76b276a276a17672a5b853865365a261726072)) = box11439_10_gram65_run32 := by decide +kernel

private def box11439_10_gram65_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_10_gram65_run32.bind (run row11439Orientation.signs 6 0x605265a060a8a08350828052))).map Grid.toRows)
private def box11439_10_gram65_run64 : Option (Grid 12) := box11439_10_gram65_run64Rows.map Grid.ofRows
private theorem box11439_10_gram65_run64_eq : (box11439_10_gram65_run32.bind (run row11439Orientation.signs 6 0x605265a060a8a08350828052)) = box11439_10_gram65_run64 := by decide +kernel

private theorem box11439_10_gram65_run : box11439_10_gram64_left.bind (run row11439Orientation.signs 70 0x605265a060a8a08350828052605265a0867060a882a6a0837083865365a28052605276a163a187a065a06170825076ba82ba60a861a782a6ba76b276a276a17672a5b853865365a261726072a05276a16170612076ba60a886a761a7ba76a27663a572a5b3752175a1835183a0837083807365a26072a0528170217076bab5a7ba76a27676a587a385a3a753) = box11439_10_gram65_run64 :=
  run_from_eq row11439Orientation.signs 32 38 0x605265a060a8a08350828052605265a0867060a882a6a0837083865365a28052605276a163a187a065a06170825076ba82ba60a861a782a6ba76b276a276a17672a5b853865365a261726072a05276a16170612076ba60a886a761a7ba76a27663a572a5b3752175a1835183a0837083807365a26072a0528170217076bab5a7ba76a27676a587a385a3a753 box11439_10_gram65_run0_eq (run_from_eq row11439Orientation.signs 32 6 0x605265a060a8a08350828052605265a0867060a882a6a0837083865365a28052605276a163a187a065a06170825076ba82ba60a861a782a6ba76b276a276a17672a5b853865365a261726072 box11439_10_gram65_run32_eq (box11439_10_gram65_run64_eq))

def box11439_10_gram65 : Tree 12 := .close 70 0x605265a060a8a08350828052605265a0867060a882a6a0837083865365a28052605276a163a187a065a06170825076ba82ba60a861a782a6ba76b276a276a17672a5b853865365a261726072a05276a16170612076ba60a886a761a7ba76a27663a572a5b3752175a1835183a0837083807365a26072a0528170217076bab5a7ba76a27676a587a385a3a753
private theorem box11439_10_gram65_checked : box11439_10_gram65.checkToFrom row11439Orientation.signs (fun _ => false) box11439_10_gram64_left = true :=
  Tree.checkToFrom_close_eq box11439_10_gram65_run (by decide +kernel)

private def box11439_10_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_10_gram64_right.bind (run row11439Orientation.signs 22 0x10a3a183a153a352a152a052513250323241213043105183a25342533241402181702130432032a587a385a3))).map Grid.toRows)
private def box11439_10_gram66_run0 : Option (Grid 12) := box11439_10_gram66_run0Rows.map Grid.ofRows
private theorem box11439_10_gram66_run0_eq : (box11439_10_gram64_right.bind (run row11439Orientation.signs 22 0x10a3a183a153a352a152a052513250323241213043105183a25342533241402181702130432032a587a385a3)) = box11439_10_gram66_run0 := by decide +kernel

private theorem box11439_10_gram66_run : box11439_10_gram64_right.bind (run row11439Orientation.signs 22 0x10a3a183a153a352a152a052513250323241213043105183a25342533241402181702130432032a587a385a3) = box11439_10_gram66_run0 :=
  box11439_10_gram66_run0_eq

def box11439_10_gram66 : Tree 12 := .close 22 0x10a3a183a153a352a152a052513250323241213043105183a25342533241402181702130432032a587a385a3
private theorem box11439_10_gram66_checked : box11439_10_gram66.checkToFrom row11439Orientation.signs (fun _ => false) box11439_10_gram64_right = true :=
  Tree.checkToFrom_close_eq box11439_10_gram66_run (by decide +kernel)

def box11439_10_gram64 : Tree 12 := .split 14 0x40314350425040314350403143503270a27676a5a753705340314350 3 10 (-139059443395828) box11439_10_gram65 box11439_10_gram66
private theorem box11439_10_gram64_checked : box11439_10_gram64.checkToFrom row11439Orientation.signs (fun _ => false) box11439_10_gram60_right = true :=
  Tree.checkToFrom_split_eq box11439_10_gram64_run box11439_10_gram64_left_eq box11439_10_gram64_right_eq box11439_10_gram65_checked box11439_10_gram66_checked

def box11439_10_gram60 : Tree 12 := .split 0 0x0 3 5 (-47336463770566) box11439_10_gram61 box11439_10_gram64
private theorem box11439_10_gram60_checked : box11439_10_gram60.checkToFrom row11439Orientation.signs (fun _ => false) box11439_10_gram59_left = true :=
  Tree.checkToFrom_split_eq box11439_10_gram60_run box11439_10_gram60_left_eq box11439_10_gram60_right_eq box11439_10_gram61_checked box11439_10_gram64_checked

private def box11439_10_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_10_gram59_right.bind (run row11439Orientation.signs 2 0x53a88530))).map Grid.toRows)
private def box11439_10_gram67_run0 : Option (Grid 12) := box11439_10_gram67_run0Rows.map Grid.ofRows
private theorem box11439_10_gram67_run0_eq : (box11439_10_gram59_right.bind (run row11439Orientation.signs 2 0x53a88530)) = box11439_10_gram67_run0 := by decide +kernel

private theorem box11439_10_gram67_run : box11439_10_gram59_right.bind (run row11439Orientation.signs 2 0x53a88530) = box11439_10_gram67_run0 :=
  box11439_10_gram67_run0_eq

def box11439_10_gram67 : Tree 12 := .close 2 0x53a88530
private theorem box11439_10_gram67_checked : box11439_10_gram67.checkToFrom row11439Orientation.signs (fun _ => false) box11439_10_gram59_right = true :=
  Tree.checkToFrom_close_eq box11439_10_gram67_run (by decide +kernel)

def box11439_10_gram59 : Tree 12 := .split 0 0x0 0 5 (158082319052708) box11439_10_gram60 box11439_10_gram67
private theorem box11439_10_gram59_checked : box11439_10_gram59.checkToFrom row11439Orientation.signs (fun _ => false) box11439_10_gram51_right = true :=
  Tree.checkToFrom_split_eq box11439_10_gram59_run box11439_10_gram59_left_eq box11439_10_gram59_right_eq box11439_10_gram60_checked box11439_10_gram67_checked

def box11439_10_gram51 : Tree 12 := .split 0 0x0 3 10 (-161990188302143) box11439_10_gram52 box11439_10_gram59
private theorem box11439_10_gram51_checked : box11439_10_gram51.checkToFrom row11439Orientation.signs (fun _ => false) box11439_10_gram49_right = true :=
  Tree.checkToFrom_split_eq box11439_10_gram51_run box11439_10_gram51_left_eq box11439_10_gram51_right_eq box11439_10_gram52_checked box11439_10_gram59_checked

def box11439_10_gram49 : Tree 12 := .split 0 0x0 3 5 (-70267208676881) box11439_10_gram50 box11439_10_gram51
theorem box11439_10_gram49_checked : box11439_10_gram49.checkToFrom row11439Orientation.signs (fun _ => false) box11439_10_gram3_right = true :=
  Tree.checkToFrom_split_eq box11439_10_gram49_run box11439_10_gram49_left_eq box11439_10_gram49_right_eq box11439_10_gram50_checked box11439_10_gram51_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
