module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box19.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box19.Bounds

/-! # Gram checks for row 30328 on coherence interval 19

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_19_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram9_right.bind (run row30328Orientation.signs 3 0x65a7a1b5ba75))).map Grid.toRows)
private def box30328_19_gram51_run0 : Option (Grid 12) := box30328_19_gram51_run0Rows.map Grid.ofRows
private theorem box30328_19_gram51_run0_eq : (box30328_19_gram9_right.bind (run row30328Orientation.signs 3 0x65a7a1b5ba75)) = box30328_19_gram51_run0 := by decide +kernel

private theorem box30328_19_gram51_run : box30328_19_gram9_right.bind (run row30328Orientation.signs 3 0x65a7a1b5ba75) = box30328_19_gram51_run0 :=
  box30328_19_gram51_run0_eq

private def box30328_19_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram51_run0 0 0 0 5 (92719166090920) false).map Grid.toRows)
private def box30328_19_gram51_left : Option (Grid 12) := box30328_19_gram51_leftRows.map Grid.ofRows
private theorem box30328_19_gram51_left_eq : splitChild? row30328Orientation.signs box30328_19_gram51_run0 0 0 0 5 (92719166090920) false = box30328_19_gram51_left := by decide +kernel

private def box30328_19_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram51_run0 0 0 0 5 (92719166090920) true).map Grid.toRows)
private def box30328_19_gram51_right : Option (Grid 12) := box30328_19_gram51_rightRows.map Grid.ofRows
private theorem box30328_19_gram51_right_eq : splitChild? row30328Orientation.signs box30328_19_gram51_run0 0 0 0 5 (92719166090920) true = box30328_19_gram51_right := by decide +kernel

private def box30328_19_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram51_left.bind (run row30328Orientation.signs 3 0xa052b0512150))).map Grid.toRows)
private def box30328_19_gram52_run0 : Option (Grid 12) := box30328_19_gram52_run0Rows.map Grid.ofRows
private theorem box30328_19_gram52_run0_eq : (box30328_19_gram51_left.bind (run row30328Orientation.signs 3 0xa052b0512150)) = box30328_19_gram52_run0 := by decide +kernel

private theorem box30328_19_gram52_run : box30328_19_gram51_left.bind (run row30328Orientation.signs 3 0xa052b0512150) = box30328_19_gram52_run0 :=
  box30328_19_gram52_run0_eq

private def box30328_19_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram52_run0 0 0 0 7 (92719166090920) false).map Grid.toRows)
private def box30328_19_gram52_left : Option (Grid 12) := box30328_19_gram52_leftRows.map Grid.ofRows
private theorem box30328_19_gram52_left_eq : splitChild? row30328Orientation.signs box30328_19_gram52_run0 0 0 0 7 (92719166090920) false = box30328_19_gram52_left := by decide +kernel

private def box30328_19_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram52_run0 0 0 0 7 (92719166090920) true).map Grid.toRows)
private def box30328_19_gram52_right : Option (Grid 12) := box30328_19_gram52_rightRows.map Grid.ofRows
private theorem box30328_19_gram52_right_eq : splitChild? row30328Orientation.signs box30328_19_gram52_run0 0 0 0 7 (92719166090920) true = box30328_19_gram52_right := by decide +kernel

private def box30328_19_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram52_left.bind (run row30328Orientation.signs 11 0xa270725050b7b0a772b5a0b5b052b210b0a7a0727250))).map Grid.toRows)
private def box30328_19_gram53_run0 : Option (Grid 12) := box30328_19_gram53_run0Rows.map Grid.ofRows
private theorem box30328_19_gram53_run0_eq : (box30328_19_gram52_left.bind (run row30328Orientation.signs 11 0xa270725050b7b0a772b5a0b5b052b210b0a7a0727250)) = box30328_19_gram53_run0 := by decide +kernel

private theorem box30328_19_gram53_run : box30328_19_gram52_left.bind (run row30328Orientation.signs 11 0xa270725050b7b0a772b5a0b5b052b210b0a7a0727250) = box30328_19_gram53_run0 :=
  box30328_19_gram53_run0_eq

def box30328_19_gram53 : Tree 12 := .close 11 0xa270725050b7b0a772b5a0b5b052b210b0a7a0727250
private theorem box30328_19_gram53_checked : box30328_19_gram53.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram52_left = true :=
  Tree.checkToFrom_close_eq box30328_19_gram53_run (by decide +kernel)

private def box30328_19_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram52_right.bind (run row30328Orientation.signs 26 0xa1b771a5607272a07120a1b771a5a07272a07120a1b771a5a07272a07120a07272a0a07272a0a07272a0a07272a0a07272507230))).map Grid.toRows)
private def box30328_19_gram54_run0 : Option (Grid 12) := box30328_19_gram54_run0Rows.map Grid.ofRows
private theorem box30328_19_gram54_run0_eq : (box30328_19_gram52_right.bind (run row30328Orientation.signs 26 0xa1b771a5607272a07120a1b771a5a07272a07120a1b771a5a07272a07120a07272a0a07272a0a07272a0a07272a0a07272507230)) = box30328_19_gram54_run0 := by decide +kernel

private theorem box30328_19_gram54_run : box30328_19_gram52_right.bind (run row30328Orientation.signs 26 0xa1b771a5607272a07120a1b771a5a07272a07120a1b771a5a07272a07120a07272a0a07272a0a07272a0a07272a0a07272507230) = box30328_19_gram54_run0 :=
  box30328_19_gram54_run0_eq

private def box30328_19_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram54_run0 0 0 5 7 (-143714477694947) false).map Grid.toRows)
private def box30328_19_gram54_left : Option (Grid 12) := box30328_19_gram54_leftRows.map Grid.ofRows
private theorem box30328_19_gram54_left_eq : splitChild? row30328Orientation.signs box30328_19_gram54_run0 0 0 5 7 (-143714477694947) false = box30328_19_gram54_left := by decide +kernel

private def box30328_19_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram54_run0 0 0 5 7 (-143714477694947) true).map Grid.toRows)
private def box30328_19_gram54_right : Option (Grid 12) := box30328_19_gram54_rightRows.map Grid.ofRows
private theorem box30328_19_gram54_right_eq : splitChild? row30328Orientation.signs box30328_19_gram54_run0 0 0 5 7 (-143714477694947) true = box30328_19_gram54_right := by decide +kernel

private def box30328_19_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram54_left.bind (run row30328Orientation.signs 15 0xb0a5b075a072b07171207210b0a771a5a05172a0a1b771a5ba75a0727120))).map Grid.toRows)
private def box30328_19_gram55_run0 : Option (Grid 12) := box30328_19_gram55_run0Rows.map Grid.ofRows
private theorem box30328_19_gram55_run0_eq : (box30328_19_gram54_left.bind (run row30328Orientation.signs 15 0xb0a5b075a072b07171207210b0a771a5a05172a0a1b771a5ba75a0727120)) = box30328_19_gram55_run0 := by decide +kernel

private theorem box30328_19_gram55_run : box30328_19_gram54_left.bind (run row30328Orientation.signs 15 0xb0a5b075a072b07171207210b0a771a5a05172a0a1b771a5ba75a0727120) = box30328_19_gram55_run0 :=
  box30328_19_gram55_run0_eq

def box30328_19_gram55 : Tree 12 := .close 15 0xb0a5b075a072b07171207210b0a771a5a05172a0a1b771a5ba75a0727120
private theorem box30328_19_gram55_checked : box30328_19_gram55.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram54_left = true :=
  Tree.checkToFrom_close_eq box30328_19_gram55_run (by decide +kernel)

private def box30328_19_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram54_right.bind (run row30328Orientation.signs 3 0x607560526570))).map Grid.toRows)
private def box30328_19_gram56_run0 : Option (Grid 12) := box30328_19_gram56_run0Rows.map Grid.ofRows
private theorem box30328_19_gram56_run0_eq : (box30328_19_gram54_right.bind (run row30328Orientation.signs 3 0x607560526570)) = box30328_19_gram56_run0 := by decide +kernel

private theorem box30328_19_gram56_run : box30328_19_gram54_right.bind (run row30328Orientation.signs 3 0x607560526570) = box30328_19_gram56_run0 :=
  box30328_19_gram56_run0_eq

def box30328_19_gram56 : Tree 12 := .close 3 0x607560526570
private theorem box30328_19_gram56_checked : box30328_19_gram56.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram54_right = true :=
  Tree.checkToFrom_close_eq box30328_19_gram56_run (by decide +kernel)

def box30328_19_gram54 : Tree 12 := .split 26 0xa1b771a5607272a07120a1b771a5a07272a07120a1b771a5a07272a07120a07272a0a07272a0a07272a0a07272a0a07272507230 5 7 (-143714477694947) box30328_19_gram55 box30328_19_gram56
private theorem box30328_19_gram54_checked : box30328_19_gram54.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram52_right = true :=
  Tree.checkToFrom_split_eq box30328_19_gram54_run box30328_19_gram54_left_eq box30328_19_gram54_right_eq box30328_19_gram55_checked box30328_19_gram56_checked

def box30328_19_gram52 : Tree 12 := .split 3 0xa052b0512150 0 7 (92719166090920) box30328_19_gram53 box30328_19_gram54
private theorem box30328_19_gram52_checked : box30328_19_gram52.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram51_left = true :=
  Tree.checkToFrom_split_eq box30328_19_gram52_run box30328_19_gram52_left_eq box30328_19_gram52_right_eq box30328_19_gram53_checked box30328_19_gram54_checked

private def box30328_19_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram51_right.bind (run row30328Orientation.signs 1 0x2150))).map Grid.toRows)
private def box30328_19_gram57_run0 : Option (Grid 12) := box30328_19_gram57_run0Rows.map Grid.ofRows
private theorem box30328_19_gram57_run0_eq : (box30328_19_gram51_right.bind (run row30328Orientation.signs 1 0x2150)) = box30328_19_gram57_run0 := by decide +kernel

private theorem box30328_19_gram57_run : box30328_19_gram51_right.bind (run row30328Orientation.signs 1 0x2150) = box30328_19_gram57_run0 :=
  box30328_19_gram57_run0_eq

private def box30328_19_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram57_run0 0 0 0 7 (92719166090920) false).map Grid.toRows)
private def box30328_19_gram57_left : Option (Grid 12) := box30328_19_gram57_leftRows.map Grid.ofRows
private theorem box30328_19_gram57_left_eq : splitChild? row30328Orientation.signs box30328_19_gram57_run0 0 0 0 7 (92719166090920) false = box30328_19_gram57_left := by decide +kernel

private def box30328_19_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram57_run0 0 0 0 7 (92719166090920) true).map Grid.toRows)
private def box30328_19_gram57_right : Option (Grid 12) := box30328_19_gram57_rightRows.map Grid.ofRows
private theorem box30328_19_gram57_right_eq : splitChild? row30328Orientation.signs box30328_19_gram57_run0 0 0 0 7 (92719166090920) true = box30328_19_gram57_right := by decide +kernel

private def box30328_19_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram57_left.bind (run row30328Orientation.signs 1 0x7120))).map Grid.toRows)
private def box30328_19_gram58_run0 : Option (Grid 12) := box30328_19_gram58_run0Rows.map Grid.ofRows
private theorem box30328_19_gram58_run0_eq : (box30328_19_gram57_left.bind (run row30328Orientation.signs 1 0x7120)) = box30328_19_gram58_run0 := by decide +kernel

private theorem box30328_19_gram58_run : box30328_19_gram57_left.bind (run row30328Orientation.signs 1 0x7120) = box30328_19_gram58_run0 :=
  box30328_19_gram58_run0_eq

private def box30328_19_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram58_run0 0 0 5 7 (-143714477694947) false).map Grid.toRows)
private def box30328_19_gram58_left : Option (Grid 12) := box30328_19_gram58_leftRows.map Grid.ofRows
private theorem box30328_19_gram58_left_eq : splitChild? row30328Orientation.signs box30328_19_gram58_run0 0 0 5 7 (-143714477694947) false = box30328_19_gram58_left := by decide +kernel

private def box30328_19_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram58_run0 0 0 5 7 (-143714477694947) true).map Grid.toRows)
private def box30328_19_gram58_right : Option (Grid 12) := box30328_19_gram58_rightRows.map Grid.ofRows
private theorem box30328_19_gram58_right_eq : splitChild? row30328Orientation.signs box30328_19_gram58_run0 0 0 5 7 (-143714477694947) true = box30328_19_gram58_right := by decide +kernel

private def box30328_19_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram58_left.bind (run row30328Orientation.signs 11 0xa075a0727251a0517150712072b5a1b5b2a571a5ba75))).map Grid.toRows)
private def box30328_19_gram59_run0 : Option (Grid 12) := box30328_19_gram59_run0Rows.map Grid.ofRows
private theorem box30328_19_gram59_run0_eq : (box30328_19_gram58_left.bind (run row30328Orientation.signs 11 0xa075a0727251a0517150712072b5a1b5b2a571a5ba75)) = box30328_19_gram59_run0 := by decide +kernel

private theorem box30328_19_gram59_run : box30328_19_gram58_left.bind (run row30328Orientation.signs 11 0xa075a0727251a0517150712072b5a1b5b2a571a5ba75) = box30328_19_gram59_run0 :=
  box30328_19_gram59_run0_eq

def box30328_19_gram59 : Tree 12 := .close 11 0xa075a0727251a0517150712072b5a1b5b2a571a5ba75
private theorem box30328_19_gram59_checked : box30328_19_gram59.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram58_left = true :=
  Tree.checkToFrom_close_eq box30328_19_gram59_run (by decide +kernel)

private def box30328_19_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram58_right.bind (run row30328Orientation.signs 11 0xa075a0727251a05171507120a1b772b5b2a571a5ba75))).map Grid.toRows)
private def box30328_19_gram60_run0 : Option (Grid 12) := box30328_19_gram60_run0Rows.map Grid.ofRows
private theorem box30328_19_gram60_run0_eq : (box30328_19_gram58_right.bind (run row30328Orientation.signs 11 0xa075a0727251a05171507120a1b772b5b2a571a5ba75)) = box30328_19_gram60_run0 := by decide +kernel

private theorem box30328_19_gram60_run : box30328_19_gram58_right.bind (run row30328Orientation.signs 11 0xa075a0727251a05171507120a1b772b5b2a571a5ba75) = box30328_19_gram60_run0 :=
  box30328_19_gram60_run0_eq

def box30328_19_gram60 : Tree 12 := .close 11 0xa075a0727251a05171507120a1b772b5b2a571a5ba75
private theorem box30328_19_gram60_checked : box30328_19_gram60.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram58_right = true :=
  Tree.checkToFrom_close_eq box30328_19_gram60_run (by decide +kernel)

def box30328_19_gram58 : Tree 12 := .split 1 0x7120 5 7 (-143714477694947) box30328_19_gram59 box30328_19_gram60
private theorem box30328_19_gram58_checked : box30328_19_gram58.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram57_left = true :=
  Tree.checkToFrom_split_eq box30328_19_gram58_run box30328_19_gram58_left_eq box30328_19_gram58_right_eq box30328_19_gram59_checked box30328_19_gram60_checked

private def box30328_19_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram57_right.bind (run row30328Orientation.signs 18 0xa051a1b771a5712072a0a051a1b771a5a1b771a5a1b771a5a1b771a57120a07272507230))).map Grid.toRows)
private def box30328_19_gram61_run0 : Option (Grid 12) := box30328_19_gram61_run0Rows.map Grid.ofRows
private theorem box30328_19_gram61_run0_eq : (box30328_19_gram57_right.bind (run row30328Orientation.signs 18 0xa051a1b771a5712072a0a051a1b771a5a1b771a5a1b771a5a1b771a57120a07272507230)) = box30328_19_gram61_run0 := by decide +kernel

private theorem box30328_19_gram61_run : box30328_19_gram57_right.bind (run row30328Orientation.signs 18 0xa051a1b771a5712072a0a051a1b771a5a1b771a5a1b771a5a1b771a57120a07272507230) = box30328_19_gram61_run0 :=
  box30328_19_gram61_run0_eq

private def box30328_19_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram61_run0 0 0 5 7 (-143714477694947) false).map Grid.toRows)
private def box30328_19_gram61_left : Option (Grid 12) := box30328_19_gram61_leftRows.map Grid.ofRows
private theorem box30328_19_gram61_left_eq : splitChild? row30328Orientation.signs box30328_19_gram61_run0 0 0 5 7 (-143714477694947) false = box30328_19_gram61_left := by decide +kernel

private def box30328_19_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram61_run0 0 0 5 7 (-143714477694947) true).map Grid.toRows)
private def box30328_19_gram61_right : Option (Grid 12) := box30328_19_gram61_rightRows.map Grid.ofRows
private theorem box30328_19_gram61_right_eq : splitChild? row30328Orientation.signs box30328_19_gram61_run0 0 0 5 7 (-143714477694947) true = box30328_19_gram61_right := by decide +kernel

private def box30328_19_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram61_left.bind (run row30328Orientation.signs 22 0xa075a07250717120721072b571a5b275a051a120a0b7b2a772b5b052b2107210b0a771a5a051a1b7ba757250))).map Grid.toRows)
private def box30328_19_gram62_run0 : Option (Grid 12) := box30328_19_gram62_run0Rows.map Grid.ofRows
private theorem box30328_19_gram62_run0_eq : (box30328_19_gram61_left.bind (run row30328Orientation.signs 22 0xa075a07250717120721072b571a5b275a051a120a0b7b2a772b5b052b2107210b0a771a5a051a1b7ba757250)) = box30328_19_gram62_run0 := by decide +kernel

private theorem box30328_19_gram62_run : box30328_19_gram61_left.bind (run row30328Orientation.signs 22 0xa075a07250717120721072b571a5b275a051a120a0b7b2a772b5b052b2107210b0a771a5a051a1b7ba757250) = box30328_19_gram62_run0 :=
  box30328_19_gram62_run0_eq

def box30328_19_gram62 : Tree 12 := .close 22 0xa075a07250717120721072b571a5b275a051a120a0b7b2a772b5b052b2107210b0a771a5a051a1b7ba757250
private theorem box30328_19_gram62_checked : box30328_19_gram62.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram61_left = true :=
  Tree.checkToFrom_close_eq box30328_19_gram62_run (by decide +kernel)

private def box30328_19_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram61_right.bind (run row30328Orientation.signs 6 0x70b5b075b052b210b0a7ba75))).map Grid.toRows)
private def box30328_19_gram63_run0 : Option (Grid 12) := box30328_19_gram63_run0Rows.map Grid.ofRows
private theorem box30328_19_gram63_run0_eq : (box30328_19_gram61_right.bind (run row30328Orientation.signs 6 0x70b5b075b052b210b0a7ba75)) = box30328_19_gram63_run0 := by decide +kernel

private theorem box30328_19_gram63_run : box30328_19_gram61_right.bind (run row30328Orientation.signs 6 0x70b5b075b052b210b0a7ba75) = box30328_19_gram63_run0 :=
  box30328_19_gram63_run0_eq

def box30328_19_gram63 : Tree 12 := .close 6 0x70b5b075b052b210b0a7ba75
private theorem box30328_19_gram63_checked : box30328_19_gram63.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram61_right = true :=
  Tree.checkToFrom_close_eq box30328_19_gram63_run (by decide +kernel)

def box30328_19_gram61 : Tree 12 := .split 18 0xa051a1b771a5712072a0a051a1b771a5a1b771a5a1b771a5a1b771a57120a07272507230 5 7 (-143714477694947) box30328_19_gram62 box30328_19_gram63
private theorem box30328_19_gram61_checked : box30328_19_gram61.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram57_right = true :=
  Tree.checkToFrom_split_eq box30328_19_gram61_run box30328_19_gram61_left_eq box30328_19_gram61_right_eq box30328_19_gram62_checked box30328_19_gram63_checked

def box30328_19_gram57 : Tree 12 := .split 1 0x2150 0 7 (92719166090920) box30328_19_gram58 box30328_19_gram61
private theorem box30328_19_gram57_checked : box30328_19_gram57.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram51_right = true :=
  Tree.checkToFrom_split_eq box30328_19_gram57_run box30328_19_gram57_left_eq box30328_19_gram57_right_eq box30328_19_gram58_checked box30328_19_gram61_checked

def box30328_19_gram51 : Tree 12 := .split 3 0x65a7a1b5ba75 0 5 (92719166090920) box30328_19_gram52 box30328_19_gram57
theorem box30328_19_gram51_checked : box30328_19_gram51.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram9_right = true :=
  Tree.checkToFrom_split_eq box30328_19_gram51_run box30328_19_gram51_left_eq box30328_19_gram51_right_eq box30328_19_gram52_checked box30328_19_gram57_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
