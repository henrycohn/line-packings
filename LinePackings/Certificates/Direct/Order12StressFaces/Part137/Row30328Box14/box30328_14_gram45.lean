module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box14.Bounds

/-! # Gram checks for row 30328 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_14_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram17_right.bind (run row30328Orientation.signs 3 0x71a5a1b5ba75))).map Grid.toRows)
private def box30328_14_gram45_run0 : Option (Grid 12) := box30328_14_gram45_run0Rows.map Grid.ofRows
private theorem box30328_14_gram45_run0_eq : (box30328_14_gram17_right.bind (run row30328Orientation.signs 3 0x71a5a1b5ba75)) = box30328_14_gram45_run0 := by decide +kernel

private theorem box30328_14_gram45_run : box30328_14_gram17_right.bind (run row30328Orientation.signs 3 0x71a5a1b5ba75) = box30328_14_gram45_run0 :=
  box30328_14_gram45_run0_eq

private def box30328_14_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_14_gram45_run0 0 0 0 5 (90676120585678) false).map Grid.toRows)
private def box30328_14_gram45_left : Option (Grid 12) := box30328_14_gram45_leftRows.map Grid.ofRows
private theorem box30328_14_gram45_left_eq : splitChild? row30328Orientation.signs box30328_14_gram45_run0 0 0 0 5 (90676120585678) false = box30328_14_gram45_left := by decide +kernel

private def box30328_14_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_14_gram45_run0 0 0 0 5 (90676120585678) true).map Grid.toRows)
private def box30328_14_gram45_right : Option (Grid 12) := box30328_14_gram45_rightRows.map Grid.ofRows
private theorem box30328_14_gram45_right_eq : splitChild? row30328Orientation.signs box30328_14_gram45_run0 0 0 0 5 (90676120585678) true = box30328_14_gram45_right := by decide +kernel

private def box30328_14_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram45_left.bind (run row30328Orientation.signs 4 0xa0b5a052b0512150))).map Grid.toRows)
private def box30328_14_gram46_run0 : Option (Grid 12) := box30328_14_gram46_run0Rows.map Grid.ofRows
private theorem box30328_14_gram46_run0_eq : (box30328_14_gram45_left.bind (run row30328Orientation.signs 4 0xa0b5a052b0512150)) = box30328_14_gram46_run0 := by decide +kernel

private theorem box30328_14_gram46_run : box30328_14_gram45_left.bind (run row30328Orientation.signs 4 0xa0b5a052b0512150) = box30328_14_gram46_run0 :=
  box30328_14_gram46_run0_eq

private def box30328_14_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_14_gram46_run0 0 0 0 7 (90676120585678) false).map Grid.toRows)
private def box30328_14_gram46_left : Option (Grid 12) := box30328_14_gram46_leftRows.map Grid.ofRows
private theorem box30328_14_gram46_left_eq : splitChild? row30328Orientation.signs box30328_14_gram46_run0 0 0 0 7 (90676120585678) false = box30328_14_gram46_left := by decide +kernel

private def box30328_14_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_14_gram46_run0 0 0 0 7 (90676120585678) true).map Grid.toRows)
private def box30328_14_gram46_right : Option (Grid 12) := box30328_14_gram46_rightRows.map Grid.ofRows
private theorem box30328_14_gram46_right_eq : splitChild? row30328Orientation.signs box30328_14_gram46_run0 0 0 0 7 (90676120585678) true = box30328_14_gram46_right := by decide +kernel

private def box30328_14_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram46_left.bind (run row30328Orientation.signs 3 0xb07575b0b0a7))).map Grid.toRows)
private def box30328_14_gram47_run0 : Option (Grid 12) := box30328_14_gram47_run0Rows.map Grid.ofRows
private theorem box30328_14_gram47_run0_eq : (box30328_14_gram46_left.bind (run row30328Orientation.signs 3 0xb07575b0b0a7)) = box30328_14_gram47_run0 := by decide +kernel

private theorem box30328_14_gram47_run : box30328_14_gram46_left.bind (run row30328Orientation.signs 3 0xb07575b0b0a7) = box30328_14_gram47_run0 :=
  box30328_14_gram47_run0_eq

def box30328_14_gram47 : Tree 12 := .close 3 0xb07575b0b0a7
private theorem box30328_14_gram47_checked : box30328_14_gram47.checkToFrom row30328Orientation.signs (fun _ => false) box30328_14_gram46_left = true :=
  Tree.checkToFrom_close_eq box30328_14_gram47_run (by decide +kernel)

private def box30328_14_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram46_right.bind (run row30328Orientation.signs 32 0x725171507120721072b571a5a1b7b2a77120721071a572a0a1b771a5a072a05172a07120a1b771a5a07272a07120a1b771a5a07272a0a1b7a07272a07120a07272507230))).map Grid.toRows)
private def box30328_14_gram48_run0 : Option (Grid 12) := box30328_14_gram48_run0Rows.map Grid.ofRows
private theorem box30328_14_gram48_run0_eq : (box30328_14_gram46_right.bind (run row30328Orientation.signs 32 0x725171507120721072b571a5a1b7b2a77120721071a572a0a1b771a5a072a05172a07120a1b771a5a07272a07120a1b771a5a07272a0a1b7a07272a07120a07272507230)) = box30328_14_gram48_run0 := by decide +kernel

private def box30328_14_gram48_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram48_run0.bind (run row30328Orientation.signs 2 0x72517150))).map Grid.toRows)
private def box30328_14_gram48_run32 : Option (Grid 12) := box30328_14_gram48_run32Rows.map Grid.ofRows
private theorem box30328_14_gram48_run32_eq : (box30328_14_gram48_run0.bind (run row30328Orientation.signs 2 0x72517150)) = box30328_14_gram48_run32 := by decide +kernel

private theorem box30328_14_gram48_run : box30328_14_gram46_right.bind (run row30328Orientation.signs 34 0x725171507120721072b571a5a1b7b2a77120721071a572a0a1b771a5a072a05172a07120a1b771a5a07272a07120a1b771a5a07272a0a1b7a07272a07120a07272507230) = box30328_14_gram48_run32 :=
  run_from_eq row30328Orientation.signs 32 2 0x725171507120721072b571a5a1b7b2a77120721071a572a0a1b771a5a072a05172a07120a1b771a5a07272a07120a1b771a5a07272a0a1b7a07272a07120a07272507230 box30328_14_gram48_run0_eq (box30328_14_gram48_run32_eq)

def box30328_14_gram48 : Tree 12 := .close 34 0x725171507120721072b571a5a1b7b2a77120721071a572a0a1b771a5a072a05172a07120a1b771a5a07272a07120a1b771a5a07272a0a1b7a07272a07120a07272507230
private theorem box30328_14_gram48_checked : box30328_14_gram48.checkToFrom row30328Orientation.signs (fun _ => false) box30328_14_gram46_right = true :=
  Tree.checkToFrom_close_eq box30328_14_gram48_run (by decide +kernel)

def box30328_14_gram46 : Tree 12 := .split 4 0xa0b5a052b0512150 0 7 (90676120585678) box30328_14_gram47 box30328_14_gram48
private theorem box30328_14_gram46_checked : box30328_14_gram46.checkToFrom row30328Orientation.signs (fun _ => false) box30328_14_gram45_left = true :=
  Tree.checkToFrom_split_eq box30328_14_gram46_run box30328_14_gram46_left_eq box30328_14_gram46_right_eq box30328_14_gram47_checked box30328_14_gram48_checked

private def box30328_14_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram45_right.bind (run row30328Orientation.signs 3 0xb052a0512150))).map Grid.toRows)
private def box30328_14_gram49_run0 : Option (Grid 12) := box30328_14_gram49_run0Rows.map Grid.ofRows
private theorem box30328_14_gram49_run0_eq : (box30328_14_gram45_right.bind (run row30328Orientation.signs 3 0xb052a0512150)) = box30328_14_gram49_run0 := by decide +kernel

private theorem box30328_14_gram49_run : box30328_14_gram45_right.bind (run row30328Orientation.signs 3 0xb052a0512150) = box30328_14_gram49_run0 :=
  box30328_14_gram49_run0_eq

private def box30328_14_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_14_gram49_run0 0 0 0 7 (90676120585678) false).map Grid.toRows)
private def box30328_14_gram49_left : Option (Grid 12) := box30328_14_gram49_leftRows.map Grid.ofRows
private theorem box30328_14_gram49_left_eq : splitChild? row30328Orientation.signs box30328_14_gram49_run0 0 0 0 7 (90676120585678) false = box30328_14_gram49_left := by decide +kernel

private def box30328_14_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_14_gram49_run0 0 0 0 7 (90676120585678) true).map Grid.toRows)
private def box30328_14_gram49_right : Option (Grid 12) := box30328_14_gram49_rightRows.map Grid.ofRows
private theorem box30328_14_gram49_right_eq : splitChild? row30328Orientation.signs box30328_14_gram49_run0 0 0 0 7 (90676120585678) true = box30328_14_gram49_right := by decide +kernel

private theorem box30328_14_gram50_run : box30328_14_gram49_left.bind (run row30328Orientation.signs 0 0x0) = box30328_14_gram49_left :=
  run_from_zero row30328Orientation.signs 0 box30328_14_gram49_left

private def box30328_14_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_14_gram49_left 0 0 5 7 (-141073294250229) false).map Grid.toRows)
private def box30328_14_gram50_left : Option (Grid 12) := box30328_14_gram50_leftRows.map Grid.ofRows
private theorem box30328_14_gram50_left_eq : splitChild? row30328Orientation.signs box30328_14_gram49_left 0 0 5 7 (-141073294250229) false = box30328_14_gram50_left := by decide +kernel

private def box30328_14_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_14_gram49_left 0 0 5 7 (-141073294250229) true).map Grid.toRows)
private def box30328_14_gram50_right : Option (Grid 12) := box30328_14_gram50_rightRows.map Grid.ofRows
private theorem box30328_14_gram50_right_eq : splitChild? row30328Orientation.signs box30328_14_gram49_left 0 0 5 7 (-141073294250229) true = box30328_14_gram50_right := by decide +kernel

private def box30328_14_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram50_left.bind (run row30328Orientation.signs 10 0xa075a0727251a0517150712072b5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_14_gram51_run0 : Option (Grid 12) := box30328_14_gram51_run0Rows.map Grid.ofRows
private theorem box30328_14_gram51_run0_eq : (box30328_14_gram50_left.bind (run row30328Orientation.signs 10 0xa075a0727251a0517150712072b5a1b5b2a5ba75)) = box30328_14_gram51_run0 := by decide +kernel

private theorem box30328_14_gram51_run : box30328_14_gram50_left.bind (run row30328Orientation.signs 10 0xa075a0727251a0517150712072b5a1b5b2a5ba75) = box30328_14_gram51_run0 :=
  box30328_14_gram51_run0_eq

def box30328_14_gram51 : Tree 12 := .close 10 0xa075a0727251a0517150712072b5a1b5b2a5ba75
private theorem box30328_14_gram51_checked : box30328_14_gram51.checkToFrom row30328Orientation.signs (fun _ => false) box30328_14_gram50_left = true :=
  Tree.checkToFrom_close_eq box30328_14_gram51_run (by decide +kernel)

private def box30328_14_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram50_right.bind (run row30328Orientation.signs 14 0x60756572607272b1725171507120b21065a7b0a772b5b2a571a5ba75))).map Grid.toRows)
private def box30328_14_gram52_run0 : Option (Grid 12) := box30328_14_gram52_run0Rows.map Grid.ofRows
private theorem box30328_14_gram52_run0_eq : (box30328_14_gram50_right.bind (run row30328Orientation.signs 14 0x60756572607272b1725171507120b21065a7b0a772b5b2a571a5ba75)) = box30328_14_gram52_run0 := by decide +kernel

private theorem box30328_14_gram52_run : box30328_14_gram50_right.bind (run row30328Orientation.signs 14 0x60756572607272b1725171507120b21065a7b0a772b5b2a571a5ba75) = box30328_14_gram52_run0 :=
  box30328_14_gram52_run0_eq

def box30328_14_gram52 : Tree 12 := .close 14 0x60756572607272b1725171507120b21065a7b0a772b5b2a571a5ba75
private theorem box30328_14_gram52_checked : box30328_14_gram52.checkToFrom row30328Orientation.signs (fun _ => false) box30328_14_gram50_right = true :=
  Tree.checkToFrom_close_eq box30328_14_gram52_run (by decide +kernel)

def box30328_14_gram50 : Tree 12 := .split 0 0x0 5 7 (-141073294250229) box30328_14_gram51 box30328_14_gram52
private theorem box30328_14_gram50_checked : box30328_14_gram50.checkToFrom row30328Orientation.signs (fun _ => false) box30328_14_gram49_left = true :=
  Tree.checkToFrom_split_eq box30328_14_gram50_run box30328_14_gram50_left_eq box30328_14_gram50_right_eq box30328_14_gram51_checked box30328_14_gram52_checked

private def box30328_14_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram49_right.bind (run row30328Orientation.signs 24 0x6072b052b2107210b0a771a5a05172a0a1b7a07272a07120a072a05172a0a1b771a5a051a1b771a5a1b7712072507230))).map Grid.toRows)
private def box30328_14_gram53_run0 : Option (Grid 12) := box30328_14_gram53_run0Rows.map Grid.ofRows
private theorem box30328_14_gram53_run0_eq : (box30328_14_gram49_right.bind (run row30328Orientation.signs 24 0x6072b052b2107210b0a771a5a05172a0a1b7a07272a07120a072a05172a0a1b771a5a051a1b771a5a1b7712072507230)) = box30328_14_gram53_run0 := by decide +kernel

private theorem box30328_14_gram53_run : box30328_14_gram49_right.bind (run row30328Orientation.signs 24 0x6072b052b2107210b0a771a5a05172a0a1b7a07272a07120a072a05172a0a1b771a5a051a1b771a5a1b7712072507230) = box30328_14_gram53_run0 :=
  box30328_14_gram53_run0_eq

private def box30328_14_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_14_gram53_run0 0 0 5 7 (-141073294250229) false).map Grid.toRows)
private def box30328_14_gram53_left : Option (Grid 12) := box30328_14_gram53_leftRows.map Grid.ofRows
private theorem box30328_14_gram53_left_eq : splitChild? row30328Orientation.signs box30328_14_gram53_run0 0 0 5 7 (-141073294250229) false = box30328_14_gram53_left := by decide +kernel

private def box30328_14_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_14_gram53_run0 0 0 5 7 (-141073294250229) true).map Grid.toRows)
private def box30328_14_gram53_right : Option (Grid 12) := box30328_14_gram53_rightRows.map Grid.ofRows
private theorem box30328_14_gram53_right_eq : splitChild? row30328Orientation.signs box30328_14_gram53_run0 0 0 5 7 (-141073294250229) true = box30328_14_gram53_right := by decide +kernel

private def box30328_14_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram53_left.bind (run row30328Orientation.signs 11 0x7251217071507120721072b571a5b210a1b7b0a7ba75))).map Grid.toRows)
private def box30328_14_gram54_run0 : Option (Grid 12) := box30328_14_gram54_run0Rows.map Grid.ofRows
private theorem box30328_14_gram54_run0_eq : (box30328_14_gram53_left.bind (run row30328Orientation.signs 11 0x7251217071507120721072b571a5b210a1b7b0a7ba75)) = box30328_14_gram54_run0 := by decide +kernel

private theorem box30328_14_gram54_run : box30328_14_gram53_left.bind (run row30328Orientation.signs 11 0x7251217071507120721072b571a5b210a1b7b0a7ba75) = box30328_14_gram54_run0 :=
  box30328_14_gram54_run0_eq

def box30328_14_gram54 : Tree 12 := .close 11 0x7251217071507120721072b571a5b210a1b7b0a7ba75
private theorem box30328_14_gram54_checked : box30328_14_gram54.checkToFrom row30328Orientation.signs (fun _ => false) box30328_14_gram53_left = true :=
  Tree.checkToFrom_close_eq box30328_14_gram54_run (by decide +kernel)

private def box30328_14_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram53_right.bind (run row30328Orientation.signs 5 0x76526570721065b771a5))).map Grid.toRows)
private def box30328_14_gram55_run0 : Option (Grid 12) := box30328_14_gram55_run0Rows.map Grid.ofRows
private theorem box30328_14_gram55_run0_eq : (box30328_14_gram53_right.bind (run row30328Orientation.signs 5 0x76526570721065b771a5)) = box30328_14_gram55_run0 := by decide +kernel

private theorem box30328_14_gram55_run : box30328_14_gram53_right.bind (run row30328Orientation.signs 5 0x76526570721065b771a5) = box30328_14_gram55_run0 :=
  box30328_14_gram55_run0_eq

def box30328_14_gram55 : Tree 12 := .close 5 0x76526570721065b771a5
private theorem box30328_14_gram55_checked : box30328_14_gram55.checkToFrom row30328Orientation.signs (fun _ => false) box30328_14_gram53_right = true :=
  Tree.checkToFrom_close_eq box30328_14_gram55_run (by decide +kernel)

def box30328_14_gram53 : Tree 12 := .split 24 0x6072b052b2107210b0a771a5a05172a0a1b7a07272a07120a072a05172a0a1b771a5a051a1b771a5a1b7712072507230 5 7 (-141073294250229) box30328_14_gram54 box30328_14_gram55
private theorem box30328_14_gram53_checked : box30328_14_gram53.checkToFrom row30328Orientation.signs (fun _ => false) box30328_14_gram49_right = true :=
  Tree.checkToFrom_split_eq box30328_14_gram53_run box30328_14_gram53_left_eq box30328_14_gram53_right_eq box30328_14_gram54_checked box30328_14_gram55_checked

def box30328_14_gram49 : Tree 12 := .split 3 0xb052a0512150 0 7 (90676120585678) box30328_14_gram50 box30328_14_gram53
private theorem box30328_14_gram49_checked : box30328_14_gram49.checkToFrom row30328Orientation.signs (fun _ => false) box30328_14_gram45_right = true :=
  Tree.checkToFrom_split_eq box30328_14_gram49_run box30328_14_gram49_left_eq box30328_14_gram49_right_eq box30328_14_gram50_checked box30328_14_gram53_checked

def box30328_14_gram45 : Tree 12 := .split 3 0x71a5a1b5ba75 0 5 (90676120585678) box30328_14_gram46 box30328_14_gram49
theorem box30328_14_gram45_checked : box30328_14_gram45.checkToFrom row30328Orientation.signs (fun _ => false) box30328_14_gram17_right = true :=
  Tree.checkToFrom_split_eq box30328_14_gram45_run box30328_14_gram45_left_eq box30328_14_gram45_right_eq box30328_14_gram46_checked box30328_14_gram49_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
