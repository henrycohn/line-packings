module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box20.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box20.Bounds

/-! # Gram checks for row 30328 on coherence interval 20

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_20_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram9_right.bind (run row30328Orientation.signs 4 0x71a565a7a1b5ba75))).map Grid.toRows)
private def box30328_20_gram55_run0 : Option (Grid 12) := box30328_20_gram55_run0Rows.map Grid.ofRows
private theorem box30328_20_gram55_run0_eq : (box30328_20_gram9_right.bind (run row30328Orientation.signs 4 0x71a565a7a1b5ba75)) = box30328_20_gram55_run0 := by decide +kernel

private theorem box30328_20_gram55_run : box30328_20_gram9_right.bind (run row30328Orientation.signs 4 0x71a565a7a1b5ba75) = box30328_20_gram55_run0 :=
  box30328_20_gram55_run0_eq

private def box30328_20_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram55_run0 0 0 0 5 (93128684350646) false).map Grid.toRows)
private def box30328_20_gram55_left : Option (Grid 12) := box30328_20_gram55_leftRows.map Grid.ofRows
private theorem box30328_20_gram55_left_eq : splitChild? row30328Orientation.signs box30328_20_gram55_run0 0 0 0 5 (93128684350646) false = box30328_20_gram55_left := by decide +kernel

private def box30328_20_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram55_run0 0 0 0 5 (93128684350646) true).map Grid.toRows)
private def box30328_20_gram55_right : Option (Grid 12) := box30328_20_gram55_rightRows.map Grid.ofRows
private theorem box30328_20_gram55_right_eq : splitChild? row30328Orientation.signs box30328_20_gram55_run0 0 0 0 5 (93128684350646) true = box30328_20_gram55_right := by decide +kernel

private def box30328_20_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram55_left.bind (run row30328Orientation.signs 3 0xa052b0512150))).map Grid.toRows)
private def box30328_20_gram56_run0 : Option (Grid 12) := box30328_20_gram56_run0Rows.map Grid.ofRows
private theorem box30328_20_gram56_run0_eq : (box30328_20_gram55_left.bind (run row30328Orientation.signs 3 0xa052b0512150)) = box30328_20_gram56_run0 := by decide +kernel

private theorem box30328_20_gram56_run : box30328_20_gram55_left.bind (run row30328Orientation.signs 3 0xa052b0512150) = box30328_20_gram56_run0 :=
  box30328_20_gram56_run0_eq

private def box30328_20_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram56_run0 0 0 0 7 (93128684350646) false).map Grid.toRows)
private def box30328_20_gram56_left : Option (Grid 12) := box30328_20_gram56_leftRows.map Grid.ofRows
private theorem box30328_20_gram56_left_eq : splitChild? row30328Orientation.signs box30328_20_gram56_run0 0 0 0 7 (93128684350646) false = box30328_20_gram56_left := by decide +kernel

private def box30328_20_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram56_run0 0 0 0 7 (93128684350646) true).map Grid.toRows)
private def box30328_20_gram56_right : Option (Grid 12) := box30328_20_gram56_rightRows.map Grid.ofRows
private theorem box30328_20_gram56_right_eq : splitChild? row30328Orientation.signs box30328_20_gram56_run0 0 0 0 7 (93128684350646) true = box30328_20_gram56_right := by decide +kernel

private def box30328_20_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram56_left.bind (run row30328Orientation.signs 16 0x7052725175b072a071507120a0b750b7b0a772b5a0b5b052b210b0a7a0727250))).map Grid.toRows)
private def box30328_20_gram57_run0 : Option (Grid 12) := box30328_20_gram57_run0Rows.map Grid.ofRows
private theorem box30328_20_gram57_run0_eq : (box30328_20_gram56_left.bind (run row30328Orientation.signs 16 0x7052725175b072a071507120a0b750b7b0a772b5a0b5b052b210b0a7a0727250)) = box30328_20_gram57_run0 := by decide +kernel

private theorem box30328_20_gram57_run : box30328_20_gram56_left.bind (run row30328Orientation.signs 16 0x7052725175b072a071507120a0b750b7b0a772b5a0b5b052b210b0a7a0727250) = box30328_20_gram57_run0 :=
  box30328_20_gram57_run0_eq

def box30328_20_gram57 : Tree 12 := .close 16 0x7052725175b072a071507120a0b750b7b0a772b5a0b5b052b210b0a7a0727250
private theorem box30328_20_gram57_checked : box30328_20_gram57.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram56_left = true :=
  Tree.checkToFrom_close_eq box30328_20_gram57_run (by decide +kernel)

private def box30328_20_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram56_right.bind (run row30328Orientation.signs 4 0x7120a07272507230))).map Grid.toRows)
private def box30328_20_gram58_run0 : Option (Grid 12) := box30328_20_gram58_run0Rows.map Grid.ofRows
private theorem box30328_20_gram58_run0_eq : (box30328_20_gram56_right.bind (run row30328Orientation.signs 4 0x7120a07272507230)) = box30328_20_gram58_run0 := by decide +kernel

private theorem box30328_20_gram58_run : box30328_20_gram56_right.bind (run row30328Orientation.signs 4 0x7120a07272507230) = box30328_20_gram58_run0 :=
  box30328_20_gram58_run0_eq

private def box30328_20_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram58_run0 0 0 5 7 (-144259190227577) false).map Grid.toRows)
private def box30328_20_gram58_left : Option (Grid 12) := box30328_20_gram58_leftRows.map Grid.ofRows
private theorem box30328_20_gram58_left_eq : splitChild? row30328Orientation.signs box30328_20_gram58_run0 0 0 5 7 (-144259190227577) false = box30328_20_gram58_left := by decide +kernel

private def box30328_20_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram58_run0 0 0 5 7 (-144259190227577) true).map Grid.toRows)
private def box30328_20_gram58_right : Option (Grid 12) := box30328_20_gram58_rightRows.map Grid.ofRows
private theorem box30328_20_gram58_right_eq : splitChild? row30328Orientation.signs box30328_20_gram58_run0 0 0 5 7 (-144259190227577) true = box30328_20_gram58_right := by decide +kernel

private def box30328_20_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram58_left.bind (run row30328Orientation.signs 32 0x6075657260726571725175a071207210a0b772b5a0b571a5b0a56172a072b27171207210a1b7b0a771a5a0517120a1b771a572a07120a0b7b0a7a1b5ba75a0727250))).map Grid.toRows)
private def box30328_20_gram59_run0 : Option (Grid 12) := box30328_20_gram59_run0Rows.map Grid.ofRows
private theorem box30328_20_gram59_run0_eq : (box30328_20_gram58_left.bind (run row30328Orientation.signs 32 0x6075657260726571725175a071207210a0b772b5a0b571a5b0a56172a072b27171207210a1b7b0a771a5a0517120a1b771a572a07120a0b7b0a7a1b5ba75a0727250)) = box30328_20_gram59_run0 := by decide +kernel

private def box30328_20_gram59_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram59_run0.bind (run row30328Orientation.signs 1 0x6075))).map Grid.toRows)
private def box30328_20_gram59_run32 : Option (Grid 12) := box30328_20_gram59_run32Rows.map Grid.ofRows
private theorem box30328_20_gram59_run32_eq : (box30328_20_gram59_run0.bind (run row30328Orientation.signs 1 0x6075)) = box30328_20_gram59_run32 := by decide +kernel

private theorem box30328_20_gram59_run : box30328_20_gram58_left.bind (run row30328Orientation.signs 33 0x6075657260726571725175a071207210a0b772b5a0b571a5b0a56172a072b27171207210a1b7b0a771a5a0517120a1b771a572a07120a0b7b0a7a1b5ba75a0727250) = box30328_20_gram59_run32 :=
  run_from_eq row30328Orientation.signs 32 1 0x6075657260726571725175a071207210a0b772b5a0b571a5b0a56172a072b27171207210a1b7b0a771a5a0517120a1b771a572a07120a0b7b0a7a1b5ba75a0727250 box30328_20_gram59_run0_eq (box30328_20_gram59_run32_eq)

def box30328_20_gram59 : Tree 12 := .close 33 0x6075657260726571725175a071207210a0b772b5a0b571a5b0a56172a072b27171207210a1b7b0a771a5a0517120a1b771a572a07120a0b7b0a7a1b5ba75a0727250
private theorem box30328_20_gram59_checked : box30328_20_gram59.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram58_left = true :=
  Tree.checkToFrom_close_eq box30328_20_gram59_run (by decide +kernel)

private def box30328_20_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram58_right.bind (run row30328Orientation.signs 7 0xa075a051a1b7a0b7b0a771a5ba75))).map Grid.toRows)
private def box30328_20_gram60_run0 : Option (Grid 12) := box30328_20_gram60_run0Rows.map Grid.ofRows
private theorem box30328_20_gram60_run0_eq : (box30328_20_gram58_right.bind (run row30328Orientation.signs 7 0xa075a051a1b7a0b7b0a771a5ba75)) = box30328_20_gram60_run0 := by decide +kernel

private theorem box30328_20_gram60_run : box30328_20_gram58_right.bind (run row30328Orientation.signs 7 0xa075a051a1b7a0b7b0a771a5ba75) = box30328_20_gram60_run0 :=
  box30328_20_gram60_run0_eq

def box30328_20_gram60 : Tree 12 := .close 7 0xa075a051a1b7a0b7b0a771a5ba75
private theorem box30328_20_gram60_checked : box30328_20_gram60.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram58_right = true :=
  Tree.checkToFrom_close_eq box30328_20_gram60_run (by decide +kernel)

def box30328_20_gram58 : Tree 12 := .split 4 0x7120a07272507230 5 7 (-144259190227577) box30328_20_gram59 box30328_20_gram60
private theorem box30328_20_gram58_checked : box30328_20_gram58.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram56_right = true :=
  Tree.checkToFrom_split_eq box30328_20_gram58_run box30328_20_gram58_left_eq box30328_20_gram58_right_eq box30328_20_gram59_checked box30328_20_gram60_checked

def box30328_20_gram56 : Tree 12 := .split 3 0xa052b0512150 0 7 (93128684350646) box30328_20_gram57 box30328_20_gram58
private theorem box30328_20_gram56_checked : box30328_20_gram56.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram55_left = true :=
  Tree.checkToFrom_split_eq box30328_20_gram56_run box30328_20_gram56_left_eq box30328_20_gram56_right_eq box30328_20_gram57_checked box30328_20_gram58_checked

private def box30328_20_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram55_right.bind (run row30328Orientation.signs 2 0x31202150))).map Grid.toRows)
private def box30328_20_gram61_run0 : Option (Grid 12) := box30328_20_gram61_run0Rows.map Grid.ofRows
private theorem box30328_20_gram61_run0_eq : (box30328_20_gram55_right.bind (run row30328Orientation.signs 2 0x31202150)) = box30328_20_gram61_run0 := by decide +kernel

private theorem box30328_20_gram61_run : box30328_20_gram55_right.bind (run row30328Orientation.signs 2 0x31202150) = box30328_20_gram61_run0 :=
  box30328_20_gram61_run0_eq

private def box30328_20_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram61_run0 0 0 0 7 (93128684350646) false).map Grid.toRows)
private def box30328_20_gram61_left : Option (Grid 12) := box30328_20_gram61_leftRows.map Grid.ofRows
private theorem box30328_20_gram61_left_eq : splitChild? row30328Orientation.signs box30328_20_gram61_run0 0 0 0 7 (93128684350646) false = box30328_20_gram61_left := by decide +kernel

private def box30328_20_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram61_run0 0 0 0 7 (93128684350646) true).map Grid.toRows)
private def box30328_20_gram61_right : Option (Grid 12) := box30328_20_gram61_rightRows.map Grid.ofRows
private theorem box30328_20_gram61_right_eq : splitChild? row30328Orientation.signs box30328_20_gram61_run0 0 0 0 7 (93128684350646) true = box30328_20_gram61_right := by decide +kernel

private def box30328_20_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram61_left.bind (run row30328Orientation.signs 2 0x71207250))).map Grid.toRows)
private def box30328_20_gram62_run0 : Option (Grid 12) := box30328_20_gram62_run0Rows.map Grid.ofRows
private theorem box30328_20_gram62_run0_eq : (box30328_20_gram61_left.bind (run row30328Orientation.signs 2 0x71207250)) = box30328_20_gram62_run0 := by decide +kernel

private theorem box30328_20_gram62_run : box30328_20_gram61_left.bind (run row30328Orientation.signs 2 0x71207250) = box30328_20_gram62_run0 :=
  box30328_20_gram62_run0_eq

private def box30328_20_gram62_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram62_run0 0 0 5 7 (-144259190227577) false).map Grid.toRows)
private def box30328_20_gram62_left : Option (Grid 12) := box30328_20_gram62_leftRows.map Grid.ofRows
private theorem box30328_20_gram62_left_eq : splitChild? row30328Orientation.signs box30328_20_gram62_run0 0 0 5 7 (-144259190227577) false = box30328_20_gram62_left := by decide +kernel

private def box30328_20_gram62_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram62_run0 0 0 5 7 (-144259190227577) true).map Grid.toRows)
private def box30328_20_gram62_right : Option (Grid 12) := box30328_20_gram62_rightRows.map Grid.ofRows
private theorem box30328_20_gram62_right_eq : splitChild? row30328Orientation.signs box30328_20_gram62_run0 0 0 5 7 (-144259190227577) true = box30328_20_gram62_right := by decide +kernel

private def box30328_20_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram62_left.bind (run row30328Orientation.signs 11 0xa075a0727251a0517150712072b5a1b5b2a571a5ba75))).map Grid.toRows)
private def box30328_20_gram63_run0 : Option (Grid 12) := box30328_20_gram63_run0Rows.map Grid.ofRows
private theorem box30328_20_gram63_run0_eq : (box30328_20_gram62_left.bind (run row30328Orientation.signs 11 0xa075a0727251a0517150712072b5a1b5b2a571a5ba75)) = box30328_20_gram63_run0 := by decide +kernel

private theorem box30328_20_gram63_run : box30328_20_gram62_left.bind (run row30328Orientation.signs 11 0xa075a0727251a0517150712072b5a1b5b2a571a5ba75) = box30328_20_gram63_run0 :=
  box30328_20_gram63_run0_eq

def box30328_20_gram63 : Tree 12 := .close 11 0xa075a0727251a0517150712072b5a1b5b2a571a5ba75
private theorem box30328_20_gram63_checked : box30328_20_gram63.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram62_left = true :=
  Tree.checkToFrom_close_eq box30328_20_gram63_run (by decide +kernel)

private def box30328_20_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram62_right.bind (run row30328Orientation.signs 10 0xa075a0727251a05171507120a1b772b5b2a5ba75))).map Grid.toRows)
private def box30328_20_gram64_run0 : Option (Grid 12) := box30328_20_gram64_run0Rows.map Grid.ofRows
private theorem box30328_20_gram64_run0_eq : (box30328_20_gram62_right.bind (run row30328Orientation.signs 10 0xa075a0727251a05171507120a1b772b5b2a5ba75)) = box30328_20_gram64_run0 := by decide +kernel

private theorem box30328_20_gram64_run : box30328_20_gram62_right.bind (run row30328Orientation.signs 10 0xa075a0727251a05171507120a1b772b5b2a5ba75) = box30328_20_gram64_run0 :=
  box30328_20_gram64_run0_eq

def box30328_20_gram64 : Tree 12 := .close 10 0xa075a0727251a05171507120a1b772b5b2a5ba75
private theorem box30328_20_gram64_checked : box30328_20_gram64.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram62_right = true :=
  Tree.checkToFrom_close_eq box30328_20_gram64_run (by decide +kernel)

def box30328_20_gram62 : Tree 12 := .split 2 0x71207250 5 7 (-144259190227577) box30328_20_gram63 box30328_20_gram64
private theorem box30328_20_gram62_checked : box30328_20_gram62.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram61_left = true :=
  Tree.checkToFrom_split_eq box30328_20_gram62_run box30328_20_gram62_left_eq box30328_20_gram62_right_eq box30328_20_gram63_checked box30328_20_gram64_checked

private def box30328_20_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram61_right.bind (run row30328Orientation.signs 9 0xa1b771a5a1b771a5a1b77120a07372507230))).map Grid.toRows)
private def box30328_20_gram65_run0 : Option (Grid 12) := box30328_20_gram65_run0Rows.map Grid.ofRows
private theorem box30328_20_gram65_run0_eq : (box30328_20_gram61_right.bind (run row30328Orientation.signs 9 0xa1b771a5a1b771a5a1b77120a07372507230)) = box30328_20_gram65_run0 := by decide +kernel

private theorem box30328_20_gram65_run : box30328_20_gram61_right.bind (run row30328Orientation.signs 9 0xa1b771a5a1b771a5a1b77120a07372507230) = box30328_20_gram65_run0 :=
  box30328_20_gram65_run0_eq

private def box30328_20_gram65_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram65_run0 0 0 5 7 (-144259190227577) false).map Grid.toRows)
private def box30328_20_gram65_left : Option (Grid 12) := box30328_20_gram65_leftRows.map Grid.ofRows
private theorem box30328_20_gram65_left_eq : splitChild? row30328Orientation.signs box30328_20_gram65_run0 0 0 5 7 (-144259190227577) false = box30328_20_gram65_left := by decide +kernel

private def box30328_20_gram65_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram65_run0 0 0 5 7 (-144259190227577) true).map Grid.toRows)
private def box30328_20_gram65_right : Option (Grid 12) := box30328_20_gram65_rightRows.map Grid.ofRows
private theorem box30328_20_gram65_right_eq : splitChild? row30328Orientation.signs box30328_20_gram65_run0 0 0 5 7 (-144259190227577) true = box30328_20_gram65_right := by decide +kernel

private def box30328_20_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram65_left.bind (run row30328Orientation.signs 32 0x60756583865365726372537260727650632053207210321053b731b772b5b1a5b275a1752175607565726072b3a071207210a0b7b0a772b571a5a175a372b052a0513270a1207120a0b7b2a772b5b052b2107210b0a771a5b052a051a1b772b5b2a571a5ba75))).map Grid.toRows)
private def box30328_20_gram66_run0 : Option (Grid 12) := box30328_20_gram66_run0Rows.map Grid.ofRows
private theorem box30328_20_gram66_run0_eq : (box30328_20_gram65_left.bind (run row30328Orientation.signs 32 0x60756583865365726372537260727650632053207210321053b731b772b5b1a5b275a1752175607565726072b3a071207210a0b7b0a772b571a5a175a372b052a0513270a1207120a0b7b2a772b5b052b2107210b0a771a5b052a051a1b772b5b2a571a5ba75)) = box30328_20_gram66_run0 := by decide +kernel

private def box30328_20_gram66_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram66_run0.bind (run row30328Orientation.signs 19 0x60756583865365726372537260727650632053207210321053b731b772b5b1a5b275a1752175))).map Grid.toRows)
private def box30328_20_gram66_run32 : Option (Grid 12) := box30328_20_gram66_run32Rows.map Grid.ofRows
private theorem box30328_20_gram66_run32_eq : (box30328_20_gram66_run0.bind (run row30328Orientation.signs 19 0x60756583865365726372537260727650632053207210321053b731b772b5b1a5b275a1752175)) = box30328_20_gram66_run32 := by decide +kernel

private theorem box30328_20_gram66_run : box30328_20_gram65_left.bind (run row30328Orientation.signs 51 0x60756583865365726372537260727650632053207210321053b731b772b5b1a5b275a1752175607565726072b3a071207210a0b7b0a772b571a5a175a372b052a0513270a1207120a0b7b2a772b5b052b2107210b0a771a5b052a051a1b772b5b2a571a5ba75) = box30328_20_gram66_run32 :=
  run_from_eq row30328Orientation.signs 32 19 0x60756583865365726372537260727650632053207210321053b731b772b5b1a5b275a1752175607565726072b3a071207210a0b7b0a772b571a5a175a372b052a0513270a1207120a0b7b2a772b5b052b2107210b0a771a5b052a051a1b772b5b2a571a5ba75 box30328_20_gram66_run0_eq (box30328_20_gram66_run32_eq)

def box30328_20_gram66 : Tree 12 := .close 51 0x60756583865365726372537260727650632053207210321053b731b772b5b1a5b275a1752175607565726072b3a071207210a0b7b0a772b571a5a175a372b052a0513270a1207120a0b7b2a772b5b052b2107210b0a771a5b052a051a1b772b5b2a571a5ba75
private theorem box30328_20_gram66_checked : box30328_20_gram66.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram65_left = true :=
  Tree.checkToFrom_close_eq box30328_20_gram66_run (by decide +kernel)

private def box30328_20_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram65_right.bind (run row30328Orientation.signs 8 0xb0a7a075b052a051b210a1b7b0a7ba75))).map Grid.toRows)
private def box30328_20_gram67_run0 : Option (Grid 12) := box30328_20_gram67_run0Rows.map Grid.ofRows
private theorem box30328_20_gram67_run0_eq : (box30328_20_gram65_right.bind (run row30328Orientation.signs 8 0xb0a7a075b052a051b210a1b7b0a7ba75)) = box30328_20_gram67_run0 := by decide +kernel

private theorem box30328_20_gram67_run : box30328_20_gram65_right.bind (run row30328Orientation.signs 8 0xb0a7a075b052a051b210a1b7b0a7ba75) = box30328_20_gram67_run0 :=
  box30328_20_gram67_run0_eq

def box30328_20_gram67 : Tree 12 := .close 8 0xb0a7a075b052a051b210a1b7b0a7ba75
private theorem box30328_20_gram67_checked : box30328_20_gram67.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram65_right = true :=
  Tree.checkToFrom_close_eq box30328_20_gram67_run (by decide +kernel)

def box30328_20_gram65 : Tree 12 := .split 9 0xa1b771a5a1b771a5a1b77120a07372507230 5 7 (-144259190227577) box30328_20_gram66 box30328_20_gram67
private theorem box30328_20_gram65_checked : box30328_20_gram65.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram61_right = true :=
  Tree.checkToFrom_split_eq box30328_20_gram65_run box30328_20_gram65_left_eq box30328_20_gram65_right_eq box30328_20_gram66_checked box30328_20_gram67_checked

def box30328_20_gram61 : Tree 12 := .split 2 0x31202150 0 7 (93128684350646) box30328_20_gram62 box30328_20_gram65
private theorem box30328_20_gram61_checked : box30328_20_gram61.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram55_right = true :=
  Tree.checkToFrom_split_eq box30328_20_gram61_run box30328_20_gram61_left_eq box30328_20_gram61_right_eq box30328_20_gram62_checked box30328_20_gram65_checked

def box30328_20_gram55 : Tree 12 := .split 4 0x71a565a7a1b5ba75 0 5 (93128684350646) box30328_20_gram56 box30328_20_gram61
theorem box30328_20_gram55_checked : box30328_20_gram55.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram9_right = true :=
  Tree.checkToFrom_split_eq box30328_20_gram55_run box30328_20_gram55_left_eq box30328_20_gram55_right_eq box30328_20_gram56_checked box30328_20_gram61_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
