module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box26.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box26.Bounds

/-! # Gram checks for row 30328 on coherence interval 26

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_26_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram13_right.bind (run row30328Orientation.signs 2 0xa1b5ba75))).map Grid.toRows)
private def box30328_26_gram79_run0 : Option (Grid 12) := box30328_26_gram79_run0Rows.map Grid.ofRows
private theorem box30328_26_gram79_run0_eq : (box30328_26_gram13_right.bind (run row30328Orientation.signs 2 0xa1b5ba75)) = box30328_26_gram79_run0 := by decide +kernel

private theorem box30328_26_gram79_run : box30328_26_gram13_right.bind (run row30328Orientation.signs 2 0xa1b5ba75) = box30328_26_gram79_run0 :=
  box30328_26_gram79_run0_eq

private def box30328_26_gram79_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram79_run0 0 0 0 5 (95592158019744) false).map Grid.toRows)
private def box30328_26_gram79_left : Option (Grid 12) := box30328_26_gram79_leftRows.map Grid.ofRows
private theorem box30328_26_gram79_left_eq : splitChild? row30328Orientation.signs box30328_26_gram79_run0 0 0 0 5 (95592158019744) false = box30328_26_gram79_left := by decide +kernel

private def box30328_26_gram79_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram79_run0 0 0 0 5 (95592158019744) true).map Grid.toRows)
private def box30328_26_gram79_right : Option (Grid 12) := box30328_26_gram79_rightRows.map Grid.ofRows
private theorem box30328_26_gram79_right_eq : splitChild? row30328Orientation.signs box30328_26_gram79_run0 0 0 0 5 (95592158019744) true = box30328_26_gram79_right := by decide +kernel

private def box30328_26_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram79_left.bind (run row30328Orientation.signs 3 0xa052b0512150))).map Grid.toRows)
private def box30328_26_gram80_run0 : Option (Grid 12) := box30328_26_gram80_run0Rows.map Grid.ofRows
private theorem box30328_26_gram80_run0_eq : (box30328_26_gram79_left.bind (run row30328Orientation.signs 3 0xa052b0512150)) = box30328_26_gram80_run0 := by decide +kernel

private theorem box30328_26_gram80_run : box30328_26_gram79_left.bind (run row30328Orientation.signs 3 0xa052b0512150) = box30328_26_gram80_run0 :=
  box30328_26_gram80_run0_eq

private def box30328_26_gram80_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram80_run0 0 0 0 7 (95592158019744) false).map Grid.toRows)
private def box30328_26_gram80_left : Option (Grid 12) := box30328_26_gram80_leftRows.map Grid.ofRows
private theorem box30328_26_gram80_left_eq : splitChild? row30328Orientation.signs box30328_26_gram80_run0 0 0 0 7 (95592158019744) false = box30328_26_gram80_left := by decide +kernel

private def box30328_26_gram80_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram80_run0 0 0 0 7 (95592158019744) true).map Grid.toRows)
private def box30328_26_gram80_right : Option (Grid 12) := box30328_26_gram80_rightRows.map Grid.ofRows
private theorem box30328_26_gram80_right_eq : splitChild? row30328Orientation.signs box30328_26_gram80_run0 0 0 0 7 (95592158019744) true = box30328_26_gram80_right := by decide +kernel

private def box30328_26_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram80_left.bind (run row30328Orientation.signs 22 0x607272a0a0b7a07272a0a07272a0a07272a0a07272a0a07272a0a07272a0a07272a0a07272a0b0a7a0727250))).map Grid.toRows)
private def box30328_26_gram81_run0 : Option (Grid 12) := box30328_26_gram81_run0Rows.map Grid.ofRows
private theorem box30328_26_gram81_run0_eq : (box30328_26_gram80_left.bind (run row30328Orientation.signs 22 0x607272a0a0b7a07272a0a07272a0a07272a0a07272a0a07272a0a07272a0a07272a0a07272a0b0a7a0727250)) = box30328_26_gram81_run0 := by decide +kernel

private theorem box30328_26_gram81_run : box30328_26_gram80_left.bind (run row30328Orientation.signs 22 0x607272a0a0b7a07272a0a07272a0a07272a0a07272a0a07272a0a07272a0a07272a0a07272a0b0a7a0727250) = box30328_26_gram81_run0 :=
  box30328_26_gram81_run0_eq

private def box30328_26_gram81_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram81_run0 0 0 5 7 (-147645824329605) false).map Grid.toRows)
private def box30328_26_gram81_left : Option (Grid 12) := box30328_26_gram81_leftRows.map Grid.ofRows
private theorem box30328_26_gram81_left_eq : splitChild? row30328Orientation.signs box30328_26_gram81_run0 0 0 5 7 (-147645824329605) false = box30328_26_gram81_left := by decide +kernel

private def box30328_26_gram81_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram81_run0 0 0 5 7 (-147645824329605) true).map Grid.toRows)
private def box30328_26_gram81_right : Option (Grid 12) := box30328_26_gram81_rightRows.map Grid.ofRows
private theorem box30328_26_gram81_right_eq : splitChild? row30328Orientation.signs box30328_26_gram81_run0 0 0 5 7 (-147645824329605) true = box30328_26_gram81_right := by decide +kernel

private def box30328_26_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram81_left.bind (run row30328Orientation.signs 4 0xa075a0b7a0b5ba75))).map Grid.toRows)
private def box30328_26_gram82_run0 : Option (Grid 12) := box30328_26_gram82_run0Rows.map Grid.ofRows
private theorem box30328_26_gram82_run0_eq : (box30328_26_gram81_left.bind (run row30328Orientation.signs 4 0xa075a0b7a0b5ba75)) = box30328_26_gram82_run0 := by decide +kernel

private theorem box30328_26_gram82_run : box30328_26_gram81_left.bind (run row30328Orientation.signs 4 0xa075a0b7a0b5ba75) = box30328_26_gram82_run0 :=
  box30328_26_gram82_run0_eq

def box30328_26_gram82 : Tree 12 := .close 4 0xa075a0b7a0b5ba75
private theorem box30328_26_gram82_checked : box30328_26_gram82.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram81_left = true :=
  Tree.checkToFrom_close_eq box30328_26_gram82_run (by decide +kernel)

private def box30328_26_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram81_right.bind (run row30328Orientation.signs 3 0x607560526570))).map Grid.toRows)
private def box30328_26_gram83_run0 : Option (Grid 12) := box30328_26_gram83_run0Rows.map Grid.ofRows
private theorem box30328_26_gram83_run0_eq : (box30328_26_gram81_right.bind (run row30328Orientation.signs 3 0x607560526570)) = box30328_26_gram83_run0 := by decide +kernel

private theorem box30328_26_gram83_run : box30328_26_gram81_right.bind (run row30328Orientation.signs 3 0x607560526570) = box30328_26_gram83_run0 :=
  box30328_26_gram83_run0_eq

def box30328_26_gram83 : Tree 12 := .close 3 0x607560526570
private theorem box30328_26_gram83_checked : box30328_26_gram83.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram81_right = true :=
  Tree.checkToFrom_close_eq box30328_26_gram83_run (by decide +kernel)

def box30328_26_gram81 : Tree 12 := .split 22 0x607272a0a0b7a07272a0a07272a0a07272a0a07272a0a07272a0a07272a0a07272a0a07272a0b0a7a0727250 5 7 (-147645824329605) box30328_26_gram82 box30328_26_gram83
private theorem box30328_26_gram81_checked : box30328_26_gram81.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram80_left = true :=
  Tree.checkToFrom_split_eq box30328_26_gram81_run box30328_26_gram81_left_eq box30328_26_gram81_right_eq box30328_26_gram82_checked box30328_26_gram83_checked

private def box30328_26_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram80_right.bind (run row30328Orientation.signs 3 0xa07272507230))).map Grid.toRows)
private def box30328_26_gram84_run0 : Option (Grid 12) := box30328_26_gram84_run0Rows.map Grid.ofRows
private theorem box30328_26_gram84_run0_eq : (box30328_26_gram80_right.bind (run row30328Orientation.signs 3 0xa07272507230)) = box30328_26_gram84_run0 := by decide +kernel

private theorem box30328_26_gram84_run : box30328_26_gram80_right.bind (run row30328Orientation.signs 3 0xa07272507230) = box30328_26_gram84_run0 :=
  box30328_26_gram84_run0_eq

private def box30328_26_gram84_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram84_run0 0 0 5 7 (-147645824329605) false).map Grid.toRows)
private def box30328_26_gram84_left : Option (Grid 12) := box30328_26_gram84_leftRows.map Grid.ofRows
private theorem box30328_26_gram84_left_eq : splitChild? row30328Orientation.signs box30328_26_gram84_run0 0 0 5 7 (-147645824329605) false = box30328_26_gram84_left := by decide +kernel

private def box30328_26_gram84_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram84_run0 0 0 5 7 (-147645824329605) true).map Grid.toRows)
private def box30328_26_gram84_right : Option (Grid 12) := box30328_26_gram84_rightRows.map Grid.ofRows
private theorem box30328_26_gram84_right_eq : splitChild? row30328Orientation.signs box30328_26_gram84_run0 0 0 5 7 (-147645824329605) true = box30328_26_gram84_right := by decide +kernel

private def box30328_26_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram84_left.bind (run row30328Orientation.signs 32 0xb075b073b3a0a0b7b0a7b0a5a372a072a0513270721072b571a5a1b7b2a77120721071a572a0a1b7a0517120a1b772a07120a05172a0a1b7a0b7b0a771a5b052a0517120a1b5b2a5ba757250))).map Grid.toRows)
private def box30328_26_gram85_run0 : Option (Grid 12) := box30328_26_gram85_run0Rows.map Grid.ofRows
private theorem box30328_26_gram85_run0_eq : (box30328_26_gram84_left.bind (run row30328Orientation.signs 32 0xb075b073b3a0a0b7b0a7b0a5a372a072a0513270721072b571a5a1b7b2a77120721071a572a0a1b7a0517120a1b772a07120a05172a0a1b7a0b7b0a771a5b052a0517120a1b5b2a5ba757250)) = box30328_26_gram85_run0 := by decide +kernel

private def box30328_26_gram85_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram85_run0.bind (run row30328Orientation.signs 6 0xb075b073b3a0a0b7b0a7b0a5))).map Grid.toRows)
private def box30328_26_gram85_run32 : Option (Grid 12) := box30328_26_gram85_run32Rows.map Grid.ofRows
private theorem box30328_26_gram85_run32_eq : (box30328_26_gram85_run0.bind (run row30328Orientation.signs 6 0xb075b073b3a0a0b7b0a7b0a5)) = box30328_26_gram85_run32 := by decide +kernel

private theorem box30328_26_gram85_run : box30328_26_gram84_left.bind (run row30328Orientation.signs 38 0xb075b073b3a0a0b7b0a7b0a5a372a072a0513270721072b571a5a1b7b2a77120721071a572a0a1b7a0517120a1b772a07120a05172a0a1b7a0b7b0a771a5b052a0517120a1b5b2a5ba757250) = box30328_26_gram85_run32 :=
  run_from_eq row30328Orientation.signs 32 6 0xb075b073b3a0a0b7b0a7b0a5a372a072a0513270721072b571a5a1b7b2a77120721071a572a0a1b7a0517120a1b772a07120a05172a0a1b7a0b7b0a771a5b052a0517120a1b5b2a5ba757250 box30328_26_gram85_run0_eq (box30328_26_gram85_run32_eq)

def box30328_26_gram85 : Tree 12 := .close 38 0xb075b073b3a0a0b7b0a7b0a5a372a072a0513270721072b571a5a1b7b2a77120721071a572a0a1b7a0517120a1b772a07120a05172a0a1b7a0b7b0a771a5b052a0517120a1b5b2a5ba757250
private theorem box30328_26_gram85_checked : box30328_26_gram85.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram84_left = true :=
  Tree.checkToFrom_close_eq box30328_26_gram85_run (by decide +kernel)

private def box30328_26_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram84_right.bind (run row30328Orientation.signs 7 0x50b7b0a7a0b5b0a5a0b7b0a7ba75))).map Grid.toRows)
private def box30328_26_gram86_run0 : Option (Grid 12) := box30328_26_gram86_run0Rows.map Grid.ofRows
private theorem box30328_26_gram86_run0_eq : (box30328_26_gram84_right.bind (run row30328Orientation.signs 7 0x50b7b0a7a0b5b0a5a0b7b0a7ba75)) = box30328_26_gram86_run0 := by decide +kernel

private theorem box30328_26_gram86_run : box30328_26_gram84_right.bind (run row30328Orientation.signs 7 0x50b7b0a7a0b5b0a5a0b7b0a7ba75) = box30328_26_gram86_run0 :=
  box30328_26_gram86_run0_eq

def box30328_26_gram86 : Tree 12 := .close 7 0x50b7b0a7a0b5b0a5a0b7b0a7ba75
private theorem box30328_26_gram86_checked : box30328_26_gram86.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram84_right = true :=
  Tree.checkToFrom_close_eq box30328_26_gram86_run (by decide +kernel)

def box30328_26_gram84 : Tree 12 := .split 3 0xa07272507230 5 7 (-147645824329605) box30328_26_gram85 box30328_26_gram86
private theorem box30328_26_gram84_checked : box30328_26_gram84.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram80_right = true :=
  Tree.checkToFrom_split_eq box30328_26_gram84_run box30328_26_gram84_left_eq box30328_26_gram84_right_eq box30328_26_gram85_checked box30328_26_gram86_checked

def box30328_26_gram80 : Tree 12 := .split 3 0xa052b0512150 0 7 (95592158019744) box30328_26_gram81 box30328_26_gram84
private theorem box30328_26_gram80_checked : box30328_26_gram80.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram79_left = true :=
  Tree.checkToFrom_split_eq box30328_26_gram80_run box30328_26_gram80_left_eq box30328_26_gram80_right_eq box30328_26_gram81_checked box30328_26_gram84_checked

private def box30328_26_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram79_right.bind (run row30328Orientation.signs 1 0x2150))).map Grid.toRows)
private def box30328_26_gram87_run0 : Option (Grid 12) := box30328_26_gram87_run0Rows.map Grid.ofRows
private theorem box30328_26_gram87_run0_eq : (box30328_26_gram79_right.bind (run row30328Orientation.signs 1 0x2150)) = box30328_26_gram87_run0 := by decide +kernel

private theorem box30328_26_gram87_run : box30328_26_gram79_right.bind (run row30328Orientation.signs 1 0x2150) = box30328_26_gram87_run0 :=
  box30328_26_gram87_run0_eq

private def box30328_26_gram87_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram87_run0 0 0 0 7 (95592158019744) false).map Grid.toRows)
private def box30328_26_gram87_left : Option (Grid 12) := box30328_26_gram87_leftRows.map Grid.ofRows
private theorem box30328_26_gram87_left_eq : splitChild? row30328Orientation.signs box30328_26_gram87_run0 0 0 0 7 (95592158019744) false = box30328_26_gram87_left := by decide +kernel

private def box30328_26_gram87_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram87_run0 0 0 0 7 (95592158019744) true).map Grid.toRows)
private def box30328_26_gram87_right : Option (Grid 12) := box30328_26_gram87_rightRows.map Grid.ofRows
private theorem box30328_26_gram87_right_eq : splitChild? row30328Orientation.signs box30328_26_gram87_run0 0 0 0 7 (95592158019744) true = box30328_26_gram87_right := by decide +kernel

private def box30328_26_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram87_left.bind (run row30328Orientation.signs 2 0x71207250))).map Grid.toRows)
private def box30328_26_gram88_run0 : Option (Grid 12) := box30328_26_gram88_run0Rows.map Grid.ofRows
private theorem box30328_26_gram88_run0_eq : (box30328_26_gram87_left.bind (run row30328Orientation.signs 2 0x71207250)) = box30328_26_gram88_run0 := by decide +kernel

private theorem box30328_26_gram88_run : box30328_26_gram87_left.bind (run row30328Orientation.signs 2 0x71207250) = box30328_26_gram88_run0 :=
  box30328_26_gram88_run0_eq

private def box30328_26_gram88_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram88_run0 0 0 5 7 (-147645824329605) false).map Grid.toRows)
private def box30328_26_gram88_left : Option (Grid 12) := box30328_26_gram88_leftRows.map Grid.ofRows
private theorem box30328_26_gram88_left_eq : splitChild? row30328Orientation.signs box30328_26_gram88_run0 0 0 5 7 (-147645824329605) false = box30328_26_gram88_left := by decide +kernel

private def box30328_26_gram88_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram88_run0 0 0 5 7 (-147645824329605) true).map Grid.toRows)
private def box30328_26_gram88_right : Option (Grid 12) := box30328_26_gram88_rightRows.map Grid.ofRows
private theorem box30328_26_gram88_right_eq : splitChild? row30328Orientation.signs box30328_26_gram88_run0 0 0 5 7 (-147645824329605) true = box30328_26_gram88_right := by decide +kernel

private def box30328_26_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram88_left.bind (run row30328Orientation.signs 12 0x70a5a075a051a1b7a0b7a072b052712072b5b2a571a5ba75))).map Grid.toRows)
private def box30328_26_gram89_run0 : Option (Grid 12) := box30328_26_gram89_run0Rows.map Grid.ofRows
private theorem box30328_26_gram89_run0_eq : (box30328_26_gram88_left.bind (run row30328Orientation.signs 12 0x70a5a075a051a1b7a0b7a072b052712072b5b2a571a5ba75)) = box30328_26_gram89_run0 := by decide +kernel

private theorem box30328_26_gram89_run : box30328_26_gram88_left.bind (run row30328Orientation.signs 12 0x70a5a075a051a1b7a0b7a072b052712072b5b2a571a5ba75) = box30328_26_gram89_run0 :=
  box30328_26_gram89_run0_eq

def box30328_26_gram89 : Tree 12 := .close 12 0x70a5a075a051a1b7a0b7a072b052712072b5b2a571a5ba75
private theorem box30328_26_gram89_checked : box30328_26_gram89.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram88_left = true :=
  Tree.checkToFrom_close_eq box30328_26_gram89_run (by decide +kernel)

private def box30328_26_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram88_right.bind (run row30328Orientation.signs 11 0xa075a0727251a05171507120a1b772b5b2a571a5ba75))).map Grid.toRows)
private def box30328_26_gram90_run0 : Option (Grid 12) := box30328_26_gram90_run0Rows.map Grid.ofRows
private theorem box30328_26_gram90_run0_eq : (box30328_26_gram88_right.bind (run row30328Orientation.signs 11 0xa075a0727251a05171507120a1b772b5b2a571a5ba75)) = box30328_26_gram90_run0 := by decide +kernel

private theorem box30328_26_gram90_run : box30328_26_gram88_right.bind (run row30328Orientation.signs 11 0xa075a0727251a05171507120a1b772b5b2a571a5ba75) = box30328_26_gram90_run0 :=
  box30328_26_gram90_run0_eq

def box30328_26_gram90 : Tree 12 := .close 11 0xa075a0727251a05171507120a1b772b5b2a571a5ba75
private theorem box30328_26_gram90_checked : box30328_26_gram90.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram88_right = true :=
  Tree.checkToFrom_close_eq box30328_26_gram90_run (by decide +kernel)

def box30328_26_gram88 : Tree 12 := .split 2 0x71207250 5 7 (-147645824329605) box30328_26_gram89 box30328_26_gram90
private theorem box30328_26_gram88_checked : box30328_26_gram88.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram87_left = true :=
  Tree.checkToFrom_split_eq box30328_26_gram88_run box30328_26_gram88_left_eq box30328_26_gram88_right_eq box30328_26_gram89_checked box30328_26_gram90_checked

private def box30328_26_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram87_right.bind (run row30328Orientation.signs 3 0x712072507230))).map Grid.toRows)
private def box30328_26_gram91_run0 : Option (Grid 12) := box30328_26_gram91_run0Rows.map Grid.ofRows
private theorem box30328_26_gram91_run0_eq : (box30328_26_gram87_right.bind (run row30328Orientation.signs 3 0x712072507230)) = box30328_26_gram91_run0 := by decide +kernel

private theorem box30328_26_gram91_run : box30328_26_gram87_right.bind (run row30328Orientation.signs 3 0x712072507230) = box30328_26_gram91_run0 :=
  box30328_26_gram91_run0_eq

private def box30328_26_gram91_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram91_run0 0 0 5 7 (-147645824329605) false).map Grid.toRows)
private def box30328_26_gram91_left : Option (Grid 12) := box30328_26_gram91_leftRows.map Grid.ofRows
private theorem box30328_26_gram91_left_eq : splitChild? row30328Orientation.signs box30328_26_gram91_run0 0 0 5 7 (-147645824329605) false = box30328_26_gram91_left := by decide +kernel

private def box30328_26_gram91_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram91_run0 0 0 5 7 (-147645824329605) true).map Grid.toRows)
private def box30328_26_gram91_right : Option (Grid 12) := box30328_26_gram91_rightRows.map Grid.ofRows
private theorem box30328_26_gram91_right_eq : splitChild? row30328Orientation.signs box30328_26_gram91_run0 0 0 5 7 (-147645824329605) true = box30328_26_gram91_right := by decide +kernel

private def box30328_26_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram91_left.bind (run row30328Orientation.signs 10 0x72a0a0b771a5a072b052a05172b5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_26_gram92_run0 : Option (Grid 12) := box30328_26_gram92_run0Rows.map Grid.ofRows
private theorem box30328_26_gram92_run0_eq : (box30328_26_gram91_left.bind (run row30328Orientation.signs 10 0x72a0a0b771a5a072b052a05172b5a1b5b2a5ba75)) = box30328_26_gram92_run0 := by decide +kernel

private theorem box30328_26_gram92_run : box30328_26_gram91_left.bind (run row30328Orientation.signs 10 0x72a0a0b771a5a072b052a05172b5a1b5b2a5ba75) = box30328_26_gram92_run0 :=
  box30328_26_gram92_run0_eq

private def box30328_26_gram92_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram92_run0 0 0 0 5 (106910469005980) false).map Grid.toRows)
private def box30328_26_gram92_left : Option (Grid 12) := box30328_26_gram92_leftRows.map Grid.ofRows
private theorem box30328_26_gram92_left_eq : splitChild? row30328Orientation.signs box30328_26_gram92_run0 0 0 0 5 (106910469005980) false = box30328_26_gram92_left := by decide +kernel

private def box30328_26_gram92_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram92_run0 0 0 0 5 (106910469005980) true).map Grid.toRows)
private def box30328_26_gram92_right : Option (Grid 12) := box30328_26_gram92_rightRows.map Grid.ofRows
private theorem box30328_26_gram92_right_eq : splitChild? row30328Orientation.signs box30328_26_gram92_run0 0 0 0 5 (106910469005980) true = box30328_26_gram92_right := by decide +kernel

private def box30328_26_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram92_left.bind (run row30328Orientation.signs 12 0x50717150712072b5b275b271721071a5a1b7712072102150))).map Grid.toRows)
private def box30328_26_gram93_run0 : Option (Grid 12) := box30328_26_gram93_run0Rows.map Grid.ofRows
private theorem box30328_26_gram93_run0_eq : (box30328_26_gram92_left.bind (run row30328Orientation.signs 12 0x50717150712072b5b275b271721071a5a1b7712072102150)) = box30328_26_gram93_run0 := by decide +kernel

private theorem box30328_26_gram93_run : box30328_26_gram92_left.bind (run row30328Orientation.signs 12 0x50717150712072b5b275b271721071a5a1b7712072102150) = box30328_26_gram93_run0 :=
  box30328_26_gram93_run0_eq

def box30328_26_gram93 : Tree 12 := .close 12 0x50717150712072b5b275b271721071a5a1b7712072102150
private theorem box30328_26_gram93_checked : box30328_26_gram93.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram92_left = true :=
  Tree.checkToFrom_close_eq box30328_26_gram93_run (by decide +kernel)

private def box30328_26_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram92_right.bind (run row30328Orientation.signs 5 0x721071a5a1b771202150))).map Grid.toRows)
private def box30328_26_gram94_run0 : Option (Grid 12) := box30328_26_gram94_run0Rows.map Grid.ofRows
private theorem box30328_26_gram94_run0_eq : (box30328_26_gram92_right.bind (run row30328Orientation.signs 5 0x721071a5a1b771202150)) = box30328_26_gram94_run0 := by decide +kernel

private theorem box30328_26_gram94_run : box30328_26_gram92_right.bind (run row30328Orientation.signs 5 0x721071a5a1b771202150) = box30328_26_gram94_run0 :=
  box30328_26_gram94_run0_eq

private def box30328_26_gram94_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram94_run0 0 0 0 7 (106910469005980) false).map Grid.toRows)
private def box30328_26_gram94_left : Option (Grid 12) := box30328_26_gram94_leftRows.map Grid.ofRows
private theorem box30328_26_gram94_left_eq : splitChild? row30328Orientation.signs box30328_26_gram94_run0 0 0 0 7 (106910469005980) false = box30328_26_gram94_left := by decide +kernel

private def box30328_26_gram94_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram94_run0 0 0 0 7 (106910469005980) true).map Grid.toRows)
private def box30328_26_gram94_right : Option (Grid 12) := box30328_26_gram94_rightRows.map Grid.ofRows
private theorem box30328_26_gram94_right_eq : splitChild? row30328Orientation.signs box30328_26_gram94_run0 0 0 0 7 (106910469005980) true = box30328_26_gram94_right := by decide +kernel

private def box30328_26_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram94_left.bind (run row30328Orientation.signs 3 0x517071507120))).map Grid.toRows)
private def box30328_26_gram95_run0 : Option (Grid 12) := box30328_26_gram95_run0Rows.map Grid.ofRows
private theorem box30328_26_gram95_run0_eq : (box30328_26_gram94_left.bind (run row30328Orientation.signs 3 0x517071507120)) = box30328_26_gram95_run0 := by decide +kernel

private theorem box30328_26_gram95_run : box30328_26_gram94_left.bind (run row30328Orientation.signs 3 0x517071507120) = box30328_26_gram95_run0 :=
  box30328_26_gram95_run0_eq

def box30328_26_gram95 : Tree 12 := .close 3 0x517071507120
private theorem box30328_26_gram95_checked : box30328_26_gram95.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram94_left = true :=
  Tree.checkToFrom_close_eq box30328_26_gram95_run (by decide +kernel)

private def box30328_26_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram94_right.bind (run row30328Orientation.signs 13 0x70a5a075a07250717251a0517150a120712071a5a172a0727230))).map Grid.toRows)
private def box30328_26_gram96_run0 : Option (Grid 12) := box30328_26_gram96_run0Rows.map Grid.ofRows
private theorem box30328_26_gram96_run0_eq : (box30328_26_gram94_right.bind (run row30328Orientation.signs 13 0x70a5a075a07250717251a0517150a120712071a5a172a0727230)) = box30328_26_gram96_run0 := by decide +kernel

private theorem box30328_26_gram96_run : box30328_26_gram94_right.bind (run row30328Orientation.signs 13 0x70a5a075a07250717251a0517150a120712071a5a172a0727230) = box30328_26_gram96_run0 :=
  box30328_26_gram96_run0_eq

def box30328_26_gram96 : Tree 12 := .close 13 0x70a5a075a07250717251a0517150a120712071a5a172a0727230
private theorem box30328_26_gram96_checked : box30328_26_gram96.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram94_right = true :=
  Tree.checkToFrom_close_eq box30328_26_gram96_run (by decide +kernel)

def box30328_26_gram94 : Tree 12 := .split 5 0x721071a5a1b771202150 0 7 (106910469005980) box30328_26_gram95 box30328_26_gram96
private theorem box30328_26_gram94_checked : box30328_26_gram94.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram92_right = true :=
  Tree.checkToFrom_split_eq box30328_26_gram94_run box30328_26_gram94_left_eq box30328_26_gram94_right_eq box30328_26_gram95_checked box30328_26_gram96_checked

def box30328_26_gram92 : Tree 12 := .split 10 0x72a0a0b771a5a072b052a05172b5a1b5b2a5ba75 0 5 (106910469005980) box30328_26_gram93 box30328_26_gram94
private theorem box30328_26_gram92_checked : box30328_26_gram92.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram91_left = true :=
  Tree.checkToFrom_split_eq box30328_26_gram92_run box30328_26_gram92_left_eq box30328_26_gram92_right_eq box30328_26_gram93_checked box30328_26_gram94_checked

private def box30328_26_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram91_right.bind (run row30328Orientation.signs 12 0xb0755072b0527250b2107210b0a771a5a051a1b771a5ba75))).map Grid.toRows)
private def box30328_26_gram97_run0 : Option (Grid 12) := box30328_26_gram97_run0Rows.map Grid.ofRows
private theorem box30328_26_gram97_run0_eq : (box30328_26_gram91_right.bind (run row30328Orientation.signs 12 0xb0755072b0527250b2107210b0a771a5a051a1b771a5ba75)) = box30328_26_gram97_run0 := by decide +kernel

private theorem box30328_26_gram97_run : box30328_26_gram91_right.bind (run row30328Orientation.signs 12 0xb0755072b0527250b2107210b0a771a5a051a1b771a5ba75) = box30328_26_gram97_run0 :=
  box30328_26_gram97_run0_eq

def box30328_26_gram97 : Tree 12 := .close 12 0xb0755072b0527250b2107210b0a771a5a051a1b771a5ba75
private theorem box30328_26_gram97_checked : box30328_26_gram97.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram91_right = true :=
  Tree.checkToFrom_close_eq box30328_26_gram97_run (by decide +kernel)

def box30328_26_gram91 : Tree 12 := .split 3 0x712072507230 5 7 (-147645824329605) box30328_26_gram92 box30328_26_gram97
private theorem box30328_26_gram91_checked : box30328_26_gram91.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram87_right = true :=
  Tree.checkToFrom_split_eq box30328_26_gram91_run box30328_26_gram91_left_eq box30328_26_gram91_right_eq box30328_26_gram92_checked box30328_26_gram97_checked

def box30328_26_gram87 : Tree 12 := .split 1 0x2150 0 7 (95592158019744) box30328_26_gram88 box30328_26_gram91
private theorem box30328_26_gram87_checked : box30328_26_gram87.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram79_right = true :=
  Tree.checkToFrom_split_eq box30328_26_gram87_run box30328_26_gram87_left_eq box30328_26_gram87_right_eq box30328_26_gram88_checked box30328_26_gram91_checked

def box30328_26_gram79 : Tree 12 := .split 2 0xa1b5ba75 0 5 (95592158019744) box30328_26_gram80 box30328_26_gram87
theorem box30328_26_gram79_checked : box30328_26_gram79.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram13_right = true :=
  Tree.checkToFrom_split_eq box30328_26_gram79_run box30328_26_gram79_left_eq box30328_26_gram79_right_eq box30328_26_gram80_checked box30328_26_gram87_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
