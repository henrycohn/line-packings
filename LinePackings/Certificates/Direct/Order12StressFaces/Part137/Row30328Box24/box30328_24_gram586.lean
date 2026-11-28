module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box24.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box24.Bounds

/-! # Gram checks for row 30328 on coherence interval 24

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_24_gram586_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram520_right.bind (run row30328Orientation.signs 1 0x65a7))).map Grid.toRows)
private def box30328_24_gram586_run0 : Option (Grid 12) := box30328_24_gram586_run0Rows.map Grid.ofRows
private theorem box30328_24_gram586_run0_eq : (box30328_24_gram520_right.bind (run row30328Orientation.signs 1 0x65a7)) = box30328_24_gram586_run0 := by decide +kernel

private theorem box30328_24_gram586_run : box30328_24_gram520_right.bind (run row30328Orientation.signs 1 0x65a7) = box30328_24_gram586_run0 :=
  box30328_24_gram586_run0_eq

private def box30328_24_gram586_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram586_run0 0 0 0 5 (162951414352494) false).map Grid.toRows)
private def box30328_24_gram586_left : Option (Grid 12) := box30328_24_gram586_leftRows.map Grid.ofRows
private theorem box30328_24_gram586_left_eq : splitChild? row30328Orientation.signs box30328_24_gram586_run0 0 0 0 5 (162951414352494) false = box30328_24_gram586_left := by decide +kernel

private def box30328_24_gram586_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram586_run0 0 0 0 5 (162951414352494) true).map Grid.toRows)
private def box30328_24_gram586_right : Option (Grid 12) := box30328_24_gram586_rightRows.map Grid.ofRows
private theorem box30328_24_gram586_right_eq : splitChild? row30328Orientation.signs box30328_24_gram586_run0 0 0 0 5 (162951414352494) true = box30328_24_gram586_right := by decide +kernel

private theorem box30328_24_gram587_run : box30328_24_gram586_left.bind (run row30328Orientation.signs 0 0x0) = box30328_24_gram586_left :=
  run_from_zero row30328Orientation.signs 0 box30328_24_gram586_left

private def box30328_24_gram587_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram586_left 0 0 0 7 (162951414352494) false).map Grid.toRows)
private def box30328_24_gram587_left : Option (Grid 12) := box30328_24_gram587_leftRows.map Grid.ofRows
private theorem box30328_24_gram587_left_eq : splitChild? row30328Orientation.signs box30328_24_gram586_left 0 0 0 7 (162951414352494) false = box30328_24_gram587_left := by decide +kernel

private def box30328_24_gram587_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram586_left 0 0 0 7 (162951414352494) true).map Grid.toRows)
private def box30328_24_gram587_right : Option (Grid 12) := box30328_24_gram587_rightRows.map Grid.ofRows
private theorem box30328_24_gram587_right_eq : splitChild? row30328Orientation.signs box30328_24_gram586_left 0 0 0 7 (162951414352494) true = box30328_24_gram587_right := by decide +kernel

private theorem box30328_24_gram588_run : box30328_24_gram587_left.bind (run row30328Orientation.signs 0 0x0) = box30328_24_gram587_left :=
  run_from_zero row30328Orientation.signs 0 box30328_24_gram587_left

private def box30328_24_gram588_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram587_left 0 0 5 7 (-87830858226638) false).map Grid.toRows)
private def box30328_24_gram588_left : Option (Grid 12) := box30328_24_gram588_leftRows.map Grid.ofRows
private theorem box30328_24_gram588_left_eq : splitChild? row30328Orientation.signs box30328_24_gram587_left 0 0 5 7 (-87830858226638) false = box30328_24_gram588_left := by decide +kernel

private def box30328_24_gram588_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram587_left 0 0 5 7 (-87830858226638) true).map Grid.toRows)
private def box30328_24_gram588_right : Option (Grid 12) := box30328_24_gram588_rightRows.map Grid.ofRows
private theorem box30328_24_gram588_right_eq : splitChild? row30328Orientation.signs box30328_24_gram587_left 0 0 5 7 (-87830858226638) true = box30328_24_gram588_right := by decide +kernel

private def box30328_24_gram589_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram588_left.bind (run row30328Orientation.signs 8 0x8073b2a687656052a6b765b7b3a7ba75))).map Grid.toRows)
private def box30328_24_gram589_run0 : Option (Grid 12) := box30328_24_gram589_run0Rows.map Grid.ofRows
private theorem box30328_24_gram589_run0_eq : (box30328_24_gram588_left.bind (run row30328Orientation.signs 8 0x8073b2a687656052a6b765b7b3a7ba75)) = box30328_24_gram589_run0 := by decide +kernel

private theorem box30328_24_gram589_run : box30328_24_gram588_left.bind (run row30328Orientation.signs 8 0x8073b2a687656052a6b765b7b3a7ba75) = box30328_24_gram589_run0 :=
  box30328_24_gram589_run0_eq

private def box30328_24_gram589_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram589_run0 0 0 0 5 (140224205541154) false).map Grid.toRows)
private def box30328_24_gram589_left : Option (Grid 12) := box30328_24_gram589_leftRows.map Grid.ofRows
private theorem box30328_24_gram589_left_eq : splitChild? row30328Orientation.signs box30328_24_gram589_run0 0 0 0 5 (140224205541154) false = box30328_24_gram589_left := by decide +kernel

private def box30328_24_gram589_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram589_run0 0 0 0 5 (140224205541154) true).map Grid.toRows)
private def box30328_24_gram589_right : Option (Grid 12) := box30328_24_gram589_rightRows.map Grid.ofRows
private theorem box30328_24_gram589_right_eq : splitChild? row30328Orientation.signs box30328_24_gram589_run0 0 0 0 5 (140224205541154) true = box30328_24_gram589_right := by decide +kernel

private def box30328_24_gram590_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram589_left.bind (run row30328Orientation.signs 2 0x82b68650))).map Grid.toRows)
private def box30328_24_gram590_run0 : Option (Grid 12) := box30328_24_gram590_run0Rows.map Grid.ofRows
private theorem box30328_24_gram590_run0_eq : (box30328_24_gram589_left.bind (run row30328Orientation.signs 2 0x82b68650)) = box30328_24_gram590_run0 := by decide +kernel

private theorem box30328_24_gram590_run : box30328_24_gram589_left.bind (run row30328Orientation.signs 2 0x82b68650) = box30328_24_gram590_run0 :=
  box30328_24_gram590_run0_eq

private def box30328_24_gram590_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram590_run0 0 0 0 7 (140224205541154) false).map Grid.toRows)
private def box30328_24_gram590_left : Option (Grid 12) := box30328_24_gram590_leftRows.map Grid.ofRows
private theorem box30328_24_gram590_left_eq : splitChild? row30328Orientation.signs box30328_24_gram590_run0 0 0 0 7 (140224205541154) false = box30328_24_gram590_left := by decide +kernel

private def box30328_24_gram590_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram590_run0 0 0 0 7 (140224205541154) true).map Grid.toRows)
private def box30328_24_gram590_right : Option (Grid 12) := box30328_24_gram590_rightRows.map Grid.ofRows
private theorem box30328_24_gram590_right_eq : splitChild? row30328Orientation.signs box30328_24_gram590_run0 0 0 0 7 (140224205541154) true = box30328_24_gram590_right := by decide +kernel

private def box30328_24_gram591_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram590_left.bind (run row30328Orientation.signs 17 0x763063b8b38786756052873065878052873082b68675805282508730805282303270))).map Grid.toRows)
private def box30328_24_gram591_run0 : Option (Grid 12) := box30328_24_gram591_run0Rows.map Grid.ofRows
private theorem box30328_24_gram591_run0_eq : (box30328_24_gram590_left.bind (run row30328Orientation.signs 17 0x763063b8b38786756052873065878052873082b68675805282508730805282303270)) = box30328_24_gram591_run0 := by decide +kernel

private theorem box30328_24_gram591_run : box30328_24_gram590_left.bind (run row30328Orientation.signs 17 0x763063b8b38786756052873065878052873082b68675805282508730805282303270) = box30328_24_gram591_run0 :=
  box30328_24_gram591_run0_eq

def box30328_24_gram591 : Tree 12 := .close 17 0x763063b8b38786756052873065878052873082b68675805282508730805282303270
private theorem box30328_24_gram591_checked : box30328_24_gram591.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram590_left = true :=
  Tree.checkToFrom_close_eq box30328_24_gram591_run (by decide +kernel)

private def box30328_24_gram592_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram590_right.bind (run row30328Orientation.signs 19 0x763063b860b8b3878675b0528052873082b6805286508250b0a78273a0738073a07232707230))).map Grid.toRows)
private def box30328_24_gram592_run0 : Option (Grid 12) := box30328_24_gram592_run0Rows.map Grid.ofRows
private theorem box30328_24_gram592_run0_eq : (box30328_24_gram590_right.bind (run row30328Orientation.signs 19 0x763063b860b8b3878675b0528052873082b6805286508250b0a78273a0738073a07232707230)) = box30328_24_gram592_run0 := by decide +kernel

private theorem box30328_24_gram592_run : box30328_24_gram590_right.bind (run row30328Orientation.signs 19 0x763063b860b8b3878675b0528052873082b6805286508250b0a78273a0738073a07232707230) = box30328_24_gram592_run0 :=
  box30328_24_gram592_run0_eq

def box30328_24_gram592 : Tree 12 := .close 19 0x763063b860b8b3878675b0528052873082b6805286508250b0a78273a0738073a07232707230
private theorem box30328_24_gram592_checked : box30328_24_gram592.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram590_right = true :=
  Tree.checkToFrom_close_eq box30328_24_gram592_run (by decide +kernel)

def box30328_24_gram590 : Tree 12 := .split 2 0x82b68650 0 7 (140224205541154) box30328_24_gram591 box30328_24_gram592
private theorem box30328_24_gram590_checked : box30328_24_gram590.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram589_left = true :=
  Tree.checkToFrom_split_eq box30328_24_gram590_run box30328_24_gram590_left_eq box30328_24_gram590_right_eq box30328_24_gram591_checked box30328_24_gram592_checked

private def box30328_24_gram593_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram589_right.bind (run row30328Orientation.signs 3 0x82b686506052))).map Grid.toRows)
private def box30328_24_gram593_run0 : Option (Grid 12) := box30328_24_gram593_run0Rows.map Grid.ofRows
private theorem box30328_24_gram593_run0_eq : (box30328_24_gram589_right.bind (run row30328Orientation.signs 3 0x82b686506052)) = box30328_24_gram593_run0 := by decide +kernel

private theorem box30328_24_gram593_run : box30328_24_gram589_right.bind (run row30328Orientation.signs 3 0x82b686506052) = box30328_24_gram593_run0 :=
  box30328_24_gram593_run0_eq

private def box30328_24_gram593_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram593_run0 0 0 0 7 (140224205541154) false).map Grid.toRows)
private def box30328_24_gram593_left : Option (Grid 12) := box30328_24_gram593_leftRows.map Grid.ofRows
private theorem box30328_24_gram593_left_eq : splitChild? row30328Orientation.signs box30328_24_gram593_run0 0 0 0 7 (140224205541154) false = box30328_24_gram593_left := by decide +kernel

private def box30328_24_gram593_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram593_run0 0 0 0 7 (140224205541154) true).map Grid.toRows)
private def box30328_24_gram593_right : Option (Grid 12) := box30328_24_gram593_rightRows.map Grid.ofRows
private theorem box30328_24_gram593_right_eq : splitChild? row30328Orientation.signs box30328_24_gram593_run0 0 0 0 7 (140224205541154) true = box30328_24_gram593_right := by decide +kernel

private def box30328_24_gram594_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram593_left.bind (run row30328Orientation.signs 8 0x763063b8b38786758730805282303270))).map Grid.toRows)
private def box30328_24_gram594_run0 : Option (Grid 12) := box30328_24_gram594_run0Rows.map Grid.ofRows
private theorem box30328_24_gram594_run0_eq : (box30328_24_gram593_left.bind (run row30328Orientation.signs 8 0x763063b8b38786758730805282303270)) = box30328_24_gram594_run0 := by decide +kernel

private theorem box30328_24_gram594_run : box30328_24_gram593_left.bind (run row30328Orientation.signs 8 0x763063b8b38786758730805282303270) = box30328_24_gram594_run0 :=
  box30328_24_gram594_run0_eq

def box30328_24_gram594 : Tree 12 := .close 8 0x763063b8b38786758730805282303270
private theorem box30328_24_gram594_checked : box30328_24_gram594.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram593_left = true :=
  Tree.checkToFrom_close_eq box30328_24_gram594_run (by decide +kernel)

private def box30328_24_gram595_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram593_right.bind (run row30328Orientation.signs 18 0x76858730652060b8b0528052865082508230b0a782b6b2a6a0738073a672a07232707230))).map Grid.toRows)
private def box30328_24_gram595_run0 : Option (Grid 12) := box30328_24_gram595_run0Rows.map Grid.ofRows
private theorem box30328_24_gram595_run0_eq : (box30328_24_gram593_right.bind (run row30328Orientation.signs 18 0x76858730652060b8b0528052865082508230b0a782b6b2a6a0738073a672a07232707230)) = box30328_24_gram595_run0 := by decide +kernel

private theorem box30328_24_gram595_run : box30328_24_gram593_right.bind (run row30328Orientation.signs 18 0x76858730652060b8b0528052865082508230b0a782b6b2a6a0738073a672a07232707230) = box30328_24_gram595_run0 :=
  box30328_24_gram595_run0_eq

def box30328_24_gram595 : Tree 12 := .close 18 0x76858730652060b8b0528052865082508230b0a782b6b2a6a0738073a672a07232707230
private theorem box30328_24_gram595_checked : box30328_24_gram595.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram593_right = true :=
  Tree.checkToFrom_close_eq box30328_24_gram595_run (by decide +kernel)

def box30328_24_gram593 : Tree 12 := .split 3 0x82b686506052 0 7 (140224205541154) box30328_24_gram594 box30328_24_gram595
private theorem box30328_24_gram593_checked : box30328_24_gram593.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram589_right = true :=
  Tree.checkToFrom_split_eq box30328_24_gram593_run box30328_24_gram593_left_eq box30328_24_gram593_right_eq box30328_24_gram594_checked box30328_24_gram595_checked

def box30328_24_gram589 : Tree 12 := .split 8 0x8073b2a687656052a6b765b7b3a7ba75 0 5 (140224205541154) box30328_24_gram590 box30328_24_gram593
private theorem box30328_24_gram589_checked : box30328_24_gram589.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram588_left = true :=
  Tree.checkToFrom_split_eq box30328_24_gram589_run box30328_24_gram589_left_eq box30328_24_gram589_right_eq box30328_24_gram590_checked box30328_24_gram593_checked

private def box30328_24_gram596_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram588_right.bind (run row30328Orientation.signs 2 0xb0a6ba75))).map Grid.toRows)
private def box30328_24_gram596_run0 : Option (Grid 12) := box30328_24_gram596_run0Rows.map Grid.ofRows
private theorem box30328_24_gram596_run0_eq : (box30328_24_gram588_right.bind (run row30328Orientation.signs 2 0xb0a6ba75)) = box30328_24_gram596_run0 := by decide +kernel

private theorem box30328_24_gram596_run : box30328_24_gram588_right.bind (run row30328Orientation.signs 2 0xb0a6ba75) = box30328_24_gram596_run0 :=
  box30328_24_gram596_run0_eq

def box30328_24_gram596 : Tree 12 := .close 2 0xb0a6ba75
private theorem box30328_24_gram596_checked : box30328_24_gram596.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram588_right = true :=
  Tree.checkToFrom_close_eq box30328_24_gram596_run (by decide +kernel)

def box30328_24_gram588 : Tree 12 := .split 0 0x0 5 7 (-87830858226638) box30328_24_gram589 box30328_24_gram596
private theorem box30328_24_gram588_checked : box30328_24_gram588.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram587_left = true :=
  Tree.checkToFrom_split_eq box30328_24_gram588_run box30328_24_gram588_left_eq box30328_24_gram588_right_eq box30328_24_gram589_checked box30328_24_gram596_checked

private def box30328_24_gram597_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram587_right.bind (run row30328Orientation.signs 7 0x723032a772a6a672a37232707230))).map Grid.toRows)
private def box30328_24_gram597_run0 : Option (Grid 12) := box30328_24_gram597_run0Rows.map Grid.ofRows
private theorem box30328_24_gram597_run0_eq : (box30328_24_gram587_right.bind (run row30328Orientation.signs 7 0x723032a772a6a672a37232707230)) = box30328_24_gram597_run0 := by decide +kernel

private theorem box30328_24_gram597_run : box30328_24_gram587_right.bind (run row30328Orientation.signs 7 0x723032a772a6a672a37232707230) = box30328_24_gram597_run0 :=
  box30328_24_gram597_run0_eq

def box30328_24_gram597 : Tree 12 := .close 7 0x723032a772a6a672a37232707230
private theorem box30328_24_gram597_checked : box30328_24_gram597.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram587_right = true :=
  Tree.checkToFrom_close_eq box30328_24_gram597_run (by decide +kernel)

def box30328_24_gram587 : Tree 12 := .split 0 0x0 0 7 (162951414352494) box30328_24_gram588 box30328_24_gram597
private theorem box30328_24_gram587_checked : box30328_24_gram587.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram586_left = true :=
  Tree.checkToFrom_split_eq box30328_24_gram587_run box30328_24_gram587_left_eq box30328_24_gram587_right_eq box30328_24_gram588_checked box30328_24_gram597_checked

private def box30328_24_gram598_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram586_right.bind (run row30328Orientation.signs 1 0xa052))).map Grid.toRows)
private def box30328_24_gram598_run0 : Option (Grid 12) := box30328_24_gram598_run0Rows.map Grid.ofRows
private theorem box30328_24_gram598_run0_eq : (box30328_24_gram586_right.bind (run row30328Orientation.signs 1 0xa052)) = box30328_24_gram598_run0 := by decide +kernel

private theorem box30328_24_gram598_run : box30328_24_gram586_right.bind (run row30328Orientation.signs 1 0xa052) = box30328_24_gram598_run0 :=
  box30328_24_gram598_run0_eq

private def box30328_24_gram598_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram598_run0 0 0 0 7 (162951414352494) false).map Grid.toRows)
private def box30328_24_gram598_left : Option (Grid 12) := box30328_24_gram598_leftRows.map Grid.ofRows
private theorem box30328_24_gram598_left_eq : splitChild? row30328Orientation.signs box30328_24_gram598_run0 0 0 0 7 (162951414352494) false = box30328_24_gram598_left := by decide +kernel

private def box30328_24_gram598_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram598_run0 0 0 0 7 (162951414352494) true).map Grid.toRows)
private def box30328_24_gram598_right : Option (Grid 12) := box30328_24_gram598_rightRows.map Grid.ofRows
private theorem box30328_24_gram598_right_eq : splitChild? row30328Orientation.signs box30328_24_gram598_run0 0 0 0 7 (162951414352494) true = box30328_24_gram598_right := by decide +kernel

private theorem box30328_24_gram599_run : box30328_24_gram598_left.bind (run row30328Orientation.signs 0 0x0) = box30328_24_gram598_left :=
  run_from_zero row30328Orientation.signs 0 box30328_24_gram598_left

private def box30328_24_gram599_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram598_left 0 0 5 7 (-87830858226638) false).map Grid.toRows)
private def box30328_24_gram599_left : Option (Grid 12) := box30328_24_gram599_leftRows.map Grid.ofRows
private theorem box30328_24_gram599_left_eq : splitChild? row30328Orientation.signs box30328_24_gram598_left 0 0 5 7 (-87830858226638) false = box30328_24_gram599_left := by decide +kernel

private def box30328_24_gram599_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram598_left 0 0 5 7 (-87830858226638) true).map Grid.toRows)
private def box30328_24_gram599_right : Option (Grid 12) := box30328_24_gram599_rightRows.map Grid.ofRows
private theorem box30328_24_gram599_right_eq : splitChild? row30328Orientation.signs box30328_24_gram598_left 0 0 5 7 (-87830858226638) true = box30328_24_gram599_right := by decide +kernel

private def box30328_24_gram600_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram599_left.bind (run row30328Orientation.signs 10 0x80733270b2a6867587656052a6b765b7b3a7ba75))).map Grid.toRows)
private def box30328_24_gram600_run0 : Option (Grid 12) := box30328_24_gram600_run0Rows.map Grid.ofRows
private theorem box30328_24_gram600_run0_eq : (box30328_24_gram599_left.bind (run row30328Orientation.signs 10 0x80733270b2a6867587656052a6b765b7b3a7ba75)) = box30328_24_gram600_run0 := by decide +kernel

private theorem box30328_24_gram600_run : box30328_24_gram599_left.bind (run row30328Orientation.signs 10 0x80733270b2a6867587656052a6b765b7b3a7ba75) = box30328_24_gram600_run0 :=
  box30328_24_gram600_run0_eq

private def box30328_24_gram600_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram600_run0 0 0 0 5 (185678623163833) false).map Grid.toRows)
private def box30328_24_gram600_left : Option (Grid 12) := box30328_24_gram600_leftRows.map Grid.ofRows
private theorem box30328_24_gram600_left_eq : splitChild? row30328Orientation.signs box30328_24_gram600_run0 0 0 0 5 (185678623163833) false = box30328_24_gram600_left := by decide +kernel

private def box30328_24_gram600_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram600_run0 0 0 0 5 (185678623163833) true).map Grid.toRows)
private def box30328_24_gram600_right : Option (Grid 12) := box30328_24_gram600_rightRows.map Grid.ofRows
private theorem box30328_24_gram600_right_eq : splitChild? row30328Orientation.signs box30328_24_gram600_run0 0 0 0 5 (185678623163833) true = box30328_24_gram600_right := by decide +kernel

private def box30328_24_gram601_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram600_left.bind (run row30328Orientation.signs 1 0x6052))).map Grid.toRows)
private def box30328_24_gram601_run0 : Option (Grid 12) := box30328_24_gram601_run0Rows.map Grid.ofRows
private theorem box30328_24_gram601_run0_eq : (box30328_24_gram600_left.bind (run row30328Orientation.signs 1 0x6052)) = box30328_24_gram601_run0 := by decide +kernel

private theorem box30328_24_gram601_run : box30328_24_gram600_left.bind (run row30328Orientation.signs 1 0x6052) = box30328_24_gram601_run0 :=
  box30328_24_gram601_run0_eq

private def box30328_24_gram601_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram601_run0 0 0 0 7 (140224205541154) false).map Grid.toRows)
private def box30328_24_gram601_left : Option (Grid 12) := box30328_24_gram601_leftRows.map Grid.ofRows
private theorem box30328_24_gram601_left_eq : splitChild? row30328Orientation.signs box30328_24_gram601_run0 0 0 0 7 (140224205541154) false = box30328_24_gram601_left := by decide +kernel

private def box30328_24_gram601_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram601_run0 0 0 0 7 (140224205541154) true).map Grid.toRows)
private def box30328_24_gram601_right : Option (Grid 12) := box30328_24_gram601_rightRows.map Grid.ofRows
private theorem box30328_24_gram601_right_eq : splitChild? row30328Orientation.signs box30328_24_gram601_run0 0 0 0 7 (140224205541154) true = box30328_24_gram601_right := by decide +kernel

private def box30328_24_gram602_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram601_left.bind (run row30328Orientation.signs 17 0x873080b68765b0656073b0626052652063b8b3768673607363b8b376637063723270))).map Grid.toRows)
private def box30328_24_gram602_run0 : Option (Grid 12) := box30328_24_gram602_run0Rows.map Grid.ofRows
private theorem box30328_24_gram602_run0_eq : (box30328_24_gram601_left.bind (run row30328Orientation.signs 17 0x873080b68765b0656073b0626052652063b8b3768673607363b8b376637063723270)) = box30328_24_gram602_run0 := by decide +kernel

private theorem box30328_24_gram602_run : box30328_24_gram601_left.bind (run row30328Orientation.signs 17 0x873080b68765b0656073b0626052652063b8b3768673607363b8b376637063723270) = box30328_24_gram602_run0 :=
  box30328_24_gram602_run0_eq

def box30328_24_gram602 : Tree 12 := .close 17 0x873080b68765b0656073b0626052652063b8b3768673607363b8b376637063723270
private theorem box30328_24_gram602_checked : box30328_24_gram602.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram601_left = true :=
  Tree.checkToFrom_close_eq box30328_24_gram602_run (by decide +kernel)

private def box30328_24_gram603_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram601_right.bind (run row30328Orientation.signs 23 0x8073805287a0a860a850a83082b6b2a686758765a672a3728052605265a082508730823082b6a073807332707230))).map Grid.toRows)
private def box30328_24_gram603_run0 : Option (Grid 12) := box30328_24_gram603_run0Rows.map Grid.ofRows
private theorem box30328_24_gram603_run0_eq : (box30328_24_gram601_right.bind (run row30328Orientation.signs 23 0x8073805287a0a860a850a83082b6b2a686758765a672a3728052605265a082508730823082b6a073807332707230)) = box30328_24_gram603_run0 := by decide +kernel

private theorem box30328_24_gram603_run : box30328_24_gram601_right.bind (run row30328Orientation.signs 23 0x8073805287a0a860a850a83082b6b2a686758765a672a3728052605265a082508730823082b6a073807332707230) = box30328_24_gram603_run0 :=
  box30328_24_gram603_run0_eq

def box30328_24_gram603 : Tree 12 := .close 23 0x8073805287a0a860a850a83082b6b2a686758765a672a3728052605265a082508730823082b6a073807332707230
private theorem box30328_24_gram603_checked : box30328_24_gram603.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram601_right = true :=
  Tree.checkToFrom_close_eq box30328_24_gram603_run (by decide +kernel)

def box30328_24_gram601 : Tree 12 := .split 1 0x6052 0 7 (140224205541154) box30328_24_gram602 box30328_24_gram603
private theorem box30328_24_gram601_checked : box30328_24_gram601.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram600_left = true :=
  Tree.checkToFrom_split_eq box30328_24_gram601_run box30328_24_gram601_left_eq box30328_24_gram601_right_eq box30328_24_gram602_checked box30328_24_gram603_checked

private def box30328_24_gram604_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram600_right.bind (run row30328Orientation.signs 32 0x652065876073873063b8b38786756372805232a08730a3b7b38782b6867580528250873082b6867580738052873082b686758765805265a08250873080738052825082b6867587658073605265a082a08230a8b787658073605265a08765605265a0a052))).map Grid.toRows)
private def box30328_24_gram604_run0 : Option (Grid 12) := box30328_24_gram604_run0Rows.map Grid.ofRows
private theorem box30328_24_gram604_run0_eq : (box30328_24_gram600_right.bind (run row30328Orientation.signs 32 0x652065876073873063b8b38786756372805232a08730a3b7b38782b6867580528250873082b6867580738052873082b686758765805265a08250873080738052825082b6867587658073605265a082a08230a8b787658073605265a08765605265a0a052)) = box30328_24_gram604_run0 := by decide +kernel

private def box30328_24_gram604_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram604_run0.bind (run row30328Orientation.signs 18 0x652065876073873063b8b38786756372805232a08730a3b7b38782b68675805282508730))).map Grid.toRows)
private def box30328_24_gram604_run32 : Option (Grid 12) := box30328_24_gram604_run32Rows.map Grid.ofRows
private theorem box30328_24_gram604_run32_eq : (box30328_24_gram604_run0.bind (run row30328Orientation.signs 18 0x652065876073873063b8b38786756372805232a08730a3b7b38782b68675805282508730)) = box30328_24_gram604_run32 := by decide +kernel

private theorem box30328_24_gram604_run : box30328_24_gram600_right.bind (run row30328Orientation.signs 50 0x652065876073873063b8b38786756372805232a08730a3b7b38782b6867580528250873082b6867580738052873082b686758765805265a08250873080738052825082b6867587658073605265a082a08230a8b787658073605265a08765605265a0a052) = box30328_24_gram604_run32 :=
  run_from_eq row30328Orientation.signs 32 18 0x652065876073873063b8b38786756372805232a08730a3b7b38782b6867580528250873082b6867580738052873082b686758765805265a08250873080738052825082b6867587658073605265a082a08230a8b787658073605265a08765605265a0a052 box30328_24_gram604_run0_eq (box30328_24_gram604_run32_eq)

def box30328_24_gram604 : Tree 12 := .close 50 0x652065876073873063b8b38786756372805232a08730a3b7b38782b6867580528250873082b6867580738052873082b686758765805265a08250873080738052825082b6867587658073605265a082a08230a8b787658073605265a08765605265a0a052
private theorem box30328_24_gram604_checked : box30328_24_gram604.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram600_right = true :=
  Tree.checkToFrom_close_eq box30328_24_gram604_run (by decide +kernel)

def box30328_24_gram600 : Tree 12 := .split 10 0x80733270b2a6867587656052a6b765b7b3a7ba75 0 5 (185678623163833) box30328_24_gram601 box30328_24_gram604
private theorem box30328_24_gram600_checked : box30328_24_gram600.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram599_left = true :=
  Tree.checkToFrom_split_eq box30328_24_gram600_run box30328_24_gram600_left_eq box30328_24_gram600_right_eq box30328_24_gram601_checked box30328_24_gram604_checked

private def box30328_24_gram605_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram599_right.bind (run row30328Orientation.signs 2 0xb0a6ba75))).map Grid.toRows)
private def box30328_24_gram605_run0 : Option (Grid 12) := box30328_24_gram605_run0Rows.map Grid.ofRows
private theorem box30328_24_gram605_run0_eq : (box30328_24_gram599_right.bind (run row30328Orientation.signs 2 0xb0a6ba75)) = box30328_24_gram605_run0 := by decide +kernel

private theorem box30328_24_gram605_run : box30328_24_gram599_right.bind (run row30328Orientation.signs 2 0xb0a6ba75) = box30328_24_gram605_run0 :=
  box30328_24_gram605_run0_eq

def box30328_24_gram605 : Tree 12 := .close 2 0xb0a6ba75
private theorem box30328_24_gram605_checked : box30328_24_gram605.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram599_right = true :=
  Tree.checkToFrom_close_eq box30328_24_gram605_run (by decide +kernel)

def box30328_24_gram599 : Tree 12 := .split 0 0x0 5 7 (-87830858226638) box30328_24_gram600 box30328_24_gram605
private theorem box30328_24_gram599_checked : box30328_24_gram599.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram598_left = true :=
  Tree.checkToFrom_split_eq box30328_24_gram599_run box30328_24_gram599_left_eq box30328_24_gram599_right_eq box30328_24_gram600_checked box30328_24_gram605_checked

private def box30328_24_gram606_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram598_right.bind (run row30328Orientation.signs 7 0x723032a772a6a672a37232707230))).map Grid.toRows)
private def box30328_24_gram606_run0 : Option (Grid 12) := box30328_24_gram606_run0Rows.map Grid.ofRows
private theorem box30328_24_gram606_run0_eq : (box30328_24_gram598_right.bind (run row30328Orientation.signs 7 0x723032a772a6a672a37232707230)) = box30328_24_gram606_run0 := by decide +kernel

private theorem box30328_24_gram606_run : box30328_24_gram598_right.bind (run row30328Orientation.signs 7 0x723032a772a6a672a37232707230) = box30328_24_gram606_run0 :=
  box30328_24_gram606_run0_eq

def box30328_24_gram606 : Tree 12 := .close 7 0x723032a772a6a672a37232707230
private theorem box30328_24_gram606_checked : box30328_24_gram606.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram598_right = true :=
  Tree.checkToFrom_close_eq box30328_24_gram606_run (by decide +kernel)

def box30328_24_gram598 : Tree 12 := .split 1 0xa052 0 7 (162951414352494) box30328_24_gram599 box30328_24_gram606
private theorem box30328_24_gram598_checked : box30328_24_gram598.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram586_right = true :=
  Tree.checkToFrom_split_eq box30328_24_gram598_run box30328_24_gram598_left_eq box30328_24_gram598_right_eq box30328_24_gram599_checked box30328_24_gram606_checked

def box30328_24_gram586 : Tree 12 := .split 1 0x65a7 0 5 (162951414352494) box30328_24_gram587 box30328_24_gram598
theorem box30328_24_gram586_checked : box30328_24_gram586.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram520_right = true :=
  Tree.checkToFrom_split_eq box30328_24_gram586_run box30328_24_gram586_left_eq box30328_24_gram586_right_eq box30328_24_gram587_checked box30328_24_gram598_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
