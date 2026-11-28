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
private def box30328_20_gram379_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram133_right.bind (run row30328Orientation.signs 2 0x65b765a7))).map Grid.toRows)
private def box30328_20_gram379_run0 : Option (Grid 12) := box30328_20_gram379_run0Rows.map Grid.ofRows
private theorem box30328_20_gram379_run0_eq : (box30328_20_gram133_right.bind (run row30328Orientation.signs 2 0x65b765a7)) = box30328_20_gram379_run0 := by decide +kernel

private theorem box30328_20_gram379_run : box30328_20_gram133_right.bind (run row30328Orientation.signs 2 0x65b765a7) = box30328_20_gram379_run0 :=
  box30328_20_gram379_run0_eq

private def box30328_20_gram379_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram379_run0 0 0 0 5 (161851649837042) false).map Grid.toRows)
private def box30328_20_gram379_left : Option (Grid 12) := box30328_20_gram379_leftRows.map Grid.ofRows
private theorem box30328_20_gram379_left_eq : splitChild? row30328Orientation.signs box30328_20_gram379_run0 0 0 0 5 (161851649837042) false = box30328_20_gram379_left := by decide +kernel

private def box30328_20_gram379_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram379_run0 0 0 0 5 (161851649837042) true).map Grid.toRows)
private def box30328_20_gram379_right : Option (Grid 12) := box30328_20_gram379_rightRows.map Grid.ofRows
private theorem box30328_20_gram379_right_eq : splitChild? row30328Orientation.signs box30328_20_gram379_run0 0 0 0 5 (161851649837042) true = box30328_20_gram379_right := by decide +kernel

private def box30328_20_gram380_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram379_left.bind (run row30328Orientation.signs 1 0x6052))).map Grid.toRows)
private def box30328_20_gram380_run0 : Option (Grid 12) := box30328_20_gram380_run0Rows.map Grid.ofRows
private theorem box30328_20_gram380_run0_eq : (box30328_20_gram379_left.bind (run row30328Orientation.signs 1 0x6052)) = box30328_20_gram380_run0 := by decide +kernel

private theorem box30328_20_gram380_run : box30328_20_gram379_left.bind (run row30328Orientation.signs 1 0x6052) = box30328_20_gram380_run0 :=
  box30328_20_gram380_run0_eq

private def box30328_20_gram380_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram380_run0 0 0 0 7 (70221029188514) false).map Grid.toRows)
private def box30328_20_gram380_left : Option (Grid 12) := box30328_20_gram380_leftRows.map Grid.ofRows
private theorem box30328_20_gram380_left_eq : splitChild? row30328Orientation.signs box30328_20_gram380_run0 0 0 0 7 (70221029188514) false = box30328_20_gram380_left := by decide +kernel

private def box30328_20_gram380_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram380_run0 0 0 0 7 (70221029188514) true).map Grid.toRows)
private def box30328_20_gram380_right : Option (Grid 12) := box30328_20_gram380_rightRows.map Grid.ofRows
private theorem box30328_20_gram380_right_eq : splitChild? row30328Orientation.signs box30328_20_gram380_run0 0 0 0 7 (70221029188514) true = box30328_20_gram380_right := by decide +kernel

private def box30328_20_gram381_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram380_left.bind (run row30328Orientation.signs 4 0x7065605265707650))).map Grid.toRows)
private def box30328_20_gram381_run0 : Option (Grid 12) := box30328_20_gram381_run0Rows.map Grid.ofRows
private theorem box30328_20_gram381_run0_eq : (box30328_20_gram380_left.bind (run row30328Orientation.signs 4 0x7065605265707650)) = box30328_20_gram381_run0 := by decide +kernel

private theorem box30328_20_gram381_run : box30328_20_gram380_left.bind (run row30328Orientation.signs 4 0x7065605265707650) = box30328_20_gram381_run0 :=
  box30328_20_gram381_run0_eq

def box30328_20_gram381 : Tree 12 := .close 4 0x7065605265707650
private theorem box30328_20_gram381_checked : box30328_20_gram381.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram380_left = true :=
  Tree.checkToFrom_close_eq box30328_20_gram381_run (by decide +kernel)

private theorem box30328_20_gram382_run : box30328_20_gram380_right.bind (run row30328Orientation.signs 0 0x0) = box30328_20_gram380_right :=
  run_from_zero row30328Orientation.signs 0 box30328_20_gram380_right

private def box30328_20_gram382_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram380_right 0 0 5 7 (-84341197657057) false).map Grid.toRows)
private def box30328_20_gram382_left : Option (Grid 12) := box30328_20_gram382_leftRows.map Grid.ofRows
private theorem box30328_20_gram382_left_eq : splitChild? row30328Orientation.signs box30328_20_gram380_right 0 0 5 7 (-84341197657057) false = box30328_20_gram382_left := by decide +kernel

private def box30328_20_gram382_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram380_right 0 0 5 7 (-84341197657057) true).map Grid.toRows)
private def box30328_20_gram382_right : Option (Grid 12) := box30328_20_gram382_rightRows.map Grid.ofRows
private theorem box30328_20_gram382_right_eq : splitChild? row30328Orientation.signs box30328_20_gram380_right 0 0 5 7 (-84341197657057) true = box30328_20_gram382_right := by decide +kernel

private def box30328_20_gram383_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram382_left.bind (run row30328Orientation.signs 8 0xa07272b5b2a672a6a6b765b787b5ba75))).map Grid.toRows)
private def box30328_20_gram383_run0 : Option (Grid 12) := box30328_20_gram383_run0Rows.map Grid.ofRows
private theorem box30328_20_gram383_run0_eq : (box30328_20_gram382_left.bind (run row30328Orientation.signs 8 0xa07272b5b2a672a6a6b765b787b5ba75)) = box30328_20_gram383_run0 := by decide +kernel

private theorem box30328_20_gram383_run : box30328_20_gram382_left.bind (run row30328Orientation.signs 8 0xa07272b5b2a672a6a6b765b787b5ba75) = box30328_20_gram383_run0 :=
  box30328_20_gram383_run0_eq

private def box30328_20_gram383_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram383_run0 0 0 0 5 (138943994674910) false).map Grid.toRows)
private def box30328_20_gram383_left : Option (Grid 12) := box30328_20_gram383_leftRows.map Grid.ofRows
private theorem box30328_20_gram383_left_eq : splitChild? row30328Orientation.signs box30328_20_gram383_run0 0 0 0 5 (138943994674910) false = box30328_20_gram383_left := by decide +kernel

private def box30328_20_gram383_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram383_run0 0 0 0 5 (138943994674910) true).map Grid.toRows)
private def box30328_20_gram383_right : Option (Grid 12) := box30328_20_gram383_rightRows.map Grid.ofRows
private theorem box30328_20_gram383_right_eq : splitChild? row30328Orientation.signs box30328_20_gram383_run0 0 0 0 5 (138943994674910) true = box30328_20_gram383_right := by decide +kernel

private def box30328_20_gram384_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram383_left.bind (run row30328Orientation.signs 2 0x60756570))).map Grid.toRows)
private def box30328_20_gram384_run0 : Option (Grid 12) := box30328_20_gram384_run0Rows.map Grid.ofRows
private theorem box30328_20_gram384_run0_eq : (box30328_20_gram383_left.bind (run row30328Orientation.signs 2 0x60756570)) = box30328_20_gram384_run0 := by decide +kernel

private theorem box30328_20_gram384_run : box30328_20_gram383_left.bind (run row30328Orientation.signs 2 0x60756570) = box30328_20_gram384_run0 :=
  box30328_20_gram384_run0_eq

def box30328_20_gram384 : Tree 12 := .close 2 0x60756570
private theorem box30328_20_gram384_checked : box30328_20_gram384.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram383_left = true :=
  Tree.checkToFrom_close_eq box30328_20_gram384_run (by decide +kernel)

private def box30328_20_gram385_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram383_right.bind (run row30328Orientation.signs 3 0xb05260522150))).map Grid.toRows)
private def box30328_20_gram385_run0 : Option (Grid 12) := box30328_20_gram385_run0Rows.map Grid.ofRows
private theorem box30328_20_gram385_run0_eq : (box30328_20_gram383_right.bind (run row30328Orientation.signs 3 0xb05260522150)) = box30328_20_gram385_run0 := by decide +kernel

private theorem box30328_20_gram385_run : box30328_20_gram383_right.bind (run row30328Orientation.signs 3 0xb05260522150) = box30328_20_gram385_run0 :=
  box30328_20_gram385_run0_eq

private def box30328_20_gram385_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram385_run0 0 0 0 7 (93128684350646) false).map Grid.toRows)
private def box30328_20_gram385_left : Option (Grid 12) := box30328_20_gram385_leftRows.map Grid.ofRows
private theorem box30328_20_gram385_left_eq : splitChild? row30328Orientation.signs box30328_20_gram385_run0 0 0 0 7 (93128684350646) false = box30328_20_gram385_left := by decide +kernel

private def box30328_20_gram385_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram385_run0 0 0 0 7 (93128684350646) true).map Grid.toRows)
private def box30328_20_gram385_right : Option (Grid 12) := box30328_20_gram385_rightRows.map Grid.ofRows
private theorem box30328_20_gram385_right_eq : splitChild? row30328Orientation.signs box30328_20_gram385_run0 0 0 0 7 (93128684350646) true = box30328_20_gram385_right := by decide +kernel

private def box30328_20_gram386_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram385_left.bind (run row30328Orientation.signs 8 0xb1a771a5ba65a1656152657071507120))).map Grid.toRows)
private def box30328_20_gram386_run0 : Option (Grid 12) := box30328_20_gram386_run0Rows.map Grid.ofRows
private theorem box30328_20_gram386_run0_eq : (box30328_20_gram385_left.bind (run row30328Orientation.signs 8 0xb1a771a5ba65a1656152657071507120)) = box30328_20_gram386_run0 := by decide +kernel

private theorem box30328_20_gram386_run : box30328_20_gram385_left.bind (run row30328Orientation.signs 8 0xb1a771a5ba65a1656152657071507120) = box30328_20_gram386_run0 :=
  box30328_20_gram386_run0_eq

def box30328_20_gram386 : Tree 12 := .close 8 0xb1a771a5ba65a1656152657071507120
private theorem box30328_20_gram386_checked : box30328_20_gram386.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram385_left = true :=
  Tree.checkToFrom_close_eq box30328_20_gram386_run (by decide +kernel)

private def box30328_20_gram387_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram385_right.bind (run row30328Orientation.signs 32 0x768586758765857076508730652060b8b0a78675876580736572b0528052a05182a08230a120a8b7a0b7b2a782b672b5867587656572b05272a0b2a6a051a6b0a120a0b7b0a7a07380733270))).map Grid.toRows)
private def box30328_20_gram387_run0 : Option (Grid 12) := box30328_20_gram387_run0Rows.map Grid.ofRows
private theorem box30328_20_gram387_run0_eq : (box30328_20_gram385_right.bind (run row30328Orientation.signs 32 0x768586758765857076508730652060b8b0a78675876580736572b0528052a05182a08230a120a8b7a0b7b2a782b672b5867587656572b05272a0b2a6a051a6b0a120a0b7b0a7a07380733270)) = box30328_20_gram387_run0 := by decide +kernel

private def box30328_20_gram387_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram387_run0.bind (run row30328Orientation.signs 6 0x768586758765857076508730))).map Grid.toRows)
private def box30328_20_gram387_run32 : Option (Grid 12) := box30328_20_gram387_run32Rows.map Grid.ofRows
private theorem box30328_20_gram387_run32_eq : (box30328_20_gram387_run0.bind (run row30328Orientation.signs 6 0x768586758765857076508730)) = box30328_20_gram387_run32 := by decide +kernel

private theorem box30328_20_gram387_run : box30328_20_gram385_right.bind (run row30328Orientation.signs 38 0x768586758765857076508730652060b8b0a78675876580736572b0528052a05182a08230a120a8b7a0b7b2a782b672b5867587656572b05272a0b2a6a051a6b0a120a0b7b0a7a07380733270) = box30328_20_gram387_run32 :=
  run_from_eq row30328Orientation.signs 32 6 0x768586758765857076508730652060b8b0a78675876580736572b0528052a05182a08230a120a8b7a0b7b2a782b672b5867587656572b05272a0b2a6a051a6b0a120a0b7b0a7a07380733270 box30328_20_gram387_run0_eq (box30328_20_gram387_run32_eq)

def box30328_20_gram387 : Tree 12 := .close 38 0x768586758765857076508730652060b8b0a78675876580736572b0528052a05182a08230a120a8b7a0b7b2a782b672b5867587656572b05272a0b2a6a051a6b0a120a0b7b0a7a07380733270
private theorem box30328_20_gram387_checked : box30328_20_gram387.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram385_right = true :=
  Tree.checkToFrom_close_eq box30328_20_gram387_run (by decide +kernel)

def box30328_20_gram385 : Tree 12 := .split 3 0xb05260522150 0 7 (93128684350646) box30328_20_gram386 box30328_20_gram387
private theorem box30328_20_gram385_checked : box30328_20_gram385.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram383_right = true :=
  Tree.checkToFrom_split_eq box30328_20_gram385_run box30328_20_gram385_left_eq box30328_20_gram385_right_eq box30328_20_gram386_checked box30328_20_gram387_checked

def box30328_20_gram383 : Tree 12 := .split 8 0xa07272b5b2a672a6a6b765b787b5ba75 0 5 (138943994674910) box30328_20_gram384 box30328_20_gram385
private theorem box30328_20_gram383_checked : box30328_20_gram383.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram382_left = true :=
  Tree.checkToFrom_split_eq box30328_20_gram383_run box30328_20_gram383_left_eq box30328_20_gram383_right_eq box30328_20_gram384_checked box30328_20_gram385_checked

private def box30328_20_gram388_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram382_right.bind (run row30328Orientation.signs 2 0x60756570))).map Grid.toRows)
private def box30328_20_gram388_run0 : Option (Grid 12) := box30328_20_gram388_run0Rows.map Grid.ofRows
private theorem box30328_20_gram388_run0_eq : (box30328_20_gram382_right.bind (run row30328Orientation.signs 2 0x60756570)) = box30328_20_gram388_run0 := by decide +kernel

private theorem box30328_20_gram388_run : box30328_20_gram382_right.bind (run row30328Orientation.signs 2 0x60756570) = box30328_20_gram388_run0 :=
  box30328_20_gram388_run0_eq

def box30328_20_gram388 : Tree 12 := .close 2 0x60756570
private theorem box30328_20_gram388_checked : box30328_20_gram388.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram382_right = true :=
  Tree.checkToFrom_close_eq box30328_20_gram388_run (by decide +kernel)

def box30328_20_gram382 : Tree 12 := .split 0 0x0 5 7 (-84341197657057) box30328_20_gram383 box30328_20_gram388
private theorem box30328_20_gram382_checked : box30328_20_gram382.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram380_right = true :=
  Tree.checkToFrom_split_eq box30328_20_gram382_run box30328_20_gram382_left_eq box30328_20_gram382_right_eq box30328_20_gram383_checked box30328_20_gram388_checked

def box30328_20_gram380 : Tree 12 := .split 1 0x6052 0 7 (70221029188514) box30328_20_gram381 box30328_20_gram382
private theorem box30328_20_gram380_checked : box30328_20_gram380.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram379_left = true :=
  Tree.checkToFrom_split_eq box30328_20_gram380_run box30328_20_gram380_left_eq box30328_20_gram380_right_eq box30328_20_gram381_checked box30328_20_gram382_checked

private def box30328_20_gram389_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram379_right.bind (run row30328Orientation.signs 2 0xa0526052))).map Grid.toRows)
private def box30328_20_gram389_run0 : Option (Grid 12) := box30328_20_gram389_run0Rows.map Grid.ofRows
private theorem box30328_20_gram389_run0_eq : (box30328_20_gram379_right.bind (run row30328Orientation.signs 2 0xa0526052)) = box30328_20_gram389_run0 := by decide +kernel

private theorem box30328_20_gram389_run : box30328_20_gram379_right.bind (run row30328Orientation.signs 2 0xa0526052) = box30328_20_gram389_run0 :=
  box30328_20_gram389_run0_eq

private def box30328_20_gram389_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram389_run0 0 0 0 7 (70221029188514) false).map Grid.toRows)
private def box30328_20_gram389_left : Option (Grid 12) := box30328_20_gram389_leftRows.map Grid.ofRows
private theorem box30328_20_gram389_left_eq : splitChild? row30328Orientation.signs box30328_20_gram389_run0 0 0 0 7 (70221029188514) false = box30328_20_gram389_left := by decide +kernel

private def box30328_20_gram389_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram389_run0 0 0 0 7 (70221029188514) true).map Grid.toRows)
private def box30328_20_gram389_right : Option (Grid 12) := box30328_20_gram389_rightRows.map Grid.ofRows
private theorem box30328_20_gram389_right_eq : splitChild? row30328Orientation.signs box30328_20_gram389_run0 0 0 0 7 (70221029188514) true = box30328_20_gram389_right := by decide +kernel

private theorem box30328_20_gram390_run : box30328_20_gram389_left.bind (run row30328Orientation.signs 0 0x0) = box30328_20_gram389_left :=
  run_from_zero row30328Orientation.signs 0 box30328_20_gram389_left

private def box30328_20_gram390_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram389_left 0 0 5 7 (-84341197657057) false).map Grid.toRows)
private def box30328_20_gram390_left : Option (Grid 12) := box30328_20_gram390_leftRows.map Grid.ofRows
private theorem box30328_20_gram390_left_eq : splitChild? row30328Orientation.signs box30328_20_gram389_left 0 0 5 7 (-84341197657057) false = box30328_20_gram390_left := by decide +kernel

private def box30328_20_gram390_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram389_left 0 0 5 7 (-84341197657057) true).map Grid.toRows)
private def box30328_20_gram390_right : Option (Grid 12) := box30328_20_gram390_rightRows.map Grid.ofRows
private theorem box30328_20_gram390_right_eq : splitChild? row30328Orientation.signs box30328_20_gram389_left 0 0 5 7 (-84341197657057) true = box30328_20_gram390_right := by decide +kernel

private def box30328_20_gram391_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram390_left.bind (run row30328Orientation.signs 7 0x72b5605265b7b2a672a6a6b5ba75))).map Grid.toRows)
private def box30328_20_gram391_run0 : Option (Grid 12) := box30328_20_gram391_run0Rows.map Grid.ofRows
private theorem box30328_20_gram391_run0_eq : (box30328_20_gram390_left.bind (run row30328Orientation.signs 7 0x72b5605265b7b2a672a6a6b5ba75)) = box30328_20_gram391_run0 := by decide +kernel

private theorem box30328_20_gram391_run : box30328_20_gram390_left.bind (run row30328Orientation.signs 7 0x72b5605265b7b2a672a6a6b5ba75) = box30328_20_gram391_run0 :=
  box30328_20_gram391_run0_eq

private def box30328_20_gram391_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram391_run0 0 0 0 5 (184759304999174) false).map Grid.toRows)
private def box30328_20_gram391_left : Option (Grid 12) := box30328_20_gram391_leftRows.map Grid.ofRows
private theorem box30328_20_gram391_left_eq : splitChild? row30328Orientation.signs box30328_20_gram391_run0 0 0 0 5 (184759304999174) false = box30328_20_gram391_left := by decide +kernel

private def box30328_20_gram391_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram391_run0 0 0 0 5 (184759304999174) true).map Grid.toRows)
private def box30328_20_gram391_right : Option (Grid 12) := box30328_20_gram391_rightRows.map Grid.ofRows
private theorem box30328_20_gram391_right_eq : splitChild? row30328Orientation.signs box30328_20_gram391_run0 0 0 0 5 (184759304999174) true = box30328_20_gram391_right := by decide +kernel

private def box30328_20_gram392_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram391_left.bind (run row30328Orientation.signs 5 0x76506520506260526570))).map Grid.toRows)
private def box30328_20_gram392_run0 : Option (Grid 12) := box30328_20_gram392_run0Rows.map Grid.ofRows
private theorem box30328_20_gram392_run0_eq : (box30328_20_gram391_left.bind (run row30328Orientation.signs 5 0x76506520506260526570)) = box30328_20_gram392_run0 := by decide +kernel

private theorem box30328_20_gram392_run : box30328_20_gram391_left.bind (run row30328Orientation.signs 5 0x76506520506260526570) = box30328_20_gram392_run0 :=
  box30328_20_gram392_run0_eq

def box30328_20_gram392 : Tree 12 := .close 5 0x76506520506260526570
private theorem box30328_20_gram392_checked : box30328_20_gram392.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram391_left = true :=
  Tree.checkToFrom_close_eq box30328_20_gram392_run (by decide +kernel)

private def box30328_20_gram393_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram391_right.bind (run row30328Orientation.signs 3 0x71a5a1522150))).map Grid.toRows)
private def box30328_20_gram393_run0 : Option (Grid 12) := box30328_20_gram393_run0Rows.map Grid.ofRows
private theorem box30328_20_gram393_run0_eq : (box30328_20_gram391_right.bind (run row30328Orientation.signs 3 0x71a5a1522150)) = box30328_20_gram393_run0 := by decide +kernel

private theorem box30328_20_gram393_run : box30328_20_gram391_right.bind (run row30328Orientation.signs 3 0x71a5a1522150) = box30328_20_gram393_run0 :=
  box30328_20_gram393_run0_eq

private def box30328_20_gram393_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram393_run0 0 0 0 7 (47313374026382) false).map Grid.toRows)
private def box30328_20_gram393_left : Option (Grid 12) := box30328_20_gram393_leftRows.map Grid.ofRows
private theorem box30328_20_gram393_left_eq : splitChild? row30328Orientation.signs box30328_20_gram393_run0 0 0 0 7 (47313374026382) false = box30328_20_gram393_left := by decide +kernel

private def box30328_20_gram393_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram393_run0 0 0 0 7 (47313374026382) true).map Grid.toRows)
private def box30328_20_gram393_right : Option (Grid 12) := box30328_20_gram393_rightRows.map Grid.ofRows
private theorem box30328_20_gram393_right_eq : splitChild? row30328Orientation.signs box30328_20_gram393_run0 0 0 0 7 (47313374026382) true = box30328_20_gram393_right := by decide +kernel

private def box30328_20_gram394_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram393_left.bind (run row30328Orientation.signs 6 0x506250216570217072507120))).map Grid.toRows)
private def box30328_20_gram394_run0 : Option (Grid 12) := box30328_20_gram394_run0Rows.map Grid.ofRows
private theorem box30328_20_gram394_run0_eq : (box30328_20_gram393_left.bind (run row30328Orientation.signs 6 0x506250216570217072507120)) = box30328_20_gram394_run0 := by decide +kernel

private theorem box30328_20_gram394_run : box30328_20_gram393_left.bind (run row30328Orientation.signs 6 0x506250216570217072507120) = box30328_20_gram394_run0 :=
  box30328_20_gram394_run0_eq

def box30328_20_gram394 : Tree 12 := .close 6 0x506250216570217072507120
private theorem box30328_20_gram394_checked : box30328_20_gram394.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram393_left = true :=
  Tree.checkToFrom_close_eq box30328_20_gram394_run (by decide +kernel)

private theorem box30328_20_gram395_run : box30328_20_gram393_right.bind (run row30328Orientation.signs 0 0x0) = box30328_20_gram393_right :=
  run_from_zero row30328Orientation.signs 0 box30328_20_gram393_right

private def box30328_20_gram395_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram393_right 0 0 5 7 (-103732232286695) false).map Grid.toRows)
private def box30328_20_gram395_left : Option (Grid 12) := box30328_20_gram395_leftRows.map Grid.ofRows
private theorem box30328_20_gram395_left_eq : splitChild? row30328Orientation.signs box30328_20_gram393_right 0 0 5 7 (-103732232286695) false = box30328_20_gram395_left := by decide +kernel

private def box30328_20_gram395_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram393_right 0 0 5 7 (-103732232286695) true).map Grid.toRows)
private def box30328_20_gram395_right : Option (Grid 12) := box30328_20_gram395_rightRows.map Grid.ofRows
private theorem box30328_20_gram395_right_eq : splitChild? row30328Orientation.signs box30328_20_gram393_right 0 0 5 7 (-103732232286695) true = box30328_20_gram395_right := by decide +kernel

private def box30328_20_gram396_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram395_left.bind (run row30328Orientation.signs 32 0x8073876387a280a2a8727652705272a0657063708270a860765072508730752063b882b6b376a6b5a2b5867560758765b26572657065807380a26572a07287527652a05182a072a065706370a8b782b68675a1758765807365726372a0726052a05171b072a065703270a175876565726072b052b271b071a05171b072a0a2b572b5a072a152b052b071b251a05121707120a2b572b5b1a571a5a152b0522170b2a6a2b572b571a5a152a6b7b3a7b2a6a6b5a2b5ba75))).map Grid.toRows)
private def box30328_20_gram396_run0 : Option (Grid 12) := box30328_20_gram396_run0Rows.map Grid.ofRows
private theorem box30328_20_gram396_run0_eq : (box30328_20_gram395_left.bind (run row30328Orientation.signs 32 0x8073876387a280a2a8727652705272a0657063708270a860765072508730752063b882b6b376a6b5a2b5867560758765b26572657065807380a26572a07287527652a05182a072a065706370a8b782b68675a1758765807365726372a0726052a05171b072a065703270a175876565726072b052b271b071a05171b072a0a2b572b5a072a152b052b071b251a05121707120a2b572b5b1a571a5a152b0522170b2a6a2b572b571a5a152a6b7b3a7b2a6a6b5a2b5ba75)) = box30328_20_gram396_run0 := by decide +kernel

private def box30328_20_gram396_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram396_run0.bind (run row30328Orientation.signs 32 0x8073876387a280a2a8727652705272a0657063708270a860765072508730752063b882b6b376a6b5a2b5867560758765b26572657065807380a26572a07287527652a05182a072a065706370a8b782b68675a1758765807365726372a0726052a05171b072a065703270a175876565726072b052b271))).map Grid.toRows)
private def box30328_20_gram396_run32 : Option (Grid 12) := box30328_20_gram396_run32Rows.map Grid.ofRows
private theorem box30328_20_gram396_run32_eq : (box30328_20_gram396_run0.bind (run row30328Orientation.signs 32 0x8073876387a280a2a8727652705272a0657063708270a860765072508730752063b882b6b376a6b5a2b5867560758765b26572657065807380a26572a07287527652a05182a072a065706370a8b782b68675a1758765807365726372a0726052a05171b072a065703270a175876565726072b052b271)) = box30328_20_gram396_run32 := by decide +kernel

private def box30328_20_gram396_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram396_run32.bind (run row30328Orientation.signs 27 0x8073876387a280a2a8727652705272a0657063708270a860765072508730752063b882b6b376a6b5a2b5867560758765b26572657065))).map Grid.toRows)
private def box30328_20_gram396_run64 : Option (Grid 12) := box30328_20_gram396_run64Rows.map Grid.ofRows
private theorem box30328_20_gram396_run64_eq : (box30328_20_gram396_run32.bind (run row30328Orientation.signs 27 0x8073876387a280a2a8727652705272a0657063708270a860765072508730752063b882b6b376a6b5a2b5867560758765b26572657065)) = box30328_20_gram396_run64 := by decide +kernel

private theorem box30328_20_gram396_run : box30328_20_gram395_left.bind (run row30328Orientation.signs 91 0x8073876387a280a2a8727652705272a0657063708270a860765072508730752063b882b6b376a6b5a2b5867560758765b26572657065807380a26572a07287527652a05182a072a065706370a8b782b68675a1758765807365726372a0726052a05171b072a065703270a175876565726072b052b271b071a05171b072a0a2b572b5a072a152b052b071b251a05121707120a2b572b5b1a571a5a152b0522170b2a6a2b572b571a5a152a6b7b3a7b2a6a6b5a2b5ba75) = box30328_20_gram396_run64 :=
  run_from_eq row30328Orientation.signs 32 59 0x8073876387a280a2a8727652705272a0657063708270a860765072508730752063b882b6b376a6b5a2b5867560758765b26572657065807380a26572a07287527652a05182a072a065706370a8b782b68675a1758765807365726372a0726052a05171b072a065703270a175876565726072b052b271b071a05171b072a0a2b572b5a072a152b052b071b251a05121707120a2b572b5b1a571a5a152b0522170b2a6a2b572b571a5a152a6b7b3a7b2a6a6b5a2b5ba75 box30328_20_gram396_run0_eq (run_from_eq row30328Orientation.signs 32 27 0x8073876387a280a2a8727652705272a0657063708270a860765072508730752063b882b6b376a6b5a2b5867560758765b26572657065807380a26572a07287527652a05182a072a065706370a8b782b68675a1758765807365726372a0726052a05171b072a065703270a175876565726072b052b271 box30328_20_gram396_run32_eq (box30328_20_gram396_run64_eq))

def box30328_20_gram396 : Tree 12 := .close 91 0x8073876387a280a2a8727652705272a0657063708270a860765072508730752063b882b6b376a6b5a2b5867560758765b26572657065807380a26572a07287527652a05182a072a065706370a8b782b68675a1758765807365726372a0726052a05171b072a065703270a175876565726072b052b271b071a05171b072a0a2b572b5a072a152b052b071b251a05121707120a2b572b5b1a571a5a152b0522170b2a6a2b572b571a5a152a6b7b3a7b2a6a6b5a2b5ba75
private theorem box30328_20_gram396_checked : box30328_20_gram396.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram395_left = true :=
  Tree.checkToFrom_close_eq box30328_20_gram396_run (by decide +kernel)

private def box30328_20_gram397_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram395_right.bind (run row30328Orientation.signs 5 0x71507120726550626570))).map Grid.toRows)
private def box30328_20_gram397_run0 : Option (Grid 12) := box30328_20_gram397_run0Rows.map Grid.ofRows
private theorem box30328_20_gram397_run0_eq : (box30328_20_gram395_right.bind (run row30328Orientation.signs 5 0x71507120726550626570)) = box30328_20_gram397_run0 := by decide +kernel

private theorem box30328_20_gram397_run : box30328_20_gram395_right.bind (run row30328Orientation.signs 5 0x71507120726550626570) = box30328_20_gram397_run0 :=
  box30328_20_gram397_run0_eq

def box30328_20_gram397 : Tree 12 := .close 5 0x71507120726550626570
private theorem box30328_20_gram397_checked : box30328_20_gram397.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram395_right = true :=
  Tree.checkToFrom_close_eq box30328_20_gram397_run (by decide +kernel)

def box30328_20_gram395 : Tree 12 := .split 0 0x0 5 7 (-103732232286695) box30328_20_gram396 box30328_20_gram397
private theorem box30328_20_gram395_checked : box30328_20_gram395.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram393_right = true :=
  Tree.checkToFrom_split_eq box30328_20_gram395_run box30328_20_gram395_left_eq box30328_20_gram395_right_eq box30328_20_gram396_checked box30328_20_gram397_checked

def box30328_20_gram393 : Tree 12 := .split 3 0x71a5a1522150 0 7 (47313374026382) box30328_20_gram394 box30328_20_gram395
private theorem box30328_20_gram393_checked : box30328_20_gram393.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram391_right = true :=
  Tree.checkToFrom_split_eq box30328_20_gram393_run box30328_20_gram393_left_eq box30328_20_gram393_right_eq box30328_20_gram394_checked box30328_20_gram395_checked

def box30328_20_gram391 : Tree 12 := .split 7 0x72b5605265b7b2a672a6a6b5ba75 0 5 (184759304999174) box30328_20_gram392 box30328_20_gram393
private theorem box30328_20_gram391_checked : box30328_20_gram391.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram390_left = true :=
  Tree.checkToFrom_split_eq box30328_20_gram391_run box30328_20_gram391_left_eq box30328_20_gram391_right_eq box30328_20_gram392_checked box30328_20_gram393_checked

private def box30328_20_gram398_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram390_right.bind (run row30328Orientation.signs 3 0x607550626570))).map Grid.toRows)
private def box30328_20_gram398_run0 : Option (Grid 12) := box30328_20_gram398_run0Rows.map Grid.ofRows
private theorem box30328_20_gram398_run0_eq : (box30328_20_gram390_right.bind (run row30328Orientation.signs 3 0x607550626570)) = box30328_20_gram398_run0 := by decide +kernel

private theorem box30328_20_gram398_run : box30328_20_gram390_right.bind (run row30328Orientation.signs 3 0x607550626570) = box30328_20_gram398_run0 :=
  box30328_20_gram398_run0_eq

def box30328_20_gram398 : Tree 12 := .close 3 0x607550626570
private theorem box30328_20_gram398_checked : box30328_20_gram398.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram390_right = true :=
  Tree.checkToFrom_close_eq box30328_20_gram398_run (by decide +kernel)

def box30328_20_gram390 : Tree 12 := .split 0 0x0 5 7 (-84341197657057) box30328_20_gram391 box30328_20_gram398
private theorem box30328_20_gram390_checked : box30328_20_gram390.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram389_left = true :=
  Tree.checkToFrom_split_eq box30328_20_gram390_run box30328_20_gram390_left_eq box30328_20_gram390_right_eq box30328_20_gram391_checked box30328_20_gram398_checked

private def box30328_20_gram399_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram389_right.bind (run row30328Orientation.signs 1 0xa073))).map Grid.toRows)
private def box30328_20_gram399_run0 : Option (Grid 12) := box30328_20_gram399_run0Rows.map Grid.ofRows
private theorem box30328_20_gram399_run0_eq : (box30328_20_gram389_right.bind (run row30328Orientation.signs 1 0xa073)) = box30328_20_gram399_run0 := by decide +kernel

private theorem box30328_20_gram399_run : box30328_20_gram389_right.bind (run row30328Orientation.signs 1 0xa073) = box30328_20_gram399_run0 :=
  box30328_20_gram399_run0_eq

private def box30328_20_gram399_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram399_run0 0 0 5 7 (-84341197657057) false).map Grid.toRows)
private def box30328_20_gram399_left : Option (Grid 12) := box30328_20_gram399_leftRows.map Grid.ofRows
private theorem box30328_20_gram399_left_eq : splitChild? row30328Orientation.signs box30328_20_gram399_run0 0 0 5 7 (-84341197657057) false = box30328_20_gram399_left := by decide +kernel

private def box30328_20_gram399_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram399_run0 0 0 5 7 (-84341197657057) true).map Grid.toRows)
private def box30328_20_gram399_right : Option (Grid 12) := box30328_20_gram399_rightRows.map Grid.ofRows
private theorem box30328_20_gram399_right_eq : splitChild? row30328Orientation.signs box30328_20_gram399_run0 0 0 5 7 (-84341197657057) true = box30328_20_gram399_right := by decide +kernel

private def box30328_20_gram400_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram399_left.bind (run row30328Orientation.signs 8 0xb2a672b5a6b765b7b2a687b5a6b5ba75))).map Grid.toRows)
private def box30328_20_gram400_run0 : Option (Grid 12) := box30328_20_gram400_run0Rows.map Grid.ofRows
private theorem box30328_20_gram400_run0_eq : (box30328_20_gram399_left.bind (run row30328Orientation.signs 8 0xb2a672b5a6b765b7b2a687b5a6b5ba75)) = box30328_20_gram400_run0 := by decide +kernel

private theorem box30328_20_gram400_run : box30328_20_gram399_left.bind (run row30328Orientation.signs 8 0xb2a672b5a6b765b7b2a687b5a6b5ba75) = box30328_20_gram400_run0 :=
  box30328_20_gram400_run0_eq

private def box30328_20_gram400_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram400_run0 0 0 0 5 (184759304999174) false).map Grid.toRows)
private def box30328_20_gram400_left : Option (Grid 12) := box30328_20_gram400_leftRows.map Grid.ofRows
private theorem box30328_20_gram400_left_eq : splitChild? row30328Orientation.signs box30328_20_gram400_run0 0 0 0 5 (184759304999174) false = box30328_20_gram400_left := by decide +kernel

private def box30328_20_gram400_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram400_run0 0 0 0 5 (184759304999174) true).map Grid.toRows)
private def box30328_20_gram400_right : Option (Grid 12) := box30328_20_gram400_rightRows.map Grid.ofRows
private theorem box30328_20_gram400_right_eq : splitChild? row30328Orientation.signs box30328_20_gram400_run0 0 0 0 5 (184759304999174) true = box30328_20_gram400_right := by decide +kernel

private def box30328_20_gram401_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram400_left.bind (run row30328Orientation.signs 3 0xb05260522150))).map Grid.toRows)
private def box30328_20_gram401_run0 : Option (Grid 12) := box30328_20_gram401_run0Rows.map Grid.ofRows
private theorem box30328_20_gram401_run0_eq : (box30328_20_gram400_left.bind (run row30328Orientation.signs 3 0xb05260522150)) = box30328_20_gram401_run0 := by decide +kernel

private theorem box30328_20_gram401_run : box30328_20_gram400_left.bind (run row30328Orientation.signs 3 0xb05260522150) = box30328_20_gram401_run0 :=
  box30328_20_gram401_run0_eq

private def box30328_20_gram401_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram401_run0 0 0 0 7 (93128684350646) false).map Grid.toRows)
private def box30328_20_gram401_left : Option (Grid 12) := box30328_20_gram401_leftRows.map Grid.ofRows
private theorem box30328_20_gram401_left_eq : splitChild? row30328Orientation.signs box30328_20_gram401_run0 0 0 0 7 (93128684350646) false = box30328_20_gram401_left := by decide +kernel

private def box30328_20_gram401_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram401_run0 0 0 0 7 (93128684350646) true).map Grid.toRows)
private def box30328_20_gram401_right : Option (Grid 12) := box30328_20_gram401_rightRows.map Grid.ofRows
private theorem box30328_20_gram401_right_eq : splitChild? row30328Orientation.signs box30328_20_gram401_run0 0 0 0 7 (93128684350646) true = box30328_20_gram401_right := by decide +kernel

private theorem box30328_20_gram402_run : box30328_20_gram401_left.bind (run row30328Orientation.signs 0 0x0) = box30328_20_gram401_left :=
  run_from_zero row30328Orientation.signs 0 box30328_20_gram401_left

private def box30328_20_gram402_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram401_left 0 0 5 7 (-103732232286695) false).map Grid.toRows)
private def box30328_20_gram402_left : Option (Grid 12) := box30328_20_gram402_leftRows.map Grid.ofRows
private theorem box30328_20_gram402_left_eq : splitChild? row30328Orientation.signs box30328_20_gram401_left 0 0 5 7 (-103732232286695) false = box30328_20_gram402_left := by decide +kernel

private def box30328_20_gram402_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram401_left 0 0 5 7 (-103732232286695) true).map Grid.toRows)
private def box30328_20_gram402_right : Option (Grid 12) := box30328_20_gram402_rightRows.map Grid.ofRows
private theorem box30328_20_gram402_right_eq : splitChild? row30328Orientation.signs box30328_20_gram401_left 0 0 5 7 (-103732232286695) true = box30328_20_gram402_right := by decide +kernel

private def box30328_20_gram403_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram402_left.bind (run row30328Orientation.signs 32 0x8073875272a08270873082b680b6a076a2b5b0a58675b275b2656052b071a05172a06570a15087306520a120712080b6b2a6a076a6b572b571a586758073b0526052a0516570a12065b7a0b7b0a7b2a687b5a6b5a2b5ba75))).map Grid.toRows)
private def box30328_20_gram403_run0 : Option (Grid 12) := box30328_20_gram403_run0Rows.map Grid.ofRows
private theorem box30328_20_gram403_run0_eq : (box30328_20_gram402_left.bind (run row30328Orientation.signs 32 0x8073875272a08270873082b680b6a076a2b5b0a58675b275b2656052b071a05172a06570a15087306520a120712080b6b2a6a076a6b572b571a586758073b0526052a0516570a12065b7a0b7b0a7b2a687b5a6b5a2b5ba75)) = box30328_20_gram403_run0 := by decide +kernel

private def box30328_20_gram403_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram403_run0.bind (run row30328Orientation.signs 12 0x8073875272a08270873082b680b6a076a2b5b0a58675b275))).map Grid.toRows)
private def box30328_20_gram403_run32 : Option (Grid 12) := box30328_20_gram403_run32Rows.map Grid.ofRows
private theorem box30328_20_gram403_run32_eq : (box30328_20_gram403_run0.bind (run row30328Orientation.signs 12 0x8073875272a08270873082b680b6a076a2b5b0a58675b275)) = box30328_20_gram403_run32 := by decide +kernel

private theorem box30328_20_gram403_run : box30328_20_gram402_left.bind (run row30328Orientation.signs 44 0x8073875272a08270873082b680b6a076a2b5b0a58675b275b2656052b071a05172a06570a15087306520a120712080b6b2a6a076a6b572b571a586758073b0526052a0516570a12065b7a0b7b0a7b2a687b5a6b5a2b5ba75) = box30328_20_gram403_run32 :=
  run_from_eq row30328Orientation.signs 32 12 0x8073875272a08270873082b680b6a076a2b5b0a58675b275b2656052b071a05172a06570a15087306520a120712080b6b2a6a076a6b572b571a586758073b0526052a0516570a12065b7a0b7b0a7b2a687b5a6b5a2b5ba75 box30328_20_gram403_run0_eq (box30328_20_gram403_run32_eq)

def box30328_20_gram403 : Tree 12 := .close 44 0x8073875272a08270873082b680b6a076a2b5b0a58675b275b2656052b071a05172a06570a15087306520a120712080b6b2a6a076a6b572b571a586758073b0526052a0516570a12065b7a0b7b0a7b2a687b5a6b5a2b5ba75
private theorem box30328_20_gram403_checked : box30328_20_gram403.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram402_left = true :=
  Tree.checkToFrom_close_eq box30328_20_gram403_run (by decide +kernel)

private def box30328_20_gram404_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram402_right.bind (run row30328Orientation.signs 11 0x50b6b0a6a076a6b576a5ba75b0756075b06550626570))).map Grid.toRows)
private def box30328_20_gram404_run0 : Option (Grid 12) := box30328_20_gram404_run0Rows.map Grid.ofRows
private theorem box30328_20_gram404_run0_eq : (box30328_20_gram402_right.bind (run row30328Orientation.signs 11 0x50b6b0a6a076a6b576a5ba75b0756075b06550626570)) = box30328_20_gram404_run0 := by decide +kernel

private theorem box30328_20_gram404_run : box30328_20_gram402_right.bind (run row30328Orientation.signs 11 0x50b6b0a6a076a6b576a5ba75b0756075b06550626570) = box30328_20_gram404_run0 :=
  box30328_20_gram404_run0_eq

def box30328_20_gram404 : Tree 12 := .close 11 0x50b6b0a6a076a6b576a5ba75b0756075b06550626570
private theorem box30328_20_gram404_checked : box30328_20_gram404.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram402_right = true :=
  Tree.checkToFrom_close_eq box30328_20_gram404_run (by decide +kernel)

def box30328_20_gram402 : Tree 12 := .split 0 0x0 5 7 (-103732232286695) box30328_20_gram403 box30328_20_gram404
private theorem box30328_20_gram402_checked : box30328_20_gram402.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram401_left = true :=
  Tree.checkToFrom_split_eq box30328_20_gram402_run box30328_20_gram402_left_eq box30328_20_gram402_right_eq box30328_20_gram403_checked box30328_20_gram404_checked

private def box30328_20_gram405_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram401_right.bind (run row30328Orientation.signs 6 0x8230327072a0b0a7a0738073))).map Grid.toRows)
private def box30328_20_gram405_run0 : Option (Grid 12) := box30328_20_gram405_run0Rows.map Grid.ofRows
private theorem box30328_20_gram405_run0_eq : (box30328_20_gram401_right.bind (run row30328Orientation.signs 6 0x8230327072a0b0a7a0738073)) = box30328_20_gram405_run0 := by decide +kernel

private theorem box30328_20_gram405_run : box30328_20_gram401_right.bind (run row30328Orientation.signs 6 0x8230327072a0b0a7a0738073) = box30328_20_gram405_run0 :=
  box30328_20_gram405_run0_eq

private def box30328_20_gram405_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram405_run0 0 0 5 7 (-103732232286695) false).map Grid.toRows)
private def box30328_20_gram405_left : Option (Grid 12) := box30328_20_gram405_leftRows.map Grid.ofRows
private theorem box30328_20_gram405_left_eq : splitChild? row30328Orientation.signs box30328_20_gram405_run0 0 0 5 7 (-103732232286695) false = box30328_20_gram405_left := by decide +kernel

private def box30328_20_gram405_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram405_run0 0 0 5 7 (-103732232286695) true).map Grid.toRows)
private def box30328_20_gram405_right : Option (Grid 12) := box30328_20_gram405_rightRows.map Grid.ofRows
private theorem box30328_20_gram405_right_eq : splitChild? row30328Orientation.signs box30328_20_gram405_run0 0 0 5 7 (-103732232286695) true = box30328_20_gram405_right := by decide +kernel

private def box30328_20_gram406_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram405_left.bind (run row30328Orientation.signs 32 0x87638752873282a06370327072608730763063b882b6b37686736073a072805282a072a063b8b376a2b572b5867563a2637087306372a0728052605282a0a8b765b7b3a782b6b2a6a8b587b5a6b5a2b572b5a0b5ba758675))).map Grid.toRows)
private def box30328_20_gram406_run0 : Option (Grid 12) := box30328_20_gram406_run0Rows.map Grid.ofRows
private theorem box30328_20_gram406_run0_eq : (box30328_20_gram405_left.bind (run row30328Orientation.signs 32 0x87638752873282a06370327072608730763063b882b6b37686736073a072805282a072a063b8b376a2b572b5867563a2637087306372a0728052605282a0a8b765b7b3a782b6b2a6a8b587b5a6b5a2b572b5a0b5ba758675)) = box30328_20_gram406_run0 := by decide +kernel

private def box30328_20_gram406_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram406_run0.bind (run row30328Orientation.signs 12 0x87638752873282a06370327072608730763063b882b6b376))).map Grid.toRows)
private def box30328_20_gram406_run32 : Option (Grid 12) := box30328_20_gram406_run32Rows.map Grid.ofRows
private theorem box30328_20_gram406_run32_eq : (box30328_20_gram406_run0.bind (run row30328Orientation.signs 12 0x87638752873282a06370327072608730763063b882b6b376)) = box30328_20_gram406_run32 := by decide +kernel

private theorem box30328_20_gram406_run : box30328_20_gram405_left.bind (run row30328Orientation.signs 44 0x87638752873282a06370327072608730763063b882b6b37686736073a072805282a072a063b8b376a2b572b5867563a2637087306372a0728052605282a0a8b765b7b3a782b6b2a6a8b587b5a6b5a2b572b5a0b5ba758675) = box30328_20_gram406_run32 :=
  run_from_eq row30328Orientation.signs 32 12 0x87638752873282a06370327072608730763063b882b6b37686736073a072805282a072a063b8b376a2b572b5867563a2637087306372a0728052605282a0a8b765b7b3a782b6b2a6a8b587b5a6b5a2b572b5a0b5ba758675 box30328_20_gram406_run0_eq (box30328_20_gram406_run32_eq)

def box30328_20_gram406 : Tree 12 := .close 44 0x87638752873282a06370327072608730763063b882b6b37686736073a072805282a072a063b8b376a2b572b5867563a2637087306372a0728052605282a0a8b765b7b3a782b6b2a6a8b587b5a6b5a2b572b5a0b5ba758675
private theorem box30328_20_gram406_checked : box30328_20_gram406.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram405_left = true :=
  Tree.checkToFrom_close_eq box30328_20_gram406_run (by decide +kernel)

private def box30328_20_gram407_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram405_right.bind (run row30328Orientation.signs 17 0x652060b8b0a780b6a07686758073b0526052657065b765a7b0a7b2a687b5a6b5ba75))).map Grid.toRows)
private def box30328_20_gram407_run0 : Option (Grid 12) := box30328_20_gram407_run0Rows.map Grid.ofRows
private theorem box30328_20_gram407_run0_eq : (box30328_20_gram405_right.bind (run row30328Orientation.signs 17 0x652060b8b0a780b6a07686758073b0526052657065b765a7b0a7b2a687b5a6b5ba75)) = box30328_20_gram407_run0 := by decide +kernel

private theorem box30328_20_gram407_run : box30328_20_gram405_right.bind (run row30328Orientation.signs 17 0x652060b8b0a780b6a07686758073b0526052657065b765a7b0a7b2a687b5a6b5ba75) = box30328_20_gram407_run0 :=
  box30328_20_gram407_run0_eq

def box30328_20_gram407 : Tree 12 := .close 17 0x652060b8b0a780b6a07686758073b0526052657065b765a7b0a7b2a687b5a6b5ba75
private theorem box30328_20_gram407_checked : box30328_20_gram407.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram405_right = true :=
  Tree.checkToFrom_close_eq box30328_20_gram407_run (by decide +kernel)

def box30328_20_gram405 : Tree 12 := .split 6 0x8230327072a0b0a7a0738073 5 7 (-103732232286695) box30328_20_gram406 box30328_20_gram407
private theorem box30328_20_gram405_checked : box30328_20_gram405.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram401_right = true :=
  Tree.checkToFrom_split_eq box30328_20_gram405_run box30328_20_gram405_left_eq box30328_20_gram405_right_eq box30328_20_gram406_checked box30328_20_gram407_checked

def box30328_20_gram401 : Tree 12 := .split 3 0xb05260522150 0 7 (93128684350646) box30328_20_gram402 box30328_20_gram405
private theorem box30328_20_gram401_checked : box30328_20_gram401.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram400_left = true :=
  Tree.checkToFrom_split_eq box30328_20_gram401_run box30328_20_gram401_left_eq box30328_20_gram401_right_eq box30328_20_gram402_checked box30328_20_gram405_checked

private theorem box30328_20_gram408_run : box30328_20_gram400_right.bind (run row30328Orientation.signs 0 0x0) = box30328_20_gram400_right :=
  run_from_zero row30328Orientation.signs 0 box30328_20_gram400_right

private def box30328_20_gram408_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram400_right 0 0 0 7 (93128684350646) false).map Grid.toRows)
private def box30328_20_gram408_left : Option (Grid 12) := box30328_20_gram408_leftRows.map Grid.ofRows
private theorem box30328_20_gram408_left_eq : splitChild? row30328Orientation.signs box30328_20_gram400_right 0 0 0 7 (93128684350646) false = box30328_20_gram408_left := by decide +kernel

private def box30328_20_gram408_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram400_right 0 0 0 7 (93128684350646) true).map Grid.toRows)
private def box30328_20_gram408_right : Option (Grid 12) := box30328_20_gram408_rightRows.map Grid.ofRows
private theorem box30328_20_gram408_right_eq : splitChild? row30328Orientation.signs box30328_20_gram400_right 0 0 0 7 (93128684350646) true = box30328_20_gram408_right := by decide +kernel

private theorem box30328_20_gram409_run : box30328_20_gram408_left.bind (run row30328Orientation.signs 0 0x0) = box30328_20_gram408_left :=
  run_from_zero row30328Orientation.signs 0 box30328_20_gram408_left

private def box30328_20_gram409_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram408_left 0 0 5 7 (-103732232286695) false).map Grid.toRows)
private def box30328_20_gram409_left : Option (Grid 12) := box30328_20_gram409_leftRows.map Grid.ofRows
private theorem box30328_20_gram409_left_eq : splitChild? row30328Orientation.signs box30328_20_gram408_left 0 0 5 7 (-103732232286695) false = box30328_20_gram409_left := by decide +kernel

private def box30328_20_gram409_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram408_left 0 0 5 7 (-103732232286695) true).map Grid.toRows)
private def box30328_20_gram409_right : Option (Grid 12) := box30328_20_gram409_rightRows.map Grid.ofRows
private theorem box30328_20_gram409_right_eq : splitChild? row30328Orientation.signs box30328_20_gram408_left 0 0 5 7 (-103732232286695) true = box30328_20_gram409_right := by decide +kernel

private def box30328_20_gram410_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram409_left.bind (run row30328Orientation.signs 7 0xa2b5b2a66052a6b765b7b3a7ba75))).map Grid.toRows)
private def box30328_20_gram410_run0 : Option (Grid 12) := box30328_20_gram410_run0Rows.map Grid.ofRows
private theorem box30328_20_gram410_run0_eq : (box30328_20_gram409_left.bind (run row30328Orientation.signs 7 0xa2b5b2a66052a6b765b7b3a7ba75)) = box30328_20_gram410_run0 := by decide +kernel

private theorem box30328_20_gram410_run : box30328_20_gram409_left.bind (run row30328Orientation.signs 7 0xa2b5b2a66052a6b765b7b3a7ba75) = box30328_20_gram410_run0 :=
  box30328_20_gram410_run0_eq

private def box30328_20_gram410_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram410_run0 0 0 0 5 (196213132580240) false).map Grid.toRows)
private def box30328_20_gram410_left : Option (Grid 12) := box30328_20_gram410_leftRows.map Grid.ofRows
private theorem box30328_20_gram410_left_eq : splitChild? row30328Orientation.signs box30328_20_gram410_run0 0 0 0 5 (196213132580240) false = box30328_20_gram410_left := by decide +kernel

private def box30328_20_gram410_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram410_run0 0 0 0 5 (196213132580240) true).map Grid.toRows)
private def box30328_20_gram410_right : Option (Grid 12) := box30328_20_gram410_rightRows.map Grid.ofRows
private theorem box30328_20_gram410_right_eq : splitChild? row30328Orientation.signs box30328_20_gram410_run0 0 0 0 5 (196213132580240) true = box30328_20_gram410_right := by decide +kernel

private def box30328_20_gram411_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram410_left.bind (run row30328Orientation.signs 32 0x8752873232707260762082b672858673607372a0873063b8807380a2a05182a06370b310a8b782b68675a17587658073657263723172a0726072b052b271b071b051a05132707120721072b5b1a571a58765a15221506520))).map Grid.toRows)
private def box30328_20_gram411_run0 : Option (Grid 12) := box30328_20_gram411_run0Rows.map Grid.ofRows
private theorem box30328_20_gram411_run0_eq : (box30328_20_gram410_left.bind (run row30328Orientation.signs 32 0x8752873232707260762082b672858673607372a0873063b8807380a2a05182a06370b310a8b782b68675a17587658073657263723172a0726072b052b271b071b051a05132707120721072b5b1a571a58765a15221506520)) = box30328_20_gram411_run0 := by decide +kernel

private def box30328_20_gram411_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram411_run0.bind (run row30328Orientation.signs 12 0x8752873232707260762082b672858673607372a0873063b8))).map Grid.toRows)
private def box30328_20_gram411_run32 : Option (Grid 12) := box30328_20_gram411_run32Rows.map Grid.ofRows
private theorem box30328_20_gram411_run32_eq : (box30328_20_gram411_run0.bind (run row30328Orientation.signs 12 0x8752873232707260762082b672858673607372a0873063b8)) = box30328_20_gram411_run32 := by decide +kernel

private theorem box30328_20_gram411_run : box30328_20_gram410_left.bind (run row30328Orientation.signs 44 0x8752873232707260762082b672858673607372a0873063b8807380a2a05182a06370b310a8b782b68675a17587658073657263723172a0726072b052b271b071b051a05132707120721072b5b1a571a58765a15221506520) = box30328_20_gram411_run32 :=
  run_from_eq row30328Orientation.signs 32 12 0x8752873232707260762082b672858673607372a0873063b8807380a2a05182a06370b310a8b782b68675a17587658073657263723172a0726072b052b271b071b051a05132707120721072b5b1a571a58765a15221506520 box30328_20_gram411_run0_eq (box30328_20_gram411_run32_eq)

def box30328_20_gram411 : Tree 12 := .close 44 0x8752873232707260762082b672858673607372a0873063b8807380a2a05182a06370b310a8b782b68675a17587658073657263723172a0726072b052b271b071b051a05132707120721072b5b1a571a58765a15221506520
private theorem box30328_20_gram411_checked : box30328_20_gram411.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram410_left = true :=
  Tree.checkToFrom_close_eq box30328_20_gram411_run (by decide +kernel)

private def box30328_20_gram412_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram410_right.bind (run row30328Orientation.signs 32 0x8763768063708730763063b880b6b3768765867380736073b062605263708730652063b8b3768765867360738052605282a06370652063b8a8b7b37686738073607363b882b6b376876586736370652063b8b376867587656052a0516370652063a263726052b251b05132706520721072b5b1a571a5a152605221506520))).map Grid.toRows)
private def box30328_20_gram412_run0 : Option (Grid 12) := box30328_20_gram412_run0Rows.map Grid.ofRows
private theorem box30328_20_gram412_run0_eq : (box30328_20_gram410_right.bind (run row30328Orientation.signs 32 0x8763768063708730763063b880b6b3768765867380736073b062605263708730652063b8b3768765867360738052605282a06370652063b8a8b7b37686738073607363b882b6b376876586736370652063b8b376867587656052a0516370652063a263726052b251b05132706520721072b5b1a571a5a152605221506520)) = box30328_20_gram412_run0 := by decide +kernel

private def box30328_20_gram412_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram412_run0.bind (run row30328Orientation.signs 31 0x8763768063708730763063b880b6b3768765867380736073b062605263708730652063b8b3768765867360738052605282a06370652063b8a8b7b3768673))).map Grid.toRows)
private def box30328_20_gram412_run32 : Option (Grid 12) := box30328_20_gram412_run32Rows.map Grid.ofRows
private theorem box30328_20_gram412_run32_eq : (box30328_20_gram412_run0.bind (run row30328Orientation.signs 31 0x8763768063708730763063b880b6b3768765867380736073b062605263708730652063b8b3768765867360738052605282a06370652063b8a8b7b3768673)) = box30328_20_gram412_run32 := by decide +kernel

private theorem box30328_20_gram412_run : box30328_20_gram410_right.bind (run row30328Orientation.signs 63 0x8763768063708730763063b880b6b3768765867380736073b062605263708730652063b8b3768765867360738052605282a06370652063b8a8b7b37686738073607363b882b6b376876586736370652063b8b376867587656052a0516370652063a263726052b251b05132706520721072b5b1a571a5a152605221506520) = box30328_20_gram412_run32 :=
  run_from_eq row30328Orientation.signs 32 31 0x8763768063708730763063b880b6b3768765867380736073b062605263708730652063b8b3768765867360738052605282a06370652063b8a8b7b37686738073607363b882b6b376876586736370652063b8b376867587656052a0516370652063a263726052b251b05132706520721072b5b1a571a5a152605221506520 box30328_20_gram412_run0_eq (box30328_20_gram412_run32_eq)

def box30328_20_gram412 : Tree 12 := .close 63 0x8763768063708730763063b880b6b3768765867380736073b062605263708730652063b8b3768765867360738052605282a06370652063b8a8b7b37686738073607363b882b6b376876586736370652063b8b376867587656052a0516370652063a263726052b251b05132706520721072b5b1a571a5a152605221506520
private theorem box30328_20_gram412_checked : box30328_20_gram412.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram410_right = true :=
  Tree.checkToFrom_close_eq box30328_20_gram412_run (by decide +kernel)

def box30328_20_gram410 : Tree 12 := .split 7 0xa2b5b2a66052a6b765b7b3a7ba75 0 5 (196213132580240) box30328_20_gram411 box30328_20_gram412
private theorem box30328_20_gram410_checked : box30328_20_gram410.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram409_left = true :=
  Tree.checkToFrom_split_eq box30328_20_gram410_run box30328_20_gram410_left_eq box30328_20_gram410_right_eq box30328_20_gram411_checked box30328_20_gram412_checked

private def box30328_20_gram413_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram409_right.bind (run row30328Orientation.signs 32 0x8073805282a087608730a8b782b680738052605282a0867087608730652080738052605282a06570a8b782b6b2a6a076a6b5867587658073605265b765a787b5ba75))).map Grid.toRows)
private def box30328_20_gram413_run0 : Option (Grid 12) := box30328_20_gram413_run0Rows.map Grid.ofRows
private theorem box30328_20_gram413_run0_eq : (box30328_20_gram409_right.bind (run row30328Orientation.signs 32 0x8073805282a087608730a8b782b680738052605282a0867087608730652080738052605282a06570a8b782b6b2a6a076a6b5867587658073605265b765a787b5ba75)) = box30328_20_gram413_run0 := by decide +kernel

private def box30328_20_gram413_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram413_run0.bind (run row30328Orientation.signs 1 0x8073))).map Grid.toRows)
private def box30328_20_gram413_run32 : Option (Grid 12) := box30328_20_gram413_run32Rows.map Grid.ofRows
private theorem box30328_20_gram413_run32_eq : (box30328_20_gram413_run0.bind (run row30328Orientation.signs 1 0x8073)) = box30328_20_gram413_run32 := by decide +kernel

private theorem box30328_20_gram413_run : box30328_20_gram409_right.bind (run row30328Orientation.signs 33 0x8073805282a087608730a8b782b680738052605282a0867087608730652080738052605282a06570a8b782b6b2a6a076a6b5867587658073605265b765a787b5ba75) = box30328_20_gram413_run32 :=
  run_from_eq row30328Orientation.signs 32 1 0x8073805282a087608730a8b782b680738052605282a0867087608730652080738052605282a06570a8b782b6b2a6a076a6b5867587658073605265b765a787b5ba75 box30328_20_gram413_run0_eq (box30328_20_gram413_run32_eq)

def box30328_20_gram413 : Tree 12 := .close 33 0x8073805282a087608730a8b782b680738052605282a0867087608730652080738052605282a06570a8b782b6b2a6a076a6b5867587658073605265b765a787b5ba75
private theorem box30328_20_gram413_checked : box30328_20_gram413.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram409_right = true :=
  Tree.checkToFrom_close_eq box30328_20_gram413_run (by decide +kernel)

def box30328_20_gram409 : Tree 12 := .split 0 0x0 5 7 (-103732232286695) box30328_20_gram410 box30328_20_gram413
private theorem box30328_20_gram409_checked : box30328_20_gram409.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram408_left = true :=
  Tree.checkToFrom_split_eq box30328_20_gram409_run box30328_20_gram409_left_eq box30328_20_gram409_right_eq box30328_20_gram410_checked box30328_20_gram413_checked

private def box30328_20_gram414_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram408_right.bind (run row30328Orientation.signs 2 0x72a0a073))).map Grid.toRows)
private def box30328_20_gram414_run0 : Option (Grid 12) := box30328_20_gram414_run0Rows.map Grid.ofRows
private theorem box30328_20_gram414_run0_eq : (box30328_20_gram408_right.bind (run row30328Orientation.signs 2 0x72a0a073)) = box30328_20_gram414_run0 := by decide +kernel

private theorem box30328_20_gram414_run : box30328_20_gram408_right.bind (run row30328Orientation.signs 2 0x72a0a073) = box30328_20_gram414_run0 :=
  box30328_20_gram414_run0_eq

private def box30328_20_gram414_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram414_run0 0 0 5 7 (-103732232286695) false).map Grid.toRows)
private def box30328_20_gram414_left : Option (Grid 12) := box30328_20_gram414_leftRows.map Grid.ofRows
private theorem box30328_20_gram414_left_eq : splitChild? row30328Orientation.signs box30328_20_gram414_run0 0 0 5 7 (-103732232286695) false = box30328_20_gram414_left := by decide +kernel

private def box30328_20_gram414_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram414_run0 0 0 5 7 (-103732232286695) true).map Grid.toRows)
private def box30328_20_gram414_right : Option (Grid 12) := box30328_20_gram414_rightRows.map Grid.ofRows
private theorem box30328_20_gram414_right_eq : splitChild? row30328Orientation.signs box30328_20_gram414_run0 0 0 5 7 (-103732232286695) true = box30328_20_gram414_right := by decide +kernel

private def box30328_20_gram415_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram414_left.bind (run row30328Orientation.signs 32 0x8752873282a032707260a8b782b672b586758765b26560736052652063b8b3768673607363b8b37672a06370807363a26372a0526052327065b7b3a7a2b572b5ba758675))).map Grid.toRows)
private def box30328_20_gram415_run0 : Option (Grid 12) := box30328_20_gram415_run0Rows.map Grid.ofRows
private theorem box30328_20_gram415_run0_eq : (box30328_20_gram414_left.bind (run row30328Orientation.signs 32 0x8752873282a032707260a8b782b672b586758765b26560736052652063b8b3768673607363b8b37672a06370807363a26372a0526052327065b7b3a7a2b572b5ba758675)) = box30328_20_gram415_run0 := by decide +kernel

private def box30328_20_gram415_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram415_run0.bind (run row30328Orientation.signs 2 0x87528732))).map Grid.toRows)
private def box30328_20_gram415_run32 : Option (Grid 12) := box30328_20_gram415_run32Rows.map Grid.ofRows
private theorem box30328_20_gram415_run32_eq : (box30328_20_gram415_run0.bind (run row30328Orientation.signs 2 0x87528732)) = box30328_20_gram415_run32 := by decide +kernel

private theorem box30328_20_gram415_run : box30328_20_gram414_left.bind (run row30328Orientation.signs 34 0x8752873282a032707260a8b782b672b586758765b26560736052652063b8b3768673607363b8b37672a06370807363a26372a0526052327065b7b3a7a2b572b5ba758675) = box30328_20_gram415_run32 :=
  run_from_eq row30328Orientation.signs 32 2 0x8752873282a032707260a8b782b672b586758765b26560736052652063b8b3768673607363b8b37672a06370807363a26372a0526052327065b7b3a7a2b572b5ba758675 box30328_20_gram415_run0_eq (box30328_20_gram415_run32_eq)

def box30328_20_gram415 : Tree 12 := .close 34 0x8752873282a032707260a8b782b672b586758765b26560736052652063b8b3768673607363b8b37672a06370807363a26372a0526052327065b7b3a7a2b572b5ba758675
private theorem box30328_20_gram415_checked : box30328_20_gram415.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram414_left = true :=
  Tree.checkToFrom_close_eq box30328_20_gram415_run (by decide +kernel)

private def box30328_20_gram416_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram414_right.bind (run row30328Orientation.signs 22 0x8073805282a0a86087608730a8b782b680b6a076a6b5a2b5867587658073b052605265b765a7b2a687b5ba75))).map Grid.toRows)
private def box30328_20_gram416_run0 : Option (Grid 12) := box30328_20_gram416_run0Rows.map Grid.ofRows
private theorem box30328_20_gram416_run0_eq : (box30328_20_gram414_right.bind (run row30328Orientation.signs 22 0x8073805282a0a86087608730a8b782b680b6a076a6b5a2b5867587658073b052605265b765a7b2a687b5ba75)) = box30328_20_gram416_run0 := by decide +kernel

private theorem box30328_20_gram416_run : box30328_20_gram414_right.bind (run row30328Orientation.signs 22 0x8073805282a0a86087608730a8b782b680b6a076a6b5a2b5867587658073b052605265b765a7b2a687b5ba75) = box30328_20_gram416_run0 :=
  box30328_20_gram416_run0_eq

def box30328_20_gram416 : Tree 12 := .close 22 0x8073805282a0a86087608730a8b782b680b6a076a6b5a2b5867587658073b052605265b765a7b2a687b5ba75
private theorem box30328_20_gram416_checked : box30328_20_gram416.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram414_right = true :=
  Tree.checkToFrom_close_eq box30328_20_gram416_run (by decide +kernel)

def box30328_20_gram414 : Tree 12 := .split 2 0x72a0a073 5 7 (-103732232286695) box30328_20_gram415 box30328_20_gram416
private theorem box30328_20_gram414_checked : box30328_20_gram414.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram408_right = true :=
  Tree.checkToFrom_split_eq box30328_20_gram414_run box30328_20_gram414_left_eq box30328_20_gram414_right_eq box30328_20_gram415_checked box30328_20_gram416_checked

def box30328_20_gram408 : Tree 12 := .split 0 0x0 0 7 (93128684350646) box30328_20_gram409 box30328_20_gram414
private theorem box30328_20_gram408_checked : box30328_20_gram408.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram400_right = true :=
  Tree.checkToFrom_split_eq box30328_20_gram408_run box30328_20_gram408_left_eq box30328_20_gram408_right_eq box30328_20_gram409_checked box30328_20_gram414_checked

def box30328_20_gram400 : Tree 12 := .split 8 0xb2a672b5a6b765b7b2a687b5a6b5ba75 0 5 (184759304999174) box30328_20_gram401 box30328_20_gram408
private theorem box30328_20_gram400_checked : box30328_20_gram400.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram399_left = true :=
  Tree.checkToFrom_split_eq box30328_20_gram400_run box30328_20_gram400_left_eq box30328_20_gram400_right_eq box30328_20_gram401_checked box30328_20_gram408_checked

private def box30328_20_gram417_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram399_right.bind (run row30328Orientation.signs 2 0xb0a6ba75))).map Grid.toRows)
private def box30328_20_gram417_run0 : Option (Grid 12) := box30328_20_gram417_run0Rows.map Grid.ofRows
private theorem box30328_20_gram417_run0_eq : (box30328_20_gram399_right.bind (run row30328Orientation.signs 2 0xb0a6ba75)) = box30328_20_gram417_run0 := by decide +kernel

private theorem box30328_20_gram417_run : box30328_20_gram399_right.bind (run row30328Orientation.signs 2 0xb0a6ba75) = box30328_20_gram417_run0 :=
  box30328_20_gram417_run0_eq

def box30328_20_gram417 : Tree 12 := .close 2 0xb0a6ba75
private theorem box30328_20_gram417_checked : box30328_20_gram417.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram399_right = true :=
  Tree.checkToFrom_close_eq box30328_20_gram417_run (by decide +kernel)

def box30328_20_gram399 : Tree 12 := .split 1 0xa073 5 7 (-84341197657057) box30328_20_gram400 box30328_20_gram417
private theorem box30328_20_gram399_checked : box30328_20_gram399.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram389_right = true :=
  Tree.checkToFrom_split_eq box30328_20_gram399_run box30328_20_gram399_left_eq box30328_20_gram399_right_eq box30328_20_gram400_checked box30328_20_gram417_checked

def box30328_20_gram389 : Tree 12 := .split 2 0xa0526052 0 7 (70221029188514) box30328_20_gram390 box30328_20_gram399
private theorem box30328_20_gram389_checked : box30328_20_gram389.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram379_right = true :=
  Tree.checkToFrom_split_eq box30328_20_gram389_run box30328_20_gram389_left_eq box30328_20_gram389_right_eq box30328_20_gram390_checked box30328_20_gram399_checked

def box30328_20_gram379 : Tree 12 := .split 2 0x65b765a7 0 5 (161851649837042) box30328_20_gram380 box30328_20_gram389
theorem box30328_20_gram379_checked : box30328_20_gram379.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram133_right = true :=
  Tree.checkToFrom_split_eq box30328_20_gram379_run box30328_20_gram379_left_eq box30328_20_gram379_right_eq box30328_20_gram380_checked box30328_20_gram389_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
