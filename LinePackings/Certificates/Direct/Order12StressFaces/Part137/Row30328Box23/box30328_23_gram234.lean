module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box23.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box23.Bounds

/-! # Gram checks for row 30328 on coherence interval 23

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_23_gram234_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram184_right.bind (run row30328Orientation.signs 3 0x612040512150))).map Grid.toRows)
private def box30328_23_gram234_run0 : Option (Grid 12) := box30328_23_gram234_run0Rows.map Grid.ofRows
private theorem box30328_23_gram234_run0_eq : (box30328_23_gram184_right.bind (run row30328Orientation.signs 3 0x612040512150)) = box30328_23_gram234_run0 := by decide +kernel

private theorem box30328_23_gram234_run : box30328_23_gram184_right.bind (run row30328Orientation.signs 3 0x612040512150) = box30328_23_gram234_run0 :=
  box30328_23_gram234_run0_eq

private def box30328_23_gram234_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram234_run0 0 0 0 7 (94359057447178) false).map Grid.toRows)
private def box30328_23_gram234_left : Option (Grid 12) := box30328_23_gram234_leftRows.map Grid.ofRows
private theorem box30328_23_gram234_left_eq : splitChild? row30328Orientation.signs box30328_23_gram234_run0 0 0 0 7 (94359057447178) false = box30328_23_gram234_left := by decide +kernel

private def box30328_23_gram234_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram234_run0 0 0 0 7 (94359057447178) true).map Grid.toRows)
private def box30328_23_gram234_right : Option (Grid 12) := box30328_23_gram234_rightRows.map Grid.ofRows
private theorem box30328_23_gram234_right_eq : splitChild? row30328Orientation.signs box30328_23_gram234_run0 0 0 0 7 (94359057447178) true = box30328_23_gram234_right := by decide +kernel

private theorem box30328_23_gram235_run : box30328_23_gram234_left.bind (run row30328Orientation.signs 0 0x0) = box30328_23_gram234_left :=
  run_from_zero row30328Orientation.signs 0 box30328_23_gram234_left

private def box30328_23_gram235_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram234_left 0 0 5 7 (-187456383755066) false).map Grid.toRows)
private def box30328_23_gram235_left : Option (Grid 12) := box30328_23_gram235_leftRows.map Grid.ofRows
private theorem box30328_23_gram235_left_eq : splitChild? row30328Orientation.signs box30328_23_gram234_left 0 0 5 7 (-187456383755066) false = box30328_23_gram235_left := by decide +kernel

private def box30328_23_gram235_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram234_left 0 0 5 7 (-187456383755066) true).map Grid.toRows)
private def box30328_23_gram235_right : Option (Grid 12) := box30328_23_gram235_rightRows.map Grid.ofRows
private theorem box30328_23_gram235_right_eq : splitChild? row30328Orientation.signs box30328_23_gram234_left 0 0 5 7 (-187456383755066) true = box30328_23_gram235_right := by decide +kernel

private def box30328_23_gram236_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram235_left.bind (run row30328Orientation.signs 14 0x72b571a574b1a1b0b2a0a0b571a5b0a5b052a051a8b5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_23_gram236_run0 : Option (Grid 12) := box30328_23_gram236_run0Rows.map Grid.ofRows
private theorem box30328_23_gram236_run0_eq : (box30328_23_gram235_left.bind (run row30328Orientation.signs 14 0x72b571a574b1a1b0b2a0a0b571a5b0a5b052a051a8b5a1b5b2a5ba75)) = box30328_23_gram236_run0 := by decide +kernel

private theorem box30328_23_gram236_run : box30328_23_gram235_left.bind (run row30328Orientation.signs 14 0x72b571a574b1a1b0b2a0a0b571a5b0a5b052a051a8b5a1b5b2a5ba75) = box30328_23_gram236_run0 :=
  box30328_23_gram236_run0_eq

private def box30328_23_gram236_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram236_run0 0 0 0 5 (151290085734442) false).map Grid.toRows)
private def box30328_23_gram236_left : Option (Grid 12) := box30328_23_gram236_leftRows.map Grid.ofRows
private theorem box30328_23_gram236_left_eq : splitChild? row30328Orientation.signs box30328_23_gram236_run0 0 0 0 5 (151290085734442) false = box30328_23_gram236_left := by decide +kernel

private def box30328_23_gram236_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram236_run0 0 0 0 5 (151290085734442) true).map Grid.toRows)
private def box30328_23_gram236_right : Option (Grid 12) := box30328_23_gram236_rightRows.map Grid.ofRows
private theorem box30328_23_gram236_right_eq : splitChild? row30328Orientation.signs box30328_23_gram236_run0 0 0 0 5 (151290085734442) true = box30328_23_gram236_right := by decide +kernel

private def box30328_23_gram237_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram236_left.bind (run row30328Orientation.signs 11 0x6372a1b0b3a032a0a3704210a0b5b0a5b052a0512150))).map Grid.toRows)
private def box30328_23_gram237_run0 : Option (Grid 12) := box30328_23_gram237_run0Rows.map Grid.ofRows
private theorem box30328_23_gram237_run0_eq : (box30328_23_gram236_left.bind (run row30328Orientation.signs 11 0x6372a1b0b3a032a0a3704210a0b5b0a5b052a0512150)) = box30328_23_gram237_run0 := by decide +kernel

private theorem box30328_23_gram237_run : box30328_23_gram236_left.bind (run row30328Orientation.signs 11 0x6372a1b0b3a032a0a3704210a0b5b0a5b052a0512150) = box30328_23_gram237_run0 :=
  box30328_23_gram237_run0_eq

private def box30328_23_gram237_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram237_run0 0 0 0 7 (82972851789725) false).map Grid.toRows)
private def box30328_23_gram237_left : Option (Grid 12) := box30328_23_gram237_leftRows.map Grid.ofRows
private theorem box30328_23_gram237_left_eq : splitChild? row30328Orientation.signs box30328_23_gram237_run0 0 0 0 7 (82972851789725) false = box30328_23_gram237_left := by decide +kernel

private def box30328_23_gram237_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram237_run0 0 0 0 7 (82972851789725) true).map Grid.toRows)
private def box30328_23_gram237_right : Option (Grid 12) := box30328_23_gram237_rightRows.map Grid.ofRows
private theorem box30328_23_gram237_right_eq : splitChild? row30328Orientation.signs box30328_23_gram237_run0 0 0 0 7 (82972851789725) true = box30328_23_gram237_right := by decide +kernel

private def box30328_23_gram238_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram237_left.bind (run row30328Orientation.signs 32 0x42a742b6b47164714271746161b0a480748064a9748380736073408187b0a6b0b2a0a480a8706370a8508730813063b8807360738653617260728052653287b063b882b686538052653263b882b6865372a0637063b8825386a082308073a8538753a3725310321043b853b765b071b065a0317031b7a0b5b0a5a672607271b072a0ba70b370))).map Grid.toRows)
private def box30328_23_gram238_run0 : Option (Grid 12) := box30328_23_gram238_run0Rows.map Grid.ofRows
private theorem box30328_23_gram238_run0_eq : (box30328_23_gram237_left.bind (run row30328Orientation.signs 32 0x42a742b6b47164714271746161b0a480748064a9748380736073408187b0a6b0b2a0a480a8706370a8508730813063b8807360738653617260728052653287b063b882b686538052653263b882b6865372a0637063b8825386a082308073a8538753a3725310321043b853b765b071b065a0317031b7a0b5b0a5a672607271b072a0ba70b370)) = box30328_23_gram238_run0 := by decide +kernel

private def box30328_23_gram238_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram238_run0.bind (run row30328Orientation.signs 32 0x42a742b6b47164714271746161b0a480748064a9748380736073408187b0a6b0b2a0a480a8706370a8508730813063b8807360738653617260728052653287b063b882b68653))).map Grid.toRows)
private def box30328_23_gram238_run32 : Option (Grid 12) := box30328_23_gram238_run32Rows.map Grid.ofRows
private theorem box30328_23_gram238_run32_eq : (box30328_23_gram238_run0.bind (run row30328Orientation.signs 32 0x42a742b6b47164714271746161b0a480748064a9748380736073408187b0a6b0b2a0a480a8706370a8508730813063b8807360738653617260728052653287b063b882b68653)) = box30328_23_gram238_run32 := by decide +kernel

private def box30328_23_gram238_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram238_run32.bind (run row30328Orientation.signs 3 0x42a742b6b471))).map Grid.toRows)
private def box30328_23_gram238_run64 : Option (Grid 12) := box30328_23_gram238_run64Rows.map Grid.ofRows
private theorem box30328_23_gram238_run64_eq : (box30328_23_gram238_run32.bind (run row30328Orientation.signs 3 0x42a742b6b471)) = box30328_23_gram238_run64 := by decide +kernel

private theorem box30328_23_gram238_run : box30328_23_gram237_left.bind (run row30328Orientation.signs 67 0x42a742b6b47164714271746161b0a480748064a9748380736073408187b0a6b0b2a0a480a8706370a8508730813063b8807360738653617260728052653287b063b882b686538052653263b882b6865372a0637063b8825386a082308073a8538753a3725310321043b853b765b071b065a0317031b7a0b5b0a5a672607271b072a0ba70b370) = box30328_23_gram238_run64 :=
  run_from_eq row30328Orientation.signs 32 35 0x42a742b6b47164714271746161b0a480748064a9748380736073408187b0a6b0b2a0a480a8706370a8508730813063b8807360738653617260728052653287b063b882b686538052653263b882b6865372a0637063b8825386a082308073a8538753a3725310321043b853b765b071b065a0317031b7a0b5b0a5a672607271b072a0ba70b370 box30328_23_gram238_run0_eq (run_from_eq row30328Orientation.signs 32 3 0x42a742b6b47164714271746161b0a480748064a9748380736073408187b0a6b0b2a0a480a8706370a8508730813063b8807360738653617260728052653287b063b882b68653 box30328_23_gram238_run32_eq (box30328_23_gram238_run64_eq))

def box30328_23_gram238 : Tree 12 := .close 67 0x42a742b6b47164714271746161b0a480748064a9748380736073408187b0a6b0b2a0a480a8706370a8508730813063b8807360738653617260728052653287b063b882b686538052653263b882b6865372a0637063b8825386a082308073a8538753a3725310321043b853b765b071b065a0317031b7a0b5b0a5a672607271b072a0ba70b370
private theorem box30328_23_gram238_checked : box30328_23_gram238.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram237_left = true :=
  Tree.checkToFrom_close_eq box30328_23_gram238_run (by decide +kernel)

private def box30328_23_gram239_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram237_right.bind (run row30328Orientation.signs 3 0x315053b7b370))).map Grid.toRows)
private def box30328_23_gram239_run0 : Option (Grid 12) := box30328_23_gram239_run0Rows.map Grid.ofRows
private theorem box30328_23_gram239_run0_eq : (box30328_23_gram237_right.bind (run row30328Orientation.signs 3 0x315053b7b370)) = box30328_23_gram239_run0 := by decide +kernel

private theorem box30328_23_gram239_run : box30328_23_gram237_right.bind (run row30328Orientation.signs 3 0x315053b7b370) = box30328_23_gram239_run0 :=
  box30328_23_gram239_run0_eq

private def box30328_23_gram239_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram239_run0 0 0 5 7 (-197838748888387) false).map Grid.toRows)
private def box30328_23_gram239_left : Option (Grid 12) := box30328_23_gram239_leftRows.map Grid.ofRows
private theorem box30328_23_gram239_left_eq : splitChild? row30328Orientation.signs box30328_23_gram239_run0 0 0 5 7 (-197838748888387) false = box30328_23_gram239_left := by decide +kernel

private def box30328_23_gram239_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram239_run0 0 0 5 7 (-197838748888387) true).map Grid.toRows)
private def box30328_23_gram239_right : Option (Grid 12) := box30328_23_gram239_rightRows.map Grid.ofRows
private theorem box30328_23_gram239_right_eq : splitChild? row30328Orientation.signs box30328_23_gram239_run0 0 0 5 7 (-197838748888387) true = box30328_23_gram239_right := by decide +kernel

private def box30328_23_gram240_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram239_left.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_23_gram240_run0 : Option (Grid 12) := box30328_23_gram240_run0Rows.map Grid.ofRows
private theorem box30328_23_gram240_run0_eq : (box30328_23_gram239_left.bind (run row30328Orientation.signs 1 0x7150)) = box30328_23_gram240_run0 := by decide +kernel

private theorem box30328_23_gram240_run : box30328_23_gram239_left.bind (run row30328Orientation.signs 1 0x7150) = box30328_23_gram240_run0 :=
  box30328_23_gram240_run0_eq

def box30328_23_gram240 : Tree 12 := .close 1 0x7150
private theorem box30328_23_gram240_checked : box30328_23_gram240.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram239_left = true :=
  Tree.checkToFrom_close_eq box30328_23_gram240_run (by decide +kernel)

private def box30328_23_gram241_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram239_right.bind (run row30328Orientation.signs 32 0x918498729172815087308130807397a28762805282b692a68653a253825363a2a3726372a6b065b086a05310321053b765b2a672607271b072a0b3703170b250823031b772b5a0b571a5b0a5ba758073a85387535370))).map Grid.toRows)
private def box30328_23_gram241_run0 : Option (Grid 12) := box30328_23_gram241_run0Rows.map Grid.ofRows
private theorem box30328_23_gram241_run0_eq : (box30328_23_gram239_right.bind (run row30328Orientation.signs 32 0x918498729172815087308130807397a28762805282b692a68653a253825363a2a3726372a6b065b086a05310321053b765b2a672607271b072a0b3703170b250823031b772b5a0b571a5b0a5ba758073a85387535370)) = box30328_23_gram241_run0 := by decide +kernel

private def box30328_23_gram241_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram241_run0.bind (run row30328Orientation.signs 11 0x918498729172815087308130807397a28762805282b6))).map Grid.toRows)
private def box30328_23_gram241_run32 : Option (Grid 12) := box30328_23_gram241_run32Rows.map Grid.ofRows
private theorem box30328_23_gram241_run32_eq : (box30328_23_gram241_run0.bind (run row30328Orientation.signs 11 0x918498729172815087308130807397a28762805282b6)) = box30328_23_gram241_run32 := by decide +kernel

private theorem box30328_23_gram241_run : box30328_23_gram239_right.bind (run row30328Orientation.signs 43 0x918498729172815087308130807397a28762805282b692a68653a253825363a2a3726372a6b065b086a05310321053b765b2a672607271b072a0b3703170b250823031b772b5a0b571a5b0a5ba758073a85387535370) = box30328_23_gram241_run32 :=
  run_from_eq row30328Orientation.signs 32 11 0x918498729172815087308130807397a28762805282b692a68653a253825363a2a3726372a6b065b086a05310321053b765b2a672607271b072a0b3703170b250823031b772b5a0b571a5b0a5ba758073a85387535370 box30328_23_gram241_run0_eq (box30328_23_gram241_run32_eq)

def box30328_23_gram241 : Tree 12 := .close 43 0x918498729172815087308130807397a28762805282b692a68653a253825363a2a3726372a6b065b086a05310321053b765b2a672607271b072a0b3703170b250823031b772b5a0b571a5b0a5ba758073a85387535370
private theorem box30328_23_gram241_checked : box30328_23_gram241.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram239_right = true :=
  Tree.checkToFrom_close_eq box30328_23_gram241_run (by decide +kernel)

def box30328_23_gram239 : Tree 12 := .split 3 0x315053b7b370 5 7 (-197838748888387) box30328_23_gram240 box30328_23_gram241
private theorem box30328_23_gram239_checked : box30328_23_gram239.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram237_right = true :=
  Tree.checkToFrom_split_eq box30328_23_gram239_run box30328_23_gram239_left_eq box30328_23_gram239_right_eq box30328_23_gram240_checked box30328_23_gram241_checked

def box30328_23_gram237 : Tree 12 := .split 11 0x6372a1b0b3a032a0a3704210a0b5b0a5b052a0512150 0 7 (82972851789725) box30328_23_gram238 box30328_23_gram239
private theorem box30328_23_gram237_checked : box30328_23_gram237.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram236_left = true :=
  Tree.checkToFrom_split_eq box30328_23_gram237_run box30328_23_gram237_left_eq box30328_23_gram237_right_eq box30328_23_gram238_checked box30328_23_gram239_checked

private def box30328_23_gram242_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram236_right.bind (run row30328Orientation.signs 17 0xa0b5b0a5b3a0ba506372b052a051a1b0b2a032a0a370a0b5b0a5b052a05140512150))).map Grid.toRows)
private def box30328_23_gram242_run0 : Option (Grid 12) := box30328_23_gram242_run0Rows.map Grid.ofRows
private theorem box30328_23_gram242_run0_eq : (box30328_23_gram236_right.bind (run row30328Orientation.signs 17 0xa0b5b0a5b3a0ba506372b052a051a1b0b2a032a0a370a0b5b0a5b052a05140512150)) = box30328_23_gram242_run0 := by decide +kernel

private theorem box30328_23_gram242_run : box30328_23_gram236_right.bind (run row30328Orientation.signs 17 0xa0b5b0a5b3a0ba506372b052a051a1b0b2a032a0a370a0b5b0a5b052a05140512150) = box30328_23_gram242_run0 :=
  box30328_23_gram242_run0_eq

private def box30328_23_gram242_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram242_run0 0 0 0 7 (82972851789725) false).map Grid.toRows)
private def box30328_23_gram242_left : Option (Grid 12) := box30328_23_gram242_leftRows.map Grid.ofRows
private theorem box30328_23_gram242_left_eq : splitChild? row30328Orientation.signs box30328_23_gram242_run0 0 0 0 7 (82972851789725) false = box30328_23_gram242_left := by decide +kernel

private def box30328_23_gram242_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram242_run0 0 0 0 7 (82972851789725) true).map Grid.toRows)
private def box30328_23_gram242_right : Option (Grid 12) := box30328_23_gram242_rightRows.map Grid.ofRows
private theorem box30328_23_gram242_right_eq : splitChild? row30328Orientation.signs box30328_23_gram242_run0 0 0 0 7 (82972851789725) true = box30328_23_gram242_right := by decide +kernel

private def box30328_23_gram243_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram242_left.bind (run row30328Orientation.signs 32 0x6341643143803150431064a963b853b7b38740b6b0a58672805260524081b47164717461a05187b0a6b0a1b061b072a0a4807480a870a8508730813064a9658782b6748360738653a253617260728052653272a0a480a870a370a850873063b843b882b6a0b58653b05280526532a6b063b882b6865365b2b2a063b8867380738753a25382535310321082a0637031708230312053b78073a8538753607271b072a032a0b370a3705370))).map Grid.toRows)
private def box30328_23_gram243_run0 : Option (Grid 12) := box30328_23_gram243_run0Rows.map Grid.ofRows
private theorem box30328_23_gram243_run0_eq : (box30328_23_gram242_left.bind (run row30328Orientation.signs 32 0x6341643143803150431064a963b853b7b38740b6b0a58672805260524081b47164717461a05187b0a6b0a1b061b072a0a4807480a870a8508730813064a9658782b6748360738653a253617260728052653272a0a480a870a370a850873063b843b882b6a0b58653b05280526532a6b063b882b6865365b2b2a063b8867380738753a25382535310321082a0637031708230312053b78073a8538753607271b072a032a0b370a3705370)) = box30328_23_gram243_run0 := by decide +kernel

private def box30328_23_gram243_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram243_run0.bind (run row30328Orientation.signs 32 0x6341643143803150431064a963b853b7b38740b6b0a58672805260524081b47164717461a05187b0a6b0a1b061b072a0a4807480a870a8508730813064a9658782b6748360738653a253617260728052653272a0a480a870a370a850873063b843b882b6a0b58653b052))).map Grid.toRows)
private def box30328_23_gram243_run32 : Option (Grid 12) := box30328_23_gram243_run32Rows.map Grid.ofRows
private theorem box30328_23_gram243_run32_eq : (box30328_23_gram243_run0.bind (run row30328Orientation.signs 32 0x6341643143803150431064a963b853b7b38740b6b0a58672805260524081b47164717461a05187b0a6b0a1b061b072a0a4807480a870a8508730813064a9658782b6748360738653a253617260728052653272a0a480a870a370a850873063b843b882b6a0b58653b052)) = box30328_23_gram243_run32 := by decide +kernel

private def box30328_23_gram243_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram243_run32.bind (run row30328Orientation.signs 21 0x6341643143803150431064a963b853b7b38740b6b0a58672805260524081b47164717461a05187b0a6b0))).map Grid.toRows)
private def box30328_23_gram243_run64 : Option (Grid 12) := box30328_23_gram243_run64Rows.map Grid.ofRows
private theorem box30328_23_gram243_run64_eq : (box30328_23_gram243_run32.bind (run row30328Orientation.signs 21 0x6341643143803150431064a963b853b7b38740b6b0a58672805260524081b47164717461a05187b0a6b0)) = box30328_23_gram243_run64 := by decide +kernel

private theorem box30328_23_gram243_run : box30328_23_gram242_left.bind (run row30328Orientation.signs 85 0x6341643143803150431064a963b853b7b38740b6b0a58672805260524081b47164717461a05187b0a6b0a1b061b072a0a4807480a870a8508730813064a9658782b6748360738653a253617260728052653272a0a480a870a370a850873063b843b882b6a0b58653b05280526532a6b063b882b6865365b2b2a063b8867380738753a25382535310321082a0637031708230312053b78073a8538753607271b072a032a0b370a3705370) = box30328_23_gram243_run64 :=
  run_from_eq row30328Orientation.signs 32 53 0x6341643143803150431064a963b853b7b38740b6b0a58672805260524081b47164717461a05187b0a6b0a1b061b072a0a4807480a870a8508730813064a9658782b6748360738653a253617260728052653272a0a480a870a370a850873063b843b882b6a0b58653b05280526532a6b063b882b6865365b2b2a063b8867380738753a25382535310321082a0637031708230312053b78073a8538753607271b072a032a0b370a3705370 box30328_23_gram243_run0_eq (run_from_eq row30328Orientation.signs 32 21 0x6341643143803150431064a963b853b7b38740b6b0a58672805260524081b47164717461a05187b0a6b0a1b061b072a0a4807480a870a8508730813064a9658782b6748360738653a253617260728052653272a0a480a870a370a850873063b843b882b6a0b58653b052 box30328_23_gram243_run32_eq (box30328_23_gram243_run64_eq))

def box30328_23_gram243 : Tree 12 := .close 85 0x6341643143803150431064a963b853b7b38740b6b0a58672805260524081b47164717461a05187b0a6b0a1b061b072a0a4807480a870a8508730813064a9658782b6748360738653a253617260728052653272a0a480a870a370a850873063b843b882b6a0b58653b05280526532a6b063b882b6865365b2b2a063b8867380738753a25382535310321082a0637031708230312053b78073a8538753607271b072a032a0b370a3705370
private theorem box30328_23_gram243_checked : box30328_23_gram243.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram242_left = true :=
  Tree.checkToFrom_close_eq box30328_23_gram243_run (by decide +kernel)

private def box30328_23_gram244_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram242_right.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_23_gram244_run0 : Option (Grid 12) := box30328_23_gram244_run0Rows.map Grid.ofRows
private theorem box30328_23_gram244_run0_eq : (box30328_23_gram242_right.bind (run row30328Orientation.signs 1 0x7150)) = box30328_23_gram244_run0 := by decide +kernel

private theorem box30328_23_gram244_run : box30328_23_gram242_right.bind (run row30328Orientation.signs 1 0x7150) = box30328_23_gram244_run0 :=
  box30328_23_gram244_run0_eq

def box30328_23_gram244 : Tree 12 := .close 1 0x7150
private theorem box30328_23_gram244_checked : box30328_23_gram244.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram242_right = true :=
  Tree.checkToFrom_close_eq box30328_23_gram244_run (by decide +kernel)

def box30328_23_gram242 : Tree 12 := .split 17 0xa0b5b0a5b3a0ba506372b052a051a1b0b2a032a0a370a0b5b0a5b052a05140512150 0 7 (82972851789725) box30328_23_gram243 box30328_23_gram244
private theorem box30328_23_gram242_checked : box30328_23_gram242.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram236_right = true :=
  Tree.checkToFrom_split_eq box30328_23_gram242_run box30328_23_gram242_left_eq box30328_23_gram242_right_eq box30328_23_gram243_checked box30328_23_gram244_checked

def box30328_23_gram236 : Tree 12 := .split 14 0x72b571a574b1a1b0b2a0a0b571a5b0a5b052a051a8b5a1b5b2a5ba75 0 5 (151290085734442) box30328_23_gram237 box30328_23_gram242
private theorem box30328_23_gram236_checked : box30328_23_gram236.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram235_left = true :=
  Tree.checkToFrom_split_eq box30328_23_gram236_run box30328_23_gram236_left_eq box30328_23_gram236_right_eq box30328_23_gram237_checked box30328_23_gram242_checked

private def box30328_23_gram245_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram235_right.bind (run row30328Orientation.signs 32 0xa072327072b571a56372a172b271b071a051a1b071b072a03270712072b571a5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a072a0a0b5b0a5b052a051a1b5b2a5ba75))).map Grid.toRows)
private def box30328_23_gram245_run0 : Option (Grid 12) := box30328_23_gram245_run0Rows.map Grid.ofRows
private theorem box30328_23_gram245_run0_eq : (box30328_23_gram235_right.bind (run row30328Orientation.signs 32 0xa072327072b571a56372a172b271b071a051a1b071b072a03270712072b571a5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a072a0a0b5b0a5b052a051a1b5b2a5ba75)) = box30328_23_gram245_run0 := by decide +kernel

private def box30328_23_gram245_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram245_run0.bind (run row30328Orientation.signs 3 0xa072327072b5))).map Grid.toRows)
private def box30328_23_gram245_run32 : Option (Grid 12) := box30328_23_gram245_run32Rows.map Grid.ofRows
private theorem box30328_23_gram245_run32_eq : (box30328_23_gram245_run0.bind (run row30328Orientation.signs 3 0xa072327072b5)) = box30328_23_gram245_run32 := by decide +kernel

private theorem box30328_23_gram245_run : box30328_23_gram235_right.bind (run row30328Orientation.signs 35 0xa072327072b571a56372a172b271b071a051a1b071b072a03270712072b571a5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a072a0a0b5b0a5b052a051a1b5b2a5ba75) = box30328_23_gram245_run32 :=
  run_from_eq row30328Orientation.signs 32 3 0xa072327072b571a56372a172b271b071a051a1b071b072a03270712072b571a5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a072a0a0b5b0a5b052a051a1b5b2a5ba75 box30328_23_gram245_run0_eq (box30328_23_gram245_run32_eq)

private def box30328_23_gram245_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram245_run32 0 0 0 5 (151290085734442) false).map Grid.toRows)
private def box30328_23_gram245_left : Option (Grid 12) := box30328_23_gram245_leftRows.map Grid.ofRows
private theorem box30328_23_gram245_left_eq : splitChild? row30328Orientation.signs box30328_23_gram245_run32 0 0 0 5 (151290085734442) false = box30328_23_gram245_left := by decide +kernel

private def box30328_23_gram245_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram245_run32 0 0 0 5 (151290085734442) true).map Grid.toRows)
private def box30328_23_gram245_right : Option (Grid 12) := box30328_23_gram245_rightRows.map Grid.ofRows
private theorem box30328_23_gram245_right_eq : splitChild? row30328Orientation.signs box30328_23_gram245_run32 0 0 0 5 (151290085734442) true = box30328_23_gram245_right := by decide +kernel

private def box30328_23_gram246_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram245_left.bind (run row30328Orientation.signs 25 0x65b071b072a0b4103210317031b792a6a8b5b071a6b071b065a0b3a0ba704210a372a0726072b052b071a05171b072a02150))).map Grid.toRows)
private def box30328_23_gram246_run0 : Option (Grid 12) := box30328_23_gram246_run0Rows.map Grid.ofRows
private theorem box30328_23_gram246_run0_eq : (box30328_23_gram245_left.bind (run row30328Orientation.signs 25 0x65b071b072a0b4103210317031b792a6a8b5b071a6b071b065a0b3a0ba704210a372a0726072b052b071a05171b072a02150)) = box30328_23_gram246_run0 := by decide +kernel

private theorem box30328_23_gram246_run : box30328_23_gram245_left.bind (run row30328Orientation.signs 25 0x65b071b072a0b4103210317031b792a6a8b5b071a6b071b065a0b3a0ba704210a372a0726072b052b071a05171b072a02150) = box30328_23_gram246_run0 :=
  box30328_23_gram246_run0_eq

private def box30328_23_gram246_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram246_run0 0 0 0 7 (82972851789725) false).map Grid.toRows)
private def box30328_23_gram246_left : Option (Grid 12) := box30328_23_gram246_leftRows.map Grid.ofRows
private theorem box30328_23_gram246_left_eq : splitChild? row30328Orientation.signs box30328_23_gram246_run0 0 0 0 7 (82972851789725) false = box30328_23_gram246_left := by decide +kernel

private def box30328_23_gram246_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram246_run0 0 0 0 7 (82972851789725) true).map Grid.toRows)
private def box30328_23_gram246_right : Option (Grid 12) := box30328_23_gram246_rightRows.map Grid.ofRows
private theorem box30328_23_gram246_right_eq : splitChild? row30328Orientation.signs box30328_23_gram246_run0 0 0 0 7 (82972851789725) true = box30328_23_gram246_right := by decide +kernel

private def box30328_23_gram247_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram246_left.bind (run row30328Orientation.signs 32 0x4392938298729372875287324361984193416431423197a0813064a942a961a963b843b831b782b680b692a68653a25390a2a372637291726052a4324271a6b076b065b0a1b071b097a093a0b2a072a0b370b4107410b3105310321043b831b792a690a2a672a3726172a0726072b071a6b071b072a0ba70b370a270b1703170))).map Grid.toRows)
private def box30328_23_gram247_run0 : Option (Grid 12) := box30328_23_gram247_run0Rows.map Grid.ofRows
private theorem box30328_23_gram247_run0_eq : (box30328_23_gram246_left.bind (run row30328Orientation.signs 32 0x4392938298729372875287324361984193416431423197a0813064a942a961a963b843b831b782b680b692a68653a25390a2a372637291726052a4324271a6b076b065b0a1b071b097a093a0b2a072a0b370b4107410b3105310321043b831b792a690a2a672a3726172a0726072b071a6b071b072a0ba70b370a270b1703170)) = box30328_23_gram247_run0 := by decide +kernel

private def box30328_23_gram247_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram247_run0.bind (run row30328Orientation.signs 32 0x4392938298729372875287324361984193416431423197a0813064a942a961a963b843b831b782b680b692a68653a25390a2a372637291726052a4324271a6b0))).map Grid.toRows)
private def box30328_23_gram247_run32 : Option (Grid 12) := box30328_23_gram247_run32Rows.map Grid.ofRows
private theorem box30328_23_gram247_run32_eq : (box30328_23_gram247_run0.bind (run row30328Orientation.signs 32 0x4392938298729372875287324361984193416431423197a0813064a942a961a963b843b831b782b680b692a68653a25390a2a372637291726052a4324271a6b0)) = box30328_23_gram247_run32 := by decide +kernel

private theorem box30328_23_gram247_run : box30328_23_gram246_left.bind (run row30328Orientation.signs 64 0x4392938298729372875287324361984193416431423197a0813064a942a961a963b843b831b782b680b692a68653a25390a2a372637291726052a4324271a6b076b065b0a1b071b097a093a0b2a072a0b370b4107410b3105310321043b831b792a690a2a672a3726172a0726072b071a6b071b072a0ba70b370a270b1703170) = box30328_23_gram247_run32 :=
  run_from_eq row30328Orientation.signs 32 32 0x4392938298729372875287324361984193416431423197a0813064a942a961a963b843b831b782b680b692a68653a25390a2a372637291726052a4324271a6b076b065b0a1b071b097a093a0b2a072a0b370b4107410b3105310321043b831b792a690a2a672a3726172a0726072b071a6b071b072a0ba70b370a270b1703170 box30328_23_gram247_run0_eq (box30328_23_gram247_run32_eq)

def box30328_23_gram247 : Tree 12 := .close 64 0x4392938298729372875287324361984193416431423197a0813064a942a961a963b843b831b782b680b692a68653a25390a2a372637291726052a4324271a6b076b065b0a1b071b097a093a0b2a072a0b370b4107410b3105310321043b831b792a690a2a672a3726172a0726072b071a6b071b072a0ba70b370a270b1703170
private theorem box30328_23_gram247_checked : box30328_23_gram247.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram246_left = true :=
  Tree.checkToFrom_close_eq box30328_23_gram247_run (by decide +kernel)

private def box30328_23_gram248_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram246_right.bind (run row30328Orientation.signs 32 0x852082768073867287628052873272a082b68653a25382536572a3726372a07286a072a063b8867382738073a8538753a253a37263725310321053b731b787b3b3703170))).map Grid.toRows)
private def box30328_23_gram248_run0 : Option (Grid 12) := box30328_23_gram248_run0Rows.map Grid.ofRows
private theorem box30328_23_gram248_run0_eq : (box30328_23_gram246_right.bind (run row30328Orientation.signs 32 0x852082768073867287628052873272a082b68653a25382536572a3726372a07286a072a063b8867382738073a8538753a253a37263725310321053b731b787b3b3703170)) = box30328_23_gram248_run0 := by decide +kernel

private def box30328_23_gram248_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram248_run0.bind (run row30328Orientation.signs 2 0x85208276))).map Grid.toRows)
private def box30328_23_gram248_run32 : Option (Grid 12) := box30328_23_gram248_run32Rows.map Grid.ofRows
private theorem box30328_23_gram248_run32_eq : (box30328_23_gram248_run0.bind (run row30328Orientation.signs 2 0x85208276)) = box30328_23_gram248_run32 := by decide +kernel

private theorem box30328_23_gram248_run : box30328_23_gram246_right.bind (run row30328Orientation.signs 34 0x852082768073867287628052873272a082b68653a25382536572a3726372a07286a072a063b8867382738073a8538753a253a37263725310321053b731b787b3b3703170) = box30328_23_gram248_run32 :=
  run_from_eq row30328Orientation.signs 32 2 0x852082768073867287628052873272a082b68653a25382536572a3726372a07286a072a063b8867382738073a8538753a253a37263725310321053b731b787b3b3703170 box30328_23_gram248_run0_eq (box30328_23_gram248_run32_eq)

def box30328_23_gram248 : Tree 12 := .close 34 0x852082768073867287628052873272a082b68653a25382536572a3726372a07286a072a063b8867382738073a8538753a253a37263725310321053b731b787b3b3703170
private theorem box30328_23_gram248_checked : box30328_23_gram248.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram246_right = true :=
  Tree.checkToFrom_close_eq box30328_23_gram248_run (by decide +kernel)

def box30328_23_gram246 : Tree 12 := .split 25 0x65b071b072a0b4103210317031b792a6a8b5b071a6b071b065a0b3a0ba704210a372a0726072b052b071a05171b072a02150 0 7 (82972851789725) box30328_23_gram247 box30328_23_gram248
private theorem box30328_23_gram246_checked : box30328_23_gram246.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram245_left = true :=
  Tree.checkToFrom_split_eq box30328_23_gram246_run box30328_23_gram246_left_eq box30328_23_gram246_right_eq box30328_23_gram247_checked box30328_23_gram248_checked

private def box30328_23_gram249_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram245_right.bind (run row30328Orientation.signs 32 0x31b7b3a0a37232a0a37272a032a0a372a05171b032a0a0b5b0a5a372a1726072b052b271a05171b072a032a0a0b5b0a5a372a172b052b271a05171b0a1b072a02150))).map Grid.toRows)
private def box30328_23_gram249_run0 : Option (Grid 12) := box30328_23_gram249_run0Rows.map Grid.ofRows
private theorem box30328_23_gram249_run0_eq : (box30328_23_gram245_right.bind (run row30328Orientation.signs 32 0x31b7b3a0a37232a0a37272a032a0a372a05171b032a0a0b5b0a5a372a1726072b052b271a05171b072a032a0a0b5b0a5a372a172b052b271a05171b0a1b072a02150)) = box30328_23_gram249_run0 := by decide +kernel

private def box30328_23_gram249_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram249_run0.bind (run row30328Orientation.signs 1 0x31b7))).map Grid.toRows)
private def box30328_23_gram249_run32 : Option (Grid 12) := box30328_23_gram249_run32Rows.map Grid.ofRows
private theorem box30328_23_gram249_run32_eq : (box30328_23_gram249_run0.bind (run row30328Orientation.signs 1 0x31b7)) = box30328_23_gram249_run32 := by decide +kernel

private theorem box30328_23_gram249_run : box30328_23_gram245_right.bind (run row30328Orientation.signs 33 0x31b7b3a0a37232a0a37272a032a0a372a05171b032a0a0b5b0a5a372a1726072b052b271a05171b072a032a0a0b5b0a5a372a172b052b271a05171b0a1b072a02150) = box30328_23_gram249_run32 :=
  run_from_eq row30328Orientation.signs 32 1 0x31b7b3a0a37232a0a37272a032a0a372a05171b032a0a0b5b0a5a372a1726072b052b271a05171b072a032a0a0b5b0a5a372a172b052b271a05171b0a1b072a02150 box30328_23_gram249_run0_eq (box30328_23_gram249_run32_eq)

private def box30328_23_gram249_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram249_run32 0 0 0 7 (82972851789725) false).map Grid.toRows)
private def box30328_23_gram249_left : Option (Grid 12) := box30328_23_gram249_leftRows.map Grid.ofRows
private theorem box30328_23_gram249_left_eq : splitChild? row30328Orientation.signs box30328_23_gram249_run32 0 0 0 7 (82972851789725) false = box30328_23_gram249_left := by decide +kernel

private def box30328_23_gram249_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram249_run32 0 0 0 7 (82972851789725) true).map Grid.toRows)
private def box30328_23_gram249_right : Option (Grid 12) := box30328_23_gram249_rightRows.map Grid.ofRows
private theorem box30328_23_gram249_right_eq : splitChild? row30328Orientation.signs box30328_23_gram249_run32 0 0 0 7 (82972851789725) true = box30328_23_gram249_right := by decide +kernel

private def box30328_23_gram250_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram249_left.bind (run row30328Orientation.signs 32 0x8073876280527632853272a063b882b68653a2538253a3726532321063b853b731b7867382738753b3706370b170b3105310a0726072b052b271b07171b072a0b1703170))).map Grid.toRows)
private def box30328_23_gram250_run0 : Option (Grid 12) := box30328_23_gram250_run0Rows.map Grid.ofRows
private theorem box30328_23_gram250_run0_eq : (box30328_23_gram249_left.bind (run row30328Orientation.signs 32 0x8073876280527632853272a063b882b68653a2538253a3726532321063b853b731b7867382738753b3706370b170b3105310a0726072b052b271b07171b072a0b1703170)) = box30328_23_gram250_run0 := by decide +kernel

private def box30328_23_gram250_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram250_run0.bind (run row30328Orientation.signs 2 0x80738762))).map Grid.toRows)
private def box30328_23_gram250_run32 : Option (Grid 12) := box30328_23_gram250_run32Rows.map Grid.ofRows
private theorem box30328_23_gram250_run32_eq : (box30328_23_gram250_run0.bind (run row30328Orientation.signs 2 0x80738762)) = box30328_23_gram250_run32 := by decide +kernel

private theorem box30328_23_gram250_run : box30328_23_gram249_left.bind (run row30328Orientation.signs 34 0x8073876280527632853272a063b882b68653a2538253a3726532321063b853b731b7867382738753b3706370b170b3105310a0726072b052b271b07171b072a0b1703170) = box30328_23_gram250_run32 :=
  run_from_eq row30328Orientation.signs 32 2 0x8073876280527632853272a063b882b68653a2538253a3726532321063b853b731b7867382738753b3706370b170b3105310a0726072b052b271b07171b072a0b1703170 box30328_23_gram250_run0_eq (box30328_23_gram250_run32_eq)

def box30328_23_gram250 : Tree 12 := .close 34 0x8073876280527632853272a063b882b68653a2538253a3726532321063b853b731b7867382738753b3706370b170b3105310a0726072b052b271b07171b072a0b1703170
private theorem box30328_23_gram250_checked : box30328_23_gram250.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram249_left = true :=
  Tree.checkToFrom_close_eq box30328_23_gram250_run (by decide +kernel)

private def box30328_23_gram251_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram249_right.bind (run row30328Orientation.signs 25 0x85208276825353828052873082b68073867287628052873282b68673825363b88673827387535310321053b7b37063703170))).map Grid.toRows)
private def box30328_23_gram251_run0 : Option (Grid 12) := box30328_23_gram251_run0Rows.map Grid.ofRows
private theorem box30328_23_gram251_run0_eq : (box30328_23_gram249_right.bind (run row30328Orientation.signs 25 0x85208276825353828052873082b68073867287628052873282b68673825363b88673827387535310321053b7b37063703170)) = box30328_23_gram251_run0 := by decide +kernel

private theorem box30328_23_gram251_run : box30328_23_gram249_right.bind (run row30328Orientation.signs 25 0x85208276825353828052873082b68073867287628052873282b68673825363b88673827387535310321053b7b37063703170) = box30328_23_gram251_run0 :=
  box30328_23_gram251_run0_eq

def box30328_23_gram251 : Tree 12 := .close 25 0x85208276825353828052873082b68073867287628052873282b68673825363b88673827387535310321053b7b37063703170
private theorem box30328_23_gram251_checked : box30328_23_gram251.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram249_right = true :=
  Tree.checkToFrom_close_eq box30328_23_gram251_run (by decide +kernel)

def box30328_23_gram249 : Tree 12 := .split 33 0x31b7b3a0a37232a0a37272a032a0a372a05171b032a0a0b5b0a5a372a1726072b052b271a05171b072a032a0a0b5b0a5a372a172b052b271a05171b0a1b072a02150 0 7 (82972851789725) box30328_23_gram250 box30328_23_gram251
private theorem box30328_23_gram249_checked : box30328_23_gram249.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram245_right = true :=
  Tree.checkToFrom_split_eq box30328_23_gram249_run box30328_23_gram249_left_eq box30328_23_gram249_right_eq box30328_23_gram250_checked box30328_23_gram251_checked

def box30328_23_gram245 : Tree 12 := .split 35 0xa072327072b571a56372a172b271b071a051a1b071b072a03270712072b571a5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a072a0a0b5b0a5b052a051a1b5b2a5ba75 0 5 (151290085734442) box30328_23_gram246 box30328_23_gram249
private theorem box30328_23_gram245_checked : box30328_23_gram245.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram235_right = true :=
  Tree.checkToFrom_split_eq box30328_23_gram245_run box30328_23_gram245_left_eq box30328_23_gram245_right_eq box30328_23_gram246_checked box30328_23_gram249_checked

def box30328_23_gram235 : Tree 12 := .split 0 0x0 5 7 (-187456383755066) box30328_23_gram236 box30328_23_gram245
private theorem box30328_23_gram235_checked : box30328_23_gram235.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram234_left = true :=
  Tree.checkToFrom_split_eq box30328_23_gram235_run box30328_23_gram235_left_eq box30328_23_gram235_right_eq box30328_23_gram236_checked box30328_23_gram245_checked

private theorem box30328_23_gram252_run : box30328_23_gram234_right.bind (run row30328Orientation.signs 0 0x0) = box30328_23_gram234_right :=
  run_from_zero row30328Orientation.signs 0 box30328_23_gram234_right

private def box30328_23_gram252_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram234_right 0 0 5 7 (-187456383755066) false).map Grid.toRows)
private def box30328_23_gram252_left : Option (Grid 12) := box30328_23_gram252_leftRows.map Grid.ofRows
private theorem box30328_23_gram252_left_eq : splitChild? row30328Orientation.signs box30328_23_gram234_right 0 0 5 7 (-187456383755066) false = box30328_23_gram252_left := by decide +kernel

private def box30328_23_gram252_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram234_right 0 0 5 7 (-187456383755066) true).map Grid.toRows)
private def box30328_23_gram252_right : Option (Grid 12) := box30328_23_gram252_rightRows.map Grid.ofRows
private theorem box30328_23_gram252_right_eq : splitChild? row30328Orientation.signs box30328_23_gram234_right 0 0 5 7 (-187456383755066) true = box30328_23_gram252_right := by decide +kernel

private def box30328_23_gram253_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram252_left.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_23_gram253_run0 : Option (Grid 12) := box30328_23_gram253_run0Rows.map Grid.ofRows
private theorem box30328_23_gram253_run0_eq : (box30328_23_gram252_left.bind (run row30328Orientation.signs 1 0x7150)) = box30328_23_gram253_run0 := by decide +kernel

private theorem box30328_23_gram253_run : box30328_23_gram252_left.bind (run row30328Orientation.signs 1 0x7150) = box30328_23_gram253_run0 :=
  box30328_23_gram253_run0_eq

def box30328_23_gram253 : Tree 12 := .close 1 0x7150
private theorem box30328_23_gram253_checked : box30328_23_gram253.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram252_left = true :=
  Tree.checkToFrom_close_eq box30328_23_gram253_run (by decide +kernel)

private def box30328_23_gram254_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram252_right.bind (run row30328Orientation.signs 31 0x72b571a56372a1b0b2a032a0a37072b5a0b5b0a5b052a051a1b0b2a0a0b5b052a051a1b0b2a0b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b5b2a5ba75))).map Grid.toRows)
private def box30328_23_gram254_run0 : Option (Grid 12) := box30328_23_gram254_run0Rows.map Grid.ofRows
private theorem box30328_23_gram254_run0_eq : (box30328_23_gram252_right.bind (run row30328Orientation.signs 31 0x72b571a56372a1b0b2a032a0a37072b5a0b5b0a5b052a051a1b0b2a0a0b5b052a051a1b0b2a0b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b5b2a5ba75)) = box30328_23_gram254_run0 := by decide +kernel

private theorem box30328_23_gram254_run : box30328_23_gram252_right.bind (run row30328Orientation.signs 31 0x72b571a56372a1b0b2a032a0a37072b5a0b5b0a5b052a051a1b0b2a0a0b5b052a051a1b0b2a0b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b5b2a5ba75) = box30328_23_gram254_run0 :=
  box30328_23_gram254_run0_eq

private def box30328_23_gram254_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram254_run0 0 0 0 5 (151290085734442) false).map Grid.toRows)
private def box30328_23_gram254_left : Option (Grid 12) := box30328_23_gram254_leftRows.map Grid.ofRows
private theorem box30328_23_gram254_left_eq : splitChild? row30328Orientation.signs box30328_23_gram254_run0 0 0 0 5 (151290085734442) false = box30328_23_gram254_left := by decide +kernel

private def box30328_23_gram254_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram254_run0 0 0 0 5 (151290085734442) true).map Grid.toRows)
private def box30328_23_gram254_right : Option (Grid 12) := box30328_23_gram254_rightRows.map Grid.ofRows
private theorem box30328_23_gram254_right_eq : splitChild? row30328Orientation.signs box30328_23_gram254_run0 0 0 0 5 (151290085734442) true = box30328_23_gram254_right := by decide +kernel

private def box30328_23_gram255_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram254_left.bind (run row30328Orientation.signs 10 0xb3a0a37272a032a0a370a0b5b0a5b052a0512150))).map Grid.toRows)
private def box30328_23_gram255_run0 : Option (Grid 12) := box30328_23_gram255_run0Rows.map Grid.ofRows
private theorem box30328_23_gram255_run0_eq : (box30328_23_gram254_left.bind (run row30328Orientation.signs 10 0xb3a0a37272a032a0a370a0b5b0a5b052a0512150)) = box30328_23_gram255_run0 := by decide +kernel

private theorem box30328_23_gram255_run : box30328_23_gram254_left.bind (run row30328Orientation.signs 10 0xb3a0a37272a032a0a370a0b5b0a5b052a0512150) = box30328_23_gram255_run0 :=
  box30328_23_gram255_run0_eq

private def box30328_23_gram255_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram255_run0 0 0 0 7 (105745263104631) false).map Grid.toRows)
private def box30328_23_gram255_left : Option (Grid 12) := box30328_23_gram255_leftRows.map Grid.ofRows
private theorem box30328_23_gram255_left_eq : splitChild? row30328Orientation.signs box30328_23_gram255_run0 0 0 0 7 (105745263104631) false = box30328_23_gram255_left := by decide +kernel

private def box30328_23_gram255_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram255_run0 0 0 0 7 (105745263104631) true).map Grid.toRows)
private def box30328_23_gram255_right : Option (Grid 12) := box30328_23_gram255_rightRows.map Grid.ofRows
private theorem box30328_23_gram255_right_eq : splitChild? row30328Orientation.signs box30328_23_gram255_run0 0 0 0 7 (105745263104631) true = box30328_23_gram255_right := by decide +kernel

private def box30328_23_gram256_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram255_left.bind (run row30328Orientation.signs 22 0x63b882b686a0a85382538230a8b780738753a372637253103210317053b731b7a672607271b072a0b3703120))).map Grid.toRows)
private def box30328_23_gram256_run0 : Option (Grid 12) := box30328_23_gram256_run0Rows.map Grid.ofRows
private theorem box30328_23_gram256_run0_eq : (box30328_23_gram255_left.bind (run row30328Orientation.signs 22 0x63b882b686a0a85382538230a8b780738753a372637253103210317053b731b7a672607271b072a0b3703120)) = box30328_23_gram256_run0 := by decide +kernel

private theorem box30328_23_gram256_run : box30328_23_gram255_left.bind (run row30328Orientation.signs 22 0x63b882b686a0a85382538230a8b780738753a372637253103210317053b731b7a672607271b072a0b3703120) = box30328_23_gram256_run0 :=
  box30328_23_gram256_run0_eq

private def box30328_23_gram256_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram256_run0 0 0 5 7 (-177074018621745) false).map Grid.toRows)
private def box30328_23_gram256_left : Option (Grid 12) := box30328_23_gram256_leftRows.map Grid.ofRows
private theorem box30328_23_gram256_left_eq : splitChild? row30328Orientation.signs box30328_23_gram256_run0 0 0 5 7 (-177074018621745) false = box30328_23_gram256_left := by decide +kernel

private def box30328_23_gram256_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram256_run0 0 0 5 7 (-177074018621745) true).map Grid.toRows)
private def box30328_23_gram256_right : Option (Grid 12) := box30328_23_gram256_rightRows.map Grid.ofRows
private theorem box30328_23_gram256_right_eq : splitChild? row30328Orientation.signs box30328_23_gram256_run0 0 0 5 7 (-177074018621745) true = box30328_23_gram256_right := by decide +kernel

private def box30328_23_gram257_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram256_left.bind (run row30328Orientation.signs 27 0x70636052763265876385876565835382867265726372873265325310321063b882b68653653265a0317063b853b772b571a586738753))).map Grid.toRows)
private def box30328_23_gram257_run0 : Option (Grid 12) := box30328_23_gram257_run0Rows.map Grid.ofRows
private theorem box30328_23_gram257_run0_eq : (box30328_23_gram256_left.bind (run row30328Orientation.signs 27 0x70636052763265876385876565835382867265726372873265325310321063b882b68653653265a0317063b853b772b571a586738753)) = box30328_23_gram257_run0 := by decide +kernel

private theorem box30328_23_gram257_run : box30328_23_gram256_left.bind (run row30328Orientation.signs 27 0x70636052763265876385876565835382867265726372873265325310321063b882b68653653265a0317063b853b772b571a586738753) = box30328_23_gram257_run0 :=
  box30328_23_gram257_run0_eq

def box30328_23_gram257 : Tree 12 := .close 27 0x70636052763265876385876565835382867265726372873265325310321063b882b68653653265a0317063b853b772b571a586738753
private theorem box30328_23_gram257_checked : box30328_23_gram257.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram256_left = true :=
  Tree.checkToFrom_close_eq box30328_23_gram257_run (by decide +kernel)

private def box30328_23_gram258_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram256_right.bind (run row30328Orientation.signs 32 0x8052852085768276768565838073865387628052873265325310321063b853b782b6867365726372876272a0b3703170a2b572b5a0b571a5b0a5ba75b2758753))).map Grid.toRows)
private def box30328_23_gram258_run0 : Option (Grid 12) := box30328_23_gram258_run0Rows.map Grid.ofRows
private theorem box30328_23_gram258_run0_eq : (box30328_23_gram256_right.bind (run row30328Orientation.signs 32 0x8052852085768276768565838073865387628052873265325310321063b853b782b6867365726372876272a0b3703170a2b572b5a0b571a5b0a5ba75b2758753)) = box30328_23_gram258_run0 := by decide +kernel

private theorem box30328_23_gram258_run : box30328_23_gram256_right.bind (run row30328Orientation.signs 32 0x8052852085768276768565838073865387628052873265325310321063b853b782b6867365726372876272a0b3703170a2b572b5a0b571a5b0a5ba75b2758753) = box30328_23_gram258_run0 :=
  box30328_23_gram258_run0_eq

def box30328_23_gram258 : Tree 12 := .close 32 0x8052852085768276768565838073865387628052873265325310321063b853b782b6867365726372876272a0b3703170a2b572b5a0b571a5b0a5ba75b2758753
private theorem box30328_23_gram258_checked : box30328_23_gram258.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram256_right = true :=
  Tree.checkToFrom_close_eq box30328_23_gram258_run (by decide +kernel)

def box30328_23_gram256 : Tree 12 := .split 22 0x63b882b686a0a85382538230a8b780738753a372637253103210317053b731b7a672607271b072a0b3703120 5 7 (-177074018621745) box30328_23_gram257 box30328_23_gram258
private theorem box30328_23_gram256_checked : box30328_23_gram256.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram255_left = true :=
  Tree.checkToFrom_split_eq box30328_23_gram256_run box30328_23_gram256_left_eq box30328_23_gram256_right_eq box30328_23_gram257_checked box30328_23_gram258_checked

private def box30328_23_gram259_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram255_right.bind (run row30328Orientation.signs 3 0xb37072303120))).map Grid.toRows)
private def box30328_23_gram259_run0 : Option (Grid 12) := box30328_23_gram259_run0Rows.map Grid.ofRows
private theorem box30328_23_gram259_run0_eq : (box30328_23_gram255_right.bind (run row30328Orientation.signs 3 0xb37072303120)) = box30328_23_gram259_run0 := by decide +kernel

private theorem box30328_23_gram259_run : box30328_23_gram255_right.bind (run row30328Orientation.signs 3 0xb37072303120) = box30328_23_gram259_run0 :=
  box30328_23_gram259_run0_eq

private def box30328_23_gram259_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram259_run0 0 0 5 7 (-177074018621745) false).map Grid.toRows)
private def box30328_23_gram259_left : Option (Grid 12) := box30328_23_gram259_leftRows.map Grid.ofRows
private theorem box30328_23_gram259_left_eq : splitChild? row30328Orientation.signs box30328_23_gram259_run0 0 0 5 7 (-177074018621745) false = box30328_23_gram259_left := by decide +kernel

private def box30328_23_gram259_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram259_run0 0 0 5 7 (-177074018621745) true).map Grid.toRows)
private def box30328_23_gram259_right : Option (Grid 12) := box30328_23_gram259_rightRows.map Grid.ofRows
private theorem box30328_23_gram259_right_eq : splitChild? row30328Orientation.signs box30328_23_gram259_run0 0 0 5 7 (-177074018621745) true = box30328_23_gram259_right := by decide +kernel

private def box30328_23_gram260_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram259_left.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_23_gram260_run0 : Option (Grid 12) := box30328_23_gram260_run0Rows.map Grid.ofRows
private theorem box30328_23_gram260_run0_eq : (box30328_23_gram259_left.bind (run row30328Orientation.signs 1 0x7150)) = box30328_23_gram260_run0 := by decide +kernel

private theorem box30328_23_gram260_run : box30328_23_gram259_left.bind (run row30328Orientation.signs 1 0x7150) = box30328_23_gram260_run0 :=
  box30328_23_gram260_run0_eq

def box30328_23_gram260 : Tree 12 := .close 1 0x7150
private theorem box30328_23_gram260_checked : box30328_23_gram260.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram259_left = true :=
  Tree.checkToFrom_close_eq box30328_23_gram260_run (by decide +kernel)

private def box30328_23_gram261_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram259_right.bind (run row30328Orientation.signs 32 0x7063605263b865878753865363728732653272a087305310321063b882b680b686a0b2a031708073a8538753a6723172605271b0a3b753b7a8b5a0b571a5b0a5ba756572))).map Grid.toRows)
private def box30328_23_gram261_run0 : Option (Grid 12) := box30328_23_gram261_run0Rows.map Grid.ofRows
private theorem box30328_23_gram261_run0_eq : (box30328_23_gram259_right.bind (run row30328Orientation.signs 32 0x7063605263b865878753865363728732653272a087305310321063b882b680b686a0b2a031708073a8538753a6723172605271b0a3b753b7a8b5a0b571a5b0a5ba756572)) = box30328_23_gram261_run0 := by decide +kernel

private def box30328_23_gram261_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram261_run0.bind (run row30328Orientation.signs 2 0x70636052))).map Grid.toRows)
private def box30328_23_gram261_run32 : Option (Grid 12) := box30328_23_gram261_run32Rows.map Grid.ofRows
private theorem box30328_23_gram261_run32_eq : (box30328_23_gram261_run0.bind (run row30328Orientation.signs 2 0x70636052)) = box30328_23_gram261_run32 := by decide +kernel

private theorem box30328_23_gram261_run : box30328_23_gram259_right.bind (run row30328Orientation.signs 34 0x7063605263b865878753865363728732653272a087305310321063b882b680b686a0b2a031708073a8538753a6723172605271b0a3b753b7a8b5a0b571a5b0a5ba756572) = box30328_23_gram261_run32 :=
  run_from_eq row30328Orientation.signs 32 2 0x7063605263b865878753865363728732653272a087305310321063b882b680b686a0b2a031708073a8538753a6723172605271b0a3b753b7a8b5a0b571a5b0a5ba756572 box30328_23_gram261_run0_eq (box30328_23_gram261_run32_eq)

def box30328_23_gram261 : Tree 12 := .close 34 0x7063605263b865878753865363728732653272a087305310321063b882b680b686a0b2a031708073a8538753a6723172605271b0a3b753b7a8b5a0b571a5b0a5ba756572
private theorem box30328_23_gram261_checked : box30328_23_gram261.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram259_right = true :=
  Tree.checkToFrom_close_eq box30328_23_gram261_run (by decide +kernel)

def box30328_23_gram259 : Tree 12 := .split 3 0xb37072303120 5 7 (-177074018621745) box30328_23_gram260 box30328_23_gram261
private theorem box30328_23_gram259_checked : box30328_23_gram259.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram255_right = true :=
  Tree.checkToFrom_split_eq box30328_23_gram259_run box30328_23_gram259_left_eq box30328_23_gram259_right_eq box30328_23_gram260_checked box30328_23_gram261_checked

def box30328_23_gram255 : Tree 12 := .split 10 0xb3a0a37272a032a0a370a0b5b0a5b052a0512150 0 7 (105745263104631) box30328_23_gram256 box30328_23_gram259
private theorem box30328_23_gram255_checked : box30328_23_gram255.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram254_left = true :=
  Tree.checkToFrom_split_eq box30328_23_gram255_run box30328_23_gram255_left_eq box30328_23_gram255_right_eq box30328_23_gram256_checked box30328_23_gram259_checked

private def box30328_23_gram262_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram254_right.bind (run row30328Orientation.signs 7 0xb052b2a0a0b5b0a5b052a0512150))).map Grid.toRows)
private def box30328_23_gram262_run0 : Option (Grid 12) := box30328_23_gram262_run0Rows.map Grid.ofRows
private theorem box30328_23_gram262_run0_eq : (box30328_23_gram254_right.bind (run row30328Orientation.signs 7 0xb052b2a0a0b5b0a5b052a0512150)) = box30328_23_gram262_run0 := by decide +kernel

private theorem box30328_23_gram262_run : box30328_23_gram254_right.bind (run row30328Orientation.signs 7 0xb052b2a0a0b5b0a5b052a0512150) = box30328_23_gram262_run0 :=
  box30328_23_gram262_run0_eq

private def box30328_23_gram262_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram262_run0 0 0 0 7 (105745263104631) false).map Grid.toRows)
private def box30328_23_gram262_left : Option (Grid 12) := box30328_23_gram262_leftRows.map Grid.ofRows
private theorem box30328_23_gram262_left_eq : splitChild? row30328Orientation.signs box30328_23_gram262_run0 0 0 0 7 (105745263104631) false = box30328_23_gram262_left := by decide +kernel

private def box30328_23_gram262_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram262_run0 0 0 0 7 (105745263104631) true).map Grid.toRows)
private def box30328_23_gram262_right : Option (Grid 12) := box30328_23_gram262_rightRows.map Grid.ofRows
private theorem box30328_23_gram262_right_eq : splitChild? row30328Orientation.signs box30328_23_gram262_run0 0 0 0 7 (105745263104631) true = box30328_23_gram262_right := by decide +kernel

private def box30328_23_gram263_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram262_left.bind (run row30328Orientation.signs 8 0xa8b7875353b7b37071b0b3a0a3705370))).map Grid.toRows)
private def box30328_23_gram263_run0 : Option (Grid 12) := box30328_23_gram263_run0Rows.map Grid.ofRows
private theorem box30328_23_gram263_run0_eq : (box30328_23_gram262_left.bind (run row30328Orientation.signs 8 0xa8b7875353b7b37071b0b3a0a3705370)) = box30328_23_gram263_run0 := by decide +kernel

private theorem box30328_23_gram263_run : box30328_23_gram262_left.bind (run row30328Orientation.signs 8 0xa8b7875353b7b37071b0b3a0a3705370) = box30328_23_gram263_run0 :=
  box30328_23_gram263_run0_eq

private def box30328_23_gram263_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram263_run0 0 0 5 7 (-177074018621745) false).map Grid.toRows)
private def box30328_23_gram263_left : Option (Grid 12) := box30328_23_gram263_leftRows.map Grid.ofRows
private theorem box30328_23_gram263_left_eq : splitChild? row30328Orientation.signs box30328_23_gram263_run0 0 0 5 7 (-177074018621745) false = box30328_23_gram263_left := by decide +kernel

private def box30328_23_gram263_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram263_run0 0 0 5 7 (-177074018621745) true).map Grid.toRows)
private def box30328_23_gram263_right : Option (Grid 12) := box30328_23_gram263_rightRows.map Grid.ofRows
private theorem box30328_23_gram263_right_eq : splitChild? row30328Orientation.signs box30328_23_gram263_run0 0 0 5 7 (-177074018621745) true = box30328_23_gram263_right := by decide +kernel

private def box30328_23_gram264_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram263_left.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_23_gram264_run0 : Option (Grid 12) := box30328_23_gram264_run0Rows.map Grid.ofRows
private theorem box30328_23_gram264_run0_eq : (box30328_23_gram263_left.bind (run row30328Orientation.signs 1 0x7150)) = box30328_23_gram264_run0 := by decide +kernel

private theorem box30328_23_gram264_run : box30328_23_gram263_left.bind (run row30328Orientation.signs 1 0x7150) = box30328_23_gram264_run0 :=
  box30328_23_gram264_run0_eq

def box30328_23_gram264 : Tree 12 := .close 1 0x7150
private theorem box30328_23_gram264_checked : box30328_23_gram264.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram263_left = true :=
  Tree.checkToFrom_close_eq box30328_23_gram264_run (by decide +kernel)

private def box30328_23_gram265_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram263_right.bind (run row30328Orientation.signs 32 0x652060b86583807365728762805272a08670637063b853b782b6a2b5b3a580738753825360526571a051a1b071b061b086a0b37053103210a853a672657261726072b052b2a082a072a031708230a3b731b7a2b572b5a0b571a5b0a5ba758073a85387535370))).map Grid.toRows)
private def box30328_23_gram265_run0 : Option (Grid 12) := box30328_23_gram265_run0Rows.map Grid.ofRows
private theorem box30328_23_gram265_run0_eq : (box30328_23_gram263_right.bind (run row30328Orientation.signs 32 0x652060b86583807365728762805272a08670637063b853b782b6a2b5b3a580738753825360526571a051a1b071b061b086a0b37053103210a853a672657261726072b052b2a082a072a031708230a3b731b7a2b572b5a0b571a5b0a5ba758073a85387535370)) = box30328_23_gram265_run0 := by decide +kernel

private def box30328_23_gram265_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram265_run0.bind (run row30328Orientation.signs 19 0x652060b86583807365728762805272a08670637063b853b782b6a2b5b3a58073875382536052))).map Grid.toRows)
private def box30328_23_gram265_run32 : Option (Grid 12) := box30328_23_gram265_run32Rows.map Grid.ofRows
private theorem box30328_23_gram265_run32_eq : (box30328_23_gram265_run0.bind (run row30328Orientation.signs 19 0x652060b86583807365728762805272a08670637063b853b782b6a2b5b3a58073875382536052)) = box30328_23_gram265_run32 := by decide +kernel

private theorem box30328_23_gram265_run : box30328_23_gram263_right.bind (run row30328Orientation.signs 51 0x652060b86583807365728762805272a08670637063b853b782b6a2b5b3a580738753825360526571a051a1b071b061b086a0b37053103210a853a672657261726072b052b2a082a072a031708230a3b731b7a2b572b5a0b571a5b0a5ba758073a85387535370) = box30328_23_gram265_run32 :=
  run_from_eq row30328Orientation.signs 32 19 0x652060b86583807365728762805272a08670637063b853b782b6a2b5b3a580738753825360526571a051a1b071b061b086a0b37053103210a853a672657261726072b052b2a082a072a031708230a3b731b7a2b572b5a0b571a5b0a5ba758073a85387535370 box30328_23_gram265_run0_eq (box30328_23_gram265_run32_eq)

def box30328_23_gram265 : Tree 12 := .close 51 0x652060b86583807365728762805272a08670637063b853b782b6a2b5b3a580738753825360526571a051a1b071b061b086a0b37053103210a853a672657261726072b052b2a082a072a031708230a3b731b7a2b572b5a0b571a5b0a5ba758073a85387535370
private theorem box30328_23_gram265_checked : box30328_23_gram265.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram263_right = true :=
  Tree.checkToFrom_close_eq box30328_23_gram265_run (by decide +kernel)

def box30328_23_gram263 : Tree 12 := .split 8 0xa8b7875353b7b37071b0b3a0a3705370 5 7 (-177074018621745) box30328_23_gram264 box30328_23_gram265
private theorem box30328_23_gram263_checked : box30328_23_gram263.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram262_left = true :=
  Tree.checkToFrom_split_eq box30328_23_gram263_run box30328_23_gram263_left_eq box30328_23_gram263_right_eq box30328_23_gram264_checked box30328_23_gram265_checked

private def box30328_23_gram266_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram262_right.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_23_gram266_run0 : Option (Grid 12) := box30328_23_gram266_run0Rows.map Grid.ofRows
private theorem box30328_23_gram266_run0_eq : (box30328_23_gram262_right.bind (run row30328Orientation.signs 1 0x7150)) = box30328_23_gram266_run0 := by decide +kernel

private theorem box30328_23_gram266_run : box30328_23_gram262_right.bind (run row30328Orientation.signs 1 0x7150) = box30328_23_gram266_run0 :=
  box30328_23_gram266_run0_eq

def box30328_23_gram266 : Tree 12 := .close 1 0x7150
private theorem box30328_23_gram266_checked : box30328_23_gram266.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram262_right = true :=
  Tree.checkToFrom_close_eq box30328_23_gram266_run (by decide +kernel)

def box30328_23_gram262 : Tree 12 := .split 7 0xb052b2a0a0b5b0a5b052a0512150 0 7 (105745263104631) box30328_23_gram263 box30328_23_gram266
private theorem box30328_23_gram262_checked : box30328_23_gram262.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram254_right = true :=
  Tree.checkToFrom_split_eq box30328_23_gram262_run box30328_23_gram262_left_eq box30328_23_gram262_right_eq box30328_23_gram263_checked box30328_23_gram266_checked

def box30328_23_gram254 : Tree 12 := .split 31 0x72b571a56372a1b0b2a032a0a37072b5a0b5b0a5b052a051a1b0b2a0a0b5b052a051a1b0b2a0b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b5b2a5ba75 0 5 (151290085734442) box30328_23_gram255 box30328_23_gram262
private theorem box30328_23_gram254_checked : box30328_23_gram254.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram252_right = true :=
  Tree.checkToFrom_split_eq box30328_23_gram254_run box30328_23_gram254_left_eq box30328_23_gram254_right_eq box30328_23_gram255_checked box30328_23_gram262_checked

def box30328_23_gram252 : Tree 12 := .split 0 0x0 5 7 (-187456383755066) box30328_23_gram253 box30328_23_gram254
private theorem box30328_23_gram252_checked : box30328_23_gram252.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram234_right = true :=
  Tree.checkToFrom_split_eq box30328_23_gram252_run box30328_23_gram252_left_eq box30328_23_gram252_right_eq box30328_23_gram253_checked box30328_23_gram254_checked

def box30328_23_gram234 : Tree 12 := .split 3 0x612040512150 0 7 (94359057447178) box30328_23_gram235 box30328_23_gram252
theorem box30328_23_gram234_checked : box30328_23_gram234.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram184_right = true :=
  Tree.checkToFrom_split_eq box30328_23_gram234_run box30328_23_gram234_left_eq box30328_23_gram234_right_eq box30328_23_gram235_checked box30328_23_gram252_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
