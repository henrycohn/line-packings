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
private theorem box30328_26_gram453_run : box30328_26_gram452_left.bind (run row30328Orientation.signs 0 0x0) = box30328_26_gram452_left :=
  run_from_zero row30328Orientation.signs 0 box30328_26_gram452_left

private def box30328_26_gram453_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram452_left 0 0 0 5 (186138645909633) false).map Grid.toRows)
private def box30328_26_gram453_left : Option (Grid 12) := box30328_26_gram453_leftRows.map Grid.ofRows
private theorem box30328_26_gram453_left_eq : splitChild? row30328Orientation.signs box30328_26_gram452_left 0 0 0 5 (186138645909633) false = box30328_26_gram453_left := by decide +kernel

private def box30328_26_gram453_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram452_left 0 0 0 5 (186138645909633) true).map Grid.toRows)
private def box30328_26_gram453_right : Option (Grid 12) := box30328_26_gram453_rightRows.map Grid.ofRows
private theorem box30328_26_gram453_right_eq : splitChild? row30328Orientation.signs box30328_26_gram452_left 0 0 0 5 (186138645909633) true = box30328_26_gram453_right := by decide +kernel

private theorem box30328_26_gram454_run : box30328_26_gram453_left.bind (run row30328Orientation.signs 0 0x0) = box30328_26_gram453_left :=
  run_from_zero row30328Orientation.signs 0 box30328_26_gram453_left

private def box30328_26_gram454_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram453_left 0 0 0 7 (95592158019744) false).map Grid.toRows)
private def box30328_26_gram454_left : Option (Grid 12) := box30328_26_gram454_leftRows.map Grid.ofRows
private theorem box30328_26_gram454_left_eq : splitChild? row30328Orientation.signs box30328_26_gram453_left 0 0 0 7 (95592158019744) false = box30328_26_gram454_left := by decide +kernel

private def box30328_26_gram454_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram453_left 0 0 0 7 (95592158019744) true).map Grid.toRows)
private def box30328_26_gram454_right : Option (Grid 12) := box30328_26_gram454_rightRows.map Grid.ofRows
private theorem box30328_26_gram454_right_eq : splitChild? row30328Orientation.signs box30328_26_gram453_left 0 0 0 7 (95592158019744) true = box30328_26_gram454_right := by decide +kernel

private theorem box30328_26_gram455_run : box30328_26_gram454_left.bind (run row30328Orientation.signs 0 0x0) = box30328_26_gram454_left :=
  run_from_zero row30328Orientation.signs 0 box30328_26_gram454_left

private def box30328_26_gram455_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram454_left 0 0 5 7 (-188398786697939) false).map Grid.toRows)
private def box30328_26_gram455_left : Option (Grid 12) := box30328_26_gram455_leftRows.map Grid.ofRows
private theorem box30328_26_gram455_left_eq : splitChild? row30328Orientation.signs box30328_26_gram454_left 0 0 5 7 (-188398786697939) false = box30328_26_gram455_left := by decide +kernel

private def box30328_26_gram455_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram454_left 0 0 5 7 (-188398786697939) true).map Grid.toRows)
private def box30328_26_gram455_right : Option (Grid 12) := box30328_26_gram455_rightRows.map Grid.ofRows
private theorem box30328_26_gram455_right_eq : splitChild? row30328Orientation.signs box30328_26_gram454_left 0 0 5 7 (-188398786697939) true = box30328_26_gram455_right := by decide +kernel

private def box30328_26_gram456_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram455_left.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_26_gram456_run0 : Option (Grid 12) := box30328_26_gram456_run0Rows.map Grid.ofRows
private theorem box30328_26_gram456_run0_eq : (box30328_26_gram455_left.bind (run row30328Orientation.signs 1 0x7150)) = box30328_26_gram456_run0 := by decide +kernel

private theorem box30328_26_gram456_run : box30328_26_gram455_left.bind (run row30328Orientation.signs 1 0x7150) = box30328_26_gram456_run0 :=
  box30328_26_gram456_run0_eq

def box30328_26_gram456 : Tree 12 := .close 1 0x7150
private theorem box30328_26_gram456_checked : box30328_26_gram456.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram455_left = true :=
  Tree.checkToFrom_close_eq box30328_26_gram456_run (by decide +kernel)

private def box30328_26_gram457_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram455_right.bind (run row30328Orientation.signs 28 0x72b571a5a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b052a051a1b0b2a0a0b5b0a5a051a1b0b052b2a0a0b5b0a5b052a051a1b5b2a5ba75))).map Grid.toRows)
private def box30328_26_gram457_run0 : Option (Grid 12) := box30328_26_gram457_run0Rows.map Grid.ofRows
private theorem box30328_26_gram457_run0_eq : (box30328_26_gram455_right.bind (run row30328Orientation.signs 28 0x72b571a5a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b052a051a1b0b2a0a0b5b0a5a051a1b0b052b2a0a0b5b0a5b052a051a1b5b2a5ba75)) = box30328_26_gram457_run0 := by decide +kernel

private theorem box30328_26_gram457_run : box30328_26_gram455_right.bind (run row30328Orientation.signs 28 0x72b571a5a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b052a051a1b0b2a0a0b5b0a5a051a1b0b052b2a0a0b5b0a5b052a051a1b5b2a5ba75) = box30328_26_gram457_run0 :=
  box30328_26_gram457_run0_eq

private def box30328_26_gram457_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram457_run0 0 0 0 5 (174820334923397) false).map Grid.toRows)
private def box30328_26_gram457_left : Option (Grid 12) := box30328_26_gram457_leftRows.map Grid.ofRows
private theorem box30328_26_gram457_left_eq : splitChild? row30328Orientation.signs box30328_26_gram457_run0 0 0 0 5 (174820334923397) false = box30328_26_gram457_left := by decide +kernel

private def box30328_26_gram457_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram457_run0 0 0 0 5 (174820334923397) true).map Grid.toRows)
private def box30328_26_gram457_right : Option (Grid 12) := box30328_26_gram457_rightRows.map Grid.ofRows
private theorem box30328_26_gram457_right_eq : splitChild? row30328Orientation.signs box30328_26_gram457_run0 0 0 0 5 (174820334923397) true = box30328_26_gram457_right := by decide +kernel

private def box30328_26_gram458_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram457_left.bind (run row30328Orientation.signs 18 0xb052a051a1b0b2a0a0b5b0a56072b052a051a1b0b2a0a0b56372b052a051327072502150))).map Grid.toRows)
private def box30328_26_gram458_run0 : Option (Grid 12) := box30328_26_gram458_run0Rows.map Grid.ofRows
private theorem box30328_26_gram458_run0_eq : (box30328_26_gram457_left.bind (run row30328Orientation.signs 18 0xb052a051a1b0b2a0a0b5b0a56072b052a051a1b0b2a0a0b56372b052a051327072502150)) = box30328_26_gram458_run0 := by decide +kernel

private theorem box30328_26_gram458_run : box30328_26_gram457_left.bind (run row30328Orientation.signs 18 0xb052a051a1b0b2a0a0b5b0a56072b052a051a1b0b2a0a0b56372b052a051327072502150) = box30328_26_gram458_run0 :=
  box30328_26_gram458_run0_eq

private def box30328_26_gram458_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram458_run0 0 0 0 7 (84273847033508) false).map Grid.toRows)
private def box30328_26_gram458_left : Option (Grid 12) := box30328_26_gram458_leftRows.map Grid.ofRows
private theorem box30328_26_gram458_left_eq : splitChild? row30328Orientation.signs box30328_26_gram458_run0 0 0 0 7 (84273847033508) false = box30328_26_gram458_left := by decide +kernel

private def box30328_26_gram458_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram458_run0 0 0 0 7 (84273847033508) true).map Grid.toRows)
private def box30328_26_gram458_right : Option (Grid 12) := box30328_26_gram458_rightRows.map Grid.ofRows
private theorem box30328_26_gram458_right_eq : splitChild? row30328Orientation.signs box30328_26_gram458_run0 0 0 0 7 (84273847033508) true = box30328_26_gram458_right := by decide +kernel

private def box30328_26_gram459_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram458_left.bind (run row30328Orientation.signs 8 0x3120637032706520607271b072a0a370))).map Grid.toRows)
private def box30328_26_gram459_run0 : Option (Grid 12) := box30328_26_gram459_run0Rows.map Grid.ofRows
private theorem box30328_26_gram459_run0_eq : (box30328_26_gram458_left.bind (run row30328Orientation.signs 8 0x3120637032706520607271b072a0a370)) = box30328_26_gram459_run0 := by decide +kernel

private theorem box30328_26_gram459_run : box30328_26_gram458_left.bind (run row30328Orientation.signs 8 0x3120637032706520607271b072a0a370) = box30328_26_gram459_run0 :=
  box30328_26_gram459_run0_eq

private def box30328_26_gram459_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram459_run0 0 0 5 7 (-178210546105856) false).map Grid.toRows)
private def box30328_26_gram459_left : Option (Grid 12) := box30328_26_gram459_leftRows.map Grid.ofRows
private theorem box30328_26_gram459_left_eq : splitChild? row30328Orientation.signs box30328_26_gram459_run0 0 0 5 7 (-178210546105856) false = box30328_26_gram459_left := by decide +kernel

private def box30328_26_gram459_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram459_run0 0 0 5 7 (-178210546105856) true).map Grid.toRows)
private def box30328_26_gram459_right : Option (Grid 12) := box30328_26_gram459_rightRows.map Grid.ofRows
private theorem box30328_26_gram459_right_eq : splitChild? row30328Orientation.signs box30328_26_gram459_run0 0 0 5 7 (-178210546105856) true = box30328_26_gram459_right := by decide +kernel

private def box30328_26_gram460_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram459_left.bind (run row30328Orientation.signs 32 0x32868276327676b572b56385b26565838563865382535382873285326532637076305310321063b882b6b3a58653825365726072653263703170b3105310321063b872b5b3a5b1a571a5b0a5ba75867382738753a1726072b352b052b27153703270317072507150))).map Grid.toRows)
private def box30328_26_gram460_run0 : Option (Grid 12) := box30328_26_gram460_run0Rows.map Grid.ofRows
private theorem box30328_26_gram460_run0_eq : (box30328_26_gram459_left.bind (run row30328Orientation.signs 32 0x32868276327676b572b56385b26565838563865382535382873285326532637076305310321063b882b6b3a58653825365726072653263703170b3105310321063b872b5b3a5b1a571a5b0a5ba75867382738753a1726072b352b052b27153703270317072507150)) = box30328_26_gram460_run0 := by decide +kernel

private def box30328_26_gram460_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram460_run0.bind (run row30328Orientation.signs 20 0x32868276327676b572b56385b26565838563865382535382873285326532637076305310321063b8))).map Grid.toRows)
private def box30328_26_gram460_run32 : Option (Grid 12) := box30328_26_gram460_run32Rows.map Grid.ofRows
private theorem box30328_26_gram460_run32_eq : (box30328_26_gram460_run0.bind (run row30328Orientation.signs 20 0x32868276327676b572b56385b26565838563865382535382873285326532637076305310321063b8)) = box30328_26_gram460_run32 := by decide +kernel

private theorem box30328_26_gram460_run : box30328_26_gram459_left.bind (run row30328Orientation.signs 52 0x32868276327676b572b56385b26565838563865382535382873285326532637076305310321063b882b6b3a58653825365726072653263703170b3105310321063b872b5b3a5b1a571a5b0a5ba75867382738753a1726072b352b052b27153703270317072507150) = box30328_26_gram460_run32 :=
  run_from_eq row30328Orientation.signs 32 20 0x32868276327676b572b56385b26565838563865382535382873285326532637076305310321063b882b6b3a58653825365726072653263703170b3105310321063b872b5b3a5b1a571a5b0a5ba75867382738753a1726072b352b052b27153703270317072507150 box30328_26_gram460_run0_eq (box30328_26_gram460_run32_eq)

def box30328_26_gram460 : Tree 12 := .close 52 0x32868276327676b572b56385b26565838563865382535382873285326532637076305310321063b882b6b3a58653825365726072653263703170b3105310321063b872b5b3a5b1a571a5b0a5ba75867382738753a1726072b352b052b27153703270317072507150
private theorem box30328_26_gram460_checked : box30328_26_gram460.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram459_left = true :=
  Tree.checkToFrom_close_eq box30328_26_gram460_run (by decide +kernel)

private def box30328_26_gram461_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram459_right.bind (run row30328Orientation.signs 32 0x206565836073865353828532653263707630321063b882b6865382536572607282a072a0b37063703170b310531063b8a2b5b1a58673a853b3a2a372a0726072b071a051a1b071b0b2a0b3703270317063b8a8b7b3a782b6a2b572b5a0b5b1a571a5b0a5ba75b275a1758673807387535370))).map Grid.toRows)
private def box30328_26_gram461_run0 : Option (Grid 12) := box30328_26_gram461_run0Rows.map Grid.ofRows
private theorem box30328_26_gram461_run0_eq : (box30328_26_gram459_right.bind (run row30328Orientation.signs 32 0x206565836073865353828532653263707630321063b882b6865382536572607282a072a0b37063703170b310531063b8a2b5b1a58673a853b3a2a372a0726072b071a051a1b071b0b2a0b3703270317063b8a8b7b3a782b6a2b572b5a0b5b1a571a5b0a5ba75b275a1758673807387535370)) = box30328_26_gram461_run0 := by decide +kernel

private def box30328_26_gram461_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram461_run0.bind (run row30328Orientation.signs 25 0x206565836073865353828532653263707630321063b882b6865382536572607282a072a0b37063703170b310531063b8a2b5))).map Grid.toRows)
private def box30328_26_gram461_run32 : Option (Grid 12) := box30328_26_gram461_run32Rows.map Grid.ofRows
private theorem box30328_26_gram461_run32_eq : (box30328_26_gram461_run0.bind (run row30328Orientation.signs 25 0x206565836073865353828532653263707630321063b882b6865382536572607282a072a0b37063703170b310531063b8a2b5)) = box30328_26_gram461_run32 := by decide +kernel

private theorem box30328_26_gram461_run : box30328_26_gram459_right.bind (run row30328Orientation.signs 57 0x206565836073865353828532653263707630321063b882b6865382536572607282a072a0b37063703170b310531063b8a2b5b1a58673a853b3a2a372a0726072b071a051a1b071b0b2a0b3703270317063b8a8b7b3a782b6a2b572b5a0b5b1a571a5b0a5ba75b275a1758673807387535370) = box30328_26_gram461_run32 :=
  run_from_eq row30328Orientation.signs 32 25 0x206565836073865353828532653263707630321063b882b6865382536572607282a072a0b37063703170b310531063b8a2b5b1a58673a853b3a2a372a0726072b071a051a1b071b0b2a0b3703270317063b8a8b7b3a782b6a2b572b5a0b5b1a571a5b0a5ba75b275a1758673807387535370 box30328_26_gram461_run0_eq (box30328_26_gram461_run32_eq)

def box30328_26_gram461 : Tree 12 := .close 57 0x206565836073865353828532653263707630321063b882b6865382536572607282a072a0b37063703170b310531063b8a2b5b1a58673a853b3a2a372a0726072b071a051a1b071b0b2a0b3703270317063b8a8b7b3a782b6a2b572b5a0b5b1a571a5b0a5ba75b275a1758673807387535370
private theorem box30328_26_gram461_checked : box30328_26_gram461.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram459_right = true :=
  Tree.checkToFrom_close_eq box30328_26_gram461_run (by decide +kernel)

def box30328_26_gram459 : Tree 12 := .split 8 0x3120637032706520607271b072a0a370 5 7 (-178210546105856) box30328_26_gram460 box30328_26_gram461
private theorem box30328_26_gram459_checked : box30328_26_gram459.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram458_left = true :=
  Tree.checkToFrom_split_eq box30328_26_gram459_run box30328_26_gram459_left_eq box30328_26_gram459_right_eq box30328_26_gram460_checked box30328_26_gram461_checked

private def box30328_26_gram462_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram458_right.bind (run row30328Orientation.signs 32 0x85208576827676857285807386538253538280528532637087508730652063b8658782b66073865380526532873063b882b6b3a586738073875382538052b370b3105310321063b882b686738253637031708230312063b88673807387536072b35263705370327072507150))).map Grid.toRows)
private def box30328_26_gram462_run0 : Option (Grid 12) := box30328_26_gram462_run0Rows.map Grid.ofRows
private theorem box30328_26_gram462_run0_eq : (box30328_26_gram458_right.bind (run row30328Orientation.signs 32 0x85208576827676857285807386538253538280528532637087508730652063b8658782b66073865380526532873063b882b6b3a586738073875382538052b370b3105310321063b882b686738253637031708230312063b88673807387536072b35263705370327072507150)) = box30328_26_gram462_run0 := by decide +kernel

private def box30328_26_gram462_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram462_run0.bind (run row30328Orientation.signs 22 0x85208576827676857285807386538253538280528532637087508730652063b8658782b66073865380526532))).map Grid.toRows)
private def box30328_26_gram462_run32 : Option (Grid 12) := box30328_26_gram462_run32Rows.map Grid.ofRows
private theorem box30328_26_gram462_run32_eq : (box30328_26_gram462_run0.bind (run row30328Orientation.signs 22 0x85208576827676857285807386538253538280528532637087508730652063b8658782b66073865380526532)) = box30328_26_gram462_run32 := by decide +kernel

private theorem box30328_26_gram462_run : box30328_26_gram458_right.bind (run row30328Orientation.signs 54 0x85208576827676857285807386538253538280528532637087508730652063b8658782b66073865380526532873063b882b6b3a586738073875382538052b370b3105310321063b882b686738253637031708230312063b88673807387536072b35263705370327072507150) = box30328_26_gram462_run32 :=
  run_from_eq row30328Orientation.signs 32 22 0x85208576827676857285807386538253538280528532637087508730652063b8658782b66073865380526532873063b882b6b3a586738073875382538052b370b3105310321063b882b686738253637031708230312063b88673807387536072b35263705370327072507150 box30328_26_gram462_run0_eq (box30328_26_gram462_run32_eq)

def box30328_26_gram462 : Tree 12 := .close 54 0x85208576827676857285807386538253538280528532637087508730652063b8658782b66073865380526532873063b882b6b3a586738073875382538052b370b3105310321063b882b686738253637031708230312063b88673807387536072b35263705370327072507150
private theorem box30328_26_gram462_checked : box30328_26_gram462.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram458_right = true :=
  Tree.checkToFrom_close_eq box30328_26_gram462_run (by decide +kernel)

def box30328_26_gram458 : Tree 12 := .split 18 0xb052a051a1b0b2a0a0b5b0a56072b052a051a1b0b2a0a0b56372b052a051327072502150 0 7 (84273847033508) box30328_26_gram459 box30328_26_gram462
private theorem box30328_26_gram458_checked : box30328_26_gram458.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram457_left = true :=
  Tree.checkToFrom_split_eq box30328_26_gram458_run box30328_26_gram458_left_eq box30328_26_gram458_right_eq box30328_26_gram459_checked box30328_26_gram462_checked

private def box30328_26_gram463_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram457_right.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_26_gram463_run0 : Option (Grid 12) := box30328_26_gram463_run0Rows.map Grid.ofRows
private theorem box30328_26_gram463_run0_eq : (box30328_26_gram457_right.bind (run row30328Orientation.signs 1 0x7150)) = box30328_26_gram463_run0 := by decide +kernel

private theorem box30328_26_gram463_run : box30328_26_gram457_right.bind (run row30328Orientation.signs 1 0x7150) = box30328_26_gram463_run0 :=
  box30328_26_gram463_run0_eq

def box30328_26_gram463 : Tree 12 := .close 1 0x7150
private theorem box30328_26_gram463_checked : box30328_26_gram463.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram457_right = true :=
  Tree.checkToFrom_close_eq box30328_26_gram463_run (by decide +kernel)

def box30328_26_gram457 : Tree 12 := .split 28 0x72b571a5a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b052a051a1b0b2a0a0b5b0a5a051a1b0b052b2a0a0b5b0a5b052a051a1b5b2a5ba75 0 5 (174820334923397) box30328_26_gram458 box30328_26_gram463
private theorem box30328_26_gram457_checked : box30328_26_gram457.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram455_right = true :=
  Tree.checkToFrom_split_eq box30328_26_gram457_run box30328_26_gram457_left_eq box30328_26_gram457_right_eq box30328_26_gram458_checked box30328_26_gram463_checked

def box30328_26_gram455 : Tree 12 := .split 0 0x0 5 7 (-188398786697939) box30328_26_gram456 box30328_26_gram457
private theorem box30328_26_gram455_checked : box30328_26_gram455.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram454_left = true :=
  Tree.checkToFrom_split_eq box30328_26_gram455_run box30328_26_gram455_left_eq box30328_26_gram455_right_eq box30328_26_gram456_checked box30328_26_gram457_checked

private def box30328_26_gram464_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram454_right.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_26_gram464_run0 : Option (Grid 12) := box30328_26_gram464_run0Rows.map Grid.ofRows
private theorem box30328_26_gram464_run0_eq : (box30328_26_gram454_right.bind (run row30328Orientation.signs 1 0x7150)) = box30328_26_gram464_run0 := by decide +kernel

private theorem box30328_26_gram464_run : box30328_26_gram454_right.bind (run row30328Orientation.signs 1 0x7150) = box30328_26_gram464_run0 :=
  box30328_26_gram464_run0_eq

def box30328_26_gram464 : Tree 12 := .close 1 0x7150
private theorem box30328_26_gram464_checked : box30328_26_gram464.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram454_right = true :=
  Tree.checkToFrom_close_eq box30328_26_gram464_run (by decide +kernel)

def box30328_26_gram454 : Tree 12 := .split 0 0x0 0 7 (95592158019744) box30328_26_gram455 box30328_26_gram464
private theorem box30328_26_gram454_checked : box30328_26_gram454.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram453_left = true :=
  Tree.checkToFrom_split_eq box30328_26_gram454_run box30328_26_gram454_left_eq box30328_26_gram454_right_eq box30328_26_gram455_checked box30328_26_gram464_checked

private def box30328_26_gram465_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram453_right.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_26_gram465_run0 : Option (Grid 12) := box30328_26_gram465_run0Rows.map Grid.ofRows
private theorem box30328_26_gram465_run0_eq : (box30328_26_gram453_right.bind (run row30328Orientation.signs 1 0x7150)) = box30328_26_gram465_run0 := by decide +kernel

private theorem box30328_26_gram465_run : box30328_26_gram453_right.bind (run row30328Orientation.signs 1 0x7150) = box30328_26_gram465_run0 :=
  box30328_26_gram465_run0_eq

def box30328_26_gram465 : Tree 12 := .close 1 0x7150
private theorem box30328_26_gram465_checked : box30328_26_gram465.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram453_right = true :=
  Tree.checkToFrom_close_eq box30328_26_gram465_run (by decide +kernel)

def box30328_26_gram453 : Tree 12 := .split 0 0x0 0 5 (186138645909633) box30328_26_gram454 box30328_26_gram465
theorem box30328_26_gram453_checked : box30328_26_gram453.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram452_left = true :=
  Tree.checkToFrom_split_eq box30328_26_gram453_run box30328_26_gram453_left_eq box30328_26_gram453_right_eq box30328_26_gram454_checked box30328_26_gram465_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
