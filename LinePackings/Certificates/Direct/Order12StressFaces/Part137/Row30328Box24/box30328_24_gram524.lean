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
private theorem box30328_24_gram524_run : box30328_24_gram523_left.bind (run row30328Orientation.signs 0 0x0) = box30328_24_gram523_left :=
  run_from_zero row30328Orientation.signs 0 box30328_24_gram523_left

private def box30328_24_gram524_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram523_left 0 0 0 5 (140224205541154) false).map Grid.toRows)
private def box30328_24_gram524_left : Option (Grid 12) := box30328_24_gram524_leftRows.map Grid.ofRows
private theorem box30328_24_gram524_left_eq : splitChild? row30328Orientation.signs box30328_24_gram523_left 0 0 0 5 (140224205541154) false = box30328_24_gram524_left := by decide +kernel

private def box30328_24_gram524_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram523_left 0 0 0 5 (140224205541154) true).map Grid.toRows)
private def box30328_24_gram524_right : Option (Grid 12) := box30328_24_gram524_rightRows.map Grid.ofRows
private theorem box30328_24_gram524_right_eq : splitChild? row30328Orientation.signs box30328_24_gram523_left 0 0 0 5 (140224205541154) true = box30328_24_gram524_right := by decide +kernel

private theorem box30328_24_gram525_run : box30328_24_gram524_left.bind (run row30328Orientation.signs 0 0x0) = box30328_24_gram524_left :=
  run_from_zero row30328Orientation.signs 0 box30328_24_gram524_left

private def box30328_24_gram525_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram524_left 0 0 0 7 (140224205541154) false).map Grid.toRows)
private def box30328_24_gram525_left : Option (Grid 12) := box30328_24_gram525_leftRows.map Grid.ofRows
private theorem box30328_24_gram525_left_eq : splitChild? row30328Orientation.signs box30328_24_gram524_left 0 0 0 7 (140224205541154) false = box30328_24_gram525_left := by decide +kernel

private def box30328_24_gram525_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram524_left 0 0 0 7 (140224205541154) true).map Grid.toRows)
private def box30328_24_gram525_right : Option (Grid 12) := box30328_24_gram525_rightRows.map Grid.ofRows
private theorem box30328_24_gram525_right_eq : splitChild? row30328Orientation.signs box30328_24_gram524_left 0 0 0 7 (140224205541154) true = box30328_24_gram525_right := by decide +kernel

private def box30328_24_gram526_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram525_left.bind (run row30328Orientation.signs 2 0x63723270))).map Grid.toRows)
private def box30328_24_gram526_run0 : Option (Grid 12) := box30328_24_gram526_run0Rows.map Grid.ofRows
private theorem box30328_24_gram526_run0_eq : (box30328_24_gram525_left.bind (run row30328Orientation.signs 2 0x63723270)) = box30328_24_gram526_run0 := by decide +kernel

private theorem box30328_24_gram526_run : box30328_24_gram525_left.bind (run row30328Orientation.signs 2 0x63723270) = box30328_24_gram526_run0 :=
  box30328_24_gram526_run0_eq

private def box30328_24_gram526_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram526_run0 0 0 5 7 (-187768606334403) false).map Grid.toRows)
private def box30328_24_gram526_left : Option (Grid 12) := box30328_24_gram526_leftRows.map Grid.ofRows
private theorem box30328_24_gram526_left_eq : splitChild? row30328Orientation.signs box30328_24_gram526_run0 0 0 5 7 (-187768606334403) false = box30328_24_gram526_left := by decide +kernel

private def box30328_24_gram526_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram526_run0 0 0 5 7 (-187768606334403) true).map Grid.toRows)
private def box30328_24_gram526_right : Option (Grid 12) := box30328_24_gram526_rightRows.map Grid.ofRows
private theorem box30328_24_gram526_right_eq : splitChild? row30328Orientation.signs box30328_24_gram526_run0 0 0 5 7 (-187768606334403) true = box30328_24_gram526_right := by decide +kernel

private def box30328_24_gram527_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram526_left.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_24_gram527_run0 : Option (Grid 12) := box30328_24_gram527_run0Rows.map Grid.ofRows
private theorem box30328_24_gram527_run0_eq : (box30328_24_gram526_left.bind (run row30328Orientation.signs 1 0x7150)) = box30328_24_gram527_run0 := by decide +kernel

private theorem box30328_24_gram527_run : box30328_24_gram526_left.bind (run row30328Orientation.signs 1 0x7150) = box30328_24_gram527_run0 :=
  box30328_24_gram527_run0_eq

def box30328_24_gram527 : Tree 12 := .close 1 0x7150
private theorem box30328_24_gram527_checked : box30328_24_gram527.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram526_left = true :=
  Tree.checkToFrom_close_eq box30328_24_gram527_run (by decide +kernel)

private def box30328_24_gram528_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram526_right.bind (run row30328Orientation.signs 3 0xb2a5b0a5ba75))).map Grid.toRows)
private def box30328_24_gram528_run0 : Option (Grid 12) := box30328_24_gram528_run0Rows.map Grid.ofRows
private theorem box30328_24_gram528_run0_eq : (box30328_24_gram526_right.bind (run row30328Orientation.signs 3 0xb2a5b0a5ba75)) = box30328_24_gram528_run0 := by decide +kernel

private theorem box30328_24_gram528_run : box30328_24_gram526_right.bind (run row30328Orientation.signs 3 0xb2a5b0a5ba75) = box30328_24_gram528_run0 :=
  box30328_24_gram528_run0_eq

private def box30328_24_gram528_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram528_run0 0 0 0 5 (128860601135484) false).map Grid.toRows)
private def box30328_24_gram528_left : Option (Grid 12) := box30328_24_gram528_leftRows.map Grid.ofRows
private theorem box30328_24_gram528_left_eq : splitChild? row30328Orientation.signs box30328_24_gram528_run0 0 0 0 5 (128860601135484) false = box30328_24_gram528_left := by decide +kernel

private def box30328_24_gram528_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram528_run0 0 0 0 5 (128860601135484) true).map Grid.toRows)
private def box30328_24_gram528_right : Option (Grid 12) := box30328_24_gram528_rightRows.map Grid.ofRows
private theorem box30328_24_gram528_right_eq : splitChild? row30328Orientation.signs box30328_24_gram528_run0 0 0 0 5 (128860601135484) true = box30328_24_gram528_right := by decide +kernel

private def box30328_24_gram529_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram528_left.bind (run row30328Orientation.signs 32 0xb052b210b073a372b3a032a072b5a0b5b073a372b052b3a032a03120b210a0b5b073b052b3a0b210a0b5b073b052b3a0b210a0b5b073b052b3a0b210a0b5b073b052b3a0b210a0b5b073b052b3a0b210a0b5b073b052b3a0b210a0b5b073b052b3a0b210a0b5a372b052327072502150))).map Grid.toRows)
private def box30328_24_gram529_run0 : Option (Grid 12) := box30328_24_gram529_run0Rows.map Grid.ofRows
private theorem box30328_24_gram529_run0_eq : (box30328_24_gram528_left.bind (run row30328Orientation.signs 32 0xb052b210b073a372b3a032a072b5a0b5b073a372b052b3a032a03120b210a0b5b073b052b3a0b210a0b5b073b052b3a0b210a0b5b073b052b3a0b210a0b5b073b052b3a0b210a0b5b073b052b3a0b210a0b5b073b052b3a0b210a0b5b073b052b3a0b210a0b5a372b052327072502150)) = box30328_24_gram529_run0 := by decide +kernel

private def box30328_24_gram529_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram529_run0.bind (run row30328Orientation.signs 24 0xb052b210b073a372b3a032a072b5a0b5b073a372b052b3a032a03120b210a0b5b073b052b3a0b210a0b5b073b052b3a0))).map Grid.toRows)
private def box30328_24_gram529_run32 : Option (Grid 12) := box30328_24_gram529_run32Rows.map Grid.ofRows
private theorem box30328_24_gram529_run32_eq : (box30328_24_gram529_run0.bind (run row30328Orientation.signs 24 0xb052b210b073a372b3a032a072b5a0b5b073a372b052b3a032a03120b210a0b5b073b052b3a0b210a0b5b073b052b3a0)) = box30328_24_gram529_run32 := by decide +kernel

private theorem box30328_24_gram529_run : box30328_24_gram528_left.bind (run row30328Orientation.signs 56 0xb052b210b073a372b3a032a072b5a0b5b073a372b052b3a032a03120b210a0b5b073b052b3a0b210a0b5b073b052b3a0b210a0b5b073b052b3a0b210a0b5b073b052b3a0b210a0b5b073b052b3a0b210a0b5b073b052b3a0b210a0b5b073b052b3a0b210a0b5a372b052327072502150) = box30328_24_gram529_run32 :=
  run_from_eq row30328Orientation.signs 32 24 0xb052b210b073a372b3a032a072b5a0b5b073a372b052b3a032a03120b210a0b5b073b052b3a0b210a0b5b073b052b3a0b210a0b5b073b052b3a0b210a0b5b073b052b3a0b210a0b5b073b052b3a0b210a0b5b073b052b3a0b210a0b5b073b052b3a0b210a0b5a372b052327072502150 box30328_24_gram529_run0_eq (box30328_24_gram529_run32_eq)

private def box30328_24_gram529_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram529_run32 0 0 0 7 (128860601135484) false).map Grid.toRows)
private def box30328_24_gram529_left : Option (Grid 12) := box30328_24_gram529_leftRows.map Grid.ofRows
private theorem box30328_24_gram529_left_eq : splitChild? row30328Orientation.signs box30328_24_gram529_run32 0 0 0 7 (128860601135484) false = box30328_24_gram529_left := by decide +kernel

private def box30328_24_gram529_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram529_run32 0 0 0 7 (128860601135484) true).map Grid.toRows)
private def box30328_24_gram529_right : Option (Grid 12) := box30328_24_gram529_rightRows.map Grid.ofRows
private theorem box30328_24_gram529_right_eq : splitChild? row30328Orientation.signs box30328_24_gram529_run32 0 0 0 7 (128860601135484) true = box30328_24_gram529_right := by decide +kernel

private def box30328_24_gram530_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram529_left.bind (run row30328Orientation.signs 32 0x763063b8607386536052637076306520532063b865836073865332a06370531063b8a3723172a072605232a0865072b5807387536572a372a07265b0b250531053b731b772b5b073b0526052b3a0b250b21071a5b0736572a372a172a072b3a0327072507120))).map Grid.toRows)
private def box30328_24_gram530_run0 : Option (Grid 12) := box30328_24_gram530_run0Rows.map Grid.ofRows
private theorem box30328_24_gram530_run0_eq : (box30328_24_gram529_left.bind (run row30328Orientation.signs 32 0x763063b8607386536052637076306520532063b865836073865332a06370531063b8a3723172a072605232a0865072b5807387536572a372a07265b0b250531053b731b772b5b073b0526052b3a0b250b21071a5b0736572a372a172a072b3a0327072507120)) = box30328_24_gram530_run0 := by decide +kernel

private def box30328_24_gram530_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram530_run0.bind (run row30328Orientation.signs 19 0x763063b8607386536052637076306520532063b865836073865332a06370531063b8a3723172))).map Grid.toRows)
private def box30328_24_gram530_run32 : Option (Grid 12) := box30328_24_gram530_run32Rows.map Grid.ofRows
private theorem box30328_24_gram530_run32_eq : (box30328_24_gram530_run0.bind (run row30328Orientation.signs 19 0x763063b8607386536052637076306520532063b865836073865332a06370531063b8a3723172)) = box30328_24_gram530_run32 := by decide +kernel

private theorem box30328_24_gram530_run : box30328_24_gram529_left.bind (run row30328Orientation.signs 51 0x763063b8607386536052637076306520532063b865836073865332a06370531063b8a3723172a072605232a0865072b5807387536572a372a07265b0b250531053b731b772b5b073b0526052b3a0b250b21071a5b0736572a372a172a072b3a0327072507120) = box30328_24_gram530_run32 :=
  run_from_eq row30328Orientation.signs 32 19 0x763063b8607386536052637076306520532063b865836073865332a06370531063b8a3723172a072605232a0865072b5807387536572a372a07265b0b250531053b731b772b5b073b0526052b3a0b250b21071a5b0736572a372a172a072b3a0327072507120 box30328_24_gram530_run0_eq (box30328_24_gram530_run32_eq)

def box30328_24_gram530 : Tree 12 := .close 51 0x763063b8607386536052637076306520532063b865836073865332a06370531063b8a3723172a072605232a0865072b5807387536572a372a07265b0b250531053b731b772b5b073b0526052b3a0b250b21071a5b0736572a372a172a072b3a0327072507120
private theorem box30328_24_gram530_checked : box30328_24_gram530.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram529_left = true :=
  Tree.checkToFrom_close_eq box30328_24_gram530_run (by decide +kernel)

private def box30328_24_gram531_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram529_right.bind (run row30328Orientation.signs 32 0x80b660856583807386535372b05287b065b032a06370b25063b853b780b6b073a372b0526052b3a0b2a032a08650b2a7b073a07380736572a372a0726072b3a0327072507230))).map Grid.toRows)
private def box30328_24_gram531_run0 : Option (Grid 12) := box30328_24_gram531_run0Rows.map Grid.ofRows
private theorem box30328_24_gram531_run0_eq : (box30328_24_gram529_right.bind (run row30328Orientation.signs 32 0x80b660856583807386535372b05287b065b032a06370b25063b853b780b6b073a372b0526052b3a0b2a032a08650b2a7b073a07380736572a372a0726072b3a0327072507230)) = box30328_24_gram531_run0 := by decide +kernel

private def box30328_24_gram531_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram531_run0.bind (run row30328Orientation.signs 3 0x80b660856583))).map Grid.toRows)
private def box30328_24_gram531_run32 : Option (Grid 12) := box30328_24_gram531_run32Rows.map Grid.ofRows
private theorem box30328_24_gram531_run32_eq : (box30328_24_gram531_run0.bind (run row30328Orientation.signs 3 0x80b660856583)) = box30328_24_gram531_run32 := by decide +kernel

private theorem box30328_24_gram531_run : box30328_24_gram529_right.bind (run row30328Orientation.signs 35 0x80b660856583807386535372b05287b065b032a06370b25063b853b780b6b073a372b0526052b3a0b2a032a08650b2a7b073a07380736572a372a0726072b3a0327072507230) = box30328_24_gram531_run32 :=
  run_from_eq row30328Orientation.signs 32 3 0x80b660856583807386535372b05287b065b032a06370b25063b853b780b6b073a372b0526052b3a0b2a032a08650b2a7b073a07380736572a372a0726072b3a0327072507230 box30328_24_gram531_run0_eq (box30328_24_gram531_run32_eq)

def box30328_24_gram531 : Tree 12 := .close 35 0x80b660856583807386535372b05287b065b032a06370b25063b853b780b6b073a372b0526052b3a0b2a032a08650b2a7b073a07380736572a372a0726072b3a0327072507230
private theorem box30328_24_gram531_checked : box30328_24_gram531.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram529_right = true :=
  Tree.checkToFrom_close_eq box30328_24_gram531_run (by decide +kernel)

def box30328_24_gram529 : Tree 12 := .split 56 0xb052b210b073a372b3a032a072b5a0b5b073a372b052b3a032a03120b210a0b5b073b052b3a0b210a0b5b073b052b3a0b210a0b5b073b052b3a0b210a0b5b073b052b3a0b210a0b5b073b052b3a0b210a0b5b073b052b3a0b210a0b5b073b052b3a0b210a0b5a372b052327072502150 0 7 (128860601135484) box30328_24_gram530 box30328_24_gram531
private theorem box30328_24_gram529_checked : box30328_24_gram529.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram528_left = true :=
  Tree.checkToFrom_split_eq box30328_24_gram529_run box30328_24_gram529_left_eq box30328_24_gram529_right_eq box30328_24_gram530_checked box30328_24_gram531_checked

private def box30328_24_gram532_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram528_right.bind (run row30328Orientation.signs 16 0x53b765a0b3a0a0b5a372b0526052b2a032a0a0b5b0a56572a372b05232707250))).map Grid.toRows)
private def box30328_24_gram532_run0 : Option (Grid 12) := box30328_24_gram532_run0Rows.map Grid.ofRows
private theorem box30328_24_gram532_run0_eq : (box30328_24_gram528_right.bind (run row30328Orientation.signs 16 0x53b765a0b3a0a0b5a372b0526052b2a032a0a0b5b0a56572a372b05232707250)) = box30328_24_gram532_run0 := by decide +kernel

private theorem box30328_24_gram532_run : box30328_24_gram528_right.bind (run row30328Orientation.signs 16 0x53b765a0b3a0a0b5a372b0526052b2a032a0a0b5b0a56572a372b05232707250) = box30328_24_gram532_run0 :=
  box30328_24_gram532_run0_eq

private def box30328_24_gram532_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram532_run0 0 0 0 7 (128860601135484) false).map Grid.toRows)
private def box30328_24_gram532_left : Option (Grid 12) := box30328_24_gram532_leftRows.map Grid.ofRows
private theorem box30328_24_gram532_left_eq : splitChild? row30328Orientation.signs box30328_24_gram532_run0 0 0 0 7 (128860601135484) false = box30328_24_gram532_left := by decide +kernel

private def box30328_24_gram532_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram532_run0 0 0 0 7 (128860601135484) true).map Grid.toRows)
private def box30328_24_gram532_right : Option (Grid 12) := box30328_24_gram532_rightRows.map Grid.ofRows
private theorem box30328_24_gram532_right_eq : splitChild? row30328Orientation.signs box30328_24_gram532_run0 0 0 0 7 (128860601135484) true = box30328_24_gram532_right := by decide +kernel

private def box30328_24_gram533_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram532_left.bind (run row30328Orientation.signs 18 0x706360526370763063b865838653865063b865b065a08650b07380738753a07263705370))).map Grid.toRows)
private def box30328_24_gram533_run0 : Option (Grid 12) := box30328_24_gram533_run0Rows.map Grid.ofRows
private theorem box30328_24_gram533_run0_eq : (box30328_24_gram532_left.bind (run row30328Orientation.signs 18 0x706360526370763063b865838653865063b865b065a08650b07380738753a07263705370)) = box30328_24_gram533_run0 := by decide +kernel

private theorem box30328_24_gram533_run : box30328_24_gram532_left.bind (run row30328Orientation.signs 18 0x706360526370763063b865838653865063b865b065a08650b07380738753a07263705370) = box30328_24_gram533_run0 :=
  box30328_24_gram533_run0_eq

def box30328_24_gram533 : Tree 12 := .close 18 0x706360526370763063b865838653865063b865b065a08650b07380738753a07263705370
private theorem box30328_24_gram533_checked : box30328_24_gram533.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram532_left = true :=
  Tree.checkToFrom_close_eq box30328_24_gram533_run (by decide +kernel)

private def box30328_24_gram534_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram532_right.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_24_gram534_run0 : Option (Grid 12) := box30328_24_gram534_run0Rows.map Grid.ofRows
private theorem box30328_24_gram534_run0_eq : (box30328_24_gram532_right.bind (run row30328Orientation.signs 1 0x7150)) = box30328_24_gram534_run0 := by decide +kernel

private theorem box30328_24_gram534_run : box30328_24_gram532_right.bind (run row30328Orientation.signs 1 0x7150) = box30328_24_gram534_run0 :=
  box30328_24_gram534_run0_eq

def box30328_24_gram534 : Tree 12 := .close 1 0x7150
private theorem box30328_24_gram534_checked : box30328_24_gram534.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram532_right = true :=
  Tree.checkToFrom_close_eq box30328_24_gram534_run (by decide +kernel)

def box30328_24_gram532 : Tree 12 := .split 16 0x53b765a0b3a0a0b5a372b0526052b2a032a0a0b5b0a56572a372b05232707250 0 7 (128860601135484) box30328_24_gram533 box30328_24_gram534
private theorem box30328_24_gram532_checked : box30328_24_gram532.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram528_right = true :=
  Tree.checkToFrom_split_eq box30328_24_gram532_run box30328_24_gram532_left_eq box30328_24_gram532_right_eq box30328_24_gram533_checked box30328_24_gram534_checked

def box30328_24_gram528 : Tree 12 := .split 3 0xb2a5b0a5ba75 0 5 (128860601135484) box30328_24_gram529 box30328_24_gram532
private theorem box30328_24_gram528_checked : box30328_24_gram528.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram526_right = true :=
  Tree.checkToFrom_split_eq box30328_24_gram528_run box30328_24_gram528_left_eq box30328_24_gram528_right_eq box30328_24_gram529_checked box30328_24_gram532_checked

def box30328_24_gram526 : Tree 12 := .split 2 0x63723270 5 7 (-187768606334403) box30328_24_gram527 box30328_24_gram528
private theorem box30328_24_gram526_checked : box30328_24_gram526.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram525_left = true :=
  Tree.checkToFrom_split_eq box30328_24_gram526_run box30328_24_gram526_left_eq box30328_24_gram526_right_eq box30328_24_gram527_checked box30328_24_gram528_checked

private def box30328_24_gram535_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram525_right.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_24_gram535_run0 : Option (Grid 12) := box30328_24_gram535_run0Rows.map Grid.ofRows
private theorem box30328_24_gram535_run0_eq : (box30328_24_gram525_right.bind (run row30328Orientation.signs 1 0x7150)) = box30328_24_gram535_run0 := by decide +kernel

private theorem box30328_24_gram535_run : box30328_24_gram525_right.bind (run row30328Orientation.signs 1 0x7150) = box30328_24_gram535_run0 :=
  box30328_24_gram535_run0_eq

def box30328_24_gram535 : Tree 12 := .close 1 0x7150
private theorem box30328_24_gram535_checked : box30328_24_gram535.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram525_right = true :=
  Tree.checkToFrom_close_eq box30328_24_gram535_run (by decide +kernel)

def box30328_24_gram525 : Tree 12 := .split 0 0x0 0 7 (140224205541154) box30328_24_gram526 box30328_24_gram535
private theorem box30328_24_gram525_checked : box30328_24_gram525.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram524_left = true :=
  Tree.checkToFrom_split_eq box30328_24_gram525_run box30328_24_gram525_left_eq box30328_24_gram525_right_eq box30328_24_gram526_checked box30328_24_gram535_checked

private def box30328_24_gram536_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram524_right.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_24_gram536_run0 : Option (Grid 12) := box30328_24_gram536_run0Rows.map Grid.ofRows
private theorem box30328_24_gram536_run0_eq : (box30328_24_gram524_right.bind (run row30328Orientation.signs 1 0x7150)) = box30328_24_gram536_run0 := by decide +kernel

private theorem box30328_24_gram536_run : box30328_24_gram524_right.bind (run row30328Orientation.signs 1 0x7150) = box30328_24_gram536_run0 :=
  box30328_24_gram536_run0_eq

def box30328_24_gram536 : Tree 12 := .close 1 0x7150
private theorem box30328_24_gram536_checked : box30328_24_gram536.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram524_right = true :=
  Tree.checkToFrom_close_eq box30328_24_gram536_run (by decide +kernel)

def box30328_24_gram524 : Tree 12 := .split 0 0x0 0 5 (140224205541154) box30328_24_gram525 box30328_24_gram536
theorem box30328_24_gram524_checked : box30328_24_gram524.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram523_left = true :=
  Tree.checkToFrom_split_eq box30328_24_gram524_run box30328_24_gram524_left_eq box30328_24_gram524_right_eq box30328_24_gram525_checked box30328_24_gram536_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
