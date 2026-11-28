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
private def box30328_23_gram522_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram521_left.bind (run row30328Orientation.signs 1 0x2150))).map Grid.toRows)
private def box30328_23_gram522_run0 : Option (Grid 12) := box30328_23_gram522_run0Rows.map Grid.ofRows
private theorem box30328_23_gram522_run0_eq : (box30328_23_gram521_left.bind (run row30328Orientation.signs 1 0x2150)) = box30328_23_gram522_run0 := by decide +kernel

private theorem box30328_23_gram522_run : box30328_23_gram521_left.bind (run row30328Orientation.signs 1 0x2150) = box30328_23_gram522_run0 :=
  box30328_23_gram522_run0_eq

private def box30328_23_gram522_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram522_run0 0 0 0 7 (139903880076989) false).map Grid.toRows)
private def box30328_23_gram522_left : Option (Grid 12) := box30328_23_gram522_leftRows.map Grid.ofRows
private theorem box30328_23_gram522_left_eq : splitChild? row30328Orientation.signs box30328_23_gram522_run0 0 0 0 7 (139903880076989) false = box30328_23_gram522_left := by decide +kernel

private def box30328_23_gram522_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram522_run0 0 0 0 7 (139903880076989) true).map Grid.toRows)
private def box30328_23_gram522_right : Option (Grid 12) := box30328_23_gram522_rightRows.map Grid.ofRows
private theorem box30328_23_gram522_right_eq : splitChild? row30328Orientation.signs box30328_23_gram522_run0 0 0 0 7 (139903880076989) true = box30328_23_gram522_right := by decide +kernel

private def box30328_23_gram523_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram522_left.bind (run row30328Orientation.signs 2 0x63723270))).map Grid.toRows)
private def box30328_23_gram523_run0 : Option (Grid 12) := box30328_23_gram523_run0Rows.map Grid.ofRows
private theorem box30328_23_gram523_run0_eq : (box30328_23_gram522_left.bind (run row30328Orientation.signs 2 0x63723270)) = box30328_23_gram523_run0 := by decide +kernel

private theorem box30328_23_gram523_run : box30328_23_gram522_left.bind (run row30328Orientation.signs 2 0x63723270) = box30328_23_gram523_run0 :=
  box30328_23_gram523_run0_eq

private def box30328_23_gram523_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram523_run0 0 0 5 7 (-145926923221783) false).map Grid.toRows)
private def box30328_23_gram523_left : Option (Grid 12) := box30328_23_gram523_leftRows.map Grid.ofRows
private theorem box30328_23_gram523_left_eq : splitChild? row30328Orientation.signs box30328_23_gram523_run0 0 0 5 7 (-145926923221783) false = box30328_23_gram523_left := by decide +kernel

private def box30328_23_gram523_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram523_run0 0 0 5 7 (-145926923221783) true).map Grid.toRows)
private def box30328_23_gram523_right : Option (Grid 12) := box30328_23_gram523_rightRows.map Grid.ofRows
private theorem box30328_23_gram523_right_eq : splitChild? row30328Orientation.signs box30328_23_gram523_run0 0 0 5 7 (-145926923221783) true = box30328_23_gram523_right := by decide +kernel

private def box30328_23_gram524_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram523_left.bind (run row30328Orientation.signs 4 0x71a5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_23_gram524_run0 : Option (Grid 12) := box30328_23_gram524_run0Rows.map Grid.ofRows
private theorem box30328_23_gram524_run0_eq : (box30328_23_gram523_left.bind (run row30328Orientation.signs 4 0x71a5a1b5b2a5ba75)) = box30328_23_gram524_run0 := by decide +kernel

private theorem box30328_23_gram524_run : box30328_23_gram523_left.bind (run row30328Orientation.signs 4 0x71a5a1b5b2a5ba75) = box30328_23_gram524_run0 :=
  box30328_23_gram524_run0_eq

private def box30328_23_gram524_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram524_run0 0 0 0 5 (128517674419536) false).map Grid.toRows)
private def box30328_23_gram524_left : Option (Grid 12) := box30328_23_gram524_leftRows.map Grid.ofRows
private theorem box30328_23_gram524_left_eq : splitChild? row30328Orientation.signs box30328_23_gram524_run0 0 0 0 5 (128517674419536) false = box30328_23_gram524_left := by decide +kernel

private def box30328_23_gram524_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram524_run0 0 0 0 5 (128517674419536) true).map Grid.toRows)
private def box30328_23_gram524_right : Option (Grid 12) := box30328_23_gram524_rightRows.map Grid.ofRows
private theorem box30328_23_gram524_right_eq : splitChild? row30328Orientation.signs box30328_23_gram524_run0 0 0 0 5 (128517674419536) true = box30328_23_gram524_right := by decide +kernel

private def box30328_23_gram525_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram524_left.bind (run row30328Orientation.signs 3 0xa0b5b0522150))).map Grid.toRows)
private def box30328_23_gram525_run0 : Option (Grid 12) := box30328_23_gram525_run0Rows.map Grid.ofRows
private theorem box30328_23_gram525_run0_eq : (box30328_23_gram524_left.bind (run row30328Orientation.signs 3 0xa0b5b0522150)) = box30328_23_gram525_run0 := by decide +kernel

private theorem box30328_23_gram525_run : box30328_23_gram524_left.bind (run row30328Orientation.signs 3 0xa0b5b0522150) = box30328_23_gram525_run0 :=
  box30328_23_gram525_run0_eq

private def box30328_23_gram525_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram525_run0 0 0 0 7 (128517674419536) false).map Grid.toRows)
private def box30328_23_gram525_left : Option (Grid 12) := box30328_23_gram525_leftRows.map Grid.ofRows
private theorem box30328_23_gram525_left_eq : splitChild? row30328Orientation.signs box30328_23_gram525_run0 0 0 0 7 (128517674419536) false = box30328_23_gram525_left := by decide +kernel

private def box30328_23_gram525_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram525_run0 0 0 0 7 (128517674419536) true).map Grid.toRows)
private def box30328_23_gram525_right : Option (Grid 12) := box30328_23_gram525_rightRows.map Grid.ofRows
private theorem box30328_23_gram525_right_eq : splitChild? row30328Orientation.signs box30328_23_gram525_run0 0 0 0 7 (128517674419536) true = box30328_23_gram525_right := by decide +kernel

private def box30328_23_gram526_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram525_left.bind (run row30328Orientation.signs 32 0x82b6b265658386538253637265b072a08650b25082305320321063b853b7b073a0726072b05265b072a0b37031708650b210b07365723172a0726072b052b271a051b3a072a0a175b073a372a072b052b271a051b3a0327031207210a1b7b0a771a5a372a172a07272a032707120))).map Grid.toRows)
private def box30328_23_gram526_run0 : Option (Grid 12) := box30328_23_gram526_run0Rows.map Grid.ofRows
private theorem box30328_23_gram526_run0_eq : (box30328_23_gram525_left.bind (run row30328Orientation.signs 32 0x82b6b265658386538253637265b072a08650b25082305320321063b853b7b073a0726072b05265b072a0b37031708650b210b07365723172a0726072b052b271a051b3a072a0a175b073a372a072b052b271a051b3a0327031207210a1b7b0a771a5a372a172a07272a032707120)) = box30328_23_gram526_run0 := by decide +kernel

private def box30328_23_gram526_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram526_run0.bind (run row30328Orientation.signs 23 0x82b6b265658386538253637265b072a08650b25082305320321063b853b7b073a0726072b05265b072a0b3703170))).map Grid.toRows)
private def box30328_23_gram526_run32 : Option (Grid 12) := box30328_23_gram526_run32Rows.map Grid.ofRows
private theorem box30328_23_gram526_run32_eq : (box30328_23_gram526_run0.bind (run row30328Orientation.signs 23 0x82b6b265658386538253637265b072a08650b25082305320321063b853b7b073a0726072b05265b072a0b3703170)) = box30328_23_gram526_run32 := by decide +kernel

private theorem box30328_23_gram526_run : box30328_23_gram525_left.bind (run row30328Orientation.signs 55 0x82b6b265658386538253637265b072a08650b25082305320321063b853b7b073a0726072b05265b072a0b37031708650b210b07365723172a0726072b052b271a051b3a072a0a175b073a372a072b052b271a051b3a0327031207210a1b7b0a771a5a372a172a07272a032707120) = box30328_23_gram526_run32 :=
  run_from_eq row30328Orientation.signs 32 23 0x82b6b265658386538253637265b072a08650b25082305320321063b853b7b073a0726072b05265b072a0b37031708650b210b07365723172a0726072b052b271a051b3a072a0a175b073a372a072b052b271a051b3a0327031207210a1b7b0a771a5a372a172a07272a032707120 box30328_23_gram526_run0_eq (box30328_23_gram526_run32_eq)

def box30328_23_gram526 : Tree 12 := .close 55 0x82b6b265658386538253637265b072a08650b25082305320321063b853b7b073a0726072b05265b072a0b37031708650b210b07365723172a0726072b052b271a051b3a072a0a175b073a372a072b052b271a051b3a0327031207210a1b7b0a771a5a372a172a07272a032707120
private theorem box30328_23_gram526_checked : box30328_23_gram526.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram525_left = true :=
  Tree.checkToFrom_close_eq box30328_23_gram526_run (by decide +kernel)

private def box30328_23_gram527_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram525_right.bind (run row30328Orientation.signs 32 0x6532321063b865838653637265b031505320321063b853b7b073317265a0b3a072a032a0865071a56572a372a172a0726072b05272a071203120b210b2a7b0a5a0738073a072327072507230))).map Grid.toRows)
private def box30328_23_gram527_run0 : Option (Grid 12) := box30328_23_gram527_run0Rows.map Grid.ofRows
private theorem box30328_23_gram527_run0_eq : (box30328_23_gram525_right.bind (run row30328Orientation.signs 32 0x6532321063b865838653637265b031505320321063b853b7b073317265a0b3a072a032a0865071a56572a372a172a0726072b05272a071203120b210b2a7b0a5a0738073a072327072507230)) = box30328_23_gram527_run0 := by decide +kernel

private def box30328_23_gram527_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram527_run0.bind (run row30328Orientation.signs 6 0x6532321063b8658386536372))).map Grid.toRows)
private def box30328_23_gram527_run32 : Option (Grid 12) := box30328_23_gram527_run32Rows.map Grid.ofRows
private theorem box30328_23_gram527_run32_eq : (box30328_23_gram527_run0.bind (run row30328Orientation.signs 6 0x6532321063b8658386536372)) = box30328_23_gram527_run32 := by decide +kernel

private theorem box30328_23_gram527_run : box30328_23_gram525_right.bind (run row30328Orientation.signs 38 0x6532321063b865838653637265b031505320321063b853b7b073317265a0b3a072a032a0865071a56572a372a172a0726072b05272a071203120b210b2a7b0a5a0738073a072327072507230) = box30328_23_gram527_run32 :=
  run_from_eq row30328Orientation.signs 32 6 0x6532321063b865838653637265b031505320321063b853b7b073317265a0b3a072a032a0865071a56572a372a172a0726072b05272a071203120b210b2a7b0a5a0738073a072327072507230 box30328_23_gram527_run0_eq (box30328_23_gram527_run32_eq)

def box30328_23_gram527 : Tree 12 := .close 38 0x6532321063b865838653637265b031505320321063b853b7b073317265a0b3a072a032a0865071a56572a372a172a0726072b05272a071203120b210b2a7b0a5a0738073a072327072507230
private theorem box30328_23_gram527_checked : box30328_23_gram527.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram525_right = true :=
  Tree.checkToFrom_close_eq box30328_23_gram527_run (by decide +kernel)

def box30328_23_gram525 : Tree 12 := .split 3 0xa0b5b0522150 0 7 (128517674419536) box30328_23_gram526 box30328_23_gram527
private theorem box30328_23_gram525_checked : box30328_23_gram525.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram524_left = true :=
  Tree.checkToFrom_split_eq box30328_23_gram525_run box30328_23_gram525_left_eq box30328_23_gram525_right_eq box30328_23_gram526_checked box30328_23_gram527_checked

private def box30328_23_gram528_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram524_right.bind (run row30328Orientation.signs 7 0x72a0a0b5b052b210b0a5b0522150))).map Grid.toRows)
private def box30328_23_gram528_run0 : Option (Grid 12) := box30328_23_gram528_run0Rows.map Grid.ofRows
private theorem box30328_23_gram528_run0_eq : (box30328_23_gram524_right.bind (run row30328Orientation.signs 7 0x72a0a0b5b052b210b0a5b0522150)) = box30328_23_gram528_run0 := by decide +kernel

private theorem box30328_23_gram528_run : box30328_23_gram524_right.bind (run row30328Orientation.signs 7 0x72a0a0b5b052b210b0a5b0522150) = box30328_23_gram528_run0 :=
  box30328_23_gram528_run0_eq

private def box30328_23_gram528_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram528_run0 0 0 0 7 (128517674419536) false).map Grid.toRows)
private def box30328_23_gram528_left : Option (Grid 12) := box30328_23_gram528_leftRows.map Grid.ofRows
private theorem box30328_23_gram528_left_eq : splitChild? row30328Orientation.signs box30328_23_gram528_run0 0 0 0 7 (128517674419536) false = box30328_23_gram528_left := by decide +kernel

private def box30328_23_gram528_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram528_run0 0 0 0 7 (128517674419536) true).map Grid.toRows)
private def box30328_23_gram528_right : Option (Grid 12) := box30328_23_gram528_rightRows.map Grid.ofRows
private theorem box30328_23_gram528_right_eq : splitChild? row30328Orientation.signs box30328_23_gram528_run0 0 0 0 7 (128517674419536) true = box30328_23_gram528_right := by decide +kernel

private def box30328_23_gram529_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram528_left.bind (run row30328Orientation.signs 32 0x86538562536263528532653263b882b66583865365a286a063b8a853a2538253a37263728650823053103210a8b753b780738753b37031705310b21053b7b07331726072b052b3a0b2a072a032a071a5b073a372a172a072b052b271b3a072a032a071a5a6726572a372a172a07272a0327071203120))).map Grid.toRows)
private def box30328_23_gram529_run0 : Option (Grid 12) := box30328_23_gram529_run0Rows.map Grid.ofRows
private theorem box30328_23_gram529_run0_eq : (box30328_23_gram528_left.bind (run row30328Orientation.signs 32 0x86538562536263528532653263b882b66583865365a286a063b8a853a2538253a37263728650823053103210a8b753b780738753b37031705310b21053b7b07331726072b052b3a0b2a072a032a071a5b073a372a172a072b052b271b3a072a032a071a5a6726572a372a172a07272a0327071203120)) = box30328_23_gram529_run0 := by decide +kernel

private def box30328_23_gram529_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram529_run0.bind (run row30328Orientation.signs 27 0x86538562536263528532653263b882b66583865365a286a063b8a853a2538253a37263728650823053103210a8b753b780738753b370))).map Grid.toRows)
private def box30328_23_gram529_run32 : Option (Grid 12) := box30328_23_gram529_run32Rows.map Grid.ofRows
private theorem box30328_23_gram529_run32_eq : (box30328_23_gram529_run0.bind (run row30328Orientation.signs 27 0x86538562536263528532653263b882b66583865365a286a063b8a853a2538253a37263728650823053103210a8b753b780738753b370)) = box30328_23_gram529_run32 := by decide +kernel

private theorem box30328_23_gram529_run : box30328_23_gram528_left.bind (run row30328Orientation.signs 59 0x86538562536263528532653263b882b66583865365a286a063b8a853a2538253a37263728650823053103210a8b753b780738753b37031705310b21053b7b07331726072b052b3a0b2a072a032a071a5b073a372a172a072b052b271b3a072a032a071a5a6726572a372a172a07272a0327071203120) = box30328_23_gram529_run32 :=
  run_from_eq row30328Orientation.signs 32 27 0x86538562536263528532653263b882b66583865365a286a063b8a853a2538253a37263728650823053103210a8b753b780738753b37031705310b21053b7b07331726072b052b3a0b2a072a032a071a5b073a372a172a072b052b271b3a072a032a071a5a6726572a372a172a07272a0327071203120 box30328_23_gram529_run0_eq (box30328_23_gram529_run32_eq)

def box30328_23_gram529 : Tree 12 := .close 59 0x86538562536263528532653263b882b66583865365a286a063b8a853a2538253a37263728650823053103210a8b753b780738753b37031705310b21053b7b07331726072b052b3a0b2a072a032a071a5b073a372a172a072b052b271b3a072a032a071a5a6726572a372a172a07272a0327071203120
private theorem box30328_23_gram529_checked : box30328_23_gram529.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram528_left = true :=
  Tree.checkToFrom_close_eq box30328_23_gram529_run (by decide +kernel)

private def box30328_23_gram530_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram528_right.bind (run row30328Orientation.signs 32 0x87628732863263707630321063b882b68653825365b086a072a063703170b250a83082305310321063b853b780b671a5b073a672a372a1723172a072b0526052b3a0b2a072a032a0865071a56572a372a172a072b0526052a8b0b2a072a032a0a1207120b2a7b0a5a07380736572a37272303120))).map Grid.toRows)
private def box30328_23_gram530_run0 : Option (Grid 12) := box30328_23_gram530_run0Rows.map Grid.ofRows
private theorem box30328_23_gram530_run0_eq : (box30328_23_gram528_right.bind (run row30328Orientation.signs 32 0x87628732863263707630321063b882b68653825365b086a072a063703170b250a83082305310321063b853b780b671a5b073a672a372a1723172a072b0526052b3a0b2a072a032a0865071a56572a372a172a072b0526052a8b0b2a072a032a0a1207120b2a7b0a5a07380736572a37272303120)) = box30328_23_gram530_run0 := by decide +kernel

private def box30328_23_gram530_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram530_run0.bind (run row30328Orientation.signs 26 0x87628732863263707630321063b882b68653825365b086a072a063703170b250a83082305310321063b853b780b671a5b073a672))).map Grid.toRows)
private def box30328_23_gram530_run32 : Option (Grid 12) := box30328_23_gram530_run32Rows.map Grid.ofRows
private theorem box30328_23_gram530_run32_eq : (box30328_23_gram530_run0.bind (run row30328Orientation.signs 26 0x87628732863263707630321063b882b68653825365b086a072a063703170b250a83082305310321063b853b780b671a5b073a672)) = box30328_23_gram530_run32 := by decide +kernel

private theorem box30328_23_gram530_run : box30328_23_gram528_right.bind (run row30328Orientation.signs 58 0x87628732863263707630321063b882b68653825365b086a072a063703170b250a83082305310321063b853b780b671a5b073a672a372a1723172a072b0526052b3a0b2a072a032a0865071a56572a372a172a072b0526052a8b0b2a072a032a0a1207120b2a7b0a5a07380736572a37272303120) = box30328_23_gram530_run32 :=
  run_from_eq row30328Orientation.signs 32 26 0x87628732863263707630321063b882b68653825365b086a072a063703170b250a83082305310321063b853b780b671a5b073a672a372a1723172a072b0526052b3a0b2a072a032a0865071a56572a372a172a072b0526052a8b0b2a072a032a0a1207120b2a7b0a5a07380736572a37272303120 box30328_23_gram530_run0_eq (box30328_23_gram530_run32_eq)

def box30328_23_gram530 : Tree 12 := .close 58 0x87628732863263707630321063b882b68653825365b086a072a063703170b250a83082305310321063b853b780b671a5b073a672a372a1723172a072b0526052b3a0b2a072a032a0865071a56572a372a172a072b0526052a8b0b2a072a032a0a1207120b2a7b0a5a07380736572a37272303120
private theorem box30328_23_gram530_checked : box30328_23_gram530.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram528_right = true :=
  Tree.checkToFrom_close_eq box30328_23_gram530_run (by decide +kernel)

def box30328_23_gram528 : Tree 12 := .split 7 0x72a0a0b5b052b210b0a5b0522150 0 7 (128517674419536) box30328_23_gram529 box30328_23_gram530
private theorem box30328_23_gram528_checked : box30328_23_gram528.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram524_right = true :=
  Tree.checkToFrom_split_eq box30328_23_gram528_run box30328_23_gram528_left_eq box30328_23_gram528_right_eq box30328_23_gram529_checked box30328_23_gram530_checked

def box30328_23_gram524 : Tree 12 := .split 4 0x71a5a1b5b2a5ba75 0 5 (128517674419536) box30328_23_gram525 box30328_23_gram528
private theorem box30328_23_gram524_checked : box30328_23_gram524.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram523_left = true :=
  Tree.checkToFrom_split_eq box30328_23_gram524_run box30328_23_gram524_left_eq box30328_23_gram524_right_eq box30328_23_gram525_checked box30328_23_gram528_checked

private def box30328_23_gram531_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram523_right.bind (run row30328Orientation.signs 4 0x65a7b3a787b5ba75))).map Grid.toRows)
private def box30328_23_gram531_run0 : Option (Grid 12) := box30328_23_gram531_run0Rows.map Grid.ofRows
private theorem box30328_23_gram531_run0_eq : (box30328_23_gram523_right.bind (run row30328Orientation.signs 4 0x65a7b3a787b5ba75)) = box30328_23_gram531_run0 := by decide +kernel

private theorem box30328_23_gram531_run : box30328_23_gram523_right.bind (run row30328Orientation.signs 4 0x65a7b3a787b5ba75) = box30328_23_gram531_run0 :=
  box30328_23_gram531_run0_eq

private def box30328_23_gram531_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram531_run0 0 0 0 5 (128517674419536) false).map Grid.toRows)
private def box30328_23_gram531_left : Option (Grid 12) := box30328_23_gram531_leftRows.map Grid.ofRows
private theorem box30328_23_gram531_left_eq : splitChild? row30328Orientation.signs box30328_23_gram531_run0 0 0 0 5 (128517674419536) false = box30328_23_gram531_left := by decide +kernel

private def box30328_23_gram531_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram531_run0 0 0 0 5 (128517674419536) true).map Grid.toRows)
private def box30328_23_gram531_right : Option (Grid 12) := box30328_23_gram531_rightRows.map Grid.ofRows
private theorem box30328_23_gram531_right_eq : splitChild? row30328Orientation.signs box30328_23_gram531_run0 0 0 0 5 (128517674419536) true = box30328_23_gram531_right := by decide +kernel

private def box30328_23_gram532_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram531_left.bind (run row30328Orientation.signs 14 0x72a0a0b5b052b2a6a67272a0a0b571a5b052a1b7b2a6712031202150))).map Grid.toRows)
private def box30328_23_gram532_run0 : Option (Grid 12) := box30328_23_gram532_run0Rows.map Grid.ofRows
private theorem box30328_23_gram532_run0_eq : (box30328_23_gram531_left.bind (run row30328Orientation.signs 14 0x72a0a0b5b052b2a6a67272a0a0b571a5b052a1b7b2a6712031202150)) = box30328_23_gram532_run0 := by decide +kernel

private theorem box30328_23_gram532_run : box30328_23_gram531_left.bind (run row30328Orientation.signs 14 0x72a0a0b5b052b2a6a67272a0a0b571a5b052a1b7b2a6712031202150) = box30328_23_gram532_run0 :=
  box30328_23_gram532_run0_eq

private def box30328_23_gram532_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram532_run0 0 0 0 7 (128517674419536) false).map Grid.toRows)
private def box30328_23_gram532_left : Option (Grid 12) := box30328_23_gram532_leftRows.map Grid.ofRows
private theorem box30328_23_gram532_left_eq : splitChild? row30328Orientation.signs box30328_23_gram532_run0 0 0 0 7 (128517674419536) false = box30328_23_gram532_left := by decide +kernel

private def box30328_23_gram532_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram532_run0 0 0 0 7 (128517674419536) true).map Grid.toRows)
private def box30328_23_gram532_right : Option (Grid 12) := box30328_23_gram532_rightRows.map Grid.ofRows
private theorem box30328_23_gram532_right_eq : splitChild? row30328Orientation.signs box30328_23_gram532_run0 0 0 0 7 (128517674419536) true = box30328_23_gram532_right := by decide +kernel

private def box30328_23_gram533_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram532_left.bind (run row30328Orientation.signs 8 0x50a770a5a075a0725071725171507120))).map Grid.toRows)
private def box30328_23_gram533_run0 : Option (Grid 12) := box30328_23_gram533_run0Rows.map Grid.ofRows
private theorem box30328_23_gram533_run0_eq : (box30328_23_gram532_left.bind (run row30328Orientation.signs 8 0x50a770a5a075a0725071725171507120)) = box30328_23_gram533_run0 := by decide +kernel

private theorem box30328_23_gram533_run : box30328_23_gram532_left.bind (run row30328Orientation.signs 8 0x50a770a5a075a0725071725171507120) = box30328_23_gram533_run0 :=
  box30328_23_gram533_run0_eq

def box30328_23_gram533 : Tree 12 := .close 8 0x50a770a5a075a0725071725171507120
private theorem box30328_23_gram533_checked : box30328_23_gram533.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram532_left = true :=
  Tree.checkToFrom_close_eq box30328_23_gram533_run (by decide +kernel)

private def box30328_23_gram534_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram532_right.bind (run row30328Orientation.signs 32 0x8265658385638653825363726532725172a053707150823071305320321063b853b731b7a2b5b3a5b1a571a5a175a372a07272a0865053207120b21053a7b0a7a07380736572a372a072607232707230))).map Grid.toRows)
private def box30328_23_gram534_run0 : Option (Grid 12) := box30328_23_gram534_run0Rows.map Grid.ofRows
private theorem box30328_23_gram534_run0_eq : (box30328_23_gram532_right.bind (run row30328Orientation.signs 32 0x8265658385638653825363726532725172a053707150823071305320321063b853b731b7a2b5b3a5b1a571a5a175a372a07272a0865053207120b21053a7b0a7a07380736572a372a072607232707230)) = box30328_23_gram534_run0 := by decide +kernel

private def box30328_23_gram534_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram534_run0.bind (run row30328Orientation.signs 8 0x82656583856386538253637265327251))).map Grid.toRows)
private def box30328_23_gram534_run32 : Option (Grid 12) := box30328_23_gram534_run32Rows.map Grid.ofRows
private theorem box30328_23_gram534_run32_eq : (box30328_23_gram534_run0.bind (run row30328Orientation.signs 8 0x82656583856386538253637265327251)) = box30328_23_gram534_run32 := by decide +kernel

private theorem box30328_23_gram534_run : box30328_23_gram532_right.bind (run row30328Orientation.signs 40 0x8265658385638653825363726532725172a053707150823071305320321063b853b731b7a2b5b3a5b1a571a5a175a372a07272a0865053207120b21053a7b0a7a07380736572a372a072607232707230) = box30328_23_gram534_run32 :=
  run_from_eq row30328Orientation.signs 32 8 0x8265658385638653825363726532725172a053707150823071305320321063b853b731b7a2b5b3a5b1a571a5a175a372a07272a0865053207120b21053a7b0a7a07380736572a372a072607232707230 box30328_23_gram534_run0_eq (box30328_23_gram534_run32_eq)

def box30328_23_gram534 : Tree 12 := .close 40 0x8265658385638653825363726532725172a053707150823071305320321063b853b731b7a2b5b3a5b1a571a5a175a372a07272a0865053207120b21053a7b0a7a07380736572a372a072607232707230
private theorem box30328_23_gram534_checked : box30328_23_gram534.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram532_right = true :=
  Tree.checkToFrom_close_eq box30328_23_gram534_run (by decide +kernel)

def box30328_23_gram532 : Tree 12 := .split 14 0x72a0a0b5b052b2a6a67272a0a0b571a5b052a1b7b2a6712031202150 0 7 (128517674419536) box30328_23_gram533 box30328_23_gram534
private theorem box30328_23_gram532_checked : box30328_23_gram532.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram531_left = true :=
  Tree.checkToFrom_split_eq box30328_23_gram532_run box30328_23_gram532_left_eq box30328_23_gram532_right_eq box30328_23_gram533_checked box30328_23_gram534_checked

private def box30328_23_gram535_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram531_right.bind (run row30328Orientation.signs 7 0x72a0a0b5b0a5b052b2a631202150))).map Grid.toRows)
private def box30328_23_gram535_run0 : Option (Grid 12) := box30328_23_gram535_run0Rows.map Grid.ofRows
private theorem box30328_23_gram535_run0_eq : (box30328_23_gram531_right.bind (run row30328Orientation.signs 7 0x72a0a0b5b0a5b052b2a631202150)) = box30328_23_gram535_run0 := by decide +kernel

private theorem box30328_23_gram535_run : box30328_23_gram531_right.bind (run row30328Orientation.signs 7 0x72a0a0b5b0a5b052b2a631202150) = box30328_23_gram535_run0 :=
  box30328_23_gram535_run0_eq

private def box30328_23_gram535_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram535_run0 0 0 0 7 (128517674419536) false).map Grid.toRows)
private def box30328_23_gram535_left : Option (Grid 12) := box30328_23_gram535_leftRows.map Grid.ofRows
private theorem box30328_23_gram535_left_eq : splitChild? row30328Orientation.signs box30328_23_gram535_run0 0 0 0 7 (128517674419536) false = box30328_23_gram535_left := by decide +kernel

private def box30328_23_gram535_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram535_run0 0 0 0 7 (128517674419536) true).map Grid.toRows)
private def box30328_23_gram535_right : Option (Grid 12) := box30328_23_gram535_rightRows.map Grid.ofRows
private theorem box30328_23_gram535_right_eq : splitChild? row30328Orientation.signs box30328_23_gram535_run0 0 0 0 7 (128517674419536) true = box30328_23_gram535_right := by decide +kernel

private def box30328_23_gram536_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram535_left.bind (run row30328Orientation.signs 32 0x82656583865382536372653282305310321063b853b782b6b3a586756572a37272a032a031705310a0b7a2b571a5b275a175a3723172b05272a03270b210b0a771a5a172a07272a07120))).map Grid.toRows)
private def box30328_23_gram536_run0 : Option (Grid 12) := box30328_23_gram536_run0Rows.map Grid.ofRows
private theorem box30328_23_gram536_run0_eq : (box30328_23_gram535_left.bind (run row30328Orientation.signs 32 0x82656583865382536372653282305310321063b853b782b6b3a586756572a37272a032a031705310a0b7a2b571a5b275a175a3723172b05272a03270b210b0a771a5a172a07272a07120)) = box30328_23_gram536_run0 := by decide +kernel

private def box30328_23_gram536_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram536_run0.bind (run row30328Orientation.signs 5 0x82656583865382536372))).map Grid.toRows)
private def box30328_23_gram536_run32 : Option (Grid 12) := box30328_23_gram536_run32Rows.map Grid.ofRows
private theorem box30328_23_gram536_run32_eq : (box30328_23_gram536_run0.bind (run row30328Orientation.signs 5 0x82656583865382536372)) = box30328_23_gram536_run32 := by decide +kernel

private theorem box30328_23_gram536_run : box30328_23_gram535_left.bind (run row30328Orientation.signs 37 0x82656583865382536372653282305310321063b853b782b6b3a586756572a37272a032a031705310a0b7a2b571a5b275a175a3723172b05272a03270b210b0a771a5a172a07272a07120) = box30328_23_gram536_run32 :=
  run_from_eq row30328Orientation.signs 32 5 0x82656583865382536372653282305310321063b853b782b6b3a586756572a37272a032a031705310a0b7a2b571a5b275a175a3723172b05272a03270b210b0a771a5a172a07272a07120 box30328_23_gram536_run0_eq (box30328_23_gram536_run32_eq)

def box30328_23_gram536 : Tree 12 := .close 37 0x82656583865382536372653282305310321063b853b782b6b3a586756572a37272a032a031705310a0b7a2b571a5b275a175a3723172b05272a03270b210b0a771a5a172a07272a07120
private theorem box30328_23_gram536_checked : box30328_23_gram536.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram535_left = true :=
  Tree.checkToFrom_close_eq box30328_23_gram536_run (by decide +kernel)

private def box30328_23_gram537_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram535_right.bind (run row30328Orientation.signs 32 0x763063b8b3a5607386536572a3726372607272a032a08650531063b831b753a7a2b5b3a5b1a571a5b275a175a372a172a072607272a086505320a1207120b21053a7b2a7b0a7a07380736572a372a072607232707230))).map Grid.toRows)
private def box30328_23_gram537_run0 : Option (Grid 12) := box30328_23_gram537_run0Rows.map Grid.ofRows
private theorem box30328_23_gram537_run0_eq : (box30328_23_gram535_right.bind (run row30328Orientation.signs 32 0x763063b8b3a5607386536572a3726372607272a032a08650531063b831b753a7a2b5b3a5b1a571a5b275a175a372a172a072607272a086505320a1207120b21053a7b2a7b0a7a07380736572a372a072607232707230)) = box30328_23_gram537_run0 := by decide +kernel

private def box30328_23_gram537_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram537_run0.bind (run row30328Orientation.signs 11 0x763063b8b3a5607386536572a3726372607272a032a0))).map Grid.toRows)
private def box30328_23_gram537_run32 : Option (Grid 12) := box30328_23_gram537_run32Rows.map Grid.ofRows
private theorem box30328_23_gram537_run32_eq : (box30328_23_gram537_run0.bind (run row30328Orientation.signs 11 0x763063b8b3a5607386536572a3726372607272a032a0)) = box30328_23_gram537_run32 := by decide +kernel

private theorem box30328_23_gram537_run : box30328_23_gram535_right.bind (run row30328Orientation.signs 43 0x763063b8b3a5607386536572a3726372607272a032a08650531063b831b753a7a2b5b3a5b1a571a5b275a175a372a172a072607272a086505320a1207120b21053a7b2a7b0a7a07380736572a372a072607232707230) = box30328_23_gram537_run32 :=
  run_from_eq row30328Orientation.signs 32 11 0x763063b8b3a5607386536572a3726372607272a032a08650531063b831b753a7a2b5b3a5b1a571a5b275a175a372a172a072607272a086505320a1207120b21053a7b2a7b0a7a07380736572a372a072607232707230 box30328_23_gram537_run0_eq (box30328_23_gram537_run32_eq)

def box30328_23_gram537 : Tree 12 := .close 43 0x763063b8b3a5607386536572a3726372607272a032a08650531063b831b753a7a2b5b3a5b1a571a5b275a175a372a172a072607272a086505320a1207120b21053a7b2a7b0a7a07380736572a372a072607232707230
private theorem box30328_23_gram537_checked : box30328_23_gram537.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram535_right = true :=
  Tree.checkToFrom_close_eq box30328_23_gram537_run (by decide +kernel)

def box30328_23_gram535 : Tree 12 := .split 7 0x72a0a0b5b0a5b052b2a631202150 0 7 (128517674419536) box30328_23_gram536 box30328_23_gram537
private theorem box30328_23_gram535_checked : box30328_23_gram535.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram531_right = true :=
  Tree.checkToFrom_split_eq box30328_23_gram535_run box30328_23_gram535_left_eq box30328_23_gram535_right_eq box30328_23_gram536_checked box30328_23_gram537_checked

def box30328_23_gram531 : Tree 12 := .split 4 0x65a7b3a787b5ba75 0 5 (128517674419536) box30328_23_gram532 box30328_23_gram535
private theorem box30328_23_gram531_checked : box30328_23_gram531.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram523_right = true :=
  Tree.checkToFrom_split_eq box30328_23_gram531_run box30328_23_gram531_left_eq box30328_23_gram531_right_eq box30328_23_gram532_checked box30328_23_gram535_checked

def box30328_23_gram523 : Tree 12 := .split 2 0x63723270 5 7 (-145926923221783) box30328_23_gram524 box30328_23_gram531
private theorem box30328_23_gram523_checked : box30328_23_gram523.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram522_left = true :=
  Tree.checkToFrom_split_eq box30328_23_gram523_run box30328_23_gram523_left_eq box30328_23_gram523_right_eq box30328_23_gram524_checked box30328_23_gram531_checked

private def box30328_23_gram538_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram522_right.bind (run row30328Orientation.signs 8 0xa07272a6a0738073a672637232707230))).map Grid.toRows)
private def box30328_23_gram538_run0 : Option (Grid 12) := box30328_23_gram538_run0Rows.map Grid.ofRows
private theorem box30328_23_gram538_run0_eq : (box30328_23_gram522_right.bind (run row30328Orientation.signs 8 0xa07272a6a0738073a672637232707230)) = box30328_23_gram538_run0 := by decide +kernel

private theorem box30328_23_gram538_run : box30328_23_gram522_right.bind (run row30328Orientation.signs 8 0xa07272a6a0738073a672637232707230) = box30328_23_gram538_run0 :=
  box30328_23_gram538_run0_eq

private def box30328_23_gram538_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram538_run0 0 0 5 7 (-145926923221783) false).map Grid.toRows)
private def box30328_23_gram538_left : Option (Grid 12) := box30328_23_gram538_leftRows.map Grid.ofRows
private theorem box30328_23_gram538_left_eq : splitChild? row30328Orientation.signs box30328_23_gram538_run0 0 0 5 7 (-145926923221783) false = box30328_23_gram538_left := by decide +kernel

private def box30328_23_gram538_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram538_run0 0 0 5 7 (-145926923221783) true).map Grid.toRows)
private def box30328_23_gram538_right : Option (Grid 12) := box30328_23_gram538_rightRows.map Grid.ofRows
private theorem box30328_23_gram538_right_eq : splitChild? row30328Orientation.signs box30328_23_gram538_run0 0 0 5 7 (-145926923221783) true = box30328_23_gram538_right := by decide +kernel

private def box30328_23_gram539_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram538_left.bind (run row30328Orientation.signs 32 0x763063b8b3878675876560738730652063b880b66073b0526052b3a0b2a06370865063b880b6a0b56572a372b05265a0b3a0b2a072a08650a0b5a372b052605272a03270b210b2a7b0a7b0a5ba756572))).map Grid.toRows)
private def box30328_23_gram539_run0 : Option (Grid 12) := box30328_23_gram539_run0Rows.map Grid.ofRows
private theorem box30328_23_gram539_run0_eq : (box30328_23_gram538_left.bind (run row30328Orientation.signs 32 0x763063b8b3878675876560738730652063b880b66073b0526052b3a0b2a06370865063b880b6a0b56572a372b05265a0b3a0b2a072a08650a0b5a372b052605272a03270b210b2a7b0a7b0a5ba756572)) = box30328_23_gram539_run0 := by decide +kernel

private def box30328_23_gram539_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram539_run0.bind (run row30328Orientation.signs 8 0x763063b8b38786758765607387306520))).map Grid.toRows)
private def box30328_23_gram539_run32 : Option (Grid 12) := box30328_23_gram539_run32Rows.map Grid.ofRows
private theorem box30328_23_gram539_run32_eq : (box30328_23_gram539_run0.bind (run row30328Orientation.signs 8 0x763063b8b38786758765607387306520)) = box30328_23_gram539_run32 := by decide +kernel

private theorem box30328_23_gram539_run : box30328_23_gram538_left.bind (run row30328Orientation.signs 40 0x763063b8b3878675876560738730652063b880b66073b0526052b3a0b2a06370865063b880b6a0b56572a372b05265a0b3a0b2a072a08650a0b5a372b052605272a03270b210b2a7b0a7b0a5ba756572) = box30328_23_gram539_run32 :=
  run_from_eq row30328Orientation.signs 32 8 0x763063b8b3878675876560738730652063b880b66073b0526052b3a0b2a06370865063b880b6a0b56572a372b05265a0b3a0b2a072a08650a0b5a372b052605272a03270b210b2a7b0a7b0a5ba756572 box30328_23_gram539_run0_eq (box30328_23_gram539_run32_eq)

def box30328_23_gram539 : Tree 12 := .close 40 0x763063b8b3878675876560738730652063b880b66073b0526052b3a0b2a06370865063b880b6a0b56572a372b05265a0b3a0b2a072a08650a0b5a372b052605272a03270b210b2a7b0a7b0a5ba756572
private theorem box30328_23_gram539_checked : box30328_23_gram539.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram538_left = true :=
  Tree.checkToFrom_close_eq box30328_23_gram539_run (by decide +kernel)

private def box30328_23_gram540_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram538_right.bind (run row30328Orientation.signs 32 0x763063b8b387867587658730652060738052823063b882b6b3a0637032708650b0a58073a372a072b052605272a065a7b3a7b2a7b2a687b5ba75a6726572a07272a0))).map Grid.toRows)
private def box30328_23_gram540_run0 : Option (Grid 12) := box30328_23_gram540_run0Rows.map Grid.ofRows
private theorem box30328_23_gram540_run0_eq : (box30328_23_gram538_right.bind (run row30328Orientation.signs 32 0x763063b8b387867587658730652060738052823063b882b6b3a0637032708650b0a58073a372a072b052605272a065a7b3a7b2a7b2a687b5ba75a6726572a07272a0)) = box30328_23_gram540_run0 := by decide +kernel

private def box30328_23_gram540_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram540_run0.bind (run row30328Orientation.signs 1 0x7630))).map Grid.toRows)
private def box30328_23_gram540_run32 : Option (Grid 12) := box30328_23_gram540_run32Rows.map Grid.ofRows
private theorem box30328_23_gram540_run32_eq : (box30328_23_gram540_run0.bind (run row30328Orientation.signs 1 0x7630)) = box30328_23_gram540_run32 := by decide +kernel

private theorem box30328_23_gram540_run : box30328_23_gram538_right.bind (run row30328Orientation.signs 33 0x763063b8b387867587658730652060738052823063b882b6b3a0637032708650b0a58073a372a072b052605272a065a7b3a7b2a7b2a687b5ba75a6726572a07272a0) = box30328_23_gram540_run32 :=
  run_from_eq row30328Orientation.signs 32 1 0x763063b8b387867587658730652060738052823063b882b6b3a0637032708650b0a58073a372a072b052605272a065a7b3a7b2a7b2a687b5ba75a6726572a07272a0 box30328_23_gram540_run0_eq (box30328_23_gram540_run32_eq)

def box30328_23_gram540 : Tree 12 := .close 33 0x763063b8b387867587658730652060738052823063b882b6b3a0637032708650b0a58073a372a072b052605272a065a7b3a7b2a7b2a687b5ba75a6726572a07272a0
private theorem box30328_23_gram540_checked : box30328_23_gram540.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram538_right = true :=
  Tree.checkToFrom_close_eq box30328_23_gram540_run (by decide +kernel)

def box30328_23_gram538 : Tree 12 := .split 8 0xa07272a6a0738073a672637232707230 5 7 (-145926923221783) box30328_23_gram539 box30328_23_gram540
private theorem box30328_23_gram538_checked : box30328_23_gram538.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram522_right = true :=
  Tree.checkToFrom_split_eq box30328_23_gram538_run box30328_23_gram538_left_eq box30328_23_gram538_right_eq box30328_23_gram539_checked box30328_23_gram540_checked

def box30328_23_gram522 : Tree 12 := .split 1 0x2150 0 7 (139903880076989) box30328_23_gram523 box30328_23_gram538
theorem box30328_23_gram522_checked : box30328_23_gram522.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram521_left = true :=
  Tree.checkToFrom_split_eq box30328_23_gram522_run box30328_23_gram522_left_eq box30328_23_gram522_right_eq box30328_23_gram523_checked box30328_23_gram538_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
