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
private theorem box30328_24_gram538_run : box30328_24_gram537_left.bind (run row30328Orientation.signs 0 0x0) = box30328_24_gram537_left :=
  run_from_zero row30328Orientation.signs 0 box30328_24_gram537_left

private def box30328_24_gram538_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram537_left 0 0 0 7 (140224205541154) false).map Grid.toRows)
private def box30328_24_gram538_left : Option (Grid 12) := box30328_24_gram538_leftRows.map Grid.ofRows
private theorem box30328_24_gram538_left_eq : splitChild? row30328Orientation.signs box30328_24_gram537_left 0 0 0 7 (140224205541154) false = box30328_24_gram538_left := by decide +kernel

private def box30328_24_gram538_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram537_left 0 0 0 7 (140224205541154) true).map Grid.toRows)
private def box30328_24_gram538_right : Option (Grid 12) := box30328_24_gram538_rightRows.map Grid.ofRows
private theorem box30328_24_gram538_right_eq : splitChild? row30328Orientation.signs box30328_24_gram537_left 0 0 0 7 (140224205541154) true = box30328_24_gram538_right := by decide +kernel

private def box30328_24_gram539_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram538_left.bind (run row30328Orientation.signs 2 0x63723270))).map Grid.toRows)
private def box30328_24_gram539_run0 : Option (Grid 12) := box30328_24_gram539_run0Rows.map Grid.ofRows
private theorem box30328_24_gram539_run0_eq : (box30328_24_gram538_left.bind (run row30328Orientation.signs 2 0x63723270)) = box30328_24_gram539_run0 := by decide +kernel

private theorem box30328_24_gram539_run : box30328_24_gram538_left.bind (run row30328Orientation.signs 2 0x63723270) = box30328_24_gram539_run0 :=
  box30328_24_gram539_run0_eq

private def box30328_24_gram539_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram539_run0 0 0 5 7 (-146494155052863) false).map Grid.toRows)
private def box30328_24_gram539_left : Option (Grid 12) := box30328_24_gram539_leftRows.map Grid.ofRows
private theorem box30328_24_gram539_left_eq : splitChild? row30328Orientation.signs box30328_24_gram539_run0 0 0 5 7 (-146494155052863) false = box30328_24_gram539_left := by decide +kernel

private def box30328_24_gram539_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram539_run0 0 0 5 7 (-146494155052863) true).map Grid.toRows)
private def box30328_24_gram539_right : Option (Grid 12) := box30328_24_gram539_rightRows.map Grid.ofRows
private theorem box30328_24_gram539_right_eq : splitChild? row30328Orientation.signs box30328_24_gram539_run0 0 0 5 7 (-146494155052863) true = box30328_24_gram539_right := by decide +kernel

private def box30328_24_gram540_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram539_left.bind (run row30328Orientation.signs 4 0xa1b5b2a5b0a5ba75))).map Grid.toRows)
private def box30328_24_gram540_run0 : Option (Grid 12) := box30328_24_gram540_run0Rows.map Grid.ofRows
private theorem box30328_24_gram540_run0_eq : (box30328_24_gram539_left.bind (run row30328Orientation.signs 4 0xa1b5b2a5b0a5ba75)) = box30328_24_gram540_run0 := by decide +kernel

private theorem box30328_24_gram540_run : box30328_24_gram539_left.bind (run row30328Orientation.signs 4 0xa1b5b2a5b0a5ba75) = box30328_24_gram540_run0 :=
  box30328_24_gram540_run0_eq

private def box30328_24_gram540_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram540_run0 0 0 0 5 (128860601135484) false).map Grid.toRows)
private def box30328_24_gram540_left : Option (Grid 12) := box30328_24_gram540_leftRows.map Grid.ofRows
private theorem box30328_24_gram540_left_eq : splitChild? row30328Orientation.signs box30328_24_gram540_run0 0 0 0 5 (128860601135484) false = box30328_24_gram540_left := by decide +kernel

private def box30328_24_gram540_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram540_run0 0 0 0 5 (128860601135484) true).map Grid.toRows)
private def box30328_24_gram540_right : Option (Grid 12) := box30328_24_gram540_rightRows.map Grid.ofRows
private theorem box30328_24_gram540_right_eq : splitChild? row30328Orientation.signs box30328_24_gram540_run0 0 0 0 5 (128860601135484) true = box30328_24_gram540_right := by decide +kernel

private def box30328_24_gram541_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram540_left.bind (run row30328Orientation.signs 4 0x72a0a0b5b0522150))).map Grid.toRows)
private def box30328_24_gram541_run0 : Option (Grid 12) := box30328_24_gram541_run0Rows.map Grid.ofRows
private theorem box30328_24_gram541_run0_eq : (box30328_24_gram540_left.bind (run row30328Orientation.signs 4 0x72a0a0b5b0522150)) = box30328_24_gram541_run0 := by decide +kernel

private theorem box30328_24_gram541_run : box30328_24_gram540_left.bind (run row30328Orientation.signs 4 0x72a0a0b5b0522150) = box30328_24_gram541_run0 :=
  box30328_24_gram541_run0_eq

private def box30328_24_gram541_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram541_run0 0 0 0 7 (128860601135484) false).map Grid.toRows)
private def box30328_24_gram541_left : Option (Grid 12) := box30328_24_gram541_leftRows.map Grid.ofRows
private theorem box30328_24_gram541_left_eq : splitChild? row30328Orientation.signs box30328_24_gram541_run0 0 0 0 7 (128860601135484) false = box30328_24_gram541_left := by decide +kernel

private def box30328_24_gram541_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram541_run0 0 0 0 7 (128860601135484) true).map Grid.toRows)
private def box30328_24_gram541_right : Option (Grid 12) := box30328_24_gram541_rightRows.map Grid.ofRows
private theorem box30328_24_gram541_right_eq : splitChild? row30328Orientation.signs box30328_24_gram541_run0 0 0 0 7 (128860601135484) true = box30328_24_gram541_right := by decide +kernel

private def box30328_24_gram542_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram541_left.bind (run row30328Orientation.signs 32 0x8076768386738073875387a263726072876286a072a063b88673a8538753a25382538053a372637253203210a8b753b78753b3a072a031708230531053b7b073a3723172a0726072b052b271a051b3a072a03210b1a571a5a175b073a372a1723172a072b052b271b3a072a032703120721071a5a372a172a07272a032707120))).map Grid.toRows)
private def box30328_24_gram542_run0 : Option (Grid 12) := box30328_24_gram542_run0Rows.map Grid.ofRows
private theorem box30328_24_gram542_run0_eq : (box30328_24_gram541_left.bind (run row30328Orientation.signs 32 0x8076768386738073875387a263726072876286a072a063b88673a8538753a25382538053a372637253203210a8b753b78753b3a072a031708230531053b7b073a3723172a0726072b052b271a051b3a072a03210b1a571a5a175b073a372a1723172a072b052b271b3a072a032703120721071a5a372a172a07272a032707120)) = box30328_24_gram542_run0 := by decide +kernel

private def box30328_24_gram542_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram542_run0.bind (run row30328Orientation.signs 32 0x8076768386738073875387a263726072876286a072a063b88673a8538753a25382538053a372637253203210a8b753b78753b3a072a031708230531053b7b073))).map Grid.toRows)
private def box30328_24_gram542_run32 : Option (Grid 12) := box30328_24_gram542_run32Rows.map Grid.ofRows
private theorem box30328_24_gram542_run32_eq : (box30328_24_gram542_run0.bind (run row30328Orientation.signs 32 0x8076768386738073875387a263726072876286a072a063b88673a8538753a25382538053a372637253203210a8b753b78753b3a072a031708230531053b7b073)) = box30328_24_gram542_run32 := by decide +kernel

private theorem box30328_24_gram542_run : box30328_24_gram541_left.bind (run row30328Orientation.signs 64 0x8076768386738073875387a263726072876286a072a063b88673a8538753a25382538053a372637253203210a8b753b78753b3a072a031708230531053b7b073a3723172a0726072b052b271a051b3a072a03210b1a571a5a175b073a372a1723172a072b052b271b3a072a032703120721071a5a372a172a07272a032707120) = box30328_24_gram542_run32 :=
  run_from_eq row30328Orientation.signs 32 32 0x8076768386738073875387a263726072876286a072a063b88673a8538753a25382538053a372637253203210a8b753b78753b3a072a031708230531053b7b073a3723172a0726072b052b271a051b3a072a03210b1a571a5a175b073a372a1723172a072b052b271b3a072a032703120721071a5a372a172a07272a032707120 box30328_24_gram542_run0_eq (box30328_24_gram542_run32_eq)

def box30328_24_gram542 : Tree 12 := .close 64 0x8076768386738073875387a263726072876286a072a063b88673a8538753a25382538053a372637253203210a8b753b78753b3a072a031708230531053b7b073a3723172a0726072b052b271a051b3a072a03210b1a571a5a175b073a372a1723172a072b052b271b3a072a032703120721071a5a372a172a07272a032707120
private theorem box30328_24_gram542_checked : box30328_24_gram542.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram541_left = true :=
  Tree.checkToFrom_close_eq box30328_24_gram542_run (by decide +kernel)

private def box30328_24_gram543_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram541_right.bind (run row30328Orientation.signs 32 0x7632321063b8865365b063703150531063b853b7b0733172b3a072a0865071a56572a372a172a0726072b05272a071203120b210b2a7b0a5a0738073a07232707230))).map Grid.toRows)
private def box30328_24_gram543_run0 : Option (Grid 12) := box30328_24_gram543_run0Rows.map Grid.ofRows
private theorem box30328_24_gram543_run0_eq : (box30328_24_gram541_right.bind (run row30328Orientation.signs 32 0x7632321063b8865365b063703150531063b853b7b0733172b3a072a0865071a56572a372a172a0726072b05272a071203120b210b2a7b0a5a0738073a07232707230)) = box30328_24_gram543_run0 := by decide +kernel

private def box30328_24_gram543_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram543_run0.bind (run row30328Orientation.signs 1 0x7632))).map Grid.toRows)
private def box30328_24_gram543_run32 : Option (Grid 12) := box30328_24_gram543_run32Rows.map Grid.ofRows
private theorem box30328_24_gram543_run32_eq : (box30328_24_gram543_run0.bind (run row30328Orientation.signs 1 0x7632)) = box30328_24_gram543_run32 := by decide +kernel

private theorem box30328_24_gram543_run : box30328_24_gram541_right.bind (run row30328Orientation.signs 33 0x7632321063b8865365b063703150531063b853b7b0733172b3a072a0865071a56572a372a172a0726072b05272a071203120b210b2a7b0a5a0738073a07232707230) = box30328_24_gram543_run32 :=
  run_from_eq row30328Orientation.signs 32 1 0x7632321063b8865365b063703150531063b853b7b0733172b3a072a0865071a56572a372a172a0726072b05272a071203120b210b2a7b0a5a0738073a07232707230 box30328_24_gram543_run0_eq (box30328_24_gram543_run32_eq)

def box30328_24_gram543 : Tree 12 := .close 33 0x7632321063b8865365b063703150531063b853b7b0733172b3a072a0865071a56572a372a172a0726072b05272a071203120b210b2a7b0a5a0738073a07232707230
private theorem box30328_24_gram543_checked : box30328_24_gram543.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram541_right = true :=
  Tree.checkToFrom_close_eq box30328_24_gram543_run (by decide +kernel)

def box30328_24_gram541 : Tree 12 := .split 4 0x72a0a0b5b0522150 0 7 (128860601135484) box30328_24_gram542 box30328_24_gram543
private theorem box30328_24_gram541_checked : box30328_24_gram541.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram540_left = true :=
  Tree.checkToFrom_split_eq box30328_24_gram541_run box30328_24_gram541_left_eq box30328_24_gram541_right_eq box30328_24_gram542_checked box30328_24_gram543_checked

private def box30328_24_gram544_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram540_right.bind (run row30328Orientation.signs 3 0xa0b5b0522150))).map Grid.toRows)
private def box30328_24_gram544_run0 : Option (Grid 12) := box30328_24_gram544_run0Rows.map Grid.ofRows
private theorem box30328_24_gram544_run0_eq : (box30328_24_gram540_right.bind (run row30328Orientation.signs 3 0xa0b5b0522150)) = box30328_24_gram544_run0 := by decide +kernel

private theorem box30328_24_gram544_run : box30328_24_gram540_right.bind (run row30328Orientation.signs 3 0xa0b5b0522150) = box30328_24_gram544_run0 :=
  box30328_24_gram544_run0_eq

private def box30328_24_gram544_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram544_run0 0 0 0 7 (128860601135484) false).map Grid.toRows)
private def box30328_24_gram544_left : Option (Grid 12) := box30328_24_gram544_leftRows.map Grid.ofRows
private theorem box30328_24_gram544_left_eq : splitChild? row30328Orientation.signs box30328_24_gram544_run0 0 0 0 7 (128860601135484) false = box30328_24_gram544_left := by decide +kernel

private def box30328_24_gram544_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram544_run0 0 0 0 7 (128860601135484) true).map Grid.toRows)
private def box30328_24_gram544_right : Option (Grid 12) := box30328_24_gram544_rightRows.map Grid.ofRows
private theorem box30328_24_gram544_right_eq : splitChild? row30328Orientation.signs box30328_24_gram544_run0 0 0 0 7 (128860601135484) true = box30328_24_gram544_right := by decide +kernel

private def box30328_24_gram545_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram544_left.bind (run row30328Orientation.signs 32 0x7063605263b8658386a063b88073a85387538650a8b753b780738753a6726572a3726372b3105310321053b7b0736072b052b3a0b2a031707130b073a3723172a072b3a072a032a071a5a372a172a072b052b27172a032a071a5a372a172a07272a071203120))).map Grid.toRows)
private def box30328_24_gram545_run0 : Option (Grid 12) := box30328_24_gram545_run0Rows.map Grid.ofRows
private theorem box30328_24_gram545_run0_eq : (box30328_24_gram544_left.bind (run row30328Orientation.signs 32 0x7063605263b8658386a063b88073a85387538650a8b753b780738753a6726572a3726372b3105310321053b7b0736072b052b3a0b2a031707130b073a3723172a072b3a072a032a071a5a372a172a072b052b27172a032a071a5a372a172a07272a071203120)) = box30328_24_gram545_run0 := by decide +kernel

private def box30328_24_gram545_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram545_run0.bind (run row30328Orientation.signs 19 0x7063605263b8658386a063b88073a85387538650a8b753b780738753a6726572a3726372b310))).map Grid.toRows)
private def box30328_24_gram545_run32 : Option (Grid 12) := box30328_24_gram545_run32Rows.map Grid.ofRows
private theorem box30328_24_gram545_run32_eq : (box30328_24_gram545_run0.bind (run row30328Orientation.signs 19 0x7063605263b8658386a063b88073a85387538650a8b753b780738753a6726572a3726372b310)) = box30328_24_gram545_run32 := by decide +kernel

private theorem box30328_24_gram545_run : box30328_24_gram544_left.bind (run row30328Orientation.signs 51 0x7063605263b8658386a063b88073a85387538650a8b753b780738753a6726572a3726372b3105310321053b7b0736072b052b3a0b2a031707130b073a3723172a072b3a072a032a071a5a372a172a072b052b27172a032a071a5a372a172a07272a071203120) = box30328_24_gram545_run32 :=
  run_from_eq row30328Orientation.signs 32 19 0x7063605263b8658386a063b88073a85387538650a8b753b780738753a6726572a3726372b3105310321053b7b0736072b052b3a0b2a031707130b073a3723172a072b3a072a032a071a5a372a172a072b052b27172a032a071a5a372a172a07272a071203120 box30328_24_gram545_run0_eq (box30328_24_gram545_run32_eq)

def box30328_24_gram545 : Tree 12 := .close 51 0x7063605263b8658386a063b88073a85387538650a8b753b780738753a6726572a3726372b3105310321053b7b0736072b052b3a0b2a031707130b073a3723172a072b3a072a032a071a5a372a172a072b052b27172a032a071a5a372a172a07272a071203120
private theorem box30328_24_gram545_checked : box30328_24_gram545.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram544_left = true :=
  Tree.checkToFrom_close_eq box30328_24_gram545_run (by decide +kernel)

private def box30328_24_gram546_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram544_right.bind (run row30328Orientation.signs 32 0x8762873286327632321063b882b68653825365b086a063703170b250a83082305310321063b853b780b6b0733172b0526052b3a0b2a072a032a0865071a56572a372a172a072b0526052a8b0b2a072a0a1207120b2a7b0a5a0738073a6726572a0723270725072303120))).map Grid.toRows)
private def box30328_24_gram546_run0 : Option (Grid 12) := box30328_24_gram546_run0Rows.map Grid.ofRows
private theorem box30328_24_gram546_run0_eq : (box30328_24_gram544_right.bind (run row30328Orientation.signs 32 0x8762873286327632321063b882b68653825365b086a063703170b250a83082305310321063b853b780b6b0733172b0526052b3a0b2a072a032a0865071a56572a372a172a072b0526052a8b0b2a072a0a1207120b2a7b0a5a0738073a6726572a0723270725072303120)) = box30328_24_gram546_run0 := by decide +kernel

private def box30328_24_gram546_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram546_run0.bind (run row30328Orientation.signs 21 0x8762873286327632321063b882b68653825365b086a063703170b250a83082305310321063b853b780b6))).map Grid.toRows)
private def box30328_24_gram546_run32 : Option (Grid 12) := box30328_24_gram546_run32Rows.map Grid.ofRows
private theorem box30328_24_gram546_run32_eq : (box30328_24_gram546_run0.bind (run row30328Orientation.signs 21 0x8762873286327632321063b882b68653825365b086a063703170b250a83082305310321063b853b780b6)) = box30328_24_gram546_run32 := by decide +kernel

private theorem box30328_24_gram546_run : box30328_24_gram544_right.bind (run row30328Orientation.signs 53 0x8762873286327632321063b882b68653825365b086a063703170b250a83082305310321063b853b780b6b0733172b0526052b3a0b2a072a032a0865071a56572a372a172a072b0526052a8b0b2a072a0a1207120b2a7b0a5a0738073a6726572a0723270725072303120) = box30328_24_gram546_run32 :=
  run_from_eq row30328Orientation.signs 32 21 0x8762873286327632321063b882b68653825365b086a063703170b250a83082305310321063b853b780b6b0733172b0526052b3a0b2a072a032a0865071a56572a372a172a072b0526052a8b0b2a072a0a1207120b2a7b0a5a0738073a6726572a0723270725072303120 box30328_24_gram546_run0_eq (box30328_24_gram546_run32_eq)

def box30328_24_gram546 : Tree 12 := .close 53 0x8762873286327632321063b882b68653825365b086a063703170b250a83082305310321063b853b780b6b0733172b0526052b3a0b2a072a032a0865071a56572a372a172a072b0526052a8b0b2a072a0a1207120b2a7b0a5a0738073a6726572a0723270725072303120
private theorem box30328_24_gram546_checked : box30328_24_gram546.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram544_right = true :=
  Tree.checkToFrom_close_eq box30328_24_gram546_run (by decide +kernel)

def box30328_24_gram544 : Tree 12 := .split 3 0xa0b5b0522150 0 7 (128860601135484) box30328_24_gram545 box30328_24_gram546
private theorem box30328_24_gram544_checked : box30328_24_gram544.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram540_right = true :=
  Tree.checkToFrom_split_eq box30328_24_gram544_run box30328_24_gram544_left_eq box30328_24_gram544_right_eq box30328_24_gram545_checked box30328_24_gram546_checked

def box30328_24_gram540 : Tree 12 := .split 4 0xa1b5b2a5b0a5ba75 0 5 (128860601135484) box30328_24_gram541 box30328_24_gram544
private theorem box30328_24_gram540_checked : box30328_24_gram540.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram539_left = true :=
  Tree.checkToFrom_split_eq box30328_24_gram540_run box30328_24_gram540_left_eq box30328_24_gram540_right_eq box30328_24_gram541_checked box30328_24_gram544_checked

private def box30328_24_gram547_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram539_right.bind (run row30328Orientation.signs 4 0x65a7b3a787b5ba75))).map Grid.toRows)
private def box30328_24_gram547_run0 : Option (Grid 12) := box30328_24_gram547_run0Rows.map Grid.ofRows
private theorem box30328_24_gram547_run0_eq : (box30328_24_gram539_right.bind (run row30328Orientation.signs 4 0x65a7b3a787b5ba75)) = box30328_24_gram547_run0 := by decide +kernel

private theorem box30328_24_gram547_run : box30328_24_gram539_right.bind (run row30328Orientation.signs 4 0x65a7b3a787b5ba75) = box30328_24_gram547_run0 :=
  box30328_24_gram547_run0_eq

private def box30328_24_gram547_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram547_run0 0 0 0 5 (128860601135484) false).map Grid.toRows)
private def box30328_24_gram547_left : Option (Grid 12) := box30328_24_gram547_leftRows.map Grid.ofRows
private theorem box30328_24_gram547_left_eq : splitChild? row30328Orientation.signs box30328_24_gram547_run0 0 0 0 5 (128860601135484) false = box30328_24_gram547_left := by decide +kernel

private def box30328_24_gram547_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram547_run0 0 0 0 5 (128860601135484) true).map Grid.toRows)
private def box30328_24_gram547_right : Option (Grid 12) := box30328_24_gram547_rightRows.map Grid.ofRows
private theorem box30328_24_gram547_right_eq : splitChild? row30328Orientation.signs box30328_24_gram547_run0 0 0 0 5 (128860601135484) true = box30328_24_gram547_right := by decide +kernel

private def box30328_24_gram548_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram547_left.bind (run row30328Orientation.signs 13 0x72a0a0b571a5b052a1b7b2a6a67272a071203120a0b5b0522150))).map Grid.toRows)
private def box30328_24_gram548_run0 : Option (Grid 12) := box30328_24_gram548_run0Rows.map Grid.ofRows
private theorem box30328_24_gram548_run0_eq : (box30328_24_gram547_left.bind (run row30328Orientation.signs 13 0x72a0a0b571a5b052a1b7b2a6a67272a071203120a0b5b0522150)) = box30328_24_gram548_run0 := by decide +kernel

private theorem box30328_24_gram548_run : box30328_24_gram547_left.bind (run row30328Orientation.signs 13 0x72a0a0b571a5b052a1b7b2a6a67272a071203120a0b5b0522150) = box30328_24_gram548_run0 :=
  box30328_24_gram548_run0_eq

private def box30328_24_gram548_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram548_run0 0 0 0 7 (128860601135484) false).map Grid.toRows)
private def box30328_24_gram548_left : Option (Grid 12) := box30328_24_gram548_leftRows.map Grid.ofRows
private theorem box30328_24_gram548_left_eq : splitChild? row30328Orientation.signs box30328_24_gram548_run0 0 0 0 7 (128860601135484) false = box30328_24_gram548_left := by decide +kernel

private def box30328_24_gram548_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram548_run0 0 0 0 7 (128860601135484) true).map Grid.toRows)
private def box30328_24_gram548_right : Option (Grid 12) := box30328_24_gram548_rightRows.map Grid.ofRows
private theorem box30328_24_gram548_right_eq : splitChild? row30328Orientation.signs box30328_24_gram548_run0 0 0 0 7 (128860601135484) true = box30328_24_gram548_right := by decide +kernel

private def box30328_24_gram549_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram548_left.bind (run row30328Orientation.signs 12 0x7150751050a771a570a5a175a075a0727251715071207210))).map Grid.toRows)
private def box30328_24_gram549_run0 : Option (Grid 12) := box30328_24_gram549_run0Rows.map Grid.ofRows
private theorem box30328_24_gram549_run0_eq : (box30328_24_gram548_left.bind (run row30328Orientation.signs 12 0x7150751050a771a570a5a175a075a0727251715071207210)) = box30328_24_gram549_run0 := by decide +kernel

private theorem box30328_24_gram549_run : box30328_24_gram548_left.bind (run row30328Orientation.signs 12 0x7150751050a771a570a5a175a075a0727251715071207210) = box30328_24_gram549_run0 :=
  box30328_24_gram549_run0_eq

def box30328_24_gram549 : Tree 12 := .close 12 0x7150751050a771a570a5a175a075a0727251715071207210
private theorem box30328_24_gram549_checked : box30328_24_gram549.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram548_left = true :=
  Tree.checkToFrom_close_eq box30328_24_gram549_run (by decide +kernel)

private def box30328_24_gram550_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram548_right.bind (run row30328Orientation.signs 32 0x321032a77286827687656583875386538253a3726372653272a0315082305320321063b853b731b782b6a2b5b3a5b1a571a5a175a372a07272a086505320a1207120b21053a7b0a7a07380736572a372a072607232707230))).map Grid.toRows)
private def box30328_24_gram550_run0 : Option (Grid 12) := box30328_24_gram550_run0Rows.map Grid.ofRows
private theorem box30328_24_gram550_run0_eq : (box30328_24_gram548_right.bind (run row30328Orientation.signs 32 0x321032a77286827687656583875386538253a3726372653272a0315082305320321063b853b731b782b6a2b5b3a5b1a571a5a175a372a07272a086505320a1207120b21053a7b0a7a07380736572a372a072607232707230)) = box30328_24_gram550_run0 := by decide +kernel

private def box30328_24_gram550_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram550_run0.bind (run row30328Orientation.signs 12 0x321032a77286827687656583875386538253a37263726532))).map Grid.toRows)
private def box30328_24_gram550_run32 : Option (Grid 12) := box30328_24_gram550_run32Rows.map Grid.ofRows
private theorem box30328_24_gram550_run32_eq : (box30328_24_gram550_run0.bind (run row30328Orientation.signs 12 0x321032a77286827687656583875386538253a37263726532)) = box30328_24_gram550_run32 := by decide +kernel

private theorem box30328_24_gram550_run : box30328_24_gram548_right.bind (run row30328Orientation.signs 44 0x321032a77286827687656583875386538253a3726372653272a0315082305320321063b853b731b782b6a2b5b3a5b1a571a5a175a372a07272a086505320a1207120b21053a7b0a7a07380736572a372a072607232707230) = box30328_24_gram550_run32 :=
  run_from_eq row30328Orientation.signs 32 12 0x321032a77286827687656583875386538253a3726372653272a0315082305320321063b853b731b782b6a2b5b3a5b1a571a5a175a372a07272a086505320a1207120b21053a7b0a7a07380736572a372a072607232707230 box30328_24_gram550_run0_eq (box30328_24_gram550_run32_eq)

def box30328_24_gram550 : Tree 12 := .close 44 0x321032a77286827687656583875386538253a3726372653272a0315082305320321063b853b731b782b6a2b5b3a5b1a571a5a175a372a07272a086505320a1207120b21053a7b0a7a07380736572a372a072607232707230
private theorem box30328_24_gram550_checked : box30328_24_gram550.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram548_right = true :=
  Tree.checkToFrom_close_eq box30328_24_gram550_run (by decide +kernel)

def box30328_24_gram548 : Tree 12 := .split 13 0x72a0a0b571a5b052a1b7b2a6a67272a071203120a0b5b0522150 0 7 (128860601135484) box30328_24_gram549 box30328_24_gram550
private theorem box30328_24_gram548_checked : box30328_24_gram548.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram547_left = true :=
  Tree.checkToFrom_split_eq box30328_24_gram548_run box30328_24_gram548_left_eq box30328_24_gram548_right_eq box30328_24_gram549_checked box30328_24_gram550_checked

private def box30328_24_gram551_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram547_right.bind (run row30328Orientation.signs 9 0x72a0a0b571a5b0a5b052a1b7b2a671202150))).map Grid.toRows)
private def box30328_24_gram551_run0 : Option (Grid 12) := box30328_24_gram551_run0Rows.map Grid.ofRows
private theorem box30328_24_gram551_run0_eq : (box30328_24_gram547_right.bind (run row30328Orientation.signs 9 0x72a0a0b571a5b0a5b052a1b7b2a671202150)) = box30328_24_gram551_run0 := by decide +kernel

private theorem box30328_24_gram551_run : box30328_24_gram547_right.bind (run row30328Orientation.signs 9 0x72a0a0b571a5b0a5b052a1b7b2a671202150) = box30328_24_gram551_run0 :=
  box30328_24_gram551_run0_eq

private def box30328_24_gram551_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram551_run0 0 0 0 7 (128860601135484) false).map Grid.toRows)
private def box30328_24_gram551_left : Option (Grid 12) := box30328_24_gram551_leftRows.map Grid.ofRows
private theorem box30328_24_gram551_left_eq : splitChild? row30328Orientation.signs box30328_24_gram551_run0 0 0 0 7 (128860601135484) false = box30328_24_gram551_left := by decide +kernel

private def box30328_24_gram551_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram551_run0 0 0 0 7 (128860601135484) true).map Grid.toRows)
private def box30328_24_gram551_right : Option (Grid 12) := box30328_24_gram551_rightRows.map Grid.ofRows
private theorem box30328_24_gram551_right_eq : splitChild? row30328Orientation.signs box30328_24_gram551_run0 0 0 0 7 (128860601135484) true = box30328_24_gram551_right := by decide +kernel

private def box30328_24_gram552_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram551_left.bind (run row30328Orientation.signs 32 0x327676b572b56385b265658386536372653272a05310321063b853b7a2b5b3a58675b2756572a372a07272a0317053103210a2b571a5b275a1753172a07272a032703120b210b0a771a5a172a07272a07120))).map Grid.toRows)
private def box30328_24_gram552_run0 : Option (Grid 12) := box30328_24_gram552_run0Rows.map Grid.ofRows
private theorem box30328_24_gram552_run0_eq : (box30328_24_gram551_left.bind (run row30328Orientation.signs 32 0x327676b572b56385b265658386536372653272a05310321063b853b7a2b5b3a58675b2756572a372a07272a0317053103210a2b571a5b275a1753172a07272a032703120b210b0a771a5a172a07272a07120)) = box30328_24_gram552_run0 := by decide +kernel

private def box30328_24_gram552_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram552_run0.bind (run row30328Orientation.signs 9 0x327676b572b56385b2656583865363726532))).map Grid.toRows)
private def box30328_24_gram552_run32 : Option (Grid 12) := box30328_24_gram552_run32Rows.map Grid.ofRows
private theorem box30328_24_gram552_run32_eq : (box30328_24_gram552_run0.bind (run row30328Orientation.signs 9 0x327676b572b56385b2656583865363726532)) = box30328_24_gram552_run32 := by decide +kernel

private theorem box30328_24_gram552_run : box30328_24_gram551_left.bind (run row30328Orientation.signs 41 0x327676b572b56385b265658386536372653272a05310321063b853b7a2b5b3a58675b2756572a372a07272a0317053103210a2b571a5b275a1753172a07272a032703120b210b0a771a5a172a07272a07120) = box30328_24_gram552_run32 :=
  run_from_eq row30328Orientation.signs 32 9 0x327676b572b56385b265658386536372653272a05310321063b853b7a2b5b3a58675b2756572a372a07272a0317053103210a2b571a5b275a1753172a07272a032703120b210b0a771a5a172a07272a07120 box30328_24_gram552_run0_eq (box30328_24_gram552_run32_eq)

def box30328_24_gram552 : Tree 12 := .close 41 0x327676b572b56385b265658386536372653272a05310321063b853b7a2b5b3a58675b2756572a372a07272a0317053103210a2b571a5b275a1753172a07272a032703120b210b0a771a5a172a07272a07120
private theorem box30328_24_gram552_checked : box30328_24_gram552.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram551_left = true :=
  Tree.checkToFrom_close_eq box30328_24_gram552_run (by decide +kernel)

private def box30328_24_gram553_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram551_right.bind (run row30328Orientation.signs 32 0x8563865363727632653272a05310321063b853b7a2b5b3a5b275a3723172a07272a032a08650531031b7a2b5b3a5b1a571a5b275a1756572a372a172a072607272a05320a12071203120b21053a7b0a7a0738073a372a07232707230))).map Grid.toRows)
private def box30328_24_gram553_run0 : Option (Grid 12) := box30328_24_gram553_run0Rows.map Grid.ofRows
private theorem box30328_24_gram553_run0_eq : (box30328_24_gram551_right.bind (run row30328Orientation.signs 32 0x8563865363727632653272a05310321063b853b7a2b5b3a5b275a3723172a07272a032a08650531031b7a2b5b3a5b1a571a5b275a1756572a372a172a072607272a05320a12071203120b21053a7b0a7a0738073a372a07232707230)) = box30328_24_gram553_run0 := by decide +kernel

private def box30328_24_gram553_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram553_run0.bind (run row30328Orientation.signs 14 0x8563865363727632653272a05310321063b853b7a2b5b3a5b275a372))).map Grid.toRows)
private def box30328_24_gram553_run32 : Option (Grid 12) := box30328_24_gram553_run32Rows.map Grid.ofRows
private theorem box30328_24_gram553_run32_eq : (box30328_24_gram553_run0.bind (run row30328Orientation.signs 14 0x8563865363727632653272a05310321063b853b7a2b5b3a5b275a372)) = box30328_24_gram553_run32 := by decide +kernel

private theorem box30328_24_gram553_run : box30328_24_gram551_right.bind (run row30328Orientation.signs 46 0x8563865363727632653272a05310321063b853b7a2b5b3a5b275a3723172a07272a032a08650531031b7a2b5b3a5b1a571a5b275a1756572a372a172a072607272a05320a12071203120b21053a7b0a7a0738073a372a07232707230) = box30328_24_gram553_run32 :=
  run_from_eq row30328Orientation.signs 32 14 0x8563865363727632653272a05310321063b853b7a2b5b3a5b275a3723172a07272a032a08650531031b7a2b5b3a5b1a571a5b275a1756572a372a172a072607272a05320a12071203120b21053a7b0a7a0738073a372a07232707230 box30328_24_gram553_run0_eq (box30328_24_gram553_run32_eq)

def box30328_24_gram553 : Tree 12 := .close 46 0x8563865363727632653272a05310321063b853b7a2b5b3a5b275a3723172a07272a032a08650531031b7a2b5b3a5b1a571a5b275a1756572a372a172a072607272a05320a12071203120b21053a7b0a7a0738073a372a07232707230
private theorem box30328_24_gram553_checked : box30328_24_gram553.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram551_right = true :=
  Tree.checkToFrom_close_eq box30328_24_gram553_run (by decide +kernel)

def box30328_24_gram551 : Tree 12 := .split 9 0x72a0a0b571a5b0a5b052a1b7b2a671202150 0 7 (128860601135484) box30328_24_gram552 box30328_24_gram553
private theorem box30328_24_gram551_checked : box30328_24_gram551.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram547_right = true :=
  Tree.checkToFrom_split_eq box30328_24_gram551_run box30328_24_gram551_left_eq box30328_24_gram551_right_eq box30328_24_gram552_checked box30328_24_gram553_checked

def box30328_24_gram547 : Tree 12 := .split 4 0x65a7b3a787b5ba75 0 5 (128860601135484) box30328_24_gram548 box30328_24_gram551
private theorem box30328_24_gram547_checked : box30328_24_gram547.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram539_right = true :=
  Tree.checkToFrom_split_eq box30328_24_gram547_run box30328_24_gram547_left_eq box30328_24_gram547_right_eq box30328_24_gram548_checked box30328_24_gram551_checked

def box30328_24_gram539 : Tree 12 := .split 2 0x63723270 5 7 (-146494155052863) box30328_24_gram540 box30328_24_gram547
private theorem box30328_24_gram539_checked : box30328_24_gram539.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram538_left = true :=
  Tree.checkToFrom_split_eq box30328_24_gram539_run box30328_24_gram539_left_eq box30328_24_gram539_right_eq box30328_24_gram540_checked box30328_24_gram547_checked

private def box30328_24_gram554_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram538_right.bind (run row30328Orientation.signs 8 0x6372a07272a6a0738073a67232707230))).map Grid.toRows)
private def box30328_24_gram554_run0 : Option (Grid 12) := box30328_24_gram554_run0Rows.map Grid.ofRows
private theorem box30328_24_gram554_run0_eq : (box30328_24_gram538_right.bind (run row30328Orientation.signs 8 0x6372a07272a6a0738073a67232707230)) = box30328_24_gram554_run0 := by decide +kernel

private theorem box30328_24_gram554_run : box30328_24_gram538_right.bind (run row30328Orientation.signs 8 0x6372a07272a6a0738073a67232707230) = box30328_24_gram554_run0 :=
  box30328_24_gram554_run0_eq

private def box30328_24_gram554_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram554_run0 0 0 5 7 (-146494155052863) false).map Grid.toRows)
private def box30328_24_gram554_left : Option (Grid 12) := box30328_24_gram554_leftRows.map Grid.ofRows
private theorem box30328_24_gram554_left_eq : splitChild? row30328Orientation.signs box30328_24_gram554_run0 0 0 5 7 (-146494155052863) false = box30328_24_gram554_left := by decide +kernel

private def box30328_24_gram554_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram554_run0 0 0 5 7 (-146494155052863) true).map Grid.toRows)
private def box30328_24_gram554_right : Option (Grid 12) := box30328_24_gram554_rightRows.map Grid.ofRows
private theorem box30328_24_gram554_right_eq : splitChild? row30328Orientation.signs box30328_24_gram554_run0 0 0 5 7 (-146494155052863) true = box30328_24_gram554_right := by decide +kernel

private def box30328_24_gram555_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram554_left.bind (run row30328Orientation.signs 32 0x763063b8b3878675607387b08730652063b880b66073b0526052b3a0b2a0865063b880b6a0b56572b05265a0b3a0b2a072a08650a0b5a372b052605272a0b2a7b2a5b0a5ba756572a07272a03270))).map Grid.toRows)
private def box30328_24_gram555_run0 : Option (Grid 12) := box30328_24_gram555_run0Rows.map Grid.ofRows
private theorem box30328_24_gram555_run0_eq : (box30328_24_gram554_left.bind (run row30328Orientation.signs 32 0x763063b8b3878675607387b08730652063b880b66073b0526052b3a0b2a0865063b880b6a0b56572b05265a0b3a0b2a072a08650a0b5a372b052605272a0b2a7b2a5b0a5ba756572a07272a03270)) = box30328_24_gram555_run0 := by decide +kernel

private def box30328_24_gram555_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram555_run0.bind (run row30328Orientation.signs 7 0x763063b8b3878675607387b08730))).map Grid.toRows)
private def box30328_24_gram555_run32 : Option (Grid 12) := box30328_24_gram555_run32Rows.map Grid.ofRows
private theorem box30328_24_gram555_run32_eq : (box30328_24_gram555_run0.bind (run row30328Orientation.signs 7 0x763063b8b3878675607387b08730)) = box30328_24_gram555_run32 := by decide +kernel

private theorem box30328_24_gram555_run : box30328_24_gram554_left.bind (run row30328Orientation.signs 39 0x763063b8b3878675607387b08730652063b880b66073b0526052b3a0b2a0865063b880b6a0b56572b05265a0b3a0b2a072a08650a0b5a372b052605272a0b2a7b2a5b0a5ba756572a07272a03270) = box30328_24_gram555_run32 :=
  run_from_eq row30328Orientation.signs 32 7 0x763063b8b3878675607387b08730652063b880b66073b0526052b3a0b2a0865063b880b6a0b56572b05265a0b3a0b2a072a08650a0b5a372b052605272a0b2a7b2a5b0a5ba756572a07272a03270 box30328_24_gram555_run0_eq (box30328_24_gram555_run32_eq)

def box30328_24_gram555 : Tree 12 := .close 39 0x763063b8b3878675607387b08730652063b880b66073b0526052b3a0b2a0865063b880b6a0b56572b05265a0b3a0b2a072a08650a0b5a372b052605272a0b2a7b2a5b0a5ba756572a07272a03270
private theorem box30328_24_gram555_checked : box30328_24_gram555.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram554_left = true :=
  Tree.checkToFrom_close_eq box30328_24_gram555_run (by decide +kernel)

private def box30328_24_gram556_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram554_right.bind (run row30328Orientation.signs 29 0x763063b8b38786758765873065206073805263b882b6b3a086508230a0b5b0a58073a372b052605272a065a7b3a7b2a7b2a687b5ba75a6726572))).map Grid.toRows)
private def box30328_24_gram556_run0 : Option (Grid 12) := box30328_24_gram556_run0Rows.map Grid.ofRows
private theorem box30328_24_gram556_run0_eq : (box30328_24_gram554_right.bind (run row30328Orientation.signs 29 0x763063b8b38786758765873065206073805263b882b6b3a086508230a0b5b0a58073a372b052605272a065a7b3a7b2a7b2a687b5ba75a6726572)) = box30328_24_gram556_run0 := by decide +kernel

private theorem box30328_24_gram556_run : box30328_24_gram554_right.bind (run row30328Orientation.signs 29 0x763063b8b38786758765873065206073805263b882b6b3a086508230a0b5b0a58073a372b052605272a065a7b3a7b2a7b2a687b5ba75a6726572) = box30328_24_gram556_run0 :=
  box30328_24_gram556_run0_eq

def box30328_24_gram556 : Tree 12 := .close 29 0x763063b8b38786758765873065206073805263b882b6b3a086508230a0b5b0a58073a372b052605272a065a7b3a7b2a7b2a687b5ba75a6726572
private theorem box30328_24_gram556_checked : box30328_24_gram556.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram554_right = true :=
  Tree.checkToFrom_close_eq box30328_24_gram556_run (by decide +kernel)

def box30328_24_gram554 : Tree 12 := .split 8 0x6372a07272a6a0738073a67232707230 5 7 (-146494155052863) box30328_24_gram555 box30328_24_gram556
private theorem box30328_24_gram554_checked : box30328_24_gram554.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram538_right = true :=
  Tree.checkToFrom_split_eq box30328_24_gram554_run box30328_24_gram554_left_eq box30328_24_gram554_right_eq box30328_24_gram555_checked box30328_24_gram556_checked

def box30328_24_gram538 : Tree 12 := .split 0 0x0 0 7 (140224205541154) box30328_24_gram539 box30328_24_gram554
theorem box30328_24_gram538_checked : box30328_24_gram538.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram537_left = true :=
  Tree.checkToFrom_split_eq box30328_24_gram538_run box30328_24_gram538_left_eq box30328_24_gram538_right_eq box30328_24_gram539_checked box30328_24_gram554_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
