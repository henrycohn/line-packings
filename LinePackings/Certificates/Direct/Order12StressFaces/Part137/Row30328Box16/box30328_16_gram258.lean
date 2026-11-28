module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box16.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box16.Bounds

/-! # Gram checks for row 30328 on coherence interval 16

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box30328_16_gram258_run : box30328_16_gram257_left.bind (run row30328Orientation.signs 0 0x0) = box30328_16_gram257_left :=
  run_from_zero row30328Orientation.signs 0 box30328_16_gram257_left

private def box30328_16_gram258_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_16_gram257_left 0 0 5 7 (-142113432226200) false).map Grid.toRows)
private def box30328_16_gram258_left : Option (Grid 12) := box30328_16_gram258_leftRows.map Grid.ofRows
private theorem box30328_16_gram258_left_eq : splitChild? row30328Orientation.signs box30328_16_gram257_left 0 0 5 7 (-142113432226200) false = box30328_16_gram258_left := by decide +kernel

private def box30328_16_gram258_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_16_gram257_left 0 0 5 7 (-142113432226200) true).map Grid.toRows)
private def box30328_16_gram258_right : Option (Grid 12) := box30328_16_gram258_rightRows.map Grid.ofRows
private theorem box30328_16_gram258_right_eq : splitChild? row30328Orientation.signs box30328_16_gram257_left 0 0 5 7 (-142113432226200) true = box30328_16_gram258_right := by decide +kernel

private def box30328_16_gram259_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram258_left.bind (run row30328Orientation.signs 2 0xa1b5ba75))).map Grid.toRows)
private def box30328_16_gram259_run0 : Option (Grid 12) := box30328_16_gram259_run0Rows.map Grid.ofRows
private theorem box30328_16_gram259_run0_eq : (box30328_16_gram258_left.bind (run row30328Orientation.signs 2 0xa1b5ba75)) = box30328_16_gram259_run0 := by decide +kernel

private theorem box30328_16_gram259_run : box30328_16_gram258_left.bind (run row30328Orientation.signs 2 0xa1b5ba75) = box30328_16_gram259_run0 :=
  box30328_16_gram259_run0_eq

private def box30328_16_gram259_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_16_gram259_run0 0 0 0 5 (172297390731938) false).map Grid.toRows)
private def box30328_16_gram259_left : Option (Grid 12) := box30328_16_gram259_leftRows.map Grid.ofRows
private theorem box30328_16_gram259_left_eq : splitChild? row30328Orientation.signs box30328_16_gram259_run0 0 0 0 5 (172297390731938) false = box30328_16_gram259_left := by decide +kernel

private def box30328_16_gram259_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_16_gram259_run0 0 0 0 5 (172297390731938) true).map Grid.toRows)
private def box30328_16_gram259_right : Option (Grid 12) := box30328_16_gram259_rightRows.map Grid.ofRows
private theorem box30328_16_gram259_right_eq : splitChild? row30328Orientation.signs box30328_16_gram259_run0 0 0 0 5 (172297390731938) true = box30328_16_gram259_right := by decide +kernel

private def box30328_16_gram260_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram259_left.bind (run row30328Orientation.signs 32 0x85638653538263727632653232a0531063b831b782b6b1a586738273a3726372a172a07272a032a0b3703170b31063b8a2b5b1a58675a17587656572a3723172a072b271b071a05171b072a032a0b310a2b572b5b1a571a5a372a1723172a072b052b271b071a051a1b0327065207120721072b5a0b571a5b0a5a1726072b052b271a051a1b07120721072b5a0b571a5b0a5a1b2b052b2a1a0512150))).map Grid.toRows)
private def box30328_16_gram260_run0 : Option (Grid 12) := box30328_16_gram260_run0Rows.map Grid.ofRows
private theorem box30328_16_gram260_run0_eq : (box30328_16_gram259_left.bind (run row30328Orientation.signs 32 0x85638653538263727632653232a0531063b831b782b6b1a586738273a3726372a172a07272a032a0b3703170b31063b8a2b5b1a58675a17587656572a3723172a072b271b071a05171b072a032a0b310a2b572b5b1a571a5a372a1723172a072b052b271b071a051a1b0327065207120721072b5a0b571a5b0a5a1726072b052b271a051a1b07120721072b5a0b571a5b0a5a1b2b052b2a1a0512150)) = box30328_16_gram260_run0 := by decide +kernel

private def box30328_16_gram260_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram260_run0.bind (run row30328Orientation.signs 32 0x85638653538263727632653232a0531063b831b782b6b1a586738273a3726372a172a07272a032a0b3703170b31063b8a2b5b1a58675a17587656572a3723172a072b271b071a05171b072a032a0b310a2b572b5b1a571a5a372a172))).map Grid.toRows)
private def box30328_16_gram260_run32 : Option (Grid 12) := box30328_16_gram260_run32Rows.map Grid.ofRows
private theorem box30328_16_gram260_run32_eq : (box30328_16_gram260_run0.bind (run row30328Orientation.signs 32 0x85638653538263727632653232a0531063b831b782b6b1a586738273a3726372a172a07272a032a0b3703170b31063b8a2b5b1a58675a17587656572a3723172a072b271b071a05171b072a032a0b310a2b572b5b1a571a5a372a172)) = box30328_16_gram260_run32 := by decide +kernel

private def box30328_16_gram260_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram260_run32.bind (run row30328Orientation.signs 14 0x85638653538263727632653232a0531063b831b782b6b1a586738273))).map Grid.toRows)
private def box30328_16_gram260_run64 : Option (Grid 12) := box30328_16_gram260_run64Rows.map Grid.ofRows
private theorem box30328_16_gram260_run64_eq : (box30328_16_gram260_run32.bind (run row30328Orientation.signs 14 0x85638653538263727632653232a0531063b831b782b6b1a586738273)) = box30328_16_gram260_run64 := by decide +kernel

private theorem box30328_16_gram260_run : box30328_16_gram259_left.bind (run row30328Orientation.signs 78 0x85638653538263727632653232a0531063b831b782b6b1a586738273a3726372a172a07272a032a0b3703170b31063b8a2b5b1a58675a17587656572a3723172a072b271b071a05171b072a032a0b310a2b572b5b1a571a5a372a1723172a072b052b271b071a051a1b0327065207120721072b5a0b571a5b0a5a1726072b052b271a051a1b07120721072b5a0b571a5b0a5a1b2b052b2a1a0512150) = box30328_16_gram260_run64 :=
  run_from_eq row30328Orientation.signs 32 46 0x85638653538263727632653232a0531063b831b782b6b1a586738273a3726372a172a07272a032a0b3703170b31063b8a2b5b1a58675a17587656572a3723172a072b271b071a05171b072a032a0b310a2b572b5b1a571a5a372a1723172a072b052b271b071a051a1b0327065207120721072b5a0b571a5b0a5a1726072b052b271a051a1b07120721072b5a0b571a5b0a5a1b2b052b2a1a0512150 box30328_16_gram260_run0_eq (run_from_eq row30328Orientation.signs 32 14 0x85638653538263727632653232a0531063b831b782b6b1a586738273a3726372a172a07272a032a0b3703170b31063b8a2b5b1a58675a17587656572a3723172a072b271b071a05171b072a032a0b310a2b572b5b1a571a5a372a172 box30328_16_gram260_run32_eq (box30328_16_gram260_run64_eq))

def box30328_16_gram260 : Tree 12 := .close 78 0x85638653538263727632653232a0531063b831b782b6b1a586738273a3726372a172a07272a032a0b3703170b31063b8a2b5b1a58675a17587656572a3723172a072b271b071a05171b072a032a0b310a2b572b5b1a571a5a372a1723172a072b052b271b071a051a1b0327065207120721072b5a0b571a5b0a5a1726072b052b271a051a1b07120721072b5a0b571a5b0a5a1b2b052b2a1a0512150
private theorem box30328_16_gram260_checked : box30328_16_gram260.checkToFrom row30328Orientation.signs (fun _ => false) box30328_16_gram259_left = true :=
  Tree.checkToFrom_close_eq box30328_16_gram260_run (by decide +kernel)

private def box30328_16_gram261_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram259_right.bind (run row30328Orientation.signs 32 0x6583865353828532653232a06370763063b882b6a2b5865382536572a372a0726072b271a05171b072a032a08670b370b31063b8a2b58673827380738753a372a172a072b052b271b071a05171b072a0b3706370b31053103210a2b5b1a5a172a0726072b052b271b071a051a1b071b072a03170a2b5b1a5a1723172a072b052b271b071a051a1b071b072a03270a2b5b1a5a172a072b052b271b071a051a1b071b072a072b571a5a072b052b271b071a051a1b065207120721072b5a0b571a5b0a56372a1726072b052b271a0513270721071a5a1727120721072b571a5a1b2b2a12150))).map Grid.toRows)
private def box30328_16_gram261_run0 : Option (Grid 12) := box30328_16_gram261_run0Rows.map Grid.ofRows
private theorem box30328_16_gram261_run0_eq : (box30328_16_gram259_right.bind (run row30328Orientation.signs 32 0x6583865353828532653232a06370763063b882b6a2b5865382536572a372a0726072b271a05171b072a032a08670b370b31063b8a2b58673827380738753a372a172a072b052b271b071a05171b072a0b3706370b31053103210a2b5b1a5a172a0726072b052b271b071a051a1b071b072a03170a2b5b1a5a1723172a072b052b271b071a051a1b071b072a03270a2b5b1a5a172a072b052b271b071a051a1b071b072a072b571a5a072b052b271b071a051a1b065207120721072b5a0b571a5b0a56372a1726072b052b271a0513270721071a5a1727120721072b571a5a1b2b2a12150)) = box30328_16_gram261_run0 := by decide +kernel

private def box30328_16_gram261_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram261_run0.bind (run row30328Orientation.signs 32 0x6583865353828532653232a06370763063b882b6a2b5865382536572a372a0726072b271a05171b072a032a08670b370b31063b8a2b58673827380738753a372a172a072b052b271b071a05171b072a0b3706370b31053103210a2b5b1a5a172a0726072b052b271b071a051a1b071b072a03170a2b5b1a5a1723172a072b052b271b071a051a1b071b072a03270a2b5b1a5a172a072b052b271b071a051a1b071b072a0))).map Grid.toRows)
private def box30328_16_gram261_run32 : Option (Grid 12) := box30328_16_gram261_run32Rows.map Grid.ofRows
private theorem box30328_16_gram261_run32_eq : (box30328_16_gram261_run0.bind (run row30328Orientation.signs 32 0x6583865353828532653232a06370763063b882b6a2b5865382536572a372a0726072b271a05171b072a032a08670b370b31063b8a2b58673827380738753a372a172a072b052b271b071a05171b072a0b3706370b31053103210a2b5b1a5a172a0726072b052b271b071a051a1b071b072a03170a2b5b1a5a1723172a072b052b271b071a051a1b071b072a03270a2b5b1a5a172a072b052b271b071a051a1b071b072a0)) = box30328_16_gram261_run32 := by decide +kernel

private def box30328_16_gram261_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram261_run32.bind (run row30328Orientation.signs 32 0x6583865353828532653232a06370763063b882b6a2b5865382536572a372a0726072b271a05171b072a032a08670b370b31063b8a2b58673827380738753a372a172a072b052b271b071a05171b072a0b3706370b31053103210a2b5b1a5a172a0726072))).map Grid.toRows)
private def box30328_16_gram261_run64 : Option (Grid 12) := box30328_16_gram261_run64Rows.map Grid.ofRows
private theorem box30328_16_gram261_run64_eq : (box30328_16_gram261_run32.bind (run row30328Orientation.signs 32 0x6583865353828532653232a06370763063b882b6a2b5865382536572a372a0726072b271a05171b072a032a08670b370b31063b8a2b58673827380738753a372a172a072b052b271b071a05171b072a0b3706370b31053103210a2b5b1a5a172a0726072)) = box30328_16_gram261_run64 := by decide +kernel

private def box30328_16_gram261_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram261_run64.bind (run row30328Orientation.signs 18 0x6583865353828532653232a06370763063b882b6a2b5865382536572a372a0726072b271))).map Grid.toRows)
private def box30328_16_gram261_run96 : Option (Grid 12) := box30328_16_gram261_run96Rows.map Grid.ofRows
private theorem box30328_16_gram261_run96_eq : (box30328_16_gram261_run64.bind (run row30328Orientation.signs 18 0x6583865353828532653232a06370763063b882b6a2b5865382536572a372a0726072b271)) = box30328_16_gram261_run96 := by decide +kernel

private theorem box30328_16_gram261_run : box30328_16_gram259_right.bind (run row30328Orientation.signs 114 0x6583865353828532653232a06370763063b882b6a2b5865382536572a372a0726072b271a05171b072a032a08670b370b31063b8a2b58673827380738753a372a172a072b052b271b071a05171b072a0b3706370b31053103210a2b5b1a5a172a0726072b052b271b071a051a1b071b072a03170a2b5b1a5a1723172a072b052b271b071a051a1b071b072a03270a2b5b1a5a172a072b052b271b071a051a1b071b072a072b571a5a072b052b271b071a051a1b065207120721072b5a0b571a5b0a56372a1726072b052b271a0513270721071a5a1727120721072b571a5a1b2b2a12150) = box30328_16_gram261_run96 :=
  run_from_eq row30328Orientation.signs 32 82 0x6583865353828532653232a06370763063b882b6a2b5865382536572a372a0726072b271a05171b072a032a08670b370b31063b8a2b58673827380738753a372a172a072b052b271b071a05171b072a0b3706370b31053103210a2b5b1a5a172a0726072b052b271b071a051a1b071b072a03170a2b5b1a5a1723172a072b052b271b071a051a1b071b072a03270a2b5b1a5a172a072b052b271b071a051a1b071b072a072b571a5a072b052b271b071a051a1b065207120721072b5a0b571a5b0a56372a1726072b052b271a0513270721071a5a1727120721072b571a5a1b2b2a12150 box30328_16_gram261_run0_eq (run_from_eq row30328Orientation.signs 32 50 0x6583865353828532653232a06370763063b882b6a2b5865382536572a372a0726072b271a05171b072a032a08670b370b31063b8a2b58673827380738753a372a172a072b052b271b071a05171b072a0b3706370b31053103210a2b5b1a5a172a0726072b052b271b071a051a1b071b072a03170a2b5b1a5a1723172a072b052b271b071a051a1b071b072a03270a2b5b1a5a172a072b052b271b071a051a1b071b072a0 box30328_16_gram261_run32_eq (run_from_eq row30328Orientation.signs 32 18 0x6583865353828532653232a06370763063b882b6a2b5865382536572a372a0726072b271a05171b072a032a08670b370b31063b8a2b58673827380738753a372a172a072b052b271b071a05171b072a0b3706370b31053103210a2b5b1a5a172a0726072 box30328_16_gram261_run64_eq (box30328_16_gram261_run96_eq)))

def box30328_16_gram261 : Tree 12 := .close 114 0x6583865353828532653232a06370763063b882b6a2b5865382536572a372a0726072b271a05171b072a032a08670b370b31063b8a2b58673827380738753a372a172a072b052b271b071a05171b072a0b3706370b31053103210a2b5b1a5a172a0726072b052b271b071a051a1b071b072a03170a2b5b1a5a1723172a072b052b271b071a051a1b071b072a03270a2b5b1a5a172a072b052b271b071a051a1b071b072a072b571a5a072b052b271b071a051a1b065207120721072b5a0b571a5b0a56372a1726072b052b271a0513270721071a5a1727120721072b571a5a1b2b2a12150
private theorem box30328_16_gram261_checked : box30328_16_gram261.checkToFrom row30328Orientation.signs (fun _ => false) box30328_16_gram259_right = true :=
  Tree.checkToFrom_close_eq box30328_16_gram261_run (by decide +kernel)

def box30328_16_gram259 : Tree 12 := .split 2 0xa1b5ba75 0 5 (172297390731938) box30328_16_gram260 box30328_16_gram261
private theorem box30328_16_gram259_checked : box30328_16_gram259.checkToFrom row30328Orientation.signs (fun _ => false) box30328_16_gram258_left = true :=
  Tree.checkToFrom_split_eq box30328_16_gram259_run box30328_16_gram259_left_eq box30328_16_gram259_right_eq box30328_16_gram260_checked box30328_16_gram261_checked

private def box30328_16_gram262_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram258_right.bind (run row30328Orientation.signs 3 0x72a0a0b5ba75))).map Grid.toRows)
private def box30328_16_gram262_run0 : Option (Grid 12) := box30328_16_gram262_run0Rows.map Grid.ofRows
private theorem box30328_16_gram262_run0_eq : (box30328_16_gram258_right.bind (run row30328Orientation.signs 3 0x72a0a0b5ba75)) = box30328_16_gram262_run0 := by decide +kernel

private theorem box30328_16_gram262_run : box30328_16_gram258_right.bind (run row30328Orientation.signs 3 0x72a0a0b5ba75) = box30328_16_gram262_run0 :=
  box30328_16_gram262_run0_eq

private def box30328_16_gram262_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_16_gram262_run0 0 0 0 5 (172297390731938) false).map Grid.toRows)
private def box30328_16_gram262_left : Option (Grid 12) := box30328_16_gram262_leftRows.map Grid.ofRows
private theorem box30328_16_gram262_left_eq : splitChild? row30328Orientation.signs box30328_16_gram262_run0 0 0 0 5 (172297390731938) false = box30328_16_gram262_left := by decide +kernel

private def box30328_16_gram262_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_16_gram262_run0 0 0 0 5 (172297390731938) true).map Grid.toRows)
private def box30328_16_gram262_right : Option (Grid 12) := box30328_16_gram262_rightRows.map Grid.ofRows
private theorem box30328_16_gram262_right_eq : splitChild? row30328Orientation.signs box30328_16_gram262_run0 0 0 0 5 (172297390731938) true = box30328_16_gram262_right := by decide +kernel

private def box30328_16_gram263_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram262_left.bind (run row30328Orientation.signs 22 0xb0a7b075a075b052b271a051a150a1207210a0b771a5a172b052b271a0517120721072b571a5a152b2512150))).map Grid.toRows)
private def box30328_16_gram263_run0 : Option (Grid 12) := box30328_16_gram263_run0Rows.map Grid.ofRows
private theorem box30328_16_gram263_run0_eq : (box30328_16_gram262_left.bind (run row30328Orientation.signs 22 0xb0a7b075a075b052b271a051a150a1207210a0b771a5a172b052b271a0517120721072b571a5a152b2512150)) = box30328_16_gram263_run0 := by decide +kernel

private theorem box30328_16_gram263_run : box30328_16_gram262_left.bind (run row30328Orientation.signs 22 0xb0a7b075a075b052b271a051a150a1207210a0b771a5a172b052b271a0517120721072b571a5a152b2512150) = box30328_16_gram263_run0 :=
  box30328_16_gram263_run0_eq

def box30328_16_gram263 : Tree 12 := .close 22 0xb0a7b075a075b052b271a051a150a1207210a0b771a5a172b052b271a0517120721072b571a5a152b2512150
private theorem box30328_16_gram263_checked : box30328_16_gram263.checkToFrom row30328Orientation.signs (fun _ => false) box30328_16_gram262_left = true :=
  Tree.checkToFrom_close_eq box30328_16_gram263_run (by decide +kernel)

private def box30328_16_gram264_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram262_right.bind (run row30328Orientation.signs 32 0x9184987291728172873271b08730321082b680b692a686738273807397a26370327031707120721063b8b3a7a2b572b5b1a571a58675b275a1758765a6726572a372637231726072b052b271327065207120721092a672b5b1a571a5a672a1726072b2717120721072b571a5a152b2512150))).map Grid.toRows)
private def box30328_16_gram264_run0 : Option (Grid 12) := box30328_16_gram264_run0Rows.map Grid.ofRows
private theorem box30328_16_gram264_run0_eq : (box30328_16_gram262_right.bind (run row30328Orientation.signs 32 0x9184987291728172873271b08730321082b680b692a686738273807397a26370327031707120721063b8b3a7a2b572b5b1a571a58675b275a1758765a6726572a372637231726072b052b271327065207120721092a672b5b1a571a5a672a1726072b2717120721072b571a5a152b2512150)) = box30328_16_gram264_run0 := by decide +kernel

private def box30328_16_gram264_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram264_run0.bind (run row30328Orientation.signs 25 0x9184987291728172873271b08730321082b680b692a686738273807397a26370327031707120721063b8b3a7a2b572b5b1a5))).map Grid.toRows)
private def box30328_16_gram264_run32 : Option (Grid 12) := box30328_16_gram264_run32Rows.map Grid.ofRows
private theorem box30328_16_gram264_run32_eq : (box30328_16_gram264_run0.bind (run row30328Orientation.signs 25 0x9184987291728172873271b08730321082b680b692a686738273807397a26370327031707120721063b8b3a7a2b572b5b1a5)) = box30328_16_gram264_run32 := by decide +kernel

private theorem box30328_16_gram264_run : box30328_16_gram262_right.bind (run row30328Orientation.signs 57 0x9184987291728172873271b08730321082b680b692a686738273807397a26370327031707120721063b8b3a7a2b572b5b1a571a58675b275a1758765a6726572a372637231726072b052b271327065207120721092a672b5b1a571a5a672a1726072b2717120721072b571a5a152b2512150) = box30328_16_gram264_run32 :=
  run_from_eq row30328Orientation.signs 32 25 0x9184987291728172873271b08730321082b680b692a686738273807397a26370327031707120721063b8b3a7a2b572b5b1a571a58675b275a1758765a6726572a372637231726072b052b271327065207120721092a672b5b1a571a5a672a1726072b2717120721072b571a5a152b2512150 box30328_16_gram264_run0_eq (box30328_16_gram264_run32_eq)

def box30328_16_gram264 : Tree 12 := .close 57 0x9184987291728172873271b08730321082b680b692a686738273807397a26370327031707120721063b8b3a7a2b572b5b1a571a58675b275a1758765a6726572a372637231726072b052b271327065207120721092a672b5b1a571a5a672a1726072b2717120721072b571a5a152b2512150
private theorem box30328_16_gram264_checked : box30328_16_gram264.checkToFrom row30328Orientation.signs (fun _ => false) box30328_16_gram262_right = true :=
  Tree.checkToFrom_close_eq box30328_16_gram264_run (by decide +kernel)

def box30328_16_gram262 : Tree 12 := .split 3 0x72a0a0b5ba75 0 5 (172297390731938) box30328_16_gram263 box30328_16_gram264
private theorem box30328_16_gram262_checked : box30328_16_gram262.checkToFrom row30328Orientation.signs (fun _ => false) box30328_16_gram258_right = true :=
  Tree.checkToFrom_split_eq box30328_16_gram262_run box30328_16_gram262_left_eq box30328_16_gram262_right_eq box30328_16_gram263_checked box30328_16_gram264_checked

def box30328_16_gram258 : Tree 12 := .split 0 0x0 5 7 (-142113432226200) box30328_16_gram259 box30328_16_gram262
theorem box30328_16_gram258_checked : box30328_16_gram258.checkToFrom row30328Orientation.signs (fun _ => false) box30328_16_gram257_left = true :=
  Tree.checkToFrom_split_eq box30328_16_gram258_run box30328_16_gram258_left_eq box30328_16_gram258_right_eq box30328_16_gram259_checked box30328_16_gram262_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
