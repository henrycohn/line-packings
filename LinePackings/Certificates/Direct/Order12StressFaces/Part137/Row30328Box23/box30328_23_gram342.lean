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
private def box30328_23_gram342_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram341_left.bind (run row30328Orientation.signs 5 0xa05172b5a152b2512150))).map Grid.toRows)
private def box30328_23_gram342_run0 : Option (Grid 12) := box30328_23_gram342_run0Rows.map Grid.ofRows
private theorem box30328_23_gram342_run0_eq : (box30328_23_gram341_left.bind (run row30328Orientation.signs 5 0xa05172b5a152b2512150)) = box30328_23_gram342_run0 := by decide +kernel

private theorem box30328_23_gram342_run : box30328_23_gram341_left.bind (run row30328Orientation.signs 5 0xa05172b5a152b2512150) = box30328_23_gram342_run0 :=
  box30328_23_gram342_run0_eq

private def box30328_23_gram342_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram342_run0 0 0 0 7 (48814234817367) false).map Grid.toRows)
private def box30328_23_gram342_left : Option (Grid 12) := box30328_23_gram342_leftRows.map Grid.ofRows
private theorem box30328_23_gram342_left_eq : splitChild? row30328Orientation.signs box30328_23_gram342_run0 0 0 0 7 (48814234817367) false = box30328_23_gram342_left := by decide +kernel

private def box30328_23_gram342_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram342_run0 0 0 0 7 (48814234817367) true).map Grid.toRows)
private def box30328_23_gram342_right : Option (Grid 12) := box30328_23_gram342_rightRows.map Grid.ofRows
private theorem box30328_23_gram342_right_eq : splitChild? row30328Orientation.signs box30328_23_gram342_run0 0 0 0 7 (48814234817367) true = box30328_23_gram342_right := by decide +kernel

private def box30328_23_gram343_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram342_left.bind (run row30328Orientation.signs 2 0x72a07120))).map Grid.toRows)
private def box30328_23_gram343_run0 : Option (Grid 12) := box30328_23_gram343_run0Rows.map Grid.ofRows
private theorem box30328_23_gram343_run0_eq : (box30328_23_gram342_left.bind (run row30328Orientation.signs 2 0x72a07120)) = box30328_23_gram343_run0 := by decide +kernel

private theorem box30328_23_gram343_run : box30328_23_gram342_left.bind (run row30328Orientation.signs 2 0x72a07120) = box30328_23_gram343_run0 :=
  box30328_23_gram343_run0_eq

private def box30328_23_gram343_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram343_run0 0 0 5 7 (-145926923221783) false).map Grid.toRows)
private def box30328_23_gram343_left : Option (Grid 12) := box30328_23_gram343_leftRows.map Grid.ofRows
private theorem box30328_23_gram343_left_eq : splitChild? row30328Orientation.signs box30328_23_gram343_run0 0 0 5 7 (-145926923221783) false = box30328_23_gram343_left := by decide +kernel

private def box30328_23_gram343_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram343_run0 0 0 5 7 (-145926923221783) true).map Grid.toRows)
private def box30328_23_gram343_right : Option (Grid 12) := box30328_23_gram343_rightRows.map Grid.ofRows
private theorem box30328_23_gram343_right_eq : splitChild? row30328Orientation.signs box30328_23_gram343_run0 0 0 5 7 (-145926923221783) true = box30328_23_gram343_right := by decide +kernel

private def box30328_23_gram344_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram343_left.bind (run row30328Orientation.signs 15 0xb075b052b271b0712170715071a5b0a5a1727120721072b5b2a571a5ba75))).map Grid.toRows)
private def box30328_23_gram344_run0 : Option (Grid 12) := box30328_23_gram344_run0Rows.map Grid.ofRows
private theorem box30328_23_gram344_run0_eq : (box30328_23_gram343_left.bind (run row30328Orientation.signs 15 0xb075b052b271b0712170715071a5b0a5a1727120721072b5b2a571a5ba75)) = box30328_23_gram344_run0 := by decide +kernel

private theorem box30328_23_gram344_run : box30328_23_gram343_left.bind (run row30328Orientation.signs 15 0xb075b052b271b0712170715071a5b0a5a1727120721072b5b2a571a5ba75) = box30328_23_gram344_run0 :=
  box30328_23_gram344_run0_eq

def box30328_23_gram344 : Tree 12 := .close 15 0xb075b052b271b0712170715071a5b0a5a1727120721072b5b2a571a5ba75
private theorem box30328_23_gram344_checked : box30328_23_gram344.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram343_left = true :=
  Tree.checkToFrom_close_eq box30328_23_gram344_run (by decide +kernel)

private def box30328_23_gram345_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram343_right.bind (run row30328Orientation.signs 11 0xb0a7b075b052b271a05171207210a1b772b571a5ba75))).map Grid.toRows)
private def box30328_23_gram345_run0 : Option (Grid 12) := box30328_23_gram345_run0Rows.map Grid.ofRows
private theorem box30328_23_gram345_run0_eq : (box30328_23_gram343_right.bind (run row30328Orientation.signs 11 0xb0a7b075b052b271a05171207210a1b772b571a5ba75)) = box30328_23_gram345_run0 := by decide +kernel

private theorem box30328_23_gram345_run : box30328_23_gram343_right.bind (run row30328Orientation.signs 11 0xb0a7b075b052b271a05171207210a1b772b571a5ba75) = box30328_23_gram345_run0 :=
  box30328_23_gram345_run0_eq

def box30328_23_gram345 : Tree 12 := .close 11 0xb0a7b075b052b271a05171207210a1b772b571a5ba75
private theorem box30328_23_gram345_checked : box30328_23_gram345.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram343_right = true :=
  Tree.checkToFrom_close_eq box30328_23_gram345_run (by decide +kernel)

def box30328_23_gram343 : Tree 12 := .split 2 0x72a07120 5 7 (-145926923221783) box30328_23_gram344 box30328_23_gram345
private theorem box30328_23_gram343_checked : box30328_23_gram343.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram342_left = true :=
  Tree.checkToFrom_split_eq box30328_23_gram343_run box30328_23_gram343_left_eq box30328_23_gram343_right_eq box30328_23_gram344_checked box30328_23_gram345_checked

private theorem box30328_23_gram346_run : box30328_23_gram342_right.bind (run row30328Orientation.signs 0 0x0) = box30328_23_gram342_right :=
  run_from_zero row30328Orientation.signs 0 box30328_23_gram342_right

private def box30328_23_gram346_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram342_right 0 0 5 7 (-145926923221783) false).map Grid.toRows)
private def box30328_23_gram346_left : Option (Grid 12) := box30328_23_gram346_leftRows.map Grid.ofRows
private theorem box30328_23_gram346_left_eq : splitChild? row30328Orientation.signs box30328_23_gram342_right 0 0 5 7 (-145926923221783) false = box30328_23_gram346_left := by decide +kernel

private def box30328_23_gram346_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram342_right 0 0 5 7 (-145926923221783) true).map Grid.toRows)
private def box30328_23_gram346_right : Option (Grid 12) := box30328_23_gram346_rightRows.map Grid.ofRows
private theorem box30328_23_gram346_right_eq : splitChild? row30328Orientation.signs box30328_23_gram342_right 0 0 5 7 (-145926923221783) true = box30328_23_gram346_right := by decide +kernel

private def box30328_23_gram347_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram346_left.bind (run row30328Orientation.signs 11 0xa07272a0a072721071a5a051712072b5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_23_gram347_run0 : Option (Grid 12) := box30328_23_gram347_run0Rows.map Grid.ofRows
private theorem box30328_23_gram347_run0_eq : (box30328_23_gram346_left.bind (run row30328Orientation.signs 11 0xa07272a0a072721071a5a051712072b5a1b5b2a5ba75)) = box30328_23_gram347_run0 := by decide +kernel

private theorem box30328_23_gram347_run : box30328_23_gram346_left.bind (run row30328Orientation.signs 11 0xa07272a0a072721071a5a051712072b5a1b5b2a5ba75) = box30328_23_gram347_run0 :=
  box30328_23_gram347_run0_eq

private def box30328_23_gram347_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram347_run0 0 0 0 5 (174062497049348) false).map Grid.toRows)
private def box30328_23_gram347_left : Option (Grid 12) := box30328_23_gram347_leftRows.map Grid.ofRows
private theorem box30328_23_gram347_left_eq : splitChild? row30328Orientation.signs box30328_23_gram347_run0 0 0 0 5 (174062497049348) false = box30328_23_gram347_left := by decide +kernel

private def box30328_23_gram347_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram347_run0 0 0 0 5 (174062497049348) true).map Grid.toRows)
private def box30328_23_gram347_right : Option (Grid 12) := box30328_23_gram347_rightRows.map Grid.ofRows
private theorem box30328_23_gram347_right_eq : splitChild? row30328Orientation.signs box30328_23_gram347_run0 0 0 0 5 (174062497049348) true = box30328_23_gram347_right := by decide +kernel

private def box30328_23_gram348_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram347_left.bind (run row30328Orientation.signs 32 0x50b7b0a770b5ba75b075a075b0715071a051705175b0a1b071b0b17070b5b052b271b071a05171b0b17021707210a0b7b0a772b571a5a172b052b271a051a1207120721072b571a5a172b271a0512150))).map Grid.toRows)
private def box30328_23_gram348_run0 : Option (Grid 12) := box30328_23_gram348_run0Rows.map Grid.ofRows
private theorem box30328_23_gram348_run0_eq : (box30328_23_gram347_left.bind (run row30328Orientation.signs 32 0x50b7b0a770b5ba75b075a075b0715071a051705175b0a1b071b0b17070b5b052b271b071a05171b0b17021707210a0b7b0a772b571a5a172b052b271a051a1207120721072b571a5a172b271a0512150)) = box30328_23_gram348_run0 := by decide +kernel

private def box30328_23_gram348_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram348_run0.bind (run row30328Orientation.signs 8 0x50b7b0a770b5ba75b075a075b0715071))).map Grid.toRows)
private def box30328_23_gram348_run32 : Option (Grid 12) := box30328_23_gram348_run32Rows.map Grid.ofRows
private theorem box30328_23_gram348_run32_eq : (box30328_23_gram348_run0.bind (run row30328Orientation.signs 8 0x50b7b0a770b5ba75b075a075b0715071)) = box30328_23_gram348_run32 := by decide +kernel

private theorem box30328_23_gram348_run : box30328_23_gram347_left.bind (run row30328Orientation.signs 40 0x50b7b0a770b5ba75b075a075b0715071a051705175b0a1b071b0b17070b5b052b271b071a05171b0b17021707210a0b7b0a772b571a5a172b052b271a051a1207120721072b571a5a172b271a0512150) = box30328_23_gram348_run32 :=
  run_from_eq row30328Orientation.signs 32 8 0x50b7b0a770b5ba75b075a075b0715071a051705175b0a1b071b0b17070b5b052b271b071a05171b0b17021707210a0b7b0a772b571a5a172b052b271a051a1207120721072b571a5a172b271a0512150 box30328_23_gram348_run0_eq (box30328_23_gram348_run32_eq)

def box30328_23_gram348 : Tree 12 := .close 40 0x50b7b0a770b5ba75b075a075b0715071a051705175b0a1b071b0b17070b5b052b271b071a05171b0b17021707210a0b7b0a772b571a5a172b052b271a051a1207120721072b571a5a172b271a0512150
private theorem box30328_23_gram348_checked : box30328_23_gram348.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram347_left = true :=
  Tree.checkToFrom_close_eq box30328_23_gram348_run (by decide +kernel)

private def box30328_23_gram349_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram347_right.bind (run row30328Orientation.signs 32 0x9184987291728172873297a072a032a0873081b782b680b692a6a2b58765865390a2a6726572a372a072b271a051a6b0a1b071b072a032a0ba706370531063b831b792a6a0726072b052b271b071a051a6b0a1b071b072a0b310a2b5b1a58675a6726572a3726372a1723172a0726072b052b271b071a051a1b03270b170317065207120721072b571a5a172a0726072b052b271b071a051a1b07120721072b571a5b0a5a1b2b052b2a12150))).map Grid.toRows)
private def box30328_23_gram349_run0 : Option (Grid 12) := box30328_23_gram349_run0Rows.map Grid.ofRows
private theorem box30328_23_gram349_run0_eq : (box30328_23_gram347_right.bind (run row30328Orientation.signs 32 0x9184987291728172873297a072a032a0873081b782b680b692a6a2b58765865390a2a6726572a372a072b271a051a6b0a1b071b072a032a0ba706370531063b831b792a6a0726072b052b271b071a051a6b0a1b071b072a0b310a2b5b1a58675a6726572a3726372a1723172a0726072b052b271b071a051a1b03270b170317065207120721072b571a5a172a0726072b052b271b071a051a1b07120721072b571a5b0a5a1b2b052b2a12150)) = box30328_23_gram349_run0 := by decide +kernel

private def box30328_23_gram349_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram349_run0.bind (run row30328Orientation.signs 32 0x9184987291728172873297a072a032a0873081b782b680b692a6a2b58765865390a2a6726572a372a072b271a051a6b0a1b071b072a032a0ba706370531063b831b792a6a0726072b052b271b071a051a6b0a1b071b072a0b310a2b5b1a58675a6726572a3726372a1723172))).map Grid.toRows)
private def box30328_23_gram349_run32 : Option (Grid 12) := box30328_23_gram349_run32Rows.map Grid.ofRows
private theorem box30328_23_gram349_run32_eq : (box30328_23_gram349_run0.bind (run row30328Orientation.signs 32 0x9184987291728172873297a072a032a0873081b782b680b692a6a2b58765865390a2a6726572a372a072b271a051a6b0a1b071b072a032a0ba706370531063b831b792a6a0726072b052b271b071a051a6b0a1b071b072a0b310a2b5b1a58675a6726572a3726372a1723172)) = box30328_23_gram349_run32 := by decide +kernel

private def box30328_23_gram349_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram349_run32.bind (run row30328Orientation.signs 22 0x9184987291728172873297a072a032a0873081b782b680b692a6a2b58765865390a2a6726572a372a072b271))).map Grid.toRows)
private def box30328_23_gram349_run64 : Option (Grid 12) := box30328_23_gram349_run64Rows.map Grid.ofRows
private theorem box30328_23_gram349_run64_eq : (box30328_23_gram349_run32.bind (run row30328Orientation.signs 22 0x9184987291728172873297a072a032a0873081b782b680b692a6a2b58765865390a2a6726572a372a072b271)) = box30328_23_gram349_run64 := by decide +kernel

private theorem box30328_23_gram349_run : box30328_23_gram347_right.bind (run row30328Orientation.signs 86 0x9184987291728172873297a072a032a0873081b782b680b692a6a2b58765865390a2a6726572a372a072b271a051a6b0a1b071b072a032a0ba706370531063b831b792a6a0726072b052b271b071a051a6b0a1b071b072a0b310a2b5b1a58675a6726572a3726372a1723172a0726072b052b271b071a051a1b03270b170317065207120721072b571a5a172a0726072b052b271b071a051a1b07120721072b571a5b0a5a1b2b052b2a12150) = box30328_23_gram349_run64 :=
  run_from_eq row30328Orientation.signs 32 54 0x9184987291728172873297a072a032a0873081b782b680b692a6a2b58765865390a2a6726572a372a072b271a051a6b0a1b071b072a032a0ba706370531063b831b792a6a0726072b052b271b071a051a6b0a1b071b072a0b310a2b5b1a58675a6726572a3726372a1723172a0726072b052b271b071a051a1b03270b170317065207120721072b571a5a172a0726072b052b271b071a051a1b07120721072b571a5b0a5a1b2b052b2a12150 box30328_23_gram349_run0_eq (run_from_eq row30328Orientation.signs 32 22 0x9184987291728172873297a072a032a0873081b782b680b692a6a2b58765865390a2a6726572a372a072b271a051a6b0a1b071b072a032a0ba706370531063b831b792a6a0726072b052b271b071a051a6b0a1b071b072a0b310a2b5b1a58675a6726572a3726372a1723172 box30328_23_gram349_run32_eq (box30328_23_gram349_run64_eq))

def box30328_23_gram349 : Tree 12 := .close 86 0x9184987291728172873297a072a032a0873081b782b680b692a6a2b58765865390a2a6726572a372a072b271a051a6b0a1b071b072a032a0ba706370531063b831b792a6a0726072b052b271b071a051a6b0a1b071b072a0b310a2b5b1a58675a6726572a3726372a1723172a0726072b052b271b071a051a1b03270b170317065207120721072b571a5a172a0726072b052b271b071a051a1b07120721072b571a5b0a5a1b2b052b2a12150
private theorem box30328_23_gram349_checked : box30328_23_gram349.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram347_right = true :=
  Tree.checkToFrom_close_eq box30328_23_gram349_run (by decide +kernel)

def box30328_23_gram347 : Tree 12 := .split 11 0xa07272a0a072721071a5a051712072b5a1b5b2a5ba75 0 5 (174062497049348) box30328_23_gram348 box30328_23_gram349
private theorem box30328_23_gram347_checked : box30328_23_gram347.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram346_left = true :=
  Tree.checkToFrom_split_eq box30328_23_gram347_run box30328_23_gram347_left_eq box30328_23_gram347_right_eq box30328_23_gram348_checked box30328_23_gram349_checked

private def box30328_23_gram350_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram346_right.bind (run row30328Orientation.signs 32 0x502121707250715072b571a5a175a172b27172a02170712072b571a5b271a0517210a1b771a5a172a0727120721072b571a5a1b7b2a672a671a57120a6b772b5b2a5ba75))).map Grid.toRows)
private def box30328_23_gram350_run0 : Option (Grid 12) := box30328_23_gram350_run0Rows.map Grid.ofRows
private theorem box30328_23_gram350_run0_eq : (box30328_23_gram346_right.bind (run row30328Orientation.signs 32 0x502121707250715072b571a5a175a172b27172a02170712072b571a5b271a0517210a1b771a5a172a0727120721072b571a5a1b7b2a672a671a57120a6b772b5b2a5ba75)) = box30328_23_gram350_run0 := by decide +kernel

private def box30328_23_gram350_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram350_run0.bind (run row30328Orientation.signs 2 0x50212170))).map Grid.toRows)
private def box30328_23_gram350_run32 : Option (Grid 12) := box30328_23_gram350_run32Rows.map Grid.ofRows
private theorem box30328_23_gram350_run32_eq : (box30328_23_gram350_run0.bind (run row30328Orientation.signs 2 0x50212170)) = box30328_23_gram350_run32 := by decide +kernel

private theorem box30328_23_gram350_run : box30328_23_gram346_right.bind (run row30328Orientation.signs 34 0x502121707250715072b571a5a175a172b27172a02170712072b571a5b271a0517210a1b771a5a172a0727120721072b571a5a1b7b2a672a671a57120a6b772b5b2a5ba75) = box30328_23_gram350_run32 :=
  run_from_eq row30328Orientation.signs 32 2 0x502121707250715072b571a5a175a172b27172a02170712072b571a5b271a0517210a1b771a5a172a0727120721072b571a5a1b7b2a672a671a57120a6b772b5b2a5ba75 box30328_23_gram350_run0_eq (box30328_23_gram350_run32_eq)

def box30328_23_gram350 : Tree 12 := .close 34 0x502121707250715072b571a5a175a172b27172a02170712072b571a5b271a0517210a1b771a5a172a0727120721072b571a5a1b7b2a672a671a57120a6b772b5b2a5ba75
private theorem box30328_23_gram350_checked : box30328_23_gram350.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram346_right = true :=
  Tree.checkToFrom_close_eq box30328_23_gram350_run (by decide +kernel)

def box30328_23_gram346 : Tree 12 := .split 0 0x0 5 7 (-145926923221783) box30328_23_gram347 box30328_23_gram350
private theorem box30328_23_gram346_checked : box30328_23_gram346.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram342_right = true :=
  Tree.checkToFrom_split_eq box30328_23_gram346_run box30328_23_gram346_left_eq box30328_23_gram346_right_eq box30328_23_gram347_checked box30328_23_gram350_checked

def box30328_23_gram342 : Tree 12 := .split 5 0xa05172b5a152b2512150 0 7 (48814234817367) box30328_23_gram343 box30328_23_gram346
theorem box30328_23_gram342_checked : box30328_23_gram342.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram341_left = true :=
  Tree.checkToFrom_split_eq box30328_23_gram342_run box30328_23_gram342_left_eq box30328_23_gram342_right_eq box30328_23_gram343_checked box30328_23_gram346_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
