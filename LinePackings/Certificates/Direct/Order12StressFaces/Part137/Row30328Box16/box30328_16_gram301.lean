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
private def box30328_16_gram301_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram103_right.bind (run row30328Orientation.signs 4 0x65b775a665b765a7))).map Grid.toRows)
private def box30328_16_gram301_run0 : Option (Grid 12) := box30328_16_gram301_run0Rows.map Grid.ofRows
private theorem box30328_16_gram301_run0_eq : (box30328_16_gram103_right.bind (run row30328Orientation.signs 4 0x65b775a665b765a7)) = box30328_16_gram301_run0 := by decide +kernel

private theorem box30328_16_gram301_run : box30328_16_gram103_right.bind (run row30328Orientation.signs 4 0x65b775a665b765a7) = box30328_16_gram301_run0 :=
  box30328_16_gram301_run0_eq

private def box30328_16_gram301_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_16_gram301_run0 0 0 0 5 (160753824860104) false).map Grid.toRows)
private def box30328_16_gram301_left : Option (Grid 12) := box30328_16_gram301_leftRows.map Grid.ofRows
private theorem box30328_16_gram301_left_eq : splitChild? row30328Orientation.signs box30328_16_gram301_run0 0 0 0 5 (160753824860104) false = box30328_16_gram301_left := by decide +kernel

private def box30328_16_gram301_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_16_gram301_run0 0 0 0 5 (160753824860104) true).map Grid.toRows)
private def box30328_16_gram301_right : Option (Grid 12) := box30328_16_gram301_rightRows.map Grid.ofRows
private theorem box30328_16_gram301_right_eq : splitChild? row30328Orientation.signs box30328_16_gram301_run0 0 0 0 5 (160753824860104) true = box30328_16_gram301_right := by decide +kernel

private def box30328_16_gram302_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram301_left.bind (run row30328Orientation.signs 2 0x60522150))).map Grid.toRows)
private def box30328_16_gram302_run0 : Option (Grid 12) := box30328_16_gram302_run0Rows.map Grid.ofRows
private theorem box30328_16_gram302_run0_eq : (box30328_16_gram301_left.bind (run row30328Orientation.signs 2 0x60522150)) = box30328_16_gram302_run0 := by decide +kernel

private theorem box30328_16_gram302_run : box30328_16_gram301_left.bind (run row30328Orientation.signs 2 0x60522150) = box30328_16_gram302_run0 :=
  box30328_16_gram302_run0_eq

private def box30328_16_gram302_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_16_gram302_run0 0 0 0 7 (68405297885429) false).map Grid.toRows)
private def box30328_16_gram302_left : Option (Grid 12) := box30328_16_gram302_leftRows.map Grid.ofRows
private theorem box30328_16_gram302_left_eq : splitChild? row30328Orientation.signs box30328_16_gram302_run0 0 0 0 7 (68405297885429) false = box30328_16_gram302_left := by decide +kernel

private def box30328_16_gram302_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_16_gram302_run0 0 0 0 7 (68405297885429) true).map Grid.toRows)
private def box30328_16_gram302_right : Option (Grid 12) := box30328_16_gram302_rightRows.map Grid.ofRows
private theorem box30328_16_gram302_right_eq : splitChild? row30328Orientation.signs box30328_16_gram302_run0 0 0 0 7 (68405297885429) true = box30328_16_gram302_right := by decide +kernel

private def box30328_16_gram303_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram302_left.bind (run row30328Orientation.signs 1 0x7650))).map Grid.toRows)
private def box30328_16_gram303_run0 : Option (Grid 12) := box30328_16_gram303_run0Rows.map Grid.ofRows
private theorem box30328_16_gram303_run0_eq : (box30328_16_gram302_left.bind (run row30328Orientation.signs 1 0x7650)) = box30328_16_gram303_run0 := by decide +kernel

private theorem box30328_16_gram303_run : box30328_16_gram302_left.bind (run row30328Orientation.signs 1 0x7650) = box30328_16_gram303_run0 :=
  box30328_16_gram303_run0_eq

def box30328_16_gram303 : Tree 12 := .close 1 0x7650
private theorem box30328_16_gram303_checked : box30328_16_gram303.checkToFrom row30328Orientation.signs (fun _ => false) box30328_16_gram302_left = true :=
  Tree.checkToFrom_close_eq box30328_16_gram303_run (by decide +kernel)

private theorem box30328_16_gram304_run : box30328_16_gram302_right.bind (run row30328Orientation.signs 0 0x0) = box30328_16_gram302_right :=
  run_from_zero row30328Orientation.signs 0 box30328_16_gram302_right

private def box30328_16_gram304_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_16_gram302_right 0 0 5 7 (-80961316902564) false).map Grid.toRows)
private def box30328_16_gram304_left : Option (Grid 12) := box30328_16_gram304_leftRows.map Grid.ofRows
private theorem box30328_16_gram304_left_eq : splitChild? row30328Orientation.signs box30328_16_gram302_right 0 0 5 7 (-80961316902564) false = box30328_16_gram304_left := by decide +kernel

private def box30328_16_gram304_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_16_gram302_right 0 0 5 7 (-80961316902564) true).map Grid.toRows)
private def box30328_16_gram304_right : Option (Grid 12) := box30328_16_gram304_rightRows.map Grid.ofRows
private theorem box30328_16_gram304_right_eq : splitChild? row30328Orientation.signs box30328_16_gram302_right 0 0 5 7 (-80961316902564) true = box30328_16_gram304_right := by decide +kernel

private def box30328_16_gram305_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram304_left.bind (run row30328Orientation.signs 5 0x6052a6b765b787b5ba75))).map Grid.toRows)
private def box30328_16_gram305_run0 : Option (Grid 12) := box30328_16_gram305_run0Rows.map Grid.ofRows
private theorem box30328_16_gram305_run0_eq : (box30328_16_gram304_left.bind (run row30328Orientation.signs 5 0x6052a6b765b787b5ba75)) = box30328_16_gram305_run0 := by decide +kernel

private theorem box30328_16_gram305_run : box30328_16_gram304_left.bind (run row30328Orientation.signs 5 0x6052a6b765b787b5ba75) = box30328_16_gram305_run0 :=
  box30328_16_gram305_run0_eq

private def box30328_16_gram305_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_16_gram305_run0 0 0 0 7 (91492429629098) false).map Grid.toRows)
private def box30328_16_gram305_left : Option (Grid 12) := box30328_16_gram305_leftRows.map Grid.ofRows
private theorem box30328_16_gram305_left_eq : splitChild? row30328Orientation.signs box30328_16_gram305_run0 0 0 0 7 (91492429629098) false = box30328_16_gram305_left := by decide +kernel

private def box30328_16_gram305_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_16_gram305_run0 0 0 0 7 (91492429629098) true).map Grid.toRows)
private def box30328_16_gram305_right : Option (Grid 12) := box30328_16_gram305_rightRows.map Grid.ofRows
private theorem box30328_16_gram305_right_eq : splitChild? row30328Orientation.signs box30328_16_gram305_run0 0 0 0 7 (91492429629098) true = box30328_16_gram305_right := by decide +kernel

private def box30328_16_gram306_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram305_left.bind (run row30328Orientation.signs 12 0x517075607150712072a65076a6b571a56075a16561526570))).map Grid.toRows)
private def box30328_16_gram306_run0 : Option (Grid 12) := box30328_16_gram306_run0Rows.map Grid.ofRows
private theorem box30328_16_gram306_run0_eq : (box30328_16_gram305_left.bind (run row30328Orientation.signs 12 0x517075607150712072a65076a6b571a56075a16561526570)) = box30328_16_gram306_run0 := by decide +kernel

private theorem box30328_16_gram306_run : box30328_16_gram305_left.bind (run row30328Orientation.signs 12 0x517075607150712072a65076a6b571a56075a16561526570) = box30328_16_gram306_run0 :=
  box30328_16_gram306_run0_eq

def box30328_16_gram306 : Tree 12 := .close 12 0x517075607150712072a65076a6b571a56075a16561526570
private theorem box30328_16_gram306_checked : box30328_16_gram306.checkToFrom row30328Orientation.signs (fun _ => false) box30328_16_gram305_left = true :=
  Tree.checkToFrom_close_eq box30328_16_gram306_run (by decide +kernel)

private def box30328_16_gram307_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram305_right.bind (run row30328Orientation.signs 3 0xb2a6a0738073))).map Grid.toRows)
private def box30328_16_gram307_run0 : Option (Grid 12) := box30328_16_gram307_run0Rows.map Grid.ofRows
private theorem box30328_16_gram307_run0_eq : (box30328_16_gram305_right.bind (run row30328Orientation.signs 3 0xb2a6a0738073)) = box30328_16_gram307_run0 := by decide +kernel

private theorem box30328_16_gram307_run : box30328_16_gram305_right.bind (run row30328Orientation.signs 3 0xb2a6a0738073) = box30328_16_gram307_run0 :=
  box30328_16_gram307_run0_eq

private def box30328_16_gram307_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_16_gram307_run0 0 0 0 5 (137666693116435) false).map Grid.toRows)
private def box30328_16_gram307_left : Option (Grid 12) := box30328_16_gram307_leftRows.map Grid.ofRows
private theorem box30328_16_gram307_left_eq : splitChild? row30328Orientation.signs box30328_16_gram307_run0 0 0 0 5 (137666693116435) false = box30328_16_gram307_left := by decide +kernel

private def box30328_16_gram307_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_16_gram307_run0 0 0 0 5 (137666693116435) true).map Grid.toRows)
private def box30328_16_gram307_right : Option (Grid 12) := box30328_16_gram307_rightRows.map Grid.ofRows
private theorem box30328_16_gram307_right_eq : splitChild? row30328Orientation.signs box30328_16_gram307_run0 0 0 0 5 (137666693116435) true = box30328_16_gram307_right := by decide +kernel

private def box30328_16_gram308_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram307_left.bind (run row30328Orientation.signs 3 0x706565707650))).map Grid.toRows)
private def box30328_16_gram308_run0 : Option (Grid 12) := box30328_16_gram308_run0Rows.map Grid.ofRows
private theorem box30328_16_gram308_run0_eq : (box30328_16_gram307_left.bind (run row30328Orientation.signs 3 0x706565707650)) = box30328_16_gram308_run0 := by decide +kernel

private theorem box30328_16_gram308_run : box30328_16_gram307_left.bind (run row30328Orientation.signs 3 0x706565707650) = box30328_16_gram308_run0 :=
  box30328_16_gram308_run0_eq

def box30328_16_gram308 : Tree 12 := .close 3 0x706565707650
private theorem box30328_16_gram308_checked : box30328_16_gram308.checkToFrom row30328Orientation.signs (fun _ => false) box30328_16_gram307_left = true :=
  Tree.checkToFrom_close_eq box30328_16_gram308_run (by decide +kernel)

private def box30328_16_gram309_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram307_right.bind (run row30328Orientation.signs 10 0x8760873080b6867560526570b0a7b0526052a051))).map Grid.toRows)
private def box30328_16_gram309_run0 : Option (Grid 12) := box30328_16_gram309_run0Rows.map Grid.ofRows
private theorem box30328_16_gram309_run0_eq : (box30328_16_gram307_right.bind (run row30328Orientation.signs 10 0x8760873080b6867560526570b0a7b0526052a051)) = box30328_16_gram309_run0 := by decide +kernel

private theorem box30328_16_gram309_run : box30328_16_gram307_right.bind (run row30328Orientation.signs 10 0x8760873080b6867560526570b0a7b0526052a051) = box30328_16_gram309_run0 :=
  box30328_16_gram309_run0_eq

def box30328_16_gram309 : Tree 12 := .close 10 0x8760873080b6867560526570b0a7b0526052a051
private theorem box30328_16_gram309_checked : box30328_16_gram309.checkToFrom row30328Orientation.signs (fun _ => false) box30328_16_gram307_right = true :=
  Tree.checkToFrom_close_eq box30328_16_gram309_run (by decide +kernel)

def box30328_16_gram307 : Tree 12 := .split 3 0xb2a6a0738073 0 5 (137666693116435) box30328_16_gram308 box30328_16_gram309
private theorem box30328_16_gram307_checked : box30328_16_gram307.checkToFrom row30328Orientation.signs (fun _ => false) box30328_16_gram305_right = true :=
  Tree.checkToFrom_split_eq box30328_16_gram307_run box30328_16_gram307_left_eq box30328_16_gram307_right_eq box30328_16_gram308_checked box30328_16_gram309_checked

def box30328_16_gram305 : Tree 12 := .split 5 0x6052a6b765b787b5ba75 0 7 (91492429629098) box30328_16_gram306 box30328_16_gram307
private theorem box30328_16_gram305_checked : box30328_16_gram305.checkToFrom row30328Orientation.signs (fun _ => false) box30328_16_gram304_left = true :=
  Tree.checkToFrom_split_eq box30328_16_gram305_run box30328_16_gram305_left_eq box30328_16_gram305_right_eq box30328_16_gram306_checked box30328_16_gram307_checked

private def box30328_16_gram310_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram304_right.bind (run row30328Orientation.signs 4 0xa765a65265707650))).map Grid.toRows)
private def box30328_16_gram310_run0 : Option (Grid 12) := box30328_16_gram310_run0Rows.map Grid.ofRows
private theorem box30328_16_gram310_run0_eq : (box30328_16_gram304_right.bind (run row30328Orientation.signs 4 0xa765a65265707650)) = box30328_16_gram310_run0 := by decide +kernel

private theorem box30328_16_gram310_run : box30328_16_gram304_right.bind (run row30328Orientation.signs 4 0xa765a65265707650) = box30328_16_gram310_run0 :=
  box30328_16_gram310_run0_eq

def box30328_16_gram310 : Tree 12 := .close 4 0xa765a65265707650
private theorem box30328_16_gram310_checked : box30328_16_gram310.checkToFrom row30328Orientation.signs (fun _ => false) box30328_16_gram304_right = true :=
  Tree.checkToFrom_close_eq box30328_16_gram310_run (by decide +kernel)

def box30328_16_gram304 : Tree 12 := .split 0 0x0 5 7 (-80961316902564) box30328_16_gram305 box30328_16_gram310
private theorem box30328_16_gram304_checked : box30328_16_gram304.checkToFrom row30328Orientation.signs (fun _ => false) box30328_16_gram302_right = true :=
  Tree.checkToFrom_split_eq box30328_16_gram304_run box30328_16_gram304_left_eq box30328_16_gram304_right_eq box30328_16_gram305_checked box30328_16_gram310_checked

def box30328_16_gram302 : Tree 12 := .split 2 0x60522150 0 7 (68405297885429) box30328_16_gram303 box30328_16_gram304
private theorem box30328_16_gram302_checked : box30328_16_gram302.checkToFrom row30328Orientation.signs (fun _ => false) box30328_16_gram301_left = true :=
  Tree.checkToFrom_split_eq box30328_16_gram302_run box30328_16_gram302_left_eq box30328_16_gram302_right_eq box30328_16_gram303_checked box30328_16_gram304_checked

private def box30328_16_gram311_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram301_right.bind (run row30328Orientation.signs 2 0xa0526052))).map Grid.toRows)
private def box30328_16_gram311_run0 : Option (Grid 12) := box30328_16_gram311_run0Rows.map Grid.ofRows
private theorem box30328_16_gram311_run0_eq : (box30328_16_gram301_right.bind (run row30328Orientation.signs 2 0xa0526052)) = box30328_16_gram311_run0 := by decide +kernel

private theorem box30328_16_gram311_run : box30328_16_gram301_right.bind (run row30328Orientation.signs 2 0xa0526052) = box30328_16_gram311_run0 :=
  box30328_16_gram311_run0_eq

private def box30328_16_gram311_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_16_gram311_run0 0 0 0 7 (68405297885429) false).map Grid.toRows)
private def box30328_16_gram311_left : Option (Grid 12) := box30328_16_gram311_leftRows.map Grid.ofRows
private theorem box30328_16_gram311_left_eq : splitChild? row30328Orientation.signs box30328_16_gram311_run0 0 0 0 7 (68405297885429) false = box30328_16_gram311_left := by decide +kernel

private def box30328_16_gram311_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_16_gram311_run0 0 0 0 7 (68405297885429) true).map Grid.toRows)
private def box30328_16_gram311_right : Option (Grid 12) := box30328_16_gram311_rightRows.map Grid.ofRows
private theorem box30328_16_gram311_right_eq : splitChild? row30328Orientation.signs box30328_16_gram311_run0 0 0 0 7 (68405297885429) true = box30328_16_gram311_right := by decide +kernel

private theorem box30328_16_gram312_run : box30328_16_gram311_left.bind (run row30328Orientation.signs 0 0x0) = box30328_16_gram311_left :=
  run_from_zero row30328Orientation.signs 0 box30328_16_gram311_left

private def box30328_16_gram312_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_16_gram311_left 0 0 5 7 (-80961316902564) false).map Grid.toRows)
private def box30328_16_gram312_left : Option (Grid 12) := box30328_16_gram312_leftRows.map Grid.ofRows
private theorem box30328_16_gram312_left_eq : splitChild? row30328Orientation.signs box30328_16_gram311_left 0 0 5 7 (-80961316902564) false = box30328_16_gram312_left := by decide +kernel

private def box30328_16_gram312_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_16_gram311_left 0 0 5 7 (-80961316902564) true).map Grid.toRows)
private def box30328_16_gram312_right : Option (Grid 12) := box30328_16_gram312_rightRows.map Grid.ofRows
private theorem box30328_16_gram312_right_eq : splitChild? row30328Orientation.signs box30328_16_gram311_left 0 0 5 7 (-80961316902564) true = box30328_16_gram312_right := by decide +kernel

private def box30328_16_gram313_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram312_left.bind (run row30328Orientation.signs 5 0x72b5b2a672a6a6b5ba75))).map Grid.toRows)
private def box30328_16_gram313_run0 : Option (Grid 12) := box30328_16_gram313_run0Rows.map Grid.ofRows
private theorem box30328_16_gram313_run0_eq : (box30328_16_gram312_left.bind (run row30328Orientation.signs 5 0x72b5b2a672a6a6b5ba75)) = box30328_16_gram313_run0 := by decide +kernel

private theorem box30328_16_gram313_run : box30328_16_gram312_left.bind (run row30328Orientation.signs 5 0x72b5b2a672a6a6b5ba75) = box30328_16_gram313_run0 :=
  box30328_16_gram313_run0_eq

private def box30328_16_gram313_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_16_gram313_run0 0 0 0 5 (183840956603773) false).map Grid.toRows)
private def box30328_16_gram313_left : Option (Grid 12) := box30328_16_gram313_leftRows.map Grid.ofRows
private theorem box30328_16_gram313_left_eq : splitChild? row30328Orientation.signs box30328_16_gram313_run0 0 0 0 5 (183840956603773) false = box30328_16_gram313_left := by decide +kernel

private def box30328_16_gram313_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_16_gram313_run0 0 0 0 5 (183840956603773) true).map Grid.toRows)
private def box30328_16_gram313_right : Option (Grid 12) := box30328_16_gram313_rightRows.map Grid.ofRows
private theorem box30328_16_gram313_right_eq : splitChild? row30328Orientation.signs box30328_16_gram313_run0 0 0 0 5 (183840956603773) true = box30328_16_gram313_right := by decide +kernel

private def box30328_16_gram314_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram313_left.bind (run row30328Orientation.signs 9 0x7150712075a671a57265a165615265702150))).map Grid.toRows)
private def box30328_16_gram314_run0 : Option (Grid 12) := box30328_16_gram314_run0Rows.map Grid.ofRows
private theorem box30328_16_gram314_run0_eq : (box30328_16_gram313_left.bind (run row30328Orientation.signs 9 0x7150712075a671a57265a165615265702150)) = box30328_16_gram314_run0 := by decide +kernel

private theorem box30328_16_gram314_run : box30328_16_gram313_left.bind (run row30328Orientation.signs 9 0x7150712075a671a57265a165615265702150) = box30328_16_gram314_run0 :=
  box30328_16_gram314_run0_eq

def box30328_16_gram314 : Tree 12 := .close 9 0x7150712075a671a57265a165615265702150
private theorem box30328_16_gram314_checked : box30328_16_gram314.checkToFrom row30328Orientation.signs (fun _ => false) box30328_16_gram313_left = true :=
  Tree.checkToFrom_close_eq box30328_16_gram314_run (by decide +kernel)

private def box30328_16_gram315_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram313_right.bind (run row30328Orientation.signs 4 0x612071a5a1522150))).map Grid.toRows)
private def box30328_16_gram315_run0 : Option (Grid 12) := box30328_16_gram315_run0Rows.map Grid.ofRows
private theorem box30328_16_gram315_run0_eq : (box30328_16_gram313_right.bind (run row30328Orientation.signs 4 0x612071a5a1522150)) = box30328_16_gram315_run0 := by decide +kernel

private theorem box30328_16_gram315_run : box30328_16_gram313_right.bind (run row30328Orientation.signs 4 0x612071a5a1522150) = box30328_16_gram315_run0 :=
  box30328_16_gram315_run0_eq

private def box30328_16_gram315_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_16_gram315_run0 0 0 0 7 (45318166141760) false).map Grid.toRows)
private def box30328_16_gram315_left : Option (Grid 12) := box30328_16_gram315_leftRows.map Grid.ofRows
private theorem box30328_16_gram315_left_eq : splitChild? row30328Orientation.signs box30328_16_gram315_run0 0 0 0 7 (45318166141760) false = box30328_16_gram315_left := by decide +kernel

private def box30328_16_gram315_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_16_gram315_run0 0 0 0 7 (45318166141760) true).map Grid.toRows)
private def box30328_16_gram315_right : Option (Grid 12) := box30328_16_gram315_rightRows.map Grid.ofRows
private theorem box30328_16_gram315_right_eq : splitChild? row30328Orientation.signs box30328_16_gram315_run0 0 0 0 7 (45318166141760) true = box30328_16_gram315_right := by decide +kernel

private def box30328_16_gram316_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram315_left.bind (run row30328Orientation.signs 6 0x506250216570217072507120))).map Grid.toRows)
private def box30328_16_gram316_run0 : Option (Grid 12) := box30328_16_gram316_run0Rows.map Grid.ofRows
private theorem box30328_16_gram316_run0_eq : (box30328_16_gram315_left.bind (run row30328Orientation.signs 6 0x506250216570217072507120)) = box30328_16_gram316_run0 := by decide +kernel

private theorem box30328_16_gram316_run : box30328_16_gram315_left.bind (run row30328Orientation.signs 6 0x506250216570217072507120) = box30328_16_gram316_run0 :=
  box30328_16_gram316_run0_eq

def box30328_16_gram316 : Tree 12 := .close 6 0x506250216570217072507120
private theorem box30328_16_gram316_checked : box30328_16_gram316.checkToFrom row30328Orientation.signs (fun _ => false) box30328_16_gram315_left = true :=
  Tree.checkToFrom_close_eq box30328_16_gram316_run (by decide +kernel)

private def box30328_16_gram317_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram315_right.bind (run row30328Orientation.signs 1 0x6520))).map Grid.toRows)
private def box30328_16_gram317_run0 : Option (Grid 12) := box30328_16_gram317_run0Rows.map Grid.ofRows
private theorem box30328_16_gram317_run0_eq : (box30328_16_gram315_right.bind (run row30328Orientation.signs 1 0x6520)) = box30328_16_gram317_run0 := by decide +kernel

private theorem box30328_16_gram317_run : box30328_16_gram315_right.bind (run row30328Orientation.signs 1 0x6520) = box30328_16_gram317_run0 :=
  box30328_16_gram317_run0_eq

private def box30328_16_gram317_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_16_gram317_run0 0 0 5 7 (-100734931877508) false).map Grid.toRows)
private def box30328_16_gram317_left : Option (Grid 12) := box30328_16_gram317_leftRows.map Grid.ofRows
private theorem box30328_16_gram317_left_eq : splitChild? row30328Orientation.signs box30328_16_gram317_run0 0 0 5 7 (-100734931877508) false = box30328_16_gram317_left := by decide +kernel

private def box30328_16_gram317_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_16_gram317_run0 0 0 5 7 (-100734931877508) true).map Grid.toRows)
private def box30328_16_gram317_right : Option (Grid 12) := box30328_16_gram317_rightRows.map Grid.ofRows
private theorem box30328_16_gram317_right_eq : splitChild? row30328Orientation.signs box30328_16_gram317_run0 0 0 5 7 (-100734931877508) true = box30328_16_gram317_right := by decide +kernel

private def box30328_16_gram318_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram317_left.bind (run row30328Orientation.signs 20 0x60756572607276b17251617021707150712071a5a1522170a2b572b571a5a152b2a6a6b5a2b5ba75))).map Grid.toRows)
private def box30328_16_gram318_run0 : Option (Grid 12) := box30328_16_gram318_run0Rows.map Grid.ofRows
private theorem box30328_16_gram318_run0_eq : (box30328_16_gram317_left.bind (run row30328Orientation.signs 20 0x60756572607276b17251617021707150712071a5a1522170a2b572b571a5a152b2a6a6b5a2b5ba75)) = box30328_16_gram318_run0 := by decide +kernel

private theorem box30328_16_gram318_run : box30328_16_gram317_left.bind (run row30328Orientation.signs 20 0x60756572607276b17251617021707150712071a5a1522170a2b572b571a5a152b2a6a6b5a2b5ba75) = box30328_16_gram318_run0 :=
  box30328_16_gram318_run0_eq

def box30328_16_gram318 : Tree 12 := .close 20 0x60756572607276b17251617021707150712071a5a1522170a2b572b571a5a152b2a6a6b5a2b5ba75
private theorem box30328_16_gram318_checked : box30328_16_gram318.checkToFrom row30328Orientation.signs (fun _ => false) box30328_16_gram317_left = true :=
  Tree.checkToFrom_close_eq box30328_16_gram318_run (by decide +kernel)

private def box30328_16_gram319_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram317_right.bind (run row30328Orientation.signs 3 0x607550626570))).map Grid.toRows)
private def box30328_16_gram319_run0 : Option (Grid 12) := box30328_16_gram319_run0Rows.map Grid.ofRows
private theorem box30328_16_gram319_run0_eq : (box30328_16_gram317_right.bind (run row30328Orientation.signs 3 0x607550626570)) = box30328_16_gram319_run0 := by decide +kernel

private theorem box30328_16_gram319_run : box30328_16_gram317_right.bind (run row30328Orientation.signs 3 0x607550626570) = box30328_16_gram319_run0 :=
  box30328_16_gram319_run0_eq

def box30328_16_gram319 : Tree 12 := .close 3 0x607550626570
private theorem box30328_16_gram319_checked : box30328_16_gram319.checkToFrom row30328Orientation.signs (fun _ => false) box30328_16_gram317_right = true :=
  Tree.checkToFrom_close_eq box30328_16_gram319_run (by decide +kernel)

def box30328_16_gram317 : Tree 12 := .split 1 0x6520 5 7 (-100734931877508) box30328_16_gram318 box30328_16_gram319
private theorem box30328_16_gram317_checked : box30328_16_gram317.checkToFrom row30328Orientation.signs (fun _ => false) box30328_16_gram315_right = true :=
  Tree.checkToFrom_split_eq box30328_16_gram317_run box30328_16_gram317_left_eq box30328_16_gram317_right_eq box30328_16_gram318_checked box30328_16_gram319_checked

def box30328_16_gram315 : Tree 12 := .split 4 0x612071a5a1522150 0 7 (45318166141760) box30328_16_gram316 box30328_16_gram317
private theorem box30328_16_gram315_checked : box30328_16_gram315.checkToFrom row30328Orientation.signs (fun _ => false) box30328_16_gram313_right = true :=
  Tree.checkToFrom_split_eq box30328_16_gram315_run box30328_16_gram315_left_eq box30328_16_gram315_right_eq box30328_16_gram316_checked box30328_16_gram317_checked

def box30328_16_gram313 : Tree 12 := .split 5 0x72b5b2a672a6a6b5ba75 0 5 (183840956603773) box30328_16_gram314 box30328_16_gram315
private theorem box30328_16_gram313_checked : box30328_16_gram313.checkToFrom row30328Orientation.signs (fun _ => false) box30328_16_gram312_left = true :=
  Tree.checkToFrom_split_eq box30328_16_gram313_run box30328_16_gram313_left_eq box30328_16_gram313_right_eq box30328_16_gram314_checked box30328_16_gram315_checked

private def box30328_16_gram320_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram312_right.bind (run row30328Orientation.signs 3 0x706550626570))).map Grid.toRows)
private def box30328_16_gram320_run0 : Option (Grid 12) := box30328_16_gram320_run0Rows.map Grid.ofRows
private theorem box30328_16_gram320_run0_eq : (box30328_16_gram312_right.bind (run row30328Orientation.signs 3 0x706550626570)) = box30328_16_gram320_run0 := by decide +kernel

private theorem box30328_16_gram320_run : box30328_16_gram312_right.bind (run row30328Orientation.signs 3 0x706550626570) = box30328_16_gram320_run0 :=
  box30328_16_gram320_run0_eq

def box30328_16_gram320 : Tree 12 := .close 3 0x706550626570
private theorem box30328_16_gram320_checked : box30328_16_gram320.checkToFrom row30328Orientation.signs (fun _ => false) box30328_16_gram312_right = true :=
  Tree.checkToFrom_close_eq box30328_16_gram320_run (by decide +kernel)

def box30328_16_gram312 : Tree 12 := .split 0 0x0 5 7 (-80961316902564) box30328_16_gram313 box30328_16_gram320
private theorem box30328_16_gram312_checked : box30328_16_gram312.checkToFrom row30328Orientation.signs (fun _ => false) box30328_16_gram311_left = true :=
  Tree.checkToFrom_split_eq box30328_16_gram312_run box30328_16_gram312_left_eq box30328_16_gram312_right_eq box30328_16_gram313_checked box30328_16_gram320_checked

private def box30328_16_gram321_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram311_right.bind (run row30328Orientation.signs 1 0xa073))).map Grid.toRows)
private def box30328_16_gram321_run0 : Option (Grid 12) := box30328_16_gram321_run0Rows.map Grid.ofRows
private theorem box30328_16_gram321_run0_eq : (box30328_16_gram311_right.bind (run row30328Orientation.signs 1 0xa073)) = box30328_16_gram321_run0 := by decide +kernel

private theorem box30328_16_gram321_run : box30328_16_gram311_right.bind (run row30328Orientation.signs 1 0xa073) = box30328_16_gram321_run0 :=
  box30328_16_gram321_run0_eq

private def box30328_16_gram321_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_16_gram321_run0 0 0 5 7 (-80961316902564) false).map Grid.toRows)
private def box30328_16_gram321_left : Option (Grid 12) := box30328_16_gram321_leftRows.map Grid.ofRows
private theorem box30328_16_gram321_left_eq : splitChild? row30328Orientation.signs box30328_16_gram321_run0 0 0 5 7 (-80961316902564) false = box30328_16_gram321_left := by decide +kernel

private def box30328_16_gram321_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_16_gram321_run0 0 0 5 7 (-80961316902564) true).map Grid.toRows)
private def box30328_16_gram321_right : Option (Grid 12) := box30328_16_gram321_rightRows.map Grid.ofRows
private theorem box30328_16_gram321_right_eq : splitChild? row30328Orientation.signs box30328_16_gram321_run0 0 0 5 7 (-80961316902564) true = box30328_16_gram321_right := by decide +kernel

private def box30328_16_gram322_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram321_left.bind (run row30328Orientation.signs 5 0x65b7b2a687b5a6b5ba75))).map Grid.toRows)
private def box30328_16_gram322_run0 : Option (Grid 12) := box30328_16_gram322_run0Rows.map Grid.ofRows
private theorem box30328_16_gram322_run0_eq : (box30328_16_gram321_left.bind (run row30328Orientation.signs 5 0x65b7b2a687b5a6b5ba75)) = box30328_16_gram322_run0 := by decide +kernel

private theorem box30328_16_gram322_run : box30328_16_gram321_left.bind (run row30328Orientation.signs 5 0x65b7b2a687b5a6b5ba75) = box30328_16_gram322_run0 :=
  box30328_16_gram322_run0_eq

private def box30328_16_gram322_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_16_gram322_run0 0 0 0 5 (183840956603773) false).map Grid.toRows)
private def box30328_16_gram322_left : Option (Grid 12) := box30328_16_gram322_leftRows.map Grid.ofRows
private theorem box30328_16_gram322_left_eq : splitChild? row30328Orientation.signs box30328_16_gram322_run0 0 0 0 5 (183840956603773) false = box30328_16_gram322_left := by decide +kernel

private def box30328_16_gram322_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_16_gram322_run0 0 0 0 5 (183840956603773) true).map Grid.toRows)
private def box30328_16_gram322_right : Option (Grid 12) := box30328_16_gram322_rightRows.map Grid.ofRows
private theorem box30328_16_gram322_right_eq : splitChild? row30328Orientation.signs box30328_16_gram322_run0 0 0 0 5 (183840956603773) true = box30328_16_gram322_right := by decide +kernel

private def box30328_16_gram323_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram322_left.bind (run row30328Orientation.signs 2 0x60522150))).map Grid.toRows)
private def box30328_16_gram323_run0 : Option (Grid 12) := box30328_16_gram323_run0Rows.map Grid.ofRows
private theorem box30328_16_gram323_run0_eq : (box30328_16_gram322_left.bind (run row30328Orientation.signs 2 0x60522150)) = box30328_16_gram323_run0 := by decide +kernel

private theorem box30328_16_gram323_run : box30328_16_gram322_left.bind (run row30328Orientation.signs 2 0x60522150) = box30328_16_gram323_run0 :=
  box30328_16_gram323_run0_eq

private def box30328_16_gram323_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_16_gram323_run0 0 0 0 7 (91492429629098) false).map Grid.toRows)
private def box30328_16_gram323_left : Option (Grid 12) := box30328_16_gram323_leftRows.map Grid.ofRows
private theorem box30328_16_gram323_left_eq : splitChild? row30328Orientation.signs box30328_16_gram323_run0 0 0 0 7 (91492429629098) false = box30328_16_gram323_left := by decide +kernel

private def box30328_16_gram323_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_16_gram323_run0 0 0 0 7 (91492429629098) true).map Grid.toRows)
private def box30328_16_gram323_right : Option (Grid 12) := box30328_16_gram323_rightRows.map Grid.ofRows
private theorem box30328_16_gram323_right_eq : splitChild? row30328Orientation.signs box30328_16_gram323_run0 0 0 0 7 (91492429629098) true = box30328_16_gram323_right := by decide +kernel

private def box30328_16_gram324_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram323_left.bind (run row30328Orientation.signs 11 0xa27072507265a0516520a12072a6a076a6b560526570))).map Grid.toRows)
private def box30328_16_gram324_run0 : Option (Grid 12) := box30328_16_gram324_run0Rows.map Grid.ofRows
private theorem box30328_16_gram324_run0_eq : (box30328_16_gram323_left.bind (run row30328Orientation.signs 11 0xa27072507265a0516520a12072a6a076a6b560526570)) = box30328_16_gram324_run0 := by decide +kernel

private theorem box30328_16_gram324_run : box30328_16_gram323_left.bind (run row30328Orientation.signs 11 0xa27072507265a0516520a12072a6a076a6b560526570) = box30328_16_gram324_run0 :=
  box30328_16_gram324_run0_eq

def box30328_16_gram324 : Tree 12 := .close 11 0xa27072507265a0516520a12072a6a076a6b560526570
private theorem box30328_16_gram324_checked : box30328_16_gram324.checkToFrom row30328Orientation.signs (fun _ => false) box30328_16_gram323_left = true :=
  Tree.checkToFrom_close_eq box30328_16_gram324_run (by decide +kernel)

private def box30328_16_gram325_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram323_right.bind (run row30328Orientation.signs 3 0x72a0a0738073))).map Grid.toRows)
private def box30328_16_gram325_run0 : Option (Grid 12) := box30328_16_gram325_run0Rows.map Grid.ofRows
private theorem box30328_16_gram325_run0_eq : (box30328_16_gram323_right.bind (run row30328Orientation.signs 3 0x72a0a0738073)) = box30328_16_gram325_run0 := by decide +kernel

private theorem box30328_16_gram325_run : box30328_16_gram323_right.bind (run row30328Orientation.signs 3 0x72a0a0738073) = box30328_16_gram325_run0 :=
  box30328_16_gram325_run0_eq

private def box30328_16_gram325_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_16_gram325_run0 0 0 5 7 (-100734931877508) false).map Grid.toRows)
private def box30328_16_gram325_left : Option (Grid 12) := box30328_16_gram325_leftRows.map Grid.ofRows
private theorem box30328_16_gram325_left_eq : splitChild? row30328Orientation.signs box30328_16_gram325_run0 0 0 5 7 (-100734931877508) false = box30328_16_gram325_left := by decide +kernel

private def box30328_16_gram325_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_16_gram325_run0 0 0 5 7 (-100734931877508) true).map Grid.toRows)
private def box30328_16_gram325_right : Option (Grid 12) := box30328_16_gram325_rightRows.map Grid.ofRows
private theorem box30328_16_gram325_right_eq : splitChild? row30328Orientation.signs box30328_16_gram325_run0 0 0 5 7 (-100734931877508) true = box30328_16_gram325_right := by decide +kernel

private def box30328_16_gram326_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram325_left.bind (run row30328Orientation.signs 32 0x87528732726032608250763063b882b680b6b37672b58673b0736073b05263b8b37682a086706370823063b86372a07260523270a8b765b7b3a7b2a6a8b587b5a6b5a2b572b5ba758675))).map Grid.toRows)
private def box30328_16_gram326_run0 : Option (Grid 12) := box30328_16_gram326_run0Rows.map Grid.ofRows
private theorem box30328_16_gram326_run0_eq : (box30328_16_gram325_left.bind (run row30328Orientation.signs 32 0x87528732726032608250763063b882b680b6b37672b58673b0736073b05263b8b37682a086706370823063b86372a07260523270a8b765b7b3a7b2a6a8b587b5a6b5a2b572b5ba758675)) = box30328_16_gram326_run0 := by decide +kernel

private def box30328_16_gram326_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram326_run0.bind (run row30328Orientation.signs 5 0x87528732726032608250))).map Grid.toRows)
private def box30328_16_gram326_run32 : Option (Grid 12) := box30328_16_gram326_run32Rows.map Grid.ofRows
private theorem box30328_16_gram326_run32_eq : (box30328_16_gram326_run0.bind (run row30328Orientation.signs 5 0x87528732726032608250)) = box30328_16_gram326_run32 := by decide +kernel

private theorem box30328_16_gram326_run : box30328_16_gram325_left.bind (run row30328Orientation.signs 37 0x87528732726032608250763063b882b680b6b37672b58673b0736073b05263b8b37682a086706370823063b86372a07260523270a8b765b7b3a7b2a6a8b587b5a6b5a2b572b5ba758675) = box30328_16_gram326_run32 :=
  run_from_eq row30328Orientation.signs 32 5 0x87528732726032608250763063b882b680b6b37672b58673b0736073b05263b8b37682a086706370823063b86372a07260523270a8b765b7b3a7b2a6a8b587b5a6b5a2b572b5ba758675 box30328_16_gram326_run0_eq (box30328_16_gram326_run32_eq)

def box30328_16_gram326 : Tree 12 := .close 37 0x87528732726032608250763063b882b680b6b37672b58673b0736073b05263b8b37682a086706370823063b86372a07260523270a8b765b7b3a7b2a6a8b587b5a6b5a2b572b5ba758675
private theorem box30328_16_gram326_checked : box30328_16_gram326.checkToFrom row30328Orientation.signs (fun _ => false) box30328_16_gram325_left = true :=
  Tree.checkToFrom_close_eq box30328_16_gram326_run (by decide +kernel)

private def box30328_16_gram327_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram325_right.bind (run row30328Orientation.signs 12 0x80738760873080b6b0a6b076a076a6b5ba75867560526570))).map Grid.toRows)
private def box30328_16_gram327_run0 : Option (Grid 12) := box30328_16_gram327_run0Rows.map Grid.ofRows
private theorem box30328_16_gram327_run0_eq : (box30328_16_gram325_right.bind (run row30328Orientation.signs 12 0x80738760873080b6b0a6b076a076a6b5ba75867560526570)) = box30328_16_gram327_run0 := by decide +kernel

private theorem box30328_16_gram327_run : box30328_16_gram325_right.bind (run row30328Orientation.signs 12 0x80738760873080b6b0a6b076a076a6b5ba75867560526570) = box30328_16_gram327_run0 :=
  box30328_16_gram327_run0_eq

def box30328_16_gram327 : Tree 12 := .close 12 0x80738760873080b6b0a6b076a076a6b5ba75867560526570
private theorem box30328_16_gram327_checked : box30328_16_gram327.checkToFrom row30328Orientation.signs (fun _ => false) box30328_16_gram325_right = true :=
  Tree.checkToFrom_close_eq box30328_16_gram327_run (by decide +kernel)

def box30328_16_gram325 : Tree 12 := .split 3 0x72a0a0738073 5 7 (-100734931877508) box30328_16_gram326 box30328_16_gram327
private theorem box30328_16_gram325_checked : box30328_16_gram325.checkToFrom row30328Orientation.signs (fun _ => false) box30328_16_gram323_right = true :=
  Tree.checkToFrom_split_eq box30328_16_gram325_run box30328_16_gram325_left_eq box30328_16_gram325_right_eq box30328_16_gram326_checked box30328_16_gram327_checked

def box30328_16_gram323 : Tree 12 := .split 2 0x60522150 0 7 (91492429629098) box30328_16_gram324 box30328_16_gram325
private theorem box30328_16_gram323_checked : box30328_16_gram323.checkToFrom row30328Orientation.signs (fun _ => false) box30328_16_gram322_left = true :=
  Tree.checkToFrom_split_eq box30328_16_gram323_run box30328_16_gram323_left_eq box30328_16_gram323_right_eq box30328_16_gram324_checked box30328_16_gram325_checked

private def box30328_16_gram328_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram322_right.bind (run row30328Orientation.signs 1 0x2150))).map Grid.toRows)
private def box30328_16_gram328_run0 : Option (Grid 12) := box30328_16_gram328_run0Rows.map Grid.ofRows
private theorem box30328_16_gram328_run0_eq : (box30328_16_gram322_right.bind (run row30328Orientation.signs 1 0x2150)) = box30328_16_gram328_run0 := by decide +kernel

private theorem box30328_16_gram328_run : box30328_16_gram322_right.bind (run row30328Orientation.signs 1 0x2150) = box30328_16_gram328_run0 :=
  box30328_16_gram328_run0_eq

private def box30328_16_gram328_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_16_gram328_run0 0 0 0 7 (91492429629098) false).map Grid.toRows)
private def box30328_16_gram328_left : Option (Grid 12) := box30328_16_gram328_leftRows.map Grid.ofRows
private theorem box30328_16_gram328_left_eq : splitChild? row30328Orientation.signs box30328_16_gram328_run0 0 0 0 7 (91492429629098) false = box30328_16_gram328_left := by decide +kernel

private def box30328_16_gram328_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_16_gram328_run0 0 0 0 7 (91492429629098) true).map Grid.toRows)
private def box30328_16_gram328_right : Option (Grid 12) := box30328_16_gram328_rightRows.map Grid.ofRows
private theorem box30328_16_gram328_right_eq : splitChild? row30328Orientation.signs box30328_16_gram328_run0 0 0 0 7 (91492429629098) true = box30328_16_gram328_right := by decide +kernel

private theorem box30328_16_gram329_run : box30328_16_gram328_left.bind (run row30328Orientation.signs 0 0x0) = box30328_16_gram328_left :=
  run_from_zero row30328Orientation.signs 0 box30328_16_gram328_left

private def box30328_16_gram329_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_16_gram328_left 0 0 5 7 (-100734931877508) false).map Grid.toRows)
private def box30328_16_gram329_left : Option (Grid 12) := box30328_16_gram329_leftRows.map Grid.ofRows
private theorem box30328_16_gram329_left_eq : splitChild? row30328Orientation.signs box30328_16_gram328_left 0 0 5 7 (-100734931877508) false = box30328_16_gram329_left := by decide +kernel

private def box30328_16_gram329_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_16_gram328_left 0 0 5 7 (-100734931877508) true).map Grid.toRows)
private def box30328_16_gram329_right : Option (Grid 12) := box30328_16_gram329_rightRows.map Grid.ofRows
private theorem box30328_16_gram329_right_eq : splitChild? row30328Orientation.signs box30328_16_gram328_left 0 0 5 7 (-100734931877508) true = box30328_16_gram329_right := by decide +kernel

private def box30328_16_gram330_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram329_left.bind (run row30328Orientation.signs 19 0x876532706520b1a5a152605272a06520a2b572b5a05260526520b2a66052a6b765b7b3a7ba75))).map Grid.toRows)
private def box30328_16_gram330_run0 : Option (Grid 12) := box30328_16_gram330_run0Rows.map Grid.ofRows
private theorem box30328_16_gram330_run0_eq : (box30328_16_gram329_left.bind (run row30328Orientation.signs 19 0x876532706520b1a5a152605272a06520a2b572b5a05260526520b2a66052a6b765b7b3a7ba75)) = box30328_16_gram330_run0 := by decide +kernel

private theorem box30328_16_gram330_run : box30328_16_gram329_left.bind (run row30328Orientation.signs 19 0x876532706520b1a5a152605272a06520a2b572b5a05260526520b2a66052a6b765b7b3a7ba75) = box30328_16_gram330_run0 :=
  box30328_16_gram330_run0_eq

private def box30328_16_gram330_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_16_gram330_run0 0 0 0 5 (195384522475607) false).map Grid.toRows)
private def box30328_16_gram330_left : Option (Grid 12) := box30328_16_gram330_leftRows.map Grid.ofRows
private theorem box30328_16_gram330_left_eq : splitChild? row30328Orientation.signs box30328_16_gram330_run0 0 0 0 5 (195384522475607) false = box30328_16_gram330_left := by decide +kernel

private def box30328_16_gram330_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_16_gram330_run0 0 0 0 5 (195384522475607) true).map Grid.toRows)
private def box30328_16_gram330_right : Option (Grid 12) := box30328_16_gram330_rightRows.map Grid.ofRows
private theorem box30328_16_gram330_right_eq : splitChild? row30328Orientation.signs box30328_16_gram330_run0 0 0 0 5 (195384522475607) true = box30328_16_gram330_right := by decide +kernel

private def box30328_16_gram331_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram330_left.bind (run row30328Orientation.signs 32 0x70868675607570838073875380a2a832a05187305310a8b782b680b68675a1758765827380736572a3723172a07260728752b052b27182a03270823071207210a8b7a0b782b6a2b572b5b1a571a5867587658073a152b052b251a05121506520))).map Grid.toRows)
private def box30328_16_gram331_run0 : Option (Grid 12) := box30328_16_gram331_run0Rows.map Grid.ofRows
private theorem box30328_16_gram331_run0_eq : (box30328_16_gram330_left.bind (run row30328Orientation.signs 32 0x70868675607570838073875380a2a832a05187305310a8b782b680b68675a1758765827380736572a3723172a07260728752b052b27182a03270823071207210a8b7a0b782b6a2b572b5b1a571a5867587658073a152b052b251a05121506520)) = box30328_16_gram331_run0 := by decide +kernel

private def box30328_16_gram331_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram331_run0.bind (run row30328Orientation.signs 16 0x70868675607570838073875380a2a832a05187305310a8b782b680b68675a175))).map Grid.toRows)
private def box30328_16_gram331_run32 : Option (Grid 12) := box30328_16_gram331_run32Rows.map Grid.ofRows
private theorem box30328_16_gram331_run32_eq : (box30328_16_gram331_run0.bind (run row30328Orientation.signs 16 0x70868675607570838073875380a2a832a05187305310a8b782b680b68675a175)) = box30328_16_gram331_run32 := by decide +kernel

private theorem box30328_16_gram331_run : box30328_16_gram330_left.bind (run row30328Orientation.signs 48 0x70868675607570838073875380a2a832a05187305310a8b782b680b68675a1758765827380736572a3723172a07260728752b052b27182a03270823071207210a8b7a0b782b6a2b572b5b1a571a5867587658073a152b052b251a05121506520) = box30328_16_gram331_run32 :=
  run_from_eq row30328Orientation.signs 32 16 0x70868675607570838073875380a2a832a05187305310a8b782b680b68675a1758765827380736572a3723172a07260728752b052b27182a03270823071207210a8b7a0b782b6a2b572b5b1a571a5867587658073a152b052b251a05121506520 box30328_16_gram331_run0_eq (box30328_16_gram331_run32_eq)

def box30328_16_gram331 : Tree 12 := .close 48 0x70868675607570838073875380a2a832a05187305310a8b782b680b68675a1758765827380736572a3723172a07260728752b052b27182a03270823071207210a8b7a0b782b6a2b572b5b1a571a5867587658073a152b052b251a05121506520
private theorem box30328_16_gram331_checked : box30328_16_gram331.checkToFrom row30328Orientation.signs (fun _ => false) box30328_16_gram330_left = true :=
  Tree.checkToFrom_close_eq box30328_16_gram331_run (by decide +kernel)

private def box30328_16_gram332_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram330_right.bind (run row30328Orientation.signs 32 0x875287323270726076207285607360528730652063b882b6b37686738052605282a063708730652063b8b376807380526052a05182a0637063b8a8b782b68675876580736372a07232706520721071a58765a1526052b25121506520))).map Grid.toRows)
private def box30328_16_gram332_run0 : Option (Grid 12) := box30328_16_gram332_run0Rows.map Grid.ofRows
private theorem box30328_16_gram332_run0_eq : (box30328_16_gram330_right.bind (run row30328Orientation.signs 32 0x875287323270726076207285607360528730652063b882b6b37686738052605282a063708730652063b8b376807380526052a05182a0637063b8a8b782b68675876580736372a07232706520721071a58765a1526052b25121506520)) = box30328_16_gram332_run0 := by decide +kernel

private def box30328_16_gram332_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram332_run0.bind (run row30328Orientation.signs 14 0x875287323270726076207285607360528730652063b882b6b3768673))).map Grid.toRows)
private def box30328_16_gram332_run32 : Option (Grid 12) := box30328_16_gram332_run32Rows.map Grid.ofRows
private theorem box30328_16_gram332_run32_eq : (box30328_16_gram332_run0.bind (run row30328Orientation.signs 14 0x875287323270726076207285607360528730652063b882b6b3768673)) = box30328_16_gram332_run32 := by decide +kernel

private theorem box30328_16_gram332_run : box30328_16_gram330_right.bind (run row30328Orientation.signs 46 0x875287323270726076207285607360528730652063b882b6b37686738052605282a063708730652063b8b376807380526052a05182a0637063b8a8b782b68675876580736372a07232706520721071a58765a1526052b25121506520) = box30328_16_gram332_run32 :=
  run_from_eq row30328Orientation.signs 32 14 0x875287323270726076207285607360528730652063b882b6b37686738052605282a063708730652063b8b376807380526052a05182a0637063b8a8b782b68675876580736372a07232706520721071a58765a1526052b25121506520 box30328_16_gram332_run0_eq (box30328_16_gram332_run32_eq)

def box30328_16_gram332 : Tree 12 := .close 46 0x875287323270726076207285607360528730652063b882b6b37686738052605282a063708730652063b8b376807380526052a05182a0637063b8a8b782b68675876580736372a07232706520721071a58765a1526052b25121506520
private theorem box30328_16_gram332_checked : box30328_16_gram332.checkToFrom row30328Orientation.signs (fun _ => false) box30328_16_gram330_right = true :=
  Tree.checkToFrom_close_eq box30328_16_gram332_run (by decide +kernel)

def box30328_16_gram330 : Tree 12 := .split 19 0x876532706520b1a5a152605272a06520a2b572b5a05260526520b2a66052a6b765b7b3a7ba75 0 5 (195384522475607) box30328_16_gram331 box30328_16_gram332
private theorem box30328_16_gram330_checked : box30328_16_gram330.checkToFrom row30328Orientation.signs (fun _ => false) box30328_16_gram329_left = true :=
  Tree.checkToFrom_split_eq box30328_16_gram330_run box30328_16_gram330_left_eq box30328_16_gram330_right_eq box30328_16_gram331_checked box30328_16_gram332_checked

private def box30328_16_gram333_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram329_right.bind (run row30328Orientation.signs 28 0x8073805282a087608730a8b782b680b6a076a6b5867587658073b052605265708760652080736052657065b765a7b2a687b5a6b5ba758675))).map Grid.toRows)
private def box30328_16_gram333_run0 : Option (Grid 12) := box30328_16_gram333_run0Rows.map Grid.ofRows
private theorem box30328_16_gram333_run0_eq : (box30328_16_gram329_right.bind (run row30328Orientation.signs 28 0x8073805282a087608730a8b782b680b6a076a6b5867587658073b052605265708760652080736052657065b765a7b2a687b5a6b5ba758675)) = box30328_16_gram333_run0 := by decide +kernel

private theorem box30328_16_gram333_run : box30328_16_gram329_right.bind (run row30328Orientation.signs 28 0x8073805282a087608730a8b782b680b6a076a6b5867587658073b052605265708760652080736052657065b765a7b2a687b5a6b5ba758675) = box30328_16_gram333_run0 :=
  box30328_16_gram333_run0_eq

def box30328_16_gram333 : Tree 12 := .close 28 0x8073805282a087608730a8b782b680b6a076a6b5867587658073b052605265708760652080736052657065b765a7b2a687b5a6b5ba758675
private theorem box30328_16_gram333_checked : box30328_16_gram333.checkToFrom row30328Orientation.signs (fun _ => false) box30328_16_gram329_right = true :=
  Tree.checkToFrom_close_eq box30328_16_gram333_run (by decide +kernel)

def box30328_16_gram329 : Tree 12 := .split 0 0x0 5 7 (-100734931877508) box30328_16_gram330 box30328_16_gram333
private theorem box30328_16_gram329_checked : box30328_16_gram329.checkToFrom row30328Orientation.signs (fun _ => false) box30328_16_gram328_left = true :=
  Tree.checkToFrom_split_eq box30328_16_gram329_run box30328_16_gram329_left_eq box30328_16_gram329_right_eq box30328_16_gram330_checked box30328_16_gram333_checked

private def box30328_16_gram334_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram328_right.bind (run row30328Orientation.signs 3 0x72a0a0736520))).map Grid.toRows)
private def box30328_16_gram334_run0 : Option (Grid 12) := box30328_16_gram334_run0Rows.map Grid.ofRows
private theorem box30328_16_gram334_run0_eq : (box30328_16_gram328_right.bind (run row30328Orientation.signs 3 0x72a0a0736520)) = box30328_16_gram334_run0 := by decide +kernel

private theorem box30328_16_gram334_run : box30328_16_gram328_right.bind (run row30328Orientation.signs 3 0x72a0a0736520) = box30328_16_gram334_run0 :=
  box30328_16_gram334_run0_eq

private def box30328_16_gram334_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_16_gram334_run0 0 0 5 7 (-100734931877508) false).map Grid.toRows)
private def box30328_16_gram334_left : Option (Grid 12) := box30328_16_gram334_leftRows.map Grid.ofRows
private theorem box30328_16_gram334_left_eq : splitChild? row30328Orientation.signs box30328_16_gram334_run0 0 0 5 7 (-100734931877508) false = box30328_16_gram334_left := by decide +kernel

private def box30328_16_gram334_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_16_gram334_run0 0 0 5 7 (-100734931877508) true).map Grid.toRows)
private def box30328_16_gram334_right : Option (Grid 12) := box30328_16_gram334_rightRows.map Grid.ofRows
private theorem box30328_16_gram334_right_eq : splitChild? row30328Orientation.signs box30328_16_gram334_run0 0 0 5 7 (-100734931877508) true = box30328_16_gram334_right := by decide +kernel

private def box30328_16_gram335_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram334_left.bind (run row30328Orientation.signs 14 0x5062607363b8b37686756370652063726052327065b7b3a772b5ba75))).map Grid.toRows)
private def box30328_16_gram335_run0 : Option (Grid 12) := box30328_16_gram335_run0Rows.map Grid.ofRows
private theorem box30328_16_gram335_run0_eq : (box30328_16_gram334_left.bind (run row30328Orientation.signs 14 0x5062607363b8b37686756370652063726052327065b7b3a772b5ba75)) = box30328_16_gram335_run0 := by decide +kernel

private theorem box30328_16_gram335_run : box30328_16_gram334_left.bind (run row30328Orientation.signs 14 0x5062607363b8b37686756370652063726052327065b7b3a772b5ba75) = box30328_16_gram335_run0 :=
  box30328_16_gram335_run0_eq

def box30328_16_gram335 : Tree 12 := .close 14 0x5062607363b8b37686756370652063726052327065b7b3a772b5ba75
private theorem box30328_16_gram335_checked : box30328_16_gram335.checkToFrom row30328Orientation.signs (fun _ => false) box30328_16_gram334_left = true :=
  Tree.checkToFrom_close_eq box30328_16_gram335_run (by decide +kernel)

private def box30328_16_gram336_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram334_right.bind (run row30328Orientation.signs 18 0x8073805282a0a8608760a8b782b6867587658073605265b765a7b2a6a07687b5a6b5ba75))).map Grid.toRows)
private def box30328_16_gram336_run0 : Option (Grid 12) := box30328_16_gram336_run0Rows.map Grid.ofRows
private theorem box30328_16_gram336_run0_eq : (box30328_16_gram334_right.bind (run row30328Orientation.signs 18 0x8073805282a0a8608760a8b782b6867587658073605265b765a7b2a6a07687b5a6b5ba75)) = box30328_16_gram336_run0 := by decide +kernel

private theorem box30328_16_gram336_run : box30328_16_gram334_right.bind (run row30328Orientation.signs 18 0x8073805282a0a8608760a8b782b6867587658073605265b765a7b2a6a07687b5a6b5ba75) = box30328_16_gram336_run0 :=
  box30328_16_gram336_run0_eq

def box30328_16_gram336 : Tree 12 := .close 18 0x8073805282a0a8608760a8b782b6867587658073605265b765a7b2a6a07687b5a6b5ba75
private theorem box30328_16_gram336_checked : box30328_16_gram336.checkToFrom row30328Orientation.signs (fun _ => false) box30328_16_gram334_right = true :=
  Tree.checkToFrom_close_eq box30328_16_gram336_run (by decide +kernel)

def box30328_16_gram334 : Tree 12 := .split 3 0x72a0a0736520 5 7 (-100734931877508) box30328_16_gram335 box30328_16_gram336
private theorem box30328_16_gram334_checked : box30328_16_gram334.checkToFrom row30328Orientation.signs (fun _ => false) box30328_16_gram328_right = true :=
  Tree.checkToFrom_split_eq box30328_16_gram334_run box30328_16_gram334_left_eq box30328_16_gram334_right_eq box30328_16_gram335_checked box30328_16_gram336_checked

def box30328_16_gram328 : Tree 12 := .split 1 0x2150 0 7 (91492429629098) box30328_16_gram329 box30328_16_gram334
private theorem box30328_16_gram328_checked : box30328_16_gram328.checkToFrom row30328Orientation.signs (fun _ => false) box30328_16_gram322_right = true :=
  Tree.checkToFrom_split_eq box30328_16_gram328_run box30328_16_gram328_left_eq box30328_16_gram328_right_eq box30328_16_gram329_checked box30328_16_gram334_checked

def box30328_16_gram322 : Tree 12 := .split 5 0x65b7b2a687b5a6b5ba75 0 5 (183840956603773) box30328_16_gram323 box30328_16_gram328
private theorem box30328_16_gram322_checked : box30328_16_gram322.checkToFrom row30328Orientation.signs (fun _ => false) box30328_16_gram321_left = true :=
  Tree.checkToFrom_split_eq box30328_16_gram322_run box30328_16_gram322_left_eq box30328_16_gram322_right_eq box30328_16_gram323_checked box30328_16_gram328_checked

private def box30328_16_gram337_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram321_right.bind (run row30328Orientation.signs 2 0xb0a6ba75))).map Grid.toRows)
private def box30328_16_gram337_run0 : Option (Grid 12) := box30328_16_gram337_run0Rows.map Grid.ofRows
private theorem box30328_16_gram337_run0_eq : (box30328_16_gram321_right.bind (run row30328Orientation.signs 2 0xb0a6ba75)) = box30328_16_gram337_run0 := by decide +kernel

private theorem box30328_16_gram337_run : box30328_16_gram321_right.bind (run row30328Orientation.signs 2 0xb0a6ba75) = box30328_16_gram337_run0 :=
  box30328_16_gram337_run0_eq

def box30328_16_gram337 : Tree 12 := .close 2 0xb0a6ba75
private theorem box30328_16_gram337_checked : box30328_16_gram337.checkToFrom row30328Orientation.signs (fun _ => false) box30328_16_gram321_right = true :=
  Tree.checkToFrom_close_eq box30328_16_gram337_run (by decide +kernel)

def box30328_16_gram321 : Tree 12 := .split 1 0xa073 5 7 (-80961316902564) box30328_16_gram322 box30328_16_gram337
private theorem box30328_16_gram321_checked : box30328_16_gram321.checkToFrom row30328Orientation.signs (fun _ => false) box30328_16_gram311_right = true :=
  Tree.checkToFrom_split_eq box30328_16_gram321_run box30328_16_gram321_left_eq box30328_16_gram321_right_eq box30328_16_gram322_checked box30328_16_gram337_checked

def box30328_16_gram311 : Tree 12 := .split 2 0xa0526052 0 7 (68405297885429) box30328_16_gram312 box30328_16_gram321
private theorem box30328_16_gram311_checked : box30328_16_gram311.checkToFrom row30328Orientation.signs (fun _ => false) box30328_16_gram301_right = true :=
  Tree.checkToFrom_split_eq box30328_16_gram311_run box30328_16_gram311_left_eq box30328_16_gram311_right_eq box30328_16_gram312_checked box30328_16_gram321_checked

def box30328_16_gram301 : Tree 12 := .split 4 0x65b775a665b765a7 0 5 (160753824860104) box30328_16_gram302 box30328_16_gram311
theorem box30328_16_gram301_checked : box30328_16_gram301.checkToFrom row30328Orientation.signs (fun _ => false) box30328_16_gram103_right = true :=
  Tree.checkToFrom_split_eq box30328_16_gram301_run box30328_16_gram301_left_eq box30328_16_gram301_right_eq box30328_16_gram302_checked box30328_16_gram311_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
