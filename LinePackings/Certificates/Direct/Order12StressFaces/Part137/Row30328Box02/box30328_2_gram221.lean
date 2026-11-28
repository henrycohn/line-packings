module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box02.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box02.Bounds

/-! # Gram checks for row 30328 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_2_gram221_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_2_gram207_right.bind (run row30328Orientation.signs 1 0xba75))).map Grid.toRows)
private def box30328_2_gram221_run0 : Option (Grid 12) := box30328_2_gram221_run0Rows.map Grid.ofRows
private theorem box30328_2_gram221_run0_eq : (box30328_2_gram207_right.bind (run row30328Orientation.signs 1 0xba75)) = box30328_2_gram221_run0 := by decide +kernel

private theorem box30328_2_gram221_run : box30328_2_gram207_right.bind (run row30328Orientation.signs 1 0xba75) = box30328_2_gram221_run0 :=
  box30328_2_gram221_run0_eq

private def box30328_2_gram221_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_2_gram221_run0 0 0 0 5 (133219048460435) false).map Grid.toRows)
private def box30328_2_gram221_left : Option (Grid 12) := box30328_2_gram221_leftRows.map Grid.ofRows
private theorem box30328_2_gram221_left_eq : splitChild? row30328Orientation.signs box30328_2_gram221_run0 0 0 0 5 (133219048460435) false = box30328_2_gram221_left := by decide +kernel

private def box30328_2_gram221_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_2_gram221_run0 0 0 0 5 (133219048460435) true).map Grid.toRows)
private def box30328_2_gram221_right : Option (Grid 12) := box30328_2_gram221_rightRows.map Grid.ofRows
private theorem box30328_2_gram221_right_eq : splitChild? row30328Orientation.signs box30328_2_gram221_run0 0 0 0 5 (133219048460435) true = box30328_2_gram221_right := by decide +kernel

private def box30328_2_gram222_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_2_gram221_left.bind (run row30328Orientation.signs 5 0x3120a0b5b0a5b0522150))).map Grid.toRows)
private def box30328_2_gram222_run0 : Option (Grid 12) := box30328_2_gram222_run0Rows.map Grid.ofRows
private theorem box30328_2_gram222_run0_eq : (box30328_2_gram221_left.bind (run row30328Orientation.signs 5 0x3120a0b5b0a5b0522150)) = box30328_2_gram222_run0 := by decide +kernel

private theorem box30328_2_gram222_run : box30328_2_gram221_left.bind (run row30328Orientation.signs 5 0x3120a0b5b0a5b0522150) = box30328_2_gram222_run0 :=
  box30328_2_gram222_run0_eq

private def box30328_2_gram222_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_2_gram222_run0 0 0 0 7 (133219048460435) false).map Grid.toRows)
private def box30328_2_gram222_left : Option (Grid 12) := box30328_2_gram222_leftRows.map Grid.ofRows
private theorem box30328_2_gram222_left_eq : splitChild? row30328Orientation.signs box30328_2_gram222_run0 0 0 0 7 (133219048460435) false = box30328_2_gram222_left := by decide +kernel

private def box30328_2_gram222_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_2_gram222_run0 0 0 0 7 (133219048460435) true).map Grid.toRows)
private def box30328_2_gram222_right : Option (Grid 12) := box30328_2_gram222_rightRows.map Grid.ofRows
private theorem box30328_2_gram222_right_eq : splitChild? row30328Orientation.signs box30328_2_gram222_run0 0 0 0 7 (133219048460435) true = box30328_2_gram222_right := by decide +kernel

private def box30328_2_gram223_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_2_gram222_left.bind (run row30328Orientation.signs 1 0x7120))).map Grid.toRows)
private def box30328_2_gram223_run0 : Option (Grid 12) := box30328_2_gram223_run0Rows.map Grid.ofRows
private theorem box30328_2_gram223_run0_eq : (box30328_2_gram222_left.bind (run row30328Orientation.signs 1 0x7120)) = box30328_2_gram223_run0 := by decide +kernel

private theorem box30328_2_gram223_run : box30328_2_gram222_left.bind (run row30328Orientation.signs 1 0x7120) = box30328_2_gram223_run0 :=
  box30328_2_gram223_run0_eq

private def box30328_2_gram223_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_2_gram223_run0 0 0 5 7 (-135273902871945) false).map Grid.toRows)
private def box30328_2_gram223_left : Option (Grid 12) := box30328_2_gram223_leftRows.map Grid.ofRows
private theorem box30328_2_gram223_left_eq : splitChild? row30328Orientation.signs box30328_2_gram223_run0 0 0 5 7 (-135273902871945) false = box30328_2_gram223_left := by decide +kernel

private def box30328_2_gram223_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_2_gram223_run0 0 0 5 7 (-135273902871945) true).map Grid.toRows)
private def box30328_2_gram223_right : Option (Grid 12) := box30328_2_gram223_rightRows.map Grid.ofRows
private theorem box30328_2_gram223_right_eq : splitChild? row30328Orientation.signs box30328_2_gram223_run0 0 0 5 7 (-135273902871945) true = box30328_2_gram223_right := by decide +kernel

private def box30328_2_gram224_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_2_gram223_left.bind (run row30328Orientation.signs 17 0x72a0a07272a0a07272a0a07272a0a07272a0a07272a071a5a07272a0a1b5b2a5ba75))).map Grid.toRows)
private def box30328_2_gram224_run0 : Option (Grid 12) := box30328_2_gram224_run0Rows.map Grid.ofRows
private theorem box30328_2_gram224_run0_eq : (box30328_2_gram223_left.bind (run row30328Orientation.signs 17 0x72a0a07272a0a07272a0a07272a0a07272a0a07272a071a5a07272a0a1b5b2a5ba75)) = box30328_2_gram224_run0 := by decide +kernel

private theorem box30328_2_gram224_run : box30328_2_gram223_left.bind (run row30328Orientation.signs 17 0x72a0a07272a0a07272a0a07272a0a07272a0a07272a071a5a07272a0a1b5b2a5ba75) = box30328_2_gram224_run0 :=
  box30328_2_gram224_run0_eq

private def box30328_2_gram224_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_2_gram224_run0 0 0 0 5 (121365217037355) false).map Grid.toRows)
private def box30328_2_gram224_left : Option (Grid 12) := box30328_2_gram224_leftRows.map Grid.ofRows
private theorem box30328_2_gram224_left_eq : splitChild? row30328Orientation.signs box30328_2_gram224_run0 0 0 0 5 (121365217037355) false = box30328_2_gram224_left := by decide +kernel

private def box30328_2_gram224_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_2_gram224_run0 0 0 0 5 (121365217037355) true).map Grid.toRows)
private def box30328_2_gram224_right : Option (Grid 12) := box30328_2_gram224_rightRows.map Grid.ofRows
private theorem box30328_2_gram224_right_eq : splitChild? row30328Orientation.signs box30328_2_gram224_run0 0 0 0 5 (121365217037355) true = box30328_2_gram224_right := by decide +kernel

private def box30328_2_gram225_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_2_gram224_left.bind (run row30328Orientation.signs 32 0x87538762725186b05370865071507130531053b7b0738253805365726072317031508230b31053107210321053a772b571a5b073a372a1723172b052b2713270721071a5b3a2a372a172327071203120721071a5a1722150))).map Grid.toRows)
private def box30328_2_gram225_run0 : Option (Grid 12) := box30328_2_gram225_run0Rows.map Grid.ofRows
private theorem box30328_2_gram225_run0_eq : (box30328_2_gram224_left.bind (run row30328Orientation.signs 32 0x87538762725186b05370865071507130531053b7b0738253805365726072317031508230b31053107210321053a772b571a5b073a372a1723172b052b2713270721071a5b3a2a372a172327071203120721071a5a1722150)) = box30328_2_gram225_run0 := by decide +kernel

private def box30328_2_gram225_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_2_gram225_run0.bind (run row30328Orientation.signs 12 0x87538762725186b05370865071507130531053b7b0738253))).map Grid.toRows)
private def box30328_2_gram225_run32 : Option (Grid 12) := box30328_2_gram225_run32Rows.map Grid.ofRows
private theorem box30328_2_gram225_run32_eq : (box30328_2_gram225_run0.bind (run row30328Orientation.signs 12 0x87538762725186b05370865071507130531053b7b0738253)) = box30328_2_gram225_run32 := by decide +kernel

private theorem box30328_2_gram225_run : box30328_2_gram224_left.bind (run row30328Orientation.signs 44 0x87538762725186b05370865071507130531053b7b0738253805365726072317031508230b31053107210321053a772b571a5b073a372a1723172b052b2713270721071a5b3a2a372a172327071203120721071a5a1722150) = box30328_2_gram225_run32 :=
  run_from_eq row30328Orientation.signs 32 12 0x87538762725186b05370865071507130531053b7b0738253805365726072317031508230b31053107210321053a772b571a5b073a372a1723172b052b2713270721071a5b3a2a372a172327071203120721071a5a1722150 box30328_2_gram225_run0_eq (box30328_2_gram225_run32_eq)

def box30328_2_gram225 : Tree 12 := .close 44 0x87538762725186b05370865071507130531053b7b0738253805365726072317031508230b31053107210321053a772b571a5b073a372a1723172b052b2713270721071a5b3a2a372a172327071203120721071a5a1722150
private theorem box30328_2_gram225_checked : box30328_2_gram225.checkToFrom row30328Orientation.signs (fun _ => false) box30328_2_gram224_left = true :=
  Tree.checkToFrom_close_eq box30328_2_gram225_run (by decide +kernel)

private def box30328_2_gram226_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_2_gram224_right.bind (run row30328Orientation.signs 32 0x80656583807363726072876286b065b072a0865053103210b073a25382538053a372a0726072a05165b0a1b031508230b3105310321053b772b5b0733172a0726072b052b271b3a07210321071a5b073b3a2a372a1723172a072b052b271a0513270721071a5a17272a071203120a0b571a5a172b0522150))).map Grid.toRows)
private def box30328_2_gram226_run0 : Option (Grid 12) := box30328_2_gram226_run0Rows.map Grid.ofRows
private theorem box30328_2_gram226_run0_eq : (box30328_2_gram224_right.bind (run row30328Orientation.signs 32 0x80656583807363726072876286b065b072a0865053103210b073a25382538053a372a0726072a05165b0a1b031508230b3105310321053b772b5b0733172a0726072b052b271b3a07210321071a5b073b3a2a372a1723172a072b052b271a0513270721071a5a17272a071203120a0b571a5a172b0522150)) = box30328_2_gram226_run0 := by decide +kernel

private def box30328_2_gram226_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_2_gram226_run0.bind (run row30328Orientation.signs 28 0x80656583807363726072876286b065b072a0865053103210b073a25382538053a372a0726072a05165b0a1b031508230b3105310321053b7))).map Grid.toRows)
private def box30328_2_gram226_run32 : Option (Grid 12) := box30328_2_gram226_run32Rows.map Grid.ofRows
private theorem box30328_2_gram226_run32_eq : (box30328_2_gram226_run0.bind (run row30328Orientation.signs 28 0x80656583807363726072876286b065b072a0865053103210b073a25382538053a372a0726072a05165b0a1b031508230b3105310321053b7)) = box30328_2_gram226_run32 := by decide +kernel

private theorem box30328_2_gram226_run : box30328_2_gram224_right.bind (run row30328Orientation.signs 60 0x80656583807363726072876286b065b072a0865053103210b073a25382538053a372a0726072a05165b0a1b031508230b3105310321053b772b5b0733172a0726072b052b271b3a07210321071a5b073b3a2a372a1723172a072b052b271a0513270721071a5a17272a071203120a0b571a5a172b0522150) = box30328_2_gram226_run32 :=
  run_from_eq row30328Orientation.signs 32 28 0x80656583807363726072876286b065b072a0865053103210b073a25382538053a372a0726072a05165b0a1b031508230b3105310321053b772b5b0733172a0726072b052b271b3a07210321071a5b073b3a2a372a1723172a072b052b271a0513270721071a5a17272a071203120a0b571a5a172b0522150 box30328_2_gram226_run0_eq (box30328_2_gram226_run32_eq)

def box30328_2_gram226 : Tree 12 := .close 60 0x80656583807363726072876286b065b072a0865053103210b073a25382538053a372a0726072a05165b0a1b031508230b3105310321053b772b5b0733172a0726072b052b271b3a07210321071a5b073b3a2a372a1723172a072b052b271a0513270721071a5a17272a071203120a0b571a5a172b0522150
private theorem box30328_2_gram226_checked : box30328_2_gram226.checkToFrom row30328Orientation.signs (fun _ => false) box30328_2_gram224_right = true :=
  Tree.checkToFrom_close_eq box30328_2_gram226_run (by decide +kernel)

def box30328_2_gram224 : Tree 12 := .split 17 0x72a0a07272a0a07272a0a07272a0a07272a0a07272a071a5a07272a0a1b5b2a5ba75 0 5 (121365217037355) box30328_2_gram225 box30328_2_gram226
private theorem box30328_2_gram224_checked : box30328_2_gram224.checkToFrom row30328Orientation.signs (fun _ => false) box30328_2_gram223_left = true :=
  Tree.checkToFrom_split_eq box30328_2_gram224_run box30328_2_gram224_left_eq box30328_2_gram224_right_eq box30328_2_gram225_checked box30328_2_gram226_checked

private def box30328_2_gram227_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_2_gram223_right.bind (run row30328Orientation.signs 19 0x50b7b0a7a0b570b5b075b073b052b3a0a370b210a0b7b0a7b052a051b210a1b7b3a7b0a7ba75))).map Grid.toRows)
private def box30328_2_gram227_run0 : Option (Grid 12) := box30328_2_gram227_run0Rows.map Grid.ofRows
private theorem box30328_2_gram227_run0_eq : (box30328_2_gram223_right.bind (run row30328Orientation.signs 19 0x50b7b0a7a0b570b5b075b073b052b3a0a370b210a0b7b0a7b052a051b210a1b7b3a7b0a7ba75)) = box30328_2_gram227_run0 := by decide +kernel

private theorem box30328_2_gram227_run : box30328_2_gram223_right.bind (run row30328Orientation.signs 19 0x50b7b0a7a0b570b5b075b073b052b3a0a370b210a0b7b0a7b052a051b210a1b7b3a7b0a7ba75) = box30328_2_gram227_run0 :=
  box30328_2_gram227_run0_eq

def box30328_2_gram227 : Tree 12 := .close 19 0x50b7b0a7a0b570b5b075b073b052b3a0a370b210a0b7b0a7b052a051b210a1b7b3a7b0a7ba75
private theorem box30328_2_gram227_checked : box30328_2_gram227.checkToFrom row30328Orientation.signs (fun _ => false) box30328_2_gram223_right = true :=
  Tree.checkToFrom_close_eq box30328_2_gram227_run (by decide +kernel)

def box30328_2_gram223 : Tree 12 := .split 1 0x7120 5 7 (-135273902871945) box30328_2_gram224 box30328_2_gram227
private theorem box30328_2_gram223_checked : box30328_2_gram223.checkToFrom row30328Orientation.signs (fun _ => false) box30328_2_gram222_left = true :=
  Tree.checkToFrom_split_eq box30328_2_gram223_run box30328_2_gram223_left_eq box30328_2_gram223_right_eq box30328_2_gram224_checked box30328_2_gram227_checked

private def box30328_2_gram228_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_2_gram222_right.bind (run row30328Orientation.signs 32 0x63b853a771a5b0736073a172a072b052b3a072a032a0865071306520b21063b8b07360736572a3723172a0726072b052b3a072a032a0865082306520b21063b871a5b07360736572a372a172a0726072b052b3a072a032a086507130b21063b8b376b0736572a37263723172a0726072b05272a032a08650b21063b8b37671a5b0736572a3726372a172a072607272a032a0865063b8b37671a56572a3726372a172a072607272a032a0865063b8b37671a56572a372a172a072607272a032a06370865063b8b3766572a372a072607272a0637032708650a120712063b8b3766572a072607272a0637086506572a072607272a06372a07272a0a0b5b0a5a073807332707230))).map Grid.toRows)
private def box30328_2_gram228_run0 : Option (Grid 12) := box30328_2_gram228_run0Rows.map Grid.ofRows
private theorem box30328_2_gram228_run0_eq : (box30328_2_gram222_right.bind (run row30328Orientation.signs 32 0x63b853a771a5b0736073a172a072b052b3a072a032a0865071306520b21063b8b07360736572a3723172a0726072b052b3a072a032a0865082306520b21063b871a5b07360736572a372a172a0726072b052b3a072a032a086507130b21063b8b376b0736572a37263723172a0726072b05272a032a08650b21063b8b37671a5b0736572a3726372a172a072607272a032a0865063b8b37671a56572a3726372a172a072607272a032a0865063b8b37671a56572a372a172a072607272a032a06370865063b8b3766572a372a072607272a0637032708650a120712063b8b3766572a072607272a0637086506572a072607272a06372a07272a0a0b5b0a5a073807332707230)) = box30328_2_gram228_run0 := by decide +kernel

private def box30328_2_gram228_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_2_gram228_run0.bind (run row30328Orientation.signs 32 0x63b853a771a5b0736073a172a072b052b3a072a032a0865071306520b21063b8b07360736572a3723172a0726072b052b3a072a032a0865082306520b21063b871a5b07360736572a372a172a0726072b052b3a072a032a086507130b21063b8b376b0736572a37263723172a0726072b05272a032a08650b21063b8b37671a5b0736572a3726372a172a072607272a032a0865063b8b37671a56572a3726372a172a072607272a032a0865063b8b37671a56572a372a172a072607272a032a06370865063b8))).map Grid.toRows)
private def box30328_2_gram228_run32 : Option (Grid 12) := box30328_2_gram228_run32Rows.map Grid.ofRows
private theorem box30328_2_gram228_run32_eq : (box30328_2_gram228_run0.bind (run row30328Orientation.signs 32 0x63b853a771a5b0736073a172a072b052b3a072a032a0865071306520b21063b8b07360736572a3723172a0726072b052b3a072a032a0865082306520b21063b871a5b07360736572a372a172a0726072b052b3a072a032a086507130b21063b8b376b0736572a37263723172a0726072b05272a032a08650b21063b8b37671a5b0736572a3726372a172a072607272a032a0865063b8b37671a56572a3726372a172a072607272a032a0865063b8b37671a56572a372a172a072607272a032a06370865063b8)) = box30328_2_gram228_run32 := by decide +kernel

private def box30328_2_gram228_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_2_gram228_run32.bind (run row30328Orientation.signs 32 0x63b853a771a5b0736073a172a072b052b3a072a032a0865071306520b21063b8b07360736572a3723172a0726072b052b3a072a032a0865082306520b21063b871a5b07360736572a372a172a0726072b052b3a072a032a086507130b21063b8b376b0736572a37263723172a0726072b05272a032a08650b21063b8b37671a5b0736572a372))).map Grid.toRows)
private def box30328_2_gram228_run64 : Option (Grid 12) := box30328_2_gram228_run64Rows.map Grid.ofRows
private theorem box30328_2_gram228_run64_eq : (box30328_2_gram228_run32.bind (run row30328Orientation.signs 32 0x63b853a771a5b0736073a172a072b052b3a072a032a0865071306520b21063b8b07360736572a3723172a0726072b052b3a072a032a0865082306520b21063b871a5b07360736572a372a172a0726072b052b3a072a032a086507130b21063b8b376b0736572a37263723172a0726072b05272a032a08650b21063b8b37671a5b0736572a372)) = box30328_2_gram228_run64 := by decide +kernel

private def box30328_2_gram228_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_2_gram228_run64.bind (run row30328Orientation.signs 32 0x63b853a771a5b0736073a172a072b052b3a072a032a0865071306520b21063b8b07360736572a3723172a0726072b052b3a072a032a0865082306520b21063b871a5b0736073))).map Grid.toRows)
private def box30328_2_gram228_run96 : Option (Grid 12) := box30328_2_gram228_run96Rows.map Grid.ofRows
private theorem box30328_2_gram228_run96_eq : (box30328_2_gram228_run64.bind (run row30328Orientation.signs 32 0x63b853a771a5b0736073a172a072b052b3a072a032a0865071306520b21063b8b07360736572a3723172a0726072b052b3a072a032a0865082306520b21063b871a5b0736073)) = box30328_2_gram228_run96 := by decide +kernel

private def box30328_2_gram228_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_2_gram228_run96.bind (run row30328Orientation.signs 3 0x63b853a771a5))).map Grid.toRows)
private def box30328_2_gram228_run128 : Option (Grid 12) := box30328_2_gram228_run128Rows.map Grid.ofRows
private theorem box30328_2_gram228_run128_eq : (box30328_2_gram228_run96.bind (run row30328Orientation.signs 3 0x63b853a771a5)) = box30328_2_gram228_run128 := by decide +kernel

private theorem box30328_2_gram228_run : box30328_2_gram222_right.bind (run row30328Orientation.signs 131 0x63b853a771a5b0736073a172a072b052b3a072a032a0865071306520b21063b8b07360736572a3723172a0726072b052b3a072a032a0865082306520b21063b871a5b07360736572a372a172a0726072b052b3a072a032a086507130b21063b8b376b0736572a37263723172a0726072b05272a032a08650b21063b8b37671a5b0736572a3726372a172a072607272a032a0865063b8b37671a56572a3726372a172a072607272a032a0865063b8b37671a56572a372a172a072607272a032a06370865063b8b3766572a372a072607272a0637032708650a120712063b8b3766572a072607272a0637086506572a072607272a06372a07272a0a0b5b0a5a073807332707230) = box30328_2_gram228_run128 :=
  run_from_eq row30328Orientation.signs 32 99 0x63b853a771a5b0736073a172a072b052b3a072a032a0865071306520b21063b8b07360736572a3723172a0726072b052b3a072a032a0865082306520b21063b871a5b07360736572a372a172a0726072b052b3a072a032a086507130b21063b8b376b0736572a37263723172a0726072b05272a032a08650b21063b8b37671a5b0736572a3726372a172a072607272a032a0865063b8b37671a56572a3726372a172a072607272a032a0865063b8b37671a56572a372a172a072607272a032a06370865063b8b3766572a372a072607272a0637032708650a120712063b8b3766572a072607272a0637086506572a072607272a06372a07272a0a0b5b0a5a073807332707230 box30328_2_gram228_run0_eq (run_from_eq row30328Orientation.signs 32 67 0x63b853a771a5b0736073a172a072b052b3a072a032a0865071306520b21063b8b07360736572a3723172a0726072b052b3a072a032a0865082306520b21063b871a5b07360736572a372a172a0726072b052b3a072a032a086507130b21063b8b376b0736572a37263723172a0726072b05272a032a08650b21063b8b37671a5b0736572a3726372a172a072607272a032a0865063b8b37671a56572a3726372a172a072607272a032a0865063b8b37671a56572a372a172a072607272a032a06370865063b8 box30328_2_gram228_run32_eq (run_from_eq row30328Orientation.signs 32 35 0x63b853a771a5b0736073a172a072b052b3a072a032a0865071306520b21063b8b07360736572a3723172a0726072b052b3a072a032a0865082306520b21063b871a5b07360736572a372a172a0726072b052b3a072a032a086507130b21063b8b376b0736572a37263723172a0726072b05272a032a08650b21063b8b37671a5b0736572a372 box30328_2_gram228_run64_eq (run_from_eq row30328Orientation.signs 32 3 0x63b853a771a5b0736073a172a072b052b3a072a032a0865071306520b21063b8b07360736572a3723172a0726072b052b3a072a032a0865082306520b21063b871a5b0736073 box30328_2_gram228_run96_eq (box30328_2_gram228_run128_eq))))

private def box30328_2_gram228_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_2_gram228_run128 0 0 5 7 (-135273902871945) false).map Grid.toRows)
private def box30328_2_gram228_left : Option (Grid 12) := box30328_2_gram228_leftRows.map Grid.ofRows
private theorem box30328_2_gram228_left_eq : splitChild? row30328Orientation.signs box30328_2_gram228_run128 0 0 5 7 (-135273902871945) false = box30328_2_gram228_left := by decide +kernel

private def box30328_2_gram228_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_2_gram228_run128 0 0 5 7 (-135273902871945) true).map Grid.toRows)
private def box30328_2_gram228_right : Option (Grid 12) := box30328_2_gram228_rightRows.map Grid.ofRows
private theorem box30328_2_gram228_right_eq : splitChild? row30328Orientation.signs box30328_2_gram228_run128 0 0 5 7 (-135273902871945) true = box30328_2_gram228_right := by decide +kernel

private def box30328_2_gram229_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_2_gram228_left.bind (run row30328Orientation.signs 32 0x5320321053763276317671a576856385867565837263a172873261b032a063708250873071306520612063b853b782b680b6b3a571a5ba75b07360738653a372a1723172a072b052b3a072a0637065205320b210))).map Grid.toRows)
private def box30328_2_gram229_run0 : Option (Grid 12) := box30328_2_gram229_run0Rows.map Grid.ofRows
private theorem box30328_2_gram229_run0_eq : (box30328_2_gram228_left.bind (run row30328Orientation.signs 32 0x5320321053763276317671a576856385867565837263a172873261b032a063708250873071306520612063b853b782b680b6b3a571a5ba75b07360738653a372a1723172a072b052b3a072a0637065205320b210)) = box30328_2_gram229_run0 := by decide +kernel

private def box30328_2_gram229_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_2_gram229_run0.bind (run row30328Orientation.signs 10 0x5320321053763276317671a57685638586756583))).map Grid.toRows)
private def box30328_2_gram229_run32 : Option (Grid 12) := box30328_2_gram229_run32Rows.map Grid.ofRows
private theorem box30328_2_gram229_run32_eq : (box30328_2_gram229_run0.bind (run row30328Orientation.signs 10 0x5320321053763276317671a57685638586756583)) = box30328_2_gram229_run32 := by decide +kernel

private theorem box30328_2_gram229_run : box30328_2_gram228_left.bind (run row30328Orientation.signs 42 0x5320321053763276317671a576856385867565837263a172873261b032a063708250873071306520612063b853b782b680b6b3a571a5ba75b07360738653a372a1723172a072b052b3a072a0637065205320b210) = box30328_2_gram229_run32 :=
  run_from_eq row30328Orientation.signs 32 10 0x5320321053763276317671a576856385867565837263a172873261b032a063708250873071306520612063b853b782b680b6b3a571a5ba75b07360738653a372a1723172a072b052b3a072a0637065205320b210 box30328_2_gram229_run0_eq (box30328_2_gram229_run32_eq)

def box30328_2_gram229 : Tree 12 := .close 42 0x5320321053763276317671a576856385867565837263a172873261b032a063708250873071306520612063b853b782b680b6b3a571a5ba75b07360738653a372a1723172a072b052b3a072a0637065205320b210
private theorem box30328_2_gram229_checked : box30328_2_gram229.checkToFrom row30328Orientation.signs (fun _ => false) box30328_2_gram228_left = true :=
  Tree.checkToFrom_close_eq box30328_2_gram229_run (by decide +kernel)

private def box30328_2_gram230_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_2_gram228_right.bind (run row30328Orientation.signs 8 0x763063b8b3a7b3a5ba75865365205320))).map Grid.toRows)
private def box30328_2_gram230_run0 : Option (Grid 12) := box30328_2_gram230_run0Rows.map Grid.ofRows
private theorem box30328_2_gram230_run0_eq : (box30328_2_gram228_right.bind (run row30328Orientation.signs 8 0x763063b8b3a7b3a5ba75865365205320)) = box30328_2_gram230_run0 := by decide +kernel

private theorem box30328_2_gram230_run : box30328_2_gram228_right.bind (run row30328Orientation.signs 8 0x763063b8b3a7b3a5ba75865365205320) = box30328_2_gram230_run0 :=
  box30328_2_gram230_run0_eq

def box30328_2_gram230 : Tree 12 := .close 8 0x763063b8b3a7b3a5ba75865365205320
private theorem box30328_2_gram230_checked : box30328_2_gram230.checkToFrom row30328Orientation.signs (fun _ => false) box30328_2_gram228_right = true :=
  Tree.checkToFrom_close_eq box30328_2_gram230_run (by decide +kernel)

def box30328_2_gram228 : Tree 12 := .split 131 0x63b853a771a5b0736073a172a072b052b3a072a032a0865071306520b21063b8b07360736572a3723172a0726072b052b3a072a032a0865082306520b21063b871a5b07360736572a372a172a0726072b052b3a072a032a086507130b21063b8b376b0736572a37263723172a0726072b05272a032a08650b21063b8b37671a5b0736572a3726372a172a072607272a032a0865063b8b37671a56572a3726372a172a072607272a032a0865063b8b37671a56572a372a172a072607272a032a06370865063b8b3766572a372a072607272a0637032708650a120712063b8b3766572a072607272a0637086506572a072607272a06372a07272a0a0b5b0a5a073807332707230 5 7 (-135273902871945) box30328_2_gram229 box30328_2_gram230
private theorem box30328_2_gram228_checked : box30328_2_gram228.checkToFrom row30328Orientation.signs (fun _ => false) box30328_2_gram222_right = true :=
  Tree.checkToFrom_split_eq box30328_2_gram228_run box30328_2_gram228_left_eq box30328_2_gram228_right_eq box30328_2_gram229_checked box30328_2_gram230_checked

def box30328_2_gram222 : Tree 12 := .split 5 0x3120a0b5b0a5b0522150 0 7 (133219048460435) box30328_2_gram223 box30328_2_gram228
private theorem box30328_2_gram222_checked : box30328_2_gram222.checkToFrom row30328Orientation.signs (fun _ => false) box30328_2_gram221_left = true :=
  Tree.checkToFrom_split_eq box30328_2_gram222_run box30328_2_gram222_left_eq box30328_2_gram222_right_eq box30328_2_gram223_checked box30328_2_gram228_checked

private def box30328_2_gram231_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_2_gram221_right.bind (run row30328Orientation.signs 2 0xa0522150))).map Grid.toRows)
private def box30328_2_gram231_run0 : Option (Grid 12) := box30328_2_gram231_run0Rows.map Grid.ofRows
private theorem box30328_2_gram231_run0_eq : (box30328_2_gram221_right.bind (run row30328Orientation.signs 2 0xa0522150)) = box30328_2_gram231_run0 := by decide +kernel

private theorem box30328_2_gram231_run : box30328_2_gram221_right.bind (run row30328Orientation.signs 2 0xa0522150) = box30328_2_gram231_run0 :=
  box30328_2_gram231_run0_eq

private def box30328_2_gram231_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_2_gram231_run0 0 0 0 7 (133219048460435) false).map Grid.toRows)
private def box30328_2_gram231_left : Option (Grid 12) := box30328_2_gram231_leftRows.map Grid.ofRows
private theorem box30328_2_gram231_left_eq : splitChild? row30328Orientation.signs box30328_2_gram231_run0 0 0 0 7 (133219048460435) false = box30328_2_gram231_left := by decide +kernel

private def box30328_2_gram231_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_2_gram231_run0 0 0 0 7 (133219048460435) true).map Grid.toRows)
private def box30328_2_gram231_right : Option (Grid 12) := box30328_2_gram231_rightRows.map Grid.ofRows
private theorem box30328_2_gram231_right_eq : splitChild? row30328Orientation.signs box30328_2_gram231_run0 0 0 0 7 (133219048460435) true = box30328_2_gram231_right := by decide +kernel

private def box30328_2_gram232_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_2_gram231_left.bind (run row30328Orientation.signs 6 0x6372a07272a03270a07272a0))).map Grid.toRows)
private def box30328_2_gram232_run0 : Option (Grid 12) := box30328_2_gram232_run0Rows.map Grid.ofRows
private theorem box30328_2_gram232_run0_eq : (box30328_2_gram231_left.bind (run row30328Orientation.signs 6 0x6372a07272a03270a07272a0)) = box30328_2_gram232_run0 := by decide +kernel

private theorem box30328_2_gram232_run : box30328_2_gram231_left.bind (run row30328Orientation.signs 6 0x6372a07272a03270a07272a0) = box30328_2_gram232_run0 :=
  box30328_2_gram232_run0_eq

private def box30328_2_gram232_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_2_gram232_run0 0 0 5 7 (-135273902871945) false).map Grid.toRows)
private def box30328_2_gram232_left : Option (Grid 12) := box30328_2_gram232_leftRows.map Grid.ofRows
private theorem box30328_2_gram232_left_eq : splitChild? row30328Orientation.signs box30328_2_gram232_run0 0 0 5 7 (-135273902871945) false = box30328_2_gram232_left := by decide +kernel

private def box30328_2_gram232_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_2_gram232_run0 0 0 5 7 (-135273902871945) true).map Grid.toRows)
private def box30328_2_gram232_right : Option (Grid 12) := box30328_2_gram232_rightRows.map Grid.ofRows
private theorem box30328_2_gram232_right_eq : splitChild? row30328Orientation.signs box30328_2_gram232_run0 0 0 5 7 (-135273902871945) true = box30328_2_gram232_right := by decide +kernel

private def box30328_2_gram233_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_2_gram232_left.bind (run row30328Orientation.signs 32 0x63b8a072a05186a072a0a1758073a8538753a253a672a051a8b0713053103210a8b7a3b753b7a0b5a175b073807387536072b052a1b0b2a072a0b37031707130b310531053b771a5b0733172b052a051a1b0b3a0b2a072a032a0713072b5a0b571a5b073a3723172b052a051a1b0b3a0b2a072a032a072b5a0b571a5b073a372b052a051a1b0b3a0b2a072a032a0a0b5b073a372b052b3a0b2a072a032a0a0b5b073a372b052b3a0b2a072a032a0a0b5b073b3a2a372b052b2a072a032a0a0b5a372b052b2a072a032a0a0b5a372b05272a03270b2a5b0a5ba75a07272a0))).map Grid.toRows)
private def box30328_2_gram233_run0 : Option (Grid 12) := box30328_2_gram233_run0Rows.map Grid.ofRows
private theorem box30328_2_gram233_run0_eq : (box30328_2_gram232_left.bind (run row30328Orientation.signs 32 0x63b8a072a05186a072a0a1758073a8538753a253a672a051a8b0713053103210a8b7a3b753b7a0b5a175b073807387536072b052a1b0b2a072a0b37031707130b310531053b771a5b0733172b052a051a1b0b3a0b2a072a032a0713072b5a0b571a5b073a3723172b052a051a1b0b3a0b2a072a032a072b5a0b571a5b073a372b052a051a1b0b3a0b2a072a032a0a0b5b073a372b052b3a0b2a072a032a0a0b5b073a372b052b3a0b2a072a032a0a0b5b073b3a2a372b052b2a072a032a0a0b5a372b052b2a072a032a0a0b5a372b05272a03270b2a5b0a5ba75a07272a0)) = box30328_2_gram233_run0 := by decide +kernel

private def box30328_2_gram233_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_2_gram233_run0.bind (run row30328Orientation.signs 32 0x63b8a072a05186a072a0a1758073a8538753a253a672a051a8b0713053103210a8b7a3b753b7a0b5a175b073807387536072b052a1b0b2a072a0b37031707130b310531053b771a5b0733172b052a051a1b0b3a0b2a072a032a0713072b5a0b571a5b073a3723172b052a051a1b0b3a0b2a072a032a072b5a0b571a5b073a372b052a051a1b0b3a0b2a072a032a0a0b5b073a372b052b3a0b2a072a032a0))).map Grid.toRows)
private def box30328_2_gram233_run32 : Option (Grid 12) := box30328_2_gram233_run32Rows.map Grid.ofRows
private theorem box30328_2_gram233_run32_eq : (box30328_2_gram233_run0.bind (run row30328Orientation.signs 32 0x63b8a072a05186a072a0a1758073a8538753a253a672a051a8b0713053103210a8b7a3b753b7a0b5a175b073807387536072b052a1b0b2a072a0b37031707130b310531053b771a5b0733172b052a051a1b0b3a0b2a072a032a0713072b5a0b571a5b073a3723172b052a051a1b0b3a0b2a072a032a072b5a0b571a5b073a372b052a051a1b0b3a0b2a072a032a0a0b5b073a372b052b3a0b2a072a032a0)) = box30328_2_gram233_run32 := by decide +kernel

private def box30328_2_gram233_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_2_gram233_run32.bind (run row30328Orientation.signs 32 0x63b8a072a05186a072a0a1758073a8538753a253a672a051a8b0713053103210a8b7a3b753b7a0b5a175b073807387536072b052a1b0b2a072a0b37031707130b310531053b771a5b0733172b052a051a1b0b3a0b2a072a032a0713072b5))).map Grid.toRows)
private def box30328_2_gram233_run64 : Option (Grid 12) := box30328_2_gram233_run64Rows.map Grid.ofRows
private theorem box30328_2_gram233_run64_eq : (box30328_2_gram233_run32.bind (run row30328Orientation.signs 32 0x63b8a072a05186a072a0a1758073a8538753a253a672a051a8b0713053103210a8b7a3b753b7a0b5a175b073807387536072b052a1b0b2a072a0b37031707130b310531053b771a5b0733172b052a051a1b0b3a0b2a072a032a0713072b5)) = box30328_2_gram233_run64 := by decide +kernel

private def box30328_2_gram233_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_2_gram233_run64.bind (run row30328Orientation.signs 15 0x63b8a072a05186a072a0a1758073a8538753a253a672a051a8b071305310))).map Grid.toRows)
private def box30328_2_gram233_run96 : Option (Grid 12) := box30328_2_gram233_run96Rows.map Grid.ofRows
private theorem box30328_2_gram233_run96_eq : (box30328_2_gram233_run64.bind (run row30328Orientation.signs 15 0x63b8a072a05186a072a0a1758073a8538753a253a672a051a8b071305310)) = box30328_2_gram233_run96 := by decide +kernel

private theorem box30328_2_gram233_run : box30328_2_gram232_left.bind (run row30328Orientation.signs 111 0x63b8a072a05186a072a0a1758073a8538753a253a672a051a8b0713053103210a8b7a3b753b7a0b5a175b073807387536072b052a1b0b2a072a0b37031707130b310531053b771a5b0733172b052a051a1b0b3a0b2a072a032a0713072b5a0b571a5b073a3723172b052a051a1b0b3a0b2a072a032a072b5a0b571a5b073a372b052a051a1b0b3a0b2a072a032a0a0b5b073a372b052b3a0b2a072a032a0a0b5b073a372b052b3a0b2a072a032a0a0b5b073b3a2a372b052b2a072a032a0a0b5a372b052b2a072a032a0a0b5a372b05272a03270b2a5b0a5ba75a07272a0) = box30328_2_gram233_run96 :=
  run_from_eq row30328Orientation.signs 32 79 0x63b8a072a05186a072a0a1758073a8538753a253a672a051a8b0713053103210a8b7a3b753b7a0b5a175b073807387536072b052a1b0b2a072a0b37031707130b310531053b771a5b0733172b052a051a1b0b3a0b2a072a032a0713072b5a0b571a5b073a3723172b052a051a1b0b3a0b2a072a032a072b5a0b571a5b073a372b052a051a1b0b3a0b2a072a032a0a0b5b073a372b052b3a0b2a072a032a0a0b5b073a372b052b3a0b2a072a032a0a0b5b073b3a2a372b052b2a072a032a0a0b5a372b052b2a072a032a0a0b5a372b05272a03270b2a5b0a5ba75a07272a0 box30328_2_gram233_run0_eq (run_from_eq row30328Orientation.signs 32 47 0x63b8a072a05186a072a0a1758073a8538753a253a672a051a8b0713053103210a8b7a3b753b7a0b5a175b073807387536072b052a1b0b2a072a0b37031707130b310531053b771a5b0733172b052a051a1b0b3a0b2a072a032a0713072b5a0b571a5b073a3723172b052a051a1b0b3a0b2a072a032a072b5a0b571a5b073a372b052a051a1b0b3a0b2a072a032a0a0b5b073a372b052b3a0b2a072a032a0 box30328_2_gram233_run32_eq (run_from_eq row30328Orientation.signs 32 15 0x63b8a072a05186a072a0a1758073a8538753a253a672a051a8b0713053103210a8b7a3b753b7a0b5a175b073807387536072b052a1b0b2a072a0b37031707130b310531053b771a5b0733172b052a051a1b0b3a0b2a072a032a0713072b5 box30328_2_gram233_run64_eq (box30328_2_gram233_run96_eq)))

private def box30328_2_gram233_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_2_gram233_run96 0 0 0 5 (145072879883514) false).map Grid.toRows)
private def box30328_2_gram233_left : Option (Grid 12) := box30328_2_gram233_leftRows.map Grid.ofRows
private theorem box30328_2_gram233_left_eq : splitChild? row30328Orientation.signs box30328_2_gram233_run96 0 0 0 5 (145072879883514) false = box30328_2_gram233_left := by decide +kernel

private def box30328_2_gram233_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_2_gram233_run96 0 0 0 5 (145072879883514) true).map Grid.toRows)
private def box30328_2_gram233_right : Option (Grid 12) := box30328_2_gram233_rightRows.map Grid.ofRows
private theorem box30328_2_gram233_right_eq : splitChild? row30328Orientation.signs box30328_2_gram233_run96 0 0 0 5 (145072879883514) true = box30328_2_gram233_right := by decide +kernel

private def box30328_2_gram234_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_2_gram233_left.bind (run row30328Orientation.signs 6 0x605265836073637272a05310))).map Grid.toRows)
private def box30328_2_gram234_run0 : Option (Grid 12) := box30328_2_gram234_run0Rows.map Grid.ofRows
private theorem box30328_2_gram234_run0_eq : (box30328_2_gram233_left.bind (run row30328Orientation.signs 6 0x605265836073637272a05310)) = box30328_2_gram234_run0 := by decide +kernel

private theorem box30328_2_gram234_run : box30328_2_gram233_left.bind (run row30328Orientation.signs 6 0x605265836073637272a05310) = box30328_2_gram234_run0 :=
  box30328_2_gram234_run0_eq

def box30328_2_gram234 : Tree 12 := .close 6 0x605265836073637272a05310
private theorem box30328_2_gram234_checked : box30328_2_gram234.checkToFrom row30328Orientation.signs (fun _ => false) box30328_2_gram233_left = true :=
  Tree.checkToFrom_close_eq box30328_2_gram234_run (by decide +kernel)

private def box30328_2_gram235_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_2_gram233_right.bind (run row30328Orientation.signs 5 0x605265836073637265b0))).map Grid.toRows)
private def box30328_2_gram235_run0 : Option (Grid 12) := box30328_2_gram235_run0Rows.map Grid.ofRows
private theorem box30328_2_gram235_run0_eq : (box30328_2_gram233_right.bind (run row30328Orientation.signs 5 0x605265836073637265b0)) = box30328_2_gram235_run0 := by decide +kernel

private theorem box30328_2_gram235_run : box30328_2_gram233_right.bind (run row30328Orientation.signs 5 0x605265836073637265b0) = box30328_2_gram235_run0 :=
  box30328_2_gram235_run0_eq

def box30328_2_gram235 : Tree 12 := .close 5 0x605265836073637265b0
private theorem box30328_2_gram235_checked : box30328_2_gram235.checkToFrom row30328Orientation.signs (fun _ => false) box30328_2_gram233_right = true :=
  Tree.checkToFrom_close_eq box30328_2_gram235_run (by decide +kernel)

def box30328_2_gram233 : Tree 12 := .split 111 0x63b8a072a05186a072a0a1758073a8538753a253a672a051a8b0713053103210a8b7a3b753b7a0b5a175b073807387536072b052a1b0b2a072a0b37031707130b310531053b771a5b0733172b052a051a1b0b3a0b2a072a032a0713072b5a0b571a5b073a3723172b052a051a1b0b3a0b2a072a032a072b5a0b571a5b073a372b052a051a1b0b3a0b2a072a032a0a0b5b073a372b052b3a0b2a072a032a0a0b5b073a372b052b3a0b2a072a032a0a0b5b073b3a2a372b052b2a072a032a0a0b5a372b052b2a072a032a0a0b5a372b05272a03270b2a5b0a5ba75a07272a0 0 5 (145072879883514) box30328_2_gram234 box30328_2_gram235
private theorem box30328_2_gram233_checked : box30328_2_gram233.checkToFrom row30328Orientation.signs (fun _ => false) box30328_2_gram232_left = true :=
  Tree.checkToFrom_split_eq box30328_2_gram233_run box30328_2_gram233_left_eq box30328_2_gram233_right_eq box30328_2_gram234_checked box30328_2_gram235_checked

private def box30328_2_gram236_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_2_gram232_right.bind (run row30328Orientation.signs 32 0x82b68673b0733270b21063b8b3768673b073805272a0823063b882b6b376a0b586733270b21063b8b376867363b8b376867363b88673b073b05263b8b376867363b8b2a7b37663b8b37672a0867063708073a072605272a065b765a7b3a787b5ba75))).map Grid.toRows)
private def box30328_2_gram236_run0 : Option (Grid 12) := box30328_2_gram236_run0Rows.map Grid.ofRows
private theorem box30328_2_gram236_run0_eq : (box30328_2_gram232_right.bind (run row30328Orientation.signs 32 0x82b68673b0733270b21063b8b3768673b073805272a0823063b882b6b376a0b586733270b21063b8b376867363b8b376867363b88673b073b05263b8b376867363b8b2a7b37663b8b37672a0867063708073a072605272a065b765a7b3a787b5ba75)) = box30328_2_gram236_run0 := by decide +kernel

private def box30328_2_gram236_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_2_gram236_run0.bind (run row30328Orientation.signs 17 0x82b68673b0733270b21063b8b3768673b073805272a0823063b882b6b376a0b58673))).map Grid.toRows)
private def box30328_2_gram236_run32 : Option (Grid 12) := box30328_2_gram236_run32Rows.map Grid.ofRows
private theorem box30328_2_gram236_run32_eq : (box30328_2_gram236_run0.bind (run row30328Orientation.signs 17 0x82b68673b0733270b21063b8b3768673b073805272a0823063b882b6b376a0b58673)) = box30328_2_gram236_run32 := by decide +kernel

private theorem box30328_2_gram236_run : box30328_2_gram232_right.bind (run row30328Orientation.signs 49 0x82b68673b0733270b21063b8b3768673b073805272a0823063b882b6b376a0b586733270b21063b8b376867363b8b376867363b88673b073b05263b8b376867363b8b2a7b37663b8b37672a0867063708073a072605272a065b765a7b3a787b5ba75) = box30328_2_gram236_run32 :=
  run_from_eq row30328Orientation.signs 32 17 0x82b68673b0733270b21063b8b3768673b073805272a0823063b882b6b376a0b586733270b21063b8b376867363b8b376867363b88673b073b05263b8b376867363b8b2a7b37663b8b37672a0867063708073a072605272a065b765a7b3a787b5ba75 box30328_2_gram236_run0_eq (box30328_2_gram236_run32_eq)

private def box30328_2_gram236_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_2_gram236_run32 0 0 0 5 (145072879883514) false).map Grid.toRows)
private def box30328_2_gram236_left : Option (Grid 12) := box30328_2_gram236_leftRows.map Grid.ofRows
private theorem box30328_2_gram236_left_eq : splitChild? row30328Orientation.signs box30328_2_gram236_run32 0 0 0 5 (145072879883514) false = box30328_2_gram236_left := by decide +kernel

private def box30328_2_gram236_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_2_gram236_run32 0 0 0 5 (145072879883514) true).map Grid.toRows)
private def box30328_2_gram236_right : Option (Grid 12) := box30328_2_gram236_rightRows.map Grid.ofRows
private theorem box30328_2_gram236_right_eq : splitChild? row30328Orientation.signs box30328_2_gram236_run32 0 0 0 5 (145072879883514) true = box30328_2_gram236_right := by decide +kernel

private def box30328_2_gram237_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_2_gram236_left.bind (run row30328Orientation.signs 32 0x853232a0a3b753b782b686536572a051b3a0b2a072a086506520a120531063b853b7a0b7a2b58673607331a2a372b052a051a1b0b3a072a032a087303120b21063b8a3b7a0b7b376b0528052865082502150b210))).map Grid.toRows)
private def box30328_2_gram237_run0 : Option (Grid 12) := box30328_2_gram237_run0Rows.map Grid.ofRows
private theorem box30328_2_gram237_run0_eq : (box30328_2_gram236_left.bind (run row30328Orientation.signs 32 0x853232a0a3b753b782b686536572a051b3a0b2a072a086506520a120531063b853b7a0b7a2b58673607331a2a372b052a051a1b0b3a072a032a087303120b21063b8a3b7a0b7b376b0528052865082502150b210)) = box30328_2_gram237_run0 := by decide +kernel

private def box30328_2_gram237_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_2_gram237_run0.bind (run row30328Orientation.signs 10 0x853232a0a3b753b782b686536572a051b3a0b2a0))).map Grid.toRows)
private def box30328_2_gram237_run32 : Option (Grid 12) := box30328_2_gram237_run32Rows.map Grid.ofRows
private theorem box30328_2_gram237_run32_eq : (box30328_2_gram237_run0.bind (run row30328Orientation.signs 10 0x853232a0a3b753b782b686536572a051b3a0b2a0)) = box30328_2_gram237_run32 := by decide +kernel

private theorem box30328_2_gram237_run : box30328_2_gram236_left.bind (run row30328Orientation.signs 42 0x853232a0a3b753b782b686536572a051b3a0b2a072a086506520a120531063b853b7a0b7a2b58673607331a2a372b052a051a1b0b3a072a032a087303120b21063b8a3b7a0b7b376b0528052865082502150b210) = box30328_2_gram237_run32 :=
  run_from_eq row30328Orientation.signs 32 10 0x853232a0a3b753b782b686536572a051b3a0b2a072a086506520a120531063b853b7a0b7a2b58673607331a2a372b052a051a1b0b3a072a032a087303120b21063b8a3b7a0b7b376b0528052865082502150b210 box30328_2_gram237_run0_eq (box30328_2_gram237_run32_eq)

def box30328_2_gram237 : Tree 12 := .close 42 0x853232a0a3b753b782b686536572a051b3a0b2a072a086506520a120531063b853b7a0b7a2b58673607331a2a372b052a051a1b0b3a072a032a087303120b21063b8a3b7a0b7b376b0528052865082502150b210
private theorem box30328_2_gram237_checked : box30328_2_gram237.checkToFrom row30328Orientation.signs (fun _ => false) box30328_2_gram236_left = true :=
  Tree.checkToFrom_close_eq box30328_2_gram237_run (by decide +kernel)

private def box30328_2_gram238_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_2_gram236_right.bind (run row30328Orientation.signs 21 0x87527260873082b660738052b2a063b882b6b376a0b5b052867063708730b21080526052825021508230))).map Grid.toRows)
private def box30328_2_gram238_run0 : Option (Grid 12) := box30328_2_gram238_run0Rows.map Grid.ofRows
private theorem box30328_2_gram238_run0_eq : (box30328_2_gram236_right.bind (run row30328Orientation.signs 21 0x87527260873082b660738052b2a063b882b6b376a0b5b052867063708730b21080526052825021508230)) = box30328_2_gram238_run0 := by decide +kernel

private theorem box30328_2_gram238_run : box30328_2_gram236_right.bind (run row30328Orientation.signs 21 0x87527260873082b660738052b2a063b882b6b376a0b5b052867063708730b21080526052825021508230) = box30328_2_gram238_run0 :=
  box30328_2_gram238_run0_eq

def box30328_2_gram238 : Tree 12 := .close 21 0x87527260873082b660738052b2a063b882b6b376a0b5b052867063708730b21080526052825021508230
private theorem box30328_2_gram238_checked : box30328_2_gram238.checkToFrom row30328Orientation.signs (fun _ => false) box30328_2_gram236_right = true :=
  Tree.checkToFrom_close_eq box30328_2_gram238_run (by decide +kernel)

def box30328_2_gram236 : Tree 12 := .split 49 0x82b68673b0733270b21063b8b3768673b073805272a0823063b882b6b376a0b586733270b21063b8b376867363b8b376867363b88673b073b05263b8b376867363b8b2a7b37663b8b37672a0867063708073a072605272a065b765a7b3a787b5ba75 0 5 (145072879883514) box30328_2_gram237 box30328_2_gram238
private theorem box30328_2_gram236_checked : box30328_2_gram236.checkToFrom row30328Orientation.signs (fun _ => false) box30328_2_gram232_right = true :=
  Tree.checkToFrom_split_eq box30328_2_gram236_run box30328_2_gram236_left_eq box30328_2_gram236_right_eq box30328_2_gram237_checked box30328_2_gram238_checked

def box30328_2_gram232 : Tree 12 := .split 6 0x6372a07272a03270a07272a0 5 7 (-135273902871945) box30328_2_gram233 box30328_2_gram236
private theorem box30328_2_gram232_checked : box30328_2_gram232.checkToFrom row30328Orientation.signs (fun _ => false) box30328_2_gram231_left = true :=
  Tree.checkToFrom_split_eq box30328_2_gram232_run box30328_2_gram232_left_eq box30328_2_gram232_right_eq box30328_2_gram233_checked box30328_2_gram236_checked

private def box30328_2_gram239_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_2_gram231_right.bind (run row30328Orientation.signs 32 0x53a771a5a372a1723172a07232a0713071a5a372a172317272a032a0713071a5a372a1723172a072713071a5a172317272a032a0713071a5a372a1723172a07272a032a0713071a5a372a1723172a07272a071303172a07272a032707120a07272a0a07272a0a120a07380737230))).map Grid.toRows)
private def box30328_2_gram239_run0 : Option (Grid 12) := box30328_2_gram239_run0Rows.map Grid.ofRows
private theorem box30328_2_gram239_run0_eq : (box30328_2_gram231_right.bind (run row30328Orientation.signs 32 0x53a771a5a372a1723172a07232a0713071a5a372a172317272a032a0713071a5a372a1723172a072713071a5a172317272a032a0713071a5a372a1723172a07272a032a0713071a5a372a1723172a07272a071303172a07272a032707120a07272a0a07272a0a120a07380737230)) = box30328_2_gram239_run0 := by decide +kernel

private def box30328_2_gram239_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_2_gram239_run0.bind (run row30328Orientation.signs 23 0x53a771a5a372a1723172a07232a0713071a5a372a172317272a032a0713071a5a372a1723172a072713071a5a172))).map Grid.toRows)
private def box30328_2_gram239_run32 : Option (Grid 12) := box30328_2_gram239_run32Rows.map Grid.ofRows
private theorem box30328_2_gram239_run32_eq : (box30328_2_gram239_run0.bind (run row30328Orientation.signs 23 0x53a771a5a372a1723172a07232a0713071a5a372a172317272a032a0713071a5a372a1723172a072713071a5a172)) = box30328_2_gram239_run32 := by decide +kernel

private theorem box30328_2_gram239_run : box30328_2_gram231_right.bind (run row30328Orientation.signs 55 0x53a771a5a372a1723172a07232a0713071a5a372a172317272a032a0713071a5a372a1723172a072713071a5a172317272a032a0713071a5a372a1723172a07272a032a0713071a5a372a1723172a07272a071303172a07272a032707120a07272a0a07272a0a120a07380737230) = box30328_2_gram239_run32 :=
  run_from_eq row30328Orientation.signs 32 23 0x53a771a5a372a1723172a07232a0713071a5a372a172317272a032a0713071a5a372a1723172a072713071a5a172317272a032a0713071a5a372a1723172a07272a032a0713071a5a372a1723172a07272a071303172a07272a032707120a07272a0a07272a0a120a07380737230 box30328_2_gram239_run0_eq (box30328_2_gram239_run32_eq)

private def box30328_2_gram239_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_2_gram239_run32 0 0 5 7 (-135273902871945) false).map Grid.toRows)
private def box30328_2_gram239_left : Option (Grid 12) := box30328_2_gram239_leftRows.map Grid.ofRows
private theorem box30328_2_gram239_left_eq : splitChild? row30328Orientation.signs box30328_2_gram239_run32 0 0 5 7 (-135273902871945) false = box30328_2_gram239_left := by decide +kernel

private def box30328_2_gram239_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_2_gram239_run32 0 0 5 7 (-135273902871945) true).map Grid.toRows)
private def box30328_2_gram239_right : Option (Grid 12) := box30328_2_gram239_rightRows.map Grid.ofRows
private theorem box30328_2_gram239_right_eq : splitChild? row30328Orientation.signs box30328_2_gram239_run32 0 0 5 7 (-135273902871945) true = box30328_2_gram239_right := by decide +kernel

private def box30328_2_gram240_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_2_gram239_left.bind (run row30328Orientation.signs 32 0x82b7b28672868276726382536372873287b086b032a08670873063b853b782b680b6a0b5b07380738753a253a372b0526052b3a0b2a072a032a08650825082306520531053b7a0b5b3a26572a3723172b052605286a0b2a072a032a0a8b7b2a7a0b571a5b0a5ba75a853a6726572a3726072b052b27172a032a071305310))).map Grid.toRows)
private def box30328_2_gram240_run0 : Option (Grid 12) := box30328_2_gram240_run0Rows.map Grid.ofRows
private theorem box30328_2_gram240_run0_eq : (box30328_2_gram239_left.bind (run row30328Orientation.signs 32 0x82b7b28672868276726382536372873287b086b032a08670873063b853b782b680b6a0b5b07380738753a253a372b0526052b3a0b2a072a032a08650825082306520531053b7a0b5b3a26572a3723172b052605286a0b2a072a032a0a8b7b2a7a0b571a5b0a5ba75a853a6726572a3726072b052b27172a032a071305310)) = box30328_2_gram240_run0 := by decide +kernel

private def box30328_2_gram240_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_2_gram240_run0.bind (run row30328Orientation.signs 31 0x82b7b28672868276726382536372873287b086b032a08670873063b853b782b680b6a0b5b07380738753a253a372b0526052b3a0b2a072a032a086508250))).map Grid.toRows)
private def box30328_2_gram240_run32 : Option (Grid 12) := box30328_2_gram240_run32Rows.map Grid.ofRows
private theorem box30328_2_gram240_run32_eq : (box30328_2_gram240_run0.bind (run row30328Orientation.signs 31 0x82b7b28672868276726382536372873287b086b032a08670873063b853b782b680b6a0b5b07380738753a253a372b0526052b3a0b2a072a032a086508250)) = box30328_2_gram240_run32 := by decide +kernel

private theorem box30328_2_gram240_run : box30328_2_gram239_left.bind (run row30328Orientation.signs 63 0x82b7b28672868276726382536372873287b086b032a08670873063b853b782b680b6a0b5b07380738753a253a372b0526052b3a0b2a072a032a08650825082306520531053b7a0b5b3a26572a3723172b052605286a0b2a072a032a0a8b7b2a7a0b571a5b0a5ba75a853a6726572a3726072b052b27172a032a071305310) = box30328_2_gram240_run32 :=
  run_from_eq row30328Orientation.signs 32 31 0x82b7b28672868276726382536372873287b086b032a08670873063b853b782b680b6a0b5b07380738753a253a372b0526052b3a0b2a072a032a08650825082306520531053b7a0b5b3a26572a3723172b052605286a0b2a072a032a0a8b7b2a7a0b571a5b0a5ba75a853a6726572a3726072b052b27172a032a071305310 box30328_2_gram240_run0_eq (box30328_2_gram240_run32_eq)

def box30328_2_gram240 : Tree 12 := .close 63 0x82b7b28672868276726382536372873287b086b032a08670873063b853b782b680b6a0b5b07380738753a253a372b0526052b3a0b2a072a032a08650825082306520531053b7a0b5b3a26572a3723172b052605286a0b2a072a032a0a8b7b2a7a0b571a5b0a5ba75a853a6726572a3726072b052b27172a032a071305310
private theorem box30328_2_gram240_checked : box30328_2_gram240.checkToFrom row30328Orientation.signs (fun _ => false) box30328_2_gram239_left = true :=
  Tree.checkToFrom_close_eq box30328_2_gram240_run (by decide +kernel)

private def box30328_2_gram241_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_2_gram239_right.bind (run row30328Orientation.signs 26 0x763063b860b880b6b3a58675b073807387536072b052b2715310a3b753b731b765a7b3a787b5b3a5b1a571a5ba75a17271305310))).map Grid.toRows)
private def box30328_2_gram241_run0 : Option (Grid 12) := box30328_2_gram241_run0Rows.map Grid.ofRows
private theorem box30328_2_gram241_run0_eq : (box30328_2_gram239_right.bind (run row30328Orientation.signs 26 0x763063b860b880b6b3a58675b073807387536072b052b2715310a3b753b731b765a7b3a787b5b3a5b1a571a5ba75a17271305310)) = box30328_2_gram241_run0 := by decide +kernel

private theorem box30328_2_gram241_run : box30328_2_gram239_right.bind (run row30328Orientation.signs 26 0x763063b860b880b6b3a58675b073807387536072b052b2715310a3b753b731b765a7b3a787b5b3a5b1a571a5ba75a17271305310) = box30328_2_gram241_run0 :=
  box30328_2_gram241_run0_eq

def box30328_2_gram241 : Tree 12 := .close 26 0x763063b860b880b6b3a58675b073807387536072b052b2715310a3b753b731b765a7b3a787b5b3a5b1a571a5ba75a17271305310
private theorem box30328_2_gram241_checked : box30328_2_gram241.checkToFrom row30328Orientation.signs (fun _ => false) box30328_2_gram239_right = true :=
  Tree.checkToFrom_close_eq box30328_2_gram241_run (by decide +kernel)

def box30328_2_gram239 : Tree 12 := .split 55 0x53a771a5a372a1723172a07232a0713071a5a372a172317272a032a0713071a5a372a1723172a072713071a5a172317272a032a0713071a5a372a1723172a07272a032a0713071a5a372a1723172a07272a071303172a07272a032707120a07272a0a07272a0a120a07380737230 5 7 (-135273902871945) box30328_2_gram240 box30328_2_gram241
private theorem box30328_2_gram239_checked : box30328_2_gram239.checkToFrom row30328Orientation.signs (fun _ => false) box30328_2_gram231_right = true :=
  Tree.checkToFrom_split_eq box30328_2_gram239_run box30328_2_gram239_left_eq box30328_2_gram239_right_eq box30328_2_gram240_checked box30328_2_gram241_checked

def box30328_2_gram231 : Tree 12 := .split 2 0xa0522150 0 7 (133219048460435) box30328_2_gram232 box30328_2_gram239
private theorem box30328_2_gram231_checked : box30328_2_gram231.checkToFrom row30328Orientation.signs (fun _ => false) box30328_2_gram221_right = true :=
  Tree.checkToFrom_split_eq box30328_2_gram231_run box30328_2_gram231_left_eq box30328_2_gram231_right_eq box30328_2_gram232_checked box30328_2_gram239_checked

def box30328_2_gram221 : Tree 12 := .split 1 0xba75 0 5 (133219048460435) box30328_2_gram222 box30328_2_gram231
theorem box30328_2_gram221_checked : box30328_2_gram221.checkToFrom row30328Orientation.signs (fun _ => false) box30328_2_gram207_right = true :=
  Tree.checkToFrom_split_eq box30328_2_gram221_run box30328_2_gram221_left_eq box30328_2_gram221_right_eq box30328_2_gram222_checked box30328_2_gram231_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
