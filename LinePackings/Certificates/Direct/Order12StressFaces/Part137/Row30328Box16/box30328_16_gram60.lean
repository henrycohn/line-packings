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
private def box30328_16_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram59_left.bind (run row30328Orientation.signs 3 0xb2a572a5ba75))).map Grid.toRows)
private def box30328_16_gram60_run0 : Option (Grid 12) := box30328_16_gram60_run0Rows.map Grid.ofRows
private theorem box30328_16_gram60_run0_eq : (box30328_16_gram59_left.bind (run row30328Orientation.signs 3 0xb2a572a5ba75)) = box30328_16_gram60_run0 := by decide +kernel

private theorem box30328_16_gram60_run : box30328_16_gram59_left.bind (run row30328Orientation.signs 3 0xb2a572a5ba75) = box30328_16_gram60_run0 :=
  box30328_16_gram60_run0_eq

private def box30328_16_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_16_gram60_run0 0 0 0 5 (91492429629098) false).map Grid.toRows)
private def box30328_16_gram60_left : Option (Grid 12) := box30328_16_gram60_leftRows.map Grid.ofRows
private theorem box30328_16_gram60_left_eq : splitChild? row30328Orientation.signs box30328_16_gram60_run0 0 0 0 5 (91492429629098) false = box30328_16_gram60_left := by decide +kernel

private def box30328_16_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_16_gram60_run0 0 0 0 5 (91492429629098) true).map Grid.toRows)
private def box30328_16_gram60_right : Option (Grid 12) := box30328_16_gram60_rightRows.map Grid.ofRows
private theorem box30328_16_gram60_right_eq : splitChild? row30328Orientation.signs box30328_16_gram60_run0 0 0 0 5 (91492429629098) true = box30328_16_gram60_right := by decide +kernel

private def box30328_16_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram60_left.bind (run row30328Orientation.signs 1 0x2150))).map Grid.toRows)
private def box30328_16_gram61_run0 : Option (Grid 12) := box30328_16_gram61_run0Rows.map Grid.ofRows
private theorem box30328_16_gram61_run0_eq : (box30328_16_gram60_left.bind (run row30328Orientation.signs 1 0x2150)) = box30328_16_gram61_run0 := by decide +kernel

private theorem box30328_16_gram61_run : box30328_16_gram60_left.bind (run row30328Orientation.signs 1 0x2150) = box30328_16_gram61_run0 :=
  box30328_16_gram61_run0_eq

private def box30328_16_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_16_gram61_run0 0 0 0 7 (137666693116435) false).map Grid.toRows)
private def box30328_16_gram61_left : Option (Grid 12) := box30328_16_gram61_leftRows.map Grid.ofRows
private theorem box30328_16_gram61_left_eq : splitChild? row30328Orientation.signs box30328_16_gram61_run0 0 0 0 7 (137666693116435) false = box30328_16_gram61_left := by decide +kernel

private def box30328_16_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_16_gram61_run0 0 0 0 7 (137666693116435) true).map Grid.toRows)
private def box30328_16_gram61_right : Option (Grid 12) := box30328_16_gram61_rightRows.map Grid.ofRows
private theorem box30328_16_gram61_right_eq : splitChild? row30328Orientation.signs box30328_16_gram61_run0 0 0 0 7 (137666693116435) true = box30328_16_gram61_right := by decide +kernel

private theorem box30328_16_gram62_run : box30328_16_gram61_left.bind (run row30328Orientation.signs 0 0x0) = box30328_16_gram61_left :=
  run_from_zero row30328Orientation.signs 0 box30328_16_gram61_left

private def box30328_16_gram62_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_16_gram61_left 0 0 5 7 (-185323202973695) false).map Grid.toRows)
private def box30328_16_gram62_left : Option (Grid 12) := box30328_16_gram62_leftRows.map Grid.ofRows
private theorem box30328_16_gram62_left_eq : splitChild? row30328Orientation.signs box30328_16_gram61_left 0 0 5 7 (-185323202973695) false = box30328_16_gram62_left := by decide +kernel

private def box30328_16_gram62_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_16_gram61_left 0 0 5 7 (-185323202973695) true).map Grid.toRows)
private def box30328_16_gram62_right : Option (Grid 12) := box30328_16_gram62_rightRows.map Grid.ofRows
private theorem box30328_16_gram62_right_eq : splitChild? row30328Orientation.signs box30328_16_gram61_left 0 0 5 7 (-185323202973695) true = box30328_16_gram62_right := by decide +kernel

private def box30328_16_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram62_left.bind (run row30328Orientation.signs 32 0x31203210327672636372763231503120321063b853b731a58653a372637265b0a1b0b3a053203120321063b853b731b772b571a5b073b052b3a086503120b210b073b3a26572a372a0726072b0523270712072b5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_16_gram63_run0 : Option (Grid 12) := box30328_16_gram63_run0Rows.map Grid.ofRows
private theorem box30328_16_gram63_run0_eq : (box30328_16_gram62_left.bind (run row30328Orientation.signs 32 0x31203210327672636372763231503120321063b853b731a58653a372637265b0a1b0b3a053203120321063b853b731b772b571a5b073b052b3a086503120b210b073b3a26572a372a0726072b0523270712072b5a1b5b2a5ba75)) = box30328_16_gram63_run0 := by decide +kernel

private def box30328_16_gram63_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram63_run0.bind (run row30328Orientation.signs 13 0x31203210327672636372763231503120321063b853b731a58653))).map Grid.toRows)
private def box30328_16_gram63_run32 : Option (Grid 12) := box30328_16_gram63_run32Rows.map Grid.ofRows
private theorem box30328_16_gram63_run32_eq : (box30328_16_gram63_run0.bind (run row30328Orientation.signs 13 0x31203210327672636372763231503120321063b853b731a58653)) = box30328_16_gram63_run32 := by decide +kernel

private theorem box30328_16_gram63_run : box30328_16_gram62_left.bind (run row30328Orientation.signs 45 0x31203210327672636372763231503120321063b853b731a58653a372637265b0a1b0b3a053203120321063b853b731b772b571a5b073b052b3a086503120b210b073b3a26572a372a0726072b0523270712072b5a1b5b2a5ba75) = box30328_16_gram63_run32 :=
  run_from_eq row30328Orientation.signs 32 13 0x31203210327672636372763231503120321063b853b731a58653a372637265b0a1b0b3a053203120321063b853b731b772b571a5b073b052b3a086503120b210b073b3a26572a372a0726072b0523270712072b5a1b5b2a5ba75 box30328_16_gram63_run0_eq (box30328_16_gram63_run32_eq)

def box30328_16_gram63 : Tree 12 := .close 45 0x31203210327672636372763231503120321063b853b731a58653a372637265b0a1b0b3a053203120321063b853b731b772b571a5b073b052b3a086503120b210b073b3a26572a372a0726072b0523270712072b5a1b5b2a5ba75
private theorem box30328_16_gram63_checked : box30328_16_gram63.checkToFrom row30328Orientation.signs (fun _ => false) box30328_16_gram62_left = true :=
  Tree.checkToFrom_close_eq box30328_16_gram63_run (by decide +kernel)

private def box30328_16_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram62_right.bind (run row30328Orientation.signs 13 0xb073b3a0b073b3a0b073b3a2a372a072b052327072b5b2a5ba75))).map Grid.toRows)
private def box30328_16_gram64_run0 : Option (Grid 12) := box30328_16_gram64_run0Rows.map Grid.ofRows
private theorem box30328_16_gram64_run0_eq : (box30328_16_gram62_right.bind (run row30328Orientation.signs 13 0xb073b3a0b073b3a0b073b3a2a372a072b052327072b5b2a5ba75)) = box30328_16_gram64_run0 := by decide +kernel

private theorem box30328_16_gram64_run : box30328_16_gram62_right.bind (run row30328Orientation.signs 13 0xb073b3a0b073b3a0b073b3a2a372a072b052327072b5b2a5ba75) = box30328_16_gram64_run0 :=
  box30328_16_gram64_run0_eq

private def box30328_16_gram64_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_16_gram64_run0 0 0 0 5 (79948863757263) false).map Grid.toRows)
private def box30328_16_gram64_left : Option (Grid 12) := box30328_16_gram64_leftRows.map Grid.ofRows
private theorem box30328_16_gram64_left_eq : splitChild? row30328Orientation.signs box30328_16_gram64_run0 0 0 0 5 (79948863757263) false = box30328_16_gram64_left := by decide +kernel

private def box30328_16_gram64_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_16_gram64_run0 0 0 0 5 (79948863757263) true).map Grid.toRows)
private def box30328_16_gram64_right : Option (Grid 12) := box30328_16_gram64_rightRows.map Grid.ofRows
private theorem box30328_16_gram64_right_eq : splitChild? row30328Orientation.signs box30328_16_gram64_run0 0 0 0 5 (79948863757263) true = box30328_16_gram64_right := by decide +kernel

private def box30328_16_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram64_left.bind (run row30328Orientation.signs 32 0x70a5a075a0537053a0725031315053203120321053b731b772b5b3a571a5a372a1323250532071203120b21053b772b5b073b3a2a37232505320b21053b772b5b073b3a03270b21072b5b073b052b3a0b210b073b052b3a0b210b073b3a0b073a372a072b052b3a0327072502150))).map Grid.toRows)
private def box30328_16_gram65_run0 : Option (Grid 12) := box30328_16_gram65_run0Rows.map Grid.ofRows
private theorem box30328_16_gram65_run0_eq : (box30328_16_gram64_left.bind (run row30328Orientation.signs 32 0x70a5a075a0537053a0725031315053203120321053b731b772b5b3a571a5a372a1323250532071203120b21053b772b5b073b3a2a37232505320b21053b772b5b073b3a03270b21072b5b073b052b3a0b210b073b052b3a0b210b073b3a0b073a372a072b052b3a0327072502150)) = box30328_16_gram65_run0 := by decide +kernel

private def box30328_16_gram65_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram65_run0.bind (run row30328Orientation.signs 23 0x70a5a075a0537053a0725031315053203120321053b731b772b5b3a571a5a372a1323250532071203120b21053b7))).map Grid.toRows)
private def box30328_16_gram65_run32 : Option (Grid 12) := box30328_16_gram65_run32Rows.map Grid.ofRows
private theorem box30328_16_gram65_run32_eq : (box30328_16_gram65_run0.bind (run row30328Orientation.signs 23 0x70a5a075a0537053a0725031315053203120321053b731b772b5b3a571a5a372a1323250532071203120b21053b7)) = box30328_16_gram65_run32 := by decide +kernel

private theorem box30328_16_gram65_run : box30328_16_gram64_left.bind (run row30328Orientation.signs 55 0x70a5a075a0537053a0725031315053203120321053b731b772b5b3a571a5a372a1323250532071203120b21053b772b5b073b3a2a37232505320b21053b772b5b073b3a03270b21072b5b073b052b3a0b210b073b052b3a0b210b073b3a0b073a372a072b052b3a0327072502150) = box30328_16_gram65_run32 :=
  run_from_eq row30328Orientation.signs 32 23 0x70a5a075a0537053a0725031315053203120321053b731b772b5b3a571a5a372a1323250532071203120b21053b772b5b073b3a2a37232505320b21053b772b5b073b3a03270b21072b5b073b052b3a0b210b073b052b3a0b210b073b3a0b073a372a072b052b3a0327072502150 box30328_16_gram65_run0_eq (box30328_16_gram65_run32_eq)

def box30328_16_gram65 : Tree 12 := .close 55 0x70a5a075a0537053a0725031315053203120321053b731b772b5b3a571a5a372a1323250532071203120b21053b772b5b073b3a2a37232505320b21053b772b5b073b3a03270b21072b5b073b052b3a0b210b073b052b3a0b210b073b3a0b073a372a072b052b3a0327072502150
private theorem box30328_16_gram65_checked : box30328_16_gram65.checkToFrom row30328Orientation.signs (fun _ => false) box30328_16_gram64_left = true :=
  Tree.checkToFrom_close_eq box30328_16_gram65_run (by decide +kernel)

private def box30328_16_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram64_right.bind (run row30328Orientation.signs 32 0x503131503120321053b7b352315232505320321053b731b771a5a132b3a032505320b073a372a072b052b3a03250532071203120b21053b772b5b073a372a072b052b3a03270b21072b5b073b052b3a0b210b073b3a0b0522150))).map Grid.toRows)
private def box30328_16_gram66_run0 : Option (Grid 12) := box30328_16_gram66_run0Rows.map Grid.ofRows
private theorem box30328_16_gram66_run0_eq : (box30328_16_gram64_right.bind (run row30328Orientation.signs 32 0x503131503120321053b7b352315232505320321053b731b771a5a132b3a032505320b073a372a072b052b3a03250532071203120b21053b772b5b073a372a072b052b3a03270b21072b5b073b052b3a0b210b073b3a0b0522150)) = box30328_16_gram66_run0 := by decide +kernel

private def box30328_16_gram66_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram66_run0.bind (run row30328Orientation.signs 13 0x503131503120321053b7b352315232505320321053b731b771a5))).map Grid.toRows)
private def box30328_16_gram66_run32 : Option (Grid 12) := box30328_16_gram66_run32Rows.map Grid.ofRows
private theorem box30328_16_gram66_run32_eq : (box30328_16_gram66_run0.bind (run row30328Orientation.signs 13 0x503131503120321053b7b352315232505320321053b731b771a5)) = box30328_16_gram66_run32 := by decide +kernel

private theorem box30328_16_gram66_run : box30328_16_gram64_right.bind (run row30328Orientation.signs 45 0x503131503120321053b7b352315232505320321053b731b771a5a132b3a032505320b073a372a072b052b3a03250532071203120b21053b772b5b073a372a072b052b3a03270b21072b5b073b052b3a0b210b073b3a0b0522150) = box30328_16_gram66_run32 :=
  run_from_eq row30328Orientation.signs 32 13 0x503131503120321053b7b352315232505320321053b731b771a5a132b3a032505320b073a372a072b052b3a03250532071203120b21053b772b5b073a372a072b052b3a03270b21072b5b073b052b3a0b210b073b3a0b0522150 box30328_16_gram66_run0_eq (box30328_16_gram66_run32_eq)

def box30328_16_gram66 : Tree 12 := .close 45 0x503131503120321053b7b352315232505320321053b731b771a5a132b3a032505320b073a372a072b052b3a03250532071203120b21053b772b5b073a372a072b052b3a03270b21072b5b073b052b3a0b210b073b3a0b0522150
private theorem box30328_16_gram66_checked : box30328_16_gram66.checkToFrom row30328Orientation.signs (fun _ => false) box30328_16_gram64_right = true :=
  Tree.checkToFrom_close_eq box30328_16_gram66_run (by decide +kernel)

def box30328_16_gram64 : Tree 12 := .split 13 0xb073b3a0b073b3a0b073b3a2a372a072b052327072b5b2a5ba75 0 5 (79948863757263) box30328_16_gram65 box30328_16_gram66
private theorem box30328_16_gram64_checked : box30328_16_gram64.checkToFrom row30328Orientation.signs (fun _ => false) box30328_16_gram62_right = true :=
  Tree.checkToFrom_split_eq box30328_16_gram64_run box30328_16_gram64_left_eq box30328_16_gram64_right_eq box30328_16_gram65_checked box30328_16_gram66_checked

def box30328_16_gram62 : Tree 12 := .split 0 0x0 5 7 (-185323202973695) box30328_16_gram63 box30328_16_gram64
private theorem box30328_16_gram62_checked : box30328_16_gram62.checkToFrom row30328Orientation.signs (fun _ => false) box30328_16_gram61_left = true :=
  Tree.checkToFrom_split_eq box30328_16_gram62_run box30328_16_gram62_left_eq box30328_16_gram62_right_eq box30328_16_gram63_checked box30328_16_gram64_checked

private def box30328_16_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram61_right.bind (run row30328Orientation.signs 26 0x7620607363b8b3a0865065206073b052b21063b8b073b3a0b073b3a2b0528650b2a7a07380736572a3726372a072607232707230))).map Grid.toRows)
private def box30328_16_gram67_run0 : Option (Grid 12) := box30328_16_gram67_run0Rows.map Grid.ofRows
private theorem box30328_16_gram67_run0_eq : (box30328_16_gram61_right.bind (run row30328Orientation.signs 26 0x7620607363b8b3a0865065206073b052b21063b8b073b3a0b073b3a2b0528650b2a7a07380736572a3726372a072607232707230)) = box30328_16_gram67_run0 := by decide +kernel

private theorem box30328_16_gram67_run : box30328_16_gram61_right.bind (run row30328Orientation.signs 26 0x7620607363b8b3a0865065206073b052b21063b8b073b3a0b073b3a2b0528650b2a7a07380736572a3726372a072607232707230) = box30328_16_gram67_run0 :=
  box30328_16_gram67_run0_eq

def box30328_16_gram67 : Tree 12 := .close 26 0x7620607363b8b3a0865065206073b052b21063b8b073b3a0b073b3a2b0528650b2a7a07380736572a3726372a072607232707230
private theorem box30328_16_gram67_checked : box30328_16_gram67.checkToFrom row30328Orientation.signs (fun _ => false) box30328_16_gram61_right = true :=
  Tree.checkToFrom_close_eq box30328_16_gram67_run (by decide +kernel)

def box30328_16_gram61 : Tree 12 := .split 1 0x2150 0 7 (137666693116435) box30328_16_gram62 box30328_16_gram67
private theorem box30328_16_gram61_checked : box30328_16_gram61.checkToFrom row30328Orientation.signs (fun _ => false) box30328_16_gram60_left = true :=
  Tree.checkToFrom_split_eq box30328_16_gram61_run box30328_16_gram61_left_eq box30328_16_gram61_right_eq box30328_16_gram62_checked box30328_16_gram67_checked

private def box30328_16_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram60_right.bind (run row30328Orientation.signs 2 0x31202150))).map Grid.toRows)
private def box30328_16_gram68_run0 : Option (Grid 12) := box30328_16_gram68_run0Rows.map Grid.ofRows
private theorem box30328_16_gram68_run0_eq : (box30328_16_gram60_right.bind (run row30328Orientation.signs 2 0x31202150)) = box30328_16_gram68_run0 := by decide +kernel

private theorem box30328_16_gram68_run : box30328_16_gram60_right.bind (run row30328Orientation.signs 2 0x31202150) = box30328_16_gram68_run0 :=
  box30328_16_gram68_run0_eq

private def box30328_16_gram68_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_16_gram68_run0 0 0 0 7 (137666693116435) false).map Grid.toRows)
private def box30328_16_gram68_left : Option (Grid 12) := box30328_16_gram68_leftRows.map Grid.ofRows
private theorem box30328_16_gram68_left_eq : splitChild? row30328Orientation.signs box30328_16_gram68_run0 0 0 0 7 (137666693116435) false = box30328_16_gram68_left := by decide +kernel

private def box30328_16_gram68_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_16_gram68_run0 0 0 0 7 (137666693116435) true).map Grid.toRows)
private def box30328_16_gram68_right : Option (Grid 12) := box30328_16_gram68_rightRows.map Grid.ofRows
private theorem box30328_16_gram68_right_eq : splitChild? row30328Orientation.signs box30328_16_gram68_run0 0 0 0 7 (137666693116435) true = box30328_16_gram68_right := by decide +kernel

private theorem box30328_16_gram69_run : box30328_16_gram68_left.bind (run row30328Orientation.signs 0 0x0) = box30328_16_gram68_left :=
  run_from_zero row30328Orientation.signs 0 box30328_16_gram68_left

private def box30328_16_gram69_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_16_gram68_left 0 0 5 7 (-185323202973695) false).map Grid.toRows)
private def box30328_16_gram69_left : Option (Grid 12) := box30328_16_gram69_leftRows.map Grid.ofRows
private theorem box30328_16_gram69_left_eq : splitChild? row30328Orientation.signs box30328_16_gram68_left 0 0 5 7 (-185323202973695) false = box30328_16_gram69_left := by decide +kernel

private def box30328_16_gram69_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_16_gram68_left 0 0 5 7 (-185323202973695) true).map Grid.toRows)
private def box30328_16_gram69_right : Option (Grid 12) := box30328_16_gram69_rightRows.map Grid.ofRows
private theorem box30328_16_gram69_right_eq : splitChild? row30328Orientation.signs box30328_16_gram68_left 0 0 5 7 (-185323202973695) true = box30328_16_gram69_right := by decide +kernel

private def box30328_16_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram69_left.bind (run row30328Orientation.signs 32 0x763063b8607386726052873263b882b66583865282b6867382536372321063b831a587a3a853a37286a05320321031a5a853a372a1b05320321031a5a6726572a372a072607282305320321072b531a5a3725320b210321053b772b531a5b073a372a051a1b0b3a032a0b21053b7b073b3a0b073b3a2a372a072b0523270a8b572b5b2a5ba75))).map Grid.toRows)
private def box30328_16_gram70_run0 : Option (Grid 12) := box30328_16_gram70_run0Rows.map Grid.ofRows
private theorem box30328_16_gram70_run0_eq : (box30328_16_gram69_left.bind (run row30328Orientation.signs 32 0x763063b8607386726052873263b882b66583865282b6867382536372321063b831a587a3a853a37286a05320321031a5a853a372a1b05320321031a5a6726572a372a072607282305320321072b531a5a3725320b210321053b772b531a5b073a372a051a1b0b3a032a0b21053b7b073b3a0b073b3a2a372a072b0523270a8b572b5b2a5ba75)) = box30328_16_gram70_run0 := by decide +kernel

private def box30328_16_gram70_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram70_run0.bind (run row30328Orientation.signs 32 0x763063b8607386726052873263b882b66583865282b6867382536372321063b831a587a3a853a37286a05320321031a5a853a372a1b05320321031a5a6726572a372a0726072))).map Grid.toRows)
private def box30328_16_gram70_run32 : Option (Grid 12) := box30328_16_gram70_run32Rows.map Grid.ofRows
private theorem box30328_16_gram70_run32_eq : (box30328_16_gram70_run0.bind (run row30328Orientation.signs 32 0x763063b8607386726052873263b882b66583865282b6867382536372321063b831a587a3a853a37286a05320321031a5a853a372a1b05320321031a5a6726572a372a0726072)) = box30328_16_gram70_run32 := by decide +kernel

private def box30328_16_gram70_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram70_run32.bind (run row30328Orientation.signs 3 0x763063b86073))).map Grid.toRows)
private def box30328_16_gram70_run64 : Option (Grid 12) := box30328_16_gram70_run64Rows.map Grid.ofRows
private theorem box30328_16_gram70_run64_eq : (box30328_16_gram70_run32.bind (run row30328Orientation.signs 3 0x763063b86073)) = box30328_16_gram70_run64 := by decide +kernel

private theorem box30328_16_gram70_run : box30328_16_gram69_left.bind (run row30328Orientation.signs 67 0x763063b8607386726052873263b882b66583865282b6867382536372321063b831a587a3a853a37286a05320321031a5a853a372a1b05320321031a5a6726572a372a072607282305320321072b531a5a3725320b210321053b772b531a5b073a372a051a1b0b3a032a0b21053b7b073b3a0b073b3a2a372a072b0523270a8b572b5b2a5ba75) = box30328_16_gram70_run64 :=
  run_from_eq row30328Orientation.signs 32 35 0x763063b8607386726052873263b882b66583865282b6867382536372321063b831a587a3a853a37286a05320321031a5a853a372a1b05320321031a5a6726572a372a072607282305320321072b531a5a3725320b210321053b772b531a5b073a372a051a1b0b3a032a0b21053b7b073b3a0b073b3a2a372a072b0523270a8b572b5b2a5ba75 box30328_16_gram70_run0_eq (run_from_eq row30328Orientation.signs 32 3 0x763063b8607386726052873263b882b66583865282b6867382536372321063b831a587a3a853a37286a05320321031a5a853a372a1b05320321031a5a6726572a372a0726072 box30328_16_gram70_run32_eq (box30328_16_gram70_run64_eq))

def box30328_16_gram70 : Tree 12 := .close 67 0x763063b8607386726052873263b882b66583865282b6867382536372321063b831a587a3a853a37286a05320321031a5a853a372a1b05320321031a5a6726572a372a072607282305320321072b531a5a3725320b210321053b772b531a5b073a372a051a1b0b3a032a0b21053b7b073b3a0b073b3a2a372a072b0523270a8b572b5b2a5ba75
private theorem box30328_16_gram70_checked : box30328_16_gram70.checkToFrom row30328Orientation.signs (fun _ => false) box30328_16_gram69_left = true :=
  Tree.checkToFrom_close_eq box30328_16_gram70_run (by decide +kernel)

private def box30328_16_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram69_right.bind (run row30328Orientation.signs 14 0xb073b3a0b073b3a0b073b3a2a372a072b052327072b5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_16_gram71_run0 : Option (Grid 12) := box30328_16_gram71_run0Rows.map Grid.ofRows
private theorem box30328_16_gram71_run0_eq : (box30328_16_gram69_right.bind (run row30328Orientation.signs 14 0xb073b3a0b073b3a0b073b3a2a372a072b052327072b5a1b5b2a5ba75)) = box30328_16_gram71_run0 := by decide +kernel

private theorem box30328_16_gram71_run : box30328_16_gram69_right.bind (run row30328Orientation.signs 14 0xb073b3a0b073b3a0b073b3a2a372a072b052327072b5a1b5b2a5ba75) = box30328_16_gram71_run0 :=
  box30328_16_gram71_run0_eq

private def box30328_16_gram71_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_16_gram71_run0 0 0 0 5 (103035995500932) false).map Grid.toRows)
private def box30328_16_gram71_left : Option (Grid 12) := box30328_16_gram71_leftRows.map Grid.ofRows
private theorem box30328_16_gram71_left_eq : splitChild? row30328Orientation.signs box30328_16_gram71_run0 0 0 0 5 (103035995500932) false = box30328_16_gram71_left := by decide +kernel

private def box30328_16_gram71_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_16_gram71_run0 0 0 0 5 (103035995500932) true).map Grid.toRows)
private def box30328_16_gram71_right : Option (Grid 12) := box30328_16_gram71_rightRows.map Grid.ofRows
private theorem box30328_16_gram71_right_eq : splitChild? row30328Orientation.signs box30328_16_gram71_run0 0 0 0 5 (103035995500932) true = box30328_16_gram71_right := by decide +kernel

private def box30328_16_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram71_left.bind (run row30328Orientation.signs 32 0x86536372763265325320321063b853b7865031505320b310321053b731b772b571a5b0738053657263726072a132b3a0b2505320321053b731b772b571a5b073a372a172a072b052b3a032703120b21072b571a5b073a372a072b052b3a032707120b21072b5b073b052b3a0b210b0522150))).map Grid.toRows)
private def box30328_16_gram72_run0 : Option (Grid 12) := box30328_16_gram72_run0Rows.map Grid.ofRows
private theorem box30328_16_gram72_run0_eq : (box30328_16_gram71_left.bind (run row30328Orientation.signs 32 0x86536372763265325320321063b853b7865031505320b310321053b731b772b571a5b0738053657263726072a132b3a0b2505320321053b731b772b571a5b073a372a172a072b052b3a032703120b21072b571a5b073a372a072b052b3a032707120b21072b5b073b052b3a0b210b0522150)) = box30328_16_gram72_run0 := by decide +kernel

private def box30328_16_gram72_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram72_run0.bind (run row30328Orientation.signs 25 0x86536372763265325320321063b853b7865031505320b310321053b731b772b571a5b0738053657263726072a132b3a0b250))).map Grid.toRows)
private def box30328_16_gram72_run32 : Option (Grid 12) := box30328_16_gram72_run32Rows.map Grid.ofRows
private theorem box30328_16_gram72_run32_eq : (box30328_16_gram72_run0.bind (run row30328Orientation.signs 25 0x86536372763265325320321063b853b7865031505320b310321053b731b772b571a5b0738053657263726072a132b3a0b250)) = box30328_16_gram72_run32 := by decide +kernel

private theorem box30328_16_gram72_run : box30328_16_gram71_left.bind (run row30328Orientation.signs 57 0x86536372763265325320321063b853b7865031505320b310321053b731b772b571a5b0738053657263726072a132b3a0b2505320321053b731b772b571a5b073a372a172a072b052b3a032703120b21072b571a5b073a372a072b052b3a032707120b21072b5b073b052b3a0b210b0522150) = box30328_16_gram72_run32 :=
  run_from_eq row30328Orientation.signs 32 25 0x86536372763265325320321063b853b7865031505320b310321053b731b772b571a5b0738053657263726072a132b3a0b2505320321053b731b772b571a5b073a372a172a072b052b3a032703120b21072b571a5b073a372a072b052b3a032707120b21072b5b073b052b3a0b210b0522150 box30328_16_gram72_run0_eq (box30328_16_gram72_run32_eq)

def box30328_16_gram72 : Tree 12 := .close 57 0x86536372763265325320321063b853b7865031505320b310321053b731b772b571a5b0738053657263726072a132b3a0b2505320321053b731b772b571a5b073a372a172a072b052b3a032703120b21072b571a5b073a372a072b052b3a032707120b21072b5b073b052b3a0b210b0522150
private theorem box30328_16_gram72_checked : box30328_16_gram72.checkToFrom row30328Orientation.signs (fun _ => false) box30328_16_gram71_left = true :=
  Tree.checkToFrom_close_eq box30328_16_gram72_run (by decide +kernel)

private def box30328_16_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram71_right.bind (run row30328Orientation.signs 32 0x327676b572b56385b26565838653637265b0b2505320321063b853b772b5b07360728650b25031505320b310321053b772b531a5b0736572a372a1726072b3a05320b210321053b731b772b571a5b073a372a172a072b052a051b3a0b250b210321031b772b571a5b073a372a172a072b052a051b3a03270b21072b571a5b073a372a172a072b052b3a03270b21072b571a5b073b052b3a071203120b210b0522150))).map Grid.toRows)
private def box30328_16_gram73_run0 : Option (Grid 12) := box30328_16_gram73_run0Rows.map Grid.ofRows
private theorem box30328_16_gram73_run0_eq : (box30328_16_gram71_right.bind (run row30328Orientation.signs 32 0x327676b572b56385b26565838653637265b0b2505320321063b853b772b5b07360728650b25031505320b310321053b772b531a5b0736572a372a1726072b3a05320b210321053b731b772b571a5b073a372a172a072b052a051b3a0b250b210321031b772b571a5b073a372a172a072b052a051b3a03270b21072b571a5b073a372a172a072b052b3a03270b21072b571a5b073b052b3a071203120b210b0522150)) = box30328_16_gram73_run0 := by decide +kernel

private def box30328_16_gram73_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram73_run0.bind (run row30328Orientation.signs 32 0x327676b572b56385b26565838653637265b0b2505320321063b853b772b5b07360728650b25031505320b310321053b772b531a5b0736572a372a1726072b3a05320b210321053b731b772b571a5b073a372a172a072b052a051b3a0b250b2103210))).map Grid.toRows)
private def box30328_16_gram73_run32 : Option (Grid 12) := box30328_16_gram73_run32Rows.map Grid.ofRows
private theorem box30328_16_gram73_run32_eq : (box30328_16_gram73_run0.bind (run row30328Orientation.signs 32 0x327676b572b56385b26565838653637265b0b2505320321063b853b772b5b07360728650b25031505320b310321053b772b531a5b0736572a372a1726072b3a05320b210321053b731b772b571a5b073a372a172a072b052a051b3a0b250b2103210)) = box30328_16_gram73_run32 := by decide +kernel

private def box30328_16_gram73_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram73_run32.bind (run row30328Orientation.signs 17 0x327676b572b56385b26565838653637265b0b2505320321063b853b772b5b0736072))).map Grid.toRows)
private def box30328_16_gram73_run64 : Option (Grid 12) := box30328_16_gram73_run64Rows.map Grid.ofRows
private theorem box30328_16_gram73_run64_eq : (box30328_16_gram73_run32.bind (run row30328Orientation.signs 17 0x327676b572b56385b26565838653637265b0b2505320321063b853b772b5b0736072)) = box30328_16_gram73_run64 := by decide +kernel

private theorem box30328_16_gram73_run : box30328_16_gram71_right.bind (run row30328Orientation.signs 81 0x327676b572b56385b26565838653637265b0b2505320321063b853b772b5b07360728650b25031505320b310321053b772b531a5b0736572a372a1726072b3a05320b210321053b731b772b571a5b073a372a172a072b052a051b3a0b250b210321031b772b571a5b073a372a172a072b052a051b3a03270b21072b571a5b073a372a172a072b052b3a03270b21072b571a5b073b052b3a071203120b210b0522150) = box30328_16_gram73_run64 :=
  run_from_eq row30328Orientation.signs 32 49 0x327676b572b56385b26565838653637265b0b2505320321063b853b772b5b07360728650b25031505320b310321053b772b531a5b0736572a372a1726072b3a05320b210321053b731b772b571a5b073a372a172a072b052a051b3a0b250b210321031b772b571a5b073a372a172a072b052a051b3a03270b21072b571a5b073a372a172a072b052b3a03270b21072b571a5b073b052b3a071203120b210b0522150 box30328_16_gram73_run0_eq (run_from_eq row30328Orientation.signs 32 17 0x327676b572b56385b26565838653637265b0b2505320321063b853b772b5b07360728650b25031505320b310321053b772b531a5b0736572a372a1726072b3a05320b210321053b731b772b571a5b073a372a172a072b052a051b3a0b250b2103210 box30328_16_gram73_run32_eq (box30328_16_gram73_run64_eq))

def box30328_16_gram73 : Tree 12 := .close 81 0x327676b572b56385b26565838653637265b0b2505320321063b853b772b5b07360728650b25031505320b310321053b772b531a5b0736572a372a1726072b3a05320b210321053b731b772b571a5b073a372a172a072b052a051b3a0b250b210321031b772b571a5b073a372a172a072b052a051b3a03270b21072b571a5b073a372a172a072b052b3a03270b21072b571a5b073b052b3a071203120b210b0522150
private theorem box30328_16_gram73_checked : box30328_16_gram73.checkToFrom row30328Orientation.signs (fun _ => false) box30328_16_gram71_right = true :=
  Tree.checkToFrom_close_eq box30328_16_gram73_run (by decide +kernel)

def box30328_16_gram71 : Tree 12 := .split 14 0xb073b3a0b073b3a0b073b3a2a372a072b052327072b5a1b5b2a5ba75 0 5 (103035995500932) box30328_16_gram72 box30328_16_gram73
private theorem box30328_16_gram71_checked : box30328_16_gram71.checkToFrom row30328Orientation.signs (fun _ => false) box30328_16_gram69_right = true :=
  Tree.checkToFrom_split_eq box30328_16_gram71_run box30328_16_gram71_left_eq box30328_16_gram71_right_eq box30328_16_gram72_checked box30328_16_gram73_checked

def box30328_16_gram69 : Tree 12 := .split 0 0x0 5 7 (-185323202973695) box30328_16_gram70 box30328_16_gram71
private theorem box30328_16_gram69_checked : box30328_16_gram69.checkToFrom row30328Orientation.signs (fun _ => false) box30328_16_gram68_left = true :=
  Tree.checkToFrom_split_eq box30328_16_gram69_run box30328_16_gram69_left_eq box30328_16_gram69_right_eq box30328_16_gram70_checked box30328_16_gram71_checked

private def box30328_16_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram68_right.bind (run row30328Orientation.signs 26 0x763063b8b38786508730652080b6b0736073b3a063b8b073b3a08650b0526052b2a7b0a5a07380736572a3726372a07232707230))).map Grid.toRows)
private def box30328_16_gram74_run0 : Option (Grid 12) := box30328_16_gram74_run0Rows.map Grid.ofRows
private theorem box30328_16_gram74_run0_eq : (box30328_16_gram68_right.bind (run row30328Orientation.signs 26 0x763063b8b38786508730652080b6b0736073b3a063b8b073b3a08650b0526052b2a7b0a5a07380736572a3726372a07232707230)) = box30328_16_gram74_run0 := by decide +kernel

private theorem box30328_16_gram74_run : box30328_16_gram68_right.bind (run row30328Orientation.signs 26 0x763063b8b38786508730652080b6b0736073b3a063b8b073b3a08650b0526052b2a7b0a5a07380736572a3726372a07232707230) = box30328_16_gram74_run0 :=
  box30328_16_gram74_run0_eq

def box30328_16_gram74 : Tree 12 := .close 26 0x763063b8b38786508730652080b6b0736073b3a063b8b073b3a08650b0526052b2a7b0a5a07380736572a3726372a07232707230
private theorem box30328_16_gram74_checked : box30328_16_gram74.checkToFrom row30328Orientation.signs (fun _ => false) box30328_16_gram68_right = true :=
  Tree.checkToFrom_close_eq box30328_16_gram74_run (by decide +kernel)

def box30328_16_gram68 : Tree 12 := .split 2 0x31202150 0 7 (137666693116435) box30328_16_gram69 box30328_16_gram74
private theorem box30328_16_gram68_checked : box30328_16_gram68.checkToFrom row30328Orientation.signs (fun _ => false) box30328_16_gram60_right = true :=
  Tree.checkToFrom_split_eq box30328_16_gram68_run box30328_16_gram68_left_eq box30328_16_gram68_right_eq box30328_16_gram69_checked box30328_16_gram74_checked

def box30328_16_gram60 : Tree 12 := .split 3 0xb2a572a5ba75 0 5 (91492429629098) box30328_16_gram61 box30328_16_gram68
theorem box30328_16_gram60_checked : box30328_16_gram60.checkToFrom row30328Orientation.signs (fun _ => false) box30328_16_gram59_left = true :=
  Tree.checkToFrom_split_eq box30328_16_gram60_run box30328_16_gram60_left_eq box30328_16_gram60_right_eq box30328_16_gram61_checked box30328_16_gram68_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
