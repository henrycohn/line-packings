module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box14.Bounds

/-! # Gram checks for row 30328 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_14_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram69_right.bind (run row30328Orientation.signs 3 0x65a7a1b5ba75))).map Grid.toRows)
private def box30328_14_gram85_run0 : Option (Grid 12) := box30328_14_gram85_run0Rows.map Grid.ofRows
private theorem box30328_14_gram85_run0_eq : (box30328_14_gram69_right.bind (run row30328Orientation.signs 3 0x65a7a1b5ba75)) = box30328_14_gram85_run0 := by decide +kernel

private theorem box30328_14_gram85_run : box30328_14_gram69_right.bind (run row30328Orientation.signs 3 0x65a7a1b5ba75) = box30328_14_gram85_run0 :=
  box30328_14_gram85_run0_eq

private def box30328_14_gram85_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_14_gram85_run0 0 0 0 5 (90676120585678) false).map Grid.toRows)
private def box30328_14_gram85_left : Option (Grid 12) := box30328_14_gram85_leftRows.map Grid.ofRows
private theorem box30328_14_gram85_left_eq : splitChild? row30328Orientation.signs box30328_14_gram85_run0 0 0 0 5 (90676120585678) false = box30328_14_gram85_left := by decide +kernel

private def box30328_14_gram85_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_14_gram85_run0 0 0 0 5 (90676120585678) true).map Grid.toRows)
private def box30328_14_gram85_right : Option (Grid 12) := box30328_14_gram85_rightRows.map Grid.ofRows
private theorem box30328_14_gram85_right_eq : splitChild? row30328Orientation.signs box30328_14_gram85_run0 0 0 0 5 (90676120585678) true = box30328_14_gram85_right := by decide +kernel

private def box30328_14_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram85_left.bind (run row30328Orientation.signs 2 0xb0512150))).map Grid.toRows)
private def box30328_14_gram86_run0 : Option (Grid 12) := box30328_14_gram86_run0Rows.map Grid.ofRows
private theorem box30328_14_gram86_run0_eq : (box30328_14_gram85_left.bind (run row30328Orientation.signs 2 0xb0512150)) = box30328_14_gram86_run0 := by decide +kernel

private theorem box30328_14_gram86_run : box30328_14_gram85_left.bind (run row30328Orientation.signs 2 0xb0512150) = box30328_14_gram86_run0 :=
  box30328_14_gram86_run0_eq

private def box30328_14_gram86_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_14_gram86_run0 0 0 0 7 (137029133327610) false).map Grid.toRows)
private def box30328_14_gram86_left : Option (Grid 12) := box30328_14_gram86_leftRows.map Grid.ofRows
private theorem box30328_14_gram86_left_eq : splitChild? row30328Orientation.signs box30328_14_gram86_run0 0 0 0 7 (137029133327610) false = box30328_14_gram86_left := by decide +kernel

private def box30328_14_gram86_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_14_gram86_run0 0 0 0 7 (137029133327610) true).map Grid.toRows)
private def box30328_14_gram86_right : Option (Grid 12) := box30328_14_gram86_rightRows.map Grid.ofRows
private theorem box30328_14_gram86_right_eq : splitChild? row30328Orientation.signs box30328_14_gram86_run0 0 0 0 7 (137029133327610) true = box30328_14_gram86_right := by decide +kernel

private def box30328_14_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram86_left.bind (run row30328Orientation.signs 19 0xa1b753a771a5a37272a032707120a07272a0a07272a0a07272a0a07272a0a07272a0a07272a0))).map Grid.toRows)
private def box30328_14_gram87_run0 : Option (Grid 12) := box30328_14_gram87_run0Rows.map Grid.ofRows
private theorem box30328_14_gram87_run0_eq : (box30328_14_gram86_left.bind (run row30328Orientation.signs 19 0xa1b753a771a5a37272a032707120a07272a0a07272a0a07272a0a07272a0a07272a0a07272a0)) = box30328_14_gram87_run0 := by decide +kernel

private theorem box30328_14_gram87_run : box30328_14_gram86_left.bind (run row30328Orientation.signs 19 0xa1b753a771a5a37272a032707120a07272a0a07272a0a07272a0a07272a0a07272a0a07272a0) = box30328_14_gram87_run0 :=
  box30328_14_gram87_run0_eq

private def box30328_14_gram87_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_14_gram87_run0 0 0 5 7 (-141073294250229) false).map Grid.toRows)
private def box30328_14_gram87_left : Option (Grid 12) := box30328_14_gram87_leftRows.map Grid.ofRows
private theorem box30328_14_gram87_left_eq : splitChild? row30328Orientation.signs box30328_14_gram87_run0 0 0 5 7 (-141073294250229) false = box30328_14_gram87_left := by decide +kernel

private def box30328_14_gram87_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_14_gram87_run0 0 0 5 7 (-141073294250229) true).map Grid.toRows)
private def box30328_14_gram87_right : Option (Grid 12) := box30328_14_gram87_rightRows.map Grid.ofRows
private theorem box30328_14_gram87_right_eq : splitChild? row30328Orientation.signs box30328_14_gram87_run0 0 0 5 7 (-141073294250229) true = box30328_14_gram87_right := by decide +kernel

private def box30328_14_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram87_left.bind (run row30328Orientation.signs 19 0x75305320321053b731b7b3a5b1a5a175a3723270532071203120721071a53270a1b771a5ba75))).map Grid.toRows)
private def box30328_14_gram88_run0 : Option (Grid 12) := box30328_14_gram88_run0Rows.map Grid.ofRows
private theorem box30328_14_gram88_run0_eq : (box30328_14_gram87_left.bind (run row30328Orientation.signs 19 0x75305320321053b731b7b3a5b1a5a175a3723270532071203120721071a53270a1b771a5ba75)) = box30328_14_gram88_run0 := by decide +kernel

private theorem box30328_14_gram88_run : box30328_14_gram87_left.bind (run row30328Orientation.signs 19 0x75305320321053b731b7b3a5b1a5a175a3723270532071203120721071a53270a1b771a5ba75) = box30328_14_gram88_run0 :=
  box30328_14_gram88_run0_eq

def box30328_14_gram88 : Tree 12 := .close 19 0x75305320321053b731b7b3a5b1a5a175a3723270532071203120721071a53270a1b771a5ba75
private theorem box30328_14_gram88_checked : box30328_14_gram88.checkToFrom row30328Orientation.signs (fun _ => false) box30328_14_gram87_left = true :=
  Tree.checkToFrom_close_eq box30328_14_gram88_run (by decide +kernel)

private def box30328_14_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram87_right.bind (run row30328Orientation.signs 4 0x5073705353705320))).map Grid.toRows)
private def box30328_14_gram89_run0 : Option (Grid 12) := box30328_14_gram89_run0Rows.map Grid.ofRows
private theorem box30328_14_gram89_run0_eq : (box30328_14_gram87_right.bind (run row30328Orientation.signs 4 0x5073705353705320)) = box30328_14_gram89_run0 := by decide +kernel

private theorem box30328_14_gram89_run : box30328_14_gram87_right.bind (run row30328Orientation.signs 4 0x5073705353705320) = box30328_14_gram89_run0 :=
  box30328_14_gram89_run0_eq

def box30328_14_gram89 : Tree 12 := .close 4 0x5073705353705320
private theorem box30328_14_gram89_checked : box30328_14_gram89.checkToFrom row30328Orientation.signs (fun _ => false) box30328_14_gram87_right = true :=
  Tree.checkToFrom_close_eq box30328_14_gram89_run (by decide +kernel)

def box30328_14_gram87 : Tree 12 := .split 19 0xa1b753a771a5a37272a032707120a07272a0a07272a0a07272a0a07272a0a07272a0a07272a0 5 7 (-141073294250229) box30328_14_gram88 box30328_14_gram89
private theorem box30328_14_gram87_checked : box30328_14_gram87.checkToFrom row30328Orientation.signs (fun _ => false) box30328_14_gram86_left = true :=
  Tree.checkToFrom_split_eq box30328_14_gram87_run box30328_14_gram87_left_eq box30328_14_gram87_right_eq box30328_14_gram88_checked box30328_14_gram89_checked

private def box30328_14_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram86_right.bind (run row30328Orientation.signs 32 0x76327260321063b831b7b3a571a5607371636372a13286b0865032506520532061203120321063b853b731b7b3a571a5b07360738053a37263726072b052a13272a086503250532071203120b21063b853b7b3a5b0738053a372a072607272a032708650532053a7b3a580536572a372a072607272a03270532053a7a372a07272a03270a07272a0a07272a6a073a67272507230))).map Grid.toRows)
private def box30328_14_gram90_run0 : Option (Grid 12) := box30328_14_gram90_run0Rows.map Grid.ofRows
private theorem box30328_14_gram90_run0_eq : (box30328_14_gram86_right.bind (run row30328Orientation.signs 32 0x76327260321063b831b7b3a571a5607371636372a13286b0865032506520532061203120321063b853b731b7b3a571a5b07360738053a37263726072b052a13272a086503250532071203120b21063b853b7b3a5b0738053a372a072607272a032708650532053a7b3a580536572a372a072607272a03270532053a7a372a07272a03270a07272a0a07272a6a073a67272507230)) = box30328_14_gram90_run0 := by decide +kernel

private def box30328_14_gram90_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram90_run0.bind (run row30328Orientation.signs 32 0x76327260321063b831b7b3a571a5607371636372a13286b0865032506520532061203120321063b853b731b7b3a571a5b07360738053a37263726072b052a13272a086503250532071203120b21063b853b7b3a5))).map Grid.toRows)
private def box30328_14_gram90_run32 : Option (Grid 12) := box30328_14_gram90_run32Rows.map Grid.ofRows
private theorem box30328_14_gram90_run32_eq : (box30328_14_gram90_run0.bind (run row30328Orientation.signs 32 0x76327260321063b831b7b3a571a5607371636372a13286b0865032506520532061203120321063b853b731b7b3a571a5b07360738053a37263726072b052a13272a086503250532071203120b21063b853b7b3a5)) = box30328_14_gram90_run32 := by decide +kernel

private def box30328_14_gram90_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram90_run32.bind (run row30328Orientation.signs 10 0x76327260321063b831b7b3a571a5607371636372))).map Grid.toRows)
private def box30328_14_gram90_run64 : Option (Grid 12) := box30328_14_gram90_run64Rows.map Grid.ofRows
private theorem box30328_14_gram90_run64_eq : (box30328_14_gram90_run32.bind (run row30328Orientation.signs 10 0x76327260321063b831b7b3a571a5607371636372)) = box30328_14_gram90_run64 := by decide +kernel

private theorem box30328_14_gram90_run : box30328_14_gram86_right.bind (run row30328Orientation.signs 74 0x76327260321063b831b7b3a571a5607371636372a13286b0865032506520532061203120321063b853b731b7b3a571a5b07360738053a37263726072b052a13272a086503250532071203120b21063b853b7b3a5b0738053a372a072607272a032708650532053a7b3a580536572a372a072607272a03270532053a7a372a07272a03270a07272a0a07272a6a073a67272507230) = box30328_14_gram90_run64 :=
  run_from_eq row30328Orientation.signs 32 42 0x76327260321063b831b7b3a571a5607371636372a13286b0865032506520532061203120321063b853b731b7b3a571a5b07360738053a37263726072b052a13272a086503250532071203120b21063b853b7b3a5b0738053a372a072607272a032708650532053a7b3a580536572a372a072607272a03270532053a7a372a07272a03270a07272a0a07272a6a073a67272507230 box30328_14_gram90_run0_eq (run_from_eq row30328Orientation.signs 32 10 0x76327260321063b831b7b3a571a5607371636372a13286b0865032506520532061203120321063b853b731b7b3a571a5b07360738053a37263726072b052a13272a086503250532071203120b21063b853b7b3a5 box30328_14_gram90_run32_eq (box30328_14_gram90_run64_eq))

def box30328_14_gram90 : Tree 12 := .close 74 0x76327260321063b831b7b3a571a5607371636372a13286b0865032506520532061203120321063b853b731b7b3a571a5b07360738053a37263726072b052a13272a086503250532071203120b21063b853b7b3a5b0738053a372a072607272a032708650532053a7b3a580536572a372a072607272a03270532053a7a372a07272a03270a07272a0a07272a6a073a67272507230
private theorem box30328_14_gram90_checked : box30328_14_gram90.checkToFrom row30328Orientation.signs (fun _ => false) box30328_14_gram86_right = true :=
  Tree.checkToFrom_close_eq box30328_14_gram90_run (by decide +kernel)

def box30328_14_gram86 : Tree 12 := .split 2 0xb0512150 0 7 (137029133327610) box30328_14_gram87 box30328_14_gram90
private theorem box30328_14_gram86_checked : box30328_14_gram86.checkToFrom row30328Orientation.signs (fun _ => false) box30328_14_gram85_left = true :=
  Tree.checkToFrom_split_eq box30328_14_gram86_run box30328_14_gram86_left_eq box30328_14_gram86_right_eq box30328_14_gram87_checked box30328_14_gram90_checked

private def box30328_14_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram85_right.bind (run row30328Orientation.signs 3 0x312032102150))).map Grid.toRows)
private def box30328_14_gram91_run0 : Option (Grid 12) := box30328_14_gram91_run0Rows.map Grid.ofRows
private theorem box30328_14_gram91_run0_eq : (box30328_14_gram85_right.bind (run row30328Orientation.signs 3 0x312032102150)) = box30328_14_gram91_run0 := by decide +kernel

private theorem box30328_14_gram91_run : box30328_14_gram85_right.bind (run row30328Orientation.signs 3 0x312032102150) = box30328_14_gram91_run0 :=
  box30328_14_gram91_run0_eq

private def box30328_14_gram91_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_14_gram91_run0 0 0 0 7 (137029133327610) false).map Grid.toRows)
private def box30328_14_gram91_left : Option (Grid 12) := box30328_14_gram91_leftRows.map Grid.ofRows
private theorem box30328_14_gram91_left_eq : splitChild? row30328Orientation.signs box30328_14_gram91_run0 0 0 0 7 (137029133327610) false = box30328_14_gram91_left := by decide +kernel

private def box30328_14_gram91_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_14_gram91_run0 0 0 0 7 (137029133327610) true).map Grid.toRows)
private def box30328_14_gram91_right : Option (Grid 12) := box30328_14_gram91_rightRows.map Grid.ofRows
private theorem box30328_14_gram91_right_eq : splitChild? row30328Orientation.signs box30328_14_gram91_run0 0 0 0 7 (137029133327610) true = box30328_14_gram91_right := by decide +kernel

private def box30328_14_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram91_left.bind (run row30328Orientation.signs 10 0xa07272a0a1b771a5a07272a0a1b771a5a0727120))).map Grid.toRows)
private def box30328_14_gram92_run0 : Option (Grid 12) := box30328_14_gram92_run0Rows.map Grid.ofRows
private theorem box30328_14_gram92_run0_eq : (box30328_14_gram91_left.bind (run row30328Orientation.signs 10 0xa07272a0a1b771a5a07272a0a1b771a5a0727120)) = box30328_14_gram92_run0 := by decide +kernel

private theorem box30328_14_gram92_run : box30328_14_gram91_left.bind (run row30328Orientation.signs 10 0xa07272a0a1b771a5a07272a0a1b771a5a0727120) = box30328_14_gram92_run0 :=
  box30328_14_gram92_run0_eq

private def box30328_14_gram92_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_14_gram92_run0 0 0 5 7 (-141073294250229) false).map Grid.toRows)
private def box30328_14_gram92_left : Option (Grid 12) := box30328_14_gram92_leftRows.map Grid.ofRows
private theorem box30328_14_gram92_left_eq : splitChild? row30328Orientation.signs box30328_14_gram92_run0 0 0 5 7 (-141073294250229) false = box30328_14_gram92_left := by decide +kernel

private def box30328_14_gram92_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_14_gram92_run0 0 0 5 7 (-141073294250229) true).map Grid.toRows)
private def box30328_14_gram92_right : Option (Grid 12) := box30328_14_gram92_rightRows.map Grid.ofRows
private theorem box30328_14_gram92_right_eq : splitChild? row30328Orientation.signs box30328_14_gram92_run0 0 0 5 7 (-141073294250229) true = box30328_14_gram92_right := by decide +kernel

private def box30328_14_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram92_left.bind (run row30328Orientation.signs 32 0x53b7b073b052b3a0b210b073b052b3a0b210b073b3a0b073b052b3a0b210b073b3a0b052b210b073b3a0b073b3a0b073b3a0b3a7b073b3a2a372a0723270721071a5b05272a0a1b7b2a571a5ba75))).map Grid.toRows)
private def box30328_14_gram93_run0 : Option (Grid 12) := box30328_14_gram93_run0Rows.map Grid.ofRows
private theorem box30328_14_gram93_run0_eq : (box30328_14_gram92_left.bind (run row30328Orientation.signs 32 0x53b7b073b052b3a0b210b073b052b3a0b210b073b3a0b073b052b3a0b210b073b3a0b052b210b073b3a0b073b3a0b073b3a0b3a7b073b3a2a372a0723270721071a5b05272a0a1b7b2a571a5ba75)) = box30328_14_gram93_run0 := by decide +kernel

private def box30328_14_gram93_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram93_run0.bind (run row30328Orientation.signs 7 0x53b7b073b052b3a0b210b073b052))).map Grid.toRows)
private def box30328_14_gram93_run32 : Option (Grid 12) := box30328_14_gram93_run32Rows.map Grid.ofRows
private theorem box30328_14_gram93_run32_eq : (box30328_14_gram93_run0.bind (run row30328Orientation.signs 7 0x53b7b073b052b3a0b210b073b052)) = box30328_14_gram93_run32 := by decide +kernel

private theorem box30328_14_gram93_run : box30328_14_gram92_left.bind (run row30328Orientation.signs 39 0x53b7b073b052b3a0b210b073b052b3a0b210b073b3a0b073b052b3a0b210b073b3a0b052b210b073b3a0b073b3a0b073b3a0b3a7b073b3a2a372a0723270721071a5b05272a0a1b7b2a571a5ba75) = box30328_14_gram93_run32 :=
  run_from_eq row30328Orientation.signs 32 7 0x53b7b073b052b3a0b210b073b052b3a0b210b073b3a0b073b052b3a0b210b073b3a0b052b210b073b3a0b073b3a0b073b3a0b3a7b073b3a2a372a0723270721071a5b05272a0a1b7b2a571a5ba75 box30328_14_gram93_run0_eq (box30328_14_gram93_run32_eq)

private def box30328_14_gram93_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_14_gram93_run32 0 0 0 5 (102264373771161) false).map Grid.toRows)
private def box30328_14_gram93_left : Option (Grid 12) := box30328_14_gram93_leftRows.map Grid.ofRows
private theorem box30328_14_gram93_left_eq : splitChild? row30328Orientation.signs box30328_14_gram93_run32 0 0 0 5 (102264373771161) false = box30328_14_gram93_left := by decide +kernel

private def box30328_14_gram93_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_14_gram93_run32 0 0 0 5 (102264373771161) true).map Grid.toRows)
private def box30328_14_gram93_right : Option (Grid 12) := box30328_14_gram93_rightRows.map Grid.ofRows
private theorem box30328_14_gram93_right_eq : splitChild? row30328Orientation.signs box30328_14_gram93_run32 0 0 0 5 (102264373771161) true = box30328_14_gram93_right := by decide +kernel

private def box30328_14_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram93_left.bind (run row30328Orientation.signs 19 0x735075305320321053b731b7b3a5b1a571a5a175a372a1725320712031207210325021505320))).map Grid.toRows)
private def box30328_14_gram94_run0 : Option (Grid 12) := box30328_14_gram94_run0Rows.map Grid.ofRows
private theorem box30328_14_gram94_run0_eq : (box30328_14_gram93_left.bind (run row30328Orientation.signs 19 0x735075305320321053b731b7b3a5b1a571a5a175a372a1725320712031207210325021505320)) = box30328_14_gram94_run0 := by decide +kernel

private theorem box30328_14_gram94_run : box30328_14_gram93_left.bind (run row30328Orientation.signs 19 0x735075305320321053b731b7b3a5b1a571a5a175a372a1725320712031207210325021505320) = box30328_14_gram94_run0 :=
  box30328_14_gram94_run0_eq

def box30328_14_gram94 : Tree 12 := .close 19 0x735075305320321053b731b7b3a5b1a571a5a175a372a1725320712031207210325021505320
private theorem box30328_14_gram94_checked : box30328_14_gram94.checkToFrom row30328Orientation.signs (fun _ => false) box30328_14_gram93_left = true :=
  Tree.checkToFrom_close_eq box30328_14_gram94_run (by decide +kernel)

private def box30328_14_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram93_right.bind (run row30328Orientation.signs 32 0x827676b572b586758765b2656583875386538253637265b0865053207210321053b731b7b3a5b1a571a5a175b07380536072b35282305320b2107210321053b731b771a5b073a372a172b052b3a07120b21072103210b0733172b052a051b3a02150b210))).map Grid.toRows)
private def box30328_14_gram95_run0 : Option (Grid 12) := box30328_14_gram95_run0Rows.map Grid.ofRows
private theorem box30328_14_gram95_run0_eq : (box30328_14_gram93_right.bind (run row30328Orientation.signs 32 0x827676b572b586758765b2656583875386538253637265b0865053207210321053b731b7b3a5b1a571a5a175b07380536072b35282305320b2107210321053b731b771a5b073a372a172b052b3a07120b21072103210b0733172b052a051b3a02150b210)) = box30328_14_gram95_run0 := by decide +kernel

private def box30328_14_gram95_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram95_run0.bind (run row30328Orientation.signs 18 0x827676b572b586758765b2656583875386538253637265b0865053207210321053b731b7))).map Grid.toRows)
private def box30328_14_gram95_run32 : Option (Grid 12) := box30328_14_gram95_run32Rows.map Grid.ofRows
private theorem box30328_14_gram95_run32_eq : (box30328_14_gram95_run0.bind (run row30328Orientation.signs 18 0x827676b572b586758765b2656583875386538253637265b0865053207210321053b731b7)) = box30328_14_gram95_run32 := by decide +kernel

private theorem box30328_14_gram95_run : box30328_14_gram93_right.bind (run row30328Orientation.signs 50 0x827676b572b586758765b2656583875386538253637265b0865053207210321053b731b7b3a5b1a571a5a175b07380536072b35282305320b2107210321053b731b771a5b073a372a172b052b3a07120b21072103210b0733172b052a051b3a02150b210) = box30328_14_gram95_run32 :=
  run_from_eq row30328Orientation.signs 32 18 0x827676b572b586758765b2656583875386538253637265b0865053207210321053b731b7b3a5b1a571a5a175b07380536072b35282305320b2107210321053b731b771a5b073a372a172b052b3a07120b21072103210b0733172b052a051b3a02150b210 box30328_14_gram95_run0_eq (box30328_14_gram95_run32_eq)

def box30328_14_gram95 : Tree 12 := .close 50 0x827676b572b586758765b2656583875386538253637265b0865053207210321053b731b7b3a5b1a571a5a175b07380536072b35282305320b2107210321053b731b771a5b073a372a172b052b3a07120b21072103210b0733172b052a051b3a02150b210
private theorem box30328_14_gram95_checked : box30328_14_gram95.checkToFrom row30328Orientation.signs (fun _ => false) box30328_14_gram93_right = true :=
  Tree.checkToFrom_close_eq box30328_14_gram95_run (by decide +kernel)

def box30328_14_gram93 : Tree 12 := .split 39 0x53b7b073b052b3a0b210b073b052b3a0b210b073b3a0b073b052b3a0b210b073b3a0b052b210b073b3a0b073b3a0b073b3a0b3a7b073b3a2a372a0723270721071a5b05272a0a1b7b2a571a5ba75 0 5 (102264373771161) box30328_14_gram94 box30328_14_gram95
private theorem box30328_14_gram93_checked : box30328_14_gram93.checkToFrom row30328Orientation.signs (fun _ => false) box30328_14_gram92_left = true :=
  Tree.checkToFrom_split_eq box30328_14_gram93_run box30328_14_gram93_left_eq box30328_14_gram93_right_eq box30328_14_gram94_checked box30328_14_gram95_checked

private def box30328_14_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram92_right.bind (run row30328Orientation.signs 19 0x537075305320321053b731b7b3a5a37232705320721053a771a5a3723270a1b7b3a7ba7572a0))).map Grid.toRows)
private def box30328_14_gram96_run0 : Option (Grid 12) := box30328_14_gram96_run0Rows.map Grid.ofRows
private theorem box30328_14_gram96_run0_eq : (box30328_14_gram92_right.bind (run row30328Orientation.signs 19 0x537075305320321053b731b7b3a5a37232705320721053a771a5a3723270a1b7b3a7ba7572a0)) = box30328_14_gram96_run0 := by decide +kernel

private theorem box30328_14_gram96_run : box30328_14_gram92_right.bind (run row30328Orientation.signs 19 0x537075305320321053b731b7b3a5a37232705320721053a771a5a3723270a1b7b3a7ba7572a0) = box30328_14_gram96_run0 :=
  box30328_14_gram96_run0_eq

def box30328_14_gram96 : Tree 12 := .close 19 0x537075305320321053b731b7b3a5a37232705320721053a771a5a3723270a1b7b3a7ba7572a0
private theorem box30328_14_gram96_checked : box30328_14_gram96.checkToFrom row30328Orientation.signs (fun _ => false) box30328_14_gram92_right = true :=
  Tree.checkToFrom_close_eq box30328_14_gram96_run (by decide +kernel)

def box30328_14_gram92 : Tree 12 := .split 10 0xa07272a0a1b771a5a07272a0a1b771a5a0727120 5 7 (-141073294250229) box30328_14_gram93 box30328_14_gram96
private theorem box30328_14_gram92_checked : box30328_14_gram92.checkToFrom row30328Orientation.signs (fun _ => false) box30328_14_gram91_left = true :=
  Tree.checkToFrom_split_eq box30328_14_gram92_run box30328_14_gram92_left_eq box30328_14_gram92_right_eq box30328_14_gram93_checked box30328_14_gram96_checked

private def box30328_14_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram91_right.bind (run row30328Orientation.signs 28 0x53a76572a372a072607272a03270a07272a0a07272a0a07272a0a07272a0a07272a0a07272a06372a072712072a6a0738073a67232707230))).map Grid.toRows)
private def box30328_14_gram97_run0 : Option (Grid 12) := box30328_14_gram97_run0Rows.map Grid.ofRows
private theorem box30328_14_gram97_run0_eq : (box30328_14_gram91_right.bind (run row30328Orientation.signs 28 0x53a76572a372a072607272a03270a07272a0a07272a0a07272a0a07272a0a07272a0a07272a06372a072712072a6a0738073a67232707230)) = box30328_14_gram97_run0 := by decide +kernel

private theorem box30328_14_gram97_run : box30328_14_gram91_right.bind (run row30328Orientation.signs 28 0x53a76572a372a072607272a03270a07272a0a07272a0a07272a0a07272a0a07272a0a07272a06372a072712072a6a0738073a67232707230) = box30328_14_gram97_run0 :=
  box30328_14_gram97_run0_eq

private def box30328_14_gram97_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_14_gram97_run0 0 0 5 7 (-141073294250229) false).map Grid.toRows)
private def box30328_14_gram97_left : Option (Grid 12) := box30328_14_gram97_leftRows.map Grid.ofRows
private theorem box30328_14_gram97_left_eq : splitChild? row30328Orientation.signs box30328_14_gram97_run0 0 0 5 7 (-141073294250229) false = box30328_14_gram97_left := by decide +kernel

private def box30328_14_gram97_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_14_gram97_run0 0 0 5 7 (-141073294250229) true).map Grid.toRows)
private def box30328_14_gram97_right : Option (Grid 12) := box30328_14_gram97_rightRows.map Grid.ofRows
private theorem box30328_14_gram97_right_eq : splitChild? row30328Orientation.signs box30328_14_gram97_run0 0 0 5 7 (-141073294250229) true = box30328_14_gram97_right := by decide +kernel

private def box30328_14_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram97_left.bind (run row30328Orientation.signs 32 0x8762873286b03270726082507630852063b882b6b07360738053b052805286b0b3a08650825065205320b21063b853b782b680b6b073607380536072b052b3a072a03270865082306520b21063b853b7b07360738053b3a2a372a0726072b05272a0637032708650532063b853b7b2a7b3a5b2a5ba7580536572a372a07272a0327086505320))).map Grid.toRows)
private def box30328_14_gram98_run0 : Option (Grid 12) := box30328_14_gram98_run0Rows.map Grid.ofRows
private theorem box30328_14_gram98_run0_eq : (box30328_14_gram97_left.bind (run row30328Orientation.signs 32 0x8762873286b03270726082507630852063b882b6b07360738053b052805286b0b3a08650825065205320b21063b853b782b680b6b073607380536072b052b3a072a03270865082306520b21063b853b7b07360738053b3a2a372a0726072b05272a0637032708650532063b853b7b2a7b3a5b2a5ba7580536572a372a07272a0327086505320)) = box30328_14_gram98_run0 := by decide +kernel

private def box30328_14_gram98_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram98_run0.bind (run row30328Orientation.signs 32 0x8762873286b03270726082507630852063b882b6b07360738053b052805286b0b3a08650825065205320b21063b853b782b680b6b073607380536072b052b3a072a032708650))).map Grid.toRows)
private def box30328_14_gram98_run32 : Option (Grid 12) := box30328_14_gram98_run32Rows.map Grid.ofRows
private theorem box30328_14_gram98_run32_eq : (box30328_14_gram98_run0.bind (run row30328Orientation.signs 32 0x8762873286b03270726082507630852063b882b6b07360738053b052805286b0b3a08650825065205320b21063b853b782b680b6b073607380536072b052b3a072a032708650)) = box30328_14_gram98_run32 := by decide +kernel

private def box30328_14_gram98_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram98_run32.bind (run row30328Orientation.signs 3 0x8762873286b0))).map Grid.toRows)
private def box30328_14_gram98_run64 : Option (Grid 12) := box30328_14_gram98_run64Rows.map Grid.ofRows
private theorem box30328_14_gram98_run64_eq : (box30328_14_gram98_run32.bind (run row30328Orientation.signs 3 0x8762873286b0)) = box30328_14_gram98_run64 := by decide +kernel

private theorem box30328_14_gram98_run : box30328_14_gram97_left.bind (run row30328Orientation.signs 67 0x8762873286b03270726082507630852063b882b6b07360738053b052805286b0b3a08650825065205320b21063b853b782b680b6b073607380536072b052b3a072a03270865082306520b21063b853b7b07360738053b3a2a372a0726072b05272a0637032708650532063b853b7b2a7b3a5b2a5ba7580536572a372a07272a0327086505320) = box30328_14_gram98_run64 :=
  run_from_eq row30328Orientation.signs 32 35 0x8762873286b03270726082507630852063b882b6b07360738053b052805286b0b3a08650825065205320b21063b853b782b680b6b073607380536072b052b3a072a03270865082306520b21063b853b7b07360738053b3a2a372a0726072b05272a0637032708650532063b853b7b2a7b3a5b2a5ba7580536572a372a07272a0327086505320 box30328_14_gram98_run0_eq (run_from_eq row30328Orientation.signs 32 3 0x8762873286b03270726082507630852063b882b6b07360738053b052805286b0b3a08650825065205320b21063b853b782b680b6b073607380536072b052b3a072a032708650 box30328_14_gram98_run32_eq (box30328_14_gram98_run64_eq))

def box30328_14_gram98 : Tree 12 := .close 67 0x8762873286b03270726082507630852063b882b6b07360738053b052805286b0b3a08650825065205320b21063b853b782b680b6b073607380536072b052b3a072a03270865082306520b21063b853b7b07360738053b3a2a372a0726072b05272a0637032708650532063b853b7b2a7b3a5b2a5ba7580536572a372a07272a0327086505320
private theorem box30328_14_gram98_checked : box30328_14_gram98.checkToFrom row30328Orientation.signs (fun _ => false) box30328_14_gram97_left = true :=
  Tree.checkToFrom_close_eq box30328_14_gram98_run (by decide +kernel)

private def box30328_14_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram97_right.bind (run row30328Orientation.signs 13 0x1053503131505320321053b731b7b3a7b3a571a5ba755320a120))).map Grid.toRows)
private def box30328_14_gram99_run0 : Option (Grid 12) := box30328_14_gram99_run0Rows.map Grid.ofRows
private theorem box30328_14_gram99_run0_eq : (box30328_14_gram97_right.bind (run row30328Orientation.signs 13 0x1053503131505320321053b731b7b3a7b3a571a5ba755320a120)) = box30328_14_gram99_run0 := by decide +kernel

private theorem box30328_14_gram99_run : box30328_14_gram97_right.bind (run row30328Orientation.signs 13 0x1053503131505320321053b731b7b3a7b3a571a5ba755320a120) = box30328_14_gram99_run0 :=
  box30328_14_gram99_run0_eq

def box30328_14_gram99 : Tree 12 := .close 13 0x1053503131505320321053b731b7b3a7b3a571a5ba755320a120
private theorem box30328_14_gram99_checked : box30328_14_gram99.checkToFrom row30328Orientation.signs (fun _ => false) box30328_14_gram97_right = true :=
  Tree.checkToFrom_close_eq box30328_14_gram99_run (by decide +kernel)

def box30328_14_gram97 : Tree 12 := .split 28 0x53a76572a372a072607272a03270a07272a0a07272a0a07272a0a07272a0a07272a0a07272a06372a072712072a6a0738073a67232707230 5 7 (-141073294250229) box30328_14_gram98 box30328_14_gram99
private theorem box30328_14_gram97_checked : box30328_14_gram97.checkToFrom row30328Orientation.signs (fun _ => false) box30328_14_gram91_right = true :=
  Tree.checkToFrom_split_eq box30328_14_gram97_run box30328_14_gram97_left_eq box30328_14_gram97_right_eq box30328_14_gram98_checked box30328_14_gram99_checked

def box30328_14_gram91 : Tree 12 := .split 3 0x312032102150 0 7 (137029133327610) box30328_14_gram92 box30328_14_gram97
private theorem box30328_14_gram91_checked : box30328_14_gram91.checkToFrom row30328Orientation.signs (fun _ => false) box30328_14_gram85_right = true :=
  Tree.checkToFrom_split_eq box30328_14_gram91_run box30328_14_gram91_left_eq box30328_14_gram91_right_eq box30328_14_gram92_checked box30328_14_gram97_checked

def box30328_14_gram85 : Tree 12 := .split 3 0x65a7a1b5ba75 0 5 (90676120585678) box30328_14_gram86 box30328_14_gram91
theorem box30328_14_gram85_checked : box30328_14_gram85.checkToFrom row30328Orientation.signs (fun _ => false) box30328_14_gram69_right = true :=
  Tree.checkToFrom_split_eq box30328_14_gram85_run box30328_14_gram85_left_eq box30328_14_gram85_right_eq box30328_14_gram86_checked box30328_14_gram91_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
