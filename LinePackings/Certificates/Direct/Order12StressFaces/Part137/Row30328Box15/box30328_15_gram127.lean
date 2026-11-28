module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box15.Bounds

/-! # Gram checks for row 30328 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_15_gram127_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram119_right.bind (run row30328Orientation.signs 1 0x7230))).map Grid.toRows)
private def box30328_15_gram127_run0 : Option (Grid 12) := box30328_15_gram127_run0Rows.map Grid.ofRows
private theorem box30328_15_gram127_run0_eq : (box30328_15_gram119_right.bind (run row30328Orientation.signs 1 0x7230)) = box30328_15_gram127_run0 := by decide +kernel

private theorem box30328_15_gram127_run : box30328_15_gram119_right.bind (run row30328Orientation.signs 1 0x7230) = box30328_15_gram127_run0 :=
  box30328_15_gram127_run0_eq

private def box30328_15_gram127_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_15_gram127_run0 0 0 5 7 (-185025801520688) false).map Grid.toRows)
private def box30328_15_gram127_left : Option (Grid 12) := box30328_15_gram127_leftRows.map Grid.ofRows
private theorem box30328_15_gram127_left_eq : splitChild? row30328Orientation.signs box30328_15_gram127_run0 0 0 5 7 (-185025801520688) false = box30328_15_gram127_left := by decide +kernel

private def box30328_15_gram127_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_15_gram127_run0 0 0 5 7 (-185025801520688) true).map Grid.toRows)
private def box30328_15_gram127_right : Option (Grid 12) := box30328_15_gram127_rightRows.map Grid.ofRows
private theorem box30328_15_gram127_right_eq : splitChild? row30328Orientation.signs box30328_15_gram127_run0 0 0 5 7 (-185025801520688) true = box30328_15_gram127_right := by decide +kernel

private def box30328_15_gram128_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram127_left.bind (run row30328Orientation.signs 4 0xa8b5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_15_gram128_run0 : Option (Grid 12) := box30328_15_gram128_run0Rows.map Grid.ofRows
private theorem box30328_15_gram128_run0_eq : (box30328_15_gram127_left.bind (run row30328Orientation.signs 4 0xa8b5a1b5b2a5ba75)) = box30328_15_gram128_run0 := by decide +kernel

private theorem box30328_15_gram128_run : box30328_15_gram127_left.bind (run row30328Orientation.signs 4 0xa8b5a1b5b2a5ba75) = box30328_15_gram128_run0 :=
  box30328_15_gram128_run0_eq

private def box30328_15_gram128_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_15_gram128_run0 0 0 0 5 (125781897624851) false).map Grid.toRows)
private def box30328_15_gram128_left : Option (Grid 12) := box30328_15_gram128_leftRows.map Grid.ofRows
private theorem box30328_15_gram128_left_eq : splitChild? row30328Orientation.signs box30328_15_gram128_run0 0 0 0 5 (125781897624851) false = box30328_15_gram128_left := by decide +kernel

private def box30328_15_gram128_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_15_gram128_run0 0 0 0 5 (125781897624851) true).map Grid.toRows)
private def box30328_15_gram128_right : Option (Grid 12) := box30328_15_gram128_rightRows.map Grid.ofRows
private theorem box30328_15_gram128_right_eq : splitChild? row30328Orientation.signs box30328_15_gram128_run0 0 0 0 5 (125781897624851) true = box30328_15_gram128_right := by decide +kernel

private def box30328_15_gram129_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram128_left.bind (run row30328Orientation.signs 32 0xb3a072b571a5b073a372a051a1b0b3a072a0b210321031b771a5b073b3a0a370a120a0b5b052a051a1b071b0b210a0b571a5b073b052b3a0a3703120b210a0b5b0a5b052a0512150))).map Grid.toRows)
private def box30328_15_gram129_run0 : Option (Grid 12) := box30328_15_gram129_run0Rows.map Grid.ofRows
private theorem box30328_15_gram129_run0_eq : (box30328_15_gram128_left.bind (run row30328Orientation.signs 32 0xb3a072b571a5b073a372a051a1b0b3a072a0b210321031b771a5b073b3a0a370a120a0b5b052a051a1b071b0b210a0b571a5b073b052b3a0a3703120b210a0b5b0a5b052a0512150)) = box30328_15_gram129_run0 := by decide +kernel

private def box30328_15_gram129_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram129_run0.bind (run row30328Orientation.signs 4 0xb3a072b571a5b073))).map Grid.toRows)
private def box30328_15_gram129_run32 : Option (Grid 12) := box30328_15_gram129_run32Rows.map Grid.ofRows
private theorem box30328_15_gram129_run32_eq : (box30328_15_gram129_run0.bind (run row30328Orientation.signs 4 0xb3a072b571a5b073)) = box30328_15_gram129_run32 := by decide +kernel

private theorem box30328_15_gram129_run : box30328_15_gram128_left.bind (run row30328Orientation.signs 36 0xb3a072b571a5b073a372a051a1b0b3a072a0b210321031b771a5b073b3a0a370a120a0b5b052a051a1b071b0b210a0b571a5b073b052b3a0a3703120b210a0b5b0a5b052a0512150) = box30328_15_gram129_run32 :=
  run_from_eq row30328Orientation.signs 32 4 0xb3a072b571a5b073a372a051a1b0b3a072a0b210321031b771a5b073b3a0a370a120a0b5b052a051a1b071b0b210a0b571a5b073b052b3a0a3703120b210a0b5b0a5b052a0512150 box30328_15_gram129_run0_eq (box30328_15_gram129_run32_eq)

private def box30328_15_gram129_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_15_gram129_run32 0 0 0 7 (102650048262244) false).map Grid.toRows)
private def box30328_15_gram129_left : Option (Grid 12) := box30328_15_gram129_leftRows.map Grid.ofRows
private theorem box30328_15_gram129_left_eq : splitChild? row30328Orientation.signs box30328_15_gram129_run32 0 0 0 7 (102650048262244) false = box30328_15_gram129_left := by decide +kernel

private def box30328_15_gram129_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_15_gram129_run32 0 0 0 7 (102650048262244) true).map Grid.toRows)
private def box30328_15_gram129_right : Option (Grid 12) := box30328_15_gram129_rightRows.map Grid.ofRows
private theorem box30328_15_gram129_right_eq : splitChild? row30328Orientation.signs box30328_15_gram129_run32 0 0 0 7 (102650048262244) true = box30328_15_gram129_right := by decide +kernel

private def box30328_15_gram130_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram129_left.bind (run row30328Orientation.signs 12 0x3210607272a0b3703170b25031b787b3b073a07271b0b370))).map Grid.toRows)
private def box30328_15_gram130_run0 : Option (Grid 12) := box30328_15_gram130_run0Rows.map Grid.ofRows
private theorem box30328_15_gram130_run0_eq : (box30328_15_gram129_left.bind (run row30328Orientation.signs 12 0x3210607272a0b3703170b25031b787b3b073a07271b0b370)) = box30328_15_gram130_run0 := by decide +kernel

private theorem box30328_15_gram130_run : box30328_15_gram129_left.bind (run row30328Orientation.signs 12 0x3210607272a0b3703170b25031b787b3b073a07271b0b370) = box30328_15_gram130_run0 :=
  box30328_15_gram130_run0_eq

private def box30328_15_gram130_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_15_gram130_run0 0 0 5 7 (-195884585957332) false).map Grid.toRows)
private def box30328_15_gram130_left : Option (Grid 12) := box30328_15_gram130_leftRows.map Grid.ofRows
private theorem box30328_15_gram130_left_eq : splitChild? row30328Orientation.signs box30328_15_gram130_run0 0 0 5 7 (-195884585957332) false = box30328_15_gram130_left := by decide +kernel

private def box30328_15_gram130_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_15_gram130_run0 0 0 5 7 (-195884585957332) true).map Grid.toRows)
private def box30328_15_gram130_right : Option (Grid 12) := box30328_15_gram130_rightRows.map Grid.ofRows
private theorem box30328_15_gram130_right_eq : splitChild? row30328Orientation.signs box30328_15_gram130_run0 0 0 5 7 (-195884585957332) true = box30328_15_gram130_right := by decide +kernel

private def box30328_15_gram131_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram130_left.bind (run row30328Orientation.signs 32 0x621061a960b880b6918480736073987291726172876260528732a632a132813263b882b692a66583a253825397a28672a372637287628732a6b07130321082b692a686738753a2538253a672a37263726072a6b03170823053b772b5a0b571a5ba758073))).map Grid.toRows)
private def box30328_15_gram131_run0 : Option (Grid 12) := box30328_15_gram131_run0Rows.map Grid.ofRows
private theorem box30328_15_gram131_run0_eq : (box30328_15_gram130_left.bind (run row30328Orientation.signs 32 0x621061a960b880b6918480736073987291726172876260528732a632a132813263b882b692a66583a253825397a28672a372637287628732a6b07130321082b692a686738753a2538253a672a37263726072a6b03170823053b772b5a0b571a5ba758073)) = box30328_15_gram131_run0 := by decide +kernel

private def box30328_15_gram131_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram131_run0.bind (run row30328Orientation.signs 18 0x621061a960b880b6918480736073987291726172876260528732a632a132813263b882b6))).map Grid.toRows)
private def box30328_15_gram131_run32 : Option (Grid 12) := box30328_15_gram131_run32Rows.map Grid.ofRows
private theorem box30328_15_gram131_run32_eq : (box30328_15_gram131_run0.bind (run row30328Orientation.signs 18 0x621061a960b880b6918480736073987291726172876260528732a632a132813263b882b6)) = box30328_15_gram131_run32 := by decide +kernel

private theorem box30328_15_gram131_run : box30328_15_gram130_left.bind (run row30328Orientation.signs 50 0x621061a960b880b6918480736073987291726172876260528732a632a132813263b882b692a66583a253825397a28672a372637287628732a6b07130321082b692a686738753a2538253a672a37263726072a6b03170823053b772b5a0b571a5ba758073) = box30328_15_gram131_run32 :=
  run_from_eq row30328Orientation.signs 32 18 0x621061a960b880b6918480736073987291726172876260528732a632a132813263b882b692a66583a253825397a28672a372637287628732a6b07130321082b692a686738753a2538253a672a37263726072a6b03170823053b772b5a0b571a5ba758073 box30328_15_gram131_run0_eq (box30328_15_gram131_run32_eq)

def box30328_15_gram131 : Tree 12 := .close 50 0x621061a960b880b6918480736073987291726172876260528732a632a132813263b882b692a66583a253825397a28672a372637287628732a6b07130321082b692a686738753a2538253a672a37263726072a6b03170823053b772b5a0b571a5ba758073
private theorem box30328_15_gram131_checked : box30328_15_gram131.checkToFrom row30328Orientation.signs (fun _ => false) box30328_15_gram130_left = true :=
  Tree.checkToFrom_close_eq box30328_15_gram131_run (by decide +kernel)

private def box30328_15_gram132_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram130_right.bind (run row30328Orientation.signs 24 0x327676b572b56385b265658386536372653272a05320321063b886738753a253a3726372a0723170721053b772b571a5))).map Grid.toRows)
private def box30328_15_gram132_run0 : Option (Grid 12) := box30328_15_gram132_run0Rows.map Grid.ofRows
private theorem box30328_15_gram132_run0_eq : (box30328_15_gram130_right.bind (run row30328Orientation.signs 24 0x327676b572b56385b265658386536372653272a05320321063b886738753a253a3726372a0723170721053b772b571a5)) = box30328_15_gram132_run0 := by decide +kernel

private theorem box30328_15_gram132_run : box30328_15_gram130_right.bind (run row30328Orientation.signs 24 0x327676b572b56385b265658386536372653272a05320321063b886738753a253a3726372a0723170721053b772b571a5) = box30328_15_gram132_run0 :=
  box30328_15_gram132_run0_eq

def box30328_15_gram132 : Tree 12 := .close 24 0x327676b572b56385b265658386536372653272a05320321063b886738753a253a3726372a0723170721053b772b571a5
private theorem box30328_15_gram132_checked : box30328_15_gram132.checkToFrom row30328Orientation.signs (fun _ => false) box30328_15_gram130_right = true :=
  Tree.checkToFrom_close_eq box30328_15_gram132_run (by decide +kernel)

def box30328_15_gram130 : Tree 12 := .split 12 0x3210607272a0b3703170b25031b787b3b073a07271b0b370 5 7 (-195884585957332) box30328_15_gram131 box30328_15_gram132
private theorem box30328_15_gram130_checked : box30328_15_gram130.checkToFrom row30328Orientation.signs (fun _ => false) box30328_15_gram129_left = true :=
  Tree.checkToFrom_split_eq box30328_15_gram130_run box30328_15_gram130_left_eq box30328_15_gram130_right_eq box30328_15_gram131_checked box30328_15_gram132_checked

private def box30328_15_gram133_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram129_right.bind (run row30328Orientation.signs 32 0x30767685638565836073856386535382607287326370726082507620652063b880b6827680736073726386538732653287b032a063b882b680b68653a37265b032a0637063b8a372a072607232a0865053b772b5605265b0b370b250b07380736572a3726372a0726072b3707230))).map Grid.toRows)
private def box30328_15_gram133_run0 : Option (Grid 12) := box30328_15_gram133_run0Rows.map Grid.ofRows
private theorem box30328_15_gram133_run0_eq : (box30328_15_gram129_right.bind (run row30328Orientation.signs 32 0x30767685638565836073856386535382607287326370726082507620652063b880b6827680736073726386538732653287b032a063b882b680b68653a37265b032a0637063b8a372a072607232a0865053b772b5605265b0b370b250b07380736572a3726372a0726072b3707230)) = box30328_15_gram133_run0 := by decide +kernel

private def box30328_15_gram133_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram133_run0.bind (run row30328Orientation.signs 23 0x30767685638565836073856386535382607287326370726082507620652063b880b6827680736073726386538732))).map Grid.toRows)
private def box30328_15_gram133_run32 : Option (Grid 12) := box30328_15_gram133_run32Rows.map Grid.ofRows
private theorem box30328_15_gram133_run32_eq : (box30328_15_gram133_run0.bind (run row30328Orientation.signs 23 0x30767685638565836073856386535382607287326370726082507620652063b880b6827680736073726386538732)) = box30328_15_gram133_run32 := by decide +kernel

private theorem box30328_15_gram133_run : box30328_15_gram129_right.bind (run row30328Orientation.signs 55 0x30767685638565836073856386535382607287326370726082507620652063b880b6827680736073726386538732653287b032a063b882b680b68653a37265b032a0637063b8a372a072607232a0865053b772b5605265b0b370b250b07380736572a3726372a0726072b3707230) = box30328_15_gram133_run32 :=
  run_from_eq row30328Orientation.signs 32 23 0x30767685638565836073856386535382607287326370726082507620652063b880b6827680736073726386538732653287b032a063b882b680b68653a37265b032a0637063b8a372a072607232a0865053b772b5605265b0b370b250b07380736572a3726372a0726072b3707230 box30328_15_gram133_run0_eq (box30328_15_gram133_run32_eq)

def box30328_15_gram133 : Tree 12 := .close 55 0x30767685638565836073856386535382607287326370726082507620652063b880b6827680736073726386538732653287b032a063b882b680b68653a37265b032a0637063b8a372a072607232a0865053b772b5605265b0b370b250b07380736572a3726372a0726072b3707230
private theorem box30328_15_gram133_checked : box30328_15_gram133.checkToFrom row30328Orientation.signs (fun _ => false) box30328_15_gram129_right = true :=
  Tree.checkToFrom_close_eq box30328_15_gram133_run (by decide +kernel)

def box30328_15_gram129 : Tree 12 := .split 36 0xb3a072b571a5b073a372a051a1b0b3a072a0b210321031b771a5b073b3a0a370a120a0b5b052a051a1b071b0b210a0b571a5b073b052b3a0a3703120b210a0b5b0a5b052a0512150 0 7 (102650048262244) box30328_15_gram130 box30328_15_gram133
private theorem box30328_15_gram129_checked : box30328_15_gram129.checkToFrom row30328Orientation.signs (fun _ => false) box30328_15_gram128_left = true :=
  Tree.checkToFrom_split_eq box30328_15_gram129_run box30328_15_gram129_left_eq box30328_15_gram129_right_eq box30328_15_gram130_checked box30328_15_gram133_checked

private def box30328_15_gram134_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram128_right.bind (run row30328Orientation.signs 16 0xb3a071a5b0a5b052a051a1b0a3703120b2104210a0b5b0a5b052a05140512150))).map Grid.toRows)
private def box30328_15_gram134_run0 : Option (Grid 12) := box30328_15_gram134_run0Rows.map Grid.ofRows
private theorem box30328_15_gram134_run0_eq : (box30328_15_gram128_right.bind (run row30328Orientation.signs 16 0xb3a071a5b0a5b052a051a1b0a3703120b2104210a0b5b0a5b052a05140512150)) = box30328_15_gram134_run0 := by decide +kernel

private theorem box30328_15_gram134_run : box30328_15_gram128_right.bind (run row30328Orientation.signs 16 0xb3a071a5b0a5b052a051a1b0a3703120b2104210a0b5b0a5b052a05140512150) = box30328_15_gram134_run0 :=
  box30328_15_gram134_run0_eq

private def box30328_15_gram134_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_15_gram134_run0 0 0 0 7 (102650048262244) false).map Grid.toRows)
private def box30328_15_gram134_left : Option (Grid 12) := box30328_15_gram134_leftRows.map Grid.ofRows
private theorem box30328_15_gram134_left_eq : splitChild? row30328Orientation.signs box30328_15_gram134_run0 0 0 0 7 (102650048262244) false = box30328_15_gram134_left := by decide +kernel

private def box30328_15_gram134_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_15_gram134_run0 0 0 0 7 (102650048262244) true).map Grid.toRows)
private def box30328_15_gram134_right : Option (Grid 12) := box30328_15_gram134_rightRows.map Grid.ofRows
private theorem box30328_15_gram134_right_eq : splitChild? row30328Orientation.signs box30328_15_gram134_run0 0 0 0 7 (102650048262244) true = box30328_15_gram134_right := by decide +kernel

private def box30328_15_gram135_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram134_left.bind (run row30328Orientation.signs 6 0x3210317031b787b371b0b370))).map Grid.toRows)
private def box30328_15_gram135_run0 : Option (Grid 12) := box30328_15_gram135_run0Rows.map Grid.ofRows
private theorem box30328_15_gram135_run0_eq : (box30328_15_gram134_left.bind (run row30328Orientation.signs 6 0x3210317031b787b371b0b370)) = box30328_15_gram135_run0 := by decide +kernel

private theorem box30328_15_gram135_run : box30328_15_gram134_left.bind (run row30328Orientation.signs 6 0x3210317031b787b371b0b370) = box30328_15_gram135_run0 :=
  box30328_15_gram135_run0_eq

private def box30328_15_gram135_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_15_gram135_run0 0 0 5 7 (-195884585957332) false).map Grid.toRows)
private def box30328_15_gram135_left : Option (Grid 12) := box30328_15_gram135_leftRows.map Grid.ofRows
private theorem box30328_15_gram135_left_eq : splitChild? row30328Orientation.signs box30328_15_gram135_run0 0 0 5 7 (-195884585957332) false = box30328_15_gram135_left := by decide +kernel

private def box30328_15_gram135_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_15_gram135_run0 0 0 5 7 (-195884585957332) true).map Grid.toRows)
private def box30328_15_gram135_right : Option (Grid 12) := box30328_15_gram135_rightRows.map Grid.ofRows
private theorem box30328_15_gram135_right_eq : splitChild? row30328Orientation.signs box30328_15_gram135_run0 0 0 5 7 (-195884585957332) true = box30328_15_gram135_right := by decide +kernel

private def box30328_15_gram136_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram135_left.bind (run row30328Orientation.signs 32 0x928442a39263a253825393a2538243829872427193a07480873063b8827674838073a25397a290a28672a3726372876280528732321043b882b692a68653a253825374b1a6b065b06570317063b853b7a0b571a5b0a5ba75867382738753a672a37263726072537072507150))).map Grid.toRows)
private def box30328_15_gram136_run0 : Option (Grid 12) := box30328_15_gram136_run0Rows.map Grid.ofRows
private theorem box30328_15_gram136_run0_eq : (box30328_15_gram135_left.bind (run row30328Orientation.signs 32 0x928442a39263a253825393a2538243829872427193a07480873063b8827674838073a25397a290a28672a3726372876280528732321043b882b692a68653a253825374b1a6b065b06570317063b853b7a0b571a5b0a5ba75867382738753a672a37263726072537072507150)) = box30328_15_gram136_run0 := by decide +kernel

private def box30328_15_gram136_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram136_run0.bind (run row30328Orientation.signs 22 0x928442a39263a253825393a2538243829872427193a07480873063b8827674838073a25397a290a28672a372))).map Grid.toRows)
private def box30328_15_gram136_run32 : Option (Grid 12) := box30328_15_gram136_run32Rows.map Grid.ofRows
private theorem box30328_15_gram136_run32_eq : (box30328_15_gram136_run0.bind (run row30328Orientation.signs 22 0x928442a39263a253825393a2538243829872427193a07480873063b8827674838073a25397a290a28672a372)) = box30328_15_gram136_run32 := by decide +kernel

private theorem box30328_15_gram136_run : box30328_15_gram135_left.bind (run row30328Orientation.signs 54 0x928442a39263a253825393a2538243829872427193a07480873063b8827674838073a25397a290a28672a3726372876280528732321043b882b692a68653a253825374b1a6b065b06570317063b853b7a0b571a5b0a5ba75867382738753a672a37263726072537072507150) = box30328_15_gram136_run32 :=
  run_from_eq row30328Orientation.signs 32 22 0x928442a39263a253825393a2538243829872427193a07480873063b8827674838073a25397a290a28672a3726372876280528732321043b882b692a68653a253825374b1a6b065b06570317063b853b7a0b571a5b0a5ba75867382738753a672a37263726072537072507150 box30328_15_gram136_run0_eq (box30328_15_gram136_run32_eq)

def box30328_15_gram136 : Tree 12 := .close 54 0x928442a39263a253825393a2538243829872427193a07480873063b8827674838073a25397a290a28672a3726372876280528732321043b882b692a68653a253825374b1a6b065b06570317063b853b7a0b571a5b0a5ba75867382738753a672a37263726072537072507150
private theorem box30328_15_gram136_checked : box30328_15_gram136.checkToFrom row30328Orientation.signs (fun _ => false) box30328_15_gram135_left = true :=
  Tree.checkToFrom_close_eq box30328_15_gram136_run (by decide +kernel)

private def box30328_15_gram137_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram135_right.bind (run row30328Orientation.signs 32 0x8653638285625362865263528532653263b882b66583865382536372653265a072a0321063b853b7867382738753a253a3726372607272a0b370317053b772b5a0b571a5b0a5ba75))).map Grid.toRows)
private def box30328_15_gram137_run0 : Option (Grid 12) := box30328_15_gram137_run0Rows.map Grid.ofRows
private theorem box30328_15_gram137_run0_eq : (box30328_15_gram135_right.bind (run row30328Orientation.signs 32 0x8653638285625362865263528532653263b882b66583865382536372653265a072a0321063b853b7867382738753a253a3726372607272a0b370317053b772b5a0b571a5b0a5ba75)) = box30328_15_gram137_run0 := by decide +kernel

private def box30328_15_gram137_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram137_run0.bind (run row30328Orientation.signs 4 0x8653638285625362))).map Grid.toRows)
private def box30328_15_gram137_run32 : Option (Grid 12) := box30328_15_gram137_run32Rows.map Grid.ofRows
private theorem box30328_15_gram137_run32_eq : (box30328_15_gram137_run0.bind (run row30328Orientation.signs 4 0x8653638285625362)) = box30328_15_gram137_run32 := by decide +kernel

private theorem box30328_15_gram137_run : box30328_15_gram135_right.bind (run row30328Orientation.signs 36 0x8653638285625362865263528532653263b882b66583865382536372653265a072a0321063b853b7867382738753a253a3726372607272a0b370317053b772b5a0b571a5b0a5ba75) = box30328_15_gram137_run32 :=
  run_from_eq row30328Orientation.signs 32 4 0x8653638285625362865263528532653263b882b66583865382536372653265a072a0321063b853b7867382738753a253a3726372607272a0b370317053b772b5a0b571a5b0a5ba75 box30328_15_gram137_run0_eq (box30328_15_gram137_run32_eq)

def box30328_15_gram137 : Tree 12 := .close 36 0x8653638285625362865263528532653263b882b66583865382536372653265a072a0321063b853b7867382738753a253a3726372607272a0b370317053b772b5a0b571a5b0a5ba75
private theorem box30328_15_gram137_checked : box30328_15_gram137.checkToFrom row30328Orientation.signs (fun _ => false) box30328_15_gram135_right = true :=
  Tree.checkToFrom_close_eq box30328_15_gram137_run (by decide +kernel)

def box30328_15_gram135 : Tree 12 := .split 6 0x3210317031b787b371b0b370 5 7 (-195884585957332) box30328_15_gram136 box30328_15_gram137
private theorem box30328_15_gram135_checked : box30328_15_gram135.checkToFrom row30328Orientation.signs (fun _ => false) box30328_15_gram134_left = true :=
  Tree.checkToFrom_split_eq box30328_15_gram135_run box30328_15_gram135_left_eq box30328_15_gram135_right_eq box30328_15_gram136_checked box30328_15_gram137_checked

private def box30328_15_gram138_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram134_right.bind (run row30328Orientation.signs 21 0x63b886baa853a37232a0a37265a032a0a6b0b370ba5053b7b073a672a372a0726072b370327072507230))).map Grid.toRows)
private def box30328_15_gram138_run0 : Option (Grid 12) := box30328_15_gram138_run0Rows.map Grid.ofRows
private theorem box30328_15_gram138_run0_eq : (box30328_15_gram134_right.bind (run row30328Orientation.signs 21 0x63b886baa853a37232a0a37265a032a0a6b0b370ba5053b7b073a672a372a0726072b370327072507230)) = box30328_15_gram138_run0 := by decide +kernel

private theorem box30328_15_gram138_run : box30328_15_gram134_right.bind (run row30328Orientation.signs 21 0x63b886baa853a37232a0a37265a032a0a6b0b370ba5053b7b073a672a372a0726072b370327072507230) = box30328_15_gram138_run0 :=
  box30328_15_gram138_run0_eq

private def box30328_15_gram138_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_15_gram138_run0 0 0 5 7 (-195884585957332) false).map Grid.toRows)
private def box30328_15_gram138_left : Option (Grid 12) := box30328_15_gram138_leftRows.map Grid.ofRows
private theorem box30328_15_gram138_left_eq : splitChild? row30328Orientation.signs box30328_15_gram138_run0 0 0 5 7 (-195884585957332) false = box30328_15_gram138_left := by decide +kernel

private def box30328_15_gram138_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_15_gram138_run0 0 0 5 7 (-195884585957332) true).map Grid.toRows)
private def box30328_15_gram138_right : Option (Grid 12) := box30328_15_gram138_rightRows.map Grid.ofRows
private theorem box30328_15_gram138_right_eq : splitChild? row30328Orientation.signs box30328_15_gram138_run0 0 0 5 7 (-195884585957332) true = box30328_15_gram138_right := by decide +kernel

private def box30328_15_gram139_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram138_left.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_15_gram139_run0 : Option (Grid 12) := box30328_15_gram139_run0Rows.map Grid.ofRows
private theorem box30328_15_gram139_run0_eq : (box30328_15_gram138_left.bind (run row30328Orientation.signs 1 0x7150)) = box30328_15_gram139_run0 := by decide +kernel

private theorem box30328_15_gram139_run : box30328_15_gram138_left.bind (run row30328Orientation.signs 1 0x7150) = box30328_15_gram139_run0 :=
  box30328_15_gram139_run0_eq

def box30328_15_gram139 : Tree 12 := .close 1 0x7150
private theorem box30328_15_gram139_checked : box30328_15_gram139.checkToFrom row30328Orientation.signs (fun _ => false) box30328_15_gram138_left = true :=
  Tree.checkToFrom_close_eq box30328_15_gram139_run (by decide +kernel)

private def box30328_15_gram140_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram138_right.bind (run row30328Orientation.signs 15 0x6073605263b865838653637265b086a032a053b7a0b5ba75807387535370))).map Grid.toRows)
private def box30328_15_gram140_run0 : Option (Grid 12) := box30328_15_gram140_run0Rows.map Grid.ofRows
private theorem box30328_15_gram140_run0_eq : (box30328_15_gram138_right.bind (run row30328Orientation.signs 15 0x6073605263b865838653637265b086a032a053b7a0b5ba75807387535370)) = box30328_15_gram140_run0 := by decide +kernel

private theorem box30328_15_gram140_run : box30328_15_gram138_right.bind (run row30328Orientation.signs 15 0x6073605263b865838653637265b086a032a053b7a0b5ba75807387535370) = box30328_15_gram140_run0 :=
  box30328_15_gram140_run0_eq

def box30328_15_gram140 : Tree 12 := .close 15 0x6073605263b865838653637265b086a032a053b7a0b5ba75807387535370
private theorem box30328_15_gram140_checked : box30328_15_gram140.checkToFrom row30328Orientation.signs (fun _ => false) box30328_15_gram138_right = true :=
  Tree.checkToFrom_close_eq box30328_15_gram140_run (by decide +kernel)

def box30328_15_gram138 : Tree 12 := .split 21 0x63b886baa853a37232a0a37265a032a0a6b0b370ba5053b7b073a672a372a0726072b370327072507230 5 7 (-195884585957332) box30328_15_gram139 box30328_15_gram140
private theorem box30328_15_gram138_checked : box30328_15_gram138.checkToFrom row30328Orientation.signs (fun _ => false) box30328_15_gram134_right = true :=
  Tree.checkToFrom_split_eq box30328_15_gram138_run box30328_15_gram138_left_eq box30328_15_gram138_right_eq box30328_15_gram139_checked box30328_15_gram140_checked

def box30328_15_gram134 : Tree 12 := .split 16 0xb3a071a5b0a5b052a051a1b0a3703120b2104210a0b5b0a5b052a05140512150 0 7 (102650048262244) box30328_15_gram135 box30328_15_gram138
private theorem box30328_15_gram134_checked : box30328_15_gram134.checkToFrom row30328Orientation.signs (fun _ => false) box30328_15_gram128_right = true :=
  Tree.checkToFrom_split_eq box30328_15_gram134_run box30328_15_gram134_left_eq box30328_15_gram134_right_eq box30328_15_gram135_checked box30328_15_gram138_checked

def box30328_15_gram128 : Tree 12 := .split 4 0xa8b5a1b5b2a5ba75 0 5 (125781897624851) box30328_15_gram129 box30328_15_gram134
private theorem box30328_15_gram128_checked : box30328_15_gram128.checkToFrom row30328Orientation.signs (fun _ => false) box30328_15_gram127_left = true :=
  Tree.checkToFrom_split_eq box30328_15_gram128_run box30328_15_gram128_left_eq box30328_15_gram128_right_eq box30328_15_gram129_checked box30328_15_gram134_checked

private def box30328_15_gram141_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram127_right.bind (run row30328Orientation.signs 5 0x71a572b5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_15_gram141_run0 : Option (Grid 12) := box30328_15_gram141_run0Rows.map Grid.ofRows
private theorem box30328_15_gram141_run0_eq : (box30328_15_gram127_right.bind (run row30328Orientation.signs 5 0x71a572b5a1b5b2a5ba75)) = box30328_15_gram141_run0 := by decide +kernel

private theorem box30328_15_gram141_run : box30328_15_gram127_right.bind (run row30328Orientation.signs 5 0x71a572b5a1b5b2a5ba75) = box30328_15_gram141_run0 :=
  box30328_15_gram141_run0_eq

private def box30328_15_gram141_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_15_gram141_run0 0 0 0 5 (125781897624851) false).map Grid.toRows)
private def box30328_15_gram141_left : Option (Grid 12) := box30328_15_gram141_leftRows.map Grid.ofRows
private theorem box30328_15_gram141_left_eq : splitChild? row30328Orientation.signs box30328_15_gram141_run0 0 0 0 5 (125781897624851) false = box30328_15_gram141_left := by decide +kernel

private def box30328_15_gram141_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_15_gram141_run0 0 0 0 5 (125781897624851) true).map Grid.toRows)
private def box30328_15_gram141_right : Option (Grid 12) := box30328_15_gram141_rightRows.map Grid.ofRows
private theorem box30328_15_gram141_right_eq : splitChild? row30328Orientation.signs box30328_15_gram141_run0 0 0 0 5 (125781897624851) true = box30328_15_gram141_right := by decide +kernel

private def box30328_15_gram142_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram141_left.bind (run row30328Orientation.signs 4 0x31207210a0512150))).map Grid.toRows)
private def box30328_15_gram142_run0 : Option (Grid 12) := box30328_15_gram142_run0Rows.map Grid.ofRows
private theorem box30328_15_gram142_run0_eq : (box30328_15_gram141_left.bind (run row30328Orientation.signs 4 0x31207210a0512150)) = box30328_15_gram142_run0 := by decide +kernel

private theorem box30328_15_gram142_run : box30328_15_gram141_left.bind (run row30328Orientation.signs 4 0x31207210a0512150) = box30328_15_gram142_run0 :=
  box30328_15_gram142_run0_eq

private def box30328_15_gram142_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_15_gram142_run0 0 0 0 7 (102650048262244) false).map Grid.toRows)
private def box30328_15_gram142_left : Option (Grid 12) := box30328_15_gram142_leftRows.map Grid.ofRows
private theorem box30328_15_gram142_left_eq : splitChild? row30328Orientation.signs box30328_15_gram142_run0 0 0 0 7 (102650048262244) false = box30328_15_gram142_left := by decide +kernel

private def box30328_15_gram142_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_15_gram142_run0 0 0 0 7 (102650048262244) true).map Grid.toRows)
private def box30328_15_gram142_right : Option (Grid 12) := box30328_15_gram142_rightRows.map Grid.ofRows
private theorem box30328_15_gram142_right_eq : splitChild? row30328Orientation.signs box30328_15_gram142_run0 0 0 0 7 (102650048262244) true = box30328_15_gram142_right := by decide +kernel

private def box30328_15_gram143_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram142_left.bind (run row30328Orientation.signs 31 0x20b5b26565838653637286b165b05320321053b761726072b271b071b3a031707120721031b7a0b772b571a5b073b3a2a372a172b052b271327071207210))).map Grid.toRows)
private def box30328_15_gram143_run0 : Option (Grid 12) := box30328_15_gram143_run0Rows.map Grid.ofRows
private theorem box30328_15_gram143_run0_eq : (box30328_15_gram142_left.bind (run row30328Orientation.signs 31 0x20b5b26565838653637286b165b05320321053b761726072b271b071b3a031707120721031b7a0b772b571a5b073b3a2a372a172b052b271327071207210)) = box30328_15_gram143_run0 := by decide +kernel

private theorem box30328_15_gram143_run : box30328_15_gram142_left.bind (run row30328Orientation.signs 31 0x20b5b26565838653637286b165b05320321053b761726072b271b071b3a031707120721031b7a0b772b571a5b073b3a2a372a172b052b271327071207210) = box30328_15_gram143_run0 :=
  box30328_15_gram143_run0_eq

def box30328_15_gram143 : Tree 12 := .close 31 0x20b5b26565838653637286b165b05320321053b761726072b271b071b3a031707120721031b7a0b772b571a5b073b3a2a372a172b052b271327071207210
private theorem box30328_15_gram143_checked : box30328_15_gram143.checkToFrom row30328Orientation.signs (fun _ => false) box30328_15_gram142_left = true :=
  Tree.checkToFrom_close_eq box30328_15_gram143_run (by decide +kernel)

private def box30328_15_gram144_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram142_right.bind (run row30328Orientation.signs 32 0x768386738762873286a063b882b686738073a85387538253a672a3726372a072635265b0823053203210a8b753b787b3b0736072b3703170721031b771a5b073b052a051b3a0a1207120b210b0738073b3a2a372a072b05232707230))).map Grid.toRows)
private def box30328_15_gram144_run0 : Option (Grid 12) := box30328_15_gram144_run0Rows.map Grid.ofRows
private theorem box30328_15_gram144_run0_eq : (box30328_15_gram142_right.bind (run row30328Orientation.signs 32 0x768386738762873286a063b882b686738073a85387538253a672a3726372a072635265b0823053203210a8b753b787b3b0736072b3703170721031b771a5b073b052a051b3a0a1207120b210b0738073b3a2a372a072b05232707230)) = box30328_15_gram144_run0 := by decide +kernel

private def box30328_15_gram144_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram144_run0.bind (run row30328Orientation.signs 14 0x768386738762873286a063b882b686738073a85387538253a672a372))).map Grid.toRows)
private def box30328_15_gram144_run32 : Option (Grid 12) := box30328_15_gram144_run32Rows.map Grid.ofRows
private theorem box30328_15_gram144_run32_eq : (box30328_15_gram144_run0.bind (run row30328Orientation.signs 14 0x768386738762873286a063b882b686738073a85387538253a672a372)) = box30328_15_gram144_run32 := by decide +kernel

private theorem box30328_15_gram144_run : box30328_15_gram142_right.bind (run row30328Orientation.signs 46 0x768386738762873286a063b882b686738073a85387538253a672a3726372a072635265b0823053203210a8b753b787b3b0736072b3703170721031b771a5b073b052a051b3a0a1207120b210b0738073b3a2a372a072b05232707230) = box30328_15_gram144_run32 :=
  run_from_eq row30328Orientation.signs 32 14 0x768386738762873286a063b882b686738073a85387538253a672a3726372a072635265b0823053203210a8b753b787b3b0736072b3703170721031b771a5b073b052a051b3a0a1207120b210b0738073b3a2a372a072b05232707230 box30328_15_gram144_run0_eq (box30328_15_gram144_run32_eq)

def box30328_15_gram144 : Tree 12 := .close 46 0x768386738762873286a063b882b686738073a85387538253a672a3726372a072635265b0823053203210a8b753b787b3b0736072b3703170721031b771a5b073b052a051b3a0a1207120b210b0738073b3a2a372a072b05232707230
private theorem box30328_15_gram144_checked : box30328_15_gram144.checkToFrom row30328Orientation.signs (fun _ => false) box30328_15_gram142_right = true :=
  Tree.checkToFrom_close_eq box30328_15_gram144_run (by decide +kernel)

def box30328_15_gram142 : Tree 12 := .split 4 0x31207210a0512150 0 7 (102650048262244) box30328_15_gram143 box30328_15_gram144
private theorem box30328_15_gram142_checked : box30328_15_gram142.checkToFrom row30328Orientation.signs (fun _ => false) box30328_15_gram141_left = true :=
  Tree.checkToFrom_split_eq box30328_15_gram142_run box30328_15_gram142_left_eq box30328_15_gram142_right_eq box30328_15_gram143_checked box30328_15_gram144_checked

private def box30328_15_gram145_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram141_right.bind (run row30328Orientation.signs 32 0x80738753531053b731b7b07371b0b3a0a372a072b071a05172a0327072b571a5a172b052b271a05171b071a5a172b052b27171b072a07120312072b5a0b571a5b0a5b052a051a1b0b2a0a0b5b0a5b052a0512150))).map Grid.toRows)
private def box30328_15_gram145_run0 : Option (Grid 12) := box30328_15_gram145_run0Rows.map Grid.ofRows
private theorem box30328_15_gram145_run0_eq : (box30328_15_gram141_right.bind (run row30328Orientation.signs 32 0x80738753531053b731b7b07371b0b3a0a372a072b071a05172a0327072b571a5a172b052b271a05171b071a5a172b052b27171b072a07120312072b5a0b571a5b0a5b052a051a1b0b2a0a0b5b0a5b052a0512150)) = box30328_15_gram145_run0 := by decide +kernel

private def box30328_15_gram145_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram145_run0.bind (run row30328Orientation.signs 10 0x80738753531053b731b7b07371b0b3a0a372a072))).map Grid.toRows)
private def box30328_15_gram145_run32 : Option (Grid 12) := box30328_15_gram145_run32Rows.map Grid.ofRows
private theorem box30328_15_gram145_run32_eq : (box30328_15_gram145_run0.bind (run row30328Orientation.signs 10 0x80738753531053b731b7b07371b0b3a0a372a072)) = box30328_15_gram145_run32 := by decide +kernel

private theorem box30328_15_gram145_run : box30328_15_gram141_right.bind (run row30328Orientation.signs 42 0x80738753531053b731b7b07371b0b3a0a372a072b071a05172a0327072b571a5a172b052b271a05171b071a5a172b052b27171b072a07120312072b5a0b571a5b0a5b052a051a1b0b2a0a0b5b0a5b052a0512150) = box30328_15_gram145_run32 :=
  run_from_eq row30328Orientation.signs 32 10 0x80738753531053b731b7b07371b0b3a0a372a072b071a05172a0327072b571a5a172b052b271a05171b071a5a172b052b27171b072a07120312072b5a0b571a5b0a5b052a051a1b0b2a0a0b5b0a5b052a0512150 box30328_15_gram145_run0_eq (box30328_15_gram145_run32_eq)

private def box30328_15_gram145_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_15_gram145_run32 0 0 0 7 (102650048262244) false).map Grid.toRows)
private def box30328_15_gram145_left : Option (Grid 12) := box30328_15_gram145_leftRows.map Grid.ofRows
private theorem box30328_15_gram145_left_eq : splitChild? row30328Orientation.signs box30328_15_gram145_run32 0 0 0 7 (102650048262244) false = box30328_15_gram145_left := by decide +kernel

private def box30328_15_gram145_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_15_gram145_run32 0 0 0 7 (102650048262244) true).map Grid.toRows)
private def box30328_15_gram145_right : Option (Grid 12) := box30328_15_gram145_rightRows.map Grid.ofRows
private theorem box30328_15_gram145_right_eq : splitChild? row30328Orientation.signs box30328_15_gram145_run32 0 0 0 7 (102650048262244) true = box30328_15_gram145_right := by decide +kernel

private def box30328_15_gram146_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram145_left.bind (run row30328Orientation.signs 32 0x80b6608565838673807363726072876265b086a072a082b680a38673a8538753a2538253a672a3726372b07165a0823053103210a8b787b3a0726072b370317071207210))).map Grid.toRows)
private def box30328_15_gram146_run0 : Option (Grid 12) := box30328_15_gram146_run0Rows.map Grid.ofRows
private theorem box30328_15_gram146_run0_eq : (box30328_15_gram145_left.bind (run row30328Orientation.signs 32 0x80b6608565838673807363726072876265b086a072a082b680a38673a8538753a2538253a672a3726372b07165a0823053103210a8b787b3a0726072b370317071207210)) = box30328_15_gram146_run0 := by decide +kernel

private def box30328_15_gram146_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram146_run0.bind (run row30328Orientation.signs 2 0x80b66085))).map Grid.toRows)
private def box30328_15_gram146_run32 : Option (Grid 12) := box30328_15_gram146_run32Rows.map Grid.ofRows
private theorem box30328_15_gram146_run32_eq : (box30328_15_gram146_run0.bind (run row30328Orientation.signs 2 0x80b66085)) = box30328_15_gram146_run32 := by decide +kernel

private theorem box30328_15_gram146_run : box30328_15_gram145_left.bind (run row30328Orientation.signs 34 0x80b6608565838673807363726072876265b086a072a082b680a38673a8538753a2538253a672a3726372b07165a0823053103210a8b787b3a0726072b370317071207210) = box30328_15_gram146_run32 :=
  run_from_eq row30328Orientation.signs 32 2 0x80b6608565838673807363726072876265b086a072a082b680a38673a8538753a2538253a672a3726372b07165a0823053103210a8b787b3a0726072b370317071207210 box30328_15_gram146_run0_eq (box30328_15_gram146_run32_eq)

def box30328_15_gram146 : Tree 12 := .close 34 0x80b6608565838673807363726072876265b086a072a082b680a38673a8538753a2538253a672a3726372b07165a0823053103210a8b787b3a0726072b370317071207210
private theorem box30328_15_gram146_checked : box30328_15_gram146.checkToFrom row30328Orientation.signs (fun _ => false) box30328_15_gram145_left = true :=
  Tree.checkToFrom_close_eq box30328_15_gram146_run (by decide +kernel)

private def box30328_15_gram147_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram145_right.bind (run row30328Orientation.signs 29 0x827676838673827363728762873272a063b882b686a0b2a0a853a2538253a672a372a072607272a0823053103210a8b787b38073b37031707230))).map Grid.toRows)
private def box30328_15_gram147_run0 : Option (Grid 12) := box30328_15_gram147_run0Rows.map Grid.ofRows
private theorem box30328_15_gram147_run0_eq : (box30328_15_gram145_right.bind (run row30328Orientation.signs 29 0x827676838673827363728762873272a063b882b686a0b2a0a853a2538253a672a372a072607272a0823053103210a8b787b38073b37031707230)) = box30328_15_gram147_run0 := by decide +kernel

private theorem box30328_15_gram147_run : box30328_15_gram145_right.bind (run row30328Orientation.signs 29 0x827676838673827363728762873272a063b882b686a0b2a0a853a2538253a672a372a072607272a0823053103210a8b787b38073b37031707230) = box30328_15_gram147_run0 :=
  box30328_15_gram147_run0_eq

def box30328_15_gram147 : Tree 12 := .close 29 0x827676838673827363728762873272a063b882b686a0b2a0a853a2538253a672a372a072607272a0823053103210a8b787b38073b37031707230
private theorem box30328_15_gram147_checked : box30328_15_gram147.checkToFrom row30328Orientation.signs (fun _ => false) box30328_15_gram145_right = true :=
  Tree.checkToFrom_close_eq box30328_15_gram147_run (by decide +kernel)

def box30328_15_gram145 : Tree 12 := .split 42 0x80738753531053b731b7b07371b0b3a0a372a072b071a05172a0327072b571a5a172b052b271a05171b071a5a172b052b27171b072a07120312072b5a0b571a5b0a5b052a051a1b0b2a0a0b5b0a5b052a0512150 0 7 (102650048262244) box30328_15_gram146 box30328_15_gram147
private theorem box30328_15_gram145_checked : box30328_15_gram145.checkToFrom row30328Orientation.signs (fun _ => false) box30328_15_gram141_right = true :=
  Tree.checkToFrom_split_eq box30328_15_gram145_run box30328_15_gram145_left_eq box30328_15_gram145_right_eq box30328_15_gram146_checked box30328_15_gram147_checked

def box30328_15_gram141 : Tree 12 := .split 5 0x71a572b5a1b5b2a5ba75 0 5 (125781897624851) box30328_15_gram142 box30328_15_gram145
private theorem box30328_15_gram141_checked : box30328_15_gram141.checkToFrom row30328Orientation.signs (fun _ => false) box30328_15_gram127_right = true :=
  Tree.checkToFrom_split_eq box30328_15_gram141_run box30328_15_gram141_left_eq box30328_15_gram141_right_eq box30328_15_gram142_checked box30328_15_gram145_checked

def box30328_15_gram127 : Tree 12 := .split 1 0x7230 5 7 (-185025801520688) box30328_15_gram128 box30328_15_gram141
theorem box30328_15_gram127_checked : box30328_15_gram127.checkToFrom row30328Orientation.signs (fun _ => false) box30328_15_gram119_right = true :=
  Tree.checkToFrom_split_eq box30328_15_gram127_run box30328_15_gram127_left_eq box30328_15_gram127_right_eq box30328_15_gram128_checked box30328_15_gram141_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
