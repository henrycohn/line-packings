module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box14.Bounds

/-! # Gram checks for row 27686 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_14_gram1346_run : box27686_14_gram1282_right.bind (run row27686Orientation.signs 0 0x0) = box27686_14_gram1282_right :=
  run_from_zero row27686Orientation.signs 0 box27686_14_gram1282_right

private def box27686_14_gram1346_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram1282_right 0 0 1 7 (-85861951515212) false).map Grid.toRows)
private def box27686_14_gram1346_left : Option (Grid 12) := box27686_14_gram1346_leftRows.map Grid.ofRows
private theorem box27686_14_gram1346_left_eq : splitChild? row27686Orientation.signs box27686_14_gram1282_right 0 0 1 7 (-85861951515212) false = box27686_14_gram1346_left := by decide +kernel

private def box27686_14_gram1346_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram1282_right 0 0 1 7 (-85861951515212) true).map Grid.toRows)
private def box27686_14_gram1346_right : Option (Grid 12) := box27686_14_gram1346_rightRows.map Grid.ofRows
private theorem box27686_14_gram1346_right_eq : splitChild? row27686Orientation.signs box27686_14_gram1282_right 0 0 1 7 (-85861951515212) true = box27686_14_gram1346_right := by decide +kernel

private def box27686_14_gram1347_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram1346_left.bind (run row27686Orientation.signs 4 0x71a5713232717531))).map Grid.toRows)
private def box27686_14_gram1347_run0 : Option (Grid 12) := box27686_14_gram1347_run0Rows.map Grid.ofRows
private theorem box27686_14_gram1347_run0_eq : (box27686_14_gram1346_left.bind (run row27686Orientation.signs 4 0x71a5713232717531)) = box27686_14_gram1347_run0 := by decide +kernel

private theorem box27686_14_gram1347_run : box27686_14_gram1346_left.bind (run row27686Orientation.signs 4 0x71a5713232717531) = box27686_14_gram1347_run0 :=
  box27686_14_gram1347_run0_eq

def box27686_14_gram1347 : Tree 12 := .close 4 0x71a5713232717531
private theorem box27686_14_gram1347_checked : box27686_14_gram1347.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram1346_left = true :=
  Tree.checkToFrom_close_eq box27686_14_gram1347_run (by decide +kernel)

private theorem box27686_14_gram1348_run : box27686_14_gram1346_right.bind (run row27686Orientation.signs 0 0x0) = box27686_14_gram1346_right :=
  run_from_zero row27686Orientation.signs 0 box27686_14_gram1346_right

private def box27686_14_gram1348_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram1346_right 0 0 3 7 (158695449561448) false).map Grid.toRows)
private def box27686_14_gram1348_left : Option (Grid 12) := box27686_14_gram1348_leftRows.map Grid.ofRows
private theorem box27686_14_gram1348_left_eq : splitChild? row27686Orientation.signs box27686_14_gram1346_right 0 0 3 7 (158695449561448) false = box27686_14_gram1348_left := by decide +kernel

private def box27686_14_gram1348_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram1346_right 0 0 3 7 (158695449561448) true).map Grid.toRows)
private def box27686_14_gram1348_right : Option (Grid 12) := box27686_14_gram1348_rightRows.map Grid.ofRows
private theorem box27686_14_gram1348_right_eq : splitChild? row27686Orientation.signs box27686_14_gram1346_right 0 0 3 7 (158695449561448) true = box27686_14_gram1348_right := by decide +kernel

private theorem box27686_14_gram1349_run : box27686_14_gram1348_left.bind (run row27686Orientation.signs 0 0x0) = box27686_14_gram1348_left :=
  run_from_zero row27686Orientation.signs 0 box27686_14_gram1348_left

private def box27686_14_gram1349_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram1348_left 0 0 1 10 (160205639698576) false).map Grid.toRows)
private def box27686_14_gram1349_left : Option (Grid 12) := box27686_14_gram1349_leftRows.map Grid.ofRows
private theorem box27686_14_gram1349_left_eq : splitChild? row27686Orientation.signs box27686_14_gram1348_left 0 0 1 10 (160205639698576) false = box27686_14_gram1349_left := by decide +kernel

private def box27686_14_gram1349_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram1348_left 0 0 1 10 (160205639698576) true).map Grid.toRows)
private def box27686_14_gram1349_right : Option (Grid 12) := box27686_14_gram1349_rightRows.map Grid.ofRows
private theorem box27686_14_gram1349_right_eq : splitChild? row27686Orientation.signs box27686_14_gram1348_left 0 0 1 10 (160205639698576) true = box27686_14_gram1349_right := by decide +kernel

private def box27686_14_gram1350_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram1349_left.bind (run row27686Orientation.signs 1 0x54a1))).map Grid.toRows)
private def box27686_14_gram1350_run0 : Option (Grid 12) := box27686_14_gram1350_run0Rows.map Grid.ofRows
private theorem box27686_14_gram1350_run0_eq : (box27686_14_gram1349_left.bind (run row27686Orientation.signs 1 0x54a1)) = box27686_14_gram1350_run0 := by decide +kernel

private theorem box27686_14_gram1350_run : box27686_14_gram1349_left.bind (run row27686Orientation.signs 1 0x54a1) = box27686_14_gram1350_run0 :=
  box27686_14_gram1350_run0_eq

private def box27686_14_gram1350_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram1350_run0 0 0 1 7 (-53504276493996) false).map Grid.toRows)
private def box27686_14_gram1350_left : Option (Grid 12) := box27686_14_gram1350_leftRows.map Grid.ofRows
private theorem box27686_14_gram1350_left_eq : splitChild? row27686Orientation.signs box27686_14_gram1350_run0 0 0 1 7 (-53504276493996) false = box27686_14_gram1350_left := by decide +kernel

private def box27686_14_gram1350_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram1350_run0 0 0 1 7 (-53504276493996) true).map Grid.toRows)
private def box27686_14_gram1350_right : Option (Grid 12) := box27686_14_gram1350_rightRows.map Grid.ofRows
private theorem box27686_14_gram1350_right_eq : splitChild? row27686Orientation.signs box27686_14_gram1350_run0 0 0 1 7 (-53504276493996) true = box27686_14_gram1350_right := by decide +kernel

private def box27686_14_gram1351_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram1350_left.bind (run row27686Orientation.signs 4 0x71a5753171a57531))).map Grid.toRows)
private def box27686_14_gram1351_run0 : Option (Grid 12) := box27686_14_gram1351_run0Rows.map Grid.ofRows
private theorem box27686_14_gram1351_run0_eq : (box27686_14_gram1350_left.bind (run row27686Orientation.signs 4 0x71a5753171a57531)) = box27686_14_gram1351_run0 := by decide +kernel

private theorem box27686_14_gram1351_run : box27686_14_gram1350_left.bind (run row27686Orientation.signs 4 0x71a5753171a57531) = box27686_14_gram1351_run0 :=
  box27686_14_gram1351_run0_eq

def box27686_14_gram1351 : Tree 12 := .close 4 0x71a5753171a57531
private theorem box27686_14_gram1351_checked : box27686_14_gram1351.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram1350_left = true :=
  Tree.checkToFrom_close_eq box27686_14_gram1351_run (by decide +kernel)

private theorem box27686_14_gram1352_run : box27686_14_gram1350_right.bind (run row27686Orientation.signs 0 0x0) = box27686_14_gram1350_right :=
  run_from_zero row27686Orientation.signs 0 box27686_14_gram1350_right

private def box27686_14_gram1352_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram1350_right 0 0 3 7 (134763848121917) false).map Grid.toRows)
private def box27686_14_gram1352_left : Option (Grid 12) := box27686_14_gram1352_leftRows.map Grid.ofRows
private theorem box27686_14_gram1352_left_eq : splitChild? row27686Orientation.signs box27686_14_gram1350_right 0 0 3 7 (134763848121917) false = box27686_14_gram1352_left := by decide +kernel

private def box27686_14_gram1352_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram1350_right 0 0 3 7 (134763848121917) true).map Grid.toRows)
private def box27686_14_gram1352_right : Option (Grid 12) := box27686_14_gram1352_rightRows.map Grid.ofRows
private theorem box27686_14_gram1352_right_eq : splitChild? row27686Orientation.signs box27686_14_gram1350_right 0 0 3 7 (134763848121917) true = box27686_14_gram1352_right := by decide +kernel

private def box27686_14_gram1353_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram1352_left.bind (run row27686Orientation.signs 5 0x3210a273213032a7a371))).map Grid.toRows)
private def box27686_14_gram1353_run0 : Option (Grid 12) := box27686_14_gram1353_run0Rows.map Grid.ofRows
private theorem box27686_14_gram1353_run0_eq : (box27686_14_gram1352_left.bind (run row27686Orientation.signs 5 0x3210a273213032a7a371)) = box27686_14_gram1353_run0 := by decide +kernel

private theorem box27686_14_gram1353_run : box27686_14_gram1352_left.bind (run row27686Orientation.signs 5 0x3210a273213032a7a371) = box27686_14_gram1353_run0 :=
  box27686_14_gram1353_run0_eq

private def box27686_14_gram1353_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram1353_run0 0 0 1 10 (137029133327610) false).map Grid.toRows)
private def box27686_14_gram1353_left : Option (Grid 12) := box27686_14_gram1353_leftRows.map Grid.ofRows
private theorem box27686_14_gram1353_left_eq : splitChild? row27686Orientation.signs box27686_14_gram1353_run0 0 0 1 10 (137029133327610) false = box27686_14_gram1353_left := by decide +kernel

private def box27686_14_gram1353_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram1353_run0 0 0 1 10 (137029133327610) true).map Grid.toRows)
private def box27686_14_gram1353_right : Option (Grid 12) := box27686_14_gram1353_rightRows.map Grid.ofRows
private theorem box27686_14_gram1353_right_eq : splitChild? row27686Orientation.signs box27686_14_gram1353_run0 0 0 1 10 (137029133327610) true = box27686_14_gram1353_right := by decide +kernel

private def box27686_14_gram1354_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram1353_left.bind (run row27686Orientation.signs 1 0x75a1))).map Grid.toRows)
private def box27686_14_gram1354_run0 : Option (Grid 12) := box27686_14_gram1354_run0Rows.map Grid.ofRows
private theorem box27686_14_gram1354_run0_eq : (box27686_14_gram1353_left.bind (run row27686Orientation.signs 1 0x75a1)) = box27686_14_gram1354_run0 := by decide +kernel

private theorem box27686_14_gram1354_run : box27686_14_gram1353_left.bind (run row27686Orientation.signs 1 0x75a1) = box27686_14_gram1354_run0 :=
  box27686_14_gram1354_run0_eq

private def box27686_14_gram1354_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram1354_run0 0 0 1 7 (-37325438983388) false).map Grid.toRows)
private def box27686_14_gram1354_left : Option (Grid 12) := box27686_14_gram1354_leftRows.map Grid.ofRows
private theorem box27686_14_gram1354_left_eq : splitChild? row27686Orientation.signs box27686_14_gram1354_run0 0 0 1 7 (-37325438983388) false = box27686_14_gram1354_left := by decide +kernel

private def box27686_14_gram1354_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram1354_run0 0 0 1 7 (-37325438983388) true).map Grid.toRows)
private def box27686_14_gram1354_right : Option (Grid 12) := box27686_14_gram1354_rightRows.map Grid.ofRows
private theorem box27686_14_gram1354_right_eq : splitChild? row27686Orientation.signs box27686_14_gram1354_run0 0 0 1 7 (-37325438983388) true = box27686_14_gram1354_right := by decide +kernel

private def box27686_14_gram1355_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram1354_left.bind (run row27686Orientation.signs 15 0x32104031213032104351a0517051213032a7504375a1a4715471a3714371))).map Grid.toRows)
private def box27686_14_gram1355_run0 : Option (Grid 12) := box27686_14_gram1355_run0Rows.map Grid.ofRows
private theorem box27686_14_gram1355_run0_eq : (box27686_14_gram1354_left.bind (run row27686Orientation.signs 15 0x32104031213032104351a0517051213032a7504375a1a4715471a3714371)) = box27686_14_gram1355_run0 := by decide +kernel

private theorem box27686_14_gram1355_run : box27686_14_gram1354_left.bind (run row27686Orientation.signs 15 0x32104031213032104351a0517051213032a7504375a1a4715471a3714371) = box27686_14_gram1355_run0 :=
  box27686_14_gram1355_run0_eq

private def box27686_14_gram1355_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram1355_run0 0 0 3 7 (122798047402152) false).map Grid.toRows)
private def box27686_14_gram1355_left : Option (Grid 12) := box27686_14_gram1355_leftRows.map Grid.ofRows
private theorem box27686_14_gram1355_left_eq : splitChild? row27686Orientation.signs box27686_14_gram1355_run0 0 0 3 7 (122798047402152) false = box27686_14_gram1355_left := by decide +kernel

private def box27686_14_gram1355_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram1355_run0 0 0 3 7 (122798047402152) true).map Grid.toRows)
private def box27686_14_gram1355_right : Option (Grid 12) := box27686_14_gram1355_rightRows.map Grid.ofRows
private theorem box27686_14_gram1355_right_eq : splitChild? row27686Orientation.signs box27686_14_gram1355_run0 0 0 3 7 (122798047402152) true = box27686_14_gram1355_right := by decide +kernel

private def box27686_14_gram1356_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram1355_left.bind (run row27686Orientation.signs 5 0x2130327032a7a3717031))).map Grid.toRows)
private def box27686_14_gram1356_run0 : Option (Grid 12) := box27686_14_gram1356_run0Rows.map Grid.ofRows
private theorem box27686_14_gram1356_run0_eq : (box27686_14_gram1355_left.bind (run row27686Orientation.signs 5 0x2130327032a7a3717031)) = box27686_14_gram1356_run0 := by decide +kernel

private theorem box27686_14_gram1356_run : box27686_14_gram1355_left.bind (run row27686Orientation.signs 5 0x2130327032a7a3717031) = box27686_14_gram1356_run0 :=
  box27686_14_gram1356_run0_eq

private def box27686_14_gram1356_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram1356_run0 0 0 1 10 (125440880142127) false).map Grid.toRows)
private def box27686_14_gram1356_left : Option (Grid 12) := box27686_14_gram1356_leftRows.map Grid.ofRows
private theorem box27686_14_gram1356_left_eq : splitChild? row27686Orientation.signs box27686_14_gram1356_run0 0 0 1 10 (125440880142127) false = box27686_14_gram1356_left := by decide +kernel

private def box27686_14_gram1356_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram1356_run0 0 0 1 10 (125440880142127) true).map Grid.toRows)
private def box27686_14_gram1356_right : Option (Grid 12) := box27686_14_gram1356_rightRows.map Grid.ofRows
private theorem box27686_14_gram1356_right_eq : splitChild? row27686Orientation.signs box27686_14_gram1356_run0 0 0 1 10 (125440880142127) true = box27686_14_gram1356_right := by decide +kernel

private def box27686_14_gram1357_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram1356_left.bind (run row27686Orientation.signs 32 0x409898b696758671762196b861a5a6218621984061a5a62184a082a0849021309753615252a1a271a051954150313270213052738073914387a15471537170515431403184a032a043a787a3a073807375a1a471a371a271a051))).map Grid.toRows)
private def box27686_14_gram1357_run0 : Option (Grid 12) := box27686_14_gram1357_run0Rows.map Grid.ofRows
private theorem box27686_14_gram1357_run0_eq : (box27686_14_gram1356_left.bind (run row27686Orientation.signs 32 0x409898b696758671762196b861a5a6218621984061a5a62184a082a0849021309753615252a1a271a051954150313270213052738073914387a15471537170515431403184a032a043a787a3a073807375a1a471a371a271a051)) = box27686_14_gram1357_run0 := by decide +kernel

private def box27686_14_gram1357_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram1357_run0.bind (run row27686Orientation.signs 13 0x409898b696758671762196b861a5a6218621984061a5a62184a0))).map Grid.toRows)
private def box27686_14_gram1357_run32 : Option (Grid 12) := box27686_14_gram1357_run32Rows.map Grid.ofRows
private theorem box27686_14_gram1357_run32_eq : (box27686_14_gram1357_run0.bind (run row27686Orientation.signs 13 0x409898b696758671762196b861a5a6218621984061a5a62184a0)) = box27686_14_gram1357_run32 := by decide +kernel

private theorem box27686_14_gram1357_run : box27686_14_gram1356_left.bind (run row27686Orientation.signs 45 0x409898b696758671762196b861a5a6218621984061a5a62184a082a0849021309753615252a1a271a051954150313270213052738073914387a15471537170515431403184a032a043a787a3a073807375a1a471a371a271a051) = box27686_14_gram1357_run32 :=
  run_from_eq row27686Orientation.signs 32 13 0x409898b696758671762196b861a5a6218621984061a5a62184a082a0849021309753615252a1a271a051954150313270213052738073914387a15471537170515431403184a032a043a787a3a073807375a1a471a371a271a051 box27686_14_gram1357_run0_eq (box27686_14_gram1357_run32_eq)

def box27686_14_gram1357 : Tree 12 := .close 45 0x409898b696758671762196b861a5a6218621984061a5a62184a082a0849021309753615252a1a271a051954150313270213052738073914387a15471537170515431403184a032a043a787a3a073807375a1a471a371a271a051
private theorem box27686_14_gram1357_checked : box27686_14_gram1357.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram1356_left = true :=
  Tree.checkToFrom_close_eq box27686_14_gram1357_run (by decide +kernel)

private def box27686_14_gram1358_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram1356_right.bind (run row27686Orientation.signs 9 0x312021a7a2712130321032a721a7a371a271))).map Grid.toRows)
private def box27686_14_gram1358_run0 : Option (Grid 12) := box27686_14_gram1358_run0Rows.map Grid.ofRows
private theorem box27686_14_gram1358_run0_eq : (box27686_14_gram1356_right.bind (run row27686Orientation.signs 9 0x312021a7a2712130321032a721a7a371a271)) = box27686_14_gram1358_run0 := by decide +kernel

private theorem box27686_14_gram1358_run : box27686_14_gram1356_right.bind (run row27686Orientation.signs 9 0x312021a7a2712130321032a721a7a371a271) = box27686_14_gram1358_run0 :=
  box27686_14_gram1358_run0_eq

def box27686_14_gram1358 : Tree 12 := .close 9 0x312021a7a2712130321032a721a7a371a271
private theorem box27686_14_gram1358_checked : box27686_14_gram1358.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram1356_right = true :=
  Tree.checkToFrom_close_eq box27686_14_gram1358_run (by decide +kernel)

def box27686_14_gram1356 : Tree 12 := .split 5 0x2130327032a7a3717031 1 10 (125440880142127) box27686_14_gram1357 box27686_14_gram1358
private theorem box27686_14_gram1356_checked : box27686_14_gram1356.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram1355_left = true :=
  Tree.checkToFrom_split_eq box27686_14_gram1356_run box27686_14_gram1356_left_eq box27686_14_gram1356_right_eq box27686_14_gram1357_checked box27686_14_gram1358_checked

private def box27686_14_gram1359_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram1355_right.bind (run row27686Orientation.signs 32 0x819798b686a587a385a38573a653914387a281a2a382a372a6719671a27187618261762182a02130321086b943a79675637561758073975387a2a372762182a09840213076206320321061529571a271527140519541543152315031602184a08490213084a782a732a7a073807391435471a3716371537143719731873175317031))).map Grid.toRows)
private def box27686_14_gram1359_run0 : Option (Grid 12) := box27686_14_gram1359_run0Rows.map Grid.ofRows
private theorem box27686_14_gram1359_run0_eq : (box27686_14_gram1355_right.bind (run row27686Orientation.signs 32 0x819798b686a587a385a38573a653914387a281a2a382a372a6719671a27187618261762182a02130321086b943a79675637561758073975387a2a372762182a09840213076206320321061529571a271527140519541543152315031602184a08490213084a782a732a7a073807391435471a3716371537143719731873175317031)) = box27686_14_gram1359_run0 := by decide +kernel

private def box27686_14_gram1359_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram1359_run0.bind (run row27686Orientation.signs 32 0x819798b686a587a385a38573a653914387a281a2a382a372a6719671a27187618261762182a02130321086b943a79675637561758073975387a2a372762182a09840))).map Grid.toRows)
private def box27686_14_gram1359_run32 : Option (Grid 12) := box27686_14_gram1359_run32Rows.map Grid.ofRows
private theorem box27686_14_gram1359_run32_eq : (box27686_14_gram1359_run0.bind (run row27686Orientation.signs 32 0x819798b686a587a385a38573a653914387a281a2a382a372a6719671a27187618261762182a02130321086b943a79675637561758073975387a2a372762182a09840)) = box27686_14_gram1359_run32 := by decide +kernel

private def box27686_14_gram1359_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram1359_run32.bind (run row27686Orientation.signs 1 0x8197))).map Grid.toRows)
private def box27686_14_gram1359_run64 : Option (Grid 12) := box27686_14_gram1359_run64Rows.map Grid.ofRows
private theorem box27686_14_gram1359_run64_eq : (box27686_14_gram1359_run32.bind (run row27686Orientation.signs 1 0x8197)) = box27686_14_gram1359_run64 := by decide +kernel

private theorem box27686_14_gram1359_run : box27686_14_gram1355_right.bind (run row27686Orientation.signs 65 0x819798b686a587a385a38573a653914387a281a2a382a372a6719671a27187618261762182a02130321086b943a79675637561758073975387a2a372762182a09840213076206320321061529571a271527140519541543152315031602184a08490213084a782a732a7a073807391435471a3716371537143719731873175317031) = box27686_14_gram1359_run64 :=
  run_from_eq row27686Orientation.signs 32 33 0x819798b686a587a385a38573a653914387a281a2a382a372a6719671a27187618261762182a02130321086b943a79675637561758073975387a2a372762182a09840213076206320321061529571a271527140519541543152315031602184a08490213084a782a732a7a073807391435471a3716371537143719731873175317031 box27686_14_gram1359_run0_eq (run_from_eq row27686Orientation.signs 32 1 0x819798b686a587a385a38573a653914387a281a2a382a372a6719671a27187618261762182a02130321086b943a79675637561758073975387a2a372762182a09840 box27686_14_gram1359_run32_eq (box27686_14_gram1359_run64_eq))

def box27686_14_gram1359 : Tree 12 := .close 65 0x819798b686a587a385a38573a653914387a281a2a382a372a6719671a27187618261762182a02130321086b943a79675637561758073975387a2a372762182a09840213076206320321061529571a271527140519541543152315031602184a08490213084a782a732a7a073807391435471a3716371537143719731873175317031
private theorem box27686_14_gram1359_checked : box27686_14_gram1359.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram1355_right = true :=
  Tree.checkToFrom_close_eq box27686_14_gram1359_run (by decide +kernel)

def box27686_14_gram1355 : Tree 12 := .split 15 0x32104031213032104351a0517051213032a7504375a1a4715471a3714371 3 7 (122798047402152) box27686_14_gram1356 box27686_14_gram1359
private theorem box27686_14_gram1355_checked : box27686_14_gram1355.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram1354_left = true :=
  Tree.checkToFrom_split_eq box27686_14_gram1355_run box27686_14_gram1355_left_eq box27686_14_gram1355_right_eq box27686_14_gram1356_checked box27686_14_gram1359_checked

private def box27686_14_gram1360_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram1354_right.bind (run row27686Orientation.signs 13 0x10a3a372a271321021a7a2712130321021a7a271213032a7a371))).map Grid.toRows)
private def box27686_14_gram1360_run0 : Option (Grid 12) := box27686_14_gram1360_run0Rows.map Grid.ofRows
private theorem box27686_14_gram1360_run0_eq : (box27686_14_gram1354_right.bind (run row27686Orientation.signs 13 0x10a3a372a271321021a7a2712130321021a7a271213032a7a371)) = box27686_14_gram1360_run0 := by decide +kernel

private theorem box27686_14_gram1360_run : box27686_14_gram1354_right.bind (run row27686Orientation.signs 13 0x10a3a372a271321021a7a2712130321021a7a271213032a7a371) = box27686_14_gram1360_run0 :=
  box27686_14_gram1360_run0_eq

def box27686_14_gram1360 : Tree 12 := .close 13 0x10a3a372a271321021a7a2712130321021a7a271213032a7a371
private theorem box27686_14_gram1360_checked : box27686_14_gram1360.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram1354_right = true :=
  Tree.checkToFrom_close_eq box27686_14_gram1360_run (by decide +kernel)

def box27686_14_gram1354 : Tree 12 := .split 1 0x75a1 1 7 (-37325438983388) box27686_14_gram1355 box27686_14_gram1360
private theorem box27686_14_gram1354_checked : box27686_14_gram1354.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram1353_left = true :=
  Tree.checkToFrom_split_eq box27686_14_gram1354_run box27686_14_gram1354_left_eq box27686_14_gram1354_right_eq box27686_14_gram1355_checked box27686_14_gram1360_checked

private def box27686_14_gram1361_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram1353_right.bind (run row27686Orientation.signs 3 0x213032a7a351))).map Grid.toRows)
private def box27686_14_gram1361_run0 : Option (Grid 12) := box27686_14_gram1361_run0Rows.map Grid.ofRows
private theorem box27686_14_gram1361_run0_eq : (box27686_14_gram1353_right.bind (run row27686Orientation.signs 3 0x213032a7a351)) = box27686_14_gram1361_run0 := by decide +kernel

private theorem box27686_14_gram1361_run : box27686_14_gram1353_right.bind (run row27686Orientation.signs 3 0x213032a7a351) = box27686_14_gram1361_run0 :=
  box27686_14_gram1361_run0_eq

private def box27686_14_gram1361_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram1361_run0 0 0 1 7 (-37325438983388) false).map Grid.toRows)
private def box27686_14_gram1361_left : Option (Grid 12) := box27686_14_gram1361_leftRows.map Grid.ofRows
private theorem box27686_14_gram1361_left_eq : splitChild? row27686Orientation.signs box27686_14_gram1361_run0 0 0 1 7 (-37325438983388) false = box27686_14_gram1361_left := by decide +kernel

private def box27686_14_gram1361_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram1361_run0 0 0 1 7 (-37325438983388) true).map Grid.toRows)
private def box27686_14_gram1361_right : Option (Grid 12) := box27686_14_gram1361_rightRows.map Grid.ofRows
private theorem box27686_14_gram1361_right_eq : splitChild? row27686Orientation.signs box27686_14_gram1361_run0 0 0 1 7 (-37325438983388) true = box27686_14_gram1361_right := by decide +kernel

private def box27686_14_gram1362_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram1361_left.bind (run row27686Orientation.signs 7 0x312032a721a7a371a27121303210))).map Grid.toRows)
private def box27686_14_gram1362_run0 : Option (Grid 12) := box27686_14_gram1362_run0Rows.map Grid.ofRows
private theorem box27686_14_gram1362_run0_eq : (box27686_14_gram1361_left.bind (run row27686Orientation.signs 7 0x312032a721a7a371a27121303210)) = box27686_14_gram1362_run0 := by decide +kernel

private theorem box27686_14_gram1362_run : box27686_14_gram1361_left.bind (run row27686Orientation.signs 7 0x312032a721a7a371a27121303210) = box27686_14_gram1362_run0 :=
  box27686_14_gram1362_run0_eq

def box27686_14_gram1362 : Tree 12 := .close 7 0x312032a721a7a371a27121303210
private theorem box27686_14_gram1362_checked : box27686_14_gram1362.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram1361_left = true :=
  Tree.checkToFrom_close_eq box27686_14_gram1362_run (by decide +kernel)

private def box27686_14_gram1363_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram1361_right.bind (run row27686Orientation.signs 3 0x321021a7a271))).map Grid.toRows)
private def box27686_14_gram1363_run0 : Option (Grid 12) := box27686_14_gram1363_run0Rows.map Grid.ofRows
private theorem box27686_14_gram1363_run0_eq : (box27686_14_gram1361_right.bind (run row27686Orientation.signs 3 0x321021a7a271)) = box27686_14_gram1363_run0 := by decide +kernel

private theorem box27686_14_gram1363_run : box27686_14_gram1361_right.bind (run row27686Orientation.signs 3 0x321021a7a271) = box27686_14_gram1363_run0 :=
  box27686_14_gram1363_run0_eq

def box27686_14_gram1363 : Tree 12 := .close 3 0x321021a7a271
private theorem box27686_14_gram1363_checked : box27686_14_gram1363.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram1361_right = true :=
  Tree.checkToFrom_close_eq box27686_14_gram1363_run (by decide +kernel)

def box27686_14_gram1361 : Tree 12 := .split 3 0x213032a7a351 1 7 (-37325438983388) box27686_14_gram1362 box27686_14_gram1363
private theorem box27686_14_gram1361_checked : box27686_14_gram1361.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram1353_right = true :=
  Tree.checkToFrom_split_eq box27686_14_gram1361_run box27686_14_gram1361_left_eq box27686_14_gram1361_right_eq box27686_14_gram1362_checked box27686_14_gram1363_checked

def box27686_14_gram1353 : Tree 12 := .split 5 0x3210a273213032a7a371 1 10 (137029133327610) box27686_14_gram1354 box27686_14_gram1361
private theorem box27686_14_gram1353_checked : box27686_14_gram1353.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram1352_left = true :=
  Tree.checkToFrom_split_eq box27686_14_gram1353_run box27686_14_gram1353_left_eq box27686_14_gram1353_right_eq box27686_14_gram1354_checked box27686_14_gram1361_checked

private def box27686_14_gram1364_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram1352_right.bind (run row27686Orientation.signs 32 0x90329241923142314321439042302130321042a732a7a27391439043a372a45140315421a3214321439042302130321042a732a752a1a271a4519241543152314031a3212130321043a732a7a372a271a4515431a3212130321032a7a3212130321032a7a271a32142302130321043a7a27121303210a2732130321032a7a2732173a371))).map Grid.toRows)
private def box27686_14_gram1364_run0 : Option (Grid 12) := box27686_14_gram1364_run0Rows.map Grid.ofRows
private theorem box27686_14_gram1364_run0_eq : (box27686_14_gram1352_right.bind (run row27686Orientation.signs 32 0x90329241923142314321439042302130321042a732a7a27391439043a372a45140315421a3214321439042302130321042a732a752a1a271a4519241543152314031a3212130321043a732a7a372a271a4515431a3212130321032a7a3212130321032a7a271a32142302130321043a7a27121303210a2732130321032a7a2732173a371)) = box27686_14_gram1364_run0 := by decide +kernel

private def box27686_14_gram1364_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram1364_run0.bind (run row27686Orientation.signs 32 0x90329241923142314321439042302130321042a732a7a27391439043a372a45140315421a3214321439042302130321042a732a752a1a271a4519241543152314031a321))).map Grid.toRows)
private def box27686_14_gram1364_run32 : Option (Grid 12) := box27686_14_gram1364_run32Rows.map Grid.ofRows
private theorem box27686_14_gram1364_run32_eq : (box27686_14_gram1364_run0.bind (run row27686Orientation.signs 32 0x90329241923142314321439042302130321042a732a7a27391439043a372a45140315421a3214321439042302130321042a732a752a1a271a4519241543152314031a321)) = box27686_14_gram1364_run32 := by decide +kernel

private def box27686_14_gram1364_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram1364_run32.bind (run row27686Orientation.signs 2 0x90329241))).map Grid.toRows)
private def box27686_14_gram1364_run64 : Option (Grid 12) := box27686_14_gram1364_run64Rows.map Grid.ofRows
private theorem box27686_14_gram1364_run64_eq : (box27686_14_gram1364_run32.bind (run row27686Orientation.signs 2 0x90329241)) = box27686_14_gram1364_run64 := by decide +kernel

private theorem box27686_14_gram1364_run : box27686_14_gram1352_right.bind (run row27686Orientation.signs 66 0x90329241923142314321439042302130321042a732a7a27391439043a372a45140315421a3214321439042302130321042a732a752a1a271a4519241543152314031a3212130321043a732a7a372a271a4515431a3212130321032a7a3212130321032a7a271a32142302130321043a7a27121303210a2732130321032a7a2732173a371) = box27686_14_gram1364_run64 :=
  run_from_eq row27686Orientation.signs 32 34 0x90329241923142314321439042302130321042a732a7a27391439043a372a45140315421a3214321439042302130321042a732a752a1a271a4519241543152314031a3212130321043a732a7a372a271a4515431a3212130321032a7a3212130321032a7a271a32142302130321043a7a27121303210a2732130321032a7a2732173a371 box27686_14_gram1364_run0_eq (run_from_eq row27686Orientation.signs 32 2 0x90329241923142314321439042302130321042a732a7a27391439043a372a45140315421a3214321439042302130321042a732a752a1a271a4519241543152314031a321 box27686_14_gram1364_run32_eq (box27686_14_gram1364_run64_eq))

def box27686_14_gram1364 : Tree 12 := .close 66 0x90329241923142314321439042302130321042a732a7a27391439043a372a45140315421a3214321439042302130321042a732a752a1a271a4519241543152314031a3212130321043a732a7a372a271a4515431a3212130321032a7a3212130321032a7a271a32142302130321043a7a27121303210a2732130321032a7a2732173a371
private theorem box27686_14_gram1364_checked : box27686_14_gram1364.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram1352_right = true :=
  Tree.checkToFrom_close_eq box27686_14_gram1364_run (by decide +kernel)

def box27686_14_gram1352 : Tree 12 := .split 0 0x0 3 7 (134763848121917) box27686_14_gram1353 box27686_14_gram1364
private theorem box27686_14_gram1352_checked : box27686_14_gram1352.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram1350_right = true :=
  Tree.checkToFrom_split_eq box27686_14_gram1352_run box27686_14_gram1352_left_eq box27686_14_gram1352_right_eq box27686_14_gram1353_checked box27686_14_gram1364_checked

def box27686_14_gram1350 : Tree 12 := .split 1 0x54a1 1 7 (-53504276493996) box27686_14_gram1351 box27686_14_gram1352
private theorem box27686_14_gram1350_checked : box27686_14_gram1350.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram1349_left = true :=
  Tree.checkToFrom_split_eq box27686_14_gram1350_run box27686_14_gram1350_left_eq box27686_14_gram1350_right_eq box27686_14_gram1351_checked box27686_14_gram1352_checked

private def box27686_14_gram1365_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram1349_right.bind (run row27686Orientation.signs 11 0xa372a25152312130321032a7a273213032a7a273a351))).map Grid.toRows)
private def box27686_14_gram1365_run0 : Option (Grid 12) := box27686_14_gram1365_run0Rows.map Grid.ofRows
private theorem box27686_14_gram1365_run0_eq : (box27686_14_gram1349_right.bind (run row27686Orientation.signs 11 0xa372a25152312130321032a7a273213032a7a273a351)) = box27686_14_gram1365_run0 := by decide +kernel

private theorem box27686_14_gram1365_run : box27686_14_gram1349_right.bind (run row27686Orientation.signs 11 0xa372a25152312130321032a7a273213032a7a273a351) = box27686_14_gram1365_run0 :=
  box27686_14_gram1365_run0_eq

def box27686_14_gram1365 : Tree 12 := .close 11 0xa372a25152312130321032a7a273213032a7a273a351
private theorem box27686_14_gram1365_checked : box27686_14_gram1365.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram1349_right = true :=
  Tree.checkToFrom_close_eq box27686_14_gram1365_run (by decide +kernel)

def box27686_14_gram1349 : Tree 12 := .split 0 0x0 1 10 (160205639698576) box27686_14_gram1350 box27686_14_gram1365
private theorem box27686_14_gram1349_checked : box27686_14_gram1349.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram1348_left = true :=
  Tree.checkToFrom_split_eq box27686_14_gram1349_run box27686_14_gram1349_left_eq box27686_14_gram1349_right_eq box27686_14_gram1350_checked box27686_14_gram1365_checked

private def box27686_14_gram1366_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram1348_right.bind (run row27686Orientation.signs 1 0x7043))).map Grid.toRows)
private def box27686_14_gram1366_run0 : Option (Grid 12) := box27686_14_gram1366_run0Rows.map Grid.ofRows
private theorem box27686_14_gram1366_run0_eq : (box27686_14_gram1348_right.bind (run row27686Orientation.signs 1 0x7043)) = box27686_14_gram1366_run0 := by decide +kernel

private theorem box27686_14_gram1366_run : box27686_14_gram1348_right.bind (run row27686Orientation.signs 1 0x7043) = box27686_14_gram1366_run0 :=
  box27686_14_gram1366_run0_eq

def box27686_14_gram1366 : Tree 12 := .close 1 0x7043
private theorem box27686_14_gram1366_checked : box27686_14_gram1366.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram1348_right = true :=
  Tree.checkToFrom_close_eq box27686_14_gram1366_run (by decide +kernel)

def box27686_14_gram1348 : Tree 12 := .split 0 0x0 3 7 (158695449561448) box27686_14_gram1349 box27686_14_gram1366
private theorem box27686_14_gram1348_checked : box27686_14_gram1348.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram1346_right = true :=
  Tree.checkToFrom_split_eq box27686_14_gram1348_run box27686_14_gram1348_left_eq box27686_14_gram1348_right_eq box27686_14_gram1349_checked box27686_14_gram1366_checked

def box27686_14_gram1346 : Tree 12 := .split 0 0x0 1 7 (-85861951515212) box27686_14_gram1347 box27686_14_gram1348
theorem box27686_14_gram1346_checked : box27686_14_gram1346.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram1282_right = true :=
  Tree.checkToFrom_split_eq box27686_14_gram1346_run box27686_14_gram1346_left_eq box27686_14_gram1346_right_eq box27686_14_gram1347_checked box27686_14_gram1348_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
