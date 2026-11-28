module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5620Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5620Box12.Bounds

/-! # Gram checks for row 5620 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box5620_12_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram48_right.bind (run row5620Orientation.signs 1 0xa397))).map Grid.toRows)
private def box5620_12_gram72_run0 : Option (Grid 12) := box5620_12_gram72_run0Rows.map Grid.ofRows
private theorem box5620_12_gram72_run0_eq : (box5620_12_gram48_right.bind (run row5620Orientation.signs 1 0xa397)) = box5620_12_gram72_run0 := by decide +kernel

private theorem box5620_12_gram72_run : box5620_12_gram48_right.bind (run row5620Orientation.signs 1 0xa397) = box5620_12_gram72_run0 :=
  box5620_12_gram72_run0_eq

private def box5620_12_gram72_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_12_gram72_run0 0 0 1 9 (47077777583876) false).map Grid.toRows)
private def box5620_12_gram72_left : Option (Grid 12) := box5620_12_gram72_leftRows.map Grid.ofRows
private theorem box5620_12_gram72_left_eq : splitChild? row5620Orientation.signs box5620_12_gram72_run0 0 0 1 9 (47077777583876) false = box5620_12_gram72_left := by decide +kernel

private def box5620_12_gram72_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_12_gram72_run0 0 0 1 9 (47077777583876) true).map Grid.toRows)
private def box5620_12_gram72_right : Option (Grid 12) := box5620_12_gram72_rightRows.map Grid.ofRows
private theorem box5620_12_gram72_right_eq : splitChild? row5620Orientation.signs box5620_12_gram72_run0 0 0 1 9 (47077777583876) true = box5620_12_gram72_right := by decide +kernel

private def box5620_12_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram72_left.bind (run row5620Orientation.signs 2 0xa2959261))).map Grid.toRows)
private def box5620_12_gram73_run0 : Option (Grid 12) := box5620_12_gram73_run0Rows.map Grid.ofRows
private theorem box5620_12_gram73_run0_eq : (box5620_12_gram72_left.bind (run row5620Orientation.signs 2 0xa2959261)) = box5620_12_gram73_run0 := by decide +kernel

private theorem box5620_12_gram73_run : box5620_12_gram72_left.bind (run row5620Orientation.signs 2 0xa2959261) = box5620_12_gram73_run0 :=
  box5620_12_gram73_run0_eq

private def box5620_12_gram73_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_12_gram73_run0 0 0 3 9 (-149302714259704) false).map Grid.toRows)
private def box5620_12_gram73_left : Option (Grid 12) := box5620_12_gram73_leftRows.map Grid.ofRows
private theorem box5620_12_gram73_left_eq : splitChild? row5620Orientation.signs box5620_12_gram73_run0 0 0 3 9 (-149302714259704) false = box5620_12_gram73_left := by decide +kernel

private def box5620_12_gram73_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_12_gram73_run0 0 0 3 9 (-149302714259704) true).map Grid.toRows)
private def box5620_12_gram73_right : Option (Grid 12) := box5620_12_gram73_rightRows.map Grid.ofRows
private theorem box5620_12_gram73_right_eq : splitChild? row5620Orientation.signs box5620_12_gram73_run0 0 0 3 9 (-149302714259704) true = box5620_12_gram73_right := by decide +kernel

private def box5620_12_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram73_left.bind (run row5620Orientation.signs 1 0xa193))).map Grid.toRows)
private def box5620_12_gram74_run0 : Option (Grid 12) := box5620_12_gram74_run0Rows.map Grid.ofRows
private theorem box5620_12_gram74_run0_eq : (box5620_12_gram73_left.bind (run row5620Orientation.signs 1 0xa193)) = box5620_12_gram74_run0 := by decide +kernel

private theorem box5620_12_gram74_run : box5620_12_gram73_left.bind (run row5620Orientation.signs 1 0xa193) = box5620_12_gram74_run0 :=
  box5620_12_gram74_run0_eq

private def box5620_12_gram74_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_12_gram74_run0 0 0 7 9 (-128964504984311) false).map Grid.toRows)
private def box5620_12_gram74_left : Option (Grid 12) := box5620_12_gram74_leftRows.map Grid.ofRows
private theorem box5620_12_gram74_left_eq : splitChild? row5620Orientation.signs box5620_12_gram74_run0 0 0 7 9 (-128964504984311) false = box5620_12_gram74_left := by decide +kernel

private def box5620_12_gram74_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_12_gram74_run0 0 0 7 9 (-128964504984311) true).map Grid.toRows)
private def box5620_12_gram74_right : Option (Grid 12) := box5620_12_gram74_rightRows.map Grid.ofRows
private theorem box5620_12_gram74_right_eq : splitChild? row5620Orientation.signs box5620_12_gram74_run0 0 0 7 9 (-128964504984311) true = box5620_12_gram74_right := by decide +kernel

private def box5620_12_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram74_left.bind (run row5620Orientation.signs 8 0xa29595a2a132a2913210a29595a2a132a29132612190a295906395a2a1326032a291926121903210a295906395a2a1326032a29121903210a163a0639063a1326032926132612190a697a397769390636032))).map Grid.toRows)
private def box5620_12_gram75_run0 : Option (Grid 12) := box5620_12_gram75_run0Rows.map Grid.ofRows
private theorem box5620_12_gram75_run0_eq : (box5620_12_gram74_left.bind (run row5620Orientation.signs 8 0xa29595a2a132a2913210a29595a2a132a29132612190a295906395a2a1326032a291926121903210a295906395a2a1326032a29121903210a163a0639063a1326032926132612190a697a397769390636032)) = box5620_12_gram75_run0 := by decide +kernel

private def box5620_12_gram75_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram75_run0.bind (run row5620Orientation.signs 8 0xa29595a2a132a2913210a29595a2a132a29132612190a295906395a2a1326032a291926121903210a295906395a2a1326032a29121903210a163a0639063a1326032))).map Grid.toRows)
private def box5620_12_gram75_run8 : Option (Grid 12) := box5620_12_gram75_run8Rows.map Grid.ofRows
private theorem box5620_12_gram75_run8_eq : (box5620_12_gram75_run0.bind (run row5620Orientation.signs 8 0xa29595a2a132a2913210a29595a2a132a29132612190a295906395a2a1326032a291926121903210a295906395a2a1326032a29121903210a163a0639063a1326032)) = box5620_12_gram75_run8 := by decide +kernel

private def box5620_12_gram75_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram75_run8.bind (run row5620Orientation.signs 8 0xa29595a2a132a2913210a29595a2a132a29132612190a295906395a2a1326032a291926121903210a295906395a2a1326032))).map Grid.toRows)
private def box5620_12_gram75_run16 : Option (Grid 12) := box5620_12_gram75_run16Rows.map Grid.ofRows
private theorem box5620_12_gram75_run16_eq : (box5620_12_gram75_run8.bind (run row5620Orientation.signs 8 0xa29595a2a132a2913210a29595a2a132a29132612190a295906395a2a1326032a291926121903210a295906395a2a1326032)) = box5620_12_gram75_run16 := by decide +kernel

private def box5620_12_gram75_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram75_run16.bind (run row5620Orientation.signs 8 0xa29595a2a132a2913210a29595a2a132a29132612190a295906395a2a1326032a291))).map Grid.toRows)
private def box5620_12_gram75_run24 : Option (Grid 12) := box5620_12_gram75_run24Rows.map Grid.ofRows
private theorem box5620_12_gram75_run24_eq : (box5620_12_gram75_run16.bind (run row5620Orientation.signs 8 0xa29595a2a132a2913210a29595a2a132a29132612190a295906395a2a1326032a291)) = box5620_12_gram75_run24 := by decide +kernel

private def box5620_12_gram75_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram75_run24.bind (run row5620Orientation.signs 8 0xa29595a2a132a2913210a29595a2a132a291))).map Grid.toRows)
private def box5620_12_gram75_run32 : Option (Grid 12) := box5620_12_gram75_run32Rows.map Grid.ofRows
private theorem box5620_12_gram75_run32_eq : (box5620_12_gram75_run24.bind (run row5620Orientation.signs 8 0xa29595a2a132a2913210a29595a2a132a291)) = box5620_12_gram75_run32 := by decide +kernel

private def box5620_12_gram75_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram75_run32.bind (run row5620Orientation.signs 1 0xa295))).map Grid.toRows)
private def box5620_12_gram75_run40 : Option (Grid 12) := box5620_12_gram75_run40Rows.map Grid.ofRows
private theorem box5620_12_gram75_run40_eq : (box5620_12_gram75_run32.bind (run row5620Orientation.signs 1 0xa295)) = box5620_12_gram75_run40 := by decide +kernel

private theorem box5620_12_gram75_run : box5620_12_gram74_left.bind (run row5620Orientation.signs 41 0xa29595a2a132a2913210a29595a2a132a29132612190a295906395a2a1326032a291926121903210a295906395a2a1326032a29121903210a163a0639063a1326032926132612190a697a397769390636032) = box5620_12_gram75_run40 :=
  run_from_eq row5620Orientation.signs 8 33 0xa29595a2a132a2913210a29595a2a132a29132612190a295906395a2a1326032a291926121903210a295906395a2a1326032a29121903210a163a0639063a1326032926132612190a697a397769390636032 box5620_12_gram75_run0_eq (run_from_eq row5620Orientation.signs 8 25 0xa29595a2a132a2913210a29595a2a132a29132612190a295906395a2a1326032a291926121903210a295906395a2a1326032a29121903210a163a0639063a1326032 box5620_12_gram75_run8_eq (run_from_eq row5620Orientation.signs 8 17 0xa29595a2a132a2913210a29595a2a132a29132612190a295906395a2a1326032a291926121903210a295906395a2a1326032 box5620_12_gram75_run16_eq (run_from_eq row5620Orientation.signs 8 9 0xa29595a2a132a2913210a29595a2a132a29132612190a295906395a2a1326032a291 box5620_12_gram75_run24_eq (run_from_eq row5620Orientation.signs 8 1 0xa29595a2a132a2913210a29595a2a132a291 box5620_12_gram75_run32_eq (box5620_12_gram75_run40_eq)))))

private def box5620_12_gram75_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_12_gram75_run40 0 0 1 9 (36832969534167) false).map Grid.toRows)
private def box5620_12_gram75_left : Option (Grid 12) := box5620_12_gram75_leftRows.map Grid.ofRows
private theorem box5620_12_gram75_left_eq : splitChild? row5620Orientation.signs box5620_12_gram75_run40 0 0 1 9 (36832969534167) false = box5620_12_gram75_left := by decide +kernel

private def box5620_12_gram75_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_12_gram75_run40 0 0 1 9 (36832969534167) true).map Grid.toRows)
private def box5620_12_gram75_right : Option (Grid 12) := box5620_12_gram75_rightRows.map Grid.ofRows
private theorem box5620_12_gram75_right_eq : splitChild? row5620Orientation.signs box5620_12_gram75_run40 0 0 1 9 (36832969534167) true = box5620_12_gram75_right := by decide +kernel

private def box5620_12_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram75_left.bind (run row5620Orientation.signs 8 0x3120329772a57293759095a250a2a291926190312190))).map Grid.toRows)
private def box5620_12_gram76_run0 : Option (Grid 12) := box5620_12_gram76_run0Rows.map Grid.ofRows
private theorem box5620_12_gram76_run0_eq : (box5620_12_gram75_left.bind (run row5620Orientation.signs 8 0x3120329772a57293759095a250a2a291926190312190)) = box5620_12_gram76_run0 := by decide +kernel

private def box5620_12_gram76_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram76_run0.bind (run row5620Orientation.signs 3 0x3120329772a5))).map Grid.toRows)
private def box5620_12_gram76_run8 : Option (Grid 12) := box5620_12_gram76_run8Rows.map Grid.ofRows
private theorem box5620_12_gram76_run8_eq : (box5620_12_gram76_run0.bind (run row5620Orientation.signs 3 0x3120329772a5)) = box5620_12_gram76_run8 := by decide +kernel

private theorem box5620_12_gram76_run : box5620_12_gram75_left.bind (run row5620Orientation.signs 11 0x3120329772a57293759095a250a2a291926190312190) = box5620_12_gram76_run8 :=
  run_from_eq row5620Orientation.signs 8 3 0x3120329772a57293759095a250a2a291926190312190 box5620_12_gram76_run0_eq (box5620_12_gram76_run8_eq)

def box5620_12_gram76 : Tree 12 := .close 11 0x3120329772a57293759095a250a2a291926190312190
private theorem box5620_12_gram76_checked : box5620_12_gram76.checkToFrom row5620Orientation.signs (fun _ => false) box5620_12_gram75_left = true :=
  Tree.checkToFrom_close_eq box5620_12_gram76_run (by decide +kernel)

private def box5620_12_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram75_right.bind (run row5620Orientation.signs 8 0x92a5a29192619521213051203210329772a5a295729395a250a2a29192617590219051a9a295a19395a250a2a29192619031))).map Grid.toRows)
private def box5620_12_gram77_run0 : Option (Grid 12) := box5620_12_gram77_run0Rows.map Grid.ofRows
private theorem box5620_12_gram77_run0_eq : (box5620_12_gram75_right.bind (run row5620Orientation.signs 8 0x92a5a29192619521213051203210329772a5a295729395a250a2a29192617590219051a9a295a19395a250a2a29192619031)) = box5620_12_gram77_run0 := by decide +kernel

private def box5620_12_gram77_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram77_run0.bind (run row5620Orientation.signs 8 0x92a5a29192619521213051203210329772a5a295729395a250a2a291926175902190))).map Grid.toRows)
private def box5620_12_gram77_run8 : Option (Grid 12) := box5620_12_gram77_run8Rows.map Grid.ofRows
private theorem box5620_12_gram77_run8_eq : (box5620_12_gram77_run0.bind (run row5620Orientation.signs 8 0x92a5a29192619521213051203210329772a5a295729395a250a2a291926175902190)) = box5620_12_gram77_run8 := by decide +kernel

private def box5620_12_gram77_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram77_run8.bind (run row5620Orientation.signs 8 0x92a5a29192619521213051203210329772a5))).map Grid.toRows)
private def box5620_12_gram77_run16 : Option (Grid 12) := box5620_12_gram77_run16Rows.map Grid.ofRows
private theorem box5620_12_gram77_run16_eq : (box5620_12_gram77_run8.bind (run row5620Orientation.signs 8 0x92a5a29192619521213051203210329772a5)) = box5620_12_gram77_run16 := by decide +kernel

private def box5620_12_gram77_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram77_run16.bind (run row5620Orientation.signs 1 0x92a5))).map Grid.toRows)
private def box5620_12_gram77_run24 : Option (Grid 12) := box5620_12_gram77_run24Rows.map Grid.ofRows
private theorem box5620_12_gram77_run24_eq : (box5620_12_gram77_run16.bind (run row5620Orientation.signs 1 0x92a5)) = box5620_12_gram77_run24 := by decide +kernel

private theorem box5620_12_gram77_run : box5620_12_gram75_right.bind (run row5620Orientation.signs 25 0x92a5a29192619521213051203210329772a5a295729395a250a2a29192617590219051a9a295a19395a250a2a29192619031) = box5620_12_gram77_run24 :=
  run_from_eq row5620Orientation.signs 8 17 0x92a5a29192619521213051203210329772a5a295729395a250a2a29192617590219051a9a295a19395a250a2a29192619031 box5620_12_gram77_run0_eq (run_from_eq row5620Orientation.signs 8 9 0x92a5a29192619521213051203210329772a5a295729395a250a2a291926175902190 box5620_12_gram77_run8_eq (run_from_eq row5620Orientation.signs 8 1 0x92a5a29192619521213051203210329772a5 box5620_12_gram77_run16_eq (box5620_12_gram77_run24_eq)))

def box5620_12_gram77 : Tree 12 := .close 25 0x92a5a29192619521213051203210329772a5a295729395a250a2a29192617590219051a9a295a19395a250a2a29192619031
private theorem box5620_12_gram77_checked : box5620_12_gram77.checkToFrom row5620Orientation.signs (fun _ => false) box5620_12_gram75_right = true :=
  Tree.checkToFrom_close_eq box5620_12_gram77_run (by decide +kernel)

def box5620_12_gram75 : Tree 12 := .split 41 0xa29595a2a132a2913210a29595a2a132a29132612190a295906395a2a1326032a291926121903210a295906395a2a1326032a29121903210a163a0639063a1326032926132612190a697a397769390636032 1 9 (36832969534167) box5620_12_gram76 box5620_12_gram77
private theorem box5620_12_gram75_checked : box5620_12_gram75.checkToFrom row5620Orientation.signs (fun _ => false) box5620_12_gram74_left = true :=
  Tree.checkToFrom_split_eq box5620_12_gram75_run box5620_12_gram75_left_eq box5620_12_gram75_right_eq box5620_12_gram76_checked box5620_12_gram77_checked

private def box5620_12_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram74_right.bind (run row5620Orientation.signs 8 0xa29595a250626032a29192613210a1737163a0632190a697a397769390739063))).map Grid.toRows)
private def box5620_12_gram78_run0 : Option (Grid 12) := box5620_12_gram78_run0Rows.map Grid.ofRows
private theorem box5620_12_gram78_run0_eq : (box5620_12_gram74_right.bind (run row5620Orientation.signs 8 0xa29595a250626032a29192613210a1737163a0632190a697a397769390739063)) = box5620_12_gram78_run0 := by decide +kernel

private def box5620_12_gram78_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram78_run0.bind (run row5620Orientation.signs 8 0xa29595a250626032a29192613210a173))).map Grid.toRows)
private def box5620_12_gram78_run8 : Option (Grid 12) := box5620_12_gram78_run8Rows.map Grid.ofRows
private theorem box5620_12_gram78_run8_eq : (box5620_12_gram78_run0.bind (run row5620Orientation.signs 8 0xa29595a250626032a29192613210a173)) = box5620_12_gram78_run8 := by decide +kernel

private theorem box5620_12_gram78_run : box5620_12_gram74_right.bind (run row5620Orientation.signs 16 0xa29595a250626032a29192613210a1737163a0632190a697a397769390739063) = box5620_12_gram78_run8 :=
  run_from_eq row5620Orientation.signs 8 8 0xa29595a250626032a29192613210a1737163a0632190a697a397769390739063 box5620_12_gram78_run0_eq (box5620_12_gram78_run8_eq)

private def box5620_12_gram78_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_12_gram78_run8 0 0 1 9 (36832969534167) false).map Grid.toRows)
private def box5620_12_gram78_left : Option (Grid 12) := box5620_12_gram78_leftRows.map Grid.ofRows
private theorem box5620_12_gram78_left_eq : splitChild? row5620Orientation.signs box5620_12_gram78_run8 0 0 1 9 (36832969534167) false = box5620_12_gram78_left := by decide +kernel

private def box5620_12_gram78_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_12_gram78_run8 0 0 1 9 (36832969534167) true).map Grid.toRows)
private def box5620_12_gram78_right : Option (Grid 12) := box5620_12_gram78_rightRows.map Grid.ofRows
private theorem box5620_12_gram78_right_eq : splitChild? row5620Orientation.signs box5620_12_gram78_run8 0 0 1 9 (36832969534167) true = box5620_12_gram78_right := by decide +kernel

private def box5620_12_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram78_left.bind (run row5620Orientation.signs 8 0x72a57293759095a250a2a29192612190))).map Grid.toRows)
private def box5620_12_gram79_run0 : Option (Grid 12) := box5620_12_gram79_run0Rows.map Grid.ofRows
private theorem box5620_12_gram79_run0_eq : (box5620_12_gram78_left.bind (run row5620Orientation.signs 8 0x72a57293759095a250a2a29192612190)) = box5620_12_gram79_run0 := by decide +kernel

private theorem box5620_12_gram79_run : box5620_12_gram78_left.bind (run row5620Orientation.signs 8 0x72a57293759095a250a2a29192612190) = box5620_12_gram79_run0 :=
  box5620_12_gram79_run0_eq

def box5620_12_gram79 : Tree 12 := .close 8 0x72a57293759095a250a2a29192612190
private theorem box5620_12_gram79_checked : box5620_12_gram79.checkToFrom row5620Orientation.signs (fun _ => false) box5620_12_gram78_left = true :=
  Tree.checkToFrom_close_eq box5620_12_gram79_run (by decide +kernel)

private def box5620_12_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram78_right.bind (run row5620Orientation.signs 8 0x72a5a295729395a275903210329772a5a295729395a250a2a291926175902190a295a19395a2a29192619031))).map Grid.toRows)
private def box5620_12_gram80_run0 : Option (Grid 12) := box5620_12_gram80_run0Rows.map Grid.ofRows
private theorem box5620_12_gram80_run0_eq : (box5620_12_gram78_right.bind (run row5620Orientation.signs 8 0x72a5a295729395a275903210329772a5a295729395a250a2a291926175902190a295a19395a2a29192619031)) = box5620_12_gram80_run0 := by decide +kernel

private def box5620_12_gram80_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram80_run0.bind (run row5620Orientation.signs 8 0x72a5a295729395a275903210329772a5a295729395a250a2a2919261))).map Grid.toRows)
private def box5620_12_gram80_run8 : Option (Grid 12) := box5620_12_gram80_run8Rows.map Grid.ofRows
private theorem box5620_12_gram80_run8_eq : (box5620_12_gram80_run0.bind (run row5620Orientation.signs 8 0x72a5a295729395a275903210329772a5a295729395a250a2a2919261)) = box5620_12_gram80_run8 := by decide +kernel

private def box5620_12_gram80_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram80_run8.bind (run row5620Orientation.signs 6 0x72a5a295729395a275903210))).map Grid.toRows)
private def box5620_12_gram80_run16 : Option (Grid 12) := box5620_12_gram80_run16Rows.map Grid.ofRows
private theorem box5620_12_gram80_run16_eq : (box5620_12_gram80_run8.bind (run row5620Orientation.signs 6 0x72a5a295729395a275903210)) = box5620_12_gram80_run16 := by decide +kernel

private theorem box5620_12_gram80_run : box5620_12_gram78_right.bind (run row5620Orientation.signs 22 0x72a5a295729395a275903210329772a5a295729395a250a2a291926175902190a295a19395a2a29192619031) = box5620_12_gram80_run16 :=
  run_from_eq row5620Orientation.signs 8 14 0x72a5a295729395a275903210329772a5a295729395a250a2a291926175902190a295a19395a2a29192619031 box5620_12_gram80_run0_eq (run_from_eq row5620Orientation.signs 8 6 0x72a5a295729395a275903210329772a5a295729395a250a2a2919261 box5620_12_gram80_run8_eq (box5620_12_gram80_run16_eq))

def box5620_12_gram80 : Tree 12 := .close 22 0x72a5a295729395a275903210329772a5a295729395a250a2a291926175902190a295a19395a2a29192619031
private theorem box5620_12_gram80_checked : box5620_12_gram80.checkToFrom row5620Orientation.signs (fun _ => false) box5620_12_gram78_right = true :=
  Tree.checkToFrom_close_eq box5620_12_gram80_run (by decide +kernel)

def box5620_12_gram78 : Tree 12 := .split 16 0xa29595a250626032a29192613210a1737163a0632190a697a397769390739063 1 9 (36832969534167) box5620_12_gram79 box5620_12_gram80
private theorem box5620_12_gram78_checked : box5620_12_gram78.checkToFrom row5620Orientation.signs (fun _ => false) box5620_12_gram74_right = true :=
  Tree.checkToFrom_split_eq box5620_12_gram78_run box5620_12_gram78_left_eq box5620_12_gram78_right_eq box5620_12_gram79_checked box5620_12_gram80_checked

def box5620_12_gram74 : Tree 12 := .split 1 0xa193 7 9 (-128964504984311) box5620_12_gram75 box5620_12_gram78
private theorem box5620_12_gram74_checked : box5620_12_gram74.checkToFrom row5620Orientation.signs (fun _ => false) box5620_12_gram73_left = true :=
  Tree.checkToFrom_split_eq box5620_12_gram74_run box5620_12_gram74_left_eq box5620_12_gram74_right_eq box5620_12_gram75_checked box5620_12_gram78_checked

private def box5620_12_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram73_right.bind (run row5620Orientation.signs 8 0x713221303210329772a5a295729395a27192a29192617590213032103297a17672a5a29572937193906395a27192a1326032a691a29192617590213032103297a17672a5a2957293906395a271925062a1326032a691759021303210a2973296a17672a5a295729395a26592a291926175907190213032103296a176a295906395a25062a1326032a29192617190213032103296a176a295906395a26592a1326032a29192617190213032103296a176a295906395a2a132603292617190213032103296a295a693a293a173906395a260329261903171902130a39732967693a2939063))).map Grid.toRows)
private def box5620_12_gram81_run0 : Option (Grid 12) := box5620_12_gram81_run0Rows.map Grid.ofRows
private theorem box5620_12_gram81_run0_eq : (box5620_12_gram73_right.bind (run row5620Orientation.signs 8 0x713221303210329772a5a295729395a27192a29192617590213032103297a17672a5a29572937193906395a27192a1326032a691a29192617590213032103297a17672a5a2957293906395a271925062a1326032a691759021303210a2973296a17672a5a295729395a26592a291926175907190213032103296a176a295906395a25062a1326032a29192617190213032103296a176a295906395a26592a1326032a29192617190213032103296a176a295906395a2a132603292617190213032103296a295a693a293a173906395a260329261903171902130a39732967693a2939063)) = box5620_12_gram81_run0 := by decide +kernel

private def box5620_12_gram81_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram81_run0.bind (run row5620Orientation.signs 8 0x713221303210329772a5a295729395a27192a29192617590213032103297a17672a5a29572937193906395a27192a1326032a691a29192617590213032103297a17672a5a2957293906395a271925062a1326032a691759021303210a2973296a17672a5a295729395a26592a291926175907190213032103296a176a295906395a25062a1326032a29192617190213032103296a176a295906395a26592a1326032a29192617190213032103296a176a295906395a2a132603292617190213032103296a295a693a293a173906395a260329261))).map Grid.toRows)
private def box5620_12_gram81_run8 : Option (Grid 12) := box5620_12_gram81_run8Rows.map Grid.ofRows
private theorem box5620_12_gram81_run8_eq : (box5620_12_gram81_run0.bind (run row5620Orientation.signs 8 0x713221303210329772a5a295729395a27192a29192617590213032103297a17672a5a29572937193906395a27192a1326032a691a29192617590213032103297a17672a5a2957293906395a271925062a1326032a691759021303210a2973296a17672a5a295729395a26592a291926175907190213032103296a176a295906395a25062a1326032a29192617190213032103296a176a295906395a26592a1326032a29192617190213032103296a176a295906395a2a132603292617190213032103296a295a693a293a173906395a260329261)) = box5620_12_gram81_run8 := by decide +kernel

private def box5620_12_gram81_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram81_run8.bind (run row5620Orientation.signs 8 0x713221303210329772a5a295729395a27192a29192617590213032103297a17672a5a29572937193906395a27192a1326032a691a29192617590213032103297a17672a5a2957293906395a271925062a1326032a691759021303210a2973296a17672a5a295729395a26592a291926175907190213032103296a176a295906395a25062a1326032a29192617190213032103296a176a295906395a26592a1326032a29192617190213032103296a176a295906395a2a132603292617190213032103296))).map Grid.toRows)
private def box5620_12_gram81_run16 : Option (Grid 12) := box5620_12_gram81_run16Rows.map Grid.ofRows
private theorem box5620_12_gram81_run16_eq : (box5620_12_gram81_run8.bind (run row5620Orientation.signs 8 0x713221303210329772a5a295729395a27192a29192617590213032103297a17672a5a29572937193906395a27192a1326032a691a29192617590213032103297a17672a5a2957293906395a271925062a1326032a691759021303210a2973296a17672a5a295729395a26592a291926175907190213032103296a176a295906395a25062a1326032a29192617190213032103296a176a295906395a26592a1326032a29192617190213032103296a176a295906395a2a132603292617190213032103296)) = box5620_12_gram81_run16 := by decide +kernel

private def box5620_12_gram81_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram81_run16.bind (run row5620Orientation.signs 8 0x713221303210329772a5a295729395a27192a29192617590213032103297a17672a5a29572937193906395a27192a1326032a691a29192617590213032103297a17672a5a2957293906395a271925062a1326032a691759021303210a2973296a17672a5a295729395a26592a291926175907190213032103296a176a295906395a25062a1326032a29192617190213032103296a176a295906395a26592a1326032a29192617190213032103296a176a2959063))).map Grid.toRows)
private def box5620_12_gram81_run24 : Option (Grid 12) := box5620_12_gram81_run24Rows.map Grid.ofRows
private theorem box5620_12_gram81_run24_eq : (box5620_12_gram81_run16.bind (run row5620Orientation.signs 8 0x713221303210329772a5a295729395a27192a29192617590213032103297a17672a5a29572937193906395a27192a1326032a691a29192617590213032103297a17672a5a2957293906395a271925062a1326032a691759021303210a2973296a17672a5a295729395a26592a291926175907190213032103296a176a295906395a25062a1326032a29192617190213032103296a176a295906395a26592a1326032a29192617190213032103296a176a2959063)) = box5620_12_gram81_run24 := by decide +kernel

private def box5620_12_gram81_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram81_run24.bind (run row5620Orientation.signs 8 0x713221303210329772a5a295729395a27192a29192617590213032103297a17672a5a29572937193906395a27192a1326032a691a29192617590213032103297a17672a5a2957293906395a271925062a1326032a691759021303210a2973296a17672a5a295729395a26592a291926175907190213032103296a176a295906395a25062a1326032a29192617190213032103296a176a295906395a26592a1326032a291))).map Grid.toRows)
private def box5620_12_gram81_run32 : Option (Grid 12) := box5620_12_gram81_run32Rows.map Grid.ofRows
private theorem box5620_12_gram81_run32_eq : (box5620_12_gram81_run24.bind (run row5620Orientation.signs 8 0x713221303210329772a5a295729395a27192a29192617590213032103297a17672a5a29572937193906395a27192a1326032a691a29192617590213032103297a17672a5a2957293906395a271925062a1326032a691759021303210a2973296a17672a5a295729395a26592a291926175907190213032103296a176a295906395a25062a1326032a29192617190213032103296a176a295906395a26592a1326032a291)) = box5620_12_gram81_run32 := by decide +kernel

private def box5620_12_gram81_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram81_run32.bind (run row5620Orientation.signs 8 0x713221303210329772a5a295729395a27192a29192617590213032103297a17672a5a29572937193906395a27192a1326032a691a29192617590213032103297a17672a5a2957293906395a271925062a1326032a691759021303210a2973296a17672a5a295729395a26592a291926175907190213032103296a176a295906395a25062a1326032a29192617190213032103296))).map Grid.toRows)
private def box5620_12_gram81_run40 : Option (Grid 12) := box5620_12_gram81_run40Rows.map Grid.ofRows
private theorem box5620_12_gram81_run40_eq : (box5620_12_gram81_run32.bind (run row5620Orientation.signs 8 0x713221303210329772a5a295729395a27192a29192617590213032103297a17672a5a29572937193906395a27192a1326032a691a29192617590213032103297a17672a5a2957293906395a271925062a1326032a691759021303210a2973296a17672a5a295729395a26592a291926175907190213032103296a176a295906395a25062a1326032a29192617190213032103296)) = box5620_12_gram81_run40 := by decide +kernel

private def box5620_12_gram81_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram81_run40.bind (run row5620Orientation.signs 8 0x713221303210329772a5a295729395a27192a29192617590213032103297a17672a5a29572937193906395a27192a1326032a691a29192617590213032103297a17672a5a2957293906395a271925062a1326032a691759021303210a2973296a17672a5a295729395a26592a291926175907190213032103296a176a295906395a25062))).map Grid.toRows)
private def box5620_12_gram81_run48 : Option (Grid 12) := box5620_12_gram81_run48Rows.map Grid.ofRows
private theorem box5620_12_gram81_run48_eq : (box5620_12_gram81_run40.bind (run row5620Orientation.signs 8 0x713221303210329772a5a295729395a27192a29192617590213032103297a17672a5a29572937193906395a27192a1326032a691a29192617590213032103297a17672a5a2957293906395a271925062a1326032a691759021303210a2973296a17672a5a295729395a26592a291926175907190213032103296a176a295906395a25062)) = box5620_12_gram81_run48 := by decide +kernel

private def box5620_12_gram81_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram81_run48.bind (run row5620Orientation.signs 8 0x713221303210329772a5a295729395a27192a29192617590213032103297a17672a5a29572937193906395a27192a1326032a691a29192617590213032103297a17672a5a2957293906395a271925062a1326032a691759021303210a2973296a17672a5a295729395a26592a291926175907190))).map Grid.toRows)
private def box5620_12_gram81_run56 : Option (Grid 12) := box5620_12_gram81_run56Rows.map Grid.ofRows
private theorem box5620_12_gram81_run56_eq : (box5620_12_gram81_run48.bind (run row5620Orientation.signs 8 0x713221303210329772a5a295729395a27192a29192617590213032103297a17672a5a29572937193906395a27192a1326032a691a29192617590213032103297a17672a5a2957293906395a271925062a1326032a691759021303210a2973296a17672a5a295729395a26592a291926175907190)) = box5620_12_gram81_run56 := by decide +kernel

private def box5620_12_gram81_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram81_run56.bind (run row5620Orientation.signs 8 0x713221303210329772a5a295729395a27192a29192617590213032103297a17672a5a29572937193906395a27192a1326032a691a29192617590213032103297a17672a5a2957293906395a271925062a1326032a691759021303210a2973296a17672a5))).map Grid.toRows)
private def box5620_12_gram81_run64 : Option (Grid 12) := box5620_12_gram81_run64Rows.map Grid.ofRows
private theorem box5620_12_gram81_run64_eq : (box5620_12_gram81_run56.bind (run row5620Orientation.signs 8 0x713221303210329772a5a295729395a27192a29192617590213032103297a17672a5a29572937193906395a27192a1326032a691a29192617590213032103297a17672a5a2957293906395a271925062a1326032a691759021303210a2973296a17672a5)) = box5620_12_gram81_run64 := by decide +kernel

private def box5620_12_gram81_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram81_run64.bind (run row5620Orientation.signs 8 0x713221303210329772a5a295729395a27192a29192617590213032103297a17672a5a29572937193906395a27192a1326032a691a29192617590213032103297a17672a5a2957293906395a271925062a1326032))).map Grid.toRows)
private def box5620_12_gram81_run72 : Option (Grid 12) := box5620_12_gram81_run72Rows.map Grid.ofRows
private theorem box5620_12_gram81_run72_eq : (box5620_12_gram81_run64.bind (run row5620Orientation.signs 8 0x713221303210329772a5a295729395a27192a29192617590213032103297a17672a5a29572937193906395a27192a1326032a691a29192617590213032103297a17672a5a2957293906395a271925062a1326032)) = box5620_12_gram81_run72 := by decide +kernel

private def box5620_12_gram81_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram81_run72.bind (run row5620Orientation.signs 8 0x713221303210329772a5a295729395a27192a29192617590213032103297a17672a5a29572937193906395a27192a1326032a691a29192617590213032103297a17672a5))).map Grid.toRows)
private def box5620_12_gram81_run80 : Option (Grid 12) := box5620_12_gram81_run80Rows.map Grid.ofRows
private theorem box5620_12_gram81_run80_eq : (box5620_12_gram81_run72.bind (run row5620Orientation.signs 8 0x713221303210329772a5a295729395a27192a29192617590213032103297a17672a5a29572937193906395a27192a1326032a691a29192617590213032103297a17672a5)) = box5620_12_gram81_run80 := by decide +kernel

private def box5620_12_gram81_run88Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram81_run80.bind (run row5620Orientation.signs 8 0x713221303210329772a5a295729395a27192a29192617590213032103297a17672a5a29572937193906395a27192a1326032a691))).map Grid.toRows)
private def box5620_12_gram81_run88 : Option (Grid 12) := box5620_12_gram81_run88Rows.map Grid.ofRows
private theorem box5620_12_gram81_run88_eq : (box5620_12_gram81_run80.bind (run row5620Orientation.signs 8 0x713221303210329772a5a295729395a27192a29192617590213032103297a17672a5a29572937193906395a27192a1326032a691)) = box5620_12_gram81_run88 := by decide +kernel

private def box5620_12_gram81_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram81_run88.bind (run row5620Orientation.signs 8 0x713221303210329772a5a295729395a27192a29192617590213032103297a17672a5a295))).map Grid.toRows)
private def box5620_12_gram81_run96 : Option (Grid 12) := box5620_12_gram81_run96Rows.map Grid.ofRows
private theorem box5620_12_gram81_run96_eq : (box5620_12_gram81_run88.bind (run row5620Orientation.signs 8 0x713221303210329772a5a295729395a27192a29192617590213032103297a17672a5a295)) = box5620_12_gram81_run96 := by decide +kernel

private def box5620_12_gram81_run104Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram81_run96.bind (run row5620Orientation.signs 8 0x713221303210329772a5a295729395a27192a291))).map Grid.toRows)
private def box5620_12_gram81_run104 : Option (Grid 12) := box5620_12_gram81_run104Rows.map Grid.ofRows
private theorem box5620_12_gram81_run104_eq : (box5620_12_gram81_run96.bind (run row5620Orientation.signs 8 0x713221303210329772a5a295729395a27192a291)) = box5620_12_gram81_run104 := by decide +kernel

private def box5620_12_gram81_run112Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram81_run104.bind (run row5620Orientation.signs 2 0x71322130))).map Grid.toRows)
private def box5620_12_gram81_run112 : Option (Grid 12) := box5620_12_gram81_run112Rows.map Grid.ofRows
private theorem box5620_12_gram81_run112_eq : (box5620_12_gram81_run104.bind (run row5620Orientation.signs 2 0x71322130)) = box5620_12_gram81_run112 := by decide +kernel

private theorem box5620_12_gram81_run : box5620_12_gram73_right.bind (run row5620Orientation.signs 114 0x713221303210329772a5a295729395a27192a29192617590213032103297a17672a5a29572937193906395a27192a1326032a691a29192617590213032103297a17672a5a2957293906395a271925062a1326032a691759021303210a2973296a17672a5a295729395a26592a291926175907190213032103296a176a295906395a25062a1326032a29192617190213032103296a176a295906395a26592a1326032a29192617190213032103296a176a295906395a2a132603292617190213032103296a295a693a293a173906395a260329261903171902130a39732967693a2939063) = box5620_12_gram81_run112 :=
  run_from_eq row5620Orientation.signs 8 106 0x713221303210329772a5a295729395a27192a29192617590213032103297a17672a5a29572937193906395a27192a1326032a691a29192617590213032103297a17672a5a2957293906395a271925062a1326032a691759021303210a2973296a17672a5a295729395a26592a291926175907190213032103296a176a295906395a25062a1326032a29192617190213032103296a176a295906395a26592a1326032a29192617190213032103296a176a295906395a2a132603292617190213032103296a295a693a293a173906395a260329261903171902130a39732967693a2939063 box5620_12_gram81_run0_eq (run_from_eq row5620Orientation.signs 8 98 0x713221303210329772a5a295729395a27192a29192617590213032103297a17672a5a29572937193906395a27192a1326032a691a29192617590213032103297a17672a5a2957293906395a271925062a1326032a691759021303210a2973296a17672a5a295729395a26592a291926175907190213032103296a176a295906395a25062a1326032a29192617190213032103296a176a295906395a26592a1326032a29192617190213032103296a176a295906395a2a132603292617190213032103296a295a693a293a173906395a260329261 box5620_12_gram81_run8_eq (run_from_eq row5620Orientation.signs 8 90 0x713221303210329772a5a295729395a27192a29192617590213032103297a17672a5a29572937193906395a27192a1326032a691a29192617590213032103297a17672a5a2957293906395a271925062a1326032a691759021303210a2973296a17672a5a295729395a26592a291926175907190213032103296a176a295906395a25062a1326032a29192617190213032103296a176a295906395a26592a1326032a29192617190213032103296a176a295906395a2a132603292617190213032103296 box5620_12_gram81_run16_eq (run_from_eq row5620Orientation.signs 8 82 0x713221303210329772a5a295729395a27192a29192617590213032103297a17672a5a29572937193906395a27192a1326032a691a29192617590213032103297a17672a5a2957293906395a271925062a1326032a691759021303210a2973296a17672a5a295729395a26592a291926175907190213032103296a176a295906395a25062a1326032a29192617190213032103296a176a295906395a26592a1326032a29192617190213032103296a176a2959063 box5620_12_gram81_run24_eq (run_from_eq row5620Orientation.signs 8 74 0x713221303210329772a5a295729395a27192a29192617590213032103297a17672a5a29572937193906395a27192a1326032a691a29192617590213032103297a17672a5a2957293906395a271925062a1326032a691759021303210a2973296a17672a5a295729395a26592a291926175907190213032103296a176a295906395a25062a1326032a29192617190213032103296a176a295906395a26592a1326032a291 box5620_12_gram81_run32_eq (run_from_eq row5620Orientation.signs 8 66 0x713221303210329772a5a295729395a27192a29192617590213032103297a17672a5a29572937193906395a27192a1326032a691a29192617590213032103297a17672a5a2957293906395a271925062a1326032a691759021303210a2973296a17672a5a295729395a26592a291926175907190213032103296a176a295906395a25062a1326032a29192617190213032103296 box5620_12_gram81_run40_eq (run_from_eq row5620Orientation.signs 8 58 0x713221303210329772a5a295729395a27192a29192617590213032103297a17672a5a29572937193906395a27192a1326032a691a29192617590213032103297a17672a5a2957293906395a271925062a1326032a691759021303210a2973296a17672a5a295729395a26592a291926175907190213032103296a176a295906395a25062 box5620_12_gram81_run48_eq (run_from_eq row5620Orientation.signs 8 50 0x713221303210329772a5a295729395a27192a29192617590213032103297a17672a5a29572937193906395a27192a1326032a691a29192617590213032103297a17672a5a2957293906395a271925062a1326032a691759021303210a2973296a17672a5a295729395a26592a291926175907190 box5620_12_gram81_run56_eq (run_from_eq row5620Orientation.signs 8 42 0x713221303210329772a5a295729395a27192a29192617590213032103297a17672a5a29572937193906395a27192a1326032a691a29192617590213032103297a17672a5a2957293906395a271925062a1326032a691759021303210a2973296a17672a5 box5620_12_gram81_run64_eq (run_from_eq row5620Orientation.signs 8 34 0x713221303210329772a5a295729395a27192a29192617590213032103297a17672a5a29572937193906395a27192a1326032a691a29192617590213032103297a17672a5a2957293906395a271925062a1326032 box5620_12_gram81_run72_eq (run_from_eq row5620Orientation.signs 8 26 0x713221303210329772a5a295729395a27192a29192617590213032103297a17672a5a29572937193906395a27192a1326032a691a29192617590213032103297a17672a5 box5620_12_gram81_run80_eq (run_from_eq row5620Orientation.signs 8 18 0x713221303210329772a5a295729395a27192a29192617590213032103297a17672a5a29572937193906395a27192a1326032a691 box5620_12_gram81_run88_eq (run_from_eq row5620Orientation.signs 8 10 0x713221303210329772a5a295729395a27192a29192617590213032103297a17672a5a295 box5620_12_gram81_run96_eq (run_from_eq row5620Orientation.signs 8 2 0x713221303210329772a5a295729395a27192a291 box5620_12_gram81_run104_eq (box5620_12_gram81_run112_eq))))))))))))))

def box5620_12_gram81 : Tree 12 := .close 114 0x713221303210329772a5a295729395a27192a29192617590213032103297a17672a5a29572937193906395a27192a1326032a691a29192617590213032103297a17672a5a2957293906395a271925062a1326032a691759021303210a2973296a17672a5a295729395a26592a291926175907190213032103296a176a295906395a25062a1326032a29192617190213032103296a176a295906395a26592a1326032a29192617190213032103296a176a295906395a2a132603292617190213032103296a295a693a293a173906395a260329261903171902130a39732967693a2939063
private theorem box5620_12_gram81_checked : box5620_12_gram81.checkToFrom row5620Orientation.signs (fun _ => false) box5620_12_gram73_right = true :=
  Tree.checkToFrom_close_eq box5620_12_gram81_run (by decide +kernel)

def box5620_12_gram73 : Tree 12 := .split 2 0xa2959261 3 9 (-149302714259704) box5620_12_gram74 box5620_12_gram81
private theorem box5620_12_gram73_checked : box5620_12_gram73.checkToFrom row5620Orientation.signs (fun _ => false) box5620_12_gram72_left = true :=
  Tree.checkToFrom_split_eq box5620_12_gram73_run box5620_12_gram73_left_eq box5620_12_gram73_right_eq box5620_12_gram74_checked box5620_12_gram81_checked

private def box5620_12_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram72_right.bind (run row5620Orientation.signs 4 0x8031403181944391))).map Grid.toRows)
private def box5620_12_gram82_run0 : Option (Grid 12) := box5620_12_gram82_run0Rows.map Grid.ofRows
private theorem box5620_12_gram82_run0_eq : (box5620_12_gram72_right.bind (run row5620Orientation.signs 4 0x8031403181944391)) = box5620_12_gram82_run0 := by decide +kernel

private theorem box5620_12_gram82_run : box5620_12_gram72_right.bind (run row5620Orientation.signs 4 0x8031403181944391) = box5620_12_gram82_run0 :=
  box5620_12_gram82_run0_eq

private def box5620_12_gram82_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_12_gram82_run0 0 0 3 9 (-149302714259704) false).map Grid.toRows)
private def box5620_12_gram82_left : Option (Grid 12) := box5620_12_gram82_leftRows.map Grid.ofRows
private theorem box5620_12_gram82_left_eq : splitChild? row5620Orientation.signs box5620_12_gram82_run0 0 0 3 9 (-149302714259704) false = box5620_12_gram82_left := by decide +kernel

private def box5620_12_gram82_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_12_gram82_run0 0 0 3 9 (-149302714259704) true).map Grid.toRows)
private def box5620_12_gram82_right : Option (Grid 12) := box5620_12_gram82_rightRows.map Grid.ofRows
private theorem box5620_12_gram82_right_eq : splitChild? row5620Orientation.signs box5620_12_gram82_run0 0 0 3 9 (-149302714259704) true = box5620_12_gram82_right := by decide +kernel

private def box5620_12_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram82_left.bind (run row5620Orientation.signs 8 0x72a57593729353828562a2918291928198412190324081305320321053a983963296928681944283804395a280624391a2918291429140919841903121908130a295a173917371638043806250624391829140912190839681947693a1936093906398439031))).map Grid.toRows)
private def box5620_12_gram83_run0 : Option (Grid 12) := box5620_12_gram83_run0Rows.map Grid.ofRows
private theorem box5620_12_gram83_run0_eq : (box5620_12_gram82_left.bind (run row5620Orientation.signs 8 0x72a57593729353828562a2918291928198412190324081305320321053a983963296928681944283804395a280624391a2918291429140919841903121908130a295a173917371638043806250624391829140912190839681947693a1936093906398439031)) = box5620_12_gram83_run0 := by decide +kernel

private def box5620_12_gram83_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram83_run0.bind (run row5620Orientation.signs 8 0x72a57593729353828562a2918291928198412190324081305320321053a983963296928681944283804395a280624391a2918291429140919841903121908130a295a173917371638043806250624391829140912190))).map Grid.toRows)
private def box5620_12_gram83_run8 : Option (Grid 12) := box5620_12_gram83_run8Rows.map Grid.ofRows
private theorem box5620_12_gram83_run8_eq : (box5620_12_gram83_run0.bind (run row5620Orientation.signs 8 0x72a57593729353828562a2918291928198412190324081305320321053a983963296928681944283804395a280624391a2918291429140919841903121908130a295a173917371638043806250624391829140912190)) = box5620_12_gram83_run8 := by decide +kernel

private def box5620_12_gram83_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram83_run8.bind (run row5620Orientation.signs 8 0x72a57593729353828562a2918291928198412190324081305320321053a983963296928681944283804395a280624391a2918291429140919841903121908130a295a1739173))).map Grid.toRows)
private def box5620_12_gram83_run16 : Option (Grid 12) := box5620_12_gram83_run16Rows.map Grid.ofRows
private theorem box5620_12_gram83_run16_eq : (box5620_12_gram83_run8.bind (run row5620Orientation.signs 8 0x72a57593729353828562a2918291928198412190324081305320321053a983963296928681944283804395a280624391a2918291429140919841903121908130a295a1739173)) = box5620_12_gram83_run16 := by decide +kernel

private def box5620_12_gram83_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram83_run16.bind (run row5620Orientation.signs 8 0x72a57593729353828562a2918291928198412190324081305320321053a983963296928681944283804395a280624391a29182914291))).map Grid.toRows)
private def box5620_12_gram83_run24 : Option (Grid 12) := box5620_12_gram83_run24Rows.map Grid.ofRows
private theorem box5620_12_gram83_run24_eq : (box5620_12_gram83_run16.bind (run row5620Orientation.signs 8 0x72a57593729353828562a2918291928198412190324081305320321053a983963296928681944283804395a280624391a29182914291)) = box5620_12_gram83_run24 := by decide +kernel

private def box5620_12_gram83_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram83_run24.bind (run row5620Orientation.signs 8 0x72a57593729353828562a2918291928198412190324081305320321053a98396329692868194))).map Grid.toRows)
private def box5620_12_gram83_run32 : Option (Grid 12) := box5620_12_gram83_run32Rows.map Grid.ofRows
private theorem box5620_12_gram83_run32_eq : (box5620_12_gram83_run24.bind (run row5620Orientation.signs 8 0x72a57593729353828562a2918291928198412190324081305320321053a98396329692868194)) = box5620_12_gram83_run32 := by decide +kernel

private def box5620_12_gram83_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram83_run32.bind (run row5620Orientation.signs 8 0x72a57593729353828562a29182919281984121903240))).map Grid.toRows)
private def box5620_12_gram83_run40 : Option (Grid 12) := box5620_12_gram83_run40Rows.map Grid.ofRows
private theorem box5620_12_gram83_run40_eq : (box5620_12_gram83_run32.bind (run row5620Orientation.signs 8 0x72a57593729353828562a29182919281984121903240)) = box5620_12_gram83_run40 := by decide +kernel

private def box5620_12_gram83_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram83_run40.bind (run row5620Orientation.signs 3 0x72a575937293))).map Grid.toRows)
private def box5620_12_gram83_run48 : Option (Grid 12) := box5620_12_gram83_run48Rows.map Grid.ofRows
private theorem box5620_12_gram83_run48_eq : (box5620_12_gram83_run40.bind (run row5620Orientation.signs 3 0x72a575937293)) = box5620_12_gram83_run48 := by decide +kernel

private theorem box5620_12_gram83_run : box5620_12_gram82_left.bind (run row5620Orientation.signs 51 0x72a57593729353828562a2918291928198412190324081305320321053a983963296928681944283804395a280624391a2918291429140919841903121908130a295a173917371638043806250624391829140912190839681947693a1936093906398439031) = box5620_12_gram83_run48 :=
  run_from_eq row5620Orientation.signs 8 43 0x72a57593729353828562a2918291928198412190324081305320321053a983963296928681944283804395a280624391a2918291429140919841903121908130a295a173917371638043806250624391829140912190839681947693a1936093906398439031 box5620_12_gram83_run0_eq (run_from_eq row5620Orientation.signs 8 35 0x72a57593729353828562a2918291928198412190324081305320321053a983963296928681944283804395a280624391a2918291429140919841903121908130a295a173917371638043806250624391829140912190 box5620_12_gram83_run8_eq (run_from_eq row5620Orientation.signs 8 27 0x72a57593729353828562a2918291928198412190324081305320321053a983963296928681944283804395a280624391a2918291429140919841903121908130a295a1739173 box5620_12_gram83_run16_eq (run_from_eq row5620Orientation.signs 8 19 0x72a57593729353828562a2918291928198412190324081305320321053a983963296928681944283804395a280624391a29182914291 box5620_12_gram83_run24_eq (run_from_eq row5620Orientation.signs 8 11 0x72a57593729353828562a2918291928198412190324081305320321053a98396329692868194 box5620_12_gram83_run32_eq (run_from_eq row5620Orientation.signs 8 3 0x72a57593729353828562a29182919281984121903240 box5620_12_gram83_run40_eq (box5620_12_gram83_run48_eq))))))

def box5620_12_gram83 : Tree 12 := .close 51 0x72a57593729353828562a2918291928198412190324081305320321053a983963296928681944283804395a280624391a2918291429140919841903121908130a295a173917371638043806250624391829140912190839681947693a1936093906398439031
private theorem box5620_12_gram83_checked : box5620_12_gram83.checkToFrom row5620Orientation.signs (fun _ => false) box5620_12_gram82_left = true :=
  Tree.checkToFrom_close_eq box5620_12_gram83_run (by decide +kernel)

private def box5620_12_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram82_right.bind (run row5620Orientation.signs 8 0x8162506260323210213032108293213032102130321071634290213032967693a1939063))).map Grid.toRows)
private def box5620_12_gram84_run0 : Option (Grid 12) := box5620_12_gram84_run0Rows.map Grid.ofRows
private theorem box5620_12_gram84_run0_eq : (box5620_12_gram82_right.bind (run row5620Orientation.signs 8 0x8162506260323210213032108293213032102130321071634290213032967693a1939063)) = box5620_12_gram84_run0 := by decide +kernel

private def box5620_12_gram84_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram84_run0.bind (run row5620Orientation.signs 8 0x8162506260323210213032108293213032102130))).map Grid.toRows)
private def box5620_12_gram84_run8 : Option (Grid 12) := box5620_12_gram84_run8Rows.map Grid.ofRows
private theorem box5620_12_gram84_run8_eq : (box5620_12_gram84_run0.bind (run row5620Orientation.signs 8 0x8162506260323210213032108293213032102130)) = box5620_12_gram84_run8 := by decide +kernel

private def box5620_12_gram84_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram84_run8.bind (run row5620Orientation.signs 2 0x81625062))).map Grid.toRows)
private def box5620_12_gram84_run16 : Option (Grid 12) := box5620_12_gram84_run16Rows.map Grid.ofRows
private theorem box5620_12_gram84_run16_eq : (box5620_12_gram84_run8.bind (run row5620Orientation.signs 2 0x81625062)) = box5620_12_gram84_run16 := by decide +kernel

private theorem box5620_12_gram84_run : box5620_12_gram82_right.bind (run row5620Orientation.signs 18 0x8162506260323210213032108293213032102130321071634290213032967693a1939063) = box5620_12_gram84_run16 :=
  run_from_eq row5620Orientation.signs 8 10 0x8162506260323210213032108293213032102130321071634290213032967693a1939063 box5620_12_gram84_run0_eq (run_from_eq row5620Orientation.signs 8 2 0x8162506260323210213032108293213032102130 box5620_12_gram84_run8_eq (box5620_12_gram84_run16_eq))

private def box5620_12_gram84_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_12_gram84_run16 0 0 7 9 (-128964504984311) false).map Grid.toRows)
private def box5620_12_gram84_left : Option (Grid 12) := box5620_12_gram84_leftRows.map Grid.ofRows
private theorem box5620_12_gram84_left_eq : splitChild? row5620Orientation.signs box5620_12_gram84_run16 0 0 7 9 (-128964504984311) false = box5620_12_gram84_left := by decide +kernel

private def box5620_12_gram84_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_12_gram84_run16 0 0 7 9 (-128964504984311) true).map Grid.toRows)
private def box5620_12_gram84_right : Option (Grid 12) := box5620_12_gram84_rightRows.map Grid.ofRows
private theorem box5620_12_gram84_right_eq : splitChild? row5620Orientation.signs box5620_12_gram84_run16 0 0 7 9 (-128964504984311) true = box5620_12_gram84_right := by decide +kernel

private def box5620_12_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram84_left.bind (run row5620Orientation.signs 4 0xa163a697a3977693))).map Grid.toRows)
private def box5620_12_gram85_run0 : Option (Grid 12) := box5620_12_gram85_run0Rows.map Grid.ofRows
private theorem box5620_12_gram85_run0_eq : (box5620_12_gram84_left.bind (run row5620Orientation.signs 4 0xa163a697a3977693)) = box5620_12_gram85_run0 := by decide +kernel

private theorem box5620_12_gram85_run : box5620_12_gram84_left.bind (run row5620Orientation.signs 4 0xa163a697a3977693) = box5620_12_gram85_run0 :=
  box5620_12_gram85_run0_eq

private def box5620_12_gram85_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_12_gram85_run0 0 0 1 9 (57322585633585) false).map Grid.toRows)
private def box5620_12_gram85_left : Option (Grid 12) := box5620_12_gram85_leftRows.map Grid.ofRows
private theorem box5620_12_gram85_left_eq : splitChild? row5620Orientation.signs box5620_12_gram85_run0 0 0 1 9 (57322585633585) false = box5620_12_gram85_left := by decide +kernel

private def box5620_12_gram85_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_12_gram85_run0 0 0 1 9 (57322585633585) true).map Grid.toRows)
private def box5620_12_gram85_right : Option (Grid 12) := box5620_12_gram85_rightRows.map Grid.ofRows
private theorem box5620_12_gram85_right_eq : splitChild? row5620Orientation.signs box5620_12_gram85_run0 0 0 1 9 (57322585633585) true = box5620_12_gram85_right := by decide +kernel

private def box5620_12_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram85_left.bind (run row5620Orientation.signs 8 0x95a2a291a29595a2a132a291a29595a2a132a291a29595a2a132a29595a2a291a29595a28062a132a2954391a2918291))).map Grid.toRows)
private def box5620_12_gram86_run0 : Option (Grid 12) := box5620_12_gram86_run0Rows.map Grid.ofRows
private theorem box5620_12_gram86_run0_eq : (box5620_12_gram85_left.bind (run row5620Orientation.signs 8 0x95a2a291a29595a2a132a291a29595a2a132a291a29595a2a132a29595a2a291a29595a28062a132a2954391a2918291)) = box5620_12_gram86_run0 := by decide +kernel

private def box5620_12_gram86_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram86_run0.bind (run row5620Orientation.signs 8 0x95a2a291a29595a2a132a291a29595a2a132a291a29595a2a132a29595a2a291))).map Grid.toRows)
private def box5620_12_gram86_run8 : Option (Grid 12) := box5620_12_gram86_run8Rows.map Grid.ofRows
private theorem box5620_12_gram86_run8_eq : (box5620_12_gram86_run0.bind (run row5620Orientation.signs 8 0x95a2a291a29595a2a132a291a29595a2a132a291a29595a2a132a29595a2a291)) = box5620_12_gram86_run8 := by decide +kernel

private def box5620_12_gram86_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram86_run8.bind (run row5620Orientation.signs 8 0x95a2a291a29595a2a132a291a29595a2))).map Grid.toRows)
private def box5620_12_gram86_run16 : Option (Grid 12) := box5620_12_gram86_run16Rows.map Grid.ofRows
private theorem box5620_12_gram86_run16_eq : (box5620_12_gram86_run8.bind (run row5620Orientation.signs 8 0x95a2a291a29595a2a132a291a29595a2)) = box5620_12_gram86_run16 := by decide +kernel

private theorem box5620_12_gram86_run : box5620_12_gram85_left.bind (run row5620Orientation.signs 24 0x95a2a291a29595a2a132a291a29595a2a132a291a29595a2a132a29595a2a291a29595a28062a132a2954391a2918291) = box5620_12_gram86_run16 :=
  run_from_eq row5620Orientation.signs 8 16 0x95a2a291a29595a2a132a291a29595a2a132a291a29595a2a132a29595a2a291a29595a28062a132a2954391a2918291 box5620_12_gram86_run0_eq (run_from_eq row5620Orientation.signs 8 8 0x95a2a291a29595a2a132a291a29595a2a132a291a29595a2a132a29595a2a291 box5620_12_gram86_run8_eq (box5620_12_gram86_run16_eq))

private def box5620_12_gram86_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_12_gram86_run16 0 0 3 9 (-139421408314881) false).map Grid.toRows)
private def box5620_12_gram86_left : Option (Grid 12) := box5620_12_gram86_leftRows.map Grid.ofRows
private theorem box5620_12_gram86_left_eq : splitChild? row5620Orientation.signs box5620_12_gram86_run16 0 0 3 9 (-139421408314881) false = box5620_12_gram86_left := by decide +kernel

private def box5620_12_gram86_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_12_gram86_run16 0 0 3 9 (-139421408314881) true).map Grid.toRows)
private def box5620_12_gram86_right : Option (Grid 12) := box5620_12_gram86_rightRows.map Grid.ofRows
private theorem box5620_12_gram86_right_eq : splitChild? row5620Orientation.signs box5620_12_gram86_run16 0 0 3 9 (-139421408314881) true = box5620_12_gram86_right := by decide +kernel

private def box5620_12_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram86_left.bind (run row5620Orientation.signs 8 0x92a5a2919241952151a02130321032979286a17672a5a295a69342837163a063824395a2a29142919841759042902190813051a9a697a3978396a1768194a69376937293a193906398438043439140919031))).map Grid.toRows)
private def box5620_12_gram87_run0 : Option (Grid 12) := box5620_12_gram87_run0Rows.map Grid.ofRows
private theorem box5620_12_gram87_run0_eq : (box5620_12_gram86_left.bind (run row5620Orientation.signs 8 0x92a5a2919241952151a02130321032979286a17672a5a295a69342837163a063824395a2a29142919841759042902190813051a9a697a3978396a1768194a69376937293a193906398438043439140919031)) = box5620_12_gram87_run0 := by decide +kernel

private def box5620_12_gram87_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram87_run0.bind (run row5620Orientation.signs 8 0x92a5a2919241952151a02130321032979286a17672a5a295a69342837163a063824395a2a29142919841759042902190813051a9a697a3978396a1768194a6937693))).map Grid.toRows)
private def box5620_12_gram87_run8 : Option (Grid 12) := box5620_12_gram87_run8Rows.map Grid.ofRows
private theorem box5620_12_gram87_run8_eq : (box5620_12_gram87_run0.bind (run row5620Orientation.signs 8 0x92a5a2919241952151a02130321032979286a17672a5a295a69342837163a063824395a2a29142919841759042902190813051a9a697a3978396a1768194a6937693)) = box5620_12_gram87_run8 := by decide +kernel

private def box5620_12_gram87_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram87_run8.bind (run row5620Orientation.signs 8 0x92a5a2919241952151a02130321032979286a17672a5a295a69342837163a063824395a2a291429198417590429021908130))).map Grid.toRows)
private def box5620_12_gram87_run16 : Option (Grid 12) := box5620_12_gram87_run16Rows.map Grid.ofRows
private theorem box5620_12_gram87_run16_eq : (box5620_12_gram87_run8.bind (run row5620Orientation.signs 8 0x92a5a2919241952151a02130321032979286a17672a5a295a69342837163a063824395a2a291429198417590429021908130)) = box5620_12_gram87_run16 := by decide +kernel

private def box5620_12_gram87_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram87_run16.bind (run row5620Orientation.signs 8 0x92a5a2919241952151a02130321032979286a17672a5a295a69342837163a0638243))).map Grid.toRows)
private def box5620_12_gram87_run24 : Option (Grid 12) := box5620_12_gram87_run24Rows.map Grid.ofRows
private theorem box5620_12_gram87_run24_eq : (box5620_12_gram87_run16.bind (run row5620Orientation.signs 8 0x92a5a2919241952151a02130321032979286a17672a5a295a69342837163a0638243)) = box5620_12_gram87_run24 := by decide +kernel

private def box5620_12_gram87_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram87_run24.bind (run row5620Orientation.signs 8 0x92a5a2919241952151a02130321032979286))).map Grid.toRows)
private def box5620_12_gram87_run32 : Option (Grid 12) := box5620_12_gram87_run32Rows.map Grid.ofRows
private theorem box5620_12_gram87_run32_eq : (box5620_12_gram87_run24.bind (run row5620Orientation.signs 8 0x92a5a2919241952151a02130321032979286)) = box5620_12_gram87_run32 := by decide +kernel

private def box5620_12_gram87_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram87_run32.bind (run row5620Orientation.signs 1 0x92a5))).map Grid.toRows)
private def box5620_12_gram87_run40 : Option (Grid 12) := box5620_12_gram87_run40Rows.map Grid.ofRows
private theorem box5620_12_gram87_run40_eq : (box5620_12_gram87_run32.bind (run row5620Orientation.signs 1 0x92a5)) = box5620_12_gram87_run40 := by decide +kernel

private theorem box5620_12_gram87_run : box5620_12_gram86_left.bind (run row5620Orientation.signs 41 0x92a5a2919241952151a02130321032979286a17672a5a295a69342837163a063824395a2a29142919841759042902190813051a9a697a3978396a1768194a69376937293a193906398438043439140919031) = box5620_12_gram87_run40 :=
  run_from_eq row5620Orientation.signs 8 33 0x92a5a2919241952151a02130321032979286a17672a5a295a69342837163a063824395a2a29142919841759042902190813051a9a697a3978396a1768194a69376937293a193906398438043439140919031 box5620_12_gram87_run0_eq (run_from_eq row5620Orientation.signs 8 25 0x92a5a2919241952151a02130321032979286a17672a5a295a69342837163a063824395a2a29142919841759042902190813051a9a697a3978396a1768194a6937693 box5620_12_gram87_run8_eq (run_from_eq row5620Orientation.signs 8 17 0x92a5a2919241952151a02130321032979286a17672a5a295a69342837163a063824395a2a291429198417590429021908130 box5620_12_gram87_run16_eq (run_from_eq row5620Orientation.signs 8 9 0x92a5a2919241952151a02130321032979286a17672a5a295a69342837163a0638243 box5620_12_gram87_run24_eq (run_from_eq row5620Orientation.signs 8 1 0x92a5a2919241952151a02130321032979286 box5620_12_gram87_run32_eq (box5620_12_gram87_run40_eq)))))

def box5620_12_gram87 : Tree 12 := .close 41 0x92a5a2919241952151a02130321032979286a17672a5a295a69342837163a063824395a2a29142919841759042902190813051a9a697a3978396a1768194a69376937293a193906398438043439140919031
private theorem box5620_12_gram87_checked : box5620_12_gram87.checkToFrom row5620Orientation.signs (fun _ => false) box5620_12_gram86_left = true :=
  Tree.checkToFrom_close_eq box5620_12_gram87_run (by decide +kernel)

private def box5620_12_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram86_right.bind (run row5620Orientation.signs 8 0x83424291924143212130321092a73297839672a5a2958294a29372934283824395a29832a29142919261759042902130a39783963296a176a69376936193906398329031))).map Grid.toRows)
private def box5620_12_gram88_run0 : Option (Grid 12) := box5620_12_gram88_run0Rows.map Grid.ofRows
private theorem box5620_12_gram88_run0_eq : (box5620_12_gram86_right.bind (run row5620Orientation.signs 8 0x83424291924143212130321092a73297839672a5a2958294a29372934283824395a29832a29142919261759042902130a39783963296a176a69376936193906398329031)) = box5620_12_gram88_run0 := by decide +kernel

private def box5620_12_gram88_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram88_run0.bind (run row5620Orientation.signs 8 0x83424291924143212130321092a73297839672a5a2958294a29372934283824395a29832a29142919261759042902130a3978396))).map Grid.toRows)
private def box5620_12_gram88_run8 : Option (Grid 12) := box5620_12_gram88_run8Rows.map Grid.ofRows
private theorem box5620_12_gram88_run8_eq : (box5620_12_gram88_run0.bind (run row5620Orientation.signs 8 0x83424291924143212130321092a73297839672a5a2958294a29372934283824395a29832a29142919261759042902130a3978396)) = box5620_12_gram88_run8 := by decide +kernel

private def box5620_12_gram88_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram88_run8.bind (run row5620Orientation.signs 8 0x83424291924143212130321092a73297839672a5a2958294a29372934283824395a29832))).map Grid.toRows)
private def box5620_12_gram88_run16 : Option (Grid 12) := box5620_12_gram88_run16Rows.map Grid.ofRows
private theorem box5620_12_gram88_run16_eq : (box5620_12_gram88_run8.bind (run row5620Orientation.signs 8 0x83424291924143212130321092a73297839672a5a2958294a29372934283824395a29832)) = box5620_12_gram88_run16 := by decide +kernel

private def box5620_12_gram88_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram88_run16.bind (run row5620Orientation.signs 8 0x83424291924143212130321092a73297839672a5))).map Grid.toRows)
private def box5620_12_gram88_run24 : Option (Grid 12) := box5620_12_gram88_run24Rows.map Grid.ofRows
private theorem box5620_12_gram88_run24_eq : (box5620_12_gram88_run16.bind (run row5620Orientation.signs 8 0x83424291924143212130321092a73297839672a5)) = box5620_12_gram88_run24 := by decide +kernel

private def box5620_12_gram88_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram88_run24.bind (run row5620Orientation.signs 2 0x83424291))).map Grid.toRows)
private def box5620_12_gram88_run32 : Option (Grid 12) := box5620_12_gram88_run32Rows.map Grid.ofRows
private theorem box5620_12_gram88_run32_eq : (box5620_12_gram88_run24.bind (run row5620Orientation.signs 2 0x83424291)) = box5620_12_gram88_run32 := by decide +kernel

private theorem box5620_12_gram88_run : box5620_12_gram86_right.bind (run row5620Orientation.signs 34 0x83424291924143212130321092a73297839672a5a2958294a29372934283824395a29832a29142919261759042902130a39783963296a176a69376936193906398329031) = box5620_12_gram88_run32 :=
  run_from_eq row5620Orientation.signs 8 26 0x83424291924143212130321092a73297839672a5a2958294a29372934283824395a29832a29142919261759042902130a39783963296a176a69376936193906398329031 box5620_12_gram88_run0_eq (run_from_eq row5620Orientation.signs 8 18 0x83424291924143212130321092a73297839672a5a2958294a29372934283824395a29832a29142919261759042902130a3978396 box5620_12_gram88_run8_eq (run_from_eq row5620Orientation.signs 8 10 0x83424291924143212130321092a73297839672a5a2958294a29372934283824395a29832 box5620_12_gram88_run16_eq (run_from_eq row5620Orientation.signs 8 2 0x83424291924143212130321092a73297839672a5 box5620_12_gram88_run24_eq (box5620_12_gram88_run32_eq))))

def box5620_12_gram88 : Tree 12 := .close 34 0x83424291924143212130321092a73297839672a5a2958294a29372934283824395a29832a29142919261759042902130a39783963296a176a69376936193906398329031
private theorem box5620_12_gram88_checked : box5620_12_gram88.checkToFrom row5620Orientation.signs (fun _ => false) box5620_12_gram86_right = true :=
  Tree.checkToFrom_close_eq box5620_12_gram88_run (by decide +kernel)

def box5620_12_gram86 : Tree 12 := .split 24 0x95a2a291a29595a2a132a291a29595a2a132a291a29595a2a132a29595a2a291a29595a28062a132a2954391a2918291 3 9 (-139421408314881) box5620_12_gram87 box5620_12_gram88
private theorem box5620_12_gram86_checked : box5620_12_gram86.checkToFrom row5620Orientation.signs (fun _ => false) box5620_12_gram85_left = true :=
  Tree.checkToFrom_split_eq box5620_12_gram86_run box5620_12_gram86_left_eq box5620_12_gram86_right_eq box5620_12_gram87_checked box5620_12_gram88_checked

private def box5620_12_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram85_right.bind (run row5620Orientation.signs 8 0x928198419821813021303210839632969286819421944283806298328291429198418031423081308396329692868194804380629832439182918091409198419031))).map Grid.toRows)
private def box5620_12_gram89_run0 : Option (Grid 12) := box5620_12_gram89_run0Rows.map Grid.ofRows
private theorem box5620_12_gram89_run0_eq : (box5620_12_gram85_right.bind (run row5620Orientation.signs 8 0x928198419821813021303210839632969286819421944283806298328291429198418031423081308396329692868194804380629832439182918091409198419031)) = box5620_12_gram89_run0 := by decide +kernel

private def box5620_12_gram89_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram89_run0.bind (run row5620Orientation.signs 8 0x9281984198218130213032108396329692868194219442838062983282914291984180314230813083963296928681948043))).map Grid.toRows)
private def box5620_12_gram89_run8 : Option (Grid 12) := box5620_12_gram89_run8Rows.map Grid.ofRows
private theorem box5620_12_gram89_run8_eq : (box5620_12_gram89_run0.bind (run row5620Orientation.signs 8 0x9281984198218130213032108396329692868194219442838062983282914291984180314230813083963296928681948043)) = box5620_12_gram89_run8 := by decide +kernel

private def box5620_12_gram89_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram89_run8.bind (run row5620Orientation.signs 8 0x92819841982181302130321083963296928681942194428380629832829142919841))).map Grid.toRows)
private def box5620_12_gram89_run16 : Option (Grid 12) := box5620_12_gram89_run16Rows.map Grid.ofRows
private theorem box5620_12_gram89_run16_eq : (box5620_12_gram89_run8.bind (run row5620Orientation.signs 8 0x92819841982181302130321083963296928681942194428380629832829142919841)) = box5620_12_gram89_run16 := by decide +kernel

private def box5620_12_gram89_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram89_run16.bind (run row5620Orientation.signs 8 0x928198419821813021303210839632969286))).map Grid.toRows)
private def box5620_12_gram89_run24 : Option (Grid 12) := box5620_12_gram89_run24Rows.map Grid.ofRows
private theorem box5620_12_gram89_run24_eq : (box5620_12_gram89_run16.bind (run row5620Orientation.signs 8 0x928198419821813021303210839632969286)) = box5620_12_gram89_run24 := by decide +kernel

private def box5620_12_gram89_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram89_run24.bind (run row5620Orientation.signs 1 0x9281))).map Grid.toRows)
private def box5620_12_gram89_run32 : Option (Grid 12) := box5620_12_gram89_run32Rows.map Grid.ofRows
private theorem box5620_12_gram89_run32_eq : (box5620_12_gram89_run24.bind (run row5620Orientation.signs 1 0x9281)) = box5620_12_gram89_run32 := by decide +kernel

private theorem box5620_12_gram89_run : box5620_12_gram85_right.bind (run row5620Orientation.signs 33 0x928198419821813021303210839632969286819421944283806298328291429198418031423081308396329692868194804380629832439182918091409198419031) = box5620_12_gram89_run32 :=
  run_from_eq row5620Orientation.signs 8 25 0x928198419821813021303210839632969286819421944283806298328291429198418031423081308396329692868194804380629832439182918091409198419031 box5620_12_gram89_run0_eq (run_from_eq row5620Orientation.signs 8 17 0x9281984198218130213032108396329692868194219442838062983282914291984180314230813083963296928681948043 box5620_12_gram89_run8_eq (run_from_eq row5620Orientation.signs 8 9 0x92819841982181302130321083963296928681942194428380629832829142919841 box5620_12_gram89_run16_eq (run_from_eq row5620Orientation.signs 8 1 0x928198419821813021303210839632969286 box5620_12_gram89_run24_eq (box5620_12_gram89_run32_eq))))

def box5620_12_gram89 : Tree 12 := .close 33 0x928198419821813021303210839632969286819421944283806298328291429198418031423081308396329692868194804380629832439182918091409198419031
private theorem box5620_12_gram89_checked : box5620_12_gram89.checkToFrom row5620Orientation.signs (fun _ => false) box5620_12_gram85_right = true :=
  Tree.checkToFrom_close_eq box5620_12_gram89_run (by decide +kernel)

def box5620_12_gram85 : Tree 12 := .split 4 0xa163a697a3977693 1 9 (57322585633585) box5620_12_gram86 box5620_12_gram89
private theorem box5620_12_gram85_checked : box5620_12_gram85.checkToFrom row5620Orientation.signs (fun _ => false) box5620_12_gram84_left = true :=
  Tree.checkToFrom_split_eq box5620_12_gram85_run box5620_12_gram85_left_eq box5620_12_gram85_right_eq box5620_12_gram86_checked box5620_12_gram89_checked

private def box5620_12_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram84_right.bind (run row5620Orientation.signs 4 0xa1737163a3977693))).map Grid.toRows)
private def box5620_12_gram90_run0 : Option (Grid 12) := box5620_12_gram90_run0Rows.map Grid.ofRows
private theorem box5620_12_gram90_run0_eq : (box5620_12_gram84_right.bind (run row5620Orientation.signs 4 0xa1737163a3977693)) = box5620_12_gram90_run0 := by decide +kernel

private theorem box5620_12_gram90_run : box5620_12_gram84_right.bind (run row5620Orientation.signs 4 0xa1737163a3977693) = box5620_12_gram90_run0 :=
  box5620_12_gram90_run0_eq

private def box5620_12_gram90_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_12_gram90_run0 0 0 1 9 (57322585633585) false).map Grid.toRows)
private def box5620_12_gram90_left : Option (Grid 12) := box5620_12_gram90_leftRows.map Grid.ofRows
private theorem box5620_12_gram90_left_eq : splitChild? row5620Orientation.signs box5620_12_gram90_run0 0 0 1 9 (57322585633585) false = box5620_12_gram90_left := by decide +kernel

private def box5620_12_gram90_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_12_gram90_run0 0 0 1 9 (57322585633585) true).map Grid.toRows)
private def box5620_12_gram90_right : Option (Grid 12) := box5620_12_gram90_rightRows.map Grid.ofRows
private theorem box5620_12_gram90_right_eq : splitChild? row5620Orientation.signs box5620_12_gram90_run0 0 0 1 9 (57322585633585) true = box5620_12_gram90_right := by decide +kernel

private def box5620_12_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram90_left.bind (run row5620Orientation.signs 8 0x95a2a291a29595a2a132a291a29595a2a132a291a29595a2a132a29595a2a291a29595a28062a132a2918291a29581949832))).map Grid.toRows)
private def box5620_12_gram91_run0 : Option (Grid 12) := box5620_12_gram91_run0Rows.map Grid.ofRows
private theorem box5620_12_gram91_run0_eq : (box5620_12_gram90_left.bind (run row5620Orientation.signs 8 0x95a2a291a29595a2a132a291a29595a2a132a291a29595a2a132a29595a2a291a29595a28062a132a2918291a29581949832)) = box5620_12_gram91_run0 := by decide +kernel

private def box5620_12_gram91_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram91_run0.bind (run row5620Orientation.signs 8 0x95a2a291a29595a2a132a291a29595a2a132a291a29595a2a132a29595a2a291a295))).map Grid.toRows)
private def box5620_12_gram91_run8 : Option (Grid 12) := box5620_12_gram91_run8Rows.map Grid.ofRows
private theorem box5620_12_gram91_run8_eq : (box5620_12_gram91_run0.bind (run row5620Orientation.signs 8 0x95a2a291a29595a2a132a291a29595a2a132a291a29595a2a132a29595a2a291a295)) = box5620_12_gram91_run8 := by decide +kernel

private def box5620_12_gram91_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram91_run8.bind (run row5620Orientation.signs 8 0x95a2a291a29595a2a132a291a29595a2a132))).map Grid.toRows)
private def box5620_12_gram91_run16 : Option (Grid 12) := box5620_12_gram91_run16Rows.map Grid.ofRows
private theorem box5620_12_gram91_run16_eq : (box5620_12_gram91_run8.bind (run row5620Orientation.signs 8 0x95a2a291a29595a2a132a291a29595a2a132)) = box5620_12_gram91_run16 := by decide +kernel

private def box5620_12_gram91_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram91_run16.bind (run row5620Orientation.signs 1 0x95a2))).map Grid.toRows)
private def box5620_12_gram91_run24 : Option (Grid 12) := box5620_12_gram91_run24Rows.map Grid.ofRows
private theorem box5620_12_gram91_run24_eq : (box5620_12_gram91_run16.bind (run row5620Orientation.signs 1 0x95a2)) = box5620_12_gram91_run24 := by decide +kernel

private theorem box5620_12_gram91_run : box5620_12_gram90_left.bind (run row5620Orientation.signs 25 0x95a2a291a29595a2a132a291a29595a2a132a291a29595a2a132a29595a2a291a29595a28062a132a2918291a29581949832) = box5620_12_gram91_run24 :=
  run_from_eq row5620Orientation.signs 8 17 0x95a2a291a29595a2a132a291a29595a2a132a291a29595a2a132a29595a2a291a29595a28062a132a2918291a29581949832 box5620_12_gram91_run0_eq (run_from_eq row5620Orientation.signs 8 9 0x95a2a291a29595a2a132a291a29595a2a132a291a29595a2a132a29595a2a291a295 box5620_12_gram91_run8_eq (run_from_eq row5620Orientation.signs 8 1 0x95a2a291a29595a2a132a291a29595a2a132 box5620_12_gram91_run16_eq (box5620_12_gram91_run24_eq)))

private def box5620_12_gram91_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_12_gram91_run24 0 0 3 9 (-139421408314881) false).map Grid.toRows)
private def box5620_12_gram91_left : Option (Grid 12) := box5620_12_gram91_leftRows.map Grid.ofRows
private theorem box5620_12_gram91_left_eq : splitChild? row5620Orientation.signs box5620_12_gram91_run24 0 0 3 9 (-139421408314881) false = box5620_12_gram91_left := by decide +kernel

private def box5620_12_gram91_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_12_gram91_run24 0 0 3 9 (-139421408314881) true).map Grid.toRows)
private def box5620_12_gram91_right : Option (Grid 12) := box5620_12_gram91_rightRows.map Grid.ofRows
private theorem box5620_12_gram91_right_eq : splitChild? row5620Orientation.signs box5620_12_gram91_run24 0 0 3 9 (-139421408314881) true = box5620_12_gram91_right := by decide +kernel

private def box5620_12_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram91_left.bind (run row5620Orientation.signs 8 0x82638243438283424291924143212130321032978396928672a5a29582944283824395a2a2914291984175904290219081308396a1768194a69376937293a193906398438043439140919031))).map Grid.toRows)
private def box5620_12_gram92_run0 : Option (Grid 12) := box5620_12_gram92_run0Rows.map Grid.ofRows
private theorem box5620_12_gram92_run0_eq : (box5620_12_gram91_left.bind (run row5620Orientation.signs 8 0x82638243438283424291924143212130321032978396928672a5a29582944283824395a2a2914291984175904290219081308396a1768194a69376937293a193906398438043439140919031)) = box5620_12_gram92_run0 := by decide +kernel

private def box5620_12_gram92_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram92_run0.bind (run row5620Orientation.signs 8 0x82638243438283424291924143212130321032978396928672a5a29582944283824395a2a2914291984175904290219081308396a1768194a6937693))).map Grid.toRows)
private def box5620_12_gram92_run8 : Option (Grid 12) := box5620_12_gram92_run8Rows.map Grid.ofRows
private theorem box5620_12_gram92_run8_eq : (box5620_12_gram92_run0.bind (run row5620Orientation.signs 8 0x82638243438283424291924143212130321032978396928672a5a29582944283824395a2a2914291984175904290219081308396a1768194a6937693)) = box5620_12_gram92_run8 := by decide +kernel

private def box5620_12_gram92_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram92_run8.bind (run row5620Orientation.signs 8 0x82638243438283424291924143212130321032978396928672a5a29582944283824395a2a291429198417590))).map Grid.toRows)
private def box5620_12_gram92_run16 : Option (Grid 12) := box5620_12_gram92_run16Rows.map Grid.ofRows
private theorem box5620_12_gram92_run16_eq : (box5620_12_gram92_run8.bind (run row5620Orientation.signs 8 0x82638243438283424291924143212130321032978396928672a5a29582944283824395a2a291429198417590)) = box5620_12_gram92_run16 := by decide +kernel

private def box5620_12_gram92_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram92_run16.bind (run row5620Orientation.signs 8 0x82638243438283424291924143212130321032978396928672a5a295))).map Grid.toRows)
private def box5620_12_gram92_run24 : Option (Grid 12) := box5620_12_gram92_run24Rows.map Grid.ofRows
private theorem box5620_12_gram92_run24_eq : (box5620_12_gram92_run16.bind (run row5620Orientation.signs 8 0x82638243438283424291924143212130321032978396928672a5a295)) = box5620_12_gram92_run24 := by decide +kernel

private def box5620_12_gram92_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram92_run24.bind (run row5620Orientation.signs 6 0x826382434382834242919241))).map Grid.toRows)
private def box5620_12_gram92_run32 : Option (Grid 12) := box5620_12_gram92_run32Rows.map Grid.ofRows
private theorem box5620_12_gram92_run32_eq : (box5620_12_gram92_run24.bind (run row5620Orientation.signs 6 0x826382434382834242919241)) = box5620_12_gram92_run32 := by decide +kernel

private theorem box5620_12_gram92_run : box5620_12_gram91_left.bind (run row5620Orientation.signs 38 0x82638243438283424291924143212130321032978396928672a5a29582944283824395a2a2914291984175904290219081308396a1768194a69376937293a193906398438043439140919031) = box5620_12_gram92_run32 :=
  run_from_eq row5620Orientation.signs 8 30 0x82638243438283424291924143212130321032978396928672a5a29582944283824395a2a2914291984175904290219081308396a1768194a69376937293a193906398438043439140919031 box5620_12_gram92_run0_eq (run_from_eq row5620Orientation.signs 8 22 0x82638243438283424291924143212130321032978396928672a5a29582944283824395a2a2914291984175904290219081308396a1768194a6937693 box5620_12_gram92_run8_eq (run_from_eq row5620Orientation.signs 8 14 0x82638243438283424291924143212130321032978396928672a5a29582944283824395a2a291429198417590 box5620_12_gram92_run16_eq (run_from_eq row5620Orientation.signs 8 6 0x82638243438283424291924143212130321032978396928672a5a295 box5620_12_gram92_run24_eq (box5620_12_gram92_run32_eq))))

def box5620_12_gram92 : Tree 12 := .close 38 0x82638243438283424291924143212130321032978396928672a5a29582944283824395a2a2914291984175904290219081308396a1768194a69376937293a193906398438043439140919031
private theorem box5620_12_gram92_checked : box5620_12_gram92.checkToFrom row5620Orientation.signs (fun _ => false) box5620_12_gram91_left = true :=
  Tree.checkToFrom_close_eq box5620_12_gram92_run (by decide +kernel)

private def box5620_12_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram91_right.bind (run row5620Orientation.signs 8 0x31203297927672a5a295a293729395a2a291926175902130a397a197329671967693619390639031))).map Grid.toRows)
private def box5620_12_gram93_run0 : Option (Grid 12) := box5620_12_gram93_run0Rows.map Grid.ofRows
private theorem box5620_12_gram93_run0_eq : (box5620_12_gram91_right.bind (run row5620Orientation.signs 8 0x31203297927672a5a295a293729395a2a291926175902130a397a197329671967693619390639031)) = box5620_12_gram93_run0 := by decide +kernel

private def box5620_12_gram93_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram93_run0.bind (run row5620Orientation.signs 8 0x31203297927672a5a295a293729395a2a291926175902130))).map Grid.toRows)
private def box5620_12_gram93_run8 : Option (Grid 12) := box5620_12_gram93_run8Rows.map Grid.ofRows
private theorem box5620_12_gram93_run8_eq : (box5620_12_gram93_run0.bind (run row5620Orientation.signs 8 0x31203297927672a5a295a293729395a2a291926175902130)) = box5620_12_gram93_run8 := by decide +kernel

private def box5620_12_gram93_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram93_run8.bind (run row5620Orientation.signs 4 0x31203297927672a5))).map Grid.toRows)
private def box5620_12_gram93_run16 : Option (Grid 12) := box5620_12_gram93_run16Rows.map Grid.ofRows
private theorem box5620_12_gram93_run16_eq : (box5620_12_gram93_run8.bind (run row5620Orientation.signs 4 0x31203297927672a5)) = box5620_12_gram93_run16 := by decide +kernel

private theorem box5620_12_gram93_run : box5620_12_gram91_right.bind (run row5620Orientation.signs 20 0x31203297927672a5a295a293729395a2a291926175902130a397a197329671967693619390639031) = box5620_12_gram93_run16 :=
  run_from_eq row5620Orientation.signs 8 12 0x31203297927672a5a295a293729395a2a291926175902130a397a197329671967693619390639031 box5620_12_gram93_run0_eq (run_from_eq row5620Orientation.signs 8 4 0x31203297927672a5a295a293729395a2a291926175902130 box5620_12_gram93_run8_eq (box5620_12_gram93_run16_eq))

def box5620_12_gram93 : Tree 12 := .close 20 0x31203297927672a5a295a293729395a2a291926175902130a397a197329671967693619390639031
private theorem box5620_12_gram93_checked : box5620_12_gram93.checkToFrom row5620Orientation.signs (fun _ => false) box5620_12_gram91_right = true :=
  Tree.checkToFrom_close_eq box5620_12_gram93_run (by decide +kernel)

def box5620_12_gram91 : Tree 12 := .split 25 0x95a2a291a29595a2a132a291a29595a2a132a291a29595a2a132a29595a2a291a29595a28062a132a2918291a29581949832 3 9 (-139421408314881) box5620_12_gram92 box5620_12_gram93
private theorem box5620_12_gram91_checked : box5620_12_gram91.checkToFrom row5620Orientation.signs (fun _ => false) box5620_12_gram90_left = true :=
  Tree.checkToFrom_split_eq box5620_12_gram91_run box5620_12_gram91_left_eq box5620_12_gram91_right_eq box5620_12_gram92_checked box5620_12_gram93_checked

private def box5620_12_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram90_right.bind (run row5620Orientation.signs 8 0x928198419821813021303210839632969286819421944283806298328291429198418031423081308396329692868194804380629832439182918091409198419031))).map Grid.toRows)
private def box5620_12_gram94_run0 : Option (Grid 12) := box5620_12_gram94_run0Rows.map Grid.ofRows
private theorem box5620_12_gram94_run0_eq : (box5620_12_gram90_right.bind (run row5620Orientation.signs 8 0x928198419821813021303210839632969286819421944283806298328291429198418031423081308396329692868194804380629832439182918091409198419031)) = box5620_12_gram94_run0 := by decide +kernel

private def box5620_12_gram94_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram94_run0.bind (run row5620Orientation.signs 8 0x9281984198218130213032108396329692868194219442838062983282914291984180314230813083963296928681948043))).map Grid.toRows)
private def box5620_12_gram94_run8 : Option (Grid 12) := box5620_12_gram94_run8Rows.map Grid.ofRows
private theorem box5620_12_gram94_run8_eq : (box5620_12_gram94_run0.bind (run row5620Orientation.signs 8 0x9281984198218130213032108396329692868194219442838062983282914291984180314230813083963296928681948043)) = box5620_12_gram94_run8 := by decide +kernel

private def box5620_12_gram94_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram94_run8.bind (run row5620Orientation.signs 8 0x92819841982181302130321083963296928681942194428380629832829142919841))).map Grid.toRows)
private def box5620_12_gram94_run16 : Option (Grid 12) := box5620_12_gram94_run16Rows.map Grid.ofRows
private theorem box5620_12_gram94_run16_eq : (box5620_12_gram94_run8.bind (run row5620Orientation.signs 8 0x92819841982181302130321083963296928681942194428380629832829142919841)) = box5620_12_gram94_run16 := by decide +kernel

private def box5620_12_gram94_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram94_run16.bind (run row5620Orientation.signs 8 0x928198419821813021303210839632969286))).map Grid.toRows)
private def box5620_12_gram94_run24 : Option (Grid 12) := box5620_12_gram94_run24Rows.map Grid.ofRows
private theorem box5620_12_gram94_run24_eq : (box5620_12_gram94_run16.bind (run row5620Orientation.signs 8 0x928198419821813021303210839632969286)) = box5620_12_gram94_run24 := by decide +kernel

private def box5620_12_gram94_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram94_run24.bind (run row5620Orientation.signs 1 0x9281))).map Grid.toRows)
private def box5620_12_gram94_run32 : Option (Grid 12) := box5620_12_gram94_run32Rows.map Grid.ofRows
private theorem box5620_12_gram94_run32_eq : (box5620_12_gram94_run24.bind (run row5620Orientation.signs 1 0x9281)) = box5620_12_gram94_run32 := by decide +kernel

private theorem box5620_12_gram94_run : box5620_12_gram90_right.bind (run row5620Orientation.signs 33 0x928198419821813021303210839632969286819421944283806298328291429198418031423081308396329692868194804380629832439182918091409198419031) = box5620_12_gram94_run32 :=
  run_from_eq row5620Orientation.signs 8 25 0x928198419821813021303210839632969286819421944283806298328291429198418031423081308396329692868194804380629832439182918091409198419031 box5620_12_gram94_run0_eq (run_from_eq row5620Orientation.signs 8 17 0x9281984198218130213032108396329692868194219442838062983282914291984180314230813083963296928681948043 box5620_12_gram94_run8_eq (run_from_eq row5620Orientation.signs 8 9 0x92819841982181302130321083963296928681942194428380629832829142919841 box5620_12_gram94_run16_eq (run_from_eq row5620Orientation.signs 8 1 0x928198419821813021303210839632969286 box5620_12_gram94_run24_eq (box5620_12_gram94_run32_eq))))

def box5620_12_gram94 : Tree 12 := .close 33 0x928198419821813021303210839632969286819421944283806298328291429198418031423081308396329692868194804380629832439182918091409198419031
private theorem box5620_12_gram94_checked : box5620_12_gram94.checkToFrom row5620Orientation.signs (fun _ => false) box5620_12_gram90_right = true :=
  Tree.checkToFrom_close_eq box5620_12_gram94_run (by decide +kernel)

def box5620_12_gram90 : Tree 12 := .split 4 0xa1737163a3977693 1 9 (57322585633585) box5620_12_gram91 box5620_12_gram94
private theorem box5620_12_gram90_checked : box5620_12_gram90.checkToFrom row5620Orientation.signs (fun _ => false) box5620_12_gram84_right = true :=
  Tree.checkToFrom_split_eq box5620_12_gram90_run box5620_12_gram90_left_eq box5620_12_gram90_right_eq box5620_12_gram91_checked box5620_12_gram94_checked

def box5620_12_gram84 : Tree 12 := .split 18 0x8162506260323210213032108293213032102130321071634290213032967693a1939063 7 9 (-128964504984311) box5620_12_gram85 box5620_12_gram90
private theorem box5620_12_gram84_checked : box5620_12_gram84.checkToFrom row5620Orientation.signs (fun _ => false) box5620_12_gram82_right = true :=
  Tree.checkToFrom_split_eq box5620_12_gram84_run box5620_12_gram84_left_eq box5620_12_gram84_right_eq box5620_12_gram85_checked box5620_12_gram90_checked

def box5620_12_gram82 : Tree 12 := .split 4 0x8031403181944391 3 9 (-149302714259704) box5620_12_gram83 box5620_12_gram84
private theorem box5620_12_gram82_checked : box5620_12_gram82.checkToFrom row5620Orientation.signs (fun _ => false) box5620_12_gram72_right = true :=
  Tree.checkToFrom_split_eq box5620_12_gram82_run box5620_12_gram82_left_eq box5620_12_gram82_right_eq box5620_12_gram83_checked box5620_12_gram84_checked

def box5620_12_gram72 : Tree 12 := .split 1 0xa397 1 9 (47077777583876) box5620_12_gram73 box5620_12_gram82
theorem box5620_12_gram72_checked : box5620_12_gram72.checkToFrom row5620Orientation.signs (fun _ => false) box5620_12_gram48_right = true :=
  Tree.checkToFrom_split_eq box5620_12_gram72_run box5620_12_gram72_left_eq box5620_12_gram72_right_eq box5620_12_gram73_checked box5620_12_gram82_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
