module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part36.Row13172Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part36.Row13172Box15.Bounds

/-! # Gram checks for row 13172 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box13172_15_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_15_gram34_left.bind (run row13172Orientation.signs 22 0x93b8b3a853a8b3a7b783a87387a386b9a8b386b3b3a753a742a6a5745480b740b3a8a8b3b043b3a863a7a873))).map Grid.toRows)
private def box13172_15_gram35_run0 : Option (Grid 12) := box13172_15_gram35_run0Rows.map Grid.ofRows
private theorem box13172_15_gram35_run0_eq : (box13172_15_gram34_left.bind (run row13172Orientation.signs 22 0x93b8b3a853a8b3a7b783a87387a386b9a8b386b3b3a753a742a6a5745480b740b3a8a8b3b043b3a863a7a873)) = box13172_15_gram35_run0 := by decide +kernel

private theorem box13172_15_gram35_run : box13172_15_gram34_left.bind (run row13172Orientation.signs 22 0x93b8b3a853a8b3a7b783a87387a386b9a8b386b3b3a753a742a6a5745480b740b3a8a8b3b043b3a863a7a873) = box13172_15_gram35_run0 :=
  box13172_15_gram35_run0_eq

private def box13172_15_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_15_gram35_run0 0 0 3 4 (78840944725448) false).map Grid.toRows)
private def box13172_15_gram35_left : Option (Grid 12) := box13172_15_gram35_leftRows.map Grid.ofRows
private theorem box13172_15_gram35_left_eq : splitChild? row13172Orientation.signs box13172_15_gram35_run0 0 0 3 4 (78840944725448) false = box13172_15_gram35_left := by decide +kernel

private def box13172_15_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_15_gram35_run0 0 0 3 4 (78840944725448) true).map Grid.toRows)
private def box13172_15_gram35_right : Option (Grid 12) := box13172_15_gram35_rightRows.map Grid.ofRows
private theorem box13172_15_gram35_right_eq : splitChild? row13172Orientation.signs box13172_15_gram35_run0 0 0 3 4 (78840944725448) true = box13172_15_gram35_right := by decide +kernel

private def box13172_15_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_15_gram35_left.bind (run row13172Orientation.signs 25 0x42b5b2969243324042b5b2969243324042b5b29692433240425353a8a574537454b342703270537454b35483847370434031))).map Grid.toRows)
private def box13172_15_gram36_run0 : Option (Grid 12) := box13172_15_gram36_run0Rows.map Grid.ofRows
private theorem box13172_15_gram36_run0_eq : (box13172_15_gram35_left.bind (run row13172Orientation.signs 25 0x42b5b2969243324042b5b2969243324042b5b29692433240425353a8a574537454b342703270537454b35483847370434031)) = box13172_15_gram36_run0 := by decide +kernel

private theorem box13172_15_gram36_run : box13172_15_gram35_left.bind (run row13172Orientation.signs 25 0x42b5b2969243324042b5b2969243324042b5b29692433240425353a8a574537454b342703270537454b35483847370434031) = box13172_15_gram36_run0 :=
  box13172_15_gram36_run0_eq

private def box13172_15_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_15_gram36_run0 0 0 3 10 (-124529188390282) false).map Grid.toRows)
private def box13172_15_gram36_left : Option (Grid 12) := box13172_15_gram36_leftRows.map Grid.ofRows
private theorem box13172_15_gram36_left_eq : splitChild? row13172Orientation.signs box13172_15_gram36_run0 0 0 3 10 (-124529188390282) false = box13172_15_gram36_left := by decide +kernel

private def box13172_15_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_15_gram36_run0 0 0 3 10 (-124529188390282) true).map Grid.toRows)
private def box13172_15_gram36_right : Option (Grid 12) := box13172_15_gram36_rightRows.map Grid.ofRows
private theorem box13172_15_gram36_right_eq : splitChild? row13172Orientation.signs box13172_15_gram36_run0 0 0 3 10 (-124529188390282) true = box13172_15_gram36_right := by decide +kernel

private def box13172_15_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_15_gram36_left.bind (run row13172Orientation.signs 16 0x9062537454b392433240a9b893b8b3a853a860a8b3a7a8b3b7a374a3a873a043))).map Grid.toRows)
private def box13172_15_gram37_run0 : Option (Grid 12) := box13172_15_gram37_run0Rows.map Grid.ofRows
private theorem box13172_15_gram37_run0_eq : (box13172_15_gram36_left.bind (run row13172Orientation.signs 16 0x9062537454b392433240a9b893b8b3a853a860a8b3a7a8b3b7a374a3a873a043)) = box13172_15_gram37_run0 := by decide +kernel

private theorem box13172_15_gram37_run : box13172_15_gram36_left.bind (run row13172Orientation.signs 16 0x9062537454b392433240a9b893b8b3a853a860a8b3a7a8b3b7a374a3a873a043) = box13172_15_gram37_run0 :=
  box13172_15_gram37_run0_eq

private def box13172_15_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_15_gram37_run0 0 0 3 4 (73944487448263) false).map Grid.toRows)
private def box13172_15_gram37_left : Option (Grid 12) := box13172_15_gram37_leftRows.map Grid.ofRows
private theorem box13172_15_gram37_left_eq : splitChild? row13172Orientation.signs box13172_15_gram37_run0 0 0 3 4 (73944487448263) false = box13172_15_gram37_left := by decide +kernel

private def box13172_15_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_15_gram37_run0 0 0 3 4 (73944487448263) true).map Grid.toRows)
private def box13172_15_gram37_right : Option (Grid 12) := box13172_15_gram37_rightRows.map Grid.ofRows
private theorem box13172_15_gram37_right_eq : splitChild? row13172Orientation.signs box13172_15_gram37_run0 0 0 3 4 (73944487448263) true = box13172_15_gram37_right := by decide +kernel

private def box13172_15_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_15_gram37_left.bind (run row13172Orientation.signs 32 0x32a6a2858275639482a372a3a573a8538753a25382538243a532427093403240642063a853a8a29642b572856394537454b382a3a583a8539062a532a9403240642086b9a9b853a8b296a2965374825454b3a87387538453b94392439062a5324270a9409340324053a8a296a0b49384a574537454b374a384738453a9439243b04390437043403193403240))).map Grid.toRows)
private def box13172_15_gram38_run0 : Option (Grid 12) := box13172_15_gram38_run0Rows.map Grid.ofRows
private theorem box13172_15_gram38_run0_eq : (box13172_15_gram37_left.bind (run row13172Orientation.signs 32 0x32a6a2858275639482a372a3a573a8538753a25382538243a532427093403240642063a853a8a29642b572856394537454b382a3a583a8539062a532a9403240642086b9a9b853a8b296a2965374825454b3a87387538453b94392439062a5324270a9409340324053a8a296a0b49384a574537454b374a384738453a9439243b04390437043403193403240)) = box13172_15_gram38_run0 := by decide +kernel

private def box13172_15_gram38_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_15_gram38_run0.bind (run row13172Orientation.signs 32 0x32a6a2858275639482a372a3a573a8538753a25382538243a532427093403240642063a853a8a29642b572856394537454b382a3a583a8539062a532a9403240642086b9a9b853a8b296a296))).map Grid.toRows)
private def box13172_15_gram38_run32 : Option (Grid 12) := box13172_15_gram38_run32Rows.map Grid.ofRows
private theorem box13172_15_gram38_run32_eq : (box13172_15_gram38_run0.bind (run row13172Orientation.signs 32 0x32a6a2858275639482a372a3a573a8538753a25382538243a532427093403240642063a853a8a29642b572856394537454b382a3a583a8539062a532a9403240642086b9a9b853a8b296a296)) = box13172_15_gram38_run32 := by decide +kernel

private def box13172_15_gram38_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_15_gram38_run32.bind (run row13172Orientation.signs 6 0x32a6a2858275639482a372a3))).map Grid.toRows)
private def box13172_15_gram38_run64 : Option (Grid 12) := box13172_15_gram38_run64Rows.map Grid.ofRows
private theorem box13172_15_gram38_run64_eq : (box13172_15_gram38_run32.bind (run row13172Orientation.signs 6 0x32a6a2858275639482a372a3)) = box13172_15_gram38_run64 := by decide +kernel

private theorem box13172_15_gram38_run : box13172_15_gram37_left.bind (run row13172Orientation.signs 70 0x32a6a2858275639482a372a3a573a8538753a25382538243a532427093403240642063a853a8a29642b572856394537454b382a3a583a8539062a532a9403240642086b9a9b853a8b296a2965374825454b3a87387538453b94392439062a5324270a9409340324053a8a296a0b49384a574537454b374a384738453a9439243b04390437043403193403240) = box13172_15_gram38_run64 :=
  run_from_eq row13172Orientation.signs 32 38 0x32a6a2858275639482a372a3a573a8538753a25382538243a532427093403240642063a853a8a29642b572856394537454b382a3a583a8539062a532a9403240642086b9a9b853a8b296a2965374825454b3a87387538453b94392439062a5324270a9409340324053a8a296a0b49384a574537454b374a384738453a9439243b04390437043403193403240 box13172_15_gram38_run0_eq (run_from_eq row13172Orientation.signs 32 6 0x32a6a2858275639482a372a3a573a8538753a25382538243a532427093403240642063a853a8a29642b572856394537454b382a3a583a8539062a532a9403240642086b9a9b853a8b296a296 box13172_15_gram38_run32_eq (box13172_15_gram38_run64_eq))

def box13172_15_gram38 : Tree 12 := .close 70 0x32a6a2858275639482a372a3a573a8538753a25382538243a532427093403240642063a853a8a29642b572856394537454b382a3a583a8539062a532a9403240642086b9a9b853a8b296a2965374825454b3a87387538453b94392439062a5324270a9409340324053a8a296a0b49384a574537454b374a384738453a9439243b04390437043403193403240
private theorem box13172_15_gram38_checked : box13172_15_gram38.checkToFrom row13172Orientation.signs (fun _ => false) box13172_15_gram37_left = true :=
  Tree.checkToFrom_close_eq box13172_15_gram38_run (by decide +kernel)

private def box13172_15_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_15_gram37_right.bind (run row13172Orientation.signs 24 0xa23032a7a29672b5b275b7a372a3a943a0729340324093b832a7a29672b5b7a4b3a474a3b253a943a043904340319340))).map Grid.toRows)
private def box13172_15_gram39_run0 : Option (Grid 12) := box13172_15_gram39_run0Rows.map Grid.ofRows
private theorem box13172_15_gram39_run0_eq : (box13172_15_gram37_right.bind (run row13172Orientation.signs 24 0xa23032a7a29672b5b275b7a372a3a943a0729340324093b832a7a29672b5b7a4b3a474a3b253a943a043904340319340)) = box13172_15_gram39_run0 := by decide +kernel

private theorem box13172_15_gram39_run : box13172_15_gram37_right.bind (run row13172Orientation.signs 24 0xa23032a7a29672b5b275b7a372a3a943a0729340324093b832a7a29672b5b7a4b3a474a3b253a943a043904340319340) = box13172_15_gram39_run0 :=
  box13172_15_gram39_run0_eq

def box13172_15_gram39 : Tree 12 := .close 24 0xa23032a7a29672b5b275b7a372a3a943a0729340324093b832a7a29672b5b7a4b3a474a3b253a943a043904340319340
private theorem box13172_15_gram39_checked : box13172_15_gram39.checkToFrom row13172Orientation.signs (fun _ => false) box13172_15_gram37_right = true :=
  Tree.checkToFrom_close_eq box13172_15_gram39_run (by decide +kernel)

def box13172_15_gram37 : Tree 12 := .split 16 0x9062537454b392433240a9b893b8b3a853a860a8b3a7a8b3b7a374a3a873a043 3 4 (73944487448263) box13172_15_gram38 box13172_15_gram39
private theorem box13172_15_gram37_checked : box13172_15_gram37.checkToFrom row13172Orientation.signs (fun _ => false) box13172_15_gram36_left = true :=
  Tree.checkToFrom_split_eq box13172_15_gram37_run box13172_15_gram37_left_eq box13172_15_gram37_right_eq box13172_15_gram38_checked box13172_15_gram39_checked

private def box13172_15_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_15_gram36_right.bind (run row13172Orientation.signs 10 0x845390629243324093b8b3a860a8b3a7a873a073))).map Grid.toRows)
private def box13172_15_gram40_run0 : Option (Grid 12) := box13172_15_gram40_run0Rows.map Grid.ofRows
private theorem box13172_15_gram40_run0_eq : (box13172_15_gram36_right.bind (run row13172Orientation.signs 10 0x845390629243324093b8b3a860a8b3a7a873a073)) = box13172_15_gram40_run0 := by decide +kernel

private theorem box13172_15_gram40_run : box13172_15_gram36_right.bind (run row13172Orientation.signs 10 0x845390629243324093b8b3a860a8b3a7a873a073) = box13172_15_gram40_run0 :=
  box13172_15_gram40_run0_eq

private def box13172_15_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_15_gram40_run0 0 0 3 4 (73944487448263) false).map Grid.toRows)
private def box13172_15_gram40_left : Option (Grid 12) := box13172_15_gram40_leftRows.map Grid.ofRows
private theorem box13172_15_gram40_left_eq : splitChild? row13172Orientation.signs box13172_15_gram40_run0 0 0 3 4 (73944487448263) false = box13172_15_gram40_left := by decide +kernel

private def box13172_15_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_15_gram40_run0 0 0 3 4 (73944487448263) true).map Grid.toRows)
private def box13172_15_gram40_right : Option (Grid 12) := box13172_15_gram40_rightRows.map Grid.ofRows
private theorem box13172_15_gram40_right_eq : splitChild? row13172Orientation.signs box13172_15_gram40_run0 0 0 3 4 (73944487448263) true = box13172_15_gram40_right := by decide +kernel

private def box13172_15_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_15_gram40_left.bind (run row13172Orientation.signs 20 0x32a6a28563949384825442b3a583a873847387538453b2538253642053a8b3a4a574537454b374a3))).map Grid.toRows)
private def box13172_15_gram41_run0 : Option (Grid 12) := box13172_15_gram41_run0Rows.map Grid.ofRows
private theorem box13172_15_gram41_run0_eq : (box13172_15_gram40_left.bind (run row13172Orientation.signs 20 0x32a6a28563949384825442b3a583a873847387538453b2538253642053a8b3a4a574537454b374a3)) = box13172_15_gram41_run0 := by decide +kernel

private theorem box13172_15_gram41_run : box13172_15_gram40_left.bind (run row13172Orientation.signs 20 0x32a6a28563949384825442b3a583a873847387538453b2538253642053a8b3a4a574537454b374a3) = box13172_15_gram41_run0 :=
  box13172_15_gram41_run0_eq

def box13172_15_gram41 : Tree 12 := .close 20 0x32a6a28563949384825442b3a583a873847387538453b2538253642053a8b3a4a574537454b374a3
private theorem box13172_15_gram41_checked : box13172_15_gram41.checkToFrom row13172Orientation.signs (fun _ => false) box13172_15_gram40_left = true :=
  Tree.checkToFrom_close_eq box13172_15_gram41_run (by decide +kernel)

private def box13172_15_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_15_gram40_right.bind (run row13172Orientation.signs 32 0x312032a721a7a2967285827582a372a3a1837183a8738743824381438490a9804270a9403240a296a086728582a3a8738743824390438043704390628490a9804270a940a2967285938482a37483a8738743924382439043804390628490a980a940a296938492438043906284904270a9403240a9b8a87387539243804370439062849042703240a0b4537454b374a384739243b043a04390438043704340313240))).map Grid.toRows)
private def box13172_15_gram42_run0 : Option (Grid 12) := box13172_15_gram42_run0Rows.map Grid.ofRows
private theorem box13172_15_gram42_run0_eq : (box13172_15_gram40_right.bind (run row13172Orientation.signs 32 0x312032a721a7a2967285827582a372a3a1837183a8738743824381438490a9804270a9403240a296a086728582a3a8738743824390438043704390628490a9804270a940a2967285938482a37483a8738743924382439043804390628490a980a940a296938492438043906284904270a9403240a9b8a87387539243804370439062849042703240a0b4537454b374a384739243b043a04390438043704340313240)) = box13172_15_gram42_run0 := by decide +kernel

private def box13172_15_gram42_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_15_gram42_run0.bind (run row13172Orientation.signs 32 0x312032a721a7a2967285827582a372a3a1837183a8738743824381438490a9804270a9403240a296a086728582a3a8738743824390438043704390628490a9804270a940a2967285938482a37483a8738743924382439043804390628490a980a940))).map Grid.toRows)
private def box13172_15_gram42_run32 : Option (Grid 12) := box13172_15_gram42_run32Rows.map Grid.ofRows
private theorem box13172_15_gram42_run32_eq : (box13172_15_gram42_run0.bind (run row13172Orientation.signs 32 0x312032a721a7a2967285827582a372a3a1837183a8738743824381438490a9804270a9403240a296a086728582a3a8738743824390438043704390628490a9804270a940a2967285938482a37483a8738743924382439043804390628490a980a940)) = box13172_15_gram42_run32 := by decide +kernel

private def box13172_15_gram42_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_15_gram42_run32.bind (run row13172Orientation.signs 17 0x312032a721a7a2967285827582a372a3a1837183a8738743824381438490a9804270))).map Grid.toRows)
private def box13172_15_gram42_run64 : Option (Grid 12) := box13172_15_gram42_run64Rows.map Grid.ofRows
private theorem box13172_15_gram42_run64_eq : (box13172_15_gram42_run32.bind (run row13172Orientation.signs 17 0x312032a721a7a2967285827582a372a3a1837183a8738743824381438490a9804270)) = box13172_15_gram42_run64 := by decide +kernel

private theorem box13172_15_gram42_run : box13172_15_gram40_right.bind (run row13172Orientation.signs 81 0x312032a721a7a2967285827582a372a3a1837183a8738743824381438490a9804270a9403240a296a086728582a3a8738743824390438043704390628490a9804270a940a2967285938482a37483a8738743924382439043804390628490a980a940a296938492438043906284904270a9403240a9b8a87387539243804370439062849042703240a0b4537454b374a384739243b043a04390438043704340313240) = box13172_15_gram42_run64 :=
  run_from_eq row13172Orientation.signs 32 49 0x312032a721a7a2967285827582a372a3a1837183a8738743824381438490a9804270a9403240a296a086728582a3a8738743824390438043704390628490a9804270a940a2967285938482a37483a8738743924382439043804390628490a980a940a296938492438043906284904270a9403240a9b8a87387539243804370439062849042703240a0b4537454b374a384739243b043a04390438043704340313240 box13172_15_gram42_run0_eq (run_from_eq row13172Orientation.signs 32 17 0x312032a721a7a2967285827582a372a3a1837183a8738743824381438490a9804270a9403240a296a086728582a3a8738743824390438043704390628490a9804270a940a2967285938482a37483a8738743924382439043804390628490a980a940 box13172_15_gram42_run32_eq (box13172_15_gram42_run64_eq))

def box13172_15_gram42 : Tree 12 := .close 81 0x312032a721a7a2967285827582a372a3a1837183a8738743824381438490a9804270a9403240a296a086728582a3a8738743824390438043704390628490a9804270a940a2967285938482a37483a8738743924382439043804390628490a980a940a296938492438043906284904270a9403240a9b8a87387539243804370439062849042703240a0b4537454b374a384739243b043a04390438043704340313240
private theorem box13172_15_gram42_checked : box13172_15_gram42.checkToFrom row13172Orientation.signs (fun _ => false) box13172_15_gram40_right = true :=
  Tree.checkToFrom_close_eq box13172_15_gram42_run (by decide +kernel)

def box13172_15_gram40 : Tree 12 := .split 10 0x845390629243324093b8b3a860a8b3a7a873a073 3 4 (73944487448263) box13172_15_gram41 box13172_15_gram42
private theorem box13172_15_gram40_checked : box13172_15_gram40.checkToFrom row13172Orientation.signs (fun _ => false) box13172_15_gram36_right = true :=
  Tree.checkToFrom_split_eq box13172_15_gram40_run box13172_15_gram40_left_eq box13172_15_gram40_right_eq box13172_15_gram41_checked box13172_15_gram42_checked

def box13172_15_gram36 : Tree 12 := .split 25 0x42b5b2969243324042b5b2969243324042b5b29692433240425353a8a574537454b342703270537454b35483847370434031 3 10 (-124529188390282) box13172_15_gram37 box13172_15_gram40
private theorem box13172_15_gram36_checked : box13172_15_gram36.checkToFrom row13172Orientation.signs (fun _ => false) box13172_15_gram35_left = true :=
  Tree.checkToFrom_split_eq box13172_15_gram36_run box13172_15_gram36_left_eq box13172_15_gram36_right_eq box13172_15_gram37_checked box13172_15_gram40_checked

private def box13172_15_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_15_gram35_right.bind (run row13172Orientation.signs 32 0x42b5b2969243324042b58475b29654b3924332a0a29642b59243b296537454b342b3924332a042a6b296a296a943924332a05480427093b8a0b4b3a48473b043a043704350434031))).map Grid.toRows)
private def box13172_15_gram43_run0 : Option (Grid 12) := box13172_15_gram43_run0Rows.map Grid.ofRows
private theorem box13172_15_gram43_run0_eq : (box13172_15_gram35_right.bind (run row13172Orientation.signs 32 0x42b5b2969243324042b58475b29654b3924332a0a29642b59243b296537454b342b3924332a042a6b296a296a943924332a05480427093b8a0b4b3a48473b043a043704350434031)) = box13172_15_gram43_run0 := by decide +kernel

private def box13172_15_gram43_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_15_gram43_run0.bind (run row13172Orientation.signs 4 0x42b5b29692433240))).map Grid.toRows)
private def box13172_15_gram43_run32 : Option (Grid 12) := box13172_15_gram43_run32Rows.map Grid.ofRows
private theorem box13172_15_gram43_run32_eq : (box13172_15_gram43_run0.bind (run row13172Orientation.signs 4 0x42b5b29692433240)) = box13172_15_gram43_run32 := by decide +kernel

private theorem box13172_15_gram43_run : box13172_15_gram35_right.bind (run row13172Orientation.signs 36 0x42b5b2969243324042b58475b29654b3924332a0a29642b59243b296537454b342b3924332a042a6b296a296a943924332a05480427093b8a0b4b3a48473b043a043704350434031) = box13172_15_gram43_run32 :=
  run_from_eq row13172Orientation.signs 32 4 0x42b5b2969243324042b58475b29654b3924332a0a29642b59243b296537454b342b3924332a042a6b296a296a943924332a05480427093b8a0b4b3a48473b043a043704350434031 box13172_15_gram43_run0_eq (box13172_15_gram43_run32_eq)

private def box13172_15_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_15_gram43_run32 0 0 3 10 (-124529188390282) false).map Grid.toRows)
private def box13172_15_gram43_left : Option (Grid 12) := box13172_15_gram43_leftRows.map Grid.ofRows
private theorem box13172_15_gram43_left_eq : splitChild? row13172Orientation.signs box13172_15_gram43_run32 0 0 3 10 (-124529188390282) false = box13172_15_gram43_left := by decide +kernel

private def box13172_15_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_15_gram43_run32 0 0 3 10 (-124529188390282) true).map Grid.toRows)
private def box13172_15_gram43_right : Option (Grid 12) := box13172_15_gram43_rightRows.map Grid.ofRows
private theorem box13172_15_gram43_right_eq : splitChild? row13172Orientation.signs box13172_15_gram43_run32 0 0 3 10 (-124529188390282) true = box13172_15_gram43_right := by decide +kernel

private def box13172_15_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_15_gram43_left.bind (run row13172Orientation.signs 1 0xa043))).map Grid.toRows)
private def box13172_15_gram44_run0 : Option (Grid 12) := box13172_15_gram44_run0Rows.map Grid.ofRows
private theorem box13172_15_gram44_run0_eq : (box13172_15_gram43_left.bind (run row13172Orientation.signs 1 0xa043)) = box13172_15_gram44_run0 := by decide +kernel

private theorem box13172_15_gram44_run : box13172_15_gram43_left.bind (run row13172Orientation.signs 1 0xa043) = box13172_15_gram44_run0 :=
  box13172_15_gram44_run0_eq

def box13172_15_gram44 : Tree 12 := .close 1 0xa043
private theorem box13172_15_gram44_checked : box13172_15_gram44.checkToFrom row13172Orientation.signs (fun _ => false) box13172_15_gram43_left = true :=
  Tree.checkToFrom_close_eq box13172_15_gram44_run (by decide +kernel)

private def box13172_15_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_15_gram43_right.bind (run row13172Orientation.signs 32 0x804384908043849080439062849092438043423184902130804390628490324092438043906242318490213092438043849032408043423184902130804390628490924380439062324072b5a8b3b7a3b25392434231213060a8b3a75374b7a374a3a8733240))).map Grid.toRows)
private def box13172_15_gram45_run0 : Option (Grid 12) := box13172_15_gram45_run0Rows.map Grid.ofRows
private theorem box13172_15_gram45_run0_eq : (box13172_15_gram43_right.bind (run row13172Orientation.signs 32 0x804384908043849080439062849092438043423184902130804390628490324092438043906242318490213092438043849032408043423184902130804390628490924380439062324072b5a8b3b7a3b25392434231213060a8b3a75374b7a374a3a8733240)) = box13172_15_gram45_run0 := by decide +kernel

private def box13172_15_gram45_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_15_gram45_run0.bind (run row13172Orientation.signs 19 0x8043849080438490804390628490924380434231849021308043906284903240924380439062))).map Grid.toRows)
private def box13172_15_gram45_run32 : Option (Grid 12) := box13172_15_gram45_run32Rows.map Grid.ofRows
private theorem box13172_15_gram45_run32_eq : (box13172_15_gram45_run0.bind (run row13172Orientation.signs 19 0x8043849080438490804390628490924380434231849021308043906284903240924380439062)) = box13172_15_gram45_run32 := by decide +kernel

private theorem box13172_15_gram45_run : box13172_15_gram43_right.bind (run row13172Orientation.signs 51 0x804384908043849080439062849092438043423184902130804390628490324092438043906242318490213092438043849032408043423184902130804390628490924380439062324072b5a8b3b7a3b25392434231213060a8b3a75374b7a374a3a8733240) = box13172_15_gram45_run32 :=
  run_from_eq row13172Orientation.signs 32 19 0x804384908043849080439062849092438043423184902130804390628490324092438043906242318490213092438043849032408043423184902130804390628490924380439062324072b5a8b3b7a3b25392434231213060a8b3a75374b7a374a3a8733240 box13172_15_gram45_run0_eq (box13172_15_gram45_run32_eq)

private def box13172_15_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_15_gram45_run32 0 0 3 4 (83737402002632) false).map Grid.toRows)
private def box13172_15_gram45_left : Option (Grid 12) := box13172_15_gram45_leftRows.map Grid.ofRows
private theorem box13172_15_gram45_left_eq : splitChild? row13172Orientation.signs box13172_15_gram45_run32 0 0 3 4 (83737402002632) false = box13172_15_gram45_left := by decide +kernel

private def box13172_15_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_15_gram45_run32 0 0 3 4 (83737402002632) true).map Grid.toRows)
private def box13172_15_gram45_right : Option (Grid 12) := box13172_15_gram45_rightRows.map Grid.ofRows
private theorem box13172_15_gram45_right_eq : splitChild? row13172Orientation.signs box13172_15_gram45_run32 0 0 3 4 (83737402002632) true = box13172_15_gram45_right := by decide +kernel

private def box13172_15_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_15_gram45_left.bind (run row13172Orientation.signs 32 0x312032a721a7a2967285827582a372a37183a873a273a9438743824381438490a98093403240a296a08642a3a9438043906284904270934090a6a29672b5b7a3b253a9439243904380437043849042709340324093b890a6b3a474a370a38473a943a143a04390438043704340318490))).map Grid.toRows)
private def box13172_15_gram46_run0 : Option (Grid 12) := box13172_15_gram46_run0Rows.map Grid.ofRows
private theorem box13172_15_gram46_run0_eq : (box13172_15_gram45_left.bind (run row13172Orientation.signs 32 0x312032a721a7a2967285827582a372a37183a873a273a9438743824381438490a98093403240a296a08642a3a9438043906284904270934090a6a29672b5b7a3b253a9439243904380437043849042709340324093b890a6b3a474a370a38473a943a143a04390438043704340318490)) = box13172_15_gram46_run0 := by decide +kernel

private def box13172_15_gram46_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_15_gram46_run0.bind (run row13172Orientation.signs 24 0x312032a721a7a2967285827582a372a37183a873a273a9438743824381438490a98093403240a296a08642a3a9438043))).map Grid.toRows)
private def box13172_15_gram46_run32 : Option (Grid 12) := box13172_15_gram46_run32Rows.map Grid.ofRows
private theorem box13172_15_gram46_run32_eq : (box13172_15_gram46_run0.bind (run row13172Orientation.signs 24 0x312032a721a7a2967285827582a372a37183a873a273a9438743824381438490a98093403240a296a08642a3a9438043)) = box13172_15_gram46_run32 := by decide +kernel

private theorem box13172_15_gram46_run : box13172_15_gram45_left.bind (run row13172Orientation.signs 56 0x312032a721a7a2967285827582a372a37183a873a273a9438743824381438490a98093403240a296a08642a3a9438043906284904270934090a6a29672b5b7a3b253a9439243904380437043849042709340324093b890a6b3a474a370a38473a943a143a04390438043704340318490) = box13172_15_gram46_run32 :=
  run_from_eq row13172Orientation.signs 32 24 0x312032a721a7a2967285827582a372a37183a873a273a9438743824381438490a98093403240a296a08642a3a9438043906284904270934090a6a29672b5b7a3b253a9439243904380437043849042709340324093b890a6b3a474a370a38473a943a143a04390438043704340318490 box13172_15_gram46_run0_eq (box13172_15_gram46_run32_eq)

def box13172_15_gram46 : Tree 12 := .close 56 0x312032a721a7a2967285827582a372a37183a873a273a9438743824381438490a98093403240a296a08642a3a9438043906284904270934090a6a29672b5b7a3b253a9439243904380437043849042709340324093b890a6b3a474a370a38473a943a143a04390438043704340318490
private theorem box13172_15_gram46_checked : box13172_15_gram46.checkToFrom row13172Orientation.signs (fun _ => false) box13172_15_gram45_left = true :=
  Tree.checkToFrom_close_eq box13172_15_gram46_run (by decide +kernel)

private def box13172_15_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_15_gram45_right.bind (run row13172Orientation.signs 1 0xa043))).map Grid.toRows)
private def box13172_15_gram47_run0 : Option (Grid 12) := box13172_15_gram47_run0Rows.map Grid.ofRows
private theorem box13172_15_gram47_run0_eq : (box13172_15_gram45_right.bind (run row13172Orientation.signs 1 0xa043)) = box13172_15_gram47_run0 := by decide +kernel

private theorem box13172_15_gram47_run : box13172_15_gram45_right.bind (run row13172Orientation.signs 1 0xa043) = box13172_15_gram47_run0 :=
  box13172_15_gram47_run0_eq

def box13172_15_gram47 : Tree 12 := .close 1 0xa043
private theorem box13172_15_gram47_checked : box13172_15_gram47.checkToFrom row13172Orientation.signs (fun _ => false) box13172_15_gram45_right = true :=
  Tree.checkToFrom_close_eq box13172_15_gram47_run (by decide +kernel)

def box13172_15_gram45 : Tree 12 := .split 51 0x804384908043849080439062849092438043423184902130804390628490324092438043906242318490213092438043849032408043423184902130804390628490924380439062324072b5a8b3b7a3b25392434231213060a8b3a75374b7a374a3a8733240 3 4 (83737402002632) box13172_15_gram46 box13172_15_gram47
private theorem box13172_15_gram45_checked : box13172_15_gram45.checkToFrom row13172Orientation.signs (fun _ => false) box13172_15_gram43_right = true :=
  Tree.checkToFrom_split_eq box13172_15_gram45_run box13172_15_gram45_left_eq box13172_15_gram45_right_eq box13172_15_gram46_checked box13172_15_gram47_checked

def box13172_15_gram43 : Tree 12 := .split 36 0x42b5b2969243324042b58475b29654b3924332a0a29642b59243b296537454b342b3924332a042a6b296a296a943924332a05480427093b8a0b4b3a48473b043a043704350434031 3 10 (-124529188390282) box13172_15_gram44 box13172_15_gram45
private theorem box13172_15_gram43_checked : box13172_15_gram43.checkToFrom row13172Orientation.signs (fun _ => false) box13172_15_gram35_right = true :=
  Tree.checkToFrom_split_eq box13172_15_gram43_run box13172_15_gram43_left_eq box13172_15_gram43_right_eq box13172_15_gram44_checked box13172_15_gram45_checked

def box13172_15_gram35 : Tree 12 := .split 22 0x93b8b3a853a8b3a7b783a87387a386b9a8b386b3b3a753a742a6a5745480b740b3a8a8b3b043b3a863a7a873 3 4 (78840944725448) box13172_15_gram36 box13172_15_gram43
theorem box13172_15_gram35_checked : box13172_15_gram35.checkToFrom row13172Orientation.signs (fun _ => false) box13172_15_gram34_left = true :=
  Tree.checkToFrom_split_eq box13172_15_gram35_run box13172_15_gram35_left_eq box13172_15_gram35_right_eq box13172_15_gram36_checked box13172_15_gram43_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
