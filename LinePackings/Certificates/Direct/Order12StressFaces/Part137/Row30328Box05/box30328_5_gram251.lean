module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box05.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box05.Bounds

/-! # Gram checks for row 30328 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_5_gram251_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_5_gram211_right.bind (run row30328Orientation.signs 1 0xa052))).map Grid.toRows)
private def box30328_5_gram251_run0 : Option (Grid 12) := box30328_5_gram251_run0Rows.map Grid.ofRows
private theorem box30328_5_gram251_run0_eq : (box30328_5_gram211_right.bind (run row30328Orientation.signs 1 0xa052)) = box30328_5_gram251_run0 := by decide +kernel

private theorem box30328_5_gram251_run : box30328_5_gram211_right.bind (run row30328Orientation.signs 1 0xa052) = box30328_5_gram251_run0 :=
  box30328_5_gram251_run0_eq

private def box30328_5_gram251_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_5_gram251_run0 0 0 0 7 (157744806918971) false).map Grid.toRows)
private def box30328_5_gram251_left : Option (Grid 12) := box30328_5_gram251_leftRows.map Grid.ofRows
private theorem box30328_5_gram251_left_eq : splitChild? row30328Orientation.signs box30328_5_gram251_run0 0 0 0 7 (157744806918971) false = box30328_5_gram251_left := by decide +kernel

private def box30328_5_gram251_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_5_gram251_run0 0 0 0 7 (157744806918971) true).map Grid.toRows)
private def box30328_5_gram251_right : Option (Grid 12) := box30328_5_gram251_rightRows.map Grid.ofRows
private theorem box30328_5_gram251_right_eq : splitChild? row30328Orientation.signs box30328_5_gram251_run0 0 0 0 7 (157744806918971) true = box30328_5_gram251_right := by decide +kernel

private theorem box30328_5_gram252_run : box30328_5_gram251_left.bind (run row30328Orientation.signs 0 0x0) = box30328_5_gram251_left :=
  run_from_zero row30328Orientation.signs 0 box30328_5_gram251_left

private def box30328_5_gram252_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_5_gram251_left 0 0 5 7 (-159401667357086) false).map Grid.toRows)
private def box30328_5_gram252_left : Option (Grid 12) := box30328_5_gram252_leftRows.map Grid.ofRows
private theorem box30328_5_gram252_left_eq : splitChild? row30328Orientation.signs box30328_5_gram251_left 0 0 5 7 (-159401667357086) false = box30328_5_gram252_left := by decide +kernel

private def box30328_5_gram252_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_5_gram251_left 0 0 5 7 (-159401667357086) true).map Grid.toRows)
private def box30328_5_gram252_right : Option (Grid 12) := box30328_5_gram252_rightRows.map Grid.ofRows
private theorem box30328_5_gram252_right_eq : splitChild? row30328Orientation.signs box30328_5_gram251_left 0 0 5 7 (-159401667357086) true = box30328_5_gram252_right := by decide +kernel

private def box30328_5_gram253_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_5_gram252_left.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_5_gram253_run0 : Option (Grid 12) := box30328_5_gram253_run0Rows.map Grid.ofRows
private theorem box30328_5_gram253_run0_eq : (box30328_5_gram252_left.bind (run row30328Orientation.signs 1 0x7150)) = box30328_5_gram253_run0 := by decide +kernel

private theorem box30328_5_gram253_run : box30328_5_gram252_left.bind (run row30328Orientation.signs 1 0x7150) = box30328_5_gram253_run0 :=
  box30328_5_gram253_run0_eq

def box30328_5_gram253 : Tree 12 := .close 1 0x7150
private theorem box30328_5_gram253_checked : box30328_5_gram253.checkToFrom row30328Orientation.signs (fun _ => false) box30328_5_gram252_left = true :=
  Tree.checkToFrom_close_eq box30328_5_gram253_run (by decide +kernel)

private def box30328_5_gram254_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_5_gram252_right.bind (run row30328Orientation.signs 1 0xba75))).map Grid.toRows)
private def box30328_5_gram254_run0 : Option (Grid 12) := box30328_5_gram254_run0Rows.map Grid.ofRows
private theorem box30328_5_gram254_run0_eq : (box30328_5_gram252_right.bind (run row30328Orientation.signs 1 0xba75)) = box30328_5_gram254_run0 := by decide +kernel

private theorem box30328_5_gram254_run : box30328_5_gram252_right.bind (run row30328Orientation.signs 1 0xba75) = box30328_5_gram254_run0 :=
  box30328_5_gram254_run0_eq

private def box30328_5_gram254_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_5_gram254_run0 0 0 0 5 (181320498889141) false).map Grid.toRows)
private def box30328_5_gram254_left : Option (Grid 12) := box30328_5_gram254_leftRows.map Grid.ofRows
private theorem box30328_5_gram254_left_eq : splitChild? row30328Orientation.signs box30328_5_gram254_run0 0 0 0 5 (181320498889141) false = box30328_5_gram254_left := by decide +kernel

private def box30328_5_gram254_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_5_gram254_run0 0 0 0 5 (181320498889141) true).map Grid.toRows)
private def box30328_5_gram254_right : Option (Grid 12) := box30328_5_gram254_rightRows.map Grid.ofRows
private theorem box30328_5_gram254_right_eq : splitChild? row30328Orientation.signs box30328_5_gram254_run0 0 0 0 5 (181320498889141) true = box30328_5_gram254_right := by decide +kernel

private def box30328_5_gram255_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_5_gram254_left.bind (run row30328Orientation.signs 4 0xa152b052b2512150))).map Grid.toRows)
private def box30328_5_gram255_run0 : Option (Grid 12) := box30328_5_gram255_run0Rows.map Grid.ofRows
private theorem box30328_5_gram255_run0_eq : (box30328_5_gram254_left.bind (run row30328Orientation.signs 4 0xa152b052b2512150)) = box30328_5_gram255_run0 := by decide +kernel

private theorem box30328_5_gram255_run : box30328_5_gram254_left.bind (run row30328Orientation.signs 4 0xa152b052b2512150) = box30328_5_gram255_run0 :=
  box30328_5_gram255_run0_eq

private def box30328_5_gram255_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_5_gram255_run0 0 0 0 7 (134169114948800) false).map Grid.toRows)
private def box30328_5_gram255_left : Option (Grid 12) := box30328_5_gram255_leftRows.map Grid.ofRows
private theorem box30328_5_gram255_left_eq : splitChild? row30328Orientation.signs box30328_5_gram255_run0 0 0 0 7 (134169114948800) false = box30328_5_gram255_left := by decide +kernel

private def box30328_5_gram255_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_5_gram255_run0 0 0 0 7 (134169114948800) true).map Grid.toRows)
private def box30328_5_gram255_right : Option (Grid 12) := box30328_5_gram255_rightRows.map Grid.ofRows
private theorem box30328_5_gram255_right_eq : splitChild? row30328Orientation.signs box30328_5_gram255_run0 0 0 0 7 (134169114948800) true = box30328_5_gram255_right := by decide +kernel

private def box30328_5_gram256_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_5_gram255_left.bind (run row30328Orientation.signs 5 0x71303120a372327072a0))).map Grid.toRows)
private def box30328_5_gram256_run0 : Option (Grid 12) := box30328_5_gram256_run0Rows.map Grid.ofRows
private theorem box30328_5_gram256_run0_eq : (box30328_5_gram255_left.bind (run row30328Orientation.signs 5 0x71303120a372327072a0)) = box30328_5_gram256_run0 := by decide +kernel

private theorem box30328_5_gram256_run : box30328_5_gram255_left.bind (run row30328Orientation.signs 5 0x71303120a372327072a0) = box30328_5_gram256_run0 :=
  box30328_5_gram256_run0_eq

private def box30328_5_gram256_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_5_gram256_run0 0 0 5 7 (-136654405605973) false).map Grid.toRows)
private def box30328_5_gram256_left : Option (Grid 12) := box30328_5_gram256_leftRows.map Grid.ofRows
private theorem box30328_5_gram256_left_eq : splitChild? row30328Orientation.signs box30328_5_gram256_run0 0 0 5 7 (-136654405605973) false = box30328_5_gram256_left := by decide +kernel

private def box30328_5_gram256_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_5_gram256_run0 0 0 5 7 (-136654405605973) true).map Grid.toRows)
private def box30328_5_gram256_right : Option (Grid 12) := box30328_5_gram256_rightRows.map Grid.ofRows
private theorem box30328_5_gram256_right_eq : splitChild? row30328Orientation.signs box30328_5_gram256_run0 0 0 5 7 (-136654405605973) true = box30328_5_gram256_right := by decide +kernel

private def box30328_5_gram257_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_5_gram256_left.bind (run row30328Orientation.signs 32 0x63b8a372a2b5b3a2b2a072a032a086708230a8b7a2b5a0b580738753a3726072b052b2a072a032a05310a2b5a372b2a072a032a0317031727130a2b5a0b571a5a3723172b052a1b0b2a032a072b5a0b571a5a372b052b2a072a032a0b0a7a1b5a0b5b0a5ba75))).map Grid.toRows)
private def box30328_5_gram257_run0 : Option (Grid 12) := box30328_5_gram257_run0Rows.map Grid.ofRows
private theorem box30328_5_gram257_run0_eq : (box30328_5_gram256_left.bind (run row30328Orientation.signs 32 0x63b8a372a2b5b3a2b2a072a032a086708230a8b7a2b5a0b580738753a3726072b052b2a072a032a05310a2b5a372b2a072a032a0317031727130a2b5a0b571a5a3723172b052a1b0b2a032a072b5a0b571a5a372b052b2a072a032a0b0a7a1b5a0b5b0a5ba75)) = box30328_5_gram257_run0 := by decide +kernel

private def box30328_5_gram257_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_5_gram257_run0.bind (run row30328Orientation.signs 19 0x63b8a372a2b5b3a2b2a072a032a086708230a8b7a2b5a0b580738753a3726072b052b2a072a0))).map Grid.toRows)
private def box30328_5_gram257_run32 : Option (Grid 12) := box30328_5_gram257_run32Rows.map Grid.ofRows
private theorem box30328_5_gram257_run32_eq : (box30328_5_gram257_run0.bind (run row30328Orientation.signs 19 0x63b8a372a2b5b3a2b2a072a032a086708230a8b7a2b5a0b580738753a3726072b052b2a072a0)) = box30328_5_gram257_run32 := by decide +kernel

private theorem box30328_5_gram257_run : box30328_5_gram256_left.bind (run row30328Orientation.signs 51 0x63b8a372a2b5b3a2b2a072a032a086708230a8b7a2b5a0b580738753a3726072b052b2a072a032a05310a2b5a372b2a072a032a0317031727130a2b5a0b571a5a3723172b052a1b0b2a032a072b5a0b571a5a372b052b2a072a032a0b0a7a1b5a0b5b0a5ba75) = box30328_5_gram257_run32 :=
  run_from_eq row30328Orientation.signs 32 19 0x63b8a372a2b5b3a2b2a072a032a086708230a8b7a2b5a0b580738753a3726072b052b2a072a032a05310a2b5a372b2a072a032a0317031727130a2b5a0b571a5a3723172b052a1b0b2a032a072b5a0b571a5a372b052b2a072a032a0b0a7a1b5a0b5b0a5ba75 box30328_5_gram257_run0_eq (box30328_5_gram257_run32_eq)

private def box30328_5_gram257_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_5_gram257_run32 0 0 0 5 (169532652904056) false).map Grid.toRows)
private def box30328_5_gram257_left : Option (Grid 12) := box30328_5_gram257_leftRows.map Grid.ofRows
private theorem box30328_5_gram257_left_eq : splitChild? row30328Orientation.signs box30328_5_gram257_run32 0 0 0 5 (169532652904056) false = box30328_5_gram257_left := by decide +kernel

private def box30328_5_gram257_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_5_gram257_run32 0 0 0 5 (169532652904056) true).map Grid.toRows)
private def box30328_5_gram257_right : Option (Grid 12) := box30328_5_gram257_rightRows.map Grid.ofRows
private theorem box30328_5_gram257_right_eq : splitChild? row30328Orientation.signs box30328_5_gram257_run32 0 0 0 5 (169532652904056) true = box30328_5_gram257_right := by decide +kernel

private def box30328_5_gram258_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_5_gram257_left.bind (run row30328Orientation.signs 32 0x853232a082b6537632766385658372638653a25353826572a3726372653232a063b882b6a2b5a0b5a372b05286a0b3a0b2a072a032a0a2b5a8538253a672a372b2a072a032a0a8b7a0b5807387536372b05265205310))).map Grid.toRows)
private def box30328_5_gram258_run0 : Option (Grid 12) := box30328_5_gram258_run0Rows.map Grid.ofRows
private theorem box30328_5_gram258_run0_eq : (box30328_5_gram257_left.bind (run row30328Orientation.signs 32 0x853232a082b6537632766385658372638653a25353826572a3726372653232a063b882b6a2b5a0b5a372b05286a0b3a0b2a072a032a0a2b5a8538253a672a372b2a072a032a0a8b7a0b5807387536372b05265205310)) = box30328_5_gram258_run0 := by decide +kernel

private def box30328_5_gram258_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_5_gram258_run0.bind (run row30328Orientation.signs 11 0x853232a082b6537632766385658372638653a2535382))).map Grid.toRows)
private def box30328_5_gram258_run32 : Option (Grid 12) := box30328_5_gram258_run32Rows.map Grid.ofRows
private theorem box30328_5_gram258_run32_eq : (box30328_5_gram258_run0.bind (run row30328Orientation.signs 11 0x853232a082b6537632766385658372638653a2535382)) = box30328_5_gram258_run32 := by decide +kernel

private theorem box30328_5_gram258_run : box30328_5_gram257_left.bind (run row30328Orientation.signs 43 0x853232a082b6537632766385658372638653a25353826572a3726372653232a063b882b6a2b5a0b5a372b05286a0b3a0b2a072a032a0a2b5a8538253a672a372b2a072a032a0a8b7a0b5807387536372b05265205310) = box30328_5_gram258_run32 :=
  run_from_eq row30328Orientation.signs 32 11 0x853232a082b6537632766385658372638653a25353826572a3726372653232a063b882b6a2b5a0b5a372b05286a0b3a0b2a072a032a0a2b5a8538253a672a372b2a072a032a0a8b7a0b5807387536372b05265205310 box30328_5_gram258_run0_eq (box30328_5_gram258_run32_eq)

def box30328_5_gram258 : Tree 12 := .close 43 0x853232a082b6537632766385658372638653a25353826572a3726372653232a063b882b6a2b5a0b5a372b05286a0b3a0b2a072a032a0a2b5a8538253a672a372b2a072a032a0a8b7a0b5807387536372b05265205310
private theorem box30328_5_gram258_checked : box30328_5_gram258.checkToFrom row30328Orientation.signs (fun _ => false) box30328_5_gram257_left = true :=
  Tree.checkToFrom_close_eq box30328_5_gram258_run (by decide +kernel)

private def box30328_5_gram259_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_5_gram257_right.bind (run row30328Orientation.signs 27 0x60b880b68673807363728762b05286a0b2a032a063b882b6a0b5b0a586738073a85387538253b3a2a672a3726372607232a072505310))).map Grid.toRows)
private def box30328_5_gram259_run0 : Option (Grid 12) := box30328_5_gram259_run0Rows.map Grid.ofRows
private theorem box30328_5_gram259_run0_eq : (box30328_5_gram257_right.bind (run row30328Orientation.signs 27 0x60b880b68673807363728762b05286a0b2a032a063b882b6a0b5b0a586738073a85387538253b3a2a672a3726372607232a072505310)) = box30328_5_gram259_run0 := by decide +kernel

private theorem box30328_5_gram259_run : box30328_5_gram257_right.bind (run row30328Orientation.signs 27 0x60b880b68673807363728762b05286a0b2a032a063b882b6a0b5b0a586738073a85387538253b3a2a672a3726372607232a072505310) = box30328_5_gram259_run0 :=
  box30328_5_gram259_run0_eq

def box30328_5_gram259 : Tree 12 := .close 27 0x60b880b68673807363728762b05286a0b2a032a063b882b6a0b5b0a586738073a85387538253b3a2a672a3726372607232a072505310
private theorem box30328_5_gram259_checked : box30328_5_gram259.checkToFrom row30328Orientation.signs (fun _ => false) box30328_5_gram257_right = true :=
  Tree.checkToFrom_close_eq box30328_5_gram259_run (by decide +kernel)

def box30328_5_gram257 : Tree 12 := .split 51 0x63b8a372a2b5b3a2b2a072a032a086708230a8b7a2b5a0b580738753a3726072b052b2a072a032a05310a2b5a372b2a072a032a0317031727130a2b5a0b571a5a3723172b052a1b0b2a032a072b5a0b571a5a372b052b2a072a032a0b0a7a1b5a0b5b0a5ba75 0 5 (169532652904056) box30328_5_gram258 box30328_5_gram259
private theorem box30328_5_gram257_checked : box30328_5_gram257.checkToFrom row30328Orientation.signs (fun _ => false) box30328_5_gram256_left = true :=
  Tree.checkToFrom_split_eq box30328_5_gram257_run box30328_5_gram257_left_eq box30328_5_gram257_right_eq box30328_5_gram258_checked box30328_5_gram259_checked

private def box30328_5_gram260_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_5_gram256_right.bind (run row30328Orientation.signs 32 0x76535382653232a063b8a3b753b782b6a2b5b2758673726382536372a05172a032a0b31063b8a3b7a2b5b1a5a1758673b0736372b052b271a05172a032a07130b310531063b8a2b572b5a0b5b1a571a5a175a372b052b27172a032a08670317082307130b310a0b5b1a571a5b0a5a1723172b0526052b27172a032a0713072b5a0b571a5a372a1723172b052b2a072a032a07130a0b571a5a372a1723172b052b2a072a032a0713065203120a0b571a5b0a58073a372a172b0526052b2a072a032a065b7b3a7b0a787b5a0b571a5b0a5ba75))).map Grid.toRows)
private def box30328_5_gram260_run0 : Option (Grid 12) := box30328_5_gram260_run0Rows.map Grid.ofRows
private theorem box30328_5_gram260_run0_eq : (box30328_5_gram256_right.bind (run row30328Orientation.signs 32 0x76535382653232a063b8a3b753b782b6a2b5b2758673726382536372a05172a032a0b31063b8a3b7a2b5b1a5a1758673b0736372b052b271a05172a032a07130b310531063b8a2b572b5a0b5b1a571a5a175a372b052b27172a032a08670317082307130b310a0b5b1a571a5b0a5a1723172b0526052b27172a032a0713072b5a0b571a5a372a1723172b052b2a072a032a07130a0b571a5a372a1723172b052b2a072a032a0713065203120a0b571a5b0a58073a372a172b0526052b2a072a032a065b7b3a7b0a787b5a0b571a5b0a5ba75)) = box30328_5_gram260_run0 := by decide +kernel

private def box30328_5_gram260_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_5_gram260_run0.bind (run row30328Orientation.signs 32 0x76535382653232a063b8a3b753b782b6a2b5b2758673726382536372a05172a032a0b31063b8a3b7a2b5b1a5a1758673b0736372b052b271a05172a032a07130b310531063b8a2b572b5a0b5b1a571a5a175a372b052b27172a032a08670317082307130b310a0b5b1a571a5b0a5a1723172b0526052b27172a032a0713072b5a0b571a5a372a1723172b052b2a072a032a0))).map Grid.toRows)
private def box30328_5_gram260_run32 : Option (Grid 12) := box30328_5_gram260_run32Rows.map Grid.ofRows
private theorem box30328_5_gram260_run32_eq : (box30328_5_gram260_run0.bind (run row30328Orientation.signs 32 0x76535382653232a063b8a3b753b782b6a2b5b2758673726382536372a05172a032a0b31063b8a3b7a2b5b1a5a1758673b0736372b052b271a05172a032a07130b310531063b8a2b572b5a0b5b1a571a5a175a372b052b27172a032a08670317082307130b310a0b5b1a571a5b0a5a1723172b0526052b27172a032a0713072b5a0b571a5a372a1723172b052b2a072a032a0)) = box30328_5_gram260_run32 := by decide +kernel

private def box30328_5_gram260_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_5_gram260_run32.bind (run row30328Orientation.signs 32 0x76535382653232a063b8a3b753b782b6a2b5b2758673726382536372a05172a032a0b31063b8a3b7a2b5b1a5a1758673b0736372b052b271a05172a032a07130b310531063b8a2b572b5a0b5b1a571a5a175))).map Grid.toRows)
private def box30328_5_gram260_run64 : Option (Grid 12) := box30328_5_gram260_run64Rows.map Grid.ofRows
private theorem box30328_5_gram260_run64_eq : (box30328_5_gram260_run32.bind (run row30328Orientation.signs 32 0x76535382653232a063b8a3b753b782b6a2b5b2758673726382536372a05172a032a0b31063b8a3b7a2b5b1a5a1758673b0736372b052b271a05172a032a07130b310531063b8a2b572b5a0b5b1a571a5a175)) = box30328_5_gram260_run64 := by decide +kernel

private def box30328_5_gram260_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_5_gram260_run64.bind (run row30328Orientation.signs 9 0x76535382653232a063b8a3b753b782b6a2b5))).map Grid.toRows)
private def box30328_5_gram260_run96 : Option (Grid 12) := box30328_5_gram260_run96Rows.map Grid.ofRows
private theorem box30328_5_gram260_run96_eq : (box30328_5_gram260_run64.bind (run row30328Orientation.signs 9 0x76535382653232a063b8a3b753b782b6a2b5)) = box30328_5_gram260_run96 := by decide +kernel

private theorem box30328_5_gram260_run : box30328_5_gram256_right.bind (run row30328Orientation.signs 105 0x76535382653232a063b8a3b753b782b6a2b5b2758673726382536372a05172a032a0b31063b8a3b7a2b5b1a5a1758673b0736372b052b271a05172a032a07130b310531063b8a2b572b5a0b5b1a571a5a175a372b052b27172a032a08670317082307130b310a0b5b1a571a5b0a5a1723172b0526052b27172a032a0713072b5a0b571a5a372a1723172b052b2a072a032a07130a0b571a5a372a1723172b052b2a072a032a0713065203120a0b571a5b0a58073a372a172b0526052b2a072a032a065b7b3a7b0a787b5a0b571a5b0a5ba75) = box30328_5_gram260_run96 :=
  run_from_eq row30328Orientation.signs 32 73 0x76535382653232a063b8a3b753b782b6a2b5b2758673726382536372a05172a032a0b31063b8a3b7a2b5b1a5a1758673b0736372b052b271a05172a032a07130b310531063b8a2b572b5a0b5b1a571a5a175a372b052b27172a032a08670317082307130b310a0b5b1a571a5b0a5a1723172b0526052b27172a032a0713072b5a0b571a5a372a1723172b052b2a072a032a07130a0b571a5a372a1723172b052b2a072a032a0713065203120a0b571a5b0a58073a372a172b0526052b2a072a032a065b7b3a7b0a787b5a0b571a5b0a5ba75 box30328_5_gram260_run0_eq (run_from_eq row30328Orientation.signs 32 41 0x76535382653232a063b8a3b753b782b6a2b5b2758673726382536372a05172a032a0b31063b8a3b7a2b5b1a5a1758673b0736372b052b271a05172a032a07130b310531063b8a2b572b5a0b5b1a571a5a175a372b052b27172a032a08670317082307130b310a0b5b1a571a5b0a5a1723172b0526052b27172a032a0713072b5a0b571a5a372a1723172b052b2a072a032a0 box30328_5_gram260_run32_eq (run_from_eq row30328Orientation.signs 32 9 0x76535382653232a063b8a3b753b782b6a2b5b2758673726382536372a05172a032a0b31063b8a3b7a2b5b1a5a1758673b0736372b052b271a05172a032a07130b310531063b8a2b572b5a0b5b1a571a5a175 box30328_5_gram260_run64_eq (box30328_5_gram260_run96_eq)))

def box30328_5_gram260 : Tree 12 := .close 105 0x76535382653232a063b8a3b753b782b6a2b5b2758673726382536372a05172a032a0b31063b8a3b7a2b5b1a5a1758673b0736372b052b271a05172a032a07130b310531063b8a2b572b5a0b5b1a571a5a175a372b052b27172a032a08670317082307130b310a0b5b1a571a5b0a5a1723172b0526052b27172a032a0713072b5a0b571a5a372a1723172b052b2a072a032a07130a0b571a5a372a1723172b052b2a072a032a0713065203120a0b571a5b0a58073a372a172b0526052b2a072a032a065b7b3a7b0a787b5a0b571a5b0a5ba75
private theorem box30328_5_gram260_checked : box30328_5_gram260.checkToFrom row30328Orientation.signs (fun _ => false) box30328_5_gram256_right = true :=
  Tree.checkToFrom_close_eq box30328_5_gram260_run (by decide +kernel)

def box30328_5_gram256 : Tree 12 := .split 5 0x71303120a372327072a0 5 7 (-136654405605973) box30328_5_gram257 box30328_5_gram260
private theorem box30328_5_gram256_checked : box30328_5_gram256.checkToFrom row30328Orientation.signs (fun _ => false) box30328_5_gram255_left = true :=
  Tree.checkToFrom_split_eq box30328_5_gram256_run box30328_5_gram256_left_eq box30328_5_gram256_right_eq box30328_5_gram257_checked box30328_5_gram260_checked

private def box30328_5_gram261_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_5_gram255_right.bind (run row30328Orientation.signs 32 0x82b7b2867286827672638753825353828672873253a072a032a0873063b882b68253a372b352b271a05186a053a072a032a0a830a853a3726372a17280526052a05165a053a072a032a082b671a58253a6726572a372a1726052b271a05186a065a053a072a032a071a5a873a853a6726572a372a1726052a05165a053a072a032a082306572a372a1726052a05165a072a032a07130531071a56572a372a17231726052a05172a032a0713071a56572a372a1723172a05172a032a0713071a5a372a1723172a05172a032a07130652071a531a2a372a172a072605272a032707130712031a26572a372a172a07272a032a0a3707130a12071203120a0b5b0a5b075a0738073327072507230))).map Grid.toRows)
private def box30328_5_gram261_run0 : Option (Grid 12) := box30328_5_gram261_run0Rows.map Grid.ofRows
private theorem box30328_5_gram261_run0_eq : (box30328_5_gram255_right.bind (run row30328Orientation.signs 32 0x82b7b2867286827672638753825353828672873253a072a032a0873063b882b68253a372b352b271a05186a053a072a032a0a830a853a3726372a17280526052a05165a053a072a032a082b671a58253a6726572a372a1726052b271a05186a065a053a072a032a071a5a873a853a6726572a372a1726052a05165a053a072a032a082306572a372a1726052a05165a072a032a07130531071a56572a372a17231726052a05172a032a0713071a56572a372a1723172a05172a032a0713071a5a372a1723172a05172a032a07130652071a531a2a372a172a072605272a032707130712031a26572a372a172a07272a032a0a3707130a12071203120a0b5b0a5b075a0738073327072507230)) = box30328_5_gram261_run0 := by decide +kernel

private def box30328_5_gram261_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_5_gram261_run0.bind (run row30328Orientation.signs 32 0x82b7b2867286827672638753825353828672873253a072a032a0873063b882b68253a372b352b271a05186a053a072a032a0a830a853a3726372a17280526052a05165a053a072a032a082b671a58253a6726572a372a1726052b271a05186a065a053a072a032a071a5a873a853a6726572a372a1726052a05165a053a072a032a082306572a372a1726052a05165a072a032a07130531071a56572a372a17231726052a05172a032a0713071a56572a372a1723172a05172a032a0713071a5a372a1723172a05172a032a0))).map Grid.toRows)
private def box30328_5_gram261_run32 : Option (Grid 12) := box30328_5_gram261_run32Rows.map Grid.ofRows
private theorem box30328_5_gram261_run32_eq : (box30328_5_gram261_run0.bind (run row30328Orientation.signs 32 0x82b7b2867286827672638753825353828672873253a072a032a0873063b882b68253a372b352b271a05186a053a072a032a0a830a853a3726372a17280526052a05165a053a072a032a082b671a58253a6726572a372a1726052b271a05186a065a053a072a032a071a5a873a853a6726572a372a1726052a05165a053a072a032a082306572a372a1726052a05165a072a032a07130531071a56572a372a17231726052a05172a032a0713071a56572a372a1723172a05172a032a0713071a5a372a1723172a05172a032a0)) = box30328_5_gram261_run32 := by decide +kernel

private def box30328_5_gram261_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_5_gram261_run32.bind (run row30328Orientation.signs 32 0x82b7b2867286827672638753825353828672873253a072a032a0873063b882b68253a372b352b271a05186a053a072a032a0a830a853a3726372a17280526052a05165a053a072a032a082b671a58253a6726572a372a1726052b271a05186a065a053a072a032a071a5a873a853a6726572a372a1726052a05165a053a072a032a082306572a372a1726052))).map Grid.toRows)
private def box30328_5_gram261_run64 : Option (Grid 12) := box30328_5_gram261_run64Rows.map Grid.ofRows
private theorem box30328_5_gram261_run64_eq : (box30328_5_gram261_run32.bind (run row30328Orientation.signs 32 0x82b7b2867286827672638753825353828672873253a072a032a0873063b882b68253a372b352b271a05186a053a072a032a0a830a853a3726372a17280526052a05165a053a072a032a082b671a58253a6726572a372a1726052b271a05186a065a053a072a032a071a5a873a853a6726572a372a1726052a05165a053a072a032a082306572a372a1726052)) = box30328_5_gram261_run64 := by decide +kernel

private def box30328_5_gram261_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_5_gram261_run64.bind (run row30328Orientation.signs 32 0x82b7b2867286827672638753825353828672873253a072a032a0873063b882b68253a372b352b271a05186a053a072a032a0a830a853a3726372a17280526052a05165a053a072a032a082b6))).map Grid.toRows)
private def box30328_5_gram261_run96 : Option (Grid 12) := box30328_5_gram261_run96Rows.map Grid.ofRows
private theorem box30328_5_gram261_run96_eq : (box30328_5_gram261_run64.bind (run row30328Orientation.signs 32 0x82b7b2867286827672638753825353828672873253a072a032a0873063b882b68253a372b352b271a05186a053a072a032a0a830a853a3726372a17280526052a05165a053a072a032a082b6)) = box30328_5_gram261_run96 := by decide +kernel

private def box30328_5_gram261_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_5_gram261_run96.bind (run row30328Orientation.signs 6 0x82b7b2867286827672638753))).map Grid.toRows)
private def box30328_5_gram261_run128 : Option (Grid 12) := box30328_5_gram261_run128Rows.map Grid.ofRows
private theorem box30328_5_gram261_run128_eq : (box30328_5_gram261_run96.bind (run row30328Orientation.signs 6 0x82b7b2867286827672638753)) = box30328_5_gram261_run128 := by decide +kernel

private theorem box30328_5_gram261_run : box30328_5_gram255_right.bind (run row30328Orientation.signs 134 0x82b7b2867286827672638753825353828672873253a072a032a0873063b882b68253a372b352b271a05186a053a072a032a0a830a853a3726372a17280526052a05165a053a072a032a082b671a58253a6726572a372a1726052b271a05186a065a053a072a032a071a5a873a853a6726572a372a1726052a05165a053a072a032a082306572a372a1726052a05165a072a032a07130531071a56572a372a17231726052a05172a032a0713071a56572a372a1723172a05172a032a0713071a5a372a1723172a05172a032a07130652071a531a2a372a172a072605272a032707130712031a26572a372a172a07272a032a0a3707130a12071203120a0b5b0a5b075a0738073327072507230) = box30328_5_gram261_run128 :=
  run_from_eq row30328Orientation.signs 32 102 0x82b7b2867286827672638753825353828672873253a072a032a0873063b882b68253a372b352b271a05186a053a072a032a0a830a853a3726372a17280526052a05165a053a072a032a082b671a58253a6726572a372a1726052b271a05186a065a053a072a032a071a5a873a853a6726572a372a1726052a05165a053a072a032a082306572a372a1726052a05165a072a032a07130531071a56572a372a17231726052a05172a032a0713071a56572a372a1723172a05172a032a0713071a5a372a1723172a05172a032a07130652071a531a2a372a172a072605272a032707130712031a26572a372a172a07272a032a0a3707130a12071203120a0b5b0a5b075a0738073327072507230 box30328_5_gram261_run0_eq (run_from_eq row30328Orientation.signs 32 70 0x82b7b2867286827672638753825353828672873253a072a032a0873063b882b68253a372b352b271a05186a053a072a032a0a830a853a3726372a17280526052a05165a053a072a032a082b671a58253a6726572a372a1726052b271a05186a065a053a072a032a071a5a873a853a6726572a372a1726052a05165a053a072a032a082306572a372a1726052a05165a072a032a07130531071a56572a372a17231726052a05172a032a0713071a56572a372a1723172a05172a032a0713071a5a372a1723172a05172a032a0 box30328_5_gram261_run32_eq (run_from_eq row30328Orientation.signs 32 38 0x82b7b2867286827672638753825353828672873253a072a032a0873063b882b68253a372b352b271a05186a053a072a032a0a830a853a3726372a17280526052a05165a053a072a032a082b671a58253a6726572a372a1726052b271a05186a065a053a072a032a071a5a873a853a6726572a372a1726052a05165a053a072a032a082306572a372a1726052 box30328_5_gram261_run64_eq (run_from_eq row30328Orientation.signs 32 6 0x82b7b2867286827672638753825353828672873253a072a032a0873063b882b68253a372b352b271a05186a053a072a032a0a830a853a3726372a17280526052a05165a053a072a032a082b6 box30328_5_gram261_run96_eq (box30328_5_gram261_run128_eq))))

def box30328_5_gram261 : Tree 12 := .close 134 0x82b7b2867286827672638753825353828672873253a072a032a0873063b882b68253a372b352b271a05186a053a072a032a0a830a853a3726372a17280526052a05165a053a072a032a082b671a58253a6726572a372a1726052b271a05186a065a053a072a032a071a5a873a853a6726572a372a1726052a05165a053a072a032a082306572a372a1726052a05165a072a032a07130531071a56572a372a17231726052a05172a032a0713071a56572a372a1723172a05172a032a0713071a5a372a1723172a05172a032a07130652071a531a2a372a172a072605272a032707130712031a26572a372a172a07272a032a0a3707130a12071203120a0b5b0a5b075a0738073327072507230
private theorem box30328_5_gram261_checked : box30328_5_gram261.checkToFrom row30328Orientation.signs (fun _ => false) box30328_5_gram255_right = true :=
  Tree.checkToFrom_close_eq box30328_5_gram261_run (by decide +kernel)

def box30328_5_gram255 : Tree 12 := .split 4 0xa152b052b2512150 0 7 (134169114948800) box30328_5_gram256 box30328_5_gram261
private theorem box30328_5_gram255_checked : box30328_5_gram255.checkToFrom row30328Orientation.signs (fun _ => false) box30328_5_gram254_left = true :=
  Tree.checkToFrom_split_eq box30328_5_gram255_run box30328_5_gram255_left_eq box30328_5_gram255_right_eq box30328_5_gram256_checked box30328_5_gram261_checked

private def box30328_5_gram262_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_5_gram254_right.bind (run row30328Orientation.signs 2 0xa0522150))).map Grid.toRows)
private def box30328_5_gram262_run0 : Option (Grid 12) := box30328_5_gram262_run0Rows.map Grid.ofRows
private theorem box30328_5_gram262_run0_eq : (box30328_5_gram254_right.bind (run row30328Orientation.signs 2 0xa0522150)) = box30328_5_gram262_run0 := by decide +kernel

private theorem box30328_5_gram262_run : box30328_5_gram254_right.bind (run row30328Orientation.signs 2 0xa0522150) = box30328_5_gram262_run0 :=
  box30328_5_gram262_run0_eq

private def box30328_5_gram262_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_5_gram262_run0 0 0 0 7 (134169114948800) false).map Grid.toRows)
private def box30328_5_gram262_left : Option (Grid 12) := box30328_5_gram262_leftRows.map Grid.ofRows
private theorem box30328_5_gram262_left_eq : splitChild? row30328Orientation.signs box30328_5_gram262_run0 0 0 0 7 (134169114948800) false = box30328_5_gram262_left := by decide +kernel

private def box30328_5_gram262_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_5_gram262_run0 0 0 0 7 (134169114948800) true).map Grid.toRows)
private def box30328_5_gram262_right : Option (Grid 12) := box30328_5_gram262_rightRows.map Grid.ofRows
private theorem box30328_5_gram262_right_eq : splitChild? row30328Orientation.signs box30328_5_gram262_run0 0 0 0 7 (134169114948800) true = box30328_5_gram262_right := by decide +kernel

private def box30328_5_gram263_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_5_gram262_left.bind (run row30328Orientation.signs 32 0xa0b5b0a5a37231726072b052b27172a032a07130a0b5b0a5a3723172b052b27172a032a07130a0b5b0a5a3723172b052b27172a032a07130a0b571a5a372a1723172b052b27172a032a07130a0b571a5b0a5a372a1723172b052b27172a032a07130a0b571a5a372a1723172b052b27172a032a071303120a0b571a5b0a5a372a17232a07130312071a5a372a13232a0b07631a2a372607272a032a0a370))).map Grid.toRows)
private def box30328_5_gram263_run0 : Option (Grid 12) := box30328_5_gram263_run0Rows.map Grid.ofRows
private theorem box30328_5_gram263_run0_eq : (box30328_5_gram262_left.bind (run row30328Orientation.signs 32 0xa0b5b0a5a37231726072b052b27172a032a07130a0b5b0a5a3723172b052b27172a032a07130a0b5b0a5a3723172b052b27172a032a07130a0b571a5a372a1723172b052b27172a032a07130a0b571a5b0a5a372a1723172b052b27172a032a07130a0b571a5a372a1723172b052b27172a032a071303120a0b571a5b0a5a372a17232a07130312071a5a372a13232a0b07631a2a372607272a032a0a370)) = box30328_5_gram263_run0 := by decide +kernel

private def box30328_5_gram263_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_5_gram263_run0.bind (run row30328Orientation.signs 32 0xa0b5b0a5a37231726072b052b27172a032a07130a0b5b0a5a3723172b052b27172a032a07130a0b5b0a5a3723172b052b27172a032a07130a0b571a5a372a1723172b052b27172a032a07130a0b571a5b0a5a372a1723172b052b27172a0))).map Grid.toRows)
private def box30328_5_gram263_run32 : Option (Grid 12) := box30328_5_gram263_run32Rows.map Grid.ofRows
private theorem box30328_5_gram263_run32_eq : (box30328_5_gram263_run0.bind (run row30328Orientation.signs 32 0xa0b5b0a5a37231726072b052b27172a032a07130a0b5b0a5a3723172b052b27172a032a07130a0b5b0a5a3723172b052b27172a032a07130a0b571a5a372a1723172b052b27172a032a07130a0b571a5b0a5a372a1723172b052b27172a0)) = box30328_5_gram263_run32 := by decide +kernel

private def box30328_5_gram263_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_5_gram263_run32.bind (run row30328Orientation.signs 15 0xa0b5b0a5a37231726072b052b27172a032a07130a0b5b0a5a3723172b052))).map Grid.toRows)
private def box30328_5_gram263_run64 : Option (Grid 12) := box30328_5_gram263_run64Rows.map Grid.ofRows
private theorem box30328_5_gram263_run64_eq : (box30328_5_gram263_run32.bind (run row30328Orientation.signs 15 0xa0b5b0a5a37231726072b052b27172a032a07130a0b5b0a5a3723172b052)) = box30328_5_gram263_run64 := by decide +kernel

private theorem box30328_5_gram263_run : box30328_5_gram262_left.bind (run row30328Orientation.signs 79 0xa0b5b0a5a37231726072b052b27172a032a07130a0b5b0a5a3723172b052b27172a032a07130a0b5b0a5a3723172b052b27172a032a07130a0b571a5a372a1723172b052b27172a032a07130a0b571a5b0a5a372a1723172b052b27172a032a07130a0b571a5a372a1723172b052b27172a032a071303120a0b571a5b0a5a372a17232a07130312071a5a372a13232a0b07631a2a372607272a032a0a370) = box30328_5_gram263_run64 :=
  run_from_eq row30328Orientation.signs 32 47 0xa0b5b0a5a37231726072b052b27172a032a07130a0b5b0a5a3723172b052b27172a032a07130a0b5b0a5a3723172b052b27172a032a07130a0b571a5a372a1723172b052b27172a032a07130a0b571a5b0a5a372a1723172b052b27172a032a07130a0b571a5a372a1723172b052b27172a032a071303120a0b571a5b0a5a372a17232a07130312071a5a372a13232a0b07631a2a372607272a032a0a370 box30328_5_gram263_run0_eq (run_from_eq row30328Orientation.signs 32 15 0xa0b5b0a5a37231726072b052b27172a032a07130a0b5b0a5a3723172b052b27172a032a07130a0b5b0a5a3723172b052b27172a032a07130a0b571a5a372a1723172b052b27172a032a07130a0b571a5b0a5a372a1723172b052b27172a0 box30328_5_gram263_run32_eq (box30328_5_gram263_run64_eq))

private def box30328_5_gram263_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_5_gram263_run64 0 0 5 7 (-136654405605973) false).map Grid.toRows)
private def box30328_5_gram263_left : Option (Grid 12) := box30328_5_gram263_leftRows.map Grid.ofRows
private theorem box30328_5_gram263_left_eq : splitChild? row30328Orientation.signs box30328_5_gram263_run64 0 0 5 7 (-136654405605973) false = box30328_5_gram263_left := by decide +kernel

private def box30328_5_gram263_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_5_gram263_run64 0 0 5 7 (-136654405605973) true).map Grid.toRows)
private def box30328_5_gram263_right : Option (Grid 12) := box30328_5_gram263_rightRows.map Grid.ofRows
private theorem box30328_5_gram263_right_eq : splitChild? row30328Orientation.signs box30328_5_gram263_run64 0 0 5 7 (-136654405605973) true = box30328_5_gram263_right := by decide +kernel

private def box30328_5_gram264_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_5_gram263_left.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_5_gram264_run0 : Option (Grid 12) := box30328_5_gram264_run0Rows.map Grid.ofRows
private theorem box30328_5_gram264_run0_eq : (box30328_5_gram263_left.bind (run row30328Orientation.signs 1 0x7150)) = box30328_5_gram264_run0 := by decide +kernel

private theorem box30328_5_gram264_run : box30328_5_gram263_left.bind (run row30328Orientation.signs 1 0x7150) = box30328_5_gram264_run0 :=
  box30328_5_gram264_run0_eq

def box30328_5_gram264 : Tree 12 := .close 1 0x7150
private theorem box30328_5_gram264_checked : box30328_5_gram264.checkToFrom row30328Orientation.signs (fun _ => false) box30328_5_gram263_left = true :=
  Tree.checkToFrom_close_eq box30328_5_gram264_run (by decide +kernel)

private def box30328_5_gram265_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_5_gram263_right.bind (run row30328Orientation.signs 32 0x20a8a8b782b680b6b086a086a2b5a8758765b265807360738653b0a2a672637287626052a832a632653287b0b2a082a072a032a0531063b8a8b782b6a2b572b5a0b5b0a586738073a853b3a2a3726372b05287b0b2a072a032a03170531063b865b7b3a7b0a7b376a2b572b5a0b571a5b0a5ba758675a3726372a1723172b052b27172a032a071306520))).map Grid.toRows)
private def box30328_5_gram265_run0 : Option (Grid 12) := box30328_5_gram265_run0Rows.map Grid.ofRows
private theorem box30328_5_gram265_run0_eq : (box30328_5_gram263_right.bind (run row30328Orientation.signs 32 0x20a8a8b782b680b6b086a086a2b5a8758765b265807360738653b0a2a672637287626052a832a632653287b0b2a082a072a032a0531063b8a8b782b6a2b572b5a0b5b0a586738073a853b3a2a3726372b05287b0b2a072a032a03170531063b865b7b3a7b0a7b376a2b572b5a0b571a5b0a5ba758675a3726372a1723172b052b27172a032a071306520)) = box30328_5_gram265_run0 := by decide +kernel

private def box30328_5_gram265_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_5_gram265_run0.bind (run row30328Orientation.signs 32 0x20a8a8b782b680b6b086a086a2b5a8758765b265807360738653b0a2a672637287626052a832a632653287b0b2a082a072a032a0531063b8a8b782b6a2b572b5a0b5b0a586738073a853))).map Grid.toRows)
private def box30328_5_gram265_run32 : Option (Grid 12) := box30328_5_gram265_run32Rows.map Grid.ofRows
private theorem box30328_5_gram265_run32_eq : (box30328_5_gram265_run0.bind (run row30328Orientation.signs 32 0x20a8a8b782b680b6b086a086a2b5a8758765b265807360738653b0a2a672637287626052a832a632653287b0b2a082a072a032a0531063b8a8b782b6a2b572b5a0b5b0a586738073a853)) = box30328_5_gram265_run32 := by decide +kernel

private def box30328_5_gram265_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_5_gram265_run32.bind (run row30328Orientation.signs 5 0x20a8a8b782b680b6b086))).map Grid.toRows)
private def box30328_5_gram265_run64 : Option (Grid 12) := box30328_5_gram265_run64Rows.map Grid.ofRows
private theorem box30328_5_gram265_run64_eq : (box30328_5_gram265_run32.bind (run row30328Orientation.signs 5 0x20a8a8b782b680b6b086)) = box30328_5_gram265_run64 := by decide +kernel

private theorem box30328_5_gram265_run : box30328_5_gram263_right.bind (run row30328Orientation.signs 69 0x20a8a8b782b680b6b086a086a2b5a8758765b265807360738653b0a2a672637287626052a832a632653287b0b2a082a072a032a0531063b8a8b782b6a2b572b5a0b5b0a586738073a853b3a2a3726372b05287b0b2a072a032a03170531063b865b7b3a7b0a7b376a2b572b5a0b571a5b0a5ba758675a3726372a1723172b052b27172a032a071306520) = box30328_5_gram265_run64 :=
  run_from_eq row30328Orientation.signs 32 37 0x20a8a8b782b680b6b086a086a2b5a8758765b265807360738653b0a2a672637287626052a832a632653287b0b2a082a072a032a0531063b8a8b782b6a2b572b5a0b5b0a586738073a853b3a2a3726372b05287b0b2a072a032a03170531063b865b7b3a7b0a7b376a2b572b5a0b571a5b0a5ba758675a3726372a1723172b052b27172a032a071306520 box30328_5_gram265_run0_eq (run_from_eq row30328Orientation.signs 32 5 0x20a8a8b782b680b6b086a086a2b5a8758765b265807360738653b0a2a672637287626052a832a632653287b0b2a082a072a032a0531063b8a8b782b6a2b572b5a0b5b0a586738073a853 box30328_5_gram265_run32_eq (box30328_5_gram265_run64_eq))

def box30328_5_gram265 : Tree 12 := .close 69 0x20a8a8b782b680b6b086a086a2b5a8758765b265807360738653b0a2a672637287626052a832a632653287b0b2a082a072a032a0531063b8a8b782b6a2b572b5a0b5b0a586738073a853b3a2a3726372b05287b0b2a072a032a03170531063b865b7b3a7b0a7b376a2b572b5a0b571a5b0a5ba758675a3726372a1723172b052b27172a032a071306520
private theorem box30328_5_gram265_checked : box30328_5_gram265.checkToFrom row30328Orientation.signs (fun _ => false) box30328_5_gram263_right = true :=
  Tree.checkToFrom_close_eq box30328_5_gram265_run (by decide +kernel)

def box30328_5_gram263 : Tree 12 := .split 79 0xa0b5b0a5a37231726072b052b27172a032a07130a0b5b0a5a3723172b052b27172a032a07130a0b5b0a5a3723172b052b27172a032a07130a0b571a5a372a1723172b052b27172a032a07130a0b571a5b0a5a372a1723172b052b27172a032a07130a0b571a5a372a1723172b052b27172a032a071303120a0b571a5b0a5a372a17232a07130312071a5a372a13232a0b07631a2a372607272a032a0a370 5 7 (-136654405605973) box30328_5_gram264 box30328_5_gram265
private theorem box30328_5_gram263_checked : box30328_5_gram263.checkToFrom row30328Orientation.signs (fun _ => false) box30328_5_gram262_left = true :=
  Tree.checkToFrom_split_eq box30328_5_gram263_run box30328_5_gram263_left_eq box30328_5_gram263_right_eq box30328_5_gram264_checked box30328_5_gram265_checked

private def box30328_5_gram266_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_5_gram262_right.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_5_gram266_run0 : Option (Grid 12) := box30328_5_gram266_run0Rows.map Grid.ofRows
private theorem box30328_5_gram266_run0_eq : (box30328_5_gram262_right.bind (run row30328Orientation.signs 1 0x7150)) = box30328_5_gram266_run0 := by decide +kernel

private theorem box30328_5_gram266_run : box30328_5_gram262_right.bind (run row30328Orientation.signs 1 0x7150) = box30328_5_gram266_run0 :=
  box30328_5_gram266_run0_eq

def box30328_5_gram266 : Tree 12 := .close 1 0x7150
private theorem box30328_5_gram266_checked : box30328_5_gram266.checkToFrom row30328Orientation.signs (fun _ => false) box30328_5_gram262_right = true :=
  Tree.checkToFrom_close_eq box30328_5_gram266_run (by decide +kernel)

def box30328_5_gram262 : Tree 12 := .split 2 0xa0522150 0 7 (134169114948800) box30328_5_gram263 box30328_5_gram266
private theorem box30328_5_gram262_checked : box30328_5_gram262.checkToFrom row30328Orientation.signs (fun _ => false) box30328_5_gram254_right = true :=
  Tree.checkToFrom_split_eq box30328_5_gram262_run box30328_5_gram262_left_eq box30328_5_gram262_right_eq box30328_5_gram263_checked box30328_5_gram266_checked

def box30328_5_gram254 : Tree 12 := .split 1 0xba75 0 5 (181320498889141) box30328_5_gram255 box30328_5_gram262
private theorem box30328_5_gram254_checked : box30328_5_gram254.checkToFrom row30328Orientation.signs (fun _ => false) box30328_5_gram252_right = true :=
  Tree.checkToFrom_split_eq box30328_5_gram254_run box30328_5_gram254_left_eq box30328_5_gram254_right_eq box30328_5_gram255_checked box30328_5_gram262_checked

def box30328_5_gram252 : Tree 12 := .split 0 0x0 5 7 (-159401667357086) box30328_5_gram253 box30328_5_gram254
private theorem box30328_5_gram252_checked : box30328_5_gram252.checkToFrom row30328Orientation.signs (fun _ => false) box30328_5_gram251_left = true :=
  Tree.checkToFrom_split_eq box30328_5_gram252_run box30328_5_gram252_left_eq box30328_5_gram252_right_eq box30328_5_gram253_checked box30328_5_gram254_checked

private def box30328_5_gram267_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_5_gram251_right.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_5_gram267_run0 : Option (Grid 12) := box30328_5_gram267_run0Rows.map Grid.ofRows
private theorem box30328_5_gram267_run0_eq : (box30328_5_gram251_right.bind (run row30328Orientation.signs 1 0x7150)) = box30328_5_gram267_run0 := by decide +kernel

private theorem box30328_5_gram267_run : box30328_5_gram251_right.bind (run row30328Orientation.signs 1 0x7150) = box30328_5_gram267_run0 :=
  box30328_5_gram267_run0_eq

def box30328_5_gram267 : Tree 12 := .close 1 0x7150
private theorem box30328_5_gram267_checked : box30328_5_gram267.checkToFrom row30328Orientation.signs (fun _ => false) box30328_5_gram251_right = true :=
  Tree.checkToFrom_close_eq box30328_5_gram267_run (by decide +kernel)

def box30328_5_gram251 : Tree 12 := .split 1 0xa052 0 7 (157744806918971) box30328_5_gram252 box30328_5_gram267
theorem box30328_5_gram251_checked : box30328_5_gram251.checkToFrom row30328Orientation.signs (fun _ => false) box30328_5_gram211_right = true :=
  Tree.checkToFrom_split_eq box30328_5_gram251_run box30328_5_gram251_left_eq box30328_5_gram251_right_eq box30328_5_gram252_checked box30328_5_gram267_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
