module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box04.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box04.Bounds

/-! # Gram checks for row 30328 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_4_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_4_gram80_left.bind (run row30328Orientation.signs 4 0x3120b052a0512150))).map Grid.toRows)
private def box30328_4_gram81_run0 : Option (Grid 12) := box30328_4_gram81_run0Rows.map Grid.ofRows
private theorem box30328_4_gram81_run0_eq : (box30328_4_gram80_left.bind (run row30328Orientation.signs 4 0x3120b052a0512150)) = box30328_4_gram81_run0 := by decide +kernel

private theorem box30328_4_gram81_run : box30328_4_gram80_left.bind (run row30328Orientation.signs 4 0x3120b052a0512150) = box30328_4_gram81_run0 :=
  box30328_4_gram81_run0_eq

private def box30328_4_gram81_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_4_gram81_run0 0 0 0 7 (86612758542120) false).map Grid.toRows)
private def box30328_4_gram81_left : Option (Grid 12) := box30328_4_gram81_leftRows.map Grid.ofRows
private theorem box30328_4_gram81_left_eq : splitChild? row30328Orientation.signs box30328_4_gram81_run0 0 0 0 7 (86612758542120) false = box30328_4_gram81_left := by decide +kernel

private def box30328_4_gram81_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_4_gram81_run0 0 0 0 7 (86612758542120) true).map Grid.toRows)
private def box30328_4_gram81_right : Option (Grid 12) := box30328_4_gram81_rightRows.map Grid.ofRows
private theorem box30328_4_gram81_right_eq : splitChild? row30328Orientation.signs box30328_4_gram81_run0 0 0 0 7 (86612758542120) true = box30328_4_gram81_right := by decide +kernel

private def box30328_4_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_4_gram81_left.bind (run row30328Orientation.signs 6 0x72a0a07272a0a07272a0a072))).map Grid.toRows)
private def box30328_4_gram82_run0 : Option (Grid 12) := box30328_4_gram82_run0Rows.map Grid.ofRows
private theorem box30328_4_gram82_run0_eq : (box30328_4_gram81_left.bind (run row30328Orientation.signs 6 0x72a0a07272a0a07272a0a072)) = box30328_4_gram82_run0 := by decide +kernel

private theorem box30328_4_gram82_run : box30328_4_gram81_left.bind (run row30328Orientation.signs 6 0x72a0a07272a0a07272a0a072) = box30328_4_gram82_run0 :=
  box30328_4_gram82_run0_eq

private def box30328_4_gram82_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_4_gram82_run0 0 0 5 7 (-181870717206320) false).map Grid.toRows)
private def box30328_4_gram82_left : Option (Grid 12) := box30328_4_gram82_leftRows.map Grid.ofRows
private theorem box30328_4_gram82_left_eq : splitChild? row30328Orientation.signs box30328_4_gram82_run0 0 0 5 7 (-181870717206320) false = box30328_4_gram82_left := by decide +kernel

private def box30328_4_gram82_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_4_gram82_run0 0 0 5 7 (-181870717206320) true).map Grid.toRows)
private def box30328_4_gram82_right : Option (Grid 12) := box30328_4_gram82_rightRows.map Grid.ofRows
private theorem box30328_4_gram82_right_eq : splitChild? row30328Orientation.signs box30328_4_gram82_run0 0 0 5 7 (-181870717206320) true = box30328_4_gram82_right := by decide +kernel

private def box30328_4_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_4_gram82_left.bind (run row30328Orientation.signs 32 0x618771968194918487b3865397a2987263729172617276b097a0b3a072a061a953b781b782b690a69276907686b582b5876587b397a290a2a672a3729172a07260726052a6b076b065b0a1b071b097a0b2a072a032a0ba70b370a270b170217090a792a672b590a2a672a372a0726072b052b271b071a05171b0b3a072a032a0a670b17092a672b571a5b073b3a2a672a372a172a0726072b052b271a0513270712072b5a1b5b2a571a5ba75))).map Grid.toRows)
private def box30328_4_gram83_run0 : Option (Grid 12) := box30328_4_gram83_run0Rows.map Grid.ofRows
private theorem box30328_4_gram83_run0_eq : (box30328_4_gram82_left.bind (run row30328Orientation.signs 32 0x618771968194918487b3865397a2987263729172617276b097a0b3a072a061a953b781b782b690a69276907686b582b5876587b397a290a2a672a3729172a07260726052a6b076b065b0a1b071b097a0b2a072a032a0ba70b370a270b170217090a792a672b590a2a672a372a0726072b052b271b071a05171b0b3a072a032a0a670b17092a672b571a5b073b3a2a672a372a172a0726072b052b271a0513270712072b5a1b5b2a571a5ba75)) = box30328_4_gram83_run0 := by decide +kernel

private def box30328_4_gram83_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_4_gram83_run0.bind (run row30328Orientation.signs 32 0x618771968194918487b3865397a2987263729172617276b097a0b3a072a061a953b781b782b690a69276907686b582b5876587b397a290a2a672a3729172a07260726052a6b076b065b0a1b071b097a0b2a072a032a0ba70b370a270b170217090a792a672b590a2a672a372))).map Grid.toRows)
private def box30328_4_gram83_run32 : Option (Grid 12) := box30328_4_gram83_run32Rows.map Grid.ofRows
private theorem box30328_4_gram83_run32_eq : (box30328_4_gram83_run0.bind (run row30328Orientation.signs 32 0x618771968194918487b3865397a2987263729172617276b097a0b3a072a061a953b781b782b690a69276907686b582b5876587b397a290a2a672a3729172a07260726052a6b076b065b0a1b071b097a0b2a072a032a0ba70b370a270b170217090a792a672b590a2a672a372)) = box30328_4_gram83_run32 := by decide +kernel

private def box30328_4_gram83_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_4_gram83_run32.bind (run row30328Orientation.signs 22 0x618771968194918487b3865397a2987263729172617276b097a0b3a072a061a953b781b782b690a692769076))).map Grid.toRows)
private def box30328_4_gram83_run64 : Option (Grid 12) := box30328_4_gram83_run64Rows.map Grid.ofRows
private theorem box30328_4_gram83_run64_eq : (box30328_4_gram83_run32.bind (run row30328Orientation.signs 22 0x618771968194918487b3865397a2987263729172617276b097a0b3a072a061a953b781b782b690a692769076)) = box30328_4_gram83_run64 := by decide +kernel

private theorem box30328_4_gram83_run : box30328_4_gram82_left.bind (run row30328Orientation.signs 86 0x618771968194918487b3865397a2987263729172617276b097a0b3a072a061a953b781b782b690a69276907686b582b5876587b397a290a2a672a3729172a07260726052a6b076b065b0a1b071b097a0b2a072a032a0ba70b370a270b170217090a792a672b590a2a672a372a0726072b052b271b071a05171b0b3a072a032a0a670b17092a672b571a5b073b3a2a672a372a172a0726072b052b271a0513270712072b5a1b5b2a571a5ba75) = box30328_4_gram83_run64 :=
  run_from_eq row30328Orientation.signs 32 54 0x618771968194918487b3865397a2987263729172617276b097a0b3a072a061a953b781b782b690a69276907686b582b5876587b397a290a2a672a3729172a07260726052a6b076b065b0a1b071b097a0b2a072a032a0ba70b370a270b170217090a792a672b590a2a672a372a0726072b052b271b071a05171b0b3a072a032a0a670b17092a672b571a5b073b3a2a672a372a172a0726072b052b271a0513270712072b5a1b5b2a571a5ba75 box30328_4_gram83_run0_eq (run_from_eq row30328Orientation.signs 32 22 0x618771968194918487b3865397a2987263729172617276b097a0b3a072a061a953b781b782b690a69276907686b582b5876587b397a290a2a672a3729172a07260726052a6b076b065b0a1b071b097a0b2a072a032a0ba70b370a270b170217090a792a672b590a2a672a372 box30328_4_gram83_run32_eq (box30328_4_gram83_run64_eq))

def box30328_4_gram83 : Tree 12 := .close 86 0x618771968194918487b3865397a2987263729172617276b097a0b3a072a061a953b781b782b690a69276907686b582b5876587b397a290a2a672a3729172a07260726052a6b076b065b0a1b071b097a0b2a072a032a0ba70b370a270b170217090a792a672b590a2a672a372a0726072b052b271b071a05171b0b3a072a032a0a670b17092a672b571a5b073b3a2a672a372a172a0726072b052b271a0513270712072b5a1b5b2a571a5ba75
private theorem box30328_4_gram83_checked : box30328_4_gram83.checkToFrom row30328Orientation.signs (fun _ => false) box30328_4_gram82_left = true :=
  Tree.checkToFrom_close_eq box30328_4_gram83_run (by decide +kernel)

private def box30328_4_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_4_gram82_right.bind (run row30328Orientation.signs 11 0x20a772b5a075a051a120b2107210a0b7b0a771a5ba75))).map Grid.toRows)
private def box30328_4_gram84_run0 : Option (Grid 12) := box30328_4_gram84_run0Rows.map Grid.ofRows
private theorem box30328_4_gram84_run0_eq : (box30328_4_gram82_right.bind (run row30328Orientation.signs 11 0x20a772b5a075a051a120b2107210a0b7b0a771a5ba75)) = box30328_4_gram84_run0 := by decide +kernel

private theorem box30328_4_gram84_run : box30328_4_gram82_right.bind (run row30328Orientation.signs 11 0x20a772b5a075a051a120b2107210a0b7b0a771a5ba75) = box30328_4_gram84_run0 :=
  box30328_4_gram84_run0_eq

def box30328_4_gram84 : Tree 12 := .close 11 0x20a772b5a075a051a120b2107210a0b7b0a771a5ba75
private theorem box30328_4_gram84_checked : box30328_4_gram84.checkToFrom row30328Orientation.signs (fun _ => false) box30328_4_gram82_right = true :=
  Tree.checkToFrom_close_eq box30328_4_gram84_run (by decide +kernel)

def box30328_4_gram82 : Tree 12 := .split 6 0x72a0a07272a0a07272a0a072 5 7 (-181870717206320) box30328_4_gram83 box30328_4_gram84
private theorem box30328_4_gram82_checked : box30328_4_gram82.checkToFrom row30328Orientation.signs (fun _ => false) box30328_4_gram81_left = true :=
  Tree.checkToFrom_split_eq box30328_4_gram82_run box30328_4_gram82_left_eq box30328_4_gram82_right_eq box30328_4_gram83_checked box30328_4_gram84_checked

private def box30328_4_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_4_gram81_right.bind (run row30328Orientation.signs 6 0x72a0a07272a08073a0727230))).map Grid.toRows)
private def box30328_4_gram85_run0 : Option (Grid 12) := box30328_4_gram85_run0Rows.map Grid.ofRows
private theorem box30328_4_gram85_run0_eq : (box30328_4_gram81_right.bind (run row30328Orientation.signs 6 0x72a0a07272a08073a0727230)) = box30328_4_gram85_run0 := by decide +kernel

private theorem box30328_4_gram85_run : box30328_4_gram81_right.bind (run row30328Orientation.signs 6 0x72a0a07272a08073a0727230) = box30328_4_gram85_run0 :=
  box30328_4_gram85_run0_eq

private def box30328_4_gram85_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_4_gram85_run0 0 0 5 7 (-181870717206320) false).map Grid.toRows)
private def box30328_4_gram85_left : Option (Grid 12) := box30328_4_gram85_leftRows.map Grid.ofRows
private theorem box30328_4_gram85_left_eq : splitChild? row30328Orientation.signs box30328_4_gram85_run0 0 0 5 7 (-181870717206320) false = box30328_4_gram85_left := by decide +kernel

private def box30328_4_gram85_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_4_gram85_run0 0 0 5 7 (-181870717206320) true).map Grid.toRows)
private def box30328_4_gram85_right : Option (Grid 12) := box30328_4_gram85_rightRows.map Grid.ofRows
private theorem box30328_4_gram85_right_eq : splitChild? row30328Orientation.signs box30328_4_gram85_run0 0 0 5 7 (-181870717206320) true = box30328_4_gram85_right := by decide +kernel

private def box30328_4_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_4_gram85_left.bind (run row30328Orientation.signs 32 0xa253a372a072321043b853b792a6b073a6b072a0b370317031b7b073a672a0726072a05171b0b3a072b5a0b571a5b073a372a172b052a051a1b071b0b3a03270b21072b5b073b052b27171b0b3a072a0a370a0b571a5b0a5b052a05172b5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_4_gram86_run0 : Option (Grid 12) := box30328_4_gram86_run0Rows.map Grid.ofRows
private theorem box30328_4_gram86_run0_eq : (box30328_4_gram85_left.bind (run row30328Orientation.signs 32 0xa253a372a072321043b853b792a6b073a6b072a0b370317031b7b073a672a0726072a05171b0b3a072b5a0b571a5b073a372a172b052a051a1b071b0b3a03270b21072b5b073b052b27171b0b3a072a0a370a0b571a5b0a5b052a05172b5a1b5b2a5ba75)) = box30328_4_gram86_run0 := by decide +kernel

private def box30328_4_gram86_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_4_gram86_run0.bind (run row30328Orientation.signs 18 0xa253a372a072321043b853b792a6b073a6b072a0b370317031b7b073a672a0726072a051))).map Grid.toRows)
private def box30328_4_gram86_run32 : Option (Grid 12) := box30328_4_gram86_run32Rows.map Grid.ofRows
private theorem box30328_4_gram86_run32_eq : (box30328_4_gram86_run0.bind (run row30328Orientation.signs 18 0xa253a372a072321043b853b792a6b073a6b072a0b370317031b7b073a672a0726072a051)) = box30328_4_gram86_run32 := by decide +kernel

private theorem box30328_4_gram86_run : box30328_4_gram85_left.bind (run row30328Orientation.signs 50 0xa253a372a072321043b853b792a6b073a6b072a0b370317031b7b073a672a0726072a05171b0b3a072b5a0b571a5b073a372a172b052a051a1b071b0b3a03270b21072b5b073b052b27171b0b3a072a0a370a0b571a5b0a5b052a05172b5a1b5b2a5ba75) = box30328_4_gram86_run32 :=
  run_from_eq row30328Orientation.signs 32 18 0xa253a372a072321043b853b792a6b073a6b072a0b370317031b7b073a672a0726072a05171b0b3a072b5a0b571a5b073a372a172b052a051a1b071b0b3a03270b21072b5b073b052b27171b0b3a072a0a370a0b571a5b0a5b052a05172b5a1b5b2a5ba75 box30328_4_gram86_run0_eq (box30328_4_gram86_run32_eq)

private def box30328_4_gram86_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_4_gram86_run32 0 0 0 5 (122042372851237) false).map Grid.toRows)
private def box30328_4_gram86_left : Option (Grid 12) := box30328_4_gram86_leftRows.map Grid.ofRows
private theorem box30328_4_gram86_left_eq : splitChild? row30328Orientation.signs box30328_4_gram86_run32 0 0 0 5 (122042372851237) false = box30328_4_gram86_left := by decide +kernel

private def box30328_4_gram86_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_4_gram86_run32 0 0 0 5 (122042372851237) true).map Grid.toRows)
private def box30328_4_gram86_right : Option (Grid 12) := box30328_4_gram86_rightRows.map Grid.ofRows
private theorem box30328_4_gram86_right_eq : splitChild? row30328Orientation.signs box30328_4_gram86_run32 0 0 0 5 (122042372851237) true = box30328_4_gram86_right := by decide +kernel

private def box30328_4_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_4_gram86_left.bind (run row30328Orientation.signs 32 0x61747164748374a243a2647261728762a43287b072a0865074a964a942a982b6927674838673a253805397a2a37263728052a4324231a6b065b072a0421042a992a687b3a2538253a672a372a0726072a4324031a6b071b072a0b370823053203120421032104296a253a372a0726072b052a05172a021505320))).map Grid.toRows)
private def box30328_4_gram87_run0 : Option (Grid 12) := box30328_4_gram87_run0Rows.map Grid.ofRows
private theorem box30328_4_gram87_run0_eq : (box30328_4_gram86_left.bind (run row30328Orientation.signs 32 0x61747164748374a243a2647261728762a43287b072a0865074a964a942a982b6927674838673a253805397a2a37263728052a4324231a6b065b072a0421042a992a687b3a2538253a672a372a0726072a4324031a6b071b072a0b370823053203120421032104296a253a372a0726072b052a05172a021505320)) = box30328_4_gram87_run0 := by decide +kernel

private def box30328_4_gram87_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_4_gram87_run0.bind (run row30328Orientation.signs 29 0x61747164748374a243a2647261728762a43287b072a0865074a964a942a982b6927674838673a253805397a2a37263728052a4324231a6b065b0))).map Grid.toRows)
private def box30328_4_gram87_run32 : Option (Grid 12) := box30328_4_gram87_run32Rows.map Grid.ofRows
private theorem box30328_4_gram87_run32_eq : (box30328_4_gram87_run0.bind (run row30328Orientation.signs 29 0x61747164748374a243a2647261728762a43287b072a0865074a964a942a982b6927674838673a253805397a2a37263728052a4324231a6b065b0)) = box30328_4_gram87_run32 := by decide +kernel

private theorem box30328_4_gram87_run : box30328_4_gram86_left.bind (run row30328Orientation.signs 61 0x61747164748374a243a2647261728762a43287b072a0865074a964a942a982b6927674838673a253805397a2a37263728052a4324231a6b065b072a0421042a992a687b3a2538253a672a372a0726072a4324031a6b071b072a0b370823053203120421032104296a253a372a0726072b052a05172a021505320) = box30328_4_gram87_run32 :=
  run_from_eq row30328Orientation.signs 32 29 0x61747164748374a243a2647261728762a43287b072a0865074a964a942a982b6927674838673a253805397a2a37263728052a4324231a6b065b072a0421042a992a687b3a2538253a672a372a0726072a4324031a6b071b072a0b370823053203120421032104296a253a372a0726072b052a05172a021505320 box30328_4_gram87_run0_eq (box30328_4_gram87_run32_eq)

def box30328_4_gram87 : Tree 12 := .close 61 0x61747164748374a243a2647261728762a43287b072a0865074a964a942a982b6927674838673a253805397a2a37263728052a4324231a6b065b072a0421042a992a687b3a2538253a672a372a0726072a4324031a6b071b072a0b370823053203120421032104296a253a372a0726072b052a05172a021505320
private theorem box30328_4_gram87_checked : box30328_4_gram87.checkToFrom row30328Orientation.signs (fun _ => false) box30328_4_gram86_left = true :=
  Tree.checkToFrom_close_eq box30328_4_gram87_run (by decide +kernel)

private def box30328_4_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_4_gram86_right.bind (run row30328Orientation.signs 32 0x74a2a47274627432423164a943b842b6b48374a243a2a432423164a943b84296b483a25343a2a372a43272a064a992a64296a253a372a43264a94296a432a6b064a992a642966072a432a6b072a064a992a64296a253a3726072a432a6b072a064a953b792a64296a253a672a3726072a432a6b072a0b37031204210321092a64296a0b5a253a3726072b052a0514051a6b072a02150))).map Grid.toRows)
private def box30328_4_gram88_run0 : Option (Grid 12) := box30328_4_gram88_run0Rows.map Grid.ofRows
private theorem box30328_4_gram88_run0_eq : (box30328_4_gram86_right.bind (run row30328Orientation.signs 32 0x74a2a47274627432423164a943b842b6b48374a243a2a432423164a943b84296b483a25343a2a372a43272a064a992a64296a253a372a43264a94296a432a6b064a992a642966072a432a6b072a064a992a64296a253a3726072a432a6b072a064a953b792a64296a253a672a3726072a432a6b072a0b37031204210321092a64296a0b5a253a3726072b052a0514051a6b072a02150)) = box30328_4_gram88_run0 := by decide +kernel

private def box30328_4_gram88_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_4_gram88_run0.bind (run row30328Orientation.signs 32 0x74a2a47274627432423164a943b842b6b48374a243a2a432423164a943b84296b483a25343a2a372a43272a064a992a64296a253a372a43264a94296a432a6b064a992a642966072a432a6b072a064a992a64296a253))).map Grid.toRows)
private def box30328_4_gram88_run32 : Option (Grid 12) := box30328_4_gram88_run32Rows.map Grid.ofRows
private theorem box30328_4_gram88_run32_eq : (box30328_4_gram88_run0.bind (run row30328Orientation.signs 32 0x74a2a47274627432423164a943b842b6b48374a243a2a432423164a943b84296b483a25343a2a372a43272a064a992a64296a253a372a43264a94296a432a6b064a992a642966072a432a6b072a064a992a64296a253)) = box30328_4_gram88_run32 := by decide +kernel

private def box30328_4_gram88_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_4_gram88_run32.bind (run row30328Orientation.signs 11 0x74a2a47274627432423164a943b842b6b48374a243a2))).map Grid.toRows)
private def box30328_4_gram88_run64 : Option (Grid 12) := box30328_4_gram88_run64Rows.map Grid.ofRows
private theorem box30328_4_gram88_run64_eq : (box30328_4_gram88_run32.bind (run row30328Orientation.signs 11 0x74a2a47274627432423164a943b842b6b48374a243a2)) = box30328_4_gram88_run64 := by decide +kernel

private theorem box30328_4_gram88_run : box30328_4_gram86_right.bind (run row30328Orientation.signs 75 0x74a2a47274627432423164a943b842b6b48374a243a2a432423164a943b84296b483a25343a2a372a43272a064a992a64296a253a372a43264a94296a432a6b064a992a642966072a432a6b072a064a992a64296a253a3726072a432a6b072a064a953b792a64296a253a672a3726072a432a6b072a0b37031204210321092a64296a0b5a253a3726072b052a0514051a6b072a02150) = box30328_4_gram88_run64 :=
  run_from_eq row30328Orientation.signs 32 43 0x74a2a47274627432423164a943b842b6b48374a243a2a432423164a943b84296b483a25343a2a372a43272a064a992a64296a253a372a43264a94296a432a6b064a992a642966072a432a6b072a064a992a64296a253a3726072a432a6b072a064a953b792a64296a253a672a3726072a432a6b072a0b37031204210321092a64296a0b5a253a3726072b052a0514051a6b072a02150 box30328_4_gram88_run0_eq (run_from_eq row30328Orientation.signs 32 11 0x74a2a47274627432423164a943b842b6b48374a243a2a432423164a943b84296b483a25343a2a372a43272a064a992a64296a253a372a43264a94296a432a6b064a992a642966072a432a6b072a064a992a64296a253 box30328_4_gram88_run32_eq (box30328_4_gram88_run64_eq))

def box30328_4_gram88 : Tree 12 := .close 75 0x74a2a47274627432423164a943b842b6b48374a243a2a432423164a943b84296b483a25343a2a372a43272a064a992a64296a253a372a43264a94296a432a6b064a992a642966072a432a6b072a064a992a64296a253a3726072a432a6b072a064a953b792a64296a253a672a3726072a432a6b072a0b37031204210321092a64296a0b5a253a3726072b052a0514051a6b072a02150
private theorem box30328_4_gram88_checked : box30328_4_gram88.checkToFrom row30328Orientation.signs (fun _ => false) box30328_4_gram86_right = true :=
  Tree.checkToFrom_close_eq box30328_4_gram88_run (by decide +kernel)

def box30328_4_gram86 : Tree 12 := .split 50 0xa253a372a072321043b853b792a6b073a6b072a0b370317031b7b073a672a0726072a05171b0b3a072b5a0b571a5b073a372a172b052a051a1b071b0b3a03270b21072b5b073b052b27171b0b3a072a0a370a0b571a5b0a5b052a05172b5a1b5b2a5ba75 0 5 (122042372851237) box30328_4_gram87 box30328_4_gram88
private theorem box30328_4_gram86_checked : box30328_4_gram86.checkToFrom row30328Orientation.signs (fun _ => false) box30328_4_gram85_left = true :=
  Tree.checkToFrom_split_eq box30328_4_gram86_run box30328_4_gram86_left_eq box30328_4_gram86_right_eq box30328_4_gram87_checked box30328_4_gram88_checked

private def box30328_4_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_4_gram85_right.bind (run row30328Orientation.signs 32 0x8762873272a032a082b68673a2538253a3726372a072823053203210876587b38073875365b065a072a0a670b37031705320321053b731b772b571a5b073a0726072b052b271a051a1b0b3a072a072b5b073a372a072b052b271a051a1b071b0b3a072a03270721071a5b073b3a2a372a072b052a0513270712072b5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_4_gram89_run0 : Option (Grid 12) := box30328_4_gram89_run0Rows.map Grid.ofRows
private theorem box30328_4_gram89_run0_eq : (box30328_4_gram85_right.bind (run row30328Orientation.signs 32 0x8762873272a032a082b68673a2538253a3726372a072823053203210876587b38073875365b065a072a0a670b37031705320321053b731b772b571a5b073a0726072b052b271a051a1b0b3a072a072b5b073a372a072b052b271a051a1b071b0b3a072a03270721071a5b073b3a2a372a072b052a0513270712072b5a1b5b2a5ba75)) = box30328_4_gram89_run0 := by decide +kernel

private def box30328_4_gram89_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_4_gram89_run0.bind (run row30328Orientation.signs 32 0x8762873272a032a082b68673a2538253a3726372a072823053203210876587b38073875365b065a072a0a670b37031705320321053b731b772b571a5b073a0726072))).map Grid.toRows)
private def box30328_4_gram89_run32 : Option (Grid 12) := box30328_4_gram89_run32Rows.map Grid.ofRows
private theorem box30328_4_gram89_run32_eq : (box30328_4_gram89_run0.bind (run row30328Orientation.signs 32 0x8762873272a032a082b68673a2538253a3726372a072823053203210876587b38073875365b065a072a0a670b37031705320321053b731b772b571a5b073a0726072)) = box30328_4_gram89_run32 := by decide +kernel

private def box30328_4_gram89_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_4_gram89_run32.bind (run row30328Orientation.signs 1 0x8762))).map Grid.toRows)
private def box30328_4_gram89_run64 : Option (Grid 12) := box30328_4_gram89_run64Rows.map Grid.ofRows
private theorem box30328_4_gram89_run64_eq : (box30328_4_gram89_run32.bind (run row30328Orientation.signs 1 0x8762)) = box30328_4_gram89_run64 := by decide +kernel

private theorem box30328_4_gram89_run : box30328_4_gram85_right.bind (run row30328Orientation.signs 65 0x8762873272a032a082b68673a2538253a3726372a072823053203210876587b38073875365b065a072a0a670b37031705320321053b731b772b571a5b073a0726072b052b271a051a1b0b3a072a072b5b073a372a072b052b271a051a1b071b0b3a072a03270721071a5b073b3a2a372a072b052a0513270712072b5a1b5b2a5ba75) = box30328_4_gram89_run64 :=
  run_from_eq row30328Orientation.signs 32 33 0x8762873272a032a082b68673a2538253a3726372a072823053203210876587b38073875365b065a072a0a670b37031705320321053b731b772b571a5b073a0726072b052b271a051a1b0b3a072a072b5b073a372a072b052b271a051a1b071b0b3a072a03270721071a5b073b3a2a372a072b052a0513270712072b5a1b5b2a5ba75 box30328_4_gram89_run0_eq (run_from_eq row30328Orientation.signs 32 1 0x8762873272a032a082b68673a2538253a3726372a072823053203210876587b38073875365b065a072a0a670b37031705320321053b731b772b571a5b073a0726072 box30328_4_gram89_run32_eq (box30328_4_gram89_run64_eq))

def box30328_4_gram89 : Tree 12 := .close 65 0x8762873272a032a082b68673a2538253a3726372a072823053203210876587b38073875365b065a072a0a670b37031705320321053b731b772b571a5b073a0726072b052b271a051a1b0b3a072a072b5b073a372a072b052b271a051a1b071b0b3a072a03270721071a5b073b3a2a372a072b052a0513270712072b5a1b5b2a5ba75
private theorem box30328_4_gram89_checked : box30328_4_gram89.checkToFrom row30328Orientation.signs (fun _ => false) box30328_4_gram85_right = true :=
  Tree.checkToFrom_close_eq box30328_4_gram89_run (by decide +kernel)

def box30328_4_gram85 : Tree 12 := .split 6 0x72a0a07272a08073a0727230 5 7 (-181870717206320) box30328_4_gram86 box30328_4_gram89
private theorem box30328_4_gram85_checked : box30328_4_gram85.checkToFrom row30328Orientation.signs (fun _ => false) box30328_4_gram81_right = true :=
  Tree.checkToFrom_split_eq box30328_4_gram85_run box30328_4_gram85_left_eq box30328_4_gram85_right_eq box30328_4_gram86_checked box30328_4_gram89_checked

def box30328_4_gram81 : Tree 12 := .split 4 0x3120b052a0512150 0 7 (86612758542120) box30328_4_gram82 box30328_4_gram85
theorem box30328_4_gram81_checked : box30328_4_gram81.checkToFrom row30328Orientation.signs (fun _ => false) box30328_4_gram80_left = true :=
  Tree.checkToFrom_split_eq box30328_4_gram81_run box30328_4_gram81_left_eq box30328_4_gram81_right_eq box30328_4_gram82_checked box30328_4_gram85_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
