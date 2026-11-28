module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box03.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box03.Bounds

/-! # Gram checks for row 30328 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_3_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_3_gram78_left.bind (run row30328Orientation.signs 7 0x31204210a0b5b0a5b052a0512150))).map Grid.toRows)
private def box30328_3_gram79_run0 : Option (Grid 12) := box30328_3_gram79_run0Rows.map Grid.ofRows
private theorem box30328_3_gram79_run0_eq : (box30328_3_gram78_left.bind (run row30328Orientation.signs 7 0x31204210a0b5b0a5b052a0512150)) = box30328_3_gram79_run0 := by decide +kernel

private theorem box30328_3_gram79_run : box30328_3_gram78_left.bind (run row30328Orientation.signs 7 0x31204210a0b5b0a5b052a0512150) = box30328_3_gram79_run0 :=
  box30328_3_gram79_run0_eq

private def box30328_3_gram79_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_3_gram79_run0 0 0 0 7 (86208089128671) false).map Grid.toRows)
private def box30328_3_gram79_left : Option (Grid 12) := box30328_3_gram79_leftRows.map Grid.ofRows
private theorem box30328_3_gram79_left_eq : splitChild? row30328Orientation.signs box30328_3_gram79_run0 0 0 0 7 (86208089128671) false = box30328_3_gram79_left := by decide +kernel

private def box30328_3_gram79_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_3_gram79_run0 0 0 0 7 (86208089128671) true).map Grid.toRows)
private def box30328_3_gram79_right : Option (Grid 12) := box30328_3_gram79_rightRows.map Grid.ofRows
private theorem box30328_3_gram79_right_eq : splitChild? row30328Orientation.signs box30328_3_gram79_run0 0 0 0 7 (86208089128671) true = box30328_3_gram79_right := by decide +kernel

private def box30328_3_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_3_gram79_left.bind (run row30328Orientation.signs 32 0x75ba43b892a6429690a2a672a372a0726072b07171b0b3a072a032a0ba70a370a27090a792a672b571a5b073a072b052b271a051b3a072a0ba70a670a370a12072b5a0726072b052b271a05172a0a120712072b571a5b0a5a072b271a05172a0ba70a1207120b3a772b571a5a672a072b271a05172a0ba70a120712072b571a5a072b052b271a05172a0a120712072b5b2a571a5a072a05172a0ba70a37072b5a1b5b2a5b0a5a072b052a05172a0ba7072b5a1b5b2a5b0a5a072b052a05172a0ba7072b5a1b5b2a5b0a5a07272a0ba70a07272a0a07272a0))).map Grid.toRows)
private def box30328_3_gram80_run0 : Option (Grid 12) := box30328_3_gram80_run0Rows.map Grid.ofRows
private theorem box30328_3_gram80_run0_eq : (box30328_3_gram79_left.bind (run row30328Orientation.signs 32 0x75ba43b892a6429690a2a672a372a0726072b07171b0b3a072a032a0ba70a370a27090a792a672b571a5b073a072b052b271a051b3a072a0ba70a670a370a12072b5a0726072b052b271a05172a0a120712072b571a5b0a5a072b271a05172a0ba70a1207120b3a772b571a5a672a072b271a05172a0ba70a120712072b571a5a072b052b271a05172a0a120712072b5b2a571a5a072a05172a0ba70a37072b5a1b5b2a5b0a5a072b052a05172a0ba7072b5a1b5b2a5b0a5a072b052a05172a0ba7072b5a1b5b2a5b0a5a07272a0ba70a07272a0a07272a0)) = box30328_3_gram80_run0 := by decide +kernel

private def box30328_3_gram80_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_3_gram80_run0.bind (run row30328Orientation.signs 32 0x75ba43b892a6429690a2a672a372a0726072b07171b0b3a072a032a0ba70a370a27090a792a672b571a5b073a072b052b271a051b3a072a0ba70a670a370a12072b5a0726072b052b271a05172a0a120712072b571a5b0a5a072b271a05172a0ba70a1207120b3a772b571a5a672a072b271a05172a0ba70a120712072b571a5a072b052b271a05172a0a120712072b5b2a571a5a072a051))).map Grid.toRows)
private def box30328_3_gram80_run32 : Option (Grid 12) := box30328_3_gram80_run32Rows.map Grid.ofRows
private theorem box30328_3_gram80_run32_eq : (box30328_3_gram80_run0.bind (run row30328Orientation.signs 32 0x75ba43b892a6429690a2a672a372a0726072b07171b0b3a072a032a0ba70a370a27090a792a672b571a5b073a072b052b271a051b3a072a0ba70a670a370a12072b5a0726072b052b271a05172a0a120712072b571a5b0a5a072b271a05172a0ba70a1207120b3a772b571a5a672a072b271a05172a0ba70a120712072b571a5a072b052b271a05172a0a120712072b5b2a571a5a072a051)) = box30328_3_gram80_run32 := by decide +kernel

private def box30328_3_gram80_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_3_gram80_run32.bind (run row30328Orientation.signs 32 0x75ba43b892a6429690a2a672a372a0726072b07171b0b3a072a032a0ba70a370a27090a792a672b571a5b073a072b052b271a051b3a072a0ba70a670a370a12072b5a0726072b052b271a05172a0a120712072b571a5b0a5))).map Grid.toRows)
private def box30328_3_gram80_run64 : Option (Grid 12) := box30328_3_gram80_run64Rows.map Grid.ofRows
private theorem box30328_3_gram80_run64_eq : (box30328_3_gram80_run32.bind (run row30328Orientation.signs 32 0x75ba43b892a6429690a2a672a372a0726072b07171b0b3a072a032a0ba70a370a27090a792a672b571a5b073a072b052b271a051b3a072a0ba70a670a370a12072b5a0726072b052b271a05172a0a120712072b571a5b0a5)) = box30328_3_gram80_run64 := by decide +kernel

private def box30328_3_gram80_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_3_gram80_run64.bind (run row30328Orientation.signs 12 0x75ba43b892a6429690a2a672a372a0726072b07171b0b3a0))).map Grid.toRows)
private def box30328_3_gram80_run96 : Option (Grid 12) := box30328_3_gram80_run96Rows.map Grid.ofRows
private theorem box30328_3_gram80_run96_eq : (box30328_3_gram80_run64.bind (run row30328Orientation.signs 12 0x75ba43b892a6429690a2a672a372a0726072b07171b0b3a0)) = box30328_3_gram80_run96 := by decide +kernel

private theorem box30328_3_gram80_run : box30328_3_gram79_left.bind (run row30328Orientation.signs 108 0x75ba43b892a6429690a2a672a372a0726072b07171b0b3a072a032a0ba70a370a27090a792a672b571a5b073a072b052b271a051b3a072a0ba70a670a370a12072b5a0726072b052b271a05172a0a120712072b571a5b0a5a072b271a05172a0ba70a1207120b3a772b571a5a672a072b271a05172a0ba70a120712072b571a5a072b052b271a05172a0a120712072b5b2a571a5a072a05172a0ba70a37072b5a1b5b2a5b0a5a072b052a05172a0ba7072b5a1b5b2a5b0a5a072b052a05172a0ba7072b5a1b5b2a5b0a5a07272a0ba70a07272a0a07272a0) = box30328_3_gram80_run96 :=
  run_from_eq row30328Orientation.signs 32 76 0x75ba43b892a6429690a2a672a372a0726072b07171b0b3a072a032a0ba70a370a27090a792a672b571a5b073a072b052b271a051b3a072a0ba70a670a370a12072b5a0726072b052b271a05172a0a120712072b571a5b0a5a072b271a05172a0ba70a1207120b3a772b571a5a672a072b271a05172a0ba70a120712072b571a5a072b052b271a05172a0a120712072b5b2a571a5a072a05172a0ba70a37072b5a1b5b2a5b0a5a072b052a05172a0ba7072b5a1b5b2a5b0a5a072b052a05172a0ba7072b5a1b5b2a5b0a5a07272a0ba70a07272a0a07272a0 box30328_3_gram80_run0_eq (run_from_eq row30328Orientation.signs 32 44 0x75ba43b892a6429690a2a672a372a0726072b07171b0b3a072a032a0ba70a370a27090a792a672b571a5b073a072b052b271a051b3a072a0ba70a670a370a12072b5a0726072b052b271a05172a0a120712072b571a5b0a5a072b271a05172a0ba70a1207120b3a772b571a5a672a072b271a05172a0ba70a120712072b571a5a072b052b271a05172a0a120712072b5b2a571a5a072a051 box30328_3_gram80_run32_eq (run_from_eq row30328Orientation.signs 32 12 0x75ba43b892a6429690a2a672a372a0726072b07171b0b3a072a032a0ba70a370a27090a792a672b571a5b073a072b052b271a051b3a072a0ba70a670a370a12072b5a0726072b052b271a05172a0a120712072b571a5b0a5 box30328_3_gram80_run64_eq (box30328_3_gram80_run96_eq)))

private def box30328_3_gram80_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_3_gram80_run96 0 0 5 7 (-186393441315306) false).map Grid.toRows)
private def box30328_3_gram80_left : Option (Grid 12) := box30328_3_gram80_leftRows.map Grid.ofRows
private theorem box30328_3_gram80_left_eq : splitChild? row30328Orientation.signs box30328_3_gram80_run96 0 0 5 7 (-186393441315306) false = box30328_3_gram80_left := by decide +kernel

private def box30328_3_gram80_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_3_gram80_run96 0 0 5 7 (-186393441315306) true).map Grid.toRows)
private def box30328_3_gram80_right : Option (Grid 12) := box30328_3_gram80_rightRows.map Grid.ofRows
private theorem box30328_3_gram80_right_eq : splitChild? row30328Orientation.signs box30328_3_gram80_run96 0 0 5 7 (-186393441315306) true = box30328_3_gram80_right := by decide +kernel

private def box30328_3_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_3_gram80_left.bind (run row30328Orientation.signs 32 0x6187817687658194986487b3865363729172617271b097a0b3a072a032a0a270b170217064a961a953b792b672b571a5ba7590a2a672a3729172a432a6b065b0a1b071b0b9a097a0b3a0b2a072a032a0ba70))).map Grid.toRows)
private def box30328_3_gram81_run0 : Option (Grid 12) := box30328_3_gram81_run0Rows.map Grid.ofRows
private theorem box30328_3_gram81_run0_eq : (box30328_3_gram80_left.bind (run row30328Orientation.signs 32 0x6187817687658194986487b3865363729172617271b097a0b3a072a032a0a270b170217064a961a953b792b672b571a5ba7590a2a672a3729172a432a6b065b0a1b071b0b9a097a0b3a0b2a072a032a0ba70)) = box30328_3_gram81_run0 := by decide +kernel

private def box30328_3_gram81_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_3_gram81_run0.bind (run row30328Orientation.signs 9 0x6187817687658194986487b3865363729172))).map Grid.toRows)
private def box30328_3_gram81_run32 : Option (Grid 12) := box30328_3_gram81_run32Rows.map Grid.ofRows
private theorem box30328_3_gram81_run32_eq : (box30328_3_gram81_run0.bind (run row30328Orientation.signs 9 0x6187817687658194986487b3865363729172)) = box30328_3_gram81_run32 := by decide +kernel

private theorem box30328_3_gram81_run : box30328_3_gram80_left.bind (run row30328Orientation.signs 41 0x6187817687658194986487b3865363729172617271b097a0b3a072a032a0a270b170217064a961a953b792b672b571a5ba7590a2a672a3729172a432a6b065b0a1b071b0b9a097a0b3a0b2a072a032a0ba70) = box30328_3_gram81_run32 :=
  run_from_eq row30328Orientation.signs 32 9 0x6187817687658194986487b3865363729172617271b097a0b3a072a032a0a270b170217064a961a953b792b672b571a5ba7590a2a672a3729172a432a6b065b0a1b071b0b9a097a0b3a0b2a072a032a0ba70 box30328_3_gram81_run0_eq (box30328_3_gram81_run32_eq)

def box30328_3_gram81 : Tree 12 := .close 41 0x6187817687658194986487b3865363729172617271b097a0b3a072a032a0a270b170217064a961a953b792b672b571a5ba7590a2a672a3729172a432a6b065b0a1b071b0b9a097a0b3a0b2a072a032a0ba70
private theorem box30328_3_gram81_checked : box30328_3_gram81.checkToFrom row30328Orientation.signs (fun _ => false) box30328_3_gram80_left = true :=
  Tree.checkToFrom_close_eq box30328_3_gram81_run (by decide +kernel)

private def box30328_3_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_3_gram80_right.bind (run row30328Orientation.signs 3 0x20a772b5a075))).map Grid.toRows)
private def box30328_3_gram82_run0 : Option (Grid 12) := box30328_3_gram82_run0Rows.map Grid.ofRows
private theorem box30328_3_gram82_run0_eq : (box30328_3_gram80_right.bind (run row30328Orientation.signs 3 0x20a772b5a075)) = box30328_3_gram82_run0 := by decide +kernel

private theorem box30328_3_gram82_run : box30328_3_gram80_right.bind (run row30328Orientation.signs 3 0x20a772b5a075) = box30328_3_gram82_run0 :=
  box30328_3_gram82_run0_eq

def box30328_3_gram82 : Tree 12 := .close 3 0x20a772b5a075
private theorem box30328_3_gram82_checked : box30328_3_gram82.checkToFrom row30328Orientation.signs (fun _ => false) box30328_3_gram80_right = true :=
  Tree.checkToFrom_close_eq box30328_3_gram82_run (by decide +kernel)

def box30328_3_gram80 : Tree 12 := .split 108 0x75ba43b892a6429690a2a672a372a0726072b07171b0b3a072a032a0ba70a370a27090a792a672b571a5b073a072b052b271a051b3a072a0ba70a670a370a12072b5a0726072b052b271a05172a0a120712072b571a5b0a5a072b271a05172a0ba70a1207120b3a772b571a5a672a072b271a05172a0ba70a120712072b571a5a072b052b271a05172a0a120712072b5b2a571a5a072a05172a0ba70a37072b5a1b5b2a5b0a5a072b052a05172a0ba7072b5a1b5b2a5b0a5a072b052a05172a0ba7072b5a1b5b2a5b0a5a07272a0ba70a07272a0a07272a0 5 7 (-186393441315306) box30328_3_gram81 box30328_3_gram82
private theorem box30328_3_gram80_checked : box30328_3_gram80.checkToFrom row30328Orientation.signs (fun _ => false) box30328_3_gram79_left = true :=
  Tree.checkToFrom_split_eq box30328_3_gram80_run box30328_3_gram80_left_eq box30328_3_gram80_right_eq box30328_3_gram81_checked box30328_3_gram82_checked

private def box30328_3_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_3_gram79_right.bind (run row30328Orientation.signs 6 0x72a0a07272a0a07272a07230))).map Grid.toRows)
private def box30328_3_gram83_run0 : Option (Grid 12) := box30328_3_gram83_run0Rows.map Grid.ofRows
private theorem box30328_3_gram83_run0_eq : (box30328_3_gram79_right.bind (run row30328Orientation.signs 6 0x72a0a07272a0a07272a07230)) = box30328_3_gram83_run0 := by decide +kernel

private theorem box30328_3_gram83_run : box30328_3_gram79_right.bind (run row30328Orientation.signs 6 0x72a0a07272a0a07272a07230) = box30328_3_gram83_run0 :=
  box30328_3_gram83_run0_eq

private def box30328_3_gram83_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_3_gram83_run0 0 0 5 7 (-181594186095601) false).map Grid.toRows)
private def box30328_3_gram83_left : Option (Grid 12) := box30328_3_gram83_leftRows.map Grid.ofRows
private theorem box30328_3_gram83_left_eq : splitChild? row30328Orientation.signs box30328_3_gram83_run0 0 0 5 7 (-181594186095601) false = box30328_3_gram83_left := by decide +kernel

private def box30328_3_gram83_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_3_gram83_run0 0 0 5 7 (-181594186095601) true).map Grid.toRows)
private def box30328_3_gram83_right : Option (Grid 12) := box30328_3_gram83_rightRows.map Grid.ofRows
private theorem box30328_3_gram83_right_eq : splitChild? row30328Orientation.signs box30328_3_gram83_run0 0 0 5 7 (-181594186095601) true = box30328_3_gram83_right := by decide +kernel

private def box30328_3_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_3_gram83_left.bind (run row30328Orientation.signs 32 0x64a992a64296a25343a2a3726072a432a6b072a064a992a64296a072a432a6b064a992a64296a253a672a3726072a432a6b072a064a992a64296a253a372a0726072a432a6b072a064a992a64296a253a672a372a0726072a432a6b072a092a64296a253a672a372a0726072a6b0321043b853b792a672a0a670b370317031b7b073a072607271b0b3a072a072b571a5a672a372b052a051a1b03270b21072b5b073a072b27171b0b3a072a0a370a0b571a5b073b3a2a372b052a051327072b5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_3_gram84_run0 : Option (Grid 12) := box30328_3_gram84_run0Rows.map Grid.ofRows
private theorem box30328_3_gram84_run0_eq : (box30328_3_gram83_left.bind (run row30328Orientation.signs 32 0x64a992a64296a25343a2a3726072a432a6b072a064a992a64296a072a432a6b064a992a64296a253a672a3726072a432a6b072a064a992a64296a253a372a0726072a432a6b072a064a992a64296a253a672a372a0726072a432a6b072a092a64296a253a672a372a0726072a6b0321043b853b792a672a0a670b370317031b7b073a072607271b0b3a072a072b571a5a672a372b052a051a1b03270b21072b5b073a072b27171b0b3a072a0a370a0b571a5b073b3a2a372b052a051327072b5a1b5b2a5ba75)) = box30328_3_gram84_run0 := by decide +kernel

private def box30328_3_gram84_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_3_gram84_run0.bind (run row30328Orientation.signs 32 0x64a992a64296a25343a2a3726072a432a6b072a064a992a64296a072a432a6b064a992a64296a253a672a3726072a432a6b072a064a992a64296a253a372a0726072a432a6b072a064a992a64296a253a672a372a0726072a432a6b072a092a64296a253a672a372a0726072a6b0321043b853b792a672a0a670b370317031b7b073a0726072))).map Grid.toRows)
private def box30328_3_gram84_run32 : Option (Grid 12) := box30328_3_gram84_run32Rows.map Grid.ofRows
private theorem box30328_3_gram84_run32_eq : (box30328_3_gram84_run0.bind (run row30328Orientation.signs 32 0x64a992a64296a25343a2a3726072a432a6b072a064a992a64296a072a432a6b064a992a64296a253a672a3726072a432a6b072a064a992a64296a253a372a0726072a432a6b072a064a992a64296a253a672a372a0726072a432a6b072a092a64296a253a672a372a0726072a6b0321043b853b792a672a0a670b370317031b7b073a0726072)) = box30328_3_gram84_run32 := by decide +kernel

private def box30328_3_gram84_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_3_gram84_run32.bind (run row30328Orientation.signs 32 0x64a992a64296a25343a2a3726072a432a6b072a064a992a64296a072a432a6b064a992a64296a253a672a3726072a432a6b072a064a992a64296a253a372a0726072a432a6b0))).map Grid.toRows)
private def box30328_3_gram84_run64 : Option (Grid 12) := box30328_3_gram84_run64Rows.map Grid.ofRows
private theorem box30328_3_gram84_run64_eq : (box30328_3_gram84_run32.bind (run row30328Orientation.signs 32 0x64a992a64296a25343a2a3726072a432a6b072a064a992a64296a072a432a6b064a992a64296a253a672a3726072a432a6b072a064a992a64296a253a372a0726072a432a6b0)) = box30328_3_gram84_run64 := by decide +kernel

private def box30328_3_gram84_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_3_gram84_run64.bind (run row30328Orientation.signs 3 0x64a992a64296))).map Grid.toRows)
private def box30328_3_gram84_run96 : Option (Grid 12) := box30328_3_gram84_run96Rows.map Grid.ofRows
private theorem box30328_3_gram84_run96_eq : (box30328_3_gram84_run64.bind (run row30328Orientation.signs 3 0x64a992a64296)) = box30328_3_gram84_run96 := by decide +kernel

private theorem box30328_3_gram84_run : box30328_3_gram83_left.bind (run row30328Orientation.signs 99 0x64a992a64296a25343a2a3726072a432a6b072a064a992a64296a072a432a6b064a992a64296a253a672a3726072a432a6b072a064a992a64296a253a372a0726072a432a6b072a064a992a64296a253a672a372a0726072a432a6b072a092a64296a253a672a372a0726072a6b0321043b853b792a672a0a670b370317031b7b073a072607271b0b3a072a072b571a5a672a372b052a051a1b03270b21072b5b073a072b27171b0b3a072a0a370a0b571a5b073b3a2a372b052a051327072b5a1b5b2a5ba75) = box30328_3_gram84_run96 :=
  run_from_eq row30328Orientation.signs 32 67 0x64a992a64296a25343a2a3726072a432a6b072a064a992a64296a072a432a6b064a992a64296a253a672a3726072a432a6b072a064a992a64296a253a372a0726072a432a6b072a064a992a64296a253a672a372a0726072a432a6b072a092a64296a253a672a372a0726072a6b0321043b853b792a672a0a670b370317031b7b073a072607271b0b3a072a072b571a5a672a372b052a051a1b03270b21072b5b073a072b27171b0b3a072a0a370a0b571a5b073b3a2a372b052a051327072b5a1b5b2a5ba75 box30328_3_gram84_run0_eq (run_from_eq row30328Orientation.signs 32 35 0x64a992a64296a25343a2a3726072a432a6b072a064a992a64296a072a432a6b064a992a64296a253a672a3726072a432a6b072a064a992a64296a253a372a0726072a432a6b072a064a992a64296a253a672a372a0726072a432a6b072a092a64296a253a672a372a0726072a6b0321043b853b792a672a0a670b370317031b7b073a0726072 box30328_3_gram84_run32_eq (run_from_eq row30328Orientation.signs 32 3 0x64a992a64296a25343a2a3726072a432a6b072a064a992a64296a072a432a6b064a992a64296a253a672a3726072a432a6b072a064a992a64296a253a372a0726072a432a6b0 box30328_3_gram84_run64_eq (box30328_3_gram84_run96_eq)))

private def box30328_3_gram84_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_3_gram84_run96 0 0 0 7 (98039955711042) false).map Grid.toRows)
private def box30328_3_gram84_left : Option (Grid 12) := box30328_3_gram84_leftRows.map Grid.ofRows
private theorem box30328_3_gram84_left_eq : splitChild? row30328Orientation.signs box30328_3_gram84_run96 0 0 0 7 (98039955711042) false = box30328_3_gram84_left := by decide +kernel

private def box30328_3_gram84_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_3_gram84_run96 0 0 0 7 (98039955711042) true).map Grid.toRows)
private def box30328_3_gram84_right : Option (Grid 12) := box30328_3_gram84_rightRows.map Grid.ofRows
private theorem box30328_3_gram84_right_eq : splitChild? row30328Orientation.signs box30328_3_gram84_run96 0 0 0 7 (98039955711042) true = box30328_3_gram84_right := by decide +kernel

private def box30328_3_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_3_gram84_left.bind (run row30328Orientation.signs 32 0xa742a432743242b1b47174614251b2a072a032a07460546064a942a961a943b89276b4837483a25397a243a2a672a37291726172a072a43254a1a6b065b0a1b071b072a0ba70b3704210321043b853b792a6429687b3b483b073a25397a243a2a672a372a07260724031a6b072a0ba70b3703170))).map Grid.toRows)
private def box30328_3_gram85_run0 : Option (Grid 12) := box30328_3_gram85_run0Rows.map Grid.ofRows
private theorem box30328_3_gram85_run0_eq : (box30328_3_gram84_left.bind (run row30328Orientation.signs 32 0xa742a432743242b1b47174614251b2a072a032a07460546064a942a961a943b89276b4837483a25397a243a2a672a37291726172a072a43254a1a6b065b0a1b071b072a0ba70b3704210321043b853b792a6429687b3b483b073a25397a243a2a672a372a07260724031a6b072a0ba70b3703170)) = box30328_3_gram85_run0 := by decide +kernel

private def box30328_3_gram85_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_3_gram85_run0.bind (run row30328Orientation.signs 26 0xa742a432743242b1b47174614251b2a072a032a07460546064a942a961a943b89276b4837483a25397a243a2a672a37291726172))).map Grid.toRows)
private def box30328_3_gram85_run32 : Option (Grid 12) := box30328_3_gram85_run32Rows.map Grid.ofRows
private theorem box30328_3_gram85_run32_eq : (box30328_3_gram85_run0.bind (run row30328Orientation.signs 26 0xa742a432743242b1b47174614251b2a072a032a07460546064a942a961a943b89276b4837483a25397a243a2a672a37291726172)) = box30328_3_gram85_run32 := by decide +kernel

private theorem box30328_3_gram85_run : box30328_3_gram84_left.bind (run row30328Orientation.signs 58 0xa742a432743242b1b47174614251b2a072a032a07460546064a942a961a943b89276b4837483a25397a243a2a672a37291726172a072a43254a1a6b065b0a1b071b072a0ba70b3704210321043b853b792a6429687b3b483b073a25397a243a2a672a372a07260724031a6b072a0ba70b3703170) = box30328_3_gram85_run32 :=
  run_from_eq row30328Orientation.signs 32 26 0xa742a432743242b1b47174614251b2a072a032a07460546064a942a961a943b89276b4837483a25397a243a2a672a37291726172a072a43254a1a6b065b0a1b071b072a0ba70b3704210321043b853b792a6429687b3b483b073a25397a243a2a672a372a07260724031a6b072a0ba70b3703170 box30328_3_gram85_run0_eq (box30328_3_gram85_run32_eq)

def box30328_3_gram85 : Tree 12 := .close 58 0xa742a432743242b1b47174614251b2a072a032a07460546064a942a961a943b89276b4837483a25397a243a2a672a37291726172a072a43254a1a6b065b0a1b071b072a0ba70b3704210321043b853b792a6429687b3b483b073a25397a243a2a672a372a07260724031a6b072a0ba70b3703170
private theorem box30328_3_gram85_checked : box30328_3_gram85.checkToFrom row30328Orientation.signs (fun _ => false) box30328_3_gram84_left = true :=
  Tree.checkToFrom_close_eq box30328_3_gram85_run (by decide +kernel)

private def box30328_3_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_3_gram84_right.bind (run row30328Orientation.signs 32 0x82b6b26565838673827387628732634165b0b2a072a0867064a961a963b843b853b782b687b3b483a253825343a2a372637291726172a0726072a432a6b0a1b071b072a08670b37082304210321043b892a6429687b3b483b0738073a25397a243a2a672a372a07260724031b37031707230))).map Grid.toRows)
private def box30328_3_gram86_run0 : Option (Grid 12) := box30328_3_gram86_run0Rows.map Grid.ofRows
private theorem box30328_3_gram86_run0_eq : (box30328_3_gram84_right.bind (run row30328Orientation.signs 32 0x82b6b26565838673827387628732634165b0b2a072a0867064a961a963b843b853b782b687b3b483a253825343a2a372637291726172a0726072a432a6b0a1b071b072a08670b37082304210321043b892a6429687b3b483b0738073a25397a243a2a672a372a07260724031b37031707230)) = box30328_3_gram86_run0 := by decide +kernel

private def box30328_3_gram86_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_3_gram86_run0.bind (run row30328Orientation.signs 25 0x82b6b26565838673827387628732634165b0b2a072a0867064a961a963b843b853b782b687b3b483a253825343a2a3726372))).map Grid.toRows)
private def box30328_3_gram86_run32 : Option (Grid 12) := box30328_3_gram86_run32Rows.map Grid.ofRows
private theorem box30328_3_gram86_run32_eq : (box30328_3_gram86_run0.bind (run row30328Orientation.signs 25 0x82b6b26565838673827387628732634165b0b2a072a0867064a961a963b843b853b782b687b3b483a253825343a2a3726372)) = box30328_3_gram86_run32 := by decide +kernel

private theorem box30328_3_gram86_run : box30328_3_gram84_right.bind (run row30328Orientation.signs 57 0x82b6b26565838673827387628732634165b0b2a072a0867064a961a963b843b853b782b687b3b483a253825343a2a372637291726172a0726072a432a6b0a1b071b072a08670b37082304210321043b892a6429687b3b483b0738073a25397a243a2a672a372a07260724031b37031707230) = box30328_3_gram86_run32 :=
  run_from_eq row30328Orientation.signs 32 25 0x82b6b26565838673827387628732634165b0b2a072a0867064a961a963b843b853b782b687b3b483a253825343a2a372637291726172a0726072a432a6b0a1b071b072a08670b37082304210321043b892a6429687b3b483b0738073a25397a243a2a672a372a07260724031b37031707230 box30328_3_gram86_run0_eq (box30328_3_gram86_run32_eq)

def box30328_3_gram86 : Tree 12 := .close 57 0x82b6b26565838673827387628732634165b0b2a072a0867064a961a963b843b853b782b687b3b483a253825343a2a372637291726172a0726072a432a6b0a1b071b072a08670b37082304210321043b892a6429687b3b483b0738073a25397a243a2a672a372a07260724031b37031707230
private theorem box30328_3_gram86_checked : box30328_3_gram86.checkToFrom row30328Orientation.signs (fun _ => false) box30328_3_gram84_right = true :=
  Tree.checkToFrom_close_eq box30328_3_gram86_run (by decide +kernel)

def box30328_3_gram84 : Tree 12 := .split 99 0x64a992a64296a25343a2a3726072a432a6b072a064a992a64296a072a432a6b064a992a64296a253a672a3726072a432a6b072a064a992a64296a253a372a0726072a432a6b072a064a992a64296a253a672a372a0726072a432a6b072a092a64296a253a672a372a0726072a6b0321043b853b792a672a0a670b370317031b7b073a072607271b0b3a072a072b571a5a672a372b052a051a1b03270b21072b5b073a072b27171b0b3a072a0a370a0b571a5b073b3a2a372b052a051327072b5a1b5b2a5ba75 0 7 (98039955711042) box30328_3_gram85 box30328_3_gram86
private theorem box30328_3_gram84_checked : box30328_3_gram84.checkToFrom row30328Orientation.signs (fun _ => false) box30328_3_gram83_left = true :=
  Tree.checkToFrom_split_eq box30328_3_gram84_run box30328_3_gram84_left_eq box30328_3_gram84_right_eq box30328_3_gram85_checked box30328_3_gram86_checked

private def box30328_3_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_3_gram83_right.bind (run row30328Orientation.signs 32 0x82656583865382536372653272a032a05320321063b882b6867587b38273a253a372a07265b0b3a072a032a0ba7031705320321053b731b772b56572a372a0726072b052b271b071a051a1b071b0b3a072a032a072b571a5b073a372a172a072b052b271a051a1b071b0b3a072a032a071a5b073b3a2a372a072b052a0513270712072b5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_3_gram87_run0 : Option (Grid 12) := box30328_3_gram87_run0Rows.map Grid.ofRows
private theorem box30328_3_gram87_run0_eq : (box30328_3_gram83_right.bind (run row30328Orientation.signs 32 0x82656583865382536372653272a032a05320321063b882b6867587b38273a253a372a07265b0b3a072a032a0ba7031705320321053b731b772b56572a372a0726072b052b271b071a051a1b071b0b3a072a032a072b571a5b073a372a172a072b052b271a051a1b071b0b3a072a032a071a5b073b3a2a372a072b052a0513270712072b5a1b5b2a5ba75)) = box30328_3_gram87_run0 := by decide +kernel

private def box30328_3_gram87_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_3_gram87_run0.bind (run row30328Orientation.signs 32 0x82656583865382536372653272a032a05320321063b882b6867587b38273a253a372a07265b0b3a072a032a0ba7031705320321053b731b772b56572a372a0726072b052b271b071a051))).map Grid.toRows)
private def box30328_3_gram87_run32 : Option (Grid 12) := box30328_3_gram87_run32Rows.map Grid.ofRows
private theorem box30328_3_gram87_run32_eq : (box30328_3_gram87_run0.bind (run row30328Orientation.signs 32 0x82656583865382536372653272a032a05320321063b882b6867587b38273a253a372a07265b0b3a072a032a0ba7031705320321053b731b772b56572a372a0726072b052b271b071a051)) = box30328_3_gram87_run32 := by decide +kernel

private def box30328_3_gram87_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_3_gram87_run32.bind (run row30328Orientation.signs 5 0x82656583865382536372))).map Grid.toRows)
private def box30328_3_gram87_run64 : Option (Grid 12) := box30328_3_gram87_run64Rows.map Grid.ofRows
private theorem box30328_3_gram87_run64_eq : (box30328_3_gram87_run32.bind (run row30328Orientation.signs 5 0x82656583865382536372)) = box30328_3_gram87_run64 := by decide +kernel

private theorem box30328_3_gram87_run : box30328_3_gram83_right.bind (run row30328Orientation.signs 69 0x82656583865382536372653272a032a05320321063b882b6867587b38273a253a372a07265b0b3a072a032a0ba7031705320321053b731b772b56572a372a0726072b052b271b071a051a1b071b0b3a072a032a072b571a5b073a372a172a072b052b271a051a1b071b0b3a072a032a071a5b073b3a2a372a072b052a0513270712072b5a1b5b2a5ba75) = box30328_3_gram87_run64 :=
  run_from_eq row30328Orientation.signs 32 37 0x82656583865382536372653272a032a05320321063b882b6867587b38273a253a372a07265b0b3a072a032a0ba7031705320321053b731b772b56572a372a0726072b052b271b071a051a1b071b0b3a072a032a072b571a5b073a372a172a072b052b271a051a1b071b0b3a072a032a071a5b073b3a2a372a072b052a0513270712072b5a1b5b2a5ba75 box30328_3_gram87_run0_eq (run_from_eq row30328Orientation.signs 32 5 0x82656583865382536372653272a032a05320321063b882b6867587b38273a253a372a07265b0b3a072a032a0ba7031705320321053b731b772b56572a372a0726072b052b271b071a051 box30328_3_gram87_run32_eq (box30328_3_gram87_run64_eq))

def box30328_3_gram87 : Tree 12 := .close 69 0x82656583865382536372653272a032a05320321063b882b6867587b38273a253a372a07265b0b3a072a032a0ba7031705320321053b731b772b56572a372a0726072b052b271b071a051a1b071b0b3a072a032a072b571a5b073a372a172a072b052b271a051a1b071b0b3a072a032a071a5b073b3a2a372a072b052a0513270712072b5a1b5b2a5ba75
private theorem box30328_3_gram87_checked : box30328_3_gram87.checkToFrom row30328Orientation.signs (fun _ => false) box30328_3_gram83_right = true :=
  Tree.checkToFrom_close_eq box30328_3_gram87_run (by decide +kernel)

def box30328_3_gram83 : Tree 12 := .split 6 0x72a0a07272a0a07272a07230 5 7 (-181594186095601) box30328_3_gram84 box30328_3_gram87
private theorem box30328_3_gram83_checked : box30328_3_gram83.checkToFrom row30328Orientation.signs (fun _ => false) box30328_3_gram79_right = true :=
  Tree.checkToFrom_split_eq box30328_3_gram83_run box30328_3_gram83_left_eq box30328_3_gram83_right_eq box30328_3_gram84_checked box30328_3_gram87_checked

def box30328_3_gram79 : Tree 12 := .split 7 0x31204210a0b5b0a5b052a0512150 0 7 (86208089128671) box30328_3_gram80 box30328_3_gram83
theorem box30328_3_gram79_checked : box30328_3_gram79.checkToFrom row30328Orientation.signs (fun _ => false) box30328_3_gram78_left = true :=
  Tree.checkToFrom_split_eq box30328_3_gram79_run box30328_3_gram79_left_eq box30328_3_gram79_right_eq box30328_3_gram80_checked box30328_3_gram83_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
