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
private def box30328_2_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_2_gram97_left.bind (run row30328Orientation.signs 5 0x71a572b5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_2_gram98_run0 : Option (Grid 12) := box30328_2_gram98_run0Rows.map Grid.ofRows
private theorem box30328_2_gram98_run0_eq : (box30328_2_gram97_left.bind (run row30328Orientation.signs 5 0x71a572b5a1b5b2a5ba75)) = box30328_2_gram98_run0 := by decide +kernel

private theorem box30328_2_gram98_run : box30328_2_gram97_left.bind (run row30328Orientation.signs 5 0x71a572b5a1b5b2a5ba75) = box30328_2_gram98_run0 :=
  box30328_2_gram98_run0_eq

private def box30328_2_gram98_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_2_gram98_run0 0 0 0 5 (133219048460435) false).map Grid.toRows)
private def box30328_2_gram98_left : Option (Grid 12) := box30328_2_gram98_leftRows.map Grid.ofRows
private theorem box30328_2_gram98_left_eq : splitChild? row30328Orientation.signs box30328_2_gram98_run0 0 0 0 5 (133219048460435) false = box30328_2_gram98_left := by decide +kernel

private def box30328_2_gram98_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_2_gram98_run0 0 0 0 5 (133219048460435) true).map Grid.toRows)
private def box30328_2_gram98_right : Option (Grid 12) := box30328_2_gram98_rightRows.map Grid.ofRows
private theorem box30328_2_gram98_right_eq : splitChild? row30328Orientation.signs box30328_2_gram98_run0 0 0 0 5 (133219048460435) true = box30328_2_gram98_right := by decide +kernel

private def box30328_2_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_2_gram98_left.bind (run row30328Orientation.signs 6 0x31204210a0b5b052a0512150))).map Grid.toRows)
private def box30328_2_gram99_run0 : Option (Grid 12) := box30328_2_gram99_run0Rows.map Grid.ofRows
private theorem box30328_2_gram99_run0_eq : (box30328_2_gram98_left.bind (run row30328Orientation.signs 6 0x31204210a0b5b052a0512150)) = box30328_2_gram99_run0 := by decide +kernel

private theorem box30328_2_gram99_run : box30328_2_gram98_left.bind (run row30328Orientation.signs 6 0x31204210a0b5b052a0512150) = box30328_2_gram99_run0 :=
  box30328_2_gram99_run0_eq

private def box30328_2_gram99_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_2_gram99_run0 0 0 0 7 (85803722768117) false).map Grid.toRows)
private def box30328_2_gram99_left : Option (Grid 12) := box30328_2_gram99_leftRows.map Grid.ofRows
private theorem box30328_2_gram99_left_eq : splitChild? row30328Orientation.signs box30328_2_gram99_run0 0 0 0 7 (85803722768117) false = box30328_2_gram99_left := by decide +kernel

private def box30328_2_gram99_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_2_gram99_run0 0 0 0 7 (85803722768117) true).map Grid.toRows)
private def box30328_2_gram99_right : Option (Grid 12) := box30328_2_gram99_rightRows.map Grid.ofRows
private theorem box30328_2_gram99_right_eq : splitChild? row30328Orientation.signs box30328_2_gram99_run0 0 0 0 7 (85803722768117) true = box30328_2_gram99_right := by decide +kernel

private def box30328_2_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_2_gram99_left.bind (run row30328Orientation.signs 32 0x742174b071b0b470b170b46074607430b410431064a942a940a990a69276907672b571a597a290a2a672a07260726052a432b0714031a6b076b072a032a0a270317075ba43b831b74296927672b571a597a26572a372a07260726052b07165b071b075a065a072a032a0ba70b370a270b170b31031b790a792a672b571a5a672a372a0726072b052b271b071a051a1b071b0b3a072a032a0a670a37072b571a5b073b3a2a372a172a0726072b052b271a05172a0ba703270a120712072b571a5a072b052b271a05172a0a120712072b571a5b0a5a072b271a05172a0a120712072b5a072b27172a0a07272a07120))).map Grid.toRows)
private def box30328_2_gram100_run0 : Option (Grid 12) := box30328_2_gram100_run0Rows.map Grid.ofRows
private theorem box30328_2_gram100_run0_eq : (box30328_2_gram99_left.bind (run row30328Orientation.signs 32 0x742174b071b0b470b170b46074607430b410431064a942a940a990a69276907672b571a597a290a2a672a07260726052a432b0714031a6b076b072a032a0a270317075ba43b831b74296927672b571a597a26572a372a07260726052b07165b071b075a065a072a032a0ba70b370a270b170b31031b790a792a672b571a5a672a372a0726072b052b271b071a051a1b071b0b3a072a032a0a670a37072b571a5b073b3a2a372a172a0726072b052b271a05172a0ba703270a120712072b571a5a072b052b271a05172a0a120712072b571a5b0a5a072b271a05172a0a120712072b5a072b27172a0a07272a07120)) = box30328_2_gram100_run0 := by decide +kernel

private def box30328_2_gram100_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_2_gram100_run0.bind (run row30328Orientation.signs 32 0x742174b071b0b470b170b46074607430b410431064a942a940a990a69276907672b571a597a290a2a672a07260726052a432b0714031a6b076b072a032a0a270317075ba43b831b74296927672b571a597a26572a372a07260726052b07165b071b075a065a072a032a0ba70b370a270b170b31031b790a792a672b571a5a672a372a0726072b052b271b071a051a1b071b0b3a072a032a0a670a37072b571a5b073b3a2a372a172a0726072b052))).map Grid.toRows)
private def box30328_2_gram100_run32 : Option (Grid 12) := box30328_2_gram100_run32Rows.map Grid.ofRows
private theorem box30328_2_gram100_run32_eq : (box30328_2_gram100_run0.bind (run row30328Orientation.signs 32 0x742174b071b0b470b170b46074607430b410431064a942a940a990a69276907672b571a597a290a2a672a07260726052a432b0714031a6b076b072a032a0a270317075ba43b831b74296927672b571a597a26572a372a07260726052b07165b071b075a065a072a032a0ba70b370a270b170b31031b790a792a672b571a5a672a372a0726072b052b271b071a051a1b071b0b3a072a032a0a670a37072b571a5b073b3a2a372a172a0726072b052)) = box30328_2_gram100_run32 := by decide +kernel

private def box30328_2_gram100_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_2_gram100_run32.bind (run row30328Orientation.signs 32 0x742174b071b0b470b170b46074607430b410431064a942a940a990a69276907672b571a597a290a2a672a07260726052a432b0714031a6b076b072a032a0a270317075ba43b831b74296927672b571a597a26572a372a07260726052b07165b071b075a065a072a032a0ba70b370))).map Grid.toRows)
private def box30328_2_gram100_run64 : Option (Grid 12) := box30328_2_gram100_run64Rows.map Grid.ofRows
private theorem box30328_2_gram100_run64_eq : (box30328_2_gram100_run32.bind (run row30328Orientation.signs 32 0x742174b071b0b470b170b46074607430b410431064a942a940a990a69276907672b571a597a290a2a672a07260726052a432b0714031a6b076b072a032a0a270317075ba43b831b74296927672b571a597a26572a372a07260726052b07165b071b075a065a072a032a0ba70b370)) = box30328_2_gram100_run64 := by decide +kernel

private def box30328_2_gram100_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_2_gram100_run64.bind (run row30328Orientation.signs 23 0x742174b071b0b470b170b46074607430b410431064a942a940a990a69276907672b571a597a290a2a672a0726072))).map Grid.toRows)
private def box30328_2_gram100_run96 : Option (Grid 12) := box30328_2_gram100_run96Rows.map Grid.ofRows
private theorem box30328_2_gram100_run96_eq : (box30328_2_gram100_run64.bind (run row30328Orientation.signs 23 0x742174b071b0b470b170b46074607430b410431064a942a940a990a69276907672b571a597a290a2a672a0726072)) = box30328_2_gram100_run96 := by decide +kernel

private theorem box30328_2_gram100_run : box30328_2_gram99_left.bind (run row30328Orientation.signs 119 0x742174b071b0b470b170b46074607430b410431064a942a940a990a69276907672b571a597a290a2a672a07260726052a432b0714031a6b076b072a032a0a270317075ba43b831b74296927672b571a597a26572a372a07260726052b07165b071b075a065a072a032a0ba70b370a270b170b31031b790a792a672b571a5a672a372a0726072b052b271b071a051a1b071b0b3a072a032a0a670a37072b571a5b073b3a2a372a172a0726072b052b271a05172a0ba703270a120712072b571a5a072b052b271a05172a0a120712072b571a5b0a5a072b271a05172a0a120712072b5a072b27172a0a07272a07120) = box30328_2_gram100_run96 :=
  run_from_eq row30328Orientation.signs 32 87 0x742174b071b0b470b170b46074607430b410431064a942a940a990a69276907672b571a597a290a2a672a07260726052a432b0714031a6b076b072a032a0a270317075ba43b831b74296927672b571a597a26572a372a07260726052b07165b071b075a065a072a032a0ba70b370a270b170b31031b790a792a672b571a5a672a372a0726072b052b271b071a051a1b071b0b3a072a032a0a670a37072b571a5b073b3a2a372a172a0726072b052b271a05172a0ba703270a120712072b571a5a072b052b271a05172a0a120712072b571a5b0a5a072b271a05172a0a120712072b5a072b27172a0a07272a07120 box30328_2_gram100_run0_eq (run_from_eq row30328Orientation.signs 32 55 0x742174b071b0b470b170b46074607430b410431064a942a940a990a69276907672b571a597a290a2a672a07260726052a432b0714031a6b076b072a032a0a270317075ba43b831b74296927672b571a597a26572a372a07260726052b07165b071b075a065a072a032a0ba70b370a270b170b31031b790a792a672b571a5a672a372a0726072b052b271b071a051a1b071b0b3a072a032a0a670a37072b571a5b073b3a2a372a172a0726072b052 box30328_2_gram100_run32_eq (run_from_eq row30328Orientation.signs 32 23 0x742174b071b0b470b170b46074607430b410431064a942a940a990a69276907672b571a597a290a2a672a07260726052a432b0714031a6b076b072a032a0a270317075ba43b831b74296927672b571a597a26572a372a07260726052b07165b071b075a065a072a032a0ba70b370 box30328_2_gram100_run64_eq (box30328_2_gram100_run96_eq)))

def box30328_2_gram100 : Tree 12 := .close 119 0x742174b071b0b470b170b46074607430b410431064a942a940a990a69276907672b571a597a290a2a672a07260726052a432b0714031a6b076b072a032a0a270317075ba43b831b74296927672b571a597a26572a372a07260726052b07165b071b075a065a072a032a0ba70b370a270b170b31031b790a792a672b571a5a672a372a0726072b052b271b071a051a1b071b0b3a072a032a0a670a37072b571a5b073b3a2a372a172a0726072b052b271a05172a0ba703270a120712072b571a5a072b052b271a05172a0a120712072b571a5b0a5a072b271a05172a0a120712072b5a072b27172a0a07272a07120
private theorem box30328_2_gram100_checked : box30328_2_gram100.checkToFrom row30328Orientation.signs (fun _ => false) box30328_2_gram99_left = true :=
  Tree.checkToFrom_close_eq box30328_2_gram100_run (by decide +kernel)

private def box30328_2_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_2_gram99_right.bind (run row30328Orientation.signs 5 0x72a0a07272a080737230))).map Grid.toRows)
private def box30328_2_gram101_run0 : Option (Grid 12) := box30328_2_gram101_run0Rows.map Grid.ofRows
private theorem box30328_2_gram101_run0_eq : (box30328_2_gram99_right.bind (run row30328Orientation.signs 5 0x72a0a07272a080737230)) = box30328_2_gram101_run0 := by decide +kernel

private theorem box30328_2_gram101_run : box30328_2_gram99_right.bind (run row30328Orientation.signs 5 0x72a0a07272a080737230) = box30328_2_gram101_run0 :=
  box30328_2_gram101_run0_eq

private def box30328_2_gram101_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_2_gram101_run0 0 0 5 7 (-181319325623257) false).map Grid.toRows)
private def box30328_2_gram101_left : Option (Grid 12) := box30328_2_gram101_leftRows.map Grid.ofRows
private theorem box30328_2_gram101_left_eq : splitChild? row30328Orientation.signs box30328_2_gram101_run0 0 0 5 7 (-181319325623257) false = box30328_2_gram101_left := by decide +kernel

private def box30328_2_gram101_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_2_gram101_run0 0 0 5 7 (-181319325623257) true).map Grid.toRows)
private def box30328_2_gram101_right : Option (Grid 12) := box30328_2_gram101_rightRows.map Grid.ofRows
private theorem box30328_2_gram101_right_eq : splitChild? row30328Orientation.signs box30328_2_gram101_run0 0 0 5 7 (-181319325623257) true = box30328_2_gram101_right := by decide +kernel

private def box30328_2_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_2_gram101_left.bind (run row30328Orientation.signs 32 0x319493a243a2a3729172a432425193413241421042a9927697a243a29172a4325432403142a943b89276b48397a243a2a372a43272a042a99276a25397a2a372a43272a0429693769276a25397a2a372a07272a064a992a6a253a672a3726372a072a432a6b072a0321053b74296a372a072607271b072a0b3703170321043b831b792a6b073a672a072a6b071b072a0b370b31031b772b571a5b073a0726072b052a051a1b0b3a0b21072b5b073a072b052b27171b0b3a072a0a37071a5b073b3a2a372a072b052a051327072b5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_2_gram102_run0 : Option (Grid 12) := box30328_2_gram102_run0Rows.map Grid.ofRows
private theorem box30328_2_gram102_run0_eq : (box30328_2_gram101_left.bind (run row30328Orientation.signs 32 0x319493a243a2a3729172a432425193413241421042a9927697a243a29172a4325432403142a943b89276b48397a243a2a372a43272a042a99276a25397a2a372a43272a0429693769276a25397a2a372a07272a064a992a6a253a672a3726372a072a432a6b072a0321053b74296a372a072607271b072a0b3703170321043b831b792a6b073a672a072a6b071b072a0b370b31031b772b571a5b073a0726072b052a051a1b0b3a0b21072b5b073a072b052b27171b0b3a072a0a37071a5b073b3a2a372a072b052a051327072b5a1b5b2a5ba75)) = box30328_2_gram102_run0 := by decide +kernel

private def box30328_2_gram102_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_2_gram102_run0.bind (run row30328Orientation.signs 32 0x319493a243a2a3729172a432425193413241421042a9927697a243a29172a4325432403142a943b89276b48397a243a2a372a43272a042a99276a25397a2a372a43272a0429693769276a25397a2a372a07272a064a992a6a253a672a3726372a072a432a6b072a0321053b74296a372a072607271b072a0b3703170321043b831b792a6b073a672a072a6b071b072a0b370b310))).map Grid.toRows)
private def box30328_2_gram102_run32 : Option (Grid 12) := box30328_2_gram102_run32Rows.map Grid.ofRows
private theorem box30328_2_gram102_run32_eq : (box30328_2_gram102_run0.bind (run row30328Orientation.signs 32 0x319493a243a2a3729172a432425193413241421042a9927697a243a29172a4325432403142a943b89276b48397a243a2a372a43272a042a99276a25397a2a372a43272a0429693769276a25397a2a372a07272a064a992a6a253a672a3726372a072a432a6b072a0321053b74296a372a072607271b072a0b3703170321043b831b792a6b073a672a072a6b071b072a0b370b310)) = box30328_2_gram102_run32 := by decide +kernel

private def box30328_2_gram102_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_2_gram102_run32.bind (run row30328Orientation.signs 32 0x319493a243a2a3729172a432425193413241421042a9927697a243a29172a4325432403142a943b89276b48397a243a2a372a43272a042a99276a25397a2a372a43272a0429693769276a25397a2a372a07272a0))).map Grid.toRows)
private def box30328_2_gram102_run64 : Option (Grid 12) := box30328_2_gram102_run64Rows.map Grid.ofRows
private theorem box30328_2_gram102_run64_eq : (box30328_2_gram102_run32.bind (run row30328Orientation.signs 32 0x319493a243a2a3729172a432425193413241421042a9927697a243a29172a4325432403142a943b89276b48397a243a2a372a43272a042a99276a25397a2a372a43272a0429693769276a25397a2a372a07272a0)) = box30328_2_gram102_run64 := by decide +kernel

private def box30328_2_gram102_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_2_gram102_run64.bind (run row30328Orientation.signs 10 0x319493a243a2a3729172a4324251934132414210))).map Grid.toRows)
private def box30328_2_gram102_run96 : Option (Grid 12) := box30328_2_gram102_run96Rows.map Grid.ofRows
private theorem box30328_2_gram102_run96_eq : (box30328_2_gram102_run64.bind (run row30328Orientation.signs 10 0x319493a243a2a3729172a4324251934132414210)) = box30328_2_gram102_run96 := by decide +kernel

private theorem box30328_2_gram102_run : box30328_2_gram101_left.bind (run row30328Orientation.signs 106 0x319493a243a2a3729172a432425193413241421042a9927697a243a29172a4325432403142a943b89276b48397a243a2a372a43272a042a99276a25397a2a372a43272a0429693769276a25397a2a372a07272a064a992a6a253a672a3726372a072a432a6b072a0321053b74296a372a072607271b072a0b3703170321043b831b792a6b073a672a072a6b071b072a0b370b31031b772b571a5b073a0726072b052a051a1b0b3a0b21072b5b073a072b052b27171b0b3a072a0a37071a5b073b3a2a372a072b052a051327072b5a1b5b2a5ba75) = box30328_2_gram102_run96 :=
  run_from_eq row30328Orientation.signs 32 74 0x319493a243a2a3729172a432425193413241421042a9927697a243a29172a4325432403142a943b89276b48397a243a2a372a43272a042a99276a25397a2a372a43272a0429693769276a25397a2a372a07272a064a992a6a253a672a3726372a072a432a6b072a0321053b74296a372a072607271b072a0b3703170321043b831b792a6b073a672a072a6b071b072a0b370b31031b772b571a5b073a0726072b052a051a1b0b3a0b21072b5b073a072b052b27171b0b3a072a0a37071a5b073b3a2a372a072b052a051327072b5a1b5b2a5ba75 box30328_2_gram102_run0_eq (run_from_eq row30328Orientation.signs 32 42 0x319493a243a2a3729172a432425193413241421042a9927697a243a29172a4325432403142a943b89276b48397a243a2a372a43272a042a99276a25397a2a372a43272a0429693769276a25397a2a372a07272a064a992a6a253a672a3726372a072a432a6b072a0321053b74296a372a072607271b072a0b3703170321043b831b792a6b073a672a072a6b071b072a0b370b310 box30328_2_gram102_run32_eq (run_from_eq row30328Orientation.signs 32 10 0x319493a243a2a3729172a432425193413241421042a9927697a243a29172a4325432403142a943b89276b48397a243a2a372a43272a042a99276a25397a2a372a43272a0429693769276a25397a2a372a07272a0 box30328_2_gram102_run64_eq (box30328_2_gram102_run96_eq)))

def box30328_2_gram102 : Tree 12 := .close 106 0x319493a243a2a3729172a432425193413241421042a9927697a243a29172a4325432403142a943b89276b48397a243a2a372a43272a042a99276a25397a2a372a43272a0429693769276a25397a2a372a07272a064a992a6a253a672a3726372a072a432a6b072a0321053b74296a372a072607271b072a0b3703170321043b831b792a6b073a672a072a6b071b072a0b370b31031b772b571a5b073a0726072b052a051a1b0b3a0b21072b5b073a072b052b27171b0b3a072a0a37071a5b073b3a2a372a072b052a051327072b5a1b5b2a5ba75
private theorem box30328_2_gram102_checked : box30328_2_gram102.checkToFrom row30328Orientation.signs (fun _ => false) box30328_2_gram101_left = true :=
  Tree.checkToFrom_close_eq box30328_2_gram102_run (by decide +kernel)

private def box30328_2_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_2_gram101_right.bind (run row30328Orientation.signs 32 0x8762873272a032a0867082b6867587a380a3a853a2538253a37265b082305320321053b7a8b5a0726072b071a05131707120b310721031b772b571a5b073a172b05271b0b3a0b2a072a071a5b073b3a2a372a072b052a0513270712072b5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_2_gram103_run0 : Option (Grid 12) := box30328_2_gram103_run0Rows.map Grid.ofRows
private theorem box30328_2_gram103_run0_eq : (box30328_2_gram101_right.bind (run row30328Orientation.signs 32 0x8762873272a032a0867082b6867587a380a3a853a2538253a37265b082305320321053b7a8b5a0726072b071a05131707120b310721031b772b571a5b073a172b05271b0b3a0b2a072a071a5b073b3a2a372a072b052a0513270712072b5a1b5b2a5ba75)) = box30328_2_gram103_run0 := by decide +kernel

private def box30328_2_gram103_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_2_gram103_run0.bind (run row30328Orientation.signs 18 0x8762873272a032a0867082b6867587a380a3a853a2538253a37265b082305320321053b7))).map Grid.toRows)
private def box30328_2_gram103_run32 : Option (Grid 12) := box30328_2_gram103_run32Rows.map Grid.ofRows
private theorem box30328_2_gram103_run32_eq : (box30328_2_gram103_run0.bind (run row30328Orientation.signs 18 0x8762873272a032a0867082b6867587a380a3a853a2538253a37265b082305320321053b7)) = box30328_2_gram103_run32 := by decide +kernel

private theorem box30328_2_gram103_run : box30328_2_gram101_right.bind (run row30328Orientation.signs 50 0x8762873272a032a0867082b6867587a380a3a853a2538253a37265b082305320321053b7a8b5a0726072b071a05131707120b310721031b772b571a5b073a172b05271b0b3a0b2a072a071a5b073b3a2a372a072b052a0513270712072b5a1b5b2a5ba75) = box30328_2_gram103_run32 :=
  run_from_eq row30328Orientation.signs 32 18 0x8762873272a032a0867082b6867587a380a3a853a2538253a37265b082305320321053b7a8b5a0726072b071a05131707120b310721031b772b571a5b073a172b05271b0b3a0b2a072a071a5b073b3a2a372a072b052a0513270712072b5a1b5b2a5ba75 box30328_2_gram103_run0_eq (box30328_2_gram103_run32_eq)

def box30328_2_gram103 : Tree 12 := .close 50 0x8762873272a032a0867082b6867587a380a3a853a2538253a37265b082305320321053b7a8b5a0726072b071a05131707120b310721031b772b571a5b073a172b05271b0b3a0b2a072a071a5b073b3a2a372a072b052a0513270712072b5a1b5b2a5ba75
private theorem box30328_2_gram103_checked : box30328_2_gram103.checkToFrom row30328Orientation.signs (fun _ => false) box30328_2_gram101_right = true :=
  Tree.checkToFrom_close_eq box30328_2_gram103_run (by decide +kernel)

def box30328_2_gram101 : Tree 12 := .split 5 0x72a0a07272a080737230 5 7 (-181319325623257) box30328_2_gram102 box30328_2_gram103
private theorem box30328_2_gram101_checked : box30328_2_gram101.checkToFrom row30328Orientation.signs (fun _ => false) box30328_2_gram99_right = true :=
  Tree.checkToFrom_split_eq box30328_2_gram101_run box30328_2_gram101_left_eq box30328_2_gram101_right_eq box30328_2_gram102_checked box30328_2_gram103_checked

def box30328_2_gram99 : Tree 12 := .split 6 0x31204210a0b5b052a0512150 0 7 (85803722768117) box30328_2_gram100 box30328_2_gram101
private theorem box30328_2_gram99_checked : box30328_2_gram99.checkToFrom row30328Orientation.signs (fun _ => false) box30328_2_gram98_left = true :=
  Tree.checkToFrom_split_eq box30328_2_gram99_run box30328_2_gram99_left_eq box30328_2_gram99_right_eq box30328_2_gram100_checked box30328_2_gram101_checked

private def box30328_2_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_2_gram98_right.bind (run row30328Orientation.signs 6 0x42106152b052a05140512150))).map Grid.toRows)
private def box30328_2_gram104_run0 : Option (Grid 12) := box30328_2_gram104_run0Rows.map Grid.ofRows
private theorem box30328_2_gram104_run0_eq : (box30328_2_gram98_right.bind (run row30328Orientation.signs 6 0x42106152b052a05140512150)) = box30328_2_gram104_run0 := by decide +kernel

private theorem box30328_2_gram104_run : box30328_2_gram98_right.bind (run row30328Orientation.signs 6 0x42106152b052a05140512150) = box30328_2_gram104_run0 :=
  box30328_2_gram104_run0_eq

private def box30328_2_gram104_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_2_gram104_run0 0 0 0 7 (85803722768117) false).map Grid.toRows)
private def box30328_2_gram104_left : Option (Grid 12) := box30328_2_gram104_leftRows.map Grid.ofRows
private theorem box30328_2_gram104_left_eq : splitChild? row30328Orientation.signs box30328_2_gram104_run0 0 0 0 7 (85803722768117) false = box30328_2_gram104_left := by decide +kernel

private def box30328_2_gram104_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_2_gram104_run0 0 0 0 7 (85803722768117) true).map Grid.toRows)
private def box30328_2_gram104_right : Option (Grid 12) := box30328_2_gram104_rightRows.map Grid.ofRows
private theorem box30328_2_gram104_right_eq : splitChild? row30328Orientation.signs box30328_2_gram104_run0 0 0 0 7 (85803722768117) true = box30328_2_gram104_right := by decide +kernel

private theorem box30328_2_gram105_run : box30328_2_gram104_left.bind (run row30328Orientation.signs 0 0x0) = box30328_2_gram104_left :=
  run_from_zero row30328Orientation.signs 0 box30328_2_gram104_left

private def box30328_2_gram105_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_2_gram104_left 0 0 5 7 (-181319325623257) false).map Grid.toRows)
private def box30328_2_gram105_left : Option (Grid 12) := box30328_2_gram105_leftRows.map Grid.ofRows
private theorem box30328_2_gram105_left_eq : splitChild? row30328Orientation.signs box30328_2_gram104_left 0 0 5 7 (-181319325623257) false = box30328_2_gram105_left := by decide +kernel

private def box30328_2_gram105_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_2_gram104_left 0 0 5 7 (-181319325623257) true).map Grid.toRows)
private def box30328_2_gram105_right : Option (Grid 12) := box30328_2_gram105_rightRows.map Grid.ofRows
private theorem box30328_2_gram105_right_eq : splitChild? row30328Orientation.signs box30328_2_gram104_left 0 0 5 7 (-181319325623257) true = box30328_2_gram105_right := by decide +kernel

private def box30328_2_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_2_gram105_left.bind (run row30328Orientation.signs 32 0x421042a940a990a790a6927621769076a25397a2a37261726072a432a051a6b076b0a1b072a032a0ba70a27061a943b853b74296927697a290a2a672a3729172a0726072b052b071a051a6b0a1b071b097a0b2a072a032a0ba70b370a270b17092a672b590a2a672a372a0726072b052b271b071a051a1b071b0b3a072a032a0a670a37092a672b571a5b0a5a672a172a0726072b052b271a05171b072a0712072b5a1b5a0b5b2a571a5b0a5ba75))).map Grid.toRows)
private def box30328_2_gram106_run0 : Option (Grid 12) := box30328_2_gram106_run0Rows.map Grid.ofRows
private theorem box30328_2_gram106_run0_eq : (box30328_2_gram105_left.bind (run row30328Orientation.signs 32 0x421042a940a990a790a6927621769076a25397a2a37261726072a432a051a6b076b0a1b072a032a0ba70a27061a943b853b74296927697a290a2a672a3729172a0726072b052b071a051a6b0a1b071b097a0b2a072a032a0ba70b370a270b17092a672b590a2a672a372a0726072b052b271b071a051a1b071b0b3a072a032a0a670a37092a672b571a5b0a5a672a172a0726072b052b271a05171b072a0712072b5a1b5a0b5b2a571a5b0a5ba75)) = box30328_2_gram106_run0 := by decide +kernel

private def box30328_2_gram106_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_2_gram106_run0.bind (run row30328Orientation.signs 32 0x421042a940a990a790a6927621769076a25397a2a37261726072a432a051a6b076b0a1b072a032a0ba70a27061a943b853b74296927697a290a2a672a3729172a0726072b052b071a051a6b0a1b071b097a0b2a072a032a0ba70b370a270b17092a672b590a2a672a372a0726072))).map Grid.toRows)
private def box30328_2_gram106_run32 : Option (Grid 12) := box30328_2_gram106_run32Rows.map Grid.ofRows
private theorem box30328_2_gram106_run32_eq : (box30328_2_gram106_run0.bind (run row30328Orientation.signs 32 0x421042a940a990a790a6927621769076a25397a2a37261726072a432a051a6b076b0a1b072a032a0ba70a27061a943b853b74296927697a290a2a672a3729172a0726072b052b071a051a6b0a1b071b097a0b2a072a032a0ba70b370a270b17092a672b590a2a672a372a0726072)) = box30328_2_gram106_run32 := by decide +kernel

private def box30328_2_gram106_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_2_gram106_run32.bind (run row30328Orientation.signs 23 0x421042a940a990a790a6927621769076a25397a2a37261726072a432a051a6b076b0a1b072a032a0ba70a27061a9))).map Grid.toRows)
private def box30328_2_gram106_run64 : Option (Grid 12) := box30328_2_gram106_run64Rows.map Grid.ofRows
private theorem box30328_2_gram106_run64_eq : (box30328_2_gram106_run32.bind (run row30328Orientation.signs 23 0x421042a940a990a790a6927621769076a25397a2a37261726072a432a051a6b076b0a1b072a032a0ba70a27061a9)) = box30328_2_gram106_run64 := by decide +kernel

private theorem box30328_2_gram106_run : box30328_2_gram105_left.bind (run row30328Orientation.signs 87 0x421042a940a990a790a6927621769076a25397a2a37261726072a432a051a6b076b0a1b072a032a0ba70a27061a943b853b74296927697a290a2a672a3729172a0726072b052b071a051a6b0a1b071b097a0b2a072a032a0ba70b370a270b17092a672b590a2a672a372a0726072b052b271b071a051a1b071b0b3a072a032a0a670a37092a672b571a5b0a5a672a172a0726072b052b271a05171b072a0712072b5a1b5a0b5b2a571a5b0a5ba75) = box30328_2_gram106_run64 :=
  run_from_eq row30328Orientation.signs 32 55 0x421042a940a990a790a6927621769076a25397a2a37261726072a432a051a6b076b0a1b072a032a0ba70a27061a943b853b74296927697a290a2a672a3729172a0726072b052b071a051a6b0a1b071b097a0b2a072a032a0ba70b370a270b17092a672b590a2a672a372a0726072b052b271b071a051a1b071b0b3a072a032a0a670a37092a672b571a5b0a5a672a172a0726072b052b271a05171b072a0712072b5a1b5a0b5b2a571a5b0a5ba75 box30328_2_gram106_run0_eq (run_from_eq row30328Orientation.signs 32 23 0x421042a940a990a790a6927621769076a25397a2a37261726072a432a051a6b076b0a1b072a032a0ba70a27061a943b853b74296927697a290a2a672a3729172a0726072b052b071a051a6b0a1b071b097a0b2a072a032a0ba70b370a270b17092a672b590a2a672a372a0726072 box30328_2_gram106_run32_eq (box30328_2_gram106_run64_eq))

def box30328_2_gram106 : Tree 12 := .close 87 0x421042a940a990a790a6927621769076a25397a2a37261726072a432a051a6b076b0a1b072a032a0ba70a27061a943b853b74296927697a290a2a672a3729172a0726072b052b071a051a6b0a1b071b097a0b2a072a032a0ba70b370a270b17092a672b590a2a672a372a0726072b052b271b071a051a1b071b0b3a072a032a0a670a37092a672b571a5b0a5a672a172a0726072b052b271a05171b072a0712072b5a1b5a0b5b2a571a5b0a5ba75
private theorem box30328_2_gram106_checked : box30328_2_gram106.checkToFrom row30328Orientation.signs (fun _ => false) box30328_2_gram105_left = true :=
  Tree.checkToFrom_close_eq box30328_2_gram106_run (by decide +kernel)

private def box30328_2_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_2_gram105_right.bind (run row30328Orientation.signs 32 0x6583865365726372537286b176b072a032a0a370a2706172a0726072b052b271b071a051a1b071b0721053a7b0a772b571a5a072b052b271a05172a0a3707120a0b7b0a772b5a1b5b2a571a5ba75))).map Grid.toRows)
private def box30328_2_gram107_run0 : Option (Grid 12) := box30328_2_gram107_run0Rows.map Grid.ofRows
private theorem box30328_2_gram107_run0_eq : (box30328_2_gram105_right.bind (run row30328Orientation.signs 32 0x6583865365726372537286b176b072a032a0a370a2706172a0726072b052b271b071a051a1b071b0721053a7b0a772b571a5a072b052b271a05172a0a3707120a0b7b0a772b5a1b5b2a571a5ba75)) = box30328_2_gram107_run0 := by decide +kernel

private def box30328_2_gram107_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_2_gram107_run0.bind (run row30328Orientation.signs 7 0x6583865365726372537286b176b0))).map Grid.toRows)
private def box30328_2_gram107_run32 : Option (Grid 12) := box30328_2_gram107_run32Rows.map Grid.ofRows
private theorem box30328_2_gram107_run32_eq : (box30328_2_gram107_run0.bind (run row30328Orientation.signs 7 0x6583865365726372537286b176b0)) = box30328_2_gram107_run32 := by decide +kernel

private theorem box30328_2_gram107_run : box30328_2_gram105_right.bind (run row30328Orientation.signs 39 0x6583865365726372537286b176b072a032a0a370a2706172a0726072b052b271b071a051a1b071b0721053a7b0a772b571a5a072b052b271a05172a0a3707120a0b7b0a772b5a1b5b2a571a5ba75) = box30328_2_gram107_run32 :=
  run_from_eq row30328Orientation.signs 32 7 0x6583865365726372537286b176b072a032a0a370a2706172a0726072b052b271b071a051a1b071b0721053a7b0a772b571a5a072b052b271a05172a0a3707120a0b7b0a772b5a1b5b2a571a5ba75 box30328_2_gram107_run0_eq (box30328_2_gram107_run32_eq)

def box30328_2_gram107 : Tree 12 := .close 39 0x6583865365726372537286b176b072a032a0a370a2706172a0726072b052b271b071a051a1b071b0721053a7b0a772b571a5a072b052b271a05172a0a3707120a0b7b0a772b5a1b5b2a571a5ba75
private theorem box30328_2_gram107_checked : box30328_2_gram107.checkToFrom row30328Orientation.signs (fun _ => false) box30328_2_gram105_right = true :=
  Tree.checkToFrom_close_eq box30328_2_gram107_run (by decide +kernel)

def box30328_2_gram105 : Tree 12 := .split 0 0x0 5 7 (-181319325623257) box30328_2_gram106 box30328_2_gram107
private theorem box30328_2_gram105_checked : box30328_2_gram105.checkToFrom row30328Orientation.signs (fun _ => false) box30328_2_gram104_left = true :=
  Tree.checkToFrom_split_eq box30328_2_gram105_run box30328_2_gram105_left_eq box30328_2_gram105_right_eq box30328_2_gram106_checked box30328_2_gram107_checked

private theorem box30328_2_gram108_run : box30328_2_gram104_right.bind (run row30328Orientation.signs 0 0x0) = box30328_2_gram104_right :=
  run_from_zero row30328Orientation.signs 0 box30328_2_gram104_right

private def box30328_2_gram108_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_2_gram104_right 0 0 5 7 (-181319325623257) false).map Grid.toRows)
private def box30328_2_gram108_left : Option (Grid 12) := box30328_2_gram108_leftRows.map Grid.ofRows
private theorem box30328_2_gram108_left_eq : splitChild? row30328Orientation.signs box30328_2_gram104_right 0 0 5 7 (-181319325623257) false = box30328_2_gram108_left := by decide +kernel

private def box30328_2_gram108_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_2_gram104_right 0 0 5 7 (-181319325623257) true).map Grid.toRows)
private def box30328_2_gram108_right : Option (Grid 12) := box30328_2_gram108_rightRows.map Grid.ofRows
private theorem box30328_2_gram108_right_eq : splitChild? row30328Orientation.signs box30328_2_gram104_right 0 0 5 7 (-181319325623257) true = box30328_2_gram108_right := by decide +kernel

private def box30328_2_gram109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_2_gram108_left.bind (run row30328Orientation.signs 32 0x64a9a372a43232a04296a37232a064a9a372a43232a053b792a64296a6b0a672a3726072b052a051a1b0b2a072a032a0b37043b892a6a0b5a672a372b052a051a6b0a1b0b2a072a032a0b370317031b7a0b5b073a3726072b052a051a1b071b0b3a0b2a072a032a0a37072b5a0b571a5b073b052a051a1b0b3a0b2a0a370a0b5b0a5b052a051a8b5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_2_gram109_run0 : Option (Grid 12) := box30328_2_gram109_run0Rows.map Grid.ofRows
private theorem box30328_2_gram109_run0_eq : (box30328_2_gram108_left.bind (run row30328Orientation.signs 32 0x64a9a372a43232a04296a37232a064a9a372a43232a053b792a64296a6b0a672a3726072b052a051a1b0b2a072a032a0b37043b892a6a0b5a672a372b052a051a6b0a1b0b2a072a032a0b370317031b7a0b5b073a3726072b052a051a1b071b0b3a0b2a072a032a0a37072b5a0b571a5b073b052a051a1b0b3a0b2a0a370a0b5b0a5b052a051a8b5a1b5b2a5ba75)) = box30328_2_gram109_run0 := by decide +kernel

private def box30328_2_gram109_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_2_gram109_run0.bind (run row30328Orientation.signs 32 0x64a9a372a43232a04296a37232a064a9a372a43232a053b792a64296a6b0a672a3726072b052a051a1b0b2a072a032a0b37043b892a6a0b5a672a372b052a051a6b0a1b0b2a072a032a0b3703170))).map Grid.toRows)
private def box30328_2_gram109_run32 : Option (Grid 12) := box30328_2_gram109_run32Rows.map Grid.ofRows
private theorem box30328_2_gram109_run32_eq : (box30328_2_gram109_run0.bind (run row30328Orientation.signs 32 0x64a9a372a43232a04296a37232a064a9a372a43232a053b792a64296a6b0a672a3726072b052a051a1b0b2a072a032a0b37043b892a6a0b5a672a372b052a051a6b0a1b0b2a072a032a0b3703170)) = box30328_2_gram109_run32 := by decide +kernel

private def box30328_2_gram109_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_2_gram109_run32.bind (run row30328Orientation.signs 7 0x64a9a372a43232a04296a37232a0))).map Grid.toRows)
private def box30328_2_gram109_run64 : Option (Grid 12) := box30328_2_gram109_run64Rows.map Grid.ofRows
private theorem box30328_2_gram109_run64_eq : (box30328_2_gram109_run32.bind (run row30328Orientation.signs 7 0x64a9a372a43232a04296a37232a0)) = box30328_2_gram109_run64 := by decide +kernel

private theorem box30328_2_gram109_run : box30328_2_gram108_left.bind (run row30328Orientation.signs 71 0x64a9a372a43232a04296a37232a064a9a372a43232a053b792a64296a6b0a672a3726072b052a051a1b0b2a072a032a0b37043b892a6a0b5a672a372b052a051a6b0a1b0b2a072a032a0b370317031b7a0b5b073a3726072b052a051a1b071b0b3a0b2a072a032a0a37072b5a0b571a5b073b052a051a1b0b3a0b2a0a370a0b5b0a5b052a051a8b5a1b5b2a5ba75) = box30328_2_gram109_run64 :=
  run_from_eq row30328Orientation.signs 32 39 0x64a9a372a43232a04296a37232a064a9a372a43232a053b792a64296a6b0a672a3726072b052a051a1b0b2a072a032a0b37043b892a6a0b5a672a372b052a051a6b0a1b0b2a072a032a0b370317031b7a0b5b073a3726072b052a051a1b071b0b3a0b2a072a032a0a37072b5a0b571a5b073b052a051a1b0b3a0b2a0a370a0b5b0a5b052a051a8b5a1b5b2a5ba75 box30328_2_gram109_run0_eq (run_from_eq row30328Orientation.signs 32 7 0x64a9a372a43232a04296a37232a064a9a372a43232a053b792a64296a6b0a672a3726072b052a051a1b0b2a072a032a0b37043b892a6a0b5a672a372b052a051a6b0a1b0b2a072a032a0b3703170 box30328_2_gram109_run32_eq (box30328_2_gram109_run64_eq))

private def box30328_2_gram109_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_2_gram109_run64 0 0 0 5 (145072879883514) false).map Grid.toRows)
private def box30328_2_gram109_left : Option (Grid 12) := box30328_2_gram109_leftRows.map Grid.ofRows
private theorem box30328_2_gram109_left_eq : splitChild? row30328Orientation.signs box30328_2_gram109_run64 0 0 0 5 (145072879883514) false = box30328_2_gram109_left := by decide +kernel

private def box30328_2_gram109_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_2_gram109_run64 0 0 0 5 (145072879883514) true).map Grid.toRows)
private def box30328_2_gram109_right : Option (Grid 12) := box30328_2_gram109_rightRows.map Grid.ofRows
private theorem box30328_2_gram109_right_eq : splitChild? row30328Orientation.signs box30328_2_gram109_run64 0 0 0 5 (145072879883514) true = box30328_2_gram109_right := by decide +kernel

private def box30328_2_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_2_gram109_left.bind (run row30328Orientation.signs 32 0xa2414231a421421042a99276a25397a243a2a372a43272a032a053b742969276a25397a2a372b3a072a032a064a953b792a6a253a672a372a432a6b0b3a072a032a031204296a0b5a372b052a05132a02150))).map Grid.toRows)
private def box30328_2_gram110_run0 : Option (Grid 12) := box30328_2_gram110_run0Rows.map Grid.ofRows
private theorem box30328_2_gram110_run0_eq : (box30328_2_gram109_left.bind (run row30328Orientation.signs 32 0xa2414231a421421042a99276a25397a243a2a372a43272a032a053b742969276a25397a2a372b3a072a032a064a953b792a6a253a672a372a432a6b0b3a072a032a031204296a0b5a372b052a05132a02150)) = box30328_2_gram110_run0 := by decide +kernel

private def box30328_2_gram110_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_2_gram110_run0.bind (run row30328Orientation.signs 9 0xa2414231a421421042a99276a25397a243a2))).map Grid.toRows)
private def box30328_2_gram110_run32 : Option (Grid 12) := box30328_2_gram110_run32Rows.map Grid.ofRows
private theorem box30328_2_gram110_run32_eq : (box30328_2_gram110_run0.bind (run row30328Orientation.signs 9 0xa2414231a421421042a99276a25397a243a2)) = box30328_2_gram110_run32 := by decide +kernel

private theorem box30328_2_gram110_run : box30328_2_gram109_left.bind (run row30328Orientation.signs 41 0xa2414231a421421042a99276a25397a243a2a372a43272a032a053b742969276a25397a2a372b3a072a032a064a953b792a6a253a672a372a432a6b0b3a072a032a031204296a0b5a372b052a05132a02150) = box30328_2_gram110_run32 :=
  run_from_eq row30328Orientation.signs 32 9 0xa2414231a421421042a99276a25397a243a2a372a43272a032a053b742969276a25397a2a372b3a072a032a064a953b792a6a253a672a372a432a6b0b3a072a032a031204296a0b5a372b052a05132a02150 box30328_2_gram110_run0_eq (box30328_2_gram110_run32_eq)

def box30328_2_gram110 : Tree 12 := .close 41 0xa2414231a421421042a99276a25397a243a2a372a43272a032a053b742969276a25397a2a372b3a072a032a064a953b792a6a253a672a372a432a6b0b3a072a032a031204296a0b5a372b052a05132a02150
private theorem box30328_2_gram110_checked : box30328_2_gram110.checkToFrom row30328Orientation.signs (fun _ => false) box30328_2_gram109_left = true :=
  Tree.checkToFrom_close_eq box30328_2_gram110_run (by decide +kernel)

private def box30328_2_gram111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_2_gram109_right.bind (run row30328Orientation.signs 32 0x60b880b6b0a560856583867380736372876260526532a05165b0a1b086a032a063b882b672b5a0b5a853a253825365b2a372b052605286a065a0b2a072a032a08230a0b5b0a58073a8538753a253b0526052a05165b05310))).map Grid.toRows)
private def box30328_2_gram111_run0 : Option (Grid 12) := box30328_2_gram111_run0Rows.map Grid.ofRows
private theorem box30328_2_gram111_run0_eq : (box30328_2_gram109_right.bind (run row30328Orientation.signs 32 0x60b880b6b0a560856583867380736372876260526532a05165b0a1b086a032a063b882b672b5a0b5a853a253825365b2a372b052605286a065a0b2a072a032a08230a0b5b0a58073a8538753a253b0526052a05165b05310)) = box30328_2_gram111_run0 := by decide +kernel

private def box30328_2_gram111_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_2_gram111_run0.bind (run row30328Orientation.signs 12 0x60b880b6b0a560856583867380736372876260526532a051))).map Grid.toRows)
private def box30328_2_gram111_run32 : Option (Grid 12) := box30328_2_gram111_run32Rows.map Grid.ofRows
private theorem box30328_2_gram111_run32_eq : (box30328_2_gram111_run0.bind (run row30328Orientation.signs 12 0x60b880b6b0a560856583867380736372876260526532a051)) = box30328_2_gram111_run32 := by decide +kernel

private theorem box30328_2_gram111_run : box30328_2_gram109_right.bind (run row30328Orientation.signs 44 0x60b880b6b0a560856583867380736372876260526532a05165b0a1b086a032a063b882b672b5a0b5a853a253825365b2a372b052605286a065a0b2a072a032a08230a0b5b0a58073a8538753a253b0526052a05165b05310) = box30328_2_gram111_run32 :=
  run_from_eq row30328Orientation.signs 32 12 0x60b880b6b0a560856583867380736372876260526532a05165b0a1b086a032a063b882b672b5a0b5a853a253825365b2a372b052605286a065a0b2a072a032a08230a0b5b0a58073a8538753a253b0526052a05165b05310 box30328_2_gram111_run0_eq (box30328_2_gram111_run32_eq)

def box30328_2_gram111 : Tree 12 := .close 44 0x60b880b6b0a560856583867380736372876260526532a05165b0a1b086a032a063b882b672b5a0b5a853a253825365b2a372b052605286a065a0b2a072a032a08230a0b5b0a58073a8538753a253b0526052a05165b05310
private theorem box30328_2_gram111_checked : box30328_2_gram111.checkToFrom row30328Orientation.signs (fun _ => false) box30328_2_gram109_right = true :=
  Tree.checkToFrom_close_eq box30328_2_gram111_run (by decide +kernel)

def box30328_2_gram109 : Tree 12 := .split 71 0x64a9a372a43232a04296a37232a064a9a372a43232a053b792a64296a6b0a672a3726072b052a051a1b0b2a072a032a0b37043b892a6a0b5a672a372b052a051a6b0a1b0b2a072a032a0b370317031b7a0b5b073a3726072b052a051a1b071b0b3a0b2a072a032a0a37072b5a0b571a5b073b052a051a1b0b3a0b2a0a370a0b5b0a5b052a051a8b5a1b5b2a5ba75 0 5 (145072879883514) box30328_2_gram110 box30328_2_gram111
private theorem box30328_2_gram109_checked : box30328_2_gram109.checkToFrom row30328Orientation.signs (fun _ => false) box30328_2_gram108_left = true :=
  Tree.checkToFrom_split_eq box30328_2_gram109_run box30328_2_gram109_left_eq box30328_2_gram109_right_eq box30328_2_gram110_checked box30328_2_gram111_checked

private def box30328_2_gram112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_2_gram108_right.bind (run row30328Orientation.signs 32 0x917671a591a4a194617497a274a2a43272a032a064a942a961a992769176a25397a2a372a17291726172a072a43272a032a061a943b853b792a64296a253a3729172a051a6b0a1b071b0b3a072a032a0531053b792a697a2a672a372a0726072b05274b1b271b071a051a6b0a1b071b0b3a072a032a0317031b792a672b571a5b3a2a672a372a0726072b052b271b071a051a1b071b072a032a0a370712072b5a0b571a5b0a5b052a051a1b0b2a0b0a5a072b052a05172a072b5a1b5a0b5b2a5ba75))).map Grid.toRows)
private def box30328_2_gram112_run0 : Option (Grid 12) := box30328_2_gram112_run0Rows.map Grid.ofRows
private theorem box30328_2_gram112_run0_eq : (box30328_2_gram108_right.bind (run row30328Orientation.signs 32 0x917671a591a4a194617497a274a2a43272a032a064a942a961a992769176a25397a2a372a17291726172a072a43272a032a061a943b853b792a64296a253a3729172a051a6b0a1b071b0b3a072a032a0531053b792a697a2a672a372a0726072b05274b1b271b071a051a6b0a1b071b0b3a072a032a0317031b792a672b571a5b3a2a672a372a0726072b052b271b071a051a1b071b072a032a0a370712072b5a0b571a5b0a5b052a051a1b0b2a0b0a5a072b052a05172a072b5a1b5a0b5b2a5ba75)) = box30328_2_gram112_run0 := by decide +kernel

private def box30328_2_gram112_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_2_gram112_run0.bind (run row30328Orientation.signs 32 0x917671a591a4a194617497a274a2a43272a032a064a942a961a992769176a25397a2a372a17291726172a072a43272a032a061a943b853b792a64296a253a3729172a051a6b0a1b071b0b3a072a032a0531053b792a697a2a672a372a0726072b05274b1b271b071a051a6b0a1b071b0b3a072a032a0317031b792a672b571a5b3a2))).map Grid.toRows)
private def box30328_2_gram112_run32 : Option (Grid 12) := box30328_2_gram112_run32Rows.map Grid.ofRows
private theorem box30328_2_gram112_run32_eq : (box30328_2_gram112_run0.bind (run row30328Orientation.signs 32 0x917671a591a4a194617497a274a2a43272a032a064a942a961a992769176a25397a2a372a17291726172a072a43272a032a061a943b853b792a64296a253a3729172a051a6b0a1b071b0b3a072a032a0531053b792a697a2a672a372a0726072b05274b1b271b071a051a6b0a1b071b0b3a072a032a0317031b792a672b571a5b3a2)) = box30328_2_gram112_run32 := by decide +kernel

private def box30328_2_gram112_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_2_gram112_run32.bind (run row30328Orientation.signs 32 0x917671a591a4a194617497a274a2a43272a032a064a942a961a992769176a25397a2a372a17291726172a072a43272a032a061a943b853b792a64296a253a3729172))).map Grid.toRows)
private def box30328_2_gram112_run64 : Option (Grid 12) := box30328_2_gram112_run64Rows.map Grid.ofRows
private theorem box30328_2_gram112_run64_eq : (box30328_2_gram112_run32.bind (run row30328Orientation.signs 32 0x917671a591a4a194617497a274a2a43272a032a064a942a961a992769176a25397a2a372a17291726172a072a43272a032a061a943b853b792a64296a253a3729172)) = box30328_2_gram112_run64 := by decide +kernel

private def box30328_2_gram112_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_2_gram112_run64.bind (run row30328Orientation.signs 1 0x9176))).map Grid.toRows)
private def box30328_2_gram112_run96 : Option (Grid 12) := box30328_2_gram112_run96Rows.map Grid.ofRows
private theorem box30328_2_gram112_run96_eq : (box30328_2_gram112_run64.bind (run row30328Orientation.signs 1 0x9176)) = box30328_2_gram112_run96 := by decide +kernel

private theorem box30328_2_gram112_run : box30328_2_gram108_right.bind (run row30328Orientation.signs 97 0x917671a591a4a194617497a274a2a43272a032a064a942a961a992769176a25397a2a372a17291726172a072a43272a032a061a943b853b792a64296a253a3729172a051a6b0a1b071b0b3a072a032a0531053b792a697a2a672a372a0726072b05274b1b271b071a051a6b0a1b071b0b3a072a032a0317031b792a672b571a5b3a2a672a372a0726072b052b271b071a051a1b071b072a032a0a370712072b5a0b571a5b0a5b052a051a1b0b2a0b0a5a072b052a05172a072b5a1b5a0b5b2a5ba75) = box30328_2_gram112_run96 :=
  run_from_eq row30328Orientation.signs 32 65 0x917671a591a4a194617497a274a2a43272a032a064a942a961a992769176a25397a2a372a17291726172a072a43272a032a061a943b853b792a64296a253a3729172a051a6b0a1b071b0b3a072a032a0531053b792a697a2a672a372a0726072b05274b1b271b071a051a6b0a1b071b0b3a072a032a0317031b792a672b571a5b3a2a672a372a0726072b052b271b071a051a1b071b072a032a0a370712072b5a0b571a5b0a5b052a051a1b0b2a0b0a5a072b052a05172a072b5a1b5a0b5b2a5ba75 box30328_2_gram112_run0_eq (run_from_eq row30328Orientation.signs 32 33 0x917671a591a4a194617497a274a2a43272a032a064a942a961a992769176a25397a2a372a17291726172a072a43272a032a061a943b853b792a64296a253a3729172a051a6b0a1b071b0b3a072a032a0531053b792a697a2a672a372a0726072b05274b1b271b071a051a6b0a1b071b0b3a072a032a0317031b792a672b571a5b3a2 box30328_2_gram112_run32_eq (run_from_eq row30328Orientation.signs 32 1 0x917671a591a4a194617497a274a2a43272a032a064a942a961a992769176a25397a2a372a17291726172a072a43272a032a061a943b853b792a64296a253a3729172 box30328_2_gram112_run64_eq (box30328_2_gram112_run96_eq)))

def box30328_2_gram112 : Tree 12 := .close 97 0x917671a591a4a194617497a274a2a43272a032a064a942a961a992769176a25397a2a372a17291726172a072a43272a032a061a943b853b792a64296a253a3729172a051a6b0a1b071b0b3a072a032a0531053b792a697a2a672a372a0726072b05274b1b271b071a051a6b0a1b071b0b3a072a032a0317031b792a672b571a5b3a2a672a372a0726072b052b271b071a051a1b071b072a032a0a370712072b5a0b571a5b0a5b052a051a1b0b2a0b0a5a072b052a05172a072b5a1b5a0b5b2a5ba75
private theorem box30328_2_gram112_checked : box30328_2_gram112.checkToFrom row30328Orientation.signs (fun _ => false) box30328_2_gram108_right = true :=
  Tree.checkToFrom_close_eq box30328_2_gram112_run (by decide +kernel)

def box30328_2_gram108 : Tree 12 := .split 0 0x0 5 7 (-181319325623257) box30328_2_gram109 box30328_2_gram112
private theorem box30328_2_gram108_checked : box30328_2_gram108.checkToFrom row30328Orientation.signs (fun _ => false) box30328_2_gram104_right = true :=
  Tree.checkToFrom_split_eq box30328_2_gram108_run box30328_2_gram108_left_eq box30328_2_gram108_right_eq box30328_2_gram109_checked box30328_2_gram112_checked

def box30328_2_gram104 : Tree 12 := .split 6 0x42106152b052a05140512150 0 7 (85803722768117) box30328_2_gram105 box30328_2_gram108
private theorem box30328_2_gram104_checked : box30328_2_gram104.checkToFrom row30328Orientation.signs (fun _ => false) box30328_2_gram98_right = true :=
  Tree.checkToFrom_split_eq box30328_2_gram104_run box30328_2_gram104_left_eq box30328_2_gram104_right_eq box30328_2_gram105_checked box30328_2_gram108_checked

def box30328_2_gram98 : Tree 12 := .split 5 0x71a572b5a1b5b2a5ba75 0 5 (133219048460435) box30328_2_gram99 box30328_2_gram104
theorem box30328_2_gram98_checked : box30328_2_gram98.checkToFrom row30328Orientation.signs (fun _ => false) box30328_2_gram97_left = true :=
  Tree.checkToFrom_split_eq box30328_2_gram98_run box30328_2_gram98_left_eq box30328_2_gram98_right_eq box30328_2_gram99_checked box30328_2_gram104_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
