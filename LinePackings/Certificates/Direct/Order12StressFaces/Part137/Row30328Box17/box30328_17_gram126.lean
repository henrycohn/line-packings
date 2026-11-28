module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box17.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box17.Bounds

/-! # Gram checks for row 30328 on coherence interval 17

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_17_gram126_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram125_left.bind (run row30328Orientation.signs 1 0x2150))).map Grid.toRows)
private def box30328_17_gram126_run0 : Option (Grid 12) := box30328_17_gram126_run0Rows.map Grid.ofRows
private theorem box30328_17_gram126_run0_eq : (box30328_17_gram125_left.bind (run row30328Orientation.signs 1 0x2150)) = box30328_17_gram126_run0 := by decide +kernel

private theorem box30328_17_gram126_run : box30328_17_gram125_left.bind (run row30328Orientation.signs 1 0x2150) = box30328_17_gram126_run0 :=
  box30328_17_gram126_run0_eq

private def box30328_17_gram126_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_17_gram126_run0 0 0 5 7 (-185622415560506) false).map Grid.toRows)
private def box30328_17_gram126_left : Option (Grid 12) := box30328_17_gram126_leftRows.map Grid.ofRows
private theorem box30328_17_gram126_left_eq : splitChild? row30328Orientation.signs box30328_17_gram126_run0 0 0 5 7 (-185622415560506) false = box30328_17_gram126_left := by decide +kernel

private def box30328_17_gram126_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_17_gram126_run0 0 0 5 7 (-185622415560506) true).map Grid.toRows)
private def box30328_17_gram126_right : Option (Grid 12) := box30328_17_gram126_rightRows.map Grid.ofRows
private theorem box30328_17_gram126_right_eq : splitChild? row30328Orientation.signs box30328_17_gram126_run0 0 0 5 7 (-185622415560506) true = box30328_17_gram126_right := by decide +kernel

private def box30328_17_gram127_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram126_left.bind (run row30328Orientation.signs 32 0xb3a0a8b5a372b07172a032a0ba70a37072b571a5b073a172a0726072b271a051a1b071b0b3a072a0a37072b5a072b052b271a051a1b071b072a071a5b0a5a072b052a05172b5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_17_gram127_run0 : Option (Grid 12) := box30328_17_gram127_run0Rows.map Grid.ofRows
private theorem box30328_17_gram127_run0_eq : (box30328_17_gram126_left.bind (run row30328Orientation.signs 32 0xb3a0a8b5a372b07172a032a0ba70a37072b571a5b073a172a0726072b271a051a1b071b0b3a072a0a37072b5a072b052b271a051a1b071b072a071a5b0a5a072b052a05172b5a1b5b2a5ba75)) = box30328_17_gram127_run0 := by decide +kernel

private def box30328_17_gram127_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram127_run0.bind (run row30328Orientation.signs 6 0xb3a0a8b5a372b07172a032a0))).map Grid.toRows)
private def box30328_17_gram127_run32 : Option (Grid 12) := box30328_17_gram127_run32Rows.map Grid.ofRows
private theorem box30328_17_gram127_run32_eq : (box30328_17_gram127_run0.bind (run row30328Orientation.signs 6 0xb3a0a8b5a372b07172a032a0)) = box30328_17_gram127_run32 := by decide +kernel

private theorem box30328_17_gram127_run : box30328_17_gram126_left.bind (run row30328Orientation.signs 38 0xb3a0a8b5a372b07172a032a0ba70a37072b571a5b073a172a0726072b271a051a1b071b0b3a072a0a37072b5a072b052b271a051a1b071b072a071a5b0a5a072b052a05172b5a1b5b2a5ba75) = box30328_17_gram127_run32 :=
  run_from_eq row30328Orientation.signs 32 6 0xb3a0a8b5a372b07172a032a0ba70a37072b571a5b073a172a0726072b271a051a1b071b0b3a072a0a37072b5a072b052b271a051a1b071b072a071a5b0a5a072b052a05172b5a1b5b2a5ba75 box30328_17_gram127_run0_eq (box30328_17_gram127_run32_eq)

private def box30328_17_gram127_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_17_gram127_run32 0 0 0 5 (126464569001375) false).map Grid.toRows)
private def box30328_17_gram127_left : Option (Grid 12) := box30328_17_gram127_leftRows.map Grid.ofRows
private theorem box30328_17_gram127_left_eq : splitChild? row30328Orientation.signs box30328_17_gram127_run32 0 0 0 5 (126464569001375) false = box30328_17_gram127_left := by decide +kernel

private def box30328_17_gram127_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_17_gram127_run32 0 0 0 5 (126464569001375) true).map Grid.toRows)
private def box30328_17_gram127_right : Option (Grid 12) := box30328_17_gram127_rightRows.map Grid.ofRows
private theorem box30328_17_gram127_right_eq : splitChild? row30328Orientation.signs box30328_17_gram127_run32 0 0 0 5 (126464569001375) true = box30328_17_gram127_right := by decide +kernel

private def box30328_17_gram128_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram127_left.bind (run row30328Orientation.signs 30 0x65b071b086ba92a6a853a672a372b071421032104031a6b071b0317043b853b731b7a0726072b07171b065a072a0ba70a670b3703120b052a0512150))).map Grid.toRows)
private def box30328_17_gram128_run0 : Option (Grid 12) := box30328_17_gram128_run0Rows.map Grid.ofRows
private theorem box30328_17_gram128_run0_eq : (box30328_17_gram127_left.bind (run row30328Orientation.signs 30 0x65b071b086ba92a6a853a672a372b071421032104031a6b071b0317043b853b731b7a0726072b07171b065a072a0ba70a670b3703120b052a0512150)) = box30328_17_gram128_run0 := by decide +kernel

private theorem box30328_17_gram128_run : box30328_17_gram127_left.bind (run row30328Orientation.signs 30 0x65b071b086ba92a6a853a672a372b071421032104031a6b071b0317043b853b731b7a0726072b07171b065a072a0ba70a670b3703120b052a0512150) = box30328_17_gram128_run0 :=
  box30328_17_gram128_run0_eq

private def box30328_17_gram128_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_17_gram128_run0 0 0 0 7 (80379861973070) false).map Grid.toRows)
private def box30328_17_gram128_left : Option (Grid 12) := box30328_17_gram128_leftRows.map Grid.ofRows
private theorem box30328_17_gram128_left_eq : splitChild? row30328Orientation.signs box30328_17_gram128_run0 0 0 0 7 (80379861973070) false = box30328_17_gram128_left := by decide +kernel

private def box30328_17_gram128_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_17_gram128_run0 0 0 0 7 (80379861973070) true).map Grid.toRows)
private def box30328_17_gram128_right : Option (Grid 12) := box30328_17_gram128_rightRows.map Grid.ofRows
private theorem box30328_17_gram128_right_eq : splitChild? row30328Orientation.signs box30328_17_gram128_run0 0 0 0 7 (80379861973070) true = box30328_17_gram128_right := by decide +kernel

private def box30328_17_gram129_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram128_left.bind (run row30328Orientation.signs 27 0x71969184987291726172873276b071b097a072a08130321082b680b6865390a265726372a0726072b271b071a270b170317071207210))).map Grid.toRows)
private def box30328_17_gram129_run0 : Option (Grid 12) := box30328_17_gram129_run0Rows.map Grid.ofRows
private theorem box30328_17_gram129_run0_eq : (box30328_17_gram128_left.bind (run row30328Orientation.signs 27 0x71969184987291726172873276b071b097a072a08130321082b680b6865390a265726372a0726072b271b071a270b170317071207210)) = box30328_17_gram129_run0 := by decide +kernel

private theorem box30328_17_gram129_run : box30328_17_gram128_left.bind (run row30328Orientation.signs 27 0x71969184987291726172873276b071b097a072a08130321082b680b6865390a265726372a0726072b271b071a270b170317071207210) = box30328_17_gram129_run0 :=
  box30328_17_gram129_run0_eq

def box30328_17_gram129 : Tree 12 := .close 27 0x71969184987291726172873276b071b097a072a08130321082b680b6865390a265726372a0726072b271b071a270b170317071207210
private theorem box30328_17_gram129_checked : box30328_17_gram129.checkToFrom row30328Orientation.signs (fun _ => false) box30328_17_gram128_left = true :=
  Tree.checkToFrom_close_eq box30328_17_gram129_run (by decide +kernel)

private def box30328_17_gram130_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram128_right.bind (run row30328Orientation.signs 32 0x64a94296a43264a94296a43264a94296a43264a963b84296a43264a943b84296a432a6b0b41086ba64a94296a853a253a3726072a432403165b072a064a992a64296a432a6b064a94296a372a0726072a43264a943b892a64296a253a672a372a4324271a6b072a0b410741064a9a253a372a0726072a432403172a043b8a253a37242715320b4107410321042314031b3703170))).map Grid.toRows)
private def box30328_17_gram130_run0 : Option (Grid 12) := box30328_17_gram130_run0Rows.map Grid.ofRows
private theorem box30328_17_gram130_run0_eq : (box30328_17_gram128_right.bind (run row30328Orientation.signs 32 0x64a94296a43264a94296a43264a94296a43264a963b84296a43264a943b84296a432a6b0b41086ba64a94296a853a253a3726072a432403165b072a064a992a64296a432a6b064a94296a372a0726072a43264a943b892a64296a253a672a372a4324271a6b072a0b410741064a9a253a372a0726072a432403172a043b8a253a37242715320b4107410321042314031b3703170)) = box30328_17_gram130_run0 := by decide +kernel

private def box30328_17_gram130_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram130_run0.bind (run row30328Orientation.signs 32 0x64a94296a43264a94296a43264a94296a43264a963b84296a43264a943b84296a432a6b0b41086ba64a94296a853a253a3726072a432403165b072a064a992a64296a432a6b064a94296a372a0726072a43264a9))).map Grid.toRows)
private def box30328_17_gram130_run32 : Option (Grid 12) := box30328_17_gram130_run32Rows.map Grid.ofRows
private theorem box30328_17_gram130_run32_eq : (box30328_17_gram130_run0.bind (run row30328Orientation.signs 32 0x64a94296a43264a94296a43264a94296a43264a963b84296a43264a943b84296a432a6b0b41086ba64a94296a853a253a3726072a432403165b072a064a992a64296a432a6b064a94296a372a0726072a43264a9)) = box30328_17_gram130_run32 := by decide +kernel

private def box30328_17_gram130_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram130_run32.bind (run row30328Orientation.signs 10 0x64a94296a43264a94296a43264a94296a43264a9))).map Grid.toRows)
private def box30328_17_gram130_run64 : Option (Grid 12) := box30328_17_gram130_run64Rows.map Grid.ofRows
private theorem box30328_17_gram130_run64_eq : (box30328_17_gram130_run32.bind (run row30328Orientation.signs 10 0x64a94296a43264a94296a43264a94296a43264a9)) = box30328_17_gram130_run64 := by decide +kernel

private theorem box30328_17_gram130_run : box30328_17_gram128_right.bind (run row30328Orientation.signs 74 0x64a94296a43264a94296a43264a94296a43264a963b84296a43264a943b84296a432a6b0b41086ba64a94296a853a253a3726072a432403165b072a064a992a64296a432a6b064a94296a372a0726072a43264a943b892a64296a253a672a372a4324271a6b072a0b410741064a9a253a372a0726072a432403172a043b8a253a37242715320b4107410321042314031b3703170) = box30328_17_gram130_run64 :=
  run_from_eq row30328Orientation.signs 32 42 0x64a94296a43264a94296a43264a94296a43264a963b84296a43264a943b84296a432a6b0b41086ba64a94296a853a253a3726072a432403165b072a064a992a64296a432a6b064a94296a372a0726072a43264a943b892a64296a253a672a372a4324271a6b072a0b410741064a9a253a372a0726072a432403172a043b8a253a37242715320b4107410321042314031b3703170 box30328_17_gram130_run0_eq (run_from_eq row30328Orientation.signs 32 10 0x64a94296a43264a94296a43264a94296a43264a963b84296a43264a943b84296a432a6b0b41086ba64a94296a853a253a3726072a432403165b072a064a992a64296a432a6b064a94296a372a0726072a43264a9 box30328_17_gram130_run32_eq (box30328_17_gram130_run64_eq))

private def box30328_17_gram130_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_17_gram130_run64 0 0 5 7 (-196367610930707) false).map Grid.toRows)
private def box30328_17_gram130_left : Option (Grid 12) := box30328_17_gram130_leftRows.map Grid.ofRows
private theorem box30328_17_gram130_left_eq : splitChild? row30328Orientation.signs box30328_17_gram130_run64 0 0 5 7 (-196367610930707) false = box30328_17_gram130_left := by decide +kernel

private def box30328_17_gram130_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_17_gram130_run64 0 0 5 7 (-196367610930707) true).map Grid.toRows)
private def box30328_17_gram130_right : Option (Grid 12) := box30328_17_gram130_rightRows.map Grid.ofRows
private theorem box30328_17_gram130_right_eq : splitChild? row30328Orientation.signs box30328_17_gram130_run64 0 0 5 7 (-196367610930707) true = box30328_17_gram130_right := by decide +kernel

private def box30328_17_gram131_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram130_left.bind (run row30328Orientation.signs 30 0xa64343a2a672a372a342a4326432436163416431423172a0321064a963b88653a25343a2a37263726172a432a6b0317086ba53b7429672b571a5ba75))).map Grid.toRows)
private def box30328_17_gram131_run0 : Option (Grid 12) := box30328_17_gram131_run0Rows.map Grid.ofRows
private theorem box30328_17_gram131_run0_eq : (box30328_17_gram130_left.bind (run row30328Orientation.signs 30 0xa64343a2a672a372a342a4326432436163416431423172a0321064a963b88653a25343a2a37263726172a432a6b0317086ba53b7429672b571a5ba75)) = box30328_17_gram131_run0 := by decide +kernel

private theorem box30328_17_gram131_run : box30328_17_gram130_left.bind (run row30328Orientation.signs 30 0xa64343a2a672a372a342a4326432436163416431423172a0321064a963b88653a25343a2a37263726172a432a6b0317086ba53b7429672b571a5ba75) = box30328_17_gram131_run0 :=
  box30328_17_gram131_run0_eq

def box30328_17_gram131 : Tree 12 := .close 30 0xa64343a2a672a372a342a4326432436163416431423172a0321064a963b88653a25343a2a37263726172a432a6b0317086ba53b7429672b571a5ba75
private theorem box30328_17_gram131_checked : box30328_17_gram131.checkToFrom row30328Orientation.signs (fun _ => false) box30328_17_gram130_left = true :=
  Tree.checkToFrom_close_eq box30328_17_gram131_run (by decide +kernel)

private def box30328_17_gram132_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram130_right.bind (run row30328Orientation.signs 31 0x6341431064a963b843b840a6b483865343a2a6726572a37263726172a07260726052a432a6b065b0a2703170721064a953b7b0a7429672b571a5ba75a432))).map Grid.toRows)
private def box30328_17_gram132_run0 : Option (Grid 12) := box30328_17_gram132_run0Rows.map Grid.ofRows
private theorem box30328_17_gram132_run0_eq : (box30328_17_gram130_right.bind (run row30328Orientation.signs 31 0x6341431064a963b843b840a6b483865343a2a6726572a37263726172a07260726052a432a6b065b0a2703170721064a953b7b0a7429672b571a5ba75a432)) = box30328_17_gram132_run0 := by decide +kernel

private theorem box30328_17_gram132_run : box30328_17_gram130_right.bind (run row30328Orientation.signs 31 0x6341431064a963b843b840a6b483865343a2a6726572a37263726172a07260726052a432a6b065b0a2703170721064a953b7b0a7429672b571a5ba75a432) = box30328_17_gram132_run0 :=
  box30328_17_gram132_run0_eq

def box30328_17_gram132 : Tree 12 := .close 31 0x6341431064a963b843b840a6b483865343a2a6726572a37263726172a07260726052a432a6b065b0a2703170721064a953b7b0a7429672b571a5ba75a432
private theorem box30328_17_gram132_checked : box30328_17_gram132.checkToFrom row30328Orientation.signs (fun _ => false) box30328_17_gram130_right = true :=
  Tree.checkToFrom_close_eq box30328_17_gram132_run (by decide +kernel)

def box30328_17_gram130 : Tree 12 := .split 74 0x64a94296a43264a94296a43264a94296a43264a963b84296a43264a943b84296a432a6b0b41086ba64a94296a853a253a3726072a432403165b072a064a992a64296a432a6b064a94296a372a0726072a43264a943b892a64296a253a672a372a4324271a6b072a0b410741064a9a253a372a0726072a432403172a043b8a253a37242715320b4107410321042314031b3703170 5 7 (-196367610930707) box30328_17_gram131 box30328_17_gram132
private theorem box30328_17_gram130_checked : box30328_17_gram130.checkToFrom row30328Orientation.signs (fun _ => false) box30328_17_gram128_right = true :=
  Tree.checkToFrom_split_eq box30328_17_gram130_run box30328_17_gram130_left_eq box30328_17_gram130_right_eq box30328_17_gram131_checked box30328_17_gram132_checked

def box30328_17_gram128 : Tree 12 := .split 30 0x65b071b086ba92a6a853a672a372b071421032104031a6b071b0317043b853b731b7a0726072b07171b065a072a0ba70a670b3703120b052a0512150 0 7 (80379861973070) box30328_17_gram129 box30328_17_gram130
private theorem box30328_17_gram128_checked : box30328_17_gram128.checkToFrom row30328Orientation.signs (fun _ => false) box30328_17_gram127_left = true :=
  Tree.checkToFrom_split_eq box30328_17_gram128_run box30328_17_gram128_left_eq box30328_17_gram128_right_eq box30328_17_gram129_checked box30328_17_gram130_checked

private def box30328_17_gram133_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram127_right.bind (run row30328Orientation.signs 10 0xb07131b771b065a0ba70a670ba50b052a0512150))).map Grid.toRows)
private def box30328_17_gram133_run0 : Option (Grid 12) := box30328_17_gram133_run0Rows.map Grid.ofRows
private theorem box30328_17_gram133_run0_eq : (box30328_17_gram127_right.bind (run row30328Orientation.signs 10 0xb07131b771b065a0ba70a670ba50b052a0512150)) = box30328_17_gram133_run0 := by decide +kernel

private theorem box30328_17_gram133_run : box30328_17_gram127_right.bind (run row30328Orientation.signs 10 0xb07131b771b065a0ba70a670ba50b052a0512150) = box30328_17_gram133_run0 :=
  box30328_17_gram133_run0_eq

private def box30328_17_gram133_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_17_gram133_run0 0 0 0 7 (80379861973070) false).map Grid.toRows)
private def box30328_17_gram133_left : Option (Grid 12) := box30328_17_gram133_leftRows.map Grid.ofRows
private theorem box30328_17_gram133_left_eq : splitChild? row30328Orientation.signs box30328_17_gram133_run0 0 0 0 7 (80379861973070) false = box30328_17_gram133_left := by decide +kernel

private def box30328_17_gram133_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_17_gram133_run0 0 0 0 7 (80379861973070) true).map Grid.toRows)
private def box30328_17_gram133_right : Option (Grid 12) := box30328_17_gram133_rightRows.map Grid.ofRows
private theorem box30328_17_gram133_right_eq : splitChild? row30328Orientation.signs box30328_17_gram133_run0 0 0 0 7 (80379861973070) true = box30328_17_gram133_right := by decide +kernel

private def box30328_17_gram134_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram133_left.bind (run row30328Orientation.signs 32 0x6194918498729172817261728732643187b076b097a072a0317064a963b843b882b680b692a6865390a2637261726052a451a6b076b065b0a1b071b05310321053b792a6a672a0726072b271b071a6b071b072a0ba70b370a270b1703170))).map Grid.toRows)
private def box30328_17_gram134_run0 : Option (Grid 12) := box30328_17_gram134_run0Rows.map Grid.ofRows
private theorem box30328_17_gram134_run0_eq : (box30328_17_gram133_left.bind (run row30328Orientation.signs 32 0x6194918498729172817261728732643187b076b097a072a0317064a963b843b882b680b692a6865390a2637261726052a451a6b076b065b0a1b071b05310321053b792a6a672a0726072b271b071a6b071b072a0ba70b370a270b1703170)) = box30328_17_gram134_run0 := by decide +kernel

private def box30328_17_gram134_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram134_run0.bind (run row30328Orientation.signs 15 0x6194918498729172817261728732643187b076b097a072a0317064a963b8))).map Grid.toRows)
private def box30328_17_gram134_run32 : Option (Grid 12) := box30328_17_gram134_run32Rows.map Grid.ofRows
private theorem box30328_17_gram134_run32_eq : (box30328_17_gram134_run0.bind (run row30328Orientation.signs 15 0x6194918498729172817261728732643187b076b097a072a0317064a963b8)) = box30328_17_gram134_run32 := by decide +kernel

private theorem box30328_17_gram134_run : box30328_17_gram133_left.bind (run row30328Orientation.signs 47 0x6194918498729172817261728732643187b076b097a072a0317064a963b843b882b680b692a6865390a2637261726052a451a6b076b065b0a1b071b05310321053b792a6a672a0726072b271b071a6b071b072a0ba70b370a270b1703170) = box30328_17_gram134_run32 :=
  run_from_eq row30328Orientation.signs 32 15 0x6194918498729172817261728732643187b076b097a072a0317064a963b843b882b680b692a6865390a2637261726052a451a6b076b065b0a1b071b05310321053b792a6a672a0726072b271b071a6b071b072a0ba70b370a270b1703170 box30328_17_gram134_run0_eq (box30328_17_gram134_run32_eq)

def box30328_17_gram134 : Tree 12 := .close 47 0x6194918498729172817261728732643187b076b097a072a0317064a963b843b882b680b692a6865390a2637261726052a451a6b076b065b0a1b071b05310321053b792a6a672a0726072b271b071a6b071b072a0ba70b370a270b1703170
private theorem box30328_17_gram134_checked : box30328_17_gram134.checkToFrom row30328Orientation.signs (fun _ => false) box30328_17_gram133_left = true :=
  Tree.checkToFrom_close_eq box30328_17_gram134_run (by decide +kernel)

private def box30328_17_gram135_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram133_right.bind (run row30328Orientation.signs 12 0x63b886baa6b0a853a372607272a05310321053b7b3703170))).map Grid.toRows)
private def box30328_17_gram135_run0 : Option (Grid 12) := box30328_17_gram135_run0Rows.map Grid.ofRows
private theorem box30328_17_gram135_run0_eq : (box30328_17_gram133_right.bind (run row30328Orientation.signs 12 0x63b886baa6b0a853a372607272a05310321053b7b3703170)) = box30328_17_gram135_run0 := by decide +kernel

private theorem box30328_17_gram135_run : box30328_17_gram133_right.bind (run row30328Orientation.signs 12 0x63b886baa6b0a853a372607272a05310321053b7b3703170) = box30328_17_gram135_run0 :=
  box30328_17_gram135_run0_eq

private def box30328_17_gram135_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_17_gram135_run0 0 0 5 7 (-196367610930707) false).map Grid.toRows)
private def box30328_17_gram135_left : Option (Grid 12) := box30328_17_gram135_leftRows.map Grid.ofRows
private theorem box30328_17_gram135_left_eq : splitChild? row30328Orientation.signs box30328_17_gram135_run0 0 0 5 7 (-196367610930707) false = box30328_17_gram135_left := by decide +kernel

private def box30328_17_gram135_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_17_gram135_run0 0 0 5 7 (-196367610930707) true).map Grid.toRows)
private def box30328_17_gram135_right : Option (Grid 12) := box30328_17_gram135_rightRows.map Grid.ofRows
private theorem box30328_17_gram135_right_eq : splitChild? row30328Orientation.signs box30328_17_gram135_run0 0 0 5 7 (-196367610930707) true = box30328_17_gram135_right := by decide +kernel

private def box30328_17_gram136_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram135_left.bind (run row30328Orientation.signs 32 0x91767685619491846583865397a253829872637291726172876281528732763285326532643172a064b863b882768653a253825397a2a37263726172873265325310321063b843b853b782b692a68653a253a672a3726372a6b065b071b0b2a072a0b3703170315086ba53b772b5a0b571a5b0a5ba75))).map Grid.toRows)
private def box30328_17_gram136_run0 : Option (Grid 12) := box30328_17_gram136_run0Rows.map Grid.ofRows
private theorem box30328_17_gram136_run0_eq : (box30328_17_gram135_left.bind (run row30328Orientation.signs 32 0x91767685619491846583865397a253829872637291726172876281528732763285326532643172a064b863b882768653a253825397a2a37263726172873265325310321063b843b853b782b692a68653a253a672a3726372a6b065b071b0b2a072a0b3703170315086ba53b772b5a0b571a5b0a5ba75)) = box30328_17_gram136_run0 := by decide +kernel

private def box30328_17_gram136_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram136_run0.bind (run row30328Orientation.signs 27 0x91767685619491846583865397a253829872637291726172876281528732763285326532643172a064b863b882768653a253825397a2))).map Grid.toRows)
private def box30328_17_gram136_run32 : Option (Grid 12) := box30328_17_gram136_run32Rows.map Grid.ofRows
private theorem box30328_17_gram136_run32_eq : (box30328_17_gram136_run0.bind (run row30328Orientation.signs 27 0x91767685619491846583865397a253829872637291726172876281528732763285326532643172a064b863b882768653a253825397a2)) = box30328_17_gram136_run32 := by decide +kernel

private theorem box30328_17_gram136_run : box30328_17_gram135_left.bind (run row30328Orientation.signs 59 0x91767685619491846583865397a253829872637291726172876281528732763285326532643172a064b863b882768653a253825397a2a37263726172873265325310321063b843b853b782b692a68653a253a672a3726372a6b065b071b0b2a072a0b3703170315086ba53b772b5a0b571a5b0a5ba75) = box30328_17_gram136_run32 :=
  run_from_eq row30328Orientation.signs 32 27 0x91767685619491846583865397a253829872637291726172876281528732763285326532643172a064b863b882768653a253825397a2a37263726172873265325310321063b843b853b782b692a68653a253a672a3726372a6b065b071b0b2a072a0b3703170315086ba53b772b5a0b571a5b0a5ba75 box30328_17_gram136_run0_eq (box30328_17_gram136_run32_eq)

def box30328_17_gram136 : Tree 12 := .close 59 0x91767685619491846583865397a253829872637291726172876281528732763285326532643172a064b863b882768653a253825397a2a37263726172873265325310321063b843b853b782b692a68653a253a672a3726372a6b065b071b0b2a072a0b3703170315086ba53b772b5a0b571a5b0a5ba75
private theorem box30328_17_gram136_checked : box30328_17_gram136.checkToFrom row30328Orientation.signs (fun _ => false) box30328_17_gram135_left = true :=
  Tree.checkToFrom_close_eq box30328_17_gram136_run (by decide +kernel)

private def box30328_17_gram137_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram135_right.bind (run row30328Orientation.signs 23 0x8562853282b6b265658386538253637265b072a05310321082738753a253a0726072b071b170317053b772b571a5))).map Grid.toRows)
private def box30328_17_gram137_run0 : Option (Grid 12) := box30328_17_gram137_run0Rows.map Grid.ofRows
private theorem box30328_17_gram137_run0_eq : (box30328_17_gram135_right.bind (run row30328Orientation.signs 23 0x8562853282b6b265658386538253637265b072a05310321082738753a253a0726072b071b170317053b772b571a5)) = box30328_17_gram137_run0 := by decide +kernel

private theorem box30328_17_gram137_run : box30328_17_gram135_right.bind (run row30328Orientation.signs 23 0x8562853282b6b265658386538253637265b072a05310321082738753a253a0726072b071b170317053b772b571a5) = box30328_17_gram137_run0 :=
  box30328_17_gram137_run0_eq

def box30328_17_gram137 : Tree 12 := .close 23 0x8562853282b6b265658386538253637265b072a05310321082738753a253a0726072b071b170317053b772b571a5
private theorem box30328_17_gram137_checked : box30328_17_gram137.checkToFrom row30328Orientation.signs (fun _ => false) box30328_17_gram135_right = true :=
  Tree.checkToFrom_close_eq box30328_17_gram137_run (by decide +kernel)

def box30328_17_gram135 : Tree 12 := .split 12 0x63b886baa6b0a853a372607272a05310321053b7b3703170 5 7 (-196367610930707) box30328_17_gram136 box30328_17_gram137
private theorem box30328_17_gram135_checked : box30328_17_gram135.checkToFrom row30328Orientation.signs (fun _ => false) box30328_17_gram133_right = true :=
  Tree.checkToFrom_split_eq box30328_17_gram135_run box30328_17_gram135_left_eq box30328_17_gram135_right_eq box30328_17_gram136_checked box30328_17_gram137_checked

def box30328_17_gram133 : Tree 12 := .split 10 0xb07131b771b065a0ba70a670ba50b052a0512150 0 7 (80379861973070) box30328_17_gram134 box30328_17_gram135
private theorem box30328_17_gram133_checked : box30328_17_gram133.checkToFrom row30328Orientation.signs (fun _ => false) box30328_17_gram127_right = true :=
  Tree.checkToFrom_split_eq box30328_17_gram133_run box30328_17_gram133_left_eq box30328_17_gram133_right_eq box30328_17_gram134_checked box30328_17_gram135_checked

def box30328_17_gram127 : Tree 12 := .split 38 0xb3a0a8b5a372b07172a032a0ba70a37072b571a5b073a172a0726072b271a051a1b071b0b3a072a0a37072b5a072b052b271a051a1b071b072a071a5b0a5a072b052a05172b5a1b5b2a5ba75 0 5 (126464569001375) box30328_17_gram128 box30328_17_gram133
private theorem box30328_17_gram127_checked : box30328_17_gram127.checkToFrom row30328Orientation.signs (fun _ => false) box30328_17_gram126_left = true :=
  Tree.checkToFrom_split_eq box30328_17_gram127_run box30328_17_gram127_left_eq box30328_17_gram127_right_eq box30328_17_gram128_checked box30328_17_gram133_checked

private def box30328_17_gram138_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram126_right.bind (run row30328Orientation.signs 32 0x95739763956397a293a2938253829872637287327632653298419341813082b680b6537692769176638565838653a253825397a2a3726372917261726072605276b065b097a053a0321063b843b831b792a682a386738273a85363a290a2a672a3726372a07260726052b07187b0a6b076b065b071b072a032a0b370317053b731b792a6a8b5a372a0726072b071a6b071b0b3a072a032a0ba70a270b170217072b571a5a372a0726072b052b271b071a0513270a1207210b0a771a5a172a072a0517120721072b5a1b5b2a571a5ba75))).map Grid.toRows)
private def box30328_17_gram138_run0 : Option (Grid 12) := box30328_17_gram138_run0Rows.map Grid.ofRows
private theorem box30328_17_gram138_run0_eq : (box30328_17_gram126_right.bind (run row30328Orientation.signs 32 0x95739763956397a293a2938253829872637287327632653298419341813082b680b6537692769176638565838653a253825397a2a3726372917261726072605276b065b097a053a0321063b843b831b792a682a386738273a85363a290a2a672a3726372a07260726052b07187b0a6b076b065b071b072a032a0b370317053b731b792a6a8b5a372a0726072b071a6b071b0b3a072a032a0ba70a270b170217072b571a5a372a0726072b052b271b071a0513270a1207210b0a771a5a172a072a0517120721072b5a1b5b2a571a5ba75)) = box30328_17_gram138_run0 := by decide +kernel

private def box30328_17_gram138_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram138_run0.bind (run row30328Orientation.signs 32 0x95739763956397a293a2938253829872637287327632653298419341813082b680b6537692769176638565838653a253825397a2a3726372917261726072605276b065b097a053a0321063b843b831b792a682a386738273a85363a290a2a672a3726372a07260726052b07187b0a6b076b065b071b072a032a0b370317053b731b792a6a8b5a372a0726072b071a6b0))).map Grid.toRows)
private def box30328_17_gram138_run32 : Option (Grid 12) := box30328_17_gram138_run32Rows.map Grid.ofRows
private theorem box30328_17_gram138_run32_eq : (box30328_17_gram138_run0.bind (run row30328Orientation.signs 32 0x95739763956397a293a2938253829872637287327632653298419341813082b680b6537692769176638565838653a253825397a2a3726372917261726072605276b065b097a053a0321063b843b831b792a682a386738273a85363a290a2a672a3726372a07260726052b07187b0a6b076b065b071b072a032a0b370317053b731b792a6a8b5a372a0726072b071a6b0)) = box30328_17_gram138_run32 := by decide +kernel

private def box30328_17_gram138_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram138_run32.bind (run row30328Orientation.signs 32 0x95739763956397a293a2938253829872637287327632653298419341813082b680b6537692769176638565838653a253825397a2a3726372917261726072605276b065b097a053a0321063b843b831b7))).map Grid.toRows)
private def box30328_17_gram138_run64 : Option (Grid 12) := box30328_17_gram138_run64Rows.map Grid.ofRows
private theorem box30328_17_gram138_run64_eq : (box30328_17_gram138_run32.bind (run row30328Orientation.signs 32 0x95739763956397a293a2938253829872637287327632653298419341813082b680b6537692769176638565838653a253825397a2a3726372917261726072605276b065b097a053a0321063b843b831b7)) = box30328_17_gram138_run64 := by decide +kernel

private def box30328_17_gram138_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram138_run64.bind (run row30328Orientation.signs 8 0x95739763956397a293a2938253829872))).map Grid.toRows)
private def box30328_17_gram138_run96 : Option (Grid 12) := box30328_17_gram138_run96Rows.map Grid.ofRows
private theorem box30328_17_gram138_run96_eq : (box30328_17_gram138_run64.bind (run row30328Orientation.signs 8 0x95739763956397a293a2938253829872)) = box30328_17_gram138_run96 := by decide +kernel

private theorem box30328_17_gram138_run : box30328_17_gram126_right.bind (run row30328Orientation.signs 104 0x95739763956397a293a2938253829872637287327632653298419341813082b680b6537692769176638565838653a253825397a2a3726372917261726072605276b065b097a053a0321063b843b831b792a682a386738273a85363a290a2a672a3726372a07260726052b07187b0a6b076b065b071b072a032a0b370317053b731b792a6a8b5a372a0726072b071a6b071b0b3a072a032a0ba70a270b170217072b571a5a372a0726072b052b271b071a0513270a1207210b0a771a5a172a072a0517120721072b5a1b5b2a571a5ba75) = box30328_17_gram138_run96 :=
  run_from_eq row30328Orientation.signs 32 72 0x95739763956397a293a2938253829872637287327632653298419341813082b680b6537692769176638565838653a253825397a2a3726372917261726072605276b065b097a053a0321063b843b831b792a682a386738273a85363a290a2a672a3726372a07260726052b07187b0a6b076b065b071b072a032a0b370317053b731b792a6a8b5a372a0726072b071a6b071b0b3a072a032a0ba70a270b170217072b571a5a372a0726072b052b271b071a0513270a1207210b0a771a5a172a072a0517120721072b5a1b5b2a571a5ba75 box30328_17_gram138_run0_eq (run_from_eq row30328Orientation.signs 32 40 0x95739763956397a293a2938253829872637287327632653298419341813082b680b6537692769176638565838653a253825397a2a3726372917261726072605276b065b097a053a0321063b843b831b792a682a386738273a85363a290a2a672a3726372a07260726052b07187b0a6b076b065b071b072a032a0b370317053b731b792a6a8b5a372a0726072b071a6b0 box30328_17_gram138_run32_eq (run_from_eq row30328Orientation.signs 32 8 0x95739763956397a293a2938253829872637287327632653298419341813082b680b6537692769176638565838653a253825397a2a3726372917261726072605276b065b097a053a0321063b843b831b7 box30328_17_gram138_run64_eq (box30328_17_gram138_run96_eq)))

def box30328_17_gram138 : Tree 12 := .close 104 0x95739763956397a293a2938253829872637287327632653298419341813082b680b6537692769176638565838653a253825397a2a3726372917261726072605276b065b097a053a0321063b843b831b792a682a386738273a85363a290a2a672a3726372a07260726052b07187b0a6b076b065b071b072a032a0b370317053b731b792a6a8b5a372a0726072b071a6b071b0b3a072a032a0ba70a270b170217072b571a5a372a0726072b052b271b071a0513270a1207210b0a771a5a172a072a0517120721072b5a1b5b2a571a5ba75
private theorem box30328_17_gram138_checked : box30328_17_gram138.checkToFrom row30328Orientation.signs (fun _ => false) box30328_17_gram126_right = true :=
  Tree.checkToFrom_close_eq box30328_17_gram138_run (by decide +kernel)

def box30328_17_gram126 : Tree 12 := .split 1 0x2150 5 7 (-185622415560506) box30328_17_gram127 box30328_17_gram138
theorem box30328_17_gram126_checked : box30328_17_gram126.checkToFrom row30328Orientation.signs (fun _ => false) box30328_17_gram125_left = true :=
  Tree.checkToFrom_split_eq box30328_17_gram126_run box30328_17_gram126_left_eq box30328_17_gram126_right_eq box30328_17_gram127_checked box30328_17_gram138_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
