module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box12.Bounds

/-! # Gram checks for row 30328 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_12_gram125_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram124_left.bind (run row30328Orientation.signs 2 0x31202150))).map Grid.toRows)
private def box30328_12_gram125_run0 : Option (Grid 12) := box30328_12_gram125_run0Rows.map Grid.ofRows
private theorem box30328_12_gram125_run0_eq : (box30328_12_gram124_left.bind (run row30328Orientation.signs 2 0x31202150)) = box30328_12_gram125_run0 := by decide +kernel

private theorem box30328_12_gram125_run : box30328_12_gram124_left.bind (run row30328Orientation.signs 2 0x31202150) = box30328_12_gram125_run0 :=
  box30328_12_gram125_run0_eq

private def box30328_12_gram125_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_12_gram125_run0 0 0 5 7 (-184144349647361) false).map Grid.toRows)
private def box30328_12_gram125_left : Option (Grid 12) := box30328_12_gram125_leftRows.map Grid.ofRows
private theorem box30328_12_gram125_left_eq : splitChild? row30328Orientation.signs box30328_12_gram125_run0 0 0 5 7 (-184144349647361) false = box30328_12_gram125_left := by decide +kernel

private def box30328_12_gram125_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_12_gram125_run0 0 0 5 7 (-184144349647361) true).map Grid.toRows)
private def box30328_12_gram125_right : Option (Grid 12) := box30328_12_gram125_rightRows.map Grid.ofRows
private theorem box30328_12_gram125_right_eq : splitChild? row30328Orientation.signs box30328_12_gram125_run0 0 0 5 7 (-184144349647361) true = box30328_12_gram125_right := by decide +kernel

private def box30328_12_gram126_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram125_left.bind (run row30328Orientation.signs 9 0xa0b5b0a5b052a051a8b572b5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_12_gram126_run0 : Option (Grid 12) := box30328_12_gram126_run0Rows.map Grid.ofRows
private theorem box30328_12_gram126_run0_eq : (box30328_12_gram125_left.bind (run row30328Orientation.signs 9 0xa0b5b0a5b052a051a8b572b5a1b5b2a5ba75)) = box30328_12_gram126_run0 := by decide +kernel

private theorem box30328_12_gram126_run : box30328_12_gram125_left.bind (run row30328Orientation.signs 9 0xa0b5b0a5b052a051a8b572b5a1b5b2a5ba75) = box30328_12_gram126_run0 :=
  box30328_12_gram126_run0_eq

private def box30328_12_gram126_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_12_gram126_run0 0 0 0 7 (101493843031802) false).map Grid.toRows)
private def box30328_12_gram126_left : Option (Grid 12) := box30328_12_gram126_leftRows.map Grid.ofRows
private theorem box30328_12_gram126_left_eq : splitChild? row30328Orientation.signs box30328_12_gram126_run0 0 0 0 7 (101493843031802) false = box30328_12_gram126_left := by decide +kernel

private def box30328_12_gram126_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_12_gram126_run0 0 0 0 7 (101493843031802) true).map Grid.toRows)
private def box30328_12_gram126_right : Option (Grid 12) := box30328_12_gram126_rightRows.map Grid.ofRows
private theorem box30328_12_gram126_right_eq : splitChild? row30328Orientation.signs box30328_12_gram126_run0 0 0 0 7 (101493843031802) true = box30328_12_gram126_right := by decide +kernel

private def box30328_12_gram127_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram126_left.bind (run row30328Orientation.signs 21 0x317043b853b731b7b073a07271b0b37072b571a5b073a1b0b3a0b2a072a0a370b073a072b3a072a0a370))).map Grid.toRows)
private def box30328_12_gram127_run0 : Option (Grid 12) := box30328_12_gram127_run0Rows.map Grid.ofRows
private theorem box30328_12_gram127_run0_eq : (box30328_12_gram126_left.bind (run row30328Orientation.signs 21 0x317043b853b731b7b073a07271b0b37072b571a5b073a1b0b3a0b2a072a0a370b073a072b3a072a0a370)) = box30328_12_gram127_run0 := by decide +kernel

private theorem box30328_12_gram127_run : box30328_12_gram126_left.bind (run row30328Orientation.signs 21 0x317043b853b731b7b073a07271b0b37072b571a5b073a1b0b3a0b2a072a0a370b073a072b3a072a0a370) = box30328_12_gram127_run0 :=
  box30328_12_gram127_run0_eq

private def box30328_12_gram127_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_12_gram127_run0 0 0 0 5 (124759481587751) false).map Grid.toRows)
private def box30328_12_gram127_left : Option (Grid 12) := box30328_12_gram127_leftRows.map Grid.ofRows
private theorem box30328_12_gram127_left_eq : splitChild? row30328Orientation.signs box30328_12_gram127_run0 0 0 0 5 (124759481587751) false = box30328_12_gram127_left := by decide +kernel

private def box30328_12_gram127_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_12_gram127_run0 0 0 0 5 (124759481587751) true).map Grid.toRows)
private def box30328_12_gram127_right : Option (Grid 12) := box30328_12_gram127_rightRows.map Grid.ofRows
private theorem box30328_12_gram127_right_eq : splitChild? row30328Orientation.signs box30328_12_gram127_run0 0 0 0 5 (124759481587751) true = box30328_12_gram127_right := by decide +kernel

private def box30328_12_gram128_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram127_left.bind (run row30328Orientation.signs 32 0x64a942a943b8b48343a2a43243b84296b48343a2423164a943b84296b48343a2a43264a963b84296a432a6b086ba64a992a64296a853a37263726172a0726072a432a6b072a0ba70ba5064a94296a432a6b064a992a64296a253a672a372a0726072a43264a992a64296a432a6b072a0ba7064a992a64296a372a0726072a4324271a6b072a0ba7064a992a67483a253a672a372a0726072a4324271a6b072a0ba707410421087b3a253a372a0726072403171b072a0b370532031203210b052a0512150))).map Grid.toRows)
private def box30328_12_gram128_run0 : Option (Grid 12) := box30328_12_gram128_run0Rows.map Grid.ofRows
private theorem box30328_12_gram128_run0_eq : (box30328_12_gram127_left.bind (run row30328Orientation.signs 32 0x64a942a943b8b48343a2a43243b84296b48343a2423164a943b84296b48343a2a43264a963b84296a432a6b086ba64a992a64296a853a37263726172a0726072a432a6b072a0ba70ba5064a94296a432a6b064a992a64296a253a672a372a0726072a43264a992a64296a432a6b072a0ba7064a992a64296a372a0726072a4324271a6b072a0ba7064a992a67483a253a672a372a0726072a4324271a6b072a0ba707410421087b3a253a372a0726072403171b072a0b370532031203210b052a0512150)) = box30328_12_gram128_run0 := by decide +kernel

private def box30328_12_gram128_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram128_run0.bind (run row30328Orientation.signs 32 0x64a942a943b8b48343a2a43243b84296b48343a2423164a943b84296b48343a2a43264a963b84296a432a6b086ba64a992a64296a853a37263726172a0726072a432a6b072a0ba70ba5064a94296a432a6b064a992a64296a253a672a372a0726072a43264a992a64296a432a6b072a0ba7064a992a64296a372a0726072a4324271a6b0))).map Grid.toRows)
private def box30328_12_gram128_run32 : Option (Grid 12) := box30328_12_gram128_run32Rows.map Grid.ofRows
private theorem box30328_12_gram128_run32_eq : (box30328_12_gram128_run0.bind (run row30328Orientation.signs 32 0x64a942a943b8b48343a2a43243b84296b48343a2423164a943b84296b48343a2a43264a963b84296a432a6b086ba64a992a64296a853a37263726172a0726072a432a6b072a0ba70ba5064a94296a432a6b064a992a64296a253a672a372a0726072a43264a992a64296a432a6b072a0ba7064a992a64296a372a0726072a4324271a6b0)) = box30328_12_gram128_run32 := by decide +kernel

private def box30328_12_gram128_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram128_run32.bind (run row30328Orientation.signs 32 0x64a942a943b8b48343a2a43243b84296b48343a2423164a943b84296b48343a2a43264a963b84296a432a6b086ba64a992a64296a853a37263726172a0726072a432a6b0))).map Grid.toRows)
private def box30328_12_gram128_run64 : Option (Grid 12) := box30328_12_gram128_run64Rows.map Grid.ofRows
private theorem box30328_12_gram128_run64_eq : (box30328_12_gram128_run32.bind (run row30328Orientation.signs 32 0x64a942a943b8b48343a2a43243b84296b48343a2423164a943b84296b48343a2a43264a963b84296a432a6b086ba64a992a64296a853a37263726172a0726072a432a6b0)) = box30328_12_gram128_run64 := by decide +kernel

private def box30328_12_gram128_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram128_run64.bind (run row30328Orientation.signs 2 0x64a942a9))).map Grid.toRows)
private def box30328_12_gram128_run96 : Option (Grid 12) := box30328_12_gram128_run96Rows.map Grid.ofRows
private theorem box30328_12_gram128_run96_eq : (box30328_12_gram128_run64.bind (run row30328Orientation.signs 2 0x64a942a9)) = box30328_12_gram128_run96 := by decide +kernel

private theorem box30328_12_gram128_run : box30328_12_gram127_left.bind (run row30328Orientation.signs 98 0x64a942a943b8b48343a2a43243b84296b48343a2423164a943b84296b48343a2a43264a963b84296a432a6b086ba64a992a64296a853a37263726172a0726072a432a6b072a0ba70ba5064a94296a432a6b064a992a64296a253a672a372a0726072a43264a992a64296a432a6b072a0ba7064a992a64296a372a0726072a4324271a6b072a0ba7064a992a67483a253a672a372a0726072a4324271a6b072a0ba707410421087b3a253a372a0726072403171b072a0b370532031203210b052a0512150) = box30328_12_gram128_run96 :=
  run_from_eq row30328Orientation.signs 32 66 0x64a942a943b8b48343a2a43243b84296b48343a2423164a943b84296b48343a2a43264a963b84296a432a6b086ba64a992a64296a853a37263726172a0726072a432a6b072a0ba70ba5064a94296a432a6b064a992a64296a253a672a372a0726072a43264a992a64296a432a6b072a0ba7064a992a64296a372a0726072a4324271a6b072a0ba7064a992a67483a253a672a372a0726072a4324271a6b072a0ba707410421087b3a253a372a0726072403171b072a0b370532031203210b052a0512150 box30328_12_gram128_run0_eq (run_from_eq row30328Orientation.signs 32 34 0x64a942a943b8b48343a2a43243b84296b48343a2423164a943b84296b48343a2a43264a963b84296a432a6b086ba64a992a64296a853a37263726172a0726072a432a6b072a0ba70ba5064a94296a432a6b064a992a64296a253a672a372a0726072a43264a992a64296a432a6b072a0ba7064a992a64296a372a0726072a4324271a6b0 box30328_12_gram128_run32_eq (run_from_eq row30328Orientation.signs 32 2 0x64a942a943b8b48343a2a43243b84296b48343a2423164a943b84296b48343a2a43264a963b84296a432a6b086ba64a992a64296a853a37263726172a0726072a432a6b0 box30328_12_gram128_run64_eq (box30328_12_gram128_run96_eq)))

private def box30328_12_gram128_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_12_gram128_run96 0 0 5 7 (-195166783090469) false).map Grid.toRows)
private def box30328_12_gram128_left : Option (Grid 12) := box30328_12_gram128_leftRows.map Grid.ofRows
private theorem box30328_12_gram128_left_eq : splitChild? row30328Orientation.signs box30328_12_gram128_run96 0 0 5 7 (-195166783090469) false = box30328_12_gram128_left := by decide +kernel

private def box30328_12_gram128_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_12_gram128_run96 0 0 5 7 (-195166783090469) true).map Grid.toRows)
private def box30328_12_gram128_right : Option (Grid 12) := box30328_12_gram128_rightRows.map Grid.ofRows
private theorem box30328_12_gram128_right_eq : splitChild? row30328Orientation.signs box30328_12_gram128_run96 0 0 5 7 (-195166783090469) true = box30328_12_gram128_right := by decide +kernel

private def box30328_12_gram129_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram128_left.bind (run row30328Orientation.signs 15 0xa4324361643164a963b842b6b4838673875343a26472a432743263414231))).map Grid.toRows)
private def box30328_12_gram129_run0 : Option (Grid 12) := box30328_12_gram129_run0Rows.map Grid.ofRows
private theorem box30328_12_gram129_run0_eq : (box30328_12_gram128_left.bind (run row30328Orientation.signs 15 0xa4324361643164a963b842b6b4838673875343a26472a432743263414231)) = box30328_12_gram129_run0 := by decide +kernel

private theorem box30328_12_gram129_run : box30328_12_gram128_left.bind (run row30328Orientation.signs 15 0xa4324361643164a963b842b6b4838673875343a26472a432743263414231) = box30328_12_gram129_run0 :=
  box30328_12_gram129_run0_eq

def box30328_12_gram129 : Tree 12 := .close 15 0xa4324361643164a963b842b6b4838673875343a26472a432743263414231
private theorem box30328_12_gram129_checked : box30328_12_gram129.checkToFrom row30328Orientation.signs (fun _ => false) box30328_12_gram128_left = true :=
  Tree.checkToFrom_close_eq box30328_12_gram129_run (by decide +kernel)

private def box30328_12_gram130_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram128_right.bind (run row30328Orientation.signs 19 0xa372a34243613170721064a963b843b842b672b571a5b483867343a26472a432743263414231))).map Grid.toRows)
private def box30328_12_gram130_run0 : Option (Grid 12) := box30328_12_gram130_run0Rows.map Grid.ofRows
private theorem box30328_12_gram130_run0_eq : (box30328_12_gram128_right.bind (run row30328Orientation.signs 19 0xa372a34243613170721064a963b843b842b672b571a5b483867343a26472a432743263414231)) = box30328_12_gram130_run0 := by decide +kernel

private theorem box30328_12_gram130_run : box30328_12_gram128_right.bind (run row30328Orientation.signs 19 0xa372a34243613170721064a963b843b842b672b571a5b483867343a26472a432743263414231) = box30328_12_gram130_run0 :=
  box30328_12_gram130_run0_eq

def box30328_12_gram130 : Tree 12 := .close 19 0xa372a34243613170721064a963b843b842b672b571a5b483867343a26472a432743263414231
private theorem box30328_12_gram130_checked : box30328_12_gram130.checkToFrom row30328Orientation.signs (fun _ => false) box30328_12_gram128_right = true :=
  Tree.checkToFrom_close_eq box30328_12_gram130_run (by decide +kernel)

def box30328_12_gram128 : Tree 12 := .split 98 0x64a942a943b8b48343a2a43243b84296b48343a2423164a943b84296b48343a2a43264a963b84296a432a6b086ba64a992a64296a853a37263726172a0726072a432a6b072a0ba70ba5064a94296a432a6b064a992a64296a253a672a372a0726072a43264a992a64296a432a6b072a0ba7064a992a64296a372a0726072a4324271a6b072a0ba7064a992a67483a253a672a372a0726072a4324271a6b072a0ba707410421087b3a253a372a0726072403171b072a0b370532031203210b052a0512150 5 7 (-195166783090469) box30328_12_gram129 box30328_12_gram130
private theorem box30328_12_gram128_checked : box30328_12_gram128.checkToFrom row30328Orientation.signs (fun _ => false) box30328_12_gram127_left = true :=
  Tree.checkToFrom_split_eq box30328_12_gram128_run box30328_12_gram128_left_eq box30328_12_gram128_right_eq box30328_12_gram129_checked box30328_12_gram130_checked

private def box30328_12_gram131_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram127_right.bind (run row30328Orientation.signs 15 0x63b886baa853a372a6b053b787b36072b370ba5031203210b052a0512150))).map Grid.toRows)
private def box30328_12_gram131_run0 : Option (Grid 12) := box30328_12_gram131_run0Rows.map Grid.ofRows
private theorem box30328_12_gram131_run0_eq : (box30328_12_gram127_right.bind (run row30328Orientation.signs 15 0x63b886baa853a372a6b053b787b36072b370ba5031203210b052a0512150)) = box30328_12_gram131_run0 := by decide +kernel

private theorem box30328_12_gram131_run : box30328_12_gram127_right.bind (run row30328Orientation.signs 15 0x63b886baa853a372a6b053b787b36072b370ba5031203210b052a0512150) = box30328_12_gram131_run0 :=
  box30328_12_gram131_run0_eq

private def box30328_12_gram131_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_12_gram131_run0 0 0 5 7 (-195166783090469) false).map Grid.toRows)
private def box30328_12_gram131_left : Option (Grid 12) := box30328_12_gram131_leftRows.map Grid.ofRows
private theorem box30328_12_gram131_left_eq : splitChild? row30328Orientation.signs box30328_12_gram131_run0 0 0 5 7 (-195166783090469) false = box30328_12_gram131_left := by decide +kernel

private def box30328_12_gram131_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_12_gram131_run0 0 0 5 7 (-195166783090469) true).map Grid.toRows)
private def box30328_12_gram131_right : Option (Grid 12) := box30328_12_gram131_rightRows.map Grid.ofRows
private theorem box30328_12_gram131_right_eq : splitChild? row30328Orientation.signs box30328_12_gram131_run0 0 0 5 7 (-195166783090469) true = box30328_12_gram131_right := by decide +kernel

private def box30328_12_gram132_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram131_left.bind (run row30328Orientation.signs 32 0x8194987291728172873282b692a697a286728732a6b082b692a672b571a586738753a2538253a672a37263726072a6b0a1b0b2a072a0823053b772b5a0b5b0a5ba7580738753))).map Grid.toRows)
private def box30328_12_gram132_run0 : Option (Grid 12) := box30328_12_gram132_run0Rows.map Grid.ofRows
private theorem box30328_12_gram132_run0_eq : (box30328_12_gram131_left.bind (run row30328Orientation.signs 32 0x8194987291728172873282b692a697a286728732a6b082b692a672b571a586738753a2538253a672a37263726072a6b0a1b0b2a072a0823053b772b5a0b5b0a5ba7580738753)) = box30328_12_gram132_run0 := by decide +kernel

private def box30328_12_gram132_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram132_run0.bind (run row30328Orientation.signs 3 0x819498729172))).map Grid.toRows)
private def box30328_12_gram132_run32 : Option (Grid 12) := box30328_12_gram132_run32Rows.map Grid.ofRows
private theorem box30328_12_gram132_run32_eq : (box30328_12_gram132_run0.bind (run row30328Orientation.signs 3 0x819498729172)) = box30328_12_gram132_run32 := by decide +kernel

private theorem box30328_12_gram132_run : box30328_12_gram131_left.bind (run row30328Orientation.signs 35 0x8194987291728172873282b692a697a286728732a6b082b692a672b571a586738753a2538253a672a37263726072a6b0a1b0b2a072a0823053b772b5a0b5b0a5ba7580738753) = box30328_12_gram132_run32 :=
  run_from_eq row30328Orientation.signs 32 3 0x8194987291728172873282b692a697a286728732a6b082b692a672b571a586738753a2538253a672a37263726072a6b0a1b0b2a072a0823053b772b5a0b5b0a5ba7580738753 box30328_12_gram132_run0_eq (box30328_12_gram132_run32_eq)

def box30328_12_gram132 : Tree 12 := .close 35 0x8194987291728172873282b692a697a286728732a6b082b692a672b571a586738753a2538253a672a37263726072a6b0a1b0b2a072a0823053b772b5a0b5b0a5ba7580738753
private theorem box30328_12_gram132_checked : box30328_12_gram132.checkToFrom row30328Orientation.signs (fun _ => false) box30328_12_gram131_left = true :=
  Tree.checkToFrom_close_eq box30328_12_gram132_run (by decide +kernel)

private def box30328_12_gram133_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram131_right.bind (run row30328Orientation.signs 26 0x327676b572b56385b265658386536372653272a0321063b886738753a253a3726372a072b2a072a0317053b772b5a0b571a5ba75))).map Grid.toRows)
private def box30328_12_gram133_run0 : Option (Grid 12) := box30328_12_gram133_run0Rows.map Grid.ofRows
private theorem box30328_12_gram133_run0_eq : (box30328_12_gram131_right.bind (run row30328Orientation.signs 26 0x327676b572b56385b265658386536372653272a0321063b886738753a253a3726372a072b2a072a0317053b772b5a0b571a5ba75)) = box30328_12_gram133_run0 := by decide +kernel

private theorem box30328_12_gram133_run : box30328_12_gram131_right.bind (run row30328Orientation.signs 26 0x327676b572b56385b265658386536372653272a0321063b886738753a253a3726372a072b2a072a0317053b772b5a0b571a5ba75) = box30328_12_gram133_run0 :=
  box30328_12_gram133_run0_eq

def box30328_12_gram133 : Tree 12 := .close 26 0x327676b572b56385b265658386536372653272a0321063b886738753a253a3726372a072b2a072a0317053b772b5a0b571a5ba75
private theorem box30328_12_gram133_checked : box30328_12_gram133.checkToFrom row30328Orientation.signs (fun _ => false) box30328_12_gram131_right = true :=
  Tree.checkToFrom_close_eq box30328_12_gram133_run (by decide +kernel)

def box30328_12_gram131 : Tree 12 := .split 15 0x63b886baa853a372a6b053b787b36072b370ba5031203210b052a0512150 5 7 (-195166783090469) box30328_12_gram132 box30328_12_gram133
private theorem box30328_12_gram131_checked : box30328_12_gram131.checkToFrom row30328Orientation.signs (fun _ => false) box30328_12_gram127_right = true :=
  Tree.checkToFrom_split_eq box30328_12_gram131_run box30328_12_gram131_left_eq box30328_12_gram131_right_eq box30328_12_gram132_checked box30328_12_gram133_checked

def box30328_12_gram127 : Tree 12 := .split 21 0x317043b853b731b7b073a07271b0b37072b571a5b073a1b0b3a0b2a072a0a370b073a072b3a072a0a370 0 5 (124759481587751) box30328_12_gram128 box30328_12_gram131
private theorem box30328_12_gram127_checked : box30328_12_gram127.checkToFrom row30328Orientation.signs (fun _ => false) box30328_12_gram126_left = true :=
  Tree.checkToFrom_split_eq box30328_12_gram127_run box30328_12_gram127_left_eq box30328_12_gram127_right_eq box30328_12_gram128_checked box30328_12_gram131_checked

private def box30328_12_gram134_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram126_right.bind (run row30328Orientation.signs 32 0x65b072b565a2a372a6b0b2a032a0a372a072607253b772b5b2a032a0b37071a5b073a072b052a051a1b0b3a0b2a072a0b0738073b3a26572a3726372a07232707230))).map Grid.toRows)
private def box30328_12_gram134_run0 : Option (Grid 12) := box30328_12_gram134_run0Rows.map Grid.ofRows
private theorem box30328_12_gram134_run0_eq : (box30328_12_gram126_right.bind (run row30328Orientation.signs 32 0x65b072b565a2a372a6b0b2a032a0a372a072607253b772b5b2a032a0b37071a5b073a072b052a051a1b0b3a0b2a072a0b0738073b3a26572a3726372a07232707230)) = box30328_12_gram134_run0 := by decide +kernel

private def box30328_12_gram134_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram134_run0.bind (run row30328Orientation.signs 1 0x65b0))).map Grid.toRows)
private def box30328_12_gram134_run32 : Option (Grid 12) := box30328_12_gram134_run32Rows.map Grid.ofRows
private theorem box30328_12_gram134_run32_eq : (box30328_12_gram134_run0.bind (run row30328Orientation.signs 1 0x65b0)) = box30328_12_gram134_run32 := by decide +kernel

private theorem box30328_12_gram134_run : box30328_12_gram126_right.bind (run row30328Orientation.signs 33 0x65b072b565a2a372a6b0b2a032a0a372a072607253b772b5b2a032a0b37071a5b073a072b052a051a1b0b3a0b2a072a0b0738073b3a26572a3726372a07232707230) = box30328_12_gram134_run32 :=
  run_from_eq row30328Orientation.signs 32 1 0x65b072b565a2a372a6b0b2a032a0a372a072607253b772b5b2a032a0b37071a5b073a072b052a051a1b0b3a0b2a072a0b0738073b3a26572a3726372a07232707230 box30328_12_gram134_run0_eq (box30328_12_gram134_run32_eq)

private def box30328_12_gram134_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_12_gram134_run32 0 0 0 5 (124759481587751) false).map Grid.toRows)
private def box30328_12_gram134_left : Option (Grid 12) := box30328_12_gram134_leftRows.map Grid.ofRows
private theorem box30328_12_gram134_left_eq : splitChild? row30328Orientation.signs box30328_12_gram134_run32 0 0 0 5 (124759481587751) false = box30328_12_gram134_left := by decide +kernel

private def box30328_12_gram134_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_12_gram134_run32 0 0 0 5 (124759481587751) true).map Grid.toRows)
private def box30328_12_gram134_right : Option (Grid 12) := box30328_12_gram134_rightRows.map Grid.ofRows
private theorem box30328_12_gram134_right_eq : splitChild? row30328Orientation.signs box30328_12_gram134_run32 0 0 0 5 (124759481587751) true = box30328_12_gram134_right := by decide +kernel

private def box30328_12_gram135_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram134_left.bind (run row30328Orientation.signs 23 0x6320327663856583607385638653637276326532321063b8865365b063703170712063b831a5a37232a086502150))).map Grid.toRows)
private def box30328_12_gram135_run0 : Option (Grid 12) := box30328_12_gram135_run0Rows.map Grid.ofRows
private theorem box30328_12_gram135_run0_eq : (box30328_12_gram134_left.bind (run row30328Orientation.signs 23 0x6320327663856583607385638653637276326532321063b8865365b063703170712063b831a5a37232a086502150)) = box30328_12_gram135_run0 := by decide +kernel

private theorem box30328_12_gram135_run : box30328_12_gram134_left.bind (run row30328Orientation.signs 23 0x6320327663856583607385638653637276326532321063b8865365b063703170712063b831a5a37232a086502150) = box30328_12_gram135_run0 :=
  box30328_12_gram135_run0_eq

def box30328_12_gram135 : Tree 12 := .close 23 0x6320327663856583607385638653637276326532321063b8865365b063703170712063b831a5a37232a086502150
private theorem box30328_12_gram135_checked : box30328_12_gram135.checkToFrom row30328Orientation.signs (fun _ => false) box30328_12_gram134_left = true :=
  Tree.checkToFrom_close_eq box30328_12_gram135_run (by decide +kernel)

private def box30328_12_gram136_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram134_right.bind (run row30328Orientation.signs 16 0x63b886baa8536372ba503210317031a5a37271b032a0a372a072b052a05132a0))).map Grid.toRows)
private def box30328_12_gram136_run0 : Option (Grid 12) := box30328_12_gram136_run0Rows.map Grid.ofRows
private theorem box30328_12_gram136_run0_eq : (box30328_12_gram134_right.bind (run row30328Orientation.signs 16 0x63b886baa8536372ba503210317031a5a37271b032a0a372a072b052a05132a0)) = box30328_12_gram136_run0 := by decide +kernel

private theorem box30328_12_gram136_run : box30328_12_gram134_right.bind (run row30328Orientation.signs 16 0x63b886baa8536372ba503210317031a5a37271b032a0a372a072b052a05132a0) = box30328_12_gram136_run0 :=
  box30328_12_gram136_run0_eq

private def box30328_12_gram136_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_12_gram136_run0 0 0 5 7 (-195166783090469) false).map Grid.toRows)
private def box30328_12_gram136_left : Option (Grid 12) := box30328_12_gram136_leftRows.map Grid.ofRows
private theorem box30328_12_gram136_left_eq : splitChild? row30328Orientation.signs box30328_12_gram136_run0 0 0 5 7 (-195166783090469) false = box30328_12_gram136_left := by decide +kernel

private def box30328_12_gram136_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_12_gram136_run0 0 0 5 7 (-195166783090469) true).map Grid.toRows)
private def box30328_12_gram136_right : Option (Grid 12) := box30328_12_gram136_rightRows.map Grid.ofRows
private theorem box30328_12_gram136_right_eq : splitChild? row30328Orientation.signs box30328_12_gram136_run0 0 0 5 7 (-195166783090469) true = box30328_12_gram136_right := by decide +kernel

private def box30328_12_gram137_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram136_left.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_12_gram137_run0 : Option (Grid 12) := box30328_12_gram137_run0Rows.map Grid.ofRows
private theorem box30328_12_gram137_run0_eq : (box30328_12_gram136_left.bind (run row30328Orientation.signs 1 0x7150)) = box30328_12_gram137_run0 := by decide +kernel

private theorem box30328_12_gram137_run : box30328_12_gram136_left.bind (run row30328Orientation.signs 1 0x7150) = box30328_12_gram137_run0 :=
  box30328_12_gram137_run0_eq

def box30328_12_gram137 : Tree 12 := .close 1 0x7150
private theorem box30328_12_gram137_checked : box30328_12_gram137.checkToFrom row30328Orientation.signs (fun _ => false) box30328_12_gram136_left = true :=
  Tree.checkToFrom_close_eq box30328_12_gram137_run (by decide +kernel)

private def box30328_12_gram138_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram136_right.bind (run row30328Orientation.signs 12 0x706363726052321063b865838653317086ba53b771a5ba75))).map Grid.toRows)
private def box30328_12_gram138_run0 : Option (Grid 12) := box30328_12_gram138_run0Rows.map Grid.ofRows
private theorem box30328_12_gram138_run0_eq : (box30328_12_gram136_right.bind (run row30328Orientation.signs 12 0x706363726052321063b865838653317086ba53b771a5ba75)) = box30328_12_gram138_run0 := by decide +kernel

private theorem box30328_12_gram138_run : box30328_12_gram136_right.bind (run row30328Orientation.signs 12 0x706363726052321063b865838653317086ba53b771a5ba75) = box30328_12_gram138_run0 :=
  box30328_12_gram138_run0_eq

def box30328_12_gram138 : Tree 12 := .close 12 0x706363726052321063b865838653317086ba53b771a5ba75
private theorem box30328_12_gram138_checked : box30328_12_gram138.checkToFrom row30328Orientation.signs (fun _ => false) box30328_12_gram136_right = true :=
  Tree.checkToFrom_close_eq box30328_12_gram138_run (by decide +kernel)

def box30328_12_gram136 : Tree 12 := .split 16 0x63b886baa8536372ba503210317031a5a37271b032a0a372a072b052a05132a0 5 7 (-195166783090469) box30328_12_gram137 box30328_12_gram138
private theorem box30328_12_gram136_checked : box30328_12_gram136.checkToFrom row30328Orientation.signs (fun _ => false) box30328_12_gram134_right = true :=
  Tree.checkToFrom_split_eq box30328_12_gram136_run box30328_12_gram136_left_eq box30328_12_gram136_right_eq box30328_12_gram137_checked box30328_12_gram138_checked

def box30328_12_gram134 : Tree 12 := .split 33 0x65b072b565a2a372a6b0b2a032a0a372a072607253b772b5b2a032a0b37071a5b073a072b052a051a1b0b3a0b2a072a0b0738073b3a26572a3726372a07232707230 0 5 (124759481587751) box30328_12_gram135 box30328_12_gram136
private theorem box30328_12_gram134_checked : box30328_12_gram134.checkToFrom row30328Orientation.signs (fun _ => false) box30328_12_gram126_right = true :=
  Tree.checkToFrom_split_eq box30328_12_gram134_run box30328_12_gram134_left_eq box30328_12_gram134_right_eq box30328_12_gram135_checked box30328_12_gram136_checked

def box30328_12_gram126 : Tree 12 := .split 9 0xa0b5b0a5b052a051a8b572b5a1b5b2a5ba75 0 7 (101493843031802) box30328_12_gram127 box30328_12_gram134
private theorem box30328_12_gram126_checked : box30328_12_gram126.checkToFrom row30328Orientation.signs (fun _ => false) box30328_12_gram125_left = true :=
  Tree.checkToFrom_split_eq box30328_12_gram126_run box30328_12_gram126_left_eq box30328_12_gram126_right_eq box30328_12_gram127_checked box30328_12_gram134_checked

private def box30328_12_gram139_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram125_right.bind (run row30328Orientation.signs 9 0x72a0a0b571a5b052a05172b5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_12_gram139_run0 : Option (Grid 12) := box30328_12_gram139_run0Rows.map Grid.ofRows
private theorem box30328_12_gram139_run0_eq : (box30328_12_gram125_right.bind (run row30328Orientation.signs 9 0x72a0a0b571a5b052a05172b5a1b5b2a5ba75)) = box30328_12_gram139_run0 := by decide +kernel

private theorem box30328_12_gram139_run : box30328_12_gram125_right.bind (run row30328Orientation.signs 9 0x72a0a0b571a5b052a05172b5a1b5b2a5ba75) = box30328_12_gram139_run0 :=
  box30328_12_gram139_run0_eq

private def box30328_12_gram139_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_12_gram139_run0 0 0 0 7 (101493843031802) false).map Grid.toRows)
private def box30328_12_gram139_left : Option (Grid 12) := box30328_12_gram139_leftRows.map Grid.ofRows
private theorem box30328_12_gram139_left_eq : splitChild? row30328Orientation.signs box30328_12_gram139_run0 0 0 0 7 (101493843031802) false = box30328_12_gram139_left := by decide +kernel

private def box30328_12_gram139_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_12_gram139_run0 0 0 0 7 (101493843031802) true).map Grid.toRows)
private def box30328_12_gram139_right : Option (Grid 12) := box30328_12_gram139_rightRows.map Grid.ofRows
private theorem box30328_12_gram139_right_eq : splitChild? row30328Orientation.signs box30328_12_gram139_run0 0 0 0 7 (101493843031802) true = box30328_12_gram139_right := by decide +kernel

private def box30328_12_gram140_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram139_left.bind (run row30328Orientation.signs 32 0xa43243616431423161506130312064a942a963b860b880b69276327676b572b560b56385b26565838073865397a2a432a6b065b0b2a072a0421063b892a642968675876587b3a253a37263726072b0714031a6b065b071b072a0b3705320321043b853b792a6a672a0726072b071a6b071b072a0ba70b3703170b31031b772b571a5a0726072b052b271b071a051a1b071b0b3a072b571a5b073b3a2a372a172a072b052b271327071207210))).map Grid.toRows)
private def box30328_12_gram140_run0 : Option (Grid 12) := box30328_12_gram140_run0Rows.map Grid.ofRows
private theorem box30328_12_gram140_run0_eq : (box30328_12_gram139_left.bind (run row30328Orientation.signs 32 0xa43243616431423161506130312064a942a963b860b880b69276327676b572b560b56385b26565838073865397a2a432a6b065b0b2a072a0421063b892a642968675876587b3a253a37263726072b0714031a6b065b071b072a0b3705320321043b853b792a6a672a0726072b071a6b071b072a0ba70b3703170b31031b772b571a5a0726072b052b271b071a051a1b071b0b3a072b571a5b073b3a2a372a172a072b052b271327071207210)) = box30328_12_gram140_run0 := by decide +kernel

private def box30328_12_gram140_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram140_run0.bind (run row30328Orientation.signs 32 0xa43243616431423161506130312064a942a963b860b880b69276327676b572b560b56385b26565838073865397a2a432a6b065b0b2a072a0421063b892a642968675876587b3a253a37263726072b0714031a6b065b071b072a0b3705320321043b853b792a6a672a0726072))).map Grid.toRows)
private def box30328_12_gram140_run32 : Option (Grid 12) := box30328_12_gram140_run32Rows.map Grid.ofRows
private theorem box30328_12_gram140_run32_eq : (box30328_12_gram140_run0.bind (run row30328Orientation.signs 32 0xa43243616431423161506130312064a942a963b860b880b69276327676b572b560b56385b26565838073865397a2a432a6b065b0b2a072a0421063b892a642968675876587b3a253a37263726072b0714031a6b065b071b072a0b3705320321043b853b792a6a672a0726072)) = box30328_12_gram140_run32 := by decide +kernel

private def box30328_12_gram140_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram140_run32.bind (run row30328Orientation.signs 22 0xa43243616431423161506130312064a942a963b860b880b69276327676b572b560b56385b265658380738653))).map Grid.toRows)
private def box30328_12_gram140_run64 : Option (Grid 12) := box30328_12_gram140_run64Rows.map Grid.ofRows
private theorem box30328_12_gram140_run64_eq : (box30328_12_gram140_run32.bind (run row30328Orientation.signs 22 0xa43243616431423161506130312064a942a963b860b880b69276327676b572b560b56385b265658380738653)) = box30328_12_gram140_run64 := by decide +kernel

private theorem box30328_12_gram140_run : box30328_12_gram139_left.bind (run row30328Orientation.signs 86 0xa43243616431423161506130312064a942a963b860b880b69276327676b572b560b56385b26565838073865397a2a432a6b065b0b2a072a0421063b892a642968675876587b3a253a37263726072b0714031a6b065b071b072a0b3705320321043b853b792a6a672a0726072b071a6b071b072a0ba70b3703170b31031b772b571a5a0726072b052b271b071a051a1b071b0b3a072b571a5b073b3a2a372a172a072b052b271327071207210) = box30328_12_gram140_run64 :=
  run_from_eq row30328Orientation.signs 32 54 0xa43243616431423161506130312064a942a963b860b880b69276327676b572b560b56385b26565838073865397a2a432a6b065b0b2a072a0421063b892a642968675876587b3a253a37263726072b0714031a6b065b071b072a0b3705320321043b853b792a6a672a0726072b071a6b071b072a0ba70b3703170b31031b772b571a5a0726072b052b271b071a051a1b071b0b3a072b571a5b073b3a2a372a172a072b052b271327071207210 box30328_12_gram140_run0_eq (run_from_eq row30328Orientation.signs 32 22 0xa43243616431423161506130312064a942a963b860b880b69276327676b572b560b56385b26565838073865397a2a432a6b065b0b2a072a0421063b892a642968675876587b3a253a37263726072b0714031a6b065b071b072a0b3705320321043b853b792a6a672a0726072 box30328_12_gram140_run32_eq (box30328_12_gram140_run64_eq))

def box30328_12_gram140 : Tree 12 := .close 86 0xa43243616431423161506130312064a942a963b860b880b69276327676b572b560b56385b26565838073865397a2a432a6b065b0b2a072a0421063b892a642968675876587b3a253a37263726072b0714031a6b065b071b072a0b3705320321043b853b792a6a672a0726072b071a6b071b072a0ba70b3703170b31031b772b571a5a0726072b052b271b071a051a1b071b0b3a072b571a5b073b3a2a372a172a072b052b271327071207210
private theorem box30328_12_gram140_checked : box30328_12_gram140.checkToFrom row30328Orientation.signs (fun _ => false) box30328_12_gram139_left = true :=
  Tree.checkToFrom_close_eq box30328_12_gram140_run (by decide +kernel)

private def box30328_12_gram141_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram139_right.bind (run row30328Orientation.signs 32 0x827676838673827363728762873272a063b882b686a08073a8538753a2538253a672a372a072607272a0823053203210a8b753b787b3b370317031b7b07371b0b3a071a5b052a051a1b0b2a0b0738073b3a2a372a07232707230))).map Grid.toRows)
private def box30328_12_gram141_run0 : Option (Grid 12) := box30328_12_gram141_run0Rows.map Grid.ofRows
private theorem box30328_12_gram141_run0_eq : (box30328_12_gram139_right.bind (run row30328Orientation.signs 32 0x827676838673827363728762873272a063b882b686a08073a8538753a2538253a672a372a072607272a0823053203210a8b753b787b3b370317031b7b07371b0b3a071a5b052a051a1b0b2a0b0738073b3a2a372a07232707230)) = box30328_12_gram141_run0 := by decide +kernel

private def box30328_12_gram141_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram141_run0.bind (run row30328Orientation.signs 13 0x827676838673827363728762873272a063b882b686a08073a853))).map Grid.toRows)
private def box30328_12_gram141_run32 : Option (Grid 12) := box30328_12_gram141_run32Rows.map Grid.ofRows
private theorem box30328_12_gram141_run32_eq : (box30328_12_gram141_run0.bind (run row30328Orientation.signs 13 0x827676838673827363728762873272a063b882b686a08073a853)) = box30328_12_gram141_run32 := by decide +kernel

private theorem box30328_12_gram141_run : box30328_12_gram139_right.bind (run row30328Orientation.signs 45 0x827676838673827363728762873272a063b882b686a08073a8538753a2538253a672a372a072607272a0823053203210a8b753b787b3b370317031b7b07371b0b3a071a5b052a051a1b0b2a0b0738073b3a2a372a07232707230) = box30328_12_gram141_run32 :=
  run_from_eq row30328Orientation.signs 32 13 0x827676838673827363728762873272a063b882b686a08073a8538753a2538253a672a372a072607272a0823053203210a8b753b787b3b370317031b7b07371b0b3a071a5b052a051a1b0b2a0b0738073b3a2a372a07232707230 box30328_12_gram141_run0_eq (box30328_12_gram141_run32_eq)

def box30328_12_gram141 : Tree 12 := .close 45 0x827676838673827363728762873272a063b882b686a08073a8538753a2538253a672a372a072607272a0823053203210a8b753b787b3b370317031b7b07371b0b3a071a5b052a051a1b0b2a0b0738073b3a2a372a07232707230
private theorem box30328_12_gram141_checked : box30328_12_gram141.checkToFrom row30328Orientation.signs (fun _ => false) box30328_12_gram139_right = true :=
  Tree.checkToFrom_close_eq box30328_12_gram141_run (by decide +kernel)

def box30328_12_gram139 : Tree 12 := .split 9 0x72a0a0b571a5b052a05172b5a1b5b2a5ba75 0 7 (101493843031802) box30328_12_gram140 box30328_12_gram141
private theorem box30328_12_gram139_checked : box30328_12_gram139.checkToFrom row30328Orientation.signs (fun _ => false) box30328_12_gram125_right = true :=
  Tree.checkToFrom_split_eq box30328_12_gram139_run box30328_12_gram139_left_eq box30328_12_gram139_right_eq box30328_12_gram140_checked box30328_12_gram141_checked

def box30328_12_gram125 : Tree 12 := .split 2 0x31202150 5 7 (-184144349647361) box30328_12_gram126 box30328_12_gram139
theorem box30328_12_gram125_checked : box30328_12_gram125.checkToFrom row30328Orientation.signs (fun _ => false) box30328_12_gram124_left = true :=
  Tree.checkToFrom_split_eq box30328_12_gram125_run box30328_12_gram125_left_eq box30328_12_gram125_right_eq box30328_12_gram126_checked box30328_12_gram139_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
