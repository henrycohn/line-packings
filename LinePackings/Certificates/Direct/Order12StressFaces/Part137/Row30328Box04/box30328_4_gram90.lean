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
private def box30328_4_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_4_gram80_right.bind (run row30328Orientation.signs 6 0x42106152b052a05140512150))).map Grid.toRows)
private def box30328_4_gram90_run0 : Option (Grid 12) := box30328_4_gram90_run0Rows.map Grid.ofRows
private theorem box30328_4_gram90_run0_eq : (box30328_4_gram80_right.bind (run row30328Orientation.signs 6 0x42106152b052a05140512150)) = box30328_4_gram90_run0 := by decide +kernel

private theorem box30328_4_gram90_run : box30328_4_gram80_right.bind (run row30328Orientation.signs 6 0x42106152b052a05140512150) = box30328_4_gram90_run0 :=
  box30328_4_gram90_run0_eq

private def box30328_4_gram90_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_4_gram90_run0 0 0 0 7 (86612758542120) false).map Grid.toRows)
private def box30328_4_gram90_left : Option (Grid 12) := box30328_4_gram90_leftRows.map Grid.ofRows
private theorem box30328_4_gram90_left_eq : splitChild? row30328Orientation.signs box30328_4_gram90_run0 0 0 0 7 (86612758542120) false = box30328_4_gram90_left := by decide +kernel

private def box30328_4_gram90_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_4_gram90_run0 0 0 0 7 (86612758542120) true).map Grid.toRows)
private def box30328_4_gram90_right : Option (Grid 12) := box30328_4_gram90_rightRows.map Grid.ofRows
private theorem box30328_4_gram90_right_eq : splitChild? row30328Orientation.signs box30328_4_gram90_run0 0 0 0 7 (86612758542120) true = box30328_4_gram90_right := by decide +kernel

private theorem box30328_4_gram91_run : box30328_4_gram90_left.bind (run row30328Orientation.signs 0 0x0) = box30328_4_gram90_left :=
  run_from_zero row30328Orientation.signs 0 box30328_4_gram90_left

private def box30328_4_gram91_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_4_gram90_left 0 0 5 7 (-181870717206320) false).map Grid.toRows)
private def box30328_4_gram91_left : Option (Grid 12) := box30328_4_gram91_leftRows.map Grid.ofRows
private theorem box30328_4_gram91_left_eq : splitChild? row30328Orientation.signs box30328_4_gram90_left 0 0 5 7 (-181870717206320) false = box30328_4_gram91_left := by decide +kernel

private def box30328_4_gram91_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_4_gram90_left 0 0 5 7 (-181870717206320) true).map Grid.toRows)
private def box30328_4_gram91_right : Option (Grid 12) := box30328_4_gram91_rightRows.map Grid.ofRows
private theorem box30328_4_gram91_right_eq : splitChild? row30328Orientation.signs box30328_4_gram90_left 0 0 5 7 (-181870717206320) true = box30328_4_gram91_right := by decide +kernel

private def box30328_4_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_4_gram91_left.bind (run row30328Orientation.signs 32 0x64313160431064a961a940a963b831b790a791769076865397a290a2a672637291726172a432a051a6b065b0a1b071b072a032a0ba7086ba42969276a853a25397a2a37272a032a0531043b853b792a6a8b5a672a372a0726072b052b071a051a6b0a1b071b065a0b2a072a032a0ba70a670b3703170ba50b31031b772b571a5a372a0726072b052b271b071a051a1b071b0b3a072a032a0a37071a5b0a5a172a072b052a05171b072a0712072b5a1b5a0b5b2a571a5b0a5ba75))).map Grid.toRows)
private def box30328_4_gram92_run0 : Option (Grid 12) := box30328_4_gram92_run0Rows.map Grid.ofRows
private theorem box30328_4_gram92_run0_eq : (box30328_4_gram91_left.bind (run row30328Orientation.signs 32 0x64313160431064a961a940a963b831b790a791769076865397a290a2a672637291726172a432a051a6b065b0a1b071b072a032a0ba7086ba42969276a853a25397a2a37272a032a0531043b853b792a6a8b5a672a372a0726072b052b071a051a6b0a1b071b065a0b2a072a032a0ba70a670b3703170ba50b31031b772b571a5a372a0726072b052b271b071a051a1b071b0b3a072a032a0a37071a5b0a5a172a072b052a05171b072a0712072b5a1b5a0b5b2a571a5b0a5ba75)) = box30328_4_gram92_run0 := by decide +kernel

private def box30328_4_gram92_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_4_gram92_run0.bind (run row30328Orientation.signs 32 0x64313160431064a961a940a963b831b790a791769076865397a290a2a672637291726172a432a051a6b065b0a1b071b072a032a0ba7086ba42969276a853a25397a2a37272a032a0531043b853b792a6a8b5a672a372a0726072b052b071a051a6b0a1b071b065a0b2a072a032a0ba70a670b3703170ba50b310))).map Grid.toRows)
private def box30328_4_gram92_run32 : Option (Grid 12) := box30328_4_gram92_run32Rows.map Grid.ofRows
private theorem box30328_4_gram92_run32_eq : (box30328_4_gram92_run0.bind (run row30328Orientation.signs 32 0x64313160431064a961a940a963b831b790a791769076865397a290a2a672637291726172a432a051a6b065b0a1b071b072a032a0ba7086ba42969276a853a25397a2a37272a032a0531043b853b792a6a8b5a672a372a0726072b052b071a051a6b0a1b071b065a0b2a072a032a0ba70a670b3703170ba50b310)) = box30328_4_gram92_run32 := by decide +kernel

private def box30328_4_gram92_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_4_gram92_run32.bind (run row30328Orientation.signs 29 0x64313160431064a961a940a963b831b790a791769076865397a290a2a672637291726172a432a051a6b065b0a1b071b072a032a0ba7086ba4296))).map Grid.toRows)
private def box30328_4_gram92_run64 : Option (Grid 12) := box30328_4_gram92_run64Rows.map Grid.ofRows
private theorem box30328_4_gram92_run64_eq : (box30328_4_gram92_run32.bind (run row30328Orientation.signs 29 0x64313160431064a961a940a963b831b790a791769076865397a290a2a672637291726172a432a051a6b065b0a1b071b072a032a0ba7086ba4296)) = box30328_4_gram92_run64 := by decide +kernel

private theorem box30328_4_gram92_run : box30328_4_gram91_left.bind (run row30328Orientation.signs 93 0x64313160431064a961a940a963b831b790a791769076865397a290a2a672637291726172a432a051a6b065b0a1b071b072a032a0ba7086ba42969276a853a25397a2a37272a032a0531043b853b792a6a8b5a672a372a0726072b052b071a051a6b0a1b071b065a0b2a072a032a0ba70a670b3703170ba50b31031b772b571a5a372a0726072b052b271b071a051a1b071b0b3a072a032a0a37071a5b0a5a172a072b052a05171b072a0712072b5a1b5a0b5b2a571a5b0a5ba75) = box30328_4_gram92_run64 :=
  run_from_eq row30328Orientation.signs 32 61 0x64313160431064a961a940a963b831b790a791769076865397a290a2a672637291726172a432a051a6b065b0a1b071b072a032a0ba7086ba42969276a853a25397a2a37272a032a0531043b853b792a6a8b5a672a372a0726072b052b071a051a6b0a1b071b065a0b2a072a032a0ba70a670b3703170ba50b31031b772b571a5a372a0726072b052b271b071a051a1b071b0b3a072a032a0a37071a5b0a5a172a072b052a05171b072a0712072b5a1b5a0b5b2a571a5b0a5ba75 box30328_4_gram92_run0_eq (run_from_eq row30328Orientation.signs 32 29 0x64313160431064a961a940a963b831b790a791769076865397a290a2a672637291726172a432a051a6b065b0a1b071b072a032a0ba7086ba42969276a853a25397a2a37272a032a0531043b853b792a6a8b5a672a372a0726072b052b071a051a6b0a1b071b065a0b2a072a032a0ba70a670b3703170ba50b310 box30328_4_gram92_run32_eq (box30328_4_gram92_run64_eq))

def box30328_4_gram92 : Tree 12 := .close 93 0x64313160431064a961a940a963b831b790a791769076865397a290a2a672637291726172a432a051a6b065b0a1b071b072a032a0ba7086ba42969276a853a25397a2a37272a032a0531043b853b792a6a8b5a672a372a0726072b052b071a051a6b0a1b071b065a0b2a072a032a0ba70a670b3703170ba50b31031b772b571a5a372a0726072b052b271b071a051a1b071b0b3a072a032a0a37071a5b0a5a172a072b052a05171b072a0712072b5a1b5a0b5b2a571a5b0a5ba75
private theorem box30328_4_gram92_checked : box30328_4_gram92.checkToFrom row30328Orientation.signs (fun _ => false) box30328_4_gram91_left = true :=
  Tree.checkToFrom_close_eq box30328_4_gram92_run (by decide +kernel)

private def box30328_4_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_4_gram91_right.bind (run row30328Orientation.signs 32 0x6583865365726372537276b065b072a032a0a270531031b7b3a2a372a0726072b071a05171b03270b1707210b0a772b571a5a172b052b271a05172a0712072b5a1b5a0b5b2a571a5ba75))).map Grid.toRows)
private def box30328_4_gram93_run0 : Option (Grid 12) := box30328_4_gram93_run0Rows.map Grid.ofRows
private theorem box30328_4_gram93_run0_eq : (box30328_4_gram91_right.bind (run row30328Orientation.signs 32 0x6583865365726372537276b065b072a032a0a270531031b7b3a2a372a0726072b071a05171b03270b1707210b0a772b571a5a172b052b271a05172a0712072b5a1b5a0b5b2a571a5ba75)) = box30328_4_gram93_run0 := by decide +kernel

private def box30328_4_gram93_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_4_gram93_run0.bind (run row30328Orientation.signs 5 0x65838653657263725372))).map Grid.toRows)
private def box30328_4_gram93_run32 : Option (Grid 12) := box30328_4_gram93_run32Rows.map Grid.ofRows
private theorem box30328_4_gram93_run32_eq : (box30328_4_gram93_run0.bind (run row30328Orientation.signs 5 0x65838653657263725372)) = box30328_4_gram93_run32 := by decide +kernel

private theorem box30328_4_gram93_run : box30328_4_gram91_right.bind (run row30328Orientation.signs 37 0x6583865365726372537276b065b072a032a0a270531031b7b3a2a372a0726072b071a05171b03270b1707210b0a772b571a5a172b052b271a05172a0712072b5a1b5a0b5b2a571a5ba75) = box30328_4_gram93_run32 :=
  run_from_eq row30328Orientation.signs 32 5 0x6583865365726372537276b065b072a032a0a270531031b7b3a2a372a0726072b071a05171b03270b1707210b0a772b571a5a172b052b271a05172a0712072b5a1b5a0b5b2a571a5ba75 box30328_4_gram93_run0_eq (box30328_4_gram93_run32_eq)

def box30328_4_gram93 : Tree 12 := .close 37 0x6583865365726372537276b065b072a032a0a270531031b7b3a2a372a0726072b071a05171b03270b1707210b0a772b571a5a172b052b271a05172a0712072b5a1b5a0b5b2a571a5ba75
private theorem box30328_4_gram93_checked : box30328_4_gram93.checkToFrom row30328Orientation.signs (fun _ => false) box30328_4_gram91_right = true :=
  Tree.checkToFrom_close_eq box30328_4_gram93_run (by decide +kernel)

def box30328_4_gram91 : Tree 12 := .split 0 0x0 5 7 (-181870717206320) box30328_4_gram92 box30328_4_gram93
private theorem box30328_4_gram91_checked : box30328_4_gram91.checkToFrom row30328Orientation.signs (fun _ => false) box30328_4_gram90_left = true :=
  Tree.checkToFrom_split_eq box30328_4_gram91_run box30328_4_gram91_left_eq box30328_4_gram91_right_eq box30328_4_gram92_checked box30328_4_gram93_checked

private theorem box30328_4_gram94_run : box30328_4_gram90_right.bind (run row30328Orientation.signs 0 0x0) = box30328_4_gram90_right :=
  run_from_zero row30328Orientation.signs 0 box30328_4_gram90_right

private def box30328_4_gram94_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_4_gram90_right 0 0 5 7 (-181870717206320) false).map Grid.toRows)
private def box30328_4_gram94_left : Option (Grid 12) := box30328_4_gram94_leftRows.map Grid.ofRows
private theorem box30328_4_gram94_left_eq : splitChild? row30328Orientation.signs box30328_4_gram90_right 0 0 5 7 (-181870717206320) false = box30328_4_gram94_left := by decide +kernel

private def box30328_4_gram94_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_4_gram90_right 0 0 5 7 (-181870717206320) true).map Grid.toRows)
private def box30328_4_gram94_right : Option (Grid 12) := box30328_4_gram94_rightRows.map Grid.ofRows
private theorem box30328_4_gram94_right_eq : splitChild? row30328Orientation.signs box30328_4_gram90_right 0 0 5 7 (-181870717206320) true = box30328_4_gram94_right := by decide +kernel

private def box30328_4_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_4_gram94_left.bind (run row30328Orientation.signs 28 0x53b731b772b571b0b2a0b370b073b052b3a0b2a0a370a0b571a56072b052a051a1b0b2a072a0b052a051a8b572b5a1b5a0b5b2a5b0a5ba75))).map Grid.toRows)
private def box30328_4_gram95_run0 : Option (Grid 12) := box30328_4_gram95_run0Rows.map Grid.ofRows
private theorem box30328_4_gram95_run0_eq : (box30328_4_gram94_left.bind (run row30328Orientation.signs 28 0x53b731b772b571b0b2a0b370b073b052b3a0b2a0a370a0b571a56072b052a051a1b0b2a072a0b052a051a8b572b5a1b5a0b5b2a5b0a5ba75)) = box30328_4_gram95_run0 := by decide +kernel

private theorem box30328_4_gram95_run : box30328_4_gram94_left.bind (run row30328Orientation.signs 28 0x53b731b772b571b0b2a0b370b073b052b3a0b2a0a370a0b571a56072b052a051a1b0b2a072a0b052a051a8b572b5a1b5a0b5b2a5b0a5ba75) = box30328_4_gram95_run0 :=
  box30328_4_gram95_run0_eq

private def box30328_4_gram95_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_4_gram95_run0 0 0 0 5 (145662115723982) false).map Grid.toRows)
private def box30328_4_gram95_left : Option (Grid 12) := box30328_4_gram95_leftRows.map Grid.ofRows
private theorem box30328_4_gram95_left_eq : splitChild? row30328Orientation.signs box30328_4_gram95_run0 0 0 0 5 (145662115723982) false = box30328_4_gram95_left := by decide +kernel

private def box30328_4_gram95_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_4_gram95_run0 0 0 0 5 (145662115723982) true).map Grid.toRows)
private def box30328_4_gram95_right : Option (Grid 12) := box30328_4_gram95_rightRows.map Grid.ofRows
private theorem box30328_4_gram95_right_eq : splitChild? row30328Orientation.signs box30328_4_gram95_run0 0 0 0 5 (145662115723982) true = box30328_4_gram95_right := by decide +kernel

private def box30328_4_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_4_gram95_left.bind (run row30328Orientation.signs 32 0x706363726052763232a063b865838653a253a3726372653272a032a063b853b7a253a372b3a072a032a086ba53b7a853a253a372a6b0b3a032a053b765b2a3726372605265b0b2a072a032a0b370ba50a0b5a372b052a05132a0))).map Grid.toRows)
private def box30328_4_gram96_run0 : Option (Grid 12) := box30328_4_gram96_run0Rows.map Grid.ofRows
private theorem box30328_4_gram96_run0_eq : (box30328_4_gram95_left.bind (run row30328Orientation.signs 32 0x706363726052763232a063b865838653a253a3726372653272a032a063b853b7a253a372b3a072a032a086ba53b7a853a253a372a6b0b3a032a053b765b2a3726372605265b0b2a072a032a0b370ba50a0b5a372b052a05132a0)) = box30328_4_gram96_run0 := by decide +kernel

private def box30328_4_gram96_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_4_gram96_run0.bind (run row30328Orientation.signs 13 0x706363726052763232a063b865838653a253a3726372653272a0))).map Grid.toRows)
private def box30328_4_gram96_run32 : Option (Grid 12) := box30328_4_gram96_run32Rows.map Grid.ofRows
private theorem box30328_4_gram96_run32_eq : (box30328_4_gram96_run0.bind (run row30328Orientation.signs 13 0x706363726052763232a063b865838653a253a3726372653272a0)) = box30328_4_gram96_run32 := by decide +kernel

private theorem box30328_4_gram96_run : box30328_4_gram95_left.bind (run row30328Orientation.signs 45 0x706363726052763232a063b865838653a253a3726372653272a032a063b853b7a253a372b3a072a032a086ba53b7a853a253a372a6b0b3a032a053b765b2a3726372605265b0b2a072a032a0b370ba50a0b5a372b052a05132a0) = box30328_4_gram96_run32 :=
  run_from_eq row30328Orientation.signs 32 13 0x706363726052763232a063b865838653a253a3726372653272a032a063b853b7a253a372b3a072a032a086ba53b7a853a253a372a6b0b3a032a053b765b2a3726372605265b0b2a072a032a0b370ba50a0b5a372b052a05132a0 box30328_4_gram96_run0_eq (box30328_4_gram96_run32_eq)

def box30328_4_gram96 : Tree 12 := .close 45 0x706363726052763232a063b865838653a253a3726372653272a032a063b853b7a253a372b3a072a032a086ba53b7a853a253a372a6b0b3a032a053b765b2a3726372605265b0b2a072a032a0b370ba50a0b5a372b052a05132a0
private theorem box30328_4_gram96_checked : box30328_4_gram96.checkToFrom row30328Orientation.signs (fun _ => false) box30328_4_gram95_left = true :=
  Tree.checkToFrom_close_eq box30328_4_gram96_run (by decide +kernel)

private def box30328_4_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_4_gram95_right.bind (run row30328Orientation.signs 32 0x652060b880b665838673807363728762b052605265b086a0b2a032a063b853b782b672b5a0b5a853a2538253a372b0526052a05165b0a1b086a0b2a032a0b370823053b772b5a0b5b0a58073a8538753a372b05260526571a05165b0a1b061b0b2a032a0b3705310a0b5b0a5a672a3726172b0526052a05165b032a03170725071502150))).map Grid.toRows)
private def box30328_4_gram97_run0 : Option (Grid 12) := box30328_4_gram97_run0Rows.map Grid.ofRows
private theorem box30328_4_gram97_run0_eq : (box30328_4_gram95_right.bind (run row30328Orientation.signs 32 0x652060b880b665838673807363728762b052605265b086a0b2a032a063b853b782b672b5a0b5a853a2538253a372b0526052a05165b0a1b086a0b2a032a0b370823053b772b5a0b5b0a58073a8538753a372b05260526571a05165b0a1b061b0b2a032a0b3705310a0b5b0a5a672a3726172b0526052a05165b032a03170725071502150)) = box30328_4_gram97_run0 := by decide +kernel

private def box30328_4_gram97_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_4_gram97_run0.bind (run row30328Orientation.signs 32 0x652060b880b665838673807363728762b052605265b086a0b2a032a063b853b782b672b5a0b5a853a2538253a372b0526052a05165b0a1b086a0b2a032a0b370823053b7))).map Grid.toRows)
private def box30328_4_gram97_run32 : Option (Grid 12) := box30328_4_gram97_run32Rows.map Grid.ofRows
private theorem box30328_4_gram97_run32_eq : (box30328_4_gram97_run0.bind (run row30328Orientation.signs 32 0x652060b880b665838673807363728762b052605265b086a0b2a032a063b853b782b672b5a0b5a853a2538253a372b0526052a05165b0a1b086a0b2a032a0b370823053b7)) = box30328_4_gram97_run32 := by decide +kernel

private def box30328_4_gram97_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_4_gram97_run32.bind (run row30328Orientation.signs 2 0x652060b8))).map Grid.toRows)
private def box30328_4_gram97_run64 : Option (Grid 12) := box30328_4_gram97_run64Rows.map Grid.ofRows
private theorem box30328_4_gram97_run64_eq : (box30328_4_gram97_run32.bind (run row30328Orientation.signs 2 0x652060b8)) = box30328_4_gram97_run64 := by decide +kernel

private theorem box30328_4_gram97_run : box30328_4_gram95_right.bind (run row30328Orientation.signs 66 0x652060b880b665838673807363728762b052605265b086a0b2a032a063b853b782b672b5a0b5a853a2538253a372b0526052a05165b0a1b086a0b2a032a0b370823053b772b5a0b5b0a58073a8538753a372b05260526571a05165b0a1b061b0b2a032a0b3705310a0b5b0a5a672a3726172b0526052a05165b032a03170725071502150) = box30328_4_gram97_run64 :=
  run_from_eq row30328Orientation.signs 32 34 0x652060b880b665838673807363728762b052605265b086a0b2a032a063b853b782b672b5a0b5a853a2538253a372b0526052a05165b0a1b086a0b2a032a0b370823053b772b5a0b5b0a58073a8538753a372b05260526571a05165b0a1b061b0b2a032a0b3705310a0b5b0a5a672a3726172b0526052a05165b032a03170725071502150 box30328_4_gram97_run0_eq (run_from_eq row30328Orientation.signs 32 2 0x652060b880b665838673807363728762b052605265b086a0b2a032a063b853b782b672b5a0b5a853a2538253a372b0526052a05165b0a1b086a0b2a032a0b370823053b7 box30328_4_gram97_run32_eq (box30328_4_gram97_run64_eq))

def box30328_4_gram97 : Tree 12 := .close 66 0x652060b880b665838673807363728762b052605265b086a0b2a032a063b853b782b672b5a0b5a853a2538253a372b0526052a05165b0a1b086a0b2a032a0b370823053b772b5a0b5b0a58073a8538753a372b05260526571a05165b0a1b061b0b2a032a0b3705310a0b5b0a5a672a3726172b0526052a05165b032a03170725071502150
private theorem box30328_4_gram97_checked : box30328_4_gram97.checkToFrom row30328Orientation.signs (fun _ => false) box30328_4_gram95_right = true :=
  Tree.checkToFrom_close_eq box30328_4_gram97_run (by decide +kernel)

def box30328_4_gram95 : Tree 12 := .split 28 0x53b731b772b571b0b2a0b370b073b052b3a0b2a0a370a0b571a56072b052a051a1b0b2a072a0b052a051a8b572b5a1b5a0b5b2a5b0a5ba75 0 5 (145662115723982) box30328_4_gram96 box30328_4_gram97
private theorem box30328_4_gram95_checked : box30328_4_gram95.checkToFrom row30328Orientation.signs (fun _ => false) box30328_4_gram94_left = true :=
  Tree.checkToFrom_split_eq box30328_4_gram95_run box30328_4_gram95_left_eq box30328_4_gram95_right_eq box30328_4_gram96_checked box30328_4_gram97_checked

private def box30328_4_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_4_gram94_right.bind (run row30328Orientation.signs 32 0x917691a46174716497a274a2a43272a032a064a942a961a943b89276b483a25397a243a2a372a1729172a432a6b071b0b3a072a032a042a953b79276a25397a2a3726172a0726072b052a432b3a0b2a072a032a043b853b792a64296a253a672a372a051a6b0a1b0b3a072a032a053b792a6a253a672a372a0726072b052b071a051a6b0a1b071b0b2a072a032a0b370531053b7a3723172a0726072b05274b1b271b071a051a1b071b0b3a072a032a072b571a5a372a072b052b271b071a051a1b071b072a032a0a370712072b5a0b571a5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b5b2a5ba75))).map Grid.toRows)
private def box30328_4_gram98_run0 : Option (Grid 12) := box30328_4_gram98_run0Rows.map Grid.ofRows
private theorem box30328_4_gram98_run0_eq : (box30328_4_gram94_right.bind (run row30328Orientation.signs 32 0x917691a46174716497a274a2a43272a032a064a942a961a943b89276b483a25397a243a2a372a1729172a432a6b071b0b3a072a032a042a953b79276a25397a2a3726172a0726072b052a432b3a0b2a072a032a043b853b792a64296a253a672a372a051a6b0a1b0b3a072a032a053b792a6a253a672a372a0726072b052b071a051a6b0a1b071b0b2a072a032a0b370531053b7a3723172a0726072b05274b1b271b071a051a1b071b0b3a072a032a072b571a5a372a072b052b271b071a051a1b071b072a032a0a370712072b5a0b571a5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b5b2a5ba75)) = box30328_4_gram98_run0 := by decide +kernel

private def box30328_4_gram98_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_4_gram98_run0.bind (run row30328Orientation.signs 32 0x917691a46174716497a274a2a43272a032a064a942a961a943b89276b483a25397a243a2a372a1729172a432a6b071b0b3a072a032a042a953b79276a25397a2a3726172a0726072b052a432b3a0b2a072a032a043b853b792a64296a253a672a372a051a6b0a1b0b3a072a032a053b792a6a253a672a372a0726072b052b071a051a6b0a1b071b0b2a072a032a0b370531053b7a3723172a0726072b05274b1b271b071a051a1b071b0))).map Grid.toRows)
private def box30328_4_gram98_run32 : Option (Grid 12) := box30328_4_gram98_run32Rows.map Grid.ofRows
private theorem box30328_4_gram98_run32_eq : (box30328_4_gram98_run0.bind (run row30328Orientation.signs 32 0x917691a46174716497a274a2a43272a032a064a942a961a943b89276b483a25397a243a2a372a1729172a432a6b071b0b3a072a032a042a953b79276a25397a2a3726172a0726072b052a432b3a0b2a072a032a043b853b792a64296a253a672a372a051a6b0a1b0b3a072a032a053b792a6a253a672a372a0726072b052b071a051a6b0a1b071b0b2a072a032a0b370531053b7a3723172a0726072b05274b1b271b071a051a1b071b0)) = box30328_4_gram98_run32 := by decide +kernel

private def box30328_4_gram98_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_4_gram98_run32.bind (run row30328Orientation.signs 32 0x917691a46174716497a274a2a43272a032a064a942a961a943b89276b483a25397a243a2a372a1729172a432a6b071b0b3a072a032a042a953b79276a25397a2a3726172a0726072b052a432b3a0b2a072a032a043b853b792a64296a253a672a372a051a6b0a1b0b3a0))).map Grid.toRows)
private def box30328_4_gram98_run64 : Option (Grid 12) := box30328_4_gram98_run64Rows.map Grid.ofRows
private theorem box30328_4_gram98_run64_eq : (box30328_4_gram98_run32.bind (run row30328Orientation.signs 32 0x917691a46174716497a274a2a43272a032a064a942a961a943b89276b483a25397a243a2a372a1729172a432a6b071b0b3a072a032a042a953b79276a25397a2a3726172a0726072b052a432b3a0b2a072a032a043b853b792a64296a253a672a372a051a6b0a1b0b3a0)) = box30328_4_gram98_run64 := by decide +kernel

private def box30328_4_gram98_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_4_gram98_run64.bind (run row30328Orientation.signs 21 0x917691a46174716497a274a2a43272a032a064a942a961a943b89276b483a25397a243a2a372a1729172))).map Grid.toRows)
private def box30328_4_gram98_run96 : Option (Grid 12) := box30328_4_gram98_run96Rows.map Grid.ofRows
private theorem box30328_4_gram98_run96_eq : (box30328_4_gram98_run64.bind (run row30328Orientation.signs 21 0x917691a46174716497a274a2a43272a032a064a942a961a943b89276b483a25397a243a2a372a1729172)) = box30328_4_gram98_run96 := by decide +kernel

private theorem box30328_4_gram98_run : box30328_4_gram94_right.bind (run row30328Orientation.signs 117 0x917691a46174716497a274a2a43272a032a064a942a961a943b89276b483a25397a243a2a372a1729172a432a6b071b0b3a072a032a042a953b79276a25397a2a3726172a0726072b052a432b3a0b2a072a032a043b853b792a64296a253a672a372a051a6b0a1b0b3a072a032a053b792a6a253a672a372a0726072b052b071a051a6b0a1b071b0b2a072a032a0b370531053b7a3723172a0726072b05274b1b271b071a051a1b071b0b3a072a032a072b571a5a372a072b052b271b071a051a1b071b072a032a0a370712072b5a0b571a5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b5b2a5ba75) = box30328_4_gram98_run96 :=
  run_from_eq row30328Orientation.signs 32 85 0x917691a46174716497a274a2a43272a032a064a942a961a943b89276b483a25397a243a2a372a1729172a432a6b071b0b3a072a032a042a953b79276a25397a2a3726172a0726072b052a432b3a0b2a072a032a043b853b792a64296a253a672a372a051a6b0a1b0b3a072a032a053b792a6a253a672a372a0726072b052b071a051a6b0a1b071b0b2a072a032a0b370531053b7a3723172a0726072b05274b1b271b071a051a1b071b0b3a072a032a072b571a5a372a072b052b271b071a051a1b071b072a032a0a370712072b5a0b571a5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b5b2a5ba75 box30328_4_gram98_run0_eq (run_from_eq row30328Orientation.signs 32 53 0x917691a46174716497a274a2a43272a032a064a942a961a943b89276b483a25397a243a2a372a1729172a432a6b071b0b3a072a032a042a953b79276a25397a2a3726172a0726072b052a432b3a0b2a072a032a043b853b792a64296a253a672a372a051a6b0a1b0b3a072a032a053b792a6a253a672a372a0726072b052b071a051a6b0a1b071b0b2a072a032a0b370531053b7a3723172a0726072b05274b1b271b071a051a1b071b0 box30328_4_gram98_run32_eq (run_from_eq row30328Orientation.signs 32 21 0x917691a46174716497a274a2a43272a032a064a942a961a943b89276b483a25397a243a2a372a1729172a432a6b071b0b3a072a032a042a953b79276a25397a2a3726172a0726072b052a432b3a0b2a072a032a043b853b792a64296a253a672a372a051a6b0a1b0b3a0 box30328_4_gram98_run64_eq (box30328_4_gram98_run96_eq)))

def box30328_4_gram98 : Tree 12 := .close 117 0x917691a46174716497a274a2a43272a032a064a942a961a943b89276b483a25397a243a2a372a1729172a432a6b071b0b3a072a032a042a953b79276a25397a2a3726172a0726072b052a432b3a0b2a072a032a043b853b792a64296a253a672a372a051a6b0a1b0b3a072a032a053b792a6a253a672a372a0726072b052b071a051a6b0a1b071b0b2a072a032a0b370531053b7a3723172a0726072b05274b1b271b071a051a1b071b0b3a072a032a072b571a5a372a072b052b271b071a051a1b071b072a032a0a370712072b5a0b571a5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b5b2a5ba75
private theorem box30328_4_gram98_checked : box30328_4_gram98.checkToFrom row30328Orientation.signs (fun _ => false) box30328_4_gram94_right = true :=
  Tree.checkToFrom_close_eq box30328_4_gram98_run (by decide +kernel)

def box30328_4_gram94 : Tree 12 := .split 0 0x0 5 7 (-181870717206320) box30328_4_gram95 box30328_4_gram98
private theorem box30328_4_gram94_checked : box30328_4_gram94.checkToFrom row30328Orientation.signs (fun _ => false) box30328_4_gram90_right = true :=
  Tree.checkToFrom_split_eq box30328_4_gram94_run box30328_4_gram94_left_eq box30328_4_gram94_right_eq box30328_4_gram95_checked box30328_4_gram98_checked

def box30328_4_gram90 : Tree 12 := .split 6 0x42106152b052a05140512150 0 7 (86612758542120) box30328_4_gram91 box30328_4_gram94
theorem box30328_4_gram90_checked : box30328_4_gram90.checkToFrom row30328Orientation.signs (fun _ => false) box30328_4_gram80_right = true :=
  Tree.checkToFrom_split_eq box30328_4_gram90_run box30328_4_gram90_left_eq box30328_4_gram90_right_eq box30328_4_gram91_checked box30328_4_gram94_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
