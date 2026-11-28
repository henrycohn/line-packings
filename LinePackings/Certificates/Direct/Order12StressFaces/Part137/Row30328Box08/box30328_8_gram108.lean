module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box08.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box08.Bounds

/-! # Gram checks for row 30328 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_8_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_8_gram94_right.bind (run row30328Orientation.signs 6 0x42106152b052a05140512150))).map Grid.toRows)
private def box30328_8_gram108_run0 : Option (Grid 12) := box30328_8_gram108_run0Rows.map Grid.ofRows
private theorem box30328_8_gram108_run0_eq : (box30328_8_gram94_right.bind (run row30328Orientation.signs 6 0x42106152b052a05140512150)) = box30328_8_gram108_run0 := by decide +kernel

private theorem box30328_8_gram108_run : box30328_8_gram94_right.bind (run row30328Orientation.signs 6 0x42106152b052a05140512150) = box30328_8_gram108_run0 :=
  box30328_8_gram108_run0_eq

private def box30328_8_gram108_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_8_gram108_run0 0 0 0 7 (88234466724835) false).map Grid.toRows)
private def box30328_8_gram108_left : Option (Grid 12) := box30328_8_gram108_leftRows.map Grid.ofRows
private theorem box30328_8_gram108_left_eq : splitChild? row30328Orientation.signs box30328_8_gram108_run0 0 0 0 7 (88234466724835) false = box30328_8_gram108_left := by decide +kernel

private def box30328_8_gram108_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_8_gram108_run0 0 0 0 7 (88234466724835) true).map Grid.toRows)
private def box30328_8_gram108_right : Option (Grid 12) := box30328_8_gram108_rightRows.map Grid.ofRows
private theorem box30328_8_gram108_right_eq : splitChild? row30328Orientation.signs box30328_8_gram108_run0 0 0 0 7 (88234466724835) true = box30328_8_gram108_right := by decide +kernel

private theorem box30328_8_gram109_run : box30328_8_gram108_left.bind (run row30328Orientation.signs 0 0x0) = box30328_8_gram108_left :=
  run_from_zero row30328Orientation.signs 0 box30328_8_gram108_left

private def box30328_8_gram109_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_8_gram108_left 0 0 5 7 (-182993752662158) false).map Grid.toRows)
private def box30328_8_gram109_left : Option (Grid 12) := box30328_8_gram109_leftRows.map Grid.ofRows
private theorem box30328_8_gram109_left_eq : splitChild? row30328Orientation.signs box30328_8_gram108_left 0 0 5 7 (-182993752662158) false = box30328_8_gram109_left := by decide +kernel

private def box30328_8_gram109_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_8_gram108_left 0 0 5 7 (-182993752662158) true).map Grid.toRows)
private def box30328_8_gram109_right : Option (Grid 12) := box30328_8_gram109_rightRows.map Grid.ofRows
private theorem box30328_8_gram109_right_eq : splitChild? row30328Orientation.signs box30328_8_gram108_left 0 0 5 7 (-182993752662158) true = box30328_8_gram109_right := by decide +kernel

private def box30328_8_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_8_gram109_left.bind (run row30328Orientation.signs 32 0x764174b0b46074607430431064a940a6a432b071a641a1b071b0ba70a46064a961a940a6429691726172a0726072b052a43264a992a64296a25397a2a672a372a43264a94296a43271b0b2a072a032a064a992a64296a253a672a372a43272a032a064a953b792a64296a672a372a072a432b071a051a6b0a1b071b072a032a0ba70b370531043b892a64296a372a0726072b052b071a051a6b0a1b071b0b2a072a032a0ba70b370317031b792a6a672a372a0726072b052b271b071a051a6b0a1b071b0b3a072a032a0ba70a37072b571a5a0726072b052b271b071a051a1b071b072a071a5b0a5a072b052a05172b5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_8_gram110_run0 : Option (Grid 12) := box30328_8_gram110_run0Rows.map Grid.ofRows
private theorem box30328_8_gram110_run0_eq : (box30328_8_gram109_left.bind (run row30328Orientation.signs 32 0x764174b0b46074607430431064a940a6a432b071a641a1b071b0ba70a46064a961a940a6429691726172a0726072b052a43264a992a64296a25397a2a672a372a43264a94296a43271b0b2a072a032a064a992a64296a253a672a372a43272a032a064a953b792a64296a672a372a072a432b071a051a6b0a1b071b072a032a0ba70b370531043b892a64296a372a0726072b052b071a051a6b0a1b071b0b2a072a032a0ba70b370317031b792a6a672a372a0726072b052b271b071a051a6b0a1b071b0b3a072a032a0ba70a37072b571a5a0726072b052b271b071a051a1b071b072a071a5b0a5a072b052a05172b5a1b5b2a5ba75)) = box30328_8_gram110_run0 := by decide +kernel

private def box30328_8_gram110_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_8_gram110_run0.bind (run row30328Orientation.signs 32 0x764174b0b46074607430431064a940a6a432b071a641a1b071b0ba70a46064a961a940a6429691726172a0726072b052a43264a992a64296a25397a2a672a372a43264a94296a43271b0b2a072a032a064a992a64296a253a672a372a43272a032a064a953b792a64296a672a372a072a432b071a051a6b0a1b071b072a032a0ba70b370531043b892a64296a372a0726072b052b071a051a6b0a1b071b0b2a072a032a0ba70b370317031b792a6a672a372a0726072))).map Grid.toRows)
private def box30328_8_gram110_run32 : Option (Grid 12) := box30328_8_gram110_run32Rows.map Grid.ofRows
private theorem box30328_8_gram110_run32_eq : (box30328_8_gram110_run0.bind (run row30328Orientation.signs 32 0x764174b0b46074607430431064a940a6a432b071a641a1b071b0ba70a46064a961a940a6429691726172a0726072b052a43264a992a64296a25397a2a672a372a43264a94296a43271b0b2a072a032a064a992a64296a253a672a372a43272a032a064a953b792a64296a672a372a072a432b071a051a6b0a1b071b072a032a0ba70b370531043b892a64296a372a0726072b052b071a051a6b0a1b071b0b2a072a032a0ba70b370317031b792a6a672a372a0726072)) = box30328_8_gram110_run32 := by decide +kernel

private def box30328_8_gram110_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_8_gram110_run32.bind (run row30328Orientation.signs 32 0x764174b0b46074607430431064a940a6a432b071a641a1b071b0ba70a46064a961a940a6429691726172a0726072b052a43264a992a64296a25397a2a672a372a43264a94296a43271b0b2a072a032a064a992a64296a253a672a372a43272a032a064a953b792a64296a672a372a072a432b071a051))).map Grid.toRows)
private def box30328_8_gram110_run64 : Option (Grid 12) := box30328_8_gram110_run64Rows.map Grid.ofRows
private theorem box30328_8_gram110_run64_eq : (box30328_8_gram110_run32.bind (run row30328Orientation.signs 32 0x764174b0b46074607430431064a940a6a432b071a641a1b071b0ba70a46064a961a940a6429691726172a0726072b052a43264a992a64296a25397a2a672a372a43264a94296a43271b0b2a072a032a064a992a64296a253a672a372a43272a032a064a953b792a64296a672a372a072a432b071a051)) = box30328_8_gram110_run64 := by decide +kernel

private def box30328_8_gram110_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_8_gram110_run64.bind (run row30328Orientation.signs 27 0x764174b0b46074607430431064a940a6a432b071a641a1b071b0ba70a46064a961a940a6429691726172a0726072b052a43264a992a6))).map Grid.toRows)
private def box30328_8_gram110_run96 : Option (Grid 12) := box30328_8_gram110_run96Rows.map Grid.ofRows
private theorem box30328_8_gram110_run96_eq : (box30328_8_gram110_run64.bind (run row30328Orientation.signs 27 0x764174b0b46074607430431064a940a6a432b071a641a1b071b0ba70a46064a961a940a6429691726172a0726072b052a43264a992a6)) = box30328_8_gram110_run96 := by decide +kernel

private theorem box30328_8_gram110_run : box30328_8_gram109_left.bind (run row30328Orientation.signs 123 0x764174b0b46074607430431064a940a6a432b071a641a1b071b0ba70a46064a961a940a6429691726172a0726072b052a43264a992a64296a25397a2a672a372a43264a94296a43271b0b2a072a032a064a992a64296a253a672a372a43272a032a064a953b792a64296a672a372a072a432b071a051a6b0a1b071b072a032a0ba70b370531043b892a64296a372a0726072b052b071a051a6b0a1b071b0b2a072a032a0ba70b370317031b792a6a672a372a0726072b052b271b071a051a6b0a1b071b0b3a072a032a0ba70a37072b571a5a0726072b052b271b071a051a1b071b072a071a5b0a5a072b052a05172b5a1b5b2a5ba75) = box30328_8_gram110_run96 :=
  run_from_eq row30328Orientation.signs 32 91 0x764174b0b46074607430431064a940a6a432b071a641a1b071b0ba70a46064a961a940a6429691726172a0726072b052a43264a992a64296a25397a2a672a372a43264a94296a43271b0b2a072a032a064a992a64296a253a672a372a43272a032a064a953b792a64296a672a372a072a432b071a051a6b0a1b071b072a032a0ba70b370531043b892a64296a372a0726072b052b071a051a6b0a1b071b0b2a072a032a0ba70b370317031b792a6a672a372a0726072b052b271b071a051a6b0a1b071b0b3a072a032a0ba70a37072b571a5a0726072b052b271b071a051a1b071b072a071a5b0a5a072b052a05172b5a1b5b2a5ba75 box30328_8_gram110_run0_eq (run_from_eq row30328Orientation.signs 32 59 0x764174b0b46074607430431064a940a6a432b071a641a1b071b0ba70a46064a961a940a6429691726172a0726072b052a43264a992a64296a25397a2a672a372a43264a94296a43271b0b2a072a032a064a992a64296a253a672a372a43272a032a064a953b792a64296a672a372a072a432b071a051a6b0a1b071b072a032a0ba70b370531043b892a64296a372a0726072b052b071a051a6b0a1b071b0b2a072a032a0ba70b370317031b792a6a672a372a0726072 box30328_8_gram110_run32_eq (run_from_eq row30328Orientation.signs 32 27 0x764174b0b46074607430431064a940a6a432b071a641a1b071b0ba70a46064a961a940a6429691726172a0726072b052a43264a992a64296a25397a2a672a372a43264a94296a43271b0b2a072a032a064a992a64296a253a672a372a43272a032a064a953b792a64296a672a372a072a432b071a051 box30328_8_gram110_run64_eq (box30328_8_gram110_run96_eq)))

def box30328_8_gram110 : Tree 12 := .close 123 0x764174b0b46074607430431064a940a6a432b071a641a1b071b0ba70a46064a961a940a6429691726172a0726072b052a43264a992a64296a25397a2a672a372a43264a94296a43271b0b2a072a032a064a992a64296a253a672a372a43272a032a064a953b792a64296a672a372a072a432b071a051a6b0a1b071b072a032a0ba70b370531043b892a64296a372a0726072b052b071a051a6b0a1b071b0b2a072a032a0ba70b370317031b792a6a672a372a0726072b052b271b071a051a6b0a1b071b0b3a072a032a0ba70a37072b571a5a0726072b052b271b071a051a1b071b072a071a5b0a5a072b052a05172b5a1b5b2a5ba75
private theorem box30328_8_gram110_checked : box30328_8_gram110.checkToFrom row30328Orientation.signs (fun _ => false) box30328_8_gram109_left = true :=
  Tree.checkToFrom_close_eq box30328_8_gram110_run (by decide +kernel)

private def box30328_8_gram111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_8_gram109_right.bind (run row30328Orientation.signs 32 0xb265658386536572637276b065b0b2a072a032a0ba70a270531053b731b7a372a0726072b052b071a051a1b071b0b2a072a032a0ba70b370a270b170b31031b772b571a5b052b271b071a051a1b071b0b3a0a37071a5b0a5a172a072b052b271a05172a0712072b5a1b5a0b5b2a571a5ba75))).map Grid.toRows)
private def box30328_8_gram111_run0 : Option (Grid 12) := box30328_8_gram111_run0Rows.map Grid.ofRows
private theorem box30328_8_gram111_run0_eq : (box30328_8_gram109_right.bind (run row30328Orientation.signs 32 0xb265658386536572637276b065b0b2a072a032a0ba70a270531053b731b7a372a0726072b052b071a051a1b071b0b2a072a032a0ba70b370a270b170b31031b772b571a5b052b271b071a051a1b071b0b3a0a37071a5b0a5a172a072b052b271a05172a0712072b5a1b5a0b5b2a571a5ba75)) = box30328_8_gram111_run0 := by decide +kernel

private def box30328_8_gram111_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_8_gram111_run0.bind (run row30328Orientation.signs 25 0xb265658386536572637276b065b0b2a072a032a0ba70a270531053b731b7a372a0726072b052b071a051a1b071b0b2a072a0))).map Grid.toRows)
private def box30328_8_gram111_run32 : Option (Grid 12) := box30328_8_gram111_run32Rows.map Grid.ofRows
private theorem box30328_8_gram111_run32_eq : (box30328_8_gram111_run0.bind (run row30328Orientation.signs 25 0xb265658386536572637276b065b0b2a072a032a0ba70a270531053b731b7a372a0726072b052b071a051a1b071b0b2a072a0)) = box30328_8_gram111_run32 := by decide +kernel

private theorem box30328_8_gram111_run : box30328_8_gram109_right.bind (run row30328Orientation.signs 57 0xb265658386536572637276b065b0b2a072a032a0ba70a270531053b731b7a372a0726072b052b071a051a1b071b0b2a072a032a0ba70b370a270b170b31031b772b571a5b052b271b071a051a1b071b0b3a0a37071a5b0a5a172a072b052b271a05172a0712072b5a1b5a0b5b2a571a5ba75) = box30328_8_gram111_run32 :=
  run_from_eq row30328Orientation.signs 32 25 0xb265658386536572637276b065b0b2a072a032a0ba70a270531053b731b7a372a0726072b052b071a051a1b071b0b2a072a032a0ba70b370a270b170b31031b772b571a5b052b271b071a051a1b071b0b3a0a37071a5b0a5a172a072b052b271a05172a0712072b5a1b5a0b5b2a571a5ba75 box30328_8_gram111_run0_eq (box30328_8_gram111_run32_eq)

def box30328_8_gram111 : Tree 12 := .close 57 0xb265658386536572637276b065b0b2a072a032a0ba70a270531053b731b7a372a0726072b052b071a051a1b071b0b2a072a032a0ba70b370a270b170b31031b772b571a5b052b271b071a051a1b071b0b3a0a37071a5b0a5a172a072b052b271a05172a0712072b5a1b5a0b5b2a571a5ba75
private theorem box30328_8_gram111_checked : box30328_8_gram111.checkToFrom row30328Orientation.signs (fun _ => false) box30328_8_gram109_right = true :=
  Tree.checkToFrom_close_eq box30328_8_gram111_run (by decide +kernel)

def box30328_8_gram109 : Tree 12 := .split 0 0x0 5 7 (-182993752662158) box30328_8_gram110 box30328_8_gram111
private theorem box30328_8_gram109_checked : box30328_8_gram109.checkToFrom row30328Orientation.signs (fun _ => false) box30328_8_gram108_left = true :=
  Tree.checkToFrom_split_eq box30328_8_gram109_run box30328_8_gram109_left_eq box30328_8_gram109_right_eq box30328_8_gram110_checked box30328_8_gram111_checked

private theorem box30328_8_gram112_run : box30328_8_gram108_right.bind (run row30328Orientation.signs 0 0x0) = box30328_8_gram108_right :=
  run_from_zero row30328Orientation.signs 0 box30328_8_gram108_right

private def box30328_8_gram112_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_8_gram108_right 0 0 5 7 (-182993752662158) false).map Grid.toRows)
private def box30328_8_gram112_left : Option (Grid 12) := box30328_8_gram112_leftRows.map Grid.ofRows
private theorem box30328_8_gram112_left_eq : splitChild? row30328Orientation.signs box30328_8_gram108_right 0 0 5 7 (-182993752662158) false = box30328_8_gram112_left := by decide +kernel

private def box30328_8_gram112_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_8_gram108_right 0 0 5 7 (-182993752662158) true).map Grid.toRows)
private def box30328_8_gram112_right : Option (Grid 12) := box30328_8_gram112_rightRows.map Grid.ofRows
private theorem box30328_8_gram112_right_eq : splitChild? row30328Orientation.signs box30328_8_gram108_right 0 0 5 7 (-182993752662158) true = box30328_8_gram112_right := by decide +kernel

private def box30328_8_gram113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_8_gram112_left.bind (run row30328Orientation.signs 13 0x72b571a5a1b0b2a0a370a0b5b052a051a8b5a1b5b2a5b0a5ba75))).map Grid.toRows)
private def box30328_8_gram113_run0 : Option (Grid 12) := box30328_8_gram113_run0Rows.map Grid.ofRows
private theorem box30328_8_gram113_run0_eq : (box30328_8_gram112_left.bind (run row30328Orientation.signs 13 0x72b571a5a1b0b2a0a370a0b5b052a051a8b5a1b5b2a5b0a5ba75)) = box30328_8_gram113_run0 := by decide +kernel

private theorem box30328_8_gram113_run : box30328_8_gram112_left.bind (run row30328Orientation.signs 13 0x72b571a5a1b0b2a0a370a0b5b052a051a8b5a1b5b2a5b0a5ba75) = box30328_8_gram113_run0 :=
  box30328_8_gram113_run0_eq

private def box30328_8_gram113_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_8_gram113_run0 0 0 0 5 (146842405722272) false).map Grid.toRows)
private def box30328_8_gram113_left : Option (Grid 12) := box30328_8_gram113_leftRows.map Grid.ofRows
private theorem box30328_8_gram113_left_eq : splitChild? row30328Orientation.signs box30328_8_gram113_run0 0 0 0 5 (146842405722272) false = box30328_8_gram113_left := by decide +kernel

private def box30328_8_gram113_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_8_gram113_run0 0 0 0 5 (146842405722272) true).map Grid.toRows)
private def box30328_8_gram113_right : Option (Grid 12) := box30328_8_gram113_rightRows.map Grid.ofRows
private theorem box30328_8_gram113_right_eq : splitChild? row30328Orientation.signs box30328_8_gram113_run0 0 0 0 5 (146842405722272) true = box30328_8_gram113_right := by decide +kernel

private def box30328_8_gram114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_8_gram113_left.bind (run row30328Orientation.signs 16 0x53b7b3a032a031a2a37232a0a37271b072a032a0ba50a0b5b0a5b052a0512150))).map Grid.toRows)
private def box30328_8_gram114_run0 : Option (Grid 12) := box30328_8_gram114_run0Rows.map Grid.ofRows
private theorem box30328_8_gram114_run0_eq : (box30328_8_gram113_left.bind (run row30328Orientation.signs 16 0x53b7b3a032a031a2a37232a0a37271b072a032a0ba50a0b5b0a5b052a0512150)) = box30328_8_gram114_run0 := by decide +kernel

private theorem box30328_8_gram114_run : box30328_8_gram113_left.bind (run row30328Orientation.signs 16 0x53b7b3a032a031a2a37232a0a37271b072a032a0ba50a0b5b0a5b052a0512150) = box30328_8_gram114_run0 :=
  box30328_8_gram114_run0_eq

private def box30328_8_gram114_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_8_gram114_run0 0 0 0 7 (99956054524322) false).map Grid.toRows)
private def box30328_8_gram114_left : Option (Grid 12) := box30328_8_gram114_leftRows.map Grid.ofRows
private theorem box30328_8_gram114_left_eq : splitChild? row30328Orientation.signs box30328_8_gram114_run0 0 0 0 7 (99956054524322) false = box30328_8_gram114_left := by decide +kernel

private def box30328_8_gram114_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_8_gram114_run0 0 0 0 7 (99956054524322) true).map Grid.toRows)
private def box30328_8_gram114_right : Option (Grid 12) := box30328_8_gram114_rightRows.map Grid.ofRows
private theorem box30328_8_gram114_right_eq : splitChild? row30328Orientation.signs box30328_8_gram114_run0 0 0 0 7 (99956054524322) true = box30328_8_gram114_right := by decide +kernel

private def box30328_8_gram115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_8_gram114_left.bind (run row30328Orientation.signs 32 0x80738762805282b686538253637265b072a032a08670823063b853b780738753a253b370531086ba53b7a0b587b3b073a85365b2a672a3726072b27171b072a0ba70b3703170))).map Grid.toRows)
private def box30328_8_gram115_run0 : Option (Grid 12) := box30328_8_gram115_run0Rows.map Grid.ofRows
private theorem box30328_8_gram115_run0_eq : (box30328_8_gram114_left.bind (run row30328Orientation.signs 32 0x80738762805282b686538253637265b072a032a08670823063b853b780738753a253b370531086ba53b7a0b587b3b073a85365b2a672a3726072b27171b072a0ba70b3703170)) = box30328_8_gram115_run0 := by decide +kernel

private def box30328_8_gram115_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_8_gram115_run0.bind (run row30328Orientation.signs 3 0x807387628052))).map Grid.toRows)
private def box30328_8_gram115_run32 : Option (Grid 12) := box30328_8_gram115_run32Rows.map Grid.ofRows
private theorem box30328_8_gram115_run32_eq : (box30328_8_gram115_run0.bind (run row30328Orientation.signs 3 0x807387628052)) = box30328_8_gram115_run32 := by decide +kernel

private theorem box30328_8_gram115_run : box30328_8_gram114_left.bind (run row30328Orientation.signs 35 0x80738762805282b686538253637265b072a032a08670823063b853b780738753a253b370531086ba53b7a0b587b3b073a85365b2a672a3726072b27171b072a0ba70b3703170) = box30328_8_gram115_run32 :=
  run_from_eq row30328Orientation.signs 32 3 0x80738762805282b686538253637265b072a032a08670823063b853b780738753a253b370531086ba53b7a0b587b3b073a85365b2a672a3726072b27171b072a0ba70b3703170 box30328_8_gram115_run0_eq (box30328_8_gram115_run32_eq)

def box30328_8_gram115 : Tree 12 := .close 35 0x80738762805282b686538253637265b072a032a08670823063b853b780738753a253b370531086ba53b7a0b587b3b073a85365b2a672a3726072b27171b072a0ba70b3703170
private theorem box30328_8_gram115_checked : box30328_8_gram115.checkToFrom row30328Orientation.signs (fun _ => false) box30328_8_gram114_left = true :=
  Tree.checkToFrom_close_eq box30328_8_gram115_run (by decide +kernel)

private def box30328_8_gram116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_8_gram114_right.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_8_gram116_run0 : Option (Grid 12) := box30328_8_gram116_run0Rows.map Grid.ofRows
private theorem box30328_8_gram116_run0_eq : (box30328_8_gram114_right.bind (run row30328Orientation.signs 1 0x7150)) = box30328_8_gram116_run0 := by decide +kernel

private theorem box30328_8_gram116_run : box30328_8_gram114_right.bind (run row30328Orientation.signs 1 0x7150) = box30328_8_gram116_run0 :=
  box30328_8_gram116_run0_eq

def box30328_8_gram116 : Tree 12 := .close 1 0x7150
private theorem box30328_8_gram116_checked : box30328_8_gram116.checkToFrom row30328Orientation.signs (fun _ => false) box30328_8_gram114_right = true :=
  Tree.checkToFrom_close_eq box30328_8_gram116_run (by decide +kernel)

def box30328_8_gram114 : Tree 12 := .split 16 0x53b7b3a032a031a2a37232a0a37271b072a032a0ba50a0b5b0a5b052a0512150 0 7 (99956054524322) box30328_8_gram115 box30328_8_gram116
private theorem box30328_8_gram114_checked : box30328_8_gram114.checkToFrom row30328Orientation.signs (fun _ => false) box30328_8_gram113_left = true :=
  Tree.checkToFrom_split_eq box30328_8_gram114_run box30328_8_gram114_left_eq box30328_8_gram114_right_eq box30328_8_gram115_checked box30328_8_gram116_checked

private def box30328_8_gram117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_8_gram113_right.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_8_gram117_run0 : Option (Grid 12) := box30328_8_gram117_run0Rows.map Grid.ofRows
private theorem box30328_8_gram117_run0_eq : (box30328_8_gram113_right.bind (run row30328Orientation.signs 1 0x7150)) = box30328_8_gram117_run0 := by decide +kernel

private theorem box30328_8_gram117_run : box30328_8_gram113_right.bind (run row30328Orientation.signs 1 0x7150) = box30328_8_gram117_run0 :=
  box30328_8_gram117_run0_eq

def box30328_8_gram117 : Tree 12 := .close 1 0x7150
private theorem box30328_8_gram117_checked : box30328_8_gram117.checkToFrom row30328Orientation.signs (fun _ => false) box30328_8_gram113_right = true :=
  Tree.checkToFrom_close_eq box30328_8_gram117_run (by decide +kernel)

def box30328_8_gram113 : Tree 12 := .split 13 0x72b571a5a1b0b2a0a370a0b5b052a051a8b5a1b5b2a5b0a5ba75 0 5 (146842405722272) box30328_8_gram114 box30328_8_gram117
private theorem box30328_8_gram113_checked : box30328_8_gram113.checkToFrom row30328Orientation.signs (fun _ => false) box30328_8_gram112_left = true :=
  Tree.checkToFrom_split_eq box30328_8_gram113_run box30328_8_gram113_left_eq box30328_8_gram113_right_eq box30328_8_gram114_checked box30328_8_gram117_checked

private def box30328_8_gram118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_8_gram112_right.bind (run row30328Orientation.signs 32 0xa05153b7a372b052a1b0b3a0b2a072a032a0317031b7b073a372a07271b0b3a072a032a072b5a0b571a5a372b052a051a1b0b2a072a032a0a37072b5a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b5b2a5ba75))).map Grid.toRows)
private def box30328_8_gram118_run0 : Option (Grid 12) := box30328_8_gram118_run0Rows.map Grid.ofRows
private theorem box30328_8_gram118_run0_eq : (box30328_8_gram112_right.bind (run row30328Orientation.signs 32 0xa05153b7a372b052a1b0b3a0b2a072a032a0317031b7b073a372a07271b0b3a072a032a072b5a0b571a5a372b052a051a1b0b2a072a032a0a37072b5a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b5b2a5ba75)) = box30328_8_gram118_run0 := by decide +kernel

private def box30328_8_gram118_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_8_gram118_run0.bind (run row30328Orientation.signs 11 0xa05153b7a372b052a1b0b3a0b2a072a032a0317031b7))).map Grid.toRows)
private def box30328_8_gram118_run32 : Option (Grid 12) := box30328_8_gram118_run32Rows.map Grid.ofRows
private theorem box30328_8_gram118_run32_eq : (box30328_8_gram118_run0.bind (run row30328Orientation.signs 11 0xa05153b7a372b052a1b0b3a0b2a072a032a0317031b7)) = box30328_8_gram118_run32 := by decide +kernel

private theorem box30328_8_gram118_run : box30328_8_gram112_right.bind (run row30328Orientation.signs 43 0xa05153b7a372b052a1b0b3a0b2a072a032a0317031b7b073a372a07271b0b3a072a032a072b5a0b571a5a372b052a051a1b0b2a072a032a0a37072b5a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b5b2a5ba75) = box30328_8_gram118_run32 :=
  run_from_eq row30328Orientation.signs 32 11 0xa05153b7a372b052a1b0b3a0b2a072a032a0317031b7b073a372a07271b0b3a072a032a072b5a0b571a5a372b052a051a1b0b2a072a032a0a37072b5a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b5b2a5ba75 box30328_8_gram118_run0_eq (box30328_8_gram118_run32_eq)

private def box30328_8_gram118_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_8_gram118_run32 0 0 0 5 (146842405722272) false).map Grid.toRows)
private def box30328_8_gram118_left : Option (Grid 12) := box30328_8_gram118_leftRows.map Grid.ofRows
private theorem box30328_8_gram118_left_eq : splitChild? row30328Orientation.signs box30328_8_gram118_run32 0 0 0 5 (146842405722272) false = box30328_8_gram118_left := by decide +kernel

private def box30328_8_gram118_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_8_gram118_run32 0 0 0 5 (146842405722272) true).map Grid.toRows)
private def box30328_8_gram118_right : Option (Grid 12) := box30328_8_gram118_rightRows.map Grid.ofRows
private theorem box30328_8_gram118_right_eq : splitChild? row30328Orientation.signs box30328_8_gram118_run32 0 0 0 5 (146842405722272) true = box30328_8_gram118_right := by decide +kernel

private def box30328_8_gram119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_8_gram118_left.bind (run row30328Orientation.signs 32 0x876376828672637287628732763232a063b882b6a253825386a032a082a380a3a853a253a672a372a072607272a032a0a8b787b3a253a372b3a032a0823080738753a253a372a07272a032a05310a253a372a07272a0532031203210b052a0512150))).map Grid.toRows)
private def box30328_8_gram119_run0 : Option (Grid 12) := box30328_8_gram119_run0Rows.map Grid.ofRows
private theorem box30328_8_gram119_run0_eq : (box30328_8_gram118_left.bind (run row30328Orientation.signs 32 0x876376828672637287628732763232a063b882b6a253825386a032a082a380a3a853a253a672a372a072607272a032a0a8b787b3a253a372b3a032a0823080738753a253a372a07272a032a05310a253a372a07272a0532031203210b052a0512150)) = box30328_8_gram119_run0 := by decide +kernel

private def box30328_8_gram119_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_8_gram119_run0.bind (run row30328Orientation.signs 17 0x876376828672637287628732763232a063b882b6a253825386a032a082a380a3a853))).map Grid.toRows)
private def box30328_8_gram119_run32 : Option (Grid 12) := box30328_8_gram119_run32Rows.map Grid.ofRows
private theorem box30328_8_gram119_run32_eq : (box30328_8_gram119_run0.bind (run row30328Orientation.signs 17 0x876376828672637287628732763232a063b882b6a253825386a032a082a380a3a853)) = box30328_8_gram119_run32 := by decide +kernel

private theorem box30328_8_gram119_run : box30328_8_gram118_left.bind (run row30328Orientation.signs 49 0x876376828672637287628732763232a063b882b6a253825386a032a082a380a3a853a253a672a372a072607272a032a0a8b787b3a253a372b3a032a0823080738753a253a372a07272a032a05310a253a372a07272a0532031203210b052a0512150) = box30328_8_gram119_run32 :=
  run_from_eq row30328Orientation.signs 32 17 0x876376828672637287628732763232a063b882b6a253825386a032a082a380a3a853a253a672a372a072607272a032a0a8b787b3a253a372b3a032a0823080738753a253a372a07272a032a05310a253a372a07272a0532031203210b052a0512150 box30328_8_gram119_run0_eq (box30328_8_gram119_run32_eq)

def box30328_8_gram119 : Tree 12 := .close 49 0x876376828672637287628732763232a063b882b6a253825386a032a082a380a3a853a253a672a372a072607272a032a0a8b787b3a253a372b3a032a0823080738753a253a372a07272a032a05310a253a372a07272a0532031203210b052a0512150
private theorem box30328_8_gram119_checked : box30328_8_gram119.checkToFrom row30328Orientation.signs (fun _ => false) box30328_8_gram118_left = true :=
  Tree.checkToFrom_close_eq box30328_8_gram119_run (by decide +kernel)

private def box30328_8_gram120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_8_gram118_right.bind (run row30328Orientation.signs 32 0x60b880b6b0a56085658386738073637260728762b052873265326571a05165b0b2a072a032a063b882b6a0b5a2538253a3726372a1726172b052a051a1b071b086a0b2a072a032a053b7a0b5b0a582a3a853a253a672a3726072b052a051a1b0b2a072a032a0b3708230a8b753b7a0b5b0a580738753a372b052b271a051a1b071b072a032a0b37021505310))).map Grid.toRows)
private def box30328_8_gram120_run0 : Option (Grid 12) := box30328_8_gram120_run0Rows.map Grid.ofRows
private theorem box30328_8_gram120_run0_eq : (box30328_8_gram118_right.bind (run row30328Orientation.signs 32 0x60b880b6b0a56085658386738073637260728762b052873265326571a05165b0b2a072a032a063b882b6a0b5a2538253a3726372a1726172b052a051a1b071b086a0b2a072a032a053b7a0b5b0a582a3a853a253a672a3726072b052a051a1b0b2a072a032a0b3708230a8b753b7a0b5b0a580738753a372b052b271a051a1b071b072a032a0b37021505310)) = box30328_8_gram120_run0 := by decide +kernel

private def box30328_8_gram120_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_8_gram120_run0.bind (run row30328Orientation.signs 32 0x60b880b6b0a56085658386738073637260728762b052873265326571a05165b0b2a072a032a063b882b6a0b5a2538253a3726372a1726172b052a051a1b071b086a0b2a072a032a053b7a0b5))).map Grid.toRows)
private def box30328_8_gram120_run32 : Option (Grid 12) := box30328_8_gram120_run32Rows.map Grid.ofRows
private theorem box30328_8_gram120_run32_eq : (box30328_8_gram120_run0.bind (run row30328Orientation.signs 32 0x60b880b6b0a56085658386738073637260728762b052873265326571a05165b0b2a072a032a063b882b6a0b5a2538253a3726372a1726172b052a051a1b071b086a0b2a072a032a053b7a0b5)) = box30328_8_gram120_run32 := by decide +kernel

private def box30328_8_gram120_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_8_gram120_run32.bind (run row30328Orientation.signs 6 0x60b880b6b0a5608565838673))).map Grid.toRows)
private def box30328_8_gram120_run64 : Option (Grid 12) := box30328_8_gram120_run64Rows.map Grid.ofRows
private theorem box30328_8_gram120_run64_eq : (box30328_8_gram120_run32.bind (run row30328Orientation.signs 6 0x60b880b6b0a5608565838673)) = box30328_8_gram120_run64 := by decide +kernel

private theorem box30328_8_gram120_run : box30328_8_gram118_right.bind (run row30328Orientation.signs 70 0x60b880b6b0a56085658386738073637260728762b052873265326571a05165b0b2a072a032a063b882b6a0b5a2538253a3726372a1726172b052a051a1b071b086a0b2a072a032a053b7a0b5b0a582a3a853a253a672a3726072b052a051a1b0b2a072a032a0b3708230a8b753b7a0b5b0a580738753a372b052b271a051a1b071b072a032a0b37021505310) = box30328_8_gram120_run64 :=
  run_from_eq row30328Orientation.signs 32 38 0x60b880b6b0a56085658386738073637260728762b052873265326571a05165b0b2a072a032a063b882b6a0b5a2538253a3726372a1726172b052a051a1b071b086a0b2a072a032a053b7a0b5b0a582a3a853a253a672a3726072b052a051a1b0b2a072a032a0b3708230a8b753b7a0b5b0a580738753a372b052b271a051a1b071b072a032a0b37021505310 box30328_8_gram120_run0_eq (run_from_eq row30328Orientation.signs 32 6 0x60b880b6b0a56085658386738073637260728762b052873265326571a05165b0b2a072a032a063b882b6a0b5a2538253a3726372a1726172b052a051a1b071b086a0b2a072a032a053b7a0b5 box30328_8_gram120_run32_eq (box30328_8_gram120_run64_eq))

def box30328_8_gram120 : Tree 12 := .close 70 0x60b880b6b0a56085658386738073637260728762b052873265326571a05165b0b2a072a032a063b882b6a0b5a2538253a3726372a1726172b052a051a1b071b086a0b2a072a032a053b7a0b5b0a582a3a853a253a672a3726072b052a051a1b0b2a072a032a0b3708230a8b753b7a0b5b0a580738753a372b052b271a051a1b071b072a032a0b37021505310
private theorem box30328_8_gram120_checked : box30328_8_gram120.checkToFrom row30328Orientation.signs (fun _ => false) box30328_8_gram118_right = true :=
  Tree.checkToFrom_close_eq box30328_8_gram120_run (by decide +kernel)

def box30328_8_gram118 : Tree 12 := .split 43 0xa05153b7a372b052a1b0b3a0b2a072a032a0317031b7b073a372a07271b0b3a072a032a072b5a0b571a5a372b052a051a1b0b2a072a032a0a37072b5a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b5b2a5ba75 0 5 (146842405722272) box30328_8_gram119 box30328_8_gram120
private theorem box30328_8_gram118_checked : box30328_8_gram118.checkToFrom row30328Orientation.signs (fun _ => false) box30328_8_gram112_right = true :=
  Tree.checkToFrom_split_eq box30328_8_gram118_run box30328_8_gram118_left_eq box30328_8_gram118_right_eq box30328_8_gram119_checked box30328_8_gram120_checked

def box30328_8_gram112 : Tree 12 := .split 0 0x0 5 7 (-182993752662158) box30328_8_gram113 box30328_8_gram118
private theorem box30328_8_gram112_checked : box30328_8_gram112.checkToFrom row30328Orientation.signs (fun _ => false) box30328_8_gram108_right = true :=
  Tree.checkToFrom_split_eq box30328_8_gram112_run box30328_8_gram112_left_eq box30328_8_gram112_right_eq box30328_8_gram113_checked box30328_8_gram118_checked

def box30328_8_gram108 : Tree 12 := .split 6 0x42106152b052a05140512150 0 7 (88234466724835) box30328_8_gram109 box30328_8_gram112
theorem box30328_8_gram108_checked : box30328_8_gram108.checkToFrom row30328Orientation.signs (fun _ => false) box30328_8_gram94_right = true :=
  Tree.checkToFrom_split_eq box30328_8_gram108_run box30328_8_gram108_left_eq box30328_8_gram108_right_eq box30328_8_gram109_checked box30328_8_gram112_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
