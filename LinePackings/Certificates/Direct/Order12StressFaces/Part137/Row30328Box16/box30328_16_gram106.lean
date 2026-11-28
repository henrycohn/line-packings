module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box16.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box16.Bounds

/-! # Gram checks for row 30328 on coherence interval 16

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box30328_16_gram106_run : box30328_16_gram105_left.bind (run row30328Orientation.signs 0 0x0) = box30328_16_gram105_left :=
  run_from_zero row30328Orientation.signs 0 box30328_16_gram105_left

private def box30328_16_gram106_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_16_gram105_left 0 0 5 7 (-163718317599947) false).map Grid.toRows)
private def box30328_16_gram106_left : Option (Grid 12) := box30328_16_gram106_leftRows.map Grid.ofRows
private theorem box30328_16_gram106_left_eq : splitChild? row30328Orientation.signs box30328_16_gram105_left 0 0 5 7 (-163718317599947) false = box30328_16_gram106_left := by decide +kernel

private def box30328_16_gram106_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_16_gram105_left 0 0 5 7 (-163718317599947) true).map Grid.toRows)
private def box30328_16_gram106_right : Option (Grid 12) := box30328_16_gram106_rightRows.map Grid.ofRows
private theorem box30328_16_gram106_right_eq : splitChild? row30328Orientation.signs box30328_16_gram105_left 0 0 5 7 (-163718317599947) true = box30328_16_gram106_right := by decide +kernel

private def box30328_16_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram106_left.bind (run row30328Orientation.signs 8 0xa07272a0a072a05172b5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_16_gram107_run0 : Option (Grid 12) := box30328_16_gram107_run0Rows.map Grid.ofRows
private theorem box30328_16_gram107_run0_eq : (box30328_16_gram106_left.bind (run row30328Orientation.signs 8 0xa07272a0a072a05172b5a1b5b2a5ba75)) = box30328_16_gram107_run0 := by decide +kernel

private theorem box30328_16_gram107_run : box30328_16_gram106_left.bind (run row30328Orientation.signs 8 0xa07272a0a072a05172b5a1b5b2a5ba75) = box30328_16_gram107_run0 :=
  box30328_16_gram107_run0_eq

private def box30328_16_gram107_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_16_gram107_run0 0 0 0 5 (137666693116435) false).map Grid.toRows)
private def box30328_16_gram107_left : Option (Grid 12) := box30328_16_gram107_leftRows.map Grid.ofRows
private theorem box30328_16_gram107_left_eq : splitChild? row30328Orientation.signs box30328_16_gram107_run0 0 0 0 5 (137666693116435) false = box30328_16_gram107_left := by decide +kernel

private def box30328_16_gram107_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_16_gram107_run0 0 0 0 5 (137666693116435) true).map Grid.toRows)
private def box30328_16_gram107_right : Option (Grid 12) := box30328_16_gram107_rightRows.map Grid.ofRows
private theorem box30328_16_gram107_right_eq : splitChild? row30328Orientation.signs box30328_16_gram107_run0 0 0 0 5 (137666693116435) true = box30328_16_gram107_right := by decide +kernel

private def box30328_16_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram107_left.bind (run row30328Orientation.signs 32 0x7196917691849864865397a265726372617272a032a0a2702170531064a953b781b731b7927672b571a5876597a2b3a26572a372a451a6b076b065b0a1b071b075a072a032a0ba70a370a270b17092a672b571a570a5a0726072b071a05171b075a072a0a67072b571a5b0a5a672a172a0726072b052b271a05172a0ba70a120712072b5b2a571a5b0a5a072a05172a0ba70a120b0a5b052a0512150))).map Grid.toRows)
private def box30328_16_gram108_run0 : Option (Grid 12) := box30328_16_gram108_run0Rows.map Grid.ofRows
private theorem box30328_16_gram108_run0_eq : (box30328_16_gram107_left.bind (run row30328Orientation.signs 32 0x7196917691849864865397a265726372617272a032a0a2702170531064a953b781b731b7927672b571a5876597a2b3a26572a372a451a6b076b065b0a1b071b075a072a032a0ba70a370a270b17092a672b571a570a5a0726072b071a05171b075a072a0a67072b571a5b0a5a672a172a0726072b052b271a05172a0ba70a120712072b5b2a571a5b0a5a072a05172a0ba70a120b0a5b052a0512150)) = box30328_16_gram108_run0 := by decide +kernel

private def box30328_16_gram108_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram108_run0.bind (run row30328Orientation.signs 32 0x7196917691849864865397a265726372617272a032a0a2702170531064a953b781b731b7927672b571a5876597a2b3a26572a372a451a6b076b065b0a1b071b075a072a032a0ba70a370a270b17092a672b571a570a5a0726072b071))).map Grid.toRows)
private def box30328_16_gram108_run32 : Option (Grid 12) := box30328_16_gram108_run32Rows.map Grid.ofRows
private theorem box30328_16_gram108_run32_eq : (box30328_16_gram108_run0.bind (run row30328Orientation.signs 32 0x7196917691849864865397a265726372617272a032a0a2702170531064a953b781b731b7927672b571a5876597a2b3a26572a372a451a6b076b065b0a1b071b075a072a032a0ba70a370a270b17092a672b571a570a5a0726072b071)) = box30328_16_gram108_run32 := by decide +kernel

private def box30328_16_gram108_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram108_run32.bind (run row30328Orientation.signs 14 0x7196917691849864865397a265726372617272a032a0a27021705310))).map Grid.toRows)
private def box30328_16_gram108_run64 : Option (Grid 12) := box30328_16_gram108_run64Rows.map Grid.ofRows
private theorem box30328_16_gram108_run64_eq : (box30328_16_gram108_run32.bind (run row30328Orientation.signs 14 0x7196917691849864865397a265726372617272a032a0a27021705310)) = box30328_16_gram108_run64 := by decide +kernel

private theorem box30328_16_gram108_run : box30328_16_gram107_left.bind (run row30328Orientation.signs 78 0x7196917691849864865397a265726372617272a032a0a2702170531064a953b781b731b7927672b571a5876597a2b3a26572a372a451a6b076b065b0a1b071b075a072a032a0ba70a370a270b17092a672b571a570a5a0726072b071a05171b075a072a0a67072b571a5b0a5a672a172a0726072b052b271a05172a0ba70a120712072b5b2a571a5b0a5a072a05172a0ba70a120b0a5b052a0512150) = box30328_16_gram108_run64 :=
  run_from_eq row30328Orientation.signs 32 46 0x7196917691849864865397a265726372617272a032a0a2702170531064a953b781b731b7927672b571a5876597a2b3a26572a372a451a6b076b065b0a1b071b075a072a032a0ba70a370a270b17092a672b571a570a5a0726072b071a05171b075a072a0a67072b571a5b0a5a672a172a0726072b052b271a05172a0ba70a120712072b5b2a571a5b0a5a072a05172a0ba70a120b0a5b052a0512150 box30328_16_gram108_run0_eq (run_from_eq row30328Orientation.signs 32 14 0x7196917691849864865397a265726372617272a032a0a2702170531064a953b781b731b7927672b571a5876597a2b3a26572a372a451a6b076b065b0a1b071b075a072a032a0ba70a370a270b17092a672b571a570a5a0726072b071 box30328_16_gram108_run32_eq (box30328_16_gram108_run64_eq))

def box30328_16_gram108 : Tree 12 := .close 78 0x7196917691849864865397a265726372617272a032a0a2702170531064a953b781b731b7927672b571a5876597a2b3a26572a372a451a6b076b065b0a1b071b075a072a032a0ba70a370a270b17092a672b571a570a5a0726072b071a05171b075a072a0a67072b571a5b0a5a672a172a0726072b052b271a05172a0ba70a120712072b5b2a571a5b0a5a072a05172a0ba70a120b0a5b052a0512150
private theorem box30328_16_gram108_checked : box30328_16_gram108.checkToFrom row30328Orientation.signs (fun _ => false) box30328_16_gram107_left = true :=
  Tree.checkToFrom_close_eq box30328_16_gram108_run (by decide +kernel)

private def box30328_16_gram109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram107_right.bind (run row30328Orientation.signs 32 0x72b5a1b5b2a5ba7071a5a072b052a05172a0a1b5b2a5ba70b052a051a1b5b2a5b0a5ba70b052a051a1b5b2a5ba70b052a051a1b5b2a5ba70b052a051a1b5b2a5ba704210b052a05140512150))).map Grid.toRows)
private def box30328_16_gram109_run0 : Option (Grid 12) := box30328_16_gram109_run0Rows.map Grid.ofRows
private theorem box30328_16_gram109_run0_eq : (box30328_16_gram107_right.bind (run row30328Orientation.signs 32 0x72b5a1b5b2a5ba7071a5a072b052a05172a0a1b5b2a5ba70b052a051a1b5b2a5b0a5ba70b052a051a1b5b2a5ba70b052a051a1b5b2a5ba70b052a051a1b5b2a5ba704210b052a05140512150)) = box30328_16_gram109_run0 := by decide +kernel

private def box30328_16_gram109_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram109_run0.bind (run row30328Orientation.signs 6 0x72b5a1b5b2a5ba7071a5a072))).map Grid.toRows)
private def box30328_16_gram109_run32 : Option (Grid 12) := box30328_16_gram109_run32Rows.map Grid.ofRows
private theorem box30328_16_gram109_run32_eq : (box30328_16_gram109_run0.bind (run row30328Orientation.signs 6 0x72b5a1b5b2a5ba7071a5a072)) = box30328_16_gram109_run32 := by decide +kernel

private theorem box30328_16_gram109_run : box30328_16_gram107_right.bind (run row30328Orientation.signs 38 0x72b5a1b5b2a5ba7071a5a072b052a05172a0a1b5b2a5ba70b052a051a1b5b2a5b0a5ba70b052a051a1b5b2a5ba70b052a051a1b5b2a5ba70b052a051a1b5b2a5ba704210b052a05140512150) = box30328_16_gram109_run32 :=
  run_from_eq row30328Orientation.signs 32 6 0x72b5a1b5b2a5ba7071a5a072b052a05172a0a1b5b2a5ba70b052a051a1b5b2a5b0a5ba70b052a051a1b5b2a5ba70b052a051a1b5b2a5ba70b052a051a1b5b2a5ba704210b052a05140512150 box30328_16_gram109_run0_eq (box30328_16_gram109_run32_eq)

private def box30328_16_gram109_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_16_gram109_run32 0 0 0 7 (45318166141760) false).map Grid.toRows)
private def box30328_16_gram109_left : Option (Grid 12) := box30328_16_gram109_leftRows.map Grid.ofRows
private theorem box30328_16_gram109_left_eq : splitChild? row30328Orientation.signs box30328_16_gram109_run32 0 0 0 7 (45318166141760) false = box30328_16_gram109_left := by decide +kernel

private def box30328_16_gram109_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_16_gram109_run32 0 0 0 7 (45318166141760) true).map Grid.toRows)
private def box30328_16_gram109_right : Option (Grid 12) := box30328_16_gram109_rightRows.map Grid.ofRows
private theorem box30328_16_gram109_right_eq : splitChild? row30328Orientation.signs box30328_16_gram109_run32 0 0 0 7 (45318166141760) true = box30328_16_gram109_right := by decide +kernel

private def box30328_16_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram109_left.bind (run row30328Orientation.signs 23 0xba70ba10b0a2a072a0b1b271b07172a0ba70a270b17072b571a5b0a5a172a072b052b271a051a1b072a0ba707120))).map Grid.toRows)
private def box30328_16_gram110_run0 : Option (Grid 12) := box30328_16_gram110_run0Rows.map Grid.ofRows
private theorem box30328_16_gram110_run0_eq : (box30328_16_gram109_left.bind (run row30328Orientation.signs 23 0xba70ba10b0a2a072a0b1b271b07172a0ba70a270b17072b571a5b0a5a172a072b052b271a051a1b072a0ba707120)) = box30328_16_gram110_run0 := by decide +kernel

private theorem box30328_16_gram110_run : box30328_16_gram109_left.bind (run row30328Orientation.signs 23 0xba70ba10b0a2a072a0b1b271b07172a0ba70a270b17072b571a5b0a5a172a072b052b271a051a1b072a0ba707120) = box30328_16_gram110_run0 :=
  box30328_16_gram110_run0_eq

def box30328_16_gram110 : Tree 12 := .close 23 0xba70ba10b0a2a072a0b1b271b07172a0ba70a270b17072b571a5b0a5a172a072b052b271a051a1b072a0ba707120
private theorem box30328_16_gram110_checked : box30328_16_gram110.checkToFrom row30328Orientation.signs (fun _ => false) box30328_16_gram109_left = true :=
  Tree.checkToFrom_close_eq box30328_16_gram110_run (by decide +kernel)

private def box30328_16_gram111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram109_right.bind (run row30328Orientation.signs 32 0x421042a940a992762176907697a2a0726072a432907176b097a072a032a0a27061a943b8429692769176907672b571a597a2a672a3726172a0726072b052b07172a032a0b370a27075ba64a961a9927672b571a597a2a3729172a451a051a6b076b0a1b097a0b2a072a032a0ba70a270b170ba50b31075ba31b792a690a2a672a372a0726072b052b071a051a6b0a1b071b0b3a0b2a072a032a0ba70a370a270b170ba5092a6a672a0726072b052b271b071a051a1b071b072a0ba70a670b17072b571a5b0a5a172a0726072b052b271a051a1b071b072a0ba70712072b571a5b0a5a072b052b271a051a1b072a0ba70712072b571a5b0a5a072b052b271a051a1b072a0ba70712072b5b2a571a5b0a5a072b052b271a051a1b072a0ba7071a5b0a5a072b052a05172a07120))).map Grid.toRows)
private def box30328_16_gram111_run0 : Option (Grid 12) := box30328_16_gram111_run0Rows.map Grid.ofRows
private theorem box30328_16_gram111_run0_eq : (box30328_16_gram109_right.bind (run row30328Orientation.signs 32 0x421042a940a992762176907697a2a0726072a432907176b097a072a032a0a27061a943b8429692769176907672b571a597a2a672a3726172a0726072b052b07172a032a0b370a27075ba64a961a9927672b571a597a2a3729172a451a051a6b076b0a1b097a0b2a072a032a0ba70a270b170ba50b31075ba31b792a690a2a672a372a0726072b052b071a051a6b0a1b071b0b3a0b2a072a032a0ba70a370a270b170ba5092a6a672a0726072b052b271b071a051a1b071b072a0ba70a670b17072b571a5b0a5a172a0726072b052b271a051a1b071b072a0ba70712072b571a5b0a5a072b052b271a051a1b072a0ba70712072b571a5b0a5a072b052b271a051a1b072a0ba70712072b5b2a571a5b0a5a072b052b271a051a1b072a0ba7071a5b0a5a072b052a05172a07120)) = box30328_16_gram111_run0 := by decide +kernel

private def box30328_16_gram111_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram111_run0.bind (run row30328Orientation.signs 32 0x421042a940a992762176907697a2a0726072a432907176b097a072a032a0a27061a943b8429692769176907672b571a597a2a672a3726172a0726072b052b07172a032a0b370a27075ba64a961a9927672b571a597a2a3729172a451a051a6b076b0a1b097a0b2a072a032a0ba70a270b170ba50b31075ba31b792a690a2a672a372a0726072b052b071a051a6b0a1b071b0b3a0b2a072a032a0ba70a370a270b170ba5092a6a672a0726072b052b271b071a051a1b071b072a0ba70a670b17072b571a5b0a5a172a0726072b052b271a051a1b071b072a0ba70712072b571a5b0a5a072b052b271a051a1b0))).map Grid.toRows)
private def box30328_16_gram111_run32 : Option (Grid 12) := box30328_16_gram111_run32Rows.map Grid.ofRows
private theorem box30328_16_gram111_run32_eq : (box30328_16_gram111_run0.bind (run row30328Orientation.signs 32 0x421042a940a992762176907697a2a0726072a432907176b097a072a032a0a27061a943b8429692769176907672b571a597a2a672a3726172a0726072b052b07172a032a0b370a27075ba64a961a9927672b571a597a2a3729172a451a051a6b076b0a1b097a0b2a072a032a0ba70a270b170ba50b31075ba31b792a690a2a672a372a0726072b052b071a051a6b0a1b071b0b3a0b2a072a032a0ba70a370a270b170ba5092a6a672a0726072b052b271b071a051a1b071b072a0ba70a670b17072b571a5b0a5a172a0726072b052b271a051a1b071b072a0ba70712072b571a5b0a5a072b052b271a051a1b0)) = box30328_16_gram111_run32 := by decide +kernel

private def box30328_16_gram111_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram111_run32.bind (run row30328Orientation.signs 32 0x421042a940a992762176907697a2a0726072a432907176b097a072a032a0a27061a943b8429692769176907672b571a597a2a672a3726172a0726072b052b07172a032a0b370a27075ba64a961a9927672b571a597a2a3729172a451a051a6b076b0a1b097a0b2a072a032a0ba70a270b170ba50b31075ba31b792a690a2a672a372a0726072b052b071a051a6b0a1b071b0b3a0b2a072a032a0ba70a370a270b170ba5092a6a672a0726072))).map Grid.toRows)
private def box30328_16_gram111_run64 : Option (Grid 12) := box30328_16_gram111_run64Rows.map Grid.ofRows
private theorem box30328_16_gram111_run64_eq : (box30328_16_gram111_run32.bind (run row30328Orientation.signs 32 0x421042a940a992762176907697a2a0726072a432907176b097a072a032a0a27061a943b8429692769176907672b571a597a2a672a3726172a0726072b052b07172a032a0b370a27075ba64a961a9927672b571a597a2a3729172a451a051a6b076b0a1b097a0b2a072a032a0ba70a270b170ba50b31075ba31b792a690a2a672a372a0726072b052b071a051a6b0a1b071b0b3a0b2a072a032a0ba70a370a270b170ba5092a6a672a0726072)) = box30328_16_gram111_run64 := by decide +kernel

private def box30328_16_gram111_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram111_run64.bind (run row30328Orientation.signs 32 0x421042a940a992762176907697a2a0726072a432907176b097a072a032a0a27061a943b8429692769176907672b571a597a2a672a3726172a0726072b052b07172a032a0b370a27075ba64a961a9927672b571a597a2a3729172a451a051a6b076b0a1b097a0b2a072a032a0))).map Grid.toRows)
private def box30328_16_gram111_run96 : Option (Grid 12) := box30328_16_gram111_run96Rows.map Grid.ofRows
private theorem box30328_16_gram111_run96_eq : (box30328_16_gram111_run64.bind (run row30328Orientation.signs 32 0x421042a940a992762176907697a2a0726072a432907176b097a072a032a0a27061a943b8429692769176907672b571a597a2a672a3726172a0726072b052b07172a032a0b370a27075ba64a961a9927672b571a597a2a3729172a451a051a6b076b0a1b097a0b2a072a032a0)) = box30328_16_gram111_run96 := by decide +kernel

private def box30328_16_gram111_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram111_run96.bind (run row30328Orientation.signs 22 0x421042a940a992762176907697a2a0726072a432907176b097a072a032a0a27061a943b84296927691769076))).map Grid.toRows)
private def box30328_16_gram111_run128 : Option (Grid 12) := box30328_16_gram111_run128Rows.map Grid.ofRows
private theorem box30328_16_gram111_run128_eq : (box30328_16_gram111_run96.bind (run row30328Orientation.signs 22 0x421042a940a992762176907697a2a0726072a432907176b097a072a032a0a27061a943b84296927691769076)) = box30328_16_gram111_run128 := by decide +kernel

private theorem box30328_16_gram111_run : box30328_16_gram109_right.bind (run row30328Orientation.signs 150 0x421042a940a992762176907697a2a0726072a432907176b097a072a032a0a27061a943b8429692769176907672b571a597a2a672a3726172a0726072b052b07172a032a0b370a27075ba64a961a9927672b571a597a2a3729172a451a051a6b076b0a1b097a0b2a072a032a0ba70a270b170ba50b31075ba31b792a690a2a672a372a0726072b052b071a051a6b0a1b071b0b3a0b2a072a032a0ba70a370a270b170ba5092a6a672a0726072b052b271b071a051a1b071b072a0ba70a670b17072b571a5b0a5a172a0726072b052b271a051a1b071b072a0ba70712072b571a5b0a5a072b052b271a051a1b072a0ba70712072b571a5b0a5a072b052b271a051a1b072a0ba70712072b5b2a571a5b0a5a072b052b271a051a1b072a0ba7071a5b0a5a072b052a05172a07120) = box30328_16_gram111_run128 :=
  run_from_eq row30328Orientation.signs 32 118 0x421042a940a992762176907697a2a0726072a432907176b097a072a032a0a27061a943b8429692769176907672b571a597a2a672a3726172a0726072b052b07172a032a0b370a27075ba64a961a9927672b571a597a2a3729172a451a051a6b076b0a1b097a0b2a072a032a0ba70a270b170ba50b31075ba31b792a690a2a672a372a0726072b052b071a051a6b0a1b071b0b3a0b2a072a032a0ba70a370a270b170ba5092a6a672a0726072b052b271b071a051a1b071b072a0ba70a670b17072b571a5b0a5a172a0726072b052b271a051a1b071b072a0ba70712072b571a5b0a5a072b052b271a051a1b072a0ba70712072b571a5b0a5a072b052b271a051a1b072a0ba70712072b5b2a571a5b0a5a072b052b271a051a1b072a0ba7071a5b0a5a072b052a05172a07120 box30328_16_gram111_run0_eq (run_from_eq row30328Orientation.signs 32 86 0x421042a940a992762176907697a2a0726072a432907176b097a072a032a0a27061a943b8429692769176907672b571a597a2a672a3726172a0726072b052b07172a032a0b370a27075ba64a961a9927672b571a597a2a3729172a451a051a6b076b0a1b097a0b2a072a032a0ba70a270b170ba50b31075ba31b792a690a2a672a372a0726072b052b071a051a6b0a1b071b0b3a0b2a072a032a0ba70a370a270b170ba5092a6a672a0726072b052b271b071a051a1b071b072a0ba70a670b17072b571a5b0a5a172a0726072b052b271a051a1b071b072a0ba70712072b571a5b0a5a072b052b271a051a1b0 box30328_16_gram111_run32_eq (run_from_eq row30328Orientation.signs 32 54 0x421042a940a992762176907697a2a0726072a432907176b097a072a032a0a27061a943b8429692769176907672b571a597a2a672a3726172a0726072b052b07172a032a0b370a27075ba64a961a9927672b571a597a2a3729172a451a051a6b076b0a1b097a0b2a072a032a0ba70a270b170ba50b31075ba31b792a690a2a672a372a0726072b052b071a051a6b0a1b071b0b3a0b2a072a032a0ba70a370a270b170ba5092a6a672a0726072 box30328_16_gram111_run64_eq (run_from_eq row30328Orientation.signs 32 22 0x421042a940a992762176907697a2a0726072a432907176b097a072a032a0a27061a943b8429692769176907672b571a597a2a672a3726172a0726072b052b07172a032a0b370a27075ba64a961a9927672b571a597a2a3729172a451a051a6b076b0a1b097a0b2a072a032a0 box30328_16_gram111_run96_eq (box30328_16_gram111_run128_eq))))

def box30328_16_gram111 : Tree 12 := .close 150 0x421042a940a992762176907697a2a0726072a432907176b097a072a032a0a27061a943b8429692769176907672b571a597a2a672a3726172a0726072b052b07172a032a0b370a27075ba64a961a9927672b571a597a2a3729172a451a051a6b076b0a1b097a0b2a072a032a0ba70a270b170ba50b31075ba31b792a690a2a672a372a0726072b052b071a051a6b0a1b071b0b3a0b2a072a032a0ba70a370a270b170ba5092a6a672a0726072b052b271b071a051a1b071b072a0ba70a670b17072b571a5b0a5a172a0726072b052b271a051a1b071b072a0ba70712072b571a5b0a5a072b052b271a051a1b072a0ba70712072b571a5b0a5a072b052b271a051a1b072a0ba70712072b5b2a571a5b0a5a072b052b271a051a1b072a0ba7071a5b0a5a072b052a05172a07120
private theorem box30328_16_gram111_checked : box30328_16_gram111.checkToFrom row30328Orientation.signs (fun _ => false) box30328_16_gram109_right = true :=
  Tree.checkToFrom_close_eq box30328_16_gram111_run (by decide +kernel)

def box30328_16_gram109 : Tree 12 := .split 38 0x72b5a1b5b2a5ba7071a5a072b052a05172a0a1b5b2a5ba70b052a051a1b5b2a5b0a5ba70b052a051a1b5b2a5ba70b052a051a1b5b2a5ba70b052a051a1b5b2a5ba704210b052a05140512150 0 7 (45318166141760) box30328_16_gram110 box30328_16_gram111
private theorem box30328_16_gram109_checked : box30328_16_gram109.checkToFrom row30328Orientation.signs (fun _ => false) box30328_16_gram107_right = true :=
  Tree.checkToFrom_split_eq box30328_16_gram109_run box30328_16_gram109_left_eq box30328_16_gram109_right_eq box30328_16_gram110_checked box30328_16_gram111_checked

def box30328_16_gram107 : Tree 12 := .split 8 0xa07272a0a072a05172b5a1b5b2a5ba75 0 5 (137666693116435) box30328_16_gram108 box30328_16_gram109
private theorem box30328_16_gram107_checked : box30328_16_gram107.checkToFrom row30328Orientation.signs (fun _ => false) box30328_16_gram106_left = true :=
  Tree.checkToFrom_split_eq box30328_16_gram107_run box30328_16_gram107_left_eq box30328_16_gram107_right_eq box30328_16_gram108_checked box30328_16_gram109_checked

private def box30328_16_gram112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram106_right.bind (run row30328Orientation.signs 2 0xa1b5ba75))).map Grid.toRows)
private def box30328_16_gram112_run0 : Option (Grid 12) := box30328_16_gram112_run0Rows.map Grid.ofRows
private theorem box30328_16_gram112_run0_eq : (box30328_16_gram106_right.bind (run row30328Orientation.signs 2 0xa1b5ba75)) = box30328_16_gram112_run0 := by decide +kernel

private theorem box30328_16_gram112_run : box30328_16_gram106_right.bind (run row30328Orientation.signs 2 0xa1b5ba75) = box30328_16_gram112_run0 :=
  box30328_16_gram112_run0_eq

private def box30328_16_gram112_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_16_gram112_run0 0 0 0 5 (137666693116435) false).map Grid.toRows)
private def box30328_16_gram112_left : Option (Grid 12) := box30328_16_gram112_leftRows.map Grid.ofRows
private theorem box30328_16_gram112_left_eq : splitChild? row30328Orientation.signs box30328_16_gram112_run0 0 0 0 5 (137666693116435) false = box30328_16_gram112_left := by decide +kernel

private def box30328_16_gram112_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_16_gram112_run0 0 0 0 5 (137666693116435) true).map Grid.toRows)
private def box30328_16_gram112_right : Option (Grid 12) := box30328_16_gram112_rightRows.map Grid.ofRows
private theorem box30328_16_gram112_right_eq : splitChild? row30328Orientation.signs box30328_16_gram112_run0 0 0 0 5 (137666693116435) true = box30328_16_gram112_right := by decide +kernel

private def box30328_16_gram113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram112_left.bind (run row30328Orientation.signs 13 0x70a5a051a120a0b7a07272a072b5b052b210b0a7b052a0512150))).map Grid.toRows)
private def box30328_16_gram113_run0 : Option (Grid 12) := box30328_16_gram113_run0Rows.map Grid.ofRows
private theorem box30328_16_gram113_run0_eq : (box30328_16_gram112_left.bind (run row30328Orientation.signs 13 0x70a5a051a120a0b7a07272a072b5b052b210b0a7b052a0512150)) = box30328_16_gram113_run0 := by decide +kernel

private theorem box30328_16_gram113_run : box30328_16_gram112_left.bind (run row30328Orientation.signs 13 0x70a5a051a120a0b7a07272a072b5b052b210b0a7b052a0512150) = box30328_16_gram113_run0 :=
  box30328_16_gram113_run0_eq

def box30328_16_gram113 : Tree 12 := .close 13 0x70a5a051a120a0b7a07272a072b5b052b210b0a7b052a0512150
private theorem box30328_16_gram113_checked : box30328_16_gram113.checkToFrom row30328Orientation.signs (fun _ => false) box30328_16_gram112_left = true :=
  Tree.checkToFrom_close_eq box30328_16_gram113_run (by decide +kernel)

private def box30328_16_gram114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram112_right.bind (run row30328Orientation.signs 6 0x72b5a0b5b052b251a0512150))).map Grid.toRows)
private def box30328_16_gram114_run0 : Option (Grid 12) := box30328_16_gram114_run0Rows.map Grid.ofRows
private theorem box30328_16_gram114_run0_eq : (box30328_16_gram112_right.bind (run row30328Orientation.signs 6 0x72b5a0b5b052b251a0512150)) = box30328_16_gram114_run0 := by decide +kernel

private theorem box30328_16_gram114_run : box30328_16_gram112_right.bind (run row30328Orientation.signs 6 0x72b5a0b5b052b251a0512150) = box30328_16_gram114_run0 :=
  box30328_16_gram114_run0_eq

private def box30328_16_gram114_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_16_gram114_run0 0 0 0 7 (45318166141760) false).map Grid.toRows)
private def box30328_16_gram114_left : Option (Grid 12) := box30328_16_gram114_leftRows.map Grid.ofRows
private theorem box30328_16_gram114_left_eq : splitChild? row30328Orientation.signs box30328_16_gram114_run0 0 0 0 7 (45318166141760) false = box30328_16_gram114_left := by decide +kernel

private def box30328_16_gram114_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_16_gram114_run0 0 0 0 7 (45318166141760) true).map Grid.toRows)
private def box30328_16_gram114_right : Option (Grid 12) := box30328_16_gram114_rightRows.map Grid.ofRows
private theorem box30328_16_gram114_right_eq : splitChild? row30328Orientation.signs box30328_16_gram114_run0 0 0 0 7 (45318166141760) true = box30328_16_gram114_right := by decide +kernel

private def box30328_16_gram115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram114_left.bind (run row30328Orientation.signs 11 0x51707150712072b571a5a120b210a0b7b0a7a07272a0))).map Grid.toRows)
private def box30328_16_gram115_run0 : Option (Grid 12) := box30328_16_gram115_run0Rows.map Grid.ofRows
private theorem box30328_16_gram115_run0_eq : (box30328_16_gram114_left.bind (run row30328Orientation.signs 11 0x51707150712072b571a5a120b210a0b7b0a7a07272a0)) = box30328_16_gram115_run0 := by decide +kernel

private theorem box30328_16_gram115_run : box30328_16_gram114_left.bind (run row30328Orientation.signs 11 0x51707150712072b571a5a120b210a0b7b0a7a07272a0) = box30328_16_gram115_run0 :=
  box30328_16_gram115_run0_eq

def box30328_16_gram115 : Tree 12 := .close 11 0x51707150712072b571a5a120b210a0b7b0a7a07272a0
private theorem box30328_16_gram115_checked : box30328_16_gram115.checkToFrom row30328Orientation.signs (fun _ => false) box30328_16_gram114_left = true :=
  Tree.checkToFrom_close_eq box30328_16_gram115_run (by decide +kernel)

private theorem box30328_16_gram116_run : box30328_16_gram114_right.bind (run row30328Orientation.signs 0 0x0) = box30328_16_gram114_right :=
  run_from_zero row30328Orientation.signs 0 box30328_16_gram114_right

private def box30328_16_gram116_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_16_gram114_right 0 0 5 7 (-142113432226200) false).map Grid.toRows)
private def box30328_16_gram116_left : Option (Grid 12) := box30328_16_gram116_leftRows.map Grid.ofRows
private theorem box30328_16_gram116_left_eq : splitChild? row30328Orientation.signs box30328_16_gram114_right 0 0 5 7 (-142113432226200) false = box30328_16_gram116_left := by decide +kernel

private def box30328_16_gram116_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_16_gram114_right 0 0 5 7 (-142113432226200) true).map Grid.toRows)
private def box30328_16_gram116_right : Option (Grid 12) := box30328_16_gram116_rightRows.map Grid.ofRows
private theorem box30328_16_gram116_right_eq : splitChild? row30328Orientation.signs box30328_16_gram114_right 0 0 5 7 (-142113432226200) true = box30328_16_gram116_right := by decide +kernel

private def box30328_16_gram117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram116_left.bind (run row30328Orientation.signs 8 0xb0a7b075a075b052a051a1b5b2a5ba75))).map Grid.toRows)
private def box30328_16_gram117_run0 : Option (Grid 12) := box30328_16_gram117_run0Rows.map Grid.ofRows
private theorem box30328_16_gram117_run0_eq : (box30328_16_gram116_left.bind (run row30328Orientation.signs 8 0xb0a7b075a075b052a051a1b5b2a5ba75)) = box30328_16_gram117_run0 := by decide +kernel

private theorem box30328_16_gram117_run : box30328_16_gram116_left.bind (run row30328Orientation.signs 8 0xb0a7b075a075b052a051a1b5b2a5ba75) = box30328_16_gram117_run0 :=
  box30328_16_gram117_run0_eq

def box30328_16_gram117 : Tree 12 := .close 8 0xb0a7b075a075b052a051a1b5b2a5ba75
private theorem box30328_16_gram117_checked : box30328_16_gram117.checkToFrom row30328Orientation.signs (fun _ => false) box30328_16_gram116_left = true :=
  Tree.checkToFrom_close_eq box30328_16_gram117_run (by decide +kernel)

private def box30328_16_gram118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram116_right.bind (run row30328Orientation.signs 7 0x70517150712072b5b2a571a5ba75))).map Grid.toRows)
private def box30328_16_gram118_run0 : Option (Grid 12) := box30328_16_gram118_run0Rows.map Grid.ofRows
private theorem box30328_16_gram118_run0_eq : (box30328_16_gram116_right.bind (run row30328Orientation.signs 7 0x70517150712072b5b2a571a5ba75)) = box30328_16_gram118_run0 := by decide +kernel

private theorem box30328_16_gram118_run : box30328_16_gram116_right.bind (run row30328Orientation.signs 7 0x70517150712072b5b2a571a5ba75) = box30328_16_gram118_run0 :=
  box30328_16_gram118_run0_eq

def box30328_16_gram118 : Tree 12 := .close 7 0x70517150712072b5b2a571a5ba75
private theorem box30328_16_gram118_checked : box30328_16_gram118.checkToFrom row30328Orientation.signs (fun _ => false) box30328_16_gram116_right = true :=
  Tree.checkToFrom_close_eq box30328_16_gram118_run (by decide +kernel)

def box30328_16_gram116 : Tree 12 := .split 0 0x0 5 7 (-142113432226200) box30328_16_gram117 box30328_16_gram118
private theorem box30328_16_gram116_checked : box30328_16_gram116.checkToFrom row30328Orientation.signs (fun _ => false) box30328_16_gram114_right = true :=
  Tree.checkToFrom_split_eq box30328_16_gram116_run box30328_16_gram116_left_eq box30328_16_gram116_right_eq box30328_16_gram117_checked box30328_16_gram118_checked

def box30328_16_gram114 : Tree 12 := .split 6 0x72b5a0b5b052b251a0512150 0 7 (45318166141760) box30328_16_gram115 box30328_16_gram116
private theorem box30328_16_gram114_checked : box30328_16_gram114.checkToFrom row30328Orientation.signs (fun _ => false) box30328_16_gram112_right = true :=
  Tree.checkToFrom_split_eq box30328_16_gram114_run box30328_16_gram114_left_eq box30328_16_gram114_right_eq box30328_16_gram115_checked box30328_16_gram116_checked

def box30328_16_gram112 : Tree 12 := .split 2 0xa1b5ba75 0 5 (137666693116435) box30328_16_gram113 box30328_16_gram114
private theorem box30328_16_gram112_checked : box30328_16_gram112.checkToFrom row30328Orientation.signs (fun _ => false) box30328_16_gram106_right = true :=
  Tree.checkToFrom_split_eq box30328_16_gram112_run box30328_16_gram112_left_eq box30328_16_gram112_right_eq box30328_16_gram113_checked box30328_16_gram114_checked

def box30328_16_gram106 : Tree 12 := .split 0 0x0 5 7 (-163718317599947) box30328_16_gram107 box30328_16_gram112
theorem box30328_16_gram106_checked : box30328_16_gram106.checkToFrom row30328Orientation.signs (fun _ => false) box30328_16_gram105_left = true :=
  Tree.checkToFrom_split_eq box30328_16_gram106_run box30328_16_gram106_left_eq box30328_16_gram106_right_eq box30328_16_gram107_checked box30328_16_gram112_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
