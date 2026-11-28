module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box15.Bounds

/-! # Gram checks for row 30328 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box30328_15_gram106_run : box30328_15_gram105_left.bind (run row30328Orientation.signs 0 0x0) = box30328_15_gram105_left :=
  run_from_zero row30328Orientation.signs 0 box30328_15_gram105_left

private def box30328_15_gram106_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_15_gram105_left 0 0 5 7 (-163308232647400) false).map Grid.toRows)
private def box30328_15_gram106_left : Option (Grid 12) := box30328_15_gram106_leftRows.map Grid.ofRows
private theorem box30328_15_gram106_left_eq : splitChild? row30328Orientation.signs box30328_15_gram105_left 0 0 5 7 (-163308232647400) false = box30328_15_gram106_left := by decide +kernel

private def box30328_15_gram106_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_15_gram105_left 0 0 5 7 (-163308232647400) true).map Grid.toRows)
private def box30328_15_gram106_right : Option (Grid 12) := box30328_15_gram106_rightRows.map Grid.ofRows
private theorem box30328_15_gram106_right_eq : splitChild? row30328Orientation.signs box30328_15_gram105_left 0 0 5 7 (-163308232647400) true = box30328_15_gram106_right := by decide +kernel

private def box30328_15_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram106_left.bind (run row30328Orientation.signs 10 0xa07272a0a07272a0a072a05172b5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_15_gram107_run0 : Option (Grid 12) := box30328_15_gram107_run0Rows.map Grid.ofRows
private theorem box30328_15_gram107_run0_eq : (box30328_15_gram106_left.bind (run row30328Orientation.signs 10 0xa07272a0a07272a0a072a05172b5a1b5b2a5ba75)) = box30328_15_gram107_run0 := by decide +kernel

private theorem box30328_15_gram107_run : box30328_15_gram106_left.bind (run row30328Orientation.signs 10 0xa07272a0a07272a0a072a05172b5a1b5b2a5ba75) = box30328_15_gram107_run0 :=
  box30328_15_gram107_run0_eq

private def box30328_15_gram107_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_15_gram107_run0 0 0 0 5 (137347822306155) false).map Grid.toRows)
private def box30328_15_gram107_left : Option (Grid 12) := box30328_15_gram107_leftRows.map Grid.ofRows
private theorem box30328_15_gram107_left_eq : splitChild? row30328Orientation.signs box30328_15_gram107_run0 0 0 0 5 (137347822306155) false = box30328_15_gram107_left := by decide +kernel

private def box30328_15_gram107_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_15_gram107_run0 0 0 0 5 (137347822306155) true).map Grid.toRows)
private def box30328_15_gram107_right : Option (Grid 12) := box30328_15_gram107_rightRows.map Grid.ofRows
private theorem box30328_15_gram107_right_eq : splitChild? row30328Orientation.signs box30328_15_gram107_run0 0 0 0 5 (137347822306155) true = box30328_15_gram107_right := by decide +kernel

private def box30328_15_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram107_left.bind (run row30328Orientation.signs 32 0x742174b02170b46074607430b41064104310421064a942a961a940a943b831b790b6927671a5b3a270a2a672a37291726172a07260726052b4a1b071a4514051a6b076b065b0a1b071b0b9a097a075a0b2a072a032a0ba70a370a270b1702170ba5090a772b571a570a590a2a0726072b071a05171b075a072a0a27092a672b571a5b0a5a672a172a072b052b271a05172a0ba70a670a120712072b5b2a571a5a0726072a05172a0ba70a120b0a5b052a0512150))).map Grid.toRows)
private def box30328_15_gram108_run0 : Option (Grid 12) := box30328_15_gram108_run0Rows.map Grid.ofRows
private theorem box30328_15_gram108_run0_eq : (box30328_15_gram107_left.bind (run row30328Orientation.signs 32 0x742174b02170b46074607430b41064104310421064a942a961a940a943b831b790b6927671a5b3a270a2a672a37291726172a07260726052b4a1b071a4514051a6b076b065b0a1b071b0b9a097a075a0b2a072a032a0ba70a370a270b1702170ba5090a772b571a570a590a2a0726072b071a05171b075a072a0a27092a672b571a5b0a5a672a172a072b052b271a05172a0ba70a670a120712072b5b2a571a5a0726072a05172a0ba70a120b0a5b052a0512150)) = box30328_15_gram108_run0 := by decide +kernel

private def box30328_15_gram108_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram108_run0.bind (run row30328Orientation.signs 32 0x742174b02170b46074607430b41064104310421064a942a961a940a943b831b790b6927671a5b3a270a2a672a37291726172a07260726052b4a1b071a4514051a6b076b065b0a1b071b0b9a097a075a0b2a072a032a0ba70a370a270b1702170ba5090a772b571a570a590a2a0726072b071a051))).map Grid.toRows)
private def box30328_15_gram108_run32 : Option (Grid 12) := box30328_15_gram108_run32Rows.map Grid.ofRows
private theorem box30328_15_gram108_run32_eq : (box30328_15_gram108_run0.bind (run row30328Orientation.signs 32 0x742174b02170b46074607430b41064104310421064a942a961a940a943b831b790b6927671a5b3a270a2a672a37291726172a07260726052b4a1b071a4514051a6b076b065b0a1b071b0b9a097a075a0b2a072a032a0ba70a370a270b1702170ba5090a772b571a570a590a2a0726072b071a051)) = box30328_15_gram108_run32 := by decide +kernel

private def box30328_15_gram108_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram108_run32.bind (run row30328Orientation.signs 26 0x742174b02170b46074607430b41064104310421064a942a961a940a943b831b790b6927671a5b3a270a2a672a37291726172a072))).map Grid.toRows)
private def box30328_15_gram108_run64 : Option (Grid 12) := box30328_15_gram108_run64Rows.map Grid.ofRows
private theorem box30328_15_gram108_run64_eq : (box30328_15_gram108_run32.bind (run row30328Orientation.signs 26 0x742174b02170b46074607430b41064104310421064a942a961a940a943b831b790b6927671a5b3a270a2a672a37291726172a072)) = box30328_15_gram108_run64 := by decide +kernel

private theorem box30328_15_gram108_run : box30328_15_gram107_left.bind (run row30328Orientation.signs 90 0x742174b02170b46074607430b41064104310421064a942a961a940a943b831b790b6927671a5b3a270a2a672a37291726172a07260726052b4a1b071a4514051a6b076b065b0a1b071b0b9a097a075a0b2a072a032a0ba70a370a270b1702170ba5090a772b571a570a590a2a0726072b071a05171b075a072a0a27092a672b571a5b0a5a672a172a072b052b271a05172a0ba70a670a120712072b5b2a571a5a0726072a05172a0ba70a120b0a5b052a0512150) = box30328_15_gram108_run64 :=
  run_from_eq row30328Orientation.signs 32 58 0x742174b02170b46074607430b41064104310421064a942a961a940a943b831b790b6927671a5b3a270a2a672a37291726172a07260726052b4a1b071a4514051a6b076b065b0a1b071b0b9a097a075a0b2a072a032a0ba70a370a270b1702170ba5090a772b571a570a590a2a0726072b071a05171b075a072a0a27092a672b571a5b0a5a672a172a072b052b271a05172a0ba70a670a120712072b5b2a571a5a0726072a05172a0ba70a120b0a5b052a0512150 box30328_15_gram108_run0_eq (run_from_eq row30328Orientation.signs 32 26 0x742174b02170b46074607430b41064104310421064a942a961a940a943b831b790b6927671a5b3a270a2a672a37291726172a07260726052b4a1b071a4514051a6b076b065b0a1b071b0b9a097a075a0b2a072a032a0ba70a370a270b1702170ba5090a772b571a570a590a2a0726072b071a051 box30328_15_gram108_run32_eq (box30328_15_gram108_run64_eq))

def box30328_15_gram108 : Tree 12 := .close 90 0x742174b02170b46074607430b41064104310421064a942a961a940a943b831b790b6927671a5b3a270a2a672a37291726172a07260726052b4a1b071a4514051a6b076b065b0a1b071b0b9a097a075a0b2a072a032a0ba70a370a270b1702170ba5090a772b571a570a590a2a0726072b071a05171b075a072a0a27092a672b571a5b0a5a672a172a072b052b271a05172a0ba70a670a120712072b5b2a571a5a0726072a05172a0ba70a120b0a5b052a0512150
private theorem box30328_15_gram108_checked : box30328_15_gram108.checkToFrom row30328Orientation.signs (fun _ => false) box30328_15_gram107_left = true :=
  Tree.checkToFrom_close_eq box30328_15_gram108_run (by decide +kernel)

private def box30328_15_gram109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram107_right.bind (run row30328Orientation.signs 32 0xb483b473b4a274a243a2a492a37232a0a2707410b310421074a940a943b831b790a7429692762176907672b571a597a270a2a3726172a0726072b071a451a05176b0a1b071b072a032a0ba70a270b170b31075ba64a961a931b7927672b571a5b3a270a2a672a3729172a0726072b052b071a451a6b076b0a1b071b097a0b2a072a032a0ba70a270b170ba5075ba90a790a270a2a372a0726072b052b071a051a1b071b0b2a072a032a0ba70a370a270b170ba5092a670a2a672a072b052b271b071a051a1b071b072a0ba70a670a27072b571a5b0a5a0726072b052b271a051a1b072a0ba70712072b571a5b0a5a072b052b271a051a1b072a0ba70712072b571a5b0a5a072b052b271a051a1b072a0ba70712072b5b2a571a5b0a5a072b052b271a051a1b072a0ba7071a5b0a5a072b052a05172a0712072b5a1b5b2a5ba70b052a05140512150))).map Grid.toRows)
private def box30328_15_gram109_run0 : Option (Grid 12) := box30328_15_gram109_run0Rows.map Grid.ofRows
private theorem box30328_15_gram109_run0_eq : (box30328_15_gram107_right.bind (run row30328Orientation.signs 32 0xb483b473b4a274a243a2a492a37232a0a2707410b310421074a940a943b831b790a7429692762176907672b571a597a270a2a3726172a0726072b071a451a05176b0a1b071b072a032a0ba70a270b170b31075ba64a961a931b7927672b571a5b3a270a2a672a3729172a0726072b052b071a451a6b076b0a1b071b097a0b2a072a032a0ba70a270b170ba5075ba90a790a270a2a372a0726072b052b071a051a1b071b0b2a072a032a0ba70a370a270b170ba5092a670a2a672a072b052b271b071a051a1b071b072a0ba70a670a27072b571a5b0a5a0726072b052b271a051a1b072a0ba70712072b571a5b0a5a072b052b271a051a1b072a0ba70712072b571a5b0a5a072b052b271a051a1b072a0ba70712072b5b2a571a5b0a5a072b052b271a051a1b072a0ba7071a5b0a5a072b052a05172a0712072b5a1b5b2a5ba70b052a05140512150)) = box30328_15_gram109_run0 := by decide +kernel

private def box30328_15_gram109_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram109_run0.bind (run row30328Orientation.signs 32 0xb483b473b4a274a243a2a492a37232a0a2707410b310421074a940a943b831b790a7429692762176907672b571a597a270a2a3726172a0726072b071a451a05176b0a1b071b072a032a0ba70a270b170b31075ba64a961a931b7927672b571a5b3a270a2a672a3729172a0726072b052b071a451a6b076b0a1b071b097a0b2a072a032a0ba70a270b170ba5075ba90a790a270a2a372a0726072b052b071a051a1b071b0b2a072a032a0ba70a370a270b170ba5092a670a2a672a072b052b271b071a051a1b071b072a0ba70a670a27072b571a5b0a5a0726072b052b271a051a1b072a0ba70712072b571a5b0a5a072b052b271a051a1b072a0ba70712072b571a5b0a5a072b052))).map Grid.toRows)
private def box30328_15_gram109_run32 : Option (Grid 12) := box30328_15_gram109_run32Rows.map Grid.ofRows
private theorem box30328_15_gram109_run32_eq : (box30328_15_gram109_run0.bind (run row30328Orientation.signs 32 0xb483b473b4a274a243a2a492a37232a0a2707410b310421074a940a943b831b790a7429692762176907672b571a597a270a2a3726172a0726072b071a451a05176b0a1b071b072a032a0ba70a270b170b31075ba64a961a931b7927672b571a5b3a270a2a672a3729172a0726072b052b071a451a6b076b0a1b071b097a0b2a072a032a0ba70a270b170ba5075ba90a790a270a2a372a0726072b052b071a051a1b071b0b2a072a032a0ba70a370a270b170ba5092a670a2a672a072b052b271b071a051a1b071b072a0ba70a670a27072b571a5b0a5a0726072b052b271a051a1b072a0ba70712072b571a5b0a5a072b052b271a051a1b072a0ba70712072b571a5b0a5a072b052)) = box30328_15_gram109_run32 := by decide +kernel

private def box30328_15_gram109_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram109_run32.bind (run row30328Orientation.signs 32 0xb483b473b4a274a243a2a492a37232a0a2707410b310421074a940a943b831b790a7429692762176907672b571a597a270a2a3726172a0726072b071a451a05176b0a1b071b072a032a0ba70a270b170b31075ba64a961a931b7927672b571a5b3a270a2a672a3729172a0726072b052b071a451a6b076b0a1b071b097a0b2a072a032a0ba70a270b170ba5075ba90a790a270a2a372a0726072b052b071a051a1b071b0b2a072a032a0ba70a370a270b170ba5092a670a2a672a072b052b271b071a051a1b071b0))).map Grid.toRows)
private def box30328_15_gram109_run64 : Option (Grid 12) := box30328_15_gram109_run64Rows.map Grid.ofRows
private theorem box30328_15_gram109_run64_eq : (box30328_15_gram109_run32.bind (run row30328Orientation.signs 32 0xb483b473b4a274a243a2a492a37232a0a2707410b310421074a940a943b831b790a7429692762176907672b571a597a270a2a3726172a0726072b071a451a05176b0a1b071b072a032a0ba70a270b170b31075ba64a961a931b7927672b571a5b3a270a2a672a3729172a0726072b052b071a451a6b076b0a1b071b097a0b2a072a032a0ba70a270b170ba5075ba90a790a270a2a372a0726072b052b071a051a1b071b0b2a072a032a0ba70a370a270b170ba5092a670a2a672a072b052b271b071a051a1b071b0)) = box30328_15_gram109_run64 := by decide +kernel

private def box30328_15_gram109_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram109_run64.bind (run row30328Orientation.signs 32 0xb483b473b4a274a243a2a492a37232a0a2707410b310421074a940a943b831b790a7429692762176907672b571a597a270a2a3726172a0726072b071a451a05176b0a1b071b072a032a0ba70a270b170b31075ba64a961a931b7927672b571a5b3a270a2a672a3729172a0726072b052b071a451a6b076b0a1b071b097a0b2a072a032a0ba70a270))).map Grid.toRows)
private def box30328_15_gram109_run96 : Option (Grid 12) := box30328_15_gram109_run96Rows.map Grid.ofRows
private theorem box30328_15_gram109_run96_eq : (box30328_15_gram109_run64.bind (run row30328Orientation.signs 32 0xb483b473b4a274a243a2a492a37232a0a2707410b310421074a940a943b831b790a7429692762176907672b571a597a270a2a3726172a0726072b071a451a05176b0a1b071b072a032a0ba70a270b170b31075ba64a961a931b7927672b571a5b3a270a2a672a3729172a0726072b052b071a451a6b076b0a1b071b097a0b2a072a032a0ba70a270)) = box30328_15_gram109_run96 := by decide +kernel

private def box30328_15_gram109_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram109_run96.bind (run row30328Orientation.signs 32 0xb483b473b4a274a243a2a492a37232a0a2707410b310421074a940a943b831b790a7429692762176907672b571a597a270a2a3726172a0726072b071a451a05176b0a1b071b072a0))).map Grid.toRows)
private def box30328_15_gram109_run128 : Option (Grid 12) := box30328_15_gram109_run128Rows.map Grid.ofRows
private theorem box30328_15_gram109_run128_eq : (box30328_15_gram109_run96.bind (run row30328Orientation.signs 32 0xb483b473b4a274a243a2a492a37232a0a2707410b310421074a940a943b831b790a7429692762176907672b571a597a270a2a3726172a0726072b071a451a05176b0a1b071b072a0)) = box30328_15_gram109_run128 := by decide +kernel

private def box30328_15_gram109_run160Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram109_run128.bind (run row30328Orientation.signs 4 0xb483b473b4a274a2))).map Grid.toRows)
private def box30328_15_gram109_run160 : Option (Grid 12) := box30328_15_gram109_run160Rows.map Grid.ofRows
private theorem box30328_15_gram109_run160_eq : (box30328_15_gram109_run128.bind (run row30328Orientation.signs 4 0xb483b473b4a274a2)) = box30328_15_gram109_run160 := by decide +kernel

private theorem box30328_15_gram109_run : box30328_15_gram107_right.bind (run row30328Orientation.signs 164 0xb483b473b4a274a243a2a492a37232a0a2707410b310421074a940a943b831b790a7429692762176907672b571a597a270a2a3726172a0726072b071a451a05176b0a1b071b072a032a0ba70a270b170b31075ba64a961a931b7927672b571a5b3a270a2a672a3729172a0726072b052b071a451a6b076b0a1b071b097a0b2a072a032a0ba70a270b170ba5075ba90a790a270a2a372a0726072b052b071a051a1b071b0b2a072a032a0ba70a370a270b170ba5092a670a2a672a072b052b271b071a051a1b071b072a0ba70a670a27072b571a5b0a5a0726072b052b271a051a1b072a0ba70712072b571a5b0a5a072b052b271a051a1b072a0ba70712072b571a5b0a5a072b052b271a051a1b072a0ba70712072b5b2a571a5b0a5a072b052b271a051a1b072a0ba7071a5b0a5a072b052a05172a0712072b5a1b5b2a5ba70b052a05140512150) = box30328_15_gram109_run160 :=
  run_from_eq row30328Orientation.signs 32 132 0xb483b473b4a274a243a2a492a37232a0a2707410b310421074a940a943b831b790a7429692762176907672b571a597a270a2a3726172a0726072b071a451a05176b0a1b071b072a032a0ba70a270b170b31075ba64a961a931b7927672b571a5b3a270a2a672a3729172a0726072b052b071a451a6b076b0a1b071b097a0b2a072a032a0ba70a270b170ba5075ba90a790a270a2a372a0726072b052b071a051a1b071b0b2a072a032a0ba70a370a270b170ba5092a670a2a672a072b052b271b071a051a1b071b072a0ba70a670a27072b571a5b0a5a0726072b052b271a051a1b072a0ba70712072b571a5b0a5a072b052b271a051a1b072a0ba70712072b571a5b0a5a072b052b271a051a1b072a0ba70712072b5b2a571a5b0a5a072b052b271a051a1b072a0ba7071a5b0a5a072b052a05172a0712072b5a1b5b2a5ba70b052a05140512150 box30328_15_gram109_run0_eq (run_from_eq row30328Orientation.signs 32 100 0xb483b473b4a274a243a2a492a37232a0a2707410b310421074a940a943b831b790a7429692762176907672b571a597a270a2a3726172a0726072b071a451a05176b0a1b071b072a032a0ba70a270b170b31075ba64a961a931b7927672b571a5b3a270a2a672a3729172a0726072b052b071a451a6b076b0a1b071b097a0b2a072a032a0ba70a270b170ba5075ba90a790a270a2a372a0726072b052b071a051a1b071b0b2a072a032a0ba70a370a270b170ba5092a670a2a672a072b052b271b071a051a1b071b072a0ba70a670a27072b571a5b0a5a0726072b052b271a051a1b072a0ba70712072b571a5b0a5a072b052b271a051a1b072a0ba70712072b571a5b0a5a072b052 box30328_15_gram109_run32_eq (run_from_eq row30328Orientation.signs 32 68 0xb483b473b4a274a243a2a492a37232a0a2707410b310421074a940a943b831b790a7429692762176907672b571a597a270a2a3726172a0726072b071a451a05176b0a1b071b072a032a0ba70a270b170b31075ba64a961a931b7927672b571a5b3a270a2a672a3729172a0726072b052b071a451a6b076b0a1b071b097a0b2a072a032a0ba70a270b170ba5075ba90a790a270a2a372a0726072b052b071a051a1b071b0b2a072a032a0ba70a370a270b170ba5092a670a2a672a072b052b271b071a051a1b071b0 box30328_15_gram109_run64_eq (run_from_eq row30328Orientation.signs 32 36 0xb483b473b4a274a243a2a492a37232a0a2707410b310421074a940a943b831b790a7429692762176907672b571a597a270a2a3726172a0726072b071a451a05176b0a1b071b072a032a0ba70a270b170b31075ba64a961a931b7927672b571a5b3a270a2a672a3729172a0726072b052b071a451a6b076b0a1b071b097a0b2a072a032a0ba70a270 box30328_15_gram109_run96_eq (run_from_eq row30328Orientation.signs 32 4 0xb483b473b4a274a243a2a492a37232a0a2707410b310421074a940a943b831b790a7429692762176907672b571a597a270a2a3726172a0726072b071a451a05176b0a1b071b072a0 box30328_15_gram109_run128_eq (box30328_15_gram109_run160_eq)))))

def box30328_15_gram109 : Tree 12 := .close 164 0xb483b473b4a274a243a2a492a37232a0a2707410b310421074a940a943b831b790a7429692762176907672b571a597a270a2a3726172a0726072b071a451a05176b0a1b071b072a032a0ba70a270b170b31075ba64a961a931b7927672b571a5b3a270a2a672a3729172a0726072b052b071a451a6b076b0a1b071b097a0b2a072a032a0ba70a270b170ba5075ba90a790a270a2a372a0726072b052b071a051a1b071b0b2a072a032a0ba70a370a270b170ba5092a670a2a672a072b052b271b071a051a1b071b072a0ba70a670a27072b571a5b0a5a0726072b052b271a051a1b072a0ba70712072b571a5b0a5a072b052b271a051a1b072a0ba70712072b571a5b0a5a072b052b271a051a1b072a0ba70712072b5b2a571a5b0a5a072b052b271a051a1b072a0ba7071a5b0a5a072b052a05172a0712072b5a1b5b2a5ba70b052a05140512150
private theorem box30328_15_gram109_checked : box30328_15_gram109.checkToFrom row30328Orientation.signs (fun _ => false) box30328_15_gram107_right = true :=
  Tree.checkToFrom_close_eq box30328_15_gram109_run (by decide +kernel)

def box30328_15_gram107 : Tree 12 := .split 10 0xa07272a0a07272a0a072a05172b5a1b5b2a5ba75 0 5 (137347822306155) box30328_15_gram108 box30328_15_gram109
private theorem box30328_15_gram107_checked : box30328_15_gram107.checkToFrom row30328Orientation.signs (fun _ => false) box30328_15_gram106_left = true :=
  Tree.checkToFrom_split_eq box30328_15_gram107_run box30328_15_gram107_left_eq box30328_15_gram107_right_eq box30328_15_gram108_checked box30328_15_gram109_checked

private def box30328_15_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram106_right.bind (run row30328Orientation.signs 3 0x71a5a1b5ba75))).map Grid.toRows)
private def box30328_15_gram110_run0 : Option (Grid 12) := box30328_15_gram110_run0Rows.map Grid.ofRows
private theorem box30328_15_gram110_run0_eq : (box30328_15_gram106_right.bind (run row30328Orientation.signs 3 0x71a5a1b5ba75)) = box30328_15_gram110_run0 := by decide +kernel

private theorem box30328_15_gram110_run : box30328_15_gram106_right.bind (run row30328Orientation.signs 3 0x71a5a1b5ba75) = box30328_15_gram110_run0 :=
  box30328_15_gram110_run0_eq

private def box30328_15_gram110_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_15_gram110_run0 0 0 0 5 (137347822306155) false).map Grid.toRows)
private def box30328_15_gram110_left : Option (Grid 12) := box30328_15_gram110_leftRows.map Grid.ofRows
private theorem box30328_15_gram110_left_eq : splitChild? row30328Orientation.signs box30328_15_gram110_run0 0 0 0 5 (137347822306155) false = box30328_15_gram110_left := by decide +kernel

private def box30328_15_gram110_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_15_gram110_run0 0 0 0 5 (137347822306155) true).map Grid.toRows)
private def box30328_15_gram110_right : Option (Grid 12) := box30328_15_gram110_rightRows.map Grid.ofRows
private theorem box30328_15_gram110_right_eq : splitChild? row30328Orientation.signs box30328_15_gram110_run0 0 0 0 5 (137347822306155) true = box30328_15_gram110_right := by decide +kernel

private def box30328_15_gram111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram110_left.bind (run row30328Orientation.signs 15 0xa210a075a0727251705172a07150712072b5a0b5b210b0a7b052a0512150))).map Grid.toRows)
private def box30328_15_gram111_run0 : Option (Grid 12) := box30328_15_gram111_run0Rows.map Grid.ofRows
private theorem box30328_15_gram111_run0_eq : (box30328_15_gram110_left.bind (run row30328Orientation.signs 15 0xa210a075a0727251705172a07150712072b5a0b5b210b0a7b052a0512150)) = box30328_15_gram111_run0 := by decide +kernel

private theorem box30328_15_gram111_run : box30328_15_gram110_left.bind (run row30328Orientation.signs 15 0xa210a075a0727251705172a07150712072b5a0b5b210b0a7b052a0512150) = box30328_15_gram111_run0 :=
  box30328_15_gram111_run0_eq

def box30328_15_gram111 : Tree 12 := .close 15 0xa210a075a0727251705172a07150712072b5a0b5b210b0a7b052a0512150
private theorem box30328_15_gram111_checked : box30328_15_gram111.checkToFrom row30328Orientation.signs (fun _ => false) box30328_15_gram110_left = true :=
  Tree.checkToFrom_close_eq box30328_15_gram111_run (by decide +kernel)

private def box30328_15_gram112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram110_right.bind (run row30328Orientation.signs 6 0xa05172b5a152b052b2512150))).map Grid.toRows)
private def box30328_15_gram112_run0 : Option (Grid 12) := box30328_15_gram112_run0Rows.map Grid.ofRows
private theorem box30328_15_gram112_run0_eq : (box30328_15_gram110_right.bind (run row30328Orientation.signs 6 0xa05172b5a152b052b2512150)) = box30328_15_gram112_run0 := by decide +kernel

private theorem box30328_15_gram112_run : box30328_15_gram110_right.bind (run row30328Orientation.signs 6 0xa05172b5a152b052b2512150) = box30328_15_gram112_run0 :=
  box30328_15_gram112_run0_eq

private def box30328_15_gram112_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_15_gram112_run0 0 0 0 7 (44820424855727) false).map Grid.toRows)
private def box30328_15_gram112_left : Option (Grid 12) := box30328_15_gram112_leftRows.map Grid.ofRows
private theorem box30328_15_gram112_left_eq : splitChild? row30328Orientation.signs box30328_15_gram112_run0 0 0 0 7 (44820424855727) false = box30328_15_gram112_left := by decide +kernel

private def box30328_15_gram112_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_15_gram112_run0 0 0 0 7 (44820424855727) true).map Grid.toRows)
private def box30328_15_gram112_right : Option (Grid 12) := box30328_15_gram112_rightRows.map Grid.ofRows
private theorem box30328_15_gram112_right_eq : splitChild? row30328Orientation.signs box30328_15_gram112_run0 0 0 0 7 (44820424855727) true = box30328_15_gram112_right := by decide +kernel

private def box30328_15_gram113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram112_left.bind (run row30328Orientation.signs 11 0xb0a7b075a075b052a051a120b210a0b7b0a7a07272a0))).map Grid.toRows)
private def box30328_15_gram113_run0 : Option (Grid 12) := box30328_15_gram113_run0Rows.map Grid.ofRows
private theorem box30328_15_gram113_run0_eq : (box30328_15_gram112_left.bind (run row30328Orientation.signs 11 0xb0a7b075a075b052a051a120b210a0b7b0a7a07272a0)) = box30328_15_gram113_run0 := by decide +kernel

private theorem box30328_15_gram113_run : box30328_15_gram112_left.bind (run row30328Orientation.signs 11 0xb0a7b075a075b052a051a120b210a0b7b0a7a07272a0) = box30328_15_gram113_run0 :=
  box30328_15_gram113_run0_eq

def box30328_15_gram113 : Tree 12 := .close 11 0xb0a7b075a075b052a051a120b210a0b7b0a7a07272a0
private theorem box30328_15_gram113_checked : box30328_15_gram113.checkToFrom row30328Orientation.signs (fun _ => false) box30328_15_gram112_left = true :=
  Tree.checkToFrom_close_eq box30328_15_gram113_run (by decide +kernel)

private theorem box30328_15_gram114_run : box30328_15_gram112_right.bind (run row30328Orientation.signs 0 0x0) = box30328_15_gram112_right :=
  run_from_zero row30328Orientation.signs 0 box30328_15_gram112_right

private def box30328_15_gram114_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_15_gram112_right 0 0 5 7 (-141590663774112) false).map Grid.toRows)
private def box30328_15_gram114_left : Option (Grid 12) := box30328_15_gram114_leftRows.map Grid.ofRows
private theorem box30328_15_gram114_left_eq : splitChild? row30328Orientation.signs box30328_15_gram112_right 0 0 5 7 (-141590663774112) false = box30328_15_gram114_left := by decide +kernel

private def box30328_15_gram114_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_15_gram112_right 0 0 5 7 (-141590663774112) true).map Grid.toRows)
private def box30328_15_gram114_right : Option (Grid 12) := box30328_15_gram114_rightRows.map Grid.ofRows
private theorem box30328_15_gram114_right_eq : splitChild? row30328Orientation.signs box30328_15_gram112_right 0 0 5 7 (-141590663774112) true = box30328_15_gram114_right := by decide +kernel

private def box30328_15_gram115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram114_left.bind (run row30328Orientation.signs 8 0xb0a7b075a075b052a051a1b5b2a5ba75))).map Grid.toRows)
private def box30328_15_gram115_run0 : Option (Grid 12) := box30328_15_gram115_run0Rows.map Grid.ofRows
private theorem box30328_15_gram115_run0_eq : (box30328_15_gram114_left.bind (run row30328Orientation.signs 8 0xb0a7b075a075b052a051a1b5b2a5ba75)) = box30328_15_gram115_run0 := by decide +kernel

private theorem box30328_15_gram115_run : box30328_15_gram114_left.bind (run row30328Orientation.signs 8 0xb0a7b075a075b052a051a1b5b2a5ba75) = box30328_15_gram115_run0 :=
  box30328_15_gram115_run0_eq

def box30328_15_gram115 : Tree 12 := .close 8 0xb0a7b075a075b052a051a1b5b2a5ba75
private theorem box30328_15_gram115_checked : box30328_15_gram115.checkToFrom row30328Orientation.signs (fun _ => false) box30328_15_gram114_left = true :=
  Tree.checkToFrom_close_eq box30328_15_gram115_run (by decide +kernel)

private def box30328_15_gram116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram114_right.bind (run row30328Orientation.signs 7 0x70517150712072b5b2a571a5ba75))).map Grid.toRows)
private def box30328_15_gram116_run0 : Option (Grid 12) := box30328_15_gram116_run0Rows.map Grid.ofRows
private theorem box30328_15_gram116_run0_eq : (box30328_15_gram114_right.bind (run row30328Orientation.signs 7 0x70517150712072b5b2a571a5ba75)) = box30328_15_gram116_run0 := by decide +kernel

private theorem box30328_15_gram116_run : box30328_15_gram114_right.bind (run row30328Orientation.signs 7 0x70517150712072b5b2a571a5ba75) = box30328_15_gram116_run0 :=
  box30328_15_gram116_run0_eq

def box30328_15_gram116 : Tree 12 := .close 7 0x70517150712072b5b2a571a5ba75
private theorem box30328_15_gram116_checked : box30328_15_gram116.checkToFrom row30328Orientation.signs (fun _ => false) box30328_15_gram114_right = true :=
  Tree.checkToFrom_close_eq box30328_15_gram116_run (by decide +kernel)

def box30328_15_gram114 : Tree 12 := .split 0 0x0 5 7 (-141590663774112) box30328_15_gram115 box30328_15_gram116
private theorem box30328_15_gram114_checked : box30328_15_gram114.checkToFrom row30328Orientation.signs (fun _ => false) box30328_15_gram112_right = true :=
  Tree.checkToFrom_split_eq box30328_15_gram114_run box30328_15_gram114_left_eq box30328_15_gram114_right_eq box30328_15_gram115_checked box30328_15_gram116_checked

def box30328_15_gram112 : Tree 12 := .split 6 0xa05172b5a152b052b2512150 0 7 (44820424855727) box30328_15_gram113 box30328_15_gram114
private theorem box30328_15_gram112_checked : box30328_15_gram112.checkToFrom row30328Orientation.signs (fun _ => false) box30328_15_gram110_right = true :=
  Tree.checkToFrom_split_eq box30328_15_gram112_run box30328_15_gram112_left_eq box30328_15_gram112_right_eq box30328_15_gram113_checked box30328_15_gram114_checked

def box30328_15_gram110 : Tree 12 := .split 3 0x71a5a1b5ba75 0 5 (137347822306155) box30328_15_gram111 box30328_15_gram112
private theorem box30328_15_gram110_checked : box30328_15_gram110.checkToFrom row30328Orientation.signs (fun _ => false) box30328_15_gram106_right = true :=
  Tree.checkToFrom_split_eq box30328_15_gram110_run box30328_15_gram110_left_eq box30328_15_gram110_right_eq box30328_15_gram111_checked box30328_15_gram112_checked

def box30328_15_gram106 : Tree 12 := .split 0 0x0 5 7 (-163308232647400) box30328_15_gram107 box30328_15_gram110
theorem box30328_15_gram106_checked : box30328_15_gram106.checkToFrom row30328Orientation.signs (fun _ => false) box30328_15_gram105_left = true :=
  Tree.checkToFrom_split_eq box30328_15_gram106_run box30328_15_gram106_left_eq box30328_15_gram106_right_eq box30328_15_gram107_checked box30328_15_gram110_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
