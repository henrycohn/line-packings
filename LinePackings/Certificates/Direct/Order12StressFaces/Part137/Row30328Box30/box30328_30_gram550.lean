module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box30.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box30.Bounds

/-! # Gram checks for row 30328 on coherence interval 30

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_30_gram550_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram549_left.bind (run row30328Orientation.signs 1 0x2150))).map Grid.toRows)
private def box30328_30_gram550_run0 : Option (Grid 12) := box30328_30_gram550_run0Rows.map Grid.ofRows
private theorem box30328_30_gram550_run0_eq : (box30328_30_gram549_left.bind (run row30328Orientation.signs 1 0x2150)) = box30328_30_gram550_run0 := by decide +kernel

private theorem box30328_30_gram550_run : box30328_30_gram549_left.bind (run row30328Orientation.signs 1 0x2150) = box30328_30_gram550_run0 :=
  box30328_30_gram550_run0_eq

private def box30328_30_gram550_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram550_run0 0 0 0 7 (52331092921398) false).map Grid.toRows)
private def box30328_30_gram550_left : Option (Grid 12) := box30328_30_gram550_leftRows.map Grid.ofRows
private theorem box30328_30_gram550_left_eq : splitChild? row30328Orientation.signs box30328_30_gram550_run0 0 0 0 7 (52331092921398) false = box30328_30_gram550_left := by decide +kernel

private def box30328_30_gram550_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram550_run0 0 0 0 7 (52331092921398) true).map Grid.toRows)
private def box30328_30_gram550_right : Option (Grid 12) := box30328_30_gram550_rightRows.map Grid.ofRows
private theorem box30328_30_gram550_right_eq : splitChild? row30328Orientation.signs box30328_30_gram550_run0 0 0 0 7 (52331092921398) true = box30328_30_gram550_right := by decide +kernel

private theorem box30328_30_gram551_run : box30328_30_gram550_left.bind (run row30328Orientation.signs 0 0x0) = box30328_30_gram550_left :=
  run_from_zero row30328Orientation.signs 0 box30328_30_gram550_left

private def box30328_30_gram551_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram550_left 0 0 5 7 (-150019060492472) false).map Grid.toRows)
private def box30328_30_gram551_left : Option (Grid 12) := box30328_30_gram551_leftRows.map Grid.ofRows
private theorem box30328_30_gram551_left_eq : splitChild? row30328Orientation.signs box30328_30_gram550_left 0 0 5 7 (-150019060492472) false = box30328_30_gram551_left := by decide +kernel

private def box30328_30_gram551_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram550_left 0 0 5 7 (-150019060492472) true).map Grid.toRows)
private def box30328_30_gram551_right : Option (Grid 12) := box30328_30_gram551_rightRows.map Grid.ofRows
private theorem box30328_30_gram551_right_eq : splitChild? row30328Orientation.signs box30328_30_gram550_left 0 0 5 7 (-150019060492472) true = box30328_30_gram551_right := by decide +kernel

private def box30328_30_gram552_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram551_left.bind (run row30328Orientation.signs 32 0x2170725071502150751050b770b5b052b271b071507171b072a0b1702170a2b572b571a5b052b271b071a051a17021707120721072b571a5a172a072b052b271a0517210a1b771a5712072b5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_30_gram552_run0 : Option (Grid 12) := box30328_30_gram552_run0Rows.map Grid.ofRows
private theorem box30328_30_gram552_run0_eq : (box30328_30_gram551_left.bind (run row30328Orientation.signs 32 0x2170725071502150751050b770b5b052b271b071507171b072a0b1702170a2b572b571a5b052b271b071a051a17021707120721072b571a5a172a072b052b271a0517210a1b771a5712072b5a1b5b2a5ba75)) = box30328_30_gram552_run0 := by decide +kernel

private def box30328_30_gram552_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram552_run0.bind (run row30328Orientation.signs 9 0x2170725071502150751050b770b5b052b271))).map Grid.toRows)
private def box30328_30_gram552_run32 : Option (Grid 12) := box30328_30_gram552_run32Rows.map Grid.ofRows
private theorem box30328_30_gram552_run32_eq : (box30328_30_gram552_run0.bind (run row30328Orientation.signs 9 0x2170725071502150751050b770b5b052b271)) = box30328_30_gram552_run32 := by decide +kernel

private theorem box30328_30_gram552_run : box30328_30_gram551_left.bind (run row30328Orientation.signs 41 0x2170725071502150751050b770b5b052b271b071507171b072a0b1702170a2b572b571a5b052b271b071a051a17021707120721072b571a5a172a072b052b271a0517210a1b771a5712072b5a1b5b2a5ba75) = box30328_30_gram552_run32 :=
  run_from_eq row30328Orientation.signs 32 9 0x2170725071502150751050b770b5b052b271b071507171b072a0b1702170a2b572b571a5b052b271b071a051a17021707120721072b571a5a172a072b052b271a0517210a1b771a5712072b5a1b5b2a5ba75 box30328_30_gram552_run0_eq (box30328_30_gram552_run32_eq)

def box30328_30_gram552 : Tree 12 := .close 41 0x2170725071502150751050b770b5b052b271b071507171b072a0b1702170a2b572b571a5b052b271b071a051a17021707120721072b571a5a172a072b052b271a0517210a1b771a5712072b5a1b5b2a5ba75
private theorem box30328_30_gram552_checked : box30328_30_gram552.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram551_left = true :=
  Tree.checkToFrom_close_eq box30328_30_gram552_run (by decide +kernel)

private def box30328_30_gram553_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram551_right.bind (run row30328Orientation.signs 16 0xb520b21050b7b0a7a075b052b271a0517210a1b771a5712072b5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_30_gram553_run0 : Option (Grid 12) := box30328_30_gram553_run0Rows.map Grid.ofRows
private theorem box30328_30_gram553_run0_eq : (box30328_30_gram551_right.bind (run row30328Orientation.signs 16 0xb520b21050b7b0a7a075b052b271a0517210a1b771a5712072b5a1b5b2a5ba75)) = box30328_30_gram553_run0 := by decide +kernel

private theorem box30328_30_gram553_run : box30328_30_gram551_right.bind (run row30328Orientation.signs 16 0xb520b21050b7b0a7a075b052b271a0517210a1b771a5712072b5a1b5b2a5ba75) = box30328_30_gram553_run0 :=
  box30328_30_gram553_run0_eq

def box30328_30_gram553 : Tree 12 := .close 16 0xb520b21050b7b0a7a075b052b271a0517210a1b771a5712072b5a1b5b2a5ba75
private theorem box30328_30_gram553_checked : box30328_30_gram553.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram551_right = true :=
  Tree.checkToFrom_close_eq box30328_30_gram553_run (by decide +kernel)

def box30328_30_gram551 : Tree 12 := .split 0 0x0 5 7 (-150019060492472) box30328_30_gram552 box30328_30_gram553
private theorem box30328_30_gram551_checked : box30328_30_gram551.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram550_left = true :=
  Tree.checkToFrom_split_eq box30328_30_gram551_run box30328_30_gram551_left_eq box30328_30_gram551_right_eq box30328_30_gram552_checked box30328_30_gram553_checked

private theorem box30328_30_gram554_run : box30328_30_gram550_right.bind (run row30328Orientation.signs 0 0x0) = box30328_30_gram550_right :=
  run_from_zero row30328Orientation.signs 0 box30328_30_gram550_right

private def box30328_30_gram554_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram550_right 0 0 5 7 (-150019060492472) false).map Grid.toRows)
private def box30328_30_gram554_left : Option (Grid 12) := box30328_30_gram554_leftRows.map Grid.ofRows
private theorem box30328_30_gram554_left_eq : splitChild? row30328Orientation.signs box30328_30_gram550_right 0 0 5 7 (-150019060492472) false = box30328_30_gram554_left := by decide +kernel

private def box30328_30_gram554_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram550_right 0 0 5 7 (-150019060492472) true).map Grid.toRows)
private def box30328_30_gram554_right : Option (Grid 12) := box30328_30_gram554_rightRows.map Grid.ofRows
private theorem box30328_30_gram554_right_eq : splitChild? row30328Orientation.signs box30328_30_gram550_right 0 0 5 7 (-150019060492472) true = box30328_30_gram554_right := by decide +kernel

private def box30328_30_gram555_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram554_left.bind (run row30328Orientation.signs 5 0x71a572b5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_30_gram555_run0 : Option (Grid 12) := box30328_30_gram555_run0Rows.map Grid.ofRows
private theorem box30328_30_gram555_run0_eq : (box30328_30_gram554_left.bind (run row30328Orientation.signs 5 0x71a572b5a1b5b2a5ba75)) = box30328_30_gram555_run0 := by decide +kernel

private theorem box30328_30_gram555_run : box30328_30_gram554_left.bind (run row30328Orientation.signs 5 0x71a572b5a1b5b2a5ba75) = box30328_30_gram555_run0 :=
  box30328_30_gram555_run0_eq

private def box30328_30_gram555_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram555_run0 0 0 0 5 (175832058244277) false).map Grid.toRows)
private def box30328_30_gram555_left : Option (Grid 12) := box30328_30_gram555_leftRows.map Grid.ofRows
private theorem box30328_30_gram555_left_eq : splitChild? row30328Orientation.signs box30328_30_gram555_run0 0 0 0 5 (175832058244277) false = box30328_30_gram555_left := by decide +kernel

private def box30328_30_gram555_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram555_run0 0 0 0 5 (175832058244277) true).map Grid.toRows)
private def box30328_30_gram555_right : Option (Grid 12) := box30328_30_gram555_rightRows.map Grid.ofRows
private theorem box30328_30_gram555_right_eq : splitChild? row30328Orientation.signs box30328_30_gram555_run0 0 0 0 5 (175832058244277) true = box30328_30_gram555_right := by decide +kernel

private def box30328_30_gram556_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram555_left.bind (run row30328Orientation.signs 32 0x61a991849872a6729172817261728732a6b076b0a1b071b097a082a072a032a0ba70a830873082b680b692a6a2b5b1a5876586738073a85390a26572a37263725372a0726072b052b071a051a6b076b0a1b071b0b2a072a032a0ba70531063b892a6a2b5b1a5b275a17587658673a6726572a3723172a0726072b052b071a051a6b0a1b071b0b2a072a032a0ba7063703170b310b1a5a17587656572a37263723172a0726072b052b271b071a051a1b071b072a032703170a2b572b5b1a571a5b275a175a072b052b271b071a051a1b071207210a0b772b571a5a172b052b271b07171207210b0a5a0512150))).map Grid.toRows)
private def box30328_30_gram556_run0 : Option (Grid 12) := box30328_30_gram556_run0Rows.map Grid.ofRows
private theorem box30328_30_gram556_run0_eq : (box30328_30_gram555_left.bind (run row30328Orientation.signs 32 0x61a991849872a6729172817261728732a6b076b0a1b071b097a082a072a032a0ba70a830873082b680b692a6a2b5b1a5876586738073a85390a26572a37263725372a0726072b052b071a051a6b076b0a1b071b0b2a072a032a0ba70531063b892a6a2b5b1a5b275a17587658673a6726572a3723172a0726072b052b071a051a6b0a1b071b0b2a072a032a0ba7063703170b310b1a5a17587656572a37263723172a0726072b052b271b071a051a1b071b072a032703170a2b572b5b1a571a5b275a175a072b052b271b071a051a1b071207210a0b772b571a5a172b052b271b07171207210b0a5a0512150)) = box30328_30_gram556_run0 := by decide +kernel

private def box30328_30_gram556_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram556_run0.bind (run row30328Orientation.signs 32 0x61a991849872a6729172817261728732a6b076b0a1b071b097a082a072a032a0ba70a830873082b680b692a6a2b5b1a5876586738073a85390a26572a37263725372a0726072b052b071a051a6b076b0a1b071b0b2a072a032a0ba70531063b892a6a2b5b1a5b275a17587658673a6726572a3723172a0726072b052b071a051a6b0a1b071b0b2a072a032a0ba7063703170b310b1a5a17587656572a37263723172a0726072b052b271b071))).map Grid.toRows)
private def box30328_30_gram556_run32 : Option (Grid 12) := box30328_30_gram556_run32Rows.map Grid.ofRows
private theorem box30328_30_gram556_run32_eq : (box30328_30_gram556_run0.bind (run row30328Orientation.signs 32 0x61a991849872a6729172817261728732a6b076b0a1b071b097a082a072a032a0ba70a830873082b680b692a6a2b5b1a5876586738073a85390a26572a37263725372a0726072b052b071a051a6b076b0a1b071b0b2a072a032a0ba70531063b892a6a2b5b1a5b275a17587658673a6726572a3723172a0726072b052b071a051a6b0a1b071b0b2a072a032a0ba7063703170b310b1a5a17587656572a37263723172a0726072b052b271b071)) = box30328_30_gram556_run32 := by decide +kernel

private def box30328_30_gram556_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram556_run32.bind (run row30328Orientation.signs 32 0x61a991849872a6729172817261728732a6b076b0a1b071b097a082a072a032a0ba70a830873082b680b692a6a2b5b1a5876586738073a85390a26572a37263725372a0726072b052b071a051a6b076b0a1b071b0b2a072a032a0ba70531063b892a6a2b5b1a5b275a1758765))).map Grid.toRows)
private def box30328_30_gram556_run64 : Option (Grid 12) := box30328_30_gram556_run64Rows.map Grid.ofRows
private theorem box30328_30_gram556_run64_eq : (box30328_30_gram556_run32.bind (run row30328Orientation.signs 32 0x61a991849872a6729172817261728732a6b076b0a1b071b097a082a072a032a0ba70a830873082b680b692a6a2b5b1a5876586738073a85390a26572a37263725372a0726072b052b071a051a6b076b0a1b071b0b2a072a032a0ba70531063b892a6a2b5b1a5b275a1758765)) = box30328_30_gram556_run64 := by decide +kernel

private def box30328_30_gram556_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram556_run64.bind (run row30328Orientation.signs 22 0x61a991849872a6729172817261728732a6b076b0a1b071b097a082a072a032a0ba70a830873082b680b692a6))).map Grid.toRows)
private def box30328_30_gram556_run96 : Option (Grid 12) := box30328_30_gram556_run96Rows.map Grid.ofRows
private theorem box30328_30_gram556_run96_eq : (box30328_30_gram556_run64.bind (run row30328Orientation.signs 22 0x61a991849872a6729172817261728732a6b076b0a1b071b097a082a072a032a0ba70a830873082b680b692a6)) = box30328_30_gram556_run96 := by decide +kernel

private theorem box30328_30_gram556_run : box30328_30_gram555_left.bind (run row30328Orientation.signs 118 0x61a991849872a6729172817261728732a6b076b0a1b071b097a082a072a032a0ba70a830873082b680b692a6a2b5b1a5876586738073a85390a26572a37263725372a0726072b052b071a051a6b076b0a1b071b0b2a072a032a0ba70531063b892a6a2b5b1a5b275a17587658673a6726572a3723172a0726072b052b071a051a6b0a1b071b0b2a072a032a0ba7063703170b310b1a5a17587656572a37263723172a0726072b052b271b071a051a1b071b072a032703170a2b572b5b1a571a5b275a175a072b052b271b071a051a1b071207210a0b772b571a5a172b052b271b07171207210b0a5a0512150) = box30328_30_gram556_run96 :=
  run_from_eq row30328Orientation.signs 32 86 0x61a991849872a6729172817261728732a6b076b0a1b071b097a082a072a032a0ba70a830873082b680b692a6a2b5b1a5876586738073a85390a26572a37263725372a0726072b052b071a051a6b076b0a1b071b0b2a072a032a0ba70531063b892a6a2b5b1a5b275a17587658673a6726572a3723172a0726072b052b071a051a6b0a1b071b0b2a072a032a0ba7063703170b310b1a5a17587656572a37263723172a0726072b052b271b071a051a1b071b072a032703170a2b572b5b1a571a5b275a175a072b052b271b071a051a1b071207210a0b772b571a5a172b052b271b07171207210b0a5a0512150 box30328_30_gram556_run0_eq (run_from_eq row30328Orientation.signs 32 54 0x61a991849872a6729172817261728732a6b076b0a1b071b097a082a072a032a0ba70a830873082b680b692a6a2b5b1a5876586738073a85390a26572a37263725372a0726072b052b071a051a6b076b0a1b071b0b2a072a032a0ba70531063b892a6a2b5b1a5b275a17587658673a6726572a3723172a0726072b052b071a051a6b0a1b071b0b2a072a032a0ba7063703170b310b1a5a17587656572a37263723172a0726072b052b271b071 box30328_30_gram556_run32_eq (run_from_eq row30328Orientation.signs 32 22 0x61a991849872a6729172817261728732a6b076b0a1b071b097a082a072a032a0ba70a830873082b680b692a6a2b5b1a5876586738073a85390a26572a37263725372a0726072b052b071a051a6b076b0a1b071b0b2a072a032a0ba70531063b892a6a2b5b1a5b275a1758765 box30328_30_gram556_run64_eq (box30328_30_gram556_run96_eq)))

def box30328_30_gram556 : Tree 12 := .close 118 0x61a991849872a6729172817261728732a6b076b0a1b071b097a082a072a032a0ba70a830873082b680b692a6a2b5b1a5876586738073a85390a26572a37263725372a0726072b052b071a051a6b076b0a1b071b0b2a072a032a0ba70531063b892a6a2b5b1a5b275a17587658673a6726572a3723172a0726072b052b071a051a6b0a1b071b0b2a072a032a0ba7063703170b310b1a5a17587656572a37263723172a0726072b052b271b071a051a1b071b072a032703170a2b572b5b1a571a5b275a175a072b052b271b071a051a1b071207210a0b772b571a5a172b052b271b07171207210b0a5a0512150
private theorem box30328_30_gram556_checked : box30328_30_gram556.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram555_left = true :=
  Tree.checkToFrom_close_eq box30328_30_gram556_run (by decide +kernel)

private def box30328_30_gram557_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram555_right.bind (run row30328Orientation.signs 32 0x87656572a0726072b052b271b071a05171b072a0a2b5b1a5a172a072b052b271b071a051a1b071b072a0a2b5b1a5a072b052b271b071a051a1b071b072a06372a07292a6a2b5b1a5b052b271b071a051a1b071b072a03270a2b5b1a5a172a072b052b271b071a051a1b071b072a072b571a5a172a072b052b271b071a051a1b065207120721072b5a0b571a5b0a5a1726072b052b271a051a1b07120721072b5a0b571a5b0a5a672a172b052b271a0517120721072b571a5a1b2b2a12150))).map Grid.toRows)
private def box30328_30_gram557_run0 : Option (Grid 12) := box30328_30_gram557_run0Rows.map Grid.ofRows
private theorem box30328_30_gram557_run0_eq : (box30328_30_gram555_right.bind (run row30328Orientation.signs 32 0x87656572a0726072b052b271b071a05171b072a0a2b5b1a5a172a072b052b271b071a051a1b071b072a0a2b5b1a5a072b052b271b071a051a1b071b072a06372a07292a6a2b5b1a5b052b271b071a051a1b071b072a03270a2b5b1a5a172a072b052b271b071a051a1b071b072a072b571a5a172a072b052b271b071a051a1b065207120721072b5a0b571a5b0a5a1726072b052b271a051a1b07120721072b5a0b571a5b0a5a672a172b052b271a0517120721072b571a5a1b2b2a12150)) = box30328_30_gram557_run0 := by decide +kernel

private def box30328_30_gram557_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram557_run0.bind (run row30328Orientation.signs 32 0x87656572a0726072b052b271b071a05171b072a0a2b5b1a5a172a072b052b271b071a051a1b071b072a0a2b5b1a5a072b052b271b071a051a1b071b072a06372a07292a6a2b5b1a5b052b271b071a051a1b071b072a03270a2b5b1a5a172a072b052b271b071a051a1b071b072a072b571a5a172a072b052b271b071a051))).map Grid.toRows)
private def box30328_30_gram557_run32 : Option (Grid 12) := box30328_30_gram557_run32Rows.map Grid.ofRows
private theorem box30328_30_gram557_run32_eq : (box30328_30_gram557_run0.bind (run row30328Orientation.signs 32 0x87656572a0726072b052b271b071a05171b072a0a2b5b1a5a172a072b052b271b071a051a1b071b072a0a2b5b1a5a072b052b271b071a051a1b071b072a06372a07292a6a2b5b1a5b052b271b071a051a1b071b072a03270a2b5b1a5a172a072b052b271b071a051a1b071b072a072b571a5a172a072b052b271b071a051)) = box30328_30_gram557_run32 := by decide +kernel

private def box30328_30_gram557_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram557_run32.bind (run row30328Orientation.signs 31 0x87656572a0726072b052b271b071a05171b072a0a2b5b1a5a172a072b052b271b071a051a1b071b072a0a2b5b1a5a072b052b271b071a051a1b071b072a0))).map Grid.toRows)
private def box30328_30_gram557_run64 : Option (Grid 12) := box30328_30_gram557_run64Rows.map Grid.ofRows
private theorem box30328_30_gram557_run64_eq : (box30328_30_gram557_run32.bind (run row30328Orientation.signs 31 0x87656572a0726072b052b271b071a05171b072a0a2b5b1a5a172a072b052b271b071a051a1b071b072a0a2b5b1a5a072b052b271b071a051a1b071b072a0)) = box30328_30_gram557_run64 := by decide +kernel

private theorem box30328_30_gram557_run : box30328_30_gram555_right.bind (run row30328Orientation.signs 95 0x87656572a0726072b052b271b071a05171b072a0a2b5b1a5a172a072b052b271b071a051a1b071b072a0a2b5b1a5a072b052b271b071a051a1b071b072a06372a07292a6a2b5b1a5b052b271b071a051a1b071b072a03270a2b5b1a5a172a072b052b271b071a051a1b071b072a072b571a5a172a072b052b271b071a051a1b065207120721072b5a0b571a5b0a5a1726072b052b271a051a1b07120721072b5a0b571a5b0a5a672a172b052b271a0517120721072b571a5a1b2b2a12150) = box30328_30_gram557_run64 :=
  run_from_eq row30328Orientation.signs 32 63 0x87656572a0726072b052b271b071a05171b072a0a2b5b1a5a172a072b052b271b071a051a1b071b072a0a2b5b1a5a072b052b271b071a051a1b071b072a06372a07292a6a2b5b1a5b052b271b071a051a1b071b072a03270a2b5b1a5a172a072b052b271b071a051a1b071b072a072b571a5a172a072b052b271b071a051a1b065207120721072b5a0b571a5b0a5a1726072b052b271a051a1b07120721072b5a0b571a5b0a5a672a172b052b271a0517120721072b571a5a1b2b2a12150 box30328_30_gram557_run0_eq (run_from_eq row30328Orientation.signs 32 31 0x87656572a0726072b052b271b071a05171b072a0a2b5b1a5a172a072b052b271b071a051a1b071b072a0a2b5b1a5a072b052b271b071a051a1b071b072a06372a07292a6a2b5b1a5b052b271b071a051a1b071b072a03270a2b5b1a5a172a072b052b271b071a051a1b071b072a072b571a5a172a072b052b271b071a051 box30328_30_gram557_run32_eq (box30328_30_gram557_run64_eq))

private def box30328_30_gram557_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram557_run64 0 0 0 7 (63558453405296) false).map Grid.toRows)
private def box30328_30_gram557_left : Option (Grid 12) := box30328_30_gram557_leftRows.map Grid.ofRows
private theorem box30328_30_gram557_left_eq : splitChild? row30328Orientation.signs box30328_30_gram557_run64 0 0 0 7 (63558453405296) false = box30328_30_gram557_left := by decide +kernel

private def box30328_30_gram557_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram557_run64 0 0 0 7 (63558453405296) true).map Grid.toRows)
private def box30328_30_gram557_right : Option (Grid 12) := box30328_30_gram557_rightRows.map Grid.ofRows
private theorem box30328_30_gram557_right_eq : splitChild? row30328Orientation.signs box30328_30_gram557_run64 0 0 0 7 (63558453405296) true = box30328_30_gram557_right := by decide +kernel

private def box30328_30_gram558_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram557_left.bind (run row30328Orientation.signs 32 0x918491649872917261728732643171b097a082a072a06370a270b1703160763081306130321061a963b843b8a8b782b680b692a68673807390a2a6729172a0726072b052a051a6b076b0a1b0b2a072a0ba70b3706370b1703170b31063b8b3a792a6a2b58765867397a2a6726572a3723172a0726072b052b271b071a051a1b071b072a0ba70a670b3706370a2703270b17021707210))).map Grid.toRows)
private def box30328_30_gram558_run0 : Option (Grid 12) := box30328_30_gram558_run0Rows.map Grid.ofRows
private theorem box30328_30_gram558_run0_eq : (box30328_30_gram557_left.bind (run row30328Orientation.signs 32 0x918491649872917261728732643171b097a082a072a06370a270b1703160763081306130321061a963b843b8a8b782b680b692a68673807390a2a6729172a0726072b052a051a6b076b0a1b0b2a072a0ba70b3706370b1703170b31063b8b3a792a6a2b58765867397a2a6726572a3723172a0726072b052b271b071a051a1b071b072a0ba70a670b3706370a2703270b17021707210)) = box30328_30_gram558_run0 := by decide +kernel

private def box30328_30_gram558_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram558_run0.bind (run row30328Orientation.signs 32 0x918491649872917261728732643171b097a082a072a06370a270b1703160763081306130321061a963b843b8a8b782b680b692a68673807390a2a6729172a0726072b052a051a6b076b0a1b0b2a072a0ba70b3706370))).map Grid.toRows)
private def box30328_30_gram558_run32 : Option (Grid 12) := box30328_30_gram558_run32Rows.map Grid.ofRows
private theorem box30328_30_gram558_run32_eq : (box30328_30_gram558_run0.bind (run row30328Orientation.signs 32 0x918491649872917261728732643171b097a082a072a06370a270b1703160763081306130321061a963b843b8a8b782b680b692a68673807390a2a6729172a0726072b052a051a6b076b0a1b0b2a072a0ba70b3706370)) = box30328_30_gram558_run32 := by decide +kernel

private def box30328_30_gram558_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram558_run32.bind (run row30328Orientation.signs 11 0x918491649872917261728732643171b097a082a072a0))).map Grid.toRows)
private def box30328_30_gram558_run64 : Option (Grid 12) := box30328_30_gram558_run64Rows.map Grid.ofRows
private theorem box30328_30_gram558_run64_eq : (box30328_30_gram558_run32.bind (run row30328Orientation.signs 11 0x918491649872917261728732643171b097a082a072a0)) = box30328_30_gram558_run64 := by decide +kernel

private theorem box30328_30_gram558_run : box30328_30_gram557_left.bind (run row30328Orientation.signs 75 0x918491649872917261728732643171b097a082a072a06370a270b1703160763081306130321061a963b843b8a8b782b680b692a68673807390a2a6729172a0726072b052a051a6b076b0a1b0b2a072a0ba70b3706370b1703170b31063b8b3a792a6a2b58765867397a2a6726572a3723172a0726072b052b271b071a051a1b071b072a0ba70a670b3706370a2703270b17021707210) = box30328_30_gram558_run64 :=
  run_from_eq row30328Orientation.signs 32 43 0x918491649872917261728732643171b097a082a072a06370a270b1703160763081306130321061a963b843b8a8b782b680b692a68673807390a2a6729172a0726072b052a051a6b076b0a1b0b2a072a0ba70b3706370b1703170b31063b8b3a792a6a2b58765867397a2a6726572a3723172a0726072b052b271b071a051a1b071b072a0ba70a670b3706370a2703270b17021707210 box30328_30_gram558_run0_eq (run_from_eq row30328Orientation.signs 32 11 0x918491649872917261728732643171b097a082a072a06370a270b1703160763081306130321061a963b843b8a8b782b680b692a68673807390a2a6729172a0726072b052a051a6b076b0a1b0b2a072a0ba70b3706370 box30328_30_gram558_run32_eq (box30328_30_gram558_run64_eq))

def box30328_30_gram558 : Tree 12 := .close 75 0x918491649872917261728732643171b097a082a072a06370a270b1703160763081306130321061a963b843b8a8b782b680b692a68673807390a2a6729172a0726072b052a051a6b076b0a1b0b2a072a0ba70b3706370b1703170b31063b8b3a792a6a2b58765867397a2a6726572a3723172a0726072b052b271b071a051a1b071b072a0ba70a670b3706370a2703270b17021707210
private theorem box30328_30_gram558_checked : box30328_30_gram558.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram557_left = true :=
  Tree.checkToFrom_close_eq box30328_30_gram558_run (by decide +kernel)

private def box30328_30_gram559_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram557_right.bind (run row30328Orientation.signs 32 0x76535382327072607620652063b882b6607386535382607285326532763063b882b686538253653282a0b370b3105310321063b88073a85386533170b310531063b8a8b7b3a782b686733172b370a370637032703170))).map Grid.toRows)
private def box30328_30_gram559_run0 : Option (Grid 12) := box30328_30_gram559_run0Rows.map Grid.ofRows
private theorem box30328_30_gram559_run0_eq : (box30328_30_gram557_right.bind (run row30328Orientation.signs 32 0x76535382327072607620652063b882b6607386535382607285326532763063b882b686538253653282a0b370b3105310321063b88073a85386533170b310531063b8a8b7b3a782b686733172b370a370637032703170)) = box30328_30_gram559_run0 := by decide +kernel

private def box30328_30_gram559_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram559_run0.bind (run row30328Orientation.signs 11 0x76535382327072607620652063b882b6607386535382))).map Grid.toRows)
private def box30328_30_gram559_run32 : Option (Grid 12) := box30328_30_gram559_run32Rows.map Grid.ofRows
private theorem box30328_30_gram559_run32_eq : (box30328_30_gram559_run0.bind (run row30328Orientation.signs 11 0x76535382327072607620652063b882b6607386535382)) = box30328_30_gram559_run32 := by decide +kernel

private theorem box30328_30_gram559_run : box30328_30_gram557_right.bind (run row30328Orientation.signs 43 0x76535382327072607620652063b882b6607386535382607285326532763063b882b686538253653282a0b370b3105310321063b88073a85386533170b310531063b8a8b7b3a782b686733172b370a370637032703170) = box30328_30_gram559_run32 :=
  run_from_eq row30328Orientation.signs 32 11 0x76535382327072607620652063b882b6607386535382607285326532763063b882b686538253653282a0b370b3105310321063b88073a85386533170b310531063b8a8b7b3a782b686733172b370a370637032703170 box30328_30_gram559_run0_eq (box30328_30_gram559_run32_eq)

def box30328_30_gram559 : Tree 12 := .close 43 0x76535382327072607620652063b882b6607386535382607285326532763063b882b686538253653282a0b370b3105310321063b88073a85386533170b310531063b8a8b7b3a782b686733172b370a370637032703170
private theorem box30328_30_gram559_checked : box30328_30_gram559.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram557_right = true :=
  Tree.checkToFrom_close_eq box30328_30_gram559_run (by decide +kernel)

def box30328_30_gram557 : Tree 12 := .split 95 0x87656572a0726072b052b271b071a05171b072a0a2b5b1a5a172a072b052b271b071a051a1b071b072a0a2b5b1a5a072b052b271b071a051a1b071b072a06372a07292a6a2b5b1a5b052b271b071a051a1b071b072a03270a2b5b1a5a172a072b052b271b071a051a1b071b072a072b571a5a172a072b052b271b071a051a1b065207120721072b5a0b571a5b0a5a1726072b052b271a051a1b07120721072b5a0b571a5b0a5a672a172b052b271a0517120721072b571a5a1b2b2a12150 0 7 (63558453405296) box30328_30_gram558 box30328_30_gram559
private theorem box30328_30_gram557_checked : box30328_30_gram557.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram555_right = true :=
  Tree.checkToFrom_split_eq box30328_30_gram557_run box30328_30_gram557_left_eq box30328_30_gram557_right_eq box30328_30_gram558_checked box30328_30_gram559_checked

def box30328_30_gram555 : Tree 12 := .split 5 0x71a572b5a1b5b2a5ba75 0 5 (175832058244277) box30328_30_gram556 box30328_30_gram557
private theorem box30328_30_gram555_checked : box30328_30_gram555.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram554_left = true :=
  Tree.checkToFrom_split_eq box30328_30_gram555_run box30328_30_gram555_left_eq box30328_30_gram555_right_eq box30328_30_gram556_checked box30328_30_gram557_checked

private def box30328_30_gram560_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram554_right.bind (run row30328Orientation.signs 32 0xa8b7a3b782b68673b3706370b31063b881b731b7b1a587658673807397a26572a0726072b052b071a05171b072a0ba706370b31092a6a2b5b1a5b275a1758765657263723172b052b271b071a051a6b071b072a03270a2b5b1a5b275a175a0726072b052b271b071a05171b072a02170a2b572b5b1a571a5b275a175a072b052b271b071a051a1b071b072a072b5a072b052b071a051a1b0b2a072a071a5a072b052b071a0517210a1b7b0a772b571a5a0517120a1b7b2a672b5a6727120b2a672b5a6727210b2a672a672b571a57120a6b7b2a6a6b572b5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_30_gram560_run0 : Option (Grid 12) := box30328_30_gram560_run0Rows.map Grid.ofRows
private theorem box30328_30_gram560_run0_eq : (box30328_30_gram554_right.bind (run row30328Orientation.signs 32 0xa8b7a3b782b68673b3706370b31063b881b731b7b1a587658673807397a26572a0726072b052b071a05171b072a0ba706370b31092a6a2b5b1a5b275a1758765657263723172b052b271b071a051a6b071b072a03270a2b5b1a5b275a175a0726072b052b271b071a05171b072a02170a2b572b5b1a571a5b275a175a072b052b271b071a051a1b071b072a072b5a072b052b071a051a1b0b2a072a071a5a072b052b071a0517210a1b7b0a772b571a5a0517120a1b7b2a672b5a6727120b2a672b5a6727210b2a672a672b571a57120a6b7b2a6a6b572b5a1b5b2a5ba75)) = box30328_30_gram560_run0 := by decide +kernel

private def box30328_30_gram560_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram560_run0.bind (run row30328Orientation.signs 32 0xa8b7a3b782b68673b3706370b31063b881b731b7b1a587658673807397a26572a0726072b052b071a05171b072a0ba706370b31092a6a2b5b1a5b275a1758765657263723172b052b271b071a051a6b071b072a03270a2b5b1a5b275a175a0726072b052b271b071a05171b072a02170a2b572b5b1a571a5b275a175a072b052b271b071a051a1b071b072a072b5a072b052b071a051a1b0b2a072a071a5))).map Grid.toRows)
private def box30328_30_gram560_run32 : Option (Grid 12) := box30328_30_gram560_run32Rows.map Grid.ofRows
private theorem box30328_30_gram560_run32_eq : (box30328_30_gram560_run0.bind (run row30328Orientation.signs 32 0xa8b7a3b782b68673b3706370b31063b881b731b7b1a587658673807397a26572a0726072b052b071a05171b072a0ba706370b31092a6a2b5b1a5b275a1758765657263723172b052b271b071a051a6b071b072a03270a2b5b1a5b275a175a0726072b052b271b071a05171b072a02170a2b572b5b1a571a5b275a175a072b052b271b071a051a1b071b072a072b5a072b052b071a051a1b0b2a072a071a5)) = box30328_30_gram560_run32 := by decide +kernel

private def box30328_30_gram560_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram560_run32.bind (run row30328Orientation.signs 32 0xa8b7a3b782b68673b3706370b31063b881b731b7b1a587658673807397a26572a0726072b052b071a05171b072a0ba706370b31092a6a2b5b1a5b275a1758765657263723172b052b271b071a051a6b071b072a03270a2b5b1a5b275a175))).map Grid.toRows)
private def box30328_30_gram560_run64 : Option (Grid 12) := box30328_30_gram560_run64Rows.map Grid.ofRows
private theorem box30328_30_gram560_run64_eq : (box30328_30_gram560_run32.bind (run row30328Orientation.signs 32 0xa8b7a3b782b68673b3706370b31063b881b731b7b1a587658673807397a26572a0726072b052b071a05171b072a0ba706370b31092a6a2b5b1a5b275a1758765657263723172b052b271b071a051a6b071b072a03270a2b5b1a5b275a175)) = box30328_30_gram560_run64 := by decide +kernel

private def box30328_30_gram560_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram560_run64.bind (run row30328Orientation.signs 15 0xa8b7a3b782b68673b3706370b31063b881b731b7b1a587658673807397a2))).map Grid.toRows)
private def box30328_30_gram560_run96 : Option (Grid 12) := box30328_30_gram560_run96Rows.map Grid.ofRows
private theorem box30328_30_gram560_run96_eq : (box30328_30_gram560_run64.bind (run row30328Orientation.signs 15 0xa8b7a3b782b68673b3706370b31063b881b731b7b1a587658673807397a2)) = box30328_30_gram560_run96 := by decide +kernel

private theorem box30328_30_gram560_run : box30328_30_gram554_right.bind (run row30328Orientation.signs 111 0xa8b7a3b782b68673b3706370b31063b881b731b7b1a587658673807397a26572a0726072b052b071a05171b072a0ba706370b31092a6a2b5b1a5b275a1758765657263723172b052b271b071a051a6b071b072a03270a2b5b1a5b275a175a0726072b052b271b071a05171b072a02170a2b572b5b1a571a5b275a175a072b052b271b071a051a1b071b072a072b5a072b052b071a051a1b0b2a072a071a5a072b052b071a0517210a1b7b0a772b571a5a0517120a1b7b2a672b5a6727120b2a672b5a6727210b2a672a672b571a57120a6b7b2a6a6b572b5a1b5b2a5ba75) = box30328_30_gram560_run96 :=
  run_from_eq row30328Orientation.signs 32 79 0xa8b7a3b782b68673b3706370b31063b881b731b7b1a587658673807397a26572a0726072b052b071a05171b072a0ba706370b31092a6a2b5b1a5b275a1758765657263723172b052b271b071a051a6b071b072a03270a2b5b1a5b275a175a0726072b052b271b071a05171b072a02170a2b572b5b1a571a5b275a175a072b052b271b071a051a1b071b072a072b5a072b052b071a051a1b0b2a072a071a5a072b052b071a0517210a1b7b0a772b571a5a0517120a1b7b2a672b5a6727120b2a672b5a6727210b2a672a672b571a57120a6b7b2a6a6b572b5a1b5b2a5ba75 box30328_30_gram560_run0_eq (run_from_eq row30328Orientation.signs 32 47 0xa8b7a3b782b68673b3706370b31063b881b731b7b1a587658673807397a26572a0726072b052b071a05171b072a0ba706370b31092a6a2b5b1a5b275a1758765657263723172b052b271b071a051a6b071b072a03270a2b5b1a5b275a175a0726072b052b271b071a05171b072a02170a2b572b5b1a571a5b275a175a072b052b271b071a051a1b071b072a072b5a072b052b071a051a1b0b2a072a071a5 box30328_30_gram560_run32_eq (run_from_eq row30328Orientation.signs 32 15 0xa8b7a3b782b68673b3706370b31063b881b731b7b1a587658673807397a26572a0726072b052b071a05171b072a0ba706370b31092a6a2b5b1a5b275a1758765657263723172b052b271b071a051a6b071b072a03270a2b5b1a5b275a175 box30328_30_gram560_run64_eq (box30328_30_gram560_run96_eq)))

private def box30328_30_gram560_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram560_run96 0 0 0 5 (175832058244277) false).map Grid.toRows)
private def box30328_30_gram560_left : Option (Grid 12) := box30328_30_gram560_leftRows.map Grid.ofRows
private theorem box30328_30_gram560_left_eq : splitChild? row30328Orientation.signs box30328_30_gram560_run96 0 0 0 5 (175832058244277) false = box30328_30_gram560_left := by decide +kernel

private def box30328_30_gram560_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram560_run96 0 0 0 5 (175832058244277) true).map Grid.toRows)
private def box30328_30_gram560_right : Option (Grid 12) := box30328_30_gram560_rightRows.map Grid.ofRows
private theorem box30328_30_gram560_right_eq : splitChild? row30328Orientation.signs box30328_30_gram560_run96 0 0 0 5 (175832058244277) true = box30328_30_gram560_right := by decide +kernel

private def box30328_30_gram561_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram560_left.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_30_gram561_run0 : Option (Grid 12) := box30328_30_gram561_run0Rows.map Grid.ofRows
private theorem box30328_30_gram561_run0_eq : (box30328_30_gram560_left.bind (run row30328Orientation.signs 1 0x7150)) = box30328_30_gram561_run0 := by decide +kernel

private theorem box30328_30_gram561_run : box30328_30_gram560_left.bind (run row30328Orientation.signs 1 0x7150) = box30328_30_gram561_run0 :=
  box30328_30_gram561_run0_eq

def box30328_30_gram561 : Tree 12 := .close 1 0x7150
private theorem box30328_30_gram561_checked : box30328_30_gram561.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram560_left = true :=
  Tree.checkToFrom_close_eq box30328_30_gram561_run (by decide +kernel)

private def box30328_30_gram562_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram560_right.bind (run row30328Orientation.signs 9 0x9184987291728172873282a072a032a02150))).map Grid.toRows)
private def box30328_30_gram562_run0 : Option (Grid 12) := box30328_30_gram562_run0Rows.map Grid.ofRows
private theorem box30328_30_gram562_run0_eq : (box30328_30_gram560_right.bind (run row30328Orientation.signs 9 0x9184987291728172873282a072a032a02150)) = box30328_30_gram562_run0 := by decide +kernel

private theorem box30328_30_gram562_run : box30328_30_gram560_right.bind (run row30328Orientation.signs 9 0x9184987291728172873282a072a032a02150) = box30328_30_gram562_run0 :=
  box30328_30_gram562_run0_eq

def box30328_30_gram562 : Tree 12 := .close 9 0x9184987291728172873282a072a032a02150
private theorem box30328_30_gram562_checked : box30328_30_gram562.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram560_right = true :=
  Tree.checkToFrom_close_eq box30328_30_gram562_run (by decide +kernel)

def box30328_30_gram560 : Tree 12 := .split 111 0xa8b7a3b782b68673b3706370b31063b881b731b7b1a587658673807397a26572a0726072b052b071a05171b072a0ba706370b31092a6a2b5b1a5b275a1758765657263723172b052b271b071a051a6b071b072a03270a2b5b1a5b275a175a0726072b052b271b071a05171b072a02170a2b572b5b1a571a5b275a175a072b052b271b071a051a1b071b072a072b5a072b052b071a051a1b0b2a072a071a5a072b052b071a0517210a1b7b0a772b571a5a0517120a1b7b2a672b5a6727120b2a672b5a6727210b2a672a672b571a57120a6b7b2a6a6b572b5a1b5b2a5ba75 0 5 (175832058244277) box30328_30_gram561 box30328_30_gram562
private theorem box30328_30_gram560_checked : box30328_30_gram560.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram554_right = true :=
  Tree.checkToFrom_split_eq box30328_30_gram560_run box30328_30_gram560_left_eq box30328_30_gram560_right_eq box30328_30_gram561_checked box30328_30_gram562_checked

def box30328_30_gram554 : Tree 12 := .split 0 0x0 5 7 (-150019060492472) box30328_30_gram555 box30328_30_gram560
private theorem box30328_30_gram554_checked : box30328_30_gram554.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram550_right = true :=
  Tree.checkToFrom_split_eq box30328_30_gram554_run box30328_30_gram554_left_eq box30328_30_gram554_right_eq box30328_30_gram555_checked box30328_30_gram560_checked

def box30328_30_gram550 : Tree 12 := .split 1 0x2150 0 7 (52331092921398) box30328_30_gram551 box30328_30_gram554
theorem box30328_30_gram550_checked : box30328_30_gram550.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram549_left = true :=
  Tree.checkToFrom_split_eq box30328_30_gram550_run box30328_30_gram550_left_eq box30328_30_gram550_right_eq box30328_30_gram551_checked box30328_30_gram554_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
