module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box26.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box26.Bounds

/-! # Gram checks for row 30328 on coherence interval 26

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box30328_26_gram304_run : box30328_26_gram266_right.bind (run row30328Orientation.signs 0 0x0) = box30328_26_gram266_right :=
  run_from_zero row30328Orientation.signs 0 box30328_26_gram266_right

private def box30328_26_gram304_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram266_right 0 0 5 7 (-188398786697939) false).map Grid.toRows)
private def box30328_26_gram304_left : Option (Grid 12) := box30328_26_gram304_leftRows.map Grid.ofRows
private theorem box30328_26_gram304_left_eq : splitChild? row30328Orientation.signs box30328_26_gram266_right 0 0 5 7 (-188398786697939) false = box30328_26_gram304_left := by decide +kernel

private def box30328_26_gram304_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram266_right 0 0 5 7 (-188398786697939) true).map Grid.toRows)
private def box30328_26_gram304_right : Option (Grid 12) := box30328_26_gram304_rightRows.map Grid.ofRows
private theorem box30328_26_gram304_right_eq : splitChild? row30328Orientation.signs box30328_26_gram266_right 0 0 5 7 (-188398786697939) true = box30328_26_gram304_right := by decide +kernel

private def box30328_26_gram305_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram304_left.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_26_gram305_run0 : Option (Grid 12) := box30328_26_gram305_run0Rows.map Grid.ofRows
private theorem box30328_26_gram305_run0_eq : (box30328_26_gram304_left.bind (run row30328Orientation.signs 1 0x7150)) = box30328_26_gram305_run0 := by decide +kernel

private theorem box30328_26_gram305_run : box30328_26_gram304_left.bind (run row30328Orientation.signs 1 0x7150) = box30328_26_gram305_run0 :=
  box30328_26_gram305_run0_eq

def box30328_26_gram305 : Tree 12 := .close 1 0x7150
private theorem box30328_26_gram305_checked : box30328_26_gram305.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram304_left = true :=
  Tree.checkToFrom_close_eq box30328_26_gram305_run (by decide +kernel)

private def box30328_26_gram306_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram304_right.bind (run row30328Orientation.signs 32 0x72b571a5a1b0b2a0a0b5b0a5b052a051a1b0b2a0b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b5b2a5ba75))).map Grid.toRows)
private def box30328_26_gram306_run0 : Option (Grid 12) := box30328_26_gram306_run0Rows.map Grid.ofRows
private theorem box30328_26_gram306_run0_eq : (box30328_26_gram304_right.bind (run row30328Orientation.signs 32 0x72b571a5a1b0b2a0a0b5b0a5b052a051a1b0b2a0b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b5b2a5ba75)) = box30328_26_gram306_run0 := by decide +kernel

private def box30328_26_gram306_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram306_run0.bind (run row30328Orientation.signs 1 0x72b5))).map Grid.toRows)
private def box30328_26_gram306_run32 : Option (Grid 12) := box30328_26_gram306_run32Rows.map Grid.ofRows
private theorem box30328_26_gram306_run32_eq : (box30328_26_gram306_run0.bind (run row30328Orientation.signs 1 0x72b5)) = box30328_26_gram306_run32 := by decide +kernel

private theorem box30328_26_gram306_run : box30328_26_gram304_right.bind (run row30328Orientation.signs 33 0x72b571a5a1b0b2a0a0b5b0a5b052a051a1b0b2a0b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b5b2a5ba75) = box30328_26_gram306_run32 :=
  run_from_eq row30328Orientation.signs 32 1 0x72b571a5a1b0b2a0a0b5b0a5b052a051a1b0b2a0b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b5b2a5ba75 box30328_26_gram306_run0_eq (box30328_26_gram306_run32_eq)

private def box30328_26_gram306_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram306_run32 0 0 0 7 (106910469005980) false).map Grid.toRows)
private def box30328_26_gram306_left : Option (Grid 12) := box30328_26_gram306_leftRows.map Grid.ofRows
private theorem box30328_26_gram306_left_eq : splitChild? row30328Orientation.signs box30328_26_gram306_run32 0 0 0 7 (106910469005980) false = box30328_26_gram306_left := by decide +kernel

private def box30328_26_gram306_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram306_run32 0 0 0 7 (106910469005980) true).map Grid.toRows)
private def box30328_26_gram306_right : Option (Grid 12) := box30328_26_gram306_rightRows.map Grid.ofRows
private theorem box30328_26_gram306_right_eq : splitChild? row30328Orientation.signs box30328_26_gram306_run32 0 0 0 7 (106910469005980) true = box30328_26_gram306_right := by decide +kernel

private theorem box30328_26_gram307_run : box30328_26_gram306_left.bind (run row30328Orientation.signs 0 0x0) = box30328_26_gram306_left :=
  run_from_zero row30328Orientation.signs 0 box30328_26_gram306_left

private def box30328_26_gram307_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram306_left 0 0 0 5 (152183712950925) false).map Grid.toRows)
private def box30328_26_gram307_left : Option (Grid 12) := box30328_26_gram307_leftRows.map Grid.ofRows
private theorem box30328_26_gram307_left_eq : splitChild? row30328Orientation.signs box30328_26_gram306_left 0 0 0 5 (152183712950925) false = box30328_26_gram307_left := by decide +kernel

private def box30328_26_gram307_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram306_left 0 0 0 5 (152183712950925) true).map Grid.toRows)
private def box30328_26_gram307_right : Option (Grid 12) := box30328_26_gram307_rightRows.map Grid.ofRows
private theorem box30328_26_gram307_right_eq : splitChild? row30328Orientation.signs box30328_26_gram306_left 0 0 0 5 (152183712950925) true = box30328_26_gram307_right := by decide +kernel

private def box30328_26_gram308_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram307_left.bind (run row30328Orientation.signs 11 0xb37071b0b3a032a0a3703120a0b5b0a5b052a0512150))).map Grid.toRows)
private def box30328_26_gram308_run0 : Option (Grid 12) := box30328_26_gram308_run0Rows.map Grid.ofRows
private theorem box30328_26_gram308_run0_eq : (box30328_26_gram307_left.bind (run row30328Orientation.signs 11 0xb37071b0b3a032a0a3703120a0b5b0a5b052a0512150)) = box30328_26_gram308_run0 := by decide +kernel

private theorem box30328_26_gram308_run : box30328_26_gram307_left.bind (run row30328Orientation.signs 11 0xb37071b0b3a032a0a3703120a0b5b0a5b052a0512150) = box30328_26_gram308_run0 :=
  box30328_26_gram308_run0_eq

private def box30328_26_gram308_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram308_run0 0 0 5 7 (-178210546105856) false).map Grid.toRows)
private def box30328_26_gram308_left : Option (Grid 12) := box30328_26_gram308_leftRows.map Grid.ofRows
private theorem box30328_26_gram308_left_eq : splitChild? row30328Orientation.signs box30328_26_gram308_run0 0 0 5 7 (-178210546105856) false = box30328_26_gram308_left := by decide +kernel

private def box30328_26_gram308_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram308_run0 0 0 5 7 (-178210546105856) true).map Grid.toRows)
private def box30328_26_gram308_right : Option (Grid 12) := box30328_26_gram308_rightRows.map Grid.ofRows
private theorem box30328_26_gram308_right_eq : splitChild? row30328Orientation.signs box30328_26_gram308_run0 0 0 5 7 (-178210546105856) true = box30328_26_gram308_right := by decide +kernel

private def box30328_26_gram309_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram308_left.bind (run row30328Orientation.signs 32 0x8073805287b08570873082768653538280528732653263b882b6865382536372653265b065a0321063b8a6b086a0531053b76072a8b0b3703170823031b7a8b572b5a0b571a5b0a5ba758073a8538753a672537072507150))).map Grid.toRows)
private def box30328_26_gram309_run0 : Option (Grid 12) := box30328_26_gram309_run0Rows.map Grid.ofRows
private theorem box30328_26_gram309_run0_eq : (box30328_26_gram308_left.bind (run row30328Orientation.signs 32 0x8073805287b08570873082768653538280528732653263b882b6865382536372653265b065a0321063b8a6b086a0531053b76072a8b0b3703170823031b7a8b572b5a0b571a5b0a5ba758073a8538753a672537072507150)) = box30328_26_gram309_run0 := by decide +kernel

private def box30328_26_gram309_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram309_run0.bind (run row30328Orientation.signs 12 0x8073805287b08570873082768653538280528732653263b8))).map Grid.toRows)
private def box30328_26_gram309_run32 : Option (Grid 12) := box30328_26_gram309_run32Rows.map Grid.ofRows
private theorem box30328_26_gram309_run32_eq : (box30328_26_gram309_run0.bind (run row30328Orientation.signs 12 0x8073805287b08570873082768653538280528732653263b8)) = box30328_26_gram309_run32 := by decide +kernel

private theorem box30328_26_gram309_run : box30328_26_gram308_left.bind (run row30328Orientation.signs 44 0x8073805287b08570873082768653538280528732653263b882b6865382536372653265b065a0321063b8a6b086a0531053b76072a8b0b3703170823031b7a8b572b5a0b571a5b0a5ba758073a8538753a672537072507150) = box30328_26_gram309_run32 :=
  run_from_eq row30328Orientation.signs 32 12 0x8073805287b08570873082768653538280528732653263b882b6865382536372653265b065a0321063b8a6b086a0531053b76072a8b0b3703170823031b7a8b572b5a0b571a5b0a5ba758073a8538753a672537072507150 box30328_26_gram309_run0_eq (box30328_26_gram309_run32_eq)

def box30328_26_gram309 : Tree 12 := .close 44 0x8073805287b08570873082768653538280528732653263b882b6865382536372653265b065a0321063b8a6b086a0531053b76072a8b0b3703170823031b7a8b572b5a0b571a5b0a5ba758073a8538753a672537072507150
private theorem box30328_26_gram309_checked : box30328_26_gram309.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram308_left = true :=
  Tree.checkToFrom_close_eq box30328_26_gram309_run (by decide +kernel)

private def box30328_26_gram310_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram308_right.bind (run row30328Orientation.signs 32 0x832032108276327631a5768563857285867565838073726382535382a37287628052873285326370652063b860b882b6807386536372607287628052653272a063b882b6a2538253a1b086a0823053103210a3b753b7b1a58073a8538753a67263726072a1b072a0b3703170a3b753b731b7a8b572b5a0b571a5b0a5ba75))).map Grid.toRows)
private def box30328_26_gram310_run0 : Option (Grid 12) := box30328_26_gram310_run0Rows.map Grid.ofRows
private theorem box30328_26_gram310_run0_eq : (box30328_26_gram308_right.bind (run row30328Orientation.signs 32 0x832032108276327631a5768563857285867565838073726382535382a37287628052873285326370652063b860b882b6807386536372607287628052653272a063b882b6a2538253a1b086a0823053103210a3b753b7b1a58073a8538753a67263726072a1b072a0b3703170a3b753b731b7a8b572b5a0b571a5b0a5ba75)) = box30328_26_gram310_run0 := by decide +kernel

private def box30328_26_gram310_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram310_run0.bind (run row30328Orientation.signs 31 0x832032108276327631a5768563857285867565838073726382535382a37287628052873285326370652063b860b882b68073865363726072876280526532))).map Grid.toRows)
private def box30328_26_gram310_run32 : Option (Grid 12) := box30328_26_gram310_run32Rows.map Grid.ofRows
private theorem box30328_26_gram310_run32_eq : (box30328_26_gram310_run0.bind (run row30328Orientation.signs 31 0x832032108276327631a5768563857285867565838073726382535382a37287628052873285326370652063b860b882b68073865363726072876280526532)) = box30328_26_gram310_run32 := by decide +kernel

private theorem box30328_26_gram310_run : box30328_26_gram308_right.bind (run row30328Orientation.signs 63 0x832032108276327631a5768563857285867565838073726382535382a37287628052873285326370652063b860b882b6807386536372607287628052653272a063b882b6a2538253a1b086a0823053103210a3b753b7b1a58073a8538753a67263726072a1b072a0b3703170a3b753b731b7a8b572b5a0b571a5b0a5ba75) = box30328_26_gram310_run32 :=
  run_from_eq row30328Orientation.signs 32 31 0x832032108276327631a5768563857285867565838073726382535382a37287628052873285326370652063b860b882b6807386536372607287628052653272a063b882b6a2538253a1b086a0823053103210a3b753b7b1a58073a8538753a67263726072a1b072a0b3703170a3b753b731b7a8b572b5a0b571a5b0a5ba75 box30328_26_gram310_run0_eq (box30328_26_gram310_run32_eq)

def box30328_26_gram310 : Tree 12 := .close 63 0x832032108276327631a5768563857285867565838073726382535382a37287628052873285326370652063b860b882b6807386536372607287628052653272a063b882b6a2538253a1b086a0823053103210a3b753b7b1a58073a8538753a67263726072a1b072a0b3703170a3b753b731b7a8b572b5a0b571a5b0a5ba75
private theorem box30328_26_gram310_checked : box30328_26_gram310.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram308_right = true :=
  Tree.checkToFrom_close_eq box30328_26_gram310_run (by decide +kernel)

def box30328_26_gram308 : Tree 12 := .split 11 0xb37071b0b3a032a0a3703120a0b5b0a5b052a0512150 5 7 (-178210546105856) box30328_26_gram309 box30328_26_gram310
private theorem box30328_26_gram308_checked : box30328_26_gram308.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram307_left = true :=
  Tree.checkToFrom_split_eq box30328_26_gram308_run box30328_26_gram308_left_eq box30328_26_gram308_right_eq box30328_26_gram309_checked box30328_26_gram310_checked

private def box30328_26_gram311_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram307_right.bind (run row30328Orientation.signs 15 0xa3708230a8b7a0b580738753a6726072b052a05153703270725071502150))).map Grid.toRows)
private def box30328_26_gram311_run0 : Option (Grid 12) := box30328_26_gram311_run0Rows.map Grid.ofRows
private theorem box30328_26_gram311_run0_eq : (box30328_26_gram307_right.bind (run row30328Orientation.signs 15 0xa3708230a8b7a0b580738753a6726072b052a05153703270725071502150)) = box30328_26_gram311_run0 := by decide +kernel

private theorem box30328_26_gram311_run : box30328_26_gram307_right.bind (run row30328Orientation.signs 15 0xa3708230a8b7a0b580738753a6726072b052a05153703270725071502150) = box30328_26_gram311_run0 :=
  box30328_26_gram311_run0_eq

private def box30328_26_gram311_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram311_run0 0 0 5 7 (-178210546105856) false).map Grid.toRows)
private def box30328_26_gram311_left : Option (Grid 12) := box30328_26_gram311_leftRows.map Grid.ofRows
private theorem box30328_26_gram311_left_eq : splitChild? row30328Orientation.signs box30328_26_gram311_run0 0 0 5 7 (-178210546105856) false = box30328_26_gram311_left := by decide +kernel

private def box30328_26_gram311_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram311_run0 0 0 5 7 (-178210546105856) true).map Grid.toRows)
private def box30328_26_gram311_right : Option (Grid 12) := box30328_26_gram311_rightRows.map Grid.ofRows
private theorem box30328_26_gram311_right_eq : splitChild? row30328Orientation.signs box30328_26_gram311_run0 0 0 5 7 (-178210546105856) true = box30328_26_gram311_right := by decide +kernel

private def box30328_26_gram312_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram311_left.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_26_gram312_run0 : Option (Grid 12) := box30328_26_gram312_run0Rows.map Grid.ofRows
private theorem box30328_26_gram312_run0_eq : (box30328_26_gram311_left.bind (run row30328Orientation.signs 1 0x7150)) = box30328_26_gram312_run0 := by decide +kernel

private theorem box30328_26_gram312_run : box30328_26_gram311_left.bind (run row30328Orientation.signs 1 0x7150) = box30328_26_gram312_run0 :=
  box30328_26_gram312_run0_eq

def box30328_26_gram312 : Tree 12 := .close 1 0x7150
private theorem box30328_26_gram312_checked : box30328_26_gram312.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram311_left = true :=
  Tree.checkToFrom_close_eq box30328_26_gram312_run (by decide +kernel)

private def box30328_26_gram313_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram311_right.bind (run row30328Orientation.signs 32 0x80738052853287b082b6805286b0867087305310321082b6b0a58052605286a0317082b68253a672657231726072b052a051a8b0a1b086a0b2a0327072b5a0b571a5b0a5ba758073a85387535370))).map Grid.toRows)
private def box30328_26_gram313_run0 : Option (Grid 12) := box30328_26_gram313_run0Rows.map Grid.ofRows
private theorem box30328_26_gram313_run0_eq : (box30328_26_gram311_right.bind (run row30328Orientation.signs 32 0x80738052853287b082b6805286b0867087305310321082b6b0a58052605286a0317082b68253a672657231726072b052a051a8b0a1b086a0b2a0327072b5a0b571a5b0a5ba758073a85387535370)) = box30328_26_gram313_run0 := by decide +kernel

private def box30328_26_gram313_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram313_run0.bind (run row30328Orientation.signs 7 0x80738052853287b082b6805286b0))).map Grid.toRows)
private def box30328_26_gram313_run32 : Option (Grid 12) := box30328_26_gram313_run32Rows.map Grid.ofRows
private theorem box30328_26_gram313_run32_eq : (box30328_26_gram313_run0.bind (run row30328Orientation.signs 7 0x80738052853287b082b6805286b0)) = box30328_26_gram313_run32 := by decide +kernel

private theorem box30328_26_gram313_run : box30328_26_gram311_right.bind (run row30328Orientation.signs 39 0x80738052853287b082b6805286b0867087305310321082b6b0a58052605286a0317082b68253a672657231726072b052a051a8b0a1b086a0b2a0327072b5a0b571a5b0a5ba758073a85387535370) = box30328_26_gram313_run32 :=
  run_from_eq row30328Orientation.signs 32 7 0x80738052853287b082b6805286b0867087305310321082b6b0a58052605286a0317082b68253a672657231726072b052a051a8b0a1b086a0b2a0327072b5a0b571a5b0a5ba758073a85387535370 box30328_26_gram313_run0_eq (box30328_26_gram313_run32_eq)

def box30328_26_gram313 : Tree 12 := .close 39 0x80738052853287b082b6805286b0867087305310321082b6b0a58052605286a0317082b68253a672657231726072b052a051a8b0a1b086a0b2a0327072b5a0b571a5b0a5ba758073a85387535370
private theorem box30328_26_gram313_checked : box30328_26_gram313.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram311_right = true :=
  Tree.checkToFrom_close_eq box30328_26_gram313_run (by decide +kernel)

def box30328_26_gram311 : Tree 12 := .split 15 0xa3708230a8b7a0b580738753a6726072b052a05153703270725071502150 5 7 (-178210546105856) box30328_26_gram312 box30328_26_gram313
private theorem box30328_26_gram311_checked : box30328_26_gram311.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram307_right = true :=
  Tree.checkToFrom_split_eq box30328_26_gram311_run box30328_26_gram311_left_eq box30328_26_gram311_right_eq box30328_26_gram312_checked box30328_26_gram313_checked

def box30328_26_gram307 : Tree 12 := .split 0 0x0 0 5 (152183712950925) box30328_26_gram308 box30328_26_gram311
private theorem box30328_26_gram307_checked : box30328_26_gram307.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram306_left = true :=
  Tree.checkToFrom_split_eq box30328_26_gram307_run box30328_26_gram307_left_eq box30328_26_gram307_right_eq box30328_26_gram308_checked box30328_26_gram311_checked

private def box30328_26_gram314_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram306_right.bind (run row30328Orientation.signs 5 0x60526572637232707230))).map Grid.toRows)
private def box30328_26_gram314_run0 : Option (Grid 12) := box30328_26_gram314_run0Rows.map Grid.ofRows
private theorem box30328_26_gram314_run0_eq : (box30328_26_gram306_right.bind (run row30328Orientation.signs 5 0x60526572637232707230)) = box30328_26_gram314_run0 := by decide +kernel

private theorem box30328_26_gram314_run : box30328_26_gram306_right.bind (run row30328Orientation.signs 5 0x60526572637232707230) = box30328_26_gram314_run0 :=
  box30328_26_gram314_run0_eq

private def box30328_26_gram314_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram314_run0 0 0 0 5 (152183712950925) false).map Grid.toRows)
private def box30328_26_gram314_left : Option (Grid 12) := box30328_26_gram314_leftRows.map Grid.ofRows
private theorem box30328_26_gram314_left_eq : splitChild? row30328Orientation.signs box30328_26_gram314_run0 0 0 0 5 (152183712950925) false = box30328_26_gram314_left := by decide +kernel

private def box30328_26_gram314_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram314_run0 0 0 0 5 (152183712950925) true).map Grid.toRows)
private def box30328_26_gram314_right : Option (Grid 12) := box30328_26_gram314_rightRows.map Grid.ofRows
private theorem box30328_26_gram314_right_eq : splitChild? row30328Orientation.signs box30328_26_gram314_run0 0 0 0 5 (152183712950925) true = box30328_26_gram314_right := by decide +kernel

private def box30328_26_gram315_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram314_left.bind (run row30328Orientation.signs 32 0x63b8867363b88673317232a063b88673a37263b8867363b8867363b8867332a063b8867363b8867363b8867363b88673b370637063b8605286a0b3a03120a8b7a0b5b0a58073a8538753a6726572a372b052a05153703270725071502150))).map Grid.toRows)
private def box30328_26_gram315_run0 : Option (Grid 12) := box30328_26_gram315_run0Rows.map Grid.ofRows
private theorem box30328_26_gram315_run0_eq : (box30328_26_gram314_left.bind (run row30328Orientation.signs 32 0x63b8867363b88673317232a063b88673a37263b8867363b8867363b8867332a063b8867363b8867363b8867363b88673b370637063b8605286a0b3a03120a8b7a0b5b0a58073a8538753a6726572a372b052a05153703270725071502150)) = box30328_26_gram315_run0 := by decide +kernel

private def box30328_26_gram315_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram315_run0.bind (run row30328Orientation.signs 15 0x63b8867363b88673317232a063b88673a37263b8867363b8867363b88673))).map Grid.toRows)
private def box30328_26_gram315_run32 : Option (Grid 12) := box30328_26_gram315_run32Rows.map Grid.ofRows
private theorem box30328_26_gram315_run32_eq : (box30328_26_gram315_run0.bind (run row30328Orientation.signs 15 0x63b8867363b88673317232a063b88673a37263b8867363b8867363b88673)) = box30328_26_gram315_run32 := by decide +kernel

private theorem box30328_26_gram315_run : box30328_26_gram314_left.bind (run row30328Orientation.signs 47 0x63b8867363b88673317232a063b88673a37263b8867363b8867363b8867332a063b8867363b8867363b8867363b88673b370637063b8605286a0b3a03120a8b7a0b5b0a58073a8538753a6726572a372b052a05153703270725071502150) = box30328_26_gram315_run32 :=
  run_from_eq row30328Orientation.signs 32 15 0x63b8867363b88673317232a063b88673a37263b8867363b8867363b8867332a063b8867363b8867363b8867363b88673b370637063b8605286a0b3a03120a8b7a0b5b0a58073a8538753a6726572a372b052a05153703270725071502150 box30328_26_gram315_run0_eq (box30328_26_gram315_run32_eq)

private def box30328_26_gram315_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram315_run32 0 0 5 7 (-178210546105856) false).map Grid.toRows)
private def box30328_26_gram315_left : Option (Grid 12) := box30328_26_gram315_leftRows.map Grid.ofRows
private theorem box30328_26_gram315_left_eq : splitChild? row30328Orientation.signs box30328_26_gram315_run32 0 0 5 7 (-178210546105856) false = box30328_26_gram315_left := by decide +kernel

private def box30328_26_gram315_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram315_run32 0 0 5 7 (-178210546105856) true).map Grid.toRows)
private def box30328_26_gram315_right : Option (Grid 12) := box30328_26_gram315_rightRows.map Grid.ofRows
private theorem box30328_26_gram315_right_eq : splitChild? row30328Orientation.signs box30328_26_gram315_run32 0 0 5 7 (-178210546105856) true = box30328_26_gram315_right := by decide +kernel

private def box30328_26_gram316_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram315_left.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_26_gram316_run0 : Option (Grid 12) := box30328_26_gram316_run0Rows.map Grid.ofRows
private theorem box30328_26_gram316_run0_eq : (box30328_26_gram315_left.bind (run row30328Orientation.signs 1 0x7150)) = box30328_26_gram316_run0 := by decide +kernel

private theorem box30328_26_gram316_run : box30328_26_gram315_left.bind (run row30328Orientation.signs 1 0x7150) = box30328_26_gram316_run0 :=
  box30328_26_gram316_run0_eq

def box30328_26_gram316 : Tree 12 := .close 1 0x7150
private theorem box30328_26_gram316_checked : box30328_26_gram316.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram315_left = true :=
  Tree.checkToFrom_close_eq box30328_26_gram316_run (by decide +kernel)

private def box30328_26_gram317_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram315_right.bind (run row30328Orientation.signs 28 0x506265836073538263705310321063b882b66073865382536052653265a032a03170823063b8a3b7a0b571a5ba7586738073875365725370))).map Grid.toRows)
private def box30328_26_gram317_run0 : Option (Grid 12) := box30328_26_gram317_run0Rows.map Grid.ofRows
private theorem box30328_26_gram317_run0_eq : (box30328_26_gram315_right.bind (run row30328Orientation.signs 28 0x506265836073538263705310321063b882b66073865382536052653265a032a03170823063b8a3b7a0b571a5ba7586738073875365725370)) = box30328_26_gram317_run0 := by decide +kernel

private theorem box30328_26_gram317_run : box30328_26_gram315_right.bind (run row30328Orientation.signs 28 0x506265836073538263705310321063b882b66073865382536052653265a032a03170823063b8a3b7a0b571a5ba7586738073875365725370) = box30328_26_gram317_run0 :=
  box30328_26_gram317_run0_eq

def box30328_26_gram317 : Tree 12 := .close 28 0x506265836073538263705310321063b882b66073865382536052653265a032a03170823063b8a3b7a0b571a5ba7586738073875365725370
private theorem box30328_26_gram317_checked : box30328_26_gram317.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram315_right = true :=
  Tree.checkToFrom_close_eq box30328_26_gram317_run (by decide +kernel)

def box30328_26_gram315 : Tree 12 := .split 47 0x63b8867363b88673317232a063b88673a37263b8867363b8867363b8867332a063b8867363b8867363b8867363b88673b370637063b8605286a0b3a03120a8b7a0b5b0a58073a8538753a6726572a372b052a05153703270725071502150 5 7 (-178210546105856) box30328_26_gram316 box30328_26_gram317
private theorem box30328_26_gram315_checked : box30328_26_gram315.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram314_left = true :=
  Tree.checkToFrom_split_eq box30328_26_gram315_run box30328_26_gram315_left_eq box30328_26_gram315_right_eq box30328_26_gram316_checked box30328_26_gram317_checked

private def box30328_26_gram318_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram314_right.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_26_gram318_run0 : Option (Grid 12) := box30328_26_gram318_run0Rows.map Grid.ofRows
private theorem box30328_26_gram318_run0_eq : (box30328_26_gram314_right.bind (run row30328Orientation.signs 1 0x7150)) = box30328_26_gram318_run0 := by decide +kernel

private theorem box30328_26_gram318_run : box30328_26_gram314_right.bind (run row30328Orientation.signs 1 0x7150) = box30328_26_gram318_run0 :=
  box30328_26_gram318_run0_eq

def box30328_26_gram318 : Tree 12 := .close 1 0x7150
private theorem box30328_26_gram318_checked : box30328_26_gram318.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram314_right = true :=
  Tree.checkToFrom_close_eq box30328_26_gram318_run (by decide +kernel)

def box30328_26_gram314 : Tree 12 := .split 5 0x60526572637232707230 0 5 (152183712950925) box30328_26_gram315 box30328_26_gram318
private theorem box30328_26_gram314_checked : box30328_26_gram314.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram306_right = true :=
  Tree.checkToFrom_split_eq box30328_26_gram314_run box30328_26_gram314_left_eq box30328_26_gram314_right_eq box30328_26_gram315_checked box30328_26_gram318_checked

def box30328_26_gram306 : Tree 12 := .split 33 0x72b571a5a1b0b2a0a0b5b0a5b052a051a1b0b2a0b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b5b2a5ba75 0 7 (106910469005980) box30328_26_gram307 box30328_26_gram314
private theorem box30328_26_gram306_checked : box30328_26_gram306.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram304_right = true :=
  Tree.checkToFrom_split_eq box30328_26_gram306_run box30328_26_gram306_left_eq box30328_26_gram306_right_eq box30328_26_gram307_checked box30328_26_gram314_checked

def box30328_26_gram304 : Tree 12 := .split 0 0x0 5 7 (-188398786697939) box30328_26_gram305 box30328_26_gram306
theorem box30328_26_gram304_checked : box30328_26_gram304.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram266_right = true :=
  Tree.checkToFrom_split_eq box30328_26_gram304_run box30328_26_gram304_left_eq box30328_26_gram304_right_eq box30328_26_gram305_checked box30328_26_gram306_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
