module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box18.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box18.Bounds

/-! # Gram checks for row 30328 on coherence interval 18

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box30328_18_gram195_run : box30328_18_gram129_right.bind (run row30328Orientation.signs 0 0x0) = box30328_18_gram129_right :=
  run_from_zero row30328Orientation.signs 0 box30328_18_gram129_right

private def box30328_18_gram195_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram129_right 0 0 0 5 (138304980232201) false).map Grid.toRows)
private def box30328_18_gram195_left : Option (Grid 12) := box30328_18_gram195_leftRows.map Grid.ofRows
private theorem box30328_18_gram195_left_eq : splitChild? row30328Orientation.signs box30328_18_gram129_right 0 0 0 5 (138304980232201) false = box30328_18_gram195_left := by decide +kernel

private def box30328_18_gram195_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram129_right 0 0 0 5 (138304980232201) true).map Grid.toRows)
private def box30328_18_gram195_right : Option (Grid 12) := box30328_18_gram195_rightRows.map Grid.ofRows
private theorem box30328_18_gram195_right_eq : splitChild? row30328Orientation.signs box30328_18_gram129_right 0 0 0 5 (138304980232201) true = box30328_18_gram195_right := by decide +kernel

private def box30328_18_gram196_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram195_left.bind (run row30328Orientation.signs 1 0x2150))).map Grid.toRows)
private def box30328_18_gram196_run0 : Option (Grid 12) := box30328_18_gram196_run0Rows.map Grid.ofRows
private theorem box30328_18_gram196_run0_eq : (box30328_18_gram195_left.bind (run row30328Orientation.signs 1 0x2150)) = box30328_18_gram196_run0 := by decide +kernel

private theorem box30328_18_gram196_run : box30328_18_gram195_left.bind (run row30328Orientation.signs 1 0x2150) = box30328_18_gram196_run0 :=
  box30328_18_gram196_run0_eq

private def box30328_18_gram196_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram196_run0 0 0 0 7 (92309950884086) false).map Grid.toRows)
private def box30328_18_gram196_left : Option (Grid 12) := box30328_18_gram196_leftRows.map Grid.ofRows
private theorem box30328_18_gram196_left_eq : splitChild? row30328Orientation.signs box30328_18_gram196_run0 0 0 0 7 (92309950884086) false = box30328_18_gram196_left := by decide +kernel

private def box30328_18_gram196_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram196_run0 0 0 0 7 (92309950884086) true).map Grid.toRows)
private def box30328_18_gram196_right : Option (Grid 12) := box30328_18_gram196_rightRows.map Grid.ofRows
private theorem box30328_18_gram196_right_eq : splitChild? row30328Orientation.signs box30328_18_gram196_run0 0 0 0 7 (92309950884086) true = box30328_18_gram196_right := by decide +kernel

private theorem box30328_18_gram197_run : box30328_18_gram196_left.bind (run row30328Orientation.signs 0 0x0) = box30328_18_gram196_left :=
  run_from_zero row30328Orientation.signs 0 box30328_18_gram196_left

private def box30328_18_gram197_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram196_left 0 0 5 7 (-143175304169175) false).map Grid.toRows)
private def box30328_18_gram197_left : Option (Grid 12) := box30328_18_gram197_leftRows.map Grid.ofRows
private theorem box30328_18_gram197_left_eq : splitChild? row30328Orientation.signs box30328_18_gram196_left 0 0 5 7 (-143175304169175) false = box30328_18_gram197_left := by decide +kernel

private def box30328_18_gram197_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram196_left 0 0 5 7 (-143175304169175) true).map Grid.toRows)
private def box30328_18_gram197_right : Option (Grid 12) := box30328_18_gram197_rightRows.map Grid.ofRows
private theorem box30328_18_gram197_right_eq : splitChild? row30328Orientation.signs box30328_18_gram196_left 0 0 5 7 (-143175304169175) true = box30328_18_gram197_right := by decide +kernel

private def box30328_18_gram198_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram197_left.bind (run row30328Orientation.signs 16 0x20a772b5a075a051a120b2107210a0b7b0a771a5b052a05172b5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_18_gram198_run0 : Option (Grid 12) := box30328_18_gram198_run0Rows.map Grid.ofRows
private theorem box30328_18_gram198_run0_eq : (box30328_18_gram197_left.bind (run row30328Orientation.signs 16 0x20a772b5a075a051a120b2107210a0b7b0a771a5b052a05172b5a1b5b2a5ba75)) = box30328_18_gram198_run0 := by decide +kernel

private theorem box30328_18_gram198_run : box30328_18_gram197_left.bind (run row30328Orientation.signs 16 0x20a772b5a075a051a120b2107210a0b7b0a771a5b052a05172b5a1b5b2a5ba75) = box30328_18_gram198_run0 :=
  box30328_18_gram198_run0_eq

def box30328_18_gram198 : Tree 12 := .close 16 0x20a772b5a075a051a120b2107210a0b7b0a771a5b052a05172b5a1b5b2a5ba75
private theorem box30328_18_gram198_checked : box30328_18_gram198.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram197_left = true :=
  Tree.checkToFrom_close_eq box30328_18_gram198_run (by decide +kernel)

private def box30328_18_gram199_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram197_right.bind (run row30328Orientation.signs 10 0xa075a051a120a0b7b0a7b052a051a1b5b2a5ba75))).map Grid.toRows)
private def box30328_18_gram199_run0 : Option (Grid 12) := box30328_18_gram199_run0Rows.map Grid.ofRows
private theorem box30328_18_gram199_run0_eq : (box30328_18_gram197_right.bind (run row30328Orientation.signs 10 0xa075a051a120a0b7b0a7b052a051a1b5b2a5ba75)) = box30328_18_gram199_run0 := by decide +kernel

private theorem box30328_18_gram199_run : box30328_18_gram197_right.bind (run row30328Orientation.signs 10 0xa075a051a120a0b7b0a7b052a051a1b5b2a5ba75) = box30328_18_gram199_run0 :=
  box30328_18_gram199_run0_eq

def box30328_18_gram199 : Tree 12 := .close 10 0xa075a051a120a0b7b0a7b052a051a1b5b2a5ba75
private theorem box30328_18_gram199_checked : box30328_18_gram199.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram197_right = true :=
  Tree.checkToFrom_close_eq box30328_18_gram199_run (by decide +kernel)

def box30328_18_gram197 : Tree 12 := .split 0 0x0 5 7 (-143175304169175) box30328_18_gram198 box30328_18_gram199
private theorem box30328_18_gram197_checked : box30328_18_gram197.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram196_left = true :=
  Tree.checkToFrom_split_eq box30328_18_gram197_run box30328_18_gram197_left_eq box30328_18_gram197_right_eq box30328_18_gram198_checked box30328_18_gram199_checked

private def box30328_18_gram200_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram196_right.bind (run row30328Orientation.signs 2 0x71207230))).map Grid.toRows)
private def box30328_18_gram200_run0 : Option (Grid 12) := box30328_18_gram200_run0Rows.map Grid.ofRows
private theorem box30328_18_gram200_run0_eq : (box30328_18_gram196_right.bind (run row30328Orientation.signs 2 0x71207230)) = box30328_18_gram200_run0 := by decide +kernel

private theorem box30328_18_gram200_run : box30328_18_gram196_right.bind (run row30328Orientation.signs 2 0x71207230) = box30328_18_gram200_run0 :=
  box30328_18_gram200_run0_eq

private def box30328_18_gram200_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram200_run0 0 0 5 7 (-143175304169175) false).map Grid.toRows)
private def box30328_18_gram200_left : Option (Grid 12) := box30328_18_gram200_leftRows.map Grid.ofRows
private theorem box30328_18_gram200_left_eq : splitChild? row30328Orientation.signs box30328_18_gram200_run0 0 0 5 7 (-143175304169175) false = box30328_18_gram200_left := by decide +kernel

private def box30328_18_gram200_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram200_run0 0 0 5 7 (-143175304169175) true).map Grid.toRows)
private def box30328_18_gram200_right : Option (Grid 12) := box30328_18_gram200_rightRows.map Grid.ofRows
private theorem box30328_18_gram200_right_eq : splitChild? row30328Orientation.signs box30328_18_gram200_run0 0 0 5 7 (-143175304169175) true = box30328_18_gram200_right := by decide +kernel

private def box30328_18_gram201_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram200_left.bind (run row30328Orientation.signs 9 0x72a0a0b7b0a771a5b052a051a1b5b2a5ba75))).map Grid.toRows)
private def box30328_18_gram201_run0 : Option (Grid 12) := box30328_18_gram201_run0Rows.map Grid.ofRows
private theorem box30328_18_gram201_run0_eq : (box30328_18_gram200_left.bind (run row30328Orientation.signs 9 0x72a0a0b7b0a771a5b052a051a1b5b2a5ba75)) = box30328_18_gram201_run0 := by decide +kernel

private theorem box30328_18_gram201_run : box30328_18_gram200_left.bind (run row30328Orientation.signs 9 0x72a0a0b7b0a771a5b052a051a1b5b2a5ba75) = box30328_18_gram201_run0 :=
  box30328_18_gram201_run0_eq

private def box30328_18_gram201_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram201_run0 0 0 0 7 (103808708221115) false).map Grid.toRows)
private def box30328_18_gram201_left : Option (Grid 12) := box30328_18_gram201_leftRows.map Grid.ofRows
private theorem box30328_18_gram201_left_eq : splitChild? row30328Orientation.signs box30328_18_gram201_run0 0 0 0 7 (103808708221115) false = box30328_18_gram201_left := by decide +kernel

private def box30328_18_gram201_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram201_run0 0 0 0 7 (103808708221115) true).map Grid.toRows)
private def box30328_18_gram201_right : Option (Grid 12) := box30328_18_gram201_rightRows.map Grid.ofRows
private theorem box30328_18_gram201_right_eq : splitChild? row30328Orientation.signs box30328_18_gram201_run0 0 0 0 7 (103808708221115) true = box30328_18_gram201_right := by decide +kernel

private def box30328_18_gram202_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram201_left.bind (run row30328Orientation.signs 32 0x658353828572637253728732653272a05320321063b882b6867587b382a38273a85387536572a3725372a07272a032a0b3703170b3105310a8b753b731b7a0b7a2b572b571a5b275a372b052b071a051a1b0b3a0b2a032a071207210a0b772b571a5b052b271a051a120712031207210a0b7b0a772b571a5a372a172b052b271327071207210))).map Grid.toRows)
private def box30328_18_gram202_run0 : Option (Grid 12) := box30328_18_gram202_run0Rows.map Grid.ofRows
private theorem box30328_18_gram202_run0_eq : (box30328_18_gram201_left.bind (run row30328Orientation.signs 32 0x658353828572637253728732653272a05320321063b882b6867587b382a38273a85387536572a3725372a07272a032a0b3703170b3105310a8b753b731b7a0b7a2b572b571a5b275a372b052b071a051a1b0b3a0b2a032a071207210a0b772b571a5b052b271a051a120712031207210a0b7b0a772b571a5a372a172b052b271327071207210)) = box30328_18_gram202_run0 := by decide +kernel

private def box30328_18_gram202_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram202_run0.bind (run row30328Orientation.signs 32 0x658353828572637253728732653272a05320321063b882b6867587b382a38273a85387536572a3725372a07272a032a0b3703170b3105310a8b753b731b7a0b7a2b572b571a5))).map Grid.toRows)
private def box30328_18_gram202_run32 : Option (Grid 12) := box30328_18_gram202_run32Rows.map Grid.ofRows
private theorem box30328_18_gram202_run32_eq : (box30328_18_gram202_run0.bind (run row30328Orientation.signs 32 0x658353828572637253728732653272a05320321063b882b6867587b382a38273a85387536572a3725372a07272a032a0b3703170b3105310a8b753b731b7a0b7a2b572b571a5)) = box30328_18_gram202_run32 := by decide +kernel

private def box30328_18_gram202_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram202_run32.bind (run row30328Orientation.signs 3 0x658353828572))).map Grid.toRows)
private def box30328_18_gram202_run64 : Option (Grid 12) := box30328_18_gram202_run64Rows.map Grid.ofRows
private theorem box30328_18_gram202_run64_eq : (box30328_18_gram202_run32.bind (run row30328Orientation.signs 3 0x658353828572)) = box30328_18_gram202_run64 := by decide +kernel

private theorem box30328_18_gram202_run : box30328_18_gram201_left.bind (run row30328Orientation.signs 67 0x658353828572637253728732653272a05320321063b882b6867587b382a38273a85387536572a3725372a07272a032a0b3703170b3105310a8b753b731b7a0b7a2b572b571a5b275a372b052b071a051a1b0b3a0b2a032a071207210a0b772b571a5b052b271a051a120712031207210a0b7b0a772b571a5a372a172b052b271327071207210) = box30328_18_gram202_run64 :=
  run_from_eq row30328Orientation.signs 32 35 0x658353828572637253728732653272a05320321063b882b6867587b382a38273a85387536572a3725372a07272a032a0b3703170b3105310a8b753b731b7a0b7a2b572b571a5b275a372b052b071a051a1b0b3a0b2a032a071207210a0b772b571a5b052b271a051a120712031207210a0b7b0a772b571a5a372a172b052b271327071207210 box30328_18_gram202_run0_eq (run_from_eq row30328Orientation.signs 32 3 0x658353828572637253728732653272a05320321063b882b6867587b382a38273a85387536572a3725372a07272a032a0b3703170b3105310a8b753b731b7a0b7a2b572b571a5 box30328_18_gram202_run32_eq (box30328_18_gram202_run64_eq))

def box30328_18_gram202 : Tree 12 := .close 67 0x658353828572637253728732653272a05320321063b882b6867587b382a38273a85387536572a3725372a07272a032a0b3703170b3105310a8b753b731b7a0b7a2b572b571a5b275a372b052b071a051a1b0b3a0b2a032a071207210a0b772b571a5b052b271a051a120712031207210a0b7b0a772b571a5a372a172b052b271327071207210
private theorem box30328_18_gram202_checked : box30328_18_gram202.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram201_left = true :=
  Tree.checkToFrom_close_eq box30328_18_gram202_run (by decide +kernel)

private def box30328_18_gram203_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram201_right.bind (run row30328Orientation.signs 32 0x80b660856583807386536572876265b086a072a082b68673a85365a2a672a3726372a07260728052a8b78753a2538253823053203210a3b753b772a0b3703170712031b772b571a5b073b052a051a1b071b0b3a0b2a0b073a372a072b052a051a1b0b3a0b2a072a032a0a372a072b052b271b071a05172a03270a1207210b0a771a5a072a05172a0a120a072a05172a0a12071203120a0738073a0727230))).map Grid.toRows)
private def box30328_18_gram203_run0 : Option (Grid 12) := box30328_18_gram203_run0Rows.map Grid.ofRows
private theorem box30328_18_gram203_run0_eq : (box30328_18_gram201_right.bind (run row30328Orientation.signs 32 0x80b660856583807386536572876265b086a072a082b68673a85365a2a672a3726372a07260728052a8b78753a2538253823053203210a3b753b772a0b3703170712031b772b571a5b073b052a051a1b071b0b3a0b2a0b073a372a072b052a051a1b0b3a0b2a072a032a0a372a072b052b271b071a05172a03270a1207210b0a771a5a072a05172a0a120a072a05172a0a12071203120a0738073a0727230)) = box30328_18_gram203_run0 := by decide +kernel

private def box30328_18_gram203_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram203_run0.bind (run row30328Orientation.signs 32 0x80b660856583807386536572876265b086a072a082b68673a85365a2a672a3726372a07260728052a8b78753a2538253823053203210a3b753b772a0b3703170712031b772b571a5b073b052a051a1b071b0b3a0b2a0b073a372a072b052))).map Grid.toRows)
private def box30328_18_gram203_run32 : Option (Grid 12) := box30328_18_gram203_run32Rows.map Grid.ofRows
private theorem box30328_18_gram203_run32_eq : (box30328_18_gram203_run0.bind (run row30328Orientation.signs 32 0x80b660856583807386536572876265b086a072a082b68673a85365a2a672a3726372a07260728052a8b78753a2538253823053203210a3b753b772a0b3703170712031b772b571a5b073b052a051a1b071b0b3a0b2a0b073a372a072b052)) = box30328_18_gram203_run32 := by decide +kernel

private def box30328_18_gram203_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram203_run32.bind (run row30328Orientation.signs 15 0x80b660856583807386536572876265b086a072a082b68673a85365a2a672))).map Grid.toRows)
private def box30328_18_gram203_run64 : Option (Grid 12) := box30328_18_gram203_run64Rows.map Grid.ofRows
private theorem box30328_18_gram203_run64_eq : (box30328_18_gram203_run32.bind (run row30328Orientation.signs 15 0x80b660856583807386536572876265b086a072a082b68673a85365a2a672)) = box30328_18_gram203_run64 := by decide +kernel

private theorem box30328_18_gram203_run : box30328_18_gram201_right.bind (run row30328Orientation.signs 79 0x80b660856583807386536572876265b086a072a082b68673a85365a2a672a3726372a07260728052a8b78753a2538253823053203210a3b753b772a0b3703170712031b772b571a5b073b052a051a1b071b0b3a0b2a0b073a372a072b052a051a1b0b3a0b2a072a032a0a372a072b052b271b071a05172a03270a1207210b0a771a5a072a05172a0a120a072a05172a0a12071203120a0738073a0727230) = box30328_18_gram203_run64 :=
  run_from_eq row30328Orientation.signs 32 47 0x80b660856583807386536572876265b086a072a082b68673a85365a2a672a3726372a07260728052a8b78753a2538253823053203210a3b753b772a0b3703170712031b772b571a5b073b052a051a1b071b0b3a0b2a0b073a372a072b052a051a1b0b3a0b2a072a032a0a372a072b052b271b071a05172a03270a1207210b0a771a5a072a05172a0a120a072a05172a0a12071203120a0738073a0727230 box30328_18_gram203_run0_eq (run_from_eq row30328Orientation.signs 32 15 0x80b660856583807386536572876265b086a072a082b68673a85365a2a672a3726372a07260728052a8b78753a2538253823053203210a3b753b772a0b3703170712031b772b571a5b073b052a051a1b071b0b3a0b2a0b073a372a072b052 box30328_18_gram203_run32_eq (box30328_18_gram203_run64_eq))

def box30328_18_gram203 : Tree 12 := .close 79 0x80b660856583807386536572876265b086a072a082b68673a85365a2a672a3726372a07260728052a8b78753a2538253823053203210a3b753b772a0b3703170712031b772b571a5b073b052a051a1b071b0b3a0b2a0b073a372a072b052a051a1b0b3a0b2a072a032a0a372a072b052b271b071a05172a03270a1207210b0a771a5a072a05172a0a120a072a05172a0a12071203120a0738073a0727230
private theorem box30328_18_gram203_checked : box30328_18_gram203.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram201_right = true :=
  Tree.checkToFrom_close_eq box30328_18_gram203_run (by decide +kernel)

def box30328_18_gram201 : Tree 12 := .split 9 0x72a0a0b7b0a771a5b052a051a1b5b2a5ba75 0 7 (103808708221115) box30328_18_gram202 box30328_18_gram203
private theorem box30328_18_gram201_checked : box30328_18_gram201.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram200_left = true :=
  Tree.checkToFrom_split_eq box30328_18_gram201_run box30328_18_gram201_left_eq box30328_18_gram201_right_eq box30328_18_gram202_checked box30328_18_gram203_checked

private def box30328_18_gram204_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram200_right.bind (run row30328Orientation.signs 17 0xb075b05275b0b210b0a7b0a5a051a120a0b7b052b210b0a7b052a051a1b771a5ba75))).map Grid.toRows)
private def box30328_18_gram204_run0 : Option (Grid 12) := box30328_18_gram204_run0Rows.map Grid.ofRows
private theorem box30328_18_gram204_run0_eq : (box30328_18_gram200_right.bind (run row30328Orientation.signs 17 0xb075b05275b0b210b0a7b0a5a051a120a0b7b052b210b0a7b052a051a1b771a5ba75)) = box30328_18_gram204_run0 := by decide +kernel

private theorem box30328_18_gram204_run : box30328_18_gram200_right.bind (run row30328Orientation.signs 17 0xb075b05275b0b210b0a7b0a5a051a120a0b7b052b210b0a7b052a051a1b771a5ba75) = box30328_18_gram204_run0 :=
  box30328_18_gram204_run0_eq

def box30328_18_gram204 : Tree 12 := .close 17 0xb075b05275b0b210b0a7b0a5a051a120a0b7b052b210b0a7b052a051a1b771a5ba75
private theorem box30328_18_gram204_checked : box30328_18_gram204.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram200_right = true :=
  Tree.checkToFrom_close_eq box30328_18_gram204_run (by decide +kernel)

def box30328_18_gram200 : Tree 12 := .split 2 0x71207230 5 7 (-143175304169175) box30328_18_gram201 box30328_18_gram204
private theorem box30328_18_gram200_checked : box30328_18_gram200.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram196_right = true :=
  Tree.checkToFrom_split_eq box30328_18_gram200_run box30328_18_gram200_left_eq box30328_18_gram200_right_eq box30328_18_gram201_checked box30328_18_gram204_checked

def box30328_18_gram196 : Tree 12 := .split 1 0x2150 0 7 (92309950884086) box30328_18_gram197 box30328_18_gram200
private theorem box30328_18_gram196_checked : box30328_18_gram196.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram195_left = true :=
  Tree.checkToFrom_split_eq box30328_18_gram196_run box30328_18_gram196_left_eq box30328_18_gram196_right_eq box30328_18_gram197_checked box30328_18_gram200_checked

private def box30328_18_gram205_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram195_right.bind (run row30328Orientation.signs 1 0x2150))).map Grid.toRows)
private def box30328_18_gram205_run0 : Option (Grid 12) := box30328_18_gram205_run0Rows.map Grid.ofRows
private theorem box30328_18_gram205_run0_eq : (box30328_18_gram195_right.bind (run row30328Orientation.signs 1 0x2150)) = box30328_18_gram205_run0 := by decide +kernel

private theorem box30328_18_gram205_run : box30328_18_gram195_right.bind (run row30328Orientation.signs 1 0x2150) = box30328_18_gram205_run0 :=
  box30328_18_gram205_run0_eq

private def box30328_18_gram205_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram205_run0 0 0 0 7 (92309950884086) false).map Grid.toRows)
private def box30328_18_gram205_left : Option (Grid 12) := box30328_18_gram205_leftRows.map Grid.ofRows
private theorem box30328_18_gram205_left_eq : splitChild? row30328Orientation.signs box30328_18_gram205_run0 0 0 0 7 (92309950884086) false = box30328_18_gram205_left := by decide +kernel

private def box30328_18_gram205_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram205_run0 0 0 0 7 (92309950884086) true).map Grid.toRows)
private def box30328_18_gram205_right : Option (Grid 12) := box30328_18_gram205_rightRows.map Grid.ofRows
private theorem box30328_18_gram205_right_eq : splitChild? row30328Orientation.signs box30328_18_gram205_run0 0 0 0 7 (92309950884086) true = box30328_18_gram205_right := by decide +kernel

private theorem box30328_18_gram206_run : box30328_18_gram205_left.bind (run row30328Orientation.signs 0 0x0) = box30328_18_gram205_left :=
  run_from_zero row30328Orientation.signs 0 box30328_18_gram205_left

private def box30328_18_gram206_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram205_left 0 0 5 7 (-143175304169175) false).map Grid.toRows)
private def box30328_18_gram206_left : Option (Grid 12) := box30328_18_gram206_leftRows.map Grid.ofRows
private theorem box30328_18_gram206_left_eq : splitChild? row30328Orientation.signs box30328_18_gram205_left 0 0 5 7 (-143175304169175) false = box30328_18_gram206_left := by decide +kernel

private def box30328_18_gram206_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram205_left 0 0 5 7 (-143175304169175) true).map Grid.toRows)
private def box30328_18_gram206_right : Option (Grid 12) := box30328_18_gram206_rightRows.map Grid.ofRows
private theorem box30328_18_gram206_right_eq : splitChild? row30328Orientation.signs box30328_18_gram205_left 0 0 5 7 (-143175304169175) true = box30328_18_gram206_right := by decide +kernel

private def box30328_18_gram207_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram206_left.bind (run row30328Orientation.signs 32 0x768087608730762060b880b6807386536572637253726072b052b07171b053a0b2a072a032a0ba7063b853b7a2b5b1a58675b275a17587656572a372a072b071a051a1b071b0b3a072a032a0ba70a370a270a0b7b0a772b571a5b052b271a051a1b071b072a0a0b7b0a772b571a5b052b271a051a1b072a0a0b7b0a771a5b052a051712072b5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_18_gram207_run0 : Option (Grid 12) := box30328_18_gram207_run0Rows.map Grid.ofRows
private theorem box30328_18_gram207_run0_eq : (box30328_18_gram206_left.bind (run row30328Orientation.signs 32 0x768087608730762060b880b6807386536572637253726072b052b07171b053a0b2a072a032a0ba7063b853b7a2b5b1a58675b275a17587656572a372a072b071a051a1b071b0b3a072a032a0ba70a370a270a0b7b0a772b571a5b052b271a051a1b071b072a0a0b7b0a772b571a5b052b271a051a1b072a0a0b7b0a771a5b052a051712072b5a1b5b2a5ba75)) = box30328_18_gram207_run0 := by decide +kernel

private def box30328_18_gram207_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram207_run0.bind (run row30328Orientation.signs 32 0x768087608730762060b880b6807386536572637253726072b052b07171b053a0b2a072a032a0ba7063b853b7a2b5b1a58675b275a17587656572a372a072b071a051a1b071b0b3a072a032a0))).map Grid.toRows)
private def box30328_18_gram207_run32 : Option (Grid 12) := box30328_18_gram207_run32Rows.map Grid.ofRows
private theorem box30328_18_gram207_run32_eq : (box30328_18_gram207_run0.bind (run row30328Orientation.signs 32 0x768087608730762060b880b6807386536572637253726072b052b07171b053a0b2a072a032a0ba7063b853b7a2b5b1a58675b275a17587656572a372a072b071a051a1b071b0b3a072a032a0)) = box30328_18_gram207_run32 := by decide +kernel

private def box30328_18_gram207_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram207_run32.bind (run row30328Orientation.signs 6 0x768087608730762060b880b6))).map Grid.toRows)
private def box30328_18_gram207_run64 : Option (Grid 12) := box30328_18_gram207_run64Rows.map Grid.ofRows
private theorem box30328_18_gram207_run64_eq : (box30328_18_gram207_run32.bind (run row30328Orientation.signs 6 0x768087608730762060b880b6)) = box30328_18_gram207_run64 := by decide +kernel

private theorem box30328_18_gram207_run : box30328_18_gram206_left.bind (run row30328Orientation.signs 70 0x768087608730762060b880b6807386536572637253726072b052b07171b053a0b2a072a032a0ba7063b853b7a2b5b1a58675b275a17587656572a372a072b071a051a1b071b0b3a072a032a0ba70a370a270a0b7b0a772b571a5b052b271a051a1b071b072a0a0b7b0a772b571a5b052b271a051a1b072a0a0b7b0a771a5b052a051712072b5a1b5b2a5ba75) = box30328_18_gram207_run64 :=
  run_from_eq row30328Orientation.signs 32 38 0x768087608730762060b880b6807386536572637253726072b052b07171b053a0b2a072a032a0ba7063b853b7a2b5b1a58675b275a17587656572a372a072b071a051a1b071b0b3a072a032a0ba70a370a270a0b7b0a772b571a5b052b271a051a1b071b072a0a0b7b0a772b571a5b052b271a051a1b072a0a0b7b0a771a5b052a051712072b5a1b5b2a5ba75 box30328_18_gram207_run0_eq (run_from_eq row30328Orientation.signs 32 6 0x768087608730762060b880b6807386536572637253726072b052b07171b053a0b2a072a032a0ba7063b853b7a2b5b1a58675b275a17587656572a372a072b071a051a1b071b0b3a072a032a0 box30328_18_gram207_run32_eq (box30328_18_gram207_run64_eq))

def box30328_18_gram207 : Tree 12 := .close 70 0x768087608730762060b880b6807386536572637253726072b052b07171b053a0b2a072a032a0ba7063b853b7a2b5b1a58675b275a17587656572a372a072b071a051a1b071b0b3a072a032a0ba70a370a270a0b7b0a772b571a5b052b271a051a1b071b072a0a0b7b0a772b571a5b052b271a051a1b072a0a0b7b0a771a5b052a051712072b5a1b5b2a5ba75
private theorem box30328_18_gram207_checked : box30328_18_gram207.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram206_left = true :=
  Tree.checkToFrom_close_eq box30328_18_gram207_run (by decide +kernel)

private def box30328_18_gram208_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram206_right.bind (run row30328Orientation.signs 19 0xb0a7a075b052a051a120b210a0b7b0a7b052a051a120b210a0b7b0a7b052a051a1b5b2a5ba75))).map Grid.toRows)
private def box30328_18_gram208_run0 : Option (Grid 12) := box30328_18_gram208_run0Rows.map Grid.ofRows
private theorem box30328_18_gram208_run0_eq : (box30328_18_gram206_right.bind (run row30328Orientation.signs 19 0xb0a7a075b052a051a120b210a0b7b0a7b052a051a120b210a0b7b0a7b052a051a1b5b2a5ba75)) = box30328_18_gram208_run0 := by decide +kernel

private theorem box30328_18_gram208_run : box30328_18_gram206_right.bind (run row30328Orientation.signs 19 0xb0a7a075b052a051a120b210a0b7b0a7b052a051a120b210a0b7b0a7b052a051a1b5b2a5ba75) = box30328_18_gram208_run0 :=
  box30328_18_gram208_run0_eq

def box30328_18_gram208 : Tree 12 := .close 19 0xb0a7a075b052a051a120b210a0b7b0a7b052a051a120b210a0b7b0a7b052a051a1b5b2a5ba75
private theorem box30328_18_gram208_checked : box30328_18_gram208.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram206_right = true :=
  Tree.checkToFrom_close_eq box30328_18_gram208_run (by decide +kernel)

def box30328_18_gram206 : Tree 12 := .split 0 0x0 5 7 (-143175304169175) box30328_18_gram207 box30328_18_gram208
private theorem box30328_18_gram206_checked : box30328_18_gram206.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram205_left = true :=
  Tree.checkToFrom_split_eq box30328_18_gram206_run box30328_18_gram206_left_eq box30328_18_gram206_right_eq box30328_18_gram207_checked box30328_18_gram208_checked

private def box30328_18_gram209_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram205_right.bind (run row30328Orientation.signs 2 0xa0737230))).map Grid.toRows)
private def box30328_18_gram209_run0 : Option (Grid 12) := box30328_18_gram209_run0Rows.map Grid.ofRows
private theorem box30328_18_gram209_run0_eq : (box30328_18_gram205_right.bind (run row30328Orientation.signs 2 0xa0737230)) = box30328_18_gram209_run0 := by decide +kernel

private theorem box30328_18_gram209_run : box30328_18_gram205_right.bind (run row30328Orientation.signs 2 0xa0737230) = box30328_18_gram209_run0 :=
  box30328_18_gram209_run0_eq

private def box30328_18_gram209_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram209_run0 0 0 5 7 (-143175304169175) false).map Grid.toRows)
private def box30328_18_gram209_left : Option (Grid 12) := box30328_18_gram209_leftRows.map Grid.ofRows
private theorem box30328_18_gram209_left_eq : splitChild? row30328Orientation.signs box30328_18_gram209_run0 0 0 5 7 (-143175304169175) false = box30328_18_gram209_left := by decide +kernel

private def box30328_18_gram209_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram209_run0 0 0 5 7 (-143175304169175) true).map Grid.toRows)
private def box30328_18_gram209_right : Option (Grid 12) := box30328_18_gram209_rightRows.map Grid.ofRows
private theorem box30328_18_gram209_right_eq : splitChild? row30328Orientation.signs box30328_18_gram209_run0 0 0 5 7 (-143175304169175) true = box30328_18_gram209_right := by decide +kernel

private def box30328_18_gram210_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram209_left.bind (run row30328Orientation.signs 4 0xa8b5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_18_gram210_run0 : Option (Grid 12) := box30328_18_gram210_run0Rows.map Grid.ofRows
private theorem box30328_18_gram210_run0_eq : (box30328_18_gram209_left.bind (run row30328Orientation.signs 4 0xa8b5a1b5b2a5ba75)) = box30328_18_gram210_run0 := by decide +kernel

private theorem box30328_18_gram210_run : box30328_18_gram209_left.bind (run row30328Orientation.signs 4 0xa8b5a1b5b2a5ba75) = box30328_18_gram210_run0 :=
  box30328_18_gram210_run0_eq

private def box30328_18_gram210_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram210_run0 0 0 0 5 (149803737569230) false).map Grid.toRows)
private def box30328_18_gram210_left : Option (Grid 12) := box30328_18_gram210_leftRows.map Grid.ofRows
private theorem box30328_18_gram210_left_eq : splitChild? row30328Orientation.signs box30328_18_gram210_run0 0 0 0 5 (149803737569230) false = box30328_18_gram210_left := by decide +kernel

private def box30328_18_gram210_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram210_run0 0 0 0 5 (149803737569230) true).map Grid.toRows)
private def box30328_18_gram210_right : Option (Grid 12) := box30328_18_gram210_rightRows.map Grid.ofRows
private theorem box30328_18_gram210_right_eq : splitChild? row30328Orientation.signs box30328_18_gram210_run0 0 0 0 5 (149803737569230) true = box30328_18_gram210_right := by decide +kernel

private def box30328_18_gram211_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram210_left.bind (run row30328Orientation.signs 32 0x652060b865838673807363728762805272a063b882b686a080a3a8538253a8b782a382738073a8538753a253a672a3725310321053b765b0b3a072a03170a3723172a0726072b071a05171b072a032a0a0b772b571a5a372a172b052b271a051a1b071b072a032707120312072b5a0b571a5b0a5b052a051a1b0b2a0b0a5b052a051a1b0b2a072a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a0512150))).map Grid.toRows)
private def box30328_18_gram211_run0 : Option (Grid 12) := box30328_18_gram211_run0Rows.map Grid.ofRows
private theorem box30328_18_gram211_run0_eq : (box30328_18_gram210_left.bind (run row30328Orientation.signs 32 0x652060b865838673807363728762805272a063b882b686a080a3a8538253a8b782a382738073a8538753a253a672a3725310321053b765b0b3a072a03170a3723172a0726072b071a05171b072a032a0a0b772b571a5a372a172b052b271a051a1b071b072a032707120312072b5a0b571a5b0a5b052a051a1b0b2a0b0a5b052a051a1b0b2a072a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a0512150)) = box30328_18_gram211_run0 := by decide +kernel

private def box30328_18_gram211_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram211_run0.bind (run row30328Orientation.signs 32 0x652060b865838673807363728762805272a063b882b686a080a3a8538253a8b782a382738073a8538753a253a672a3725310321053b765b0b3a072a03170a3723172a0726072b071a05171b072a032a0a0b772b571a5a372a172b052b271))).map Grid.toRows)
private def box30328_18_gram211_run32 : Option (Grid 12) := box30328_18_gram211_run32Rows.map Grid.ofRows
private theorem box30328_18_gram211_run32_eq : (box30328_18_gram211_run0.bind (run row30328Orientation.signs 32 0x652060b865838673807363728762805272a063b882b686a080a3a8538253a8b782a382738073a8538753a253a672a3725310321053b765b0b3a072a03170a3723172a0726072b071a05171b072a032a0a0b772b571a5a372a172b052b271)) = box30328_18_gram211_run32 := by decide +kernel

private def box30328_18_gram211_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram211_run32.bind (run row30328Orientation.signs 15 0x652060b865838673807363728762805272a063b882b686a080a3a8538253))).map Grid.toRows)
private def box30328_18_gram211_run64 : Option (Grid 12) := box30328_18_gram211_run64Rows.map Grid.ofRows
private theorem box30328_18_gram211_run64_eq : (box30328_18_gram211_run32.bind (run row30328Orientation.signs 15 0x652060b865838673807363728762805272a063b882b686a080a3a8538253)) = box30328_18_gram211_run64 := by decide +kernel

private theorem box30328_18_gram211_run : box30328_18_gram210_left.bind (run row30328Orientation.signs 79 0x652060b865838673807363728762805272a063b882b686a080a3a8538253a8b782a382738073a8538753a253a672a3725310321053b765b0b3a072a03170a3723172a0726072b071a05171b072a032a0a0b772b571a5a372a172b052b271a051a1b071b072a032707120312072b5a0b571a5b0a5b052a051a1b0b2a0b0a5b052a051a1b0b2a072a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a0512150) = box30328_18_gram211_run64 :=
  run_from_eq row30328Orientation.signs 32 47 0x652060b865838673807363728762805272a063b882b686a080a3a8538253a8b782a382738073a8538753a253a672a3725310321053b765b0b3a072a03170a3723172a0726072b071a05171b072a032a0a0b772b571a5a372a172b052b271a051a1b071b072a032707120312072b5a0b571a5b0a5b052a051a1b0b2a0b0a5b052a051a1b0b2a072a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a0512150 box30328_18_gram211_run0_eq (run_from_eq row30328Orientation.signs 32 15 0x652060b865838673807363728762805272a063b882b686a080a3a8538253a8b782a382738073a8538753a253a672a3725310321053b765b0b3a072a03170a3723172a0726072b071a05171b072a032a0a0b772b571a5a372a172b052b271 box30328_18_gram211_run32_eq (box30328_18_gram211_run64_eq))

def box30328_18_gram211 : Tree 12 := .close 79 0x652060b865838673807363728762805272a063b882b686a080a3a8538253a8b782a382738073a8538753a253a672a3725310321053b765b0b3a072a03170a3723172a0726072b071a05171b072a032a0a0b772b571a5a372a172b052b271a051a1b071b072a032707120312072b5a0b571a5b0a5b052a051a1b0b2a0b0a5b052a051a1b0b2a072a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a0512150
private theorem box30328_18_gram211_checked : box30328_18_gram211.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram210_left = true :=
  Tree.checkToFrom_close_eq box30328_18_gram211_run (by decide +kernel)

private def box30328_18_gram212_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram210_right.bind (run row30328Orientation.signs 32 0x63b886a0b3a0a853a672a3726372a172a8b78073875353103210317031726072b05232a0a37271b0b2a072a03270712072b5a0b571a5b052a051a1b0b2a072a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b0522150))).map Grid.toRows)
private def box30328_18_gram212_run0 : Option (Grid 12) := box30328_18_gram212_run0Rows.map Grid.ofRows
private theorem box30328_18_gram212_run0_eq : (box30328_18_gram210_right.bind (run row30328Orientation.signs 32 0x63b886a0b3a0a853a672a3726372a172a8b78073875353103210317031726072b05232a0a37271b0b2a072a03270712072b5a0b571a5b052a051a1b0b2a072a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b0522150)) = box30328_18_gram212_run0 := by decide +kernel

private def box30328_18_gram212_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram212_run0.bind (run row30328Orientation.signs 16 0x63b886a0b3a0a853a672a3726372a172a8b78073875353103210317031726072))).map Grid.toRows)
private def box30328_18_gram212_run32 : Option (Grid 12) := box30328_18_gram212_run32Rows.map Grid.ofRows
private theorem box30328_18_gram212_run32_eq : (box30328_18_gram212_run0.bind (run row30328Orientation.signs 16 0x63b886a0b3a0a853a672a3726372a172a8b78073875353103210317031726072)) = box30328_18_gram212_run32 := by decide +kernel

private theorem box30328_18_gram212_run : box30328_18_gram210_right.bind (run row30328Orientation.signs 48 0x63b886a0b3a0a853a672a3726372a172a8b78073875353103210317031726072b05232a0a37271b0b2a072a03270712072b5a0b571a5b052a051a1b0b2a072a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b0522150) = box30328_18_gram212_run32 :=
  run_from_eq row30328Orientation.signs 32 16 0x63b886a0b3a0a853a672a3726372a172a8b78073875353103210317031726072b05232a0a37271b0b2a072a03270712072b5a0b571a5b052a051a1b0b2a072a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b0522150 box30328_18_gram212_run0_eq (box30328_18_gram212_run32_eq)

private def box30328_18_gram212_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram212_run32 0 0 0 7 (103808708221115) false).map Grid.toRows)
private def box30328_18_gram212_left : Option (Grid 12) := box30328_18_gram212_leftRows.map Grid.ofRows
private theorem box30328_18_gram212_left_eq : splitChild? row30328Orientation.signs box30328_18_gram212_run32 0 0 0 7 (103808708221115) false = box30328_18_gram212_left := by decide +kernel

private def box30328_18_gram212_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram212_run32 0 0 0 7 (103808708221115) true).map Grid.toRows)
private def box30328_18_gram212_right : Option (Grid 12) := box30328_18_gram212_rightRows.map Grid.ofRows
private theorem box30328_18_gram212_right_eq : splitChild? row30328Orientation.signs box30328_18_gram212_run32 0 0 0 7 (103808708221115) true = box30328_18_gram212_right := by decide +kernel

private def box30328_18_gram213_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram212_left.bind (run row30328Orientation.signs 32 0x8753538287627632853272a032a063b882b6a2b5865382536572a372a072b271a05171b065a082a072a0b37063705310321063b882b6a2b5b1a5b275a1758673a0726072b071a05171b072a063703170))).map Grid.toRows)
private def box30328_18_gram213_run0 : Option (Grid 12) := box30328_18_gram213_run0Rows.map Grid.ofRows
private theorem box30328_18_gram213_run0_eq : (box30328_18_gram212_left.bind (run row30328Orientation.signs 32 0x8753538287627632853272a032a063b882b6a2b5865382536572a372a072b271a05171b065a082a072a0b37063705310321063b882b6a2b5b1a5b275a1758673a0726072b071a05171b072a063703170)) = box30328_18_gram213_run0 := by decide +kernel

private def box30328_18_gram213_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram213_run0.bind (run row30328Orientation.signs 8 0x8753538287627632853272a032a063b8))).map Grid.toRows)
private def box30328_18_gram213_run32 : Option (Grid 12) := box30328_18_gram213_run32Rows.map Grid.ofRows
private theorem box30328_18_gram213_run32_eq : (box30328_18_gram213_run0.bind (run row30328Orientation.signs 8 0x8753538287627632853272a032a063b8)) = box30328_18_gram213_run32 := by decide +kernel

private theorem box30328_18_gram213_run : box30328_18_gram212_left.bind (run row30328Orientation.signs 40 0x8753538287627632853272a032a063b882b6a2b5865382536572a372a072b271a05171b065a082a072a0b37063705310321063b882b6a2b5b1a5b275a1758673a0726072b071a05171b072a063703170) = box30328_18_gram213_run32 :=
  run_from_eq row30328Orientation.signs 32 8 0x8753538287627632853272a032a063b882b6a2b5865382536572a372a072b271a05171b065a082a072a0b37063705310321063b882b6a2b5b1a5b275a1758673a0726072b071a05171b072a063703170 box30328_18_gram213_run0_eq (box30328_18_gram213_run32_eq)

def box30328_18_gram213 : Tree 12 := .close 40 0x8753538287627632853272a032a063b882b6a2b5865382536572a372a072b271a05171b065a082a072a0b37063705310321063b882b6a2b5b1a5b275a1758673a0726072b071a05171b072a063703170
private theorem box30328_18_gram213_checked : box30328_18_gram213.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram212_left = true :=
  Tree.checkToFrom_close_eq box30328_18_gram213_run (by decide +kernel)

private def box30328_18_gram214_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram212_right.bind (run row30328Orientation.signs 22 0x652060b865838073538265728762805263b882b686738753825382305310321063b886738073b37063703170))).map Grid.toRows)
private def box30328_18_gram214_run0 : Option (Grid 12) := box30328_18_gram214_run0Rows.map Grid.ofRows
private theorem box30328_18_gram214_run0_eq : (box30328_18_gram212_right.bind (run row30328Orientation.signs 22 0x652060b865838073538265728762805263b882b686738753825382305310321063b886738073b37063703170)) = box30328_18_gram214_run0 := by decide +kernel

private theorem box30328_18_gram214_run : box30328_18_gram212_right.bind (run row30328Orientation.signs 22 0x652060b865838073538265728762805263b882b686738753825382305310321063b886738073b37063703170) = box30328_18_gram214_run0 :=
  box30328_18_gram214_run0_eq

def box30328_18_gram214 : Tree 12 := .close 22 0x652060b865838073538265728762805263b882b686738753825382305310321063b886738073b37063703170
private theorem box30328_18_gram214_checked : box30328_18_gram214.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram212_right = true :=
  Tree.checkToFrom_close_eq box30328_18_gram214_run (by decide +kernel)

def box30328_18_gram212 : Tree 12 := .split 48 0x63b886a0b3a0a853a672a3726372a172a8b78073875353103210317031726072b05232a0a37271b0b2a072a03270712072b5a0b571a5b052a051a1b0b2a072a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b0522150 0 7 (103808708221115) box30328_18_gram213 box30328_18_gram214
private theorem box30328_18_gram212_checked : box30328_18_gram212.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram210_right = true :=
  Tree.checkToFrom_split_eq box30328_18_gram212_run box30328_18_gram212_left_eq box30328_18_gram212_right_eq box30328_18_gram213_checked box30328_18_gram214_checked

def box30328_18_gram210 : Tree 12 := .split 4 0xa8b5a1b5b2a5ba75 0 5 (149803737569230) box30328_18_gram211 box30328_18_gram212
private theorem box30328_18_gram210_checked : box30328_18_gram210.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram209_left = true :=
  Tree.checkToFrom_split_eq box30328_18_gram210_run box30328_18_gram210_left_eq box30328_18_gram210_right_eq box30328_18_gram211_checked box30328_18_gram212_checked

private def box30328_18_gram215_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram209_right.bind (run row30328Orientation.signs 8 0xb2a671a5a6b765a7b3a7a1b5b0a5ba75))).map Grid.toRows)
private def box30328_18_gram215_run0 : Option (Grid 12) := box30328_18_gram215_run0Rows.map Grid.ofRows
private theorem box30328_18_gram215_run0_eq : (box30328_18_gram209_right.bind (run row30328Orientation.signs 8 0xb2a671a5a6b765a7b3a7a1b5b0a5ba75)) = box30328_18_gram215_run0 := by decide +kernel

private theorem box30328_18_gram215_run : box30328_18_gram209_right.bind (run row30328Orientation.signs 8 0xb2a671a5a6b765a7b3a7a1b5b0a5ba75) = box30328_18_gram215_run0 :=
  box30328_18_gram215_run0_eq

private def box30328_18_gram215_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram215_run0 0 0 0 5 (149803737569230) false).map Grid.toRows)
private def box30328_18_gram215_left : Option (Grid 12) := box30328_18_gram215_leftRows.map Grid.ofRows
private theorem box30328_18_gram215_left_eq : splitChild? row30328Orientation.signs box30328_18_gram215_run0 0 0 0 5 (149803737569230) false = box30328_18_gram215_left := by decide +kernel

private def box30328_18_gram215_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram215_run0 0 0 0 5 (149803737569230) true).map Grid.toRows)
private def box30328_18_gram215_right : Option (Grid 12) := box30328_18_gram215_rightRows.map Grid.ofRows
private theorem box30328_18_gram215_right_eq : splitChild? row30328Orientation.signs box30328_18_gram215_run0 0 0 0 5 (149803737569230) true = box30328_18_gram215_right := by decide +kernel

private def box30328_18_gram216_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram215_left.bind (run row30328Orientation.signs 3 0xa0b5b0522150))).map Grid.toRows)
private def box30328_18_gram216_run0 : Option (Grid 12) := box30328_18_gram216_run0Rows.map Grid.ofRows
private theorem box30328_18_gram216_run0_eq : (box30328_18_gram215_left.bind (run row30328Orientation.signs 3 0xa0b5b0522150)) = box30328_18_gram216_run0 := by decide +kernel

private theorem box30328_18_gram216_run : box30328_18_gram215_left.bind (run row30328Orientation.signs 3 0xa0b5b0522150) = box30328_18_gram216_run0 :=
  box30328_18_gram216_run0_eq

private def box30328_18_gram216_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram216_run0 0 0 0 7 (103808708221115) false).map Grid.toRows)
private def box30328_18_gram216_left : Option (Grid 12) := box30328_18_gram216_leftRows.map Grid.ofRows
private theorem box30328_18_gram216_left_eq : splitChild? row30328Orientation.signs box30328_18_gram216_run0 0 0 0 7 (103808708221115) false = box30328_18_gram216_left := by decide +kernel

private def box30328_18_gram216_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram216_run0 0 0 0 7 (103808708221115) true).map Grid.toRows)
private def box30328_18_gram216_right : Option (Grid 12) := box30328_18_gram216_rightRows.map Grid.ofRows
private theorem box30328_18_gram216_right_eq : splitChild? row30328Orientation.signs box30328_18_gram216_run0 0 0 0 7 (103808708221115) true = box30328_18_gram216_right := by decide +kernel

private def box30328_18_gram217_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram216_left.bind (run row30328Orientation.signs 7 0x52707250721071a5a17272a07120))).map Grid.toRows)
private def box30328_18_gram217_run0 : Option (Grid 12) := box30328_18_gram217_run0Rows.map Grid.ofRows
private theorem box30328_18_gram217_run0_eq : (box30328_18_gram216_left.bind (run row30328Orientation.signs 7 0x52707250721071a5a17272a07120)) = box30328_18_gram217_run0 := by decide +kernel

private theorem box30328_18_gram217_run : box30328_18_gram216_left.bind (run row30328Orientation.signs 7 0x52707250721071a5a17272a07120) = box30328_18_gram217_run0 :=
  box30328_18_gram217_run0_eq

def box30328_18_gram217 : Tree 12 := .close 7 0x52707250721071a5a17272a07120
private theorem box30328_18_gram217_checked : box30328_18_gram217.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram216_left = true :=
  Tree.checkToFrom_close_eq box30328_18_gram217_run (by decide +kernel)

private def box30328_18_gram218_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram216_right.bind (run row30328Orientation.signs 32 0x6075658360738653657263725372607265b072a032a0a370531063b8a2b572b58675b275657231726072a051b3a032a0a3707210a1b7a0b772b571a5a172b05272a071203120b210b0a7a0737230))).map Grid.toRows)
private def box30328_18_gram218_run0 : Option (Grid 12) := box30328_18_gram218_run0Rows.map Grid.ofRows
private theorem box30328_18_gram218_run0_eq : (box30328_18_gram216_right.bind (run row30328Orientation.signs 32 0x6075658360738653657263725372607265b072a032a0a370531063b8a2b572b58675b275657231726072a051b3a032a0a3707210a1b7a0b772b571a5a172b05272a071203120b210b0a7a0737230)) = box30328_18_gram218_run0 := by decide +kernel

private def box30328_18_gram218_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram218_run0.bind (run row30328Orientation.signs 7 0x6075658360738653657263725372))).map Grid.toRows)
private def box30328_18_gram218_run32 : Option (Grid 12) := box30328_18_gram218_run32Rows.map Grid.ofRows
private theorem box30328_18_gram218_run32_eq : (box30328_18_gram218_run0.bind (run row30328Orientation.signs 7 0x6075658360738653657263725372)) = box30328_18_gram218_run32 := by decide +kernel

private theorem box30328_18_gram218_run : box30328_18_gram216_right.bind (run row30328Orientation.signs 39 0x6075658360738653657263725372607265b072a032a0a370531063b8a2b572b58675b275657231726072a051b3a032a0a3707210a1b7a0b772b571a5a172b05272a071203120b210b0a7a0737230) = box30328_18_gram218_run32 :=
  run_from_eq row30328Orientation.signs 32 7 0x6075658360738653657263725372607265b072a032a0a370531063b8a2b572b58675b275657231726072a051b3a032a0a3707210a1b7a0b772b571a5a172b05272a071203120b210b0a7a0737230 box30328_18_gram218_run0_eq (box30328_18_gram218_run32_eq)

def box30328_18_gram218 : Tree 12 := .close 39 0x6075658360738653657263725372607265b072a032a0a370531063b8a2b572b58675b275657231726072a051b3a032a0a3707210a1b7a0b772b571a5a172b05272a071203120b210b0a7a0737230
private theorem box30328_18_gram218_checked : box30328_18_gram218.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram216_right = true :=
  Tree.checkToFrom_close_eq box30328_18_gram218_run (by decide +kernel)

def box30328_18_gram216 : Tree 12 := .split 3 0xa0b5b0522150 0 7 (103808708221115) box30328_18_gram217 box30328_18_gram218
private theorem box30328_18_gram216_checked : box30328_18_gram216.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram215_left = true :=
  Tree.checkToFrom_split_eq box30328_18_gram216_run box30328_18_gram216_left_eq box30328_18_gram216_right_eq box30328_18_gram217_checked box30328_18_gram218_checked

private def box30328_18_gram219_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram215_right.bind (run row30328Orientation.signs 2 0xb0522150))).map Grid.toRows)
private def box30328_18_gram219_run0 : Option (Grid 12) := box30328_18_gram219_run0Rows.map Grid.ofRows
private theorem box30328_18_gram219_run0_eq : (box30328_18_gram215_right.bind (run row30328Orientation.signs 2 0xb0522150)) = box30328_18_gram219_run0 := by decide +kernel

private theorem box30328_18_gram219_run : box30328_18_gram215_right.bind (run row30328Orientation.signs 2 0xb0522150) = box30328_18_gram219_run0 :=
  box30328_18_gram219_run0_eq

private def box30328_18_gram219_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram219_run0 0 0 0 7 (103808708221115) false).map Grid.toRows)
private def box30328_18_gram219_left : Option (Grid 12) := box30328_18_gram219_leftRows.map Grid.ofRows
private theorem box30328_18_gram219_left_eq : splitChild? row30328Orientation.signs box30328_18_gram219_run0 0 0 0 7 (103808708221115) false = box30328_18_gram219_left := by decide +kernel

private def box30328_18_gram219_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram219_run0 0 0 0 7 (103808708221115) true).map Grid.toRows)
private def box30328_18_gram219_right : Option (Grid 12) := box30328_18_gram219_rightRows.map Grid.ofRows
private theorem box30328_18_gram219_right_eq : splitChild? row30328Orientation.signs box30328_18_gram219_run0 0 0 0 7 (103808708221115) true = box30328_18_gram219_right := by decide +kernel

private def box30328_18_gram220_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram219_left.bind (run row30328Orientation.signs 27 0xb0a7b075a075b052b271a05171b072a0a150a0b7b1a571a5b052b271a051a12071207210a0b772b5a0b571a5b052b210a1b7b0a77120))).map Grid.toRows)
private def box30328_18_gram220_run0 : Option (Grid 12) := box30328_18_gram220_run0Rows.map Grid.ofRows
private theorem box30328_18_gram220_run0_eq : (box30328_18_gram219_left.bind (run row30328Orientation.signs 27 0xb0a7b075a075b052b271a05171b072a0a150a0b7b1a571a5b052b271a051a12071207210a0b772b5a0b571a5b052b210a1b7b0a77120)) = box30328_18_gram220_run0 := by decide +kernel

private theorem box30328_18_gram220_run : box30328_18_gram219_left.bind (run row30328Orientation.signs 27 0xb0a7b075a075b052b271a05171b072a0a150a0b7b1a571a5b052b271a051a12071207210a0b772b5a0b571a5b052b210a1b7b0a77120) = box30328_18_gram220_run0 :=
  box30328_18_gram220_run0_eq

def box30328_18_gram220 : Tree 12 := .close 27 0xb0a7b075a075b052b271a05171b072a0a150a0b7b1a571a5b052b271a051a12071207210a0b772b5a0b571a5b052b210a1b7b0a77120
private theorem box30328_18_gram220_checked : box30328_18_gram220.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram219_left = true :=
  Tree.checkToFrom_close_eq box30328_18_gram220_run (by decide +kernel)

private def box30328_18_gram221_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram219_right.bind (run row30328Orientation.signs 32 0x65838563865363727632653272a032a0531063b8a3b753b7a0b7a2b58675b2756572b052b271a05165b071b072a0b3703170b310a0b7b0a7a2b572b5b1a5b275a17531726072b052b271a051a1b071b072a032707210a0b7b0a772b5b1a571a5a172b052b271a051a1b071b072a0a0b772b571a5a172b05272a07120b210b0a7a0b5a0737230))).map Grid.toRows)
private def box30328_18_gram221_run0 : Option (Grid 12) := box30328_18_gram221_run0Rows.map Grid.ofRows
private theorem box30328_18_gram221_run0_eq : (box30328_18_gram219_right.bind (run row30328Orientation.signs 32 0x65838563865363727632653272a032a0531063b8a3b753b7a0b7a2b58675b2756572b052b271a05165b071b072a0b3703170b310a0b7b0a7a2b572b5b1a5b275a17531726072b052b271a051a1b071b072a032707210a0b7b0a772b5b1a571a5a172b052b271a051a1b071b072a0a0b772b571a5a172b05272a07120b210b0a7a0b5a0737230)) = box30328_18_gram221_run0 := by decide +kernel

private def box30328_18_gram221_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram221_run0.bind (run row30328Orientation.signs 32 0x65838563865363727632653272a032a0531063b8a3b753b7a0b7a2b58675b2756572b052b271a05165b071b072a0b3703170b310a0b7b0a7a2b572b5b1a5b275a17531726072))).map Grid.toRows)
private def box30328_18_gram221_run32 : Option (Grid 12) := box30328_18_gram221_run32Rows.map Grid.ofRows
private theorem box30328_18_gram221_run32_eq : (box30328_18_gram221_run0.bind (run row30328Orientation.signs 32 0x65838563865363727632653272a032a0531063b8a3b753b7a0b7a2b58675b2756572b052b271a05165b071b072a0b3703170b310a0b7b0a7a2b572b5b1a5b275a17531726072)) = box30328_18_gram221_run32 := by decide +kernel

private def box30328_18_gram221_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram221_run32.bind (run row30328Orientation.signs 3 0x658385638653))).map Grid.toRows)
private def box30328_18_gram221_run64 : Option (Grid 12) := box30328_18_gram221_run64Rows.map Grid.ofRows
private theorem box30328_18_gram221_run64_eq : (box30328_18_gram221_run32.bind (run row30328Orientation.signs 3 0x658385638653)) = box30328_18_gram221_run64 := by decide +kernel

private theorem box30328_18_gram221_run : box30328_18_gram219_right.bind (run row30328Orientation.signs 67 0x65838563865363727632653272a032a0531063b8a3b753b7a0b7a2b58675b2756572b052b271a05165b071b072a0b3703170b310a0b7b0a7a2b572b5b1a5b275a17531726072b052b271a051a1b071b072a032707210a0b7b0a772b5b1a571a5a172b052b271a051a1b071b072a0a0b772b571a5a172b05272a07120b210b0a7a0b5a0737230) = box30328_18_gram221_run64 :=
  run_from_eq row30328Orientation.signs 32 35 0x65838563865363727632653272a032a0531063b8a3b753b7a0b7a2b58675b2756572b052b271a05165b071b072a0b3703170b310a0b7b0a7a2b572b5b1a5b275a17531726072b052b271a051a1b071b072a032707210a0b7b0a772b5b1a571a5a172b052b271a051a1b071b072a0a0b772b571a5a172b05272a07120b210b0a7a0b5a0737230 box30328_18_gram221_run0_eq (run_from_eq row30328Orientation.signs 32 3 0x65838563865363727632653272a032a0531063b8a3b753b7a0b7a2b58675b2756572b052b271a05165b071b072a0b3703170b310a0b7b0a7a2b572b5b1a5b275a17531726072 box30328_18_gram221_run32_eq (box30328_18_gram221_run64_eq))

def box30328_18_gram221 : Tree 12 := .close 67 0x65838563865363727632653272a032a0531063b8a3b753b7a0b7a2b58675b2756572b052b271a05165b071b072a0b3703170b310a0b7b0a7a2b572b5b1a5b275a17531726072b052b271a051a1b071b072a032707210a0b7b0a772b5b1a571a5a172b052b271a051a1b071b072a0a0b772b571a5a172b05272a07120b210b0a7a0b5a0737230
private theorem box30328_18_gram221_checked : box30328_18_gram221.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram219_right = true :=
  Tree.checkToFrom_close_eq box30328_18_gram221_run (by decide +kernel)

def box30328_18_gram219 : Tree 12 := .split 2 0xb0522150 0 7 (103808708221115) box30328_18_gram220 box30328_18_gram221
private theorem box30328_18_gram219_checked : box30328_18_gram219.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram215_right = true :=
  Tree.checkToFrom_split_eq box30328_18_gram219_run box30328_18_gram219_left_eq box30328_18_gram219_right_eq box30328_18_gram220_checked box30328_18_gram221_checked

def box30328_18_gram215 : Tree 12 := .split 8 0xb2a671a5a6b765a7b3a7a1b5b0a5ba75 0 5 (149803737569230) box30328_18_gram216 box30328_18_gram219
private theorem box30328_18_gram215_checked : box30328_18_gram215.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram209_right = true :=
  Tree.checkToFrom_split_eq box30328_18_gram215_run box30328_18_gram215_left_eq box30328_18_gram215_right_eq box30328_18_gram216_checked box30328_18_gram219_checked

def box30328_18_gram209 : Tree 12 := .split 2 0xa0737230 5 7 (-143175304169175) box30328_18_gram210 box30328_18_gram215
private theorem box30328_18_gram209_checked : box30328_18_gram209.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram205_right = true :=
  Tree.checkToFrom_split_eq box30328_18_gram209_run box30328_18_gram209_left_eq box30328_18_gram209_right_eq box30328_18_gram210_checked box30328_18_gram215_checked

def box30328_18_gram205 : Tree 12 := .split 1 0x2150 0 7 (92309950884086) box30328_18_gram206 box30328_18_gram209
private theorem box30328_18_gram205_checked : box30328_18_gram205.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram195_right = true :=
  Tree.checkToFrom_split_eq box30328_18_gram205_run box30328_18_gram205_left_eq box30328_18_gram205_right_eq box30328_18_gram206_checked box30328_18_gram209_checked

def box30328_18_gram195 : Tree 12 := .split 0 0x0 0 5 (138304980232201) box30328_18_gram196 box30328_18_gram205
theorem box30328_18_gram195_checked : box30328_18_gram195.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram129_right = true :=
  Tree.checkToFrom_split_eq box30328_18_gram195_run box30328_18_gram195_left_eq box30328_18_gram195_right_eq box30328_18_gram196_checked box30328_18_gram205_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
