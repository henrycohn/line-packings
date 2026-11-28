module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box11.Bounds

/-! # Gram checks for row 30328 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_11_gram223_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram222_left.bind (run row30328Orientation.signs 4 0xa152b052b2512150))).map Grid.toRows)
private def box30328_11_gram223_run0 : Option (Grid 12) := box30328_11_gram223_run0Rows.map Grid.ofRows
private theorem box30328_11_gram223_run0_eq : (box30328_11_gram222_left.bind (run row30328Orientation.signs 4 0xa152b052b2512150)) = box30328_11_gram223_run0 := by decide +kernel

private theorem box30328_11_gram223_run : box30328_11_gram222_left.bind (run row30328Orientation.signs 4 0xa152b052b2512150) = box30328_11_gram223_run0 :=
  box30328_11_gram223_run0_eq

private def box30328_11_gram223_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_11_gram223_run0 0 0 0 7 (89453929917238) false).map Grid.toRows)
private def box30328_11_gram223_left : Option (Grid 12) := box30328_11_gram223_leftRows.map Grid.ofRows
private theorem box30328_11_gram223_left_eq : splitChild? row30328Orientation.signs box30328_11_gram223_run0 0 0 0 7 (89453929917238) false = box30328_11_gram223_left := by decide +kernel

private def box30328_11_gram223_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_11_gram223_run0 0 0 0 7 (89453929917238) true).map Grid.toRows)
private def box30328_11_gram223_right : Option (Grid 12) := box30328_11_gram223_rightRows.map Grid.ofRows
private theorem box30328_11_gram223_right_eq : splitChild? row30328Orientation.signs box30328_11_gram223_run0 0 0 0 7 (89453929917238) true = box30328_11_gram223_right := by decide +kernel

private theorem box30328_11_gram224_run : box30328_11_gram223_left.bind (run row30328Orientation.signs 0 0x0) = box30328_11_gram223_left :=
  run_from_zero row30328Orientation.signs 0 box30328_11_gram223_left

private def box30328_11_gram224_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_11_gram223_left 0 0 5 7 (-139553239845029) false).map Grid.toRows)
private def box30328_11_gram224_left : Option (Grid 12) := box30328_11_gram224_leftRows.map Grid.ofRows
private theorem box30328_11_gram224_left_eq : splitChild? row30328Orientation.signs box30328_11_gram223_left 0 0 5 7 (-139553239845029) false = box30328_11_gram224_left := by decide +kernel

private def box30328_11_gram224_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_11_gram223_left 0 0 5 7 (-139553239845029) true).map Grid.toRows)
private def box30328_11_gram224_right : Option (Grid 12) := box30328_11_gram224_rightRows.map Grid.ofRows
private theorem box30328_11_gram224_right_eq : splitChild? row30328Orientation.signs box30328_11_gram223_left 0 0 5 7 (-139553239845029) true = box30328_11_gram224_right := by decide +kernel

private def box30328_11_gram225_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram224_left.bind (run row30328Orientation.signs 1 0xba75))).map Grid.toRows)
private def box30328_11_gram225_run0 : Option (Grid 12) := box30328_11_gram225_run0Rows.map Grid.ofRows
private theorem box30328_11_gram225_run0_eq : (box30328_11_gram224_left.bind (run row30328Orientation.signs 1 0xba75)) = box30328_11_gram225_run0 := by decide +kernel

private theorem box30328_11_gram225_run : box30328_11_gram224_left.bind (run row30328Orientation.signs 1 0xba75) = box30328_11_gram225_run0 :=
  box30328_11_gram225_run0_eq

private def box30328_11_gram225_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_11_gram225_run0 0 0 0 5 (171039327981248) false).map Grid.toRows)
private def box30328_11_gram225_left : Option (Grid 12) := box30328_11_gram225_leftRows.map Grid.ofRows
private theorem box30328_11_gram225_left_eq : splitChild? row30328Orientation.signs box30328_11_gram225_run0 0 0 0 5 (171039327981248) false = box30328_11_gram225_left := by decide +kernel

private def box30328_11_gram225_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_11_gram225_run0 0 0 0 5 (171039327981248) true).map Grid.toRows)
private def box30328_11_gram225_right : Option (Grid 12) := box30328_11_gram225_rightRows.map Grid.ofRows
private theorem box30328_11_gram225_right_eq : splitChild? row30328Orientation.signs box30328_11_gram225_run0 0 0 0 5 (171039327981248) true = box30328_11_gram225_right := by decide +kernel

private def box30328_11_gram226_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram225_left.bind (run row30328Orientation.signs 32 0x60b880b68073865370a2657263726072b071a051a1b071b072a032a0ba70531063b8a2b5b1a58675a1758765b3a26572a3723172a072b052b271b071a0513270b17065207120721072b571a5a1726072b052b2717120721072b571a5a1b2b2a12150))).map Grid.toRows)
private def box30328_11_gram226_run0 : Option (Grid 12) := box30328_11_gram226_run0Rows.map Grid.ofRows
private theorem box30328_11_gram226_run0_eq : (box30328_11_gram225_left.bind (run row30328Orientation.signs 32 0x60b880b68073865370a2657263726072b071a051a1b071b072a032a0ba70531063b8a2b5b1a58675a1758765b3a26572a3723172a072b052b271b071a0513270b17065207120721072b571a5a1726072b052b2717120721072b571a5a1b2b2a12150)) = box30328_11_gram226_run0 := by decide +kernel

private def box30328_11_gram226_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram226_run0.bind (run row30328Orientation.signs 17 0x60b880b68073865370a2657263726072b071a051a1b071b072a032a0ba70531063b8))).map Grid.toRows)
private def box30328_11_gram226_run32 : Option (Grid 12) := box30328_11_gram226_run32Rows.map Grid.ofRows
private theorem box30328_11_gram226_run32_eq : (box30328_11_gram226_run0.bind (run row30328Orientation.signs 17 0x60b880b68073865370a2657263726072b071a051a1b071b072a032a0ba70531063b8)) = box30328_11_gram226_run32 := by decide +kernel

private theorem box30328_11_gram226_run : box30328_11_gram225_left.bind (run row30328Orientation.signs 49 0x60b880b68073865370a2657263726072b071a051a1b071b072a032a0ba70531063b8a2b5b1a58675a1758765b3a26572a3723172a072b052b271b071a0513270b17065207120721072b571a5a1726072b052b2717120721072b571a5a1b2b2a12150) = box30328_11_gram226_run32 :=
  run_from_eq row30328Orientation.signs 32 17 0x60b880b68073865370a2657263726072b071a051a1b071b072a032a0ba70531063b8a2b5b1a58675a1758765b3a26572a3723172a072b052b271b071a0513270b17065207120721072b571a5a1726072b052b2717120721072b571a5a1b2b2a12150 box30328_11_gram226_run0_eq (box30328_11_gram226_run32_eq)

def box30328_11_gram226 : Tree 12 := .close 49 0x60b880b68073865370a2657263726072b071a051a1b071b072a032a0ba70531063b8a2b5b1a58675a1758765b3a26572a3723172a072b052b271b071a0513270b17065207120721072b571a5a1726072b052b2717120721072b571a5a1b2b2a12150
private theorem box30328_11_gram226_checked : box30328_11_gram226.checkToFrom row30328Orientation.signs (fun _ => false) box30328_11_gram225_left = true :=
  Tree.checkToFrom_close_eq box30328_11_gram226_run (by decide +kernel)

private def box30328_11_gram227_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram225_right.bind (run row30328Orientation.signs 32 0x853232a082b6a2b5865382536572a3726372a072a051a1b086a0b2a082a072a032a0531063b882b6a2b586758073a853a6726572a372b271b071a051a1b071b072a032a03170b3105310a8b7a2b5b1a587656572a372a1723172a0726072b052b271b071a051a1b071b032706520721072b5a0b571a5a1726072b052b271b071a0517120721072b571a5b0a5a1b2b2a12150))).map Grid.toRows)
private def box30328_11_gram227_run0 : Option (Grid 12) := box30328_11_gram227_run0Rows.map Grid.ofRows
private theorem box30328_11_gram227_run0_eq : (box30328_11_gram225_right.bind (run row30328Orientation.signs 32 0x853232a082b6a2b5865382536572a3726372a072a051a1b086a0b2a082a072a032a0531063b882b6a2b586758073a853a6726572a372b271b071a051a1b071b072a032a03170b3105310a8b7a2b5b1a587656572a372a1723172a0726072b052b271b071a051a1b071b032706520721072b5a0b571a5a1726072b052b271b071a0517120721072b571a5b0a5a1b2b2a12150)) = box30328_11_gram227_run0 := by decide +kernel

private def box30328_11_gram227_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram227_run0.bind (run row30328Orientation.signs 32 0x853232a082b6a2b5865382536572a3726372a072a051a1b086a0b2a082a072a032a0531063b882b6a2b586758073a853a6726572a372b271b071a051a1b071b072a032a03170b3105310a8b7a2b5b1a58765))).map Grid.toRows)
private def box30328_11_gram227_run32 : Option (Grid 12) := box30328_11_gram227_run32Rows.map Grid.ofRows
private theorem box30328_11_gram227_run32_eq : (box30328_11_gram227_run0.bind (run row30328Orientation.signs 32 0x853232a082b6a2b5865382536572a3726372a072a051a1b086a0b2a082a072a032a0531063b882b6a2b586758073a853a6726572a372b271b071a051a1b071b072a032a03170b3105310a8b7a2b5b1a58765)) = box30328_11_gram227_run32 := by decide +kernel

private def box30328_11_gram227_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram227_run32.bind (run row30328Orientation.signs 9 0x853232a082b6a2b5865382536572a3726372))).map Grid.toRows)
private def box30328_11_gram227_run64 : Option (Grid 12) := box30328_11_gram227_run64Rows.map Grid.ofRows
private theorem box30328_11_gram227_run64_eq : (box30328_11_gram227_run32.bind (run row30328Orientation.signs 9 0x853232a082b6a2b5865382536572a3726372)) = box30328_11_gram227_run64 := by decide +kernel

private theorem box30328_11_gram227_run : box30328_11_gram225_right.bind (run row30328Orientation.signs 73 0x853232a082b6a2b5865382536572a3726372a072a051a1b086a0b2a082a072a032a0531063b882b6a2b586758073a853a6726572a372b271b071a051a1b071b072a032a03170b3105310a8b7a2b5b1a587656572a372a1723172a0726072b052b271b071a051a1b071b032706520721072b5a0b571a5a1726072b052b271b071a0517120721072b571a5b0a5a1b2b2a12150) = box30328_11_gram227_run64 :=
  run_from_eq row30328Orientation.signs 32 41 0x853232a082b6a2b5865382536572a3726372a072a051a1b086a0b2a082a072a032a0531063b882b6a2b586758073a853a6726572a372b271b071a051a1b071b072a032a03170b3105310a8b7a2b5b1a587656572a372a1723172a0726072b052b271b071a051a1b071b032706520721072b5a0b571a5a1726072b052b271b071a0517120721072b571a5b0a5a1b2b2a12150 box30328_11_gram227_run0_eq (run_from_eq row30328Orientation.signs 32 9 0x853232a082b6a2b5865382536572a3726372a072a051a1b086a0b2a082a072a032a0531063b882b6a2b586758073a853a6726572a372b271b071a051a1b071b072a032a03170b3105310a8b7a2b5b1a58765 box30328_11_gram227_run32_eq (box30328_11_gram227_run64_eq))

def box30328_11_gram227 : Tree 12 := .close 73 0x853232a082b6a2b5865382536572a3726372a072a051a1b086a0b2a082a072a032a0531063b882b6a2b586758073a853a6726572a372b271b071a051a1b071b072a032a03170b3105310a8b7a2b5b1a587656572a372a1723172a0726072b052b271b071a051a1b071b032706520721072b5a0b571a5a1726072b052b271b071a0517120721072b571a5b0a5a1b2b2a12150
private theorem box30328_11_gram227_checked : box30328_11_gram227.checkToFrom row30328Orientation.signs (fun _ => false) box30328_11_gram225_right = true :=
  Tree.checkToFrom_close_eq box30328_11_gram227_run (by decide +kernel)

def box30328_11_gram225 : Tree 12 := .split 1 0xba75 0 5 (171039327981248) box30328_11_gram226 box30328_11_gram227
private theorem box30328_11_gram225_checked : box30328_11_gram225.checkToFrom row30328Orientation.signs (fun _ => false) box30328_11_gram224_left = true :=
  Tree.checkToFrom_split_eq box30328_11_gram225_run box30328_11_gram225_left_eq box30328_11_gram225_right_eq box30328_11_gram226_checked box30328_11_gram227_checked

private def box30328_11_gram228_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram224_right.bind (run row30328Orientation.signs 5 0x72a065b765a7a0b5ba75))).map Grid.toRows)
private def box30328_11_gram228_run0 : Option (Grid 12) := box30328_11_gram228_run0Rows.map Grid.ofRows
private theorem box30328_11_gram228_run0_eq : (box30328_11_gram224_right.bind (run row30328Orientation.signs 5 0x72a065b765a7a0b5ba75)) = box30328_11_gram228_run0 := by decide +kernel

private theorem box30328_11_gram228_run : box30328_11_gram224_right.bind (run row30328Orientation.signs 5 0x72a065b765a7a0b5ba75) = box30328_11_gram228_run0 :=
  box30328_11_gram228_run0_eq

private def box30328_11_gram228_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_11_gram228_run0 0 0 0 5 (171039327981248) false).map Grid.toRows)
private def box30328_11_gram228_left : Option (Grid 12) := box30328_11_gram228_leftRows.map Grid.ofRows
private theorem box30328_11_gram228_left_eq : splitChild? row30328Orientation.signs box30328_11_gram228_run0 0 0 0 5 (171039327981248) false = box30328_11_gram228_left := by decide +kernel

private def box30328_11_gram228_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_11_gram228_run0 0 0 0 5 (171039327981248) true).map Grid.toRows)
private def box30328_11_gram228_right : Option (Grid 12) := box30328_11_gram228_rightRows.map Grid.ofRows
private theorem box30328_11_gram228_right_eq : splitChild? row30328Orientation.signs box30328_11_gram228_run0 0 0 0 5 (171039327981248) true = box30328_11_gram228_right := by decide +kernel

private def box30328_11_gram229_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram228_left.bind (run row30328Orientation.signs 20 0xb710b0a7b1a571a5a175b075a172b052b271a051a12071207210a0b772b571a5a152b052b2512150))).map Grid.toRows)
private def box30328_11_gram229_run0 : Option (Grid 12) := box30328_11_gram229_run0Rows.map Grid.ofRows
private theorem box30328_11_gram229_run0_eq : (box30328_11_gram228_left.bind (run row30328Orientation.signs 20 0xb710b0a7b1a571a5a175b075a172b052b271a051a12071207210a0b772b571a5a152b052b2512150)) = box30328_11_gram229_run0 := by decide +kernel

private theorem box30328_11_gram229_run : box30328_11_gram228_left.bind (run row30328Orientation.signs 20 0xb710b0a7b1a571a5a175b075a172b052b271a051a12071207210a0b772b571a5a152b052b2512150) = box30328_11_gram229_run0 :=
  box30328_11_gram229_run0_eq

def box30328_11_gram229 : Tree 12 := .close 20 0xb710b0a7b1a571a5a175b075a172b052b271a051a12071207210a0b772b571a5a152b052b2512150
private theorem box30328_11_gram229_checked : box30328_11_gram229.checkToFrom row30328Orientation.signs (fun _ => false) box30328_11_gram228_left = true :=
  Tree.checkToFrom_close_eq box30328_11_gram229_run (by decide +kernel)

private def box30328_11_gram230_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram228_right.bind (run row30328Orientation.signs 32 0x875353828572873282a072a032a082b6a2b5a8758675b275876580736572a372a072a051327053107210a8b772b571a5a17587656572a1723172b271327065207120721072b571a5a1526052b2512150))).map Grid.toRows)
private def box30328_11_gram230_run0 : Option (Grid 12) := box30328_11_gram230_run0Rows.map Grid.ofRows
private theorem box30328_11_gram230_run0_eq : (box30328_11_gram228_right.bind (run row30328Orientation.signs 32 0x875353828572873282a072a032a082b6a2b5a8758675b275876580736572a372a072a051327053107210a8b772b571a5a17587656572a1723172b271327065207120721072b571a5a1526052b2512150)) = box30328_11_gram230_run0 := by decide +kernel

private def box30328_11_gram230_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram230_run0.bind (run row30328Orientation.signs 8 0x875353828572873282a072a032a082b6))).map Grid.toRows)
private def box30328_11_gram230_run32 : Option (Grid 12) := box30328_11_gram230_run32Rows.map Grid.ofRows
private theorem box30328_11_gram230_run32_eq : (box30328_11_gram230_run0.bind (run row30328Orientation.signs 8 0x875353828572873282a072a032a082b6)) = box30328_11_gram230_run32 := by decide +kernel

private theorem box30328_11_gram230_run : box30328_11_gram228_right.bind (run row30328Orientation.signs 40 0x875353828572873282a072a032a082b6a2b5a8758675b275876580736572a372a072a051327053107210a8b772b571a5a17587656572a1723172b271327065207120721072b571a5a1526052b2512150) = box30328_11_gram230_run32 :=
  run_from_eq row30328Orientation.signs 32 8 0x875353828572873282a072a032a082b6a2b5a8758675b275876580736572a372a072a051327053107210a8b772b571a5a17587656572a1723172b271327065207120721072b571a5a1526052b2512150 box30328_11_gram230_run0_eq (box30328_11_gram230_run32_eq)

def box30328_11_gram230 : Tree 12 := .close 40 0x875353828572873282a072a032a082b6a2b5a8758675b275876580736572a372a072a051327053107210a8b772b571a5a17587656572a1723172b271327065207120721072b571a5a1526052b2512150
private theorem box30328_11_gram230_checked : box30328_11_gram230.checkToFrom row30328Orientation.signs (fun _ => false) box30328_11_gram228_right = true :=
  Tree.checkToFrom_close_eq box30328_11_gram230_run (by decide +kernel)

def box30328_11_gram228 : Tree 12 := .split 5 0x72a065b765a7a0b5ba75 0 5 (171039327981248) box30328_11_gram229 box30328_11_gram230
private theorem box30328_11_gram228_checked : box30328_11_gram228.checkToFrom row30328Orientation.signs (fun _ => false) box30328_11_gram224_right = true :=
  Tree.checkToFrom_split_eq box30328_11_gram228_run box30328_11_gram228_left_eq box30328_11_gram228_right_eq box30328_11_gram229_checked box30328_11_gram230_checked

def box30328_11_gram224 : Tree 12 := .split 0 0x0 5 7 (-139553239845029) box30328_11_gram225 box30328_11_gram228
private theorem box30328_11_gram224_checked : box30328_11_gram224.checkToFrom row30328Orientation.signs (fun _ => false) box30328_11_gram223_left = true :=
  Tree.checkToFrom_split_eq box30328_11_gram224_run box30328_11_gram224_left_eq box30328_11_gram224_right_eq box30328_11_gram225_checked box30328_11_gram228_checked

private def box30328_11_gram231_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram223_right.bind (run row30328Orientation.signs 2 0xa0737230))).map Grid.toRows)
private def box30328_11_gram231_run0 : Option (Grid 12) := box30328_11_gram231_run0Rows.map Grid.ofRows
private theorem box30328_11_gram231_run0_eq : (box30328_11_gram223_right.bind (run row30328Orientation.signs 2 0xa0737230)) = box30328_11_gram231_run0 := by decide +kernel

private theorem box30328_11_gram231_run : box30328_11_gram223_right.bind (run row30328Orientation.signs 2 0xa0737230) = box30328_11_gram231_run0 :=
  box30328_11_gram231_run0_eq

private def box30328_11_gram231_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_11_gram231_run0 0 0 5 7 (-139553239845029) false).map Grid.toRows)
private def box30328_11_gram231_left : Option (Grid 12) := box30328_11_gram231_leftRows.map Grid.ofRows
private theorem box30328_11_gram231_left_eq : splitChild? row30328Orientation.signs box30328_11_gram231_run0 0 0 5 7 (-139553239845029) false = box30328_11_gram231_left := by decide +kernel

private def box30328_11_gram231_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_11_gram231_run0 0 0 5 7 (-139553239845029) true).map Grid.toRows)
private def box30328_11_gram231_right : Option (Grid 12) := box30328_11_gram231_rightRows.map Grid.ofRows
private theorem box30328_11_gram231_right_eq : splitChild? row30328Orientation.signs box30328_11_gram231_run0 0 0 5 7 (-139553239845029) true = box30328_11_gram231_right := by decide +kernel

private def box30328_11_gram232_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram231_left.bind (run row30328Orientation.signs 16 0x72b5a0b5b052b2a06372b052b2a0327072b5a0b5b052b2a072a0a0b5b0a5ba75))).map Grid.toRows)
private def box30328_11_gram232_run0 : Option (Grid 12) := box30328_11_gram232_run0Rows.map Grid.ofRows
private theorem box30328_11_gram232_run0_eq : (box30328_11_gram231_left.bind (run row30328Orientation.signs 16 0x72b5a0b5b052b2a06372b052b2a0327072b5a0b5b052b2a072a0a0b5b0a5ba75)) = box30328_11_gram232_run0 := by decide +kernel

private theorem box30328_11_gram232_run : box30328_11_gram231_left.bind (run row30328Orientation.signs 16 0x72b5a0b5b052b2a06372b052b2a0327072b5a0b5b052b2a072a0a0b5b0a5ba75) = box30328_11_gram232_run0 :=
  box30328_11_gram232_run0_eq

private def box30328_11_gram232_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_11_gram232_run0 0 0 0 7 (101108986783525) false).map Grid.toRows)
private def box30328_11_gram232_left : Option (Grid 12) := box30328_11_gram232_leftRows.map Grid.ofRows
private theorem box30328_11_gram232_left_eq : splitChild? row30328Orientation.signs box30328_11_gram232_run0 0 0 0 7 (101108986783525) false = box30328_11_gram232_left := by decide +kernel

private def box30328_11_gram232_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_11_gram232_run0 0 0 0 7 (101108986783525) true).map Grid.toRows)
private def box30328_11_gram232_right : Option (Grid 12) := box30328_11_gram232_rightRows.map Grid.ofRows
private theorem box30328_11_gram232_right_eq : splitChild? row30328Orientation.signs box30328_11_gram232_run0 0 0 0 7 (101108986783525) true = box30328_11_gram232_right := by decide +kernel

private def box30328_11_gram233_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram232_left.bind (run row30328Orientation.signs 32 0x6520658760877685867587658073876387628732653272a063708730652063b882b680b68253a051a1b086708230b310b3a580738753a0726072b052b07171305310321072a03170713072b571a53172a051a1b071b0b2a072a0327072b571a5b052b071a051a1b0b2a0713071a53172a072b052a1b0b2a072a0327072b571a5a072b052a1b0b2a072a0))).map Grid.toRows)
private def box30328_11_gram233_run0 : Option (Grid 12) := box30328_11_gram233_run0Rows.map Grid.ofRows
private theorem box30328_11_gram233_run0_eq : (box30328_11_gram232_left.bind (run row30328Orientation.signs 32 0x6520658760877685867587658073876387628732653272a063708730652063b882b680b68253a051a1b086708230b310b3a580738753a0726072b052b07171305310321072a03170713072b571a53172a051a1b071b0b2a072a0327072b571a5b052b071a051a1b0b2a0713071a53172a072b052a1b0b2a072a0327072b571a5a072b052a1b0b2a072a0)) = box30328_11_gram233_run0 := by decide +kernel

private def box30328_11_gram233_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram233_run0.bind (run row30328Orientation.signs 32 0x6520658760877685867587658073876387628732653272a063708730652063b882b680b68253a051a1b086708230b310b3a580738753a0726072b052b07171305310321072a031707130))).map Grid.toRows)
private def box30328_11_gram233_run32 : Option (Grid 12) := box30328_11_gram233_run32Rows.map Grid.ofRows
private theorem box30328_11_gram233_run32_eq : (box30328_11_gram233_run0.bind (run row30328Orientation.signs 32 0x6520658760877685867587658073876387628732653272a063708730652063b882b680b68253a051a1b086708230b310b3a580738753a0726072b052b07171305310321072a031707130)) = box30328_11_gram233_run32 := by decide +kernel

private def box30328_11_gram233_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram233_run32.bind (run row30328Orientation.signs 5 0x65206587608776858675))).map Grid.toRows)
private def box30328_11_gram233_run64 : Option (Grid 12) := box30328_11_gram233_run64Rows.map Grid.ofRows
private theorem box30328_11_gram233_run64_eq : (box30328_11_gram233_run32.bind (run row30328Orientation.signs 5 0x65206587608776858675)) = box30328_11_gram233_run64 := by decide +kernel

private theorem box30328_11_gram233_run : box30328_11_gram232_left.bind (run row30328Orientation.signs 69 0x6520658760877685867587658073876387628732653272a063708730652063b882b680b68253a051a1b086708230b310b3a580738753a0726072b052b07171305310321072a03170713072b571a53172a051a1b071b0b2a072a0327072b571a5b052b071a051a1b0b2a0713071a53172a072b052a1b0b2a072a0327072b571a5a072b052a1b0b2a072a0) = box30328_11_gram233_run64 :=
  run_from_eq row30328Orientation.signs 32 37 0x6520658760877685867587658073876387628732653272a063708730652063b882b680b68253a051a1b086708230b310b3a580738753a0726072b052b07171305310321072a03170713072b571a53172a051a1b071b0b2a072a0327072b571a5b052b071a051a1b0b2a0713071a53172a072b052a1b0b2a072a0327072b571a5a072b052a1b0b2a072a0 box30328_11_gram233_run0_eq (run_from_eq row30328Orientation.signs 32 5 0x6520658760877685867587658073876387628732653272a063708730652063b882b680b68253a051a1b086708230b310b3a580738753a0726072b052b07171305310321072a031707130 box30328_11_gram233_run32_eq (box30328_11_gram233_run64_eq))

def box30328_11_gram233 : Tree 12 := .close 69 0x6520658760877685867587658073876387628732653272a063708730652063b882b680b68253a051a1b086708230b310b3a580738753a0726072b052b07171305310321072a03170713072b571a53172a051a1b071b0b2a072a0327072b571a5b052b071a051a1b0b2a0713071a53172a072b052a1b0b2a072a0327072b571a5a072b052a1b0b2a072a0
private theorem box30328_11_gram233_checked : box30328_11_gram233.checkToFrom row30328Orientation.signs (fun _ => false) box30328_11_gram232_left = true :=
  Tree.checkToFrom_close_eq box30328_11_gram233_run (by decide +kernel)

private def box30328_11_gram234_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram232_right.bind (run row30328Orientation.signs 31 0x8765873065206073805263b882b6825386706370823080738753b31053103170713071a531726072a1b0327072b5a0b571a5b052a1b0b2a072a0b0a5a073))).map Grid.toRows)
private def box30328_11_gram234_run0 : Option (Grid 12) := box30328_11_gram234_run0Rows.map Grid.ofRows
private theorem box30328_11_gram234_run0_eq : (box30328_11_gram232_right.bind (run row30328Orientation.signs 31 0x8765873065206073805263b882b6825386706370823080738753b31053103170713071a531726072a1b0327072b5a0b571a5b052a1b0b2a072a0b0a5a073)) = box30328_11_gram234_run0 := by decide +kernel

private theorem box30328_11_gram234_run : box30328_11_gram232_right.bind (run row30328Orientation.signs 31 0x8765873065206073805263b882b6825386706370823080738753b31053103170713071a531726072a1b0327072b5a0b571a5b052a1b0b2a072a0b0a5a073) = box30328_11_gram234_run0 :=
  box30328_11_gram234_run0_eq

def box30328_11_gram234 : Tree 12 := .close 31 0x8765873065206073805263b882b6825386706370823080738753b31053103170713071a531726072a1b0327072b5a0b571a5b052a1b0b2a072a0b0a5a073
private theorem box30328_11_gram234_checked : box30328_11_gram234.checkToFrom row30328Orientation.signs (fun _ => false) box30328_11_gram232_right = true :=
  Tree.checkToFrom_close_eq box30328_11_gram234_run (by decide +kernel)

def box30328_11_gram232 : Tree 12 := .split 16 0x72b5a0b5b052b2a06372b052b2a0327072b5a0b5b052b2a072a0a0b5b0a5ba75 0 7 (101108986783525) box30328_11_gram233 box30328_11_gram234
private theorem box30328_11_gram232_checked : box30328_11_gram232.checkToFrom row30328Orientation.signs (fun _ => false) box30328_11_gram231_left = true :=
  Tree.checkToFrom_split_eq box30328_11_gram232_run box30328_11_gram232_left_eq box30328_11_gram232_right_eq box30328_11_gram233_checked box30328_11_gram234_checked

private def box30328_11_gram235_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram231_right.bind (run row30328Orientation.signs 8 0x72a065b7b3a787b5a0b571a5b0a5ba75))).map Grid.toRows)
private def box30328_11_gram235_run0 : Option (Grid 12) := box30328_11_gram235_run0Rows.map Grid.ofRows
private theorem box30328_11_gram235_run0_eq : (box30328_11_gram231_right.bind (run row30328Orientation.signs 8 0x72a065b7b3a787b5a0b571a5b0a5ba75)) = box30328_11_gram235_run0 := by decide +kernel

private theorem box30328_11_gram235_run : box30328_11_gram231_right.bind (run row30328Orientation.signs 8 0x72a065b7b3a787b5a0b571a5b0a5ba75) = box30328_11_gram235_run0 :=
  box30328_11_gram235_run0_eq

private def box30328_11_gram235_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_11_gram235_run0 0 0 0 7 (101108986783525) false).map Grid.toRows)
private def box30328_11_gram235_left : Option (Grid 12) := box30328_11_gram235_leftRows.map Grid.ofRows
private theorem box30328_11_gram235_left_eq : splitChild? row30328Orientation.signs box30328_11_gram235_run0 0 0 0 7 (101108986783525) false = box30328_11_gram235_left := by decide +kernel

private def box30328_11_gram235_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_11_gram235_run0 0 0 0 7 (101108986783525) true).map Grid.toRows)
private def box30328_11_gram235_right : Option (Grid 12) := box30328_11_gram235_rightRows.map Grid.ofRows
private theorem box30328_11_gram235_right_eq : splitChild? row30328Orientation.signs box30328_11_gram235_run0 0 0 0 7 (101108986783525) true = box30328_11_gram235_right := by decide +kernel

private def box30328_11_gram236_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram235_left.bind (run row30328Orientation.signs 32 0x763063b886536572607272a0b3706370b310531063b8a2b572b5b1a58675b2756572a072b052b271b071a051a1b072a0317071306520b310a2b572b5b1a571a5a1723172a0726072b052b271b07172a03270713072b571a53172a072a1b072a0327071303120b2a771a5a172a07272a032707120a0b772b56372b0523270b2a7b0a772a0))).map Grid.toRows)
private def box30328_11_gram236_run0 : Option (Grid 12) := box30328_11_gram236_run0Rows.map Grid.ofRows
private theorem box30328_11_gram236_run0_eq : (box30328_11_gram235_left.bind (run row30328Orientation.signs 32 0x763063b886536572607272a0b3706370b310531063b8a2b572b5b1a58675b2756572a072b052b271b071a051a1b072a0317071306520b310a2b572b5b1a571a5a1723172a0726072b052b271b07172a03270713072b571a53172a072a1b072a0327071303120b2a771a5a172a07272a032707120a0b772b56372b0523270b2a7b0a772a0)) = box30328_11_gram236_run0 := by decide +kernel

private def box30328_11_gram236_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram236_run0.bind (run row30328Orientation.signs 32 0x763063b886536572607272a0b3706370b310531063b8a2b572b5b1a58675b2756572a072b052b271b071a051a1b072a0317071306520b310a2b572b5b1a571a5a1723172))).map Grid.toRows)
private def box30328_11_gram236_run32 : Option (Grid 12) := box30328_11_gram236_run32Rows.map Grid.ofRows
private theorem box30328_11_gram236_run32_eq : (box30328_11_gram236_run0.bind (run row30328Orientation.signs 32 0x763063b886536572607272a0b3706370b310531063b8a2b572b5b1a58675b2756572a072b052b271b071a051a1b072a0317071306520b310a2b572b5b1a571a5a1723172)) = box30328_11_gram236_run32 := by decide +kernel

private def box30328_11_gram236_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram236_run32.bind (run row30328Orientation.signs 2 0x763063b8))).map Grid.toRows)
private def box30328_11_gram236_run64 : Option (Grid 12) := box30328_11_gram236_run64Rows.map Grid.ofRows
private theorem box30328_11_gram236_run64_eq : (box30328_11_gram236_run32.bind (run row30328Orientation.signs 2 0x763063b8)) = box30328_11_gram236_run64 := by decide +kernel

private theorem box30328_11_gram236_run : box30328_11_gram235_left.bind (run row30328Orientation.signs 66 0x763063b886536572607272a0b3706370b310531063b8a2b572b5b1a58675b2756572a072b052b271b071a051a1b072a0317071306520b310a2b572b5b1a571a5a1723172a0726072b052b271b07172a03270713072b571a53172a072a1b072a0327071303120b2a771a5a172a07272a032707120a0b772b56372b0523270b2a7b0a772a0) = box30328_11_gram236_run64 :=
  run_from_eq row30328Orientation.signs 32 34 0x763063b886536572607272a0b3706370b310531063b8a2b572b5b1a58675b2756572a072b052b271b071a051a1b072a0317071306520b310a2b572b5b1a571a5a1723172a0726072b052b271b07172a03270713072b571a53172a072a1b072a0327071303120b2a771a5a172a07272a032707120a0b772b56372b0523270b2a7b0a772a0 box30328_11_gram236_run0_eq (run_from_eq row30328Orientation.signs 32 2 0x763063b886536572607272a0b3706370b310531063b8a2b572b5b1a58675b2756572a072b052b271b071a051a1b072a0317071306520b310a2b572b5b1a571a5a1723172 box30328_11_gram236_run32_eq (box30328_11_gram236_run64_eq))

def box30328_11_gram236 : Tree 12 := .close 66 0x763063b886536572607272a0b3706370b310531063b8a2b572b5b1a58675b2756572a072b052b271b071a051a1b072a0317071306520b310a2b572b5b1a571a5a1723172a0726072b052b271b07172a03270713072b571a53172a072a1b072a0327071303120b2a771a5a172a07272a032707120a0b772b56372b0523270b2a7b0a772a0
private theorem box30328_11_gram236_checked : box30328_11_gram236.checkToFrom row30328Orientation.signs (fun _ => false) box30328_11_gram235_left = true :=
  Tree.checkToFrom_close_eq box30328_11_gram236_run (by decide +kernel)

private def box30328_11_gram237_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram235_right.bind (run row30328Orientation.signs 32 0x852082b680b680736073865382536072b0526532b07182a032a063707130531063b8a8b753a782b6a2b571a58675b2758765b3a26572a372a1723172a07272a032a06520a2b572b571a5b275a372a172a072607272a03270a2b572b5a0b5b2a7b052b2a072a071303120b0a7a0b5b0a5a0738073637232707230))).map Grid.toRows)
private def box30328_11_gram237_run0 : Option (Grid 12) := box30328_11_gram237_run0Rows.map Grid.ofRows
private theorem box30328_11_gram237_run0_eq : (box30328_11_gram235_right.bind (run row30328Orientation.signs 32 0x852082b680b680736073865382536072b0526532b07182a032a063707130531063b8a8b753a782b6a2b571a58675b2758765b3a26572a372a1723172a07272a032a06520a2b572b571a5b275a372a172a072607272a03270a2b572b5a0b5b2a7b052b2a072a071303120b0a7a0b5b0a5a0738073637232707230)) = box30328_11_gram237_run0 := by decide +kernel

private def box30328_11_gram237_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram237_run0.bind (run row30328Orientation.signs 29 0x852082b680b680736073865382536072b0526532b07182a032a063707130531063b8a8b753a782b6a2b571a58675b2758765b3a26572a372a172))).map Grid.toRows)
private def box30328_11_gram237_run32 : Option (Grid 12) := box30328_11_gram237_run32Rows.map Grid.ofRows
private theorem box30328_11_gram237_run32_eq : (box30328_11_gram237_run0.bind (run row30328Orientation.signs 29 0x852082b680b680736073865382536072b0526532b07182a032a063707130531063b8a8b753a782b6a2b571a58675b2758765b3a26572a372a172)) = box30328_11_gram237_run32 := by decide +kernel

private theorem box30328_11_gram237_run : box30328_11_gram235_right.bind (run row30328Orientation.signs 61 0x852082b680b680736073865382536072b0526532b07182a032a063707130531063b8a8b753a782b6a2b571a58675b2758765b3a26572a372a1723172a07272a032a06520a2b572b571a5b275a372a172a072607272a03270a2b572b5a0b5b2a7b052b2a072a071303120b0a7a0b5b0a5a0738073637232707230) = box30328_11_gram237_run32 :=
  run_from_eq row30328Orientation.signs 32 29 0x852082b680b680736073865382536072b0526532b07182a032a063707130531063b8a8b753a782b6a2b571a58675b2758765b3a26572a372a1723172a07272a032a06520a2b572b571a5b275a372a172a072607272a03270a2b572b5a0b5b2a7b052b2a072a071303120b0a7a0b5b0a5a0738073637232707230 box30328_11_gram237_run0_eq (box30328_11_gram237_run32_eq)

def box30328_11_gram237 : Tree 12 := .close 61 0x852082b680b680736073865382536072b0526532b07182a032a063707130531063b8a8b753a782b6a2b571a58675b2758765b3a26572a372a1723172a07272a032a06520a2b572b571a5b275a372a172a072607272a03270a2b572b5a0b5b2a7b052b2a072a071303120b0a7a0b5b0a5a0738073637232707230
private theorem box30328_11_gram237_checked : box30328_11_gram237.checkToFrom row30328Orientation.signs (fun _ => false) box30328_11_gram235_right = true :=
  Tree.checkToFrom_close_eq box30328_11_gram237_run (by decide +kernel)

def box30328_11_gram235 : Tree 12 := .split 8 0x72a065b7b3a787b5a0b571a5b0a5ba75 0 7 (101108986783525) box30328_11_gram236 box30328_11_gram237
private theorem box30328_11_gram235_checked : box30328_11_gram235.checkToFrom row30328Orientation.signs (fun _ => false) box30328_11_gram231_right = true :=
  Tree.checkToFrom_split_eq box30328_11_gram235_run box30328_11_gram235_left_eq box30328_11_gram235_right_eq box30328_11_gram236_checked box30328_11_gram237_checked

def box30328_11_gram231 : Tree 12 := .split 2 0xa0737230 5 7 (-139553239845029) box30328_11_gram232 box30328_11_gram235
private theorem box30328_11_gram231_checked : box30328_11_gram231.checkToFrom row30328Orientation.signs (fun _ => false) box30328_11_gram223_right = true :=
  Tree.checkToFrom_split_eq box30328_11_gram231_run box30328_11_gram231_left_eq box30328_11_gram231_right_eq box30328_11_gram232_checked box30328_11_gram235_checked

def box30328_11_gram223 : Tree 12 := .split 4 0xa152b052b2512150 0 7 (89453929917238) box30328_11_gram224 box30328_11_gram231
theorem box30328_11_gram223_checked : box30328_11_gram223.checkToFrom row30328Orientation.signs (fun _ => false) box30328_11_gram222_left = true :=
  Tree.checkToFrom_split_eq box30328_11_gram223_run box30328_11_gram223_left_eq box30328_11_gram223_right_eq box30328_11_gram224_checked box30328_11_gram231_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
