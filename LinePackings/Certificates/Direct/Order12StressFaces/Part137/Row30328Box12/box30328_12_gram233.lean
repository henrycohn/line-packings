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
private theorem box30328_12_gram233_run : box30328_12_gram232_left.bind (run row30328Orientation.signs 0 0x0) = box30328_12_gram232_left :=
  run_from_zero row30328Orientation.signs 0 box30328_12_gram232_left

private def box30328_12_gram233_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_12_gram232_left 0 0 0 7 (89861023753827) false).map Grid.toRows)
private def box30328_12_gram233_left : Option (Grid 12) := box30328_12_gram233_leftRows.map Grid.ofRows
private theorem box30328_12_gram233_left_eq : splitChild? row30328Orientation.signs box30328_12_gram232_left 0 0 0 7 (89861023753827) false = box30328_12_gram233_left := by decide +kernel

private def box30328_12_gram233_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_12_gram232_left 0 0 0 7 (89861023753827) true).map Grid.toRows)
private def box30328_12_gram233_right : Option (Grid 12) := box30328_12_gram233_rightRows.map Grid.ofRows
private theorem box30328_12_gram233_right_eq : splitChild? row30328Orientation.signs box30328_12_gram232_left 0 0 0 7 (89861023753827) true = box30328_12_gram233_right := by decide +kernel

private theorem box30328_12_gram234_run : box30328_12_gram233_left.bind (run row30328Orientation.signs 0 0x0) = box30328_12_gram233_left :=
  run_from_zero row30328Orientation.signs 0 box30328_12_gram233_left

private def box30328_12_gram234_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_12_gram233_left 0 0 5 7 (-140054615874931) false).map Grid.toRows)
private def box30328_12_gram234_left : Option (Grid 12) := box30328_12_gram234_leftRows.map Grid.ofRows
private theorem box30328_12_gram234_left_eq : splitChild? row30328Orientation.signs box30328_12_gram233_left 0 0 5 7 (-140054615874931) false = box30328_12_gram234_left := by decide +kernel

private def box30328_12_gram234_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_12_gram233_left 0 0 5 7 (-140054615874931) true).map Grid.toRows)
private def box30328_12_gram234_right : Option (Grid 12) := box30328_12_gram234_rightRows.map Grid.ofRows
private theorem box30328_12_gram234_right_eq : splitChild? row30328Orientation.signs box30328_12_gram233_left 0 0 5 7 (-140054615874931) true = box30328_12_gram234_right := by decide +kernel

private def box30328_12_gram235_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram234_left.bind (run row30328Orientation.signs 1 0xba75))).map Grid.toRows)
private def box30328_12_gram235_run0 : Option (Grid 12) := box30328_12_gram235_run0Rows.map Grid.ofRows
private theorem box30328_12_gram235_run0_eq : (box30328_12_gram234_left.bind (run row30328Orientation.signs 1 0xba75)) = box30328_12_gram235_run0 := by decide +kernel

private theorem box30328_12_gram235_run : box30328_12_gram234_left.bind (run row30328Orientation.signs 1 0xba75) = box30328_12_gram235_run0 :=
  box30328_12_gram235_run0_eq

private def box30328_12_gram235_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_12_gram235_run0 0 0 0 5 (171290758699651) false).map Grid.toRows)
private def box30328_12_gram235_left : Option (Grid 12) := box30328_12_gram235_leftRows.map Grid.ofRows
private theorem box30328_12_gram235_left_eq : splitChild? row30328Orientation.signs box30328_12_gram235_run0 0 0 0 5 (171290758699651) false = box30328_12_gram235_left := by decide +kernel

private def box30328_12_gram235_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_12_gram235_run0 0 0 0 5 (171290758699651) true).map Grid.toRows)
private def box30328_12_gram235_right : Option (Grid 12) := box30328_12_gram235_rightRows.map Grid.ofRows
private theorem box30328_12_gram235_right_eq : splitChild? row30328Orientation.signs box30328_12_gram235_run0 0 0 0 5 (171290758699651) true = box30328_12_gram235_right := by decide +kernel

private def box30328_12_gram236_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram235_left.bind (run row30328Orientation.signs 32 0x876087308630762063b860b880b68073865365726072b052b271b07172a06370b310531063b8b1a58675a1758765b3a26572a37263723172a0726072a051a1b071b03270b17065207210a0b772b571a5a1726072b052b271b0717120721072b571a5b0a5a1b2b2a12150))).map Grid.toRows)
private def box30328_12_gram236_run0 : Option (Grid 12) := box30328_12_gram236_run0Rows.map Grid.ofRows
private theorem box30328_12_gram236_run0_eq : (box30328_12_gram235_left.bind (run row30328Orientation.signs 32 0x876087308630762063b860b880b68073865365726072b052b271b07172a06370b310531063b8b1a58675a1758765b3a26572a37263723172a0726072a051a1b071b03270b17065207210a0b772b571a5a1726072b052b271b0717120721072b571a5b0a5a1b2b2a12150)) = box30328_12_gram236_run0 := by decide +kernel

private def box30328_12_gram236_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram236_run0.bind (run row30328Orientation.signs 21 0x876087308630762063b860b880b68073865365726072b052b271b07172a06370b310531063b8b1a58675))).map Grid.toRows)
private def box30328_12_gram236_run32 : Option (Grid 12) := box30328_12_gram236_run32Rows.map Grid.ofRows
private theorem box30328_12_gram236_run32_eq : (box30328_12_gram236_run0.bind (run row30328Orientation.signs 21 0x876087308630762063b860b880b68073865365726072b052b271b07172a06370b310531063b8b1a58675)) = box30328_12_gram236_run32 := by decide +kernel

private theorem box30328_12_gram236_run : box30328_12_gram235_left.bind (run row30328Orientation.signs 53 0x876087308630762063b860b880b68073865365726072b052b271b07172a06370b310531063b8b1a58675a1758765b3a26572a37263723172a0726072a051a1b071b03270b17065207210a0b772b571a5a1726072b052b271b0717120721072b571a5b0a5a1b2b2a12150) = box30328_12_gram236_run32 :=
  run_from_eq row30328Orientation.signs 32 21 0x876087308630762063b860b880b68073865365726072b052b271b07172a06370b310531063b8b1a58675a1758765b3a26572a37263723172a0726072a051a1b071b03270b17065207210a0b772b571a5a1726072b052b271b0717120721072b571a5b0a5a1b2b2a12150 box30328_12_gram236_run0_eq (box30328_12_gram236_run32_eq)

def box30328_12_gram236 : Tree 12 := .close 53 0x876087308630762063b860b880b68073865365726072b052b271b07172a06370b310531063b8b1a58675a1758765b3a26572a37263723172a0726072a051a1b071b03270b17065207210a0b772b571a5a1726072b052b271b0717120721072b571a5b0a5a1b2b2a12150
private theorem box30328_12_gram236_checked : box30328_12_gram236.checkToFrom row30328Orientation.signs (fun _ => false) box30328_12_gram235_left = true :=
  Tree.checkToFrom_close_eq box30328_12_gram236_run (by decide +kernel)

private def box30328_12_gram237_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram235_right.bind (run row30328Orientation.signs 32 0x9184987291728172873271b072a032a0873082b680b692a6a2b582a3867382738073a853875397a2a372a0726072b052b271a051a6b0a1b072a063705310321063b892a6a2b5b1a58675a6726572a0726072b052b271b071a051a6b0a1b071b072a03170b310a8b7b1a571a5a1723172a0726072b052b271b071a051a1b0327065207120721072b5a0b571a56372a1726072b052b271b071a051a1b032707120721072b5a0b571a5b0a5a1b2b052b2512150))).map Grid.toRows)
private def box30328_12_gram237_run0 : Option (Grid 12) := box30328_12_gram237_run0Rows.map Grid.ofRows
private theorem box30328_12_gram237_run0_eq : (box30328_12_gram235_right.bind (run row30328Orientation.signs 32 0x9184987291728172873271b072a032a0873082b680b692a6a2b582a3867382738073a853875397a2a372a0726072b052b271a051a6b0a1b072a063705310321063b892a6a2b5b1a58675a6726572a0726072b052b271b071a051a6b0a1b071b072a03170b310a8b7b1a571a5a1723172a0726072b052b271b071a051a1b0327065207120721072b5a0b571a56372a1726072b052b271b071a051a1b032707120721072b5a0b571a5b0a5a1b2b052b2512150)) = box30328_12_gram237_run0 := by decide +kernel

private def box30328_12_gram237_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram237_run0.bind (run row30328Orientation.signs 32 0x9184987291728172873271b072a032a0873082b680b692a6a2b582a3867382738073a853875397a2a372a0726072b052b271a051a6b0a1b072a063705310321063b892a6a2b5b1a58675a6726572a0726072b052b271b071a051a6b0a1b071b072a03170b310a8b7b1a571a5a1723172a072))).map Grid.toRows)
private def box30328_12_gram237_run32 : Option (Grid 12) := box30328_12_gram237_run32Rows.map Grid.ofRows
private theorem box30328_12_gram237_run32_eq : (box30328_12_gram237_run0.bind (run row30328Orientation.signs 32 0x9184987291728172873271b072a032a0873082b680b692a6a2b582a3867382738073a853875397a2a372a0726072b052b271a051a6b0a1b072a063705310321063b892a6a2b5b1a58675a6726572a0726072b052b271b071a051a6b0a1b071b072a03170b310a8b7b1a571a5a1723172a072)) = box30328_12_gram237_run32 := by decide +kernel

private def box30328_12_gram237_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram237_run32.bind (run row30328Orientation.signs 25 0x9184987291728172873271b072a032a0873082b680b692a6a2b582a3867382738073a853875397a2a372a0726072b052b271))).map Grid.toRows)
private def box30328_12_gram237_run64 : Option (Grid 12) := box30328_12_gram237_run64Rows.map Grid.ofRows
private theorem box30328_12_gram237_run64_eq : (box30328_12_gram237_run32.bind (run row30328Orientation.signs 25 0x9184987291728172873271b072a032a0873082b680b692a6a2b582a3867382738073a853875397a2a372a0726072b052b271)) = box30328_12_gram237_run64 := by decide +kernel

private theorem box30328_12_gram237_run : box30328_12_gram235_right.bind (run row30328Orientation.signs 89 0x9184987291728172873271b072a032a0873082b680b692a6a2b582a3867382738073a853875397a2a372a0726072b052b271a051a6b0a1b072a063705310321063b892a6a2b5b1a58675a6726572a0726072b052b271b071a051a6b0a1b071b072a03170b310a8b7b1a571a5a1723172a0726072b052b271b071a051a1b0327065207120721072b5a0b571a56372a1726072b052b271b071a051a1b032707120721072b5a0b571a5b0a5a1b2b052b2512150) = box30328_12_gram237_run64 :=
  run_from_eq row30328Orientation.signs 32 57 0x9184987291728172873271b072a032a0873082b680b692a6a2b582a3867382738073a853875397a2a372a0726072b052b271a051a6b0a1b072a063705310321063b892a6a2b5b1a58675a6726572a0726072b052b271b071a051a6b0a1b071b072a03170b310a8b7b1a571a5a1723172a0726072b052b271b071a051a1b0327065207120721072b5a0b571a56372a1726072b052b271b071a051a1b032707120721072b5a0b571a5b0a5a1b2b052b2512150 box30328_12_gram237_run0_eq (run_from_eq row30328Orientation.signs 32 25 0x9184987291728172873271b072a032a0873082b680b692a6a2b582a3867382738073a853875397a2a372a0726072b052b271a051a6b0a1b072a063705310321063b892a6a2b5b1a58675a6726572a0726072b052b271b071a051a6b0a1b071b072a03170b310a8b7b1a571a5a1723172a072 box30328_12_gram237_run32_eq (box30328_12_gram237_run64_eq))

def box30328_12_gram237 : Tree 12 := .close 89 0x9184987291728172873271b072a032a0873082b680b692a6a2b582a3867382738073a853875397a2a372a0726072b052b271a051a6b0a1b072a063705310321063b892a6a2b5b1a58675a6726572a0726072b052b271b071a051a6b0a1b071b072a03170b310a8b7b1a571a5a1723172a0726072b052b271b071a051a1b0327065207120721072b5a0b571a56372a1726072b052b271b071a051a1b032707120721072b5a0b571a5b0a5a1b2b052b2512150
private theorem box30328_12_gram237_checked : box30328_12_gram237.checkToFrom row30328Orientation.signs (fun _ => false) box30328_12_gram235_right = true :=
  Tree.checkToFrom_close_eq box30328_12_gram237_run (by decide +kernel)

def box30328_12_gram235 : Tree 12 := .split 1 0xba75 0 5 (171290758699651) box30328_12_gram236 box30328_12_gram237
private theorem box30328_12_gram235_checked : box30328_12_gram235.checkToFrom row30328Orientation.signs (fun _ => false) box30328_12_gram234_left = true :=
  Tree.checkToFrom_split_eq box30328_12_gram235_run box30328_12_gram235_left_eq box30328_12_gram235_right_eq box30328_12_gram236_checked box30328_12_gram237_checked

private def box30328_12_gram238_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram234_right.bind (run row30328Orientation.signs 3 0x72a0a0b5ba75))).map Grid.toRows)
private def box30328_12_gram238_run0 : Option (Grid 12) := box30328_12_gram238_run0Rows.map Grid.ofRows
private theorem box30328_12_gram238_run0_eq : (box30328_12_gram234_right.bind (run row30328Orientation.signs 3 0x72a0a0b5ba75)) = box30328_12_gram238_run0 := by decide +kernel

private theorem box30328_12_gram238_run : box30328_12_gram234_right.bind (run row30328Orientation.signs 3 0x72a0a0b5ba75) = box30328_12_gram238_run0 :=
  box30328_12_gram238_run0_eq

private def box30328_12_gram238_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_12_gram238_run0 0 0 0 5 (171290758699651) false).map Grid.toRows)
private def box30328_12_gram238_left : Option (Grid 12) := box30328_12_gram238_leftRows.map Grid.ofRows
private theorem box30328_12_gram238_left_eq : splitChild? row30328Orientation.signs box30328_12_gram238_run0 0 0 0 5 (171290758699651) false = box30328_12_gram238_left := by decide +kernel

private def box30328_12_gram238_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_12_gram238_run0 0 0 0 5 (171290758699651) true).map Grid.toRows)
private def box30328_12_gram238_right : Option (Grid 12) := box30328_12_gram238_rightRows.map Grid.ofRows
private theorem box30328_12_gram238_right_eq : splitChild? row30328Orientation.signs box30328_12_gram238_run0 0 0 0 5 (171290758699651) true = box30328_12_gram238_right := by decide +kernel

private def box30328_12_gram239_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram238_left.bind (run row30328Orientation.signs 15 0x7150712072b571a5b271a12071207210a0b772b571a5a152b052b2512150))).map Grid.toRows)
private def box30328_12_gram239_run0 : Option (Grid 12) := box30328_12_gram239_run0Rows.map Grid.ofRows
private theorem box30328_12_gram239_run0_eq : (box30328_12_gram238_left.bind (run row30328Orientation.signs 15 0x7150712072b571a5b271a12071207210a0b772b571a5a152b052b2512150)) = box30328_12_gram239_run0 := by decide +kernel

private theorem box30328_12_gram239_run : box30328_12_gram238_left.bind (run row30328Orientation.signs 15 0x7150712072b571a5b271a12071207210a0b772b571a5a152b052b2512150) = box30328_12_gram239_run0 :=
  box30328_12_gram239_run0_eq

def box30328_12_gram239 : Tree 12 := .close 15 0x7150712072b571a5b271a12071207210a0b772b571a5a152b052b2512150
private theorem box30328_12_gram239_checked : box30328_12_gram239.checkToFrom row30328Orientation.signs (fun _ => false) box30328_12_gram238_left = true :=
  Tree.checkToFrom_close_eq box30328_12_gram239_run (by decide +kernel)

private def box30328_12_gram240_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram238_right.bind (run row30328Orientation.signs 32 0x9184987291728172873271b032a0873082b680b692a6a2b5867597a2a6726572a3726072b052b271b071a0513270721092a6a2b572b5b1a571a5b275a175a672a172b2717120721072b571a5b0a5a152b2512150))).map Grid.toRows)
private def box30328_12_gram240_run0 : Option (Grid 12) := box30328_12_gram240_run0Rows.map Grid.ofRows
private theorem box30328_12_gram240_run0_eq : (box30328_12_gram238_right.bind (run row30328Orientation.signs 32 0x9184987291728172873271b032a0873082b680b692a6a2b5867597a2a6726572a3726072b052b271b071a0513270721092a6a2b572b5b1a571a5b275a175a672a172b2717120721072b571a5b0a5a152b2512150)) = box30328_12_gram240_run0 := by decide +kernel

private def box30328_12_gram240_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram240_run0.bind (run row30328Orientation.signs 10 0x9184987291728172873271b032a0873082b680b6))).map Grid.toRows)
private def box30328_12_gram240_run32 : Option (Grid 12) := box30328_12_gram240_run32Rows.map Grid.ofRows
private theorem box30328_12_gram240_run32_eq : (box30328_12_gram240_run0.bind (run row30328Orientation.signs 10 0x9184987291728172873271b032a0873082b680b6)) = box30328_12_gram240_run32 := by decide +kernel

private theorem box30328_12_gram240_run : box30328_12_gram238_right.bind (run row30328Orientation.signs 42 0x9184987291728172873271b032a0873082b680b692a6a2b5867597a2a6726572a3726072b052b271b071a0513270721092a6a2b572b5b1a571a5b275a175a672a172b2717120721072b571a5b0a5a152b2512150) = box30328_12_gram240_run32 :=
  run_from_eq row30328Orientation.signs 32 10 0x9184987291728172873271b032a0873082b680b692a6a2b5867597a2a6726572a3726072b052b271b071a0513270721092a6a2b572b5b1a571a5b275a175a672a172b2717120721072b571a5b0a5a152b2512150 box30328_12_gram240_run0_eq (box30328_12_gram240_run32_eq)

def box30328_12_gram240 : Tree 12 := .close 42 0x9184987291728172873271b032a0873082b680b692a6a2b5867597a2a6726572a3726072b052b271b071a0513270721092a6a2b572b5b1a571a5b275a175a672a172b2717120721072b571a5b0a5a152b2512150
private theorem box30328_12_gram240_checked : box30328_12_gram240.checkToFrom row30328Orientation.signs (fun _ => false) box30328_12_gram238_right = true :=
  Tree.checkToFrom_close_eq box30328_12_gram240_run (by decide +kernel)

def box30328_12_gram238 : Tree 12 := .split 3 0x72a0a0b5ba75 0 5 (171290758699651) box30328_12_gram239 box30328_12_gram240
private theorem box30328_12_gram238_checked : box30328_12_gram238.checkToFrom row30328Orientation.signs (fun _ => false) box30328_12_gram234_right = true :=
  Tree.checkToFrom_split_eq box30328_12_gram238_run box30328_12_gram238_left_eq box30328_12_gram238_right_eq box30328_12_gram239_checked box30328_12_gram240_checked

def box30328_12_gram234 : Tree 12 := .split 0 0x0 5 7 (-140054615874931) box30328_12_gram235 box30328_12_gram238
private theorem box30328_12_gram234_checked : box30328_12_gram234.checkToFrom row30328Orientation.signs (fun _ => false) box30328_12_gram233_left = true :=
  Tree.checkToFrom_split_eq box30328_12_gram234_run box30328_12_gram234_left_eq box30328_12_gram234_right_eq box30328_12_gram235_checked box30328_12_gram238_checked

private def box30328_12_gram241_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram233_right.bind (run row30328Orientation.signs 1 0xa073))).map Grid.toRows)
private def box30328_12_gram241_run0 : Option (Grid 12) := box30328_12_gram241_run0Rows.map Grid.ofRows
private theorem box30328_12_gram241_run0_eq : (box30328_12_gram233_right.bind (run row30328Orientation.signs 1 0xa073)) = box30328_12_gram241_run0 := by decide +kernel

private theorem box30328_12_gram241_run : box30328_12_gram233_right.bind (run row30328Orientation.signs 1 0xa073) = box30328_12_gram241_run0 :=
  box30328_12_gram241_run0_eq

private def box30328_12_gram241_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_12_gram241_run0 0 0 5 7 (-140054615874931) false).map Grid.toRows)
private def box30328_12_gram241_left : Option (Grid 12) := box30328_12_gram241_leftRows.map Grid.ofRows
private theorem box30328_12_gram241_left_eq : splitChild? row30328Orientation.signs box30328_12_gram241_run0 0 0 5 7 (-140054615874931) false = box30328_12_gram241_left := by decide +kernel

private def box30328_12_gram241_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_12_gram241_run0 0 0 5 7 (-140054615874931) true).map Grid.toRows)
private def box30328_12_gram241_right : Option (Grid 12) := box30328_12_gram241_rightRows.map Grid.ofRows
private theorem box30328_12_gram241_right_eq : splitChild? row30328Orientation.signs box30328_12_gram241_run0 0 0 5 7 (-140054615874931) true = box30328_12_gram241_right := by decide +kernel

private def box30328_12_gram242_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram241_left.bind (run row30328Orientation.signs 14 0x6372b052b2a0327072b5a0b5b052b2a072a0a0b5b052b2a5b0a5ba75))).map Grid.toRows)
private def box30328_12_gram242_run0 : Option (Grid 12) := box30328_12_gram242_run0Rows.map Grid.ofRows
private theorem box30328_12_gram242_run0_eq : (box30328_12_gram241_left.bind (run row30328Orientation.signs 14 0x6372b052b2a0327072b5a0b5b052b2a072a0a0b5b052b2a5b0a5ba75)) = box30328_12_gram242_run0 := by decide +kernel

private theorem box30328_12_gram242_run : box30328_12_gram241_left.bind (run row30328Orientation.signs 14 0x6372b052b2a0327072b5a0b5b052b2a072a0a0b5b052b2a5b0a5ba75) = box30328_12_gram242_run0 :=
  box30328_12_gram242_run0_eq

private def box30328_12_gram242_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_12_gram242_run0 0 0 0 5 (171290758699651) false).map Grid.toRows)
private def box30328_12_gram242_left : Option (Grid 12) := box30328_12_gram242_leftRows.map Grid.ofRows
private theorem box30328_12_gram242_left_eq : splitChild? row30328Orientation.signs box30328_12_gram242_run0 0 0 0 5 (171290758699651) false = box30328_12_gram242_left := by decide +kernel

private def box30328_12_gram242_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_12_gram242_run0 0 0 0 5 (171290758699651) true).map Grid.toRows)
private def box30328_12_gram242_right : Option (Grid 12) := box30328_12_gram242_rightRows.map Grid.ofRows
private theorem box30328_12_gram242_right_eq : splitChild? row30328Orientation.signs box30328_12_gram242_run0 0 0 0 5 (171290758699651) true = box30328_12_gram242_right := by decide +kernel

private def box30328_12_gram243_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram242_left.bind (run row30328Orientation.signs 32 0x80528532825082b6867380738762805286a072a0637063b882b6a8538253a672a051a1b0b3a086708230a8b7a0b580738753a3726072b052b2a072a05310321031703172a051a1b071b072a032a0b0a5a3727120721072b5a0b571a5b052a051a1b0b2a03270721072b5a0b571a5b0a5b052a051a1b02150))).map Grid.toRows)
private def box30328_12_gram243_run0 : Option (Grid 12) := box30328_12_gram243_run0Rows.map Grid.ofRows
private theorem box30328_12_gram243_run0_eq : (box30328_12_gram242_left.bind (run row30328Orientation.signs 32 0x80528532825082b6867380738762805286a072a0637063b882b6a8538253a672a051a1b0b3a086708230a8b7a0b580738753a3726072b052b2a072a05310321031703172a051a1b071b072a032a0b0a5a3727120721072b5a0b571a5b052a051a1b0b2a03270721072b5a0b571a5b0a5b052a051a1b02150)) = box30328_12_gram243_run0 := by decide +kernel

private def box30328_12_gram243_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram243_run0.bind (run row30328Orientation.signs 28 0x80528532825082b6867380738762805286a072a0637063b882b6a8538253a672a051a1b0b3a086708230a8b7a0b580738753a3726072b052))).map Grid.toRows)
private def box30328_12_gram243_run32 : Option (Grid 12) := box30328_12_gram243_run32Rows.map Grid.ofRows
private theorem box30328_12_gram243_run32_eq : (box30328_12_gram243_run0.bind (run row30328Orientation.signs 28 0x80528532825082b6867380738762805286a072a0637063b882b6a8538253a672a051a1b0b3a086708230a8b7a0b580738753a3726072b052)) = box30328_12_gram243_run32 := by decide +kernel

private theorem box30328_12_gram243_run : box30328_12_gram242_left.bind (run row30328Orientation.signs 60 0x80528532825082b6867380738762805286a072a0637063b882b6a8538253a672a051a1b0b3a086708230a8b7a0b580738753a3726072b052b2a072a05310321031703172a051a1b071b072a032a0b0a5a3727120721072b5a0b571a5b052a051a1b0b2a03270721072b5a0b571a5b0a5b052a051a1b02150) = box30328_12_gram243_run32 :=
  run_from_eq row30328Orientation.signs 32 28 0x80528532825082b6867380738762805286a072a0637063b882b6a8538253a672a051a1b0b3a086708230a8b7a0b580738753a3726072b052b2a072a05310321031703172a051a1b071b072a032a0b0a5a3727120721072b5a0b571a5b052a051a1b0b2a03270721072b5a0b571a5b0a5b052a051a1b02150 box30328_12_gram243_run0_eq (box30328_12_gram243_run32_eq)

def box30328_12_gram243 : Tree 12 := .close 60 0x80528532825082b6867380738762805286a072a0637063b882b6a8538253a672a051a1b0b3a086708230a8b7a0b580738753a3726072b052b2a072a05310321031703172a051a1b071b072a032a0b0a5a3727120721072b5a0b571a5b052a051a1b0b2a03270721072b5a0b571a5b0a5b052a051a1b02150
private theorem box30328_12_gram243_checked : box30328_12_gram243.checkToFrom row30328Orientation.signs (fun _ => false) box30328_12_gram242_left = true :=
  Tree.checkToFrom_close_eq box30328_12_gram243_run (by decide +kernel)

private def box30328_12_gram244_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram242_right.bind (run row30328Orientation.signs 32 0xa2b5b1a5b0a5807331726072b052a05187b0a1b0b2a072a032a07130a2b5a0b5b1a5b0a58073a3723172b052a05187b0a1b0b2a072a032a0a2b5a0b5b1a5b0a58073a372b052a05187b0a1b0b2a072a032a0a2b5b2a0a2b5a0b5b1a5b0a5a372b052a051a1b0b2a072a0a0b571a5b0a58073b052a05187b0a1b0b2a0327072b5a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052b2a02150))).map Grid.toRows)
private def box30328_12_gram244_run0 : Option (Grid 12) := box30328_12_gram244_run0Rows.map Grid.ofRows
private theorem box30328_12_gram244_run0_eq : (box30328_12_gram242_right.bind (run row30328Orientation.signs 32 0xa2b5b1a5b0a5807331726072b052a05187b0a1b0b2a072a032a07130a2b5a0b5b1a5b0a58073a3723172b052a05187b0a1b0b2a072a032a0a2b5a0b5b1a5b0a58073a372b052a05187b0a1b0b2a072a032a0a2b5b2a0a2b5a0b5b1a5b0a5a372b052a051a1b0b2a072a0a0b571a5b0a58073b052a05187b0a1b0b2a0327072b5a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052b2a02150)) = box30328_12_gram244_run0 := by decide +kernel

private def box30328_12_gram244_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram244_run0.bind (run row30328Orientation.signs 32 0xa2b5b1a5b0a5807331726072b052a05187b0a1b0b2a072a032a07130a2b5a0b5b1a5b0a58073a3723172b052a05187b0a1b0b2a072a032a0a2b5a0b5b1a5b0a58073a372b052a05187b0a1b0b2a072a032a0a2b5b2a0))).map Grid.toRows)
private def box30328_12_gram244_run32 : Option (Grid 12) := box30328_12_gram244_run32Rows.map Grid.ofRows
private theorem box30328_12_gram244_run32_eq : (box30328_12_gram244_run0.bind (run row30328Orientation.signs 32 0xa2b5b1a5b0a5807331726072b052a05187b0a1b0b2a072a032a07130a2b5a0b5b1a5b0a58073a3723172b052a05187b0a1b0b2a072a032a0a2b5a0b5b1a5b0a58073a372b052a05187b0a1b0b2a072a032a0a2b5b2a0)) = box30328_12_gram244_run32 := by decide +kernel

private def box30328_12_gram244_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram244_run32.bind (run row30328Orientation.signs 11 0xa2b5b1a5b0a5807331726072b052a05187b0a1b0b2a0))).map Grid.toRows)
private def box30328_12_gram244_run64 : Option (Grid 12) := box30328_12_gram244_run64Rows.map Grid.ofRows
private theorem box30328_12_gram244_run64_eq : (box30328_12_gram244_run32.bind (run row30328Orientation.signs 11 0xa2b5b1a5b0a5807331726072b052a05187b0a1b0b2a0)) = box30328_12_gram244_run64 := by decide +kernel

private theorem box30328_12_gram244_run : box30328_12_gram242_right.bind (run row30328Orientation.signs 75 0xa2b5b1a5b0a5807331726072b052a05187b0a1b0b2a072a032a07130a2b5a0b5b1a5b0a58073a3723172b052a05187b0a1b0b2a072a032a0a2b5a0b5b1a5b0a58073a372b052a05187b0a1b0b2a072a032a0a2b5b2a0a2b5a0b5b1a5b0a5a372b052a051a1b0b2a072a0a0b571a5b0a58073b052a05187b0a1b0b2a0327072b5a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052b2a02150) = box30328_12_gram244_run64 :=
  run_from_eq row30328Orientation.signs 32 43 0xa2b5b1a5b0a5807331726072b052a05187b0a1b0b2a072a032a07130a2b5a0b5b1a5b0a58073a3723172b052a05187b0a1b0b2a072a032a0a2b5a0b5b1a5b0a58073a372b052a05187b0a1b0b2a072a032a0a2b5b2a0a2b5a0b5b1a5b0a5a372b052a051a1b0b2a072a0a0b571a5b0a58073b052a05187b0a1b0b2a0327072b5a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052b2a02150 box30328_12_gram244_run0_eq (run_from_eq row30328Orientation.signs 32 11 0xa2b5b1a5b0a5807331726072b052a05187b0a1b0b2a072a032a07130a2b5a0b5b1a5b0a58073a3723172b052a05187b0a1b0b2a072a032a0a2b5a0b5b1a5b0a58073a372b052a05187b0a1b0b2a072a032a0a2b5b2a0 box30328_12_gram244_run32_eq (box30328_12_gram244_run64_eq))

private def box30328_12_gram244_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_12_gram244_run64 0 0 0 7 (101493843031802) false).map Grid.toRows)
private def box30328_12_gram244_left : Option (Grid 12) := box30328_12_gram244_leftRows.map Grid.ofRows
private theorem box30328_12_gram244_left_eq : splitChild? row30328Orientation.signs box30328_12_gram244_run64 0 0 0 7 (101493843031802) false = box30328_12_gram244_left := by decide +kernel

private def box30328_12_gram244_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_12_gram244_run64 0 0 0 7 (101493843031802) true).map Grid.toRows)
private def box30328_12_gram244_right : Option (Grid 12) := box30328_12_gram244_rightRows.map Grid.ofRows
private theorem box30328_12_gram244_right_eq : splitChild? row30328Orientation.signs box30328_12_gram244_run64 0 0 0 7 (101493843031802) true = box30328_12_gram244_right := by decide +kernel

private def box30328_12_gram245_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram244_left.bind (run row30328Orientation.signs 32 0x53205386327676b572b56385b265658386536572653272a0637063b8b3a5867387536072a051a1b072a063706520b3105310321063b8a2b5a0b5b1a56072b052a051a1b0b2a072a0867031707130b310))).map Grid.toRows)
private def box30328_12_gram245_run0 : Option (Grid 12) := box30328_12_gram245_run0Rows.map Grid.ofRows
private theorem box30328_12_gram245_run0_eq : (box30328_12_gram244_left.bind (run row30328Orientation.signs 32 0x53205386327676b572b56385b265658386536572653272a0637063b8b3a5867387536072a051a1b072a063706520b3105310321063b8a2b5a0b5b1a56072b052a051a1b0b2a072a0867031707130b310)) = box30328_12_gram245_run0 := by decide +kernel

private def box30328_12_gram245_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram245_run0.bind (run row30328Orientation.signs 8 0x53205386327676b572b56385b2656583))).map Grid.toRows)
private def box30328_12_gram245_run32 : Option (Grid 12) := box30328_12_gram245_run32Rows.map Grid.ofRows
private theorem box30328_12_gram245_run32_eq : (box30328_12_gram245_run0.bind (run row30328Orientation.signs 8 0x53205386327676b572b56385b2656583)) = box30328_12_gram245_run32 := by decide +kernel

private theorem box30328_12_gram245_run : box30328_12_gram244_left.bind (run row30328Orientation.signs 40 0x53205386327676b572b56385b265658386536572653272a0637063b8b3a5867387536072a051a1b072a063706520b3105310321063b8a2b5a0b5b1a56072b052a051a1b0b2a072a0867031707130b310) = box30328_12_gram245_run32 :=
  run_from_eq row30328Orientation.signs 32 8 0x53205386327676b572b56385b265658386536572653272a0637063b8b3a5867387536072a051a1b072a063706520b3105310321063b8a2b5a0b5b1a56072b052a051a1b0b2a072a0867031707130b310 box30328_12_gram245_run0_eq (box30328_12_gram245_run32_eq)

def box30328_12_gram245 : Tree 12 := .close 40 0x53205386327676b572b56385b265658386536572653272a0637063b8b3a5867387536072a051a1b072a063706520b3105310321063b8a2b5a0b5b1a56072b052a051a1b0b2a072a0867031707130b310
private theorem box30328_12_gram245_checked : box30328_12_gram245.checkToFrom row30328Orientation.signs (fun _ => false) box30328_12_gram244_left = true :=
  Tree.checkToFrom_close_eq box30328_12_gram245_run (by decide +kernel)

private def box30328_12_gram246_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram244_right.bind (run row30328Orientation.signs 32 0x60b880b6b0868073607360728762b05286b0b2a072a0867063b882b6a2b5a0b5b3a58673807387538253b052b2a082a063708230b31053103210a8b7b0a5a073a85360725370317072507130))).map Grid.toRows)
private def box30328_12_gram246_run0 : Option (Grid 12) := box30328_12_gram246_run0Rows.map Grid.ofRows
private theorem box30328_12_gram246_run0_eq : (box30328_12_gram244_right.bind (run row30328Orientation.signs 32 0x60b880b6b0868073607360728762b05286b0b2a072a0867063b882b6a2b5a0b5b3a58673807387538253b052b2a082a063708230b31053103210a8b7b0a5a073a85360725370317072507130)) = box30328_12_gram246_run0 := by decide +kernel

private def box30328_12_gram246_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram246_run0.bind (run row30328Orientation.signs 6 0x60b880b6b086807360736072))).map Grid.toRows)
private def box30328_12_gram246_run32 : Option (Grid 12) := box30328_12_gram246_run32Rows.map Grid.ofRows
private theorem box30328_12_gram246_run32_eq : (box30328_12_gram246_run0.bind (run row30328Orientation.signs 6 0x60b880b6b086807360736072)) = box30328_12_gram246_run32 := by decide +kernel

private theorem box30328_12_gram246_run : box30328_12_gram244_right.bind (run row30328Orientation.signs 38 0x60b880b6b0868073607360728762b05286b0b2a072a0867063b882b6a2b5a0b5b3a58673807387538253b052b2a082a063708230b31053103210a8b7b0a5a073a85360725370317072507130) = box30328_12_gram246_run32 :=
  run_from_eq row30328Orientation.signs 32 6 0x60b880b6b0868073607360728762b05286b0b2a072a0867063b882b6a2b5a0b5b3a58673807387538253b052b2a082a063708230b31053103210a8b7b0a5a073a85360725370317072507130 box30328_12_gram246_run0_eq (box30328_12_gram246_run32_eq)

def box30328_12_gram246 : Tree 12 := .close 38 0x60b880b6b0868073607360728762b05286b0b2a072a0867063b882b6a2b5a0b5b3a58673807387538253b052b2a082a063708230b31053103210a8b7b0a5a073a85360725370317072507130
private theorem box30328_12_gram246_checked : box30328_12_gram246.checkToFrom row30328Orientation.signs (fun _ => false) box30328_12_gram244_right = true :=
  Tree.checkToFrom_close_eq box30328_12_gram246_run (by decide +kernel)

def box30328_12_gram244 : Tree 12 := .split 75 0xa2b5b1a5b0a5807331726072b052a05187b0a1b0b2a072a032a07130a2b5a0b5b1a5b0a58073a3723172b052a05187b0a1b0b2a072a032a0a2b5a0b5b1a5b0a58073a372b052a05187b0a1b0b2a072a032a0a2b5b2a0a2b5a0b5b1a5b0a5a372b052a051a1b0b2a072a0a0b571a5b0a58073b052a05187b0a1b0b2a0327072b5a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052b2a02150 0 7 (101493843031802) box30328_12_gram245 box30328_12_gram246
private theorem box30328_12_gram244_checked : box30328_12_gram244.checkToFrom row30328Orientation.signs (fun _ => false) box30328_12_gram242_right = true :=
  Tree.checkToFrom_split_eq box30328_12_gram244_run box30328_12_gram244_left_eq box30328_12_gram244_right_eq box30328_12_gram245_checked box30328_12_gram246_checked

def box30328_12_gram242 : Tree 12 := .split 14 0x6372b052b2a0327072b5a0b5b052b2a072a0a0b5b052b2a5b0a5ba75 0 5 (171290758699651) box30328_12_gram243 box30328_12_gram244
private theorem box30328_12_gram242_checked : box30328_12_gram242.checkToFrom row30328Orientation.signs (fun _ => false) box30328_12_gram241_left = true :=
  Tree.checkToFrom_split_eq box30328_12_gram242_run box30328_12_gram242_left_eq box30328_12_gram242_right_eq box30328_12_gram243_checked box30328_12_gram244_checked

private def box30328_12_gram247_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram241_right.bind (run row30328Orientation.signs 6 0x807365b765a7b3a787b5ba75))).map Grid.toRows)
private def box30328_12_gram247_run0 : Option (Grid 12) := box30328_12_gram247_run0Rows.map Grid.ofRows
private theorem box30328_12_gram247_run0_eq : (box30328_12_gram241_right.bind (run row30328Orientation.signs 6 0x807365b765a7b3a787b5ba75)) = box30328_12_gram247_run0 := by decide +kernel

private theorem box30328_12_gram247_run : box30328_12_gram241_right.bind (run row30328Orientation.signs 6 0x807365b765a7b3a787b5ba75) = box30328_12_gram247_run0 :=
  box30328_12_gram247_run0_eq

private def box30328_12_gram247_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_12_gram247_run0 0 0 0 5 (171290758699651) false).map Grid.toRows)
private def box30328_12_gram247_left : Option (Grid 12) := box30328_12_gram247_leftRows.map Grid.ofRows
private theorem box30328_12_gram247_left_eq : splitChild? row30328Orientation.signs box30328_12_gram247_run0 0 0 0 5 (171290758699651) false = box30328_12_gram247_left := by decide +kernel

private def box30328_12_gram247_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_12_gram247_run0 0 0 0 5 (171290758699651) true).map Grid.toRows)
private def box30328_12_gram247_right : Option (Grid 12) := box30328_12_gram247_rightRows.map Grid.ofRows
private theorem box30328_12_gram247_right_eq : splitChild? row30328Orientation.signs box30328_12_gram247_run0 0 0 0 5 (171290758699651) true = box30328_12_gram247_right := by decide +kernel

private def box30328_12_gram248_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram247_left.bind (run row30328Orientation.signs 8 0x72a072b5a0b571a5a152b052b2512150))).map Grid.toRows)
private def box30328_12_gram248_run0 : Option (Grid 12) := box30328_12_gram248_run0Rows.map Grid.ofRows
private theorem box30328_12_gram248_run0_eq : (box30328_12_gram247_left.bind (run row30328Orientation.signs 8 0x72a072b5a0b571a5a152b052b2512150)) = box30328_12_gram248_run0 := by decide +kernel

private theorem box30328_12_gram248_run : box30328_12_gram247_left.bind (run row30328Orientation.signs 8 0x72a072b5a0b571a5a152b052b2512150) = box30328_12_gram248_run0 :=
  box30328_12_gram248_run0_eq

private def box30328_12_gram248_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_12_gram248_run0 0 0 0 7 (101493843031802) false).map Grid.toRows)
private def box30328_12_gram248_left : Option (Grid 12) := box30328_12_gram248_leftRows.map Grid.ofRows
private theorem box30328_12_gram248_left_eq : splitChild? row30328Orientation.signs box30328_12_gram248_run0 0 0 0 7 (101493843031802) false = box30328_12_gram248_left := by decide +kernel

private def box30328_12_gram248_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_12_gram248_run0 0 0 0 7 (101493843031802) true).map Grid.toRows)
private def box30328_12_gram248_right : Option (Grid 12) := box30328_12_gram248_rightRows.map Grid.ofRows
private theorem box30328_12_gram248_right_eq : splitChild? row30328Orientation.signs box30328_12_gram248_run0 0 0 0 7 (101493843031802) true = box30328_12_gram248_right := by decide +kernel

private def box30328_12_gram249_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram248_left.bind (run row30328Orientation.signs 32 0x762060b880b680738653657253726072b052b271b07171b0637032705310721063b872b5b1a571a58675a1758765b3a26572a372a17231726072b052b271b07132707120721072b571a5b0a56372a172b27172a032707120))).map Grid.toRows)
private def box30328_12_gram249_run0 : Option (Grid 12) := box30328_12_gram249_run0Rows.map Grid.ofRows
private theorem box30328_12_gram249_run0_eq : (box30328_12_gram248_left.bind (run row30328Orientation.signs 32 0x762060b880b680738653657253726072b052b271b07171b0637032705310721063b872b5b1a571a58675a1758765b3a26572a372a17231726072b052b271b07132707120721072b571a5b0a56372a172b27172a032707120)) = box30328_12_gram249_run0 := by decide +kernel

private def box30328_12_gram249_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram249_run0.bind (run row30328Orientation.signs 12 0x762060b880b680738653657253726072b052b271b07171b0))).map Grid.toRows)
private def box30328_12_gram249_run32 : Option (Grid 12) := box30328_12_gram249_run32Rows.map Grid.ofRows
private theorem box30328_12_gram249_run32_eq : (box30328_12_gram249_run0.bind (run row30328Orientation.signs 12 0x762060b880b680738653657253726072b052b271b07171b0)) = box30328_12_gram249_run32 := by decide +kernel

private theorem box30328_12_gram249_run : box30328_12_gram248_left.bind (run row30328Orientation.signs 44 0x762060b880b680738653657253726072b052b271b07171b0637032705310721063b872b5b1a571a58675a1758765b3a26572a372a17231726072b052b271b07132707120721072b571a5b0a56372a172b27172a032707120) = box30328_12_gram249_run32 :=
  run_from_eq row30328Orientation.signs 32 12 0x762060b880b680738653657253726072b052b271b07171b0637032705310721063b872b5b1a571a58675a1758765b3a26572a372a17231726072b052b271b07132707120721072b571a5b0a56372a172b27172a032707120 box30328_12_gram249_run0_eq (box30328_12_gram249_run32_eq)

def box30328_12_gram249 : Tree 12 := .close 44 0x762060b880b680738653657253726072b052b271b07171b0637032705310721063b872b5b1a571a58675a1758765b3a26572a372a17231726072b052b271b07132707120721072b571a5b0a56372a172b27172a032707120
private theorem box30328_12_gram249_checked : box30328_12_gram249.checkToFrom row30328Orientation.signs (fun _ => false) box30328_12_gram248_left = true :=
  Tree.checkToFrom_close_eq box30328_12_gram249_run (by decide +kernel)

private def box30328_12_gram250_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram248_right.bind (run row30328Orientation.signs 32 0x852082b680b6b26565838073607386538253b0526532637082305310321063b88675b27587656572607272a031707130b310a0b7a2b572b5b1a571a5a1723172b052b27172a03270712072b5a0b571a5a172b052b2a072a071303120b0a7a0b5b0a5a0738073637232707230))).map Grid.toRows)
private def box30328_12_gram250_run0 : Option (Grid 12) := box30328_12_gram250_run0Rows.map Grid.ofRows
private theorem box30328_12_gram250_run0_eq : (box30328_12_gram248_right.bind (run row30328Orientation.signs 32 0x852082b680b6b26565838073607386538253b0526532637082305310321063b88675b27587656572607272a031707130b310a0b7a2b572b5b1a571a5a1723172b052b27172a03270712072b5a0b571a5a172b052b2a072a071303120b0a7a0b5b0a5a0738073637232707230)) = box30328_12_gram250_run0 := by decide +kernel

private def box30328_12_gram250_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram250_run0.bind (run row30328Orientation.signs 22 0x852082b680b6b26565838073607386538253b0526532637082305310321063b88675b27587656572607272a0))).map Grid.toRows)
private def box30328_12_gram250_run32 : Option (Grid 12) := box30328_12_gram250_run32Rows.map Grid.ofRows
private theorem box30328_12_gram250_run32_eq : (box30328_12_gram250_run0.bind (run row30328Orientation.signs 22 0x852082b680b6b26565838073607386538253b0526532637082305310321063b88675b27587656572607272a0)) = box30328_12_gram250_run32 := by decide +kernel

private theorem box30328_12_gram250_run : box30328_12_gram248_right.bind (run row30328Orientation.signs 54 0x852082b680b6b26565838073607386538253b0526532637082305310321063b88675b27587656572607272a031707130b310a0b7a2b572b5b1a571a5a1723172b052b27172a03270712072b5a0b571a5a172b052b2a072a071303120b0a7a0b5b0a5a0738073637232707230) = box30328_12_gram250_run32 :=
  run_from_eq row30328Orientation.signs 32 22 0x852082b680b6b26565838073607386538253b0526532637082305310321063b88675b27587656572607272a031707130b310a0b7a2b572b5b1a571a5a1723172b052b27172a03270712072b5a0b571a5a172b052b2a072a071303120b0a7a0b5b0a5a0738073637232707230 box30328_12_gram250_run0_eq (box30328_12_gram250_run32_eq)

def box30328_12_gram250 : Tree 12 := .close 54 0x852082b680b6b26565838073607386538253b0526532637082305310321063b88675b27587656572607272a031707130b310a0b7a2b572b5b1a571a5a1723172b052b27172a03270712072b5a0b571a5a172b052b2a072a071303120b0a7a0b5b0a5a0738073637232707230
private theorem box30328_12_gram250_checked : box30328_12_gram250.checkToFrom row30328Orientation.signs (fun _ => false) box30328_12_gram248_right = true :=
  Tree.checkToFrom_close_eq box30328_12_gram250_run (by decide +kernel)

def box30328_12_gram248 : Tree 12 := .split 8 0x72a072b5a0b571a5a152b052b2512150 0 7 (101493843031802) box30328_12_gram249 box30328_12_gram250
private theorem box30328_12_gram248_checked : box30328_12_gram248.checkToFrom row30328Orientation.signs (fun _ => false) box30328_12_gram247_left = true :=
  Tree.checkToFrom_split_eq box30328_12_gram248_run box30328_12_gram248_left_eq box30328_12_gram248_right_eq box30328_12_gram249_checked box30328_12_gram250_checked

private def box30328_12_gram251_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram247_right.bind (run row30328Orientation.signs 31 0x72b5a0b571a5b0a5b052a1b0b2a0a0b56072b052b2a072a072b5a0b5b052b2a06372b052b2a03270a0b5b0a5b052b2a072a072b5a0b5b0a5b052b2512150))).map Grid.toRows)
private def box30328_12_gram251_run0 : Option (Grid 12) := box30328_12_gram251_run0Rows.map Grid.ofRows
private theorem box30328_12_gram251_run0_eq : (box30328_12_gram247_right.bind (run row30328Orientation.signs 31 0x72b5a0b571a5b0a5b052a1b0b2a0a0b56072b052b2a072a072b5a0b5b052b2a06372b052b2a03270a0b5b0a5b052b2a072a072b5a0b5b0a5b052b2512150)) = box30328_12_gram251_run0 := by decide +kernel

private theorem box30328_12_gram251_run : box30328_12_gram247_right.bind (run row30328Orientation.signs 31 0x72b5a0b571a5b0a5b052a1b0b2a0a0b56072b052b2a072a072b5a0b5b052b2a06372b052b2a03270a0b5b0a5b052b2a072a072b5a0b5b0a5b052b2512150) = box30328_12_gram251_run0 :=
  box30328_12_gram251_run0_eq

private def box30328_12_gram251_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_12_gram251_run0 0 0 0 7 (101493843031802) false).map Grid.toRows)
private def box30328_12_gram251_left : Option (Grid 12) := box30328_12_gram251_leftRows.map Grid.ofRows
private theorem box30328_12_gram251_left_eq : splitChild? row30328Orientation.signs box30328_12_gram251_run0 0 0 0 7 (101493843031802) false = box30328_12_gram251_left := by decide +kernel

private def box30328_12_gram251_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_12_gram251_run0 0 0 0 7 (101493843031802) true).map Grid.toRows)
private def box30328_12_gram251_right : Option (Grid 12) := box30328_12_gram251_rightRows.map Grid.ofRows
private theorem box30328_12_gram251_right_eq : splitChild? row30328Orientation.signs box30328_12_gram251_run0 0 0 0 7 (101493843031802) true = box30328_12_gram251_right := by decide +kernel

private def box30328_12_gram252_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram251_left.bind (run row30328Orientation.signs 32 0x82b6b265658386538253653282a063705310321063b8a8b7a2b58675b27587656572a0726072317082307120b310721072b5b1a571a5a1723172b052b27172a0327071207210))).map Grid.toRows)
private def box30328_12_gram252_run0 : Option (Grid 12) := box30328_12_gram252_run0Rows.map Grid.ofRows
private theorem box30328_12_gram252_run0_eq : (box30328_12_gram251_left.bind (run row30328Orientation.signs 32 0x82b6b265658386538253653282a063705310321063b8a8b7a2b58675b27587656572a0726072317082307120b310721072b5b1a571a5a1723172b052b27172a0327071207210)) = box30328_12_gram252_run0 := by decide +kernel

private def box30328_12_gram252_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram252_run0.bind (run row30328Orientation.signs 3 0x82b6b2656583))).map Grid.toRows)
private def box30328_12_gram252_run32 : Option (Grid 12) := box30328_12_gram252_run32Rows.map Grid.ofRows
private theorem box30328_12_gram252_run32_eq : (box30328_12_gram252_run0.bind (run row30328Orientation.signs 3 0x82b6b2656583)) = box30328_12_gram252_run32 := by decide +kernel

private theorem box30328_12_gram252_run : box30328_12_gram251_left.bind (run row30328Orientation.signs 35 0x82b6b265658386538253653282a063705310321063b8a8b7a2b58675b27587656572a0726072317082307120b310721072b5b1a571a5a1723172b052b27172a0327071207210) = box30328_12_gram252_run32 :=
  run_from_eq row30328Orientation.signs 32 3 0x82b6b265658386538253653282a063705310321063b8a8b7a2b58675b27587656572a0726072317082307120b310721072b5b1a571a5a1723172b052b27172a0327071207210 box30328_12_gram252_run0_eq (box30328_12_gram252_run32_eq)

def box30328_12_gram252 : Tree 12 := .close 35 0x82b6b265658386538253653282a063705310321063b8a8b7a2b58675b27587656572a0726072317082307120b310721072b5b1a571a5a1723172b052b27172a0327071207210
private theorem box30328_12_gram252_checked : box30328_12_gram252.checkToFrom row30328Orientation.signs (fun _ => false) box30328_12_gram251_left = true :=
  Tree.checkToFrom_close_eq box30328_12_gram252_run (by decide +kernel)

private def box30328_12_gram253_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram251_right.bind (run row30328Orientation.signs 32 0x8765658387638653873265326370873082305310321063b882b680b686738073607272a0637031707130b31063b8b376a2b572b5a0b5b1a571a5b0a58675b27587656572a17231726072b052b27172a032a0a37063707130312063b8b37672b5a0b571a5b0a58675a0736072b052a1b0b2a072a0637032706520))).map Grid.toRows)
private def box30328_12_gram253_run0 : Option (Grid 12) := box30328_12_gram253_run0Rows.map Grid.ofRows
private theorem box30328_12_gram253_run0_eq : (box30328_12_gram251_right.bind (run row30328Orientation.signs 32 0x8765658387638653873265326370873082305310321063b882b680b686738073607272a0637031707130b31063b8b376a2b572b5a0b5b1a571a5b0a58675b27587656572a17231726072b052b27172a032a0a37063707130312063b8b37672b5a0b571a5b0a58675a0736072b052a1b0b2a072a0637032706520)) = box30328_12_gram253_run0 := by decide +kernel

private def box30328_12_gram253_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram253_run0.bind (run row30328Orientation.signs 29 0x8765658387638653873265326370873082305310321063b882b680b686738073607272a0637031707130b31063b8b376a2b572b5a0b5b1a571a5))).map Grid.toRows)
private def box30328_12_gram253_run32 : Option (Grid 12) := box30328_12_gram253_run32Rows.map Grid.ofRows
private theorem box30328_12_gram253_run32_eq : (box30328_12_gram253_run0.bind (run row30328Orientation.signs 29 0x8765658387638653873265326370873082305310321063b882b680b686738073607272a0637031707130b31063b8b376a2b572b5a0b5b1a571a5)) = box30328_12_gram253_run32 := by decide +kernel

private theorem box30328_12_gram253_run : box30328_12_gram251_right.bind (run row30328Orientation.signs 61 0x8765658387638653873265326370873082305310321063b882b680b686738073607272a0637031707130b31063b8b376a2b572b5a0b5b1a571a5b0a58675b27587656572a17231726072b052b27172a032a0a37063707130312063b8b37672b5a0b571a5b0a58675a0736072b052a1b0b2a072a0637032706520) = box30328_12_gram253_run32 :=
  run_from_eq row30328Orientation.signs 32 29 0x8765658387638653873265326370873082305310321063b882b680b686738073607272a0637031707130b31063b8b376a2b572b5a0b5b1a571a5b0a58675b27587656572a17231726072b052b27172a032a0a37063707130312063b8b37672b5a0b571a5b0a58675a0736072b052a1b0b2a072a0637032706520 box30328_12_gram253_run0_eq (box30328_12_gram253_run32_eq)

def box30328_12_gram253 : Tree 12 := .close 61 0x8765658387638653873265326370873082305310321063b882b680b686738073607272a0637031707130b31063b8b376a2b572b5a0b5b1a571a5b0a58675b27587656572a17231726072b052b27172a032a0a37063707130312063b8b37672b5a0b571a5b0a58675a0736072b052a1b0b2a072a0637032706520
private theorem box30328_12_gram253_checked : box30328_12_gram253.checkToFrom row30328Orientation.signs (fun _ => false) box30328_12_gram251_right = true :=
  Tree.checkToFrom_close_eq box30328_12_gram253_run (by decide +kernel)

def box30328_12_gram251 : Tree 12 := .split 31 0x72b5a0b571a5b0a5b052a1b0b2a0a0b56072b052b2a072a072b5a0b5b052b2a06372b052b2a03270a0b5b0a5b052b2a072a072b5a0b5b0a5b052b2512150 0 7 (101493843031802) box30328_12_gram252 box30328_12_gram253
private theorem box30328_12_gram251_checked : box30328_12_gram251.checkToFrom row30328Orientation.signs (fun _ => false) box30328_12_gram247_right = true :=
  Tree.checkToFrom_split_eq box30328_12_gram251_run box30328_12_gram251_left_eq box30328_12_gram251_right_eq box30328_12_gram252_checked box30328_12_gram253_checked

def box30328_12_gram247 : Tree 12 := .split 6 0x807365b765a7b3a787b5ba75 0 5 (171290758699651) box30328_12_gram248 box30328_12_gram251
private theorem box30328_12_gram247_checked : box30328_12_gram247.checkToFrom row30328Orientation.signs (fun _ => false) box30328_12_gram241_right = true :=
  Tree.checkToFrom_split_eq box30328_12_gram247_run box30328_12_gram247_left_eq box30328_12_gram247_right_eq box30328_12_gram248_checked box30328_12_gram251_checked

def box30328_12_gram241 : Tree 12 := .split 1 0xa073 5 7 (-140054615874931) box30328_12_gram242 box30328_12_gram247
private theorem box30328_12_gram241_checked : box30328_12_gram241.checkToFrom row30328Orientation.signs (fun _ => false) box30328_12_gram233_right = true :=
  Tree.checkToFrom_split_eq box30328_12_gram241_run box30328_12_gram241_left_eq box30328_12_gram241_right_eq box30328_12_gram242_checked box30328_12_gram247_checked

def box30328_12_gram233 : Tree 12 := .split 0 0x0 0 7 (89861023753827) box30328_12_gram234 box30328_12_gram241
theorem box30328_12_gram233_checked : box30328_12_gram233.checkToFrom row30328Orientation.signs (fun _ => false) box30328_12_gram232_left = true :=
  Tree.checkToFrom_split_eq box30328_12_gram233_run box30328_12_gram233_left_eq box30328_12_gram233_right_eq box30328_12_gram234_checked box30328_12_gram241_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
