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
private def box30328_30_gram750_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram738_right.bind (run row30328Orientation.signs 1 0xa052))).map Grid.toRows)
private def box30328_30_gram750_run0 : Option (Grid 12) := box30328_30_gram750_run0Rows.map Grid.ofRows
private theorem box30328_30_gram750_run0_eq : (box30328_30_gram738_right.bind (run row30328Orientation.signs 1 0xa052)) = box30328_30_gram750_run0 := by decide +kernel

private theorem box30328_30_gram750_run : box30328_30_gram738_right.bind (run row30328Orientation.signs 1 0xa052) = box30328_30_gram750_run0 :=
  box30328_30_gram750_run0_eq

private def box30328_30_gram750_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram750_run0 0 0 0 7 (97240534856990) false).map Grid.toRows)
private def box30328_30_gram750_left : Option (Grid 12) := box30328_30_gram750_leftRows.map Grid.ofRows
private theorem box30328_30_gram750_left_eq : splitChild? row30328Orientation.signs box30328_30_gram750_run0 0 0 0 7 (97240534856990) false = box30328_30_gram750_left := by decide +kernel

private def box30328_30_gram750_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram750_run0 0 0 0 7 (97240534856990) true).map Grid.toRows)
private def box30328_30_gram750_right : Option (Grid 12) := box30328_30_gram750_rightRows.map Grid.ofRows
private theorem box30328_30_gram750_right_eq : splitChild? row30328Orientation.signs box30328_30_gram750_run0 0 0 0 7 (97240534856990) true = box30328_30_gram750_right := by decide +kernel

private theorem box30328_30_gram751_run : box30328_30_gram750_left.bind (run row30328Orientation.signs 0 0x0) = box30328_30_gram750_left :=
  run_from_zero row30328Orientation.signs 0 box30328_30_gram750_left

private def box30328_30_gram751_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram750_left 0 0 5 7 (-111731435710591) false).map Grid.toRows)
private def box30328_30_gram751_left : Option (Grid 12) := box30328_30_gram751_leftRows.map Grid.ofRows
private theorem box30328_30_gram751_left_eq : splitChild? row30328Orientation.signs box30328_30_gram750_left 0 0 5 7 (-111731435710591) false = box30328_30_gram751_left := by decide +kernel

private def box30328_30_gram751_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram750_left 0 0 5 7 (-111731435710591) true).map Grid.toRows)
private def box30328_30_gram751_right : Option (Grid 12) := box30328_30_gram751_rightRows.map Grid.ofRows
private theorem box30328_30_gram751_right_eq : splitChild? row30328Orientation.signs box30328_30_gram750_left 0 0 5 7 (-111731435710591) true = box30328_30_gram751_right := by decide +kernel

private def box30328_30_gram752_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram751_left.bind (run row30328Orientation.signs 15 0xa0526120a2b58675876563726052327065b7b3a7b2a672a6a6b572b5ba75))).map Grid.toRows)
private def box30328_30_gram752_run0 : Option (Grid 12) := box30328_30_gram752_run0Rows.map Grid.ofRows
private theorem box30328_30_gram752_run0_eq : (box30328_30_gram751_left.bind (run row30328Orientation.signs 15 0xa0526120a2b58675876563726052327065b7b3a7b2a672a6a6b572b5ba75)) = box30328_30_gram752_run0 := by decide +kernel

private theorem box30328_30_gram752_run : box30328_30_gram751_left.bind (run row30328Orientation.signs 15 0xa0526120a2b58675876563726052327065b7b3a7b2a672a6a6b572b5ba75) = box30328_30_gram752_run0 :=
  box30328_30_gram752_run0_eq

private def box30328_30_gram752_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram752_run0 0 0 0 5 (198286779212073) false).map Grid.toRows)
private def box30328_30_gram752_left : Option (Grid 12) := box30328_30_gram752_leftRows.map Grid.ofRows
private theorem box30328_30_gram752_left_eq : splitChild? row30328Orientation.signs box30328_30_gram752_run0 0 0 0 5 (198286779212073) false = box30328_30_gram752_left := by decide +kernel

private def box30328_30_gram752_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram752_run0 0 0 0 5 (198286779212073) true).map Grid.toRows)
private def box30328_30_gram752_right : Option (Grid 12) := box30328_30_gram752_rightRows.map Grid.ofRows
private theorem box30328_30_gram752_right_eq : splitChild? row30328Orientation.signs box30328_30_gram752_run0 0 0 0 5 (198286779212073) true = box30328_30_gram752_right := by decide +kernel

private def box30328_30_gram753_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram752_left.bind (run row30328Orientation.signs 14 0x63b8b37663b8b37663b8b376637063723270721071a5a15260522150))).map Grid.toRows)
private def box30328_30_gram753_run0 : Option (Grid 12) := box30328_30_gram753_run0Rows.map Grid.ofRows
private theorem box30328_30_gram753_run0_eq : (box30328_30_gram752_left.bind (run row30328Orientation.signs 14 0x63b8b37663b8b37663b8b376637063723270721071a5a15260522150)) = box30328_30_gram753_run0 := by decide +kernel

private theorem box30328_30_gram753_run : box30328_30_gram752_left.bind (run row30328Orientation.signs 14 0x63b8b37663b8b37663b8b376637063723270721071a5a15260522150) = box30328_30_gram753_run0 :=
  box30328_30_gram753_run0_eq

private def box30328_30_gram753_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram753_run0 0 0 0 7 (86013174373092) false).map Grid.toRows)
private def box30328_30_gram753_left : Option (Grid 12) := box30328_30_gram753_leftRows.map Grid.ofRows
private theorem box30328_30_gram753_left_eq : splitChild? row30328Orientation.signs box30328_30_gram753_run0 0 0 0 7 (86013174373092) false = box30328_30_gram753_left := by decide +kernel

private def box30328_30_gram753_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram753_run0 0 0 0 7 (86013174373092) true).map Grid.toRows)
private def box30328_30_gram753_right : Option (Grid 12) := box30328_30_gram753_rightRows.map Grid.ofRows
private theorem box30328_30_gram753_right_eq : splitChild? row30328Orientation.signs box30328_30_gram753_run0 0 0 0 7 (86013174373092) true = box30328_30_gram753_right := by decide +kernel

private def box30328_30_gram754_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram753_left.bind (run row30328Orientation.signs 6 0x63b8b376a0726072a0516370))).map Grid.toRows)
private def box30328_30_gram754_run0 : Option (Grid 12) := box30328_30_gram754_run0Rows.map Grid.ofRows
private theorem box30328_30_gram754_run0_eq : (box30328_30_gram753_left.bind (run row30328Orientation.signs 6 0x63b8b376a0726072a0516370)) = box30328_30_gram754_run0 := by decide +kernel

private theorem box30328_30_gram754_run : box30328_30_gram753_left.bind (run row30328Orientation.signs 6 0x63b8b376a0726072a0516370) = box30328_30_gram754_run0 :=
  box30328_30_gram754_run0_eq

private def box30328_30_gram754_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram754_run0 0 0 5 7 (-120959401567615) false).map Grid.toRows)
private def box30328_30_gram754_left : Option (Grid 12) := box30328_30_gram754_leftRows.map Grid.ofRows
private theorem box30328_30_gram754_left_eq : splitChild? row30328Orientation.signs box30328_30_gram754_run0 0 0 5 7 (-120959401567615) false = box30328_30_gram754_left := by decide +kernel

private def box30328_30_gram754_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram754_run0 0 0 5 7 (-120959401567615) true).map Grid.toRows)
private def box30328_30_gram754_right : Option (Grid 12) := box30328_30_gram754_rightRows.map Grid.ofRows
private theorem box30328_30_gram754_right_eq : splitChild? row30328Orientation.signs box30328_30_gram754_run0 0 0 5 7 (-120959401567615) true = box30328_30_gram754_right := by decide +kernel

private def box30328_30_gram755_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram754_left.bind (run row30328Orientation.signs 32 0x918498a298729172a832873271b082a0873081303210a3b782b692a68673807397a280a2b052a051a6b082a063703170b31063b8a8b782b692a6b376a2b5b275a17587658673807365723172a0726072b052b071637032707120721063b8a6b765b7b3a7b376a2b572b5b1a571a5ba75b275876586736072b05272a06370))).map Grid.toRows)
private def box30328_30_gram755_run0 : Option (Grid 12) := box30328_30_gram755_run0Rows.map Grid.ofRows
private theorem box30328_30_gram755_run0_eq : (box30328_30_gram754_left.bind (run row30328Orientation.signs 32 0x918498a298729172a832873271b082a0873081303210a3b782b692a68673807397a280a2b052a051a6b082a063703170b31063b8a8b782b692a6b376a2b5b275a17587658673807365723172a0726072b052b071637032707120721063b8a6b765b7b3a7b376a2b572b5b1a571a5ba75b275876586736072b05272a06370)) = box30328_30_gram755_run0 := by decide +kernel

private def box30328_30_gram755_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram755_run0.bind (run row30328Orientation.signs 31 0x918498a298729172a832873271b082a0873081303210a3b782b692a68673807397a280a2b052a051a6b082a063703170b31063b8a8b782b692a6b376a2b5))).map Grid.toRows)
private def box30328_30_gram755_run32 : Option (Grid 12) := box30328_30_gram755_run32Rows.map Grid.ofRows
private theorem box30328_30_gram755_run32_eq : (box30328_30_gram755_run0.bind (run row30328Orientation.signs 31 0x918498a298729172a832873271b082a0873081303210a3b782b692a68673807397a280a2b052a051a6b082a063703170b31063b8a8b782b692a6b376a2b5)) = box30328_30_gram755_run32 := by decide +kernel

private theorem box30328_30_gram755_run : box30328_30_gram754_left.bind (run row30328Orientation.signs 63 0x918498a298729172a832873271b082a0873081303210a3b782b692a68673807397a280a2b052a051a6b082a063703170b31063b8a8b782b692a6b376a2b5b275a17587658673807365723172a0726072b052b071637032707120721063b8a6b765b7b3a7b376a2b572b5b1a571a5ba75b275876586736072b05272a06370) = box30328_30_gram755_run32 :=
  run_from_eq row30328Orientation.signs 32 31 0x918498a298729172a832873271b082a0873081303210a3b782b692a68673807397a280a2b052a051a6b082a063703170b31063b8a8b782b692a6b376a2b5b275a17587658673807365723172a0726072b052b071637032707120721063b8a6b765b7b3a7b376a2b572b5b1a571a5ba75b275876586736072b05272a06370 box30328_30_gram755_run0_eq (box30328_30_gram755_run32_eq)

def box30328_30_gram755 : Tree 12 := .close 63 0x918498a298729172a832873271b082a0873081303210a3b782b692a68673807397a280a2b052a051a6b082a063703170b31063b8a8b782b692a6b376a2b5b275a17587658673807365723172a0726072b052b071637032707120721063b8a6b765b7b3a7b376a2b572b5b1a571a5ba75b275876586736072b05272a06370
private theorem box30328_30_gram755_checked : box30328_30_gram755.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram754_left = true :=
  Tree.checkToFrom_close_eq box30328_30_gram755_run (by decide +kernel)

private def box30328_30_gram756_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram754_right.bind (run row30328Orientation.signs 5 0x21707250715072b571a5))).map Grid.toRows)
private def box30328_30_gram756_run0 : Option (Grid 12) := box30328_30_gram756_run0Rows.map Grid.ofRows
private theorem box30328_30_gram756_run0_eq : (box30328_30_gram754_right.bind (run row30328Orientation.signs 5 0x21707250715072b571a5)) = box30328_30_gram756_run0 := by decide +kernel

private theorem box30328_30_gram756_run : box30328_30_gram754_right.bind (run row30328Orientation.signs 5 0x21707250715072b571a5) = box30328_30_gram756_run0 :=
  box30328_30_gram756_run0_eq

def box30328_30_gram756 : Tree 12 := .close 5 0x21707250715072b571a5
private theorem box30328_30_gram756_checked : box30328_30_gram756.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram754_right = true :=
  Tree.checkToFrom_close_eq box30328_30_gram756_run (by decide +kernel)

def box30328_30_gram754 : Tree 12 := .split 6 0x63b8b376a0726072a0516370 5 7 (-120959401567615) box30328_30_gram755 box30328_30_gram756
private theorem box30328_30_gram754_checked : box30328_30_gram754.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram753_left = true :=
  Tree.checkToFrom_split_eq box30328_30_gram754_run box30328_30_gram754_left_eq box30328_30_gram754_right_eq box30328_30_gram755_checked box30328_30_gram756_checked

private def box30328_30_gram757_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram753_right.bind (run row30328Orientation.signs 32 0x8073805282a0a87087608730a8b782b687658673807360738052605282a06370652063b8a8b782b6b376876586738073607360526370652063b8b37687658673607360526370652063b8b37686736073637063b8b3768673607272a0637063b8b3768673a072607272a063b8b3768673a0736370))).map Grid.toRows)
private def box30328_30_gram757_run0 : Option (Grid 12) := box30328_30_gram757_run0Rows.map Grid.ofRows
private theorem box30328_30_gram757_run0_eq : (box30328_30_gram753_right.bind (run row30328Orientation.signs 32 0x8073805282a0a87087608730a8b782b687658673807360738052605282a06370652063b8a8b782b6b376876586738073607360526370652063b8b37687658673607360526370652063b8b37686736073637063b8b3768673607272a0637063b8b3768673a072607272a063b8b3768673a0736370)) = box30328_30_gram757_run0 := by decide +kernel

private def box30328_30_gram757_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram757_run0.bind (run row30328Orientation.signs 26 0x8073805282a0a87087608730a8b782b687658673807360738052605282a06370652063b8a8b782b6b37687658673807360736052))).map Grid.toRows)
private def box30328_30_gram757_run32 : Option (Grid 12) := box30328_30_gram757_run32Rows.map Grid.ofRows
private theorem box30328_30_gram757_run32_eq : (box30328_30_gram757_run0.bind (run row30328Orientation.signs 26 0x8073805282a0a87087608730a8b782b687658673807360738052605282a06370652063b8a8b782b6b37687658673807360736052)) = box30328_30_gram757_run32 := by decide +kernel

private theorem box30328_30_gram757_run : box30328_30_gram753_right.bind (run row30328Orientation.signs 58 0x8073805282a0a87087608730a8b782b687658673807360738052605282a06370652063b8a8b782b6b376876586738073607360526370652063b8b37687658673607360526370652063b8b37686736073637063b8b3768673607272a0637063b8b3768673a072607272a063b8b3768673a0736370) = box30328_30_gram757_run32 :=
  run_from_eq row30328Orientation.signs 32 26 0x8073805282a0a87087608730a8b782b687658673807360738052605282a06370652063b8a8b782b6b376876586738073607360526370652063b8b37687658673607360526370652063b8b37686736073637063b8b3768673607272a0637063b8b3768673a072607272a063b8b3768673a0736370 box30328_30_gram757_run0_eq (box30328_30_gram757_run32_eq)

def box30328_30_gram757 : Tree 12 := .close 58 0x8073805282a0a87087608730a8b782b687658673807360738052605282a06370652063b8a8b782b6b376876586738073607360526370652063b8b37687658673607360526370652063b8b37686736073637063b8b3768673607272a0637063b8b3768673a072607272a063b8b3768673a0736370
private theorem box30328_30_gram757_checked : box30328_30_gram757.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram753_right = true :=
  Tree.checkToFrom_close_eq box30328_30_gram757_run (by decide +kernel)

def box30328_30_gram753 : Tree 12 := .split 14 0x63b8b37663b8b37663b8b376637063723270721071a5a15260522150 0 7 (86013174373092) box30328_30_gram754 box30328_30_gram757
private theorem box30328_30_gram753_checked : box30328_30_gram753.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram752_left = true :=
  Tree.checkToFrom_split_eq box30328_30_gram753_run box30328_30_gram753_left_eq box30328_30_gram753_right_eq box30328_30_gram754_checked box30328_30_gram757_checked

private def box30328_30_gram758_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram752_right.bind (run row30328Orientation.signs 10 0x6052b2516520b1a58765a152a052605221506520))).map Grid.toRows)
private def box30328_30_gram758_run0 : Option (Grid 12) := box30328_30_gram758_run0Rows.map Grid.ofRows
private theorem box30328_30_gram758_run0_eq : (box30328_30_gram752_right.bind (run row30328Orientation.signs 10 0x6052b2516520b1a58765a152a052605221506520)) = box30328_30_gram758_run0 := by decide +kernel

private theorem box30328_30_gram758_run : box30328_30_gram752_right.bind (run row30328Orientation.signs 10 0x6052b2516520b1a58765a152a052605221506520) = box30328_30_gram758_run0 :=
  box30328_30_gram758_run0_eq

private def box30328_30_gram758_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram758_run0 0 0 0 7 (86013174373092) false).map Grid.toRows)
private def box30328_30_gram758_left : Option (Grid 12) := box30328_30_gram758_leftRows.map Grid.ofRows
private theorem box30328_30_gram758_left_eq : splitChild? row30328Orientation.signs box30328_30_gram758_run0 0 0 0 7 (86013174373092) false = box30328_30_gram758_left := by decide +kernel

private def box30328_30_gram758_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram758_run0 0 0 0 7 (86013174373092) true).map Grid.toRows)
private def box30328_30_gram758_right : Option (Grid 12) := box30328_30_gram758_rightRows.map Grid.ofRows
private theorem box30328_30_gram758_right_eq : splitChild? row30328Orientation.signs box30328_30_gram758_run0 0 0 0 7 (86013174373092) true = box30328_30_gram758_right := by decide +kernel

private def box30328_30_gram759_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram758_left.bind (run row30328Orientation.signs 18 0x63b8b376867363b8b376867363b8b376867363b8b37686758765637065206372607272a0))).map Grid.toRows)
private def box30328_30_gram759_run0 : Option (Grid 12) := box30328_30_gram759_run0Rows.map Grid.ofRows
private theorem box30328_30_gram759_run0_eq : (box30328_30_gram758_left.bind (run row30328Orientation.signs 18 0x63b8b376867363b8b376867363b8b376867363b8b37686758765637065206372607272a0)) = box30328_30_gram759_run0 := by decide +kernel

private theorem box30328_30_gram759_run : box30328_30_gram758_left.bind (run row30328Orientation.signs 18 0x63b8b376867363b8b376867363b8b376867363b8b37686758765637065206372607272a0) = box30328_30_gram759_run0 :=
  box30328_30_gram759_run0_eq

private def box30328_30_gram759_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram759_run0 0 0 5 7 (-120959401567615) false).map Grid.toRows)
private def box30328_30_gram759_left : Option (Grid 12) := box30328_30_gram759_leftRows.map Grid.ofRows
private theorem box30328_30_gram759_left_eq : splitChild? row30328Orientation.signs box30328_30_gram759_run0 0 0 5 7 (-120959401567615) false = box30328_30_gram759_left := by decide +kernel

private def box30328_30_gram759_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram759_run0 0 0 5 7 (-120959401567615) true).map Grid.toRows)
private def box30328_30_gram759_right : Option (Grid 12) := box30328_30_gram759_rightRows.map Grid.ofRows
private theorem box30328_30_gram759_right_eq : splitChild? row30328Orientation.signs box30328_30_gram759_run0 0 0 5 7 (-120959401567615) true = box30328_30_gram759_right := by decide +kernel

private def box30328_30_gram760_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram759_left.bind (run row30328Orientation.signs 32 0x61b86187718676858675876581946194918498a291726172815292b1b25182a08170873065207120a8b7658782b6b1a572858765918486738073607397a281a280a291726072a152a05282a063708730652098ba63b8a8b782b6b376a2b572b57285867587658073607397a280a2b251a05182a063708730652063b8a8b782b6b376b1a571a5876586738073607380a282a063708730652063b8a8b782b6b376a2b572b58765867380a26072a152a052b25182a063708730652063b8a8b782b6b376a2b572b5b1a58673807380a26072a152b25182a0873063b8a8b782b6b376a2b572b5b1a587658673807380a2a152a052b25182a06370652063b8a8b782b6b9a692a6b376a2b5b1a58765867380736072a152a052b251721063b8a6b765b7b3a7b376a2b572b5b1a571a5ba7587658673))).map Grid.toRows)
private def box30328_30_gram760_run0 : Option (Grid 12) := box30328_30_gram760_run0Rows.map Grid.ofRows
private theorem box30328_30_gram760_run0_eq : (box30328_30_gram759_left.bind (run row30328Orientation.signs 32 0x61b86187718676858675876581946194918498a291726172815292b1b25182a08170873065207120a8b7658782b6b1a572858765918486738073607397a281a280a291726072a152a05282a063708730652098ba63b8a8b782b6b376a2b572b57285867587658073607397a280a2b251a05182a063708730652063b8a8b782b6b376b1a571a5876586738073607380a282a063708730652063b8a8b782b6b376a2b572b58765867380a26072a152a052b25182a063708730652063b8a8b782b6b376a2b572b5b1a58673807380a26072a152b25182a0873063b8a8b782b6b376a2b572b5b1a587658673807380a2a152a052b25182a06370652063b8a8b782b6b9a692a6b376a2b5b1a58765867380736072a152a052b251721063b8a6b765b7b3a7b376a2b572b5b1a571a5ba7587658673)) = box30328_30_gram760_run0 := by decide +kernel

private def box30328_30_gram760_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram760_run0.bind (run row30328Orientation.signs 32 0x61b86187718676858675876581946194918498a291726172815292b1b25182a08170873065207120a8b7658782b6b1a572858765918486738073607397a281a280a291726072a152a05282a063708730652098ba63b8a8b782b6b376a2b572b57285867587658073607397a280a2b251a05182a063708730652063b8a8b782b6b376b1a571a5876586738073607380a282a063708730652063b8a8b782b6b376a2b572b58765867380a26072a152a052b25182a063708730652063b8a8b782b6b376a2b572b5b1a58673807380a26072a152b25182a0873063b8a8b782b6b376a2b572b5b1a587658673807380a2a152a052))).map Grid.toRows)
private def box30328_30_gram760_run32 : Option (Grid 12) := box30328_30_gram760_run32Rows.map Grid.ofRows
private theorem box30328_30_gram760_run32_eq : (box30328_30_gram760_run0.bind (run row30328Orientation.signs 32 0x61b86187718676858675876581946194918498a291726172815292b1b25182a08170873065207120a8b7658782b6b1a572858765918486738073607397a281a280a291726072a152a05282a063708730652098ba63b8a8b782b6b376a2b572b57285867587658073607397a280a2b251a05182a063708730652063b8a8b782b6b376b1a571a5876586738073607380a282a063708730652063b8a8b782b6b376a2b572b58765867380a26072a152a052b25182a063708730652063b8a8b782b6b376a2b572b5b1a58673807380a26072a152b25182a0873063b8a8b782b6b376a2b572b5b1a587658673807380a2a152a052)) = box30328_30_gram760_run32 := by decide +kernel

private def box30328_30_gram760_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram760_run32.bind (run row30328Orientation.signs 32 0x61b86187718676858675876581946194918498a291726172815292b1b25182a08170873065207120a8b7658782b6b1a572858765918486738073607397a281a280a291726072a152a05282a063708730652098ba63b8a8b782b6b376a2b572b57285867587658073607397a280a2b251a05182a063708730652063b8a8b782b6b376b1a571a5876586738073607380a282a063708730652063b8a8b782b6b376a2b572b58765867380a26072a152a052b251))).map Grid.toRows)
private def box30328_30_gram760_run64 : Option (Grid 12) := box30328_30_gram760_run64Rows.map Grid.ofRows
private theorem box30328_30_gram760_run64_eq : (box30328_30_gram760_run32.bind (run row30328Orientation.signs 32 0x61b86187718676858675876581946194918498a291726172815292b1b25182a08170873065207120a8b7658782b6b1a572858765918486738073607397a281a280a291726072a152a05282a063708730652098ba63b8a8b782b6b376a2b572b57285867587658073607397a280a2b251a05182a063708730652063b8a8b782b6b376b1a571a5876586738073607380a282a063708730652063b8a8b782b6b376a2b572b58765867380a26072a152a052b251)) = box30328_30_gram760_run64 := by decide +kernel

private def box30328_30_gram760_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram760_run64.bind (run row30328Orientation.signs 32 0x61b86187718676858675876581946194918498a291726172815292b1b25182a08170873065207120a8b7658782b6b1a572858765918486738073607397a281a280a291726072a152a05282a063708730652098ba63b8a8b782b6b376a2b572b57285867587658073607397a280a2b251a051))).map Grid.toRows)
private def box30328_30_gram760_run96 : Option (Grid 12) := box30328_30_gram760_run96Rows.map Grid.ofRows
private theorem box30328_30_gram760_run96_eq : (box30328_30_gram760_run64.bind (run row30328Orientation.signs 32 0x61b86187718676858675876581946194918498a291726172815292b1b25182a08170873065207120a8b7658782b6b1a572858765918486738073607397a281a280a291726072a152a05282a063708730652098ba63b8a8b782b6b376a2b572b57285867587658073607397a280a2b251a051)) = box30328_30_gram760_run96 := by decide +kernel

private def box30328_30_gram760_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram760_run96.bind (run row30328Orientation.signs 25 0x61b86187718676858675876581946194918498a291726172815292b1b25182a08170873065207120a8b7658782b6b1a57285))).map Grid.toRows)
private def box30328_30_gram760_run128 : Option (Grid 12) := box30328_30_gram760_run128Rows.map Grid.ofRows
private theorem box30328_30_gram760_run128_eq : (box30328_30_gram760_run96.bind (run row30328Orientation.signs 25 0x61b86187718676858675876581946194918498a291726172815292b1b25182a08170873065207120a8b7658782b6b1a57285)) = box30328_30_gram760_run128 := by decide +kernel

private theorem box30328_30_gram760_run : box30328_30_gram759_left.bind (run row30328Orientation.signs 153 0x61b86187718676858675876581946194918498a291726172815292b1b25182a08170873065207120a8b7658782b6b1a572858765918486738073607397a281a280a291726072a152a05282a063708730652098ba63b8a8b782b6b376a2b572b57285867587658073607397a280a2b251a05182a063708730652063b8a8b782b6b376b1a571a5876586738073607380a282a063708730652063b8a8b782b6b376a2b572b58765867380a26072a152a052b25182a063708730652063b8a8b782b6b376a2b572b5b1a58673807380a26072a152b25182a0873063b8a8b782b6b376a2b572b5b1a587658673807380a2a152a052b25182a06370652063b8a8b782b6b9a692a6b376a2b5b1a58765867380736072a152a052b251721063b8a6b765b7b3a7b376a2b572b5b1a571a5ba7587658673) = box30328_30_gram760_run128 :=
  run_from_eq row30328Orientation.signs 32 121 0x61b86187718676858675876581946194918498a291726172815292b1b25182a08170873065207120a8b7658782b6b1a572858765918486738073607397a281a280a291726072a152a05282a063708730652098ba63b8a8b782b6b376a2b572b57285867587658073607397a280a2b251a05182a063708730652063b8a8b782b6b376b1a571a5876586738073607380a282a063708730652063b8a8b782b6b376a2b572b58765867380a26072a152a052b25182a063708730652063b8a8b782b6b376a2b572b5b1a58673807380a26072a152b25182a0873063b8a8b782b6b376a2b572b5b1a587658673807380a2a152a052b25182a06370652063b8a8b782b6b9a692a6b376a2b5b1a58765867380736072a152a052b251721063b8a6b765b7b3a7b376a2b572b5b1a571a5ba7587658673 box30328_30_gram760_run0_eq (run_from_eq row30328Orientation.signs 32 89 0x61b86187718676858675876581946194918498a291726172815292b1b25182a08170873065207120a8b7658782b6b1a572858765918486738073607397a281a280a291726072a152a05282a063708730652098ba63b8a8b782b6b376a2b572b57285867587658073607397a280a2b251a05182a063708730652063b8a8b782b6b376b1a571a5876586738073607380a282a063708730652063b8a8b782b6b376a2b572b58765867380a26072a152a052b25182a063708730652063b8a8b782b6b376a2b572b5b1a58673807380a26072a152b25182a0873063b8a8b782b6b376a2b572b5b1a587658673807380a2a152a052 box30328_30_gram760_run32_eq (run_from_eq row30328Orientation.signs 32 57 0x61b86187718676858675876581946194918498a291726172815292b1b25182a08170873065207120a8b7658782b6b1a572858765918486738073607397a281a280a291726072a152a05282a063708730652098ba63b8a8b782b6b376a2b572b57285867587658073607397a280a2b251a05182a063708730652063b8a8b782b6b376b1a571a5876586738073607380a282a063708730652063b8a8b782b6b376a2b572b58765867380a26072a152a052b251 box30328_30_gram760_run64_eq (run_from_eq row30328Orientation.signs 32 25 0x61b86187718676858675876581946194918498a291726172815292b1b25182a08170873065207120a8b7658782b6b1a572858765918486738073607397a281a280a291726072a152a05282a063708730652098ba63b8a8b782b6b376a2b572b57285867587658073607397a280a2b251a051 box30328_30_gram760_run96_eq (box30328_30_gram760_run128_eq))))

def box30328_30_gram760 : Tree 12 := .close 153 0x61b86187718676858675876581946194918498a291726172815292b1b25182a08170873065207120a8b7658782b6b1a572858765918486738073607397a281a280a291726072a152a05282a063708730652098ba63b8a8b782b6b376a2b572b57285867587658073607397a280a2b251a05182a063708730652063b8a8b782b6b376b1a571a5876586738073607380a282a063708730652063b8a8b782b6b376a2b572b58765867380a26072a152a052b25182a063708730652063b8a8b782b6b376a2b572b5b1a58673807380a26072a152b25182a0873063b8a8b782b6b376a2b572b5b1a587658673807380a2a152a052b25182a06370652063b8a8b782b6b9a692a6b376a2b5b1a58765867380736072a152a052b251721063b8a6b765b7b3a7b376a2b572b5b1a571a5ba7587658673
private theorem box30328_30_gram760_checked : box30328_30_gram760.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram759_left = true :=
  Tree.checkToFrom_close_eq box30328_30_gram760_run (by decide +kernel)

private def box30328_30_gram761_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram759_right.bind (run row30328Orientation.signs 32 0x76b161b06170763063a8a8b7a3b7b376a6b587656073b062605263708730652063b8b37686738073607380a2605282a06370652063b8a8b7a8b682b6b376876586738073607360a2a072b071b0517120721063b8a6b765b765a7b3a7b376a2b572b5b1a571a5ba7587658673))).map Grid.toRows)
private def box30328_30_gram761_run0 : Option (Grid 12) := box30328_30_gram761_run0Rows.map Grid.ofRows
private theorem box30328_30_gram761_run0_eq : (box30328_30_gram759_right.bind (run row30328Orientation.signs 32 0x76b161b06170763063a8a8b7a3b7b376a6b587656073b062605263708730652063b8b37686738073607380a2605282a06370652063b8a8b7a8b682b6b376876586738073607360a2a072b071b0517120721063b8a6b765b765a7b3a7b376a2b572b5b1a571a5ba7587658673)) = box30328_30_gram761_run0 := by decide +kernel

private def box30328_30_gram761_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram761_run0.bind (run row30328Orientation.signs 22 0x76b161b06170763063a8a8b7a3b7b376a6b587656073b062605263708730652063b8b37686738073607380a2))).map Grid.toRows)
private def box30328_30_gram761_run32 : Option (Grid 12) := box30328_30_gram761_run32Rows.map Grid.ofRows
private theorem box30328_30_gram761_run32_eq : (box30328_30_gram761_run0.bind (run row30328Orientation.signs 22 0x76b161b06170763063a8a8b7a3b7b376a6b587656073b062605263708730652063b8b37686738073607380a2)) = box30328_30_gram761_run32 := by decide +kernel

private theorem box30328_30_gram761_run : box30328_30_gram759_right.bind (run row30328Orientation.signs 54 0x76b161b06170763063a8a8b7a3b7b376a6b587656073b062605263708730652063b8b37686738073607380a2605282a06370652063b8a8b7a8b682b6b376876586738073607360a2a072b071b0517120721063b8a6b765b765a7b3a7b376a2b572b5b1a571a5ba7587658673) = box30328_30_gram761_run32 :=
  run_from_eq row30328Orientation.signs 32 22 0x76b161b06170763063a8a8b7a3b7b376a6b587656073b062605263708730652063b8b37686738073607380a2605282a06370652063b8a8b7a8b682b6b376876586738073607360a2a072b071b0517120721063b8a6b765b765a7b3a7b376a2b572b5b1a571a5ba7587658673 box30328_30_gram761_run0_eq (box30328_30_gram761_run32_eq)

def box30328_30_gram761 : Tree 12 := .close 54 0x76b161b06170763063a8a8b7a3b7b376a6b587656073b062605263708730652063b8b37686738073607380a2605282a06370652063b8a8b7a8b682b6b376876586738073607360a2a072b071b0517120721063b8a6b765b765a7b3a7b376a2b572b5b1a571a5ba7587658673
private theorem box30328_30_gram761_checked : box30328_30_gram761.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram759_right = true :=
  Tree.checkToFrom_close_eq box30328_30_gram761_run (by decide +kernel)

def box30328_30_gram759 : Tree 12 := .split 18 0x63b8b376867363b8b376867363b8b376867363b8b37686758765637065206372607272a0 5 7 (-120959401567615) box30328_30_gram760 box30328_30_gram761
private theorem box30328_30_gram759_checked : box30328_30_gram759.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram758_left = true :=
  Tree.checkToFrom_split_eq box30328_30_gram759_run box30328_30_gram759_left_eq box30328_30_gram759_right_eq box30328_30_gram760_checked box30328_30_gram761_checked

private def box30328_30_gram762_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram758_right.bind (run row30328Orientation.signs 32 0x807380a2a87282a08730a8b782b687658673807380a282a063706520a8b787656073652063b882b6b37686738073607363b8b376876586736370652063b8b3768673607272a063b8b376a0736370))).map Grid.toRows)
private def box30328_30_gram762_run0 : Option (Grid 12) := box30328_30_gram762_run0Rows.map Grid.ofRows
private theorem box30328_30_gram762_run0_eq : (box30328_30_gram758_right.bind (run row30328Orientation.signs 32 0x807380a2a87282a08730a8b782b687658673807380a282a063706520a8b787656073652063b882b6b37686738073607363b8b376876586736370652063b8b3768673607272a063b8b376a0736370)) = box30328_30_gram762_run0 := by decide +kernel

private def box30328_30_gram762_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram762_run0.bind (run row30328Orientation.signs 7 0x807380a2a87282a08730a8b782b6))).map Grid.toRows)
private def box30328_30_gram762_run32 : Option (Grid 12) := box30328_30_gram762_run32Rows.map Grid.ofRows
private theorem box30328_30_gram762_run32_eq : (box30328_30_gram762_run0.bind (run row30328Orientation.signs 7 0x807380a2a87282a08730a8b782b6)) = box30328_30_gram762_run32 := by decide +kernel

private theorem box30328_30_gram762_run : box30328_30_gram758_right.bind (run row30328Orientation.signs 39 0x807380a2a87282a08730a8b782b687658673807380a282a063706520a8b787656073652063b882b6b37686738073607363b8b376876586736370652063b8b3768673607272a063b8b376a0736370) = box30328_30_gram762_run32 :=
  run_from_eq row30328Orientation.signs 32 7 0x807380a2a87282a08730a8b782b687658673807380a282a063706520a8b787656073652063b882b6b37686738073607363b8b376876586736370652063b8b3768673607272a063b8b376a0736370 box30328_30_gram762_run0_eq (box30328_30_gram762_run32_eq)

def box30328_30_gram762 : Tree 12 := .close 39 0x807380a2a87282a08730a8b782b687658673807380a282a063706520a8b787656073652063b882b6b37686738073607363b8b376876586736370652063b8b3768673607272a063b8b376a0736370
private theorem box30328_30_gram762_checked : box30328_30_gram762.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram758_right = true :=
  Tree.checkToFrom_close_eq box30328_30_gram762_run (by decide +kernel)

def box30328_30_gram758 : Tree 12 := .split 10 0x6052b2516520b1a58765a152a052605221506520 0 7 (86013174373092) box30328_30_gram759 box30328_30_gram762
private theorem box30328_30_gram758_checked : box30328_30_gram758.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram752_right = true :=
  Tree.checkToFrom_split_eq box30328_30_gram758_run box30328_30_gram758_left_eq box30328_30_gram758_right_eq box30328_30_gram759_checked box30328_30_gram762_checked

def box30328_30_gram752 : Tree 12 := .split 15 0xa0526120a2b58675876563726052327065b7b3a7b2a672a6a6b572b5ba75 0 5 (198286779212073) box30328_30_gram753 box30328_30_gram758
private theorem box30328_30_gram752_checked : box30328_30_gram752.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram751_left = true :=
  Tree.checkToFrom_split_eq box30328_30_gram752_run box30328_30_gram752_left_eq box30328_30_gram752_right_eq box30328_30_gram753_checked box30328_30_gram758_checked

private def box30328_30_gram763_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram751_right.bind (run row30328Orientation.signs 32 0x60838673807360738052605282a06370876087307630652063b882b680b6b376867380736073876063b8b3a7b376807380a2a372b0526370a8b782b6867587656372a0726052327065b765a7b2a672a6a6b5a2b572b5ba75))).map Grid.toRows)
private def box30328_30_gram763_run0 : Option (Grid 12) := box30328_30_gram763_run0Rows.map Grid.ofRows
private theorem box30328_30_gram763_run0_eq : (box30328_30_gram751_right.bind (run row30328Orientation.signs 32 0x60838673807360738052605282a06370876087307630652063b882b680b6b376867380736073876063b8b3a7b376807380a2a372b0526370a8b782b6867587656372a0726052327065b765a7b2a672a6a6b5a2b572b5ba75)) = box30328_30_gram763_run0 := by decide +kernel

private def box30328_30_gram763_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram763_run0.bind (run row30328Orientation.signs 12 0x60838673807360738052605282a063708760873076306520))).map Grid.toRows)
private def box30328_30_gram763_run32 : Option (Grid 12) := box30328_30_gram763_run32Rows.map Grid.ofRows
private theorem box30328_30_gram763_run32_eq : (box30328_30_gram763_run0.bind (run row30328Orientation.signs 12 0x60838673807360738052605282a063708760873076306520)) = box30328_30_gram763_run32 := by decide +kernel

private theorem box30328_30_gram763_run : box30328_30_gram751_right.bind (run row30328Orientation.signs 44 0x60838673807360738052605282a06370876087307630652063b882b680b6b376867380736073876063b8b3a7b376807380a2a372b0526370a8b782b6867587656372a0726052327065b765a7b2a672a6a6b5a2b572b5ba75) = box30328_30_gram763_run32 :=
  run_from_eq row30328Orientation.signs 32 12 0x60838673807360738052605282a06370876087307630652063b882b680b6b376867380736073876063b8b3a7b376807380a2a372b0526370a8b782b6867587656372a0726052327065b765a7b2a672a6a6b5a2b572b5ba75 box30328_30_gram763_run0_eq (box30328_30_gram763_run32_eq)

def box30328_30_gram763 : Tree 12 := .close 44 0x60838673807360738052605282a06370876087307630652063b882b680b6b376867380736073876063b8b3a7b376807380a2a372b0526370a8b782b6867587656372a0726052327065b765a7b2a672a6a6b5a2b572b5ba75
private theorem box30328_30_gram763_checked : box30328_30_gram763.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram751_right = true :=
  Tree.checkToFrom_close_eq box30328_30_gram763_run (by decide +kernel)

def box30328_30_gram751 : Tree 12 := .split 0 0x0 5 7 (-111731435710591) box30328_30_gram752 box30328_30_gram763
private theorem box30328_30_gram751_checked : box30328_30_gram751.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram750_left = true :=
  Tree.checkToFrom_split_eq box30328_30_gram751_run box30328_30_gram751_left_eq box30328_30_gram751_right_eq box30328_30_gram752_checked box30328_30_gram763_checked

private def box30328_30_gram764_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram750_right.bind (run row30328Orientation.signs 2 0x72a0a073))).map Grid.toRows)
private def box30328_30_gram764_run0 : Option (Grid 12) := box30328_30_gram764_run0Rows.map Grid.ofRows
private theorem box30328_30_gram764_run0_eq : (box30328_30_gram750_right.bind (run row30328Orientation.signs 2 0x72a0a073)) = box30328_30_gram764_run0 := by decide +kernel

private theorem box30328_30_gram764_run : box30328_30_gram750_right.bind (run row30328Orientation.signs 2 0x72a0a073) = box30328_30_gram764_run0 :=
  box30328_30_gram764_run0_eq

private def box30328_30_gram764_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram764_run0 0 0 5 7 (-111731435710591) false).map Grid.toRows)
private def box30328_30_gram764_left : Option (Grid 12) := box30328_30_gram764_leftRows.map Grid.ofRows
private theorem box30328_30_gram764_left_eq : splitChild? row30328Orientation.signs box30328_30_gram764_run0 0 0 5 7 (-111731435710591) false = box30328_30_gram764_left := by decide +kernel

private def box30328_30_gram764_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram764_run0 0 0 5 7 (-111731435710591) true).map Grid.toRows)
private def box30328_30_gram764_right : Option (Grid 12) := box30328_30_gram764_rightRows.map Grid.ofRows
private theorem box30328_30_gram764_right_eq : splitChild? row30328Orientation.signs box30328_30_gram764_run0 0 0 5 7 (-111731435710591) true = box30328_30_gram764_right := by decide +kernel

private def box30328_30_gram765_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram764_left.bind (run row30328Orientation.signs 32 0x63b882b6867363b8b376867363b8b37663b8b37682a063b8b3768073a0526370a8b782b6a2b5a8758675876563a2637260523270a8b765b7b3a7b2a6a2b572b5ba758765))).map Grid.toRows)
private def box30328_30_gram765_run0 : Option (Grid 12) := box30328_30_gram765_run0Rows.map Grid.ofRows
private theorem box30328_30_gram765_run0_eq : (box30328_30_gram764_left.bind (run row30328Orientation.signs 32 0x63b882b6867363b8b376867363b8b37663b8b37682a063b8b3768073a0526370a8b782b6a2b5a8758675876563a2637260523270a8b765b7b3a7b2a6a2b572b5ba758765)) = box30328_30_gram765_run0 := by decide +kernel

private def box30328_30_gram765_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram765_run0.bind (run row30328Orientation.signs 2 0x63b882b6))).map Grid.toRows)
private def box30328_30_gram765_run32 : Option (Grid 12) := box30328_30_gram765_run32Rows.map Grid.ofRows
private theorem box30328_30_gram765_run32_eq : (box30328_30_gram765_run0.bind (run row30328Orientation.signs 2 0x63b882b6)) = box30328_30_gram765_run32 := by decide +kernel

private theorem box30328_30_gram765_run : box30328_30_gram764_left.bind (run row30328Orientation.signs 34 0x63b882b6867363b8b376867363b8b37663b8b37682a063b8b3768073a0526370a8b782b6a2b5a8758675876563a2637260523270a8b765b7b3a7b2a6a2b572b5ba758765) = box30328_30_gram765_run32 :=
  run_from_eq row30328Orientation.signs 32 2 0x63b882b6867363b8b376867363b8b37663b8b37682a063b8b3768073a0526370a8b782b6a2b5a8758675876563a2637260523270a8b765b7b3a7b2a6a2b572b5ba758765 box30328_30_gram765_run0_eq (box30328_30_gram765_run32_eq)

private def box30328_30_gram765_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram765_run32 0 0 0 5 (198286779212073) false).map Grid.toRows)
private def box30328_30_gram765_left : Option (Grid 12) := box30328_30_gram765_leftRows.map Grid.ofRows
private theorem box30328_30_gram765_left_eq : splitChild? row30328Orientation.signs box30328_30_gram765_run32 0 0 0 5 (198286779212073) false = box30328_30_gram765_left := by decide +kernel

private def box30328_30_gram765_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram765_run32 0 0 0 5 (198286779212073) true).map Grid.toRows)
private def box30328_30_gram765_right : Option (Grid 12) := box30328_30_gram765_rightRows.map Grid.ofRows
private theorem box30328_30_gram765_right_eq : splitChild? row30328Orientation.signs box30328_30_gram765_run32 0 0 0 5 (198286779212073) true = box30328_30_gram765_right := by decide +kernel

private def box30328_30_gram766_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram765_left.bind (run row30328Orientation.signs 32 0x52808250852082b686758073805282a087306520a8b782b686758765807360738052605287b082a08730652063b882b6b376a87586756073805282a06370873063b882b6b376a875867560738052873063b882b6b3768673805282a063b882b6b376a87586736370873063b8b376b0a5867380526052))).map Grid.toRows)
private def box30328_30_gram766_run0 : Option (Grid 12) := box30328_30_gram766_run0Rows.map Grid.ofRows
private theorem box30328_30_gram766_run0_eq : (box30328_30_gram765_left.bind (run row30328Orientation.signs 32 0x52808250852082b686758073805282a087306520a8b782b686758765807360738052605287b082a08730652063b882b6b376a87586756073805282a06370873063b882b6b376a875867560738052873063b882b6b3768673805282a063b882b6b376a87586736370873063b8b376b0a5867380526052)) = box30328_30_gram766_run0 := by decide +kernel

private def box30328_30_gram766_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram766_run0.bind (run row30328Orientation.signs 27 0x52808250852082b686758073805282a087306520a8b782b686758765807360738052605287b082a08730652063b882b6b376a8758675))).map Grid.toRows)
private def box30328_30_gram766_run32 : Option (Grid 12) := box30328_30_gram766_run32Rows.map Grid.ofRows
private theorem box30328_30_gram766_run32_eq : (box30328_30_gram766_run0.bind (run row30328Orientation.signs 27 0x52808250852082b686758073805282a087306520a8b782b686758765807360738052605287b082a08730652063b882b6b376a8758675)) = box30328_30_gram766_run32 := by decide +kernel

private theorem box30328_30_gram766_run : box30328_30_gram765_left.bind (run row30328Orientation.signs 59 0x52808250852082b686758073805282a087306520a8b782b686758765807360738052605287b082a08730652063b882b6b376a87586756073805282a06370873063b882b6b376a875867560738052873063b882b6b3768673805282a063b882b6b376a87586736370873063b8b376b0a5867380526052) = box30328_30_gram766_run32 :=
  run_from_eq row30328Orientation.signs 32 27 0x52808250852082b686758073805282a087306520a8b782b686758765807360738052605287b082a08730652063b882b6b376a87586756073805282a06370873063b882b6b376a875867560738052873063b882b6b3768673805282a063b882b6b376a87586736370873063b8b376b0a5867380526052 box30328_30_gram766_run0_eq (box30328_30_gram766_run32_eq)

def box30328_30_gram766 : Tree 12 := .close 59 0x52808250852082b686758073805282a087306520a8b782b686758765807360738052605287b082a08730652063b882b6b376a87586756073805282a06370873063b882b6b376a875867560738052873063b882b6b3768673805282a063b882b6b376a87586736370873063b8b376b0a5867380526052
private theorem box30328_30_gram766_checked : box30328_30_gram766.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram765_left = true :=
  Tree.checkToFrom_close_eq box30328_30_gram766_run (by decide +kernel)

private def box30328_30_gram767_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram765_right.bind (run row30328Orientation.signs 32 0x856285a082a0a850a8208520658782b6a8758675807380a287b082a0a85087306520a8b782b68673807380a2605287b082a063708730652063b8a8b782b68673807380a2605287b082a0b0a5a85380a2a05253706520))).map Grid.toRows)
private def box30328_30_gram767_run0 : Option (Grid 12) := box30328_30_gram767_run0Rows.map Grid.ofRows
private theorem box30328_30_gram767_run0_eq : (box30328_30_gram765_right.bind (run row30328Orientation.signs 32 0x856285a082a0a850a8208520658782b6a8758675807380a287b082a0a85087306520a8b782b68673807380a2605287b082a063708730652063b8a8b782b68673807380a2605287b082a0b0a5a85380a2a05253706520)) = box30328_30_gram767_run0 := by decide +kernel

private def box30328_30_gram767_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram767_run0.bind (run row30328Orientation.signs 11 0x856285a082a0a850a8208520658782b6a87586758073))).map Grid.toRows)
private def box30328_30_gram767_run32 : Option (Grid 12) := box30328_30_gram767_run32Rows.map Grid.ofRows
private theorem box30328_30_gram767_run32_eq : (box30328_30_gram767_run0.bind (run row30328Orientation.signs 11 0x856285a082a0a850a8208520658782b6a87586758073)) = box30328_30_gram767_run32 := by decide +kernel

private theorem box30328_30_gram767_run : box30328_30_gram765_right.bind (run row30328Orientation.signs 43 0x856285a082a0a850a8208520658782b6a8758675807380a287b082a0a85087306520a8b782b68673807380a2605287b082a063708730652063b8a8b782b68673807380a2605287b082a0b0a5a85380a2a05253706520) = box30328_30_gram767_run32 :=
  run_from_eq row30328Orientation.signs 32 11 0x856285a082a0a850a8208520658782b6a8758675807380a287b082a0a85087306520a8b782b68673807380a2605287b082a063708730652063b8a8b782b68673807380a2605287b082a0b0a5a85380a2a05253706520 box30328_30_gram767_run0_eq (box30328_30_gram767_run32_eq)

def box30328_30_gram767 : Tree 12 := .close 43 0x856285a082a0a850a8208520658782b6a8758675807380a287b082a0a85087306520a8b782b68673807380a2605287b082a063708730652063b8a8b782b68673807380a2605287b082a0b0a5a85380a2a05253706520
private theorem box30328_30_gram767_checked : box30328_30_gram767.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram765_right = true :=
  Tree.checkToFrom_close_eq box30328_30_gram767_run (by decide +kernel)

def box30328_30_gram765 : Tree 12 := .split 34 0x63b882b6867363b8b376867363b8b37663b8b37682a063b8b3768073a0526370a8b782b6a2b5a8758675876563a2637260523270a8b765b7b3a7b2a6a2b572b5ba758765 0 5 (198286779212073) box30328_30_gram766 box30328_30_gram767
private theorem box30328_30_gram765_checked : box30328_30_gram765.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram764_left = true :=
  Tree.checkToFrom_split_eq box30328_30_gram765_run box30328_30_gram765_left_eq box30328_30_gram765_right_eq box30328_30_gram766_checked box30328_30_gram767_checked

private def box30328_30_gram768_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram764_right.bind (run row30328Orientation.signs 14 0x763063b8b3a7b376a372637063726052327065b765a772b5ba758675))).map Grid.toRows)
private def box30328_30_gram768_run0 : Option (Grid 12) := box30328_30_gram768_run0Rows.map Grid.ofRows
private theorem box30328_30_gram768_run0_eq : (box30328_30_gram764_right.bind (run row30328Orientation.signs 14 0x763063b8b3a7b376a372637063726052327065b765a772b5ba758675)) = box30328_30_gram768_run0 := by decide +kernel

private theorem box30328_30_gram768_run : box30328_30_gram764_right.bind (run row30328Orientation.signs 14 0x763063b8b3a7b376a372637063726052327065b765a772b5ba758675) = box30328_30_gram768_run0 :=
  box30328_30_gram768_run0_eq

def box30328_30_gram768 : Tree 12 := .close 14 0x763063b8b3a7b376a372637063726052327065b765a772b5ba758675
private theorem box30328_30_gram768_checked : box30328_30_gram768.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram764_right = true :=
  Tree.checkToFrom_close_eq box30328_30_gram768_run (by decide +kernel)

def box30328_30_gram764 : Tree 12 := .split 2 0x72a0a073 5 7 (-111731435710591) box30328_30_gram765 box30328_30_gram768
private theorem box30328_30_gram764_checked : box30328_30_gram764.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram750_right = true :=
  Tree.checkToFrom_split_eq box30328_30_gram764_run box30328_30_gram764_left_eq box30328_30_gram764_right_eq box30328_30_gram765_checked box30328_30_gram768_checked

def box30328_30_gram750 : Tree 12 := .split 1 0xa052 0 7 (97240534856990) box30328_30_gram751 box30328_30_gram764
theorem box30328_30_gram750_checked : box30328_30_gram750.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram738_right = true :=
  Tree.checkToFrom_split_eq box30328_30_gram750_run box30328_30_gram750_left_eq box30328_30_gram750_right_eq box30328_30_gram751_checked box30328_30_gram764_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
