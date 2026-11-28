module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box25.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box25.Bounds

/-! # Gram checks for row 30328 on coherence interval 25

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box30328_25_gram552_run : box30328_25_gram551_left.bind (run row30328Orientation.signs 0 0x0) = box30328_25_gram551_left :=
  run_from_zero row30328Orientation.signs 0 box30328_25_gram551_left

private def box30328_25_gram552_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram551_left 0 0 0 5 (140544712837054) false).map Grid.toRows)
private def box30328_25_gram552_left : Option (Grid 12) := box30328_25_gram552_leftRows.map Grid.ofRows
private theorem box30328_25_gram552_left_eq : splitChild? row30328Orientation.signs box30328_25_gram551_left 0 0 0 5 (140544712837054) false = box30328_25_gram552_left := by decide +kernel

private def box30328_25_gram552_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram551_left 0 0 0 5 (140544712837054) true).map Grid.toRows)
private def box30328_25_gram552_right : Option (Grid 12) := box30328_25_gram552_rightRows.map Grid.ofRows
private theorem box30328_25_gram552_right_eq : splitChild? row30328Orientation.signs box30328_25_gram551_left 0 0 0 5 (140544712837054) true = box30328_25_gram552_right := by decide +kernel

private theorem box30328_25_gram553_run : box30328_25_gram552_left.bind (run row30328Orientation.signs 0 0x0) = box30328_25_gram552_left :=
  run_from_zero row30328Orientation.signs 0 box30328_25_gram552_left

private def box30328_25_gram553_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram552_left 0 0 0 7 (140544712837054) false).map Grid.toRows)
private def box30328_25_gram553_left : Option (Grid 12) := box30328_25_gram553_leftRows.map Grid.ofRows
private theorem box30328_25_gram553_left_eq : splitChild? row30328Orientation.signs box30328_25_gram552_left 0 0 0 7 (140544712837054) false = box30328_25_gram553_left := by decide +kernel

private def box30328_25_gram553_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram552_left 0 0 0 7 (140544712837054) true).map Grid.toRows)
private def box30328_25_gram553_right : Option (Grid 12) := box30328_25_gram553_rightRows.map Grid.ofRows
private theorem box30328_25_gram553_right_eq : splitChild? row30328Orientation.signs box30328_25_gram552_left 0 0 0 7 (140544712837054) true = box30328_25_gram553_right := by decide +kernel

private def box30328_25_gram554_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram553_left.bind (run row30328Orientation.signs 2 0x63723270))).map Grid.toRows)
private def box30328_25_gram554_run0 : Option (Grid 12) := box30328_25_gram554_run0Rows.map Grid.ofRows
private theorem box30328_25_gram554_run0_eq : (box30328_25_gram553_left.bind (run row30328Orientation.signs 2 0x63723270)) = box30328_25_gram554_run0 := by decide +kernel

private theorem box30328_25_gram554_run : box30328_25_gram553_left.bind (run row30328Orientation.signs 2 0x63723270) = box30328_25_gram554_run0 :=
  box30328_25_gram554_run0_eq

private def box30328_25_gram554_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram554_run0 0 0 5 7 (-188082736438698) false).map Grid.toRows)
private def box30328_25_gram554_left : Option (Grid 12) := box30328_25_gram554_leftRows.map Grid.ofRows
private theorem box30328_25_gram554_left_eq : splitChild? row30328Orientation.signs box30328_25_gram554_run0 0 0 5 7 (-188082736438698) false = box30328_25_gram554_left := by decide +kernel

private def box30328_25_gram554_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram554_run0 0 0 5 7 (-188082736438698) true).map Grid.toRows)
private def box30328_25_gram554_right : Option (Grid 12) := box30328_25_gram554_rightRows.map Grid.ofRows
private theorem box30328_25_gram554_right_eq : splitChild? row30328Orientation.signs box30328_25_gram554_run0 0 0 5 7 (-188082736438698) true = box30328_25_gram554_right := by decide +kernel

private def box30328_25_gram555_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram554_left.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_25_gram555_run0 : Option (Grid 12) := box30328_25_gram555_run0Rows.map Grid.ofRows
private theorem box30328_25_gram555_run0_eq : (box30328_25_gram554_left.bind (run row30328Orientation.signs 1 0x7150)) = box30328_25_gram555_run0 := by decide +kernel

private theorem box30328_25_gram555_run : box30328_25_gram554_left.bind (run row30328Orientation.signs 1 0x7150) = box30328_25_gram555_run0 :=
  box30328_25_gram555_run0_eq

def box30328_25_gram555 : Tree 12 := .close 1 0x7150
private theorem box30328_25_gram555_checked : box30328_25_gram555.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram554_left = true :=
  Tree.checkToFrom_close_eq box30328_25_gram555_run (by decide +kernel)

private def box30328_25_gram556_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram554_right.bind (run row30328Orientation.signs 2 0xb2a5ba75))).map Grid.toRows)
private def box30328_25_gram556_run0 : Option (Grid 12) := box30328_25_gram556_run0Rows.map Grid.ofRows
private theorem box30328_25_gram556_run0_eq : (box30328_25_gram554_right.bind (run row30328Orientation.signs 2 0xb2a5ba75)) = box30328_25_gram556_run0 := by decide +kernel

private theorem box30328_25_gram556_run : box30328_25_gram554_right.bind (run row30328Orientation.signs 2 0xb2a5ba75) = box30328_25_gram556_run0 :=
  box30328_25_gram556_run0_eq

private def box30328_25_gram556_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram556_run0 0 0 0 5 (129203739988456) false).map Grid.toRows)
private def box30328_25_gram556_left : Option (Grid 12) := box30328_25_gram556_leftRows.map Grid.ofRows
private theorem box30328_25_gram556_left_eq : splitChild? row30328Orientation.signs box30328_25_gram556_run0 0 0 0 5 (129203739988456) false = box30328_25_gram556_left := by decide +kernel

private def box30328_25_gram556_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram556_run0 0 0 0 5 (129203739988456) true).map Grid.toRows)
private def box30328_25_gram556_right : Option (Grid 12) := box30328_25_gram556_rightRows.map Grid.ofRows
private theorem box30328_25_gram556_right_eq : splitChild? row30328Orientation.signs box30328_25_gram556_run0 0 0 0 5 (129203739988456) true = box30328_25_gram556_right := by decide +kernel

private def box30328_25_gram557_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram556_left.bind (run row30328Orientation.signs 32 0xa0b5b073b3a0b052b210a0b5b073b3a0b052b210a0b5b073b052b3a0b210b073b052b3a0b210a0b5b073b3a0b052b210b073b3a0b073b3a0b073b3a7a372a072b052327072502150))).map Grid.toRows)
private def box30328_25_gram557_run0 : Option (Grid 12) := box30328_25_gram557_run0Rows.map Grid.ofRows
private theorem box30328_25_gram557_run0_eq : (box30328_25_gram556_left.bind (run row30328Orientation.signs 32 0xa0b5b073b3a0b052b210a0b5b073b3a0b052b210a0b5b073b052b3a0b210b073b052b3a0b210a0b5b073b3a0b052b210b073b3a0b073b3a0b073b3a7a372a072b052327072502150)) = box30328_25_gram557_run0 := by decide +kernel

private def box30328_25_gram557_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram557_run0.bind (run row30328Orientation.signs 4 0xa0b5b073b3a0b052))).map Grid.toRows)
private def box30328_25_gram557_run32 : Option (Grid 12) := box30328_25_gram557_run32Rows.map Grid.ofRows
private theorem box30328_25_gram557_run32_eq : (box30328_25_gram557_run0.bind (run row30328Orientation.signs 4 0xa0b5b073b3a0b052)) = box30328_25_gram557_run32 := by decide +kernel

private theorem box30328_25_gram557_run : box30328_25_gram556_left.bind (run row30328Orientation.signs 36 0xa0b5b073b3a0b052b210a0b5b073b3a0b052b210a0b5b073b052b3a0b210b073b052b3a0b210a0b5b073b3a0b052b210b073b3a0b073b3a0b073b3a7a372a072b052327072502150) = box30328_25_gram557_run32 :=
  run_from_eq row30328Orientation.signs 32 4 0xa0b5b073b3a0b052b210a0b5b073b3a0b052b210a0b5b073b052b3a0b210b073b052b3a0b210a0b5b073b3a0b052b210b073b3a0b073b3a0b073b3a7a372a072b052327072502150 box30328_25_gram557_run0_eq (box30328_25_gram557_run32_eq)

private def box30328_25_gram557_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram557_run32 0 0 0 7 (129203739988456) false).map Grid.toRows)
private def box30328_25_gram557_left : Option (Grid 12) := box30328_25_gram557_leftRows.map Grid.ofRows
private theorem box30328_25_gram557_left_eq : splitChild? row30328Orientation.signs box30328_25_gram557_run32 0 0 0 7 (129203739988456) false = box30328_25_gram557_left := by decide +kernel

private def box30328_25_gram557_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram557_run32 0 0 0 7 (129203739988456) true).map Grid.toRows)
private def box30328_25_gram557_right : Option (Grid 12) := box30328_25_gram557_rightRows.map Grid.ofRows
private theorem box30328_25_gram557_right_eq : splitChild? row30328Orientation.signs box30328_25_gram557_run32 0 0 0 7 (129203739988456) true = box30328_25_gram557_right := by decide +kernel

private def box30328_25_gram558_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram557_left.bind (run row30328Orientation.signs 32 0x60526583607363707630532063b860738653605232a0531063b86572a3723172a07232a06370865072b580738753a37265b065a032a0b370b250532053b7b073a372b0526052b3a032a0b21071a5b0736572a372a172a072b052b3a03270725071203120b210))).map Grid.toRows)
private def box30328_25_gram558_run0 : Option (Grid 12) := box30328_25_gram558_run0Rows.map Grid.ofRows
private theorem box30328_25_gram558_run0_eq : (box30328_25_gram557_left.bind (run row30328Orientation.signs 32 0x60526583607363707630532063b860738653605232a0531063b86572a3723172a07232a06370865072b580738753a37265b065a032a0b370b250532053b7b073a372b0526052b3a032a0b21071a5b0736572a372a172a072b052b3a03270725071203120b210)) = box30328_25_gram558_run0 := by decide +kernel

private def box30328_25_gram558_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram558_run0.bind (run row30328Orientation.signs 19 0x60526583607363707630532063b860738653605232a0531063b86572a3723172a07232a06370))).map Grid.toRows)
private def box30328_25_gram558_run32 : Option (Grid 12) := box30328_25_gram558_run32Rows.map Grid.ofRows
private theorem box30328_25_gram558_run32_eq : (box30328_25_gram558_run0.bind (run row30328Orientation.signs 19 0x60526583607363707630532063b860738653605232a0531063b86572a3723172a07232a06370)) = box30328_25_gram558_run32 := by decide +kernel

private theorem box30328_25_gram558_run : box30328_25_gram557_left.bind (run row30328Orientation.signs 51 0x60526583607363707630532063b860738653605232a0531063b86572a3723172a07232a06370865072b580738753a37265b065a032a0b370b250532053b7b073a372b0526052b3a032a0b21071a5b0736572a372a172a072b052b3a03270725071203120b210) = box30328_25_gram558_run32 :=
  run_from_eq row30328Orientation.signs 32 19 0x60526583607363707630532063b860738653605232a0531063b86572a3723172a07232a06370865072b580738753a37265b065a032a0b370b250532053b7b073a372b0526052b3a032a0b21071a5b0736572a372a172a072b052b3a03270725071203120b210 box30328_25_gram558_run0_eq (box30328_25_gram558_run32_eq)

def box30328_25_gram558 : Tree 12 := .close 51 0x60526583607363707630532063b860738653605232a0531063b86572a3723172a07232a06370865072b580738753a37265b065a032a0b370b250532053b7b073a372b0526052b3a032a0b21071a5b0736572a372a172a072b052b3a03270725071203120b210
private theorem box30328_25_gram558_checked : box30328_25_gram558.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram557_left = true :=
  Tree.checkToFrom_close_eq box30328_25_gram558_run (by decide +kernel)

private def box30328_25_gram559_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram557_right.bind (run row30328Orientation.signs 32 0x80b660856583807386535372b05287b065b06370b25063b853b780b6b073b0526052b3a0b2a032a08650b2a7b073a0738073b3a26572a372a0726072327072507230))).map Grid.toRows)
private def box30328_25_gram559_run0 : Option (Grid 12) := box30328_25_gram559_run0Rows.map Grid.ofRows
private theorem box30328_25_gram559_run0_eq : (box30328_25_gram557_right.bind (run row30328Orientation.signs 32 0x80b660856583807386535372b05287b065b06370b25063b853b780b6b073b0526052b3a0b2a032a08650b2a7b073a0738073b3a26572a372a0726072327072507230)) = box30328_25_gram559_run0 := by decide +kernel

private def box30328_25_gram559_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram559_run0.bind (run row30328Orientation.signs 1 0x80b6))).map Grid.toRows)
private def box30328_25_gram559_run32 : Option (Grid 12) := box30328_25_gram559_run32Rows.map Grid.ofRows
private theorem box30328_25_gram559_run32_eq : (box30328_25_gram559_run0.bind (run row30328Orientation.signs 1 0x80b6)) = box30328_25_gram559_run32 := by decide +kernel

private theorem box30328_25_gram559_run : box30328_25_gram557_right.bind (run row30328Orientation.signs 33 0x80b660856583807386535372b05287b065b06370b25063b853b780b6b073b0526052b3a0b2a032a08650b2a7b073a0738073b3a26572a372a0726072327072507230) = box30328_25_gram559_run32 :=
  run_from_eq row30328Orientation.signs 32 1 0x80b660856583807386535372b05287b065b06370b25063b853b780b6b073b0526052b3a0b2a032a08650b2a7b073a0738073b3a26572a372a0726072327072507230 box30328_25_gram559_run0_eq (box30328_25_gram559_run32_eq)

def box30328_25_gram559 : Tree 12 := .close 33 0x80b660856583807386535372b05287b065b06370b25063b853b780b6b073b0526052b3a0b2a032a08650b2a7b073a0738073b3a26572a372a0726072327072507230
private theorem box30328_25_gram559_checked : box30328_25_gram559.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram557_right = true :=
  Tree.checkToFrom_close_eq box30328_25_gram559_run (by decide +kernel)

def box30328_25_gram557 : Tree 12 := .split 36 0xa0b5b073b3a0b052b210a0b5b073b3a0b052b210a0b5b073b052b3a0b210b073b052b3a0b210a0b5b073b3a0b052b210b073b3a0b073b3a0b073b3a7a372a072b052327072502150 0 7 (129203739988456) box30328_25_gram558 box30328_25_gram559
private theorem box30328_25_gram557_checked : box30328_25_gram557.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram556_left = true :=
  Tree.checkToFrom_split_eq box30328_25_gram557_run box30328_25_gram557_left_eq box30328_25_gram557_right_eq box30328_25_gram558_checked box30328_25_gram559_checked

private def box30328_25_gram560_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram556_right.bind (run row30328Orientation.signs 15 0x53b765a0b3a0a0b5a372b0526052b2a032a0a0b5b0a56572a372b0527250))).map Grid.toRows)
private def box30328_25_gram560_run0 : Option (Grid 12) := box30328_25_gram560_run0Rows.map Grid.ofRows
private theorem box30328_25_gram560_run0_eq : (box30328_25_gram556_right.bind (run row30328Orientation.signs 15 0x53b765a0b3a0a0b5a372b0526052b2a032a0a0b5b0a56572a372b0527250)) = box30328_25_gram560_run0 := by decide +kernel

private theorem box30328_25_gram560_run : box30328_25_gram556_right.bind (run row30328Orientation.signs 15 0x53b765a0b3a0a0b5a372b0526052b2a032a0a0b5b0a56572a372b0527250) = box30328_25_gram560_run0 :=
  box30328_25_gram560_run0_eq

private def box30328_25_gram560_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram560_run0 0 0 0 7 (129203739988456) false).map Grid.toRows)
private def box30328_25_gram560_left : Option (Grid 12) := box30328_25_gram560_leftRows.map Grid.ofRows
private theorem box30328_25_gram560_left_eq : splitChild? row30328Orientation.signs box30328_25_gram560_run0 0 0 0 7 (129203739988456) false = box30328_25_gram560_left := by decide +kernel

private def box30328_25_gram560_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram560_run0 0 0 0 7 (129203739988456) true).map Grid.toRows)
private def box30328_25_gram560_right : Option (Grid 12) := box30328_25_gram560_rightRows.map Grid.ofRows
private theorem box30328_25_gram560_right_eq : splitChild? row30328Orientation.signs box30328_25_gram560_run0 0 0 0 7 (129203739988456) true = box30328_25_gram560_right := by decide +kernel

private def box30328_25_gram561_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram560_left.bind (run row30328Orientation.signs 14 0x7063605263b865838653865063b865b08650b0738073875363705370))).map Grid.toRows)
private def box30328_25_gram561_run0 : Option (Grid 12) := box30328_25_gram561_run0Rows.map Grid.ofRows
private theorem box30328_25_gram561_run0_eq : (box30328_25_gram560_left.bind (run row30328Orientation.signs 14 0x7063605263b865838653865063b865b08650b0738073875363705370)) = box30328_25_gram561_run0 := by decide +kernel

private theorem box30328_25_gram561_run : box30328_25_gram560_left.bind (run row30328Orientation.signs 14 0x7063605263b865838653865063b865b08650b0738073875363705370) = box30328_25_gram561_run0 :=
  box30328_25_gram561_run0_eq

def box30328_25_gram561 : Tree 12 := .close 14 0x7063605263b865838653865063b865b08650b0738073875363705370
private theorem box30328_25_gram561_checked : box30328_25_gram561.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram560_left = true :=
  Tree.checkToFrom_close_eq box30328_25_gram561_run (by decide +kernel)

private def box30328_25_gram562_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram560_right.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_25_gram562_run0 : Option (Grid 12) := box30328_25_gram562_run0Rows.map Grid.ofRows
private theorem box30328_25_gram562_run0_eq : (box30328_25_gram560_right.bind (run row30328Orientation.signs 1 0x7150)) = box30328_25_gram562_run0 := by decide +kernel

private theorem box30328_25_gram562_run : box30328_25_gram560_right.bind (run row30328Orientation.signs 1 0x7150) = box30328_25_gram562_run0 :=
  box30328_25_gram562_run0_eq

def box30328_25_gram562 : Tree 12 := .close 1 0x7150
private theorem box30328_25_gram562_checked : box30328_25_gram562.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram560_right = true :=
  Tree.checkToFrom_close_eq box30328_25_gram562_run (by decide +kernel)

def box30328_25_gram560 : Tree 12 := .split 15 0x53b765a0b3a0a0b5a372b0526052b2a032a0a0b5b0a56572a372b0527250 0 7 (129203739988456) box30328_25_gram561 box30328_25_gram562
private theorem box30328_25_gram560_checked : box30328_25_gram560.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram556_right = true :=
  Tree.checkToFrom_split_eq box30328_25_gram560_run box30328_25_gram560_left_eq box30328_25_gram560_right_eq box30328_25_gram561_checked box30328_25_gram562_checked

def box30328_25_gram556 : Tree 12 := .split 2 0xb2a5ba75 0 5 (129203739988456) box30328_25_gram557 box30328_25_gram560
private theorem box30328_25_gram556_checked : box30328_25_gram556.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram554_right = true :=
  Tree.checkToFrom_split_eq box30328_25_gram556_run box30328_25_gram556_left_eq box30328_25_gram556_right_eq box30328_25_gram557_checked box30328_25_gram560_checked

def box30328_25_gram554 : Tree 12 := .split 2 0x63723270 5 7 (-188082736438698) box30328_25_gram555 box30328_25_gram556
private theorem box30328_25_gram554_checked : box30328_25_gram554.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram553_left = true :=
  Tree.checkToFrom_split_eq box30328_25_gram554_run box30328_25_gram554_left_eq box30328_25_gram554_right_eq box30328_25_gram555_checked box30328_25_gram556_checked

private def box30328_25_gram563_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram553_right.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_25_gram563_run0 : Option (Grid 12) := box30328_25_gram563_run0Rows.map Grid.ofRows
private theorem box30328_25_gram563_run0_eq : (box30328_25_gram553_right.bind (run row30328Orientation.signs 1 0x7150)) = box30328_25_gram563_run0 := by decide +kernel

private theorem box30328_25_gram563_run : box30328_25_gram553_right.bind (run row30328Orientation.signs 1 0x7150) = box30328_25_gram563_run0 :=
  box30328_25_gram563_run0_eq

def box30328_25_gram563 : Tree 12 := .close 1 0x7150
private theorem box30328_25_gram563_checked : box30328_25_gram563.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram553_right = true :=
  Tree.checkToFrom_close_eq box30328_25_gram563_run (by decide +kernel)

def box30328_25_gram553 : Tree 12 := .split 0 0x0 0 7 (140544712837054) box30328_25_gram554 box30328_25_gram563
private theorem box30328_25_gram553_checked : box30328_25_gram553.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram552_left = true :=
  Tree.checkToFrom_split_eq box30328_25_gram553_run box30328_25_gram553_left_eq box30328_25_gram553_right_eq box30328_25_gram554_checked box30328_25_gram563_checked

private def box30328_25_gram564_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram552_right.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_25_gram564_run0 : Option (Grid 12) := box30328_25_gram564_run0Rows.map Grid.ofRows
private theorem box30328_25_gram564_run0_eq : (box30328_25_gram552_right.bind (run row30328Orientation.signs 1 0x7150)) = box30328_25_gram564_run0 := by decide +kernel

private theorem box30328_25_gram564_run : box30328_25_gram552_right.bind (run row30328Orientation.signs 1 0x7150) = box30328_25_gram564_run0 :=
  box30328_25_gram564_run0_eq

def box30328_25_gram564 : Tree 12 := .close 1 0x7150
private theorem box30328_25_gram564_checked : box30328_25_gram564.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram552_right = true :=
  Tree.checkToFrom_close_eq box30328_25_gram564_run (by decide +kernel)

def box30328_25_gram552 : Tree 12 := .split 0 0x0 0 5 (140544712837054) box30328_25_gram553 box30328_25_gram564
theorem box30328_25_gram552_checked : box30328_25_gram552.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram551_left = true :=
  Tree.checkToFrom_split_eq box30328_25_gram552_run box30328_25_gram552_left_eq box30328_25_gram552_right_eq box30328_25_gram553_checked box30328_25_gram564_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
