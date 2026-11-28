module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box21.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box21.Bounds

/-! # Gram checks for row 30328 on coherence interval 21

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box30328_21_gram446_run : box30328_21_gram445_left.bind (run row30328Orientation.signs 0 0x0) = box30328_21_gram445_left :=
  run_from_zero row30328Orientation.signs 0 box30328_21_gram445_left

private def box30328_21_gram446_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram445_left 0 0 0 5 (139263774643868) false).map Grid.toRows)
private def box30328_21_gram446_left : Option (Grid 12) := box30328_21_gram446_leftRows.map Grid.ofRows
private theorem box30328_21_gram446_left_eq : splitChild? row30328Orientation.signs box30328_21_gram445_left 0 0 0 5 (139263774643868) false = box30328_21_gram446_left := by decide +kernel

private def box30328_21_gram446_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram445_left 0 0 0 5 (139263774643868) true).map Grid.toRows)
private def box30328_21_gram446_right : Option (Grid 12) := box30328_21_gram446_rightRows.map Grid.ofRows
private theorem box30328_21_gram446_right_eq : splitChild? row30328Orientation.signs box30328_21_gram445_left 0 0 0 5 (139263774643868) true = box30328_21_gram446_right := by decide +kernel

private theorem box30328_21_gram447_run : box30328_21_gram446_left.bind (run row30328Orientation.signs 0 0x0) = box30328_21_gram446_left :=
  run_from_zero row30328Orientation.signs 0 box30328_21_gram446_left

private def box30328_21_gram447_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram446_left 0 0 0 7 (139263774643868) false).map Grid.toRows)
private def box30328_21_gram447_left : Option (Grid 12) := box30328_21_gram447_leftRows.map Grid.ofRows
private theorem box30328_21_gram447_left_eq : splitChild? row30328Orientation.signs box30328_21_gram446_left 0 0 0 7 (139263774643868) false = box30328_21_gram447_left := by decide +kernel

private def box30328_21_gram447_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram446_left 0 0 0 7 (139263774643868) true).map Grid.toRows)
private def box30328_21_gram447_right : Option (Grid 12) := box30328_21_gram447_rightRows.map Grid.ofRows
private theorem box30328_21_gram447_right_eq : splitChild? row30328Orientation.signs box30328_21_gram446_left 0 0 0 7 (139263774643868) true = box30328_21_gram447_right := by decide +kernel

private def box30328_21_gram448_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram447_left.bind (run row30328Orientation.signs 2 0x63723270))).map Grid.toRows)
private def box30328_21_gram448_run0 : Option (Grid 12) := box30328_21_gram448_run0Rows.map Grid.ofRows
private theorem box30328_21_gram448_run0_eq : (box30328_21_gram447_left.bind (run row30328Orientation.signs 2 0x63723270)) = box30328_21_gram448_run0 := by decide +kernel

private theorem box30328_21_gram448_run : box30328_21_gram447_left.bind (run row30328Orientation.signs 2 0x63723270) = box30328_21_gram448_run0 :=
  box30328_21_gram448_run0_eq

private def box30328_21_gram448_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram448_run0 0 0 5 7 (-186837611313986) false).map Grid.toRows)
private def box30328_21_gram448_left : Option (Grid 12) := box30328_21_gram448_leftRows.map Grid.ofRows
private theorem box30328_21_gram448_left_eq : splitChild? row30328Orientation.signs box30328_21_gram448_run0 0 0 5 7 (-186837611313986) false = box30328_21_gram448_left := by decide +kernel

private def box30328_21_gram448_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram448_run0 0 0 5 7 (-186837611313986) true).map Grid.toRows)
private def box30328_21_gram448_right : Option (Grid 12) := box30328_21_gram448_rightRows.map Grid.ofRows
private theorem box30328_21_gram448_right_eq : splitChild? row30328Orientation.signs box30328_21_gram448_run0 0 0 5 7 (-186837611313986) true = box30328_21_gram448_right := by decide +kernel

private def box30328_21_gram449_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram448_left.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_21_gram449_run0 : Option (Grid 12) := box30328_21_gram449_run0Rows.map Grid.ofRows
private theorem box30328_21_gram449_run0_eq : (box30328_21_gram448_left.bind (run row30328Orientation.signs 1 0x7150)) = box30328_21_gram449_run0 := by decide +kernel

private theorem box30328_21_gram449_run : box30328_21_gram448_left.bind (run row30328Orientation.signs 1 0x7150) = box30328_21_gram449_run0 :=
  box30328_21_gram449_run0_eq

def box30328_21_gram449 : Tree 12 := .close 1 0x7150
private theorem box30328_21_gram449_checked : box30328_21_gram449.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram448_left = true :=
  Tree.checkToFrom_close_eq box30328_21_gram449_run (by decide +kernel)

private def box30328_21_gram450_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram448_right.bind (run row30328Orientation.signs 3 0xb2a5b0a5ba75))).map Grid.toRows)
private def box30328_21_gram450_run0 : Option (Grid 12) := box30328_21_gram450_run0Rows.map Grid.ofRows
private theorem box30328_21_gram450_run0_eq : (box30328_21_gram448_right.bind (run row30328Orientation.signs 3 0xb2a5b0a5ba75)) = box30328_21_gram450_run0 := by decide +kernel

private theorem box30328_21_gram450_run : box30328_21_gram448_right.bind (run row30328Orientation.signs 3 0xb2a5b0a5ba75) = box30328_21_gram450_run0 :=
  box30328_21_gram450_run0_eq

private def box30328_21_gram450_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram450_run0 0 0 0 5 (127832457398717) false).map Grid.toRows)
private def box30328_21_gram450_left : Option (Grid 12) := box30328_21_gram450_leftRows.map Grid.ofRows
private theorem box30328_21_gram450_left_eq : splitChild? row30328Orientation.signs box30328_21_gram450_run0 0 0 0 5 (127832457398717) false = box30328_21_gram450_left := by decide +kernel

private def box30328_21_gram450_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram450_run0 0 0 0 5 (127832457398717) true).map Grid.toRows)
private def box30328_21_gram450_right : Option (Grid 12) := box30328_21_gram450_rightRows.map Grid.ofRows
private theorem box30328_21_gram450_right_eq : splitChild? row30328Orientation.signs box30328_21_gram450_run0 0 0 0 5 (127832457398717) true = box30328_21_gram450_right := by decide +kernel

private def box30328_21_gram451_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram450_left.bind (run row30328Orientation.signs 32 0x72b5b073b3a0b250b073a372a0726052b3a032a072b56572a372a072b25072b5b073b3a032a0b250b073a372b052b3a032a0b21072b5a0b5b073a372b052b3a032a0b21072b5b073a372b052b3a03270b21072b5a0b5b073b052b3a0b210b073b052b3a0b210a0b5b073b052b3a0b210b073b3a03120a0b5a372b052327072502150))).map Grid.toRows)
private def box30328_21_gram451_run0 : Option (Grid 12) := box30328_21_gram451_run0Rows.map Grid.ofRows
private theorem box30328_21_gram451_run0_eq : (box30328_21_gram450_left.bind (run row30328Orientation.signs 32 0x72b5b073b3a0b250b073a372a0726052b3a032a072b56572a372a072b25072b5b073b3a032a0b250b073a372b052b3a032a0b21072b5a0b5b073a372b052b3a032a0b21072b5b073a372b052b3a03270b21072b5a0b5b073b052b3a0b210b073b052b3a0b210a0b5b073b052b3a0b210b073b3a03120a0b5a372b052327072502150)) = box30328_21_gram451_run0 := by decide +kernel

private def box30328_21_gram451_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram451_run0.bind (run row30328Orientation.signs 32 0x72b5b073b3a0b250b073a372a0726052b3a032a072b56572a372a072b25072b5b073b3a032a0b250b073a372b052b3a032a0b21072b5a0b5b073a372b052b3a032a0))).map Grid.toRows)
private def box30328_21_gram451_run32 : Option (Grid 12) := box30328_21_gram451_run32Rows.map Grid.ofRows
private theorem box30328_21_gram451_run32_eq : (box30328_21_gram451_run0.bind (run row30328Orientation.signs 32 0x72b5b073b3a0b250b073a372a0726052b3a032a072b56572a372a072b25072b5b073b3a032a0b250b073a372b052b3a032a0b21072b5a0b5b073a372b052b3a032a0)) = box30328_21_gram451_run32 := by decide +kernel

private def box30328_21_gram451_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram451_run32.bind (run row30328Orientation.signs 1 0x72b5))).map Grid.toRows)
private def box30328_21_gram451_run64 : Option (Grid 12) := box30328_21_gram451_run64Rows.map Grid.ofRows
private theorem box30328_21_gram451_run64_eq : (box30328_21_gram451_run32.bind (run row30328Orientation.signs 1 0x72b5)) = box30328_21_gram451_run64 := by decide +kernel

private theorem box30328_21_gram451_run : box30328_21_gram450_left.bind (run row30328Orientation.signs 65 0x72b5b073b3a0b250b073a372a0726052b3a032a072b56572a372a072b25072b5b073b3a032a0b250b073a372b052b3a032a0b21072b5a0b5b073a372b052b3a032a0b21072b5b073a372b052b3a03270b21072b5a0b5b073b052b3a0b210b073b052b3a0b210a0b5b073b052b3a0b210b073b3a03120a0b5a372b052327072502150) = box30328_21_gram451_run64 :=
  run_from_eq row30328Orientation.signs 32 33 0x72b5b073b3a0b250b073a372a0726052b3a032a072b56572a372a072b25072b5b073b3a032a0b250b073a372b052b3a032a0b21072b5a0b5b073a372b052b3a032a0b21072b5b073a372b052b3a03270b21072b5a0b5b073b052b3a0b210b073b052b3a0b210a0b5b073b052b3a0b210b073b3a03120a0b5a372b052327072502150 box30328_21_gram451_run0_eq (run_from_eq row30328Orientation.signs 32 1 0x72b5b073b3a0b250b073a372a0726052b3a032a072b56572a372a072b25072b5b073b3a032a0b250b073a372b052b3a032a0b21072b5a0b5b073a372b052b3a032a0 box30328_21_gram451_run32_eq (box30328_21_gram451_run64_eq))

private def box30328_21_gram451_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram451_run64 0 0 0 7 (127832457398717) false).map Grid.toRows)
private def box30328_21_gram451_left : Option (Grid 12) := box30328_21_gram451_leftRows.map Grid.ofRows
private theorem box30328_21_gram451_left_eq : splitChild? row30328Orientation.signs box30328_21_gram451_run64 0 0 0 7 (127832457398717) false = box30328_21_gram451_left := by decide +kernel

private def box30328_21_gram451_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram451_run64 0 0 0 7 (127832457398717) true).map Grid.toRows)
private def box30328_21_gram451_right : Option (Grid 12) := box30328_21_gram451_rightRows.map Grid.ofRows
private theorem box30328_21_gram451_right_eq : splitChild? row30328Orientation.signs box30328_21_gram451_run64 0 0 0 7 (127832457398717) true = box30328_21_gram451_right := by decide +kernel

private def box30328_21_gram452_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram451_left.bind (run row30328Orientation.signs 32 0x763063b8607386536052653263705310321063b8658386533172607265b032a063708650531063b872b580738753a3723172a07260726052a05165b08650b250321053b731b772b571a5b073a1726072b370b2507120))).map Grid.toRows)
private def box30328_21_gram452_run0 : Option (Grid 12) := box30328_21_gram452_run0Rows.map Grid.ofRows
private theorem box30328_21_gram452_run0_eq : (box30328_21_gram451_left.bind (run row30328Orientation.signs 32 0x763063b8607386536052653263705310321063b8658386533172607265b032a063708650531063b872b580738753a3723172a07260726052a05165b08650b250321053b731b772b571a5b073a1726072b370b2507120)) = box30328_21_gram452_run0 := by decide +kernel

private def box30328_21_gram452_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram452_run0.bind (run row30328Orientation.signs 11 0x763063b8607386536052653263705310321063b86583))).map Grid.toRows)
private def box30328_21_gram452_run32 : Option (Grid 12) := box30328_21_gram452_run32Rows.map Grid.ofRows
private theorem box30328_21_gram452_run32_eq : (box30328_21_gram452_run0.bind (run row30328Orientation.signs 11 0x763063b8607386536052653263705310321063b86583)) = box30328_21_gram452_run32 := by decide +kernel

private theorem box30328_21_gram452_run : box30328_21_gram451_left.bind (run row30328Orientation.signs 43 0x763063b8607386536052653263705310321063b8658386533172607265b032a063708650531063b872b580738753a3723172a07260726052a05165b08650b250321053b731b772b571a5b073a1726072b370b2507120) = box30328_21_gram452_run32 :=
  run_from_eq row30328Orientation.signs 32 11 0x763063b8607386536052653263705310321063b8658386533172607265b032a063708650531063b872b580738753a3723172a07260726052a05165b08650b250321053b731b772b571a5b073a1726072b370b2507120 box30328_21_gram452_run0_eq (box30328_21_gram452_run32_eq)

def box30328_21_gram452 : Tree 12 := .close 43 0x763063b8607386536052653263705310321063b8658386533172607265b032a063708650531063b872b580738753a3723172a07260726052a05165b08650b250321053b731b772b571a5b073a1726072b370b2507120
private theorem box30328_21_gram452_checked : box30328_21_gram452.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram451_left = true :=
  Tree.checkToFrom_close_eq box30328_21_gram452_run (by decide +kernel)

private def box30328_21_gram453_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram451_right.bind (run row30328Orientation.signs 24 0x763063b8865363725372605265b032a0865063b853b772b5b073a07380736572a372a0726072b37032708650b2507230))).map Grid.toRows)
private def box30328_21_gram453_run0 : Option (Grid 12) := box30328_21_gram453_run0Rows.map Grid.ofRows
private theorem box30328_21_gram453_run0_eq : (box30328_21_gram451_right.bind (run row30328Orientation.signs 24 0x763063b8865363725372605265b032a0865063b853b772b5b073a07380736572a372a0726072b37032708650b2507230)) = box30328_21_gram453_run0 := by decide +kernel

private theorem box30328_21_gram453_run : box30328_21_gram451_right.bind (run row30328Orientation.signs 24 0x763063b8865363725372605265b032a0865063b853b772b5b073a07380736572a372a0726072b37032708650b2507230) = box30328_21_gram453_run0 :=
  box30328_21_gram453_run0_eq

def box30328_21_gram453 : Tree 12 := .close 24 0x763063b8865363725372605265b032a0865063b853b772b5b073a07380736572a372a0726072b37032708650b2507230
private theorem box30328_21_gram453_checked : box30328_21_gram453.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram451_right = true :=
  Tree.checkToFrom_close_eq box30328_21_gram453_run (by decide +kernel)

def box30328_21_gram451 : Tree 12 := .split 65 0x72b5b073b3a0b250b073a372a0726052b3a032a072b56572a372a072b25072b5b073b3a032a0b250b073a372b052b3a032a0b21072b5a0b5b073a372b052b3a032a0b21072b5b073a372b052b3a03270b21072b5a0b5b073b052b3a0b210b073b052b3a0b210a0b5b073b052b3a0b210b073b3a03120a0b5a372b052327072502150 0 7 (127832457398717) box30328_21_gram452 box30328_21_gram453
private theorem box30328_21_gram451_checked : box30328_21_gram451.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram450_left = true :=
  Tree.checkToFrom_split_eq box30328_21_gram451_run box30328_21_gram451_left_eq box30328_21_gram451_right_eq box30328_21_gram452_checked box30328_21_gram453_checked

private def box30328_21_gram454_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram450_right.bind (run row30328Orientation.signs 28 0x8073875353b7b05265a0b3a05320b210a0b5b073b052b3a0b2a032a0a0b5a372b0526052b2a032a0a0b5b0a56572a372b052327072502150))).map Grid.toRows)
private def box30328_21_gram454_run0 : Option (Grid 12) := box30328_21_gram454_run0Rows.map Grid.ofRows
private theorem box30328_21_gram454_run0_eq : (box30328_21_gram450_right.bind (run row30328Orientation.signs 28 0x8073875353b7b05265a0b3a05320b210a0b5b073b052b3a0b2a032a0a0b5a372b0526052b2a032a0a0b5b0a56572a372b052327072502150)) = box30328_21_gram454_run0 := by decide +kernel

private theorem box30328_21_gram454_run : box30328_21_gram450_right.bind (run row30328Orientation.signs 28 0x8073875353b7b05265a0b3a05320b210a0b5b073b052b3a0b2a032a0a0b5a372b0526052b2a032a0a0b5b0a56572a372b052327072502150) = box30328_21_gram454_run0 :=
  box30328_21_gram454_run0_eq

private def box30328_21_gram454_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram454_run0 0 0 0 7 (127832457398717) false).map Grid.toRows)
private def box30328_21_gram454_left : Option (Grid 12) := box30328_21_gram454_leftRows.map Grid.ofRows
private theorem box30328_21_gram454_left_eq : splitChild? row30328Orientation.signs box30328_21_gram454_run0 0 0 0 7 (127832457398717) false = box30328_21_gram454_left := by decide +kernel

private def box30328_21_gram454_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram454_run0 0 0 0 7 (127832457398717) true).map Grid.toRows)
private def box30328_21_gram454_right : Option (Grid 12) := box30328_21_gram454_rightRows.map Grid.ofRows
private theorem box30328_21_gram454_right_eq : splitChild? row30328Orientation.signs box30328_21_gram454_run0 0 0 0 7 (127832457398717) true = box30328_21_gram454_right := by decide +kernel

private def box30328_21_gram455_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram454_left.bind (run row30328Orientation.signs 20 0x7063605263b8658386536370865063b853b78073875365b065a0b370865053b7b073a072b3707250))).map Grid.toRows)
private def box30328_21_gram455_run0 : Option (Grid 12) := box30328_21_gram455_run0Rows.map Grid.ofRows
private theorem box30328_21_gram455_run0_eq : (box30328_21_gram454_left.bind (run row30328Orientation.signs 20 0x7063605263b8658386536370865063b853b78073875365b065a0b370865053b7b073a072b3707250)) = box30328_21_gram455_run0 := by decide +kernel

private theorem box30328_21_gram455_run : box30328_21_gram454_left.bind (run row30328Orientation.signs 20 0x7063605263b8658386536370865063b853b78073875365b065a0b370865053b7b073a072b3707250) = box30328_21_gram455_run0 :=
  box30328_21_gram455_run0_eq

def box30328_21_gram455 : Tree 12 := .close 20 0x7063605263b8658386536370865063b853b78073875365b065a0b370865053b7b073a072b3707250
private theorem box30328_21_gram455_checked : box30328_21_gram455.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram454_left = true :=
  Tree.checkToFrom_close_eq box30328_21_gram455_run (by decide +kernel)

private def box30328_21_gram456_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram454_right.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_21_gram456_run0 : Option (Grid 12) := box30328_21_gram456_run0Rows.map Grid.ofRows
private theorem box30328_21_gram456_run0_eq : (box30328_21_gram454_right.bind (run row30328Orientation.signs 1 0x7150)) = box30328_21_gram456_run0 := by decide +kernel

private theorem box30328_21_gram456_run : box30328_21_gram454_right.bind (run row30328Orientation.signs 1 0x7150) = box30328_21_gram456_run0 :=
  box30328_21_gram456_run0_eq

def box30328_21_gram456 : Tree 12 := .close 1 0x7150
private theorem box30328_21_gram456_checked : box30328_21_gram456.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram454_right = true :=
  Tree.checkToFrom_close_eq box30328_21_gram456_run (by decide +kernel)

def box30328_21_gram454 : Tree 12 := .split 28 0x8073875353b7b05265a0b3a05320b210a0b5b073b052b3a0b2a032a0a0b5a372b0526052b2a032a0a0b5b0a56572a372b052327072502150 0 7 (127832457398717) box30328_21_gram455 box30328_21_gram456
private theorem box30328_21_gram454_checked : box30328_21_gram454.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram450_right = true :=
  Tree.checkToFrom_split_eq box30328_21_gram454_run box30328_21_gram454_left_eq box30328_21_gram454_right_eq box30328_21_gram455_checked box30328_21_gram456_checked

def box30328_21_gram450 : Tree 12 := .split 3 0xb2a5b0a5ba75 0 5 (127832457398717) box30328_21_gram451 box30328_21_gram454
private theorem box30328_21_gram450_checked : box30328_21_gram450.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram448_right = true :=
  Tree.checkToFrom_split_eq box30328_21_gram450_run box30328_21_gram450_left_eq box30328_21_gram450_right_eq box30328_21_gram451_checked box30328_21_gram454_checked

def box30328_21_gram448 : Tree 12 := .split 2 0x63723270 5 7 (-186837611313986) box30328_21_gram449 box30328_21_gram450
private theorem box30328_21_gram448_checked : box30328_21_gram448.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram447_left = true :=
  Tree.checkToFrom_split_eq box30328_21_gram448_run box30328_21_gram448_left_eq box30328_21_gram448_right_eq box30328_21_gram449_checked box30328_21_gram450_checked

private def box30328_21_gram457_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram447_right.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_21_gram457_run0 : Option (Grid 12) := box30328_21_gram457_run0Rows.map Grid.ofRows
private theorem box30328_21_gram457_run0_eq : (box30328_21_gram447_right.bind (run row30328Orientation.signs 1 0x7150)) = box30328_21_gram457_run0 := by decide +kernel

private theorem box30328_21_gram457_run : box30328_21_gram447_right.bind (run row30328Orientation.signs 1 0x7150) = box30328_21_gram457_run0 :=
  box30328_21_gram457_run0_eq

def box30328_21_gram457 : Tree 12 := .close 1 0x7150
private theorem box30328_21_gram457_checked : box30328_21_gram457.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram447_right = true :=
  Tree.checkToFrom_close_eq box30328_21_gram457_run (by decide +kernel)

def box30328_21_gram447 : Tree 12 := .split 0 0x0 0 7 (139263774643868) box30328_21_gram448 box30328_21_gram457
private theorem box30328_21_gram447_checked : box30328_21_gram447.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram446_left = true :=
  Tree.checkToFrom_split_eq box30328_21_gram447_run box30328_21_gram447_left_eq box30328_21_gram447_right_eq box30328_21_gram448_checked box30328_21_gram457_checked

private def box30328_21_gram458_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram446_right.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_21_gram458_run0 : Option (Grid 12) := box30328_21_gram458_run0Rows.map Grid.ofRows
private theorem box30328_21_gram458_run0_eq : (box30328_21_gram446_right.bind (run row30328Orientation.signs 1 0x7150)) = box30328_21_gram458_run0 := by decide +kernel

private theorem box30328_21_gram458_run : box30328_21_gram446_right.bind (run row30328Orientation.signs 1 0x7150) = box30328_21_gram458_run0 :=
  box30328_21_gram458_run0_eq

def box30328_21_gram458 : Tree 12 := .close 1 0x7150
private theorem box30328_21_gram458_checked : box30328_21_gram458.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram446_right = true :=
  Tree.checkToFrom_close_eq box30328_21_gram458_run (by decide +kernel)

def box30328_21_gram446 : Tree 12 := .split 0 0x0 0 5 (139263774643868) box30328_21_gram447 box30328_21_gram458
theorem box30328_21_gram446_checked : box30328_21_gram446.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram445_left = true :=
  Tree.checkToFrom_split_eq box30328_21_gram446_run box30328_21_gram446_left_eq box30328_21_gram446_right_eq box30328_21_gram447_checked box30328_21_gram458_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
