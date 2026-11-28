module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box27.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box27.Bounds

/-! # Gram checks for row 30328 on coherence interval 27

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_27_gram630_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram629_left.bind (run row30328Orientation.signs 4 0x3270b2a572a5ba75))).map Grid.toRows)
private def box30328_27_gram630_run0 : Option (Grid 12) := box30328_27_gram630_run0Rows.map Grid.ofRows
private theorem box30328_27_gram630_run0_eq : (box30328_27_gram629_left.bind (run row30328Orientation.signs 4 0x3270b2a572a5ba75)) = box30328_27_gram630_run0 := by decide +kernel

private theorem box30328_27_gram630_run : box30328_27_gram629_left.bind (run row30328Orientation.signs 4 0x3270b2a572a5ba75) = box30328_27_gram630_run0 :=
  box30328_27_gram630_run0_eq

private def box30328_27_gram630_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram630_run0 0 0 0 5 (141186272924059) false).map Grid.toRows)
private def box30328_27_gram630_left : Option (Grid 12) := box30328_27_gram630_leftRows.map Grid.ofRows
private theorem box30328_27_gram630_left_eq : splitChild? row30328Orientation.signs box30328_27_gram630_run0 0 0 0 5 (141186272924059) false = box30328_27_gram630_left := by decide +kernel

private def box30328_27_gram630_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram630_run0 0 0 0 5 (141186272924059) true).map Grid.toRows)
private def box30328_27_gram630_right : Option (Grid 12) := box30328_27_gram630_rightRows.map Grid.ofRows
private theorem box30328_27_gram630_right_eq : splitChild? row30328Orientation.signs box30328_27_gram630_run0 0 0 0 5 (141186272924059) true = box30328_27_gram630_right := by decide +kernel

private def box30328_27_gram631_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram630_left.bind (run row30328Orientation.signs 13 0x637232a0a37232a0a37232a0a37232a0a37232a0a372a0b5b052))).map Grid.toRows)
private def box30328_27_gram631_run0 : Option (Grid 12) := box30328_27_gram631_run0Rows.map Grid.ofRows
private theorem box30328_27_gram631_run0_eq : (box30328_27_gram630_left.bind (run row30328Orientation.signs 13 0x637232a0a37232a0a37232a0a37232a0a37232a0a372a0b5b052)) = box30328_27_gram631_run0 := by decide +kernel

private theorem box30328_27_gram631_run : box30328_27_gram630_left.bind (run row30328Orientation.signs 13 0x637232a0a37232a0a37232a0a37232a0a37232a0a372a0b5b052) = box30328_27_gram631_run0 :=
  box30328_27_gram631_run0_eq

private def box30328_27_gram631_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram631_run0 0 0 0 7 (141186272924059) false).map Grid.toRows)
private def box30328_27_gram631_left : Option (Grid 12) := box30328_27_gram631_leftRows.map Grid.ofRows
private theorem box30328_27_gram631_left_eq : splitChild? row30328Orientation.signs box30328_27_gram631_run0 0 0 0 7 (141186272924059) false = box30328_27_gram631_left := by decide +kernel

private def box30328_27_gram631_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram631_run0 0 0 0 7 (141186272924059) true).map Grid.toRows)
private def box30328_27_gram631_right : Option (Grid 12) := box30328_27_gram631_rightRows.map Grid.ofRows
private theorem box30328_27_gram631_right_eq : splitChild? row30328Orientation.signs box30328_27_gram631_run0 0 0 0 7 (141186272924059) true = box30328_27_gram631_right := by decide +kernel

private theorem box30328_27_gram632_run : box30328_27_gram631_left.bind (run row30328Orientation.signs 0 0x0) = box30328_27_gram631_left :=
  run_from_zero row30328Orientation.signs 0 box30328_27_gram631_left

private def box30328_27_gram632_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram631_left 0 0 5 7 (-188716769876642) false).map Grid.toRows)
private def box30328_27_gram632_left : Option (Grid 12) := box30328_27_gram632_leftRows.map Grid.ofRows
private theorem box30328_27_gram632_left_eq : splitChild? row30328Orientation.signs box30328_27_gram631_left 0 0 5 7 (-188716769876642) false = box30328_27_gram632_left := by decide +kernel

private def box30328_27_gram632_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram631_left 0 0 5 7 (-188716769876642) true).map Grid.toRows)
private def box30328_27_gram632_right : Option (Grid 12) := box30328_27_gram632_rightRows.map Grid.ofRows
private theorem box30328_27_gram632_right_eq : splitChild? row30328Orientation.signs box30328_27_gram631_left 0 0 5 7 (-188716769876642) true = box30328_27_gram632_right := by decide +kernel

private def box30328_27_gram633_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram632_left.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_27_gram633_run0 : Option (Grid 12) := box30328_27_gram633_run0Rows.map Grid.ofRows
private theorem box30328_27_gram633_run0_eq : (box30328_27_gram632_left.bind (run row30328Orientation.signs 1 0x7150)) = box30328_27_gram633_run0 := by decide +kernel

private theorem box30328_27_gram633_run : box30328_27_gram632_left.bind (run row30328Orientation.signs 1 0x7150) = box30328_27_gram633_run0 :=
  box30328_27_gram633_run0_eq

def box30328_27_gram633 : Tree 12 := .close 1 0x7150
private theorem box30328_27_gram633_checked : box30328_27_gram633.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram632_left = true :=
  Tree.checkToFrom_close_eq box30328_27_gram633_run (by decide +kernel)

private def box30328_27_gram634_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram632_right.bind (run row30328Orientation.signs 3 0xb2a7b0a5ba75))).map Grid.toRows)
private def box30328_27_gram634_run0 : Option (Grid 12) := box30328_27_gram634_run0Rows.map Grid.ofRows
private theorem box30328_27_gram634_run0_eq : (box30328_27_gram632_right.bind (run row30328Orientation.signs 3 0xb2a7b0a5ba75)) = box30328_27_gram634_run0 := by decide +kernel

private theorem box30328_27_gram634_run : box30328_27_gram632_right.bind (run row30328Orientation.signs 3 0xb2a7b0a5ba75) = box30328_27_gram634_run0 :=
  box30328_27_gram634_run0_eq

private def box30328_27_gram634_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram634_run0 0 0 0 5 (129890654105473) false).map Grid.toRows)
private def box30328_27_gram634_left : Option (Grid 12) := box30328_27_gram634_leftRows.map Grid.ofRows
private theorem box30328_27_gram634_left_eq : splitChild? row30328Orientation.signs box30328_27_gram634_run0 0 0 0 5 (129890654105473) false = box30328_27_gram634_left := by decide +kernel

private def box30328_27_gram634_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram634_run0 0 0 0 5 (129890654105473) true).map Grid.toRows)
private def box30328_27_gram634_right : Option (Grid 12) := box30328_27_gram634_rightRows.map Grid.ofRows
private theorem box30328_27_gram634_right_eq : splitChild? row30328Orientation.signs box30328_27_gram634_run0 0 0 0 5 (129890654105473) true = box30328_27_gram634_right := by decide +kernel

private def box30328_27_gram635_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram634_left.bind (run row30328Orientation.signs 32 0xa0b5b073a372b052b3a032a0b210b073a372b052b3a032a0b210a0b5b073a372b052b3a032a0b210a0b5b073b3a0a372b05232a0b210a0b5b073b3a0b052b210b073b3a0a0b5b052b210a372327072502150))).map Grid.toRows)
private def box30328_27_gram635_run0 : Option (Grid 12) := box30328_27_gram635_run0Rows.map Grid.ofRows
private theorem box30328_27_gram635_run0_eq : (box30328_27_gram634_left.bind (run row30328Orientation.signs 32 0xa0b5b073a372b052b3a032a0b210b073a372b052b3a032a0b210a0b5b073a372b052b3a032a0b210a0b5b073b3a0a372b05232a0b210a0b5b073b3a0b052b210b073b3a0a0b5b052b210a372327072502150)) = box30328_27_gram635_run0 := by decide +kernel

private def box30328_27_gram635_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram635_run0.bind (run row30328Orientation.signs 9 0xa0b5b073a372b052b3a032a0b210b073a372))).map Grid.toRows)
private def box30328_27_gram635_run32 : Option (Grid 12) := box30328_27_gram635_run32Rows.map Grid.ofRows
private theorem box30328_27_gram635_run32_eq : (box30328_27_gram635_run0.bind (run row30328Orientation.signs 9 0xa0b5b073a372b052b3a032a0b210b073a372)) = box30328_27_gram635_run32 := by decide +kernel

private theorem box30328_27_gram635_run : box30328_27_gram634_left.bind (run row30328Orientation.signs 41 0xa0b5b073a372b052b3a032a0b210b073a372b052b3a032a0b210a0b5b073a372b052b3a032a0b210a0b5b073b3a0a372b05232a0b210a0b5b073b3a0b052b210b073b3a0a0b5b052b210a372327072502150) = box30328_27_gram635_run32 :=
  run_from_eq row30328Orientation.signs 32 9 0xa0b5b073a372b052b3a032a0b210b073a372b052b3a032a0b210a0b5b073a372b052b3a032a0b210a0b5b073b3a0a372b05232a0b210a0b5b073b3a0b052b210b073b3a0a0b5b052b210a372327072502150 box30328_27_gram635_run0_eq (box30328_27_gram635_run32_eq)

private def box30328_27_gram635_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram635_run32 0 0 0 7 (129890654105473) false).map Grid.toRows)
private def box30328_27_gram635_left : Option (Grid 12) := box30328_27_gram635_leftRows.map Grid.ofRows
private theorem box30328_27_gram635_left_eq : splitChild? row30328Orientation.signs box30328_27_gram635_run32 0 0 0 7 (129890654105473) false = box30328_27_gram635_left := by decide +kernel

private def box30328_27_gram635_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram635_run32 0 0 0 7 (129890654105473) true).map Grid.toRows)
private def box30328_27_gram635_right : Option (Grid 12) := box30328_27_gram635_rightRows.map Grid.ofRows
private theorem box30328_27_gram635_right_eq : splitChild? row30328Orientation.signs box30328_27_gram635_run32 0 0 0 7 (129890654105473) true = box30328_27_gram635_right := by decide +kernel

private def box30328_27_gram636_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram635_left.bind (run row30328Orientation.signs 32 0x87628732863263703270726082507630852063b880b6827680736073876372638653825387b032a0637082508730763082306520532063b880b6807360738653a37287b032a0532063b880b680738753a372a07232a08650532072b580738753a37265b032a06370b250532053b7b073a372b0526052b3a032a0b210b0736572a372a072b3a032707250))).map Grid.toRows)
private def box30328_27_gram636_run0 : Option (Grid 12) := box30328_27_gram636_run0Rows.map Grid.ofRows
private theorem box30328_27_gram636_run0_eq : (box30328_27_gram635_left.bind (run row30328Orientation.signs 32 0x87628732863263703270726082507630852063b880b6827680736073876372638653825387b032a0637082508730763082306520532063b880b6807360738653a37287b032a0532063b880b680738753a372a07232a08650532072b580738753a37265b032a06370b250532053b7b073a372b0526052b3a032a0b210b0736572a372a072b3a032707250)) = box30328_27_gram636_run0 := by decide +kernel

private def box30328_27_gram636_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram636_run0.bind (run row30328Orientation.signs 32 0x87628732863263703270726082507630852063b880b6827680736073876372638653825387b032a0637082508730763082306520532063b880b6807360738653a37287b032a0532063b8))).map Grid.toRows)
private def box30328_27_gram636_run32 : Option (Grid 12) := box30328_27_gram636_run32Rows.map Grid.ofRows
private theorem box30328_27_gram636_run32_eq : (box30328_27_gram636_run0.bind (run row30328Orientation.signs 32 0x87628732863263703270726082507630852063b880b6827680736073876372638653825387b032a0637082508730763082306520532063b880b6807360738653a37287b032a0532063b8)) = box30328_27_gram636_run32 := by decide +kernel

private def box30328_27_gram636_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram636_run32.bind (run row30328Orientation.signs 5 0x87628732863263703270))).map Grid.toRows)
private def box30328_27_gram636_run64 : Option (Grid 12) := box30328_27_gram636_run64Rows.map Grid.ofRows
private theorem box30328_27_gram636_run64_eq : (box30328_27_gram636_run32.bind (run row30328Orientation.signs 5 0x87628732863263703270)) = box30328_27_gram636_run64 := by decide +kernel

private theorem box30328_27_gram636_run : box30328_27_gram635_left.bind (run row30328Orientation.signs 69 0x87628732863263703270726082507630852063b880b6827680736073876372638653825387b032a0637082508730763082306520532063b880b6807360738653a37287b032a0532063b880b680738753a372a07232a08650532072b580738753a37265b032a06370b250532053b7b073a372b0526052b3a032a0b210b0736572a372a072b3a032707250) = box30328_27_gram636_run64 :=
  run_from_eq row30328Orientation.signs 32 37 0x87628732863263703270726082507630852063b880b6827680736073876372638653825387b032a0637082508730763082306520532063b880b6807360738653a37287b032a0532063b880b680738753a372a07232a08650532072b580738753a37265b032a06370b250532053b7b073a372b0526052b3a032a0b210b0736572a372a072b3a032707250 box30328_27_gram636_run0_eq (run_from_eq row30328Orientation.signs 32 5 0x87628732863263703270726082507630852063b880b6827680736073876372638653825387b032a0637082508730763082306520532063b880b6807360738653a37287b032a0532063b8 box30328_27_gram636_run32_eq (box30328_27_gram636_run64_eq))

def box30328_27_gram636 : Tree 12 := .close 69 0x87628732863263703270726082507630852063b880b6827680736073876372638653825387b032a0637082508730763082306520532063b880b6807360738653a37287b032a0532063b880b680738753a372a07232a08650532072b580738753a37265b032a06370b250532053b7b073a372b0526052b3a032a0b210b0736572a372a072b3a032707250
private theorem box30328_27_gram636_checked : box30328_27_gram636.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram635_left = true :=
  Tree.checkToFrom_close_eq box30328_27_gram636_run (by decide +kernel)

private def box30328_27_gram637_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram635_right.bind (run row30328Orientation.signs 32 0x80b66085658380735372b05287b086b065b086a063a0a83080b6b273b073a853b0526052b3a0b2a032a08650b2a7a0738073a6726572a372a07260725370327072507230))).map Grid.toRows)
private def box30328_27_gram637_run0 : Option (Grid 12) := box30328_27_gram637_run0Rows.map Grid.ofRows
private theorem box30328_27_gram637_run0_eq : (box30328_27_gram635_right.bind (run row30328Orientation.signs 32 0x80b66085658380735372b05287b086b065b086a063a0a83080b6b273b073a853b0526052b3a0b2a032a08650b2a7a0738073a6726572a372a07260725370327072507230)) = box30328_27_gram637_run0 := by decide +kernel

private def box30328_27_gram637_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram637_run0.bind (run row30328Orientation.signs 2 0x80b66085))).map Grid.toRows)
private def box30328_27_gram637_run32 : Option (Grid 12) := box30328_27_gram637_run32Rows.map Grid.ofRows
private theorem box30328_27_gram637_run32_eq : (box30328_27_gram637_run0.bind (run row30328Orientation.signs 2 0x80b66085)) = box30328_27_gram637_run32 := by decide +kernel

private theorem box30328_27_gram637_run : box30328_27_gram635_right.bind (run row30328Orientation.signs 34 0x80b66085658380735372b05287b086b065b086a063a0a83080b6b273b073a853b0526052b3a0b2a032a08650b2a7a0738073a6726572a372a07260725370327072507230) = box30328_27_gram637_run32 :=
  run_from_eq row30328Orientation.signs 32 2 0x80b66085658380735372b05287b086b065b086a063a0a83080b6b273b073a853b0526052b3a0b2a032a08650b2a7a0738073a6726572a372a07260725370327072507230 box30328_27_gram637_run0_eq (box30328_27_gram637_run32_eq)

def box30328_27_gram637 : Tree 12 := .close 34 0x80b66085658380735372b05287b086b065b086a063a0a83080b6b273b073a853b0526052b3a0b2a032a08650b2a7a0738073a6726572a372a07260725370327072507230
private theorem box30328_27_gram637_checked : box30328_27_gram637.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram635_right = true :=
  Tree.checkToFrom_close_eq box30328_27_gram637_run (by decide +kernel)

def box30328_27_gram635 : Tree 12 := .split 41 0xa0b5b073a372b052b3a032a0b210b073a372b052b3a032a0b210a0b5b073a372b052b3a032a0b210a0b5b073b3a0a372b05232a0b210a0b5b073b3a0b052b210b073b3a0a0b5b052b210a372327072502150 0 7 (129890654105473) box30328_27_gram636 box30328_27_gram637
private theorem box30328_27_gram635_checked : box30328_27_gram635.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram634_left = true :=
  Tree.checkToFrom_split_eq box30328_27_gram635_run box30328_27_gram635_left_eq box30328_27_gram635_right_eq box30328_27_gram636_checked box30328_27_gram637_checked

private def box30328_27_gram638_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram634_right.bind (run row30328Orientation.signs 32 0x8563538263705360326082507630652063b880b682766073706386538730823063b882b680b6865386a0a853a83063b880b686508073875353b7a372b05265b065a0b3a0b2a032a06370a0b5a372b0526052b210b0a5a67265725370327072502150))).map Grid.toRows)
private def box30328_27_gram638_run0 : Option (Grid 12) := box30328_27_gram638_run0Rows.map Grid.ofRows
private theorem box30328_27_gram638_run0_eq : (box30328_27_gram634_right.bind (run row30328Orientation.signs 32 0x8563538263705360326082507630652063b880b682766073706386538730823063b882b680b6865386a0a853a83063b880b686508073875353b7a372b05265b065a0b3a0b2a032a06370a0b5a372b0526052b210b0a5a67265725370327072502150)) = box30328_27_gram638_run0 := by decide +kernel

private def box30328_27_gram638_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram638_run0.bind (run row30328Orientation.signs 17 0x8563538263705360326082507630652063b880b682766073706386538730823063b8))).map Grid.toRows)
private def box30328_27_gram638_run32 : Option (Grid 12) := box30328_27_gram638_run32Rows.map Grid.ofRows
private theorem box30328_27_gram638_run32_eq : (box30328_27_gram638_run0.bind (run row30328Orientation.signs 17 0x8563538263705360326082507630652063b880b682766073706386538730823063b8)) = box30328_27_gram638_run32 := by decide +kernel

private theorem box30328_27_gram638_run : box30328_27_gram634_right.bind (run row30328Orientation.signs 49 0x8563538263705360326082507630652063b880b682766073706386538730823063b882b680b6865386a0a853a83063b880b686508073875353b7a372b05265b065a0b3a0b2a032a06370a0b5a372b0526052b210b0a5a67265725370327072502150) = box30328_27_gram638_run32 :=
  run_from_eq row30328Orientation.signs 32 17 0x8563538263705360326082507630652063b880b682766073706386538730823063b882b680b6865386a0a853a83063b880b686508073875353b7a372b05265b065a0b3a0b2a032a06370a0b5a372b0526052b210b0a5a67265725370327072502150 box30328_27_gram638_run0_eq (box30328_27_gram638_run32_eq)

def box30328_27_gram638 : Tree 12 := .close 49 0x8563538263705360326082507630652063b880b682766073706386538730823063b882b680b6865386a0a853a83063b880b686508073875353b7a372b05265b065a0b3a0b2a032a06370a0b5a372b0526052b210b0a5a67265725370327072502150
private theorem box30328_27_gram638_checked : box30328_27_gram638.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram634_right = true :=
  Tree.checkToFrom_close_eq box30328_27_gram638_run (by decide +kernel)

def box30328_27_gram634 : Tree 12 := .split 3 0xb2a7b0a5ba75 0 5 (129890654105473) box30328_27_gram635 box30328_27_gram638
private theorem box30328_27_gram634_checked : box30328_27_gram634.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram632_right = true :=
  Tree.checkToFrom_split_eq box30328_27_gram634_run box30328_27_gram634_left_eq box30328_27_gram634_right_eq box30328_27_gram635_checked box30328_27_gram638_checked

def box30328_27_gram632 : Tree 12 := .split 0 0x0 5 7 (-188716769876642) box30328_27_gram633 box30328_27_gram634
private theorem box30328_27_gram632_checked : box30328_27_gram632.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram631_left = true :=
  Tree.checkToFrom_split_eq box30328_27_gram632_run box30328_27_gram632_left_eq box30328_27_gram632_right_eq box30328_27_gram633_checked box30328_27_gram634_checked

private def box30328_27_gram639_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram631_right.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_27_gram639_run0 : Option (Grid 12) := box30328_27_gram639_run0Rows.map Grid.ofRows
private theorem box30328_27_gram639_run0_eq : (box30328_27_gram631_right.bind (run row30328Orientation.signs 1 0x7150)) = box30328_27_gram639_run0 := by decide +kernel

private theorem box30328_27_gram639_run : box30328_27_gram631_right.bind (run row30328Orientation.signs 1 0x7150) = box30328_27_gram639_run0 :=
  box30328_27_gram639_run0_eq

def box30328_27_gram639 : Tree 12 := .close 1 0x7150
private theorem box30328_27_gram639_checked : box30328_27_gram639.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram631_right = true :=
  Tree.checkToFrom_close_eq box30328_27_gram639_run (by decide +kernel)

def box30328_27_gram631 : Tree 12 := .split 13 0x637232a0a37232a0a37232a0a37232a0a37232a0a372a0b5b052 0 7 (141186272924059) box30328_27_gram632 box30328_27_gram639
private theorem box30328_27_gram631_checked : box30328_27_gram631.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram630_left = true :=
  Tree.checkToFrom_split_eq box30328_27_gram631_run box30328_27_gram631_left_eq box30328_27_gram631_right_eq box30328_27_gram632_checked box30328_27_gram639_checked

private def box30328_27_gram640_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram630_right.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_27_gram640_run0 : Option (Grid 12) := box30328_27_gram640_run0Rows.map Grid.ofRows
private theorem box30328_27_gram640_run0_eq : (box30328_27_gram630_right.bind (run row30328Orientation.signs 1 0x7150)) = box30328_27_gram640_run0 := by decide +kernel

private theorem box30328_27_gram640_run : box30328_27_gram630_right.bind (run row30328Orientation.signs 1 0x7150) = box30328_27_gram640_run0 :=
  box30328_27_gram640_run0_eq

def box30328_27_gram640 : Tree 12 := .close 1 0x7150
private theorem box30328_27_gram640_checked : box30328_27_gram640.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram630_right = true :=
  Tree.checkToFrom_close_eq box30328_27_gram640_run (by decide +kernel)

def box30328_27_gram630 : Tree 12 := .split 4 0x3270b2a572a5ba75 0 5 (141186272924059) box30328_27_gram631 box30328_27_gram640
theorem box30328_27_gram630_checked : box30328_27_gram630.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram629_left = true :=
  Tree.checkToFrom_split_eq box30328_27_gram630_run box30328_27_gram630_left_eq box30328_27_gram630_right_eq box30328_27_gram631_checked box30328_27_gram640_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
