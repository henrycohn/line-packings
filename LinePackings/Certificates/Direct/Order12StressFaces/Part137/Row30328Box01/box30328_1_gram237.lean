module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box01.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box01.Bounds

/-! # Gram checks for row 30328 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_1_gram237_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_1_gram195_right.bind (run row30328Orientation.signs 1 0xa052))).map Grid.toRows)
private def box30328_1_gram237_run0 : Option (Grid 12) := box30328_1_gram237_run0Rows.map Grid.ofRows
private theorem box30328_1_gram237_run0_eq : (box30328_1_gram195_right.bind (run row30328Orientation.signs 1 0xa052)) = box30328_1_gram237_run0 := by decide +kernel

private theorem box30328_1_gram237_run : box30328_1_gram195_right.bind (run row30328Orientation.signs 1 0xa052) = box30328_1_gram237_run0 :=
  box30328_1_gram237_run0_eq

private def box30328_1_gram237_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_1_gram237_run0 0 0 0 7 (156654255211450) false).map Grid.toRows)
private def box30328_1_gram237_left : Option (Grid 12) := box30328_1_gram237_leftRows.map Grid.ofRows
private theorem box30328_1_gram237_left_eq : splitChild? row30328Orientation.signs box30328_1_gram237_run0 0 0 0 7 (156654255211450) false = box30328_1_gram237_left := by decide +kernel

private def box30328_1_gram237_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_1_gram237_run0 0 0 0 7 (156654255211450) true).map Grid.toRows)
private def box30328_1_gram237_right : Option (Grid 12) := box30328_1_gram237_rightRows.map Grid.ofRows
private theorem box30328_1_gram237_right_eq : splitChild? row30328Orientation.signs box30328_1_gram237_run0 0 0 0 7 (156654255211450) true = box30328_1_gram237_right := by decide +kernel

private theorem box30328_1_gram238_run : box30328_1_gram237_left.bind (run row30328Orientation.signs 0 0x0) = box30328_1_gram237_left :=
  run_from_zero row30328Orientation.signs 0 box30328_1_gram237_left

private def box30328_1_gram238_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_1_gram237_left 0 0 5 7 (-157934932433951) false).map Grid.toRows)
private def box30328_1_gram238_left : Option (Grid 12) := box30328_1_gram238_leftRows.map Grid.ofRows
private theorem box30328_1_gram238_left_eq : splitChild? row30328Orientation.signs box30328_1_gram237_left 0 0 5 7 (-157934932433951) false = box30328_1_gram238_left := by decide +kernel

private def box30328_1_gram238_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_1_gram237_left 0 0 5 7 (-157934932433951) true).map Grid.toRows)
private def box30328_1_gram238_right : Option (Grid 12) := box30328_1_gram238_rightRows.map Grid.ofRows
private theorem box30328_1_gram238_right_eq : splitChild? row30328Orientation.signs box30328_1_gram237_left 0 0 5 7 (-157934932433951) true = box30328_1_gram238_right := by decide +kernel

private def box30328_1_gram239_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_1_gram238_left.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_1_gram239_run0 : Option (Grid 12) := box30328_1_gram239_run0Rows.map Grid.ofRows
private theorem box30328_1_gram239_run0_eq : (box30328_1_gram238_left.bind (run row30328Orientation.signs 1 0x7150)) = box30328_1_gram239_run0 := by decide +kernel

private theorem box30328_1_gram239_run : box30328_1_gram238_left.bind (run row30328Orientation.signs 1 0x7150) = box30328_1_gram239_run0 :=
  box30328_1_gram239_run0_eq

def box30328_1_gram239 : Tree 12 := .close 1 0x7150
private theorem box30328_1_gram239_checked : box30328_1_gram239.checkToFrom row30328Orientation.signs (fun _ => false) box30328_1_gram238_left = true :=
  Tree.checkToFrom_close_eq box30328_1_gram239_run (by decide +kernel)

private def box30328_1_gram240_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_1_gram238_right.bind (run row30328Orientation.signs 1 0xba75))).map Grid.toRows)
private def box30328_1_gram240_run0 : Option (Grid 12) := box30328_1_gram240_run0Rows.map Grid.ofRows
private theorem box30328_1_gram240_run0_eq : (box30328_1_gram238_right.bind (run row30328Orientation.signs 1 0xba75)) = box30328_1_gram240_run0 := by decide +kernel

private theorem box30328_1_gram240_run : box30328_1_gram238_right.bind (run row30328Orientation.signs 1 0xba75) = box30328_1_gram240_run0 :=
  box30328_1_gram240_run0_eq

private def box30328_1_gram240_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_1_gram240_run0 0 0 0 5 (180405787128448) false).map Grid.toRows)
private def box30328_1_gram240_left : Option (Grid 12) := box30328_1_gram240_leftRows.map Grid.ofRows
private theorem box30328_1_gram240_left_eq : splitChild? row30328Orientation.signs box30328_1_gram240_run0 0 0 0 5 (180405787128448) false = box30328_1_gram240_left := by decide +kernel

private def box30328_1_gram240_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_1_gram240_run0 0 0 0 5 (180405787128448) true).map Grid.toRows)
private def box30328_1_gram240_right : Option (Grid 12) := box30328_1_gram240_rightRows.map Grid.ofRows
private theorem box30328_1_gram240_right_eq : splitChild? row30328Orientation.signs box30328_1_gram240_run0 0 0 0 5 (180405787128448) true = box30328_1_gram240_right := by decide +kernel

private def box30328_1_gram241_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_1_gram240_left.bind (run row30328Orientation.signs 4 0xa152b052b2512150))).map Grid.toRows)
private def box30328_1_gram241_run0 : Option (Grid 12) := box30328_1_gram241_run0Rows.map Grid.ofRows
private theorem box30328_1_gram241_run0_eq : (box30328_1_gram240_left.bind (run row30328Orientation.signs 4 0xa152b052b2512150)) = box30328_1_gram241_run0 := by decide +kernel

private theorem box30328_1_gram241_run : box30328_1_gram240_left.bind (run row30328Orientation.signs 4 0xa152b052b2512150) = box30328_1_gram241_run0 :=
  box30328_1_gram241_run0_eq

private def box30328_1_gram241_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_1_gram241_run0 0 0 0 7 (132902723294452) false).map Grid.toRows)
private def box30328_1_gram241_left : Option (Grid 12) := box30328_1_gram241_leftRows.map Grid.ofRows
private theorem box30328_1_gram241_left_eq : splitChild? row30328Orientation.signs box30328_1_gram241_run0 0 0 0 7 (132902723294452) false = box30328_1_gram241_left := by decide +kernel

private def box30328_1_gram241_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_1_gram241_run0 0 0 0 7 (132902723294452) true).map Grid.toRows)
private def box30328_1_gram241_right : Option (Grid 12) := box30328_1_gram241_rightRows.map Grid.ofRows
private theorem box30328_1_gram241_right_eq : splitChild? row30328Orientation.signs box30328_1_gram241_run0 0 0 0 7 (132902723294452) true = box30328_1_gram241_right := by decide +kernel

private def box30328_1_gram242_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_1_gram241_left.bind (run row30328Orientation.signs 3 0x6372327072a0))).map Grid.toRows)
private def box30328_1_gram242_run0 : Option (Grid 12) := box30328_1_gram242_run0Rows.map Grid.ofRows
private theorem box30328_1_gram242_run0_eq : (box30328_1_gram241_left.bind (run row30328Orientation.signs 3 0x6372327072a0)) = box30328_1_gram242_run0 := by decide +kernel

private theorem box30328_1_gram242_run : box30328_1_gram241_left.bind (run row30328Orientation.signs 3 0x6372327072a0) = box30328_1_gram242_run0 :=
  box30328_1_gram242_run0_eq

private def box30328_1_gram242_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_1_gram242_run0 0 0 5 7 (-134823739128203) false).map Grid.toRows)
private def box30328_1_gram242_left : Option (Grid 12) := box30328_1_gram242_leftRows.map Grid.ofRows
private theorem box30328_1_gram242_left_eq : splitChild? row30328Orientation.signs box30328_1_gram242_run0 0 0 5 7 (-134823739128203) false = box30328_1_gram242_left := by decide +kernel

private def box30328_1_gram242_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_1_gram242_run0 0 0 5 7 (-134823739128203) true).map Grid.toRows)
private def box30328_1_gram242_right : Option (Grid 12) := box30328_1_gram242_rightRows.map Grid.ofRows
private theorem box30328_1_gram242_right_eq : splitChild? row30328Orientation.signs box30328_1_gram242_run0 0 0 5 7 (-134823739128203) true = box30328_1_gram242_right := by decide +kernel

private def box30328_1_gram243_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_1_gram242_left.bind (run row30328Orientation.signs 32 0x63b88673b3a263b88673637232a063b8867363b8867363b88673b3a2a3726372b2a072a032a063b886708230a8b7a0b580738753b3a2a672a3726072b05232a05310a372b2a032a03170713071a5a3723172a1b072a032a0713072b5a0b571a531a2a372b052a1b0b2a072a032a0b0a7a0b5b0a5ba75a372))).map Grid.toRows)
private def box30328_1_gram243_run0 : Option (Grid 12) := box30328_1_gram243_run0Rows.map Grid.ofRows
private theorem box30328_1_gram243_run0_eq : (box30328_1_gram242_left.bind (run row30328Orientation.signs 32 0x63b88673b3a263b88673637232a063b8867363b8867363b88673b3a2a3726372b2a072a032a063b886708230a8b7a0b580738753b3a2a672a3726072b05232a05310a372b2a032a03170713071a5a3723172a1b072a032a0713072b5a0b571a531a2a372b052a1b0b2a072a032a0b0a7a0b5b0a5ba75a372)) = box30328_1_gram243_run0 := by decide +kernel

private def box30328_1_gram243_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_1_gram243_run0.bind (run row30328Orientation.signs 28 0x63b88673b3a263b88673637232a063b8867363b8867363b88673b3a2a3726372b2a072a032a063b886708230a8b7a0b580738753b3a2a672))).map Grid.toRows)
private def box30328_1_gram243_run32 : Option (Grid 12) := box30328_1_gram243_run32Rows.map Grid.ofRows
private theorem box30328_1_gram243_run32_eq : (box30328_1_gram243_run0.bind (run row30328Orientation.signs 28 0x63b88673b3a263b88673637232a063b8867363b8867363b88673b3a2a3726372b2a072a032a063b886708230a8b7a0b580738753b3a2a672)) = box30328_1_gram243_run32 := by decide +kernel

private theorem box30328_1_gram243_run : box30328_1_gram242_left.bind (run row30328Orientation.signs 60 0x63b88673b3a263b88673637232a063b8867363b8867363b88673b3a2a3726372b2a072a032a063b886708230a8b7a0b580738753b3a2a672a3726072b05232a05310a372b2a032a03170713071a5a3723172a1b072a032a0713072b5a0b571a531a2a372b052a1b0b2a072a032a0b0a7a0b5b0a5ba75a372) = box30328_1_gram243_run32 :=
  run_from_eq row30328Orientation.signs 32 28 0x63b88673b3a263b88673637232a063b8867363b8867363b88673b3a2a3726372b2a072a032a063b886708230a8b7a0b580738753b3a2a672a3726072b05232a05310a372b2a032a03170713071a5a3723172a1b072a032a0713072b5a0b571a531a2a372b052a1b0b2a072a032a0b0a7a0b5b0a5ba75a372 box30328_1_gram243_run0_eq (box30328_1_gram243_run32_eq)

private def box30328_1_gram243_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_1_gram243_run32 0 0 0 5 (168530021169949) false).map Grid.toRows)
private def box30328_1_gram243_left : Option (Grid 12) := box30328_1_gram243_leftRows.map Grid.ofRows
private theorem box30328_1_gram243_left_eq : splitChild? row30328Orientation.signs box30328_1_gram243_run32 0 0 0 5 (168530021169949) false = box30328_1_gram243_left := by decide +kernel

private def box30328_1_gram243_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_1_gram243_run32 0 0 0 5 (168530021169949) true).map Grid.toRows)
private def box30328_1_gram243_right : Option (Grid 12) := box30328_1_gram243_rightRows.map Grid.ofRows
private theorem box30328_1_gram243_right_eq : splitChild? row30328Orientation.signs box30328_1_gram243_run32 0 0 0 5 (168530021169949) true = box30328_1_gram243_right := by decide +kernel

private def box30328_1_gram244_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_1_gram243_left.bind (run row30328Orientation.signs 13 0x80738762805282b6825386a072a032a0a0b5a8538753b0525310))).map Grid.toRows)
private def box30328_1_gram244_run0 : Option (Grid 12) := box30328_1_gram244_run0Rows.map Grid.ofRows
private theorem box30328_1_gram244_run0_eq : (box30328_1_gram243_left.bind (run row30328Orientation.signs 13 0x80738762805282b6825386a072a032a0a0b5a8538753b0525310)) = box30328_1_gram244_run0 := by decide +kernel

private theorem box30328_1_gram244_run : box30328_1_gram243_left.bind (run row30328Orientation.signs 13 0x80738762805282b6825386a072a032a0a0b5a8538753b0525310) = box30328_1_gram244_run0 :=
  box30328_1_gram244_run0_eq

def box30328_1_gram244 : Tree 12 := .close 13 0x80738762805282b6825386a072a032a0a0b5a8538753b0525310
private theorem box30328_1_gram244_checked : box30328_1_gram244.checkToFrom row30328Orientation.signs (fun _ => false) box30328_1_gram243_left = true :=
  Tree.checkToFrom_close_eq box30328_1_gram244_run (by decide +kernel)

private def box30328_1_gram245_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_1_gram243_right.bind (run row30328Orientation.signs 13 0x80738762805286a072a082b6a0b58673a8538753a25382535310))).map Grid.toRows)
private def box30328_1_gram245_run0 : Option (Grid 12) := box30328_1_gram245_run0Rows.map Grid.ofRows
private theorem box30328_1_gram245_run0_eq : (box30328_1_gram243_right.bind (run row30328Orientation.signs 13 0x80738762805286a072a082b6a0b58673a8538753a25382535310)) = box30328_1_gram245_run0 := by decide +kernel

private theorem box30328_1_gram245_run : box30328_1_gram243_right.bind (run row30328Orientation.signs 13 0x80738762805286a072a082b6a0b58673a8538753a25382535310) = box30328_1_gram245_run0 :=
  box30328_1_gram245_run0_eq

def box30328_1_gram245 : Tree 12 := .close 13 0x80738762805286a072a082b6a0b58673a8538753a25382535310
private theorem box30328_1_gram245_checked : box30328_1_gram245.checkToFrom row30328Orientation.signs (fun _ => false) box30328_1_gram243_right = true :=
  Tree.checkToFrom_close_eq box30328_1_gram245_run (by decide +kernel)

def box30328_1_gram243 : Tree 12 := .split 60 0x63b88673b3a263b88673637232a063b8867363b8867363b88673b3a2a3726372b2a072a032a063b886708230a8b7a0b580738753b3a2a672a3726072b05232a05310a372b2a032a03170713071a5a3723172a1b072a032a0713072b5a0b571a531a2a372b052a1b0b2a072a032a0b0a7a0b5b0a5ba75a372 0 5 (168530021169949) box30328_1_gram244 box30328_1_gram245
private theorem box30328_1_gram243_checked : box30328_1_gram243.checkToFrom row30328Orientation.signs (fun _ => false) box30328_1_gram242_left = true :=
  Tree.checkToFrom_split_eq box30328_1_gram243_run box30328_1_gram243_left_eq box30328_1_gram243_right_eq box30328_1_gram244_checked box30328_1_gram245_checked

private def box30328_1_gram246_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_1_gram242_right.bind (run row30328Orientation.signs 32 0x652065878765607360528732653272a032a087306520531063b882b6a2b572b5a0b5b3a5b2758673b0736073a372b0528052b27172a032a0637031707130b310531063b882b6a2b572b5a0b5b1a571a58673b3a2a372a1723172b0526052b27172a032a0637082307130652063b8a0b571a5b3a2a372a1723172b052605272a032a0867071306520b2a7a0b571a5b0a5807331a2a372a172b0526052b2a072a032a07130312065b765a7b3a787b5a0b571a5b0a5ba75a372))).map Grid.toRows)
private def box30328_1_gram246_run0 : Option (Grid 12) := box30328_1_gram246_run0Rows.map Grid.ofRows
private theorem box30328_1_gram246_run0_eq : (box30328_1_gram242_right.bind (run row30328Orientation.signs 32 0x652065878765607360528732653272a032a087306520531063b882b6a2b572b5a0b5b3a5b2758673b0736073a372b0528052b27172a032a0637031707130b310531063b882b6a2b572b5a0b5b1a571a58673b3a2a372a1723172b0526052b27172a032a0637082307130652063b8a0b571a5b3a2a372a1723172b052605272a032a0867071306520b2a7a0b571a5b0a5807331a2a372a172b0526052b2a072a032a07130312065b765a7b3a787b5a0b571a5b0a5ba75a372)) = box30328_1_gram246_run0 := by decide +kernel

private def box30328_1_gram246_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_1_gram246_run0.bind (run row30328Orientation.signs 32 0x652065878765607360528732653272a032a087306520531063b882b6a2b572b5a0b5b3a5b2758673b0736073a372b0528052b27172a032a0637031707130b310531063b882b6a2b572b5a0b5b1a571a58673b3a2a372a1723172b0526052b27172a032a0637082307130652063b8a0b571a5b3a2a372a172))).map Grid.toRows)
private def box30328_1_gram246_run32 : Option (Grid 12) := box30328_1_gram246_run32Rows.map Grid.ofRows
private theorem box30328_1_gram246_run32_eq : (box30328_1_gram246_run0.bind (run row30328Orientation.signs 32 0x652065878765607360528732653272a032a087306520531063b882b6a2b572b5a0b5b3a5b2758673b0736073a372b0528052b27172a032a0637031707130b310531063b882b6a2b572b5a0b5b1a571a58673b3a2a372a1723172b0526052b27172a032a0637082307130652063b8a0b571a5b3a2a372a172)) = box30328_1_gram246_run32 := by decide +kernel

private def box30328_1_gram246_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_1_gram246_run32.bind (run row30328Orientation.signs 28 0x652065878765607360528732653272a032a087306520531063b882b6a2b572b5a0b5b3a5b2758673b0736073a372b0528052b27172a032a0))).map Grid.toRows)
private def box30328_1_gram246_run64 : Option (Grid 12) := box30328_1_gram246_run64Rows.map Grid.ofRows
private theorem box30328_1_gram246_run64_eq : (box30328_1_gram246_run32.bind (run row30328Orientation.signs 28 0x652065878765607360528732653272a032a087306520531063b882b6a2b572b5a0b5b3a5b2758673b0736073a372b0528052b27172a032a0)) = box30328_1_gram246_run64 := by decide +kernel

private theorem box30328_1_gram246_run : box30328_1_gram242_right.bind (run row30328Orientation.signs 92 0x652065878765607360528732653272a032a087306520531063b882b6a2b572b5a0b5b3a5b2758673b0736073a372b0528052b27172a032a0637031707130b310531063b882b6a2b572b5a0b5b1a571a58673b3a2a372a1723172b0526052b27172a032a0637082307130652063b8a0b571a5b3a2a372a1723172b052605272a032a0867071306520b2a7a0b571a5b0a5807331a2a372a172b0526052b2a072a032a07130312065b765a7b3a787b5a0b571a5b0a5ba75a372) = box30328_1_gram246_run64 :=
  run_from_eq row30328Orientation.signs 32 60 0x652065878765607360528732653272a032a087306520531063b882b6a2b572b5a0b5b3a5b2758673b0736073a372b0528052b27172a032a0637031707130b310531063b882b6a2b572b5a0b5b1a571a58673b3a2a372a1723172b0526052b27172a032a0637082307130652063b8a0b571a5b3a2a372a1723172b052605272a032a0867071306520b2a7a0b571a5b0a5807331a2a372a172b0526052b2a072a032a07130312065b765a7b3a787b5a0b571a5b0a5ba75a372 box30328_1_gram246_run0_eq (run_from_eq row30328Orientation.signs 32 28 0x652065878765607360528732653272a032a087306520531063b882b6a2b572b5a0b5b3a5b2758673b0736073a372b0528052b27172a032a0637031707130b310531063b882b6a2b572b5a0b5b1a571a58673b3a2a372a1723172b0526052b27172a032a0637082307130652063b8a0b571a5b3a2a372a172 box30328_1_gram246_run32_eq (box30328_1_gram246_run64_eq))

def box30328_1_gram246 : Tree 12 := .close 92 0x652065878765607360528732653272a032a087306520531063b882b6a2b572b5a0b5b3a5b2758673b0736073a372b0528052b27172a032a0637031707130b310531063b882b6a2b572b5a0b5b1a571a58673b3a2a372a1723172b0526052b27172a032a0637082307130652063b8a0b571a5b3a2a372a1723172b052605272a032a0867071306520b2a7a0b571a5b0a5807331a2a372a172b0526052b2a072a032a07130312065b765a7b3a787b5a0b571a5b0a5ba75a372
private theorem box30328_1_gram246_checked : box30328_1_gram246.checkToFrom row30328Orientation.signs (fun _ => false) box30328_1_gram242_right = true :=
  Tree.checkToFrom_close_eq box30328_1_gram246_run (by decide +kernel)

def box30328_1_gram242 : Tree 12 := .split 3 0x6372327072a0 5 7 (-134823739128203) box30328_1_gram243 box30328_1_gram246
private theorem box30328_1_gram242_checked : box30328_1_gram242.checkToFrom row30328Orientation.signs (fun _ => false) box30328_1_gram241_left = true :=
  Tree.checkToFrom_split_eq box30328_1_gram242_run box30328_1_gram242_left_eq box30328_1_gram242_right_eq box30328_1_gram243_checked box30328_1_gram246_checked

private def box30328_1_gram247_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_1_gram241_right.bind (run row30328Orientation.signs 32 0xa32032a77286827682538672a372873253a072a032a0873082b682538052a05186a053a032a0a83082b6a8538253a372a17260728052a05186a053a072a032a0a83082b6a8538253a672a372a1726072b271a05186a053a072a032a0a873a853a672a372a1726072a05153a072a032a0823071a5a372a172a05172a032a071305310a1723172a05172a0713071a5a1723172a05172a032a0713071a531a2a372a172a07272a032a07130712031a2a372a07272a032a0a370a120a0b5b0a5a07380737230))).map Grid.toRows)
private def box30328_1_gram247_run0 : Option (Grid 12) := box30328_1_gram247_run0Rows.map Grid.ofRows
private theorem box30328_1_gram247_run0_eq : (box30328_1_gram241_right.bind (run row30328Orientation.signs 32 0xa32032a77286827682538672a372873253a072a032a0873082b682538052a05186a053a032a0a83082b6a8538253a372a17260728052a05186a053a072a032a0a83082b6a8538253a672a372a1726072b271a05186a053a072a032a0a873a853a672a372a1726072a05153a072a032a0823071a5a372a172a05172a032a071305310a1723172a05172a0713071a5a1723172a05172a032a0713071a531a2a372a172a07272a032a07130712031a2a372a07272a032a0a370a120a0b5b0a5a07380737230)) = box30328_1_gram247_run0 := by decide +kernel

private def box30328_1_gram247_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_1_gram247_run0.bind (run row30328Orientation.signs 32 0xa32032a77286827682538672a372873253a072a032a0873082b682538052a05186a053a032a0a83082b6a8538253a372a17260728052a05186a053a072a032a0a83082b6a8538253a672a372a1726072b271a05186a053a072a032a0a873a853a672a372a1726072a05153a072a032a0823071a5a372a172a05172a032a071305310a172))).map Grid.toRows)
private def box30328_1_gram247_run32 : Option (Grid 12) := box30328_1_gram247_run32Rows.map Grid.ofRows
private theorem box30328_1_gram247_run32_eq : (box30328_1_gram247_run0.bind (run row30328Orientation.signs 32 0xa32032a77286827682538672a372873253a072a032a0873082b682538052a05186a053a032a0a83082b6a8538253a372a17260728052a05186a053a072a032a0a83082b6a8538253a672a372a1726072b271a05186a053a072a032a0a873a853a672a372a1726072a05153a072a032a0823071a5a372a172a05172a032a071305310a172)) = box30328_1_gram247_run32 := by decide +kernel

private def box30328_1_gram247_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_1_gram247_run32.bind (run row30328Orientation.signs 32 0xa32032a77286827682538672a372873253a072a032a0873082b682538052a05186a053a032a0a83082b6a8538253a372a17260728052a05186a053a072a032a0a83082b6))).map Grid.toRows)
private def box30328_1_gram247_run64 : Option (Grid 12) := box30328_1_gram247_run64Rows.map Grid.ofRows
private theorem box30328_1_gram247_run64_eq : (box30328_1_gram247_run32.bind (run row30328Orientation.signs 32 0xa32032a77286827682538672a372873253a072a032a0873082b682538052a05186a053a032a0a83082b6a8538253a372a17260728052a05186a053a072a032a0a83082b6)) = box30328_1_gram247_run64 := by decide +kernel

private def box30328_1_gram247_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_1_gram247_run64.bind (run row30328Orientation.signs 2 0xa32032a7))).map Grid.toRows)
private def box30328_1_gram247_run96 : Option (Grid 12) := box30328_1_gram247_run96Rows.map Grid.ofRows
private theorem box30328_1_gram247_run96_eq : (box30328_1_gram247_run64.bind (run row30328Orientation.signs 2 0xa32032a7)) = box30328_1_gram247_run96 := by decide +kernel

private theorem box30328_1_gram247_run : box30328_1_gram241_right.bind (run row30328Orientation.signs 98 0xa32032a77286827682538672a372873253a072a032a0873082b682538052a05186a053a032a0a83082b6a8538253a372a17260728052a05186a053a072a032a0a83082b6a8538253a672a372a1726072b271a05186a053a072a032a0a873a853a672a372a1726072a05153a072a032a0823071a5a372a172a05172a032a071305310a1723172a05172a0713071a5a1723172a05172a032a0713071a531a2a372a172a07272a032a07130712031a2a372a07272a032a0a370a120a0b5b0a5a07380737230) = box30328_1_gram247_run96 :=
  run_from_eq row30328Orientation.signs 32 66 0xa32032a77286827682538672a372873253a072a032a0873082b682538052a05186a053a032a0a83082b6a8538253a372a17260728052a05186a053a072a032a0a83082b6a8538253a672a372a1726072b271a05186a053a072a032a0a873a853a672a372a1726072a05153a072a032a0823071a5a372a172a05172a032a071305310a1723172a05172a0713071a5a1723172a05172a032a0713071a531a2a372a172a07272a032a07130712031a2a372a07272a032a0a370a120a0b5b0a5a07380737230 box30328_1_gram247_run0_eq (run_from_eq row30328Orientation.signs 32 34 0xa32032a77286827682538672a372873253a072a032a0873082b682538052a05186a053a032a0a83082b6a8538253a372a17260728052a05186a053a072a032a0a83082b6a8538253a672a372a1726072b271a05186a053a072a032a0a873a853a672a372a1726072a05153a072a032a0823071a5a372a172a05172a032a071305310a172 box30328_1_gram247_run32_eq (run_from_eq row30328Orientation.signs 32 2 0xa32032a77286827682538672a372873253a072a032a0873082b682538052a05186a053a032a0a83082b6a8538253a372a17260728052a05186a053a072a032a0a83082b6 box30328_1_gram247_run64_eq (box30328_1_gram247_run96_eq)))

def box30328_1_gram247 : Tree 12 := .close 98 0xa32032a77286827682538672a372873253a072a032a0873082b682538052a05186a053a032a0a83082b6a8538253a372a17260728052a05186a053a072a032a0a83082b6a8538253a672a372a1726072b271a05186a053a072a032a0a873a853a672a372a1726072a05153a072a032a0823071a5a372a172a05172a032a071305310a1723172a05172a0713071a5a1723172a05172a032a0713071a531a2a372a172a07272a032a07130712031a2a372a07272a032a0a370a120a0b5b0a5a07380737230
private theorem box30328_1_gram247_checked : box30328_1_gram247.checkToFrom row30328Orientation.signs (fun _ => false) box30328_1_gram241_right = true :=
  Tree.checkToFrom_close_eq box30328_1_gram247_run (by decide +kernel)

def box30328_1_gram241 : Tree 12 := .split 4 0xa152b052b2512150 0 7 (132902723294452) box30328_1_gram242 box30328_1_gram247
private theorem box30328_1_gram241_checked : box30328_1_gram241.checkToFrom row30328Orientation.signs (fun _ => false) box30328_1_gram240_left = true :=
  Tree.checkToFrom_split_eq box30328_1_gram241_run box30328_1_gram241_left_eq box30328_1_gram241_right_eq box30328_1_gram242_checked box30328_1_gram247_checked

private def box30328_1_gram248_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_1_gram240_right.bind (run row30328Orientation.signs 7 0xa0b5b0a771a5b0a5a152a0522150))).map Grid.toRows)
private def box30328_1_gram248_run0 : Option (Grid 12) := box30328_1_gram248_run0Rows.map Grid.ofRows
private theorem box30328_1_gram248_run0_eq : (box30328_1_gram240_right.bind (run row30328Orientation.signs 7 0xa0b5b0a771a5b0a5a152a0522150)) = box30328_1_gram248_run0 := by decide +kernel

private theorem box30328_1_gram248_run : box30328_1_gram240_right.bind (run row30328Orientation.signs 7 0xa0b5b0a771a5b0a5a152a0522150) = box30328_1_gram248_run0 :=
  box30328_1_gram248_run0_eq

private def box30328_1_gram248_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_1_gram248_run0 0 0 0 7 (132902723294452) false).map Grid.toRows)
private def box30328_1_gram248_left : Option (Grid 12) := box30328_1_gram248_leftRows.map Grid.ofRows
private theorem box30328_1_gram248_left_eq : splitChild? row30328Orientation.signs box30328_1_gram248_run0 0 0 0 7 (132902723294452) false = box30328_1_gram248_left := by decide +kernel

private def box30328_1_gram248_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_1_gram248_run0 0 0 0 7 (132902723294452) true).map Grid.toRows)
private def box30328_1_gram248_right : Option (Grid 12) := box30328_1_gram248_rightRows.map Grid.ofRows
private theorem box30328_1_gram248_right_eq : splitChild? row30328Orientation.signs box30328_1_gram248_run0 0 0 0 7 (132902723294452) true = box30328_1_gram248_right := by decide +kernel

private def box30328_1_gram249_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_1_gram248_left.bind (run row30328Orientation.signs 32 0xa372a1726072a05172a0a172a05132a071305310a372a17231707130a0b571a5a1723172b052b27172a032a07130a0b571a5a372a1723172b052b27172a032a07130a0b571a531a2a372a172b052b27132a0713031a2a37272a032a0a370))).map Grid.toRows)
private def box30328_1_gram249_run0 : Option (Grid 12) := box30328_1_gram249_run0Rows.map Grid.ofRows
private theorem box30328_1_gram249_run0_eq : (box30328_1_gram248_left.bind (run row30328Orientation.signs 32 0xa372a1726072a05172a0a172a05132a071305310a372a17231707130a0b571a5a1723172b052b27172a032a07130a0b571a5a372a1723172b052b27172a032a07130a0b571a531a2a372a172b052b27132a0713031a2a37272a032a0a370)) = box30328_1_gram249_run0 := by decide +kernel

private def box30328_1_gram249_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_1_gram249_run0.bind (run row30328Orientation.signs 15 0xa372a1726072a05172a0a172a05132a071305310a372a17231707130a0b5))).map Grid.toRows)
private def box30328_1_gram249_run32 : Option (Grid 12) := box30328_1_gram249_run32Rows.map Grid.ofRows
private theorem box30328_1_gram249_run32_eq : (box30328_1_gram249_run0.bind (run row30328Orientation.signs 15 0xa372a1726072a05172a0a172a05132a071305310a372a17231707130a0b5)) = box30328_1_gram249_run32 := by decide +kernel

private theorem box30328_1_gram249_run : box30328_1_gram248_left.bind (run row30328Orientation.signs 47 0xa372a1726072a05172a0a172a05132a071305310a372a17231707130a0b571a5a1723172b052b27172a032a07130a0b571a5a372a1723172b052b27172a032a07130a0b571a531a2a372a172b052b27132a0713031a2a37272a032a0a370) = box30328_1_gram249_run32 :=
  run_from_eq row30328Orientation.signs 32 15 0xa372a1726072a05172a0a172a05132a071305310a372a17231707130a0b571a5a1723172b052b27172a032a07130a0b571a5a372a1723172b052b27172a032a07130a0b571a531a2a372a172b052b27132a0713031a2a37272a032a0a370 box30328_1_gram249_run0_eq (box30328_1_gram249_run32_eq)

private def box30328_1_gram249_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_1_gram249_run32 0 0 5 7 (-134823739128203) false).map Grid.toRows)
private def box30328_1_gram249_left : Option (Grid 12) := box30328_1_gram249_leftRows.map Grid.ofRows
private theorem box30328_1_gram249_left_eq : splitChild? row30328Orientation.signs box30328_1_gram249_run32 0 0 5 7 (-134823739128203) false = box30328_1_gram249_left := by decide +kernel

private def box30328_1_gram249_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_1_gram249_run32 0 0 5 7 (-134823739128203) true).map Grid.toRows)
private def box30328_1_gram249_right : Option (Grid 12) := box30328_1_gram249_rightRows.map Grid.ofRows
private theorem box30328_1_gram249_right_eq : splitChild? row30328Orientation.signs box30328_1_gram249_run32 0 0 5 7 (-134823739128203) true = box30328_1_gram249_right := by decide +kernel

private def box30328_1_gram250_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_1_gram249_left.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_1_gram250_run0 : Option (Grid 12) := box30328_1_gram250_run0Rows.map Grid.ofRows
private theorem box30328_1_gram250_run0_eq : (box30328_1_gram249_left.bind (run row30328Orientation.signs 1 0x7150)) = box30328_1_gram250_run0 := by decide +kernel

private theorem box30328_1_gram250_run : box30328_1_gram249_left.bind (run row30328Orientation.signs 1 0x7150) = box30328_1_gram250_run0 :=
  box30328_1_gram250_run0_eq

def box30328_1_gram250 : Tree 12 := .close 1 0x7150
private theorem box30328_1_gram250_checked : box30328_1_gram250.checkToFrom row30328Orientation.signs (fun _ => false) box30328_1_gram249_left = true :=
  Tree.checkToFrom_close_eq box30328_1_gram250_run (by decide +kernel)

private def box30328_1_gram251_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_1_gram249_right.bind (run row30328Orientation.signs 32 0xa0535382a37272a032a0531082b6a2b5a0b5b0a586738253a3726372b05287b0b2a082a072a032a03170823063b8a8b7b3a7a2b572b5a0b571a5b0a5ba7586758073a8538753a372b352b052b271a05172a032a06520))).map Grid.toRows)
private def box30328_1_gram251_run0 : Option (Grid 12) := box30328_1_gram251_run0Rows.map Grid.ofRows
private theorem box30328_1_gram251_run0_eq : (box30328_1_gram249_right.bind (run row30328Orientation.signs 32 0xa0535382a37272a032a0531082b6a2b5a0b5b0a586738253a3726372b05287b0b2a082a072a032a03170823063b8a8b7b3a7a2b572b5a0b571a5b0a5ba7586758073a8538753a372b352b052b271a05172a032a06520)) = box30328_1_gram251_run0 := by decide +kernel

private def box30328_1_gram251_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_1_gram251_run0.bind (run row30328Orientation.signs 11 0xa0535382a37272a032a0531082b6a2b5a0b5b0a58673))).map Grid.toRows)
private def box30328_1_gram251_run32 : Option (Grid 12) := box30328_1_gram251_run32Rows.map Grid.ofRows
private theorem box30328_1_gram251_run32_eq : (box30328_1_gram251_run0.bind (run row30328Orientation.signs 11 0xa0535382a37272a032a0531082b6a2b5a0b5b0a58673)) = box30328_1_gram251_run32 := by decide +kernel

private theorem box30328_1_gram251_run : box30328_1_gram249_right.bind (run row30328Orientation.signs 43 0xa0535382a37272a032a0531082b6a2b5a0b5b0a586738253a3726372b05287b0b2a082a072a032a03170823063b8a8b7b3a7a2b572b5a0b571a5b0a5ba7586758073a8538753a372b352b052b271a05172a032a06520) = box30328_1_gram251_run32 :=
  run_from_eq row30328Orientation.signs 32 11 0xa0535382a37272a032a0531082b6a2b5a0b5b0a586738253a3726372b05287b0b2a082a072a032a03170823063b8a8b7b3a7a2b572b5a0b571a5b0a5ba7586758073a8538753a372b352b052b271a05172a032a06520 box30328_1_gram251_run0_eq (box30328_1_gram251_run32_eq)

def box30328_1_gram251 : Tree 12 := .close 43 0xa0535382a37272a032a0531082b6a2b5a0b5b0a586738253a3726372b05287b0b2a082a072a032a03170823063b8a8b7b3a7a2b572b5a0b571a5b0a5ba7586758073a8538753a372b352b052b271a05172a032a06520
private theorem box30328_1_gram251_checked : box30328_1_gram251.checkToFrom row30328Orientation.signs (fun _ => false) box30328_1_gram249_right = true :=
  Tree.checkToFrom_close_eq box30328_1_gram251_run (by decide +kernel)

def box30328_1_gram249 : Tree 12 := .split 47 0xa372a1726072a05172a0a172a05132a071305310a372a17231707130a0b571a5a1723172b052b27172a032a07130a0b571a5a372a1723172b052b27172a032a07130a0b571a531a2a372a172b052b27132a0713031a2a37272a032a0a370 5 7 (-134823739128203) box30328_1_gram250 box30328_1_gram251
private theorem box30328_1_gram249_checked : box30328_1_gram249.checkToFrom row30328Orientation.signs (fun _ => false) box30328_1_gram248_left = true :=
  Tree.checkToFrom_split_eq box30328_1_gram249_run box30328_1_gram249_left_eq box30328_1_gram249_right_eq box30328_1_gram250_checked box30328_1_gram251_checked

private def box30328_1_gram252_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_1_gram248_right.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_1_gram252_run0 : Option (Grid 12) := box30328_1_gram252_run0Rows.map Grid.ofRows
private theorem box30328_1_gram252_run0_eq : (box30328_1_gram248_right.bind (run row30328Orientation.signs 1 0x7150)) = box30328_1_gram252_run0 := by decide +kernel

private theorem box30328_1_gram252_run : box30328_1_gram248_right.bind (run row30328Orientation.signs 1 0x7150) = box30328_1_gram252_run0 :=
  box30328_1_gram252_run0_eq

def box30328_1_gram252 : Tree 12 := .close 1 0x7150
private theorem box30328_1_gram252_checked : box30328_1_gram252.checkToFrom row30328Orientation.signs (fun _ => false) box30328_1_gram248_right = true :=
  Tree.checkToFrom_close_eq box30328_1_gram252_run (by decide +kernel)

def box30328_1_gram248 : Tree 12 := .split 7 0xa0b5b0a771a5b0a5a152a0522150 0 7 (132902723294452) box30328_1_gram249 box30328_1_gram252
private theorem box30328_1_gram248_checked : box30328_1_gram248.checkToFrom row30328Orientation.signs (fun _ => false) box30328_1_gram240_right = true :=
  Tree.checkToFrom_split_eq box30328_1_gram248_run box30328_1_gram248_left_eq box30328_1_gram248_right_eq box30328_1_gram249_checked box30328_1_gram252_checked

def box30328_1_gram240 : Tree 12 := .split 1 0xba75 0 5 (180405787128448) box30328_1_gram241 box30328_1_gram248
private theorem box30328_1_gram240_checked : box30328_1_gram240.checkToFrom row30328Orientation.signs (fun _ => false) box30328_1_gram238_right = true :=
  Tree.checkToFrom_split_eq box30328_1_gram240_run box30328_1_gram240_left_eq box30328_1_gram240_right_eq box30328_1_gram241_checked box30328_1_gram248_checked

def box30328_1_gram238 : Tree 12 := .split 0 0x0 5 7 (-157934932433951) box30328_1_gram239 box30328_1_gram240
private theorem box30328_1_gram238_checked : box30328_1_gram238.checkToFrom row30328Orientation.signs (fun _ => false) box30328_1_gram237_left = true :=
  Tree.checkToFrom_split_eq box30328_1_gram238_run box30328_1_gram238_left_eq box30328_1_gram238_right_eq box30328_1_gram239_checked box30328_1_gram240_checked

private def box30328_1_gram253_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_1_gram237_right.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_1_gram253_run0 : Option (Grid 12) := box30328_1_gram253_run0Rows.map Grid.ofRows
private theorem box30328_1_gram253_run0_eq : (box30328_1_gram237_right.bind (run row30328Orientation.signs 1 0x7150)) = box30328_1_gram253_run0 := by decide +kernel

private theorem box30328_1_gram253_run : box30328_1_gram237_right.bind (run row30328Orientation.signs 1 0x7150) = box30328_1_gram253_run0 :=
  box30328_1_gram253_run0_eq

def box30328_1_gram253 : Tree 12 := .close 1 0x7150
private theorem box30328_1_gram253_checked : box30328_1_gram253.checkToFrom row30328Orientation.signs (fun _ => false) box30328_1_gram237_right = true :=
  Tree.checkToFrom_close_eq box30328_1_gram253_run (by decide +kernel)

def box30328_1_gram237 : Tree 12 := .split 1 0xa052 0 7 (156654255211450) box30328_1_gram238 box30328_1_gram253
theorem box30328_1_gram237_checked : box30328_1_gram237.checkToFrom row30328Orientation.signs (fun _ => false) box30328_1_gram195_right = true :=
  Tree.checkToFrom_split_eq box30328_1_gram237_run box30328_1_gram237_left_eq box30328_1_gram237_right_eq box30328_1_gram238_checked box30328_1_gram253_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
