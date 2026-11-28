module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box19.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box19.Bounds

/-! # Gram checks for row 30328 on coherence interval 19

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box30328_19_gram445_run : box30328_19_gram387_right.bind (run row30328Orientation.signs 0 0x0) = box30328_19_gram387_right :=
  run_from_zero row30328Orientation.signs 0 box30328_19_gram387_right

private def box30328_19_gram445_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram387_right 0 0 0 7 (161577011761072) false).map Grid.toRows)
private def box30328_19_gram445_left : Option (Grid 12) := box30328_19_gram445_leftRows.map Grid.ofRows
private theorem box30328_19_gram445_left_eq : splitChild? row30328Orientation.signs box30328_19_gram387_right 0 0 0 7 (161577011761072) false = box30328_19_gram445_left := by decide +kernel

private def box30328_19_gram445_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram387_right 0 0 0 7 (161577011761072) true).map Grid.toRows)
private def box30328_19_gram445_right : Option (Grid 12) := box30328_19_gram445_rightRows.map Grid.ofRows
private theorem box30328_19_gram445_right_eq : splitChild? row30328Orientation.signs box30328_19_gram387_right 0 0 0 7 (161577011761072) true = box30328_19_gram445_right := by decide +kernel

private theorem box30328_19_gram446_run : box30328_19_gram445_left.bind (run row30328Orientation.signs 0 0x0) = box30328_19_gram445_left :=
  run_from_zero row30328Orientation.signs 0 box30328_19_gram445_left

private def box30328_19_gram446_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram445_left 0 0 5 7 (-164970399199245) false).map Grid.toRows)
private def box30328_19_gram446_left : Option (Grid 12) := box30328_19_gram446_leftRows.map Grid.ofRows
private theorem box30328_19_gram446_left_eq : splitChild? row30328Orientation.signs box30328_19_gram445_left 0 0 5 7 (-164970399199245) false = box30328_19_gram446_left := by decide +kernel

private def box30328_19_gram446_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram445_left 0 0 5 7 (-164970399199245) true).map Grid.toRows)
private def box30328_19_gram446_right : Option (Grid 12) := box30328_19_gram446_rightRows.map Grid.ofRows
private theorem box30328_19_gram446_right_eq : splitChild? row30328Orientation.signs box30328_19_gram445_left 0 0 5 7 (-164970399199245) true = box30328_19_gram446_right := by decide +kernel

private def box30328_19_gram447_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram446_left.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_19_gram447_run0 : Option (Grid 12) := box30328_19_gram447_run0Rows.map Grid.ofRows
private theorem box30328_19_gram447_run0_eq : (box30328_19_gram446_left.bind (run row30328Orientation.signs 1 0x7150)) = box30328_19_gram447_run0 := by decide +kernel

private theorem box30328_19_gram447_run : box30328_19_gram446_left.bind (run row30328Orientation.signs 1 0x7150) = box30328_19_gram447_run0 :=
  box30328_19_gram447_run0_eq

def box30328_19_gram447 : Tree 12 := .close 1 0x7150
private theorem box30328_19_gram447_checked : box30328_19_gram447.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram446_left = true :=
  Tree.checkToFrom_close_eq box30328_19_gram447_run (by decide +kernel)

private def box30328_19_gram448_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram446_right.bind (run row30328Orientation.signs 1 0xba75))).map Grid.toRows)
private def box30328_19_gram448_run0 : Option (Grid 12) := box30328_19_gram448_run0Rows.map Grid.ofRows
private theorem box30328_19_gram448_run0_eq : (box30328_19_gram446_right.bind (run row30328Orientation.signs 1 0xba75)) = box30328_19_gram448_run0 := by decide +kernel

private theorem box30328_19_gram448_run : box30328_19_gram446_right.bind (run row30328Orientation.signs 1 0xba75) = box30328_19_gram448_run0 :=
  box30328_19_gram448_run0_eq

private def box30328_19_gram448_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram448_run0 0 0 0 5 (184529626984456) false).map Grid.toRows)
private def box30328_19_gram448_left : Option (Grid 12) := box30328_19_gram448_leftRows.map Grid.ofRows
private theorem box30328_19_gram448_left_eq : splitChild? row30328Orientation.signs box30328_19_gram448_run0 0 0 0 5 (184529626984456) false = box30328_19_gram448_left := by decide +kernel

private def box30328_19_gram448_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram448_run0 0 0 0 5 (184529626984456) true).map Grid.toRows)
private def box30328_19_gram448_right : Option (Grid 12) := box30328_19_gram448_rightRows.map Grid.ofRows
private theorem box30328_19_gram448_right_eq : splitChild? row30328Orientation.signs box30328_19_gram448_run0 0 0 0 5 (184529626984456) true = box30328_19_gram448_right := by decide +kernel

private def box30328_19_gram449_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram448_left.bind (run row30328Orientation.signs 1 0x2150))).map Grid.toRows)
private def box30328_19_gram449_run0 : Option (Grid 12) := box30328_19_gram449_run0Rows.map Grid.ofRows
private theorem box30328_19_gram449_run0_eq : (box30328_19_gram448_left.bind (run row30328Orientation.signs 1 0x2150)) = box30328_19_gram449_run0 := by decide +kernel

private theorem box30328_19_gram449_run : box30328_19_gram448_left.bind (run row30328Orientation.signs 1 0x2150) = box30328_19_gram449_run0 :=
  box30328_19_gram449_run0_eq

private def box30328_19_gram449_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram449_run0 0 0 0 7 (138624396537688) false).map Grid.toRows)
private def box30328_19_gram449_left : Option (Grid 12) := box30328_19_gram449_leftRows.map Grid.ofRows
private theorem box30328_19_gram449_left_eq : splitChild? row30328Orientation.signs box30328_19_gram449_run0 0 0 0 7 (138624396537688) false = box30328_19_gram449_left := by decide +kernel

private def box30328_19_gram449_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram449_run0 0 0 0 7 (138624396537688) true).map Grid.toRows)
private def box30328_19_gram449_right : Option (Grid 12) := box30328_19_gram449_rightRows.map Grid.ofRows
private theorem box30328_19_gram449_right_eq : splitChild? row30328Orientation.signs box30328_19_gram449_run0 0 0 0 7 (138624396537688) true = box30328_19_gram449_right := by decide +kernel

private def box30328_19_gram450_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram449_left.bind (run row30328Orientation.signs 7 0xa0b5b0a5a37272a03270b0a7a0b5))).map Grid.toRows)
private def box30328_19_gram450_run0 : Option (Grid 12) := box30328_19_gram450_run0Rows.map Grid.ofRows
private theorem box30328_19_gram450_run0_eq : (box30328_19_gram449_left.bind (run row30328Orientation.signs 7 0xa0b5b0a5a37272a03270b0a7a0b5)) = box30328_19_gram450_run0 := by decide +kernel

private theorem box30328_19_gram450_run : box30328_19_gram449_left.bind (run row30328Orientation.signs 7 0xa0b5b0a5a37272a03270b0a7a0b5) = box30328_19_gram450_run0 :=
  box30328_19_gram450_run0_eq

private def box30328_19_gram450_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram450_run0 0 0 5 7 (-143714477694947) false).map Grid.toRows)
private def box30328_19_gram450_left : Option (Grid 12) := box30328_19_gram450_leftRows.map Grid.ofRows
private theorem box30328_19_gram450_left_eq : splitChild? row30328Orientation.signs box30328_19_gram450_run0 0 0 5 7 (-143714477694947) false = box30328_19_gram450_left := by decide +kernel

private def box30328_19_gram450_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram450_run0 0 0 5 7 (-143714477694947) true).map Grid.toRows)
private def box30328_19_gram450_right : Option (Grid 12) := box30328_19_gram450_rightRows.map Grid.ofRows
private theorem box30328_19_gram450_right_eq : splitChild? row30328Orientation.signs box30328_19_gram450_run0 0 0 5 7 (-143714477694947) true = box30328_19_gram450_right := by decide +kernel

private def box30328_19_gram451_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram450_left.bind (run row30328Orientation.signs 28 0x70636372605232a06570652063b860b880b6807387b086a0b3a0a8b7a0b5b0a5ba75b0758073a8538753a672a37260526570537032707250))).map Grid.toRows)
private def box30328_19_gram451_run0 : Option (Grid 12) := box30328_19_gram451_run0Rows.map Grid.ofRows
private theorem box30328_19_gram451_run0_eq : (box30328_19_gram450_left.bind (run row30328Orientation.signs 28 0x70636372605232a06570652063b860b880b6807387b086a0b3a0a8b7a0b5b0a5ba75b0758073a8538753a672a37260526570537032707250)) = box30328_19_gram451_run0 := by decide +kernel

private theorem box30328_19_gram451_run : box30328_19_gram450_left.bind (run row30328Orientation.signs 28 0x70636372605232a06570652063b860b880b6807387b086a0b3a0a8b7a0b5b0a5ba75b0758073a8538753a672a37260526570537032707250) = box30328_19_gram451_run0 :=
  box30328_19_gram451_run0_eq

def box30328_19_gram451 : Tree 12 := .close 28 0x70636372605232a06570652063b860b880b6807387b086a0b3a0a8b7a0b5b0a5ba75b0758073a8538753a672a37260526570537032707250
private theorem box30328_19_gram451_checked : box30328_19_gram451.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram450_left = true :=
  Tree.checkToFrom_close_eq box30328_19_gram451_run (by decide +kernel)

private def box30328_19_gram452_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram450_right.bind (run row30328Orientation.signs 32 0x8520857682767685728586758073726382538052873287306520531063b853a782b68675876560738253317280526052653232a0825087306520531063b871a5867380736073b3a26572a3726372a1723172805287b072a032a08230713063b853a782b6a2b571a5b0a586738073a3726372a1723172805287b0b2a072a032a08230713063b882b6a2b5a0b571a5b0a586738073b3a2a3726372a1723172b05287b0b2a072a032a0713063b8a2b5a0b571a5b0a586738073b3a2a3726372a1723172b05287b0b2a072a032a0713063b8a2b5a0b571a5b0a586738073b3a2a3726372a1723172b05287b0b2a072a032a0713063b8a2b5a0b571a5b0a58073b3a2a3723172b05287b0a1b086a0b2a072a032a071303120a8b7a2b5a0b571a5b0a58073a672a3726072b052a8b087b0a1b0b2a072a032a0a2b5a0b5b0a58073a372b05287b0b2a072a032a0b3a7b0a7a0b5b0a5ba75))).map Grid.toRows)
private def box30328_19_gram452_run0 : Option (Grid 12) := box30328_19_gram452_run0Rows.map Grid.ofRows
private theorem box30328_19_gram452_run0_eq : (box30328_19_gram450_right.bind (run row30328Orientation.signs 32 0x8520857682767685728586758073726382538052873287306520531063b853a782b68675876560738253317280526052653232a0825087306520531063b871a5867380736073b3a26572a3726372a1723172805287b072a032a08230713063b853a782b6a2b571a5b0a586738073a3726372a1723172805287b0b2a072a032a08230713063b882b6a2b5a0b571a5b0a586738073b3a2a3726372a1723172b05287b0b2a072a032a0713063b8a2b5a0b571a5b0a586738073b3a2a3726372a1723172b05287b0b2a072a032a0713063b8a2b5a0b571a5b0a586738073b3a2a3726372a1723172b05287b0b2a072a032a0713063b8a2b5a0b571a5b0a58073b3a2a3723172b05287b0a1b086a0b2a072a032a071303120a8b7a2b5a0b571a5b0a58073a672a3726072b052a8b087b0a1b0b2a072a032a0a2b5a0b5b0a58073a372b05287b0b2a072a032a0b3a7b0a7a0b5b0a5ba75)) = box30328_19_gram452_run0 := by decide +kernel

private def box30328_19_gram452_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram452_run0.bind (run row30328Orientation.signs 32 0x8520857682767685728586758073726382538052873287306520531063b853a782b68675876560738253317280526052653232a0825087306520531063b871a5867380736073b3a26572a3726372a1723172805287b072a032a08230713063b853a782b6a2b571a5b0a586738073a3726372a1723172805287b0b2a072a032a08230713063b882b6a2b5a0b571a5b0a586738073b3a2a3726372a1723172b05287b0b2a072a032a0713063b8a2b5a0b571a5b0a586738073b3a2a3726372a1723172b05287b0b2a072a032a0713063b8a2b5a0b571a5b0a586738073b3a2a3726372a1723172b05287b0b2a072a032a0713063b8a2b5a0b571a5b0a58073b3a2a3723172b05287b0a1b086a0b2a072a032a07130))).map Grid.toRows)
private def box30328_19_gram452_run32 : Option (Grid 12) := box30328_19_gram452_run32Rows.map Grid.ofRows
private theorem box30328_19_gram452_run32_eq : (box30328_19_gram452_run0.bind (run row30328Orientation.signs 32 0x8520857682767685728586758073726382538052873287306520531063b853a782b68675876560738253317280526052653232a0825087306520531063b871a5867380736073b3a26572a3726372a1723172805287b072a032a08230713063b853a782b6a2b571a5b0a586738073a3726372a1723172805287b0b2a072a032a08230713063b882b6a2b5a0b571a5b0a586738073b3a2a3726372a1723172b05287b0b2a072a032a0713063b8a2b5a0b571a5b0a586738073b3a2a3726372a1723172b05287b0b2a072a032a0713063b8a2b5a0b571a5b0a586738073b3a2a3726372a1723172b05287b0b2a072a032a0713063b8a2b5a0b571a5b0a58073b3a2a3723172b05287b0a1b086a0b2a072a032a07130)) = box30328_19_gram452_run32 := by decide +kernel

private def box30328_19_gram452_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram452_run32.bind (run row30328Orientation.signs 32 0x8520857682767685728586758073726382538052873287306520531063b853a782b68675876560738253317280526052653232a0825087306520531063b871a5867380736073b3a26572a3726372a1723172805287b072a032a08230713063b853a782b6a2b571a5b0a586738073a3726372a1723172805287b0b2a072a032a08230713063b882b6a2b5a0b571a5b0a586738073b3a2a3726372a1723172b05287b0b2a072a032a0713063b8a2b5a0b571a5b0a586738073b3a2a3726372a1723172b05287b0b2a072a032a0713063b8a2b5a0b5))).map Grid.toRows)
private def box30328_19_gram452_run64 : Option (Grid 12) := box30328_19_gram452_run64Rows.map Grid.ofRows
private theorem box30328_19_gram452_run64_eq : (box30328_19_gram452_run32.bind (run row30328Orientation.signs 32 0x8520857682767685728586758073726382538052873287306520531063b853a782b68675876560738253317280526052653232a0825087306520531063b871a5867380736073b3a26572a3726372a1723172805287b072a032a08230713063b853a782b6a2b571a5b0a586738073a3726372a1723172805287b0b2a072a032a08230713063b882b6a2b5a0b571a5b0a586738073b3a2a3726372a1723172b05287b0b2a072a032a0713063b8a2b5a0b571a5b0a586738073b3a2a3726372a1723172b05287b0b2a072a032a0713063b8a2b5a0b5)) = box30328_19_gram452_run64 := by decide +kernel

private def box30328_19_gram452_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram452_run64.bind (run row30328Orientation.signs 32 0x8520857682767685728586758073726382538052873287306520531063b853a782b68675876560738253317280526052653232a0825087306520531063b871a5867380736073b3a26572a3726372a1723172805287b072a032a08230713063b853a782b6a2b571a5b0a586738073a3726372a1723172805287b0b2a072a032a08230713063b882b6a2b5a0b571a5b0a586738073))).map Grid.toRows)
private def box30328_19_gram452_run96 : Option (Grid 12) := box30328_19_gram452_run96Rows.map Grid.ofRows
private theorem box30328_19_gram452_run96_eq : (box30328_19_gram452_run64.bind (run row30328Orientation.signs 32 0x8520857682767685728586758073726382538052873287306520531063b853a782b68675876560738253317280526052653232a0825087306520531063b871a5867380736073b3a26572a3726372a1723172805287b072a032a08230713063b853a782b6a2b571a5b0a586738073a3726372a1723172805287b0b2a072a032a08230713063b882b6a2b5a0b571a5b0a586738073)) = box30328_19_gram452_run96 := by decide +kernel

private def box30328_19_gram452_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram452_run96.bind (run row30328Orientation.signs 32 0x8520857682767685728586758073726382538052873287306520531063b853a782b68675876560738253317280526052653232a0825087306520531063b871a5867380736073b3a26572a3726372a17231728052))).map Grid.toRows)
private def box30328_19_gram452_run128 : Option (Grid 12) := box30328_19_gram452_run128Rows.map Grid.ofRows
private theorem box30328_19_gram452_run128_eq : (box30328_19_gram452_run96.bind (run row30328Orientation.signs 32 0x8520857682767685728586758073726382538052873287306520531063b853a782b68675876560738253317280526052653232a0825087306520531063b871a5867380736073b3a26572a3726372a17231728052)) = box30328_19_gram452_run128 := by decide +kernel

private def box30328_19_gram452_run160Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram452_run128.bind (run row30328Orientation.signs 10 0x8520857682767685728586758073726382538052))).map Grid.toRows)
private def box30328_19_gram452_run160 : Option (Grid 12) := box30328_19_gram452_run160Rows.map Grid.ofRows
private theorem box30328_19_gram452_run160_eq : (box30328_19_gram452_run128.bind (run row30328Orientation.signs 10 0x8520857682767685728586758073726382538052)) = box30328_19_gram452_run160 := by decide +kernel

private theorem box30328_19_gram452_run : box30328_19_gram450_right.bind (run row30328Orientation.signs 170 0x8520857682767685728586758073726382538052873287306520531063b853a782b68675876560738253317280526052653232a0825087306520531063b871a5867380736073b3a26572a3726372a1723172805287b072a032a08230713063b853a782b6a2b571a5b0a586738073a3726372a1723172805287b0b2a072a032a08230713063b882b6a2b5a0b571a5b0a586738073b3a2a3726372a1723172b05287b0b2a072a032a0713063b8a2b5a0b571a5b0a586738073b3a2a3726372a1723172b05287b0b2a072a032a0713063b8a2b5a0b571a5b0a586738073b3a2a3726372a1723172b05287b0b2a072a032a0713063b8a2b5a0b571a5b0a58073b3a2a3723172b05287b0a1b086a0b2a072a032a071303120a8b7a2b5a0b571a5b0a58073a672a3726072b052a8b087b0a1b0b2a072a032a0a2b5a0b5b0a58073a372b05287b0b2a072a032a0b3a7b0a7a0b5b0a5ba75) = box30328_19_gram452_run160 :=
  run_from_eq row30328Orientation.signs 32 138 0x8520857682767685728586758073726382538052873287306520531063b853a782b68675876560738253317280526052653232a0825087306520531063b871a5867380736073b3a26572a3726372a1723172805287b072a032a08230713063b853a782b6a2b571a5b0a586738073a3726372a1723172805287b0b2a072a032a08230713063b882b6a2b5a0b571a5b0a586738073b3a2a3726372a1723172b05287b0b2a072a032a0713063b8a2b5a0b571a5b0a586738073b3a2a3726372a1723172b05287b0b2a072a032a0713063b8a2b5a0b571a5b0a586738073b3a2a3726372a1723172b05287b0b2a072a032a0713063b8a2b5a0b571a5b0a58073b3a2a3723172b05287b0a1b086a0b2a072a032a071303120a8b7a2b5a0b571a5b0a58073a672a3726072b052a8b087b0a1b0b2a072a032a0a2b5a0b5b0a58073a372b05287b0b2a072a032a0b3a7b0a7a0b5b0a5ba75 box30328_19_gram452_run0_eq (run_from_eq row30328Orientation.signs 32 106 0x8520857682767685728586758073726382538052873287306520531063b853a782b68675876560738253317280526052653232a0825087306520531063b871a5867380736073b3a26572a3726372a1723172805287b072a032a08230713063b853a782b6a2b571a5b0a586738073a3726372a1723172805287b0b2a072a032a08230713063b882b6a2b5a0b571a5b0a586738073b3a2a3726372a1723172b05287b0b2a072a032a0713063b8a2b5a0b571a5b0a586738073b3a2a3726372a1723172b05287b0b2a072a032a0713063b8a2b5a0b571a5b0a586738073b3a2a3726372a1723172b05287b0b2a072a032a0713063b8a2b5a0b571a5b0a58073b3a2a3723172b05287b0a1b086a0b2a072a032a07130 box30328_19_gram452_run32_eq (run_from_eq row30328Orientation.signs 32 74 0x8520857682767685728586758073726382538052873287306520531063b853a782b68675876560738253317280526052653232a0825087306520531063b871a5867380736073b3a26572a3726372a1723172805287b072a032a08230713063b853a782b6a2b571a5b0a586738073a3726372a1723172805287b0b2a072a032a08230713063b882b6a2b5a0b571a5b0a586738073b3a2a3726372a1723172b05287b0b2a072a032a0713063b8a2b5a0b571a5b0a586738073b3a2a3726372a1723172b05287b0b2a072a032a0713063b8a2b5a0b5 box30328_19_gram452_run64_eq (run_from_eq row30328Orientation.signs 32 42 0x8520857682767685728586758073726382538052873287306520531063b853a782b68675876560738253317280526052653232a0825087306520531063b871a5867380736073b3a26572a3726372a1723172805287b072a032a08230713063b853a782b6a2b571a5b0a586738073a3726372a1723172805287b0b2a072a032a08230713063b882b6a2b5a0b571a5b0a586738073 box30328_19_gram452_run96_eq (run_from_eq row30328Orientation.signs 32 10 0x8520857682767685728586758073726382538052873287306520531063b853a782b68675876560738253317280526052653232a0825087306520531063b871a5867380736073b3a26572a3726372a17231728052 box30328_19_gram452_run128_eq (box30328_19_gram452_run160_eq)))))

def box30328_19_gram452 : Tree 12 := .close 170 0x8520857682767685728586758073726382538052873287306520531063b853a782b68675876560738253317280526052653232a0825087306520531063b871a5867380736073b3a26572a3726372a1723172805287b072a032a08230713063b853a782b6a2b571a5b0a586738073a3726372a1723172805287b0b2a072a032a08230713063b882b6a2b5a0b571a5b0a586738073b3a2a3726372a1723172b05287b0b2a072a032a0713063b8a2b5a0b571a5b0a586738073b3a2a3726372a1723172b05287b0b2a072a032a0713063b8a2b5a0b571a5b0a586738073b3a2a3726372a1723172b05287b0b2a072a032a0713063b8a2b5a0b571a5b0a58073b3a2a3723172b05287b0a1b086a0b2a072a032a071303120a8b7a2b5a0b571a5b0a58073a672a3726072b052a8b087b0a1b0b2a072a032a0a2b5a0b5b0a58073a372b05287b0b2a072a032a0b3a7b0a7a0b5b0a5ba75
private theorem box30328_19_gram452_checked : box30328_19_gram452.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram450_right = true :=
  Tree.checkToFrom_close_eq box30328_19_gram452_run (by decide +kernel)

def box30328_19_gram450 : Tree 12 := .split 7 0xa0b5b0a5a37272a03270b0a7a0b5 5 7 (-143714477694947) box30328_19_gram451 box30328_19_gram452
private theorem box30328_19_gram450_checked : box30328_19_gram450.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram449_left = true :=
  Tree.checkToFrom_split_eq box30328_19_gram450_run box30328_19_gram450_left_eq box30328_19_gram450_right_eq box30328_19_gram451_checked box30328_19_gram452_checked

private def box30328_19_gram453_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram449_right.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_19_gram453_run0 : Option (Grid 12) := box30328_19_gram453_run0Rows.map Grid.ofRows
private theorem box30328_19_gram453_run0_eq : (box30328_19_gram449_right.bind (run row30328Orientation.signs 1 0x7150)) = box30328_19_gram453_run0 := by decide +kernel

private theorem box30328_19_gram453_run : box30328_19_gram449_right.bind (run row30328Orientation.signs 1 0x7150) = box30328_19_gram453_run0 :=
  box30328_19_gram453_run0_eq

def box30328_19_gram453 : Tree 12 := .close 1 0x7150
private theorem box30328_19_gram453_checked : box30328_19_gram453.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram449_right = true :=
  Tree.checkToFrom_close_eq box30328_19_gram453_run (by decide +kernel)

def box30328_19_gram449 : Tree 12 := .split 1 0x2150 0 7 (138624396537688) box30328_19_gram450 box30328_19_gram453
private theorem box30328_19_gram449_checked : box30328_19_gram449.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram448_left = true :=
  Tree.checkToFrom_split_eq box30328_19_gram449_run box30328_19_gram449_left_eq box30328_19_gram449_right_eq box30328_19_gram450_checked box30328_19_gram453_checked

private def box30328_19_gram454_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram448_right.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_19_gram454_run0 : Option (Grid 12) := box30328_19_gram454_run0Rows.map Grid.ofRows
private theorem box30328_19_gram454_run0_eq : (box30328_19_gram448_right.bind (run row30328Orientation.signs 1 0x7150)) = box30328_19_gram454_run0 := by decide +kernel

private theorem box30328_19_gram454_run : box30328_19_gram448_right.bind (run row30328Orientation.signs 1 0x7150) = box30328_19_gram454_run0 :=
  box30328_19_gram454_run0_eq

def box30328_19_gram454 : Tree 12 := .close 1 0x7150
private theorem box30328_19_gram454_checked : box30328_19_gram454.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram448_right = true :=
  Tree.checkToFrom_close_eq box30328_19_gram454_run (by decide +kernel)

def box30328_19_gram448 : Tree 12 := .split 1 0xba75 0 5 (184529626984456) box30328_19_gram449 box30328_19_gram454
private theorem box30328_19_gram448_checked : box30328_19_gram448.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram446_right = true :=
  Tree.checkToFrom_split_eq box30328_19_gram448_run box30328_19_gram448_left_eq box30328_19_gram448_right_eq box30328_19_gram449_checked box30328_19_gram454_checked

def box30328_19_gram446 : Tree 12 := .split 0 0x0 5 7 (-164970399199245) box30328_19_gram447 box30328_19_gram448
private theorem box30328_19_gram446_checked : box30328_19_gram446.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram445_left = true :=
  Tree.checkToFrom_split_eq box30328_19_gram446_run box30328_19_gram446_left_eq box30328_19_gram446_right_eq box30328_19_gram447_checked box30328_19_gram448_checked

private def box30328_19_gram455_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram445_right.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_19_gram455_run0 : Option (Grid 12) := box30328_19_gram455_run0Rows.map Grid.ofRows
private theorem box30328_19_gram455_run0_eq : (box30328_19_gram445_right.bind (run row30328Orientation.signs 1 0x7150)) = box30328_19_gram455_run0 := by decide +kernel

private theorem box30328_19_gram455_run : box30328_19_gram445_right.bind (run row30328Orientation.signs 1 0x7150) = box30328_19_gram455_run0 :=
  box30328_19_gram455_run0_eq

def box30328_19_gram455 : Tree 12 := .close 1 0x7150
private theorem box30328_19_gram455_checked : box30328_19_gram455.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram445_right = true :=
  Tree.checkToFrom_close_eq box30328_19_gram455_run (by decide +kernel)

def box30328_19_gram445 : Tree 12 := .split 0 0x0 0 7 (161577011761072) box30328_19_gram446 box30328_19_gram455
theorem box30328_19_gram445_checked : box30328_19_gram445.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram387_right = true :=
  Tree.checkToFrom_split_eq box30328_19_gram445_run box30328_19_gram445_left_eq box30328_19_gram445_right_eq box30328_19_gram446_checked box30328_19_gram455_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
