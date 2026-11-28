module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box20.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box20.Bounds

/-! # Gram checks for row 30328 on coherence interval 20

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_20_gram233_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram219_right.bind (run row30328Orientation.signs 1 0x2150))).map Grid.toRows)
private def box30328_20_gram233_run0 : Option (Grid 12) := box30328_20_gram233_run0Rows.map Grid.ofRows
private theorem box30328_20_gram233_run0_eq : (box30328_20_gram219_right.bind (run row30328Orientation.signs 1 0x2150)) = box30328_20_gram233_run0 := by decide +kernel

private theorem box30328_20_gram233_run : box30328_20_gram219_right.bind (run row30328Orientation.signs 1 0x2150) = box30328_20_gram233_run0 :=
  box30328_20_gram233_run0_eq

private def box30328_20_gram233_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram233_run0 0 0 0 7 (93128684350646) false).map Grid.toRows)
private def box30328_20_gram233_left : Option (Grid 12) := box30328_20_gram233_leftRows.map Grid.ofRows
private theorem box30328_20_gram233_left_eq : splitChild? row30328Orientation.signs box30328_20_gram233_run0 0 0 0 7 (93128684350646) false = box30328_20_gram233_left := by decide +kernel

private def box30328_20_gram233_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram233_run0 0 0 0 7 (93128684350646) true).map Grid.toRows)
private def box30328_20_gram233_right : Option (Grid 12) := box30328_20_gram233_rightRows.map Grid.ofRows
private theorem box30328_20_gram233_right_eq : splitChild? row30328Orientation.signs box30328_20_gram233_run0 0 0 0 7 (93128684350646) true = box30328_20_gram233_right := by decide +kernel

private theorem box30328_20_gram234_run : box30328_20_gram233_left.bind (run row30328Orientation.signs 0 0x0) = box30328_20_gram233_left :=
  run_from_zero row30328Orientation.signs 0 box30328_20_gram233_left

private def box30328_20_gram234_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram233_left 0 0 5 7 (-144259190227577) false).map Grid.toRows)
private def box30328_20_gram234_left : Option (Grid 12) := box30328_20_gram234_leftRows.map Grid.ofRows
private theorem box30328_20_gram234_left_eq : splitChild? row30328Orientation.signs box30328_20_gram233_left 0 0 5 7 (-144259190227577) false = box30328_20_gram234_left := by decide +kernel

private def box30328_20_gram234_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram233_left 0 0 5 7 (-144259190227577) true).map Grid.toRows)
private def box30328_20_gram234_right : Option (Grid 12) := box30328_20_gram234_rightRows.map Grid.ofRows
private theorem box30328_20_gram234_right_eq : splitChild? row30328Orientation.signs box30328_20_gram233_left 0 0 5 7 (-144259190227577) true = box30328_20_gram234_right := by decide +kernel

private def box30328_20_gram235_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram234_left.bind (run row30328Orientation.signs 32 0x85635382637253727632653265b072a032a063b860b882b680b6a2b5b2758273807386536572a37263725372a0726072b052a051a1b053a072a032a0ba70b310531063b831b7a2b5b1a58675b275a17587656572a372a072b052b271b071a051a1b071b0b3a072a032a0ba70a370a0b7b0a7a2b572b5b1a571a5b275a175b052b271a051a1b071b072a0a0b7b0a772b571a5b052b271a051a1b072a07120b0a772b571a5a072b052a051a1b0b2a072a072b5a072b052b27172a0a0b7b0a771a5b052a051712072b5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_20_gram235_run0 : Option (Grid 12) := box30328_20_gram235_run0Rows.map Grid.ofRows
private theorem box30328_20_gram235_run0_eq : (box30328_20_gram234_left.bind (run row30328Orientation.signs 32 0x85635382637253727632653265b072a032a063b860b882b680b6a2b5b2758273807386536572a37263725372a0726072b052a051a1b053a072a032a0ba70b310531063b831b7a2b5b1a58675b275a17587656572a372a072b052b271b071a051a1b071b0b3a072a032a0ba70a370a0b7b0a7a2b572b5b1a571a5b275a175b052b271a051a1b071b072a0a0b7b0a772b571a5b052b271a051a1b072a07120b0a772b571a5a072b052a051a1b0b2a072a072b5a072b052b27172a0a0b7b0a771a5b052a051712072b5a1b5b2a5ba75)) = box30328_20_gram235_run0 := by decide +kernel

private def box30328_20_gram235_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram235_run0.bind (run row30328Orientation.signs 32 0x85635382637253727632653265b072a032a063b860b882b680b6a2b5b2758273807386536572a37263725372a0726072b052a051a1b053a072a032a0ba70b310531063b831b7a2b5b1a58675b275a17587656572a372a072b052b271b071a051a1b071b0b3a072a032a0ba70a370a0b7b0a7a2b572b5b1a571a5b275a175b052b271a051a1b071b072a0a0b7b0a7))).map Grid.toRows)
private def box30328_20_gram235_run32 : Option (Grid 12) := box30328_20_gram235_run32Rows.map Grid.ofRows
private theorem box30328_20_gram235_run32_eq : (box30328_20_gram235_run0.bind (run row30328Orientation.signs 32 0x85635382637253727632653265b072a032a063b860b882b680b6a2b5b2758273807386536572a37263725372a0726072b052a051a1b053a072a032a0ba70b310531063b831b7a2b5b1a58675b275a17587656572a372a072b052b271b071a051a1b071b0b3a072a032a0ba70a370a0b7b0a7a2b572b5b1a571a5b275a175b052b271a051a1b071b072a0a0b7b0a7)) = box30328_20_gram235_run32 := by decide +kernel

private def box30328_20_gram235_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram235_run32.bind (run row30328Orientation.signs 32 0x85635382637253727632653265b072a032a063b860b882b680b6a2b5b2758273807386536572a37263725372a0726072b052a051a1b053a072a032a0ba70b310531063b831b7a2b5b1a58675b275))).map Grid.toRows)
private def box30328_20_gram235_run64 : Option (Grid 12) := box30328_20_gram235_run64Rows.map Grid.ofRows
private theorem box30328_20_gram235_run64_eq : (box30328_20_gram235_run32.bind (run row30328Orientation.signs 32 0x85635382637253727632653265b072a032a063b860b882b680b6a2b5b2758273807386536572a37263725372a0726072b052a051a1b053a072a032a0ba70b310531063b831b7a2b5b1a58675b275)) = box30328_20_gram235_run64 := by decide +kernel

private def box30328_20_gram235_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram235_run64.bind (run row30328Orientation.signs 7 0x85635382637253727632653265b0))).map Grid.toRows)
private def box30328_20_gram235_run96 : Option (Grid 12) := box30328_20_gram235_run96Rows.map Grid.ofRows
private theorem box30328_20_gram235_run96_eq : (box30328_20_gram235_run64.bind (run row30328Orientation.signs 7 0x85635382637253727632653265b0)) = box30328_20_gram235_run96 := by decide +kernel

private theorem box30328_20_gram235_run : box30328_20_gram234_left.bind (run row30328Orientation.signs 103 0x85635382637253727632653265b072a032a063b860b882b680b6a2b5b2758273807386536572a37263725372a0726072b052a051a1b053a072a032a0ba70b310531063b831b7a2b5b1a58675b275a17587656572a372a072b052b271b071a051a1b071b0b3a072a032a0ba70a370a0b7b0a7a2b572b5b1a571a5b275a175b052b271a051a1b071b072a0a0b7b0a772b571a5b052b271a051a1b072a07120b0a772b571a5a072b052a051a1b0b2a072a072b5a072b052b27172a0a0b7b0a771a5b052a051712072b5a1b5b2a5ba75) = box30328_20_gram235_run96 :=
  run_from_eq row30328Orientation.signs 32 71 0x85635382637253727632653265b072a032a063b860b882b680b6a2b5b2758273807386536572a37263725372a0726072b052a051a1b053a072a032a0ba70b310531063b831b7a2b5b1a58675b275a17587656572a372a072b052b271b071a051a1b071b0b3a072a032a0ba70a370a0b7b0a7a2b572b5b1a571a5b275a175b052b271a051a1b071b072a0a0b7b0a772b571a5b052b271a051a1b072a07120b0a772b571a5a072b052a051a1b0b2a072a072b5a072b052b27172a0a0b7b0a771a5b052a051712072b5a1b5b2a5ba75 box30328_20_gram235_run0_eq (run_from_eq row30328Orientation.signs 32 39 0x85635382637253727632653265b072a032a063b860b882b680b6a2b5b2758273807386536572a37263725372a0726072b052a051a1b053a072a032a0ba70b310531063b831b7a2b5b1a58675b275a17587656572a372a072b052b271b071a051a1b071b0b3a072a032a0ba70a370a0b7b0a7a2b572b5b1a571a5b275a175b052b271a051a1b071b072a0a0b7b0a7 box30328_20_gram235_run32_eq (run_from_eq row30328Orientation.signs 32 7 0x85635382637253727632653265b072a032a063b860b882b680b6a2b5b2758273807386536572a37263725372a0726072b052a051a1b053a072a032a0ba70b310531063b831b7a2b5b1a58675b275 box30328_20_gram235_run64_eq (box30328_20_gram235_run96_eq)))

def box30328_20_gram235 : Tree 12 := .close 103 0x85635382637253727632653265b072a032a063b860b882b680b6a2b5b2758273807386536572a37263725372a0726072b052a051a1b053a072a032a0ba70b310531063b831b7a2b5b1a58675b275a17587656572a372a072b052b271b071a051a1b071b0b3a072a032a0ba70a370a0b7b0a7a2b572b5b1a571a5b275a175b052b271a051a1b071b072a0a0b7b0a772b571a5b052b271a051a1b072a07120b0a772b571a5a072b052a051a1b0b2a072a072b5a072b052b27172a0a0b7b0a771a5b052a051712072b5a1b5b2a5ba75
private theorem box30328_20_gram235_checked : box30328_20_gram235.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram234_left = true :=
  Tree.checkToFrom_close_eq box30328_20_gram235_run (by decide +kernel)

private def box30328_20_gram236_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram234_right.bind (run row30328Orientation.signs 24 0xb0a7b075b052a051a120b210a0b7b0a7b052a051a120b210a0b7b0a7b052a051a1b7b2a67120a6b772b5b2a571a5ba75))).map Grid.toRows)
private def box30328_20_gram236_run0 : Option (Grid 12) := box30328_20_gram236_run0Rows.map Grid.ofRows
private theorem box30328_20_gram236_run0_eq : (box30328_20_gram234_right.bind (run row30328Orientation.signs 24 0xb0a7b075b052a051a120b210a0b7b0a7b052a051a120b210a0b7b0a7b052a051a1b7b2a67120a6b772b5b2a571a5ba75)) = box30328_20_gram236_run0 := by decide +kernel

private theorem box30328_20_gram236_run : box30328_20_gram234_right.bind (run row30328Orientation.signs 24 0xb0a7b075b052a051a120b210a0b7b0a7b052a051a120b210a0b7b0a7b052a051a1b7b2a67120a6b772b5b2a571a5ba75) = box30328_20_gram236_run0 :=
  box30328_20_gram236_run0_eq

def box30328_20_gram236 : Tree 12 := .close 24 0xb0a7b075b052a051a120b210a0b7b0a7b052a051a120b210a0b7b0a7b052a051a1b7b2a67120a6b772b5b2a571a5ba75
private theorem box30328_20_gram236_checked : box30328_20_gram236.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram234_right = true :=
  Tree.checkToFrom_close_eq box30328_20_gram236_run (by decide +kernel)

def box30328_20_gram234 : Tree 12 := .split 0 0x0 5 7 (-144259190227577) box30328_20_gram235 box30328_20_gram236
private theorem box30328_20_gram234_checked : box30328_20_gram234.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram233_left = true :=
  Tree.checkToFrom_split_eq box30328_20_gram234_run box30328_20_gram234_left_eq box30328_20_gram234_right_eq box30328_20_gram235_checked box30328_20_gram236_checked

private def box30328_20_gram237_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram233_right.bind (run row30328Orientation.signs 2 0xa0737230))).map Grid.toRows)
private def box30328_20_gram237_run0 : Option (Grid 12) := box30328_20_gram237_run0Rows.map Grid.ofRows
private theorem box30328_20_gram237_run0_eq : (box30328_20_gram233_right.bind (run row30328Orientation.signs 2 0xa0737230)) = box30328_20_gram237_run0 := by decide +kernel

private theorem box30328_20_gram237_run : box30328_20_gram233_right.bind (run row30328Orientation.signs 2 0xa0737230) = box30328_20_gram237_run0 :=
  box30328_20_gram237_run0_eq

private def box30328_20_gram237_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram237_run0 0 0 5 7 (-144259190227577) false).map Grid.toRows)
private def box30328_20_gram237_left : Option (Grid 12) := box30328_20_gram237_leftRows.map Grid.ofRows
private theorem box30328_20_gram237_left_eq : splitChild? row30328Orientation.signs box30328_20_gram237_run0 0 0 5 7 (-144259190227577) false = box30328_20_gram237_left := by decide +kernel

private def box30328_20_gram237_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram237_run0 0 0 5 7 (-144259190227577) true).map Grid.toRows)
private def box30328_20_gram237_right : Option (Grid 12) := box30328_20_gram237_rightRows.map Grid.ofRows
private theorem box30328_20_gram237_right_eq : splitChild? row30328Orientation.signs box30328_20_gram237_run0 0 0 5 7 (-144259190227577) true = box30328_20_gram237_right := by decide +kernel

private def box30328_20_gram238_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram237_left.bind (run row30328Orientation.signs 3 0xa1b5b2a5ba75))).map Grid.toRows)
private def box30328_20_gram238_run0 : Option (Grid 12) := box30328_20_gram238_run0Rows.map Grid.ofRows
private theorem box30328_20_gram238_run0_eq : (box30328_20_gram237_left.bind (run row30328Orientation.signs 3 0xa1b5b2a5ba75)) = box30328_20_gram238_run0 := by decide +kernel

private theorem box30328_20_gram238_run : box30328_20_gram237_left.bind (run row30328Orientation.signs 3 0xa1b5b2a5ba75) = box30328_20_gram238_run0 :=
  box30328_20_gram238_run0_eq

private def box30328_20_gram238_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram238_run0 0 0 0 5 (150397822255976) false).map Grid.toRows)
private def box30328_20_gram238_left : Option (Grid 12) := box30328_20_gram238_leftRows.map Grid.ofRows
private theorem box30328_20_gram238_left_eq : splitChild? row30328Orientation.signs box30328_20_gram238_run0 0 0 0 5 (150397822255976) false = box30328_20_gram238_left := by decide +kernel

private def box30328_20_gram238_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram238_run0 0 0 0 5 (150397822255976) true).map Grid.toRows)
private def box30328_20_gram238_right : Option (Grid 12) := box30328_20_gram238_rightRows.map Grid.ofRows
private theorem box30328_20_gram238_right_eq : splitChild? row30328Orientation.signs box30328_20_gram238_run0 0 0 0 5 (150397822255976) true = box30328_20_gram238_right := by decide +kernel

private def box30328_20_gram239_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram238_left.bind (run row30328Orientation.signs 32 0x63b882b6a853a372a07260728052a253825386a082a3a8538230a8b780738753a672a3725310321053b7b3a072a03170a3723172a0726072a05171b072a032a072b5a0b571a5b0a5a372a172b052b271a051a1b071b072a032a072b5a0b5a372b052a051a1b0b2a072a032a0a370712072b5a0b571a5b0a5b052a051a1b0b2a03120a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a0512150))).map Grid.toRows)
private def box30328_20_gram239_run0 : Option (Grid 12) := box30328_20_gram239_run0Rows.map Grid.ofRows
private theorem box30328_20_gram239_run0_eq : (box30328_20_gram238_left.bind (run row30328Orientation.signs 32 0x63b882b6a853a372a07260728052a253825386a082a3a8538230a8b780738753a672a3725310321053b7b3a072a03170a3723172a0726072a05171b072a032a072b5a0b571a5b0a5a372a172b052b271a051a1b071b072a032a072b5a0b5a372b052a051a1b0b2a072a032a0a370712072b5a0b571a5b0a5b052a051a1b0b2a03120a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a0512150)) = box30328_20_gram239_run0 := by decide +kernel

private def box30328_20_gram239_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram239_run0.bind (run row30328Orientation.signs 32 0x63b882b6a853a372a07260728052a253825386a082a3a8538230a8b780738753a672a3725310321053b7b3a072a03170a3723172a0726072a05171b072a032a072b5a0b571a5b0a5a372a172b052b271a051a1b071b072a032a072b5a0b5a372b052a051))).map Grid.toRows)
private def box30328_20_gram239_run32 : Option (Grid 12) := box30328_20_gram239_run32Rows.map Grid.ofRows
private theorem box30328_20_gram239_run32_eq : (box30328_20_gram239_run0.bind (run row30328Orientation.signs 32 0x63b882b6a853a372a07260728052a253825386a082a3a8538230a8b780738753a672a3725310321053b7b3a072a03170a3723172a0726072a05171b072a032a072b5a0b571a5b0a5a372a172b052b271a051a1b071b072a032a072b5a0b5a372b052a051)) = box30328_20_gram239_run32 := by decide +kernel

private def box30328_20_gram239_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram239_run32.bind (run row30328Orientation.signs 18 0x63b882b6a853a372a07260728052a253825386a082a3a8538230a8b780738753a672a372))).map Grid.toRows)
private def box30328_20_gram239_run64 : Option (Grid 12) := box30328_20_gram239_run64Rows.map Grid.ofRows
private theorem box30328_20_gram239_run64_eq : (box30328_20_gram239_run32.bind (run row30328Orientation.signs 18 0x63b882b6a853a372a07260728052a253825386a082a3a8538230a8b780738753a672a372)) = box30328_20_gram239_run64 := by decide +kernel

private theorem box30328_20_gram239_run : box30328_20_gram238_left.bind (run row30328Orientation.signs 82 0x63b882b6a853a372a07260728052a253825386a082a3a8538230a8b780738753a672a3725310321053b7b3a072a03170a3723172a0726072a05171b072a032a072b5a0b571a5b0a5a372a172b052b271a051a1b071b072a032a072b5a0b5a372b052a051a1b0b2a072a032a0a370712072b5a0b571a5b0a5b052a051a1b0b2a03120a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a0512150) = box30328_20_gram239_run64 :=
  run_from_eq row30328Orientation.signs 32 50 0x63b882b6a853a372a07260728052a253825386a082a3a8538230a8b780738753a672a3725310321053b7b3a072a03170a3723172a0726072a05171b072a032a072b5a0b571a5b0a5a372a172b052b271a051a1b071b072a032a072b5a0b5a372b052a051a1b0b2a072a032a0a370712072b5a0b571a5b0a5b052a051a1b0b2a03120a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a0512150 box30328_20_gram239_run0_eq (run_from_eq row30328Orientation.signs 32 18 0x63b882b6a853a372a07260728052a253825386a082a3a8538230a8b780738753a672a3725310321053b7b3a072a03170a3723172a0726072a05171b072a032a072b5a0b571a5b0a5a372a172b052b271a051a1b071b072a032a072b5a0b5a372b052a051 box30328_20_gram239_run32_eq (box30328_20_gram239_run64_eq))

private def box30328_20_gram239_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram239_run64 0 0 0 7 (104582511931712) false).map Grid.toRows)
private def box30328_20_gram239_left : Option (Grid 12) := box30328_20_gram239_leftRows.map Grid.ofRows
private theorem box30328_20_gram239_left_eq : splitChild? row30328Orientation.signs box30328_20_gram239_run64 0 0 0 7 (104582511931712) false = box30328_20_gram239_left := by decide +kernel

private def box30328_20_gram239_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram239_run64 0 0 0 7 (104582511931712) true).map Grid.toRows)
private def box30328_20_gram239_right : Option (Grid 12) := box30328_20_gram239_rightRows.map Grid.ofRows
private theorem box30328_20_gram239_right_eq : splitChild? row30328Orientation.signs box30328_20_gram239_run64 0 0 0 7 (104582511931712) true = box30328_20_gram239_right := by decide +kernel

private def box30328_20_gram240_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram239_left.bind (run row30328Orientation.signs 14 0x87608730863063b860b880b686738073637260728762b07186a072a0))).map Grid.toRows)
private def box30328_20_gram240_run0 : Option (Grid 12) := box30328_20_gram240_run0Rows.map Grid.ofRows
private theorem box30328_20_gram240_run0_eq : (box30328_20_gram239_left.bind (run row30328Orientation.signs 14 0x87608730863063b860b880b686738073637260728762b07186a072a0)) = box30328_20_gram240_run0 := by decide +kernel

private theorem box30328_20_gram240_run : box30328_20_gram239_left.bind (run row30328Orientation.signs 14 0x87608730863063b860b880b686738073637260728762b07186a072a0) = box30328_20_gram240_run0 :=
  box30328_20_gram240_run0_eq

def box30328_20_gram240 : Tree 12 := .close 14 0x87608730863063b860b880b686738073637260728762b07186a072a0
private theorem box30328_20_gram240_checked : box30328_20_gram240.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram239_left = true :=
  Tree.checkToFrom_close_eq box30328_20_gram240_run (by decide +kernel)

private def box30328_20_gram241_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram239_right.bind (run row30328Orientation.signs 18 0x7063605263b8658386536372653265a05310321063b86372a072607265b086a072a03170))).map Grid.toRows)
private def box30328_20_gram241_run0 : Option (Grid 12) := box30328_20_gram241_run0Rows.map Grid.ofRows
private theorem box30328_20_gram241_run0_eq : (box30328_20_gram239_right.bind (run row30328Orientation.signs 18 0x7063605263b8658386536372653265a05310321063b86372a072607265b086a072a03170)) = box30328_20_gram241_run0 := by decide +kernel

private theorem box30328_20_gram241_run : box30328_20_gram239_right.bind (run row30328Orientation.signs 18 0x7063605263b8658386536372653265a05310321063b86372a072607265b086a072a03170) = box30328_20_gram241_run0 :=
  box30328_20_gram241_run0_eq

def box30328_20_gram241 : Tree 12 := .close 18 0x7063605263b8658386536372653265a05310321063b86372a072607265b086a072a03170
private theorem box30328_20_gram241_checked : box30328_20_gram241.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram239_right = true :=
  Tree.checkToFrom_close_eq box30328_20_gram241_run (by decide +kernel)

def box30328_20_gram239 : Tree 12 := .split 82 0x63b882b6a853a372a07260728052a253825386a082a3a8538230a8b780738753a672a3725310321053b7b3a072a03170a3723172a0726072a05171b072a032a072b5a0b571a5b0a5a372a172b052b271a051a1b071b072a032a072b5a0b5a372b052a051a1b0b2a072a032a0a370712072b5a0b571a5b0a5b052a051a1b0b2a03120a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a0512150 0 7 (104582511931712) box30328_20_gram240 box30328_20_gram241
private theorem box30328_20_gram239_checked : box30328_20_gram239.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram238_left = true :=
  Tree.checkToFrom_split_eq box30328_20_gram239_run box30328_20_gram239_left_eq box30328_20_gram239_right_eq box30328_20_gram240_checked box30328_20_gram241_checked

private def box30328_20_gram242_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram238_right.bind (run row30328Orientation.signs 32 0xa37231726072b052a051a1b071b0b2a072a032a0a3723270712072b5a0b571a5b0a56372b052a051a1b0b2a072a072b5a0b5b0a5b052a051a1b0b2a0327072b5a0b5b052a051a1b0b2a072a0a0b5b0a5b0522150))).map Grid.toRows)
private def box30328_20_gram242_run0 : Option (Grid 12) := box30328_20_gram242_run0Rows.map Grid.ofRows
private theorem box30328_20_gram242_run0_eq : (box30328_20_gram238_right.bind (run row30328Orientation.signs 32 0xa37231726072b052a051a1b071b0b2a072a032a0a3723270712072b5a0b571a5b0a56372b052a051a1b0b2a072a072b5a0b5b0a5b052a051a1b0b2a0327072b5a0b5b052a051a1b0b2a072a0a0b5b0a5b0522150)) = box30328_20_gram242_run0 := by decide +kernel

private def box30328_20_gram242_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram242_run0.bind (run row30328Orientation.signs 10 0xa37231726072b052a051a1b071b0b2a072a032a0))).map Grid.toRows)
private def box30328_20_gram242_run32 : Option (Grid 12) := box30328_20_gram242_run32Rows.map Grid.ofRows
private theorem box30328_20_gram242_run32_eq : (box30328_20_gram242_run0.bind (run row30328Orientation.signs 10 0xa37231726072b052a051a1b071b0b2a072a032a0)) = box30328_20_gram242_run32 := by decide +kernel

private theorem box30328_20_gram242_run : box30328_20_gram238_right.bind (run row30328Orientation.signs 42 0xa37231726072b052a051a1b071b0b2a072a032a0a3723270712072b5a0b571a5b0a56372b052a051a1b0b2a072a072b5a0b5b0a5b052a051a1b0b2a0327072b5a0b5b052a051a1b0b2a072a0a0b5b0a5b0522150) = box30328_20_gram242_run32 :=
  run_from_eq row30328Orientation.signs 32 10 0xa37231726072b052a051a1b071b0b2a072a032a0a3723270712072b5a0b571a5b0a56372b052a051a1b0b2a072a072b5a0b5b0a5b052a051a1b0b2a0327072b5a0b5b052a051a1b0b2a072a0a0b5b0a5b0522150 box30328_20_gram242_run0_eq (box30328_20_gram242_run32_eq)

private def box30328_20_gram242_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram242_run32 0 0 0 7 (104582511931712) false).map Grid.toRows)
private def box30328_20_gram242_left : Option (Grid 12) := box30328_20_gram242_leftRows.map Grid.ofRows
private theorem box30328_20_gram242_left_eq : splitChild? row30328Orientation.signs box30328_20_gram242_run32 0 0 0 7 (104582511931712) false = box30328_20_gram242_left := by decide +kernel

private def box30328_20_gram242_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram242_run32 0 0 0 7 (104582511931712) true).map Grid.toRows)
private def box30328_20_gram242_right : Option (Grid 12) := box30328_20_gram242_rightRows.map Grid.ofRows
private theorem box30328_20_gram242_right_eq : splitChild? row30328Orientation.signs box30328_20_gram242_run32 0 0 0 7 (104582511931712) true = box30328_20_gram242_right := by decide +kernel

private def box30328_20_gram243_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram242_left.bind (run row30328Orientation.signs 32 0x80738762805282b686538253657265a072a0867063b853b7a2b5867382738073875363a2a0726072b27172a0b370637053103210a2b5a0726072b052b271b07171b0b3a072a031707120))).map Grid.toRows)
private def box30328_20_gram243_run0 : Option (Grid 12) := box30328_20_gram243_run0Rows.map Grid.ofRows
private theorem box30328_20_gram243_run0_eq : (box30328_20_gram242_left.bind (run row30328Orientation.signs 32 0x80738762805282b686538253657265a072a0867063b853b7a2b5867382738073875363a2a0726072b27172a0b370637053103210a2b5a0726072b052b271b07171b0b3a072a031707120)) = box30328_20_gram243_run0 := by decide +kernel

private def box30328_20_gram243_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram243_run0.bind (run row30328Orientation.signs 5 0x80738762805282b68653))).map Grid.toRows)
private def box30328_20_gram243_run32 : Option (Grid 12) := box30328_20_gram243_run32Rows.map Grid.ofRows
private theorem box30328_20_gram243_run32_eq : (box30328_20_gram243_run0.bind (run row30328Orientation.signs 5 0x80738762805282b68653)) = box30328_20_gram243_run32 := by decide +kernel

private theorem box30328_20_gram243_run : box30328_20_gram242_left.bind (run row30328Orientation.signs 37 0x80738762805282b686538253657265a072a0867063b853b7a2b5867382738073875363a2a0726072b27172a0b370637053103210a2b5a0726072b052b271b07171b0b3a072a031707120) = box30328_20_gram243_run32 :=
  run_from_eq row30328Orientation.signs 32 5 0x80738762805282b686538253657265a072a0867063b853b7a2b5867382738073875363a2a0726072b27172a0b370637053103210a2b5a0726072b052b271b07171b0b3a072a031707120 box30328_20_gram243_run0_eq (box30328_20_gram243_run32_eq)

def box30328_20_gram243 : Tree 12 := .close 37 0x80738762805282b686538253657265a072a0867063b853b7a2b5867382738073875363a2a0726072b27172a0b370637053103210a2b5a0726072b052b271b07171b0b3a072a031707120
private theorem box30328_20_gram243_checked : box30328_20_gram243.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram242_left = true :=
  Tree.checkToFrom_close_eq box30328_20_gram243_run (by decide +kernel)

private def box30328_20_gram244_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram242_right.bind (run row30328Orientation.signs 19 0x7063605263b8658786728730805282b68253b3a08670823080738753a3725310321063703170))).map Grid.toRows)
private def box30328_20_gram244_run0 : Option (Grid 12) := box30328_20_gram244_run0Rows.map Grid.ofRows
private theorem box30328_20_gram244_run0_eq : (box30328_20_gram242_right.bind (run row30328Orientation.signs 19 0x7063605263b8658786728730805282b68253b3a08670823080738753a3725310321063703170)) = box30328_20_gram244_run0 := by decide +kernel

private theorem box30328_20_gram244_run : box30328_20_gram242_right.bind (run row30328Orientation.signs 19 0x7063605263b8658786728730805282b68253b3a08670823080738753a3725310321063703170) = box30328_20_gram244_run0 :=
  box30328_20_gram244_run0_eq

def box30328_20_gram244 : Tree 12 := .close 19 0x7063605263b8658786728730805282b68253b3a08670823080738753a3725310321063703170
private theorem box30328_20_gram244_checked : box30328_20_gram244.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram242_right = true :=
  Tree.checkToFrom_close_eq box30328_20_gram244_run (by decide +kernel)

def box30328_20_gram242 : Tree 12 := .split 42 0xa37231726072b052a051a1b071b0b2a072a032a0a3723270712072b5a0b571a5b0a56372b052a051a1b0b2a072a072b5a0b5b0a5b052a051a1b0b2a0327072b5a0b5b052a051a1b0b2a072a0a0b5b0a5b0522150 0 7 (104582511931712) box30328_20_gram243 box30328_20_gram244
private theorem box30328_20_gram242_checked : box30328_20_gram242.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram238_right = true :=
  Tree.checkToFrom_split_eq box30328_20_gram242_run box30328_20_gram242_left_eq box30328_20_gram242_right_eq box30328_20_gram243_checked box30328_20_gram244_checked

def box30328_20_gram238 : Tree 12 := .split 3 0xa1b5b2a5ba75 0 5 (150397822255976) box30328_20_gram239 box30328_20_gram242
private theorem box30328_20_gram238_checked : box30328_20_gram238.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram237_left = true :=
  Tree.checkToFrom_split_eq box30328_20_gram238_run box30328_20_gram238_left_eq box30328_20_gram238_right_eq box30328_20_gram239_checked box30328_20_gram242_checked

private def box30328_20_gram245_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram237_right.bind (run row30328Orientation.signs 4 0x65a7b3a787b5ba75))).map Grid.toRows)
private def box30328_20_gram245_run0 : Option (Grid 12) := box30328_20_gram245_run0Rows.map Grid.ofRows
private theorem box30328_20_gram245_run0_eq : (box30328_20_gram237_right.bind (run row30328Orientation.signs 4 0x65a7b3a787b5ba75)) = box30328_20_gram245_run0 := by decide +kernel

private theorem box30328_20_gram245_run : box30328_20_gram237_right.bind (run row30328Orientation.signs 4 0x65a7b3a787b5ba75) = box30328_20_gram245_run0 :=
  box30328_20_gram245_run0_eq

private def box30328_20_gram245_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram245_run0 0 0 0 5 (150397822255976) false).map Grid.toRows)
private def box30328_20_gram245_left : Option (Grid 12) := box30328_20_gram245_leftRows.map Grid.ofRows
private theorem box30328_20_gram245_left_eq : splitChild? row30328Orientation.signs box30328_20_gram245_run0 0 0 0 5 (150397822255976) false = box30328_20_gram245_left := by decide +kernel

private def box30328_20_gram245_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram245_run0 0 0 0 5 (150397822255976) true).map Grid.toRows)
private def box30328_20_gram245_right : Option (Grid 12) := box30328_20_gram245_rightRows.map Grid.ofRows
private theorem box30328_20_gram245_right_eq : splitChild? row30328Orientation.signs box30328_20_gram245_run0 0 0 0 5 (150397822255976) true = box30328_20_gram245_right := by decide +kernel

private def box30328_20_gram246_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram245_left.bind (run row30328Orientation.signs 1 0x2150))).map Grid.toRows)
private def box30328_20_gram246_run0 : Option (Grid 12) := box30328_20_gram246_run0Rows.map Grid.ofRows
private theorem box30328_20_gram246_run0_eq : (box30328_20_gram245_left.bind (run row30328Orientation.signs 1 0x2150)) = box30328_20_gram246_run0 := by decide +kernel

private theorem box30328_20_gram246_run : box30328_20_gram245_left.bind (run row30328Orientation.signs 1 0x2150) = box30328_20_gram246_run0 :=
  box30328_20_gram246_run0_eq

private def box30328_20_gram246_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram246_run0 0 0 0 7 (104582511931712) false).map Grid.toRows)
private def box30328_20_gram246_left : Option (Grid 12) := box30328_20_gram246_leftRows.map Grid.ofRows
private theorem box30328_20_gram246_left_eq : splitChild? row30328Orientation.signs box30328_20_gram246_run0 0 0 0 7 (104582511931712) false = box30328_20_gram246_left := by decide +kernel

private def box30328_20_gram246_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram246_run0 0 0 0 7 (104582511931712) true).map Grid.toRows)
private def box30328_20_gram246_right : Option (Grid 12) := box30328_20_gram246_rightRows.map Grid.ofRows
private theorem box30328_20_gram246_right_eq : splitChild? row30328Orientation.signs box30328_20_gram246_run0 0 0 0 7 (104582511931712) true = box30328_20_gram246_right := by decide +kernel

private def box30328_20_gram247_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram246_left.bind (run row30328Orientation.signs 11 0xb0a7a075b052a051b210a1b7b0a771a5a07272a07120))).map Grid.toRows)
private def box30328_20_gram247_run0 : Option (Grid 12) := box30328_20_gram247_run0Rows.map Grid.ofRows
private theorem box30328_20_gram247_run0_eq : (box30328_20_gram246_left.bind (run row30328Orientation.signs 11 0xb0a7a075b052a051b210a1b7b0a771a5a07272a07120)) = box30328_20_gram247_run0 := by decide +kernel

private theorem box30328_20_gram247_run : box30328_20_gram246_left.bind (run row30328Orientation.signs 11 0xb0a7a075b052a051b210a1b7b0a771a5a07272a07120) = box30328_20_gram247_run0 :=
  box30328_20_gram247_run0_eq

def box30328_20_gram247 : Tree 12 := .close 11 0xb0a7a075b052a051b210a1b7b0a771a5a07272a07120
private theorem box30328_20_gram247_checked : box30328_20_gram247.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram246_left = true :=
  Tree.checkToFrom_close_eq box30328_20_gram247_run (by decide +kernel)

private def box30328_20_gram248_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram246_right.bind (run row30328Orientation.signs 32 0x853232a0a3b753b782b6a2b5b2758653825365726372537282a072a032a0b370a37082305310321063b8a8b731b7a0b7b0a7a2b572b5b1a571a58675b275a1756572b052a051a8b071b0b3a0b2a072a0a370a1207120a0b7a2b572b5b0523120b210b0a7a0b5a0738073))).map Grid.toRows)
private def box30328_20_gram248_run0 : Option (Grid 12) := box30328_20_gram248_run0Rows.map Grid.ofRows
private theorem box30328_20_gram248_run0_eq : (box30328_20_gram246_right.bind (run row30328Orientation.signs 32 0x853232a0a3b753b782b6a2b5b2758653825365726372537282a072a032a0b370a37082305310321063b8a8b731b7a0b7b0a7a2b572b5b1a571a58675b275a1756572b052a051a8b071b0b3a0b2a072a0a370a1207120a0b7a2b572b5b0523120b210b0a7a0b5a0738073)) = box30328_20_gram248_run0 := by decide +kernel

private def box30328_20_gram248_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram248_run0.bind (run row30328Orientation.signs 21 0x853232a0a3b753b782b6a2b5b2758653825365726372537282a072a032a0b370a37082305310321063b8))).map Grid.toRows)
private def box30328_20_gram248_run32 : Option (Grid 12) := box30328_20_gram248_run32Rows.map Grid.ofRows
private theorem box30328_20_gram248_run32_eq : (box30328_20_gram248_run0.bind (run row30328Orientation.signs 21 0x853232a0a3b753b782b6a2b5b2758653825365726372537282a072a032a0b370a37082305310321063b8)) = box30328_20_gram248_run32 := by decide +kernel

private theorem box30328_20_gram248_run : box30328_20_gram246_right.bind (run row30328Orientation.signs 53 0x853232a0a3b753b782b6a2b5b2758653825365726372537282a072a032a0b370a37082305310321063b8a8b731b7a0b7b0a7a2b572b5b1a571a58675b275a1756572b052a051a8b071b0b3a0b2a072a0a370a1207120a0b7a2b572b5b0523120b210b0a7a0b5a0738073) = box30328_20_gram248_run32 :=
  run_from_eq row30328Orientation.signs 32 21 0x853232a0a3b753b782b6a2b5b2758653825365726372537282a072a032a0b370a37082305310321063b8a8b731b7a0b7b0a7a2b572b5b1a571a58675b275a1756572b052a051a8b071b0b3a0b2a072a0a370a1207120a0b7a2b572b5b0523120b210b0a7a0b5a0738073 box30328_20_gram248_run0_eq (box30328_20_gram248_run32_eq)

def box30328_20_gram248 : Tree 12 := .close 53 0x853232a0a3b753b782b6a2b5b2758653825365726372537282a072a032a0b370a37082305310321063b8a8b731b7a0b7b0a7a2b572b5b1a571a58675b275a1756572b052a051a8b071b0b3a0b2a072a0a370a1207120a0b7a2b572b5b0523120b210b0a7a0b5a0738073
private theorem box30328_20_gram248_checked : box30328_20_gram248.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram246_right = true :=
  Tree.checkToFrom_close_eq box30328_20_gram248_run (by decide +kernel)

def box30328_20_gram246 : Tree 12 := .split 1 0x2150 0 7 (104582511931712) box30328_20_gram247 box30328_20_gram248
private theorem box30328_20_gram246_checked : box30328_20_gram246.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram245_left = true :=
  Tree.checkToFrom_split_eq box30328_20_gram246_run box30328_20_gram246_left_eq box30328_20_gram246_right_eq box30328_20_gram247_checked box30328_20_gram248_checked

private def box30328_20_gram249_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram245_right.bind (run row30328Orientation.signs 6 0xb052b2a6a67272a0a0b52150))).map Grid.toRows)
private def box30328_20_gram249_run0 : Option (Grid 12) := box30328_20_gram249_run0Rows.map Grid.ofRows
private theorem box30328_20_gram249_run0_eq : (box30328_20_gram245_right.bind (run row30328Orientation.signs 6 0xb052b2a6a67272a0a0b52150)) = box30328_20_gram249_run0 := by decide +kernel

private theorem box30328_20_gram249_run : box30328_20_gram245_right.bind (run row30328Orientation.signs 6 0xb052b2a6a67272a0a0b52150) = box30328_20_gram249_run0 :=
  box30328_20_gram249_run0_eq

private def box30328_20_gram249_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram249_run0 0 0 0 7 (104582511931712) false).map Grid.toRows)
private def box30328_20_gram249_left : Option (Grid 12) := box30328_20_gram249_leftRows.map Grid.ofRows
private theorem box30328_20_gram249_left_eq : splitChild? row30328Orientation.signs box30328_20_gram249_run0 0 0 0 7 (104582511931712) false = box30328_20_gram249_left := by decide +kernel

private def box30328_20_gram249_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram249_run0 0 0 0 7 (104582511931712) true).map Grid.toRows)
private def box30328_20_gram249_right : Option (Grid 12) := box30328_20_gram249_rightRows.map Grid.ofRows
private theorem box30328_20_gram249_right_eq : splitChild? row30328Orientation.signs box30328_20_gram249_run0 0 0 0 7 (104582511931712) true = box30328_20_gram249_right := by decide +kernel

private def box30328_20_gram250_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram249_left.bind (run row30328Orientation.signs 32 0x7065768365837083607386535382857265726372537260728052873282a072a032a0a370531063b8a8b7a0b782b6a2b572b58675b2758765807365723172b052a05187b0b3a072a032a0a370b210a0b7b0a772b571a5a175b052b271a05172a0a1207120a0b772b571a5b052b210a1b7b0a77120))).map Grid.toRows)
private def box30328_20_gram250_run0 : Option (Grid 12) := box30328_20_gram250_run0Rows.map Grid.ofRows
private theorem box30328_20_gram250_run0_eq : (box30328_20_gram249_left.bind (run row30328Orientation.signs 32 0x7065768365837083607386535382857265726372537260728052873282a072a032a0a370531063b8a8b7a0b782b6a2b572b58675b2758765807365723172b052a05187b0b3a072a032a0a370b210a0b7b0a772b571a5a175b052b271a05172a0a1207120a0b772b571a5b052b210a1b7b0a77120)) = box30328_20_gram250_run0 := by decide +kernel

private def box30328_20_gram250_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram250_run0.bind (run row30328Orientation.signs 26 0x7065768365837083607386535382857265726372537260728052873282a072a032a0a370531063b8a8b7a0b782b6a2b572b58675))).map Grid.toRows)
private def box30328_20_gram250_run32 : Option (Grid 12) := box30328_20_gram250_run32Rows.map Grid.ofRows
private theorem box30328_20_gram250_run32_eq : (box30328_20_gram250_run0.bind (run row30328Orientation.signs 26 0x7065768365837083607386535382857265726372537260728052873282a072a032a0a370531063b8a8b7a0b782b6a2b572b58675)) = box30328_20_gram250_run32 := by decide +kernel

private theorem box30328_20_gram250_run : box30328_20_gram249_left.bind (run row30328Orientation.signs 58 0x7065768365837083607386535382857265726372537260728052873282a072a032a0a370531063b8a8b7a0b782b6a2b572b58675b2758765807365723172b052a05187b0b3a072a032a0a370b210a0b7b0a772b571a5a175b052b271a05172a0a1207120a0b772b571a5b052b210a1b7b0a77120) = box30328_20_gram250_run32 :=
  run_from_eq row30328Orientation.signs 32 26 0x7065768365837083607386535382857265726372537260728052873282a072a032a0a370531063b8a8b7a0b782b6a2b572b58675b2758765807365723172b052a05187b0b3a072a032a0a370b210a0b7b0a772b571a5a175b052b271a05172a0a1207120a0b772b571a5b052b210a1b7b0a77120 box30328_20_gram250_run0_eq (box30328_20_gram250_run32_eq)

def box30328_20_gram250 : Tree 12 := .close 58 0x7065768365837083607386535382857265726372537260728052873282a072a032a0a370531063b8a8b7a0b782b6a2b572b58675b2758765807365723172b052a05187b0b3a072a032a0a370b210a0b7b0a772b571a5a175b052b271a05172a0a1207120a0b772b571a5b052b210a1b7b0a77120
private theorem box30328_20_gram250_checked : box30328_20_gram250.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram249_left = true :=
  Tree.checkToFrom_close_eq box30328_20_gram250_run (by decide +kernel)

private def box30328_20_gram251_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram249_right.bind (run row30328Orientation.signs 32 0x852082b680b6b0738073607386538253b0526532b37063708230b3105310321063b88675b275876580736572607272a03170b310a0b7b0a7a2b572b5b1a571a5b275a175876565723172b052b271a051a1b071b072a0a0b7b0a7a2b572b5b1a571a5a172b052b271a05171b072b571a5a172b052b27171b072a032707120a0b772b571a5b052a1b0b2a0a0b7b052b2a772a0b0a7a0b5b0a5a073637232707230))).map Grid.toRows)
private def box30328_20_gram251_run0 : Option (Grid 12) := box30328_20_gram251_run0Rows.map Grid.ofRows
private theorem box30328_20_gram251_run0_eq : (box30328_20_gram249_right.bind (run row30328Orientation.signs 32 0x852082b680b6b0738073607386538253b0526532b37063708230b3105310321063b88675b275876580736572607272a03170b310a0b7b0a7a2b572b5b1a571a5b275a175876565723172b052b271a051a1b071b072a0a0b7b0a7a2b572b5b1a571a5a172b052b271a05171b072b571a5a172b052b27171b072a032707120a0b772b571a5b052a1b0b2a0a0b7b052b2a772a0b0a7a0b5b0a5a073637232707230)) = box30328_20_gram251_run0 := by decide +kernel

private def box30328_20_gram251_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram251_run0.bind (run row30328Orientation.signs 32 0x852082b680b6b0738073607386538253b0526532b37063708230b3105310321063b88675b275876580736572607272a03170b310a0b7b0a7a2b572b5b1a571a5b275a175876565723172b052b271a051a1b071b072a0a0b7b0a7a2b572b5b1a5))).map Grid.toRows)
private def box30328_20_gram251_run32 : Option (Grid 12) := box30328_20_gram251_run32Rows.map Grid.ofRows
private theorem box30328_20_gram251_run32_eq : (box30328_20_gram251_run0.bind (run row30328Orientation.signs 32 0x852082b680b6b0738073607386538253b0526532b37063708230b3105310321063b88675b275876580736572607272a03170b310a0b7b0a7a2b572b5b1a571a5b275a175876565723172b052b271a051a1b071b072a0a0b7b0a7a2b572b5b1a5)) = box30328_20_gram251_run32 := by decide +kernel

private def box30328_20_gram251_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram251_run32.bind (run row30328Orientation.signs 16 0x852082b680b6b0738073607386538253b0526532b37063708230b31053103210))).map Grid.toRows)
private def box30328_20_gram251_run64 : Option (Grid 12) := box30328_20_gram251_run64Rows.map Grid.ofRows
private theorem box30328_20_gram251_run64_eq : (box30328_20_gram251_run32.bind (run row30328Orientation.signs 16 0x852082b680b6b0738073607386538253b0526532b37063708230b31053103210)) = box30328_20_gram251_run64 := by decide +kernel

private theorem box30328_20_gram251_run : box30328_20_gram249_right.bind (run row30328Orientation.signs 80 0x852082b680b6b0738073607386538253b0526532b37063708230b3105310321063b88675b275876580736572607272a03170b310a0b7b0a7a2b572b5b1a571a5b275a175876565723172b052b271a051a1b071b072a0a0b7b0a7a2b572b5b1a571a5a172b052b271a05171b072b571a5a172b052b27171b072a032707120a0b772b571a5b052a1b0b2a0a0b7b052b2a772a0b0a7a0b5b0a5a073637232707230) = box30328_20_gram251_run64 :=
  run_from_eq row30328Orientation.signs 32 48 0x852082b680b6b0738073607386538253b0526532b37063708230b3105310321063b88675b275876580736572607272a03170b310a0b7b0a7a2b572b5b1a571a5b275a175876565723172b052b271a051a1b071b072a0a0b7b0a7a2b572b5b1a571a5a172b052b271a05171b072b571a5a172b052b27171b072a032707120a0b772b571a5b052a1b0b2a0a0b7b052b2a772a0b0a7a0b5b0a5a073637232707230 box30328_20_gram251_run0_eq (run_from_eq row30328Orientation.signs 32 16 0x852082b680b6b0738073607386538253b0526532b37063708230b3105310321063b88675b275876580736572607272a03170b310a0b7b0a7a2b572b5b1a571a5b275a175876565723172b052b271a051a1b071b072a0a0b7b0a7a2b572b5b1a5 box30328_20_gram251_run32_eq (box30328_20_gram251_run64_eq))

def box30328_20_gram251 : Tree 12 := .close 80 0x852082b680b6b0738073607386538253b0526532b37063708230b3105310321063b88675b275876580736572607272a03170b310a0b7b0a7a2b572b5b1a571a5b275a175876565723172b052b271a051a1b071b072a0a0b7b0a7a2b572b5b1a571a5a172b052b271a05171b072b571a5a172b052b27171b072a032707120a0b772b571a5b052a1b0b2a0a0b7b052b2a772a0b0a7a0b5b0a5a073637232707230
private theorem box30328_20_gram251_checked : box30328_20_gram251.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram249_right = true :=
  Tree.checkToFrom_close_eq box30328_20_gram251_run (by decide +kernel)

def box30328_20_gram249 : Tree 12 := .split 6 0xb052b2a6a67272a0a0b52150 0 7 (104582511931712) box30328_20_gram250 box30328_20_gram251
private theorem box30328_20_gram249_checked : box30328_20_gram249.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram245_right = true :=
  Tree.checkToFrom_split_eq box30328_20_gram249_run box30328_20_gram249_left_eq box30328_20_gram249_right_eq box30328_20_gram250_checked box30328_20_gram251_checked

def box30328_20_gram245 : Tree 12 := .split 4 0x65a7b3a787b5ba75 0 5 (150397822255976) box30328_20_gram246 box30328_20_gram249
private theorem box30328_20_gram245_checked : box30328_20_gram245.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram237_right = true :=
  Tree.checkToFrom_split_eq box30328_20_gram245_run box30328_20_gram245_left_eq box30328_20_gram245_right_eq box30328_20_gram246_checked box30328_20_gram249_checked

def box30328_20_gram237 : Tree 12 := .split 2 0xa0737230 5 7 (-144259190227577) box30328_20_gram238 box30328_20_gram245
private theorem box30328_20_gram237_checked : box30328_20_gram237.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram233_right = true :=
  Tree.checkToFrom_split_eq box30328_20_gram237_run box30328_20_gram237_left_eq box30328_20_gram237_right_eq box30328_20_gram238_checked box30328_20_gram245_checked

def box30328_20_gram233 : Tree 12 := .split 1 0x2150 0 7 (93128684350646) box30328_20_gram234 box30328_20_gram237
theorem box30328_20_gram233_checked : box30328_20_gram233.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram219_right = true :=
  Tree.checkToFrom_split_eq box30328_20_gram233_run box30328_20_gram233_left_eq box30328_20_gram233_right_eq box30328_20_gram234_checked box30328_20_gram237_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
