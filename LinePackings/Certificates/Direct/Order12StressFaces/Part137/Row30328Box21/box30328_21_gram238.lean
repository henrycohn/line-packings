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
private theorem box30328_21_gram238_run : box30328_21_gram237_left.bind (run row30328Orientation.signs 0 0x0) = box30328_21_gram237_left :=
  run_from_zero row30328Orientation.signs 0 box30328_21_gram237_left

private def box30328_21_gram238_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram237_left 0 0 0 5 (139263774643868) false).map Grid.toRows)
private def box30328_21_gram238_left : Option (Grid 12) := box30328_21_gram238_leftRows.map Grid.ofRows
private theorem box30328_21_gram238_left_eq : splitChild? row30328Orientation.signs box30328_21_gram237_left 0 0 0 5 (139263774643868) false = box30328_21_gram238_left := by decide +kernel

private def box30328_21_gram238_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram237_left 0 0 0 5 (139263774643868) true).map Grid.toRows)
private def box30328_21_gram238_right : Option (Grid 12) := box30328_21_gram238_rightRows.map Grid.ofRows
private theorem box30328_21_gram238_right_eq : splitChild? row30328Orientation.signs box30328_21_gram237_left 0 0 0 5 (139263774643868) true = box30328_21_gram238_right := by decide +kernel

private def box30328_21_gram239_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram238_left.bind (run row30328Orientation.signs 1 0x2150))).map Grid.toRows)
private def box30328_21_gram239_run0 : Option (Grid 12) := box30328_21_gram239_run0Rows.map Grid.ofRows
private theorem box30328_21_gram239_run0_eq : (box30328_21_gram238_left.bind (run row30328Orientation.signs 1 0x2150)) = box30328_21_gram239_run0 := by decide +kernel

private theorem box30328_21_gram239_run : box30328_21_gram238_left.bind (run row30328Orientation.signs 1 0x2150) = box30328_21_gram239_run0 :=
  box30328_21_gram239_run0_eq

private def box30328_21_gram239_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram239_run0 0 0 5 7 (-144809477712410) false).map Grid.toRows)
private def box30328_21_gram239_left : Option (Grid 12) := box30328_21_gram239_leftRows.map Grid.ofRows
private theorem box30328_21_gram239_left_eq : splitChild? row30328Orientation.signs box30328_21_gram239_run0 0 0 5 7 (-144809477712410) false = box30328_21_gram239_left := by decide +kernel

private def box30328_21_gram239_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram239_run0 0 0 5 7 (-144809477712410) true).map Grid.toRows)
private def box30328_21_gram239_right : Option (Grid 12) := box30328_21_gram239_rightRows.map Grid.ofRows
private theorem box30328_21_gram239_right_eq : splitChild? row30328Orientation.signs box30328_21_gram239_run0 0 0 5 7 (-144809477712410) true = box30328_21_gram239_right := by decide +kernel

private def box30328_21_gram240_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram239_left.bind (run row30328Orientation.signs 13 0xb0a7b075b052a051a120b210a0b7b0a7b052a051a1b5b2a5ba75))).map Grid.toRows)
private def box30328_21_gram240_run0 : Option (Grid 12) := box30328_21_gram240_run0Rows.map Grid.ofRows
private theorem box30328_21_gram240_run0_eq : (box30328_21_gram239_left.bind (run row30328Orientation.signs 13 0xb0a7b075b052a051a120b210a0b7b0a7b052a051a1b5b2a5ba75)) = box30328_21_gram240_run0 := by decide +kernel

private theorem box30328_21_gram240_run : box30328_21_gram239_left.bind (run row30328Orientation.signs 13 0xb0a7b075b052a051a120b210a0b7b0a7b052a051a1b5b2a5ba75) = box30328_21_gram240_run0 :=
  box30328_21_gram240_run0_eq

def box30328_21_gram240 : Tree 12 := .close 13 0xb0a7b075b052a051a120b210a0b7b0a7b052a051a1b5b2a5ba75
private theorem box30328_21_gram240_checked : box30328_21_gram240.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram239_left = true :=
  Tree.checkToFrom_close_eq box30328_21_gram240_run (by decide +kernel)

private def box30328_21_gram241_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram239_right.bind (run row30328Orientation.signs 9 0x70a5a075a051a120a0b7a0b5b052b2a5ba75))).map Grid.toRows)
private def box30328_21_gram241_run0 : Option (Grid 12) := box30328_21_gram241_run0Rows.map Grid.ofRows
private theorem box30328_21_gram241_run0_eq : (box30328_21_gram239_right.bind (run row30328Orientation.signs 9 0x70a5a075a051a120a0b7a0b5b052b2a5ba75)) = box30328_21_gram241_run0 := by decide +kernel

private theorem box30328_21_gram241_run : box30328_21_gram239_right.bind (run row30328Orientation.signs 9 0x70a5a075a051a120a0b7a0b5b052b2a5ba75) = box30328_21_gram241_run0 :=
  box30328_21_gram241_run0_eq

def box30328_21_gram241 : Tree 12 := .close 9 0x70a5a075a051a120a0b7a0b5b052b2a5ba75
private theorem box30328_21_gram241_checked : box30328_21_gram241.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram239_right = true :=
  Tree.checkToFrom_close_eq box30328_21_gram241_run (by decide +kernel)

def box30328_21_gram239 : Tree 12 := .split 1 0x2150 5 7 (-144809477712410) box30328_21_gram240 box30328_21_gram241
private theorem box30328_21_gram239_checked : box30328_21_gram239.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram238_left = true :=
  Tree.checkToFrom_split_eq box30328_21_gram239_run box30328_21_gram239_left_eq box30328_21_gram239_right_eq box30328_21_gram240_checked box30328_21_gram241_checked

private def box30328_21_gram242_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram238_right.bind (run row30328Orientation.signs 1 0x2150))).map Grid.toRows)
private def box30328_21_gram242_run0 : Option (Grid 12) := box30328_21_gram242_run0Rows.map Grid.ofRows
private theorem box30328_21_gram242_run0_eq : (box30328_21_gram238_right.bind (run row30328Orientation.signs 1 0x2150)) = box30328_21_gram242_run0 := by decide +kernel

private theorem box30328_21_gram242_run : box30328_21_gram238_right.bind (run row30328Orientation.signs 1 0x2150) = box30328_21_gram242_run0 :=
  box30328_21_gram242_run0_eq

private def box30328_21_gram242_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram242_run0 0 0 5 7 (-144809477712410) false).map Grid.toRows)
private def box30328_21_gram242_left : Option (Grid 12) := box30328_21_gram242_leftRows.map Grid.ofRows
private theorem box30328_21_gram242_left_eq : splitChild? row30328Orientation.signs box30328_21_gram242_run0 0 0 5 7 (-144809477712410) false = box30328_21_gram242_left := by decide +kernel

private def box30328_21_gram242_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram242_run0 0 0 5 7 (-144809477712410) true).map Grid.toRows)
private def box30328_21_gram242_right : Option (Grid 12) := box30328_21_gram242_rightRows.map Grid.ofRows
private theorem box30328_21_gram242_right_eq : splitChild? row30328Orientation.signs box30328_21_gram242_run0 0 0 5 7 (-144809477712410) true = box30328_21_gram242_right := by decide +kernel

private def box30328_21_gram243_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram242_left.bind (run row30328Orientation.signs 32 0x6583856353826372537276328532653272a032a063b882b6a2b5b275827386536572a37263725372a072a05153a072a032a0b310531063b831b7a2b5b1a58675b275a17587656572a372a072b071a051a1b071b0b3a072a032a0ba70a2b572b5b1a571a5b275a175a372a072b052b271b071a051a1b071b072a072b571a5a172a072b052b271b071a051a1b071b072a032707120b0a772b571a5a072b052b271a051a1b072a07120b0a772b571a5a072b052a051a1b0b2a072a0b0a7a072a051a1b072a0a07272a0a0b7b0a7b052a05172b5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_21_gram243_run0 : Option (Grid 12) := box30328_21_gram243_run0Rows.map Grid.ofRows
private theorem box30328_21_gram243_run0_eq : (box30328_21_gram242_left.bind (run row30328Orientation.signs 32 0x6583856353826372537276328532653272a032a063b882b6a2b5b275827386536572a37263725372a072a05153a072a032a0b310531063b831b7a2b5b1a58675b275a17587656572a372a072b071a051a1b071b0b3a072a032a0ba70a2b572b5b1a571a5b275a175a372a072b052b271b071a051a1b071b072a072b571a5a172a072b052b271b071a051a1b071b072a032707120b0a772b571a5a072b052b271a051a1b072a07120b0a772b571a5a072b052a051a1b0b2a072a0b0a7a072a051a1b072a0a07272a0a0b7b0a7b052a05172b5a1b5b2a5ba75)) = box30328_21_gram243_run0 := by decide +kernel

private def box30328_21_gram243_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram243_run0.bind (run row30328Orientation.signs 32 0x6583856353826372537276328532653272a032a063b882b6a2b5b275827386536572a37263725372a072a05153a072a032a0b310531063b831b7a2b5b1a58675b275a17587656572a372a072b071a051a1b071b0b3a072a032a0ba70a2b572b5b1a571a5b275a175a372a072b052b271b071a051a1b071b072a072b571a5a172a072b052b271b071a051a1b071b072a032707120b0a772b5))).map Grid.toRows)
private def box30328_21_gram243_run32 : Option (Grid 12) := box30328_21_gram243_run32Rows.map Grid.ofRows
private theorem box30328_21_gram243_run32_eq : (box30328_21_gram243_run0.bind (run row30328Orientation.signs 32 0x6583856353826372537276328532653272a032a063b882b6a2b5b275827386536572a37263725372a072a05153a072a032a0b310531063b831b7a2b5b1a58675b275a17587656572a372a072b071a051a1b071b0b3a072a032a0ba70a2b572b5b1a571a5b275a175a372a072b052b271b071a051a1b071b072a072b571a5a172a072b052b271b071a051a1b071b072a032707120b0a772b5)) = box30328_21_gram243_run32 := by decide +kernel

private def box30328_21_gram243_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram243_run32.bind (run row30328Orientation.signs 32 0x6583856353826372537276328532653272a032a063b882b6a2b5b275827386536572a37263725372a072a05153a072a032a0b310531063b831b7a2b5b1a58675b275a17587656572a372a072b071a051a1b071b0b3a072a0))).map Grid.toRows)
private def box30328_21_gram243_run64 : Option (Grid 12) := box30328_21_gram243_run64Rows.map Grid.ofRows
private theorem box30328_21_gram243_run64_eq : (box30328_21_gram243_run32.bind (run row30328Orientation.signs 32 0x6583856353826372537276328532653272a032a063b882b6a2b5b275827386536572a37263725372a072a05153a072a032a0b310531063b831b7a2b5b1a58675b275a17587656572a372a072b071a051a1b071b0b3a072a0)) = box30328_21_gram243_run64 := by decide +kernel

private def box30328_21_gram243_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram243_run64.bind (run row30328Orientation.signs 12 0x6583856353826372537276328532653272a032a063b882b6))).map Grid.toRows)
private def box30328_21_gram243_run96 : Option (Grid 12) := box30328_21_gram243_run96Rows.map Grid.ofRows
private theorem box30328_21_gram243_run96_eq : (box30328_21_gram243_run64.bind (run row30328Orientation.signs 12 0x6583856353826372537276328532653272a032a063b882b6)) = box30328_21_gram243_run96 := by decide +kernel

private theorem box30328_21_gram243_run : box30328_21_gram242_left.bind (run row30328Orientation.signs 108 0x6583856353826372537276328532653272a032a063b882b6a2b5b275827386536572a37263725372a072a05153a072a032a0b310531063b831b7a2b5b1a58675b275a17587656572a372a072b071a051a1b071b0b3a072a032a0ba70a2b572b5b1a571a5b275a175a372a072b052b271b071a051a1b071b072a072b571a5a172a072b052b271b071a051a1b071b072a032707120b0a772b571a5a072b052b271a051a1b072a07120b0a772b571a5a072b052a051a1b0b2a072a0b0a7a072a051a1b072a0a07272a0a0b7b0a7b052a05172b5a1b5b2a5ba75) = box30328_21_gram243_run96 :=
  run_from_eq row30328Orientation.signs 32 76 0x6583856353826372537276328532653272a032a063b882b6a2b5b275827386536572a37263725372a072a05153a072a032a0b310531063b831b7a2b5b1a58675b275a17587656572a372a072b071a051a1b071b0b3a072a032a0ba70a2b572b5b1a571a5b275a175a372a072b052b271b071a051a1b071b072a072b571a5a172a072b052b271b071a051a1b071b072a032707120b0a772b571a5a072b052b271a051a1b072a07120b0a772b571a5a072b052a051a1b0b2a072a0b0a7a072a051a1b072a0a07272a0a0b7b0a7b052a05172b5a1b5b2a5ba75 box30328_21_gram243_run0_eq (run_from_eq row30328Orientation.signs 32 44 0x6583856353826372537276328532653272a032a063b882b6a2b5b275827386536572a37263725372a072a05153a072a032a0b310531063b831b7a2b5b1a58675b275a17587656572a372a072b071a051a1b071b0b3a072a032a0ba70a2b572b5b1a571a5b275a175a372a072b052b271b071a051a1b071b072a072b571a5a172a072b052b271b071a051a1b071b072a032707120b0a772b5 box30328_21_gram243_run32_eq (run_from_eq row30328Orientation.signs 32 12 0x6583856353826372537276328532653272a032a063b882b6a2b5b275827386536572a37263725372a072a05153a072a032a0b310531063b831b7a2b5b1a58675b275a17587656572a372a072b071a051a1b071b0b3a072a0 box30328_21_gram243_run64_eq (box30328_21_gram243_run96_eq)))

def box30328_21_gram243 : Tree 12 := .close 108 0x6583856353826372537276328532653272a032a063b882b6a2b5b275827386536572a37263725372a072a05153a072a032a0b310531063b831b7a2b5b1a58675b275a17587656572a372a072b071a051a1b071b0b3a072a032a0ba70a2b572b5b1a571a5b275a175a372a072b052b271b071a051a1b071b072a072b571a5a172a072b052b271b071a051a1b071b072a032707120b0a772b571a5a072b052b271a051a1b072a07120b0a772b571a5a072b052a051a1b0b2a072a0b0a7a072a051a1b072a0a07272a0a0b7b0a7b052a05172b5a1b5b2a5ba75
private theorem box30328_21_gram243_checked : box30328_21_gram243.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram242_left = true :=
  Tree.checkToFrom_close_eq box30328_21_gram243_run (by decide +kernel)

private def box30328_21_gram244_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram242_right.bind (run row30328Orientation.signs 19 0x7150712050b772b570b571a5b075b052b210b0a7a051a120a0b7b052a051b2a6a6b7a1b5ba75))).map Grid.toRows)
private def box30328_21_gram244_run0 : Option (Grid 12) := box30328_21_gram244_run0Rows.map Grid.ofRows
private theorem box30328_21_gram244_run0_eq : (box30328_21_gram242_right.bind (run row30328Orientation.signs 19 0x7150712050b772b570b571a5b075b052b210b0a7a051a120a0b7b052a051b2a6a6b7a1b5ba75)) = box30328_21_gram244_run0 := by decide +kernel

private theorem box30328_21_gram244_run : box30328_21_gram242_right.bind (run row30328Orientation.signs 19 0x7150712050b772b570b571a5b075b052b210b0a7a051a120a0b7b052a051b2a6a6b7a1b5ba75) = box30328_21_gram244_run0 :=
  box30328_21_gram244_run0_eq

def box30328_21_gram244 : Tree 12 := .close 19 0x7150712050b772b570b571a5b075b052b210b0a7a051a120a0b7b052a051b2a6a6b7a1b5ba75
private theorem box30328_21_gram244_checked : box30328_21_gram244.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram242_right = true :=
  Tree.checkToFrom_close_eq box30328_21_gram244_run (by decide +kernel)

def box30328_21_gram242 : Tree 12 := .split 1 0x2150 5 7 (-144809477712410) box30328_21_gram243 box30328_21_gram244
private theorem box30328_21_gram242_checked : box30328_21_gram242.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram238_right = true :=
  Tree.checkToFrom_split_eq box30328_21_gram242_run box30328_21_gram242_left_eq box30328_21_gram242_right_eq box30328_21_gram243_checked box30328_21_gram244_checked

def box30328_21_gram238 : Tree 12 := .split 0 0x0 0 5 (139263774643868) box30328_21_gram239 box30328_21_gram242
theorem box30328_21_gram238_checked : box30328_21_gram238.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram237_left = true :=
  Tree.checkToFrom_split_eq box30328_21_gram238_run box30328_21_gram238_left_eq box30328_21_gram238_right_eq box30328_21_gram239_checked box30328_21_gram242_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
