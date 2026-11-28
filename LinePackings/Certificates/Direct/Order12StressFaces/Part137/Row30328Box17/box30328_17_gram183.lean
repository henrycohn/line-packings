module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box17.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box17.Bounds

/-! # Gram checks for row 30328 on coherence interval 17

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box30328_17_gram183_run : box30328_17_gram123_right.bind (run row30328Orientation.signs 0 0x0) = box30328_17_gram123_right :=
  run_from_zero row30328Orientation.signs 0 box30328_17_gram123_right

private def box30328_17_gram183_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_17_gram123_right 0 0 0 7 (91901038730146) false).map Grid.toRows)
private def box30328_17_gram183_left : Option (Grid 12) := box30328_17_gram183_leftRows.map Grid.ofRows
private theorem box30328_17_gram183_left_eq : splitChild? row30328Orientation.signs box30328_17_gram123_right 0 0 0 7 (91901038730146) false = box30328_17_gram183_left := by decide +kernel

private def box30328_17_gram183_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_17_gram123_right 0 0 0 7 (91901038730146) true).map Grid.toRows)
private def box30328_17_gram183_right : Option (Grid 12) := box30328_17_gram183_rightRows.map Grid.ofRows
private theorem box30328_17_gram183_right_eq : splitChild? row30328Orientation.signs box30328_17_gram123_right 0 0 0 7 (91901038730146) true = box30328_17_gram183_right := by decide +kernel

private theorem box30328_17_gram184_run : box30328_17_gram183_left.bind (run row30328Orientation.signs 0 0x0) = box30328_17_gram183_left :=
  run_from_zero row30328Orientation.signs 0 box30328_17_gram183_left

private def box30328_17_gram184_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_17_gram183_left 0 0 0 5 (137985745758451) false).map Grid.toRows)
private def box30328_17_gram184_left : Option (Grid 12) := box30328_17_gram184_leftRows.map Grid.ofRows
private theorem box30328_17_gram184_left_eq : splitChild? row30328Orientation.signs box30328_17_gram183_left 0 0 0 5 (137985745758451) false = box30328_17_gram184_left := by decide +kernel

private def box30328_17_gram184_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_17_gram183_left 0 0 0 5 (137985745758451) true).map Grid.toRows)
private def box30328_17_gram184_right : Option (Grid 12) := box30328_17_gram184_rightRows.map Grid.ofRows
private theorem box30328_17_gram184_right_eq : splitChild? row30328Orientation.signs box30328_17_gram183_left 0 0 0 5 (137985745758451) true = box30328_17_gram184_right := by decide +kernel

private def box30328_17_gram185_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram184_left.bind (run row30328Orientation.signs 1 0x2150))).map Grid.toRows)
private def box30328_17_gram185_run0 : Option (Grid 12) := box30328_17_gram185_run0Rows.map Grid.ofRows
private theorem box30328_17_gram185_run0_eq : (box30328_17_gram184_left.bind (run row30328Orientation.signs 1 0x2150)) = box30328_17_gram185_run0 := by decide +kernel

private theorem box30328_17_gram185_run : box30328_17_gram184_left.bind (run row30328Orientation.signs 1 0x2150) = box30328_17_gram185_run0 :=
  box30328_17_gram185_run0_eq

private def box30328_17_gram185_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_17_gram185_run0 0 0 5 7 (-142641634079700) false).map Grid.toRows)
private def box30328_17_gram185_left : Option (Grid 12) := box30328_17_gram185_leftRows.map Grid.ofRows
private theorem box30328_17_gram185_left_eq : splitChild? row30328Orientation.signs box30328_17_gram185_run0 0 0 5 7 (-142641634079700) false = box30328_17_gram185_left := by decide +kernel

private def box30328_17_gram185_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_17_gram185_run0 0 0 5 7 (-142641634079700) true).map Grid.toRows)
private def box30328_17_gram185_right : Option (Grid 12) := box30328_17_gram185_rightRows.map Grid.ofRows
private theorem box30328_17_gram185_right_eq : splitChild? row30328Orientation.signs box30328_17_gram185_run0 0 0 5 7 (-142641634079700) true = box30328_17_gram185_right := by decide +kernel

private def box30328_17_gram186_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram185_left.bind (run row30328Orientation.signs 16 0x20a772b5a075a051a120b2107210a0b7b0a771a5b052a05172b5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_17_gram186_run0 : Option (Grid 12) := box30328_17_gram186_run0Rows.map Grid.ofRows
private theorem box30328_17_gram186_run0_eq : (box30328_17_gram185_left.bind (run row30328Orientation.signs 16 0x20a772b5a075a051a120b2107210a0b7b0a771a5b052a05172b5a1b5b2a5ba75)) = box30328_17_gram186_run0 := by decide +kernel

private theorem box30328_17_gram186_run : box30328_17_gram185_left.bind (run row30328Orientation.signs 16 0x20a772b5a075a051a120b2107210a0b7b0a771a5b052a05172b5a1b5b2a5ba75) = box30328_17_gram186_run0 :=
  box30328_17_gram186_run0_eq

def box30328_17_gram186 : Tree 12 := .close 16 0x20a772b5a075a051a120b2107210a0b7b0a771a5b052a05172b5a1b5b2a5ba75
private theorem box30328_17_gram186_checked : box30328_17_gram186.checkToFrom row30328Orientation.signs (fun _ => false) box30328_17_gram185_left = true :=
  Tree.checkToFrom_close_eq box30328_17_gram186_run (by decide +kernel)

private def box30328_17_gram187_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram185_right.bind (run row30328Orientation.signs 10 0xa075a051a120a0b7b0a7b052a051a1b5b2a5ba75))).map Grid.toRows)
private def box30328_17_gram187_run0 : Option (Grid 12) := box30328_17_gram187_run0Rows.map Grid.ofRows
private theorem box30328_17_gram187_run0_eq : (box30328_17_gram185_right.bind (run row30328Orientation.signs 10 0xa075a051a120a0b7b0a7b052a051a1b5b2a5ba75)) = box30328_17_gram187_run0 := by decide +kernel

private theorem box30328_17_gram187_run : box30328_17_gram185_right.bind (run row30328Orientation.signs 10 0xa075a051a120a0b7b0a7b052a051a1b5b2a5ba75) = box30328_17_gram187_run0 :=
  box30328_17_gram187_run0_eq

def box30328_17_gram187 : Tree 12 := .close 10 0xa075a051a120a0b7b0a7b052a051a1b5b2a5ba75
private theorem box30328_17_gram187_checked : box30328_17_gram187.checkToFrom row30328Orientation.signs (fun _ => false) box30328_17_gram185_right = true :=
  Tree.checkToFrom_close_eq box30328_17_gram187_run (by decide +kernel)

def box30328_17_gram185 : Tree 12 := .split 1 0x2150 5 7 (-142641634079700) box30328_17_gram186 box30328_17_gram187
private theorem box30328_17_gram185_checked : box30328_17_gram185.checkToFrom row30328Orientation.signs (fun _ => false) box30328_17_gram184_left = true :=
  Tree.checkToFrom_split_eq box30328_17_gram185_run box30328_17_gram185_left_eq box30328_17_gram185_right_eq box30328_17_gram186_checked box30328_17_gram187_checked

private def box30328_17_gram188_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram184_right.bind (run row30328Orientation.signs 1 0x2150))).map Grid.toRows)
private def box30328_17_gram188_run0 : Option (Grid 12) := box30328_17_gram188_run0Rows.map Grid.ofRows
private theorem box30328_17_gram188_run0_eq : (box30328_17_gram184_right.bind (run row30328Orientation.signs 1 0x2150)) = box30328_17_gram188_run0 := by decide +kernel

private theorem box30328_17_gram188_run : box30328_17_gram184_right.bind (run row30328Orientation.signs 1 0x2150) = box30328_17_gram188_run0 :=
  box30328_17_gram188_run0_eq

private def box30328_17_gram188_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_17_gram188_run0 0 0 5 7 (-142641634079700) false).map Grid.toRows)
private def box30328_17_gram188_left : Option (Grid 12) := box30328_17_gram188_leftRows.map Grid.ofRows
private theorem box30328_17_gram188_left_eq : splitChild? row30328Orientation.signs box30328_17_gram188_run0 0 0 5 7 (-142641634079700) false = box30328_17_gram188_left := by decide +kernel

private def box30328_17_gram188_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_17_gram188_run0 0 0 5 7 (-142641634079700) true).map Grid.toRows)
private def box30328_17_gram188_right : Option (Grid 12) := box30328_17_gram188_rightRows.map Grid.ofRows
private theorem box30328_17_gram188_right_eq : splitChild? row30328Orientation.signs box30328_17_gram188_run0 0 0 5 7 (-142641634079700) true = box30328_17_gram188_right := by decide +kernel

private def box30328_17_gram189_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram188_left.bind (run row30328Orientation.signs 32 0x8765768365838673657263725372873276b053a082a072a032a0873063b8a8b753b782b680b6a2b58675b2758765867380736572a3726372a0726072b052b071a05187b0a1b071b0b3a0b2a072a032a0ba70a370a270a0b7b0a772b571a5b052a051a1b0b2a0a0b7b0a7b052a051a1b0b2a0a0b7b0a7b052a051a1b5b2a5ba75))).map Grid.toRows)
private def box30328_17_gram189_run0 : Option (Grid 12) := box30328_17_gram189_run0Rows.map Grid.ofRows
private theorem box30328_17_gram189_run0_eq : (box30328_17_gram188_left.bind (run row30328Orientation.signs 32 0x8765768365838673657263725372873276b053a082a072a032a0873063b8a8b753b782b680b6a2b58675b2758765867380736572a3726372a0726072b052b071a05187b0a1b071b0b3a0b2a072a032a0ba70a370a270a0b7b0a772b571a5b052a051a1b0b2a0a0b7b0a7b052a051a1b0b2a0a0b7b0a7b052a051a1b5b2a5ba75)) = box30328_17_gram189_run0 := by decide +kernel

private def box30328_17_gram189_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram189_run0.bind (run row30328Orientation.signs 32 0x8765768365838673657263725372873276b053a082a072a032a0873063b8a8b753b782b680b6a2b58675b2758765867380736572a3726372a0726072b052b071))).map Grid.toRows)
private def box30328_17_gram189_run32 : Option (Grid 12) := box30328_17_gram189_run32Rows.map Grid.ofRows
private theorem box30328_17_gram189_run32_eq : (box30328_17_gram189_run0.bind (run row30328Orientation.signs 32 0x8765768365838673657263725372873276b053a082a072a032a0873063b8a8b753b782b680b6a2b58675b2758765867380736572a3726372a0726072b052b071)) = box30328_17_gram189_run32 := by decide +kernel

private theorem box30328_17_gram189_run : box30328_17_gram188_left.bind (run row30328Orientation.signs 64 0x8765768365838673657263725372873276b053a082a072a032a0873063b8a8b753b782b680b6a2b58675b2758765867380736572a3726372a0726072b052b071a05187b0a1b071b0b3a0b2a072a032a0ba70a370a270a0b7b0a772b571a5b052a051a1b0b2a0a0b7b0a7b052a051a1b0b2a0a0b7b0a7b052a051a1b5b2a5ba75) = box30328_17_gram189_run32 :=
  run_from_eq row30328Orientation.signs 32 32 0x8765768365838673657263725372873276b053a082a072a032a0873063b8a8b753b782b680b6a2b58675b2758765867380736572a3726372a0726072b052b071a05187b0a1b071b0b3a0b2a072a032a0ba70a370a270a0b7b0a772b571a5b052a051a1b0b2a0a0b7b0a7b052a051a1b0b2a0a0b7b0a7b052a051a1b5b2a5ba75 box30328_17_gram189_run0_eq (box30328_17_gram189_run32_eq)

def box30328_17_gram189 : Tree 12 := .close 64 0x8765768365838673657263725372873276b053a082a072a032a0873063b8a8b753b782b680b6a2b58675b2758765867380736572a3726372a0726072b052b071a05187b0a1b071b0b3a0b2a072a032a0ba70a370a270a0b7b0a772b571a5b052a051a1b0b2a0a0b7b0a7b052a051a1b0b2a0a0b7b0a7b052a051a1b5b2a5ba75
private theorem box30328_17_gram189_checked : box30328_17_gram189.checkToFrom row30328Orientation.signs (fun _ => false) box30328_17_gram188_left = true :=
  Tree.checkToFrom_close_eq box30328_17_gram189_run (by decide +kernel)

private def box30328_17_gram190_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram188_right.bind (run row30328Orientation.signs 23 0x20a7a2b572b5b275a075a05172a0a120b210a0b7b0a772b5b052a051a120b210a0b7b0a7b052a051a1b5b2a5ba75))).map Grid.toRows)
private def box30328_17_gram190_run0 : Option (Grid 12) := box30328_17_gram190_run0Rows.map Grid.ofRows
private theorem box30328_17_gram190_run0_eq : (box30328_17_gram188_right.bind (run row30328Orientation.signs 23 0x20a7a2b572b5b275a075a05172a0a120b210a0b7b0a772b5b052a051a120b210a0b7b0a7b052a051a1b5b2a5ba75)) = box30328_17_gram190_run0 := by decide +kernel

private theorem box30328_17_gram190_run : box30328_17_gram188_right.bind (run row30328Orientation.signs 23 0x20a7a2b572b5b275a075a05172a0a120b210a0b7b0a772b5b052a051a120b210a0b7b0a7b052a051a1b5b2a5ba75) = box30328_17_gram190_run0 :=
  box30328_17_gram190_run0_eq

def box30328_17_gram190 : Tree 12 := .close 23 0x20a7a2b572b5b275a075a05172a0a120b210a0b7b0a772b5b052a051a120b210a0b7b0a7b052a051a1b5b2a5ba75
private theorem box30328_17_gram190_checked : box30328_17_gram190.checkToFrom row30328Orientation.signs (fun _ => false) box30328_17_gram188_right = true :=
  Tree.checkToFrom_close_eq box30328_17_gram190_run (by decide +kernel)

def box30328_17_gram188 : Tree 12 := .split 1 0x2150 5 7 (-142641634079700) box30328_17_gram189 box30328_17_gram190
private theorem box30328_17_gram188_checked : box30328_17_gram188.checkToFrom row30328Orientation.signs (fun _ => false) box30328_17_gram184_right = true :=
  Tree.checkToFrom_split_eq box30328_17_gram188_run box30328_17_gram188_left_eq box30328_17_gram188_right_eq box30328_17_gram189_checked box30328_17_gram190_checked

def box30328_17_gram184 : Tree 12 := .split 0 0x0 0 5 (137985745758451) box30328_17_gram185 box30328_17_gram188
private theorem box30328_17_gram184_checked : box30328_17_gram184.checkToFrom row30328Orientation.signs (fun _ => false) box30328_17_gram183_left = true :=
  Tree.checkToFrom_split_eq box30328_17_gram184_run box30328_17_gram184_left_eq box30328_17_gram184_right_eq box30328_17_gram185_checked box30328_17_gram188_checked

private def box30328_17_gram191_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram183_right.bind (run row30328Orientation.signs 3 0xa07380737230))).map Grid.toRows)
private def box30328_17_gram191_run0 : Option (Grid 12) := box30328_17_gram191_run0Rows.map Grid.ofRows
private theorem box30328_17_gram191_run0_eq : (box30328_17_gram183_right.bind (run row30328Orientation.signs 3 0xa07380737230)) = box30328_17_gram191_run0 := by decide +kernel

private theorem box30328_17_gram191_run : box30328_17_gram183_right.bind (run row30328Orientation.signs 3 0xa07380737230) = box30328_17_gram191_run0 :=
  box30328_17_gram191_run0_eq

private def box30328_17_gram191_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_17_gram191_run0 0 0 0 5 (137985745758451) false).map Grid.toRows)
private def box30328_17_gram191_left : Option (Grid 12) := box30328_17_gram191_leftRows.map Grid.ofRows
private theorem box30328_17_gram191_left_eq : splitChild? row30328Orientation.signs box30328_17_gram191_run0 0 0 0 5 (137985745758451) false = box30328_17_gram191_left := by decide +kernel

private def box30328_17_gram191_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_17_gram191_run0 0 0 0 5 (137985745758451) true).map Grid.toRows)
private def box30328_17_gram191_right : Option (Grid 12) := box30328_17_gram191_rightRows.map Grid.ofRows
private theorem box30328_17_gram191_right_eq : splitChild? row30328Orientation.signs box30328_17_gram191_run0 0 0 0 5 (137985745758451) true = box30328_17_gram191_right := by decide +kernel

private def box30328_17_gram192_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram191_left.bind (run row30328Orientation.signs 2 0x71202150))).map Grid.toRows)
private def box30328_17_gram192_run0 : Option (Grid 12) := box30328_17_gram192_run0Rows.map Grid.ofRows
private theorem box30328_17_gram192_run0_eq : (box30328_17_gram191_left.bind (run row30328Orientation.signs 2 0x71202150)) = box30328_17_gram192_run0 := by decide +kernel

private theorem box30328_17_gram192_run : box30328_17_gram191_left.bind (run row30328Orientation.signs 2 0x71202150) = box30328_17_gram192_run0 :=
  box30328_17_gram192_run0_eq

private def box30328_17_gram192_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_17_gram192_run0 0 0 5 7 (-142641634079700) false).map Grid.toRows)
private def box30328_17_gram192_left : Option (Grid 12) := box30328_17_gram192_leftRows.map Grid.ofRows
private theorem box30328_17_gram192_left_eq : splitChild? row30328Orientation.signs box30328_17_gram192_run0 0 0 5 7 (-142641634079700) false = box30328_17_gram192_left := by decide +kernel

private def box30328_17_gram192_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_17_gram192_run0 0 0 5 7 (-142641634079700) true).map Grid.toRows)
private def box30328_17_gram192_right : Option (Grid 12) := box30328_17_gram192_rightRows.map Grid.ofRows
private theorem box30328_17_gram192_right_eq : splitChild? row30328Orientation.signs box30328_17_gram192_run0 0 0 5 7 (-142641634079700) true = box30328_17_gram192_right := by decide +kernel

private def box30328_17_gram193_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram192_left.bind (run row30328Orientation.signs 9 0x72a0a0b7b0a771a5b052a051a1b5b2a5ba75))).map Grid.toRows)
private def box30328_17_gram193_run0 : Option (Grid 12) := box30328_17_gram193_run0Rows.map Grid.ofRows
private theorem box30328_17_gram193_run0_eq : (box30328_17_gram192_left.bind (run row30328Orientation.signs 9 0x72a0a0b7b0a771a5b052a051a1b5b2a5ba75)) = box30328_17_gram193_run0 := by decide +kernel

private theorem box30328_17_gram193_run : box30328_17_gram192_left.bind (run row30328Orientation.signs 9 0x72a0a0b7b0a771a5b052a051a1b5b2a5ba75) = box30328_17_gram193_run0 :=
  box30328_17_gram193_run0_eq

private def box30328_17_gram193_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_17_gram193_run0 0 0 0 7 (103422215487222) false).map Grid.toRows)
private def box30328_17_gram193_left : Option (Grid 12) := box30328_17_gram193_leftRows.map Grid.ofRows
private theorem box30328_17_gram193_left_eq : splitChild? row30328Orientation.signs box30328_17_gram193_run0 0 0 0 7 (103422215487222) false = box30328_17_gram193_left := by decide +kernel

private def box30328_17_gram193_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_17_gram193_run0 0 0 0 7 (103422215487222) true).map Grid.toRows)
private def box30328_17_gram193_right : Option (Grid 12) := box30328_17_gram193_rightRows.map Grid.ofRows
private theorem box30328_17_gram193_right_eq : splitChild? row30328Orientation.signs box30328_17_gram193_run0 0 0 0 7 (103422215487222) true = box30328_17_gram193_right := by decide +kernel

private def box30328_17_gram194_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram193_left.bind (run row30328Orientation.signs 32 0x70657683658386536572637253726052873253a072a032a08730532063b882b680b6a2b58675b27587656572a372a0726072b052b3a032a07210a0b7b0a7a2b572b571a5b275a372b052b271a0513270a12071207210a0b772b571a5a172b052b27171207210))).map Grid.toRows)
private def box30328_17_gram194_run0 : Option (Grid 12) := box30328_17_gram194_run0Rows.map Grid.ofRows
private theorem box30328_17_gram194_run0_eq : (box30328_17_gram193_left.bind (run row30328Orientation.signs 32 0x70657683658386536572637253726052873253a072a032a08730532063b882b680b6a2b58675b27587656572a372a0726072b052b3a032a07210a0b7b0a7a2b572b571a5b275a372b052b271a0513270a12071207210a0b772b571a5a172b052b27171207210)) = box30328_17_gram194_run0 := by decide +kernel

private def box30328_17_gram194_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram194_run0.bind (run row30328Orientation.signs 19 0x70657683658386536572637253726052873253a072a032a08730532063b882b680b6a2b58675))).map Grid.toRows)
private def box30328_17_gram194_run32 : Option (Grid 12) := box30328_17_gram194_run32Rows.map Grid.ofRows
private theorem box30328_17_gram194_run32_eq : (box30328_17_gram194_run0.bind (run row30328Orientation.signs 19 0x70657683658386536572637253726052873253a072a032a08730532063b882b680b6a2b58675)) = box30328_17_gram194_run32 := by decide +kernel

private theorem box30328_17_gram194_run : box30328_17_gram193_left.bind (run row30328Orientation.signs 51 0x70657683658386536572637253726052873253a072a032a08730532063b882b680b6a2b58675b27587656572a372a0726072b052b3a032a07210a0b7b0a7a2b572b571a5b275a372b052b271a0513270a12071207210a0b772b571a5a172b052b27171207210) = box30328_17_gram194_run32 :=
  run_from_eq row30328Orientation.signs 32 19 0x70657683658386536572637253726052873253a072a032a08730532063b882b680b6a2b58675b27587656572a372a0726072b052b3a032a07210a0b7b0a7a2b572b571a5b275a372b052b271a0513270a12071207210a0b772b571a5a172b052b27171207210 box30328_17_gram194_run0_eq (box30328_17_gram194_run32_eq)

def box30328_17_gram194 : Tree 12 := .close 51 0x70657683658386536572637253726052873253a072a032a08730532063b882b680b6a2b58675b27587656572a372a0726072b052b3a032a07210a0b7b0a7a2b572b571a5b275a372b052b271a0513270a12071207210a0b772b571a5a172b052b27171207210
private theorem box30328_17_gram194_checked : box30328_17_gram194.checkToFrom row30328Orientation.signs (fun _ => false) box30328_17_gram193_left = true :=
  Tree.checkToFrom_close_eq box30328_17_gram194_run (by decide +kernel)

private def box30328_17_gram195_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram193_right.bind (run row30328Orientation.signs 32 0x7683867387536372876287b072a0867063b882b687a38673a853a2538053a372637260728052873272a063b8a8b782b686738753a2538253a3726372a07282305320321053b7b3703170721031b772b571a5b073b052a051a1b071b0b3a0b2a0a0b7b073a372b052a051a1b0b3a0b2a032a0b0a7a372a072b052b271a05172a03270a120721071a5a072a05172a0a12071203120a0738073a0727230))).map Grid.toRows)
private def box30328_17_gram195_run0 : Option (Grid 12) := box30328_17_gram195_run0Rows.map Grid.ofRows
private theorem box30328_17_gram195_run0_eq : (box30328_17_gram193_right.bind (run row30328Orientation.signs 32 0x7683867387536372876287b072a0867063b882b687a38673a853a2538053a372637260728052873272a063b8a8b782b686738753a2538253a3726372a07282305320321053b7b3703170721031b772b571a5b073b052a051a1b071b0b3a0b2a0a0b7b073a372b052a051a1b0b3a0b2a032a0b0a7a372a072b052b271a05172a03270a120721071a5a072a05172a0a12071203120a0738073a0727230)) = box30328_17_gram195_run0 := by decide +kernel

private def box30328_17_gram195_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram195_run0.bind (run row30328Orientation.signs 32 0x7683867387536372876287b072a0867063b882b687a38673a853a2538053a372637260728052873272a063b8a8b782b686738753a2538253a3726372a07282305320321053b7b3703170721031b772b571a5b073b052a051a1b071b0))).map Grid.toRows)
private def box30328_17_gram195_run32 : Option (Grid 12) := box30328_17_gram195_run32Rows.map Grid.ofRows
private theorem box30328_17_gram195_run32_eq : (box30328_17_gram195_run0.bind (run row30328Orientation.signs 32 0x7683867387536372876287b072a0867063b882b687a38673a853a2538053a372637260728052873272a063b8a8b782b686738753a2538253a3726372a07282305320321053b7b3703170721031b772b571a5b073b052a051a1b071b0)) = box30328_17_gram195_run32 := by decide +kernel

private def box30328_17_gram195_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram195_run32.bind (run row30328Orientation.signs 14 0x7683867387536372876287b072a0867063b882b687a38673a853a253))).map Grid.toRows)
private def box30328_17_gram195_run64 : Option (Grid 12) := box30328_17_gram195_run64Rows.map Grid.ofRows
private theorem box30328_17_gram195_run64_eq : (box30328_17_gram195_run32.bind (run row30328Orientation.signs 14 0x7683867387536372876287b072a0867063b882b687a38673a853a253)) = box30328_17_gram195_run64 := by decide +kernel

private theorem box30328_17_gram195_run : box30328_17_gram193_right.bind (run row30328Orientation.signs 78 0x7683867387536372876287b072a0867063b882b687a38673a853a2538053a372637260728052873272a063b8a8b782b686738753a2538253a3726372a07282305320321053b7b3703170721031b772b571a5b073b052a051a1b071b0b3a0b2a0a0b7b073a372b052a051a1b0b3a0b2a032a0b0a7a372a072b052b271a05172a03270a120721071a5a072a05172a0a12071203120a0738073a0727230) = box30328_17_gram195_run64 :=
  run_from_eq row30328Orientation.signs 32 46 0x7683867387536372876287b072a0867063b882b687a38673a853a2538053a372637260728052873272a063b8a8b782b686738753a2538253a3726372a07282305320321053b7b3703170721031b772b571a5b073b052a051a1b071b0b3a0b2a0a0b7b073a372b052a051a1b0b3a0b2a032a0b0a7a372a072b052b271a05172a03270a120721071a5a072a05172a0a12071203120a0738073a0727230 box30328_17_gram195_run0_eq (run_from_eq row30328Orientation.signs 32 14 0x7683867387536372876287b072a0867063b882b687a38673a853a2538053a372637260728052873272a063b8a8b782b686738753a2538253a3726372a07282305320321053b7b3703170721031b772b571a5b073b052a051a1b071b0 box30328_17_gram195_run32_eq (box30328_17_gram195_run64_eq))

def box30328_17_gram195 : Tree 12 := .close 78 0x7683867387536372876287b072a0867063b882b687a38673a853a2538053a372637260728052873272a063b8a8b782b686738753a2538253a3726372a07282305320321053b7b3703170721031b772b571a5b073b052a051a1b071b0b3a0b2a0a0b7b073a372b052a051a1b0b3a0b2a032a0b0a7a372a072b052b271a05172a03270a120721071a5a072a05172a0a12071203120a0738073a0727230
private theorem box30328_17_gram195_checked : box30328_17_gram195.checkToFrom row30328Orientation.signs (fun _ => false) box30328_17_gram193_right = true :=
  Tree.checkToFrom_close_eq box30328_17_gram195_run (by decide +kernel)

def box30328_17_gram193 : Tree 12 := .split 9 0x72a0a0b7b0a771a5b052a051a1b5b2a5ba75 0 7 (103422215487222) box30328_17_gram194 box30328_17_gram195
private theorem box30328_17_gram193_checked : box30328_17_gram193.checkToFrom row30328Orientation.signs (fun _ => false) box30328_17_gram192_left = true :=
  Tree.checkToFrom_split_eq box30328_17_gram193_run box30328_17_gram193_left_eq box30328_17_gram193_right_eq box30328_17_gram194_checked box30328_17_gram195_checked

private def box30328_17_gram196_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram192_right.bind (run row30328Orientation.signs 13 0x70a5a075a051a120a0b7b052b210b0a7b052a051a1b771a5ba75))).map Grid.toRows)
private def box30328_17_gram196_run0 : Option (Grid 12) := box30328_17_gram196_run0Rows.map Grid.ofRows
private theorem box30328_17_gram196_run0_eq : (box30328_17_gram192_right.bind (run row30328Orientation.signs 13 0x70a5a075a051a120a0b7b052b210b0a7b052a051a1b771a5ba75)) = box30328_17_gram196_run0 := by decide +kernel

private theorem box30328_17_gram196_run : box30328_17_gram192_right.bind (run row30328Orientation.signs 13 0x70a5a075a051a120a0b7b052b210b0a7b052a051a1b771a5ba75) = box30328_17_gram196_run0 :=
  box30328_17_gram196_run0_eq

def box30328_17_gram196 : Tree 12 := .close 13 0x70a5a075a051a120a0b7b052b210b0a7b052a051a1b771a5ba75
private theorem box30328_17_gram196_checked : box30328_17_gram196.checkToFrom row30328Orientation.signs (fun _ => false) box30328_17_gram192_right = true :=
  Tree.checkToFrom_close_eq box30328_17_gram196_run (by decide +kernel)

def box30328_17_gram192 : Tree 12 := .split 2 0x71202150 5 7 (-142641634079700) box30328_17_gram193 box30328_17_gram196
private theorem box30328_17_gram192_checked : box30328_17_gram192.checkToFrom row30328Orientation.signs (fun _ => false) box30328_17_gram191_left = true :=
  Tree.checkToFrom_split_eq box30328_17_gram192_run box30328_17_gram192_left_eq box30328_17_gram192_right_eq box30328_17_gram193_checked box30328_17_gram196_checked

private def box30328_17_gram197_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram191_right.bind (run row30328Orientation.signs 1 0x2150))).map Grid.toRows)
private def box30328_17_gram197_run0 : Option (Grid 12) := box30328_17_gram197_run0Rows.map Grid.ofRows
private theorem box30328_17_gram197_run0_eq : (box30328_17_gram191_right.bind (run row30328Orientation.signs 1 0x2150)) = box30328_17_gram197_run0 := by decide +kernel

private theorem box30328_17_gram197_run : box30328_17_gram191_right.bind (run row30328Orientation.signs 1 0x2150) = box30328_17_gram197_run0 :=
  box30328_17_gram197_run0_eq

private def box30328_17_gram197_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_17_gram197_run0 0 0 5 7 (-142641634079700) false).map Grid.toRows)
private def box30328_17_gram197_left : Option (Grid 12) := box30328_17_gram197_leftRows.map Grid.ofRows
private theorem box30328_17_gram197_left_eq : splitChild? row30328Orientation.signs box30328_17_gram197_run0 0 0 5 7 (-142641634079700) false = box30328_17_gram197_left := by decide +kernel

private def box30328_17_gram197_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_17_gram197_run0 0 0 5 7 (-142641634079700) true).map Grid.toRows)
private def box30328_17_gram197_right : Option (Grid 12) := box30328_17_gram197_rightRows.map Grid.ofRows
private theorem box30328_17_gram197_right_eq : splitChild? row30328Orientation.signs box30328_17_gram197_run0 0 0 5 7 (-142641634079700) true = box30328_17_gram197_right := by decide +kernel

private def box30328_17_gram198_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram197_left.bind (run row30328Orientation.signs 4 0x71a5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_17_gram198_run0 : Option (Grid 12) := box30328_17_gram198_run0Rows.map Grid.ofRows
private theorem box30328_17_gram198_run0_eq : (box30328_17_gram197_left.bind (run row30328Orientation.signs 4 0x71a5a1b5b2a5ba75)) = box30328_17_gram198_run0 := by decide +kernel

private theorem box30328_17_gram198_run : box30328_17_gram197_left.bind (run row30328Orientation.signs 4 0x71a5a1b5b2a5ba75) = box30328_17_gram198_run0 :=
  box30328_17_gram198_run0_eq

private def box30328_17_gram198_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_17_gram198_run0 0 0 0 7 (103422215487222) false).map Grid.toRows)
private def box30328_17_gram198_left : Option (Grid 12) := box30328_17_gram198_leftRows.map Grid.ofRows
private theorem box30328_17_gram198_left_eq : splitChild? row30328Orientation.signs box30328_17_gram198_run0 0 0 0 7 (103422215487222) false = box30328_17_gram198_left := by decide +kernel

private def box30328_17_gram198_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_17_gram198_run0 0 0 0 7 (103422215487222) true).map Grid.toRows)
private def box30328_17_gram198_right : Option (Grid 12) := box30328_17_gram198_rightRows.map Grid.ofRows
private theorem box30328_17_gram198_right_eq : splitChild? row30328Orientation.signs box30328_17_gram198_run0 0 0 0 7 (103422215487222) true = box30328_17_gram198_right := by decide +kernel

private theorem box30328_17_gram199_run : box30328_17_gram198_left.bind (run row30328Orientation.signs 0 0x0) = box30328_17_gram198_left :=
  run_from_zero row30328Orientation.signs 0 box30328_17_gram198_left

private def box30328_17_gram199_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_17_gram198_left 0 0 0 5 (149506922515527) false).map Grid.toRows)
private def box30328_17_gram199_left : Option (Grid 12) := box30328_17_gram199_leftRows.map Grid.ofRows
private theorem box30328_17_gram199_left_eq : splitChild? row30328Orientation.signs box30328_17_gram198_left 0 0 0 5 (149506922515527) false = box30328_17_gram199_left := by decide +kernel

private def box30328_17_gram199_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_17_gram198_left 0 0 0 5 (149506922515527) true).map Grid.toRows)
private def box30328_17_gram199_right : Option (Grid 12) := box30328_17_gram199_rightRows.map Grid.ofRows
private theorem box30328_17_gram199_right_eq : splitChild? row30328Orientation.signs box30328_17_gram198_left 0 0 0 5 (149506922515527) true = box30328_17_gram199_right := by decide +kernel

private def box30328_17_gram200_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram199_left.bind (run row30328Orientation.signs 32 0x65836372653272a05310321063b831b7a2b5b1a58675b27587b36572a172a07265b071b072a0b370317031b7a0b7b0a7a2b572b5b1a571a5b275a1756072b052a05171b0b3a0b2a0a370a1207210a0b7b0a772b571a5a172b052b271a051a1b071b072a07120a0b7b0a7b052a0512150))).map Grid.toRows)
private def box30328_17_gram200_run0 : Option (Grid 12) := box30328_17_gram200_run0Rows.map Grid.ofRows
private theorem box30328_17_gram200_run0_eq : (box30328_17_gram199_left.bind (run row30328Orientation.signs 32 0x65836372653272a05310321063b831b7a2b5b1a58675b27587b36572a172a07265b071b072a0b370317031b7a0b7b0a7a2b572b5b1a571a5b275a1756072b052a05171b0b3a0b2a0a370a1207210a0b7b0a772b571a5a172b052b271a051a1b071b072a07120a0b7b0a7b052a0512150)) = box30328_17_gram200_run0 := by decide +kernel

private def box30328_17_gram200_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram200_run0.bind (run row30328Orientation.signs 24 0x65836372653272a05310321063b831b7a2b5b1a58675b27587b36572a172a07265b071b072a0b370317031b7a0b7b0a7))).map Grid.toRows)
private def box30328_17_gram200_run32 : Option (Grid 12) := box30328_17_gram200_run32Rows.map Grid.ofRows
private theorem box30328_17_gram200_run32_eq : (box30328_17_gram200_run0.bind (run row30328Orientation.signs 24 0x65836372653272a05310321063b831b7a2b5b1a58675b27587b36572a172a07265b071b072a0b370317031b7a0b7b0a7)) = box30328_17_gram200_run32 := by decide +kernel

private theorem box30328_17_gram200_run : box30328_17_gram199_left.bind (run row30328Orientation.signs 56 0x65836372653272a05310321063b831b7a2b5b1a58675b27587b36572a172a07265b071b072a0b370317031b7a0b7b0a7a2b572b5b1a571a5b275a1756072b052a05171b0b3a0b2a0a370a1207210a0b7b0a772b571a5a172b052b271a051a1b071b072a07120a0b7b0a7b052a0512150) = box30328_17_gram200_run32 :=
  run_from_eq row30328Orientation.signs 32 24 0x65836372653272a05310321063b831b7a2b5b1a58675b27587b36572a172a07265b071b072a0b370317031b7a0b7b0a7a2b572b5b1a571a5b275a1756072b052a05171b0b3a0b2a0a370a1207210a0b7b0a772b571a5a172b052b271a051a1b071b072a07120a0b7b0a7b052a0512150 box30328_17_gram200_run0_eq (box30328_17_gram200_run32_eq)

def box30328_17_gram200 : Tree 12 := .close 56 0x65836372653272a05310321063b831b7a2b5b1a58675b27587b36572a172a07265b071b072a0b370317031b7a0b7b0a7a2b572b5b1a571a5b275a1756072b052a05171b0b3a0b2a0a370a1207210a0b7b0a772b571a5a172b052b271a051a1b071b072a07120a0b7b0a7b052a0512150
private theorem box30328_17_gram200_checked : box30328_17_gram200.checkToFrom row30328Orientation.signs (fun _ => false) box30328_17_gram199_left = true :=
  Tree.checkToFrom_close_eq box30328_17_gram200_run (by decide +kernel)

private def box30328_17_gram201_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram199_right.bind (run row30328Orientation.signs 32 0x856386535382653232a0637063b860b882b680b686738073a2538253a372a0726072b05282a072a063708230b3105310321063b8a8b731b7a2b5b1a58675a17587658073a8536572a3726372a0726072b271b071a05187b071b065a072a0b3703170b310531053b7a2b572b5b1a571a5a1753172a0726072b052b271b071a051a1b071b0b3a072a0a3703270a0b772b571a5b0a5a172b052b271a051a1b071b072a0712072b5a0b571a5b0a5b052a051a1b0b2a0a0b5b0a5b052a0512150))).map Grid.toRows)
private def box30328_17_gram201_run0 : Option (Grid 12) := box30328_17_gram201_run0Rows.map Grid.ofRows
private theorem box30328_17_gram201_run0_eq : (box30328_17_gram199_right.bind (run row30328Orientation.signs 32 0x856386535382653232a0637063b860b882b680b686738073a2538253a372a0726072b05282a072a063708230b3105310321063b8a8b731b7a2b5b1a58675a17587658073a8536572a3726372a0726072b271b071a05187b071b065a072a0b3703170b310531053b7a2b572b5b1a571a5a1753172a0726072b052b271b071a051a1b071b0b3a072a0a3703270a0b772b571a5b0a5a172b052b271a051a1b071b072a0712072b5a0b571a5b0a5b052a051a1b0b2a0a0b5b0a5b052a0512150)) = box30328_17_gram201_run0 := by decide +kernel

private def box30328_17_gram201_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram201_run0.bind (run row30328Orientation.signs 32 0x856386535382653232a0637063b860b882b680b686738073a2538253a372a0726072b05282a072a063708230b3105310321063b8a8b731b7a2b5b1a58675a17587658073a8536572a3726372a0726072b271b071a05187b071b065a072a0b3703170b310531053b7a2b572b5b1a571a5a1753172a0726072b052b271b071))).map Grid.toRows)
private def box30328_17_gram201_run32 : Option (Grid 12) := box30328_17_gram201_run32Rows.map Grid.ofRows
private theorem box30328_17_gram201_run32_eq : (box30328_17_gram201_run0.bind (run row30328Orientation.signs 32 0x856386535382653232a0637063b860b882b680b686738073a2538253a372a0726072b05282a072a063708230b3105310321063b8a8b731b7a2b5b1a58675a17587658073a8536572a3726372a0726072b271b071a05187b071b065a072a0b3703170b310531053b7a2b572b5b1a571a5a1753172a0726072b052b271b071)) = box30328_17_gram201_run32 := by decide +kernel

private def box30328_17_gram201_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram201_run32.bind (run row30328Orientation.signs 31 0x856386535382653232a0637063b860b882b680b686738073a2538253a372a0726072b05282a072a063708230b3105310321063b8a8b731b7a2b5b1a58675))).map Grid.toRows)
private def box30328_17_gram201_run64 : Option (Grid 12) := box30328_17_gram201_run64Rows.map Grid.ofRows
private theorem box30328_17_gram201_run64_eq : (box30328_17_gram201_run32.bind (run row30328Orientation.signs 31 0x856386535382653232a0637063b860b882b680b686738073a2538253a372a0726072b05282a072a063708230b3105310321063b8a8b731b7a2b5b1a58675)) = box30328_17_gram201_run64 := by decide +kernel

private theorem box30328_17_gram201_run : box30328_17_gram199_right.bind (run row30328Orientation.signs 95 0x856386535382653232a0637063b860b882b680b686738073a2538253a372a0726072b05282a072a063708230b3105310321063b8a8b731b7a2b5b1a58675a17587658073a8536572a3726372a0726072b271b071a05187b071b065a072a0b3703170b310531053b7a2b572b5b1a571a5a1753172a0726072b052b271b071a051a1b071b0b3a072a0a3703270a0b772b571a5b0a5a172b052b271a051a1b071b072a0712072b5a0b571a5b0a5b052a051a1b0b2a0a0b5b0a5b052a0512150) = box30328_17_gram201_run64 :=
  run_from_eq row30328Orientation.signs 32 63 0x856386535382653232a0637063b860b882b680b686738073a2538253a372a0726072b05282a072a063708230b3105310321063b8a8b731b7a2b5b1a58675a17587658073a8536572a3726372a0726072b271b071a05187b071b065a072a0b3703170b310531053b7a2b572b5b1a571a5a1753172a0726072b052b271b071a051a1b071b0b3a072a0a3703270a0b772b571a5b0a5a172b052b271a051a1b071b072a0712072b5a0b571a5b0a5b052a051a1b0b2a0a0b5b0a5b052a0512150 box30328_17_gram201_run0_eq (run_from_eq row30328Orientation.signs 32 31 0x856386535382653232a0637063b860b882b680b686738073a2538253a372a0726072b05282a072a063708230b3105310321063b8a8b731b7a2b5b1a58675a17587658073a8536572a3726372a0726072b271b071a05187b071b065a072a0b3703170b310531053b7a2b572b5b1a571a5a1753172a0726072b052b271b071 box30328_17_gram201_run32_eq (box30328_17_gram201_run64_eq))

def box30328_17_gram201 : Tree 12 := .close 95 0x856386535382653232a0637063b860b882b680b686738073a2538253a372a0726072b05282a072a063708230b3105310321063b8a8b731b7a2b5b1a58675a17587658073a8536572a3726372a0726072b271b071a05187b071b065a072a0b3703170b310531053b7a2b572b5b1a571a5a1753172a0726072b052b271b071a051a1b071b0b3a072a0a3703270a0b772b571a5b0a5a172b052b271a051a1b071b072a0712072b5a0b571a5b0a5b052a051a1b0b2a0a0b5b0a5b052a0512150
private theorem box30328_17_gram201_checked : box30328_17_gram201.checkToFrom row30328Orientation.signs (fun _ => false) box30328_17_gram199_right = true :=
  Tree.checkToFrom_close_eq box30328_17_gram201_run (by decide +kernel)

def box30328_17_gram199 : Tree 12 := .split 0 0x0 0 5 (149506922515527) box30328_17_gram200 box30328_17_gram201
private theorem box30328_17_gram199_checked : box30328_17_gram199.checkToFrom row30328Orientation.signs (fun _ => false) box30328_17_gram198_left = true :=
  Tree.checkToFrom_split_eq box30328_17_gram199_run box30328_17_gram199_left_eq box30328_17_gram199_right_eq box30328_17_gram200_checked box30328_17_gram201_checked

private def box30328_17_gram202_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram198_right.bind (run row30328Orientation.signs 18 0x71a5a1b0b052b2a0b052b2a0b052b2a0a072b05272a0a07272a0a07272a0b0a5a0737230))).map Grid.toRows)
private def box30328_17_gram202_run0 : Option (Grid 12) := box30328_17_gram202_run0Rows.map Grid.ofRows
private theorem box30328_17_gram202_run0_eq : (box30328_17_gram198_right.bind (run row30328Orientation.signs 18 0x71a5a1b0b052b2a0b052b2a0b052b2a0a072b05272a0a07272a0a07272a0b0a5a0737230)) = box30328_17_gram202_run0 := by decide +kernel

private theorem box30328_17_gram202_run : box30328_17_gram198_right.bind (run row30328Orientation.signs 18 0x71a5a1b0b052b2a0b052b2a0b052b2a0a072b05272a0a07272a0a07272a0b0a5a0737230) = box30328_17_gram202_run0 :=
  box30328_17_gram202_run0_eq

private def box30328_17_gram202_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_17_gram202_run0 0 0 0 5 (149506922515527) false).map Grid.toRows)
private def box30328_17_gram202_left : Option (Grid 12) := box30328_17_gram202_leftRows.map Grid.ofRows
private theorem box30328_17_gram202_left_eq : splitChild? row30328Orientation.signs box30328_17_gram202_run0 0 0 0 5 (149506922515527) false = box30328_17_gram202_left := by decide +kernel

private def box30328_17_gram202_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_17_gram202_run0 0 0 0 5 (149506922515527) true).map Grid.toRows)
private def box30328_17_gram202_right : Option (Grid 12) := box30328_17_gram202_rightRows.map Grid.ofRows
private theorem box30328_17_gram202_right_eq : splitChild? row30328Orientation.signs box30328_17_gram202_run0 0 0 0 5 (149506922515527) true = box30328_17_gram202_right := by decide +kernel

private def box30328_17_gram203_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram202_left.bind (run row30328Orientation.signs 32 0x60b880b68673807360728762b07186a072a082b68673a853a2538253a672a37263b8a8b786738273807387536372b31053103210317072b571a5a1723172a0726072b052b271b071a05171b072a03270721072b5a0b571a5b0a5a172b052b271a051a1b072a071203120b0a5b052a0512150))).map Grid.toRows)
private def box30328_17_gram203_run0 : Option (Grid 12) := box30328_17_gram203_run0Rows.map Grid.ofRows
private theorem box30328_17_gram203_run0_eq : (box30328_17_gram202_left.bind (run row30328Orientation.signs 32 0x60b880b68673807360728762b07186a072a082b68673a853a2538253a672a37263b8a8b786738273807387536372b31053103210317072b571a5a1723172a0726072b052b271b071a05171b072a03270721072b5a0b571a5b0a5a172b052b271a051a1b072a071203120b0a5b052a0512150)) = box30328_17_gram203_run0 := by decide +kernel

private def box30328_17_gram203_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram203_run0.bind (run row30328Orientation.signs 25 0x60b880b68673807360728762b07186a072a082b68673a853a2538253a672a37263b8a8b786738273807387536372b3105310))).map Grid.toRows)
private def box30328_17_gram203_run32 : Option (Grid 12) := box30328_17_gram203_run32Rows.map Grid.ofRows
private theorem box30328_17_gram203_run32_eq : (box30328_17_gram203_run0.bind (run row30328Orientation.signs 25 0x60b880b68673807360728762b07186a072a082b68673a853a2538253a672a37263b8a8b786738273807387536372b3105310)) = box30328_17_gram203_run32 := by decide +kernel

private theorem box30328_17_gram203_run : box30328_17_gram202_left.bind (run row30328Orientation.signs 57 0x60b880b68673807360728762b07186a072a082b68673a853a2538253a672a37263b8a8b786738273807387536372b31053103210317072b571a5a1723172a0726072b052b271b071a05171b072a03270721072b5a0b571a5b0a5a172b052b271a051a1b072a071203120b0a5b052a0512150) = box30328_17_gram203_run32 :=
  run_from_eq row30328Orientation.signs 32 25 0x60b880b68673807360728762b07186a072a082b68673a853a2538253a672a37263b8a8b786738273807387536372b31053103210317072b571a5a1723172a0726072b052b271b071a05171b072a03270721072b5a0b571a5b0a5a172b052b271a051a1b072a071203120b0a5b052a0512150 box30328_17_gram203_run0_eq (box30328_17_gram203_run32_eq)

def box30328_17_gram203 : Tree 12 := .close 57 0x60b880b68673807360728762b07186a072a082b68673a853a2538253a672a37263b8a8b786738273807387536372b31053103210317072b571a5a1723172a0726072b052b271b071a05171b072a03270721072b5a0b571a5b0a5a172b052b271a051a1b072a071203120b0a5b052a0512150
private theorem box30328_17_gram203_checked : box30328_17_gram203.checkToFrom row30328Orientation.signs (fun _ => false) box30328_17_gram202_left = true :=
  Tree.checkToFrom_close_eq box30328_17_gram203_run (by decide +kernel)

private def box30328_17_gram204_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram202_right.bind (run row30328Orientation.signs 32 0x852082b6807386728762805286a082b6a0b5a8538253a672a372607272a08670a8b782738073875353103210317071a531726072b052a051a1b071b0b2a072a032a0a370712072b5a0b571a5b052a051a1b0b2a0a0b5b0a52150))).map Grid.toRows)
private def box30328_17_gram204_run0 : Option (Grid 12) := box30328_17_gram204_run0Rows.map Grid.ofRows
private theorem box30328_17_gram204_run0_eq : (box30328_17_gram202_right.bind (run row30328Orientation.signs 32 0x852082b6807386728762805286a082b6a0b5a8538253a672a372607272a08670a8b782738073875353103210317071a531726072b052a051a1b071b0b2a072a032a0a370712072b5a0b571a5b052a051a1b0b2a0a0b5b0a52150)) = box30328_17_gram204_run0 := by decide +kernel

private def box30328_17_gram204_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram204_run0.bind (run row30328Orientation.signs 13 0x852082b6807386728762805286a082b6a0b5a8538253a672a372))).map Grid.toRows)
private def box30328_17_gram204_run32 : Option (Grid 12) := box30328_17_gram204_run32Rows.map Grid.ofRows
private theorem box30328_17_gram204_run32_eq : (box30328_17_gram204_run0.bind (run row30328Orientation.signs 13 0x852082b6807386728762805286a082b6a0b5a8538253a672a372)) = box30328_17_gram204_run32 := by decide +kernel

private theorem box30328_17_gram204_run : box30328_17_gram202_right.bind (run row30328Orientation.signs 45 0x852082b6807386728762805286a082b6a0b5a8538253a672a372607272a08670a8b782738073875353103210317071a531726072b052a051a1b071b0b2a072a032a0a370712072b5a0b571a5b052a051a1b0b2a0a0b5b0a52150) = box30328_17_gram204_run32 :=
  run_from_eq row30328Orientation.signs 32 13 0x852082b6807386728762805286a082b6a0b5a8538253a672a372607272a08670a8b782738073875353103210317071a531726072b052a051a1b071b0b2a072a032a0a370712072b5a0b571a5b052a051a1b0b2a0a0b5b0a52150 box30328_17_gram204_run0_eq (box30328_17_gram204_run32_eq)

def box30328_17_gram204 : Tree 12 := .close 45 0x852082b6807386728762805286a082b6a0b5a8538253a672a372607272a08670a8b782738073875353103210317071a531726072b052a051a1b071b0b2a072a032a0a370712072b5a0b571a5b052a051a1b0b2a0a0b5b0a52150
private theorem box30328_17_gram204_checked : box30328_17_gram204.checkToFrom row30328Orientation.signs (fun _ => false) box30328_17_gram202_right = true :=
  Tree.checkToFrom_close_eq box30328_17_gram204_run (by decide +kernel)

def box30328_17_gram202 : Tree 12 := .split 18 0x71a5a1b0b052b2a0b052b2a0b052b2a0a072b05272a0a07272a0a07272a0b0a5a0737230 0 5 (149506922515527) box30328_17_gram203 box30328_17_gram204
private theorem box30328_17_gram202_checked : box30328_17_gram202.checkToFrom row30328Orientation.signs (fun _ => false) box30328_17_gram198_right = true :=
  Tree.checkToFrom_split_eq box30328_17_gram202_run box30328_17_gram202_left_eq box30328_17_gram202_right_eq box30328_17_gram203_checked box30328_17_gram204_checked

def box30328_17_gram198 : Tree 12 := .split 4 0x71a5a1b5b2a5ba75 0 7 (103422215487222) box30328_17_gram199 box30328_17_gram202
private theorem box30328_17_gram198_checked : box30328_17_gram198.checkToFrom row30328Orientation.signs (fun _ => false) box30328_17_gram197_left = true :=
  Tree.checkToFrom_split_eq box30328_17_gram198_run box30328_17_gram198_left_eq box30328_17_gram198_right_eq box30328_17_gram199_checked box30328_17_gram202_checked

private def box30328_17_gram205_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram197_right.bind (run row30328Orientation.signs 7 0xb05272a065a7b3a7a0b5b2a5ba75))).map Grid.toRows)
private def box30328_17_gram205_run0 : Option (Grid 12) := box30328_17_gram205_run0Rows.map Grid.ofRows
private theorem box30328_17_gram205_run0_eq : (box30328_17_gram197_right.bind (run row30328Orientation.signs 7 0xb05272a065a7b3a7a0b5b2a5ba75)) = box30328_17_gram205_run0 := by decide +kernel

private theorem box30328_17_gram205_run : box30328_17_gram197_right.bind (run row30328Orientation.signs 7 0xb05272a065a7b3a7a0b5b2a5ba75) = box30328_17_gram205_run0 :=
  box30328_17_gram205_run0_eq

private def box30328_17_gram205_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_17_gram205_run0 0 0 0 7 (103422215487222) false).map Grid.toRows)
private def box30328_17_gram205_left : Option (Grid 12) := box30328_17_gram205_leftRows.map Grid.ofRows
private theorem box30328_17_gram205_left_eq : splitChild? row30328Orientation.signs box30328_17_gram205_run0 0 0 0 7 (103422215487222) false = box30328_17_gram205_left := by decide +kernel

private def box30328_17_gram205_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_17_gram205_run0 0 0 0 7 (103422215487222) true).map Grid.toRows)
private def box30328_17_gram205_right : Option (Grid 12) := box30328_17_gram205_rightRows.map Grid.ofRows
private theorem box30328_17_gram205_right_eq : splitChild? row30328Orientation.signs box30328_17_gram205_run0 0 0 0 7 (103422215487222) true = box30328_17_gram205_right := by decide +kernel

private def box30328_17_gram206_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram205_left.bind (run row30328Orientation.signs 32 0x87535382857253728752873253a082a072a032a0a3705310a8b731b7a0b782b6a2b572b5b1a571a58675b275876580736572b052a05187b0a1b0b3a0b2a072a0a370b0a772b5b052a051b2a0a1207120a0b7b052b210b0a7))).map Grid.toRows)
private def box30328_17_gram206_run0 : Option (Grid 12) := box30328_17_gram206_run0Rows.map Grid.ofRows
private theorem box30328_17_gram206_run0_eq : (box30328_17_gram205_left.bind (run row30328Orientation.signs 32 0x87535382857253728752873253a082a072a032a0a3705310a8b731b7a0b782b6a2b572b5b1a571a58675b275876580736572b052a05187b0a1b0b3a0b2a072a0a370b0a772b5b052a051b2a0a1207120a0b7b052b210b0a7)) = box30328_17_gram206_run0 := by decide +kernel

private def box30328_17_gram206_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram206_run0.bind (run row30328Orientation.signs 12 0x87535382857253728752873253a082a072a032a0a3705310))).map Grid.toRows)
private def box30328_17_gram206_run32 : Option (Grid 12) := box30328_17_gram206_run32Rows.map Grid.ofRows
private theorem box30328_17_gram206_run32_eq : (box30328_17_gram206_run0.bind (run row30328Orientation.signs 12 0x87535382857253728752873253a082a072a032a0a3705310)) = box30328_17_gram206_run32 := by decide +kernel

private theorem box30328_17_gram206_run : box30328_17_gram205_left.bind (run row30328Orientation.signs 44 0x87535382857253728752873253a082a072a032a0a3705310a8b731b7a0b782b6a2b572b5b1a571a58675b275876580736572b052a05187b0a1b0b3a0b2a072a0a370b0a772b5b052a051b2a0a1207120a0b7b052b210b0a7) = box30328_17_gram206_run32 :=
  run_from_eq row30328Orientation.signs 32 12 0x87535382857253728752873253a082a072a032a0a3705310a8b731b7a0b782b6a2b572b5b1a571a58675b275876580736572b052a05187b0a1b0b3a0b2a072a0a370b0a772b5b052a051b2a0a1207120a0b7b052b210b0a7 box30328_17_gram206_run0_eq (box30328_17_gram206_run32_eq)

def box30328_17_gram206 : Tree 12 := .close 44 0x87535382857253728752873253a082a072a032a0a3705310a8b731b7a0b782b6a2b572b5b1a571a58675b275876580736572b052a05187b0a1b0b3a0b2a072a0a370b0a772b5b052a051b2a0a1207120a0b7b052b210b0a7
private theorem box30328_17_gram206_checked : box30328_17_gram206.checkToFrom row30328Orientation.signs (fun _ => false) box30328_17_gram205_left = true :=
  Tree.checkToFrom_close_eq box30328_17_gram206_run (by decide +kernel)

private def box30328_17_gram207_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram205_right.bind (run row30328Orientation.signs 32 0x765353828532653232a082508230531063b853a782b680b6a2b5b275807386536572a372537272a032a063703170b310531063b853b7a0b7a2b572b5b1a58675b275a17587656572a37231726072b052a051a1b071b0b3a0b2a072a032707120a0b772b5b1a571a5a372b052a051a1b0b2a03270a0b7b052b2a072a0a0b7b052b210b0a7a073637232707230))).map Grid.toRows)
private def box30328_17_gram207_run0 : Option (Grid 12) := box30328_17_gram207_run0Rows.map Grid.ofRows
private theorem box30328_17_gram207_run0_eq : (box30328_17_gram205_right.bind (run row30328Orientation.signs 32 0x765353828532653232a082508230531063b853a782b680b6a2b5b275807386536572a372537272a032a063703170b310531063b853b7a0b7a2b572b5b1a58675b275a17587656572a37231726072b052a051a1b071b0b3a0b2a072a032707120a0b772b5b1a571a5a372b052a051a1b0b2a03270a0b7b052b2a072a0a0b7b052b210b0a7a073637232707230)) = box30328_17_gram207_run0 := by decide +kernel

private def box30328_17_gram207_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram207_run0.bind (run row30328Orientation.signs 32 0x765353828532653232a082508230531063b853a782b680b6a2b5b275807386536572a372537272a032a063703170b310531063b853b7a0b7a2b572b5b1a58675b275a17587656572a3723172))).map Grid.toRows)
private def box30328_17_gram207_run32 : Option (Grid 12) := box30328_17_gram207_run32Rows.map Grid.ofRows
private theorem box30328_17_gram207_run32_eq : (box30328_17_gram207_run0.bind (run row30328Orientation.signs 32 0x765353828532653232a082508230531063b853a782b680b6a2b5b275807386536572a372537272a032a063703170b310531063b853b7a0b7a2b572b5b1a58675b275a17587656572a3723172)) = box30328_17_gram207_run32 := by decide +kernel

private def box30328_17_gram207_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram207_run32.bind (run row30328Orientation.signs 6 0x765353828532653232a08250))).map Grid.toRows)
private def box30328_17_gram207_run64 : Option (Grid 12) := box30328_17_gram207_run64Rows.map Grid.ofRows
private theorem box30328_17_gram207_run64_eq : (box30328_17_gram207_run32.bind (run row30328Orientation.signs 6 0x765353828532653232a08250)) = box30328_17_gram207_run64 := by decide +kernel

private theorem box30328_17_gram207_run : box30328_17_gram205_right.bind (run row30328Orientation.signs 70 0x765353828532653232a082508230531063b853a782b680b6a2b5b275807386536572a372537272a032a063703170b310531063b853b7a0b7a2b572b5b1a58675b275a17587656572a37231726072b052a051a1b071b0b3a0b2a072a032707120a0b772b5b1a571a5a372b052a051a1b0b2a03270a0b7b052b2a072a0a0b7b052b210b0a7a073637232707230) = box30328_17_gram207_run64 :=
  run_from_eq row30328Orientation.signs 32 38 0x765353828532653232a082508230531063b853a782b680b6a2b5b275807386536572a372537272a032a063703170b310531063b853b7a0b7a2b572b5b1a58675b275a17587656572a37231726072b052a051a1b071b0b3a0b2a072a032707120a0b772b5b1a571a5a372b052a051a1b0b2a03270a0b7b052b2a072a0a0b7b052b210b0a7a073637232707230 box30328_17_gram207_run0_eq (run_from_eq row30328Orientation.signs 32 6 0x765353828532653232a082508230531063b853a782b680b6a2b5b275807386536572a372537272a032a063703170b310531063b853b7a0b7a2b572b5b1a58675b275a17587656572a3723172 box30328_17_gram207_run32_eq (box30328_17_gram207_run64_eq))

def box30328_17_gram207 : Tree 12 := .close 70 0x765353828532653232a082508230531063b853a782b680b6a2b5b275807386536572a372537272a032a063703170b310531063b853b7a0b7a2b572b5b1a58675b275a17587656572a37231726072b052a051a1b071b0b3a0b2a072a032707120a0b772b5b1a571a5a372b052a051a1b0b2a03270a0b7b052b2a072a0a0b7b052b210b0a7a073637232707230
private theorem box30328_17_gram207_checked : box30328_17_gram207.checkToFrom row30328Orientation.signs (fun _ => false) box30328_17_gram205_right = true :=
  Tree.checkToFrom_close_eq box30328_17_gram207_run (by decide +kernel)

def box30328_17_gram205 : Tree 12 := .split 7 0xb05272a065a7b3a7a0b5b2a5ba75 0 7 (103422215487222) box30328_17_gram206 box30328_17_gram207
private theorem box30328_17_gram205_checked : box30328_17_gram205.checkToFrom row30328Orientation.signs (fun _ => false) box30328_17_gram197_right = true :=
  Tree.checkToFrom_split_eq box30328_17_gram205_run box30328_17_gram205_left_eq box30328_17_gram205_right_eq box30328_17_gram206_checked box30328_17_gram207_checked

def box30328_17_gram197 : Tree 12 := .split 1 0x2150 5 7 (-142641634079700) box30328_17_gram198 box30328_17_gram205
private theorem box30328_17_gram197_checked : box30328_17_gram197.checkToFrom row30328Orientation.signs (fun _ => false) box30328_17_gram191_right = true :=
  Tree.checkToFrom_split_eq box30328_17_gram197_run box30328_17_gram197_left_eq box30328_17_gram197_right_eq box30328_17_gram198_checked box30328_17_gram205_checked

def box30328_17_gram191 : Tree 12 := .split 3 0xa07380737230 0 5 (137985745758451) box30328_17_gram192 box30328_17_gram197
private theorem box30328_17_gram191_checked : box30328_17_gram191.checkToFrom row30328Orientation.signs (fun _ => false) box30328_17_gram183_right = true :=
  Tree.checkToFrom_split_eq box30328_17_gram191_run box30328_17_gram191_left_eq box30328_17_gram191_right_eq box30328_17_gram192_checked box30328_17_gram197_checked

def box30328_17_gram183 : Tree 12 := .split 0 0x0 0 7 (91901038730146) box30328_17_gram184 box30328_17_gram191
theorem box30328_17_gram183_checked : box30328_17_gram183.checkToFrom row30328Orientation.signs (fun _ => false) box30328_17_gram123_right = true :=
  Tree.checkToFrom_split_eq box30328_17_gram183_run box30328_17_gram183_left_eq box30328_17_gram183_right_eq box30328_17_gram184_checked box30328_17_gram191_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
