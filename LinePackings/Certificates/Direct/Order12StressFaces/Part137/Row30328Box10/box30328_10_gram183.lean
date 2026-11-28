module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box10.Bounds

/-! # Gram checks for row 30328 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_10_gram183_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram182_left.bind (run row30328Orientation.signs 2 0xb2a5ba75))).map Grid.toRows)
private def box30328_10_gram183_run0 : Option (Grid 12) := box30328_10_gram183_run0Rows.map Grid.ofRows
private theorem box30328_10_gram183_run0_eq : (box30328_10_gram182_left.bind (run row30328Orientation.signs 2 0xb2a5ba75)) = box30328_10_gram183_run0 := by decide +kernel

private theorem box30328_10_gram183_run : box30328_10_gram182_left.bind (run row30328Orientation.signs 2 0xb2a5ba75) = box30328_10_gram183_run0 :=
  box30328_10_gram183_run0_eq

private def box30328_10_gram183_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_10_gram183_run0 0 0 0 5 (182465252328023) false).map Grid.toRows)
private def box30328_10_gram183_left : Option (Grid 12) := box30328_10_gram183_leftRows.map Grid.ofRows
private theorem box30328_10_gram183_left_eq : splitChild? row30328Orientation.signs box30328_10_gram183_run0 0 0 0 5 (182465252328023) false = box30328_10_gram183_left := by decide +kernel

private def box30328_10_gram183_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_10_gram183_run0 0 0 0 5 (182465252328023) true).map Grid.toRows)
private def box30328_10_gram183_right : Option (Grid 12) := box30328_10_gram183_rightRows.map Grid.ofRows
private theorem box30328_10_gram183_right_eq : splitChild? row30328Orientation.signs box30328_10_gram183_run0 0 0 0 5 (182465252328023) true = box30328_10_gram183_right := by decide +kernel

private def box30328_10_gram184_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram183_left.bind (run row30328Orientation.signs 2 0x61202150))).map Grid.toRows)
private def box30328_10_gram184_run0 : Option (Grid 12) := box30328_10_gram184_run0Rows.map Grid.ofRows
private theorem box30328_10_gram184_run0_eq : (box30328_10_gram183_left.bind (run row30328Orientation.signs 2 0x61202150)) = box30328_10_gram184_run0 := by decide +kernel

private theorem box30328_10_gram184_run : box30328_10_gram183_left.bind (run row30328Orientation.signs 2 0x61202150) = box30328_10_gram184_run0 :=
  box30328_10_gram184_run0_eq

private def box30328_10_gram184_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_10_gram184_run0 0 0 0 7 (89047139133544) false).map Grid.toRows)
private def box30328_10_gram184_left : Option (Grid 12) := box30328_10_gram184_leftRows.map Grid.ofRows
private theorem box30328_10_gram184_left_eq : splitChild? row30328Orientation.signs box30328_10_gram184_run0 0 0 0 7 (89047139133544) false = box30328_10_gram184_left := by decide +kernel

private def box30328_10_gram184_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_10_gram184_run0 0 0 0 7 (89047139133544) true).map Grid.toRows)
private def box30328_10_gram184_right : Option (Grid 12) := box30328_10_gram184_rightRows.map Grid.ofRows
private theorem box30328_10_gram184_right_eq : splitChild? row30328Orientation.signs box30328_10_gram184_run0 0 0 0 7 (89047139133544) true = box30328_10_gram184_right := by decide +kernel

private theorem box30328_10_gram185_run : box30328_10_gram184_left.bind (run row30328Orientation.signs 0 0x0) = box30328_10_gram184_left :=
  run_from_zero row30328Orientation.signs 0 box30328_10_gram184_left

private def box30328_10_gram185_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_10_gram184_left 0 0 5 7 (-183565563210422) false).map Grid.toRows)
private def box30328_10_gram185_left : Option (Grid 12) := box30328_10_gram185_leftRows.map Grid.ofRows
private theorem box30328_10_gram185_left_eq : splitChild? row30328Orientation.signs box30328_10_gram184_left 0 0 5 7 (-183565563210422) false = box30328_10_gram185_left := by decide +kernel

private def box30328_10_gram185_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_10_gram184_left 0 0 5 7 (-183565563210422) true).map Grid.toRows)
private def box30328_10_gram185_right : Option (Grid 12) := box30328_10_gram185_rightRows.map Grid.ofRows
private theorem box30328_10_gram185_right_eq : splitChild? row30328Orientation.signs box30328_10_gram184_left 0 0 5 7 (-183565563210422) true = box30328_10_gram185_right := by decide +kernel

private def box30328_10_gram186_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram185_left.bind (run row30328Orientation.signs 20 0xa0b5b0a5b052a051a1b0b2a072b5a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b5b2a5ba75))).map Grid.toRows)
private def box30328_10_gram186_run0 : Option (Grid 12) := box30328_10_gram186_run0Rows.map Grid.ofRows
private theorem box30328_10_gram186_run0_eq : (box30328_10_gram185_left.bind (run row30328Orientation.signs 20 0xa0b5b0a5b052a051a1b0b2a072b5a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b5b2a5ba75)) = box30328_10_gram186_run0 := by decide +kernel

private theorem box30328_10_gram186_run : box30328_10_gram185_left.bind (run row30328Orientation.signs 20 0xa0b5b0a5b052a051a1b0b2a072b5a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b5b2a5ba75) = box30328_10_gram186_run0 :=
  box30328_10_gram186_run0_eq

private def box30328_10_gram186_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_10_gram186_run0 0 0 0 5 (170787988178713) false).map Grid.toRows)
private def box30328_10_gram186_left : Option (Grid 12) := box30328_10_gram186_leftRows.map Grid.ofRows
private theorem box30328_10_gram186_left_eq : splitChild? row30328Orientation.signs box30328_10_gram186_run0 0 0 0 5 (170787988178713) false = box30328_10_gram186_left := by decide +kernel

private def box30328_10_gram186_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_10_gram186_run0 0 0 0 5 (170787988178713) true).map Grid.toRows)
private def box30328_10_gram186_right : Option (Grid 12) := box30328_10_gram186_rightRows.map Grid.ofRows
private theorem box30328_10_gram186_right_eq : splitChild? row30328Orientation.signs box30328_10_gram186_run0 0 0 0 5 (170787988178713) true = box30328_10_gram186_right := by decide +kernel

private def box30328_10_gram187_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram186_left.bind (run row30328Orientation.signs 32 0x918498728172873282b691768653825365b297a2b2a032a086ba61a953b792a6a853a25363a2a37263729172617282a072a032a0b370531053b7a2b582b5a0b58073a853875397a2a372b052a051ba21a6b0a1b0b2a032a0b37031705310a8b753b731b792a6a2b5a0b5b1a5b0a5a3726072b052a051ba21a6b0a1b071b0b3a0b2a072a032a0a370a0b571a5b0a56072b052a051ba21a1b0b2a02150))).map Grid.toRows)
private def box30328_10_gram187_run0 : Option (Grid 12) := box30328_10_gram187_run0Rows.map Grid.ofRows
private theorem box30328_10_gram187_run0_eq : (box30328_10_gram186_left.bind (run row30328Orientation.signs 32 0x918498728172873282b691768653825365b297a2b2a032a086ba61a953b792a6a853a25363a2a37263729172617282a072a032a0b370531053b7a2b582b5a0b58073a853875397a2a372b052a051ba21a6b0a1b0b2a032a0b37031705310a8b753b731b792a6a2b5a0b5b1a5b0a5a3726072b052a051ba21a6b0a1b071b0b3a0b2a072a032a0a370a0b571a5b0a56072b052a051ba21a1b0b2a02150)) = box30328_10_gram187_run0 := by decide +kernel

private def box30328_10_gram187_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram187_run0.bind (run row30328Orientation.signs 32 0x918498728172873282b691768653825365b297a2b2a032a086ba61a953b792a6a853a25363a2a37263729172617282a072a032a0b370531053b7a2b582b5a0b58073a853875397a2a372b052a051ba21a6b0a1b0b2a032a0b3703170))).map Grid.toRows)
private def box30328_10_gram187_run32 : Option (Grid 12) := box30328_10_gram187_run32Rows.map Grid.ofRows
private theorem box30328_10_gram187_run32_eq : (box30328_10_gram187_run0.bind (run row30328Orientation.signs 32 0x918498728172873282b691768653825365b297a2b2a032a086ba61a953b792a6a853a25363a2a37263729172617282a072a032a0b370531053b7a2b582b5a0b58073a853875397a2a372b052a051ba21a6b0a1b0b2a032a0b3703170)) = box30328_10_gram187_run32 := by decide +kernel

private def box30328_10_gram187_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram187_run32.bind (run row30328Orientation.signs 14 0x918498728172873282b691768653825365b297a2b2a032a086ba61a9))).map Grid.toRows)
private def box30328_10_gram187_run64 : Option (Grid 12) := box30328_10_gram187_run64Rows.map Grid.ofRows
private theorem box30328_10_gram187_run64_eq : (box30328_10_gram187_run32.bind (run row30328Orientation.signs 14 0x918498728172873282b691768653825365b297a2b2a032a086ba61a9)) = box30328_10_gram187_run64 := by decide +kernel

private theorem box30328_10_gram187_run : box30328_10_gram186_left.bind (run row30328Orientation.signs 78 0x918498728172873282b691768653825365b297a2b2a032a086ba61a953b792a6a853a25363a2a37263729172617282a072a032a0b370531053b7a2b582b5a0b58073a853875397a2a372b052a051ba21a6b0a1b0b2a032a0b37031705310a8b753b731b792a6a2b5a0b5b1a5b0a5a3726072b052a051ba21a6b0a1b071b0b3a0b2a072a032a0a370a0b571a5b0a56072b052a051ba21a1b0b2a02150) = box30328_10_gram187_run64 :=
  run_from_eq row30328Orientation.signs 32 46 0x918498728172873282b691768653825365b297a2b2a032a086ba61a953b792a6a853a25363a2a37263729172617282a072a032a0b370531053b7a2b582b5a0b58073a853875397a2a372b052a051ba21a6b0a1b0b2a032a0b37031705310a8b753b731b792a6a2b5a0b5b1a5b0a5a3726072b052a051ba21a6b0a1b071b0b3a0b2a072a032a0a370a0b571a5b0a56072b052a051ba21a1b0b2a02150 box30328_10_gram187_run0_eq (run_from_eq row30328Orientation.signs 32 14 0x918498728172873282b691768653825365b297a2b2a032a086ba61a953b792a6a853a25363a2a37263729172617282a072a032a0b370531053b7a2b582b5a0b58073a853875397a2a372b052a051ba21a6b0a1b0b2a032a0b3703170 box30328_10_gram187_run32_eq (box30328_10_gram187_run64_eq))

def box30328_10_gram187 : Tree 12 := .close 78 0x918498728172873282b691768653825365b297a2b2a032a086ba61a953b792a6a853a25363a2a37263729172617282a072a032a0b370531053b7a2b582b5a0b58073a853875397a2a372b052a051ba21a6b0a1b0b2a032a0b37031705310a8b753b731b792a6a2b5a0b5b1a5b0a5a3726072b052a051ba21a6b0a1b071b0b3a0b2a072a032a0a370a0b571a5b0a56072b052a051ba21a1b0b2a02150
private theorem box30328_10_gram187_checked : box30328_10_gram187.checkToFrom row30328Orientation.signs (fun _ => false) box30328_10_gram186_left = true :=
  Tree.checkToFrom_close_eq box30328_10_gram187_run (by decide +kernel)

private def box30328_10_gram188_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram186_right.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_10_gram188_run0 : Option (Grid 12) := box30328_10_gram188_run0Rows.map Grid.ofRows
private theorem box30328_10_gram188_run0_eq : (box30328_10_gram186_right.bind (run row30328Orientation.signs 1 0x7150)) = box30328_10_gram188_run0 := by decide +kernel

private theorem box30328_10_gram188_run : box30328_10_gram186_right.bind (run row30328Orientation.signs 1 0x7150) = box30328_10_gram188_run0 :=
  box30328_10_gram188_run0_eq

def box30328_10_gram188 : Tree 12 := .close 1 0x7150
private theorem box30328_10_gram188_checked : box30328_10_gram188.checkToFrom row30328Orientation.signs (fun _ => false) box30328_10_gram186_right = true :=
  Tree.checkToFrom_close_eq box30328_10_gram188_run (by decide +kernel)

def box30328_10_gram186 : Tree 12 := .split 20 0xa0b5b0a5b052a051a1b0b2a072b5a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b5b2a5ba75 0 5 (170787988178713) box30328_10_gram187 box30328_10_gram188
private theorem box30328_10_gram186_checked : box30328_10_gram186.checkToFrom row30328Orientation.signs (fun _ => false) box30328_10_gram185_left = true :=
  Tree.checkToFrom_split_eq box30328_10_gram186_run box30328_10_gram186_left_eq box30328_10_gram186_right_eq box30328_10_gram187_checked box30328_10_gram188_checked

private def box30328_10_gram189_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram185_right.bind (run row30328Orientation.signs 32 0x82b6865397a2867263b882b692a686738253a672a37282a072a032a063b8a8b753b7867382738073a853875363706520b31053103170a3723172a0726072b071a051a6b0a1b071b072a032a0a372a0726072b052b071a051a1b071b0b2a072a032a0a372a072b052b071a051a1b071b03270b2a072a072b571a5b0a56372a072b052a051a1b0b2a072a0327072b5a0b5b0a5b052a051a1b0b2a072a0a0b5b0a5b052a051a1b5b2a5ba75))).map Grid.toRows)
private def box30328_10_gram189_run0 : Option (Grid 12) := box30328_10_gram189_run0Rows.map Grid.ofRows
private theorem box30328_10_gram189_run0_eq : (box30328_10_gram185_right.bind (run row30328Orientation.signs 32 0x82b6865397a2867263b882b692a686738253a672a37282a072a032a063b8a8b753b7867382738073a853875363706520b31053103170a3723172a0726072b071a051a6b0a1b071b072a032a0a372a0726072b052b071a051a1b071b0b2a072a032a0a372a072b052b071a051a1b071b03270b2a072a072b571a5b0a56372a072b052a051a1b0b2a072a0327072b5a0b5b0a5b052a051a1b0b2a072a0a0b5b0a5b052a051a1b5b2a5ba75)) = box30328_10_gram189_run0 := by decide +kernel

private def box30328_10_gram189_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram189_run0.bind (run row30328Orientation.signs 32 0x82b6865397a2867263b882b692a686738253a672a37282a072a032a063b8a8b753b7867382738073a853875363706520b31053103170a3723172a0726072b071a051a6b0a1b071b072a032a0a372a0726072b052b071a051a1b071b0b2a072a032a0a372a072b052b071))).map Grid.toRows)
private def box30328_10_gram189_run32 : Option (Grid 12) := box30328_10_gram189_run32Rows.map Grid.ofRows
private theorem box30328_10_gram189_run32_eq : (box30328_10_gram189_run0.bind (run row30328Orientation.signs 32 0x82b6865397a2867263b882b692a686738253a672a37282a072a032a063b8a8b753b7867382738073a853875363706520b31053103170a3723172a0726072b071a051a6b0a1b071b072a032a0a372a0726072b052b071a051a1b071b0b2a072a032a0a372a072b052b071)) = box30328_10_gram189_run32 := by decide +kernel

private def box30328_10_gram189_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram189_run32.bind (run row30328Orientation.signs 21 0x82b6865397a2867263b882b692a686738253a672a37282a072a032a063b8a8b753b7867382738073a853))).map Grid.toRows)
private def box30328_10_gram189_run64 : Option (Grid 12) := box30328_10_gram189_run64Rows.map Grid.ofRows
private theorem box30328_10_gram189_run64_eq : (box30328_10_gram189_run32.bind (run row30328Orientation.signs 21 0x82b6865397a2867263b882b692a686738253a672a37282a072a032a063b8a8b753b7867382738073a853)) = box30328_10_gram189_run64 := by decide +kernel

private theorem box30328_10_gram189_run : box30328_10_gram185_right.bind (run row30328Orientation.signs 85 0x82b6865397a2867263b882b692a686738253a672a37282a072a032a063b8a8b753b7867382738073a853875363706520b31053103170a3723172a0726072b071a051a6b0a1b071b072a032a0a372a0726072b052b071a051a1b071b0b2a072a032a0a372a072b052b071a051a1b071b03270b2a072a072b571a5b0a56372a072b052a051a1b0b2a072a0327072b5a0b5b0a5b052a051a1b0b2a072a0a0b5b0a5b052a051a1b5b2a5ba75) = box30328_10_gram189_run64 :=
  run_from_eq row30328Orientation.signs 32 53 0x82b6865397a2867263b882b692a686738253a672a37282a072a032a063b8a8b753b7867382738073a853875363706520b31053103170a3723172a0726072b071a051a6b0a1b071b072a032a0a372a0726072b052b071a051a1b071b0b2a072a032a0a372a072b052b071a051a1b071b03270b2a072a072b571a5b0a56372a072b052a051a1b0b2a072a0327072b5a0b5b0a5b052a051a1b0b2a072a0a0b5b0a5b052a051a1b5b2a5ba75 box30328_10_gram189_run0_eq (run_from_eq row30328Orientation.signs 32 21 0x82b6865397a2867263b882b692a686738253a672a37282a072a032a063b8a8b753b7867382738073a853875363706520b31053103170a3723172a0726072b071a051a6b0a1b071b072a032a0a372a0726072b052b071a051a1b071b0b2a072a032a0a372a072b052b071 box30328_10_gram189_run32_eq (box30328_10_gram189_run64_eq))

private def box30328_10_gram189_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_10_gram189_run64 0 0 0 5 (170787988178713) false).map Grid.toRows)
private def box30328_10_gram189_left : Option (Grid 12) := box30328_10_gram189_leftRows.map Grid.ofRows
private theorem box30328_10_gram189_left_eq : splitChild? row30328Orientation.signs box30328_10_gram189_run64 0 0 0 5 (170787988178713) false = box30328_10_gram189_left := by decide +kernel

private def box30328_10_gram189_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_10_gram189_run64 0 0 0 5 (170787988178713) true).map Grid.toRows)
private def box30328_10_gram189_right : Option (Grid 12) := box30328_10_gram189_rightRows.map Grid.ofRows
private theorem box30328_10_gram189_right_eq : splitChild? row30328Orientation.signs box30328_10_gram189_run64 0 0 0 5 (170787988178713) true = box30328_10_gram189_right := by decide +kernel

private def box30328_10_gram190_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram189_left.bind (run row30328Orientation.signs 10 0x61a9918498729172817261728732a6b032a02150))).map Grid.toRows)
private def box30328_10_gram190_run0 : Option (Grid 12) := box30328_10_gram190_run0Rows.map Grid.ofRows
private theorem box30328_10_gram190_run0_eq : (box30328_10_gram189_left.bind (run row30328Orientation.signs 10 0x61a9918498729172817261728732a6b032a02150)) = box30328_10_gram190_run0 := by decide +kernel

private theorem box30328_10_gram190_run : box30328_10_gram189_left.bind (run row30328Orientation.signs 10 0x61a9918498729172817261728732a6b032a02150) = box30328_10_gram190_run0 :=
  box30328_10_gram190_run0_eq

def box30328_10_gram190 : Tree 12 := .close 10 0x61a9918498729172817261728732a6b032a02150
private theorem box30328_10_gram190_checked : box30328_10_gram190.checkToFrom row30328Orientation.signs (fun _ => false) box30328_10_gram189_left = true :=
  Tree.checkToFrom_close_eq box30328_10_gram190_run (by decide +kernel)

private def box30328_10_gram191_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram189_right.bind (run row30328Orientation.signs 9 0x61a991849872917281726172873232a02150))).map Grid.toRows)
private def box30328_10_gram191_run0 : Option (Grid 12) := box30328_10_gram191_run0Rows.map Grid.ofRows
private theorem box30328_10_gram191_run0_eq : (box30328_10_gram189_right.bind (run row30328Orientation.signs 9 0x61a991849872917281726172873232a02150)) = box30328_10_gram191_run0 := by decide +kernel

private theorem box30328_10_gram191_run : box30328_10_gram189_right.bind (run row30328Orientation.signs 9 0x61a991849872917281726172873232a02150) = box30328_10_gram191_run0 :=
  box30328_10_gram191_run0_eq

def box30328_10_gram191 : Tree 12 := .close 9 0x61a991849872917281726172873232a02150
private theorem box30328_10_gram191_checked : box30328_10_gram191.checkToFrom row30328Orientation.signs (fun _ => false) box30328_10_gram189_right = true :=
  Tree.checkToFrom_close_eq box30328_10_gram191_run (by decide +kernel)

def box30328_10_gram189 : Tree 12 := .split 85 0x82b6865397a2867263b882b692a686738253a672a37282a072a032a063b8a8b753b7867382738073a853875363706520b31053103170a3723172a0726072b071a051a6b0a1b071b072a032a0a372a0726072b052b071a051a1b071b0b2a072a032a0a372a072b052b071a051a1b071b03270b2a072a072b571a5b0a56372a072b052a051a1b0b2a072a0327072b5a0b5b0a5b052a051a1b0b2a072a0a0b5b0a5b052a051a1b5b2a5ba75 0 5 (170787988178713) box30328_10_gram190 box30328_10_gram191
private theorem box30328_10_gram189_checked : box30328_10_gram189.checkToFrom row30328Orientation.signs (fun _ => false) box30328_10_gram185_right = true :=
  Tree.checkToFrom_split_eq box30328_10_gram189_run box30328_10_gram189_left_eq box30328_10_gram189_right_eq box30328_10_gram190_checked box30328_10_gram191_checked

def box30328_10_gram185 : Tree 12 := .split 0 0x0 5 7 (-183565563210422) box30328_10_gram186 box30328_10_gram189
private theorem box30328_10_gram185_checked : box30328_10_gram185.checkToFrom row30328Orientation.signs (fun _ => false) box30328_10_gram184_left = true :=
  Tree.checkToFrom_split_eq box30328_10_gram185_run box30328_10_gram185_left_eq box30328_10_gram185_right_eq box30328_10_gram186_checked box30328_10_gram189_checked

private theorem box30328_10_gram192_run : box30328_10_gram184_right.bind (run row30328Orientation.signs 0 0x0) = box30328_10_gram184_right :=
  run_from_zero row30328Orientation.signs 0 box30328_10_gram184_right

private def box30328_10_gram192_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_10_gram184_right 0 0 5 7 (-183565563210422) false).map Grid.toRows)
private def box30328_10_gram192_left : Option (Grid 12) := box30328_10_gram192_leftRows.map Grid.ofRows
private theorem box30328_10_gram192_left_eq : splitChild? row30328Orientation.signs box30328_10_gram184_right 0 0 5 7 (-183565563210422) false = box30328_10_gram192_left := by decide +kernel

private def box30328_10_gram192_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_10_gram184_right 0 0 5 7 (-183565563210422) true).map Grid.toRows)
private def box30328_10_gram192_right : Option (Grid 12) := box30328_10_gram192_rightRows.map Grid.ofRows
private theorem box30328_10_gram192_right_eq : splitChild? row30328Orientation.signs box30328_10_gram184_right 0 0 5 7 (-183565563210422) true = box30328_10_gram192_right := by decide +kernel

private def box30328_10_gram193_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram192_left.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_10_gram193_run0 : Option (Grid 12) := box30328_10_gram193_run0Rows.map Grid.ofRows
private theorem box30328_10_gram193_run0_eq : (box30328_10_gram192_left.bind (run row30328Orientation.signs 1 0x7150)) = box30328_10_gram193_run0 := by decide +kernel

private theorem box30328_10_gram193_run : box30328_10_gram192_left.bind (run row30328Orientation.signs 1 0x7150) = box30328_10_gram193_run0 :=
  box30328_10_gram193_run0_eq

def box30328_10_gram193 : Tree 12 := .close 1 0x7150
private theorem box30328_10_gram193_checked : box30328_10_gram193.checkToFrom row30328Orientation.signs (fun _ => false) box30328_10_gram192_left = true :=
  Tree.checkToFrom_close_eq box30328_10_gram193_run (by decide +kernel)

private def box30328_10_gram194_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram192_right.bind (run row30328Orientation.signs 23 0x72b5a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052b2a0a0b5b052a051a1b5b0a5ba75))).map Grid.toRows)
private def box30328_10_gram194_run0 : Option (Grid 12) := box30328_10_gram194_run0Rows.map Grid.ofRows
private theorem box30328_10_gram194_run0_eq : (box30328_10_gram192_right.bind (run row30328Orientation.signs 23 0x72b5a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052b2a0a0b5b052a051a1b5b0a5ba75)) = box30328_10_gram194_run0 := by decide +kernel

private theorem box30328_10_gram194_run : box30328_10_gram192_right.bind (run row30328Orientation.signs 23 0x72b5a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052b2a0a0b5b052a051a1b5b0a5ba75) = box30328_10_gram194_run0 :=
  box30328_10_gram194_run0_eq

private def box30328_10_gram194_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_10_gram194_run0 0 0 0 5 (170787988178713) false).map Grid.toRows)
private def box30328_10_gram194_left : Option (Grid 12) := box30328_10_gram194_leftRows.map Grid.ofRows
private theorem box30328_10_gram194_left_eq : splitChild? row30328Orientation.signs box30328_10_gram194_run0 0 0 0 5 (170787988178713) false = box30328_10_gram194_left := by decide +kernel

private def box30328_10_gram194_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_10_gram194_run0 0 0 0 5 (170787988178713) true).map Grid.toRows)
private def box30328_10_gram194_right : Option (Grid 12) := box30328_10_gram194_rightRows.map Grid.ofRows
private theorem box30328_10_gram194_right_eq : splitChild? row30328Orientation.signs box30328_10_gram194_run0 0 0 0 5 (170787988178713) true = box30328_10_gram194_right := by decide +kernel

private def box30328_10_gram195_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram194_left.bind (run row30328Orientation.signs 32 0x8532852082b68073865387628052653232a063b882b6825365b2a37286a0b2a032a072b5a0b5b0a582738073a8538753a672a37263726072b052a051a1b0b2a032a05310a8b753b7a37232a0b370317072b5a0b571a5b0a5a3723172b052a051ba2187b0a1b0b3a0b2a032a072b5a0b571a5b0a5a372b052a051a1b0b2a072a032a0a370a0b5b0a5b052a051a1b0b2a02150))).map Grid.toRows)
private def box30328_10_gram195_run0 : Option (Grid 12) := box30328_10_gram195_run0Rows.map Grid.ofRows
private theorem box30328_10_gram195_run0_eq : (box30328_10_gram194_left.bind (run row30328Orientation.signs 32 0x8532852082b68073865387628052653232a063b882b6825365b2a37286a0b2a032a072b5a0b5b0a582738073a8538753a672a37263726072b052a051a1b0b2a032a05310a8b753b7a37232a0b370317072b5a0b571a5b0a5a3723172b052a051ba2187b0a1b0b3a0b2a032a072b5a0b571a5b0a5a372b052a051a1b0b2a072a032a0a370a0b5b0a5b052a051a1b0b2a02150)) = box30328_10_gram195_run0 := by decide +kernel

private def box30328_10_gram195_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram195_run0.bind (run row30328Orientation.signs 32 0x8532852082b68073865387628052653232a063b882b6825365b2a37286a0b2a032a072b5a0b5b0a582738073a8538753a672a37263726072b052a051a1b0b2a032a05310a8b753b7a37232a0b370317072b5))).map Grid.toRows)
private def box30328_10_gram195_run32 : Option (Grid 12) := box30328_10_gram195_run32Rows.map Grid.ofRows
private theorem box30328_10_gram195_run32_eq : (box30328_10_gram195_run0.bind (run row30328Orientation.signs 32 0x8532852082b68073865387628052653232a063b882b6825365b2a37286a0b2a032a072b5a0b5b0a582738073a8538753a672a37263726072b052a051a1b0b2a032a05310a8b753b7a37232a0b370317072b5)) = box30328_10_gram195_run32 := by decide +kernel

private def box30328_10_gram195_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram195_run32.bind (run row30328Orientation.signs 9 0x8532852082b68073865387628052653232a0))).map Grid.toRows)
private def box30328_10_gram195_run64 : Option (Grid 12) := box30328_10_gram195_run64Rows.map Grid.ofRows
private theorem box30328_10_gram195_run64_eq : (box30328_10_gram195_run32.bind (run row30328Orientation.signs 9 0x8532852082b68073865387628052653232a0)) = box30328_10_gram195_run64 := by decide +kernel

private theorem box30328_10_gram195_run : box30328_10_gram194_left.bind (run row30328Orientation.signs 73 0x8532852082b68073865387628052653232a063b882b6825365b2a37286a0b2a032a072b5a0b5b0a582738073a8538753a672a37263726072b052a051a1b0b2a032a05310a8b753b7a37232a0b370317072b5a0b571a5b0a5a3723172b052a051ba2187b0a1b0b3a0b2a032a072b5a0b571a5b0a5a372b052a051a1b0b2a072a032a0a370a0b5b0a5b052a051a1b0b2a02150) = box30328_10_gram195_run64 :=
  run_from_eq row30328Orientation.signs 32 41 0x8532852082b68073865387628052653232a063b882b6825365b2a37286a0b2a032a072b5a0b5b0a582738073a8538753a672a37263726072b052a051a1b0b2a032a05310a8b753b7a37232a0b370317072b5a0b571a5b0a5a3723172b052a051ba2187b0a1b0b3a0b2a032a072b5a0b571a5b0a5a372b052a051a1b0b2a072a032a0a370a0b5b0a5b052a051a1b0b2a02150 box30328_10_gram195_run0_eq (run_from_eq row30328Orientation.signs 32 9 0x8532852082b68073865387628052653232a063b882b6825365b2a37286a0b2a032a072b5a0b5b0a582738073a8538753a672a37263726072b052a051a1b0b2a032a05310a8b753b7a37232a0b370317072b5 box30328_10_gram195_run32_eq (box30328_10_gram195_run64_eq))

def box30328_10_gram195 : Tree 12 := .close 73 0x8532852082b68073865387628052653232a063b882b6825365b2a37286a0b2a032a072b5a0b5b0a582738073a8538753a672a37263726072b052a051a1b0b2a032a05310a8b753b7a37232a0b370317072b5a0b571a5b0a5a3723172b052a051ba2187b0a1b0b3a0b2a032a072b5a0b571a5b0a5a372b052a051a1b0b2a072a032a0a370a0b5b0a5b052a051a1b0b2a02150
private theorem box30328_10_gram195_checked : box30328_10_gram195.checkToFrom row30328Orientation.signs (fun _ => false) box30328_10_gram194_left = true :=
  Tree.checkToFrom_close_eq box30328_10_gram195_run (by decide +kernel)

private def box30328_10_gram196_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram194_right.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_10_gram196_run0 : Option (Grid 12) := box30328_10_gram196_run0Rows.map Grid.ofRows
private theorem box30328_10_gram196_run0_eq : (box30328_10_gram194_right.bind (run row30328Orientation.signs 1 0x7150)) = box30328_10_gram196_run0 := by decide +kernel

private theorem box30328_10_gram196_run : box30328_10_gram194_right.bind (run row30328Orientation.signs 1 0x7150) = box30328_10_gram196_run0 :=
  box30328_10_gram196_run0_eq

def box30328_10_gram196 : Tree 12 := .close 1 0x7150
private theorem box30328_10_gram196_checked : box30328_10_gram196.checkToFrom row30328Orientation.signs (fun _ => false) box30328_10_gram194_right = true :=
  Tree.checkToFrom_close_eq box30328_10_gram196_run (by decide +kernel)

def box30328_10_gram194 : Tree 12 := .split 23 0x72b5a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052b2a0a0b5b052a051a1b5b0a5ba75 0 5 (170787988178713) box30328_10_gram195 box30328_10_gram196
private theorem box30328_10_gram194_checked : box30328_10_gram194.checkToFrom row30328Orientation.signs (fun _ => false) box30328_10_gram192_right = true :=
  Tree.checkToFrom_split_eq box30328_10_gram194_run box30328_10_gram194_left_eq box30328_10_gram194_right_eq box30328_10_gram195_checked box30328_10_gram196_checked

def box30328_10_gram192 : Tree 12 := .split 0 0x0 5 7 (-183565563210422) box30328_10_gram193 box30328_10_gram194
private theorem box30328_10_gram192_checked : box30328_10_gram192.checkToFrom row30328Orientation.signs (fun _ => false) box30328_10_gram184_right = true :=
  Tree.checkToFrom_split_eq box30328_10_gram192_run box30328_10_gram192_left_eq box30328_10_gram192_right_eq box30328_10_gram193_checked box30328_10_gram194_checked

def box30328_10_gram184 : Tree 12 := .split 2 0x61202150 0 7 (89047139133544) box30328_10_gram185 box30328_10_gram192
private theorem box30328_10_gram184_checked : box30328_10_gram184.checkToFrom row30328Orientation.signs (fun _ => false) box30328_10_gram183_left = true :=
  Tree.checkToFrom_split_eq box30328_10_gram184_run box30328_10_gram184_left_eq box30328_10_gram184_right_eq box30328_10_gram185_checked box30328_10_gram192_checked

private def box30328_10_gram197_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram183_right.bind (run row30328Orientation.signs 3 0x6120a1522150))).map Grid.toRows)
private def box30328_10_gram197_run0 : Option (Grid 12) := box30328_10_gram197_run0Rows.map Grid.ofRows
private theorem box30328_10_gram197_run0_eq : (box30328_10_gram183_right.bind (run row30328Orientation.signs 3 0x6120a1522150)) = box30328_10_gram197_run0 := by decide +kernel

private theorem box30328_10_gram197_run : box30328_10_gram183_right.bind (run row30328Orientation.signs 3 0x6120a1522150) = box30328_10_gram197_run0 :=
  box30328_10_gram197_run0_eq

private def box30328_10_gram197_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_10_gram197_run0 0 0 0 7 (89047139133544) false).map Grid.toRows)
private def box30328_10_gram197_left : Option (Grid 12) := box30328_10_gram197_leftRows.map Grid.ofRows
private theorem box30328_10_gram197_left_eq : splitChild? row30328Orientation.signs box30328_10_gram197_run0 0 0 0 7 (89047139133544) false = box30328_10_gram197_left := by decide +kernel

private def box30328_10_gram197_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_10_gram197_run0 0 0 0 7 (89047139133544) true).map Grid.toRows)
private def box30328_10_gram197_right : Option (Grid 12) := box30328_10_gram197_rightRows.map Grid.ofRows
private theorem box30328_10_gram197_right_eq : splitChild? row30328Orientation.signs box30328_10_gram197_run0 0 0 0 7 (89047139133544) true = box30328_10_gram197_right := by decide +kernel

private def box30328_10_gram198_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram197_left.bind (run row30328Orientation.signs 16 0x72b571a5a172b27172b571a5a172b27172b571a5a172b27172b571a572507150))).map Grid.toRows)
private def box30328_10_gram198_run0 : Option (Grid 12) := box30328_10_gram198_run0Rows.map Grid.ofRows
private theorem box30328_10_gram198_run0_eq : (box30328_10_gram197_left.bind (run row30328Orientation.signs 16 0x72b571a5a172b27172b571a5a172b27172b571a5a172b27172b571a572507150)) = box30328_10_gram198_run0 := by decide +kernel

private theorem box30328_10_gram198_run : box30328_10_gram197_left.bind (run row30328Orientation.signs 16 0x72b571a5a172b27172b571a5a172b27172b571a5a172b27172b571a572507150) = box30328_10_gram198_run0 :=
  box30328_10_gram198_run0_eq

private def box30328_10_gram198_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_10_gram198_run0 0 0 5 7 (-183565563210422) false).map Grid.toRows)
private def box30328_10_gram198_left : Option (Grid 12) := box30328_10_gram198_leftRows.map Grid.ofRows
private theorem box30328_10_gram198_left_eq : splitChild? row30328Orientation.signs box30328_10_gram198_run0 0 0 5 7 (-183565563210422) false = box30328_10_gram198_left := by decide +kernel

private def box30328_10_gram198_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_10_gram198_run0 0 0 5 7 (-183565563210422) true).map Grid.toRows)
private def box30328_10_gram198_right : Option (Grid 12) := box30328_10_gram198_rightRows.map Grid.ofRows
private theorem box30328_10_gram198_right_eq : splitChild? row30328Orientation.signs box30328_10_gram198_run0 0 0 5 7 (-183565563210422) true = box30328_10_gram198_right := by decide +kernel

private def box30328_10_gram199_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram198_left.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_10_gram199_run0 : Option (Grid 12) := box30328_10_gram199_run0Rows.map Grid.ofRows
private theorem box30328_10_gram199_run0_eq : (box30328_10_gram198_left.bind (run row30328Orientation.signs 1 0x7150)) = box30328_10_gram199_run0 := by decide +kernel

private theorem box30328_10_gram199_run : box30328_10_gram198_left.bind (run row30328Orientation.signs 1 0x7150) = box30328_10_gram199_run0 :=
  box30328_10_gram199_run0_eq

def box30328_10_gram199 : Tree 12 := .close 1 0x7150
private theorem box30328_10_gram199_checked : box30328_10_gram199.checkToFrom row30328Orientation.signs (fun _ => false) box30328_10_gram198_left = true :=
  Tree.checkToFrom_close_eq box30328_10_gram199_run (by decide +kernel)

private def box30328_10_gram200_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram198_right.bind (run row30328Orientation.signs 32 0xa0b5b0a5b0a2a0b1ba21a1b0b2a0a0b5b0a5b0a2a0b1a1b0b2a0b0a2a0b1b0a2a0b172b5a0b571a56372a172b052b271327021ba72b571a5b0a5ba75a172b271))).map Grid.toRows)
private def box30328_10_gram200_run0 : Option (Grid 12) := box30328_10_gram200_run0Rows.map Grid.ofRows
private theorem box30328_10_gram200_run0_eq : (box30328_10_gram198_right.bind (run row30328Orientation.signs 32 0xa0b5b0a5b0a2a0b1ba21a1b0b2a0a0b5b0a5b0a2a0b1a1b0b2a0b0a2a0b1b0a2a0b172b5a0b571a56372a172b052b271327021ba72b571a5b0a5ba75a172b271)) = box30328_10_gram200_run0 := by decide +kernel

private theorem box30328_10_gram200_run : box30328_10_gram198_right.bind (run row30328Orientation.signs 32 0xa0b5b0a5b0a2a0b1ba21a1b0b2a0a0b5b0a5b0a2a0b1a1b0b2a0b0a2a0b1b0a2a0b172b5a0b571a56372a172b052b271327021ba72b571a5b0a5ba75a172b271) = box30328_10_gram200_run0 :=
  box30328_10_gram200_run0_eq

private def box30328_10_gram200_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_10_gram200_run0 0 0 0 5 (194142516477333) false).map Grid.toRows)
private def box30328_10_gram200_left : Option (Grid 12) := box30328_10_gram200_leftRows.map Grid.ofRows
private theorem box30328_10_gram200_left_eq : splitChild? row30328Orientation.signs box30328_10_gram200_run0 0 0 0 5 (194142516477333) false = box30328_10_gram200_left := by decide +kernel

private def box30328_10_gram200_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_10_gram200_run0 0 0 0 5 (194142516477333) true).map Grid.toRows)
private def box30328_10_gram200_right : Option (Grid 12) := box30328_10_gram200_rightRows.map Grid.ofRows
private theorem box30328_10_gram200_right_eq : splitChild? row30328Orientation.signs box30328_10_gram200_run0 0 0 0 5 (194142516477333) true = box30328_10_gram200_right := by decide +kernel

private def box30328_10_gram201_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram200_left.bind (run row30328Orientation.signs 32 0x7632726132a0763061a963b8a2b5a0b560738653a6726572a37261726072b05265327261a051ba21a6b0a1b0b2a032a0b3706370b310531061a963b8a3b753b731b7a2b572b5a0b5b1a571a5b0a58673875365b2917261726072b052a051ba21a6b0a1b0b2a072a0b3706370b310531063b831b7a2b5a0b5b1a571a5b0a5867387536072b0527251a051ba21a1b0b2a06370b310531063b8a2b5a0b5b1a5b0a58673875397a2b3a2a672a372317260727152b052a2b17251a051ba21a1b0b2a063703270531092a6a2b5a0b5b1a5b0a5a672a172317260727152b052a2b1b2717251a051ba21a1b053703270725071502150))).map Grid.toRows)
private def box30328_10_gram201_run0 : Option (Grid 12) := box30328_10_gram201_run0Rows.map Grid.ofRows
private theorem box30328_10_gram201_run0_eq : (box30328_10_gram200_left.bind (run row30328Orientation.signs 32 0x7632726132a0763061a963b8a2b5a0b560738653a6726572a37261726072b05265327261a051ba21a6b0a1b0b2a032a0b3706370b310531061a963b8a3b753b731b7a2b572b5a0b5b1a571a5b0a58673875365b2917261726072b052a051ba21a6b0a1b0b2a072a0b3706370b310531063b831b7a2b5a0b5b1a571a5b0a5867387536072b0527251a051ba21a1b0b2a06370b310531063b8a2b5a0b5b1a5b0a58673875397a2b3a2a672a372317260727152b052a2b17251a051ba21a1b0b2a063703270531092a6a2b5a0b5b1a5b0a5a672a172317260727152b052a2b1b2717251a051ba21a1b053703270725071502150)) = box30328_10_gram201_run0 := by decide +kernel

private def box30328_10_gram201_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram201_run0.bind (run row30328Orientation.signs 32 0x7632726132a0763061a963b8a2b5a0b560738653a6726572a37261726072b05265327261a051ba21a6b0a1b0b2a032a0b3706370b310531061a963b8a3b753b731b7a2b572b5a0b5b1a571a5b0a58673875365b2917261726072b052a051ba21a6b0a1b0b2a072a0b3706370b310531063b831b7a2b5a0b5b1a571a5b0a5867387536072b0527251a051ba21a1b0b2a06370b310531063b8a2b5a0b5b1a5b0a58673875397a2b3a2a672a372317260727152))).map Grid.toRows)
private def box30328_10_gram201_run32 : Option (Grid 12) := box30328_10_gram201_run32Rows.map Grid.ofRows
private theorem box30328_10_gram201_run32_eq : (box30328_10_gram201_run0.bind (run row30328Orientation.signs 32 0x7632726132a0763061a963b8a2b5a0b560738653a6726572a37261726072b05265327261a051ba21a6b0a1b0b2a032a0b3706370b310531061a963b8a3b753b731b7a2b572b5a0b5b1a571a5b0a58673875365b2917261726072b052a051ba21a6b0a1b0b2a072a0b3706370b310531063b831b7a2b5a0b5b1a571a5b0a5867387536072b0527251a051ba21a1b0b2a06370b310531063b8a2b5a0b5b1a5b0a58673875397a2b3a2a672a372317260727152)) = box30328_10_gram201_run32 := by decide +kernel

private def box30328_10_gram201_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram201_run32.bind (run row30328Orientation.signs 32 0x7632726132a0763061a963b8a2b5a0b560738653a6726572a37261726072b05265327261a051ba21a6b0a1b0b2a032a0b3706370b310531061a963b8a3b753b731b7a2b572b5a0b5b1a571a5b0a58673875365b2917261726072b052a051ba21a6b0a1b0b2a072a0b3706370b310531063b8))).map Grid.toRows)
private def box30328_10_gram201_run64 : Option (Grid 12) := box30328_10_gram201_run64Rows.map Grid.ofRows
private theorem box30328_10_gram201_run64_eq : (box30328_10_gram201_run32.bind (run row30328Orientation.signs 32 0x7632726132a0763061a963b8a2b5a0b560738653a6726572a37261726072b05265327261a051ba21a6b0a1b0b2a032a0b3706370b310531061a963b8a3b753b731b7a2b572b5a0b5b1a571a5b0a58673875365b2917261726072b052a051ba21a6b0a1b0b2a072a0b3706370b310531063b8)) = box30328_10_gram201_run64 := by decide +kernel

private def box30328_10_gram201_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram201_run64.bind (run row30328Orientation.signs 25 0x7632726132a0763061a963b8a2b5a0b560738653a6726572a37261726072b05265327261a051ba21a6b0a1b0b2a032a0b370))).map Grid.toRows)
private def box30328_10_gram201_run96 : Option (Grid 12) := box30328_10_gram201_run96Rows.map Grid.ofRows
private theorem box30328_10_gram201_run96_eq : (box30328_10_gram201_run64.bind (run row30328Orientation.signs 25 0x7632726132a0763061a963b8a2b5a0b560738653a6726572a37261726072b05265327261a051ba21a6b0a1b0b2a032a0b370)) = box30328_10_gram201_run96 := by decide +kernel

private theorem box30328_10_gram201_run : box30328_10_gram200_left.bind (run row30328Orientation.signs 121 0x7632726132a0763061a963b8a2b5a0b560738653a6726572a37261726072b05265327261a051ba21a6b0a1b0b2a032a0b3706370b310531061a963b8a3b753b731b7a2b572b5a0b5b1a571a5b0a58673875365b2917261726072b052a051ba21a6b0a1b0b2a072a0b3706370b310531063b831b7a2b5a0b5b1a571a5b0a5867387536072b0527251a051ba21a1b0b2a06370b310531063b8a2b5a0b5b1a5b0a58673875397a2b3a2a672a372317260727152b052a2b17251a051ba21a1b0b2a063703270531092a6a2b5a0b5b1a5b0a5a672a172317260727152b052a2b1b2717251a051ba21a1b053703270725071502150) = box30328_10_gram201_run96 :=
  run_from_eq row30328Orientation.signs 32 89 0x7632726132a0763061a963b8a2b5a0b560738653a6726572a37261726072b05265327261a051ba21a6b0a1b0b2a032a0b3706370b310531061a963b8a3b753b731b7a2b572b5a0b5b1a571a5b0a58673875365b2917261726072b052a051ba21a6b0a1b0b2a072a0b3706370b310531063b831b7a2b5a0b5b1a571a5b0a5867387536072b0527251a051ba21a1b0b2a06370b310531063b8a2b5a0b5b1a5b0a58673875397a2b3a2a672a372317260727152b052a2b17251a051ba21a1b0b2a063703270531092a6a2b5a0b5b1a5b0a5a672a172317260727152b052a2b1b2717251a051ba21a1b053703270725071502150 box30328_10_gram201_run0_eq (run_from_eq row30328Orientation.signs 32 57 0x7632726132a0763061a963b8a2b5a0b560738653a6726572a37261726072b05265327261a051ba21a6b0a1b0b2a032a0b3706370b310531061a963b8a3b753b731b7a2b572b5a0b5b1a571a5b0a58673875365b2917261726072b052a051ba21a6b0a1b0b2a072a0b3706370b310531063b831b7a2b5a0b5b1a571a5b0a5867387536072b0527251a051ba21a1b0b2a06370b310531063b8a2b5a0b5b1a5b0a58673875397a2b3a2a672a372317260727152 box30328_10_gram201_run32_eq (run_from_eq row30328Orientation.signs 32 25 0x7632726132a0763061a963b8a2b5a0b560738653a6726572a37261726072b05265327261a051ba21a6b0a1b0b2a032a0b3706370b310531061a963b8a3b753b731b7a2b572b5a0b5b1a571a5b0a58673875365b2917261726072b052a051ba21a6b0a1b0b2a072a0b3706370b310531063b8 box30328_10_gram201_run64_eq (box30328_10_gram201_run96_eq)))

def box30328_10_gram201 : Tree 12 := .close 121 0x7632726132a0763061a963b8a2b5a0b560738653a6726572a37261726072b05265327261a051ba21a6b0a1b0b2a032a0b3706370b310531061a963b8a3b753b731b7a2b572b5a0b5b1a571a5b0a58673875365b2917261726072b052a051ba21a6b0a1b0b2a072a0b3706370b310531063b831b7a2b5a0b5b1a571a5b0a5867387536072b0527251a051ba21a1b0b2a06370b310531063b8a2b5a0b5b1a5b0a58673875397a2b3a2a672a372317260727152b052a2b17251a051ba21a1b0b2a063703270531092a6a2b5a0b5b1a5b0a5a672a172317260727152b052a2b1b2717251a051ba21a1b053703270725071502150
private theorem box30328_10_gram201_checked : box30328_10_gram201.checkToFrom row30328Orientation.signs (fun _ => false) box30328_10_gram200_left = true :=
  Tree.checkToFrom_close_eq box30328_10_gram201_run (by decide +kernel)

private def box30328_10_gram202_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram200_right.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_10_gram202_run0 : Option (Grid 12) := box30328_10_gram202_run0Rows.map Grid.ofRows
private theorem box30328_10_gram202_run0_eq : (box30328_10_gram200_right.bind (run row30328Orientation.signs 1 0x7150)) = box30328_10_gram202_run0 := by decide +kernel

private theorem box30328_10_gram202_run : box30328_10_gram200_right.bind (run row30328Orientation.signs 1 0x7150) = box30328_10_gram202_run0 :=
  box30328_10_gram202_run0_eq

def box30328_10_gram202 : Tree 12 := .close 1 0x7150
private theorem box30328_10_gram202_checked : box30328_10_gram202.checkToFrom row30328Orientation.signs (fun _ => false) box30328_10_gram200_right = true :=
  Tree.checkToFrom_close_eq box30328_10_gram202_run (by decide +kernel)

def box30328_10_gram200 : Tree 12 := .split 32 0xa0b5b0a5b0a2a0b1ba21a1b0b2a0a0b5b0a5b0a2a0b1a1b0b2a0b0a2a0b1b0a2a0b172b5a0b571a56372a172b052b271327021ba72b571a5b0a5ba75a172b271 0 5 (194142516477333) box30328_10_gram201 box30328_10_gram202
private theorem box30328_10_gram200_checked : box30328_10_gram200.checkToFrom row30328Orientation.signs (fun _ => false) box30328_10_gram198_right = true :=
  Tree.checkToFrom_split_eq box30328_10_gram200_run box30328_10_gram200_left_eq box30328_10_gram200_right_eq box30328_10_gram201_checked box30328_10_gram202_checked

def box30328_10_gram198 : Tree 12 := .split 16 0x72b571a5a172b27172b571a5a172b27172b571a5a172b27172b571a572507150 5 7 (-183565563210422) box30328_10_gram199 box30328_10_gram200
private theorem box30328_10_gram198_checked : box30328_10_gram198.checkToFrom row30328Orientation.signs (fun _ => false) box30328_10_gram197_left = true :=
  Tree.checkToFrom_split_eq box30328_10_gram198_run box30328_10_gram198_left_eq box30328_10_gram198_right_eq box30328_10_gram199_checked box30328_10_gram200_checked

private def box30328_10_gram203_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram197_right.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_10_gram203_run0 : Option (Grid 12) := box30328_10_gram203_run0Rows.map Grid.ofRows
private theorem box30328_10_gram203_run0_eq : (box30328_10_gram197_right.bind (run row30328Orientation.signs 1 0x7150)) = box30328_10_gram203_run0 := by decide +kernel

private theorem box30328_10_gram203_run : box30328_10_gram197_right.bind (run row30328Orientation.signs 1 0x7150) = box30328_10_gram203_run0 :=
  box30328_10_gram203_run0_eq

def box30328_10_gram203 : Tree 12 := .close 1 0x7150
private theorem box30328_10_gram203_checked : box30328_10_gram203.checkToFrom row30328Orientation.signs (fun _ => false) box30328_10_gram197_right = true :=
  Tree.checkToFrom_close_eq box30328_10_gram203_run (by decide +kernel)

def box30328_10_gram197 : Tree 12 := .split 3 0x6120a1522150 0 7 (89047139133544) box30328_10_gram198 box30328_10_gram203
private theorem box30328_10_gram197_checked : box30328_10_gram197.checkToFrom row30328Orientation.signs (fun _ => false) box30328_10_gram183_right = true :=
  Tree.checkToFrom_split_eq box30328_10_gram197_run box30328_10_gram197_left_eq box30328_10_gram197_right_eq box30328_10_gram198_checked box30328_10_gram203_checked

def box30328_10_gram183 : Tree 12 := .split 2 0xb2a5ba75 0 5 (182465252328023) box30328_10_gram184 box30328_10_gram197
theorem box30328_10_gram183_checked : box30328_10_gram183.checkToFrom row30328Orientation.signs (fun _ => false) box30328_10_gram182_left = true :=
  Tree.checkToFrom_split_eq box30328_10_gram183_run box30328_10_gram183_left_eq box30328_10_gram183_right_eq box30328_10_gram184_checked box30328_10_gram197_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
