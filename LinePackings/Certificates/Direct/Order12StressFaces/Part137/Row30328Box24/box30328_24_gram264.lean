module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box24.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box24.Bounds

/-! # Gram checks for row 30328 on coherence interval 24

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box30328_24_gram264_run : box30328_24_gram244_right.bind (run row30328Orientation.signs 0 0x0) = box30328_24_gram244_right :=
  run_from_zero row30328Orientation.signs 0 box30328_24_gram244_right

private def box30328_24_gram264_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram244_right 0 0 5 7 (-187768606334403) false).map Grid.toRows)
private def box30328_24_gram264_left : Option (Grid 12) := box30328_24_gram264_leftRows.map Grid.ofRows
private theorem box30328_24_gram264_left_eq : splitChild? row30328Orientation.signs box30328_24_gram244_right 0 0 5 7 (-187768606334403) false = box30328_24_gram264_left := by decide +kernel

private def box30328_24_gram264_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram244_right 0 0 5 7 (-187768606334403) true).map Grid.toRows)
private def box30328_24_gram264_right : Option (Grid 12) := box30328_24_gram264_rightRows.map Grid.ofRows
private theorem box30328_24_gram264_right_eq : splitChild? row30328Orientation.signs box30328_24_gram244_right 0 0 5 7 (-187768606334403) true = box30328_24_gram264_right := by decide +kernel

private def box30328_24_gram265_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram264_left.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_24_gram265_run0 : Option (Grid 12) := box30328_24_gram265_run0Rows.map Grid.ofRows
private theorem box30328_24_gram265_run0_eq : (box30328_24_gram264_left.bind (run row30328Orientation.signs 1 0x7150)) = box30328_24_gram265_run0 := by decide +kernel

private theorem box30328_24_gram265_run : box30328_24_gram264_left.bind (run row30328Orientation.signs 1 0x7150) = box30328_24_gram265_run0 :=
  box30328_24_gram265_run0_eq

def box30328_24_gram265 : Tree 12 := .close 1 0x7150
private theorem box30328_24_gram265_checked : box30328_24_gram265.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram264_left = true :=
  Tree.checkToFrom_close_eq box30328_24_gram265_run (by decide +kernel)

private def box30328_24_gram266_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram264_right.bind (run row30328Orientation.signs 28 0x72b5a1b0b2a0a0b571a5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b052a051a1b0b2a0a0b5b0a5b052a051a1b5b2a5ba75))).map Grid.toRows)
private def box30328_24_gram266_run0 : Option (Grid 12) := box30328_24_gram266_run0Rows.map Grid.ofRows
private theorem box30328_24_gram266_run0_eq : (box30328_24_gram264_right.bind (run row30328Orientation.signs 28 0x72b5a1b0b2a0a0b571a5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b052a051a1b0b2a0a0b5b0a5b052a051a1b5b2a5ba75)) = box30328_24_gram266_run0 := by decide +kernel

private theorem box30328_24_gram266_run : box30328_24_gram264_right.bind (run row30328Orientation.signs 28 0x72b5a1b0b2a0a0b571a5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b052a051a1b0b2a0a0b5b0a5b052a051a1b5b2a5ba75) = box30328_24_gram266_run0 :=
  box30328_24_gram266_run0_eq

private def box30328_24_gram266_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram266_run0 0 0 0 5 (151587809946824) false).map Grid.toRows)
private def box30328_24_gram266_left : Option (Grid 12) := box30328_24_gram266_leftRows.map Grid.ofRows
private theorem box30328_24_gram266_left_eq : splitChild? row30328Orientation.signs box30328_24_gram266_run0 0 0 0 5 (151587809946824) false = box30328_24_gram266_left := by decide +kernel

private def box30328_24_gram266_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram266_run0 0 0 0 5 (151587809946824) true).map Grid.toRows)
private def box30328_24_gram266_right : Option (Grid 12) := box30328_24_gram266_rightRows.map Grid.ofRows
private theorem box30328_24_gram266_right_eq : splitChild? row30328Orientation.signs box30328_24_gram266_run0 0 0 0 5 (151587809946824) true = box30328_24_gram266_right := by decide +kernel

private def box30328_24_gram267_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram266_left.bind (run row30328Orientation.signs 14 0xb3a0a37232a0a372a1b0b2a072a032a0a370a0b5b0a5b052a0512150))).map Grid.toRows)
private def box30328_24_gram267_run0 : Option (Grid 12) := box30328_24_gram267_run0Rows.map Grid.ofRows
private theorem box30328_24_gram267_run0_eq : (box30328_24_gram266_left.bind (run row30328Orientation.signs 14 0xb3a0a37232a0a372a1b0b2a072a032a0a370a0b5b0a5b052a0512150)) = box30328_24_gram267_run0 := by decide +kernel

private theorem box30328_24_gram267_run : box30328_24_gram266_left.bind (run row30328Orientation.signs 14 0xb3a0a37232a0a372a1b0b2a072a032a0a370a0b5b0a5b052a0512150) = box30328_24_gram267_run0 :=
  box30328_24_gram267_run0_eq

private def box30328_24_gram267_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram267_run0 0 0 0 7 (106133392324145) false).map Grid.toRows)
private def box30328_24_gram267_left : Option (Grid 12) := box30328_24_gram267_leftRows.map Grid.ofRows
private theorem box30328_24_gram267_left_eq : splitChild? row30328Orientation.signs box30328_24_gram267_run0 0 0 0 7 (106133392324145) false = box30328_24_gram267_left := by decide +kernel

private def box30328_24_gram267_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram267_run0 0 0 0 7 (106133392324145) true).map Grid.toRows)
private def box30328_24_gram267_right : Option (Grid 12) := box30328_24_gram267_rightRows.map Grid.ofRows
private theorem box30328_24_gram267_right_eq : splitChild? row30328Orientation.signs box30328_24_gram267_run0 0 0 0 7 (106133392324145) true = box30328_24_gram267_right := by decide +kernel

private def box30328_24_gram268_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram267_left.bind (run row30328Orientation.signs 3 0x71b0b3703120))).map Grid.toRows)
private def box30328_24_gram268_run0 : Option (Grid 12) := box30328_24_gram268_run0Rows.map Grid.ofRows
private theorem box30328_24_gram268_run0_eq : (box30328_24_gram267_left.bind (run row30328Orientation.signs 3 0x71b0b3703120)) = box30328_24_gram268_run0 := by decide +kernel

private theorem box30328_24_gram268_run : box30328_24_gram267_left.bind (run row30328Orientation.signs 3 0x71b0b3703120) = box30328_24_gram268_run0 :=
  box30328_24_gram268_run0_eq

private def box30328_24_gram268_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram268_run0 0 0 5 7 (-177449993514018) false).map Grid.toRows)
private def box30328_24_gram268_left : Option (Grid 12) := box30328_24_gram268_leftRows.map Grid.ofRows
private theorem box30328_24_gram268_left_eq : splitChild? row30328Orientation.signs box30328_24_gram268_run0 0 0 5 7 (-177449993514018) false = box30328_24_gram268_left := by decide +kernel

private def box30328_24_gram268_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram268_run0 0 0 5 7 (-177449993514018) true).map Grid.toRows)
private def box30328_24_gram268_right : Option (Grid 12) := box30328_24_gram268_rightRows.map Grid.ofRows
private theorem box30328_24_gram268_right_eq : splitChild? row30328Orientation.signs box30328_24_gram268_run0 0 0 5 7 (-177449993514018) true = box30328_24_gram268_right := by decide +kernel

private def box30328_24_gram269_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram268_left.bind (run row30328Orientation.signs 32 0x8052827680737263825353828762873286b063b882b672b5807386538253637287626532b2a072a0321063b882b6a2538253a372637286a065a031505310321053b7a2b58073a8538753a672a3726072b2a072a032a0b37031708230a8b7a3b753b731b772b5a0b571a5b0a5ba75807387535370))).map Grid.toRows)
private def box30328_24_gram269_run0 : Option (Grid 12) := box30328_24_gram269_run0Rows.map Grid.ofRows
private theorem box30328_24_gram269_run0_eq : (box30328_24_gram268_left.bind (run row30328Orientation.signs 32 0x8052827680737263825353828762873286b063b882b672b5807386538253637287626532b2a072a0321063b882b6a2538253a372637286a065a031505310321053b7a2b58073a8538753a672a3726072b2a072a032a0b37031708230a8b7a3b753b731b772b5a0b571a5b0a5ba75807387535370)) = box30328_24_gram269_run0 := by decide +kernel

private def box30328_24_gram269_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram269_run0.bind (run row30328Orientation.signs 26 0x8052827680737263825353828762873286b063b882b672b5807386538253637287626532b2a072a0321063b882b6a2538253a372))).map Grid.toRows)
private def box30328_24_gram269_run32 : Option (Grid 12) := box30328_24_gram269_run32Rows.map Grid.ofRows
private theorem box30328_24_gram269_run32_eq : (box30328_24_gram269_run0.bind (run row30328Orientation.signs 26 0x8052827680737263825353828762873286b063b882b672b5807386538253637287626532b2a072a0321063b882b6a2538253a372)) = box30328_24_gram269_run32 := by decide +kernel

private theorem box30328_24_gram269_run : box30328_24_gram268_left.bind (run row30328Orientation.signs 58 0x8052827680737263825353828762873286b063b882b672b5807386538253637287626532b2a072a0321063b882b6a2538253a372637286a065a031505310321053b7a2b58073a8538753a672a3726072b2a072a032a0b37031708230a8b7a3b753b731b772b5a0b571a5b0a5ba75807387535370) = box30328_24_gram269_run32 :=
  run_from_eq row30328Orientation.signs 32 26 0x8052827680737263825353828762873286b063b882b672b5807386538253637287626532b2a072a0321063b882b6a2538253a372637286a065a031505310321053b7a2b58073a8538753a672a3726072b2a072a032a0b37031708230a8b7a3b753b731b772b5a0b571a5b0a5ba75807387535370 box30328_24_gram269_run0_eq (box30328_24_gram269_run32_eq)

def box30328_24_gram269 : Tree 12 := .close 58 0x8052827680737263825353828762873286b063b882b672b5807386538253637287626532b2a072a0321063b882b6a2538253a372637286a065a031505310321053b7a2b58073a8538753a672a3726072b2a072a032a0b37031708230a8b7a3b753b731b772b5a0b571a5b0a5ba75807387535370
private theorem box30328_24_gram269_checked : box30328_24_gram269.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram268_left = true :=
  Tree.checkToFrom_close_eq box30328_24_gram269_run (by decide +kernel)

private def box30328_24_gram270_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram268_right.bind (run row30328Orientation.signs 32 0x652060b86583807386726572637260728762805272a063b882b6a2538253a37286a072a082305310321053b7a2b58073a8538753a6726072b2a072a0b3703170a3b753b731b7a8b572b5a0b571a5b0a5ba75))).map Grid.toRows)
private def box30328_24_gram270_run0 : Option (Grid 12) := box30328_24_gram270_run0Rows.map Grid.ofRows
private theorem box30328_24_gram270_run0_eq : (box30328_24_gram268_right.bind (run row30328Orientation.signs 32 0x652060b86583807386726572637260728762805272a063b882b6a2538253a37286a072a082305310321053b7a2b58073a8538753a6726072b2a072a0b3703170a3b753b731b7a8b572b5a0b571a5b0a5ba75)) = box30328_24_gram270_run0 := by decide +kernel

private def box30328_24_gram270_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram270_run0.bind (run row30328Orientation.signs 9 0x652060b86583807386726572637260728762))).map Grid.toRows)
private def box30328_24_gram270_run32 : Option (Grid 12) := box30328_24_gram270_run32Rows.map Grid.ofRows
private theorem box30328_24_gram270_run32_eq : (box30328_24_gram270_run0.bind (run row30328Orientation.signs 9 0x652060b86583807386726572637260728762)) = box30328_24_gram270_run32 := by decide +kernel

private theorem box30328_24_gram270_run : box30328_24_gram268_right.bind (run row30328Orientation.signs 41 0x652060b86583807386726572637260728762805272a063b882b6a2538253a37286a072a082305310321053b7a2b58073a8538753a6726072b2a072a0b3703170a3b753b731b7a8b572b5a0b571a5b0a5ba75) = box30328_24_gram270_run32 :=
  run_from_eq row30328Orientation.signs 32 9 0x652060b86583807386726572637260728762805272a063b882b6a2538253a37286a072a082305310321053b7a2b58073a8538753a6726072b2a072a0b3703170a3b753b731b7a8b572b5a0b571a5b0a5ba75 box30328_24_gram270_run0_eq (box30328_24_gram270_run32_eq)

def box30328_24_gram270 : Tree 12 := .close 41 0x652060b86583807386726572637260728762805272a063b882b6a2538253a37286a072a082305310321053b7a2b58073a8538753a6726072b2a072a0b3703170a3b753b731b7a8b572b5a0b571a5b0a5ba75
private theorem box30328_24_gram270_checked : box30328_24_gram270.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram268_right = true :=
  Tree.checkToFrom_close_eq box30328_24_gram270_run (by decide +kernel)

def box30328_24_gram268 : Tree 12 := .split 3 0x71b0b3703120 5 7 (-177449993514018) box30328_24_gram269 box30328_24_gram270
private theorem box30328_24_gram268_checked : box30328_24_gram268.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram267_left = true :=
  Tree.checkToFrom_split_eq box30328_24_gram268_run box30328_24_gram268_left_eq box30328_24_gram268_right_eq box30328_24_gram269_checked box30328_24_gram270_checked

private def box30328_24_gram271_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram267_right.bind (run row30328Orientation.signs 5 0xa6726372b37072303120))).map Grid.toRows)
private def box30328_24_gram271_run0 : Option (Grid 12) := box30328_24_gram271_run0Rows.map Grid.ofRows
private theorem box30328_24_gram271_run0_eq : (box30328_24_gram267_right.bind (run row30328Orientation.signs 5 0xa6726372b37072303120)) = box30328_24_gram271_run0 := by decide +kernel

private theorem box30328_24_gram271_run : box30328_24_gram267_right.bind (run row30328Orientation.signs 5 0xa6726372b37072303120) = box30328_24_gram271_run0 :=
  box30328_24_gram271_run0_eq

private def box30328_24_gram271_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram271_run0 0 0 5 7 (-177449993514018) false).map Grid.toRows)
private def box30328_24_gram271_left : Option (Grid 12) := box30328_24_gram271_leftRows.map Grid.ofRows
private theorem box30328_24_gram271_left_eq : splitChild? row30328Orientation.signs box30328_24_gram271_run0 0 0 5 7 (-177449993514018) false = box30328_24_gram271_left := by decide +kernel

private def box30328_24_gram271_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram271_run0 0 0 5 7 (-177449993514018) true).map Grid.toRows)
private def box30328_24_gram271_right : Option (Grid 12) := box30328_24_gram271_rightRows.map Grid.ofRows
private theorem box30328_24_gram271_right_eq : splitChild? row30328Orientation.signs box30328_24_gram271_run0 0 0 5 7 (-177449993514018) true = box30328_24_gram271_right := by decide +kernel

private def box30328_24_gram272_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram271_left.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_24_gram272_run0 : Option (Grid 12) := box30328_24_gram272_run0Rows.map Grid.ofRows
private theorem box30328_24_gram272_run0_eq : (box30328_24_gram271_left.bind (run row30328Orientation.signs 1 0x7150)) = box30328_24_gram272_run0 := by decide +kernel

private theorem box30328_24_gram272_run : box30328_24_gram271_left.bind (run row30328Orientation.signs 1 0x7150) = box30328_24_gram272_run0 :=
  box30328_24_gram272_run0_eq

def box30328_24_gram272 : Tree 12 := .close 1 0x7150
private theorem box30328_24_gram272_checked : box30328_24_gram272.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram271_left = true :=
  Tree.checkToFrom_close_eq box30328_24_gram272_run (by decide +kernel)

private def box30328_24_gram273_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram271_right.bind (run row30328Orientation.signs 31 0x6073605263b86587876586538732653287305310321063b882b680b686a0637031708073a85387533172605232a0a3b753b7a8b5a0b571a5b0a5ba756572))).map Grid.toRows)
private def box30328_24_gram273_run0 : Option (Grid 12) := box30328_24_gram273_run0Rows.map Grid.ofRows
private theorem box30328_24_gram273_run0_eq : (box30328_24_gram271_right.bind (run row30328Orientation.signs 31 0x6073605263b86587876586538732653287305310321063b882b680b686a0637031708073a85387533172605232a0a3b753b7a8b5a0b571a5b0a5ba756572)) = box30328_24_gram273_run0 := by decide +kernel

private theorem box30328_24_gram273_run : box30328_24_gram271_right.bind (run row30328Orientation.signs 31 0x6073605263b86587876586538732653287305310321063b882b680b686a0637031708073a85387533172605232a0a3b753b7a8b5a0b571a5b0a5ba756572) = box30328_24_gram273_run0 :=
  box30328_24_gram273_run0_eq

def box30328_24_gram273 : Tree 12 := .close 31 0x6073605263b86587876586538732653287305310321063b882b680b686a0637031708073a85387533172605232a0a3b753b7a8b5a0b571a5b0a5ba756572
private theorem box30328_24_gram273_checked : box30328_24_gram273.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram271_right = true :=
  Tree.checkToFrom_close_eq box30328_24_gram273_run (by decide +kernel)

def box30328_24_gram271 : Tree 12 := .split 5 0xa6726372b37072303120 5 7 (-177449993514018) box30328_24_gram272 box30328_24_gram273
private theorem box30328_24_gram271_checked : box30328_24_gram271.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram267_right = true :=
  Tree.checkToFrom_split_eq box30328_24_gram271_run box30328_24_gram271_left_eq box30328_24_gram271_right_eq box30328_24_gram272_checked box30328_24_gram273_checked

def box30328_24_gram267 : Tree 12 := .split 14 0xb3a0a37232a0a372a1b0b2a072a032a0a370a0b5b0a5b052a0512150 0 7 (106133392324145) box30328_24_gram268 box30328_24_gram271
private theorem box30328_24_gram267_checked : box30328_24_gram267.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram266_left = true :=
  Tree.checkToFrom_split_eq box30328_24_gram267_run box30328_24_gram267_left_eq box30328_24_gram267_right_eq box30328_24_gram268_checked box30328_24_gram271_checked

private def box30328_24_gram274_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram266_right.bind (run row30328Orientation.signs 11 0xb052a051a1b0b2a0a0b5b0a56372b052a05132702150))).map Grid.toRows)
private def box30328_24_gram274_run0 : Option (Grid 12) := box30328_24_gram274_run0Rows.map Grid.ofRows
private theorem box30328_24_gram274_run0_eq : (box30328_24_gram266_right.bind (run row30328Orientation.signs 11 0xb052a051a1b0b2a0a0b5b0a56372b052a05132702150)) = box30328_24_gram274_run0 := by decide +kernel

private theorem box30328_24_gram274_run : box30328_24_gram266_right.bind (run row30328Orientation.signs 11 0xb052a051a1b0b2a0a0b5b0a56372b052a05132702150) = box30328_24_gram274_run0 :=
  box30328_24_gram274_run0_eq

private def box30328_24_gram274_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram274_run0 0 0 0 7 (106133392324145) false).map Grid.toRows)
private def box30328_24_gram274_left : Option (Grid 12) := box30328_24_gram274_leftRows.map Grid.ofRows
private theorem box30328_24_gram274_left_eq : splitChild? row30328Orientation.signs box30328_24_gram274_run0 0 0 0 7 (106133392324145) false = box30328_24_gram274_left := by decide +kernel

private def box30328_24_gram274_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram274_run0 0 0 0 7 (106133392324145) true).map Grid.toRows)
private def box30328_24_gram274_right : Option (Grid 12) := box30328_24_gram274_rightRows.map Grid.ofRows
private theorem box30328_24_gram274_right_eq : splitChild? row30328Orientation.signs box30328_24_gram274_run0 0 0 0 7 (106133392324145) true = box30328_24_gram274_right := by decide +kernel

private def box30328_24_gram275_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram274_left.bind (run row30328Orientation.signs 11 0x53b7b370a8b78753a672607271b0b3a072a0a3705370))).map Grid.toRows)
private def box30328_24_gram275_run0 : Option (Grid 12) := box30328_24_gram275_run0Rows.map Grid.ofRows
private theorem box30328_24_gram275_run0_eq : (box30328_24_gram274_left.bind (run row30328Orientation.signs 11 0x53b7b370a8b78753a672607271b0b3a072a0a3705370)) = box30328_24_gram275_run0 := by decide +kernel

private theorem box30328_24_gram275_run : box30328_24_gram274_left.bind (run row30328Orientation.signs 11 0x53b7b370a8b78753a672607271b0b3a072a0a3705370) = box30328_24_gram275_run0 :=
  box30328_24_gram275_run0_eq

private def box30328_24_gram275_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram275_run0 0 0 5 7 (-177449993514018) false).map Grid.toRows)
private def box30328_24_gram275_left : Option (Grid 12) := box30328_24_gram275_leftRows.map Grid.ofRows
private theorem box30328_24_gram275_left_eq : splitChild? row30328Orientation.signs box30328_24_gram275_run0 0 0 5 7 (-177449993514018) false = box30328_24_gram275_left := by decide +kernel

private def box30328_24_gram275_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram275_run0 0 0 5 7 (-177449993514018) true).map Grid.toRows)
private def box30328_24_gram275_right : Option (Grid 12) := box30328_24_gram275_rightRows.map Grid.ofRows
private theorem box30328_24_gram275_right_eq : splitChild? row30328Orientation.signs box30328_24_gram275_run0 0 0 5 7 (-177449993514018) true = box30328_24_gram275_right := by decide +kernel

private def box30328_24_gram276_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram275_left.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_24_gram276_run0 : Option (Grid 12) := box30328_24_gram276_run0Rows.map Grid.ofRows
private theorem box30328_24_gram276_run0_eq : (box30328_24_gram275_left.bind (run row30328Orientation.signs 1 0x7150)) = box30328_24_gram276_run0 := by decide +kernel

private theorem box30328_24_gram276_run : box30328_24_gram275_left.bind (run row30328Orientation.signs 1 0x7150) = box30328_24_gram276_run0 :=
  box30328_24_gram276_run0_eq

def box30328_24_gram276 : Tree 12 := .close 1 0x7150
private theorem box30328_24_gram276_checked : box30328_24_gram276.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram275_left = true :=
  Tree.checkToFrom_close_eq box30328_24_gram276_run (by decide +kernel)

private def box30328_24_gram277_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram275_right.bind (run row30328Orientation.signs 32 0x652060b8b0a56583807353828762b0528052605286b0b2a072a0637063b860b882b6807387538653825365a280526052a051a6b0a1b086a065a063705310321063b853b782b6a2b5a0b5b1a5a8538253a67265726072b05286a0b2a082a072a032a0b37031708230a3b731b7a2b572b5a0b571a5b0a5ba758073a85387535370))).map Grid.toRows)
private def box30328_24_gram277_run0 : Option (Grid 12) := box30328_24_gram277_run0Rows.map Grid.ofRows
private theorem box30328_24_gram277_run0_eq : (box30328_24_gram275_right.bind (run row30328Orientation.signs 32 0x652060b8b0a56583807353828762b0528052605286b0b2a072a0637063b860b882b6807387538653825365a280526052a051a6b0a1b086a065a063705310321063b853b782b6a2b5a0b5b1a5a8538253a67265726072b05286a0b2a082a072a032a0b37031708230a3b731b7a2b572b5a0b571a5b0a5ba758073a85387535370)) = box30328_24_gram277_run0 := by decide +kernel

private def box30328_24_gram277_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram277_run0.bind (run row30328Orientation.signs 32 0x652060b8b0a56583807353828762b0528052605286b0b2a072a0637063b860b882b6807387538653825365a280526052a051a6b0a1b086a065a0637053103210))).map Grid.toRows)
private def box30328_24_gram277_run32 : Option (Grid 12) := box30328_24_gram277_run32Rows.map Grid.ofRows
private theorem box30328_24_gram277_run32_eq : (box30328_24_gram277_run0.bind (run row30328Orientation.signs 32 0x652060b8b0a56583807353828762b0528052605286b0b2a072a0637063b860b882b6807387538653825365a280526052a051a6b0a1b086a065a0637053103210)) = box30328_24_gram277_run32 := by decide +kernel

private theorem box30328_24_gram277_run : box30328_24_gram275_right.bind (run row30328Orientation.signs 64 0x652060b8b0a56583807353828762b0528052605286b0b2a072a0637063b860b882b6807387538653825365a280526052a051a6b0a1b086a065a063705310321063b853b782b6a2b5a0b5b1a5a8538253a67265726072b05286a0b2a082a072a032a0b37031708230a3b731b7a2b572b5a0b571a5b0a5ba758073a85387535370) = box30328_24_gram277_run32 :=
  run_from_eq row30328Orientation.signs 32 32 0x652060b8b0a56583807353828762b0528052605286b0b2a072a0637063b860b882b6807387538653825365a280526052a051a6b0a1b086a065a063705310321063b853b782b6a2b5a0b5b1a5a8538253a67265726072b05286a0b2a082a072a032a0b37031708230a3b731b7a2b572b5a0b571a5b0a5ba758073a85387535370 box30328_24_gram277_run0_eq (box30328_24_gram277_run32_eq)

def box30328_24_gram277 : Tree 12 := .close 64 0x652060b8b0a56583807353828762b0528052605286b0b2a072a0637063b860b882b6807387538653825365a280526052a051a6b0a1b086a065a063705310321063b853b782b6a2b5a0b5b1a5a8538253a67265726072b05286a0b2a082a072a032a0b37031708230a3b731b7a2b572b5a0b571a5b0a5ba758073a85387535370
private theorem box30328_24_gram277_checked : box30328_24_gram277.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram275_right = true :=
  Tree.checkToFrom_close_eq box30328_24_gram277_run (by decide +kernel)

def box30328_24_gram275 : Tree 12 := .split 11 0x53b7b370a8b78753a672607271b0b3a072a0a3705370 5 7 (-177449993514018) box30328_24_gram276 box30328_24_gram277
private theorem box30328_24_gram275_checked : box30328_24_gram275.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram274_left = true :=
  Tree.checkToFrom_split_eq box30328_24_gram275_run box30328_24_gram275_left_eq box30328_24_gram275_right_eq box30328_24_gram276_checked box30328_24_gram277_checked

private def box30328_24_gram278_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram274_right.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_24_gram278_run0 : Option (Grid 12) := box30328_24_gram278_run0Rows.map Grid.ofRows
private theorem box30328_24_gram278_run0_eq : (box30328_24_gram274_right.bind (run row30328Orientation.signs 1 0x7150)) = box30328_24_gram278_run0 := by decide +kernel

private theorem box30328_24_gram278_run : box30328_24_gram274_right.bind (run row30328Orientation.signs 1 0x7150) = box30328_24_gram278_run0 :=
  box30328_24_gram278_run0_eq

def box30328_24_gram278 : Tree 12 := .close 1 0x7150
private theorem box30328_24_gram278_checked : box30328_24_gram278.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram274_right = true :=
  Tree.checkToFrom_close_eq box30328_24_gram278_run (by decide +kernel)

def box30328_24_gram274 : Tree 12 := .split 11 0xb052a051a1b0b2a0a0b5b0a56372b052a05132702150 0 7 (106133392324145) box30328_24_gram275 box30328_24_gram278
private theorem box30328_24_gram274_checked : box30328_24_gram274.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram266_right = true :=
  Tree.checkToFrom_split_eq box30328_24_gram274_run box30328_24_gram274_left_eq box30328_24_gram274_right_eq box30328_24_gram275_checked box30328_24_gram278_checked

def box30328_24_gram266 : Tree 12 := .split 28 0x72b5a1b0b2a0a0b571a5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b052a051a1b0b2a0a0b5b0a5b052a051a1b5b2a5ba75 0 5 (151587809946824) box30328_24_gram267 box30328_24_gram274
private theorem box30328_24_gram266_checked : box30328_24_gram266.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram264_right = true :=
  Tree.checkToFrom_split_eq box30328_24_gram266_run box30328_24_gram266_left_eq box30328_24_gram266_right_eq box30328_24_gram267_checked box30328_24_gram274_checked

def box30328_24_gram264 : Tree 12 := .split 0 0x0 5 7 (-187768606334403) box30328_24_gram265 box30328_24_gram266
theorem box30328_24_gram264_checked : box30328_24_gram264.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram244_right = true :=
  Tree.checkToFrom_split_eq box30328_24_gram264_run box30328_24_gram264_left_eq box30328_24_gram264_right_eq box30328_24_gram265_checked box30328_24_gram266_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
