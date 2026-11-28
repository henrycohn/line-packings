module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box24.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box24.Bounds

/-! # Gram checks for row 27686 on coherence interval 24

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_24_gram284_run : box27686_24_gram283_left.bind (run row27686Orientation.signs 0 0x0) = box27686_24_gram283_left :=
  run_from_zero row27686Orientation.signs 0 box27686_24_gram283_left

private def box27686_24_gram284_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram283_left 0 0 1 10 (72042579107136) false).map Grid.toRows)
private def box27686_24_gram284_left : Option (Grid 12) := box27686_24_gram284_leftRows.map Grid.ofRows
private theorem box27686_24_gram284_left_eq : splitChild? row27686Orientation.signs box27686_24_gram283_left 0 0 1 10 (72042579107136) false = box27686_24_gram284_left := by decide +kernel

private def box27686_24_gram284_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram283_left 0 0 1 10 (72042579107136) true).map Grid.toRows)
private def box27686_24_gram284_right : Option (Grid 12) := box27686_24_gram284_rightRows.map Grid.ofRows
private theorem box27686_24_gram284_right_eq : splitChild? row27686Orientation.signs box27686_24_gram283_left 0 0 1 10 (72042579107136) true = box27686_24_gram284_right := by decide +kernel

private theorem box27686_24_gram285_run : box27686_24_gram284_left.bind (run row27686Orientation.signs 0 0x0) = box27686_24_gram284_left :=
  run_from_zero row27686Orientation.signs 0 box27686_24_gram284_left

private def box27686_24_gram285_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram284_left 0 0 3 7 (-51665818543026) false).map Grid.toRows)
private def box27686_24_gram285_left : Option (Grid 12) := box27686_24_gram285_leftRows.map Grid.ofRows
private theorem box27686_24_gram285_left_eq : splitChild? row27686Orientation.signs box27686_24_gram284_left 0 0 3 7 (-51665818543026) false = box27686_24_gram285_left := by decide +kernel

private def box27686_24_gram285_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram284_left 0 0 3 7 (-51665818543026) true).map Grid.toRows)
private def box27686_24_gram285_right : Option (Grid 12) := box27686_24_gram285_rightRows.map Grid.ofRows
private theorem box27686_24_gram285_right_eq : splitChild? row27686Orientation.signs box27686_24_gram284_left 0 0 3 7 (-51665818543026) true = box27686_24_gram285_right := by decide +kernel

private def box27686_24_gram286_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram285_left.bind (run row27686Orientation.signs 3 0x439191749731))).map Grid.toRows)
private def box27686_24_gram286_run0 : Option (Grid 12) := box27686_24_gram286_run0Rows.map Grid.ofRows
private theorem box27686_24_gram286_run0_eq : (box27686_24_gram285_left.bind (run row27686Orientation.signs 3 0x439191749731)) = box27686_24_gram286_run0 := by decide +kernel

private theorem box27686_24_gram286_run : box27686_24_gram285_left.bind (run row27686Orientation.signs 3 0x439191749731) = box27686_24_gram286_run0 :=
  box27686_24_gram286_run0_eq

private def box27686_24_gram286_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram286_run0 0 0 1 7 (-94769787918477) false).map Grid.toRows)
private def box27686_24_gram286_left : Option (Grid 12) := box27686_24_gram286_leftRows.map Grid.ofRows
private theorem box27686_24_gram286_left_eq : splitChild? row27686Orientation.signs box27686_24_gram286_run0 0 0 1 7 (-94769787918477) false = box27686_24_gram286_left := by decide +kernel

private def box27686_24_gram286_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram286_run0 0 0 1 7 (-94769787918477) true).map Grid.toRows)
private def box27686_24_gram286_right : Option (Grid 12) := box27686_24_gram286_rightRows.map Grid.ofRows
private theorem box27686_24_gram286_right_eq : splitChild? row27686Orientation.signs box27686_24_gram286_run0 0 0 1 7 (-94769787918477) true = box27686_24_gram286_right := by decide +kernel

private def box27686_24_gram287_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram286_left.bind (run row27686Orientation.signs 3 0x714343717341))).map Grid.toRows)
private def box27686_24_gram287_run0 : Option (Grid 12) := box27686_24_gram287_run0Rows.map Grid.ofRows
private theorem box27686_24_gram287_run0_eq : (box27686_24_gram286_left.bind (run row27686Orientation.signs 3 0x714343717341)) = box27686_24_gram287_run0 := by decide +kernel

private theorem box27686_24_gram287_run : box27686_24_gram286_left.bind (run row27686Orientation.signs 3 0x714343717341) = box27686_24_gram287_run0 :=
  box27686_24_gram287_run0_eq

def box27686_24_gram287 : Tree 12 := .close 3 0x714343717341
private theorem box27686_24_gram287_checked : box27686_24_gram287.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram286_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram287_run (by decide +kernel)

private def box27686_24_gram288_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram286_right.bind (run row27686Orientation.signs 23 0x732070949783908398738073703287a19871974173417031327043a79174817387a1a471a3717341973187317031))).map Grid.toRows)
private def box27686_24_gram288_run0 : Option (Grid 12) := box27686_24_gram288_run0Rows.map Grid.ofRows
private theorem box27686_24_gram288_run0_eq : (box27686_24_gram286_right.bind (run row27686Orientation.signs 23 0x732070949783908398738073703287a19871974173417031327043a79174817387a1a471a3717341973187317031)) = box27686_24_gram288_run0 := by decide +kernel

private theorem box27686_24_gram288_run : box27686_24_gram286_right.bind (run row27686Orientation.signs 23 0x732070949783908398738073703287a19871974173417031327043a79174817387a1a471a3717341973187317031) = box27686_24_gram288_run0 :=
  box27686_24_gram288_run0_eq

def box27686_24_gram288 : Tree 12 := .close 23 0x732070949783908398738073703287a19871974173417031327043a79174817387a1a471a3717341973187317031
private theorem box27686_24_gram288_checked : box27686_24_gram288.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram286_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram288_run (by decide +kernel)

def box27686_24_gram286 : Tree 12 := .split 3 0x439191749731 1 7 (-94769787918477) box27686_24_gram287 box27686_24_gram288
private theorem box27686_24_gram286_checked : box27686_24_gram286.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram285_left = true :=
  Tree.checkToFrom_split_eq box27686_24_gram286_run box27686_24_gram286_left_eq box27686_24_gram286_right_eq box27686_24_gram287_checked box27686_24_gram288_checked

private theorem box27686_24_gram289_run : box27686_24_gram285_right.bind (run row27686Orientation.signs 0 0x0) = box27686_24_gram285_right :=
  run_from_zero row27686Orientation.signs 0 box27686_24_gram285_right

private def box27686_24_gram289_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram285_right 0 0 1 7 (-94769787918477) false).map Grid.toRows)
private def box27686_24_gram289_left : Option (Grid 12) := box27686_24_gram289_leftRows.map Grid.ofRows
private theorem box27686_24_gram289_left_eq : splitChild? row27686Orientation.signs box27686_24_gram285_right 0 0 1 7 (-94769787918477) false = box27686_24_gram289_left := by decide +kernel

private def box27686_24_gram289_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram285_right 0 0 1 7 (-94769787918477) true).map Grid.toRows)
private def box27686_24_gram289_right : Option (Grid 12) := box27686_24_gram289_rightRows.map Grid.ofRows
private theorem box27686_24_gram289_right_eq : splitChild? row27686Orientation.signs box27686_24_gram285_right 0 0 1 7 (-94769787918477) true = box27686_24_gram289_right := by decide +kernel

private def box27686_24_gram290_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram289_left.bind (run row27686Orientation.signs 5 0x917487a3a37197317031))).map Grid.toRows)
private def box27686_24_gram290_run0 : Option (Grid 12) := box27686_24_gram290_run0Rows.map Grid.ofRows
private theorem box27686_24_gram290_run0_eq : (box27686_24_gram289_left.bind (run row27686Orientation.signs 5 0x917487a3a37197317031)) = box27686_24_gram290_run0 := by decide +kernel

private theorem box27686_24_gram290_run : box27686_24_gram289_left.bind (run row27686Orientation.signs 5 0x917487a3a37197317031) = box27686_24_gram290_run0 :=
  box27686_24_gram290_run0_eq

private def box27686_24_gram290_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram290_run0 0 0 1 10 (49315370295797) false).map Grid.toRows)
private def box27686_24_gram290_left : Option (Grid 12) := box27686_24_gram290_leftRows.map Grid.ofRows
private theorem box27686_24_gram290_left_eq : splitChild? row27686Orientation.signs box27686_24_gram290_run0 0 0 1 10 (49315370295797) false = box27686_24_gram290_left := by decide +kernel

private def box27686_24_gram290_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram290_run0 0 0 1 10 (49315370295797) true).map Grid.toRows)
private def box27686_24_gram290_right : Option (Grid 12) := box27686_24_gram290_rightRows.map Grid.ofRows
private theorem box27686_24_gram290_right_eq : splitChild? row27686Orientation.signs box27686_24_gram290_run0 0 0 1 10 (49315370295797) true = box27686_24_gram290_right := by decide +kernel

private def box27686_24_gram291_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram290_left.bind (run row27686Orientation.signs 18 0x81748493437198409810917484939783807387a14381987084a78173807387a1a4719741))).map Grid.toRows)
private def box27686_24_gram291_run0 : Option (Grid 12) := box27686_24_gram291_run0Rows.map Grid.ofRows
private theorem box27686_24_gram291_run0_eq : (box27686_24_gram290_left.bind (run row27686Orientation.signs 18 0x81748493437198409810917484939783807387a14381987084a78173807387a1a4719741)) = box27686_24_gram291_run0 := by decide +kernel

private theorem box27686_24_gram291_run : box27686_24_gram290_left.bind (run row27686Orientation.signs 18 0x81748493437198409810917484939783807387a14381987084a78173807387a1a4719741) = box27686_24_gram291_run0 :=
  box27686_24_gram291_run0_eq

def box27686_24_gram291 : Tree 12 := .close 18 0x81748493437198409810917484939783807387a14381987084a78173807387a1a4719741
private theorem box27686_24_gram291_checked : box27686_24_gram291.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram290_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram291_run (by decide +kernel)

private def box27686_24_gram292_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram290_right.bind (run row27686Orientation.signs 13 0x8174849398108073914387a14371437587a375a154a1a471a371))).map Grid.toRows)
private def box27686_24_gram292_run0 : Option (Grid 12) := box27686_24_gram292_run0Rows.map Grid.ofRows
private theorem box27686_24_gram292_run0_eq : (box27686_24_gram290_right.bind (run row27686Orientation.signs 13 0x8174849398108073914387a14371437587a375a154a1a471a371)) = box27686_24_gram292_run0 := by decide +kernel

private theorem box27686_24_gram292_run : box27686_24_gram290_right.bind (run row27686Orientation.signs 13 0x8174849398108073914387a14371437587a375a154a1a471a371) = box27686_24_gram292_run0 :=
  box27686_24_gram292_run0_eq

def box27686_24_gram292 : Tree 12 := .close 13 0x8174849398108073914387a14371437587a375a154a1a471a371
private theorem box27686_24_gram292_checked : box27686_24_gram292.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram290_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram292_run (by decide +kernel)

def box27686_24_gram290 : Tree 12 := .split 5 0x917487a3a37197317031 1 10 (49315370295797) box27686_24_gram291 box27686_24_gram292
private theorem box27686_24_gram290_checked : box27686_24_gram290.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram289_left = true :=
  Tree.checkToFrom_split_eq box27686_24_gram290_run box27686_24_gram290_left_eq box27686_24_gram290_right_eq box27686_24_gram291_checked box27686_24_gram292_checked

private def box27686_24_gram293_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram289_right.bind (run row27686Orientation.signs 32 0xa18771848174849387a143718741718481748493984084934371734143818173847173418073703287a1438184719831817387a1817387a1327084a78173703287a1917487a3a471a3719731))).map Grid.toRows)
private def box27686_24_gram293_run0 : Option (Grid 12) := box27686_24_gram293_run0Rows.map Grid.ofRows
private theorem box27686_24_gram293_run0_eq : (box27686_24_gram289_right.bind (run row27686Orientation.signs 32 0xa18771848174849387a143718741718481748493984084934371734143818173847173418073703287a1438184719831817387a1817387a1327084a78173703287a1917487a3a471a3719731)) = box27686_24_gram293_run0 := by decide +kernel

private def box27686_24_gram293_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram293_run0.bind (run row27686Orientation.signs 6 0xa18771848174849387a14371))).map Grid.toRows)
private def box27686_24_gram293_run32 : Option (Grid 12) := box27686_24_gram293_run32Rows.map Grid.ofRows
private theorem box27686_24_gram293_run32_eq : (box27686_24_gram293_run0.bind (run row27686Orientation.signs 6 0xa18771848174849387a14371)) = box27686_24_gram293_run32 := by decide +kernel

private theorem box27686_24_gram293_run : box27686_24_gram289_right.bind (run row27686Orientation.signs 38 0xa18771848174849387a143718741718481748493984084934371734143818173847173418073703287a1438184719831817387a1817387a1327084a78173703287a1917487a3a471a3719731) = box27686_24_gram293_run32 :=
  run_from_eq row27686Orientation.signs 32 6 0xa18771848174849387a143718741718481748493984084934371734143818173847173418073703287a1438184719831817387a1817387a1327084a78173703287a1917487a3a471a3719731 box27686_24_gram293_run0_eq (box27686_24_gram293_run32_eq)

def box27686_24_gram293 : Tree 12 := .close 38 0xa18771848174849387a143718741718481748493984084934371734143818173847173418073703287a1438184719831817387a1817387a1327084a78173703287a1917487a3a471a3719731
private theorem box27686_24_gram293_checked : box27686_24_gram293.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram289_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram293_run (by decide +kernel)

def box27686_24_gram289 : Tree 12 := .split 0 0x0 1 7 (-94769787918477) box27686_24_gram290 box27686_24_gram293
private theorem box27686_24_gram289_checked : box27686_24_gram289.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram285_right = true :=
  Tree.checkToFrom_split_eq box27686_24_gram289_run box27686_24_gram289_left_eq box27686_24_gram289_right_eq box27686_24_gram290_checked box27686_24_gram293_checked

def box27686_24_gram285 : Tree 12 := .split 0 0x0 3 7 (-51665818543026) box27686_24_gram286 box27686_24_gram289
private theorem box27686_24_gram285_checked : box27686_24_gram285.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram284_left = true :=
  Tree.checkToFrom_split_eq box27686_24_gram285_run box27686_24_gram285_left_eq box27686_24_gram285_right_eq box27686_24_gram286_checked box27686_24_gram289_checked

private def box27686_24_gram294_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram284_right.bind (run row27686Orientation.signs 1 0x75a1))).map Grid.toRows)
private def box27686_24_gram294_run0 : Option (Grid 12) := box27686_24_gram294_run0Rows.map Grid.ofRows
private theorem box27686_24_gram294_run0_eq : (box27686_24_gram284_right.bind (run row27686Orientation.signs 1 0x75a1)) = box27686_24_gram294_run0 := by decide +kernel

private theorem box27686_24_gram294_run : box27686_24_gram284_right.bind (run row27686Orientation.signs 1 0x75a1) = box27686_24_gram294_run0 :=
  box27686_24_gram294_run0_eq

private def box27686_24_gram294_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram294_run0 0 0 3 7 (-51665818543026) false).map Grid.toRows)
private def box27686_24_gram294_left : Option (Grid 12) := box27686_24_gram294_leftRows.map Grid.ofRows
private theorem box27686_24_gram294_left_eq : splitChild? row27686Orientation.signs box27686_24_gram294_run0 0 0 3 7 (-51665818543026) false = box27686_24_gram294_left := by decide +kernel

private def box27686_24_gram294_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram294_run0 0 0 3 7 (-51665818543026) true).map Grid.toRows)
private def box27686_24_gram294_right : Option (Grid 12) := box27686_24_gram294_rightRows.map Grid.ofRows
private theorem box27686_24_gram294_right_eq : splitChild? row27686Orientation.signs box27686_24_gram294_run0 0 0 3 7 (-51665818543026) true = box27686_24_gram294_right := by decide +kernel

private def box27686_24_gram295_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram294_left.bind (run row27686Orientation.signs 3 0x439191749731))).map Grid.toRows)
private def box27686_24_gram295_run0 : Option (Grid 12) := box27686_24_gram295_run0Rows.map Grid.ofRows
private theorem box27686_24_gram295_run0_eq : (box27686_24_gram294_left.bind (run row27686Orientation.signs 3 0x439191749731)) = box27686_24_gram295_run0 := by decide +kernel

private theorem box27686_24_gram295_run : box27686_24_gram294_left.bind (run row27686Orientation.signs 3 0x439191749731) = box27686_24_gram295_run0 :=
  box27686_24_gram295_run0_eq

private def box27686_24_gram295_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram295_run0 0 0 1 7 (-94769787918477) false).map Grid.toRows)
private def box27686_24_gram295_left : Option (Grid 12) := box27686_24_gram295_leftRows.map Grid.ofRows
private theorem box27686_24_gram295_left_eq : splitChild? row27686Orientation.signs box27686_24_gram295_run0 0 0 1 7 (-94769787918477) false = box27686_24_gram295_left := by decide +kernel

private def box27686_24_gram295_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram295_run0 0 0 1 7 (-94769787918477) true).map Grid.toRows)
private def box27686_24_gram295_right : Option (Grid 12) := box27686_24_gram295_rightRows.map Grid.ofRows
private theorem box27686_24_gram295_right_eq : splitChild? row27686Orientation.signs box27686_24_gram295_run0 0 0 1 7 (-94769787918477) true = box27686_24_gram295_right := by decide +kernel

private def box27686_24_gram296_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram295_left.bind (run row27686Orientation.signs 3 0x714343717341))).map Grid.toRows)
private def box27686_24_gram296_run0 : Option (Grid 12) := box27686_24_gram296_run0Rows.map Grid.ofRows
private theorem box27686_24_gram296_run0_eq : (box27686_24_gram295_left.bind (run row27686Orientation.signs 3 0x714343717341)) = box27686_24_gram296_run0 := by decide +kernel

private theorem box27686_24_gram296_run : box27686_24_gram295_left.bind (run row27686Orientation.signs 3 0x714343717341) = box27686_24_gram296_run0 :=
  box27686_24_gram296_run0_eq

def box27686_24_gram296 : Tree 12 := .close 3 0x714343717341
private theorem box27686_24_gram296_checked : box27686_24_gram296.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram295_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram296_run (by decide +kernel)

private def box27686_24_gram297_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram295_right.bind (run row27686Orientation.signs 4 0x734143a7a471a371))).map Grid.toRows)
private def box27686_24_gram297_run0 : Option (Grid 12) := box27686_24_gram297_run0Rows.map Grid.ofRows
private theorem box27686_24_gram297_run0_eq : (box27686_24_gram295_right.bind (run row27686Orientation.signs 4 0x734143a7a471a371)) = box27686_24_gram297_run0 := by decide +kernel

private theorem box27686_24_gram297_run : box27686_24_gram295_right.bind (run row27686Orientation.signs 4 0x734143a7a471a371) = box27686_24_gram297_run0 :=
  box27686_24_gram297_run0_eq

def box27686_24_gram297 : Tree 12 := .close 4 0x734143a7a471a371
private theorem box27686_24_gram297_checked : box27686_24_gram297.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram295_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram297_run (by decide +kernel)

def box27686_24_gram295 : Tree 12 := .split 3 0x439191749731 1 7 (-94769787918477) box27686_24_gram296 box27686_24_gram297
private theorem box27686_24_gram295_checked : box27686_24_gram295.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram294_left = true :=
  Tree.checkToFrom_split_eq box27686_24_gram295_run box27686_24_gram295_left_eq box27686_24_gram295_right_eq box27686_24_gram296_checked box27686_24_gram297_checked

private theorem box27686_24_gram298_run : box27686_24_gram294_right.bind (run row27686Orientation.signs 0 0x0) = box27686_24_gram294_right :=
  run_from_zero row27686Orientation.signs 0 box27686_24_gram294_right

private def box27686_24_gram298_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram294_right 0 0 1 7 (-94769787918477) false).map Grid.toRows)
private def box27686_24_gram298_left : Option (Grid 12) := box27686_24_gram298_leftRows.map Grid.ofRows
private theorem box27686_24_gram298_left_eq : splitChild? row27686Orientation.signs box27686_24_gram294_right 0 0 1 7 (-94769787918477) false = box27686_24_gram298_left := by decide +kernel

private def box27686_24_gram298_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram294_right 0 0 1 7 (-94769787918477) true).map Grid.toRows)
private def box27686_24_gram298_right : Option (Grid 12) := box27686_24_gram298_rightRows.map Grid.ofRows
private theorem box27686_24_gram298_right_eq : splitChild? row27686Orientation.signs box27686_24_gram294_right 0 0 1 7 (-94769787918477) true = box27686_24_gram298_right := by decide +kernel

private def box27686_24_gram299_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram298_left.bind (run row27686Orientation.signs 17 0x879398319173974097417341403191434371437587a375a15471a371537197317031))).map Grid.toRows)
private def box27686_24_gram299_run0 : Option (Grid 12) := box27686_24_gram299_run0Rows.map Grid.ofRows
private theorem box27686_24_gram299_run0_eq : (box27686_24_gram298_left.bind (run row27686Orientation.signs 17 0x879398319173974097417341403191434371437587a375a15471a371537197317031)) = box27686_24_gram299_run0 := by decide +kernel

private theorem box27686_24_gram299_run : box27686_24_gram298_left.bind (run row27686Orientation.signs 17 0x879398319173974097417341403191434371437587a375a15471a371537197317031) = box27686_24_gram299_run0 :=
  box27686_24_gram299_run0_eq

private def box27686_24_gram299_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram299_run0 0 0 1 10 (94769787918475) false).map Grid.toRows)
private def box27686_24_gram299_left : Option (Grid 12) := box27686_24_gram299_leftRows.map Grid.ofRows
private theorem box27686_24_gram299_left_eq : splitChild? row27686Orientation.signs box27686_24_gram299_run0 0 0 1 10 (94769787918475) false = box27686_24_gram299_left := by decide +kernel

private def box27686_24_gram299_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram299_run0 0 0 1 10 (94769787918475) true).map Grid.toRows)
private def box27686_24_gram299_right : Option (Grid 12) := box27686_24_gram299_rightRows.map Grid.ofRows
private theorem box27686_24_gram299_right_eq : splitChild? row27686Orientation.signs box27686_24_gram299_run0 0 0 1 10 (94769787918475) true = box27686_24_gram299_right := by decide +kernel

private def box27686_24_gram300_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram299_left.bind (run row27686Orientation.signs 6 0x8174849387a19871817387a1))).map Grid.toRows)
private def box27686_24_gram300_run0 : Option (Grid 12) := box27686_24_gram300_run0Rows.map Grid.ofRows
private theorem box27686_24_gram300_run0_eq : (box27686_24_gram299_left.bind (run row27686Orientation.signs 6 0x8174849387a19871817387a1)) = box27686_24_gram300_run0 := by decide +kernel

private theorem box27686_24_gram300_run : box27686_24_gram299_left.bind (run row27686Orientation.signs 6 0x8174849387a19871817387a1) = box27686_24_gram300_run0 :=
  box27686_24_gram300_run0_eq

def box27686_24_gram300 : Tree 12 := .close 6 0x8174849387a19871817387a1
private theorem box27686_24_gram300_checked : box27686_24_gram300.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram299_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram300_run (by decide +kernel)

private def box27686_24_gram301_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram299_right.bind (run row27686Orientation.signs 6 0x987187a187a3a341a471a371))).map Grid.toRows)
private def box27686_24_gram301_run0 : Option (Grid 12) := box27686_24_gram301_run0Rows.map Grid.ofRows
private theorem box27686_24_gram301_run0_eq : (box27686_24_gram299_right.bind (run row27686Orientation.signs 6 0x987187a187a3a341a471a371)) = box27686_24_gram301_run0 := by decide +kernel

private theorem box27686_24_gram301_run : box27686_24_gram299_right.bind (run row27686Orientation.signs 6 0x987187a187a3a341a471a371) = box27686_24_gram301_run0 :=
  box27686_24_gram301_run0_eq

private def box27686_24_gram301_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram301_run0 0 0 1 10 (106133392324145) false).map Grid.toRows)
private def box27686_24_gram301_left : Option (Grid 12) := box27686_24_gram301_leftRows.map Grid.ofRows
private theorem box27686_24_gram301_left_eq : splitChild? row27686Orientation.signs box27686_24_gram301_run0 0 0 1 10 (106133392324145) false = box27686_24_gram301_left := by decide +kernel

private def box27686_24_gram301_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram301_run0 0 0 1 10 (106133392324145) true).map Grid.toRows)
private def box27686_24_gram301_right : Option (Grid 12) := box27686_24_gram301_rightRows.map Grid.ofRows
private theorem box27686_24_gram301_right_eq : splitChild? row27686Orientation.signs box27686_24_gram301_run0 0 0 1 10 (106133392324145) true = box27686_24_gram301_right := by decide +kernel

private def box27686_24_gram302_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram301_left.bind (run row27686Orientation.signs 10 0xa184817487a184a1a48181748493987387a1a471))).map Grid.toRows)
private def box27686_24_gram302_run0 : Option (Grid 12) := box27686_24_gram302_run0Rows.map Grid.ofRows
private theorem box27686_24_gram302_run0_eq : (box27686_24_gram301_left.bind (run row27686Orientation.signs 10 0xa184817487a184a1a48181748493987387a1a471)) = box27686_24_gram302_run0 := by decide +kernel

private theorem box27686_24_gram302_run : box27686_24_gram301_left.bind (run row27686Orientation.signs 10 0xa184817487a184a1a48181748493987387a1a471) = box27686_24_gram302_run0 :=
  box27686_24_gram302_run0_eq

def box27686_24_gram302 : Tree 12 := .close 10 0xa184817487a184a1a48181748493987387a1a471
private theorem box27686_24_gram302_checked : box27686_24_gram302.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram301_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram302_run (by decide +kernel)

private def box27686_24_gram303_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram301_right.bind (run row27686Orientation.signs 7 0x847187a38493a983a371a341a041))).map Grid.toRows)
private def box27686_24_gram303_run0 : Option (Grid 12) := box27686_24_gram303_run0Rows.map Grid.ofRows
private theorem box27686_24_gram303_run0_eq : (box27686_24_gram301_right.bind (run row27686Orientation.signs 7 0x847187a38493a983a371a341a041)) = box27686_24_gram303_run0 := by decide +kernel

private theorem box27686_24_gram303_run : box27686_24_gram301_right.bind (run row27686Orientation.signs 7 0x847187a38493a983a371a341a041) = box27686_24_gram303_run0 :=
  box27686_24_gram303_run0_eq

private def box27686_24_gram303_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram303_run0 0 0 1 7 (-106133392324147) false).map Grid.toRows)
private def box27686_24_gram303_left : Option (Grid 12) := box27686_24_gram303_leftRows.map Grid.ofRows
private theorem box27686_24_gram303_left_eq : splitChild? row27686Orientation.signs box27686_24_gram303_run0 0 0 1 7 (-106133392324147) false = box27686_24_gram303_left := by decide +kernel

private def box27686_24_gram303_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram303_run0 0 0 1 7 (-106133392324147) true).map Grid.toRows)
private def box27686_24_gram303_right : Option (Grid 12) := box27686_24_gram303_rightRows.map Grid.ofRows
private theorem box27686_24_gram303_right_eq : splitChild? row27686Orientation.signs box27686_24_gram303_run0 0 0 1 7 (-106133392324147) true = box27686_24_gram303_right := by decide +kernel

private def box27686_24_gram304_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram303_left.bind (run row27686Orientation.signs 9 0x817487a38493987397a1a371437187417341))).map Grid.toRows)
private def box27686_24_gram304_run0 : Option (Grid 12) := box27686_24_gram304_run0Rows.map Grid.ofRows
private theorem box27686_24_gram304_run0_eq : (box27686_24_gram303_left.bind (run row27686Orientation.signs 9 0x817487a38493987397a1a371437187417341)) = box27686_24_gram304_run0 := by decide +kernel

private theorem box27686_24_gram304_run : box27686_24_gram303_left.bind (run row27686Orientation.signs 9 0x817487a38493987397a1a371437187417341) = box27686_24_gram304_run0 :=
  box27686_24_gram304_run0_eq

def box27686_24_gram304 : Tree 12 := .close 9 0x817487a38493987397a1a371437187417341
private theorem box27686_24_gram304_checked : box27686_24_gram304.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram303_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram304_run (by decide +kernel)

private def box27686_24_gram305_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram303_right.bind (run row27686Orientation.signs 16 0x40a880a4a09480a38493a9839873a073804397a1a471a3714371874173419140))).map Grid.toRows)
private def box27686_24_gram305_run0 : Option (Grid 12) := box27686_24_gram305_run0Rows.map Grid.ofRows
private theorem box27686_24_gram305_run0_eq : (box27686_24_gram303_right.bind (run row27686Orientation.signs 16 0x40a880a4a09480a38493a9839873a073804397a1a471a3714371874173419140)) = box27686_24_gram305_run0 := by decide +kernel

private theorem box27686_24_gram305_run : box27686_24_gram303_right.bind (run row27686Orientation.signs 16 0x40a880a4a09480a38493a9839873a073804397a1a471a3714371874173419140) = box27686_24_gram305_run0 :=
  box27686_24_gram305_run0_eq

def box27686_24_gram305 : Tree 12 := .close 16 0x40a880a4a09480a38493a9839873a073804397a1a471a3714371874173419140
private theorem box27686_24_gram305_checked : box27686_24_gram305.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram303_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram305_run (by decide +kernel)

def box27686_24_gram303 : Tree 12 := .split 7 0x847187a38493a983a371a341a041 1 7 (-106133392324147) box27686_24_gram304 box27686_24_gram305
private theorem box27686_24_gram303_checked : box27686_24_gram303.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram301_right = true :=
  Tree.checkToFrom_split_eq box27686_24_gram303_run box27686_24_gram303_left_eq box27686_24_gram303_right_eq box27686_24_gram304_checked box27686_24_gram305_checked

def box27686_24_gram301 : Tree 12 := .split 6 0x987187a187a3a341a471a371 1 10 (106133392324145) box27686_24_gram302 box27686_24_gram303
private theorem box27686_24_gram301_checked : box27686_24_gram301.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram299_right = true :=
  Tree.checkToFrom_split_eq box27686_24_gram301_run box27686_24_gram301_left_eq box27686_24_gram301_right_eq box27686_24_gram302_checked box27686_24_gram303_checked

def box27686_24_gram299 : Tree 12 := .split 17 0x879398319173974097417341403191434371437587a375a15471a371537197317031 1 10 (94769787918475) box27686_24_gram300 box27686_24_gram301
private theorem box27686_24_gram299_checked : box27686_24_gram299.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram298_left = true :=
  Tree.checkToFrom_split_eq box27686_24_gram299_run box27686_24_gram299_left_eq box27686_24_gram299_right_eq box27686_24_gram300_checked box27686_24_gram301_checked

private def box27686_24_gram306_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram298_right.bind (run row27686Orientation.signs 4 0x327087a3a3717031))).map Grid.toRows)
private def box27686_24_gram306_run0 : Option (Grid 12) := box27686_24_gram306_run0Rows.map Grid.ofRows
private theorem box27686_24_gram306_run0_eq : (box27686_24_gram298_right.bind (run row27686Orientation.signs 4 0x327087a3a3717031)) = box27686_24_gram306_run0 := by decide +kernel

private theorem box27686_24_gram306_run : box27686_24_gram298_right.bind (run row27686Orientation.signs 4 0x327087a3a3717031) = box27686_24_gram306_run0 :=
  box27686_24_gram306_run0_eq

private def box27686_24_gram306_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram306_run0 0 0 1 10 (94769787918475) false).map Grid.toRows)
private def box27686_24_gram306_left : Option (Grid 12) := box27686_24_gram306_leftRows.map Grid.ofRows
private theorem box27686_24_gram306_left_eq : splitChild? row27686Orientation.signs box27686_24_gram306_run0 0 0 1 10 (94769787918475) false = box27686_24_gram306_left := by decide +kernel

private def box27686_24_gram306_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram306_run0 0 0 1 10 (94769787918475) true).map Grid.toRows)
private def box27686_24_gram306_right : Option (Grid 12) := box27686_24_gram306_rightRows.map Grid.ofRows
private theorem box27686_24_gram306_right_eq : splitChild? row27686Orientation.signs box27686_24_gram306_run0 0 0 1 10 (94769787918475) true = box27686_24_gram306_right := by decide +kernel

private def box27686_24_gram307_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram306_left.bind (run row27686Orientation.signs 32 0xb39898738173217387a197418741914021303210917497838173217387a18741213032108173217387a18741213032108173217387a18741213032108173217387a1847187412130321084938173217387a18471984021303210849381732173807387a1987184719741403121303210847381732173914387a1437173412130437575a154a1a471))).map Grid.toRows)
private def box27686_24_gram307_run0 : Option (Grid 12) := box27686_24_gram307_run0Rows.map Grid.ofRows
private theorem box27686_24_gram307_run0_eq : (box27686_24_gram306_left.bind (run row27686Orientation.signs 32 0xb39898738173217387a197418741914021303210917497838173217387a18741213032108173217387a18741213032108173217387a18741213032108173217387a1847187412130321084938173217387a18471984021303210849381732173807387a1987184719741403121303210847381732173914387a1437173412130437575a154a1a471)) = box27686_24_gram307_run0 := by decide +kernel

private def box27686_24_gram307_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram307_run0.bind (run row27686Orientation.signs 32 0xb39898738173217387a197418741914021303210917497838173217387a18741213032108173217387a18741213032108173217387a18741213032108173217387a1847187412130))).map Grid.toRows)
private def box27686_24_gram307_run32 : Option (Grid 12) := box27686_24_gram307_run32Rows.map Grid.ofRows
private theorem box27686_24_gram307_run32_eq : (box27686_24_gram307_run0.bind (run row27686Orientation.signs 32 0xb39898738173217387a197418741914021303210917497838173217387a18741213032108173217387a18741213032108173217387a18741213032108173217387a1847187412130)) = box27686_24_gram307_run32 := by decide +kernel

private def box27686_24_gram307_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram307_run32.bind (run row27686Orientation.signs 4 0xb398987381732173))).map Grid.toRows)
private def box27686_24_gram307_run64 : Option (Grid 12) := box27686_24_gram307_run64Rows.map Grid.ofRows
private theorem box27686_24_gram307_run64_eq : (box27686_24_gram307_run32.bind (run row27686Orientation.signs 4 0xb398987381732173)) = box27686_24_gram307_run64 := by decide +kernel

private theorem box27686_24_gram307_run : box27686_24_gram306_left.bind (run row27686Orientation.signs 68 0xb39898738173217387a197418741914021303210917497838173217387a18741213032108173217387a18741213032108173217387a18741213032108173217387a1847187412130321084938173217387a18471984021303210849381732173807387a1987184719741403121303210847381732173914387a1437173412130437575a154a1a471) = box27686_24_gram307_run64 :=
  run_from_eq row27686Orientation.signs 32 36 0xb39898738173217387a197418741914021303210917497838173217387a18741213032108173217387a18741213032108173217387a18741213032108173217387a1847187412130321084938173217387a18471984021303210849381732173807387a1987184719741403121303210847381732173914387a1437173412130437575a154a1a471 box27686_24_gram307_run0_eq (run_from_eq row27686Orientation.signs 32 4 0xb39898738173217387a197418741914021303210917497838173217387a18741213032108173217387a18741213032108173217387a18741213032108173217387a1847187412130 box27686_24_gram307_run32_eq (box27686_24_gram307_run64_eq))

private def box27686_24_gram307_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram307_run64 0 0 1 7 (-83406183512807) false).map Grid.toRows)
private def box27686_24_gram307_left : Option (Grid 12) := box27686_24_gram307_leftRows.map Grid.ofRows
private theorem box27686_24_gram307_left_eq : splitChild? row27686Orientation.signs box27686_24_gram307_run64 0 0 1 7 (-83406183512807) false = box27686_24_gram307_left := by decide +kernel

private def box27686_24_gram307_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram307_run64 0 0 1 7 (-83406183512807) true).map Grid.toRows)
private def box27686_24_gram307_right : Option (Grid 12) := box27686_24_gram307_rightRows.map Grid.ofRows
private theorem box27686_24_gram307_right_eq : splitChild? row27686Orientation.signs box27686_24_gram307_run64 0 0 1 7 (-83406183512807) true = box27686_24_gram307_right := by decide +kernel

private def box27686_24_gram308_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram307_left.bind (run row27686Orientation.signs 6 0xa18481748493a47184714371))).map Grid.toRows)
private def box27686_24_gram308_run0 : Option (Grid 12) := box27686_24_gram308_run0Rows.map Grid.ofRows
private theorem box27686_24_gram308_run0_eq : (box27686_24_gram307_left.bind (run row27686Orientation.signs 6 0xa18481748493a47184714371)) = box27686_24_gram308_run0 := by decide +kernel

private theorem box27686_24_gram308_run : box27686_24_gram307_left.bind (run row27686Orientation.signs 6 0xa18481748493a47184714371) = box27686_24_gram308_run0 :=
  box27686_24_gram308_run0_eq

def box27686_24_gram308 : Tree 12 := .close 6 0xa18481748493a47184714371
private theorem box27686_24_gram308_checked : box27686_24_gram308.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram307_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram308_run (by decide +kernel)

private def box27686_24_gram309_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram307_right.bind (run row27686Orientation.signs 32 0xb763b7537653b5626352b732753275a1537173416320321071a8b398a18752b6b265b28481749873b573827352732173607287a1b781b48184715371974187414231914021303210b398b1984287b7947094b18491748493b1939783908382738173217380739843914387a175a18471437187417341703121303210))).map Grid.toRows)
private def box27686_24_gram309_run0 : Option (Grid 12) := box27686_24_gram309_run0Rows.map Grid.ofRows
private theorem box27686_24_gram309_run0_eq : (box27686_24_gram307_right.bind (run row27686Orientation.signs 32 0xb763b7537653b5626352b732753275a1537173416320321071a8b398a18752b6b265b28481749873b573827352732173607287a1b781b48184715371974187414231914021303210b398b1984287b7947094b18491748493b1939783908382738173217380739843914387a175a18471437187417341703121303210)) = box27686_24_gram309_run0 := by decide +kernel

private def box27686_24_gram309_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram309_run0.bind (run row27686Orientation.signs 30 0xb763b7537653b5626352b732753275a1537173416320321071a8b398a18752b6b265b28481749873b573827352732173607287a1b781b48184715371))).map Grid.toRows)
private def box27686_24_gram309_run32 : Option (Grid 12) := box27686_24_gram309_run32Rows.map Grid.ofRows
private theorem box27686_24_gram309_run32_eq : (box27686_24_gram309_run0.bind (run row27686Orientation.signs 30 0xb763b7537653b5626352b732753275a1537173416320321071a8b398a18752b6b265b28481749873b573827352732173607287a1b781b48184715371)) = box27686_24_gram309_run32 := by decide +kernel

private theorem box27686_24_gram309_run : box27686_24_gram307_right.bind (run row27686Orientation.signs 62 0xb763b7537653b5626352b732753275a1537173416320321071a8b398a18752b6b265b28481749873b573827352732173607287a1b781b48184715371974187414231914021303210b398b1984287b7947094b18491748493b1939783908382738173217380739843914387a175a18471437187417341703121303210) = box27686_24_gram309_run32 :=
  run_from_eq row27686Orientation.signs 32 30 0xb763b7537653b5626352b732753275a1537173416320321071a8b398a18752b6b265b28481749873b573827352732173607287a1b781b48184715371974187414231914021303210b398b1984287b7947094b18491748493b1939783908382738173217380739843914387a175a18471437187417341703121303210 box27686_24_gram309_run0_eq (box27686_24_gram309_run32_eq)

def box27686_24_gram309 : Tree 12 := .close 62 0xb763b7537653b5626352b732753275a1537173416320321071a8b398a18752b6b265b28481749873b573827352732173607287a1b781b48184715371974187414231914021303210b398b1984287b7947094b18491748493b1939783908382738173217380739843914387a175a18471437187417341703121303210
private theorem box27686_24_gram309_checked : box27686_24_gram309.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram307_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram309_run (by decide +kernel)

def box27686_24_gram307 : Tree 12 := .split 68 0xb39898738173217387a197418741914021303210917497838173217387a18741213032108173217387a18741213032108173217387a18741213032108173217387a1847187412130321084938173217387a18471984021303210849381732173807387a1987184719741403121303210847381732173914387a1437173412130437575a154a1a471 1 7 (-83406183512807) box27686_24_gram308 box27686_24_gram309
private theorem box27686_24_gram307_checked : box27686_24_gram307.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram306_left = true :=
  Tree.checkToFrom_split_eq box27686_24_gram307_run box27686_24_gram307_left_eq box27686_24_gram307_right_eq box27686_24_gram308_checked box27686_24_gram309_checked

private def box27686_24_gram310_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram306_right.bind (run row27686Orientation.signs 9 0x91404031914343714375957475a154a1a471))).map Grid.toRows)
private def box27686_24_gram310_run0 : Option (Grid 12) := box27686_24_gram310_run0Rows.map Grid.ofRows
private theorem box27686_24_gram310_run0_eq : (box27686_24_gram306_right.bind (run row27686Orientation.signs 9 0x91404031914343714375957475a154a1a471)) = box27686_24_gram310_run0 := by decide +kernel

private theorem box27686_24_gram310_run : box27686_24_gram306_right.bind (run row27686Orientation.signs 9 0x91404031914343714375957475a154a1a471) = box27686_24_gram310_run0 :=
  box27686_24_gram310_run0_eq

private def box27686_24_gram310_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram310_run0 0 0 1 7 (-83406183512807) false).map Grid.toRows)
private def box27686_24_gram310_left : Option (Grid 12) := box27686_24_gram310_leftRows.map Grid.ofRows
private theorem box27686_24_gram310_left_eq : splitChild? row27686Orientation.signs box27686_24_gram310_run0 0 0 1 7 (-83406183512807) false = box27686_24_gram310_left := by decide +kernel

private def box27686_24_gram310_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram310_run0 0 0 1 7 (-83406183512807) true).map Grid.toRows)
private def box27686_24_gram310_right : Option (Grid 12) := box27686_24_gram310_rightRows.map Grid.ofRows
private theorem box27686_24_gram310_right_eq : splitChild? row27686Orientation.signs box27686_24_gram310_run0 0 0 1 7 (-83406183512807) true = box27686_24_gram310_right := by decide +kernel

private def box27686_24_gram311_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram310_left.bind (run row27686Orientation.signs 32 0xb562b532b281b398b19852b6b175b265b284b184b4939873b573827352738173b352b73287a1b78184718741423121303210b7a8b398b198b2659873b57352738173217387a1ba81b78187413210b398b19898738173217387a184718741213032108173217387a1817387a1874121303210b7948493b19398739173817321738741973197403210b39884939873817321739871537170314031974091402130321087a375a32173904375a1a37143719741734170312130))).map Grid.toRows)
private def box27686_24_gram311_run0 : Option (Grid 12) := box27686_24_gram311_run0Rows.map Grid.ofRows
private theorem box27686_24_gram311_run0_eq : (box27686_24_gram310_left.bind (run row27686Orientation.signs 32 0xb562b532b281b398b19852b6b175b265b284b184b4939873b573827352738173b352b73287a1b78184718741423121303210b7a8b398b198b2659873b57352738173217387a1ba81b78187413210b398b19898738173217387a184718741213032108173217387a1817387a1874121303210b7948493b19398739173817321738741973197403210b39884939873817321739871537170314031974091402130321087a375a32173904375a1a37143719741734170312130)) = box27686_24_gram311_run0 := by decide +kernel

private def box27686_24_gram311_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram311_run0.bind (run row27686Orientation.signs 32 0xb562b532b281b398b19852b6b175b265b284b184b4939873b573827352738173b352b73287a1b78184718741423121303210b7a8b398b198b2659873b57352738173217387a1ba81b78187413210b398b19898738173217387a184718741213032108173217387a1817387a1874121303210b7948493b193))).map Grid.toRows)
private def box27686_24_gram311_run32 : Option (Grid 12) := box27686_24_gram311_run32Rows.map Grid.ofRows
private theorem box27686_24_gram311_run32_eq : (box27686_24_gram311_run0.bind (run row27686Orientation.signs 32 0xb562b532b281b398b19852b6b175b265b284b184b4939873b573827352738173b352b73287a1b78184718741423121303210b7a8b398b198b2659873b57352738173217387a1ba81b78187413210b398b19898738173217387a184718741213032108173217387a1817387a1874121303210b7948493b193)) = box27686_24_gram311_run32 := by decide +kernel

private def box27686_24_gram311_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram311_run32.bind (run row27686Orientation.signs 28 0xb562b532b281b398b19852b6b175b265b284b184b4939873b573827352738173b352b73287a1b78184718741423121303210b7a8b398b198))).map Grid.toRows)
private def box27686_24_gram311_run64 : Option (Grid 12) := box27686_24_gram311_run64Rows.map Grid.ofRows
private theorem box27686_24_gram311_run64_eq : (box27686_24_gram311_run32.bind (run row27686Orientation.signs 28 0xb562b532b281b398b19852b6b175b265b284b184b4939873b573827352738173b352b73287a1b78184718741423121303210b7a8b398b198)) = box27686_24_gram311_run64 := by decide +kernel

private theorem box27686_24_gram311_run : box27686_24_gram310_left.bind (run row27686Orientation.signs 92 0xb562b532b281b398b19852b6b175b265b284b184b4939873b573827352738173b352b73287a1b78184718741423121303210b7a8b398b198b2659873b57352738173217387a1ba81b78187413210b398b19898738173217387a184718741213032108173217387a1817387a1874121303210b7948493b19398739173817321738741973197403210b39884939873817321739871537170314031974091402130321087a375a32173904375a1a37143719741734170312130) = box27686_24_gram311_run64 :=
  run_from_eq row27686Orientation.signs 32 60 0xb562b532b281b398b19852b6b175b265b284b184b4939873b573827352738173b352b73287a1b78184718741423121303210b7a8b398b198b2659873b57352738173217387a1ba81b78187413210b398b19898738173217387a184718741213032108173217387a1817387a1874121303210b7948493b19398739173817321738741973197403210b39884939873817321739871537170314031974091402130321087a375a32173904375a1a37143719741734170312130 box27686_24_gram311_run0_eq (run_from_eq row27686Orientation.signs 32 28 0xb562b532b281b398b19852b6b175b265b284b184b4939873b573827352738173b352b73287a1b78184718741423121303210b7a8b398b198b2659873b57352738173217387a1ba81b78187413210b398b19898738173217387a184718741213032108173217387a1817387a1874121303210b7948493b193 box27686_24_gram311_run32_eq (box27686_24_gram311_run64_eq))

def box27686_24_gram311 : Tree 12 := .close 92 0xb562b532b281b398b19852b6b175b265b284b184b4939873b573827352738173b352b73287a1b78184718741423121303210b7a8b398b198b2659873b57352738173217387a1ba81b78187413210b398b19898738173217387a184718741213032108173217387a1817387a1874121303210b7948493b19398739173817321738741973197403210b39884939873817321739871537170314031974091402130321087a375a32173904375a1a37143719741734170312130
private theorem box27686_24_gram311_checked : box27686_24_gram311.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram310_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram311_run (by decide +kernel)

private def box27686_24_gram312_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram310_right.bind (run row27686Orientation.signs 32 0x879352739173217363529740213032105273217370322130321021732130321021739871974021303210a9839273217370329871213063203210217360529741973191402130321052732173a07350739043647253714231703140312130321087a375a32173914375a1a471a371437173412130))).map Grid.toRows)
private def box27686_24_gram312_run0 : Option (Grid 12) := box27686_24_gram312_run0Rows.map Grid.ofRows
private theorem box27686_24_gram312_run0_eq : (box27686_24_gram310_right.bind (run row27686Orientation.signs 32 0x879352739173217363529740213032105273217370322130321021732130321021739871974021303210a9839273217370329871213063203210217360529741973191402130321052732173a07350739043647253714231703140312130321087a375a32173914375a1a471a371437173412130)) = box27686_24_gram312_run0 := by decide +kernel

private def box27686_24_gram312_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram312_run0.bind (run row27686Orientation.signs 26 0x879352739173217363529740213032105273217370322130321021732130321021739871974021303210a9839273217370329871))).map Grid.toRows)
private def box27686_24_gram312_run32 : Option (Grid 12) := box27686_24_gram312_run32Rows.map Grid.ofRows
private theorem box27686_24_gram312_run32_eq : (box27686_24_gram312_run0.bind (run row27686Orientation.signs 26 0x879352739173217363529740213032105273217370322130321021732130321021739871974021303210a9839273217370329871)) = box27686_24_gram312_run32 := by decide +kernel

private theorem box27686_24_gram312_run : box27686_24_gram310_right.bind (run row27686Orientation.signs 58 0x879352739173217363529740213032105273217370322130321021732130321021739871974021303210a9839273217370329871213063203210217360529741973191402130321052732173a07350739043647253714231703140312130321087a375a32173914375a1a471a371437173412130) = box27686_24_gram312_run32 :=
  run_from_eq row27686Orientation.signs 32 26 0x879352739173217363529740213032105273217370322130321021732130321021739871974021303210a9839273217370329871213063203210217360529741973191402130321052732173a07350739043647253714231703140312130321087a375a32173914375a1a471a371437173412130 box27686_24_gram312_run0_eq (box27686_24_gram312_run32_eq)

private def box27686_24_gram312_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram312_run32 0 0 1 10 (106133392324145) false).map Grid.toRows)
private def box27686_24_gram312_left : Option (Grid 12) := box27686_24_gram312_leftRows.map Grid.ofRows
private theorem box27686_24_gram312_left_eq : splitChild? row27686Orientation.signs box27686_24_gram312_run32 0 0 1 10 (106133392324145) false = box27686_24_gram312_left := by decide +kernel

private def box27686_24_gram312_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram312_run32 0 0 1 10 (106133392324145) true).map Grid.toRows)
private def box27686_24_gram312_right : Option (Grid 12) := box27686_24_gram312_rightRows.map Grid.ofRows
private theorem box27686_24_gram312_right_eq : splitChild? row27686Orientation.signs box27686_24_gram312_run32 0 0 1 10 (106133392324145) true = box27686_24_gram312_right := by decide +kernel

private def box27686_24_gram313_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram312_left.bind (run row27686Orientation.signs 32 0x63a996b898b696a598739573a65396726352a97195715371a6218621974086b961a598a387a392a382a3a9839873a2738273527381732173a653967263527632703287a175a1a971a37192103210))).map Grid.toRows)
private def box27686_24_gram313_run0 : Option (Grid 12) := box27686_24_gram313_run0Rows.map Grid.ofRows
private theorem box27686_24_gram313_run0_eq : (box27686_24_gram312_left.bind (run row27686Orientation.signs 32 0x63a996b898b696a598739573a65396726352a97195715371a6218621974086b961a598a387a392a382a3a9839873a2738273527381732173a653967263527632703287a175a1a971a37192103210)) = box27686_24_gram313_run0 := by decide +kernel

private def box27686_24_gram313_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram313_run0.bind (run row27686Orientation.signs 7 0x63a996b898b696a598739573a653))).map Grid.toRows)
private def box27686_24_gram313_run32 : Option (Grid 12) := box27686_24_gram313_run32Rows.map Grid.ofRows
private theorem box27686_24_gram313_run32_eq : (box27686_24_gram313_run0.bind (run row27686Orientation.signs 7 0x63a996b898b696a598739573a653)) = box27686_24_gram313_run32 := by decide +kernel

private theorem box27686_24_gram313_run : box27686_24_gram312_left.bind (run row27686Orientation.signs 39 0x63a996b898b696a598739573a65396726352a97195715371a6218621974086b961a598a387a392a382a3a9839873a2738273527381732173a653967263527632703287a175a1a971a37192103210) = box27686_24_gram313_run32 :=
  run_from_eq row27686Orientation.signs 32 7 0x63a996b898b696a598739573a65396726352a97195715371a6218621974086b961a598a387a392a382a3a9839873a2738273527381732173a653967263527632703287a175a1a971a37192103210 box27686_24_gram313_run0_eq (box27686_24_gram313_run32_eq)

def box27686_24_gram313 : Tree 12 := .close 39 0x63a996b898b696a598739573a65396726352a97195715371a6218621974086b961a598a387a392a382a3a9839873a2738273527381732173a653967263527632703287a175a1a971a37192103210
private theorem box27686_24_gram313_checked : box27686_24_gram313.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram312_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram313_run (by decide +kernel)

private def box27686_24_gram314_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram312_right.bind (run row27686Orientation.signs 32 0x643164906190645063a960a996b898b69673769260726352763296a150415031a6218621a94086b996a392a3987382735273a6539672635261525371a0416321a94021303210a67587a392a38793a9839873a2735273763287a175a154a1a971a471a371a041))).map Grid.toRows)
private def box27686_24_gram314_run0 : Option (Grid 12) := box27686_24_gram314_run0Rows.map Grid.ofRows
private theorem box27686_24_gram314_run0_eq : (box27686_24_gram312_right.bind (run row27686Orientation.signs 32 0x643164906190645063a960a996b898b69673769260726352763296a150415031a6218621a94086b996a392a3987382735273a6539672635261525371a0416321a94021303210a67587a392a38793a9839873a2735273763287a175a154a1a971a471a371a041)) = box27686_24_gram314_run0 := by decide +kernel

private def box27686_24_gram314_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram314_run0.bind (run row27686Orientation.signs 19 0x643164906190645063a960a996b898b69673769260726352763296a150415031a6218621a940))).map Grid.toRows)
private def box27686_24_gram314_run32 : Option (Grid 12) := box27686_24_gram314_run32Rows.map Grid.ofRows
private theorem box27686_24_gram314_run32_eq : (box27686_24_gram314_run0.bind (run row27686Orientation.signs 19 0x643164906190645063a960a996b898b69673769260726352763296a150415031a6218621a940)) = box27686_24_gram314_run32 := by decide +kernel

private theorem box27686_24_gram314_run : box27686_24_gram312_right.bind (run row27686Orientation.signs 51 0x643164906190645063a960a996b898b69673769260726352763296a150415031a6218621a94086b996a392a3987382735273a6539672635261525371a0416321a94021303210a67587a392a38793a9839873a2735273763287a175a154a1a971a471a371a041) = box27686_24_gram314_run32 :=
  run_from_eq row27686Orientation.signs 32 19 0x643164906190645063a960a996b898b69673769260726352763296a150415031a6218621a94086b996a392a3987382735273a6539672635261525371a0416321a94021303210a67587a392a38793a9839873a2735273763287a175a154a1a971a471a371a041 box27686_24_gram314_run0_eq (box27686_24_gram314_run32_eq)

def box27686_24_gram314 : Tree 12 := .close 51 0x643164906190645063a960a996b898b69673769260726352763296a150415031a6218621a94086b996a392a3987382735273a6539672635261525371a0416321a94021303210a67587a392a38793a9839873a2735273763287a175a154a1a971a471a371a041
private theorem box27686_24_gram314_checked : box27686_24_gram314.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram312_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram314_run (by decide +kernel)

def box27686_24_gram312 : Tree 12 := .split 58 0x879352739173217363529740213032105273217370322130321021732130321021739871974021303210a9839273217370329871213063203210217360529741973191402130321052732173a07350739043647253714231703140312130321087a375a32173914375a1a471a371437173412130 1 10 (106133392324145) box27686_24_gram313 box27686_24_gram314
private theorem box27686_24_gram312_checked : box27686_24_gram312.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram310_right = true :=
  Tree.checkToFrom_split_eq box27686_24_gram312_run box27686_24_gram312_left_eq box27686_24_gram312_right_eq box27686_24_gram313_checked box27686_24_gram314_checked

def box27686_24_gram310 : Tree 12 := .split 9 0x91404031914343714375957475a154a1a471 1 7 (-83406183512807) box27686_24_gram311 box27686_24_gram312
private theorem box27686_24_gram310_checked : box27686_24_gram310.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram306_right = true :=
  Tree.checkToFrom_split_eq box27686_24_gram310_run box27686_24_gram310_left_eq box27686_24_gram310_right_eq box27686_24_gram311_checked box27686_24_gram312_checked

def box27686_24_gram306 : Tree 12 := .split 4 0x327087a3a3717031 1 10 (94769787918475) box27686_24_gram307 box27686_24_gram310
private theorem box27686_24_gram306_checked : box27686_24_gram306.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram298_right = true :=
  Tree.checkToFrom_split_eq box27686_24_gram306_run box27686_24_gram306_left_eq box27686_24_gram306_right_eq box27686_24_gram307_checked box27686_24_gram310_checked

def box27686_24_gram298 : Tree 12 := .split 0 0x0 1 7 (-94769787918477) box27686_24_gram299 box27686_24_gram306
private theorem box27686_24_gram298_checked : box27686_24_gram298.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram294_right = true :=
  Tree.checkToFrom_split_eq box27686_24_gram298_run box27686_24_gram298_left_eq box27686_24_gram298_right_eq box27686_24_gram299_checked box27686_24_gram306_checked

def box27686_24_gram294 : Tree 12 := .split 1 0x75a1 3 7 (-51665818543026) box27686_24_gram295 box27686_24_gram298
private theorem box27686_24_gram294_checked : box27686_24_gram294.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram284_right = true :=
  Tree.checkToFrom_split_eq box27686_24_gram294_run box27686_24_gram294_left_eq box27686_24_gram294_right_eq box27686_24_gram295_checked box27686_24_gram298_checked

def box27686_24_gram284 : Tree 12 := .split 0 0x0 1 10 (72042579107136) box27686_24_gram285 box27686_24_gram294
theorem box27686_24_gram284_checked : box27686_24_gram284.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram283_left = true :=
  Tree.checkToFrom_split_eq box27686_24_gram284_run box27686_24_gram284_left_eq box27686_24_gram284_right_eq box27686_24_gram285_checked box27686_24_gram294_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
