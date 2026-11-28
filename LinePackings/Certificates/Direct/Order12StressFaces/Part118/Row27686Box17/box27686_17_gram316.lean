module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box17.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box17.Bounds

/-! # Gram checks for row 27686 on coherence interval 17

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_17_gram316_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram315_left.bind (run row27686Orientation.signs 1 0x71a3))).map Grid.toRows)
private def box27686_17_gram316_run0 : Option (Grid 12) := box27686_17_gram316_run0Rows.map Grid.ofRows
private theorem box27686_17_gram316_run0_eq : (box27686_17_gram315_left.bind (run row27686Orientation.signs 1 0x71a3)) = box27686_17_gram316_run0 := by decide +kernel

private theorem box27686_17_gram316_run : box27686_17_gram315_left.bind (run row27686Orientation.signs 1 0x71a3) = box27686_17_gram316_run0 :=
  box27686_17_gram316_run0_eq

private def box27686_17_gram316_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram316_run0 0 0 1 10 (158609909365298) false).map Grid.toRows)
private def box27686_17_gram316_left : Option (Grid 12) := box27686_17_gram316_leftRows.map Grid.ofRows
private theorem box27686_17_gram316_left_eq : splitChild? row27686Orientation.signs box27686_17_gram316_run0 0 0 1 10 (158609909365298) false = box27686_17_gram316_left := by decide +kernel

private def box27686_17_gram316_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram316_run0 0 0 1 10 (158609909365298) true).map Grid.toRows)
private def box27686_17_gram316_right : Option (Grid 12) := box27686_17_gram316_rightRows.map Grid.ofRows
private theorem box27686_17_gram316_right_eq : splitChild? row27686Orientation.signs box27686_17_gram316_run0 0 0 1 10 (158609909365298) true = box27686_17_gram316_right := by decide +kernel

private theorem box27686_17_gram317_run : box27686_17_gram316_left.bind (run row27686Orientation.signs 0 0x0) = box27686_17_gram316_left :=
  run_from_zero row27686Orientation.signs 0 box27686_17_gram316_left

private def box27686_17_gram317_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram316_left 0 0 1 7 (-73169697523836) false).map Grid.toRows)
private def box27686_17_gram317_left : Option (Grid 12) := box27686_17_gram317_leftRows.map Grid.ofRows
private theorem box27686_17_gram317_left_eq : splitChild? row27686Orientation.signs box27686_17_gram316_left 0 0 1 7 (-73169697523836) false = box27686_17_gram317_left := by decide +kernel

private def box27686_17_gram317_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram316_left 0 0 1 7 (-73169697523836) true).map Grid.toRows)
private def box27686_17_gram317_right : Option (Grid 12) := box27686_17_gram317_rightRows.map Grid.ofRows
private theorem box27686_17_gram317_right_eq : splitChild? row27686Orientation.signs box27686_17_gram316_left 0 0 1 7 (-73169697523836) true = box27686_17_gram317_right := by decide +kernel

private def box27686_17_gram318_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram317_left.bind (run row27686Orientation.signs 4 0x437575a154a1a471))).map Grid.toRows)
private def box27686_17_gram318_run0 : Option (Grid 12) := box27686_17_gram318_run0Rows.map Grid.ofRows
private theorem box27686_17_gram318_run0_eq : (box27686_17_gram317_left.bind (run row27686Orientation.signs 4 0x437575a154a1a471)) = box27686_17_gram318_run0 := by decide +kernel

private theorem box27686_17_gram318_run : box27686_17_gram317_left.bind (run row27686Orientation.signs 4 0x437575a154a1a471) = box27686_17_gram318_run0 :=
  box27686_17_gram318_run0_eq

private def box27686_17_gram318_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram318_run0 0 0 1 10 (136776650804798) false).map Grid.toRows)
private def box27686_17_gram318_left : Option (Grid 12) := box27686_17_gram318_leftRows.map Grid.ofRows
private theorem box27686_17_gram318_left_eq : splitChild? row27686Orientation.signs box27686_17_gram318_run0 0 0 1 10 (136776650804798) false = box27686_17_gram318_left := by decide +kernel

private def box27686_17_gram318_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram318_run0 0 0 1 10 (136776650804798) true).map Grid.toRows)
private def box27686_17_gram318_right : Option (Grid 12) := box27686_17_gram318_rightRows.map Grid.ofRows
private theorem box27686_17_gram318_right_eq : splitChild? row27686Orientation.signs box27686_17_gram318_run0 0 0 1 10 (136776650804798) true = box27686_17_gram318_right := by decide +kernel

private theorem box27686_17_gram319_run : box27686_17_gram318_left.bind (run row27686Orientation.signs 0 0x0) = box27686_17_gram318_left :=
  run_from_zero row27686Orientation.signs 0 box27686_17_gram318_left

private def box27686_17_gram319_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram318_left 0 0 1 7 (-94056544884068) false).map Grid.toRows)
private def box27686_17_gram319_left : Option (Grid 12) := box27686_17_gram319_leftRows.map Grid.ofRows
private theorem box27686_17_gram319_left_eq : splitChild? row27686Orientation.signs box27686_17_gram318_left 0 0 1 7 (-94056544884068) false = box27686_17_gram319_left := by decide +kernel

private def box27686_17_gram319_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram318_left 0 0 1 7 (-94056544884068) true).map Grid.toRows)
private def box27686_17_gram319_right : Option (Grid 12) := box27686_17_gram319_rightRows.map Grid.ofRows
private theorem box27686_17_gram319_right_eq : splitChild? row27686Orientation.signs box27686_17_gram318_left 0 0 1 7 (-94056544884068) true = box27686_17_gram319_right := by decide +kernel

private def box27686_17_gram320_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram319_left.bind (run row27686Orientation.signs 3 0x714343717341))).map Grid.toRows)
private def box27686_17_gram320_run0 : Option (Grid 12) := box27686_17_gram320_run0Rows.map Grid.ofRows
private theorem box27686_17_gram320_run0_eq : (box27686_17_gram319_left.bind (run row27686Orientation.signs 3 0x714343717341)) = box27686_17_gram320_run0 := by decide +kernel

private theorem box27686_17_gram320_run : box27686_17_gram319_left.bind (run row27686Orientation.signs 3 0x714343717341) = box27686_17_gram320_run0 :=
  box27686_17_gram320_run0_eq

def box27686_17_gram320 : Tree 12 := .close 3 0x714343717341
private theorem box27686_17_gram320_checked : box27686_17_gram320.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram319_left = true :=
  Tree.checkToFrom_close_eq box27686_17_gram320_run (by decide +kernel)

private def box27686_17_gram321_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram319_right.bind (run row27686Orientation.signs 3 0x317443717341))).map Grid.toRows)
private def box27686_17_gram321_run0 : Option (Grid 12) := box27686_17_gram321_run0Rows.map Grid.ofRows
private theorem box27686_17_gram321_run0_eq : (box27686_17_gram319_right.bind (run row27686Orientation.signs 3 0x317443717341)) = box27686_17_gram321_run0 := by decide +kernel

private theorem box27686_17_gram321_run : box27686_17_gram319_right.bind (run row27686Orientation.signs 3 0x317443717341) = box27686_17_gram321_run0 :=
  box27686_17_gram321_run0_eq

def box27686_17_gram321 : Tree 12 := .close 3 0x317443717341
private theorem box27686_17_gram321_checked : box27686_17_gram321.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram319_right = true :=
  Tree.checkToFrom_close_eq box27686_17_gram321_run (by decide +kernel)

def box27686_17_gram319 : Tree 12 := .split 0 0x0 1 7 (-94056544884068) box27686_17_gram320 box27686_17_gram321
private theorem box27686_17_gram319_checked : box27686_17_gram319.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram318_left = true :=
  Tree.checkToFrom_split_eq box27686_17_gram319_run box27686_17_gram319_left_eq box27686_17_gram319_right_eq box27686_17_gram320_checked box27686_17_gram321_checked

private theorem box27686_17_gram322_run : box27686_17_gram318_right.bind (run row27686Orientation.signs 0 0x0) = box27686_17_gram318_right :=
  run_from_zero row27686Orientation.signs 0 box27686_17_gram318_right

private def box27686_17_gram322_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram318_right 0 0 1 7 (-94056544884068) false).map Grid.toRows)
private def box27686_17_gram322_left : Option (Grid 12) := box27686_17_gram322_leftRows.map Grid.ofRows
private theorem box27686_17_gram322_left_eq : splitChild? row27686Orientation.signs box27686_17_gram318_right 0 0 1 7 (-94056544884068) false = box27686_17_gram322_left := by decide +kernel

private def box27686_17_gram322_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram318_right 0 0 1 7 (-94056544884068) true).map Grid.toRows)
private def box27686_17_gram322_right : Option (Grid 12) := box27686_17_gram322_rightRows.map Grid.ofRows
private theorem box27686_17_gram322_right_eq : splitChild? row27686Orientation.signs box27686_17_gram318_right 0 0 1 7 (-94056544884068) true = box27686_17_gram322_right := by decide +kernel

private def box27686_17_gram323_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram322_left.bind (run row27686Orientation.signs 3 0x714343717341))).map Grid.toRows)
private def box27686_17_gram323_run0 : Option (Grid 12) := box27686_17_gram323_run0Rows.map Grid.ofRows
private theorem box27686_17_gram323_run0_eq : (box27686_17_gram322_left.bind (run row27686Orientation.signs 3 0x714343717341)) = box27686_17_gram323_run0 := by decide +kernel

private theorem box27686_17_gram323_run : box27686_17_gram322_left.bind (run row27686Orientation.signs 3 0x714343717341) = box27686_17_gram323_run0 :=
  box27686_17_gram323_run0_eq

def box27686_17_gram323 : Tree 12 := .close 3 0x714343717341
private theorem box27686_17_gram323_checked : box27686_17_gram323.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram322_left = true :=
  Tree.checkToFrom_close_eq box27686_17_gram323_run (by decide +kernel)

private def box27686_17_gram324_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram322_right.bind (run row27686Orientation.signs 3 0x317443717341))).map Grid.toRows)
private def box27686_17_gram324_run0 : Option (Grid 12) := box27686_17_gram324_run0Rows.map Grid.ofRows
private theorem box27686_17_gram324_run0_eq : (box27686_17_gram322_right.bind (run row27686Orientation.signs 3 0x317443717341)) = box27686_17_gram324_run0 := by decide +kernel

private theorem box27686_17_gram324_run : box27686_17_gram322_right.bind (run row27686Orientation.signs 3 0x317443717341) = box27686_17_gram324_run0 :=
  box27686_17_gram324_run0_eq

def box27686_17_gram324 : Tree 12 := .close 3 0x317443717341
private theorem box27686_17_gram324_checked : box27686_17_gram324.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram322_right = true :=
  Tree.checkToFrom_close_eq box27686_17_gram324_run (by decide +kernel)

def box27686_17_gram322 : Tree 12 := .split 0 0x0 1 7 (-94056544884068) box27686_17_gram323 box27686_17_gram324
private theorem box27686_17_gram322_checked : box27686_17_gram322.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram318_right = true :=
  Tree.checkToFrom_split_eq box27686_17_gram322_run box27686_17_gram322_left_eq box27686_17_gram322_right_eq box27686_17_gram323_checked box27686_17_gram324_checked

def box27686_17_gram318 : Tree 12 := .split 4 0x437575a154a1a471 1 10 (136776650804798) box27686_17_gram319 box27686_17_gram322
private theorem box27686_17_gram318_checked : box27686_17_gram318.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram317_left = true :=
  Tree.checkToFrom_split_eq box27686_17_gram318_run box27686_17_gram318_left_eq box27686_17_gram318_right_eq box27686_17_gram319_checked box27686_17_gram322_checked

private def box27686_17_gram325_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram317_right.bind (run row27686Orientation.signs 7 0x2130703232707032a471a3717031))).map Grid.toRows)
private def box27686_17_gram325_run0 : Option (Grid 12) := box27686_17_gram325_run0Rows.map Grid.ofRows
private theorem box27686_17_gram325_run0_eq : (box27686_17_gram317_right.bind (run row27686Orientation.signs 7 0x2130703232707032a471a3717031)) = box27686_17_gram325_run0 := by decide +kernel

private theorem box27686_17_gram325_run : box27686_17_gram317_right.bind (run row27686Orientation.signs 7 0x2130703232707032a471a3717031) = box27686_17_gram325_run0 :=
  box27686_17_gram325_run0_eq

private def box27686_17_gram325_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram325_run0 0 0 3 7 (-55197468148198) false).map Grid.toRows)
private def box27686_17_gram325_left : Option (Grid 12) := box27686_17_gram325_leftRows.map Grid.ofRows
private theorem box27686_17_gram325_left_eq : splitChild? row27686Orientation.signs box27686_17_gram325_run0 0 0 3 7 (-55197468148198) false = box27686_17_gram325_left := by decide +kernel

private def box27686_17_gram325_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram325_run0 0 0 3 7 (-55197468148198) true).map Grid.toRows)
private def box27686_17_gram325_right : Option (Grid 12) := box27686_17_gram325_rightRows.map Grid.ofRows
private theorem box27686_17_gram325_right_eq : splitChild? row27686Orientation.signs box27686_17_gram325_run0 0 0 3 7 (-55197468148198) true = box27686_17_gram325_right := by decide +kernel

private def box27686_17_gram326_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram325_left.bind (run row27686Orientation.signs 3 0x734143a771a3))).map Grid.toRows)
private def box27686_17_gram326_run0 : Option (Grid 12) := box27686_17_gram326_run0Rows.map Grid.ofRows
private theorem box27686_17_gram326_run0_eq : (box27686_17_gram325_left.bind (run row27686Orientation.signs 3 0x734143a771a3)) = box27686_17_gram326_run0 := by decide +kernel

private theorem box27686_17_gram326_run : box27686_17_gram325_left.bind (run row27686Orientation.signs 3 0x734143a771a3) = box27686_17_gram326_run0 :=
  box27686_17_gram326_run0_eq

def box27686_17_gram326 : Tree 12 := .close 3 0x734143a771a3
private theorem box27686_17_gram326_checked : box27686_17_gram326.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram325_left = true :=
  Tree.checkToFrom_close_eq box27686_17_gram326_run (by decide +kernel)

private def box27686_17_gram327_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram325_right.bind (run row27686Orientation.signs 21 0x71437132437132717321213032102173713232717321213032102173713232712130321043a721733270))).map Grid.toRows)
private def box27686_17_gram327_run0 : Option (Grid 12) := box27686_17_gram327_run0Rows.map Grid.ofRows
private theorem box27686_17_gram327_run0_eq : (box27686_17_gram325_right.bind (run row27686Orientation.signs 21 0x71437132437132717321213032102173713232717321213032102173713232712130321043a721733270)) = box27686_17_gram327_run0 := by decide +kernel

private theorem box27686_17_gram327_run : box27686_17_gram325_right.bind (run row27686Orientation.signs 21 0x71437132437132717321213032102173713232717321213032102173713232712130321043a721733270) = box27686_17_gram327_run0 :=
  box27686_17_gram327_run0_eq

def box27686_17_gram327 : Tree 12 := .close 21 0x71437132437132717321213032102173713232717321213032102173713232712130321043a721733270
private theorem box27686_17_gram327_checked : box27686_17_gram327.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram325_right = true :=
  Tree.checkToFrom_close_eq box27686_17_gram327_run (by decide +kernel)

def box27686_17_gram325 : Tree 12 := .split 7 0x2130703232707032a471a3717031 3 7 (-55197468148198) box27686_17_gram326 box27686_17_gram327
private theorem box27686_17_gram325_checked : box27686_17_gram325.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram317_right = true :=
  Tree.checkToFrom_split_eq box27686_17_gram325_run box27686_17_gram325_left_eq box27686_17_gram325_right_eq box27686_17_gram326_checked box27686_17_gram327_checked

def box27686_17_gram317 : Tree 12 := .split 0 0x0 1 7 (-73169697523836) box27686_17_gram318 box27686_17_gram325
private theorem box27686_17_gram317_checked : box27686_17_gram317.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram316_left = true :=
  Tree.checkToFrom_split_eq box27686_17_gram317_run box27686_17_gram317_left_eq box27686_17_gram317_right_eq box27686_17_gram318_checked box27686_17_gram325_checked

private def box27686_17_gram328_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram316_right.bind (run row27686Orientation.signs 8 0x7341437575a371a354a173a1a471a371))).map Grid.toRows)
private def box27686_17_gram328_run0 : Option (Grid 12) := box27686_17_gram328_run0Rows.map Grid.ofRows
private theorem box27686_17_gram328_run0_eq : (box27686_17_gram316_right.bind (run row27686Orientation.signs 8 0x7341437575a371a354a173a1a471a371)) = box27686_17_gram328_run0 := by decide +kernel

private theorem box27686_17_gram328_run : box27686_17_gram316_right.bind (run row27686Orientation.signs 8 0x7341437575a371a354a173a1a471a371) = box27686_17_gram328_run0 :=
  box27686_17_gram328_run0_eq

def box27686_17_gram328 : Tree 12 := .close 8 0x7341437575a371a354a173a1a471a371
private theorem box27686_17_gram328_checked : box27686_17_gram328.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram316_right = true :=
  Tree.checkToFrom_close_eq box27686_17_gram328_run (by decide +kernel)

def box27686_17_gram316 : Tree 12 := .split 1 0x71a3 1 10 (158609909365298) box27686_17_gram317 box27686_17_gram328
theorem box27686_17_gram316_checked : box27686_17_gram316.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram315_left = true :=
  Tree.checkToFrom_split_eq box27686_17_gram316_run box27686_17_gram316_left_eq box27686_17_gram316_right_eq box27686_17_gram317_checked box27686_17_gram328_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
