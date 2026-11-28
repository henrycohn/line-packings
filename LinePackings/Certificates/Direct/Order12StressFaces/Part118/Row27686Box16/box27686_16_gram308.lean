module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box16.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box16.Bounds

/-! # Gram checks for row 27686 on coherence interval 16

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_16_gram308_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram307_left.bind (run row27686Orientation.signs 1 0x71a3))).map Grid.toRows)
private def box27686_16_gram308_run0 : Option (Grid 12) := box27686_16_gram308_run0Rows.map Grid.ofRows
private theorem box27686_16_gram308_run0_eq : (box27686_16_gram307_left.bind (run row27686Orientation.signs 1 0x71a3)) = box27686_16_gram308_run0 := by decide +kernel

private theorem box27686_16_gram308_run : box27686_16_gram307_left.bind (run row27686Orientation.signs 1 0x71a3) = box27686_16_gram308_run0 :=
  box27686_16_gram308_run0_eq

private def box27686_16_gram308_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram308_run0 0 0 1 10 (158585067020591) false).map Grid.toRows)
private def box27686_16_gram308_left : Option (Grid 12) := box27686_16_gram308_leftRows.map Grid.ofRows
private theorem box27686_16_gram308_left_eq : splitChild? row27686Orientation.signs box27686_16_gram308_run0 0 0 1 10 (158585067020591) false = box27686_16_gram308_left := by decide +kernel

private def box27686_16_gram308_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram308_run0 0 0 1 10 (158585067020591) true).map Grid.toRows)
private def box27686_16_gram308_right : Option (Grid 12) := box27686_16_gram308_rightRows.map Grid.ofRows
private theorem box27686_16_gram308_right_eq : splitChild? row27686Orientation.signs box27686_16_gram308_run0 0 0 1 10 (158585067020591) true = box27686_16_gram308_right := by decide +kernel

private theorem box27686_16_gram309_run : box27686_16_gram308_left.bind (run row27686Orientation.signs 0 0x0) = box27686_16_gram308_left :=
  run_from_zero row27686Orientation.signs 0 box27686_16_gram308_left

private def box27686_16_gram309_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram308_left 0 0 1 7 (-72406316432363) false).map Grid.toRows)
private def box27686_16_gram309_left : Option (Grid 12) := box27686_16_gram309_leftRows.map Grid.ofRows
private theorem box27686_16_gram309_left_eq : splitChild? row27686Orientation.signs box27686_16_gram308_left 0 0 1 7 (-72406316432363) false = box27686_16_gram309_left := by decide +kernel

private def box27686_16_gram309_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram308_left 0 0 1 7 (-72406316432363) true).map Grid.toRows)
private def box27686_16_gram309_right : Option (Grid 12) := box27686_16_gram309_rightRows.map Grid.ofRows
private theorem box27686_16_gram309_right_eq : splitChild? row27686Orientation.signs box27686_16_gram308_left 0 0 1 7 (-72406316432363) true = box27686_16_gram309_right := by decide +kernel

private def box27686_16_gram310_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram309_left.bind (run row27686Orientation.signs 4 0x437575a154a1a471))).map Grid.toRows)
private def box27686_16_gram310_run0 : Option (Grid 12) := box27686_16_gram310_run0Rows.map Grid.ofRows
private theorem box27686_16_gram310_run0_eq : (box27686_16_gram309_left.bind (run row27686Orientation.signs 4 0x437575a154a1a471)) = box27686_16_gram310_run0 := by decide +kernel

private theorem box27686_16_gram310_run : box27686_16_gram309_left.bind (run row27686Orientation.signs 4 0x437575a154a1a471) = box27686_16_gram310_run0 :=
  box27686_16_gram310_run0_eq

private def box27686_16_gram310_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram310_run0 0 0 1 10 (136582314196679) false).map Grid.toRows)
private def box27686_16_gram310_left : Option (Grid 12) := box27686_16_gram310_leftRows.map Grid.ofRows
private theorem box27686_16_gram310_left_eq : splitChild? row27686Orientation.signs box27686_16_gram310_run0 0 0 1 10 (136582314196679) false = box27686_16_gram310_left := by decide +kernel

private def box27686_16_gram310_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram310_run0 0 0 1 10 (136582314196679) true).map Grid.toRows)
private def box27686_16_gram310_right : Option (Grid 12) := box27686_16_gram310_rightRows.map Grid.ofRows
private theorem box27686_16_gram310_right_eq : splitChild? row27686Orientation.signs box27686_16_gram310_run0 0 0 1 10 (136582314196679) true = box27686_16_gram310_right := by decide +kernel

private theorem box27686_16_gram311_run : box27686_16_gram310_left.bind (run row27686Orientation.signs 0 0x0) = box27686_16_gram310_left :=
  run_from_zero row27686Orientation.signs 0 box27686_16_gram310_left

private def box27686_16_gram311_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram310_left 0 0 1 7 (-93492938902565) false).map Grid.toRows)
private def box27686_16_gram311_left : Option (Grid 12) := box27686_16_gram311_leftRows.map Grid.ofRows
private theorem box27686_16_gram311_left_eq : splitChild? row27686Orientation.signs box27686_16_gram310_left 0 0 1 7 (-93492938902565) false = box27686_16_gram311_left := by decide +kernel

private def box27686_16_gram311_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram310_left 0 0 1 7 (-93492938902565) true).map Grid.toRows)
private def box27686_16_gram311_right : Option (Grid 12) := box27686_16_gram311_rightRows.map Grid.ofRows
private theorem box27686_16_gram311_right_eq : splitChild? row27686Orientation.signs box27686_16_gram310_left 0 0 1 7 (-93492938902565) true = box27686_16_gram311_right := by decide +kernel

private def box27686_16_gram312_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram311_left.bind (run row27686Orientation.signs 3 0x714343717341))).map Grid.toRows)
private def box27686_16_gram312_run0 : Option (Grid 12) := box27686_16_gram312_run0Rows.map Grid.ofRows
private theorem box27686_16_gram312_run0_eq : (box27686_16_gram311_left.bind (run row27686Orientation.signs 3 0x714343717341)) = box27686_16_gram312_run0 := by decide +kernel

private theorem box27686_16_gram312_run : box27686_16_gram311_left.bind (run row27686Orientation.signs 3 0x714343717341) = box27686_16_gram312_run0 :=
  box27686_16_gram312_run0_eq

def box27686_16_gram312 : Tree 12 := .close 3 0x714343717341
private theorem box27686_16_gram312_checked : box27686_16_gram312.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram311_left = true :=
  Tree.checkToFrom_close_eq box27686_16_gram312_run (by decide +kernel)

private def box27686_16_gram313_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram311_right.bind (run row27686Orientation.signs 3 0x317443717341))).map Grid.toRows)
private def box27686_16_gram313_run0 : Option (Grid 12) := box27686_16_gram313_run0Rows.map Grid.ofRows
private theorem box27686_16_gram313_run0_eq : (box27686_16_gram311_right.bind (run row27686Orientation.signs 3 0x317443717341)) = box27686_16_gram313_run0 := by decide +kernel

private theorem box27686_16_gram313_run : box27686_16_gram311_right.bind (run row27686Orientation.signs 3 0x317443717341) = box27686_16_gram313_run0 :=
  box27686_16_gram313_run0_eq

def box27686_16_gram313 : Tree 12 := .close 3 0x317443717341
private theorem box27686_16_gram313_checked : box27686_16_gram313.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram311_right = true :=
  Tree.checkToFrom_close_eq box27686_16_gram313_run (by decide +kernel)

def box27686_16_gram311 : Tree 12 := .split 0 0x0 1 7 (-93492938902565) box27686_16_gram312 box27686_16_gram313
private theorem box27686_16_gram311_checked : box27686_16_gram311.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram310_left = true :=
  Tree.checkToFrom_split_eq box27686_16_gram311_run box27686_16_gram311_left_eq box27686_16_gram311_right_eq box27686_16_gram312_checked box27686_16_gram313_checked

private theorem box27686_16_gram314_run : box27686_16_gram310_right.bind (run row27686Orientation.signs 0 0x0) = box27686_16_gram310_right :=
  run_from_zero row27686Orientation.signs 0 box27686_16_gram310_right

private def box27686_16_gram314_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram310_right 0 0 1 7 (-93492938902565) false).map Grid.toRows)
private def box27686_16_gram314_left : Option (Grid 12) := box27686_16_gram314_leftRows.map Grid.ofRows
private theorem box27686_16_gram314_left_eq : splitChild? row27686Orientation.signs box27686_16_gram310_right 0 0 1 7 (-93492938902565) false = box27686_16_gram314_left := by decide +kernel

private def box27686_16_gram314_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram310_right 0 0 1 7 (-93492938902565) true).map Grid.toRows)
private def box27686_16_gram314_right : Option (Grid 12) := box27686_16_gram314_rightRows.map Grid.ofRows
private theorem box27686_16_gram314_right_eq : splitChild? row27686Orientation.signs box27686_16_gram310_right 0 0 1 7 (-93492938902565) true = box27686_16_gram314_right := by decide +kernel

private def box27686_16_gram315_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram314_left.bind (run row27686Orientation.signs 3 0x714343717341))).map Grid.toRows)
private def box27686_16_gram315_run0 : Option (Grid 12) := box27686_16_gram315_run0Rows.map Grid.ofRows
private theorem box27686_16_gram315_run0_eq : (box27686_16_gram314_left.bind (run row27686Orientation.signs 3 0x714343717341)) = box27686_16_gram315_run0 := by decide +kernel

private theorem box27686_16_gram315_run : box27686_16_gram314_left.bind (run row27686Orientation.signs 3 0x714343717341) = box27686_16_gram315_run0 :=
  box27686_16_gram315_run0_eq

def box27686_16_gram315 : Tree 12 := .close 3 0x714343717341
private theorem box27686_16_gram315_checked : box27686_16_gram315.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram314_left = true :=
  Tree.checkToFrom_close_eq box27686_16_gram315_run (by decide +kernel)

private def box27686_16_gram316_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram314_right.bind (run row27686Orientation.signs 3 0x317443717341))).map Grid.toRows)
private def box27686_16_gram316_run0 : Option (Grid 12) := box27686_16_gram316_run0Rows.map Grid.ofRows
private theorem box27686_16_gram316_run0_eq : (box27686_16_gram314_right.bind (run row27686Orientation.signs 3 0x317443717341)) = box27686_16_gram316_run0 := by decide +kernel

private theorem box27686_16_gram316_run : box27686_16_gram314_right.bind (run row27686Orientation.signs 3 0x317443717341) = box27686_16_gram316_run0 :=
  box27686_16_gram316_run0_eq

def box27686_16_gram316 : Tree 12 := .close 3 0x317443717341
private theorem box27686_16_gram316_checked : box27686_16_gram316.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram314_right = true :=
  Tree.checkToFrom_close_eq box27686_16_gram316_run (by decide +kernel)

def box27686_16_gram314 : Tree 12 := .split 0 0x0 1 7 (-93492938902565) box27686_16_gram315 box27686_16_gram316
private theorem box27686_16_gram314_checked : box27686_16_gram314.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram310_right = true :=
  Tree.checkToFrom_split_eq box27686_16_gram314_run box27686_16_gram314_left_eq box27686_16_gram314_right_eq box27686_16_gram315_checked box27686_16_gram316_checked

def box27686_16_gram310 : Tree 12 := .split 4 0x437575a154a1a471 1 10 (136582314196679) box27686_16_gram311 box27686_16_gram314
private theorem box27686_16_gram310_checked : box27686_16_gram310.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram309_left = true :=
  Tree.checkToFrom_split_eq box27686_16_gram310_run box27686_16_gram310_left_eq box27686_16_gram310_right_eq box27686_16_gram311_checked box27686_16_gram314_checked

private def box27686_16_gram317_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram309_right.bind (run row27686Orientation.signs 6 0x213070323270a471a3717031))).map Grid.toRows)
private def box27686_16_gram317_run0 : Option (Grid 12) := box27686_16_gram317_run0Rows.map Grid.ofRows
private theorem box27686_16_gram317_run0_eq : (box27686_16_gram309_right.bind (run row27686Orientation.signs 6 0x213070323270a471a3717031)) = box27686_16_gram317_run0 := by decide +kernel

private theorem box27686_16_gram317_run : box27686_16_gram309_right.bind (run row27686Orientation.signs 6 0x213070323270a471a3717031) = box27686_16_gram317_run0 :=
  box27686_16_gram317_run0_eq

private def box27686_16_gram317_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram317_run0 0 0 3 7 (-55696100988785) false).map Grid.toRows)
private def box27686_16_gram317_left : Option (Grid 12) := box27686_16_gram317_leftRows.map Grid.ofRows
private theorem box27686_16_gram317_left_eq : splitChild? row27686Orientation.signs box27686_16_gram317_run0 0 0 3 7 (-55696100988785) false = box27686_16_gram317_left := by decide +kernel

private def box27686_16_gram317_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram317_run0 0 0 3 7 (-55696100988785) true).map Grid.toRows)
private def box27686_16_gram317_right : Option (Grid 12) := box27686_16_gram317_rightRows.map Grid.ofRows
private theorem box27686_16_gram317_right_eq : splitChild? row27686Orientation.signs box27686_16_gram317_run0 0 0 3 7 (-55696100988785) true = box27686_16_gram317_right := by decide +kernel

private def box27686_16_gram318_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram317_left.bind (run row27686Orientation.signs 3 0x734143a771a3))).map Grid.toRows)
private def box27686_16_gram318_run0 : Option (Grid 12) := box27686_16_gram318_run0Rows.map Grid.ofRows
private theorem box27686_16_gram318_run0_eq : (box27686_16_gram317_left.bind (run row27686Orientation.signs 3 0x734143a771a3)) = box27686_16_gram318_run0 := by decide +kernel

private theorem box27686_16_gram318_run : box27686_16_gram317_left.bind (run row27686Orientation.signs 3 0x734143a771a3) = box27686_16_gram318_run0 :=
  box27686_16_gram318_run0_eq

def box27686_16_gram318 : Tree 12 := .close 3 0x734143a771a3
private theorem box27686_16_gram318_checked : box27686_16_gram318.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram317_left = true :=
  Tree.checkToFrom_close_eq box27686_16_gram318_run (by decide +kernel)

private def box27686_16_gram319_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram317_right.bind (run row27686Orientation.signs 16 0x31747132437173212130712032102173703232712130321043a7217370313270))).map Grid.toRows)
private def box27686_16_gram319_run0 : Option (Grid 12) := box27686_16_gram319_run0Rows.map Grid.ofRows
private theorem box27686_16_gram319_run0_eq : (box27686_16_gram317_right.bind (run row27686Orientation.signs 16 0x31747132437173212130712032102173703232712130321043a7217370313270)) = box27686_16_gram319_run0 := by decide +kernel

private theorem box27686_16_gram319_run : box27686_16_gram317_right.bind (run row27686Orientation.signs 16 0x31747132437173212130712032102173703232712130321043a7217370313270) = box27686_16_gram319_run0 :=
  box27686_16_gram319_run0_eq

def box27686_16_gram319 : Tree 12 := .close 16 0x31747132437173212130712032102173703232712130321043a7217370313270
private theorem box27686_16_gram319_checked : box27686_16_gram319.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram317_right = true :=
  Tree.checkToFrom_close_eq box27686_16_gram319_run (by decide +kernel)

def box27686_16_gram317 : Tree 12 := .split 6 0x213070323270a471a3717031 3 7 (-55696100988785) box27686_16_gram318 box27686_16_gram319
private theorem box27686_16_gram317_checked : box27686_16_gram317.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram309_right = true :=
  Tree.checkToFrom_split_eq box27686_16_gram317_run box27686_16_gram317_left_eq box27686_16_gram317_right_eq box27686_16_gram318_checked box27686_16_gram319_checked

def box27686_16_gram309 : Tree 12 := .split 0 0x0 1 7 (-72406316432363) box27686_16_gram310 box27686_16_gram317
private theorem box27686_16_gram309_checked : box27686_16_gram309.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram308_left = true :=
  Tree.checkToFrom_split_eq box27686_16_gram309_run box27686_16_gram309_left_eq box27686_16_gram309_right_eq box27686_16_gram310_checked box27686_16_gram317_checked

private def box27686_16_gram320_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram308_right.bind (run row27686Orientation.signs 8 0x7341437575a371a354a173a1a471a371))).map Grid.toRows)
private def box27686_16_gram320_run0 : Option (Grid 12) := box27686_16_gram320_run0Rows.map Grid.ofRows
private theorem box27686_16_gram320_run0_eq : (box27686_16_gram308_right.bind (run row27686Orientation.signs 8 0x7341437575a371a354a173a1a471a371)) = box27686_16_gram320_run0 := by decide +kernel

private theorem box27686_16_gram320_run : box27686_16_gram308_right.bind (run row27686Orientation.signs 8 0x7341437575a371a354a173a1a471a371) = box27686_16_gram320_run0 :=
  box27686_16_gram320_run0_eq

def box27686_16_gram320 : Tree 12 := .close 8 0x7341437575a371a354a173a1a471a371
private theorem box27686_16_gram320_checked : box27686_16_gram320.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram308_right = true :=
  Tree.checkToFrom_close_eq box27686_16_gram320_run (by decide +kernel)

def box27686_16_gram308 : Tree 12 := .split 1 0x71a3 1 10 (158585067020591) box27686_16_gram309 box27686_16_gram320
theorem box27686_16_gram308_checked : box27686_16_gram308.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram307_left = true :=
  Tree.checkToFrom_split_eq box27686_16_gram308_run box27686_16_gram308_left_eq box27686_16_gram308_right_eq box27686_16_gram309_checked box27686_16_gram320_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
