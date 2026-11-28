module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box12.Bounds

/-! # Gram checks for row 27686 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_12_gram619_run : box27686_12_gram618_left.bind (run row27686Orientation.signs 0 0x0) = box27686_12_gram618_left :=
  run_from_zero row27686Orientation.signs 0 box27686_12_gram618_left

private def box27686_12_gram619_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram618_left 0 0 1 10 (66595385197877) false).map Grid.toRows)
private def box27686_12_gram619_left : Option (Grid 12) := box27686_12_gram619_leftRows.map Grid.ofRows
private theorem box27686_12_gram619_left_eq : splitChild? row27686Orientation.signs box27686_12_gram618_left 0 0 1 10 (66595385197877) false = box27686_12_gram619_left := by decide +kernel

private def box27686_12_gram619_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram618_left 0 0 1 10 (66595385197877) true).map Grid.toRows)
private def box27686_12_gram619_right : Option (Grid 12) := box27686_12_gram619_rightRows.map Grid.ofRows
private theorem box27686_12_gram619_right_eq : splitChild? row27686Orientation.signs box27686_12_gram618_left 0 0 1 10 (66595385197877) true = box27686_12_gram619_right := by decide +kernel

private theorem box27686_12_gram620_run : box27686_12_gram619_left.bind (run row27686Orientation.signs 0 0x0) = box27686_12_gram619_left :=
  run_from_zero row27686Orientation.signs 0 box27686_12_gram619_left

private def box27686_12_gram620_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram619_left 0 0 3 7 (86250498329925) false).map Grid.toRows)
private def box27686_12_gram620_left : Option (Grid 12) := box27686_12_gram620_leftRows.map Grid.ofRows
private theorem box27686_12_gram620_left_eq : splitChild? row27686Orientation.signs box27686_12_gram619_left 0 0 3 7 (86250498329925) false = box27686_12_gram620_left := by decide +kernel

private def box27686_12_gram620_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram619_left 0 0 3 7 (86250498329925) true).map Grid.toRows)
private def box27686_12_gram620_right : Option (Grid 12) := box27686_12_gram620_rightRows.map Grid.ofRows
private theorem box27686_12_gram620_right_eq : splitChild? row27686Orientation.signs box27686_12_gram619_left 0 0 3 7 (86250498329925) true = box27686_12_gram620_right := by decide +kernel

private theorem box27686_12_gram621_run : box27686_12_gram620_left.bind (run row27686Orientation.signs 0 0x0) = box27686_12_gram620_left :=
  run_from_zero row27686Orientation.signs 0 box27686_12_gram620_left

private def box27686_12_gram621_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram620_left 0 0 1 7 (-89861023753828) false).map Grid.toRows)
private def box27686_12_gram621_left : Option (Grid 12) := box27686_12_gram621_leftRows.map Grid.ofRows
private theorem box27686_12_gram621_left_eq : splitChild? row27686Orientation.signs box27686_12_gram620_left 0 0 1 7 (-89861023753828) false = box27686_12_gram621_left := by decide +kernel

private def box27686_12_gram621_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram620_left 0 0 1 7 (-89861023753828) true).map Grid.toRows)
private def box27686_12_gram621_right : Option (Grid 12) := box27686_12_gram621_rightRows.map Grid.ofRows
private theorem box27686_12_gram621_right_eq : splitChild? row27686Orientation.signs box27686_12_gram620_left 0 0 1 7 (-89861023753828) true = box27686_12_gram621_right := by decide +kernel

private def box27686_12_gram622_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram621_left.bind (run row27686Orientation.signs 7 0x3210213032102130437132718731))).map Grid.toRows)
private def box27686_12_gram622_run0 : Option (Grid 12) := box27686_12_gram622_run0Rows.map Grid.ofRows
private theorem box27686_12_gram622_run0_eq : (box27686_12_gram621_left.bind (run row27686Orientation.signs 7 0x3210213032102130437132718731)) = box27686_12_gram622_run0 := by decide +kernel

private theorem box27686_12_gram622_run : box27686_12_gram621_left.bind (run row27686Orientation.signs 7 0x3210213032102130437132718731) = box27686_12_gram622_run0 :=
  box27686_12_gram622_run0_eq

private def box27686_12_gram622_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram622_run0 0 0 1 10 (43329746641927) false).map Grid.toRows)
private def box27686_12_gram622_left : Option (Grid 12) := box27686_12_gram622_leftRows.map Grid.ofRows
private theorem box27686_12_gram622_left_eq : splitChild? row27686Orientation.signs box27686_12_gram622_run0 0 0 1 10 (43329746641927) false = box27686_12_gram622_left := by decide +kernel

private def box27686_12_gram622_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram622_run0 0 0 1 10 (43329746641927) true).map Grid.toRows)
private def box27686_12_gram622_right : Option (Grid 12) := box27686_12_gram622_rightRows.map Grid.ofRows
private theorem box27686_12_gram622_right_eq : splitChild? row27686Orientation.signs box27686_12_gram622_run0 0 0 1 10 (43329746641927) true = box27686_12_gram622_right := by decide +kernel

private def box27686_12_gram623_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram622_left.bind (run row27686Orientation.signs 2 0xa321a251))).map Grid.toRows)
private def box27686_12_gram623_run0 : Option (Grid 12) := box27686_12_gram623_run0Rows.map Grid.ofRows
private theorem box27686_12_gram623_run0_eq : (box27686_12_gram622_left.bind (run row27686Orientation.signs 2 0xa321a251)) = box27686_12_gram623_run0 := by decide +kernel

private theorem box27686_12_gram623_run : box27686_12_gram622_left.bind (run row27686Orientation.signs 2 0xa321a251) = box27686_12_gram623_run0 :=
  box27686_12_gram623_run0_eq

private def box27686_12_gram623_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram623_run0 0 0 3 7 (74256626509560) false).map Grid.toRows)
private def box27686_12_gram623_left : Option (Grid 12) := box27686_12_gram623_leftRows.map Grid.ofRows
private theorem box27686_12_gram623_left_eq : splitChild? row27686Orientation.signs box27686_12_gram623_run0 0 0 3 7 (74256626509560) false = box27686_12_gram623_left := by decide +kernel

private def box27686_12_gram623_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram623_run0 0 0 3 7 (74256626509560) true).map Grid.toRows)
private def box27686_12_gram623_right : Option (Grid 12) := box27686_12_gram623_rightRows.map Grid.ofRows
private theorem box27686_12_gram623_right_eq : splitChild? row27686Orientation.signs box27686_12_gram623_run0 0 0 3 7 (74256626509560) true = box27686_12_gram623_right := by decide +kernel

private def box27686_12_gram624_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram623_left.bind (run row27686Orientation.signs 5 0x71a881a787a187a3a371))).map Grid.toRows)
private def box27686_12_gram624_run0 : Option (Grid 12) := box27686_12_gram624_run0Rows.map Grid.ofRows
private theorem box27686_12_gram624_run0_eq : (box27686_12_gram623_left.bind (run row27686Orientation.signs 5 0x71a881a787a187a3a371)) = box27686_12_gram624_run0 := by decide +kernel

private theorem box27686_12_gram624_run : box27686_12_gram623_left.bind (run row27686Orientation.signs 5 0x71a881a787a187a3a371) = box27686_12_gram624_run0 :=
  box27686_12_gram624_run0_eq

def box27686_12_gram624 : Tree 12 := .close 5 0x71a881a787a187a3a371
private theorem box27686_12_gram624_checked : box27686_12_gram624.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram623_left = true :=
  Tree.checkToFrom_close_eq box27686_12_gram624_run (by decide +kernel)

private def box27686_12_gram625_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram623_right.bind (run row27686Orientation.signs 4 0x817387a181a78731))).map Grid.toRows)
private def box27686_12_gram625_run0 : Option (Grid 12) := box27686_12_gram625_run0Rows.map Grid.ofRows
private theorem box27686_12_gram625_run0_eq : (box27686_12_gram623_right.bind (run row27686Orientation.signs 4 0x817387a181a78731)) = box27686_12_gram625_run0 := by decide +kernel

private theorem box27686_12_gram625_run : box27686_12_gram623_right.bind (run row27686Orientation.signs 4 0x817387a181a78731) = box27686_12_gram625_run0 :=
  box27686_12_gram625_run0_eq

def box27686_12_gram625 : Tree 12 := .close 4 0x817387a181a78731
private theorem box27686_12_gram625_checked : box27686_12_gram625.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram623_right = true :=
  Tree.checkToFrom_close_eq box27686_12_gram625_run (by decide +kernel)

def box27686_12_gram623 : Tree 12 := .split 2 0xa321a251 3 7 (74256626509560) box27686_12_gram624 box27686_12_gram625
private theorem box27686_12_gram623_checked : box27686_12_gram623.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram622_left = true :=
  Tree.checkToFrom_split_eq box27686_12_gram623_run box27686_12_gram623_left_eq box27686_12_gram623_right_eq box27686_12_gram624_checked box27686_12_gram625_checked

private def box27686_12_gram626_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram622_right.bind (run row27686Orientation.signs 6 0x4351a27375a154a1a381a471))).map Grid.toRows)
private def box27686_12_gram626_run0 : Option (Grid 12) := box27686_12_gram626_run0Rows.map Grid.ofRows
private theorem box27686_12_gram626_run0_eq : (box27686_12_gram622_right.bind (run row27686Orientation.signs 6 0x4351a27375a154a1a381a471)) = box27686_12_gram626_run0 := by decide +kernel

private theorem box27686_12_gram626_run : box27686_12_gram622_right.bind (run row27686Orientation.signs 6 0x4351a27375a154a1a381a471) = box27686_12_gram626_run0 :=
  box27686_12_gram626_run0_eq

private def box27686_12_gram626_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram626_run0 0 0 3 7 (74256626509560) false).map Grid.toRows)
private def box27686_12_gram626_left : Option (Grid 12) := box27686_12_gram626_leftRows.map Grid.ofRows
private theorem box27686_12_gram626_left_eq : splitChild? row27686Orientation.signs box27686_12_gram626_run0 0 0 3 7 (74256626509560) false = box27686_12_gram626_left := by decide +kernel

private def box27686_12_gram626_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram626_run0 0 0 3 7 (74256626509560) true).map Grid.toRows)
private def box27686_12_gram626_right : Option (Grid 12) := box27686_12_gram626_rightRows.map Grid.ofRows
private theorem box27686_12_gram626_right_eq : splitChild? row27686Orientation.signs box27686_12_gram626_run0 0 0 3 7 (74256626509560) true = box27686_12_gram626_right := by decide +kernel

private def box27686_12_gram627_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram626_left.bind (run row27686Orientation.signs 4 0x8493983080737031))).map Grid.toRows)
private def box27686_12_gram627_run0 : Option (Grid 12) := box27686_12_gram627_run0Rows.map Grid.ofRows
private theorem box27686_12_gram627_run0_eq : (box27686_12_gram626_left.bind (run row27686Orientation.signs 4 0x8493983080737031)) = box27686_12_gram627_run0 := by decide +kernel

private theorem box27686_12_gram627_run : box27686_12_gram626_left.bind (run row27686Orientation.signs 4 0x8493983080737031) = box27686_12_gram627_run0 :=
  box27686_12_gram627_run0_eq

private def box27686_12_gram627_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram627_run0 0 0 1 10 (54962565919902) false).map Grid.toRows)
private def box27686_12_gram627_left : Option (Grid 12) := box27686_12_gram627_leftRows.map Grid.ofRows
private theorem box27686_12_gram627_left_eq : splitChild? row27686Orientation.signs box27686_12_gram627_run0 0 0 1 10 (54962565919902) false = box27686_12_gram627_left := by decide +kernel

private def box27686_12_gram627_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram627_run0 0 0 1 10 (54962565919902) true).map Grid.toRows)
private def box27686_12_gram627_right : Option (Grid 12) := box27686_12_gram627_rightRows.map Grid.ofRows
private theorem box27686_12_gram627_right_eq : splitChild? row27686Orientation.signs box27686_12_gram627_run0 0 0 1 10 (54962565919902) true = box27686_12_gram627_right := by decide +kernel

private def box27686_12_gram628_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram627_left.bind (run row27686Orientation.signs 5 0x8490984084a7807387a1))).map Grid.toRows)
private def box27686_12_gram628_run0 : Option (Grid 12) := box27686_12_gram628_run0Rows.map Grid.ofRows
private theorem box27686_12_gram628_run0_eq : (box27686_12_gram627_left.bind (run row27686Orientation.signs 5 0x8490984084a7807387a1)) = box27686_12_gram628_run0 := by decide +kernel

private theorem box27686_12_gram628_run : box27686_12_gram627_left.bind (run row27686Orientation.signs 5 0x8490984084a7807387a1) = box27686_12_gram628_run0 :=
  box27686_12_gram628_run0_eq

def box27686_12_gram628 : Tree 12 := .close 5 0x8490984084a7807387a1
private theorem box27686_12_gram628_checked : box27686_12_gram628.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram627_left = true :=
  Tree.checkToFrom_close_eq box27686_12_gram628_run (by decide +kernel)

private def box27686_12_gram629_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram627_right.bind (run row27686Orientation.signs 14 0x817484938473817387a143714351984084a787a354a1a471a371a341))).map Grid.toRows)
private def box27686_12_gram629_run0 : Option (Grid 12) := box27686_12_gram629_run0Rows.map Grid.ofRows
private theorem box27686_12_gram629_run0_eq : (box27686_12_gram627_right.bind (run row27686Orientation.signs 14 0x817484938473817387a143714351984084a787a354a1a471a371a341)) = box27686_12_gram629_run0 := by decide +kernel

private theorem box27686_12_gram629_run : box27686_12_gram627_right.bind (run row27686Orientation.signs 14 0x817484938473817387a143714351984084a787a354a1a471a371a341) = box27686_12_gram629_run0 :=
  box27686_12_gram629_run0_eq

def box27686_12_gram629 : Tree 12 := .close 14 0x817484938473817387a143714351984084a787a354a1a471a371a341
private theorem box27686_12_gram629_checked : box27686_12_gram629.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram627_right = true :=
  Tree.checkToFrom_close_eq box27686_12_gram629_run (by decide +kernel)

def box27686_12_gram627 : Tree 12 := .split 4 0x8493983080737031 1 10 (54962565919902) box27686_12_gram628 box27686_12_gram629
private theorem box27686_12_gram627_checked : box27686_12_gram627.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram626_left = true :=
  Tree.checkToFrom_split_eq box27686_12_gram627_run box27686_12_gram627_left_eq box27686_12_gram627_right_eq box27686_12_gram628_checked box27686_12_gram629_checked

private def box27686_12_gram630_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram626_right.bind (run row27686Orientation.signs 32 0x874187a084a08490983071a870a884a781a780a78493a073807387a2708282a1a281a081a371a271a0518031a32198308230213081a7827380735073327187317031))).map Grid.toRows)
private def box27686_12_gram630_run0 : Option (Grid 12) := box27686_12_gram630_run0Rows.map Grid.ofRows
private theorem box27686_12_gram630_run0_eq : (box27686_12_gram626_right.bind (run row27686Orientation.signs 32 0x874187a084a08490983071a870a884a781a780a78493a073807387a2708282a1a281a081a371a271a0518031a32198308230213081a7827380735073327187317031)) = box27686_12_gram630_run0 := by decide +kernel

private def box27686_12_gram630_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram630_run0.bind (run row27686Orientation.signs 1 0x8741))).map Grid.toRows)
private def box27686_12_gram630_run32 : Option (Grid 12) := box27686_12_gram630_run32Rows.map Grid.ofRows
private theorem box27686_12_gram630_run32_eq : (box27686_12_gram630_run0.bind (run row27686Orientation.signs 1 0x8741)) = box27686_12_gram630_run32 := by decide +kernel

private theorem box27686_12_gram630_run : box27686_12_gram626_right.bind (run row27686Orientation.signs 33 0x874187a084a08490983071a870a884a781a780a78493a073807387a2708282a1a281a081a371a271a0518031a32198308230213081a7827380735073327187317031) = box27686_12_gram630_run32 :=
  run_from_eq row27686Orientation.signs 32 1 0x874187a084a08490983071a870a884a781a780a78493a073807387a2708282a1a281a081a371a271a0518031a32198308230213081a7827380735073327187317031 box27686_12_gram630_run0_eq (box27686_12_gram630_run32_eq)

def box27686_12_gram630 : Tree 12 := .close 33 0x874187a084a08490983071a870a884a781a780a78493a073807387a2708282a1a281a081a371a271a0518031a32198308230213081a7827380735073327187317031
private theorem box27686_12_gram630_checked : box27686_12_gram630.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram626_right = true :=
  Tree.checkToFrom_close_eq box27686_12_gram630_run (by decide +kernel)

def box27686_12_gram626 : Tree 12 := .split 6 0x4351a27375a154a1a381a471 3 7 (74256626509560) box27686_12_gram627 box27686_12_gram630
private theorem box27686_12_gram626_checked : box27686_12_gram626.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram622_right = true :=
  Tree.checkToFrom_split_eq box27686_12_gram626_run box27686_12_gram626_left_eq box27686_12_gram626_right_eq box27686_12_gram627_checked box27686_12_gram630_checked

def box27686_12_gram622 : Tree 12 := .split 7 0x3210213032102130437132718731 1 10 (43329746641927) box27686_12_gram623 box27686_12_gram626
private theorem box27686_12_gram622_checked : box27686_12_gram622.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram621_left = true :=
  Tree.checkToFrom_split_eq box27686_12_gram622_run box27686_12_gram622_left_eq box27686_12_gram622_right_eq box27686_12_gram623_checked box27686_12_gram626_checked

private def box27686_12_gram631_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram621_right.bind (run row27686Orientation.signs 2 0x84717031))).map Grid.toRows)
private def box27686_12_gram631_run0 : Option (Grid 12) := box27686_12_gram631_run0Rows.map Grid.ofRows
private theorem box27686_12_gram631_run0_eq : (box27686_12_gram621_right.bind (run row27686Orientation.signs 2 0x84717031)) = box27686_12_gram631_run0 := by decide +kernel

private theorem box27686_12_gram631_run : box27686_12_gram621_right.bind (run row27686Orientation.signs 2 0x84717031) = box27686_12_gram631_run0 :=
  box27686_12_gram631_run0_eq

private def box27686_12_gram631_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram631_run0 0 0 1 10 (43329746641927) false).map Grid.toRows)
private def box27686_12_gram631_left : Option (Grid 12) := box27686_12_gram631_leftRows.map Grid.ofRows
private theorem box27686_12_gram631_left_eq : splitChild? row27686Orientation.signs box27686_12_gram631_run0 0 0 1 10 (43329746641927) false = box27686_12_gram631_left := by decide +kernel

private def box27686_12_gram631_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram631_run0 0 0 1 10 (43329746641927) true).map Grid.toRows)
private def box27686_12_gram631_right : Option (Grid 12) := box27686_12_gram631_rightRows.map Grid.ofRows
private theorem box27686_12_gram631_right_eq : splitChild? row27686Orientation.signs box27686_12_gram631_run0 0 0 1 10 (43329746641927) true = box27686_12_gram631_right := by decide +kernel

private def box27686_12_gram632_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram631_left.bind (run row27686Orientation.signs 7 0x87418490984084a7807387a1a471))).map Grid.toRows)
private def box27686_12_gram632_run0 : Option (Grid 12) := box27686_12_gram632_run0Rows.map Grid.ofRows
private theorem box27686_12_gram632_run0_eq : (box27686_12_gram631_left.bind (run row27686Orientation.signs 7 0x87418490984084a7807387a1a471)) = box27686_12_gram632_run0 := by decide +kernel

private theorem box27686_12_gram632_run : box27686_12_gram631_left.bind (run row27686Orientation.signs 7 0x87418490984084a7807387a1a471) = box27686_12_gram632_run0 :=
  box27686_12_gram632_run0_eq

def box27686_12_gram632 : Tree 12 := .close 7 0x87418490984084a7807387a1a471
private theorem box27686_12_gram632_checked : box27686_12_gram632.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram631_left = true :=
  Tree.checkToFrom_close_eq box27686_12_gram632_run (by decide +kernel)

private def box27686_12_gram633_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram631_right.bind (run row27686Orientation.signs 7 0x87418490984084a7807387a1a471))).map Grid.toRows)
private def box27686_12_gram633_run0 : Option (Grid 12) := box27686_12_gram633_run0Rows.map Grid.ofRows
private theorem box27686_12_gram633_run0_eq : (box27686_12_gram631_right.bind (run row27686Orientation.signs 7 0x87418490984084a7807387a1a471)) = box27686_12_gram633_run0 := by decide +kernel

private theorem box27686_12_gram633_run : box27686_12_gram631_right.bind (run row27686Orientation.signs 7 0x87418490984084a7807387a1a471) = box27686_12_gram633_run0 :=
  box27686_12_gram633_run0_eq

def box27686_12_gram633 : Tree 12 := .close 7 0x87418490984084a7807387a1a471
private theorem box27686_12_gram633_checked : box27686_12_gram633.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram631_right = true :=
  Tree.checkToFrom_close_eq box27686_12_gram633_run (by decide +kernel)

def box27686_12_gram631 : Tree 12 := .split 2 0x84717031 1 10 (43329746641927) box27686_12_gram632 box27686_12_gram633
private theorem box27686_12_gram631_checked : box27686_12_gram631.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram621_right = true :=
  Tree.checkToFrom_split_eq box27686_12_gram631_run box27686_12_gram631_left_eq box27686_12_gram631_right_eq box27686_12_gram632_checked box27686_12_gram633_checked

def box27686_12_gram621 : Tree 12 := .split 0 0x0 1 7 (-89861023753828) box27686_12_gram622 box27686_12_gram631
private theorem box27686_12_gram621_checked : box27686_12_gram621.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram620_left = true :=
  Tree.checkToFrom_split_eq box27686_12_gram621_run box27686_12_gram621_left_eq box27686_12_gram621_right_eq box27686_12_gram622_checked box27686_12_gram631_checked

private def box27686_12_gram634_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram620_right.bind (run row27686Orientation.signs 7 0xa273827332102130321021303271))).map Grid.toRows)
private def box27686_12_gram634_run0 : Option (Grid 12) := box27686_12_gram634_run0Rows.map Grid.ofRows
private theorem box27686_12_gram634_run0_eq : (box27686_12_gram620_right.bind (run row27686Orientation.signs 7 0xa273827332102130321021303271)) = box27686_12_gram634_run0 := by decide +kernel

private theorem box27686_12_gram634_run : box27686_12_gram620_right.bind (run row27686Orientation.signs 7 0xa273827332102130321021303271) = box27686_12_gram634_run0 :=
  box27686_12_gram634_run0_eq

private def box27686_12_gram634_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram634_run0 0 0 1 7 (-89861023753828) false).map Grid.toRows)
private def box27686_12_gram634_left : Option (Grid 12) := box27686_12_gram634_leftRows.map Grid.ofRows
private theorem box27686_12_gram634_left_eq : splitChild? row27686Orientation.signs box27686_12_gram634_run0 0 0 1 7 (-89861023753828) false = box27686_12_gram634_left := by decide +kernel

private def box27686_12_gram634_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram634_run0 0 0 1 7 (-89861023753828) true).map Grid.toRows)
private def box27686_12_gram634_right : Option (Grid 12) := box27686_12_gram634_rightRows.map Grid.ofRows
private theorem box27686_12_gram634_right_eq : splitChild? row27686Orientation.signs box27686_12_gram634_run0 0 0 1 7 (-89861023753828) true = box27686_12_gram634_right := by decide +kernel

private def box27686_12_gram635_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram634_left.bind (run row27686Orientation.signs 4 0x81a7a18787a18731))).map Grid.toRows)
private def box27686_12_gram635_run0 : Option (Grid 12) := box27686_12_gram635_run0Rows.map Grid.ofRows
private theorem box27686_12_gram635_run0_eq : (box27686_12_gram634_left.bind (run row27686Orientation.signs 4 0x81a7a18787a18731)) = box27686_12_gram635_run0 := by decide +kernel

private theorem box27686_12_gram635_run : box27686_12_gram634_left.bind (run row27686Orientation.signs 4 0x81a7a18787a18731) = box27686_12_gram635_run0 :=
  box27686_12_gram635_run0_eq

def box27686_12_gram635 : Tree 12 := .close 4 0x81a7a18787a18731
private theorem box27686_12_gram635_checked : box27686_12_gram635.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram634_left = true :=
  Tree.checkToFrom_close_eq box27686_12_gram635_run (by decide +kernel)

private def box27686_12_gram636_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram634_right.bind (run row27686Orientation.signs 13 0x87418490984084a78173807387a1872182a1a4718471a2718731))).map Grid.toRows)
private def box27686_12_gram636_run0 : Option (Grid 12) := box27686_12_gram636_run0Rows.map Grid.ofRows
private theorem box27686_12_gram636_run0_eq : (box27686_12_gram634_right.bind (run row27686Orientation.signs 13 0x87418490984084a78173807387a1872182a1a4718471a2718731)) = box27686_12_gram636_run0 := by decide +kernel

private theorem box27686_12_gram636_run : box27686_12_gram634_right.bind (run row27686Orientation.signs 13 0x87418490984084a78173807387a1872182a1a4718471a2718731) = box27686_12_gram636_run0 :=
  box27686_12_gram636_run0_eq

def box27686_12_gram636 : Tree 12 := .close 13 0x87418490984084a78173807387a1872182a1a4718471a2718731
private theorem box27686_12_gram636_checked : box27686_12_gram636.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram634_right = true :=
  Tree.checkToFrom_close_eq box27686_12_gram636_run (by decide +kernel)

def box27686_12_gram634 : Tree 12 := .split 7 0xa273827332102130321021303271 1 7 (-89861023753828) box27686_12_gram635 box27686_12_gram636
private theorem box27686_12_gram634_checked : box27686_12_gram634.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram620_right = true :=
  Tree.checkToFrom_split_eq box27686_12_gram634_run box27686_12_gram634_left_eq box27686_12_gram634_right_eq box27686_12_gram635_checked box27686_12_gram636_checked

def box27686_12_gram620 : Tree 12 := .split 0 0x0 3 7 (86250498329925) box27686_12_gram621 box27686_12_gram634
private theorem box27686_12_gram620_checked : box27686_12_gram620.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram619_left = true :=
  Tree.checkToFrom_split_eq box27686_12_gram620_run box27686_12_gram620_left_eq box27686_12_gram620_right_eq box27686_12_gram621_checked box27686_12_gram634_checked

private theorem box27686_12_gram637_run : box27686_12_gram619_right.bind (run row27686Orientation.signs 0 0x0) = box27686_12_gram619_right :=
  run_from_zero row27686Orientation.signs 0 box27686_12_gram619_right

private def box27686_12_gram637_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram619_right 0 0 3 7 (86250498329925) false).map Grid.toRows)
private def box27686_12_gram637_left : Option (Grid 12) := box27686_12_gram637_leftRows.map Grid.ofRows
private theorem box27686_12_gram637_left_eq : splitChild? row27686Orientation.signs box27686_12_gram619_right 0 0 3 7 (86250498329925) false = box27686_12_gram637_left := by decide +kernel

private def box27686_12_gram637_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram619_right 0 0 3 7 (86250498329925) true).map Grid.toRows)
private def box27686_12_gram637_right : Option (Grid 12) := box27686_12_gram637_rightRows.map Grid.ofRows
private theorem box27686_12_gram637_right_eq : splitChild? row27686Orientation.signs box27686_12_gram619_right 0 0 3 7 (86250498329925) true = box27686_12_gram637_right := by decide +kernel

private theorem box27686_12_gram638_run : box27686_12_gram637_left.bind (run row27686Orientation.signs 0 0x0) = box27686_12_gram637_left :=
  run_from_zero row27686Orientation.signs 0 box27686_12_gram637_left

private def box27686_12_gram638_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram637_left 0 0 1 10 (89861023753827) false).map Grid.toRows)
private def box27686_12_gram638_left : Option (Grid 12) := box27686_12_gram638_leftRows.map Grid.ofRows
private theorem box27686_12_gram638_left_eq : splitChild? row27686Orientation.signs box27686_12_gram637_left 0 0 1 10 (89861023753827) false = box27686_12_gram638_left := by decide +kernel

private def box27686_12_gram638_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram637_left 0 0 1 10 (89861023753827) true).map Grid.toRows)
private def box27686_12_gram638_right : Option (Grid 12) := box27686_12_gram638_rightRows.map Grid.ofRows
private theorem box27686_12_gram638_right_eq : splitChild? row27686Orientation.signs box27686_12_gram637_left 0 0 1 10 (89861023753827) true = box27686_12_gram638_right := by decide +kernel

private theorem box27686_12_gram639_run : box27686_12_gram638_left.bind (run row27686Orientation.signs 0 0x0) = box27686_12_gram638_left :=
  run_from_zero row27686Orientation.signs 0 box27686_12_gram638_left

private def box27686_12_gram639_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram638_left 0 0 1 7 (-89861023753828) false).map Grid.toRows)
private def box27686_12_gram639_left : Option (Grid 12) := box27686_12_gram639_leftRows.map Grid.ofRows
private theorem box27686_12_gram639_left_eq : splitChild? row27686Orientation.signs box27686_12_gram638_left 0 0 1 7 (-89861023753828) false = box27686_12_gram639_left := by decide +kernel

private def box27686_12_gram639_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram638_left 0 0 1 7 (-89861023753828) true).map Grid.toRows)
private def box27686_12_gram639_right : Option (Grid 12) := box27686_12_gram639_rightRows.map Grid.ofRows
private theorem box27686_12_gram639_right_eq : splitChild? row27686Orientation.signs box27686_12_gram638_left 0 0 1 7 (-89861023753828) true = box27686_12_gram639_right := by decide +kernel

private def box27686_12_gram640_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram639_left.bind (run row27686Orientation.signs 11 0xa34140314351a051507375a154a1a471437197317031))).map Grid.toRows)
private def box27686_12_gram640_run0 : Option (Grid 12) := box27686_12_gram640_run0Rows.map Grid.ofRows
private theorem box27686_12_gram640_run0_eq : (box27686_12_gram639_left.bind (run row27686Orientation.signs 11 0xa34140314351a051507375a154a1a471437197317031)) = box27686_12_gram640_run0 := by decide +kernel

private theorem box27686_12_gram640_run : box27686_12_gram639_left.bind (run row27686Orientation.signs 11 0xa34140314351a051507375a154a1a471437197317031) = box27686_12_gram640_run0 :=
  box27686_12_gram640_run0_eq

private def box27686_12_gram640_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram640_run0 0 0 3 7 (74256626509560) false).map Grid.toRows)
private def box27686_12_gram640_left : Option (Grid 12) := box27686_12_gram640_leftRows.map Grid.ofRows
private theorem box27686_12_gram640_left_eq : splitChild? row27686Orientation.signs box27686_12_gram640_run0 0 0 3 7 (74256626509560) false = box27686_12_gram640_left := by decide +kernel

private def box27686_12_gram640_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram640_run0 0 0 3 7 (74256626509560) true).map Grid.toRows)
private def box27686_12_gram640_right : Option (Grid 12) := box27686_12_gram640_rightRows.map Grid.ofRows
private theorem box27686_12_gram640_right_eq : splitChild? row27686Orientation.signs box27686_12_gram640_run0 0 0 3 7 (74256626509560) true = box27686_12_gram640_right := by decide +kernel

private def box27686_12_gram641_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram640_left.bind (run row27686Orientation.signs 10 0x90839873807387a1974087a3a341403143717031))).map Grid.toRows)
private def box27686_12_gram641_run0 : Option (Grid 12) := box27686_12_gram641_run0Rows.map Grid.ofRows
private theorem box27686_12_gram641_run0_eq : (box27686_12_gram640_left.bind (run row27686Orientation.signs 10 0x90839873807387a1974087a3a341403143717031)) = box27686_12_gram641_run0 := by decide +kernel

private theorem box27686_12_gram641_run : box27686_12_gram640_left.bind (run row27686Orientation.signs 10 0x90839873807387a1974087a3a341403143717031) = box27686_12_gram641_run0 :=
  box27686_12_gram641_run0_eq

def box27686_12_gram641 : Tree 12 := .close 10 0x90839873807387a1974087a3a341403143717031
private theorem box27686_12_gram641_checked : box27686_12_gram641.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram640_left = true :=
  Tree.checkToFrom_close_eq box27686_12_gram641_run (by decide +kernel)

private def box27686_12_gram642_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram640_right.bind (run row27686Orientation.signs 16 0x409884a7908784937083807387a1403187a097409830a0738073437187317031))).map Grid.toRows)
private def box27686_12_gram642_run0 : Option (Grid 12) := box27686_12_gram642_run0Rows.map Grid.ofRows
private theorem box27686_12_gram642_run0_eq : (box27686_12_gram640_right.bind (run row27686Orientation.signs 16 0x409884a7908784937083807387a1403187a097409830a0738073437187317031)) = box27686_12_gram642_run0 := by decide +kernel

private theorem box27686_12_gram642_run : box27686_12_gram640_right.bind (run row27686Orientation.signs 16 0x409884a7908784937083807387a1403187a097409830a0738073437187317031) = box27686_12_gram642_run0 :=
  box27686_12_gram642_run0_eq

def box27686_12_gram642 : Tree 12 := .close 16 0x409884a7908784937083807387a1403187a097409830a0738073437187317031
private theorem box27686_12_gram642_checked : box27686_12_gram642.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram640_right = true :=
  Tree.checkToFrom_close_eq box27686_12_gram642_run (by decide +kernel)

def box27686_12_gram640 : Tree 12 := .split 11 0xa34140314351a051507375a154a1a471437197317031 3 7 (74256626509560) box27686_12_gram641 box27686_12_gram642
private theorem box27686_12_gram640_checked : box27686_12_gram640.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram639_left = true :=
  Tree.checkToFrom_split_eq box27686_12_gram640_run box27686_12_gram640_left_eq box27686_12_gram640_right_eq box27686_12_gram641_checked box27686_12_gram642_checked

private def box27686_12_gram643_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram639_right.bind (run row27686Orientation.signs 3 0x435154a1a471))).map Grid.toRows)
private def box27686_12_gram643_run0 : Option (Grid 12) := box27686_12_gram643_run0Rows.map Grid.ofRows
private theorem box27686_12_gram643_run0_eq : (box27686_12_gram639_right.bind (run row27686Orientation.signs 3 0x435154a1a471)) = box27686_12_gram643_run0 := by decide +kernel

private theorem box27686_12_gram643_run : box27686_12_gram639_right.bind (run row27686Orientation.signs 3 0x435154a1a471) = box27686_12_gram643_run0 :=
  box27686_12_gram643_run0_eq

private def box27686_12_gram643_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram643_run0 0 0 3 7 (74256626509560) false).map Grid.toRows)
private def box27686_12_gram643_left : Option (Grid 12) := box27686_12_gram643_leftRows.map Grid.ofRows
private theorem box27686_12_gram643_left_eq : splitChild? row27686Orientation.signs box27686_12_gram643_run0 0 0 3 7 (74256626509560) false = box27686_12_gram643_left := by decide +kernel

private def box27686_12_gram643_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram643_run0 0 0 3 7 (74256626509560) true).map Grid.toRows)
private def box27686_12_gram643_right : Option (Grid 12) := box27686_12_gram643_rightRows.map Grid.ofRows
private theorem box27686_12_gram643_right_eq : splitChild? row27686Orientation.signs box27686_12_gram643_run0 0 0 3 7 (74256626509560) true = box27686_12_gram643_right := by decide +kernel

private def box27686_12_gram644_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram643_left.bind (run row27686Orientation.signs 13 0x874184a084909830807387a1403187a38493a073a37143717031))).map Grid.toRows)
private def box27686_12_gram644_run0 : Option (Grid 12) := box27686_12_gram644_run0Rows.map Grid.ofRows
private theorem box27686_12_gram644_run0_eq : (box27686_12_gram643_left.bind (run row27686Orientation.signs 13 0x874184a084909830807387a1403187a38493a073a37143717031)) = box27686_12_gram644_run0 := by decide +kernel

private theorem box27686_12_gram644_run : box27686_12_gram643_left.bind (run row27686Orientation.signs 13 0x874184a084909830807387a1403187a38493a073a37143717031) = box27686_12_gram644_run0 :=
  box27686_12_gram644_run0_eq

def box27686_12_gram644 : Tree 12 := .close 13 0x874184a084909830807387a1403187a38493a073a37143717031
private theorem box27686_12_gram644_checked : box27686_12_gram644.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram643_left = true :=
  Tree.checkToFrom_close_eq box27686_12_gram644_run (by decide +kernel)

private def box27686_12_gram645_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram643_right.bind (run row27686Orientation.signs 12 0x874184908470983084a7807387a1403187a3a37143717031))).map Grid.toRows)
private def box27686_12_gram645_run0 : Option (Grid 12) := box27686_12_gram645_run0Rows.map Grid.ofRows
private theorem box27686_12_gram645_run0_eq : (box27686_12_gram643_right.bind (run row27686Orientation.signs 12 0x874184908470983084a7807387a1403187a3a37143717031)) = box27686_12_gram645_run0 := by decide +kernel

private theorem box27686_12_gram645_run : box27686_12_gram643_right.bind (run row27686Orientation.signs 12 0x874184908470983084a7807387a1403187a3a37143717031) = box27686_12_gram645_run0 :=
  box27686_12_gram645_run0_eq

def box27686_12_gram645 : Tree 12 := .close 12 0x874184908470983084a7807387a1403187a3a37143717031
private theorem box27686_12_gram645_checked : box27686_12_gram645.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram643_right = true :=
  Tree.checkToFrom_close_eq box27686_12_gram645_run (by decide +kernel)

def box27686_12_gram643 : Tree 12 := .split 3 0x435154a1a471 3 7 (74256626509560) box27686_12_gram644 box27686_12_gram645
private theorem box27686_12_gram643_checked : box27686_12_gram643.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram639_right = true :=
  Tree.checkToFrom_split_eq box27686_12_gram643_run box27686_12_gram643_left_eq box27686_12_gram643_right_eq box27686_12_gram644_checked box27686_12_gram645_checked

def box27686_12_gram639 : Tree 12 := .split 0 0x0 1 7 (-89861023753828) box27686_12_gram640 box27686_12_gram643
private theorem box27686_12_gram639_checked : box27686_12_gram639.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram638_left = true :=
  Tree.checkToFrom_split_eq box27686_12_gram639_run box27686_12_gram639_left_eq box27686_12_gram639_right_eq box27686_12_gram640_checked box27686_12_gram643_checked

private def box27686_12_gram646_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram638_right.bind (run row27686Orientation.signs 3 0x435154a1a471))).map Grid.toRows)
private def box27686_12_gram646_run0 : Option (Grid 12) := box27686_12_gram646_run0Rows.map Grid.ofRows
private theorem box27686_12_gram646_run0_eq : (box27686_12_gram638_right.bind (run row27686Orientation.signs 3 0x435154a1a471)) = box27686_12_gram646_run0 := by decide +kernel

private theorem box27686_12_gram646_run : box27686_12_gram638_right.bind (run row27686Orientation.signs 3 0x435154a1a471) = box27686_12_gram646_run0 :=
  box27686_12_gram646_run0_eq

private def box27686_12_gram646_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram646_run0 0 0 1 7 (-89861023753828) false).map Grid.toRows)
private def box27686_12_gram646_left : Option (Grid 12) := box27686_12_gram646_leftRows.map Grid.ofRows
private theorem box27686_12_gram646_left_eq : splitChild? row27686Orientation.signs box27686_12_gram646_run0 0 0 1 7 (-89861023753828) false = box27686_12_gram646_left := by decide +kernel

private def box27686_12_gram646_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram646_run0 0 0 1 7 (-89861023753828) true).map Grid.toRows)
private def box27686_12_gram646_right : Option (Grid 12) := box27686_12_gram646_rightRows.map Grid.ofRows
private theorem box27686_12_gram646_right_eq : splitChild? row27686Orientation.signs box27686_12_gram646_run0 0 0 1 7 (-89861023753828) true = box27686_12_gram646_right := by decide +kernel

private def box27686_12_gram647_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram646_left.bind (run row27686Orientation.signs 10 0xa3414351a051a941507375a154a1a47187317031))).map Grid.toRows)
private def box27686_12_gram647_run0 : Option (Grid 12) := box27686_12_gram647_run0Rows.map Grid.ofRows
private theorem box27686_12_gram647_run0_eq : (box27686_12_gram646_left.bind (run row27686Orientation.signs 10 0xa3414351a051a941507375a154a1a47187317031)) = box27686_12_gram647_run0 := by decide +kernel

private theorem box27686_12_gram647_run : box27686_12_gram646_left.bind (run row27686Orientation.signs 10 0xa3414351a051a941507375a154a1a47187317031) = box27686_12_gram647_run0 :=
  box27686_12_gram647_run0_eq

private def box27686_12_gram647_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram647_run0 0 0 3 7 (74256626509560) false).map Grid.toRows)
private def box27686_12_gram647_left : Option (Grid 12) := box27686_12_gram647_leftRows.map Grid.ofRows
private theorem box27686_12_gram647_left_eq : splitChild? row27686Orientation.signs box27686_12_gram647_run0 0 0 3 7 (74256626509560) false = box27686_12_gram647_left := by decide +kernel

private def box27686_12_gram647_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram647_run0 0 0 3 7 (74256626509560) true).map Grid.toRows)
private def box27686_12_gram647_right : Option (Grid 12) := box27686_12_gram647_rightRows.map Grid.ofRows
private theorem box27686_12_gram647_right_eq : splitChild? row27686Orientation.signs box27686_12_gram647_run0 0 0 3 7 (74256626509560) true = box27686_12_gram647_right := by decide +kernel

private def box27686_12_gram648_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram647_left.bind (run row27686Orientation.signs 32 0x90a890a4a9838073a34187a0a490a098a983807398a087a0984084a78493a983807387a0a940984084a78493a0738073a341403187a09830a073807343717031))).map Grid.toRows)
private def box27686_12_gram648_run0 : Option (Grid 12) := box27686_12_gram648_run0Rows.map Grid.ofRows
private theorem box27686_12_gram648_run0_eq : (box27686_12_gram647_left.bind (run row27686Orientation.signs 32 0x90a890a4a9838073a34187a0a490a098a983807398a087a0984084a78493a983807387a0a940984084a78493a0738073a341403187a09830a073807343717031)) = box27686_12_gram648_run0 := by decide +kernel

private theorem box27686_12_gram648_run : box27686_12_gram647_left.bind (run row27686Orientation.signs 32 0x90a890a4a9838073a34187a0a490a098a983807398a087a0984084a78493a983807387a0a940984084a78493a0738073a341403187a09830a073807343717031) = box27686_12_gram648_run0 :=
  box27686_12_gram648_run0_eq

def box27686_12_gram648 : Tree 12 := .close 32 0x90a890a4a9838073a34187a0a490a098a983807398a087a0984084a78493a983807387a0a940984084a78493a0738073a341403187a09830a073807343717031
private theorem box27686_12_gram648_checked : box27686_12_gram648.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram647_left = true :=
  Tree.checkToFrom_close_eq box27686_12_gram648_run (by decide +kernel)

private def box27686_12_gram649_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram647_right.bind (run row27686Orientation.signs 16 0x81748493817387a1984187a084a0984084a784939173a0738073437187317031))).map Grid.toRows)
private def box27686_12_gram649_run0 : Option (Grid 12) := box27686_12_gram649_run0Rows.map Grid.ofRows
private theorem box27686_12_gram649_run0_eq : (box27686_12_gram647_right.bind (run row27686Orientation.signs 16 0x81748493817387a1984187a084a0984084a784939173a0738073437187317031)) = box27686_12_gram649_run0 := by decide +kernel

private theorem box27686_12_gram649_run : box27686_12_gram647_right.bind (run row27686Orientation.signs 16 0x81748493817387a1984187a084a0984084a784939173a0738073437187317031) = box27686_12_gram649_run0 :=
  box27686_12_gram649_run0_eq

def box27686_12_gram649 : Tree 12 := .close 16 0x81748493817387a1984187a084a0984084a784939173a0738073437187317031
private theorem box27686_12_gram649_checked : box27686_12_gram649.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram647_right = true :=
  Tree.checkToFrom_close_eq box27686_12_gram649_run (by decide +kernel)

def box27686_12_gram647 : Tree 12 := .split 10 0xa3414351a051a941507375a154a1a47187317031 3 7 (74256626509560) box27686_12_gram648 box27686_12_gram649
private theorem box27686_12_gram647_checked : box27686_12_gram647.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram646_left = true :=
  Tree.checkToFrom_split_eq box27686_12_gram647_run box27686_12_gram647_left_eq box27686_12_gram647_right_eq box27686_12_gram648_checked box27686_12_gram649_checked

private def box27686_12_gram650_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram646_right.bind (run row27686Orientation.signs 2 0x75a1a471))).map Grid.toRows)
private def box27686_12_gram650_run0 : Option (Grid 12) := box27686_12_gram650_run0Rows.map Grid.ofRows
private theorem box27686_12_gram650_run0_eq : (box27686_12_gram646_right.bind (run row27686Orientation.signs 2 0x75a1a471)) = box27686_12_gram650_run0 := by decide +kernel

private theorem box27686_12_gram650_run : box27686_12_gram646_right.bind (run row27686Orientation.signs 2 0x75a1a471) = box27686_12_gram650_run0 :=
  box27686_12_gram650_run0_eq

private def box27686_12_gram650_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram650_run0 0 0 3 7 (74256626509560) false).map Grid.toRows)
private def box27686_12_gram650_left : Option (Grid 12) := box27686_12_gram650_leftRows.map Grid.ofRows
private theorem box27686_12_gram650_left_eq : splitChild? row27686Orientation.signs box27686_12_gram650_run0 0 0 3 7 (74256626509560) false = box27686_12_gram650_left := by decide +kernel

private def box27686_12_gram650_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram650_run0 0 0 3 7 (74256626509560) true).map Grid.toRows)
private def box27686_12_gram650_right : Option (Grid 12) := box27686_12_gram650_rightRows.map Grid.ofRows
private theorem box27686_12_gram650_right_eq : splitChild? row27686Orientation.signs box27686_12_gram650_run0 0 0 3 7 (74256626509560) true = box27686_12_gram650_right := by decide +kernel

private def box27686_12_gram651_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram650_left.bind (run row27686Orientation.signs 20 0x973171a8917481749783874184a084909830a073807387a1a051403187a384935073a37143717031))).map Grid.toRows)
private def box27686_12_gram651_run0 : Option (Grid 12) := box27686_12_gram651_run0Rows.map Grid.ofRows
private theorem box27686_12_gram651_run0_eq : (box27686_12_gram650_left.bind (run row27686Orientation.signs 20 0x973171a8917481749783874184a084909830a073807387a1a051403187a384935073a37143717031)) = box27686_12_gram651_run0 := by decide +kernel

private theorem box27686_12_gram651_run : box27686_12_gram650_left.bind (run row27686Orientation.signs 20 0x973171a8917481749783874184a084909830a073807387a1a051403187a384935073a37143717031) = box27686_12_gram651_run0 :=
  box27686_12_gram651_run0_eq

def box27686_12_gram651 : Tree 12 := .close 20 0x973171a8917481749783874184a084909830a073807387a1a051403187a384935073a37143717031
private theorem box27686_12_gram651_checked : box27686_12_gram651.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram650_left = true :=
  Tree.checkToFrom_close_eq box27686_12_gram651_run (by decide +kernel)

private def box27686_12_gram652_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram650_right.bind (run row27686Orientation.signs 6 0xa05140315073437197317031))).map Grid.toRows)
private def box27686_12_gram652_run0 : Option (Grid 12) := box27686_12_gram652_run0Rows.map Grid.ofRows
private theorem box27686_12_gram652_run0_eq : (box27686_12_gram650_right.bind (run row27686Orientation.signs 6 0xa05140315073437197317031)) = box27686_12_gram652_run0 := by decide +kernel

private theorem box27686_12_gram652_run : box27686_12_gram650_right.bind (run row27686Orientation.signs 6 0xa05140315073437197317031) = box27686_12_gram652_run0 :=
  box27686_12_gram652_run0_eq

private def box27686_12_gram652_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram652_run0 0 0 1 7 (-78228204475853) false).map Grid.toRows)
private def box27686_12_gram652_left : Option (Grid 12) := box27686_12_gram652_leftRows.map Grid.ofRows
private theorem box27686_12_gram652_left_eq : splitChild? row27686Orientation.signs box27686_12_gram652_run0 0 0 1 7 (-78228204475853) false = box27686_12_gram652_left := by decide +kernel

private def box27686_12_gram652_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram652_run0 0 0 1 7 (-78228204475853) true).map Grid.toRows)
private def box27686_12_gram652_right : Option (Grid 12) := box27686_12_gram652_rightRows.map Grid.ofRows
private theorem box27686_12_gram652_right_eq : splitChild? row27686Orientation.signs box27686_12_gram652_run0 0 0 1 7 (-78228204475853) true = box27686_12_gram652_right := by decide +kernel

private def box27686_12_gram653_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram652_left.bind (run row27686Orientation.signs 13 0x8174849387a1984084a787a380a38493a073a471a37143718731))).map Grid.toRows)
private def box27686_12_gram653_run0 : Option (Grid 12) := box27686_12_gram653_run0Rows.map Grid.ofRows
private theorem box27686_12_gram653_run0_eq : (box27686_12_gram652_left.bind (run row27686Orientation.signs 13 0x8174849387a1984084a787a380a38493a073a471a37143718731)) = box27686_12_gram653_run0 := by decide +kernel

private theorem box27686_12_gram653_run : box27686_12_gram652_left.bind (run row27686Orientation.signs 13 0x8174849387a1984084a787a380a38493a073a471a37143718731) = box27686_12_gram653_run0 :=
  box27686_12_gram653_run0_eq

def box27686_12_gram653 : Tree 12 := .close 13 0x8174849387a1984084a787a380a38493a073a471a37143718731
private theorem box27686_12_gram653_checked : box27686_12_gram653.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram652_left = true :=
  Tree.checkToFrom_close_eq box27686_12_gram653_run (by decide +kernel)

private def box27686_12_gram654_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram652_right.bind (run row27686Orientation.signs 17 0xa0848493807387a19871847184a0974084a787a380a3a0739143a471a37143717031))).map Grid.toRows)
private def box27686_12_gram654_run0 : Option (Grid 12) := box27686_12_gram654_run0Rows.map Grid.ofRows
private theorem box27686_12_gram654_run0_eq : (box27686_12_gram652_right.bind (run row27686Orientation.signs 17 0xa0848493807387a19871847184a0974084a787a380a3a0739143a471a37143717031)) = box27686_12_gram654_run0 := by decide +kernel

private theorem box27686_12_gram654_run : box27686_12_gram652_right.bind (run row27686Orientation.signs 17 0xa0848493807387a19871847184a0974084a787a380a3a0739143a471a37143717031) = box27686_12_gram654_run0 :=
  box27686_12_gram654_run0_eq

def box27686_12_gram654 : Tree 12 := .close 17 0xa0848493807387a19871847184a0974084a787a380a3a0739143a471a37143717031
private theorem box27686_12_gram654_checked : box27686_12_gram654.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram652_right = true :=
  Tree.checkToFrom_close_eq box27686_12_gram654_run (by decide +kernel)

def box27686_12_gram652 : Tree 12 := .split 6 0xa05140315073437197317031 1 7 (-78228204475853) box27686_12_gram653 box27686_12_gram654
private theorem box27686_12_gram652_checked : box27686_12_gram652.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram650_right = true :=
  Tree.checkToFrom_split_eq box27686_12_gram652_run box27686_12_gram652_left_eq box27686_12_gram652_right_eq box27686_12_gram653_checked box27686_12_gram654_checked

def box27686_12_gram650 : Tree 12 := .split 2 0x75a1a471 3 7 (74256626509560) box27686_12_gram651 box27686_12_gram652
private theorem box27686_12_gram650_checked : box27686_12_gram650.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram646_right = true :=
  Tree.checkToFrom_split_eq box27686_12_gram650_run box27686_12_gram650_left_eq box27686_12_gram650_right_eq box27686_12_gram651_checked box27686_12_gram652_checked

def box27686_12_gram646 : Tree 12 := .split 3 0x435154a1a471 1 7 (-89861023753828) box27686_12_gram647 box27686_12_gram650
private theorem box27686_12_gram646_checked : box27686_12_gram646.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram638_right = true :=
  Tree.checkToFrom_split_eq box27686_12_gram646_run box27686_12_gram646_left_eq box27686_12_gram646_right_eq box27686_12_gram647_checked box27686_12_gram650_checked

def box27686_12_gram638 : Tree 12 := .split 0 0x0 1 10 (89861023753827) box27686_12_gram639 box27686_12_gram646
private theorem box27686_12_gram638_checked : box27686_12_gram638.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram637_left = true :=
  Tree.checkToFrom_split_eq box27686_12_gram638_run box27686_12_gram638_left_eq box27686_12_gram638_right_eq box27686_12_gram639_checked box27686_12_gram646_checked

private def box27686_12_gram655_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram637_right.bind (run row27686Orientation.signs 4 0x3210213032717031))).map Grid.toRows)
private def box27686_12_gram655_run0 : Option (Grid 12) := box27686_12_gram655_run0Rows.map Grid.ofRows
private theorem box27686_12_gram655_run0_eq : (box27686_12_gram637_right.bind (run row27686Orientation.signs 4 0x3210213032717031)) = box27686_12_gram655_run0 := by decide +kernel

private theorem box27686_12_gram655_run : box27686_12_gram637_right.bind (run row27686Orientation.signs 4 0x3210213032717031) = box27686_12_gram655_run0 :=
  box27686_12_gram655_run0_eq

private def box27686_12_gram655_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram655_run0 0 0 1 10 (89861023753827) false).map Grid.toRows)
private def box27686_12_gram655_left : Option (Grid 12) := box27686_12_gram655_leftRows.map Grid.ofRows
private theorem box27686_12_gram655_left_eq : splitChild? row27686Orientation.signs box27686_12_gram655_run0 0 0 1 10 (89861023753827) false = box27686_12_gram655_left := by decide +kernel

private def box27686_12_gram655_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram655_run0 0 0 1 10 (89861023753827) true).map Grid.toRows)
private def box27686_12_gram655_right : Option (Grid 12) := box27686_12_gram655_rightRows.map Grid.ofRows
private theorem box27686_12_gram655_right_eq : splitChild? row27686Orientation.signs box27686_12_gram655_run0 0 0 1 10 (89861023753827) true = box27686_12_gram655_right := by decide +kernel

private def box27686_12_gram656_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram655_left.bind (run row27686Orientation.signs 2 0xa273a381))).map Grid.toRows)
private def box27686_12_gram656_run0 : Option (Grid 12) := box27686_12_gram656_run0Rows.map Grid.ofRows
private theorem box27686_12_gram656_run0_eq : (box27686_12_gram655_left.bind (run row27686Orientation.signs 2 0xa273a381)) = box27686_12_gram656_run0 := by decide +kernel

private theorem box27686_12_gram656_run : box27686_12_gram655_left.bind (run row27686Orientation.signs 2 0xa273a381) = box27686_12_gram656_run0 :=
  box27686_12_gram656_run0_eq

private def box27686_12_gram656_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram656_run0 0 0 1 7 (-89861023753828) false).map Grid.toRows)
private def box27686_12_gram656_left : Option (Grid 12) := box27686_12_gram656_leftRows.map Grid.ofRows
private theorem box27686_12_gram656_left_eq : splitChild? row27686Orientation.signs box27686_12_gram656_run0 0 0 1 7 (-89861023753828) false = box27686_12_gram656_left := by decide +kernel

private def box27686_12_gram656_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram656_run0 0 0 1 7 (-89861023753828) true).map Grid.toRows)
private def box27686_12_gram656_right : Option (Grid 12) := box27686_12_gram656_rightRows.map Grid.ofRows
private theorem box27686_12_gram656_right_eq : splitChild? row27686Orientation.signs box27686_12_gram656_run0 0 0 1 7 (-89861023753828) true = box27686_12_gram656_right := by decide +kernel

private def box27686_12_gram657_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram656_left.bind (run row27686Orientation.signs 7 0xa18787a5857387a175a187317531))).map Grid.toRows)
private def box27686_12_gram657_run0 : Option (Grid 12) := box27686_12_gram657_run0Rows.map Grid.ofRows
private theorem box27686_12_gram657_run0_eq : (box27686_12_gram656_left.bind (run row27686Orientation.signs 7 0xa18787a5857387a175a187317531)) = box27686_12_gram657_run0 := by decide +kernel

private theorem box27686_12_gram657_run : box27686_12_gram656_left.bind (run row27686Orientation.signs 7 0xa18787a5857387a175a187317531) = box27686_12_gram657_run0 :=
  box27686_12_gram657_run0_eq

def box27686_12_gram657 : Tree 12 := .close 7 0xa18787a5857387a175a187317531
private theorem box27686_12_gram657_checked : box27686_12_gram657.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram656_left = true :=
  Tree.checkToFrom_close_eq box27686_12_gram657_run (by decide +kernel)

private def box27686_12_gram658_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram656_right.bind (run row27686Orientation.signs 12 0x4351a051a32198308073507375a154a1a471a27187317031))).map Grid.toRows)
private def box27686_12_gram658_run0 : Option (Grid 12) := box27686_12_gram658_run0Rows.map Grid.ofRows
private theorem box27686_12_gram658_run0_eq : (box27686_12_gram656_right.bind (run row27686Orientation.signs 12 0x4351a051a32198308073507375a154a1a471a27187317031)) = box27686_12_gram658_run0 := by decide +kernel

private theorem box27686_12_gram658_run : box27686_12_gram656_right.bind (run row27686Orientation.signs 12 0x4351a051a32198308073507375a154a1a471a27187317031) = box27686_12_gram658_run0 :=
  box27686_12_gram658_run0_eq

private def box27686_12_gram658_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram658_run0 0 0 3 7 (98244370150290) false).map Grid.toRows)
private def box27686_12_gram658_left : Option (Grid 12) := box27686_12_gram658_leftRows.map Grid.ofRows
private theorem box27686_12_gram658_left_eq : splitChild? row27686Orientation.signs box27686_12_gram658_run0 0 0 3 7 (98244370150290) false = box27686_12_gram658_left := by decide +kernel

private def box27686_12_gram658_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram658_run0 0 0 3 7 (98244370150290) true).map Grid.toRows)
private def box27686_12_gram658_right : Option (Grid 12) := box27686_12_gram658_rightRows.map Grid.ofRows
private theorem box27686_12_gram658_right_eq : splitChild? row27686Orientation.signs box27686_12_gram658_run0 0 0 3 7 (98244370150290) true = box27686_12_gram658_right := by decide +kernel

private def box27686_12_gram659_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram658_left.bind (run row27686Orientation.signs 18 0x87a187418730809484a1a48184a0849098408073403184a787a38493a073a37143717031))).map Grid.toRows)
private def box27686_12_gram659_run0 : Option (Grid 12) := box27686_12_gram659_run0Rows.map Grid.ofRows
private theorem box27686_12_gram659_run0_eq : (box27686_12_gram658_left.bind (run row27686Orientation.signs 18 0x87a187418730809484a1a48184a0849098408073403184a787a38493a073a37143717031)) = box27686_12_gram659_run0 := by decide +kernel

private theorem box27686_12_gram659_run : box27686_12_gram658_left.bind (run row27686Orientation.signs 18 0x87a187418730809484a1a48184a0849098408073403184a787a38493a073a37143717031) = box27686_12_gram659_run0 :=
  box27686_12_gram659_run0_eq

def box27686_12_gram659 : Tree 12 := .close 18 0x87a187418730809484a1a48184a0849098408073403184a787a38493a073a37143717031
private theorem box27686_12_gram659_checked : box27686_12_gram659.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram658_left = true :=
  Tree.checkToFrom_close_eq box27686_12_gram659_run (by decide +kernel)

private def box27686_12_gram660_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram658_right.bind (run row27686Orientation.signs 14 0x8174817387a187a084a08490984084a78493a0738073a37143717031))).map Grid.toRows)
private def box27686_12_gram660_run0 : Option (Grid 12) := box27686_12_gram660_run0Rows.map Grid.ofRows
private theorem box27686_12_gram660_run0_eq : (box27686_12_gram658_right.bind (run row27686Orientation.signs 14 0x8174817387a187a084a08490984084a78493a0738073a37143717031)) = box27686_12_gram660_run0 := by decide +kernel

private theorem box27686_12_gram660_run : box27686_12_gram658_right.bind (run row27686Orientation.signs 14 0x8174817387a187a084a08490984084a78493a0738073a37143717031) = box27686_12_gram660_run0 :=
  box27686_12_gram660_run0_eq

def box27686_12_gram660 : Tree 12 := .close 14 0x8174817387a187a084a08490984084a78493a0738073a37143717031
private theorem box27686_12_gram660_checked : box27686_12_gram660.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram658_right = true :=
  Tree.checkToFrom_close_eq box27686_12_gram660_run (by decide +kernel)

def box27686_12_gram658 : Tree 12 := .split 12 0x4351a051a32198308073507375a154a1a471a27187317031 3 7 (98244370150290) box27686_12_gram659 box27686_12_gram660
private theorem box27686_12_gram658_checked : box27686_12_gram658.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram656_right = true :=
  Tree.checkToFrom_split_eq box27686_12_gram658_run box27686_12_gram658_left_eq box27686_12_gram658_right_eq box27686_12_gram659_checked box27686_12_gram660_checked

def box27686_12_gram656 : Tree 12 := .split 2 0xa273a381 1 7 (-89861023753828) box27686_12_gram657 box27686_12_gram658
private theorem box27686_12_gram656_checked : box27686_12_gram656.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram655_left = true :=
  Tree.checkToFrom_split_eq box27686_12_gram656_run box27686_12_gram656_left_eq box27686_12_gram656_right_eq box27686_12_gram657_checked box27686_12_gram658_checked

private def box27686_12_gram661_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram655_right.bind (run row27686Orientation.signs 3 0xa051507375a1))).map Grid.toRows)
private def box27686_12_gram661_run0 : Option (Grid 12) := box27686_12_gram661_run0Rows.map Grid.ofRows
private theorem box27686_12_gram661_run0_eq : (box27686_12_gram655_right.bind (run row27686Orientation.signs 3 0xa051507375a1)) = box27686_12_gram661_run0 := by decide +kernel

private theorem box27686_12_gram661_run : box27686_12_gram655_right.bind (run row27686Orientation.signs 3 0xa051507375a1) = box27686_12_gram661_run0 :=
  box27686_12_gram661_run0_eq

private def box27686_12_gram661_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram661_run0 0 0 1 7 (-89861023753828) false).map Grid.toRows)
private def box27686_12_gram661_left : Option (Grid 12) := box27686_12_gram661_leftRows.map Grid.ofRows
private theorem box27686_12_gram661_left_eq : splitChild? row27686Orientation.signs box27686_12_gram661_run0 0 0 1 7 (-89861023753828) false = box27686_12_gram661_left := by decide +kernel

private def box27686_12_gram661_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram661_run0 0 0 1 7 (-89861023753828) true).map Grid.toRows)
private def box27686_12_gram661_right : Option (Grid 12) := box27686_12_gram661_rightRows.map Grid.ofRows
private theorem box27686_12_gram661_right_eq : splitChild? row27686Orientation.signs box27686_12_gram661_run0 0 0 1 7 (-89861023753828) true = box27686_12_gram661_right := by decide +kernel

private def box27686_12_gram662_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram661_left.bind (run row27686Orientation.signs 32 0x87548493857387a175a184a1a47154714371a45143519841873175318431543187a084a085a784a771a5a1759173a073807375a154a1a471a3714371873175317031))).map Grid.toRows)
private def box27686_12_gram662_run0 : Option (Grid 12) := box27686_12_gram662_run0Rows.map Grid.ofRows
private theorem box27686_12_gram662_run0_eq : (box27686_12_gram661_left.bind (run row27686Orientation.signs 32 0x87548493857387a175a184a1a47154714371a45143519841873175318431543187a084a085a784a771a5a1759173a073807375a154a1a471a3714371873175317031)) = box27686_12_gram662_run0 := by decide +kernel

private def box27686_12_gram662_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram662_run0.bind (run row27686Orientation.signs 1 0x8754))).map Grid.toRows)
private def box27686_12_gram662_run32 : Option (Grid 12) := box27686_12_gram662_run32Rows.map Grid.ofRows
private theorem box27686_12_gram662_run32_eq : (box27686_12_gram662_run0.bind (run row27686Orientation.signs 1 0x8754)) = box27686_12_gram662_run32 := by decide +kernel

private theorem box27686_12_gram662_run : box27686_12_gram661_left.bind (run row27686Orientation.signs 33 0x87548493857387a175a184a1a47154714371a45143519841873175318431543187a084a085a784a771a5a1759173a073807375a154a1a471a3714371873175317031) = box27686_12_gram662_run32 :=
  run_from_eq row27686Orientation.signs 32 1 0x87548493857387a175a184a1a47154714371a45143519841873175318431543187a084a085a784a771a5a1759173a073807375a154a1a471a3714371873175317031 box27686_12_gram662_run0_eq (box27686_12_gram662_run32_eq)

def box27686_12_gram662 : Tree 12 := .close 33 0x87548493857387a175a184a1a47154714371a45143519841873175318431543187a084a085a784a771a5a1759173a073807375a154a1a471a3714371873175317031
private theorem box27686_12_gram662_checked : box27686_12_gram662.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram661_left = true :=
  Tree.checkToFrom_close_eq box27686_12_gram662_run (by decide +kernel)

private def box27686_12_gram663_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram661_right.bind (run row27686Orientation.signs 11 0x4351a051a941983084a78073507375a154a1a4718731))).map Grid.toRows)
private def box27686_12_gram663_run0 : Option (Grid 12) := box27686_12_gram663_run0Rows.map Grid.ofRows
private theorem box27686_12_gram663_run0_eq : (box27686_12_gram661_right.bind (run row27686Orientation.signs 11 0x4351a051a941983084a78073507375a154a1a4718731)) = box27686_12_gram663_run0 := by decide +kernel

private theorem box27686_12_gram663_run : box27686_12_gram661_right.bind (run row27686Orientation.signs 11 0x4351a051a941983084a78073507375a154a1a4718731) = box27686_12_gram663_run0 :=
  box27686_12_gram663_run0_eq

private def box27686_12_gram663_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram663_run0 0 0 3 7 (98244370150290) false).map Grid.toRows)
private def box27686_12_gram663_left : Option (Grid 12) := box27686_12_gram663_leftRows.map Grid.ofRows
private theorem box27686_12_gram663_left_eq : splitChild? row27686Orientation.signs box27686_12_gram663_run0 0 0 3 7 (98244370150290) false = box27686_12_gram663_left := by decide +kernel

private def box27686_12_gram663_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram663_run0 0 0 3 7 (98244370150290) true).map Grid.toRows)
private def box27686_12_gram663_right : Option (Grid 12) := box27686_12_gram663_rightRows.map Grid.ofRows
private theorem box27686_12_gram663_right_eq : splitChild? row27686Orientation.signs box27686_12_gram663_run0 0 0 3 7 (98244370150290) true = box27686_12_gram663_right := by decide +kernel

private def box27686_12_gram664_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram663_left.bind (run row27686Orientation.signs 9 0x984084a084934031a0738073a37143717031))).map Grid.toRows)
private def box27686_12_gram664_run0 : Option (Grid 12) := box27686_12_gram664_run0Rows.map Grid.ofRows
private theorem box27686_12_gram664_run0_eq : (box27686_12_gram663_left.bind (run row27686Orientation.signs 9 0x984084a084934031a0738073a37143717031)) = box27686_12_gram664_run0 := by decide +kernel

private theorem box27686_12_gram664_run : box27686_12_gram663_left.bind (run row27686Orientation.signs 9 0x984084a084934031a0738073a37143717031) = box27686_12_gram664_run0 :=
  box27686_12_gram664_run0_eq

private def box27686_12_gram664_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram664_run0 0 0 1 7 (-78228204475853) false).map Grid.toRows)
private def box27686_12_gram664_left : Option (Grid 12) := box27686_12_gram664_leftRows.map Grid.ofRows
private theorem box27686_12_gram664_left_eq : splitChild? row27686Orientation.signs box27686_12_gram664_run0 0 0 1 7 (-78228204475853) false = box27686_12_gram664_left := by decide +kernel

private def box27686_12_gram664_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram664_run0 0 0 1 7 (-78228204475853) true).map Grid.toRows)
private def box27686_12_gram664_right : Option (Grid 12) := box27686_12_gram664_rightRows.map Grid.ofRows
private theorem box27686_12_gram664_right_eq : splitChild? row27686Orientation.signs box27686_12_gram664_run0 0 0 1 7 (-78228204475853) true = box27686_12_gram664_right := by decide +kernel

private def box27686_12_gram665_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram664_left.bind (run row27686Orientation.signs 15 0xa980a9409840983040a990a480a4a0848493a9838073a471a37143717031))).map Grid.toRows)
private def box27686_12_gram665_run0 : Option (Grid 12) := box27686_12_gram665_run0Rows.map Grid.ofRows
private theorem box27686_12_gram665_run0_eq : (box27686_12_gram664_left.bind (run row27686Orientation.signs 15 0xa980a9409840983040a990a480a4a0848493a9838073a471a37143717031)) = box27686_12_gram665_run0 := by decide +kernel

private theorem box27686_12_gram665_run : box27686_12_gram664_left.bind (run row27686Orientation.signs 15 0xa980a9409840983040a990a480a4a0848493a9838073a471a37143717031) = box27686_12_gram665_run0 :=
  box27686_12_gram665_run0_eq

def box27686_12_gram665 : Tree 12 := .close 15 0xa980a9409840983040a990a480a4a0848493a9838073a471a37143717031
private theorem box27686_12_gram665_checked : box27686_12_gram665.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram664_left = true :=
  Tree.checkToFrom_close_eq box27686_12_gram665_run (by decide +kernel)

private def box27686_12_gram666_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram664_right.bind (run row27686Orientation.signs 12 0x87a1873080a487a384938193a0739143a471a37143717031))).map Grid.toRows)
private def box27686_12_gram666_run0 : Option (Grid 12) := box27686_12_gram666_run0Rows.map Grid.ofRows
private theorem box27686_12_gram666_run0_eq : (box27686_12_gram664_right.bind (run row27686Orientation.signs 12 0x87a1873080a487a384938193a0739143a471a37143717031)) = box27686_12_gram666_run0 := by decide +kernel

private theorem box27686_12_gram666_run : box27686_12_gram664_right.bind (run row27686Orientation.signs 12 0x87a1873080a487a384938193a0739143a471a37143717031) = box27686_12_gram666_run0 :=
  box27686_12_gram666_run0_eq

def box27686_12_gram666 : Tree 12 := .close 12 0x87a1873080a487a384938193a0739143a471a37143717031
private theorem box27686_12_gram666_checked : box27686_12_gram666.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram664_right = true :=
  Tree.checkToFrom_close_eq box27686_12_gram666_run (by decide +kernel)

def box27686_12_gram664 : Tree 12 := .split 9 0x984084a084934031a0738073a37143717031 1 7 (-78228204475853) box27686_12_gram665 box27686_12_gram666
private theorem box27686_12_gram664_checked : box27686_12_gram664.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram663_left = true :=
  Tree.checkToFrom_split_eq box27686_12_gram664_run box27686_12_gram664_left_eq box27686_12_gram664_right_eq box27686_12_gram665_checked box27686_12_gram666_checked

private def box27686_12_gram667_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram663_right.bind (run row27686Orientation.signs 19 0x917497839183817387a1984187a084a08490984084a784939173a0738073a371437187317031))).map Grid.toRows)
private def box27686_12_gram667_run0 : Option (Grid 12) := box27686_12_gram667_run0Rows.map Grid.ofRows
private theorem box27686_12_gram667_run0_eq : (box27686_12_gram663_right.bind (run row27686Orientation.signs 19 0x917497839183817387a1984187a084a08490984084a784939173a0738073a371437187317031)) = box27686_12_gram667_run0 := by decide +kernel

private theorem box27686_12_gram667_run : box27686_12_gram663_right.bind (run row27686Orientation.signs 19 0x917497839183817387a1984187a084a08490984084a784939173a0738073a371437187317031) = box27686_12_gram667_run0 :=
  box27686_12_gram667_run0_eq

def box27686_12_gram667 : Tree 12 := .close 19 0x917497839183817387a1984187a084a08490984084a784939173a0738073a371437187317031
private theorem box27686_12_gram667_checked : box27686_12_gram667.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram663_right = true :=
  Tree.checkToFrom_close_eq box27686_12_gram667_run (by decide +kernel)

def box27686_12_gram663 : Tree 12 := .split 11 0x4351a051a941983084a78073507375a154a1a4718731 3 7 (98244370150290) box27686_12_gram664 box27686_12_gram667
private theorem box27686_12_gram663_checked : box27686_12_gram663.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram661_right = true :=
  Tree.checkToFrom_split_eq box27686_12_gram663_run box27686_12_gram663_left_eq box27686_12_gram663_right_eq box27686_12_gram664_checked box27686_12_gram667_checked

def box27686_12_gram661 : Tree 12 := .split 3 0xa051507375a1 1 7 (-89861023753828) box27686_12_gram662 box27686_12_gram663
private theorem box27686_12_gram661_checked : box27686_12_gram661.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram655_right = true :=
  Tree.checkToFrom_split_eq box27686_12_gram661_run box27686_12_gram661_left_eq box27686_12_gram661_right_eq box27686_12_gram662_checked box27686_12_gram663_checked

def box27686_12_gram655 : Tree 12 := .split 4 0x3210213032717031 1 10 (89861023753827) box27686_12_gram656 box27686_12_gram661
private theorem box27686_12_gram655_checked : box27686_12_gram655.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram637_right = true :=
  Tree.checkToFrom_split_eq box27686_12_gram655_run box27686_12_gram655_left_eq box27686_12_gram655_right_eq box27686_12_gram656_checked box27686_12_gram661_checked

def box27686_12_gram637 : Tree 12 := .split 0 0x0 3 7 (86250498329925) box27686_12_gram638 box27686_12_gram655
private theorem box27686_12_gram637_checked : box27686_12_gram637.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram619_right = true :=
  Tree.checkToFrom_split_eq box27686_12_gram637_run box27686_12_gram637_left_eq box27686_12_gram637_right_eq box27686_12_gram638_checked box27686_12_gram655_checked

def box27686_12_gram619 : Tree 12 := .split 0 0x0 1 10 (66595385197877) box27686_12_gram620 box27686_12_gram637
theorem box27686_12_gram619_checked : box27686_12_gram619.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram618_left = true :=
  Tree.checkToFrom_split_eq box27686_12_gram619_run box27686_12_gram619_left_eq box27686_12_gram619_right_eq box27686_12_gram620_checked box27686_12_gram637_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
