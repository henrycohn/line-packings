module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box13.Bounds

/-! # Gram checks for row 27686 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_13_gram629_run : box27686_13_gram628_left.bind (run row27686Orientation.signs 0 0x0) = box27686_13_gram628_left :=
  run_from_zero row27686Orientation.signs 0 box27686_13_gram628_left

private def box27686_13_gram629_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram628_left 0 0 1 10 (67047317874557) false).map Grid.toRows)
private def box27686_13_gram629_left : Option (Grid 12) := box27686_13_gram629_leftRows.map Grid.ofRows
private theorem box27686_13_gram629_left_eq : splitChild? row27686Orientation.signs box27686_13_gram628_left 0 0 1 10 (67047317874557) false = box27686_13_gram629_left := by decide +kernel

private def box27686_13_gram629_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram628_left 0 0 1 10 (67047317874557) true).map Grid.toRows)
private def box27686_13_gram629_right : Option (Grid 12) := box27686_13_gram629_rightRows.map Grid.ofRows
private theorem box27686_13_gram629_right_eq : splitChild? row27686Orientation.signs box27686_13_gram628_left 0 0 1 10 (67047317874557) true = box27686_13_gram629_right := by decide +kernel

private theorem box27686_13_gram630_run : box27686_13_gram629_left.bind (run row27686Orientation.signs 0 0x0) = box27686_13_gram629_left :=
  run_from_zero row27686Orientation.signs 0 box27686_13_gram629_left

private def box27686_13_gram630_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram629_left 0 0 3 7 (86575239000243) false).map Grid.toRows)
private def box27686_13_gram630_left : Option (Grid 12) := box27686_13_gram630_leftRows.map Grid.ofRows
private theorem box27686_13_gram630_left_eq : splitChild? row27686Orientation.signs box27686_13_gram629_left 0 0 3 7 (86575239000243) false = box27686_13_gram630_left := by decide +kernel

private def box27686_13_gram630_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram629_left 0 0 3 7 (86575239000243) true).map Grid.toRows)
private def box27686_13_gram630_right : Option (Grid 12) := box27686_13_gram630_rightRows.map Grid.ofRows
private theorem box27686_13_gram630_right_eq : splitChild? row27686Orientation.signs box27686_13_gram629_left 0 0 3 7 (86575239000243) true = box27686_13_gram630_right := by decide +kernel

private theorem box27686_13_gram631_run : box27686_13_gram630_left.bind (run row27686Orientation.signs 0 0x0) = box27686_13_gram630_left :=
  run_from_zero row27686Orientation.signs 0 box27686_13_gram630_left

private def box27686_13_gram631_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram630_left 0 0 1 7 (-90268420643306) false).map Grid.toRows)
private def box27686_13_gram631_left : Option (Grid 12) := box27686_13_gram631_leftRows.map Grid.ofRows
private theorem box27686_13_gram631_left_eq : splitChild? row27686Orientation.signs box27686_13_gram630_left 0 0 1 7 (-90268420643306) false = box27686_13_gram631_left := by decide +kernel

private def box27686_13_gram631_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram630_left 0 0 1 7 (-90268420643306) true).map Grid.toRows)
private def box27686_13_gram631_right : Option (Grid 12) := box27686_13_gram631_rightRows.map Grid.ofRows
private theorem box27686_13_gram631_right_eq : splitChild? row27686Orientation.signs box27686_13_gram630_left 0 0 1 7 (-90268420643306) true = box27686_13_gram631_right := by decide +kernel

private def box27686_13_gram632_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram631_left.bind (run row27686Orientation.signs 14 0xa271a273a32121303210a27321303210213032102173437132718731))).map Grid.toRows)
private def box27686_13_gram632_run0 : Option (Grid 12) := box27686_13_gram632_run0Rows.map Grid.ofRows
private theorem box27686_13_gram632_run0_eq : (box27686_13_gram631_left.bind (run row27686Orientation.signs 14 0xa271a273a32121303210a27321303210213032102173437132718731)) = box27686_13_gram632_run0 := by decide +kernel

private theorem box27686_13_gram632_run : box27686_13_gram631_left.bind (run row27686Orientation.signs 14 0xa271a273a32121303210a27321303210213032102173437132718731) = box27686_13_gram632_run0 :=
  box27686_13_gram632_run0_eq

private def box27686_13_gram632_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram632_run0 0 0 1 10 (43826215105809) false).map Grid.toRows)
private def box27686_13_gram632_left : Option (Grid 12) := box27686_13_gram632_leftRows.map Grid.ofRows
private theorem box27686_13_gram632_left_eq : splitChild? row27686Orientation.signs box27686_13_gram632_run0 0 0 1 10 (43826215105809) false = box27686_13_gram632_left := by decide +kernel

private def box27686_13_gram632_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram632_run0 0 0 1 10 (43826215105809) true).map Grid.toRows)
private def box27686_13_gram632_right : Option (Grid 12) := box27686_13_gram632_rightRows.map Grid.ofRows
private theorem box27686_13_gram632_right_eq : splitChild? row27686Orientation.signs box27686_13_gram632_run0 0 0 1 10 (43826215105809) true = box27686_13_gram632_right := by decide +kernel

private def box27686_13_gram633_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram632_left.bind (run row27686Orientation.signs 1 0xa321))).map Grid.toRows)
private def box27686_13_gram633_run0 : Option (Grid 12) := box27686_13_gram633_run0Rows.map Grid.ofRows
private theorem box27686_13_gram633_run0_eq : (box27686_13_gram632_left.bind (run row27686Orientation.signs 1 0xa321)) = box27686_13_gram633_run0 := by decide +kernel

private theorem box27686_13_gram633_run : box27686_13_gram632_left.bind (run row27686Orientation.signs 1 0xa321) = box27686_13_gram633_run0 :=
  box27686_13_gram633_run0_eq

private def box27686_13_gram633_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram633_run0 0 0 3 7 (74595369451563) false).map Grid.toRows)
private def box27686_13_gram633_left : Option (Grid 12) := box27686_13_gram633_leftRows.map Grid.ofRows
private theorem box27686_13_gram633_left_eq : splitChild? row27686Orientation.signs box27686_13_gram633_run0 0 0 3 7 (74595369451563) false = box27686_13_gram633_left := by decide +kernel

private def box27686_13_gram633_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram633_run0 0 0 3 7 (74595369451563) true).map Grid.toRows)
private def box27686_13_gram633_right : Option (Grid 12) := box27686_13_gram633_rightRows.map Grid.ofRows
private theorem box27686_13_gram633_right_eq : splitChild? row27686Orientation.signs box27686_13_gram633_run0 0 0 3 7 (74595369451563) true = box27686_13_gram633_right := by decide +kernel

private def box27686_13_gram634_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram633_left.bind (run row27686Orientation.signs 5 0x71a881a787a187a3a371))).map Grid.toRows)
private def box27686_13_gram634_run0 : Option (Grid 12) := box27686_13_gram634_run0Rows.map Grid.ofRows
private theorem box27686_13_gram634_run0_eq : (box27686_13_gram633_left.bind (run row27686Orientation.signs 5 0x71a881a787a187a3a371)) = box27686_13_gram634_run0 := by decide +kernel

private theorem box27686_13_gram634_run : box27686_13_gram633_left.bind (run row27686Orientation.signs 5 0x71a881a787a187a3a371) = box27686_13_gram634_run0 :=
  box27686_13_gram634_run0_eq

def box27686_13_gram634 : Tree 12 := .close 5 0x71a881a787a187a3a371
private theorem box27686_13_gram634_checked : box27686_13_gram634.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram633_left = true :=
  Tree.checkToFrom_close_eq box27686_13_gram634_run (by decide +kernel)

private def box27686_13_gram635_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram633_right.bind (run row27686Orientation.signs 7 0x873287a182a181a7827332718731))).map Grid.toRows)
private def box27686_13_gram635_run0 : Option (Grid 12) := box27686_13_gram635_run0Rows.map Grid.ofRows
private theorem box27686_13_gram635_run0_eq : (box27686_13_gram633_right.bind (run row27686Orientation.signs 7 0x873287a182a181a7827332718731)) = box27686_13_gram635_run0 := by decide +kernel

private theorem box27686_13_gram635_run : box27686_13_gram633_right.bind (run row27686Orientation.signs 7 0x873287a182a181a7827332718731) = box27686_13_gram635_run0 :=
  box27686_13_gram635_run0_eq

def box27686_13_gram635 : Tree 12 := .close 7 0x873287a182a181a7827332718731
private theorem box27686_13_gram635_checked : box27686_13_gram635.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram633_right = true :=
  Tree.checkToFrom_close_eq box27686_13_gram635_run (by decide +kernel)

def box27686_13_gram633 : Tree 12 := .split 1 0xa321 3 7 (74595369451563) box27686_13_gram634 box27686_13_gram635
private theorem box27686_13_gram633_checked : box27686_13_gram633.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram632_left = true :=
  Tree.checkToFrom_split_eq box27686_13_gram633_run box27686_13_gram633_left_eq box27686_13_gram633_right_eq box27686_13_gram634_checked box27686_13_gram635_checked

private def box27686_13_gram636_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram632_right.bind (run row27686Orientation.signs 4 0x435154a1a471a271))).map Grid.toRows)
private def box27686_13_gram636_run0 : Option (Grid 12) := box27686_13_gram636_run0Rows.map Grid.ofRows
private theorem box27686_13_gram636_run0_eq : (box27686_13_gram632_right.bind (run row27686Orientation.signs 4 0x435154a1a471a271)) = box27686_13_gram636_run0 := by decide +kernel

private theorem box27686_13_gram636_run : box27686_13_gram632_right.bind (run row27686Orientation.signs 4 0x435154a1a471a271) = box27686_13_gram636_run0 :=
  box27686_13_gram636_run0_eq

private def box27686_13_gram636_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram636_run0 0 0 3 7 (74595369451563) false).map Grid.toRows)
private def box27686_13_gram636_left : Option (Grid 12) := box27686_13_gram636_leftRows.map Grid.ofRows
private theorem box27686_13_gram636_left_eq : splitChild? row27686Orientation.signs box27686_13_gram636_run0 0 0 3 7 (74595369451563) false = box27686_13_gram636_left := by decide +kernel

private def box27686_13_gram636_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram636_run0 0 0 3 7 (74595369451563) true).map Grid.toRows)
private def box27686_13_gram636_right : Option (Grid 12) := box27686_13_gram636_rightRows.map Grid.ofRows
private theorem box27686_13_gram636_right_eq : splitChild? row27686Orientation.signs box27686_13_gram636_run0 0 0 3 7 (74595369451563) true = box27686_13_gram636_right := by decide +kernel

private def box27686_13_gram637_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram636_left.bind (run row27686Orientation.signs 4 0x8493983080737031))).map Grid.toRows)
private def box27686_13_gram637_run0 : Option (Grid 12) := box27686_13_gram637_run0Rows.map Grid.ofRows
private theorem box27686_13_gram637_run0_eq : (box27686_13_gram636_left.bind (run row27686Orientation.signs 4 0x8493983080737031)) = box27686_13_gram637_run0 := by decide +kernel

private theorem box27686_13_gram637_run : box27686_13_gram636_left.bind (run row27686Orientation.signs 4 0x8493983080737031) = box27686_13_gram637_run0 :=
  box27686_13_gram637_run0_eq

private def box27686_13_gram637_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram637_run0 0 0 1 10 (55436766490183) false).map Grid.toRows)
private def box27686_13_gram637_left : Option (Grid 12) := box27686_13_gram637_leftRows.map Grid.ofRows
private theorem box27686_13_gram637_left_eq : splitChild? row27686Orientation.signs box27686_13_gram637_run0 0 0 1 10 (55436766490183) false = box27686_13_gram637_left := by decide +kernel

private def box27686_13_gram637_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram637_run0 0 0 1 10 (55436766490183) true).map Grid.toRows)
private def box27686_13_gram637_right : Option (Grid 12) := box27686_13_gram637_rightRows.map Grid.ofRows
private theorem box27686_13_gram637_right_eq : splitChild? row27686Orientation.signs box27686_13_gram637_run0 0 0 1 10 (55436766490183) true = box27686_13_gram637_right := by decide +kernel

private def box27686_13_gram638_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram637_left.bind (run row27686Orientation.signs 5 0x8490984084a7807387a1))).map Grid.toRows)
private def box27686_13_gram638_run0 : Option (Grid 12) := box27686_13_gram638_run0Rows.map Grid.ofRows
private theorem box27686_13_gram638_run0_eq : (box27686_13_gram637_left.bind (run row27686Orientation.signs 5 0x8490984084a7807387a1)) = box27686_13_gram638_run0 := by decide +kernel

private theorem box27686_13_gram638_run : box27686_13_gram637_left.bind (run row27686Orientation.signs 5 0x8490984084a7807387a1) = box27686_13_gram638_run0 :=
  box27686_13_gram638_run0_eq

def box27686_13_gram638 : Tree 12 := .close 5 0x8490984084a7807387a1
private theorem box27686_13_gram638_checked : box27686_13_gram638.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram637_left = true :=
  Tree.checkToFrom_close_eq box27686_13_gram638_run (by decide +kernel)

private def box27686_13_gram639_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram637_right.bind (run row27686Orientation.signs 14 0x817484938473817387a143714351984084a787a354a1a471a371a341))).map Grid.toRows)
private def box27686_13_gram639_run0 : Option (Grid 12) := box27686_13_gram639_run0Rows.map Grid.ofRows
private theorem box27686_13_gram639_run0_eq : (box27686_13_gram637_right.bind (run row27686Orientation.signs 14 0x817484938473817387a143714351984084a787a354a1a471a371a341)) = box27686_13_gram639_run0 := by decide +kernel

private theorem box27686_13_gram639_run : box27686_13_gram637_right.bind (run row27686Orientation.signs 14 0x817484938473817387a143714351984084a787a354a1a471a371a341) = box27686_13_gram639_run0 :=
  box27686_13_gram639_run0_eq

def box27686_13_gram639 : Tree 12 := .close 14 0x817484938473817387a143714351984084a787a354a1a471a371a341
private theorem box27686_13_gram639_checked : box27686_13_gram639.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram637_right = true :=
  Tree.checkToFrom_close_eq box27686_13_gram639_run (by decide +kernel)

def box27686_13_gram637 : Tree 12 := .split 4 0x8493983080737031 1 10 (55436766490183) box27686_13_gram638 box27686_13_gram639
private theorem box27686_13_gram637_checked : box27686_13_gram637.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram636_left = true :=
  Tree.checkToFrom_split_eq box27686_13_gram637_run box27686_13_gram637_left_eq box27686_13_gram637_right_eq box27686_13_gram638_checked box27686_13_gram639_checked

private def box27686_13_gram640_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram636_right.bind (run row27686Orientation.signs 31 0xa490a980981090a880a7a983a073807387a2708282a1a281a081a271a051a9418031a32198308230213081a78273917380735043a3714371327187317031))).map Grid.toRows)
private def box27686_13_gram640_run0 : Option (Grid 12) := box27686_13_gram640_run0Rows.map Grid.ofRows
private theorem box27686_13_gram640_run0_eq : (box27686_13_gram636_right.bind (run row27686Orientation.signs 31 0xa490a980981090a880a7a983a073807387a2708282a1a281a081a271a051a9418031a32198308230213081a78273917380735043a3714371327187317031)) = box27686_13_gram640_run0 := by decide +kernel

private theorem box27686_13_gram640_run : box27686_13_gram636_right.bind (run row27686Orientation.signs 31 0xa490a980981090a880a7a983a073807387a2708282a1a281a081a271a051a9418031a32198308230213081a78273917380735043a3714371327187317031) = box27686_13_gram640_run0 :=
  box27686_13_gram640_run0_eq

def box27686_13_gram640 : Tree 12 := .close 31 0xa490a980981090a880a7a983a073807387a2708282a1a281a081a271a051a9418031a32198308230213081a78273917380735043a3714371327187317031
private theorem box27686_13_gram640_checked : box27686_13_gram640.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram636_right = true :=
  Tree.checkToFrom_close_eq box27686_13_gram640_run (by decide +kernel)

def box27686_13_gram636 : Tree 12 := .split 4 0x435154a1a471a271 3 7 (74595369451563) box27686_13_gram637 box27686_13_gram640
private theorem box27686_13_gram636_checked : box27686_13_gram636.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram632_right = true :=
  Tree.checkToFrom_split_eq box27686_13_gram636_run box27686_13_gram636_left_eq box27686_13_gram636_right_eq box27686_13_gram637_checked box27686_13_gram640_checked

def box27686_13_gram632 : Tree 12 := .split 14 0xa271a273a32121303210a27321303210213032102173437132718731 1 10 (43826215105809) box27686_13_gram633 box27686_13_gram636
private theorem box27686_13_gram632_checked : box27686_13_gram632.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram631_left = true :=
  Tree.checkToFrom_split_eq box27686_13_gram632_run box27686_13_gram632_left_eq box27686_13_gram632_right_eq box27686_13_gram633_checked box27686_13_gram636_checked

private def box27686_13_gram641_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram631_right.bind (run row27686Orientation.signs 2 0x84717031))).map Grid.toRows)
private def box27686_13_gram641_run0 : Option (Grid 12) := box27686_13_gram641_run0Rows.map Grid.ofRows
private theorem box27686_13_gram641_run0_eq : (box27686_13_gram631_right.bind (run row27686Orientation.signs 2 0x84717031)) = box27686_13_gram641_run0 := by decide +kernel

private theorem box27686_13_gram641_run : box27686_13_gram631_right.bind (run row27686Orientation.signs 2 0x84717031) = box27686_13_gram641_run0 :=
  box27686_13_gram641_run0_eq

private def box27686_13_gram641_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram641_run0 0 0 1 10 (43826215105809) false).map Grid.toRows)
private def box27686_13_gram641_left : Option (Grid 12) := box27686_13_gram641_leftRows.map Grid.ofRows
private theorem box27686_13_gram641_left_eq : splitChild? row27686Orientation.signs box27686_13_gram641_run0 0 0 1 10 (43826215105809) false = box27686_13_gram641_left := by decide +kernel

private def box27686_13_gram641_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram641_run0 0 0 1 10 (43826215105809) true).map Grid.toRows)
private def box27686_13_gram641_right : Option (Grid 12) := box27686_13_gram641_rightRows.map Grid.ofRows
private theorem box27686_13_gram641_right_eq : splitChild? row27686Orientation.signs box27686_13_gram641_run0 0 0 1 10 (43826215105809) true = box27686_13_gram641_right := by decide +kernel

private def box27686_13_gram642_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram641_left.bind (run row27686Orientation.signs 7 0x87418490984084a7807387a1a471))).map Grid.toRows)
private def box27686_13_gram642_run0 : Option (Grid 12) := box27686_13_gram642_run0Rows.map Grid.ofRows
private theorem box27686_13_gram642_run0_eq : (box27686_13_gram641_left.bind (run row27686Orientation.signs 7 0x87418490984084a7807387a1a471)) = box27686_13_gram642_run0 := by decide +kernel

private theorem box27686_13_gram642_run : box27686_13_gram641_left.bind (run row27686Orientation.signs 7 0x87418490984084a7807387a1a471) = box27686_13_gram642_run0 :=
  box27686_13_gram642_run0_eq

def box27686_13_gram642 : Tree 12 := .close 7 0x87418490984084a7807387a1a471
private theorem box27686_13_gram642_checked : box27686_13_gram642.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram641_left = true :=
  Tree.checkToFrom_close_eq box27686_13_gram642_run (by decide +kernel)

private def box27686_13_gram643_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram641_right.bind (run row27686Orientation.signs 7 0x87418490984084a7807387a1a471))).map Grid.toRows)
private def box27686_13_gram643_run0 : Option (Grid 12) := box27686_13_gram643_run0Rows.map Grid.ofRows
private theorem box27686_13_gram643_run0_eq : (box27686_13_gram641_right.bind (run row27686Orientation.signs 7 0x87418490984084a7807387a1a471)) = box27686_13_gram643_run0 := by decide +kernel

private theorem box27686_13_gram643_run : box27686_13_gram641_right.bind (run row27686Orientation.signs 7 0x87418490984084a7807387a1a471) = box27686_13_gram643_run0 :=
  box27686_13_gram643_run0_eq

def box27686_13_gram643 : Tree 12 := .close 7 0x87418490984084a7807387a1a471
private theorem box27686_13_gram643_checked : box27686_13_gram643.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram641_right = true :=
  Tree.checkToFrom_close_eq box27686_13_gram643_run (by decide +kernel)

def box27686_13_gram641 : Tree 12 := .split 2 0x84717031 1 10 (43826215105809) box27686_13_gram642 box27686_13_gram643
private theorem box27686_13_gram641_checked : box27686_13_gram641.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram631_right = true :=
  Tree.checkToFrom_split_eq box27686_13_gram641_run box27686_13_gram641_left_eq box27686_13_gram641_right_eq box27686_13_gram642_checked box27686_13_gram643_checked

def box27686_13_gram631 : Tree 12 := .split 0 0x0 1 7 (-90268420643306) box27686_13_gram632 box27686_13_gram641
private theorem box27686_13_gram631_checked : box27686_13_gram631.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram630_left = true :=
  Tree.checkToFrom_split_eq box27686_13_gram631_run box27686_13_gram631_left_eq box27686_13_gram631_right_eq box27686_13_gram632_checked box27686_13_gram641_checked

private def box27686_13_gram644_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram630_right.bind (run row27686Orientation.signs 7 0xa273827332102130321021303271))).map Grid.toRows)
private def box27686_13_gram644_run0 : Option (Grid 12) := box27686_13_gram644_run0Rows.map Grid.ofRows
private theorem box27686_13_gram644_run0_eq : (box27686_13_gram630_right.bind (run row27686Orientation.signs 7 0xa273827332102130321021303271)) = box27686_13_gram644_run0 := by decide +kernel

private theorem box27686_13_gram644_run : box27686_13_gram630_right.bind (run row27686Orientation.signs 7 0xa273827332102130321021303271) = box27686_13_gram644_run0 :=
  box27686_13_gram644_run0_eq

private def box27686_13_gram644_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram644_run0 0 0 1 7 (-90268420643306) false).map Grid.toRows)
private def box27686_13_gram644_left : Option (Grid 12) := box27686_13_gram644_leftRows.map Grid.ofRows
private theorem box27686_13_gram644_left_eq : splitChild? row27686Orientation.signs box27686_13_gram644_run0 0 0 1 7 (-90268420643306) false = box27686_13_gram644_left := by decide +kernel

private def box27686_13_gram644_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram644_run0 0 0 1 7 (-90268420643306) true).map Grid.toRows)
private def box27686_13_gram644_right : Option (Grid 12) := box27686_13_gram644_rightRows.map Grid.ofRows
private theorem box27686_13_gram644_right_eq : splitChild? row27686Orientation.signs box27686_13_gram644_run0 0 0 1 7 (-90268420643306) true = box27686_13_gram644_right := by decide +kernel

private def box27686_13_gram645_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram644_left.bind (run row27686Orientation.signs 4 0x81a7a18787a18731))).map Grid.toRows)
private def box27686_13_gram645_run0 : Option (Grid 12) := box27686_13_gram645_run0Rows.map Grid.ofRows
private theorem box27686_13_gram645_run0_eq : (box27686_13_gram644_left.bind (run row27686Orientation.signs 4 0x81a7a18787a18731)) = box27686_13_gram645_run0 := by decide +kernel

private theorem box27686_13_gram645_run : box27686_13_gram644_left.bind (run row27686Orientation.signs 4 0x81a7a18787a18731) = box27686_13_gram645_run0 :=
  box27686_13_gram645_run0_eq

def box27686_13_gram645 : Tree 12 := .close 4 0x81a7a18787a18731
private theorem box27686_13_gram645_checked : box27686_13_gram645.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram644_left = true :=
  Tree.checkToFrom_close_eq box27686_13_gram645_run (by decide +kernel)

private def box27686_13_gram646_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram644_right.bind (run row27686Orientation.signs 13 0x87418490984084a781a7807387a1872182a1a4718471a2718731))).map Grid.toRows)
private def box27686_13_gram646_run0 : Option (Grid 12) := box27686_13_gram646_run0Rows.map Grid.ofRows
private theorem box27686_13_gram646_run0_eq : (box27686_13_gram644_right.bind (run row27686Orientation.signs 13 0x87418490984084a781a7807387a1872182a1a4718471a2718731)) = box27686_13_gram646_run0 := by decide +kernel

private theorem box27686_13_gram646_run : box27686_13_gram644_right.bind (run row27686Orientation.signs 13 0x87418490984084a781a7807387a1872182a1a4718471a2718731) = box27686_13_gram646_run0 :=
  box27686_13_gram646_run0_eq

def box27686_13_gram646 : Tree 12 := .close 13 0x87418490984084a781a7807387a1872182a1a4718471a2718731
private theorem box27686_13_gram646_checked : box27686_13_gram646.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram644_right = true :=
  Tree.checkToFrom_close_eq box27686_13_gram646_run (by decide +kernel)

def box27686_13_gram644 : Tree 12 := .split 7 0xa273827332102130321021303271 1 7 (-90268420643306) box27686_13_gram645 box27686_13_gram646
private theorem box27686_13_gram644_checked : box27686_13_gram644.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram630_right = true :=
  Tree.checkToFrom_split_eq box27686_13_gram644_run box27686_13_gram644_left_eq box27686_13_gram644_right_eq box27686_13_gram645_checked box27686_13_gram646_checked

def box27686_13_gram630 : Tree 12 := .split 0 0x0 3 7 (86575239000243) box27686_13_gram631 box27686_13_gram644
private theorem box27686_13_gram630_checked : box27686_13_gram630.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram629_left = true :=
  Tree.checkToFrom_split_eq box27686_13_gram630_run box27686_13_gram630_left_eq box27686_13_gram630_right_eq box27686_13_gram631_checked box27686_13_gram644_checked

private theorem box27686_13_gram647_run : box27686_13_gram629_right.bind (run row27686Orientation.signs 0 0x0) = box27686_13_gram629_right :=
  run_from_zero row27686Orientation.signs 0 box27686_13_gram629_right

private def box27686_13_gram647_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram629_right 0 0 3 7 (86575239000243) false).map Grid.toRows)
private def box27686_13_gram647_left : Option (Grid 12) := box27686_13_gram647_leftRows.map Grid.ofRows
private theorem box27686_13_gram647_left_eq : splitChild? row27686Orientation.signs box27686_13_gram629_right 0 0 3 7 (86575239000243) false = box27686_13_gram647_left := by decide +kernel

private def box27686_13_gram647_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram629_right 0 0 3 7 (86575239000243) true).map Grid.toRows)
private def box27686_13_gram647_right : Option (Grid 12) := box27686_13_gram647_rightRows.map Grid.ofRows
private theorem box27686_13_gram647_right_eq : splitChild? row27686Orientation.signs box27686_13_gram629_right 0 0 3 7 (86575239000243) true = box27686_13_gram647_right := by decide +kernel

private theorem box27686_13_gram648_run : box27686_13_gram647_left.bind (run row27686Orientation.signs 0 0x0) = box27686_13_gram647_left :=
  run_from_zero row27686Orientation.signs 0 box27686_13_gram647_left

private def box27686_13_gram648_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram647_left 0 0 1 7 (-90268420643306) false).map Grid.toRows)
private def box27686_13_gram648_left : Option (Grid 12) := box27686_13_gram648_leftRows.map Grid.ofRows
private theorem box27686_13_gram648_left_eq : splitChild? row27686Orientation.signs box27686_13_gram647_left 0 0 1 7 (-90268420643306) false = box27686_13_gram648_left := by decide +kernel

private def box27686_13_gram648_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram647_left 0 0 1 7 (-90268420643306) true).map Grid.toRows)
private def box27686_13_gram648_right : Option (Grid 12) := box27686_13_gram648_rightRows.map Grid.ofRows
private theorem box27686_13_gram648_right_eq : splitChild? row27686Orientation.signs box27686_13_gram647_left 0 0 1 7 (-90268420643306) true = box27686_13_gram648_right := by decide +kernel

private def box27686_13_gram649_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram648_left.bind (run row27686Orientation.signs 9 0x321021303210213043713271973187317031))).map Grid.toRows)
private def box27686_13_gram649_run0 : Option (Grid 12) := box27686_13_gram649_run0Rows.map Grid.ofRows
private theorem box27686_13_gram649_run0_eq : (box27686_13_gram648_left.bind (run row27686Orientation.signs 9 0x321021303210213043713271973187317031)) = box27686_13_gram649_run0 := by decide +kernel

private theorem box27686_13_gram649_run : box27686_13_gram648_left.bind (run row27686Orientation.signs 9 0x321021303210213043713271973187317031) = box27686_13_gram649_run0 :=
  box27686_13_gram649_run0_eq

private def box27686_13_gram649_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram649_run0 0 0 1 10 (90268420643304) false).map Grid.toRows)
private def box27686_13_gram649_left : Option (Grid 12) := box27686_13_gram649_leftRows.map Grid.ofRows
private theorem box27686_13_gram649_left_eq : splitChild? row27686Orientation.signs box27686_13_gram649_run0 0 0 1 10 (90268420643304) false = box27686_13_gram649_left := by decide +kernel

private def box27686_13_gram649_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram649_run0 0 0 1 10 (90268420643304) true).map Grid.toRows)
private def box27686_13_gram649_right : Option (Grid 12) := box27686_13_gram649_rightRows.map Grid.ofRows
private theorem box27686_13_gram649_right_eq : splitChild? row27686Orientation.signs box27686_13_gram649_run0 0 0 1 10 (90268420643304) true = box27686_13_gram649_right := by decide +kernel

private def box27686_13_gram650_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram649_left.bind (run row27686Orientation.signs 8 0xa3414351a051a941507375a154a1a471))).map Grid.toRows)
private def box27686_13_gram650_run0 : Option (Grid 12) := box27686_13_gram650_run0Rows.map Grid.ofRows
private theorem box27686_13_gram650_run0_eq : (box27686_13_gram649_left.bind (run row27686Orientation.signs 8 0xa3414351a051a941507375a154a1a471)) = box27686_13_gram650_run0 := by decide +kernel

private theorem box27686_13_gram650_run : box27686_13_gram649_left.bind (run row27686Orientation.signs 8 0xa3414351a051a941507375a154a1a471) = box27686_13_gram650_run0 :=
  box27686_13_gram650_run0_eq

private def box27686_13_gram650_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram650_run0 0 0 3 7 (74595369451563) false).map Grid.toRows)
private def box27686_13_gram650_left : Option (Grid 12) := box27686_13_gram650_leftRows.map Grid.ofRows
private theorem box27686_13_gram650_left_eq : splitChild? row27686Orientation.signs box27686_13_gram650_run0 0 0 3 7 (74595369451563) false = box27686_13_gram650_left := by decide +kernel

private def box27686_13_gram650_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram650_run0 0 0 3 7 (74595369451563) true).map Grid.toRows)
private def box27686_13_gram650_right : Option (Grid 12) := box27686_13_gram650_rightRows.map Grid.ofRows
private theorem box27686_13_gram650_right_eq : splitChild? row27686Orientation.signs box27686_13_gram650_run0 0 0 3 7 (74595369451563) true = box27686_13_gram650_right := by decide +kernel

private def box27686_13_gram651_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram650_left.bind (run row27686Orientation.signs 17 0x8197918791749783817387a19840974084a787a38493a34140319830807343717031))).map Grid.toRows)
private def box27686_13_gram651_run0 : Option (Grid 12) := box27686_13_gram651_run0Rows.map Grid.ofRows
private theorem box27686_13_gram651_run0_eq : (box27686_13_gram650_left.bind (run row27686Orientation.signs 17 0x8197918791749783817387a19840974084a787a38493a34140319830807343717031)) = box27686_13_gram651_run0 := by decide +kernel

private theorem box27686_13_gram651_run : box27686_13_gram650_left.bind (run row27686Orientation.signs 17 0x8197918791749783817387a19840974084a787a38493a34140319830807343717031) = box27686_13_gram651_run0 :=
  box27686_13_gram651_run0_eq

def box27686_13_gram651 : Tree 12 := .close 17 0x8197918791749783817387a19840974084a787a38493a34140319830807343717031
private theorem box27686_13_gram651_checked : box27686_13_gram651.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram650_left = true :=
  Tree.checkToFrom_close_eq box27686_13_gram651_run (by decide +kernel)

private def box27686_13_gram652_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram650_right.bind (run row27686Orientation.signs 14 0x90a8a983807387a1a32187a0a94098302130a273a073807332717031))).map Grid.toRows)
private def box27686_13_gram652_run0 : Option (Grid 12) := box27686_13_gram652_run0Rows.map Grid.ofRows
private theorem box27686_13_gram652_run0_eq : (box27686_13_gram650_right.bind (run row27686Orientation.signs 14 0x90a8a983807387a1a32187a0a94098302130a273a073807332717031)) = box27686_13_gram652_run0 := by decide +kernel

private theorem box27686_13_gram652_run : box27686_13_gram650_right.bind (run row27686Orientation.signs 14 0x90a8a983807387a1a32187a0a94098302130a273a073807332717031) = box27686_13_gram652_run0 :=
  box27686_13_gram652_run0_eq

def box27686_13_gram652 : Tree 12 := .close 14 0x90a8a983807387a1a32187a0a94098302130a273a073807332717031
private theorem box27686_13_gram652_checked : box27686_13_gram652.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram650_right = true :=
  Tree.checkToFrom_close_eq box27686_13_gram652_run (by decide +kernel)

def box27686_13_gram650 : Tree 12 := .split 8 0xa3414351a051a941507375a154a1a471 3 7 (74595369451563) box27686_13_gram651 box27686_13_gram652
private theorem box27686_13_gram650_checked : box27686_13_gram650.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram649_left = true :=
  Tree.checkToFrom_split_eq box27686_13_gram650_run box27686_13_gram650_left_eq box27686_13_gram650_right_eq box27686_13_gram651_checked box27686_13_gram652_checked

private def box27686_13_gram653_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram649_right.bind (run row27686Orientation.signs 9 0xa34140314351a051a941507375a154a1a471))).map Grid.toRows)
private def box27686_13_gram653_run0 : Option (Grid 12) := box27686_13_gram653_run0Rows.map Grid.ofRows
private theorem box27686_13_gram653_run0_eq : (box27686_13_gram649_right.bind (run row27686Orientation.signs 9 0xa34140314351a051a941507375a154a1a471)) = box27686_13_gram653_run0 := by decide +kernel

private theorem box27686_13_gram653_run : box27686_13_gram649_right.bind (run row27686Orientation.signs 9 0xa34140314351a051a941507375a154a1a471) = box27686_13_gram653_run0 :=
  box27686_13_gram653_run0_eq

private def box27686_13_gram653_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram653_run0 0 0 3 7 (74595369451563) false).map Grid.toRows)
private def box27686_13_gram653_left : Option (Grid 12) := box27686_13_gram653_leftRows.map Grid.ofRows
private theorem box27686_13_gram653_left_eq : splitChild? row27686Orientation.signs box27686_13_gram653_run0 0 0 3 7 (74595369451563) false = box27686_13_gram653_left := by decide +kernel

private def box27686_13_gram653_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram653_run0 0 0 3 7 (74595369451563) true).map Grid.toRows)
private def box27686_13_gram653_right : Option (Grid 12) := box27686_13_gram653_rightRows.map Grid.ofRows
private theorem box27686_13_gram653_right_eq : splitChild? row27686Orientation.signs box27686_13_gram653_run0 0 0 3 7 (74595369451563) true = box27686_13_gram653_right := by decide +kernel

private def box27686_13_gram654_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram653_left.bind (run row27686Orientation.signs 27 0x9174978387a187a0a0848493807398a087a084a0984084a78493a983807387a0a9409830a0738073a34187a09173a073807343717031))).map Grid.toRows)
private def box27686_13_gram654_run0 : Option (Grid 12) := box27686_13_gram654_run0Rows.map Grid.ofRows
private theorem box27686_13_gram654_run0_eq : (box27686_13_gram653_left.bind (run row27686Orientation.signs 27 0x9174978387a187a0a0848493807398a087a084a0984084a78493a983807387a0a9409830a0738073a34187a09173a073807343717031)) = box27686_13_gram654_run0 := by decide +kernel

private theorem box27686_13_gram654_run : box27686_13_gram653_left.bind (run row27686Orientation.signs 27 0x9174978387a187a0a0848493807398a087a084a0984084a78493a983807387a0a9409830a0738073a34187a09173a073807343717031) = box27686_13_gram654_run0 :=
  box27686_13_gram654_run0_eq

def box27686_13_gram654 : Tree 12 := .close 27 0x9174978387a187a0a0848493807398a087a084a0984084a78493a983807387a0a9409830a0738073a34187a09173a073807343717031
private theorem box27686_13_gram654_checked : box27686_13_gram654.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram653_left = true :=
  Tree.checkToFrom_close_eq box27686_13_gram654_run (by decide +kernel)

private def box27686_13_gram655_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram653_right.bind (run row27686Orientation.signs 15 0x90a8a9838073984187a084a0a940984084a784939173a073807343717031))).map Grid.toRows)
private def box27686_13_gram655_run0 : Option (Grid 12) := box27686_13_gram655_run0Rows.map Grid.ofRows
private theorem box27686_13_gram655_run0_eq : (box27686_13_gram653_right.bind (run row27686Orientation.signs 15 0x90a8a9838073984187a084a0a940984084a784939173a073807343717031)) = box27686_13_gram655_run0 := by decide +kernel

private theorem box27686_13_gram655_run : box27686_13_gram653_right.bind (run row27686Orientation.signs 15 0x90a8a9838073984187a084a0a940984084a784939173a073807343717031) = box27686_13_gram655_run0 :=
  box27686_13_gram655_run0_eq

def box27686_13_gram655 : Tree 12 := .close 15 0x90a8a9838073984187a084a0a940984084a784939173a073807343717031
private theorem box27686_13_gram655_checked : box27686_13_gram655.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram653_right = true :=
  Tree.checkToFrom_close_eq box27686_13_gram655_run (by decide +kernel)

def box27686_13_gram653 : Tree 12 := .split 9 0xa34140314351a051a941507375a154a1a471 3 7 (74595369451563) box27686_13_gram654 box27686_13_gram655
private theorem box27686_13_gram653_checked : box27686_13_gram653.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram649_right = true :=
  Tree.checkToFrom_split_eq box27686_13_gram653_run box27686_13_gram653_left_eq box27686_13_gram653_right_eq box27686_13_gram654_checked box27686_13_gram655_checked

def box27686_13_gram649 : Tree 12 := .split 9 0x321021303210213043713271973187317031 1 10 (90268420643304) box27686_13_gram650 box27686_13_gram653
private theorem box27686_13_gram649_checked : box27686_13_gram649.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram648_left = true :=
  Tree.checkToFrom_split_eq box27686_13_gram649_run box27686_13_gram649_left_eq box27686_13_gram649_right_eq box27686_13_gram650_checked box27686_13_gram653_checked

private def box27686_13_gram656_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram648_right.bind (run row27686Orientation.signs 1 0x7031))).map Grid.toRows)
private def box27686_13_gram656_run0 : Option (Grid 12) := box27686_13_gram656_run0Rows.map Grid.ofRows
private theorem box27686_13_gram656_run0_eq : (box27686_13_gram648_right.bind (run row27686Orientation.signs 1 0x7031)) = box27686_13_gram656_run0 := by decide +kernel

private theorem box27686_13_gram656_run : box27686_13_gram648_right.bind (run row27686Orientation.signs 1 0x7031) = box27686_13_gram656_run0 :=
  box27686_13_gram656_run0_eq

private def box27686_13_gram656_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram656_run0 0 0 1 10 (90268420643304) false).map Grid.toRows)
private def box27686_13_gram656_left : Option (Grid 12) := box27686_13_gram656_leftRows.map Grid.ofRows
private theorem box27686_13_gram656_left_eq : splitChild? row27686Orientation.signs box27686_13_gram656_run0 0 0 1 10 (90268420643304) false = box27686_13_gram656_left := by decide +kernel

private def box27686_13_gram656_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram656_run0 0 0 1 10 (90268420643304) true).map Grid.toRows)
private def box27686_13_gram656_right : Option (Grid 12) := box27686_13_gram656_rightRows.map Grid.ofRows
private theorem box27686_13_gram656_right_eq : splitChild? row27686Orientation.signs box27686_13_gram656_run0 0 0 1 10 (90268420643304) true = box27686_13_gram656_right := by decide +kernel

private def box27686_13_gram657_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram656_left.bind (run row27686Orientation.signs 3 0x435154a1a471))).map Grid.toRows)
private def box27686_13_gram657_run0 : Option (Grid 12) := box27686_13_gram657_run0Rows.map Grid.ofRows
private theorem box27686_13_gram657_run0_eq : (box27686_13_gram656_left.bind (run row27686Orientation.signs 3 0x435154a1a471)) = box27686_13_gram657_run0 := by decide +kernel

private theorem box27686_13_gram657_run : box27686_13_gram656_left.bind (run row27686Orientation.signs 3 0x435154a1a471) = box27686_13_gram657_run0 :=
  box27686_13_gram657_run0_eq

private def box27686_13_gram657_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram657_run0 0 0 3 7 (74595369451563) false).map Grid.toRows)
private def box27686_13_gram657_left : Option (Grid 12) := box27686_13_gram657_leftRows.map Grid.ofRows
private theorem box27686_13_gram657_left_eq : splitChild? row27686Orientation.signs box27686_13_gram657_run0 0 0 3 7 (74595369451563) false = box27686_13_gram657_left := by decide +kernel

private def box27686_13_gram657_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram657_run0 0 0 3 7 (74595369451563) true).map Grid.toRows)
private def box27686_13_gram657_right : Option (Grid 12) := box27686_13_gram657_rightRows.map Grid.ofRows
private theorem box27686_13_gram657_right_eq : splitChild? row27686Orientation.signs box27686_13_gram657_run0 0 0 3 7 (74595369451563) true = box27686_13_gram657_right := by decide +kernel

private def box27686_13_gram658_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram657_left.bind (run row27686Orientation.signs 14 0x874184a0849098308173a073807387a1403187a38493a37143717031))).map Grid.toRows)
private def box27686_13_gram658_run0 : Option (Grid 12) := box27686_13_gram658_run0Rows.map Grid.ofRows
private theorem box27686_13_gram658_run0_eq : (box27686_13_gram657_left.bind (run row27686Orientation.signs 14 0x874184a0849098308173a073807387a1403187a38493a37143717031)) = box27686_13_gram658_run0 := by decide +kernel

private theorem box27686_13_gram658_run : box27686_13_gram657_left.bind (run row27686Orientation.signs 14 0x874184a0849098308173a073807387a1403187a38493a37143717031) = box27686_13_gram658_run0 :=
  box27686_13_gram658_run0_eq

def box27686_13_gram658 : Tree 12 := .close 14 0x874184a0849098308173a073807387a1403187a38493a37143717031
private theorem box27686_13_gram658_checked : box27686_13_gram658.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram657_left = true :=
  Tree.checkToFrom_close_eq box27686_13_gram658_run (by decide +kernel)

private def box27686_13_gram659_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram657_right.bind (run row27686Orientation.signs 13 0x874184908470983084738173807387a1403187a3a37143717031))).map Grid.toRows)
private def box27686_13_gram659_run0 : Option (Grid 12) := box27686_13_gram659_run0Rows.map Grid.ofRows
private theorem box27686_13_gram659_run0_eq : (box27686_13_gram657_right.bind (run row27686Orientation.signs 13 0x874184908470983084738173807387a1403187a3a37143717031)) = box27686_13_gram659_run0 := by decide +kernel

private theorem box27686_13_gram659_run : box27686_13_gram657_right.bind (run row27686Orientation.signs 13 0x874184908470983084738173807387a1403187a3a37143717031) = box27686_13_gram659_run0 :=
  box27686_13_gram659_run0_eq

def box27686_13_gram659 : Tree 12 := .close 13 0x874184908470983084738173807387a1403187a3a37143717031
private theorem box27686_13_gram659_checked : box27686_13_gram659.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram657_right = true :=
  Tree.checkToFrom_close_eq box27686_13_gram659_run (by decide +kernel)

def box27686_13_gram657 : Tree 12 := .split 3 0x435154a1a471 3 7 (74595369451563) box27686_13_gram658 box27686_13_gram659
private theorem box27686_13_gram657_checked : box27686_13_gram657.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram656_left = true :=
  Tree.checkToFrom_split_eq box27686_13_gram657_run box27686_13_gram657_left_eq box27686_13_gram657_right_eq box27686_13_gram658_checked box27686_13_gram659_checked

private def box27686_13_gram660_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram656_right.bind (run row27686Orientation.signs 6 0x4351a051507375a154a1a471))).map Grid.toRows)
private def box27686_13_gram660_run0 : Option (Grid 12) := box27686_13_gram660_run0Rows.map Grid.ofRows
private theorem box27686_13_gram660_run0_eq : (box27686_13_gram656_right.bind (run row27686Orientation.signs 6 0x4351a051507375a154a1a471)) = box27686_13_gram660_run0 := by decide +kernel

private theorem box27686_13_gram660_run : box27686_13_gram656_right.bind (run row27686Orientation.signs 6 0x4351a051507375a154a1a471) = box27686_13_gram660_run0 :=
  box27686_13_gram660_run0_eq

private def box27686_13_gram660_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram660_run0 0 0 3 7 (74595369451563) false).map Grid.toRows)
private def box27686_13_gram660_left : Option (Grid 12) := box27686_13_gram660_leftRows.map Grid.ofRows
private theorem box27686_13_gram660_left_eq : splitChild? row27686Orientation.signs box27686_13_gram660_run0 0 0 3 7 (74595369451563) false = box27686_13_gram660_left := by decide +kernel

private def box27686_13_gram660_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram660_run0 0 0 3 7 (74595369451563) true).map Grid.toRows)
private def box27686_13_gram660_right : Option (Grid 12) := box27686_13_gram660_rightRows.map Grid.ofRows
private theorem box27686_13_gram660_right_eq : splitChild? row27686Orientation.signs box27686_13_gram660_run0 0 0 3 7 (74595369451563) true = box27686_13_gram660_right := by decide +kernel

private def box27686_13_gram661_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram660_left.bind (run row27686Orientation.signs 25 0xa981a971a941973181909180981071849174817497838471874184a08490983084308493807387a187a3a341403143717031))).map Grid.toRows)
private def box27686_13_gram661_run0 : Option (Grid 12) := box27686_13_gram661_run0Rows.map Grid.ofRows
private theorem box27686_13_gram661_run0_eq : (box27686_13_gram660_left.bind (run row27686Orientation.signs 25 0xa981a971a941973181909180981071849174817497838471874184a08490983084308493807387a187a3a341403143717031)) = box27686_13_gram661_run0 := by decide +kernel

private theorem box27686_13_gram661_run : box27686_13_gram660_left.bind (run row27686Orientation.signs 25 0xa981a971a941973181909180981071849174817497838471874184a08490983084308493807387a187a3a341403143717031) = box27686_13_gram661_run0 :=
  box27686_13_gram661_run0_eq

def box27686_13_gram661 : Tree 12 := .close 25 0xa981a971a941973181909180981071849174817497838471874184a08490983084308493807387a187a3a341403143717031
private theorem box27686_13_gram661_checked : box27686_13_gram661.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram660_left = true :=
  Tree.checkToFrom_close_eq box27686_13_gram661_run (by decide +kernel)

private def box27686_13_gram662_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram660_right.bind (run row27686Orientation.signs 3 0x403143719731))).map Grid.toRows)
private def box27686_13_gram662_run0 : Option (Grid 12) := box27686_13_gram662_run0Rows.map Grid.ofRows
private theorem box27686_13_gram662_run0_eq : (box27686_13_gram660_right.bind (run row27686Orientation.signs 3 0x403143719731)) = box27686_13_gram662_run0 := by decide +kernel

private theorem box27686_13_gram662_run : box27686_13_gram660_right.bind (run row27686Orientation.signs 3 0x403143719731) = box27686_13_gram662_run0 :=
  box27686_13_gram662_run0_eq

private def box27686_13_gram662_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram662_run0 0 0 1 7 (-78657869258932) false).map Grid.toRows)
private def box27686_13_gram662_left : Option (Grid 12) := box27686_13_gram662_leftRows.map Grid.ofRows
private theorem box27686_13_gram662_left_eq : splitChild? row27686Orientation.signs box27686_13_gram662_run0 0 0 1 7 (-78657869258932) false = box27686_13_gram662_left := by decide +kernel

private def box27686_13_gram662_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram662_run0 0 0 1 7 (-78657869258932) true).map Grid.toRows)
private def box27686_13_gram662_right : Option (Grid 12) := box27686_13_gram662_rightRows.map Grid.ofRows
private theorem box27686_13_gram662_right_eq : splitChild? row27686Orientation.signs box27686_13_gram662_run0 0 0 1 7 (-78657869258932) true = box27686_13_gram662_right := by decide +kernel

private def box27686_13_gram663_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram662_left.bind (run row27686Orientation.signs 13 0x8174849387a1984084a787a384938073a471a371437187317031))).map Grid.toRows)
private def box27686_13_gram663_run0 : Option (Grid 12) := box27686_13_gram663_run0Rows.map Grid.ofRows
private theorem box27686_13_gram663_run0_eq : (box27686_13_gram662_left.bind (run row27686Orientation.signs 13 0x8174849387a1984084a787a384938073a471a371437187317031)) = box27686_13_gram663_run0 := by decide +kernel

private theorem box27686_13_gram663_run : box27686_13_gram662_left.bind (run row27686Orientation.signs 13 0x8174849387a1984084a787a384938073a471a371437187317031) = box27686_13_gram663_run0 :=
  box27686_13_gram663_run0_eq

def box27686_13_gram663 : Tree 12 := .close 13 0x8174849387a1984084a787a384938073a471a371437187317031
private theorem box27686_13_gram663_checked : box27686_13_gram663.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram662_left = true :=
  Tree.checkToFrom_close_eq box27686_13_gram663_run (by decide +kernel)

private def box27686_13_gram664_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram662_right.bind (run row27686Orientation.signs 24 0x10a550a4a184a08481748493807387a184a198718471403184a0974084a787a380a3a0739143a4715471a37143717031))).map Grid.toRows)
private def box27686_13_gram664_run0 : Option (Grid 12) := box27686_13_gram664_run0Rows.map Grid.ofRows
private theorem box27686_13_gram664_run0_eq : (box27686_13_gram662_right.bind (run row27686Orientation.signs 24 0x10a550a4a184a08481748493807387a184a198718471403184a0974084a787a380a3a0739143a4715471a37143717031)) = box27686_13_gram664_run0 := by decide +kernel

private theorem box27686_13_gram664_run : box27686_13_gram662_right.bind (run row27686Orientation.signs 24 0x10a550a4a184a08481748493807387a184a198718471403184a0974084a787a380a3a0739143a4715471a37143717031) = box27686_13_gram664_run0 :=
  box27686_13_gram664_run0_eq

def box27686_13_gram664 : Tree 12 := .close 24 0x10a550a4a184a08481748493807387a184a198718471403184a0974084a787a380a3a0739143a4715471a37143717031
private theorem box27686_13_gram664_checked : box27686_13_gram664.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram662_right = true :=
  Tree.checkToFrom_close_eq box27686_13_gram664_run (by decide +kernel)

def box27686_13_gram662 : Tree 12 := .split 3 0x403143719731 1 7 (-78657869258932) box27686_13_gram663 box27686_13_gram664
private theorem box27686_13_gram662_checked : box27686_13_gram662.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram660_right = true :=
  Tree.checkToFrom_split_eq box27686_13_gram662_run box27686_13_gram662_left_eq box27686_13_gram662_right_eq box27686_13_gram663_checked box27686_13_gram664_checked

def box27686_13_gram660 : Tree 12 := .split 6 0x4351a051507375a154a1a471 3 7 (74595369451563) box27686_13_gram661 box27686_13_gram662
private theorem box27686_13_gram660_checked : box27686_13_gram660.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram656_right = true :=
  Tree.checkToFrom_split_eq box27686_13_gram660_run box27686_13_gram660_left_eq box27686_13_gram660_right_eq box27686_13_gram661_checked box27686_13_gram662_checked

def box27686_13_gram656 : Tree 12 := .split 1 0x7031 1 10 (90268420643304) box27686_13_gram657 box27686_13_gram660
private theorem box27686_13_gram656_checked : box27686_13_gram656.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram648_right = true :=
  Tree.checkToFrom_split_eq box27686_13_gram656_run box27686_13_gram656_left_eq box27686_13_gram656_right_eq box27686_13_gram657_checked box27686_13_gram660_checked

def box27686_13_gram648 : Tree 12 := .split 0 0x0 1 7 (-90268420643306) box27686_13_gram649 box27686_13_gram656
private theorem box27686_13_gram648_checked : box27686_13_gram648.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram647_left = true :=
  Tree.checkToFrom_split_eq box27686_13_gram648_run box27686_13_gram648_left_eq box27686_13_gram648_right_eq box27686_13_gram649_checked box27686_13_gram656_checked

private def box27686_13_gram665_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram647_right.bind (run row27686Orientation.signs 9 0xa27321303210213032102130321021733271))).map Grid.toRows)
private def box27686_13_gram665_run0 : Option (Grid 12) := box27686_13_gram665_run0Rows.map Grid.ofRows
private theorem box27686_13_gram665_run0_eq : (box27686_13_gram647_right.bind (run row27686Orientation.signs 9 0xa27321303210213032102130321021733271)) = box27686_13_gram665_run0 := by decide +kernel

private theorem box27686_13_gram665_run : box27686_13_gram647_right.bind (run row27686Orientation.signs 9 0xa27321303210213032102130321021733271) = box27686_13_gram665_run0 :=
  box27686_13_gram665_run0_eq

private def box27686_13_gram665_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram665_run0 0 0 1 7 (-90268420643306) false).map Grid.toRows)
private def box27686_13_gram665_left : Option (Grid 12) := box27686_13_gram665_leftRows.map Grid.ofRows
private theorem box27686_13_gram665_left_eq : splitChild? row27686Orientation.signs box27686_13_gram665_run0 0 0 1 7 (-90268420643306) false = box27686_13_gram665_left := by decide +kernel

private def box27686_13_gram665_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram665_run0 0 0 1 7 (-90268420643306) true).map Grid.toRows)
private def box27686_13_gram665_right : Option (Grid 12) := box27686_13_gram665_rightRows.map Grid.ofRows
private theorem box27686_13_gram665_right_eq : splitChild? row27686Orientation.signs box27686_13_gram665_run0 0 0 1 7 (-90268420643306) true = box27686_13_gram665_right := by decide +kernel

private def box27686_13_gram666_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram665_left.bind (run row27686Orientation.signs 32 0xa980a940984040a990a890a4a084a983807387a2a482a38282a142814081a471a321732198a084a08490a94098302130321084a7a9838273a073807381a27132a2717031a321732187a0213032108273a07380737032a271a051a94184318230213032102173507375a1a471a3714371327187317031))).map Grid.toRows)
private def box27686_13_gram666_run0 : Option (Grid 12) := box27686_13_gram666_run0Rows.map Grid.ofRows
private theorem box27686_13_gram666_run0_eq : (box27686_13_gram665_left.bind (run row27686Orientation.signs 32 0xa980a940984040a990a890a4a084a983807387a2a482a38282a142814081a471a321732198a084a08490a94098302130321084a7a9838273a073807381a27132a2717031a321732187a0213032108273a07380737032a271a051a94184318230213032102173507375a1a471a3714371327187317031)) = box27686_13_gram666_run0 := by decide +kernel

private def box27686_13_gram666_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram666_run0.bind (run row27686Orientation.signs 27 0xa980a940984040a990a890a4a084a983807387a2a482a38282a142814081a471a321732198a084a08490a94098302130321084a7a983))).map Grid.toRows)
private def box27686_13_gram666_run32 : Option (Grid 12) := box27686_13_gram666_run32Rows.map Grid.ofRows
private theorem box27686_13_gram666_run32_eq : (box27686_13_gram666_run0.bind (run row27686Orientation.signs 27 0xa980a940984040a990a890a4a084a983807387a2a482a38282a142814081a471a321732198a084a08490a94098302130321084a7a983)) = box27686_13_gram666_run32 := by decide +kernel

private theorem box27686_13_gram666_run : box27686_13_gram665_left.bind (run row27686Orientation.signs 59 0xa980a940984040a990a890a4a084a983807387a2a482a38282a142814081a471a321732198a084a08490a94098302130321084a7a9838273a073807381a27132a2717031a321732187a0213032108273a07380737032a271a051a94184318230213032102173507375a1a471a3714371327187317031) = box27686_13_gram666_run32 :=
  run_from_eq row27686Orientation.signs 32 27 0xa980a940984040a990a890a4a084a983807387a2a482a38282a142814081a471a321732198a084a08490a94098302130321084a7a9838273a073807381a27132a2717031a321732187a0213032108273a07380737032a271a051a94184318230213032102173507375a1a471a3714371327187317031 box27686_13_gram666_run0_eq (box27686_13_gram666_run32_eq)

def box27686_13_gram666 : Tree 12 := .close 59 0xa980a940984040a990a890a4a084a983807387a2a482a38282a142814081a471a321732198a084a08490a94098302130321084a7a9838273a073807381a27132a2717031a321732187a0213032108273a07380737032a271a051a94184318230213032102173507375a1a471a3714371327187317031
private theorem box27686_13_gram666_checked : box27686_13_gram666.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram665_left = true :=
  Tree.checkToFrom_close_eq box27686_13_gram666_run (by decide +kernel)

private def box27686_13_gram667_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram665_right.bind (run row27686Orientation.signs 4 0x8073847187317031))).map Grid.toRows)
private def box27686_13_gram667_run0 : Option (Grid 12) := box27686_13_gram667_run0Rows.map Grid.ofRows
private theorem box27686_13_gram667_run0_eq : (box27686_13_gram665_right.bind (run row27686Orientation.signs 4 0x8073847187317031)) = box27686_13_gram667_run0 := by decide +kernel

private theorem box27686_13_gram667_run : box27686_13_gram665_right.bind (run row27686Orientation.signs 4 0x8073847187317031) = box27686_13_gram667_run0 :=
  box27686_13_gram667_run0_eq

private def box27686_13_gram667_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram667_run0 0 0 1 10 (90268420643304) false).map Grid.toRows)
private def box27686_13_gram667_left : Option (Grid 12) := box27686_13_gram667_leftRows.map Grid.ofRows
private theorem box27686_13_gram667_left_eq : splitChild? row27686Orientation.signs box27686_13_gram667_run0 0 0 1 10 (90268420643304) false = box27686_13_gram667_left := by decide +kernel

private def box27686_13_gram667_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram667_run0 0 0 1 10 (90268420643304) true).map Grid.toRows)
private def box27686_13_gram667_right : Option (Grid 12) := box27686_13_gram667_rightRows.map Grid.ofRows
private theorem box27686_13_gram667_right_eq : splitChild? row27686Orientation.signs box27686_13_gram667_run0 0 0 1 10 (90268420643304) true = box27686_13_gram667_right := by decide +kernel

private def box27686_13_gram668_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram667_left.bind (run row27686Orientation.signs 11 0x4351a051a941a321984084a7507375a154a1a471a271))).map Grid.toRows)
private def box27686_13_gram668_run0 : Option (Grid 12) := box27686_13_gram668_run0Rows.map Grid.ofRows
private theorem box27686_13_gram668_run0_eq : (box27686_13_gram667_left.bind (run row27686Orientation.signs 11 0x4351a051a941a321984084a7507375a154a1a471a271)) = box27686_13_gram668_run0 := by decide +kernel

private theorem box27686_13_gram668_run : box27686_13_gram667_left.bind (run row27686Orientation.signs 11 0x4351a051a941a321984084a7507375a154a1a471a271) = box27686_13_gram668_run0 :=
  box27686_13_gram668_run0_eq

private def box27686_13_gram668_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram668_run0 0 0 3 7 (98555108548923) false).map Grid.toRows)
private def box27686_13_gram668_left : Option (Grid 12) := box27686_13_gram668_leftRows.map Grid.ofRows
private theorem box27686_13_gram668_left_eq : splitChild? row27686Orientation.signs box27686_13_gram668_run0 0 0 3 7 (98555108548923) false = box27686_13_gram668_left := by decide +kernel

private def box27686_13_gram668_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram668_run0 0 0 3 7 (98555108548923) true).map Grid.toRows)
private def box27686_13_gram668_right : Option (Grid 12) := box27686_13_gram668_rightRows.map Grid.ofRows
private theorem box27686_13_gram668_right_eq : splitChild? row27686Orientation.signs box27686_13_gram668_run0 0 0 3 7 (98555108548923) true = box27686_13_gram668_right := by decide +kernel

private def box27686_13_gram669_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram668_left.bind (run row27686Orientation.signs 20 0x81748493817387a198a084a0a940984084a7a983807387a282a1984084938273a073a37143717031))).map Grid.toRows)
private def box27686_13_gram669_run0 : Option (Grid 12) := box27686_13_gram669_run0Rows.map Grid.ofRows
private theorem box27686_13_gram669_run0_eq : (box27686_13_gram668_left.bind (run row27686Orientation.signs 20 0x81748493817387a198a084a0a940984084a7a983807387a282a1984084938273a073a37143717031)) = box27686_13_gram669_run0 := by decide +kernel

private theorem box27686_13_gram669_run : box27686_13_gram668_left.bind (run row27686Orientation.signs 20 0x81748493817387a198a084a0a940984084a7a983807387a282a1984084938273a073a37143717031) = box27686_13_gram669_run0 :=
  box27686_13_gram669_run0_eq

def box27686_13_gram669 : Tree 12 := .close 20 0x81748493817387a198a084a0a940984084a7a983807387a282a1984084938273a073a37143717031
private theorem box27686_13_gram669_checked : box27686_13_gram669.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram668_left = true :=
  Tree.checkToFrom_close_eq box27686_13_gram669_run (by decide +kernel)

private def box27686_13_gram670_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram668_right.bind (run row27686Orientation.signs 13 0x8174817387a187a084a0849098408493a0738073a37143717031))).map Grid.toRows)
private def box27686_13_gram670_run0 : Option (Grid 12) := box27686_13_gram670_run0Rows.map Grid.ofRows
private theorem box27686_13_gram670_run0_eq : (box27686_13_gram668_right.bind (run row27686Orientation.signs 13 0x8174817387a187a084a0849098408493a0738073a37143717031)) = box27686_13_gram670_run0 := by decide +kernel

private theorem box27686_13_gram670_run : box27686_13_gram668_right.bind (run row27686Orientation.signs 13 0x8174817387a187a084a0849098408493a0738073a37143717031) = box27686_13_gram670_run0 :=
  box27686_13_gram670_run0_eq

def box27686_13_gram670 : Tree 12 := .close 13 0x8174817387a187a084a0849098408493a0738073a37143717031
private theorem box27686_13_gram670_checked : box27686_13_gram670.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram668_right = true :=
  Tree.checkToFrom_close_eq box27686_13_gram670_run (by decide +kernel)

def box27686_13_gram668 : Tree 12 := .split 11 0x4351a051a941a321984084a7507375a154a1a471a271 3 7 (98555108548923) box27686_13_gram669 box27686_13_gram670
private theorem box27686_13_gram668_checked : box27686_13_gram668.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram667_left = true :=
  Tree.checkToFrom_split_eq box27686_13_gram668_run box27686_13_gram668_left_eq box27686_13_gram668_right_eq box27686_13_gram669_checked box27686_13_gram670_checked

private def box27686_13_gram671_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram667_right.bind (run row27686Orientation.signs 8 0x4351a051984084a7507375a154a1a471))).map Grid.toRows)
private def box27686_13_gram671_run0 : Option (Grid 12) := box27686_13_gram671_run0Rows.map Grid.ofRows
private theorem box27686_13_gram671_run0_eq : (box27686_13_gram667_right.bind (run row27686Orientation.signs 8 0x4351a051984084a7507375a154a1a471)) = box27686_13_gram671_run0 := by decide +kernel

private theorem box27686_13_gram671_run : box27686_13_gram667_right.bind (run row27686Orientation.signs 8 0x4351a051984084a7507375a154a1a471) = box27686_13_gram671_run0 :=
  box27686_13_gram671_run0_eq

private def box27686_13_gram671_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram671_run0 0 0 3 7 (98555108548923) false).map Grid.toRows)
private def box27686_13_gram671_left : Option (Grid 12) := box27686_13_gram671_leftRows.map Grid.ofRows
private theorem box27686_13_gram671_left_eq : splitChild? row27686Orientation.signs box27686_13_gram671_run0 0 0 3 7 (98555108548923) false = box27686_13_gram671_left := by decide +kernel

private def box27686_13_gram671_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram671_run0 0 0 3 7 (98555108548923) true).map Grid.toRows)
private def box27686_13_gram671_right : Option (Grid 12) := box27686_13_gram671_rightRows.map Grid.ofRows
private theorem box27686_13_gram671_right_eq : splitChild? row27686Orientation.signs box27686_13_gram671_run0 0 0 3 7 (98555108548923) true = box27686_13_gram671_right := by decide +kernel

private def box27686_13_gram672_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram671_left.bind (run row27686Orientation.signs 9 0x984084a084934031a0738073a37143717031))).map Grid.toRows)
private def box27686_13_gram672_run0 : Option (Grid 12) := box27686_13_gram672_run0Rows.map Grid.ofRows
private theorem box27686_13_gram672_run0_eq : (box27686_13_gram671_left.bind (run row27686Orientation.signs 9 0x984084a084934031a0738073a37143717031)) = box27686_13_gram672_run0 := by decide +kernel

private theorem box27686_13_gram672_run : box27686_13_gram671_left.bind (run row27686Orientation.signs 9 0x984084a084934031a0738073a37143717031) = box27686_13_gram672_run0 :=
  box27686_13_gram672_run0_eq

private def box27686_13_gram672_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram672_run0 0 0 1 7 (-78657869258932) false).map Grid.toRows)
private def box27686_13_gram672_left : Option (Grid 12) := box27686_13_gram672_leftRows.map Grid.ofRows
private theorem box27686_13_gram672_left_eq : splitChild? row27686Orientation.signs box27686_13_gram672_run0 0 0 1 7 (-78657869258932) false = box27686_13_gram672_left := by decide +kernel

private def box27686_13_gram672_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram672_run0 0 0 1 7 (-78657869258932) true).map Grid.toRows)
private def box27686_13_gram672_right : Option (Grid 12) := box27686_13_gram672_rightRows.map Grid.ofRows
private theorem box27686_13_gram672_right_eq : splitChild? row27686Orientation.signs box27686_13_gram672_run0 0 0 1 7 (-78657869258932) true = box27686_13_gram672_right := by decide +kernel

private def box27686_13_gram673_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram672_left.bind (run row27686Orientation.signs 16 0xa84184a081a0a490a9408430813080a4a0848493a9838073a471a37143717031))).map Grid.toRows)
private def box27686_13_gram673_run0 : Option (Grid 12) := box27686_13_gram673_run0Rows.map Grid.ofRows
private theorem box27686_13_gram673_run0_eq : (box27686_13_gram672_left.bind (run row27686Orientation.signs 16 0xa84184a081a0a490a9408430813080a4a0848493a9838073a471a37143717031)) = box27686_13_gram673_run0 := by decide +kernel

private theorem box27686_13_gram673_run : box27686_13_gram672_left.bind (run row27686Orientation.signs 16 0xa84184a081a0a490a9408430813080a4a0848493a9838073a471a37143717031) = box27686_13_gram673_run0 :=
  box27686_13_gram673_run0_eq

def box27686_13_gram673 : Tree 12 := .close 16 0xa84184a081a0a490a9408430813080a4a0848493a9838073a471a37143717031
private theorem box27686_13_gram673_checked : box27686_13_gram673.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram672_left = true :=
  Tree.checkToFrom_close_eq box27686_13_gram673_run (by decide +kernel)

private def box27686_13_gram674_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram672_right.bind (run row27686Orientation.signs 13 0x708387a180a4a08487a384938193a0739143a471a37143717031))).map Grid.toRows)
private def box27686_13_gram674_run0 : Option (Grid 12) := box27686_13_gram674_run0Rows.map Grid.ofRows
private theorem box27686_13_gram674_run0_eq : (box27686_13_gram672_right.bind (run row27686Orientation.signs 13 0x708387a180a4a08487a384938193a0739143a471a37143717031)) = box27686_13_gram674_run0 := by decide +kernel

private theorem box27686_13_gram674_run : box27686_13_gram672_right.bind (run row27686Orientation.signs 13 0x708387a180a4a08487a384938193a0739143a471a37143717031) = box27686_13_gram674_run0 :=
  box27686_13_gram674_run0_eq

def box27686_13_gram674 : Tree 12 := .close 13 0x708387a180a4a08487a384938193a0739143a471a37143717031
private theorem box27686_13_gram674_checked : box27686_13_gram674.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram672_right = true :=
  Tree.checkToFrom_close_eq box27686_13_gram674_run (by decide +kernel)

def box27686_13_gram672 : Tree 12 := .split 9 0x984084a084934031a0738073a37143717031 1 7 (-78657869258932) box27686_13_gram673 box27686_13_gram674
private theorem box27686_13_gram672_checked : box27686_13_gram672.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram671_left = true :=
  Tree.checkToFrom_split_eq box27686_13_gram672_run box27686_13_gram672_left_eq box27686_13_gram672_right_eq box27686_13_gram673_checked box27686_13_gram674_checked

private def box27686_13_gram675_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram671_right.bind (run row27686Orientation.signs 17 0x917497839183817387a1984187a084a08490984084939173a0738073a37143717031))).map Grid.toRows)
private def box27686_13_gram675_run0 : Option (Grid 12) := box27686_13_gram675_run0Rows.map Grid.ofRows
private theorem box27686_13_gram675_run0_eq : (box27686_13_gram671_right.bind (run row27686Orientation.signs 17 0x917497839183817387a1984187a084a08490984084939173a0738073a37143717031)) = box27686_13_gram675_run0 := by decide +kernel

private theorem box27686_13_gram675_run : box27686_13_gram671_right.bind (run row27686Orientation.signs 17 0x917497839183817387a1984187a084a08490984084939173a0738073a37143717031) = box27686_13_gram675_run0 :=
  box27686_13_gram675_run0_eq

def box27686_13_gram675 : Tree 12 := .close 17 0x917497839183817387a1984187a084a08490984084939173a0738073a37143717031
private theorem box27686_13_gram675_checked : box27686_13_gram675.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram671_right = true :=
  Tree.checkToFrom_close_eq box27686_13_gram675_run (by decide +kernel)

def box27686_13_gram671 : Tree 12 := .split 8 0x4351a051984084a7507375a154a1a471 3 7 (98555108548923) box27686_13_gram672 box27686_13_gram675
private theorem box27686_13_gram671_checked : box27686_13_gram671.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram667_right = true :=
  Tree.checkToFrom_split_eq box27686_13_gram671_run box27686_13_gram671_left_eq box27686_13_gram671_right_eq box27686_13_gram672_checked box27686_13_gram675_checked

def box27686_13_gram667 : Tree 12 := .split 4 0x8073847187317031 1 10 (90268420643304) box27686_13_gram668 box27686_13_gram671
private theorem box27686_13_gram667_checked : box27686_13_gram667.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram665_right = true :=
  Tree.checkToFrom_split_eq box27686_13_gram667_run box27686_13_gram667_left_eq box27686_13_gram667_right_eq box27686_13_gram668_checked box27686_13_gram671_checked

def box27686_13_gram665 : Tree 12 := .split 9 0xa27321303210213032102130321021733271 1 7 (-90268420643306) box27686_13_gram666 box27686_13_gram667
private theorem box27686_13_gram665_checked : box27686_13_gram665.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram647_right = true :=
  Tree.checkToFrom_split_eq box27686_13_gram665_run box27686_13_gram665_left_eq box27686_13_gram665_right_eq box27686_13_gram666_checked box27686_13_gram667_checked

def box27686_13_gram647 : Tree 12 := .split 0 0x0 3 7 (86575239000243) box27686_13_gram648 box27686_13_gram665
private theorem box27686_13_gram647_checked : box27686_13_gram647.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram629_right = true :=
  Tree.checkToFrom_split_eq box27686_13_gram647_run box27686_13_gram647_left_eq box27686_13_gram647_right_eq box27686_13_gram648_checked box27686_13_gram665_checked

def box27686_13_gram629 : Tree 12 := .split 0 0x0 1 10 (67047317874557) box27686_13_gram630 box27686_13_gram647
theorem box27686_13_gram629_checked : box27686_13_gram629.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram628_left = true :=
  Tree.checkToFrom_split_eq box27686_13_gram629_run box27686_13_gram629_left_eq box27686_13_gram629_right_eq box27686_13_gram630_checked box27686_13_gram647_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
