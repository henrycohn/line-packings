module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27034Box00.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27034Box00.Bounds

/-! # Gram checks for row 27034 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27034_0_gram281_run : box27034_0_gram280_left.bind (run row27034Orientation.signs 0 0x0) = box27034_0_gram280_left :=
  run_from_zero row27034Orientation.signs 0 box27034_0_gram280_left

private def box27034_0_gram281_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_0_gram280_left 0 0 4 6 (-108883598559678) false).map Grid.toRows)
private def box27034_0_gram281_left : Option (Grid 12) := box27034_0_gram281_leftRows.map Grid.ofRows
private theorem box27034_0_gram281_left_eq : splitChild? row27034Orientation.signs box27034_0_gram280_left 0 0 4 6 (-108883598559678) false = box27034_0_gram281_left := by decide +kernel

private def box27034_0_gram281_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_0_gram280_left 0 0 4 6 (-108883598559678) true).map Grid.toRows)
private def box27034_0_gram281_right : Option (Grid 12) := box27034_0_gram281_rightRows.map Grid.ofRows
private theorem box27034_0_gram281_right_eq : splitChild? row27034Orientation.signs box27034_0_gram280_left 0 0 4 6 (-108883598559678) true = box27034_0_gram281_right := by decide +kernel

private def box27034_0_gram282_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_0_gram281_left.bind (run row27034Orientation.signs 1 0x6394))).map Grid.toRows)
private def box27034_0_gram282_run0 : Option (Grid 12) := box27034_0_gram282_run0Rows.map Grid.ofRows
private theorem box27034_0_gram282_run0_eq : (box27034_0_gram281_left.bind (run row27034Orientation.signs 1 0x6394)) = box27034_0_gram282_run0 := by decide +kernel

private theorem box27034_0_gram282_run : box27034_0_gram281_left.bind (run row27034Orientation.signs 1 0x6394) = box27034_0_gram282_run0 :=
  box27034_0_gram282_run0_eq

private def box27034_0_gram282_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_0_gram282_run0 0 0 0 11 (156273863400988) false).map Grid.toRows)
private def box27034_0_gram282_left : Option (Grid 12) := box27034_0_gram282_leftRows.map Grid.ofRows
private theorem box27034_0_gram282_left_eq : splitChild? row27034Orientation.signs box27034_0_gram282_run0 0 0 0 11 (156273863400988) false = box27034_0_gram282_left := by decide +kernel

private def box27034_0_gram282_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_0_gram282_run0 0 0 0 11 (156273863400988) true).map Grid.toRows)
private def box27034_0_gram282_right : Option (Grid 12) := box27034_0_gram282_rightRows.map Grid.ofRows
private theorem box27034_0_gram282_right_eq : splitChild? row27034Orientation.signs box27034_0_gram282_run0 0 0 0 11 (156273863400988) true = box27034_0_gram282_right := by decide +kernel

private theorem box27034_0_gram283_run : box27034_0_gram282_left.bind (run row27034Orientation.signs 0 0x0) = box27034_0_gram282_left :=
  run_from_zero row27034Orientation.signs 0 box27034_0_gram282_left

private def box27034_0_gram283_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_0_gram282_left 0 0 0 6 (61246738316794) false).map Grid.toRows)
private def box27034_0_gram283_left : Option (Grid 12) := box27034_0_gram283_leftRows.map Grid.ofRows
private theorem box27034_0_gram283_left_eq : splitChild? row27034Orientation.signs box27034_0_gram282_left 0 0 0 6 (61246738316794) false = box27034_0_gram283_left := by decide +kernel

private def box27034_0_gram283_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_0_gram282_left 0 0 0 6 (61246738316794) true).map Grid.toRows)
private def box27034_0_gram283_right : Option (Grid 12) := box27034_0_gram283_rightRows.map Grid.ofRows
private theorem box27034_0_gram283_right_eq : splitChild? row27034Orientation.signs box27034_0_gram282_left 0 0 0 6 (61246738316794) true = box27034_0_gram283_right := by decide +kernel

private def box27034_0_gram284_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_0_gram283_left.bind (run row27034Orientation.signs 1 0x50b6))).map Grid.toRows)
private def box27034_0_gram284_run0 : Option (Grid 12) := box27034_0_gram284_run0Rows.map Grid.ofRows
private theorem box27034_0_gram284_run0_eq : (box27034_0_gram283_left.bind (run row27034Orientation.signs 1 0x50b6)) = box27034_0_gram284_run0 := by decide +kernel

private theorem box27034_0_gram284_run : box27034_0_gram283_left.bind (run row27034Orientation.signs 1 0x50b6) = box27034_0_gram284_run0 :=
  box27034_0_gram284_run0_eq

private def box27034_0_gram284_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_0_gram284_run0 0 0 4 6 (-156520458802562) false).map Grid.toRows)
private def box27034_0_gram284_left : Option (Grid 12) := box27034_0_gram284_leftRows.map Grid.ofRows
private theorem box27034_0_gram284_left_eq : splitChild? row27034Orientation.signs box27034_0_gram284_run0 0 0 4 6 (-156520458802562) false = box27034_0_gram284_left := by decide +kernel

private def box27034_0_gram284_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_0_gram284_run0 0 0 4 6 (-156520458802562) true).map Grid.toRows)
private def box27034_0_gram284_right : Option (Grid 12) := box27034_0_gram284_rightRows.map Grid.ofRows
private theorem box27034_0_gram284_right_eq : splitChild? row27034Orientation.signs box27034_0_gram284_run0 0 0 4 6 (-156520458802562) true = box27034_0_gram284_right := by decide +kernel

private def box27034_0_gram285_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_0_gram284_left.bind (run row27034Orientation.signs 2 0xb4966394))).map Grid.toRows)
private def box27034_0_gram285_run0 : Option (Grid 12) := box27034_0_gram285_run0Rows.map Grid.ofRows
private theorem box27034_0_gram285_run0_eq : (box27034_0_gram284_left.bind (run row27034Orientation.signs 2 0xb4966394)) = box27034_0_gram285_run0 := by decide +kernel

private theorem box27034_0_gram285_run : box27034_0_gram284_left.bind (run row27034Orientation.signs 2 0xb4966394) = box27034_0_gram285_run0 :=
  box27034_0_gram285_run0_eq

private def box27034_0_gram285_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_0_gram285_run0 0 0 0 11 (132332135578759) false).map Grid.toRows)
private def box27034_0_gram285_left : Option (Grid 12) := box27034_0_gram285_leftRows.map Grid.ofRows
private theorem box27034_0_gram285_left_eq : splitChild? row27034Orientation.signs box27034_0_gram285_run0 0 0 0 11 (132332135578759) false = box27034_0_gram285_left := by decide +kernel

private def box27034_0_gram285_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_0_gram285_run0 0 0 0 11 (132332135578759) true).map Grid.toRows)
private def box27034_0_gram285_right : Option (Grid 12) := box27034_0_gram285_rightRows.map Grid.ofRows
private theorem box27034_0_gram285_right_eq : splitChild? row27034Orientation.signs box27034_0_gram285_run0 0 0 0 11 (132332135578759) true = box27034_0_gram285_right := by decide +kernel

private theorem box27034_0_gram286_run : box27034_0_gram285_left.bind (run row27034Orientation.signs 0 0x0) = box27034_0_gram285_left :=
  run_from_zero row27034Orientation.signs 0 box27034_0_gram285_left

private def box27034_0_gram286_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_0_gram285_left 0 0 0 6 (37428308195352) false).map Grid.toRows)
private def box27034_0_gram286_left : Option (Grid 12) := box27034_0_gram286_leftRows.map Grid.ofRows
private theorem box27034_0_gram286_left_eq : splitChild? row27034Orientation.signs box27034_0_gram285_left 0 0 0 6 (37428308195352) false = box27034_0_gram286_left := by decide +kernel

private def box27034_0_gram286_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_0_gram285_left 0 0 0 6 (37428308195352) true).map Grid.toRows)
private def box27034_0_gram286_right : Option (Grid 12) := box27034_0_gram286_rightRows.map Grid.ofRows
private theorem box27034_0_gram286_right_eq : splitChild? row27034Orientation.signs box27034_0_gram285_left 0 0 0 6 (37428308195352) true = box27034_0_gram286_right := by decide +kernel

private def box27034_0_gram287_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_0_gram286_left.bind (run row27034Orientation.signs 25 0x54b0b460b450541050b6504165b05460543050b6504365b0546050b6504365b0546050b6504365b0546050b665b050b665b0))).map Grid.toRows)
private def box27034_0_gram287_run0 : Option (Grid 12) := box27034_0_gram287_run0Rows.map Grid.ofRows
private theorem box27034_0_gram287_run0_eq : (box27034_0_gram286_left.bind (run row27034Orientation.signs 25 0x54b0b460b450541050b6504165b05460543050b6504365b0546050b6504365b0546050b6504365b0546050b665b050b665b0)) = box27034_0_gram287_run0 := by decide +kernel

private theorem box27034_0_gram287_run : box27034_0_gram286_left.bind (run row27034Orientation.signs 25 0x54b0b460b450541050b6504165b05460543050b6504365b0546050b6504365b0546050b6504365b0546050b665b050b665b0) = box27034_0_gram287_run0 :=
  box27034_0_gram287_run0_eq

def box27034_0_gram287 : Tree 12 := .close 25 0x54b0b460b450541050b6504165b05460543050b6504365b0546050b6504365b0546050b6504365b0546050b665b050b665b0
private theorem box27034_0_gram287_checked : box27034_0_gram287.checkToFrom row27034Orientation.signs (fun _ => false) box27034_0_gram286_left = true :=
  Tree.checkToFrom_close_eq box27034_0_gram287_run (by decide +kernel)

private def box27034_0_gram288_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_0_gram286_right.bind (run row27034Orientation.signs 16 0xb16561b021b0b16561b0b16561b0b16561b0b16565b061b042b650b665b0b260))).map Grid.toRows)
private def box27034_0_gram288_run0 : Option (Grid 12) := box27034_0_gram288_run0Rows.map Grid.ofRows
private theorem box27034_0_gram288_run0_eq : (box27034_0_gram286_right.bind (run row27034Orientation.signs 16 0xb16561b021b0b16561b0b16561b0b16561b0b16565b061b042b650b665b0b260)) = box27034_0_gram288_run0 := by decide +kernel

private theorem box27034_0_gram288_run : box27034_0_gram286_right.bind (run row27034Orientation.signs 16 0xb16561b021b0b16561b0b16561b0b16561b0b16565b061b042b650b665b0b260) = box27034_0_gram288_run0 :=
  box27034_0_gram288_run0_eq

private def box27034_0_gram288_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_0_gram288_run0 0 0 4 6 (-180338888924004) false).map Grid.toRows)
private def box27034_0_gram288_left : Option (Grid 12) := box27034_0_gram288_leftRows.map Grid.ofRows
private theorem box27034_0_gram288_left_eq : splitChild? row27034Orientation.signs box27034_0_gram288_run0 0 0 4 6 (-180338888924004) false = box27034_0_gram288_left := by decide +kernel

private def box27034_0_gram288_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_0_gram288_run0 0 0 4 6 (-180338888924004) true).map Grid.toRows)
private def box27034_0_gram288_right : Option (Grid 12) := box27034_0_gram288_rightRows.map Grid.ofRows
private theorem box27034_0_gram288_right_eq : splitChild? row27034Orientation.signs box27034_0_gram288_run0 0 0 4 6 (-180338888924004) true = box27034_0_gram288_right := by decide +kernel

private def box27034_0_gram289_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_0_gram288_left.bind (run row27034Orientation.signs 11 0x4321426032606340214042b6b4966394423121b03210))).map Grid.toRows)
private def box27034_0_gram289_run0 : Option (Grid 12) := box27034_0_gram289_run0Rows.map Grid.ofRows
private theorem box27034_0_gram289_run0_eq : (box27034_0_gram288_left.bind (run row27034Orientation.signs 11 0x4321426032606340214042b6b4966394423121b03210)) = box27034_0_gram289_run0 := by decide +kernel

private theorem box27034_0_gram289_run : box27034_0_gram288_left.bind (run row27034Orientation.signs 11 0x4321426032606340214042b6b4966394423121b03210) = box27034_0_gram289_run0 :=
  box27034_0_gram289_run0_eq

def box27034_0_gram289 : Tree 12 := .close 11 0x4321426032606340214042b6b4966394423121b03210
private theorem box27034_0_gram289_checked : box27034_0_gram289.checkToFrom row27034Orientation.signs (fun _ => false) box27034_0_gram288_left = true :=
  Tree.checkToFrom_close_eq box27034_0_gram289_run (by decide +kernel)

private def box27034_0_gram290_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_0_gram288_right.bind (run row27034Orientation.signs 6 0x6543534154b0b46054606340))).map Grid.toRows)
private def box27034_0_gram290_run0 : Option (Grid 12) := box27034_0_gram290_run0Rows.map Grid.ofRows
private theorem box27034_0_gram290_run0_eq : (box27034_0_gram288_right.bind (run row27034Orientation.signs 6 0x6543534154b0b46054606340)) = box27034_0_gram290_run0 := by decide +kernel

private theorem box27034_0_gram290_run : box27034_0_gram288_right.bind (run row27034Orientation.signs 6 0x6543534154b0b46054606340) = box27034_0_gram290_run0 :=
  box27034_0_gram290_run0_eq

def box27034_0_gram290 : Tree 12 := .close 6 0x6543534154b0b46054606340
private theorem box27034_0_gram290_checked : box27034_0_gram290.checkToFrom row27034Orientation.signs (fun _ => false) box27034_0_gram288_right = true :=
  Tree.checkToFrom_close_eq box27034_0_gram290_run (by decide +kernel)

def box27034_0_gram288 : Tree 12 := .split 16 0xb16561b021b0b16561b0b16561b0b16561b0b16565b061b042b650b665b0b260 4 6 (-180338888924004) box27034_0_gram289 box27034_0_gram290
private theorem box27034_0_gram288_checked : box27034_0_gram288.checkToFrom row27034Orientation.signs (fun _ => false) box27034_0_gram286_right = true :=
  Tree.checkToFrom_split_eq box27034_0_gram288_run box27034_0_gram288_left_eq box27034_0_gram288_right_eq box27034_0_gram289_checked box27034_0_gram290_checked

def box27034_0_gram286 : Tree 12 := .split 0 0x0 0 6 (37428308195352) box27034_0_gram287 box27034_0_gram288
private theorem box27034_0_gram286_checked : box27034_0_gram286.checkToFrom row27034Orientation.signs (fun _ => false) box27034_0_gram285_left = true :=
  Tree.checkToFrom_split_eq box27034_0_gram286_run box27034_0_gram286_left_eq box27034_0_gram286_right_eq box27034_0_gram287_checked box27034_0_gram288_checked

private def box27034_0_gram291_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_0_gram285_right.bind (run row27034Orientation.signs 3 0x50b665b0b310))).map Grid.toRows)
private def box27034_0_gram291_run0 : Option (Grid 12) := box27034_0_gram291_run0Rows.map Grid.ofRows
private theorem box27034_0_gram291_run0_eq : (box27034_0_gram285_right.bind (run row27034Orientation.signs 3 0x50b665b0b310)) = box27034_0_gram291_run0 := by decide +kernel

private theorem box27034_0_gram291_run : box27034_0_gram285_right.bind (run row27034Orientation.signs 3 0x50b665b0b310) = box27034_0_gram291_run0 :=
  box27034_0_gram291_run0_eq

private def box27034_0_gram291_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_0_gram291_run0 0 0 0 6 (37428308195352) false).map Grid.toRows)
private def box27034_0_gram291_left : Option (Grid 12) := box27034_0_gram291_leftRows.map Grid.ofRows
private theorem box27034_0_gram291_left_eq : splitChild? row27034Orientation.signs box27034_0_gram291_run0 0 0 0 6 (37428308195352) false = box27034_0_gram291_left := by decide +kernel

private def box27034_0_gram291_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_0_gram291_run0 0 0 0 6 (37428308195352) true).map Grid.toRows)
private def box27034_0_gram291_right : Option (Grid 12) := box27034_0_gram291_rightRows.map Grid.ofRows
private theorem box27034_0_gram291_right_eq : splitChild? row27034Orientation.signs box27034_0_gram291_run0 0 0 0 6 (37428308195352) true = box27034_0_gram291_right := by decide +kernel

private def box27034_0_gram292_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_0_gram291_left.bind (run row27034Orientation.signs 8 0x60b565405410543050b665b050b665b0))).map Grid.toRows)
private def box27034_0_gram292_run0 : Option (Grid 12) := box27034_0_gram292_run0Rows.map Grid.ofRows
private theorem box27034_0_gram292_run0_eq : (box27034_0_gram291_left.bind (run row27034Orientation.signs 8 0x60b565405410543050b665b050b665b0)) = box27034_0_gram292_run0 := by decide +kernel

private theorem box27034_0_gram292_run : box27034_0_gram291_left.bind (run row27034Orientation.signs 8 0x60b565405410543050b665b050b665b0) = box27034_0_gram292_run0 :=
  box27034_0_gram292_run0_eq

def box27034_0_gram292 : Tree 12 := .close 8 0x60b565405410543050b665b050b665b0
private theorem box27034_0_gram292_checked : box27034_0_gram292.checkToFrom row27034Orientation.signs (fun _ => false) box27034_0_gram291_left = true :=
  Tree.checkToFrom_close_eq box27034_0_gram292_run (by decide +kernel)

private def box27034_0_gram293_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_0_gram291_right.bind (run row27034Orientation.signs 6 0x9043906292b69364b2606340))).map Grid.toRows)
private def box27034_0_gram293_run0 : Option (Grid 12) := box27034_0_gram293_run0Rows.map Grid.ofRows
private theorem box27034_0_gram293_run0_eq : (box27034_0_gram291_right.bind (run row27034Orientation.signs 6 0x9043906292b69364b2606340)) = box27034_0_gram293_run0 := by decide +kernel

private theorem box27034_0_gram293_run : box27034_0_gram291_right.bind (run row27034Orientation.signs 6 0x9043906292b69364b2606340) = box27034_0_gram293_run0 :=
  box27034_0_gram293_run0_eq

private def box27034_0_gram293_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_0_gram293_run0 0 0 4 6 (-180338888924004) false).map Grid.toRows)
private def box27034_0_gram293_left : Option (Grid 12) := box27034_0_gram293_leftRows.map Grid.ofRows
private theorem box27034_0_gram293_left_eq : splitChild? row27034Orientation.signs box27034_0_gram293_run0 0 0 4 6 (-180338888924004) false = box27034_0_gram293_left := by decide +kernel

private def box27034_0_gram293_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_0_gram293_run0 0 0 4 6 (-180338888924004) true).map Grid.toRows)
private def box27034_0_gram293_right : Option (Grid 12) := box27034_0_gram293_rightRows.map Grid.ofRows
private theorem box27034_0_gram293_right_eq : splitChild? row27034Orientation.signs box27034_0_gram293_run0 0 0 4 6 (-180338888924004) true = box27034_0_gram293_right := by decide +kernel

private def box27034_0_gram294_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_0_gram293_left.bind (run row27034Orientation.signs 8 0x31909360634091406394936490646340))).map Grid.toRows)
private def box27034_0_gram294_run0 : Option (Grid 12) := box27034_0_gram294_run0Rows.map Grid.ofRows
private theorem box27034_0_gram294_run0_eq : (box27034_0_gram293_left.bind (run row27034Orientation.signs 8 0x31909360634091406394936490646340)) = box27034_0_gram294_run0 := by decide +kernel

private theorem box27034_0_gram294_run : box27034_0_gram293_left.bind (run row27034Orientation.signs 8 0x31909360634091406394936490646340) = box27034_0_gram294_run0 :=
  box27034_0_gram294_run0_eq

def box27034_0_gram294 : Tree 12 := .close 8 0x31909360634091406394936490646340
private theorem box27034_0_gram294_checked : box27034_0_gram294.checkToFrom row27034Orientation.signs (fun _ => false) box27034_0_gram293_left = true :=
  Tree.checkToFrom_close_eq box27034_0_gram294_run (by decide +kernel)

private def box27034_0_gram295_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_0_gram293_right.bind (run row27034Orientation.signs 3 0xb463b4606340))).map Grid.toRows)
private def box27034_0_gram295_run0 : Option (Grid 12) := box27034_0_gram295_run0Rows.map Grid.ofRows
private theorem box27034_0_gram295_run0_eq : (box27034_0_gram293_right.bind (run row27034Orientation.signs 3 0xb463b4606340)) = box27034_0_gram295_run0 := by decide +kernel

private theorem box27034_0_gram295_run : box27034_0_gram293_right.bind (run row27034Orientation.signs 3 0xb463b4606340) = box27034_0_gram295_run0 :=
  box27034_0_gram295_run0_eq

def box27034_0_gram295 : Tree 12 := .close 3 0xb463b4606340
private theorem box27034_0_gram295_checked : box27034_0_gram295.checkToFrom row27034Orientation.signs (fun _ => false) box27034_0_gram293_right = true :=
  Tree.checkToFrom_close_eq box27034_0_gram295_run (by decide +kernel)

def box27034_0_gram293 : Tree 12 := .split 6 0x9043906292b69364b2606340 4 6 (-180338888924004) box27034_0_gram294 box27034_0_gram295
private theorem box27034_0_gram293_checked : box27034_0_gram293.checkToFrom row27034Orientation.signs (fun _ => false) box27034_0_gram291_right = true :=
  Tree.checkToFrom_split_eq box27034_0_gram293_run box27034_0_gram293_left_eq box27034_0_gram293_right_eq box27034_0_gram294_checked box27034_0_gram295_checked

def box27034_0_gram291 : Tree 12 := .split 3 0x50b665b0b310 0 6 (37428308195352) box27034_0_gram292 box27034_0_gram293
private theorem box27034_0_gram291_checked : box27034_0_gram291.checkToFrom row27034Orientation.signs (fun _ => false) box27034_0_gram285_right = true :=
  Tree.checkToFrom_split_eq box27034_0_gram291_run box27034_0_gram291_left_eq box27034_0_gram291_right_eq box27034_0_gram292_checked box27034_0_gram293_checked

def box27034_0_gram285 : Tree 12 := .split 2 0xb4966394 0 11 (132332135578759) box27034_0_gram286 box27034_0_gram291
private theorem box27034_0_gram285_checked : box27034_0_gram285.checkToFrom row27034Orientation.signs (fun _ => false) box27034_0_gram284_left = true :=
  Tree.checkToFrom_split_eq box27034_0_gram285_run box27034_0_gram285_left_eq box27034_0_gram285_right_eq box27034_0_gram286_checked box27034_0_gram291_checked

private def box27034_0_gram296_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_0_gram284_right.bind (run row27034Orientation.signs 1 0x4260))).map Grid.toRows)
private def box27034_0_gram296_run0 : Option (Grid 12) := box27034_0_gram296_run0Rows.map Grid.ofRows
private theorem box27034_0_gram296_run0_eq : (box27034_0_gram284_right.bind (run row27034Orientation.signs 1 0x4260)) = box27034_0_gram296_run0 := by decide +kernel

private theorem box27034_0_gram296_run : box27034_0_gram284_right.bind (run row27034Orientation.signs 1 0x4260) = box27034_0_gram296_run0 :=
  box27034_0_gram296_run0_eq

private def box27034_0_gram296_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_0_gram296_run0 0 0 0 11 (132332135578759) false).map Grid.toRows)
private def box27034_0_gram296_left : Option (Grid 12) := box27034_0_gram296_leftRows.map Grid.ofRows
private theorem box27034_0_gram296_left_eq : splitChild? row27034Orientation.signs box27034_0_gram296_run0 0 0 0 11 (132332135578759) false = box27034_0_gram296_left := by decide +kernel

private def box27034_0_gram296_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_0_gram296_run0 0 0 0 11 (132332135578759) true).map Grid.toRows)
private def box27034_0_gram296_right : Option (Grid 12) := box27034_0_gram296_rightRows.map Grid.ofRows
private theorem box27034_0_gram296_right_eq : splitChild? row27034Orientation.signs box27034_0_gram296_run0 0 0 0 11 (132332135578759) true = box27034_0_gram296_right := by decide +kernel

private def box27034_0_gram297_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_0_gram296_left.bind (run row27034Orientation.signs 28 0x54b0b4605460b450541050b6504165b0546050b6504365b05460504365b0546050b6504365b05460504365b0546050b665b050b665b0b430))).map Grid.toRows)
private def box27034_0_gram297_run0 : Option (Grid 12) := box27034_0_gram297_run0Rows.map Grid.ofRows
private theorem box27034_0_gram297_run0_eq : (box27034_0_gram296_left.bind (run row27034Orientation.signs 28 0x54b0b4605460b450541050b6504165b0546050b6504365b05460504365b0546050b6504365b05460504365b0546050b665b050b665b0b430)) = box27034_0_gram297_run0 := by decide +kernel

private theorem box27034_0_gram297_run : box27034_0_gram296_left.bind (run row27034Orientation.signs 28 0x54b0b4605460b450541050b6504165b0546050b6504365b05460504365b0546050b6504365b05460504365b0546050b665b050b665b0b430) = box27034_0_gram297_run0 :=
  box27034_0_gram297_run0_eq

def box27034_0_gram297 : Tree 12 := .close 28 0x54b0b4605460b450541050b6504165b0546050b6504365b05460504365b0546050b6504365b05460504365b0546050b665b050b665b0b430
private theorem box27034_0_gram297_checked : box27034_0_gram297.checkToFrom row27034Orientation.signs (fun _ => false) box27034_0_gram296_left = true :=
  Tree.checkToFrom_close_eq box27034_0_gram297_run (by decide +kernel)

private def box27034_0_gram298_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_0_gram296_right.bind (run row27034Orientation.signs 13 0x324042303210324142312140321042b6423121b0b260b430b130))).map Grid.toRows)
private def box27034_0_gram298_run0 : Option (Grid 12) := box27034_0_gram298_run0Rows.map Grid.ofRows
private theorem box27034_0_gram298_run0_eq : (box27034_0_gram296_right.bind (run row27034Orientation.signs 13 0x324042303210324142312140321042b6423121b0b260b430b130)) = box27034_0_gram298_run0 := by decide +kernel

private theorem box27034_0_gram298_run : box27034_0_gram296_right.bind (run row27034Orientation.signs 13 0x324042303210324142312140321042b6423121b0b260b430b130) = box27034_0_gram298_run0 :=
  box27034_0_gram298_run0_eq

def box27034_0_gram298 : Tree 12 := .close 13 0x324042303210324142312140321042b6423121b0b260b430b130
private theorem box27034_0_gram298_checked : box27034_0_gram298.checkToFrom row27034Orientation.signs (fun _ => false) box27034_0_gram296_right = true :=
  Tree.checkToFrom_close_eq box27034_0_gram298_run (by decide +kernel)

def box27034_0_gram296 : Tree 12 := .split 1 0x4260 0 11 (132332135578759) box27034_0_gram297 box27034_0_gram298
private theorem box27034_0_gram296_checked : box27034_0_gram296.checkToFrom row27034Orientation.signs (fun _ => false) box27034_0_gram284_right = true :=
  Tree.checkToFrom_split_eq box27034_0_gram296_run box27034_0_gram296_left_eq box27034_0_gram296_right_eq box27034_0_gram297_checked box27034_0_gram298_checked

def box27034_0_gram284 : Tree 12 := .split 1 0x50b6 4 6 (-156520458802562) box27034_0_gram285 box27034_0_gram296
private theorem box27034_0_gram284_checked : box27034_0_gram284.checkToFrom row27034Orientation.signs (fun _ => false) box27034_0_gram283_left = true :=
  Tree.checkToFrom_split_eq box27034_0_gram284_run box27034_0_gram284_left_eq box27034_0_gram284_right_eq box27034_0_gram285_checked box27034_0_gram296_checked

private def box27034_0_gram299_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_0_gram283_right.bind (run row27034Orientation.signs 1 0x6120))).map Grid.toRows)
private def box27034_0_gram299_run0 : Option (Grid 12) := box27034_0_gram299_run0Rows.map Grid.ofRows
private theorem box27034_0_gram299_run0_eq : (box27034_0_gram283_right.bind (run row27034Orientation.signs 1 0x6120)) = box27034_0_gram299_run0 := by decide +kernel

private theorem box27034_0_gram299_run : box27034_0_gram283_right.bind (run row27034Orientation.signs 1 0x6120) = box27034_0_gram299_run0 :=
  box27034_0_gram299_run0_eq

private def box27034_0_gram299_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_0_gram299_run0 0 0 4 6 (-156520458802562) false).map Grid.toRows)
private def box27034_0_gram299_left : Option (Grid 12) := box27034_0_gram299_leftRows.map Grid.ofRows
private theorem box27034_0_gram299_left_eq : splitChild? row27034Orientation.signs box27034_0_gram299_run0 0 0 4 6 (-156520458802562) false = box27034_0_gram299_left := by decide +kernel

private def box27034_0_gram299_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_0_gram299_run0 0 0 4 6 (-156520458802562) true).map Grid.toRows)
private def box27034_0_gram299_right : Option (Grid 12) := box27034_0_gram299_rightRows.map Grid.ofRows
private theorem box27034_0_gram299_right_eq : splitChild? row27034Orientation.signs box27034_0_gram299_run0 0 0 4 6 (-156520458802562) true = box27034_0_gram299_right := by decide +kernel

private def box27034_0_gram300_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_0_gram299_left.bind (run row27034Orientation.signs 3 0xb49642966394))).map Grid.toRows)
private def box27034_0_gram300_run0 : Option (Grid 12) := box27034_0_gram300_run0Rows.map Grid.ofRows
private theorem box27034_0_gram300_run0_eq : (box27034_0_gram299_left.bind (run row27034Orientation.signs 3 0xb49642966394)) = box27034_0_gram300_run0 := by decide +kernel

private theorem box27034_0_gram300_run : box27034_0_gram299_left.bind (run row27034Orientation.signs 3 0xb49642966394) = box27034_0_gram300_run0 :=
  box27034_0_gram300_run0_eq

private def box27034_0_gram300_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_0_gram300_run0 0 0 0 11 (132332135578759) false).map Grid.toRows)
private def box27034_0_gram300_left : Option (Grid 12) := box27034_0_gram300_leftRows.map Grid.ofRows
private theorem box27034_0_gram300_left_eq : splitChild? row27034Orientation.signs box27034_0_gram300_run0 0 0 0 11 (132332135578759) false = box27034_0_gram300_left := by decide +kernel

private def box27034_0_gram300_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_0_gram300_run0 0 0 0 11 (132332135578759) true).map Grid.toRows)
private def box27034_0_gram300_right : Option (Grid 12) := box27034_0_gram300_rightRows.map Grid.ofRows
private theorem box27034_0_gram300_right_eq : splitChild? row27034Orientation.signs box27034_0_gram300_run0 0 0 0 11 (132332135578759) true = box27034_0_gram300_right := by decide +kernel

private def box27034_0_gram301_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_0_gram300_left.bind (run row27034Orientation.signs 4 0x321021b0b260b140))).map Grid.toRows)
private def box27034_0_gram301_run0 : Option (Grid 12) := box27034_0_gram301_run0Rows.map Grid.ofRows
private theorem box27034_0_gram301_run0_eq : (box27034_0_gram300_left.bind (run row27034Orientation.signs 4 0x321021b0b260b140)) = box27034_0_gram301_run0 := by decide +kernel

private theorem box27034_0_gram301_run : box27034_0_gram300_left.bind (run row27034Orientation.signs 4 0x321021b0b260b140) = box27034_0_gram301_run0 :=
  box27034_0_gram301_run0_eq

private def box27034_0_gram301_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_0_gram301_run0 0 0 0 6 (85065168438236) false).map Grid.toRows)
private def box27034_0_gram301_left : Option (Grid 12) := box27034_0_gram301_leftRows.map Grid.ofRows
private theorem box27034_0_gram301_left_eq : splitChild? row27034Orientation.signs box27034_0_gram301_run0 0 0 0 6 (85065168438236) false = box27034_0_gram301_left := by decide +kernel

private def box27034_0_gram301_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_0_gram301_run0 0 0 0 6 (85065168438236) true).map Grid.toRows)
private def box27034_0_gram301_right : Option (Grid 12) := box27034_0_gram301_rightRows.map Grid.ofRows
private theorem box27034_0_gram301_right_eq : splitChild? row27034Orientation.signs box27034_0_gram301_run0 0 0 0 6 (85065168438236) true = box27034_0_gram301_right := by decide +kernel

private def box27034_0_gram302_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_0_gram301_left.bind (run row27034Orientation.signs 12 0x423121b03210b16561b0b16561b021b0b16565b061b0b260))).map Grid.toRows)
private def box27034_0_gram302_run0 : Option (Grid 12) := box27034_0_gram302_run0Rows.map Grid.ofRows
private theorem box27034_0_gram302_run0_eq : (box27034_0_gram301_left.bind (run row27034Orientation.signs 12 0x423121b03210b16561b0b16561b021b0b16565b061b0b260)) = box27034_0_gram302_run0 := by decide +kernel

private theorem box27034_0_gram302_run : box27034_0_gram301_left.bind (run row27034Orientation.signs 12 0x423121b03210b16561b0b16561b021b0b16565b061b0b260) = box27034_0_gram302_run0 :=
  box27034_0_gram302_run0_eq

private def box27034_0_gram302_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_0_gram302_run0 0 0 4 6 (-180338888924004) false).map Grid.toRows)
private def box27034_0_gram302_left : Option (Grid 12) := box27034_0_gram302_leftRows.map Grid.ofRows
private theorem box27034_0_gram302_left_eq : splitChild? row27034Orientation.signs box27034_0_gram302_run0 0 0 4 6 (-180338888924004) false = box27034_0_gram302_left := by decide +kernel

private def box27034_0_gram302_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_0_gram302_run0 0 0 4 6 (-180338888924004) true).map Grid.toRows)
private def box27034_0_gram302_right : Option (Grid 12) := box27034_0_gram302_rightRows.map Grid.ofRows
private theorem box27034_0_gram302_right_eq : splitChild? row27034Orientation.signs box27034_0_gram302_run0 0 0 4 6 (-180338888924004) true = box27034_0_gram302_right := by decide +kernel

private def box27034_0_gram303_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_0_gram302_left.bind (run row27034Orientation.signs 4 0x642042b6b4964260))).map Grid.toRows)
private def box27034_0_gram303_run0 : Option (Grid 12) := box27034_0_gram303_run0Rows.map Grid.ofRows
private theorem box27034_0_gram303_run0_eq : (box27034_0_gram302_left.bind (run row27034Orientation.signs 4 0x642042b6b4964260)) = box27034_0_gram303_run0 := by decide +kernel

private theorem box27034_0_gram303_run : box27034_0_gram302_left.bind (run row27034Orientation.signs 4 0x642042b6b4964260) = box27034_0_gram303_run0 :=
  box27034_0_gram303_run0_eq

def box27034_0_gram303 : Tree 12 := .close 4 0x642042b6b4964260
private theorem box27034_0_gram303_checked : box27034_0_gram303.checkToFrom row27034Orientation.signs (fun _ => false) box27034_0_gram302_left = true :=
  Tree.checkToFrom_close_eq box27034_0_gram303_run (by decide +kernel)

private def box27034_0_gram304_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_0_gram302_right.bind (run row27034Orientation.signs 6 0xb462b24164b042b0b4604260))).map Grid.toRows)
private def box27034_0_gram304_run0 : Option (Grid 12) := box27034_0_gram304_run0Rows.map Grid.ofRows
private theorem box27034_0_gram304_run0_eq : (box27034_0_gram302_right.bind (run row27034Orientation.signs 6 0xb462b24164b042b0b4604260)) = box27034_0_gram304_run0 := by decide +kernel

private theorem box27034_0_gram304_run : box27034_0_gram302_right.bind (run row27034Orientation.signs 6 0xb462b24164b042b0b4604260) = box27034_0_gram304_run0 :=
  box27034_0_gram304_run0_eq

def box27034_0_gram304 : Tree 12 := .close 6 0xb462b24164b042b0b4604260
private theorem box27034_0_gram304_checked : box27034_0_gram304.checkToFrom row27034Orientation.signs (fun _ => false) box27034_0_gram302_right = true :=
  Tree.checkToFrom_close_eq box27034_0_gram304_run (by decide +kernel)

def box27034_0_gram302 : Tree 12 := .split 12 0x423121b03210b16561b0b16561b021b0b16565b061b0b260 4 6 (-180338888924004) box27034_0_gram303 box27034_0_gram304
private theorem box27034_0_gram302_checked : box27034_0_gram302.checkToFrom row27034Orientation.signs (fun _ => false) box27034_0_gram301_left = true :=
  Tree.checkToFrom_split_eq box27034_0_gram302_run box27034_0_gram302_left_eq box27034_0_gram302_right_eq box27034_0_gram303_checked box27034_0_gram304_checked

private def box27034_0_gram305_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_0_gram301_right.bind (run row27034Orientation.signs 5 0xb310b120423121b0b260))).map Grid.toRows)
private def box27034_0_gram305_run0 : Option (Grid 12) := box27034_0_gram305_run0Rows.map Grid.ofRows
private theorem box27034_0_gram305_run0_eq : (box27034_0_gram301_right.bind (run row27034Orientation.signs 5 0xb310b120423121b0b260)) = box27034_0_gram305_run0 := by decide +kernel

private theorem box27034_0_gram305_run : box27034_0_gram301_right.bind (run row27034Orientation.signs 5 0xb310b120423121b0b260) = box27034_0_gram305_run0 :=
  box27034_0_gram305_run0_eq

private def box27034_0_gram305_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_0_gram305_run0 0 0 4 6 (-180338888924004) false).map Grid.toRows)
private def box27034_0_gram305_left : Option (Grid 12) := box27034_0_gram305_leftRows.map Grid.ofRows
private theorem box27034_0_gram305_left_eq : splitChild? row27034Orientation.signs box27034_0_gram305_run0 0 0 4 6 (-180338888924004) false = box27034_0_gram305_left := by decide +kernel

private def box27034_0_gram305_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_0_gram305_run0 0 0 4 6 (-180338888924004) true).map Grid.toRows)
private def box27034_0_gram305_right : Option (Grid 12) := box27034_0_gram305_rightRows.map Grid.ofRows
private theorem box27034_0_gram305_right_eq : splitChild? row27034Orientation.signs box27034_0_gram305_run0 0 0 4 6 (-180338888924004) true = box27034_0_gram305_right := by decide +kernel

private def box27034_0_gram306_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_0_gram305_left.bind (run row27034Orientation.signs 10 0x6420429692b3b963634032406394936442606340))).map Grid.toRows)
private def box27034_0_gram306_run0 : Option (Grid 12) := box27034_0_gram306_run0Rows.map Grid.ofRows
private theorem box27034_0_gram306_run0_eq : (box27034_0_gram305_left.bind (run row27034Orientation.signs 10 0x6420429692b3b963634032406394936442606340)) = box27034_0_gram306_run0 := by decide +kernel

private theorem box27034_0_gram306_run : box27034_0_gram305_left.bind (run row27034Orientation.signs 10 0x6420429692b3b963634032406394936442606340) = box27034_0_gram306_run0 :=
  box27034_0_gram306_run0_eq

def box27034_0_gram306 : Tree 12 := .close 10 0x6420429692b3b963634032406394936442606340
private theorem box27034_0_gram306_checked : box27034_0_gram306.checkToFrom row27034Orientation.signs (fun _ => false) box27034_0_gram305_left = true :=
  Tree.checkToFrom_close_eq box27034_0_gram306_run (by decide +kernel)

private def box27034_0_gram307_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_0_gram305_right.bind (run row27034Orientation.signs 2 0xb041b460))).map Grid.toRows)
private def box27034_0_gram307_run0 : Option (Grid 12) := box27034_0_gram307_run0Rows.map Grid.ofRows
private theorem box27034_0_gram307_run0_eq : (box27034_0_gram305_right.bind (run row27034Orientation.signs 2 0xb041b460)) = box27034_0_gram307_run0 := by decide +kernel

private theorem box27034_0_gram307_run : box27034_0_gram305_right.bind (run row27034Orientation.signs 2 0xb041b460) = box27034_0_gram307_run0 :=
  box27034_0_gram307_run0_eq

def box27034_0_gram307 : Tree 12 := .close 2 0xb041b460
private theorem box27034_0_gram307_checked : box27034_0_gram307.checkToFrom row27034Orientation.signs (fun _ => false) box27034_0_gram305_right = true :=
  Tree.checkToFrom_close_eq box27034_0_gram307_run (by decide +kernel)

def box27034_0_gram305 : Tree 12 := .split 5 0xb310b120423121b0b260 4 6 (-180338888924004) box27034_0_gram306 box27034_0_gram307
private theorem box27034_0_gram305_checked : box27034_0_gram305.checkToFrom row27034Orientation.signs (fun _ => false) box27034_0_gram301_right = true :=
  Tree.checkToFrom_split_eq box27034_0_gram305_run box27034_0_gram305_left_eq box27034_0_gram305_right_eq box27034_0_gram306_checked box27034_0_gram307_checked

def box27034_0_gram301 : Tree 12 := .split 4 0x321021b0b260b140 0 6 (85065168438236) box27034_0_gram302 box27034_0_gram305
private theorem box27034_0_gram301_checked : box27034_0_gram301.checkToFrom row27034Orientation.signs (fun _ => false) box27034_0_gram300_left = true :=
  Tree.checkToFrom_split_eq box27034_0_gram301_run box27034_0_gram301_left_eq box27034_0_gram301_right_eq box27034_0_gram302_checked box27034_0_gram305_checked

private theorem box27034_0_gram308_run : box27034_0_gram300_right.bind (run row27034Orientation.signs 0 0x0) = box27034_0_gram300_right :=
  run_from_zero row27034Orientation.signs 0 box27034_0_gram300_right

private def box27034_0_gram308_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_0_gram300_right 0 0 0 6 (85065168438236) false).map Grid.toRows)
private def box27034_0_gram308_left : Option (Grid 12) := box27034_0_gram308_leftRows.map Grid.ofRows
private theorem box27034_0_gram308_left_eq : splitChild? row27034Orientation.signs box27034_0_gram300_right 0 0 0 6 (85065168438236) false = box27034_0_gram308_left := by decide +kernel

private def box27034_0_gram308_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_0_gram300_right 0 0 0 6 (85065168438236) true).map Grid.toRows)
private def box27034_0_gram308_right : Option (Grid 12) := box27034_0_gram308_rightRows.map Grid.ofRows
private theorem box27034_0_gram308_right_eq : splitChild? row27034Orientation.signs box27034_0_gram300_right 0 0 0 6 (85065168438236) true = box27034_0_gram308_right := by decide +kernel

private def box27034_0_gram309_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_0_gram308_left.bind (run row27034Orientation.signs 9 0x21b0b310b16561b0b120b16565b0b2606140))).map Grid.toRows)
private def box27034_0_gram309_run0 : Option (Grid 12) := box27034_0_gram309_run0Rows.map Grid.ofRows
private theorem box27034_0_gram309_run0_eq : (box27034_0_gram308_left.bind (run row27034Orientation.signs 9 0x21b0b310b16561b0b120b16565b0b2606140)) = box27034_0_gram309_run0 := by decide +kernel

private theorem box27034_0_gram309_run : box27034_0_gram308_left.bind (run row27034Orientation.signs 9 0x21b0b310b16561b0b120b16565b0b2606140) = box27034_0_gram309_run0 :=
  box27034_0_gram309_run0_eq

private def box27034_0_gram309_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_0_gram309_run0 0 0 4 6 (-180338888924004) false).map Grid.toRows)
private def box27034_0_gram309_left : Option (Grid 12) := box27034_0_gram309_leftRows.map Grid.ofRows
private theorem box27034_0_gram309_left_eq : splitChild? row27034Orientation.signs box27034_0_gram309_run0 0 0 4 6 (-180338888924004) false = box27034_0_gram309_left := by decide +kernel

private def box27034_0_gram309_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_0_gram309_run0 0 0 4 6 (-180338888924004) true).map Grid.toRows)
private def box27034_0_gram309_right : Option (Grid 12) := box27034_0_gram309_rightRows.map Grid.ofRows
private theorem box27034_0_gram309_right_eq : splitChild? row27034Orientation.signs box27034_0_gram309_run0 0 0 4 6 (-180338888924004) true = box27034_0_gram309_right := by decide +kernel

private def box27034_0_gram310_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_0_gram309_left.bind (run row27034Orientation.signs 7 0x43214260214042b6b49642313210))).map Grid.toRows)
private def box27034_0_gram310_run0 : Option (Grid 12) := box27034_0_gram310_run0Rows.map Grid.ofRows
private theorem box27034_0_gram310_run0_eq : (box27034_0_gram309_left.bind (run row27034Orientation.signs 7 0x43214260214042b6b49642313210)) = box27034_0_gram310_run0 := by decide +kernel

private theorem box27034_0_gram310_run : box27034_0_gram309_left.bind (run row27034Orientation.signs 7 0x43214260214042b6b49642313210) = box27034_0_gram310_run0 :=
  box27034_0_gram310_run0_eq

def box27034_0_gram310 : Tree 12 := .close 7 0x43214260214042b6b49642313210
private theorem box27034_0_gram310_checked : box27034_0_gram310.checkToFrom row27034Orientation.signs (fun _ => false) box27034_0_gram309_left = true :=
  Tree.checkToFrom_close_eq box27034_0_gram310_run (by decide +kernel)

private def box27034_0_gram311_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_0_gram309_right.bind (run row27034Orientation.signs 3 0xb463b4606340))).map Grid.toRows)
private def box27034_0_gram311_run0 : Option (Grid 12) := box27034_0_gram311_run0Rows.map Grid.ofRows
private theorem box27034_0_gram311_run0_eq : (box27034_0_gram309_right.bind (run row27034Orientation.signs 3 0xb463b4606340)) = box27034_0_gram311_run0 := by decide +kernel

private theorem box27034_0_gram311_run : box27034_0_gram309_right.bind (run row27034Orientation.signs 3 0xb463b4606340) = box27034_0_gram311_run0 :=
  box27034_0_gram311_run0_eq

def box27034_0_gram311 : Tree 12 := .close 3 0xb463b4606340
private theorem box27034_0_gram311_checked : box27034_0_gram311.checkToFrom row27034Orientation.signs (fun _ => false) box27034_0_gram309_right = true :=
  Tree.checkToFrom_close_eq box27034_0_gram311_run (by decide +kernel)

def box27034_0_gram309 : Tree 12 := .split 9 0x21b0b310b16561b0b120b16565b0b2606140 4 6 (-180338888924004) box27034_0_gram310 box27034_0_gram311
private theorem box27034_0_gram309_checked : box27034_0_gram309.checkToFrom row27034Orientation.signs (fun _ => false) box27034_0_gram308_left = true :=
  Tree.checkToFrom_split_eq box27034_0_gram309_run box27034_0_gram309_left_eq box27034_0_gram309_right_eq box27034_0_gram310_checked box27034_0_gram311_checked

private def box27034_0_gram312_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_0_gram308_right.bind (run row27034Orientation.signs 9 0x4231b410321021b0b120b16565b0b2606140))).map Grid.toRows)
private def box27034_0_gram312_run0 : Option (Grid 12) := box27034_0_gram312_run0Rows.map Grid.ofRows
private theorem box27034_0_gram312_run0_eq : (box27034_0_gram308_right.bind (run row27034Orientation.signs 9 0x4231b410321021b0b120b16565b0b2606140)) = box27034_0_gram312_run0 := by decide +kernel

private theorem box27034_0_gram312_run : box27034_0_gram308_right.bind (run row27034Orientation.signs 9 0x4231b410321021b0b120b16565b0b2606140) = box27034_0_gram312_run0 :=
  box27034_0_gram312_run0_eq

private def box27034_0_gram312_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_0_gram312_run0 0 0 4 6 (-180338888924004) false).map Grid.toRows)
private def box27034_0_gram312_left : Option (Grid 12) := box27034_0_gram312_leftRows.map Grid.ofRows
private theorem box27034_0_gram312_left_eq : splitChild? row27034Orientation.signs box27034_0_gram312_run0 0 0 4 6 (-180338888924004) false = box27034_0_gram312_left := by decide +kernel

private def box27034_0_gram312_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_0_gram312_run0 0 0 4 6 (-180338888924004) true).map Grid.toRows)
private def box27034_0_gram312_right : Option (Grid 12) := box27034_0_gram312_rightRows.map Grid.ofRows
private theorem box27034_0_gram312_right_eq : splitChild? row27034Orientation.signs box27034_0_gram312_run0 0 0 4 6 (-180338888924004) true = box27034_0_gram312_right := by decide +kernel

private def box27034_0_gram313_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_0_gram312_left.bind (run row27034Orientation.signs 7 0x429692b4b964b462426042b6b496))).map Grid.toRows)
private def box27034_0_gram313_run0 : Option (Grid 12) := box27034_0_gram313_run0Rows.map Grid.ofRows
private theorem box27034_0_gram313_run0_eq : (box27034_0_gram312_left.bind (run row27034Orientation.signs 7 0x429692b4b964b462426042b6b496)) = box27034_0_gram313_run0 := by decide +kernel

private theorem box27034_0_gram313_run : box27034_0_gram312_left.bind (run row27034Orientation.signs 7 0x429692b4b964b462426042b6b496) = box27034_0_gram313_run0 :=
  box27034_0_gram313_run0_eq

def box27034_0_gram313 : Tree 12 := .close 7 0x429692b4b964b462426042b6b496
private theorem box27034_0_gram313_checked : box27034_0_gram313.checkToFrom row27034Orientation.signs (fun _ => false) box27034_0_gram312_left = true :=
  Tree.checkToFrom_close_eq box27034_0_gram313_run (by decide +kernel)

private def box27034_0_gram314_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_0_gram312_right.bind (run row27034Orientation.signs 4 0xb462b241b4604260))).map Grid.toRows)
private def box27034_0_gram314_run0 : Option (Grid 12) := box27034_0_gram314_run0Rows.map Grid.ofRows
private theorem box27034_0_gram314_run0_eq : (box27034_0_gram312_right.bind (run row27034Orientation.signs 4 0xb462b241b4604260)) = box27034_0_gram314_run0 := by decide +kernel

private theorem box27034_0_gram314_run : box27034_0_gram312_right.bind (run row27034Orientation.signs 4 0xb462b241b4604260) = box27034_0_gram314_run0 :=
  box27034_0_gram314_run0_eq

def box27034_0_gram314 : Tree 12 := .close 4 0xb462b241b4604260
private theorem box27034_0_gram314_checked : box27034_0_gram314.checkToFrom row27034Orientation.signs (fun _ => false) box27034_0_gram312_right = true :=
  Tree.checkToFrom_close_eq box27034_0_gram314_run (by decide +kernel)

def box27034_0_gram312 : Tree 12 := .split 9 0x4231b410321021b0b120b16565b0b2606140 4 6 (-180338888924004) box27034_0_gram313 box27034_0_gram314
private theorem box27034_0_gram312_checked : box27034_0_gram312.checkToFrom row27034Orientation.signs (fun _ => false) box27034_0_gram308_right = true :=
  Tree.checkToFrom_split_eq box27034_0_gram312_run box27034_0_gram312_left_eq box27034_0_gram312_right_eq box27034_0_gram313_checked box27034_0_gram314_checked

def box27034_0_gram308 : Tree 12 := .split 0 0x0 0 6 (85065168438236) box27034_0_gram309 box27034_0_gram312
private theorem box27034_0_gram308_checked : box27034_0_gram308.checkToFrom row27034Orientation.signs (fun _ => false) box27034_0_gram300_right = true :=
  Tree.checkToFrom_split_eq box27034_0_gram308_run box27034_0_gram308_left_eq box27034_0_gram308_right_eq box27034_0_gram309_checked box27034_0_gram312_checked

def box27034_0_gram300 : Tree 12 := .split 3 0xb49642966394 0 11 (132332135578759) box27034_0_gram301 box27034_0_gram308
private theorem box27034_0_gram300_checked : box27034_0_gram300.checkToFrom row27034Orientation.signs (fun _ => false) box27034_0_gram299_left = true :=
  Tree.checkToFrom_split_eq box27034_0_gram300_run box27034_0_gram300_left_eq box27034_0_gram300_right_eq box27034_0_gram301_checked box27034_0_gram308_checked

private theorem box27034_0_gram315_run : box27034_0_gram299_right.bind (run row27034Orientation.signs 0 0x0) = box27034_0_gram299_right :=
  run_from_zero row27034Orientation.signs 0 box27034_0_gram299_right

private def box27034_0_gram315_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_0_gram299_right 0 0 0 11 (132332135578759) false).map Grid.toRows)
private def box27034_0_gram315_left : Option (Grid 12) := box27034_0_gram315_leftRows.map Grid.ofRows
private theorem box27034_0_gram315_left_eq : splitChild? row27034Orientation.signs box27034_0_gram299_right 0 0 0 11 (132332135578759) false = box27034_0_gram315_left := by decide +kernel

private def box27034_0_gram315_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_0_gram299_right 0 0 0 11 (132332135578759) true).map Grid.toRows)
private def box27034_0_gram315_right : Option (Grid 12) := box27034_0_gram315_rightRows.map Grid.ofRows
private theorem box27034_0_gram315_right_eq : splitChild? row27034Orientation.signs box27034_0_gram299_right 0 0 0 11 (132332135578759) true = box27034_0_gram315_right := by decide +kernel

private def box27034_0_gram316_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_0_gram315_left.bind (run row27034Orientation.signs 3 0xb430b130b310))).map Grid.toRows)
private def box27034_0_gram316_run0 : Option (Grid 12) := box27034_0_gram316_run0Rows.map Grid.ofRows
private theorem box27034_0_gram316_run0_eq : (box27034_0_gram315_left.bind (run row27034Orientation.signs 3 0xb430b130b310)) = box27034_0_gram316_run0 := by decide +kernel

private theorem box27034_0_gram316_run : box27034_0_gram315_left.bind (run row27034Orientation.signs 3 0xb430b130b310) = box27034_0_gram316_run0 :=
  box27034_0_gram316_run0_eq

private def box27034_0_gram316_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_0_gram316_run0 0 0 0 6 (85065168438236) false).map Grid.toRows)
private def box27034_0_gram316_left : Option (Grid 12) := box27034_0_gram316_leftRows.map Grid.ofRows
private theorem box27034_0_gram316_left_eq : splitChild? row27034Orientation.signs box27034_0_gram316_run0 0 0 0 6 (85065168438236) false = box27034_0_gram316_left := by decide +kernel

private def box27034_0_gram316_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_0_gram316_run0 0 0 0 6 (85065168438236) true).map Grid.toRows)
private def box27034_0_gram316_right : Option (Grid 12) := box27034_0_gram316_rightRows.map Grid.ofRows
private theorem box27034_0_gram316_right_eq : splitChild? row27034Orientation.signs box27034_0_gram316_run0 0 0 0 6 (85065168438236) true = box27034_0_gram316_right := by decide +kernel

private def box27034_0_gram317_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_0_gram316_left.bind (run row27034Orientation.signs 14 0xb064b043b460b4636340631061436310614363106143631061b06340))).map Grid.toRows)
private def box27034_0_gram317_run0 : Option (Grid 12) := box27034_0_gram317_run0Rows.map Grid.ofRows
private theorem box27034_0_gram317_run0_eq : (box27034_0_gram316_left.bind (run row27034Orientation.signs 14 0xb064b043b460b4636340631061436310614363106143631061b06340)) = box27034_0_gram317_run0 := by decide +kernel

private theorem box27034_0_gram317_run : box27034_0_gram316_left.bind (run row27034Orientation.signs 14 0xb064b043b460b4636340631061436310614363106143631061b06340) = box27034_0_gram317_run0 :=
  box27034_0_gram317_run0_eq

def box27034_0_gram317 : Tree 12 := .close 14 0xb064b043b460b4636340631061436310614363106143631061b06340
private theorem box27034_0_gram317_checked : box27034_0_gram317.checkToFrom row27034Orientation.signs (fun _ => false) box27034_0_gram316_left = true :=
  Tree.checkToFrom_close_eq box27034_0_gram317_run (by decide +kernel)

private def box27034_0_gram318_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_0_gram316_right.bind (run row27034Orientation.signs 12 0x30949364906464b0b46090b6b964b4636340631061b06120))).map Grid.toRows)
private def box27034_0_gram318_run0 : Option (Grid 12) := box27034_0_gram318_run0Rows.map Grid.ofRows
private theorem box27034_0_gram318_run0_eq : (box27034_0_gram316_right.bind (run row27034Orientation.signs 12 0x30949364906464b0b46090b6b964b4636340631061b06120)) = box27034_0_gram318_run0 := by decide +kernel

private theorem box27034_0_gram318_run : box27034_0_gram316_right.bind (run row27034Orientation.signs 12 0x30949364906464b0b46090b6b964b4636340631061b06120) = box27034_0_gram318_run0 :=
  box27034_0_gram318_run0_eq

def box27034_0_gram318 : Tree 12 := .close 12 0x30949364906464b0b46090b6b964b4636340631061b06120
private theorem box27034_0_gram318_checked : box27034_0_gram318.checkToFrom row27034Orientation.signs (fun _ => false) box27034_0_gram316_right = true :=
  Tree.checkToFrom_close_eq box27034_0_gram318_run (by decide +kernel)

def box27034_0_gram316 : Tree 12 := .split 3 0xb430b130b310 0 6 (85065168438236) box27034_0_gram317 box27034_0_gram318
private theorem box27034_0_gram316_checked : box27034_0_gram316.checkToFrom row27034Orientation.signs (fun _ => false) box27034_0_gram315_left = true :=
  Tree.checkToFrom_split_eq box27034_0_gram316_run box27034_0_gram316_left_eq box27034_0_gram316_right_eq box27034_0_gram317_checked box27034_0_gram318_checked

private def box27034_0_gram319_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_0_gram315_right.bind (run row27034Orientation.signs 14 0x43214260324042b64231b460b4204210321042b621b0b260b430b130))).map Grid.toRows)
private def box27034_0_gram319_run0 : Option (Grid 12) := box27034_0_gram319_run0Rows.map Grid.ofRows
private theorem box27034_0_gram319_run0_eq : (box27034_0_gram315_right.bind (run row27034Orientation.signs 14 0x43214260324042b64231b460b4204210321042b621b0b260b430b130)) = box27034_0_gram319_run0 := by decide +kernel

private theorem box27034_0_gram319_run : box27034_0_gram315_right.bind (run row27034Orientation.signs 14 0x43214260324042b64231b460b4204210321042b621b0b260b430b130) = box27034_0_gram319_run0 :=
  box27034_0_gram319_run0_eq

def box27034_0_gram319 : Tree 12 := .close 14 0x43214260324042b64231b460b4204210321042b621b0b260b430b130
private theorem box27034_0_gram319_checked : box27034_0_gram319.checkToFrom row27034Orientation.signs (fun _ => false) box27034_0_gram315_right = true :=
  Tree.checkToFrom_close_eq box27034_0_gram319_run (by decide +kernel)

def box27034_0_gram315 : Tree 12 := .split 0 0x0 0 11 (132332135578759) box27034_0_gram316 box27034_0_gram319
private theorem box27034_0_gram315_checked : box27034_0_gram315.checkToFrom row27034Orientation.signs (fun _ => false) box27034_0_gram299_right = true :=
  Tree.checkToFrom_split_eq box27034_0_gram315_run box27034_0_gram315_left_eq box27034_0_gram315_right_eq box27034_0_gram316_checked box27034_0_gram319_checked

def box27034_0_gram299 : Tree 12 := .split 1 0x6120 4 6 (-156520458802562) box27034_0_gram300 box27034_0_gram315
private theorem box27034_0_gram299_checked : box27034_0_gram299.checkToFrom row27034Orientation.signs (fun _ => false) box27034_0_gram283_right = true :=
  Tree.checkToFrom_split_eq box27034_0_gram299_run box27034_0_gram299_left_eq box27034_0_gram299_right_eq box27034_0_gram300_checked box27034_0_gram315_checked

def box27034_0_gram283 : Tree 12 := .split 0 0x0 0 6 (61246738316794) box27034_0_gram284 box27034_0_gram299
private theorem box27034_0_gram283_checked : box27034_0_gram283.checkToFrom row27034Orientation.signs (fun _ => false) box27034_0_gram282_left = true :=
  Tree.checkToFrom_split_eq box27034_0_gram283_run box27034_0_gram283_left_eq box27034_0_gram283_right_eq box27034_0_gram284_checked box27034_0_gram299_checked

private def box27034_0_gram320_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_0_gram282_right.bind (run row27034Orientation.signs 5 0x80b350b3b430b120b310))).map Grid.toRows)
private def box27034_0_gram320_run0 : Option (Grid 12) := box27034_0_gram320_run0Rows.map Grid.ofRows
private theorem box27034_0_gram320_run0_eq : (box27034_0_gram282_right.bind (run row27034Orientation.signs 5 0x80b350b3b430b120b310)) = box27034_0_gram320_run0 := by decide +kernel

private theorem box27034_0_gram320_run : box27034_0_gram282_right.bind (run row27034Orientation.signs 5 0x80b350b3b430b120b310) = box27034_0_gram320_run0 :=
  box27034_0_gram320_run0_eq

private def box27034_0_gram320_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_0_gram320_run0 0 0 0 6 (61246738316794) false).map Grid.toRows)
private def box27034_0_gram320_left : Option (Grid 12) := box27034_0_gram320_leftRows.map Grid.ofRows
private theorem box27034_0_gram320_left_eq : splitChild? row27034Orientation.signs box27034_0_gram320_run0 0 0 0 6 (61246738316794) false = box27034_0_gram320_left := by decide +kernel

private def box27034_0_gram320_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_0_gram320_run0 0 0 0 6 (61246738316794) true).map Grid.toRows)
private def box27034_0_gram320_right : Option (Grid 12) := box27034_0_gram320_rightRows.map Grid.ofRows
private theorem box27034_0_gram320_right_eq : splitChild? row27034Orientation.signs box27034_0_gram320_run0 0 0 0 6 (61246738316794) true = box27034_0_gram320_right := by decide +kernel

private def box27034_0_gram321_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_0_gram320_left.bind (run row27034Orientation.signs 7 0x843080b686b063b0b26042606140))).map Grid.toRows)
private def box27034_0_gram321_run0 : Option (Grid 12) := box27034_0_gram321_run0Rows.map Grid.ofRows
private theorem box27034_0_gram321_run0_eq : (box27034_0_gram320_left.bind (run row27034Orientation.signs 7 0x843080b686b063b0b26042606140)) = box27034_0_gram321_run0 := by decide +kernel

private theorem box27034_0_gram321_run : box27034_0_gram320_left.bind (run row27034Orientation.signs 7 0x843080b686b063b0b26042606140) = box27034_0_gram321_run0 :=
  box27034_0_gram321_run0_eq

private def box27034_0_gram321_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_0_gram321_run0 0 0 4 6 (-156520458802562) false).map Grid.toRows)
private def box27034_0_gram321_left : Option (Grid 12) := box27034_0_gram321_leftRows.map Grid.ofRows
private theorem box27034_0_gram321_left_eq : splitChild? row27034Orientation.signs box27034_0_gram321_run0 0 0 4 6 (-156520458802562) false = box27034_0_gram321_left := by decide +kernel

private def box27034_0_gram321_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_0_gram321_run0 0 0 4 6 (-156520458802562) true).map Grid.toRows)
private def box27034_0_gram321_right : Option (Grid 12) := box27034_0_gram321_rightRows.map Grid.ofRows
private theorem box27034_0_gram321_right_eq : splitChild? row27034Orientation.signs box27034_0_gram321_run0 0 0 4 6 (-156520458802562) true = box27034_0_gram321_right := by decide +kernel

private def box27034_0_gram322_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_0_gram321_left.bind (run row27034Orientation.signs 3 0xb16561806140))).map Grid.toRows)
private def box27034_0_gram322_run0 : Option (Grid 12) := box27034_0_gram322_run0Rows.map Grid.ofRows
private theorem box27034_0_gram322_run0_eq : (box27034_0_gram321_left.bind (run row27034Orientation.signs 3 0xb16561806140)) = box27034_0_gram322_run0 := by decide +kernel

private theorem box27034_0_gram322_run : box27034_0_gram321_left.bind (run row27034Orientation.signs 3 0xb16561806140) = box27034_0_gram322_run0 :=
  box27034_0_gram322_run0_eq

private def box27034_0_gram322_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_0_gram322_run0 0 0 0 11 (180215591223217) false).map Grid.toRows)
private def box27034_0_gram322_left : Option (Grid 12) := box27034_0_gram322_leftRows.map Grid.ofRows
private theorem box27034_0_gram322_left_eq : splitChild? row27034Orientation.signs box27034_0_gram322_run0 0 0 0 11 (180215591223217) false = box27034_0_gram322_left := by decide +kernel

private def box27034_0_gram322_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_0_gram322_run0 0 0 0 11 (180215591223217) true).map Grid.toRows)
private def box27034_0_gram322_right : Option (Grid 12) := box27034_0_gram322_rightRows.map Grid.ofRows
private theorem box27034_0_gram322_right_eq : splitChild? row27034Orientation.signs box27034_0_gram322_run0 0 0 0 11 (180215591223217) true = box27034_0_gram322_right := by decide +kernel

private def box27034_0_gram323_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_0_gram322_left.bind (run row27034Orientation.signs 30 0x324032103241214042303210324142312140321042b6423121b0b140b42042b6b420321042b6423121b0b420321042b6b165423165b021b0b260b430))).map Grid.toRows)
private def box27034_0_gram323_run0 : Option (Grid 12) := box27034_0_gram323_run0Rows.map Grid.ofRows
private theorem box27034_0_gram323_run0_eq : (box27034_0_gram322_left.bind (run row27034Orientation.signs 30 0x324032103241214042303210324142312140321042b6423121b0b140b42042b6b420321042b6423121b0b420321042b6b165423165b021b0b260b430)) = box27034_0_gram323_run0 := by decide +kernel

private theorem box27034_0_gram323_run : box27034_0_gram322_left.bind (run row27034Orientation.signs 30 0x324032103241214042303210324142312140321042b6423121b0b140b42042b6b420321042b6423121b0b420321042b6b165423165b021b0b260b430) = box27034_0_gram323_run0 :=
  box27034_0_gram323_run0_eq

def box27034_0_gram323 : Tree 12 := .close 30 0x324032103241214042303210324142312140321042b6423121b0b140b42042b6b420321042b6423121b0b420321042b6b165423165b021b0b260b430
private theorem box27034_0_gram323_checked : box27034_0_gram323.checkToFrom row27034Orientation.signs (fun _ => false) box27034_0_gram322_left = true :=
  Tree.checkToFrom_close_eq box27034_0_gram323_run (by decide +kernel)

private def box27034_0_gram324_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_0_gram322_right.bind (run row27034Orientation.signs 5 0x8064804386b084b0b430))).map Grid.toRows)
private def box27034_0_gram324_run0 : Option (Grid 12) := box27034_0_gram324_run0Rows.map Grid.ofRows
private theorem box27034_0_gram324_run0_eq : (box27034_0_gram322_right.bind (run row27034Orientation.signs 5 0x8064804386b084b0b430)) = box27034_0_gram324_run0 := by decide +kernel

private theorem box27034_0_gram324_run : box27034_0_gram322_right.bind (run row27034Orientation.signs 5 0x8064804386b084b0b430) = box27034_0_gram324_run0 :=
  box27034_0_gram324_run0_eq

def box27034_0_gram324 : Tree 12 := .close 5 0x8064804386b084b0b430
private theorem box27034_0_gram324_checked : box27034_0_gram324.checkToFrom row27034Orientation.signs (fun _ => false) box27034_0_gram322_right = true :=
  Tree.checkToFrom_close_eq box27034_0_gram324_run (by decide +kernel)

def box27034_0_gram322 : Tree 12 := .split 3 0xb16561806140 0 11 (180215591223217) box27034_0_gram323 box27034_0_gram324
private theorem box27034_0_gram322_checked : box27034_0_gram322.checkToFrom row27034Orientation.signs (fun _ => false) box27034_0_gram321_left = true :=
  Tree.checkToFrom_split_eq box27034_0_gram322_run box27034_0_gram322_left_eq box27034_0_gram322_right_eq box27034_0_gram323_checked box27034_0_gram324_checked

private def box27034_0_gram325_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_0_gram321_right.bind (run row27034Orientation.signs 16 0x6483864384606340631084b680b661438640b420631084b642b6614386406340))).map Grid.toRows)
private def box27034_0_gram325_run0 : Option (Grid 12) := box27034_0_gram325_run0Rows.map Grid.ofRows
private theorem box27034_0_gram325_run0_eq : (box27034_0_gram321_right.bind (run row27034Orientation.signs 16 0x6483864384606340631084b680b661438640b420631084b642b6614386406340)) = box27034_0_gram325_run0 := by decide +kernel

private theorem box27034_0_gram325_run : box27034_0_gram321_right.bind (run row27034Orientation.signs 16 0x6483864384606340631084b680b661438640b420631084b642b6614386406340) = box27034_0_gram325_run0 :=
  box27034_0_gram325_run0_eq

def box27034_0_gram325 : Tree 12 := .close 16 0x6483864384606340631084b680b661438640b420631084b642b6614386406340
private theorem box27034_0_gram325_checked : box27034_0_gram325.checkToFrom row27034Orientation.signs (fun _ => false) box27034_0_gram321_right = true :=
  Tree.checkToFrom_close_eq box27034_0_gram325_run (by decide +kernel)

def box27034_0_gram321 : Tree 12 := .split 7 0x843080b686b063b0b26042606140 4 6 (-156520458802562) box27034_0_gram322 box27034_0_gram325
private theorem box27034_0_gram321_checked : box27034_0_gram321.checkToFrom row27034Orientation.signs (fun _ => false) box27034_0_gram320_left = true :=
  Tree.checkToFrom_split_eq box27034_0_gram321_run box27034_0_gram321_left_eq box27034_0_gram321_right_eq box27034_0_gram322_checked box27034_0_gram325_checked

private theorem box27034_0_gram326_run : box27034_0_gram320_right.bind (run row27034Orientation.signs 0 0x0) = box27034_0_gram320_right :=
  run_from_zero row27034Orientation.signs 0 box27034_0_gram320_right

private def box27034_0_gram326_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_0_gram320_right 0 0 4 6 (-156520458802562) false).map Grid.toRows)
private def box27034_0_gram326_left : Option (Grid 12) := box27034_0_gram326_leftRows.map Grid.ofRows
private theorem box27034_0_gram326_left_eq : splitChild? row27034Orientation.signs box27034_0_gram320_right 0 0 4 6 (-156520458802562) false = box27034_0_gram326_left := by decide +kernel

private def box27034_0_gram326_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_0_gram320_right 0 0 4 6 (-156520458802562) true).map Grid.toRows)
private def box27034_0_gram326_right : Option (Grid 12) := box27034_0_gram326_rightRows.map Grid.ofRows
private theorem box27034_0_gram326_right_eq : splitChild? row27034Orientation.signs box27034_0_gram320_right 0 0 4 6 (-156520458802562) true = box27034_0_gram326_right := by decide +kernel

private def box27034_0_gram327_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_0_gram326_left.bind (run row27034Orientation.signs 1 0x4260))).map Grid.toRows)
private def box27034_0_gram327_run0 : Option (Grid 12) := box27034_0_gram327_run0Rows.map Grid.ofRows
private theorem box27034_0_gram327_run0_eq : (box27034_0_gram326_left.bind (run row27034Orientation.signs 1 0x4260)) = box27034_0_gram327_run0 := by decide +kernel

private theorem box27034_0_gram327_run : box27034_0_gram326_left.bind (run row27034Orientation.signs 1 0x4260) = box27034_0_gram327_run0 :=
  box27034_0_gram327_run0_eq

private def box27034_0_gram327_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_0_gram327_run0 0 0 0 11 (180215591223217) false).map Grid.toRows)
private def box27034_0_gram327_left : Option (Grid 12) := box27034_0_gram327_leftRows.map Grid.ofRows
private theorem box27034_0_gram327_left_eq : splitChild? row27034Orientation.signs box27034_0_gram327_run0 0 0 0 11 (180215591223217) false = box27034_0_gram327_left := by decide +kernel

private def box27034_0_gram327_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_0_gram327_run0 0 0 0 11 (180215591223217) true).map Grid.toRows)
private def box27034_0_gram327_right : Option (Grid 12) := box27034_0_gram327_rightRows.map Grid.ofRows
private theorem box27034_0_gram327_right_eq : splitChild? row27034Orientation.signs box27034_0_gram327_run0 0 0 0 11 (180215591223217) true = box27034_0_gram327_right := by decide +kernel

private def box27034_0_gram328_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_0_gram327_left.bind (run row27034Orientation.signs 2 0xb430b130))).map Grid.toRows)
private def box27034_0_gram328_run0 : Option (Grid 12) := box27034_0_gram328_run0Rows.map Grid.ofRows
private theorem box27034_0_gram328_run0_eq : (box27034_0_gram327_left.bind (run row27034Orientation.signs 2 0xb430b130)) = box27034_0_gram328_run0 := by decide +kernel

private theorem box27034_0_gram328_run : box27034_0_gram327_left.bind (run row27034Orientation.signs 2 0xb430b130) = box27034_0_gram328_run0 :=
  box27034_0_gram328_run0_eq

private def box27034_0_gram328_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_0_gram328_run0 0 0 0 6 (85065168438236) false).map Grid.toRows)
private def box27034_0_gram328_left : Option (Grid 12) := box27034_0_gram328_leftRows.map Grid.ofRows
private theorem box27034_0_gram328_left_eq : splitChild? row27034Orientation.signs box27034_0_gram328_run0 0 0 0 6 (85065168438236) false = box27034_0_gram328_left := by decide +kernel

private def box27034_0_gram328_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_0_gram328_run0 0 0 0 6 (85065168438236) true).map Grid.toRows)
private def box27034_0_gram328_right : Option (Grid 12) := box27034_0_gram328_rightRows.map Grid.ofRows
private theorem box27034_0_gram328_right_eq : splitChild? row27034Orientation.signs box27034_0_gram328_run0 0 0 0 6 (85065168438236) true = box27034_0_gram328_right := by decide +kernel

private def box27034_0_gram329_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_0_gram328_left.bind (run row27034Orientation.signs 18 0x42604230321042b6324142312140b42042b6423121b0b420b120321042b6423121b0b260))).map Grid.toRows)
private def box27034_0_gram329_run0 : Option (Grid 12) := box27034_0_gram329_run0Rows.map Grid.ofRows
private theorem box27034_0_gram329_run0_eq : (box27034_0_gram328_left.bind (run row27034Orientation.signs 18 0x42604230321042b6324142312140b42042b6423121b0b420b120321042b6423121b0b260)) = box27034_0_gram329_run0 := by decide +kernel

private theorem box27034_0_gram329_run : box27034_0_gram328_left.bind (run row27034Orientation.signs 18 0x42604230321042b6324142312140b42042b6423121b0b420b120321042b6423121b0b260) = box27034_0_gram329_run0 :=
  box27034_0_gram329_run0_eq

def box27034_0_gram329 : Tree 12 := .close 18 0x42604230321042b6324142312140b42042b6423121b0b420b120321042b6423121b0b260
private theorem box27034_0_gram329_checked : box27034_0_gram329.checkToFrom row27034Orientation.signs (fun _ => false) box27034_0_gram328_left = true :=
  Tree.checkToFrom_close_eq box27034_0_gram329_run (by decide +kernel)

private def box27034_0_gram330_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_0_gram328_right.bind (run row27034Orientation.signs 8 0xb4104231321042b621b0b260b1606120))).map Grid.toRows)
private def box27034_0_gram330_run0 : Option (Grid 12) := box27034_0_gram330_run0Rows.map Grid.ofRows
private theorem box27034_0_gram330_run0_eq : (box27034_0_gram328_right.bind (run row27034Orientation.signs 8 0xb4104231321042b621b0b260b1606120)) = box27034_0_gram330_run0 := by decide +kernel

private theorem box27034_0_gram330_run : box27034_0_gram328_right.bind (run row27034Orientation.signs 8 0xb4104231321042b621b0b260b1606120) = box27034_0_gram330_run0 :=
  box27034_0_gram330_run0_eq

private def box27034_0_gram330_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_0_gram330_run0 0 0 4 6 (-180338888924004) false).map Grid.toRows)
private def box27034_0_gram330_left : Option (Grid 12) := box27034_0_gram330_leftRows.map Grid.ofRows
private theorem box27034_0_gram330_left_eq : splitChild? row27034Orientation.signs box27034_0_gram330_run0 0 0 4 6 (-180338888924004) false = box27034_0_gram330_left := by decide +kernel

private def box27034_0_gram330_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_0_gram330_run0 0 0 4 6 (-180338888924004) true).map Grid.toRows)
private def box27034_0_gram330_right : Option (Grid 12) := box27034_0_gram330_rightRows.map Grid.ofRows
private theorem box27034_0_gram330_right_eq : splitChild? row27034Orientation.signs box27034_0_gram330_run0 0 0 4 6 (-180338888924004) true = box27034_0_gram330_right := by decide +kernel

private def box27034_0_gram331_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_0_gram330_left.bind (run row27034Orientation.signs 4 0x642042b6b4964260))).map Grid.toRows)
private def box27034_0_gram331_run0 : Option (Grid 12) := box27034_0_gram331_run0Rows.map Grid.ofRows
private theorem box27034_0_gram331_run0_eq : (box27034_0_gram330_left.bind (run row27034Orientation.signs 4 0x642042b6b4964260)) = box27034_0_gram331_run0 := by decide +kernel

private theorem box27034_0_gram331_run : box27034_0_gram330_left.bind (run row27034Orientation.signs 4 0x642042b6b4964260) = box27034_0_gram331_run0 :=
  box27034_0_gram331_run0_eq

def box27034_0_gram331 : Tree 12 := .close 4 0x642042b6b4964260
private theorem box27034_0_gram331_checked : box27034_0_gram331.checkToFrom row27034Orientation.signs (fun _ => false) box27034_0_gram330_left = true :=
  Tree.checkToFrom_close_eq box27034_0_gram331_run (by decide +kernel)

private def box27034_0_gram332_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_0_gram330_right.bind (run row27034Orientation.signs 3 0xb462b4604260))).map Grid.toRows)
private def box27034_0_gram332_run0 : Option (Grid 12) := box27034_0_gram332_run0Rows.map Grid.ofRows
private theorem box27034_0_gram332_run0_eq : (box27034_0_gram330_right.bind (run row27034Orientation.signs 3 0xb462b4604260)) = box27034_0_gram332_run0 := by decide +kernel

private theorem box27034_0_gram332_run : box27034_0_gram330_right.bind (run row27034Orientation.signs 3 0xb462b4604260) = box27034_0_gram332_run0 :=
  box27034_0_gram332_run0_eq

def box27034_0_gram332 : Tree 12 := .close 3 0xb462b4604260
private theorem box27034_0_gram332_checked : box27034_0_gram332.checkToFrom row27034Orientation.signs (fun _ => false) box27034_0_gram330_right = true :=
  Tree.checkToFrom_close_eq box27034_0_gram332_run (by decide +kernel)

def box27034_0_gram330 : Tree 12 := .split 8 0xb4104231321042b621b0b260b1606120 4 6 (-180338888924004) box27034_0_gram331 box27034_0_gram332
private theorem box27034_0_gram330_checked : box27034_0_gram330.checkToFrom row27034Orientation.signs (fun _ => false) box27034_0_gram328_right = true :=
  Tree.checkToFrom_split_eq box27034_0_gram330_run box27034_0_gram330_left_eq box27034_0_gram330_right_eq box27034_0_gram331_checked box27034_0_gram332_checked

def box27034_0_gram328 : Tree 12 := .split 2 0xb430b130 0 6 (85065168438236) box27034_0_gram329 box27034_0_gram330
private theorem box27034_0_gram328_checked : box27034_0_gram328.checkToFrom row27034Orientation.signs (fun _ => false) box27034_0_gram327_left = true :=
  Tree.checkToFrom_split_eq box27034_0_gram328_run box27034_0_gram328_left_eq box27034_0_gram328_right_eq box27034_0_gram329_checked box27034_0_gram330_checked

private def box27034_0_gram333_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_0_gram327_right.bind (run row27034Orientation.signs 17 0x328082403240321082b642b68043b431423186b084b021b0b180b260b430b130b310))).map Grid.toRows)
private def box27034_0_gram333_run0 : Option (Grid 12) := box27034_0_gram333_run0Rows.map Grid.ofRows
private theorem box27034_0_gram333_run0_eq : (box27034_0_gram327_right.bind (run row27034Orientation.signs 17 0x328082403240321082b642b68043b431423186b084b021b0b180b260b430b130b310)) = box27034_0_gram333_run0 := by decide +kernel

private theorem box27034_0_gram333_run : box27034_0_gram327_right.bind (run row27034Orientation.signs 17 0x328082403240321082b642b68043b431423186b084b021b0b180b260b430b130b310) = box27034_0_gram333_run0 :=
  box27034_0_gram333_run0_eq

def box27034_0_gram333 : Tree 12 := .close 17 0x328082403240321082b642b68043b431423186b084b021b0b180b260b430b130b310
private theorem box27034_0_gram333_checked : box27034_0_gram333.checkToFrom row27034Orientation.signs (fun _ => false) box27034_0_gram327_right = true :=
  Tree.checkToFrom_close_eq box27034_0_gram333_run (by decide +kernel)

def box27034_0_gram327 : Tree 12 := .split 1 0x4260 0 11 (180215591223217) box27034_0_gram328 box27034_0_gram333
private theorem box27034_0_gram327_checked : box27034_0_gram327.checkToFrom row27034Orientation.signs (fun _ => false) box27034_0_gram326_left = true :=
  Tree.checkToFrom_split_eq box27034_0_gram327_run box27034_0_gram327_left_eq box27034_0_gram327_right_eq box27034_0_gram328_checked box27034_0_gram333_checked

private theorem box27034_0_gram334_run : box27034_0_gram326_right.bind (run row27034Orientation.signs 0 0x0) = box27034_0_gram326_right :=
  run_from_zero row27034Orientation.signs 0 box27034_0_gram326_right

private def box27034_0_gram334_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_0_gram326_right 0 0 0 11 (180215591223217) false).map Grid.toRows)
private def box27034_0_gram334_left : Option (Grid 12) := box27034_0_gram334_leftRows.map Grid.ofRows
private theorem box27034_0_gram334_left_eq : splitChild? row27034Orientation.signs box27034_0_gram326_right 0 0 0 11 (180215591223217) false = box27034_0_gram334_left := by decide +kernel

private def box27034_0_gram334_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_0_gram326_right 0 0 0 11 (180215591223217) true).map Grid.toRows)
private def box27034_0_gram334_right : Option (Grid 12) := box27034_0_gram334_rightRows.map Grid.ofRows
private theorem box27034_0_gram334_right_eq : splitChild? row27034Orientation.signs box27034_0_gram326_right 0 0 0 11 (180215591223217) true = box27034_0_gram334_right := by decide +kernel

private def box27034_0_gram335_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_0_gram334_left.bind (run row27034Orientation.signs 25 0x642042b660b5b45360425041423121b0546065405410b2104210321042b650b665b321b0b14063b454b365b0b460b260b310))).map Grid.toRows)
private def box27034_0_gram335_run0 : Option (Grid 12) := box27034_0_gram335_run0Rows.map Grid.ofRows
private theorem box27034_0_gram335_run0_eq : (box27034_0_gram334_left.bind (run row27034Orientation.signs 25 0x642042b660b5b45360425041423121b0546065405410b2104210321042b650b665b321b0b14063b454b365b0b460b260b310)) = box27034_0_gram335_run0 := by decide +kernel

private theorem box27034_0_gram335_run : box27034_0_gram334_left.bind (run row27034Orientation.signs 25 0x642042b660b5b45360425041423121b0546065405410b2104210321042b650b665b321b0b14063b454b365b0b460b260b310) = box27034_0_gram335_run0 :=
  box27034_0_gram335_run0_eq

def box27034_0_gram335 : Tree 12 := .close 25 0x642042b660b5b45360425041423121b0546065405410b2104210321042b650b665b321b0b14063b454b365b0b460b260b310
private theorem box27034_0_gram335_checked : box27034_0_gram335.checkToFrom row27034Orientation.signs (fun _ => false) box27034_0_gram334_left = true :=
  Tree.checkToFrom_close_eq box27034_0_gram335_run (by decide +kernel)

private def box27034_0_gram336_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_0_gram334_right.bind (run row27034Orientation.signs 11 0x312032b663b4b364b43163b0b180b260b430b130b310))).map Grid.toRows)
private def box27034_0_gram336_run0 : Option (Grid 12) := box27034_0_gram336_run0Rows.map Grid.ofRows
private theorem box27034_0_gram336_run0_eq : (box27034_0_gram334_right.bind (run row27034Orientation.signs 11 0x312032b663b4b364b43163b0b180b260b430b130b310)) = box27034_0_gram336_run0 := by decide +kernel

private theorem box27034_0_gram336_run : box27034_0_gram334_right.bind (run row27034Orientation.signs 11 0x312032b663b4b364b43163b0b180b260b430b130b310) = box27034_0_gram336_run0 :=
  box27034_0_gram336_run0_eq

def box27034_0_gram336 : Tree 12 := .close 11 0x312032b663b4b364b43163b0b180b260b430b130b310
private theorem box27034_0_gram336_checked : box27034_0_gram336.checkToFrom row27034Orientation.signs (fun _ => false) box27034_0_gram334_right = true :=
  Tree.checkToFrom_close_eq box27034_0_gram336_run (by decide +kernel)

def box27034_0_gram334 : Tree 12 := .split 0 0x0 0 11 (180215591223217) box27034_0_gram335 box27034_0_gram336
private theorem box27034_0_gram334_checked : box27034_0_gram334.checkToFrom row27034Orientation.signs (fun _ => false) box27034_0_gram326_right = true :=
  Tree.checkToFrom_split_eq box27034_0_gram334_run box27034_0_gram334_left_eq box27034_0_gram334_right_eq box27034_0_gram335_checked box27034_0_gram336_checked

def box27034_0_gram326 : Tree 12 := .split 0 0x0 4 6 (-156520458802562) box27034_0_gram327 box27034_0_gram334
private theorem box27034_0_gram326_checked : box27034_0_gram326.checkToFrom row27034Orientation.signs (fun _ => false) box27034_0_gram320_right = true :=
  Tree.checkToFrom_split_eq box27034_0_gram326_run box27034_0_gram326_left_eq box27034_0_gram326_right_eq box27034_0_gram327_checked box27034_0_gram334_checked

def box27034_0_gram320 : Tree 12 := .split 5 0x80b350b3b430b120b310 0 6 (61246738316794) box27034_0_gram321 box27034_0_gram326
private theorem box27034_0_gram320_checked : box27034_0_gram320.checkToFrom row27034Orientation.signs (fun _ => false) box27034_0_gram282_right = true :=
  Tree.checkToFrom_split_eq box27034_0_gram320_run box27034_0_gram320_left_eq box27034_0_gram320_right_eq box27034_0_gram321_checked box27034_0_gram326_checked

def box27034_0_gram282 : Tree 12 := .split 1 0x6394 0 11 (156273863400988) box27034_0_gram283 box27034_0_gram320
private theorem box27034_0_gram282_checked : box27034_0_gram282.checkToFrom row27034Orientation.signs (fun _ => false) box27034_0_gram281_left = true :=
  Tree.checkToFrom_split_eq box27034_0_gram282_run box27034_0_gram282_left_eq box27034_0_gram282_right_eq box27034_0_gram283_checked box27034_0_gram320_checked

private theorem box27034_0_gram337_run : box27034_0_gram281_right.bind (run row27034Orientation.signs 0 0x0) = box27034_0_gram281_right :=
  run_from_zero row27034Orientation.signs 0 box27034_0_gram281_right

private def box27034_0_gram337_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_0_gram281_right 0 0 0 11 (156273863400988) false).map Grid.toRows)
private def box27034_0_gram337_left : Option (Grid 12) := box27034_0_gram337_leftRows.map Grid.ofRows
private theorem box27034_0_gram337_left_eq : splitChild? row27034Orientation.signs box27034_0_gram281_right 0 0 0 11 (156273863400988) false = box27034_0_gram337_left := by decide +kernel

private def box27034_0_gram337_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_0_gram281_right 0 0 0 11 (156273863400988) true).map Grid.toRows)
private def box27034_0_gram337_right : Option (Grid 12) := box27034_0_gram337_rightRows.map Grid.ofRows
private theorem box27034_0_gram337_right_eq : splitChild? row27034Orientation.signs box27034_0_gram281_right 0 0 0 11 (156273863400988) true = box27034_0_gram337_right := by decide +kernel

private def box27034_0_gram338_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_0_gram337_left.bind (run row27034Orientation.signs 2 0xb430b310))).map Grid.toRows)
private def box27034_0_gram338_run0 : Option (Grid 12) := box27034_0_gram338_run0Rows.map Grid.ofRows
private theorem box27034_0_gram338_run0_eq : (box27034_0_gram337_left.bind (run row27034Orientation.signs 2 0xb430b310)) = box27034_0_gram338_run0 := by decide +kernel

private theorem box27034_0_gram338_run : box27034_0_gram337_left.bind (run row27034Orientation.signs 2 0xb430b310) = box27034_0_gram338_run0 :=
  box27034_0_gram338_run0_eq

private def box27034_0_gram338_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_0_gram338_run0 0 0 0 6 (61246738316794) false).map Grid.toRows)
private def box27034_0_gram338_left : Option (Grid 12) := box27034_0_gram338_leftRows.map Grid.ofRows
private theorem box27034_0_gram338_left_eq : splitChild? row27034Orientation.signs box27034_0_gram338_run0 0 0 0 6 (61246738316794) false = box27034_0_gram338_left := by decide +kernel

private def box27034_0_gram338_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_0_gram338_run0 0 0 0 6 (61246738316794) true).map Grid.toRows)
private def box27034_0_gram338_right : Option (Grid 12) := box27034_0_gram338_rightRows.map Grid.ofRows
private theorem box27034_0_gram338_right_eq : splitChild? row27034Orientation.signs box27034_0_gram338_run0 0 0 0 6 (61246738316794) true = box27034_0_gram338_right := by decide +kernel

private def box27034_0_gram339_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_0_gram338_left.bind (run row27034Orientation.signs 15 0xb041b460b1606140b42042b6b463614363406310614361b0b26063406320))).map Grid.toRows)
private def box27034_0_gram339_run0 : Option (Grid 12) := box27034_0_gram339_run0Rows.map Grid.ofRows
private theorem box27034_0_gram339_run0_eq : (box27034_0_gram338_left.bind (run row27034Orientation.signs 15 0xb041b460b1606140b42042b6b463614363406310614361b0b26063406320)) = box27034_0_gram339_run0 := by decide +kernel

private theorem box27034_0_gram339_run : box27034_0_gram338_left.bind (run row27034Orientation.signs 15 0xb041b460b1606140b42042b6b463614363406310614361b0b26063406320) = box27034_0_gram339_run0 :=
  box27034_0_gram339_run0_eq

def box27034_0_gram339 : Tree 12 := .close 15 0xb041b460b1606140b42042b6b463614363406310614361b0b26063406320
private theorem box27034_0_gram339_checked : box27034_0_gram339.checkToFrom row27034Orientation.signs (fun _ => false) box27034_0_gram338_left = true :=
  Tree.checkToFrom_close_eq box27034_0_gram339_run (by decide +kernel)

private def box27034_0_gram340_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_0_gram338_right.bind (run row27034Orientation.signs 11 0x6043634164316140631061b0b1406143b46063406320))).map Grid.toRows)
private def box27034_0_gram340_run0 : Option (Grid 12) := box27034_0_gram340_run0Rows.map Grid.ofRows
private theorem box27034_0_gram340_run0_eq : (box27034_0_gram338_right.bind (run row27034Orientation.signs 11 0x6043634164316140631061b0b1406143b46063406320)) = box27034_0_gram340_run0 := by decide +kernel

private theorem box27034_0_gram340_run : box27034_0_gram338_right.bind (run row27034Orientation.signs 11 0x6043634164316140631061b0b1406143b46063406320) = box27034_0_gram340_run0 :=
  box27034_0_gram340_run0_eq

def box27034_0_gram340 : Tree 12 := .close 11 0x6043634164316140631061b0b1406143b46063406320
private theorem box27034_0_gram340_checked : box27034_0_gram340.checkToFrom row27034Orientation.signs (fun _ => false) box27034_0_gram338_right = true :=
  Tree.checkToFrom_close_eq box27034_0_gram340_run (by decide +kernel)

def box27034_0_gram338 : Tree 12 := .split 2 0xb430b310 0 6 (61246738316794) box27034_0_gram339 box27034_0_gram340
private theorem box27034_0_gram338_checked : box27034_0_gram338.checkToFrom row27034Orientation.signs (fun _ => false) box27034_0_gram337_left = true :=
  Tree.checkToFrom_split_eq box27034_0_gram338_run box27034_0_gram338_left_eq box27034_0_gram338_right_eq box27034_0_gram339_checked box27034_0_gram340_checked

private def box27034_0_gram341_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_0_gram337_right.bind (run row27034Orientation.signs 6 0x8430b31080b3b430b120b310))).map Grid.toRows)
private def box27034_0_gram341_run0 : Option (Grid 12) := box27034_0_gram341_run0Rows.map Grid.ofRows
private theorem box27034_0_gram341_run0_eq : (box27034_0_gram337_right.bind (run row27034Orientation.signs 6 0x8430b31080b3b430b120b310)) = box27034_0_gram341_run0 := by decide +kernel

private theorem box27034_0_gram341_run : box27034_0_gram337_right.bind (run row27034Orientation.signs 6 0x8430b31080b3b430b120b310) = box27034_0_gram341_run0 :=
  box27034_0_gram341_run0_eq

private def box27034_0_gram341_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_0_gram341_run0 0 0 0 6 (61246738316794) false).map Grid.toRows)
private def box27034_0_gram341_left : Option (Grid 12) := box27034_0_gram341_leftRows.map Grid.ofRows
private theorem box27034_0_gram341_left_eq : splitChild? row27034Orientation.signs box27034_0_gram341_run0 0 0 0 6 (61246738316794) false = box27034_0_gram341_left := by decide +kernel

private def box27034_0_gram341_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_0_gram341_run0 0 0 0 6 (61246738316794) true).map Grid.toRows)
private def box27034_0_gram341_right : Option (Grid 12) := box27034_0_gram341_rightRows.map Grid.ofRows
private theorem box27034_0_gram341_right_eq : splitChild? row27034Orientation.signs box27034_0_gram341_run0 0 0 0 6 (61246738316794) true = box27034_0_gram341_right := by decide +kernel

private def box27034_0_gram342_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_0_gram341_left.bind (run row27034Orientation.signs 8 0x6430631063b4b463614363b063406140))).map Grid.toRows)
private def box27034_0_gram342_run0 : Option (Grid 12) := box27034_0_gram342_run0Rows.map Grid.ofRows
private theorem box27034_0_gram342_run0_eq : (box27034_0_gram341_left.bind (run row27034Orientation.signs 8 0x6430631063b4b463614363b063406140)) = box27034_0_gram342_run0 := by decide +kernel

private theorem box27034_0_gram342_run : box27034_0_gram341_left.bind (run row27034Orientation.signs 8 0x6430631063b4b463614363b063406140) = box27034_0_gram342_run0 :=
  box27034_0_gram342_run0_eq

def box27034_0_gram342 : Tree 12 := .close 8 0x6430631063b4b463614363b063406140
private theorem box27034_0_gram342_checked : box27034_0_gram342.checkToFrom row27034Orientation.signs (fun _ => false) box27034_0_gram341_left = true :=
  Tree.checkToFrom_close_eq box27034_0_gram342_run (by decide +kernel)

private def box27034_0_gram343_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_0_gram341_right.bind (run row27034Orientation.signs 17 0x30b4b364b4636340631061436310614363b861b08640843080b6b143b46086406340))).map Grid.toRows)
private def box27034_0_gram343_run0 : Option (Grid 12) := box27034_0_gram343_run0Rows.map Grid.ofRows
private theorem box27034_0_gram343_run0_eq : (box27034_0_gram341_right.bind (run row27034Orientation.signs 17 0x30b4b364b4636340631061436310614363b861b08640843080b6b143b46086406340)) = box27034_0_gram343_run0 := by decide +kernel

private theorem box27034_0_gram343_run : box27034_0_gram341_right.bind (run row27034Orientation.signs 17 0x30b4b364b4636340631061436310614363b861b08640843080b6b143b46086406340) = box27034_0_gram343_run0 :=
  box27034_0_gram343_run0_eq

def box27034_0_gram343 : Tree 12 := .close 17 0x30b4b364b4636340631061436310614363b861b08640843080b6b143b46086406340
private theorem box27034_0_gram343_checked : box27034_0_gram343.checkToFrom row27034Orientation.signs (fun _ => false) box27034_0_gram341_right = true :=
  Tree.checkToFrom_close_eq box27034_0_gram343_run (by decide +kernel)

def box27034_0_gram341 : Tree 12 := .split 6 0x8430b31080b3b430b120b310 0 6 (61246738316794) box27034_0_gram342 box27034_0_gram343
private theorem box27034_0_gram341_checked : box27034_0_gram341.checkToFrom row27034Orientation.signs (fun _ => false) box27034_0_gram337_right = true :=
  Tree.checkToFrom_split_eq box27034_0_gram341_run box27034_0_gram341_left_eq box27034_0_gram341_right_eq box27034_0_gram342_checked box27034_0_gram343_checked

def box27034_0_gram337 : Tree 12 := .split 0 0x0 0 11 (156273863400988) box27034_0_gram338 box27034_0_gram341
private theorem box27034_0_gram337_checked : box27034_0_gram337.checkToFrom row27034Orientation.signs (fun _ => false) box27034_0_gram281_right = true :=
  Tree.checkToFrom_split_eq box27034_0_gram337_run box27034_0_gram337_left_eq box27034_0_gram337_right_eq box27034_0_gram338_checked box27034_0_gram341_checked

def box27034_0_gram281 : Tree 12 := .split 0 0x0 4 6 (-108883598559678) box27034_0_gram282 box27034_0_gram337
theorem box27034_0_gram281_checked : box27034_0_gram281.checkToFrom row27034Orientation.signs (fun _ => false) box27034_0_gram280_left = true :=
  Tree.checkToFrom_split_eq box27034_0_gram281_run box27034_0_gram281_left_eq box27034_0_gram281_right_eq box27034_0_gram282_checked box27034_0_gram337_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
