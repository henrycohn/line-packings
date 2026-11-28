module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26369Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26369Box13.Bounds

/-! # Gram checks for row 26369 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box26369_13_gram26_run : box26369_13_gram0_right.bind (run row26369Orientation.signs 0 0x0) = box26369_13_gram0_right :=
  run_from_zero row26369Orientation.signs 0 box26369_13_gram0_right

private def box26369_13_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_13_gram0_right 0 0 4 7 (-118321138968951) false).map Grid.toRows)
private def box26369_13_gram26_left : Option (Grid 12) := box26369_13_gram26_leftRows.map Grid.ofRows
private theorem box26369_13_gram26_left_eq : splitChild? row26369Orientation.signs box26369_13_gram0_right 0 0 4 7 (-118321138968951) false = box26369_13_gram26_left := by decide +kernel

private def box26369_13_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_13_gram0_right 0 0 4 7 (-118321138968951) true).map Grid.toRows)
private def box26369_13_gram26_right : Option (Grid 12) := box26369_13_gram26_rightRows.map Grid.ofRows
private theorem box26369_13_gram26_right_eq : splitChild? row26369Orientation.signs box26369_13_gram0_right 0 0 4 7 (-118321138968951) true = box26369_13_gram26_right := by decide +kernel

private theorem box26369_13_gram27_run : box26369_13_gram26_left.bind (run row26369Orientation.signs 0 0x0) = box26369_13_gram26_left :=
  run_from_zero row26369Orientation.signs 0 box26369_13_gram26_left

private def box26369_13_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_13_gram26_left 0 0 0 7 (163640562402261) false).map Grid.toRows)
private def box26369_13_gram27_left : Option (Grid 12) := box26369_13_gram27_leftRows.map Grid.ofRows
private theorem box26369_13_gram27_left_eq : splitChild? row26369Orientation.signs box26369_13_gram26_left 0 0 0 7 (163640562402261) false = box26369_13_gram27_left := by decide +kernel

private def box26369_13_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_13_gram26_left 0 0 0 7 (163640562402261) true).map Grid.toRows)
private def box26369_13_gram27_right : Option (Grid 12) := box26369_13_gram27_rightRows.map Grid.ofRows
private theorem box26369_13_gram27_right_eq : splitChild? row26369Orientation.signs box26369_13_gram26_left 0 0 0 7 (163640562402261) true = box26369_13_gram27_right := by decide +kernel

private theorem box26369_13_gram28_run : box26369_13_gram27_left.bind (run row26369Orientation.signs 0 0x0) = box26369_13_gram27_left :=
  run_from_zero row26369Orientation.signs 0 box26369_13_gram27_left

private def box26369_13_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_13_gram27_left 0 0 4 7 (-163640562402262) false).map Grid.toRows)
private def box26369_13_gram28_left : Option (Grid 12) := box26369_13_gram28_leftRows.map Grid.ofRows
private theorem box26369_13_gram28_left_eq : splitChild? row26369Orientation.signs box26369_13_gram27_left 0 0 4 7 (-163640562402262) false = box26369_13_gram28_left := by decide +kernel

private def box26369_13_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_13_gram27_left 0 0 4 7 (-163640562402262) true).map Grid.toRows)
private def box26369_13_gram28_right : Option (Grid 12) := box26369_13_gram28_rightRows.map Grid.ofRows
private theorem box26369_13_gram28_right_eq : splitChild? row26369Orientation.signs box26369_13_gram27_left 0 0 4 7 (-163640562402262) true = box26369_13_gram28_right := by decide +kernel

private def box26369_13_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_13_gram28_left.bind (run row26369Orientation.signs 5 0x71949184718484737340))).map Grid.toRows)
private def box26369_13_gram29_run0 : Option (Grid 12) := box26369_13_gram29_run0Rows.map Grid.ofRows
private theorem box26369_13_gram29_run0_eq : (box26369_13_gram28_left.bind (run row26369Orientation.signs 5 0x71949184718484737340)) = box26369_13_gram29_run0 := by decide +kernel

private theorem box26369_13_gram29_run : box26369_13_gram28_left.bind (run row26369Orientation.signs 5 0x71949184718484737340) = box26369_13_gram29_run0 :=
  box26369_13_gram29_run0_eq

def box26369_13_gram29 : Tree 12 := .close 5 0x71949184718484737340
private theorem box26369_13_gram29_checked : box26369_13_gram29.checkToFrom row26369Orientation.signs (fun _ => false) box26369_13_gram28_left = true :=
  Tree.checkToFrom_close_eq box26369_13_gram29_run (by decide +kernel)

private theorem box26369_13_gram30_run : box26369_13_gram28_right.bind (run row26369Orientation.signs 0 0x0) = box26369_13_gram28_right :=
  run_from_zero row26369Orientation.signs 0 box26369_13_gram28_right

private def box26369_13_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_13_gram28_right 0 0 0 7 (140980850685605) false).map Grid.toRows)
private def box26369_13_gram30_left : Option (Grid 12) := box26369_13_gram30_leftRows.map Grid.ofRows
private theorem box26369_13_gram30_left_eq : splitChild? row26369Orientation.signs box26369_13_gram28_right 0 0 0 7 (140980850685605) false = box26369_13_gram30_left := by decide +kernel

private def box26369_13_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_13_gram28_right 0 0 0 7 (140980850685605) true).map Grid.toRows)
private def box26369_13_gram30_right : Option (Grid 12) := box26369_13_gram30_rightRows.map Grid.ofRows
private theorem box26369_13_gram30_right_eq : splitChild? row26369Orientation.signs box26369_13_gram28_right 0 0 0 7 (140980850685605) true = box26369_13_gram30_right := by decide +kernel

private def box26369_13_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_13_gram30_left.bind (run row26369Orientation.signs 7 0x9072927442312130427032707340))).map Grid.toRows)
private def box26369_13_gram31_run0 : Option (Grid 12) := box26369_13_gram31_run0Rows.map Grid.ofRows
private theorem box26369_13_gram31_run0_eq : (box26369_13_gram30_left.bind (run row26369Orientation.signs 7 0x9072927442312130427032707340)) = box26369_13_gram31_run0 := by decide +kernel

private theorem box26369_13_gram31_run : box26369_13_gram30_left.bind (run row26369Orientation.signs 7 0x9072927442312130427032707340) = box26369_13_gram31_run0 :=
  box26369_13_gram31_run0_eq

private def box26369_13_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_13_gram31_run0 0 0 4 7 (-140980850685607) false).map Grid.toRows)
private def box26369_13_gram31_left : Option (Grid 12) := box26369_13_gram31_leftRows.map Grid.ofRows
private theorem box26369_13_gram31_left_eq : splitChild? row26369Orientation.signs box26369_13_gram31_run0 0 0 4 7 (-140980850685607) false = box26369_13_gram31_left := by decide +kernel

private def box26369_13_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_13_gram31_run0 0 0 4 7 (-140980850685607) true).map Grid.toRows)
private def box26369_13_gram31_right : Option (Grid 12) := box26369_13_gram31_rightRows.map Grid.ofRows
private theorem box26369_13_gram31_right_eq : splitChild? row26369Orientation.signs box26369_13_gram31_run0 0 0 4 7 (-140980850685607) true = box26369_13_gram31_right := by decide +kernel

private def box26369_13_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_13_gram31_left.bind (run row26369Orientation.signs 7 0x2094907490839273807342707340))).map Grid.toRows)
private def box26369_13_gram32_run0 : Option (Grid 12) := box26369_13_gram32_run0Rows.map Grid.ofRows
private theorem box26369_13_gram32_run0_eq : (box26369_13_gram31_left.bind (run row26369Orientation.signs 7 0x2094907490839273807342707340)) = box26369_13_gram32_run0 := by decide +kernel

private theorem box26369_13_gram32_run : box26369_13_gram31_left.bind (run row26369Orientation.signs 7 0x2094907490839273807342707340) = box26369_13_gram32_run0 :=
  box26369_13_gram32_run0_eq

def box26369_13_gram32 : Tree 12 := .close 7 0x2094907490839273807342707340
private theorem box26369_13_gram32_checked : box26369_13_gram32.checkToFrom row26369Orientation.signs (fun _ => false) box26369_13_gram31_left = true :=
  Tree.checkToFrom_close_eq box26369_13_gram32_run (by decide +kernel)

private def box26369_13_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_13_gram31_right.bind (run row26369Orientation.signs 4 0x7094907490838073))).map Grid.toRows)
private def box26369_13_gram33_run0 : Option (Grid 12) := box26369_13_gram33_run0Rows.map Grid.ofRows
private theorem box26369_13_gram33_run0_eq : (box26369_13_gram31_right.bind (run row26369Orientation.signs 4 0x7094907490838073)) = box26369_13_gram33_run0 := by decide +kernel

private theorem box26369_13_gram33_run : box26369_13_gram31_right.bind (run row26369Orientation.signs 4 0x7094907490838073) = box26369_13_gram33_run0 :=
  box26369_13_gram33_run0_eq

def box26369_13_gram33 : Tree 12 := .close 4 0x7094907490838073
private theorem box26369_13_gram33_checked : box26369_13_gram33.checkToFrom row26369Orientation.signs (fun _ => false) box26369_13_gram31_right = true :=
  Tree.checkToFrom_close_eq box26369_13_gram33_run (by decide +kernel)

def box26369_13_gram31 : Tree 12 := .split 7 0x9072927442312130427032707340 4 7 (-140980850685607) box26369_13_gram32 box26369_13_gram33
private theorem box26369_13_gram31_checked : box26369_13_gram31.checkToFrom row26369Orientation.signs (fun _ => false) box26369_13_gram30_left = true :=
  Tree.checkToFrom_split_eq box26369_13_gram31_run box26369_13_gram31_left_eq box26369_13_gram31_right_eq box26369_13_gram32_checked box26369_13_gram33_checked

private def box26369_13_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_13_gram30_right.bind (run row26369Orientation.signs 30 0x908390728072829392738297927442a0a074a497a9329274a3624260634063106072a4709287a087a876769482709640a38790838073427032707340))).map Grid.toRows)
private def box26369_13_gram34_run0 : Option (Grid 12) := box26369_13_gram34_run0Rows.map Grid.ofRows
private theorem box26369_13_gram34_run0_eq : (box26369_13_gram30_right.bind (run row26369Orientation.signs 30 0x908390728072829392738297927442a0a074a497a9329274a3624260634063106072a4709287a087a876769482709640a38790838073427032707340)) = box26369_13_gram34_run0 := by decide +kernel

private theorem box26369_13_gram34_run : box26369_13_gram30_right.bind (run row26369Orientation.signs 30 0x908390728072829392738297927442a0a074a497a9329274a3624260634063106072a4709287a087a876769482709640a38790838073427032707340) = box26369_13_gram34_run0 :=
  box26369_13_gram34_run0_eq

def box26369_13_gram34 : Tree 12 := .close 30 0x908390728072829392738297927442a0a074a497a9329274a3624260634063106072a4709287a087a876769482709640a38790838073427032707340
private theorem box26369_13_gram34_checked : box26369_13_gram34.checkToFrom row26369Orientation.signs (fun _ => false) box26369_13_gram30_right = true :=
  Tree.checkToFrom_close_eq box26369_13_gram34_run (by decide +kernel)

def box26369_13_gram30 : Tree 12 := .split 0 0x0 0 7 (140980850685605) box26369_13_gram31 box26369_13_gram34
private theorem box26369_13_gram30_checked : box26369_13_gram30.checkToFrom row26369Orientation.signs (fun _ => false) box26369_13_gram28_right = true :=
  Tree.checkToFrom_split_eq box26369_13_gram30_run box26369_13_gram30_left_eq box26369_13_gram30_right_eq box26369_13_gram31_checked box26369_13_gram34_checked

def box26369_13_gram28 : Tree 12 := .split 0 0x0 4 7 (-163640562402262) box26369_13_gram29 box26369_13_gram30
private theorem box26369_13_gram28_checked : box26369_13_gram28.checkToFrom row26369Orientation.signs (fun _ => false) box26369_13_gram27_left = true :=
  Tree.checkToFrom_split_eq box26369_13_gram28_run box26369_13_gram28_left_eq box26369_13_gram28_right_eq box26369_13_gram29_checked box26369_13_gram30_checked

private def box26369_13_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_13_gram27_right.bind (run row26369Orientation.signs 11 0x60727620607276206310607276949640908380747320))).map Grid.toRows)
private def box26369_13_gram35_run0 : Option (Grid 12) := box26369_13_gram35_run0Rows.map Grid.ofRows
private theorem box26369_13_gram35_run0_eq : (box26369_13_gram27_right.bind (run row26369Orientation.signs 11 0x60727620607276206310607276949640908380747320)) = box26369_13_gram35_run0 := by decide +kernel

private theorem box26369_13_gram35_run : box26369_13_gram27_right.bind (run row26369Orientation.signs 11 0x60727620607276206310607276949640908380747320) = box26369_13_gram35_run0 :=
  box26369_13_gram35_run0_eq

private def box26369_13_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_13_gram35_run0 0 0 4 7 (-163306046696983) false).map Grid.toRows)
private def box26369_13_gram35_left : Option (Grid 12) := box26369_13_gram35_leftRows.map Grid.ofRows
private theorem box26369_13_gram35_left_eq : splitChild? row26369Orientation.signs box26369_13_gram35_run0 0 0 4 7 (-163306046696983) false = box26369_13_gram35_left := by decide +kernel

private def box26369_13_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_13_gram35_run0 0 0 4 7 (-163306046696983) true).map Grid.toRows)
private def box26369_13_gram35_right : Option (Grid 12) := box26369_13_gram35_rightRows.map Grid.ofRows
private theorem box26369_13_gram35_right_eq : splitChild? row26369Orientation.signs box26369_13_gram35_run0 0 0 4 7 (-163306046696983) true = box26369_13_gram35_right := by decide +kernel

private def box26369_13_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_13_gram35_left.bind (run row26369Orientation.signs 8 0x98649683847386717640734063407140))).map Grid.toRows)
private def box26369_13_gram36_run0 : Option (Grid 12) := box26369_13_gram36_run0Rows.map Grid.ofRows
private theorem box26369_13_gram36_run0_eq : (box26369_13_gram35_left.bind (run row26369Orientation.signs 8 0x98649683847386717640734063407140)) = box26369_13_gram36_run0 := by decide +kernel

private theorem box26369_13_gram36_run : box26369_13_gram35_left.bind (run row26369Orientation.signs 8 0x98649683847386717640734063407140) = box26369_13_gram36_run0 :=
  box26369_13_gram36_run0_eq

def box26369_13_gram36 : Tree 12 := .close 8 0x98649683847386717640734063407140
private theorem box26369_13_gram36_checked : box26369_13_gram36.checkToFrom row26369Orientation.signs (fun _ => false) box26369_13_gram35_left = true :=
  Tree.checkToFrom_close_eq box26369_13_gram36_run (by decide +kernel)

private def box26369_13_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_13_gram35_right.bind (run row26369Orientation.signs 21 0xa87676949683869086977694967493649683869063407620869796749064607276207694967460727620))).map Grid.toRows)
private def box26369_13_gram37_run0 : Option (Grid 12) := box26369_13_gram37_run0Rows.map Grid.ofRows
private theorem box26369_13_gram37_run0_eq : (box26369_13_gram35_right.bind (run row26369Orientation.signs 21 0xa87676949683869086977694967493649683869063407620869796749064607276207694967460727620)) = box26369_13_gram37_run0 := by decide +kernel

private theorem box26369_13_gram37_run : box26369_13_gram35_right.bind (run row26369Orientation.signs 21 0xa87676949683869086977694967493649683869063407620869796749064607276207694967460727620) = box26369_13_gram37_run0 :=
  box26369_13_gram37_run0_eq

def box26369_13_gram37 : Tree 12 := .close 21 0xa87676949683869086977694967493649683869063407620869796749064607276207694967460727620
private theorem box26369_13_gram37_checked : box26369_13_gram37.checkToFrom row26369Orientation.signs (fun _ => false) box26369_13_gram35_right = true :=
  Tree.checkToFrom_close_eq box26369_13_gram37_run (by decide +kernel)

def box26369_13_gram35 : Tree 12 := .split 11 0x60727620607276206310607276949640908380747320 4 7 (-163306046696983) box26369_13_gram36 box26369_13_gram37
private theorem box26369_13_gram35_checked : box26369_13_gram35.checkToFrom row26369Orientation.signs (fun _ => false) box26369_13_gram27_right = true :=
  Tree.checkToFrom_split_eq box26369_13_gram35_run box26369_13_gram35_left_eq box26369_13_gram35_right_eq box26369_13_gram36_checked box26369_13_gram37_checked

def box26369_13_gram27 : Tree 12 := .split 0 0x0 0 7 (163640562402261) box26369_13_gram28 box26369_13_gram35
private theorem box26369_13_gram27_checked : box26369_13_gram27.checkToFrom row26369Orientation.signs (fun _ => false) box26369_13_gram26_left = true :=
  Tree.checkToFrom_split_eq box26369_13_gram27_run box26369_13_gram27_left_eq box26369_13_gram27_right_eq box26369_13_gram28_checked box26369_13_gram35_checked

private theorem box26369_13_gram38_run : box26369_13_gram26_right.bind (run row26369Orientation.signs 0 0x0) = box26369_13_gram26_right :=
  run_from_zero row26369Orientation.signs 0 box26369_13_gram26_right

private def box26369_13_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_13_gram26_right 0 0 0 7 (163640562402261) false).map Grid.toRows)
private def box26369_13_gram38_left : Option (Grid 12) := box26369_13_gram38_leftRows.map Grid.ofRows
private theorem box26369_13_gram38_left_eq : splitChild? row26369Orientation.signs box26369_13_gram26_right 0 0 0 7 (163640562402261) false = box26369_13_gram38_left := by decide +kernel

private def box26369_13_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_13_gram26_right 0 0 0 7 (163640562402261) true).map Grid.toRows)
private def box26369_13_gram38_right : Option (Grid 12) := box26369_13_gram38_rightRows.map Grid.ofRows
private theorem box26369_13_gram38_right_eq : splitChild? row26369Orientation.signs box26369_13_gram26_right 0 0 0 7 (163640562402261) true = box26369_13_gram38_right := by decide +kernel

private def box26369_13_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_13_gram38_left.bind (run row26369Orientation.signs 1 0x7130))).map Grid.toRows)
private def box26369_13_gram39_run0 : Option (Grid 12) := box26369_13_gram39_run0Rows.map Grid.ofRows
private theorem box26369_13_gram39_run0_eq : (box26369_13_gram38_left.bind (run row26369Orientation.signs 1 0x7130)) = box26369_13_gram39_run0 := by decide +kernel

private theorem box26369_13_gram39_run : box26369_13_gram38_left.bind (run row26369Orientation.signs 1 0x7130) = box26369_13_gram39_run0 :=
  box26369_13_gram39_run0_eq

private def box26369_13_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_13_gram39_run0 0 0 4 7 (-73001715535640) false).map Grid.toRows)
private def box26369_13_gram39_left : Option (Grid 12) := box26369_13_gram39_leftRows.map Grid.ofRows
private theorem box26369_13_gram39_left_eq : splitChild? row26369Orientation.signs box26369_13_gram39_run0 0 0 4 7 (-73001715535640) false = box26369_13_gram39_left := by decide +kernel

private def box26369_13_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_13_gram39_run0 0 0 4 7 (-73001715535640) true).map Grid.toRows)
private def box26369_13_gram39_right : Option (Grid 12) := box26369_13_gram39_rightRows.map Grid.ofRows
private theorem box26369_13_gram39_right_eq : splitChild? row26369Orientation.signs box26369_13_gram39_run0 0 0 4 7 (-73001715535640) true = box26369_13_gram39_right := by decide +kernel

private def box26369_13_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_13_gram39_left.bind (run row26369Orientation.signs 1 0xa497))).map Grid.toRows)
private def box26369_13_gram40_run0 : Option (Grid 12) := box26369_13_gram40_run0Rows.map Grid.ofRows
private theorem box26369_13_gram40_run0_eq : (box26369_13_gram39_left.bind (run row26369Orientation.signs 1 0xa497)) = box26369_13_gram40_run0 := by decide +kernel

private theorem box26369_13_gram40_run : box26369_13_gram39_left.bind (run row26369Orientation.signs 1 0xa497) = box26369_13_gram40_run0 :=
  box26369_13_gram40_run0_eq

private def box26369_13_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_13_gram40_run0 0 0 0 7 (140980850685605) false).map Grid.toRows)
private def box26369_13_gram40_left : Option (Grid 12) := box26369_13_gram40_leftRows.map Grid.ofRows
private theorem box26369_13_gram40_left_eq : splitChild? row26369Orientation.signs box26369_13_gram40_run0 0 0 0 7 (140980850685605) false = box26369_13_gram40_left := by decide +kernel

private def box26369_13_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_13_gram40_run0 0 0 0 7 (140980850685605) true).map Grid.toRows)
private def box26369_13_gram40_right : Option (Grid 12) := box26369_13_gram40_rightRows.map Grid.ofRows
private theorem box26369_13_gram40_right_eq : splitChild? row26369Orientation.signs box26369_13_gram40_run0 0 0 0 7 (140980850685605) true = box26369_13_gram40_right := by decide +kernel

private theorem box26369_13_gram41_run : box26369_13_gram40_left.bind (run row26369Orientation.signs 0 0x0) = box26369_13_gram40_left :=
  run_from_zero row26369Orientation.signs 0 box26369_13_gram40_left

private def box26369_13_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_13_gram40_left 0 0 4 7 (-95661427252296) false).map Grid.toRows)
private def box26369_13_gram41_left : Option (Grid 12) := box26369_13_gram41_leftRows.map Grid.ofRows
private theorem box26369_13_gram41_left_eq : splitChild? row26369Orientation.signs box26369_13_gram40_left 0 0 4 7 (-95661427252296) false = box26369_13_gram41_left := by decide +kernel

private def box26369_13_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_13_gram40_left 0 0 4 7 (-95661427252296) true).map Grid.toRows)
private def box26369_13_gram41_right : Option (Grid 12) := box26369_13_gram41_rightRows.map Grid.ofRows
private theorem box26369_13_gram41_right_eq : splitChild? row26369Orientation.signs box26369_13_gram40_left 0 0 4 7 (-95661427252296) true = box26369_13_gram41_right := by decide +kernel

private def box26369_13_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_13_gram41_left.bind (run row26369Orientation.signs 9 0x709490749072928792748273427032707340))).map Grid.toRows)
private def box26369_13_gram42_run0 : Option (Grid 12) := box26369_13_gram42_run0Rows.map Grid.ofRows
private theorem box26369_13_gram42_run0_eq : (box26369_13_gram41_left.bind (run row26369Orientation.signs 9 0x709490749072928792748273427032707340)) = box26369_13_gram42_run0 := by decide +kernel

private theorem box26369_13_gram42_run : box26369_13_gram41_left.bind (run row26369Orientation.signs 9 0x709490749072928792748273427032707340) = box26369_13_gram42_run0 :=
  box26369_13_gram42_run0_eq

def box26369_13_gram42 : Tree 12 := .close 9 0x709490749072928792748273427032707340
private theorem box26369_13_gram42_checked : box26369_13_gram42.checkToFrom row26369Orientation.signs (fun _ => false) box26369_13_gram41_left = true :=
  Tree.checkToFrom_close_eq box26369_13_gram42_run (by decide +kernel)

private def box26369_13_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_13_gram41_right.bind (run row26369Orientation.signs 10 0x8074849380938490934090748093907292744270))).map Grid.toRows)
private def box26369_13_gram43_run0 : Option (Grid 12) := box26369_13_gram43_run0Rows.map Grid.ofRows
private theorem box26369_13_gram43_run0_eq : (box26369_13_gram41_right.bind (run row26369Orientation.signs 10 0x8074849380938490934090748093907292744270)) = box26369_13_gram43_run0 := by decide +kernel

private theorem box26369_13_gram43_run : box26369_13_gram41_right.bind (run row26369Orientation.signs 10 0x8074849380938490934090748093907292744270) = box26369_13_gram43_run0 :=
  box26369_13_gram43_run0_eq

def box26369_13_gram43 : Tree 12 := .close 10 0x8074849380938490934090748093907292744270
private theorem box26369_13_gram43_checked : box26369_13_gram43.checkToFrom row26369Orientation.signs (fun _ => false) box26369_13_gram41_right = true :=
  Tree.checkToFrom_close_eq box26369_13_gram43_run (by decide +kernel)

def box26369_13_gram41 : Tree 12 := .split 0 0x0 4 7 (-95661427252296) box26369_13_gram42 box26369_13_gram43
private theorem box26369_13_gram41_checked : box26369_13_gram41.checkToFrom row26369Orientation.signs (fun _ => false) box26369_13_gram40_left = true :=
  Tree.checkToFrom_split_eq box26369_13_gram41_run box26369_13_gram41_left_eq box26369_13_gram41_right_eq box26369_13_gram42_checked box26369_13_gram43_checked

private def box26369_13_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_13_gram40_right.bind (run row26369Orientation.signs 2 0x71307340))).map Grid.toRows)
private def box26369_13_gram44_run0 : Option (Grid 12) := box26369_13_gram44_run0Rows.map Grid.ofRows
private theorem box26369_13_gram44_run0_eq : (box26369_13_gram40_right.bind (run row26369Orientation.signs 2 0x71307340)) = box26369_13_gram44_run0 := by decide +kernel

private theorem box26369_13_gram44_run : box26369_13_gram40_right.bind (run row26369Orientation.signs 2 0x71307340) = box26369_13_gram44_run0 :=
  box26369_13_gram44_run0_eq

private def box26369_13_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_13_gram44_run0 0 0 4 7 (-95661427252296) false).map Grid.toRows)
private def box26369_13_gram44_left : Option (Grid 12) := box26369_13_gram44_leftRows.map Grid.ofRows
private theorem box26369_13_gram44_left_eq : splitChild? row26369Orientation.signs box26369_13_gram44_run0 0 0 4 7 (-95661427252296) false = box26369_13_gram44_left := by decide +kernel

private def box26369_13_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_13_gram44_run0 0 0 4 7 (-95661427252296) true).map Grid.toRows)
private def box26369_13_gram44_right : Option (Grid 12) := box26369_13_gram44_rightRows.map Grid.ofRows
private theorem box26369_13_gram44_right_eq : splitChild? row26369Orientation.signs box26369_13_gram44_run0 0 0 4 7 (-95661427252296) true = box26369_13_gram44_right := by decide +kernel

private def box26369_13_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_13_gram44_left.bind (run row26369Orientation.signs 26 0x82a38293a2839283a382a83282708097a3959274907480939072a93242312140a387a37492749283827382714270327073407140))).map Grid.toRows)
private def box26369_13_gram45_run0 : Option (Grid 12) := box26369_13_gram45_run0Rows.map Grid.ofRows
private theorem box26369_13_gram45_run0_eq : (box26369_13_gram44_left.bind (run row26369Orientation.signs 26 0x82a38293a2839283a382a83282708097a3959274907480939072a93242312140a387a37492749283827382714270327073407140)) = box26369_13_gram45_run0 := by decide +kernel

private theorem box26369_13_gram45_run : box26369_13_gram44_left.bind (run row26369Orientation.signs 26 0x82a38293a2839283a382a83282708097a3959274907480939072a93242312140a387a37492749283827382714270327073407140) = box26369_13_gram45_run0 :=
  box26369_13_gram45_run0_eq

def box26369_13_gram45 : Tree 12 := .close 26 0x82a38293a2839283a382a83282708097a3959274907480939072a93242312140a387a37492749283827382714270327073407140
private theorem box26369_13_gram45_checked : box26369_13_gram45.checkToFrom row26369Orientation.signs (fun _ => false) box26369_13_gram44_left = true :=
  Tree.checkToFrom_close_eq box26369_13_gram45_run (by decide +kernel)

private def box26369_13_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_13_gram44_right.bind (run row26369Orientation.signs 32 0xa031a3212180827081a7a387a187a087a1957194a07480938143a89084908470a9409130a4978097a087a07490748093a4739072a932a497a387a876a3749274928382738073827176214270327073407140))).map Grid.toRows)
private def box26369_13_gram46_run0 : Option (Grid 12) := box26369_13_gram46_run0Rows.map Grid.ofRows
private theorem box26369_13_gram46_run0_eq : (box26369_13_gram44_right.bind (run row26369Orientation.signs 32 0xa031a3212180827081a7a387a187a087a1957194a07480938143a89084908470a9409130a4978097a087a07490748093a4739072a932a497a387a876a3749274928382738073827176214270327073407140)) = box26369_13_gram46_run0 := by decide +kernel

private def box26369_13_gram46_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_13_gram46_run0.bind (run row26369Orientation.signs 9 0xa031a3212180827081a7a387a187a087a195))).map Grid.toRows)
private def box26369_13_gram46_run32 : Option (Grid 12) := box26369_13_gram46_run32Rows.map Grid.ofRows
private theorem box26369_13_gram46_run32_eq : (box26369_13_gram46_run0.bind (run row26369Orientation.signs 9 0xa031a3212180827081a7a387a187a087a195)) = box26369_13_gram46_run32 := by decide +kernel

private theorem box26369_13_gram46_run : box26369_13_gram44_right.bind (run row26369Orientation.signs 41 0xa031a3212180827081a7a387a187a087a1957194a07480938143a89084908470a9409130a4978097a087a07490748093a4739072a932a497a387a876a3749274928382738073827176214270327073407140) = box26369_13_gram46_run32 :=
  run_from_eq row26369Orientation.signs 32 9 0xa031a3212180827081a7a387a187a087a1957194a07480938143a89084908470a9409130a4978097a087a07490748093a4739072a932a497a387a876a3749274928382738073827176214270327073407140 box26369_13_gram46_run0_eq (box26369_13_gram46_run32_eq)

def box26369_13_gram46 : Tree 12 := .close 41 0xa031a3212180827081a7a387a187a087a1957194a07480938143a89084908470a9409130a4978097a087a07490748093a4739072a932a497a387a876a3749274928382738073827176214270327073407140
private theorem box26369_13_gram46_checked : box26369_13_gram46.checkToFrom row26369Orientation.signs (fun _ => false) box26369_13_gram44_right = true :=
  Tree.checkToFrom_close_eq box26369_13_gram46_run (by decide +kernel)

def box26369_13_gram44 : Tree 12 := .split 2 0x71307340 4 7 (-95661427252296) box26369_13_gram45 box26369_13_gram46
private theorem box26369_13_gram44_checked : box26369_13_gram44.checkToFrom row26369Orientation.signs (fun _ => false) box26369_13_gram40_right = true :=
  Tree.checkToFrom_split_eq box26369_13_gram44_run box26369_13_gram44_left_eq box26369_13_gram44_right_eq box26369_13_gram45_checked box26369_13_gram46_checked

def box26369_13_gram40 : Tree 12 := .split 1 0xa497 0 7 (140980850685605) box26369_13_gram41 box26369_13_gram44
private theorem box26369_13_gram40_checked : box26369_13_gram40.checkToFrom row26369Orientation.signs (fun _ => false) box26369_13_gram39_left = true :=
  Tree.checkToFrom_split_eq box26369_13_gram40_run box26369_13_gram40_left_eq box26369_13_gram40_right_eq box26369_13_gram41_checked box26369_13_gram44_checked

private theorem box26369_13_gram47_run : box26369_13_gram39_right.bind (run row26369Orientation.signs 0 0x0) = box26369_13_gram39_right :=
  run_from_zero row26369Orientation.signs 0 box26369_13_gram39_right

private def box26369_13_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_13_gram39_right 0 0 4 7 (-50342003818984) false).map Grid.toRows)
private def box26369_13_gram47_left : Option (Grid 12) := box26369_13_gram47_leftRows.map Grid.ofRows
private theorem box26369_13_gram47_left_eq : splitChild? row26369Orientation.signs box26369_13_gram39_right 0 0 4 7 (-50342003818984) false = box26369_13_gram47_left := by decide +kernel

private def box26369_13_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_13_gram39_right 0 0 4 7 (-50342003818984) true).map Grid.toRows)
private def box26369_13_gram47_right : Option (Grid 12) := box26369_13_gram47_rightRows.map Grid.ofRows
private theorem box26369_13_gram47_right_eq : splitChild? row26369Orientation.signs box26369_13_gram39_right 0 0 4 7 (-50342003818984) true = box26369_13_gram47_right := by decide +kernel

private def box26369_13_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_13_gram47_left.bind (run row26369Orientation.signs 2 0xa074a497))).map Grid.toRows)
private def box26369_13_gram48_run0 : Option (Grid 12) := box26369_13_gram48_run0Rows.map Grid.ofRows
private theorem box26369_13_gram48_run0_eq : (box26369_13_gram47_left.bind (run row26369Orientation.signs 2 0xa074a497)) = box26369_13_gram48_run0 := by decide +kernel

private theorem box26369_13_gram48_run : box26369_13_gram47_left.bind (run row26369Orientation.signs 2 0xa074a497) = box26369_13_gram48_run0 :=
  box26369_13_gram48_run0_eq

private def box26369_13_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_13_gram48_run0 0 0 0 7 (140980850685605) false).map Grid.toRows)
private def box26369_13_gram48_left : Option (Grid 12) := box26369_13_gram48_leftRows.map Grid.ofRows
private theorem box26369_13_gram48_left_eq : splitChild? row26369Orientation.signs box26369_13_gram48_run0 0 0 0 7 (140980850685605) false = box26369_13_gram48_left := by decide +kernel

private def box26369_13_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_13_gram48_run0 0 0 0 7 (140980850685605) true).map Grid.toRows)
private def box26369_13_gram48_right : Option (Grid 12) := box26369_13_gram48_rightRows.map Grid.ofRows
private theorem box26369_13_gram48_right_eq : splitChild? row26369Orientation.signs box26369_13_gram48_run0 0 0 0 7 (140980850685605) true = box26369_13_gram48_right := by decide +kernel

private def box26369_13_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_13_gram48_left.bind (run row26369Orientation.signs 32 0xa094a074a493a473a953a982a871a951a451a321a890928021808270a387a187a195549380935491a890a970934091409130a08790748093804390728470a876a37492748073827176214270327073407140))).map Grid.toRows)
private def box26369_13_gram49_run0 : Option (Grid 12) := box26369_13_gram49_run0Rows.map Grid.ofRows
private theorem box26369_13_gram49_run0_eq : (box26369_13_gram48_left.bind (run row26369Orientation.signs 32 0xa094a074a493a473a953a982a871a951a451a321a890928021808270a387a187a195549380935491a890a970934091409130a08790748093804390728470a876a37492748073827176214270327073407140)) = box26369_13_gram49_run0 := by decide +kernel

private def box26369_13_gram49_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_13_gram49_run0.bind (run row26369Orientation.signs 9 0xa094a074a493a473a953a982a871a951a451))).map Grid.toRows)
private def box26369_13_gram49_run32 : Option (Grid 12) := box26369_13_gram49_run32Rows.map Grid.ofRows
private theorem box26369_13_gram49_run32_eq : (box26369_13_gram49_run0.bind (run row26369Orientation.signs 9 0xa094a074a493a473a953a982a871a951a451)) = box26369_13_gram49_run32 := by decide +kernel

private theorem box26369_13_gram49_run : box26369_13_gram48_left.bind (run row26369Orientation.signs 41 0xa094a074a493a473a953a982a871a951a451a321a890928021808270a387a187a195549380935491a890a970934091409130a08790748093804390728470a876a37492748073827176214270327073407140) = box26369_13_gram49_run32 :=
  run_from_eq row26369Orientation.signs 32 9 0xa094a074a493a473a953a982a871a951a451a321a890928021808270a387a187a195549380935491a890a970934091409130a08790748093804390728470a876a37492748073827176214270327073407140 box26369_13_gram49_run0_eq (box26369_13_gram49_run32_eq)

def box26369_13_gram49 : Tree 12 := .close 41 0xa094a074a493a473a953a982a871a951a451a321a890928021808270a387a187a195549380935491a890a970934091409130a08790748093804390728470a876a37492748073827176214270327073407140
private theorem box26369_13_gram49_checked : box26369_13_gram49.checkToFrom row26369Orientation.signs (fun _ => false) box26369_13_gram48_left = true :=
  Tree.checkToFrom_close_eq box26369_13_gram49_run (by decide +kernel)

private def box26369_13_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_13_gram48_right.bind (run row26369Orientation.signs 20 0x91a5a982a182a890928021808270a0748093a473914091308097a38790749072a087927442707340))).map Grid.toRows)
private def box26369_13_gram50_run0 : Option (Grid 12) := box26369_13_gram50_run0Rows.map Grid.ofRows
private theorem box26369_13_gram50_run0_eq : (box26369_13_gram48_right.bind (run row26369Orientation.signs 20 0x91a5a982a182a890928021808270a0748093a473914091308097a38790749072a087927442707340)) = box26369_13_gram50_run0 := by decide +kernel

private theorem box26369_13_gram50_run : box26369_13_gram48_right.bind (run row26369Orientation.signs 20 0x91a5a982a182a890928021808270a0748093a473914091308097a38790749072a087927442707340) = box26369_13_gram50_run0 :=
  box26369_13_gram50_run0_eq

def box26369_13_gram50 : Tree 12 := .close 20 0x91a5a982a182a890928021808270a0748093a473914091308097a38790749072a087927442707340
private theorem box26369_13_gram50_checked : box26369_13_gram50.checkToFrom row26369Orientation.signs (fun _ => false) box26369_13_gram48_right = true :=
  Tree.checkToFrom_close_eq box26369_13_gram50_run (by decide +kernel)

def box26369_13_gram48 : Tree 12 := .split 2 0xa074a497 0 7 (140980850685605) box26369_13_gram49 box26369_13_gram50
private theorem box26369_13_gram48_checked : box26369_13_gram48.checkToFrom row26369Orientation.signs (fun _ => false) box26369_13_gram47_left = true :=
  Tree.checkToFrom_split_eq box26369_13_gram48_run box26369_13_gram48_left_eq box26369_13_gram48_right_eq box26369_13_gram49_checked box26369_13_gram50_checked

private def box26369_13_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_13_gram47_right.bind (run row26369Orientation.signs 9 0xa497a0879274217480734271427073407140))).map Grid.toRows)
private def box26369_13_gram51_run0 : Option (Grid 12) := box26369_13_gram51_run0Rows.map Grid.ofRows
private theorem box26369_13_gram51_run0_eq : (box26369_13_gram47_right.bind (run row26369Orientation.signs 9 0xa497a0879274217480734271427073407140)) = box26369_13_gram51_run0 := by decide +kernel

private theorem box26369_13_gram51_run : box26369_13_gram47_right.bind (run row26369Orientation.signs 9 0xa497a0879274217480734271427073407140) = box26369_13_gram51_run0 :=
  box26369_13_gram51_run0_eq

private def box26369_13_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_13_gram51_run0 0 0 0 7 (140980850685605) false).map Grid.toRows)
private def box26369_13_gram51_left : Option (Grid 12) := box26369_13_gram51_leftRows.map Grid.ofRows
private theorem box26369_13_gram51_left_eq : splitChild? row26369Orientation.signs box26369_13_gram51_run0 0 0 0 7 (140980850685605) false = box26369_13_gram51_left := by decide +kernel

private def box26369_13_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_13_gram51_run0 0 0 0 7 (140980850685605) true).map Grid.toRows)
private def box26369_13_gram51_right : Option (Grid 12) := box26369_13_gram51_rightRows.map Grid.ofRows
private theorem box26369_13_gram51_right_eq : splitChild? row26369Orientation.signs box26369_13_gram51_run0 0 0 0 7 (140980850685605) true = box26369_13_gram51_right := by decide +kernel

private def box26369_13_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_13_gram51_left.bind (run row26369Orientation.signs 32 0x803180a981a790a7a097a087a195a953a951a821a3219140a387a376a195a982a182907276428270914091302130a876927480739072827176214270327073407140))).map Grid.toRows)
private def box26369_13_gram52_run0 : Option (Grid 12) := box26369_13_gram52_run0Rows.map Grid.ofRows
private theorem box26369_13_gram52_run0_eq : (box26369_13_gram51_left.bind (run row26369Orientation.signs 32 0x803180a981a790a7a097a087a195a953a951a821a3219140a387a376a195a982a182907276428270914091302130a876927480739072827176214270327073407140)) = box26369_13_gram52_run0 := by decide +kernel

private def box26369_13_gram52_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_13_gram52_run0.bind (run row26369Orientation.signs 1 0x8031))).map Grid.toRows)
private def box26369_13_gram52_run32 : Option (Grid 12) := box26369_13_gram52_run32Rows.map Grid.ofRows
private theorem box26369_13_gram52_run32_eq : (box26369_13_gram52_run0.bind (run row26369Orientation.signs 1 0x8031)) = box26369_13_gram52_run32 := by decide +kernel

private theorem box26369_13_gram52_run : box26369_13_gram51_left.bind (run row26369Orientation.signs 33 0x803180a981a790a7a097a087a195a953a951a821a3219140a387a376a195a982a182907276428270914091302130a876927480739072827176214270327073407140) = box26369_13_gram52_run32 :=
  run_from_eq row26369Orientation.signs 32 1 0x803180a981a790a7a097a087a195a953a951a821a3219140a387a376a195a982a182907276428270914091302130a876927480739072827176214270327073407140 box26369_13_gram52_run0_eq (box26369_13_gram52_run32_eq)

def box26369_13_gram52 : Tree 12 := .close 33 0x803180a981a790a7a097a087a195a953a951a821a3219140a387a376a195a982a182907276428270914091302130a876927480739072827176214270327073407140
private theorem box26369_13_gram52_checked : box26369_13_gram52.checkToFrom row26369Orientation.signs (fun _ => false) box26369_13_gram51_left = true :=
  Tree.checkToFrom_close_eq box26369_13_gram52_run (by decide +kernel)

private def box26369_13_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_13_gram51_right.bind (run row26369Orientation.signs 32 0x831080a9a09881a7a097a195a953a951a82191409130a387a187a395a195a98290728271a890218082709130a3749274a074907480439072a47184714271427073407140))).map Grid.toRows)
private def box26369_13_gram53_run0 : Option (Grid 12) := box26369_13_gram53_run0Rows.map Grid.ofRows
private theorem box26369_13_gram53_run0_eq : (box26369_13_gram51_right.bind (run row26369Orientation.signs 32 0x831080a9a09881a7a097a195a953a951a82191409130a387a187a395a195a98290728271a890218082709130a3749274a074907480439072a47184714271427073407140)) = box26369_13_gram53_run0 := by decide +kernel

private def box26369_13_gram53_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_13_gram53_run0.bind (run row26369Orientation.signs 2 0x831080a9))).map Grid.toRows)
private def box26369_13_gram53_run32 : Option (Grid 12) := box26369_13_gram53_run32Rows.map Grid.ofRows
private theorem box26369_13_gram53_run32_eq : (box26369_13_gram53_run0.bind (run row26369Orientation.signs 2 0x831080a9)) = box26369_13_gram53_run32 := by decide +kernel

private theorem box26369_13_gram53_run : box26369_13_gram51_right.bind (run row26369Orientation.signs 34 0x831080a9a09881a7a097a195a953a951a82191409130a387a187a395a195a98290728271a890218082709130a3749274a074907480439072a47184714271427073407140) = box26369_13_gram53_run32 :=
  run_from_eq row26369Orientation.signs 32 2 0x831080a9a09881a7a097a195a953a951a82191409130a387a187a395a195a98290728271a890218082709130a3749274a074907480439072a47184714271427073407140 box26369_13_gram53_run0_eq (box26369_13_gram53_run32_eq)

def box26369_13_gram53 : Tree 12 := .close 34 0x831080a9a09881a7a097a195a953a951a82191409130a387a187a395a195a98290728271a890218082709130a3749274a074907480439072a47184714271427073407140
private theorem box26369_13_gram53_checked : box26369_13_gram53.checkToFrom row26369Orientation.signs (fun _ => false) box26369_13_gram51_right = true :=
  Tree.checkToFrom_close_eq box26369_13_gram53_run (by decide +kernel)

def box26369_13_gram51 : Tree 12 := .split 9 0xa497a0879274217480734271427073407140 0 7 (140980850685605) box26369_13_gram52 box26369_13_gram53
private theorem box26369_13_gram51_checked : box26369_13_gram51.checkToFrom row26369Orientation.signs (fun _ => false) box26369_13_gram47_right = true :=
  Tree.checkToFrom_split_eq box26369_13_gram51_run box26369_13_gram51_left_eq box26369_13_gram51_right_eq box26369_13_gram52_checked box26369_13_gram53_checked

def box26369_13_gram47 : Tree 12 := .split 0 0x0 4 7 (-50342003818984) box26369_13_gram48 box26369_13_gram51
private theorem box26369_13_gram47_checked : box26369_13_gram47.checkToFrom row26369Orientation.signs (fun _ => false) box26369_13_gram39_right = true :=
  Tree.checkToFrom_split_eq box26369_13_gram47_run box26369_13_gram47_left_eq box26369_13_gram47_right_eq box26369_13_gram48_checked box26369_13_gram51_checked

def box26369_13_gram39 : Tree 12 := .split 1 0x7130 4 7 (-73001715535640) box26369_13_gram40 box26369_13_gram47
private theorem box26369_13_gram39_checked : box26369_13_gram39.checkToFrom row26369Orientation.signs (fun _ => false) box26369_13_gram38_left = true :=
  Tree.checkToFrom_split_eq box26369_13_gram39_run box26369_13_gram39_left_eq box26369_13_gram39_right_eq box26369_13_gram40_checked box26369_13_gram47_checked

private theorem box26369_13_gram54_run : box26369_13_gram38_right.bind (run row26369Orientation.signs 0 0x0) = box26369_13_gram38_right :=
  run_from_zero row26369Orientation.signs 0 box26369_13_gram38_right

private def box26369_13_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_13_gram38_right 0 0 4 7 (-73001715535640) false).map Grid.toRows)
private def box26369_13_gram54_left : Option (Grid 12) := box26369_13_gram54_leftRows.map Grid.ofRows
private theorem box26369_13_gram54_left_eq : splitChild? row26369Orientation.signs box26369_13_gram38_right 0 0 4 7 (-73001715535640) false = box26369_13_gram54_left := by decide +kernel

private def box26369_13_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_13_gram38_right 0 0 4 7 (-73001715535640) true).map Grid.toRows)
private def box26369_13_gram54_right : Option (Grid 12) := box26369_13_gram54_rightRows.map Grid.ofRows
private theorem box26369_13_gram54_right_eq : splitChild? row26369Orientation.signs box26369_13_gram38_right 0 0 4 7 (-73001715535640) true = box26369_13_gram54_right := by decide +kernel

private def box26369_13_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_13_gram54_left.bind (run row26369Orientation.signs 1 0xa497))).map Grid.toRows)
private def box26369_13_gram55_run0 : Option (Grid 12) := box26369_13_gram55_run0Rows.map Grid.ofRows
private theorem box26369_13_gram55_run0_eq : (box26369_13_gram54_left.bind (run row26369Orientation.signs 1 0xa497)) = box26369_13_gram55_run0 := by decide +kernel

private theorem box26369_13_gram55_run : box26369_13_gram54_left.bind (run row26369Orientation.signs 1 0xa497) = box26369_13_gram55_run0 :=
  box26369_13_gram55_run0_eq

private def box26369_13_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_13_gram55_run0 0 0 0 7 (186300274118917) false).map Grid.toRows)
private def box26369_13_gram55_left : Option (Grid 12) := box26369_13_gram55_leftRows.map Grid.ofRows
private theorem box26369_13_gram55_left_eq : splitChild? row26369Orientation.signs box26369_13_gram55_run0 0 0 0 7 (186300274118917) false = box26369_13_gram55_left := by decide +kernel

private def box26369_13_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_13_gram55_run0 0 0 0 7 (186300274118917) true).map Grid.toRows)
private def box26369_13_gram55_right : Option (Grid 12) := box26369_13_gram55_rightRows.map Grid.ofRows
private theorem box26369_13_gram55_right_eq : splitChild? row26369Orientation.signs box26369_13_gram55_run0 0 0 0 7 (186300274118917) true = box26369_13_gram55_right := by decide +kernel

private def box26369_13_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_13_gram55_left.bind (run row26369Orientation.signs 2 0x71307340))).map Grid.toRows)
private def box26369_13_gram56_run0 : Option (Grid 12) := box26369_13_gram56_run0Rows.map Grid.ofRows
private theorem box26369_13_gram56_run0_eq : (box26369_13_gram55_left.bind (run row26369Orientation.signs 2 0x71307340)) = box26369_13_gram56_run0 := by decide +kernel

private theorem box26369_13_gram56_run : box26369_13_gram55_left.bind (run row26369Orientation.signs 2 0x71307340) = box26369_13_gram56_run0 :=
  box26369_13_gram56_run0_eq

private def box26369_13_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_13_gram56_run0 0 0 4 7 (-95661427252296) false).map Grid.toRows)
private def box26369_13_gram56_left : Option (Grid 12) := box26369_13_gram56_leftRows.map Grid.ofRows
private theorem box26369_13_gram56_left_eq : splitChild? row26369Orientation.signs box26369_13_gram56_run0 0 0 4 7 (-95661427252296) false = box26369_13_gram56_left := by decide +kernel

private def box26369_13_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_13_gram56_run0 0 0 4 7 (-95661427252296) true).map Grid.toRows)
private def box26369_13_gram56_right : Option (Grid 12) := box26369_13_gram56_rightRows.map Grid.ofRows
private theorem box26369_13_gram56_right_eq : splitChild? row26369Orientation.signs box26369_13_gram56_run0 0 0 4 7 (-95661427252296) true = box26369_13_gram56_right := by decide +kernel

private def box26369_13_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_13_gram56_left.bind (run row26369Orientation.signs 28 0x95a3a953a940a430a497a387a087a395a0749072a932a832a497a39592749283a932423182702130a387a374927490838073427032707340))).map Grid.toRows)
private def box26369_13_gram57_run0 : Option (Grid 12) := box26369_13_gram57_run0Rows.map Grid.ofRows
private theorem box26369_13_gram57_run0_eq : (box26369_13_gram56_left.bind (run row26369Orientation.signs 28 0x95a3a953a940a430a497a387a087a395a0749072a932a832a497a39592749283a932423182702130a387a374927490838073427032707340)) = box26369_13_gram57_run0 := by decide +kernel

private theorem box26369_13_gram57_run : box26369_13_gram56_left.bind (run row26369Orientation.signs 28 0x95a3a953a940a430a497a387a087a395a0749072a932a832a497a39592749283a932423182702130a387a374927490838073427032707340) = box26369_13_gram57_run0 :=
  box26369_13_gram57_run0_eq

def box26369_13_gram57 : Tree 12 := .close 28 0x95a3a953a940a430a497a387a087a395a0749072a932a832a497a39592749283a932423182702130a387a374927490838073427032707340
private theorem box26369_13_gram57_checked : box26369_13_gram57.checkToFrom row26369Orientation.signs (fun _ => false) box26369_13_gram56_left = true :=
  Tree.checkToFrom_close_eq box26369_13_gram57_run (by decide +kernel)

private def box26369_13_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_13_gram56_right.bind (run row26369Orientation.signs 32 0x90439072923193a591a5a940a430a387a187a087a074a832a471a497a395a3749072a932a4979274a93242312130a387a3749283827380734270327073407140))).map Grid.toRows)
private def box26369_13_gram58_run0 : Option (Grid 12) := box26369_13_gram58_run0Rows.map Grid.ofRows
private theorem box26369_13_gram58_run0_eq : (box26369_13_gram56_right.bind (run row26369Orientation.signs 32 0x90439072923193a591a5a940a430a387a187a087a074a832a471a497a395a3749072a932a4979274a93242312130a387a3749283827380734270327073407140)) = box26369_13_gram58_run0 := by decide +kernel

private theorem box26369_13_gram58_run : box26369_13_gram56_right.bind (run row26369Orientation.signs 32 0x90439072923193a591a5a940a430a387a187a087a074a832a471a497a395a3749072a932a4979274a93242312130a387a3749283827380734270327073407140) = box26369_13_gram58_run0 :=
  box26369_13_gram58_run0_eq

def box26369_13_gram58 : Tree 12 := .close 32 0x90439072923193a591a5a940a430a387a187a087a074a832a471a497a395a3749072a932a4979274a93242312130a387a3749283827380734270327073407140
private theorem box26369_13_gram58_checked : box26369_13_gram58.checkToFrom row26369Orientation.signs (fun _ => false) box26369_13_gram56_right = true :=
  Tree.checkToFrom_close_eq box26369_13_gram58_run (by decide +kernel)

def box26369_13_gram56 : Tree 12 := .split 2 0x71307340 4 7 (-95661427252296) box26369_13_gram57 box26369_13_gram58
private theorem box26369_13_gram56_checked : box26369_13_gram56.checkToFrom row26369Orientation.signs (fun _ => false) box26369_13_gram55_left = true :=
  Tree.checkToFrom_split_eq box26369_13_gram56_run box26369_13_gram56_left_eq box26369_13_gram56_right_eq box26369_13_gram57_checked box26369_13_gram58_checked

private def box26369_13_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_13_gram55_right.bind (run row26369Orientation.signs 8 0x42318270713021308074327073407320))).map Grid.toRows)
private def box26369_13_gram59_run0 : Option (Grid 12) := box26369_13_gram59_run0Rows.map Grid.ofRows
private theorem box26369_13_gram59_run0_eq : (box26369_13_gram55_right.bind (run row26369Orientation.signs 8 0x42318270713021308074327073407320)) = box26369_13_gram59_run0 := by decide +kernel

private theorem box26369_13_gram59_run : box26369_13_gram55_right.bind (run row26369Orientation.signs 8 0x42318270713021308074327073407320) = box26369_13_gram59_run0 :=
  box26369_13_gram59_run0_eq

private def box26369_13_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_13_gram59_run0 0 0 4 7 (-95661427252296) false).map Grid.toRows)
private def box26369_13_gram59_left : Option (Grid 12) := box26369_13_gram59_leftRows.map Grid.ofRows
private theorem box26369_13_gram59_left_eq : splitChild? row26369Orientation.signs box26369_13_gram59_run0 0 0 4 7 (-95661427252296) false = box26369_13_gram59_left := by decide +kernel

private def box26369_13_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_13_gram59_run0 0 0 4 7 (-95661427252296) true).map Grid.toRows)
private def box26369_13_gram59_right : Option (Grid 12) := box26369_13_gram59_rightRows.map Grid.ofRows
private theorem box26369_13_gram59_right_eq : splitChild? row26369Orientation.signs box26369_13_gram59_run0 0 0 4 7 (-95661427252296) true = box26369_13_gram59_right := by decide +kernel

private def box26369_13_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_13_gram59_left.bind (run row26369Orientation.signs 23 0xa043a497a387a087a395a074a932a832a497a3959274a9324297a387a876a3749274928382713270764073407140))).map Grid.toRows)
private def box26369_13_gram60_run0 : Option (Grid 12) := box26369_13_gram60_run0Rows.map Grid.ofRows
private theorem box26369_13_gram60_run0_eq : (box26369_13_gram59_left.bind (run row26369Orientation.signs 23 0xa043a497a387a087a395a074a932a832a497a3959274a9324297a387a876a3749274928382713270764073407140)) = box26369_13_gram60_run0 := by decide +kernel

private theorem box26369_13_gram60_run : box26369_13_gram59_left.bind (run row26369Orientation.signs 23 0xa043a497a387a087a395a074a932a832a497a3959274a9324297a387a876a3749274928382713270764073407140) = box26369_13_gram60_run0 :=
  box26369_13_gram60_run0_eq

def box26369_13_gram60 : Tree 12 := .close 23 0xa043a497a387a087a395a074a932a832a497a3959274a9324297a387a876a3749274928382713270764073407140
private theorem box26369_13_gram60_checked : box26369_13_gram60.checkToFrom row26369Orientation.signs (fun _ => false) box26369_13_gram59_left = true :=
  Tree.checkToFrom_close_eq box26369_13_gram60_run (by decide +kernel)

private def box26369_13_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_13_gram59_right.bind (run row26369Orientation.signs 22 0xa051a07450a3a051a497a387a187a832a387a395a374a074a98282712130a4979283a9828271327073407140))).map Grid.toRows)
private def box26369_13_gram61_run0 : Option (Grid 12) := box26369_13_gram61_run0Rows.map Grid.ofRows
private theorem box26369_13_gram61_run0_eq : (box26369_13_gram59_right.bind (run row26369Orientation.signs 22 0xa051a07450a3a051a497a387a187a832a387a395a374a074a98282712130a4979283a9828271327073407140)) = box26369_13_gram61_run0 := by decide +kernel

private theorem box26369_13_gram61_run : box26369_13_gram59_right.bind (run row26369Orientation.signs 22 0xa051a07450a3a051a497a387a187a832a387a395a374a074a98282712130a4979283a9828271327073407140) = box26369_13_gram61_run0 :=
  box26369_13_gram61_run0_eq

def box26369_13_gram61 : Tree 12 := .close 22 0xa051a07450a3a051a497a387a187a832a387a395a374a074a98282712130a4979283a9828271327073407140
private theorem box26369_13_gram61_checked : box26369_13_gram61.checkToFrom row26369Orientation.signs (fun _ => false) box26369_13_gram59_right = true :=
  Tree.checkToFrom_close_eq box26369_13_gram61_run (by decide +kernel)

def box26369_13_gram59 : Tree 12 := .split 8 0x42318270713021308074327073407320 4 7 (-95661427252296) box26369_13_gram60 box26369_13_gram61
private theorem box26369_13_gram59_checked : box26369_13_gram59.checkToFrom row26369Orientation.signs (fun _ => false) box26369_13_gram55_right = true :=
  Tree.checkToFrom_split_eq box26369_13_gram59_run box26369_13_gram59_left_eq box26369_13_gram59_right_eq box26369_13_gram60_checked box26369_13_gram61_checked

def box26369_13_gram55 : Tree 12 := .split 1 0xa497 0 7 (186300274118917) box26369_13_gram56 box26369_13_gram59
private theorem box26369_13_gram55_checked : box26369_13_gram55.checkToFrom row26369Orientation.signs (fun _ => false) box26369_13_gram54_left = true :=
  Tree.checkToFrom_split_eq box26369_13_gram55_run box26369_13_gram55_left_eq box26369_13_gram55_right_eq box26369_13_gram56_checked box26369_13_gram59_checked

private theorem box26369_13_gram62_run : box26369_13_gram54_right.bind (run row26369Orientation.signs 0 0x0) = box26369_13_gram54_right :=
  run_from_zero row26369Orientation.signs 0 box26369_13_gram54_right

private def box26369_13_gram62_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_13_gram54_right 0 0 0 7 (186300274118917) false).map Grid.toRows)
private def box26369_13_gram62_left : Option (Grid 12) := box26369_13_gram62_leftRows.map Grid.ofRows
private theorem box26369_13_gram62_left_eq : splitChild? row26369Orientation.signs box26369_13_gram54_right 0 0 0 7 (186300274118917) false = box26369_13_gram62_left := by decide +kernel

private def box26369_13_gram62_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_13_gram54_right 0 0 0 7 (186300274118917) true).map Grid.toRows)
private def box26369_13_gram62_right : Option (Grid 12) := box26369_13_gram62_rightRows.map Grid.ofRows
private theorem box26369_13_gram62_right_eq : splitChild? row26369Orientation.signs box26369_13_gram54_right 0 0 0 7 (186300274118917) true = box26369_13_gram62_right := by decide +kernel

private def box26369_13_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_13_gram62_left.bind (run row26369Orientation.signs 4 0x7341327071407130))).map Grid.toRows)
private def box26369_13_gram63_run0 : Option (Grid 12) := box26369_13_gram63_run0Rows.map Grid.ofRows
private theorem box26369_13_gram63_run0_eq : (box26369_13_gram62_left.bind (run row26369Orientation.signs 4 0x7341327071407130)) = box26369_13_gram63_run0 := by decide +kernel

private theorem box26369_13_gram63_run : box26369_13_gram62_left.bind (run row26369Orientation.signs 4 0x7341327071407130) = box26369_13_gram63_run0 :=
  box26369_13_gram63_run0_eq

private def box26369_13_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_13_gram63_run0 0 0 4 7 (-50342003818984) false).map Grid.toRows)
private def box26369_13_gram63_left : Option (Grid 12) := box26369_13_gram63_leftRows.map Grid.ofRows
private theorem box26369_13_gram63_left_eq : splitChild? row26369Orientation.signs box26369_13_gram63_run0 0 0 4 7 (-50342003818984) false = box26369_13_gram63_left := by decide +kernel

private def box26369_13_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_13_gram63_run0 0 0 4 7 (-50342003818984) true).map Grid.toRows)
private def box26369_13_gram63_right : Option (Grid 12) := box26369_13_gram63_rightRows.map Grid.ofRows
private theorem box26369_13_gram63_right_eq : splitChild? row26369Orientation.signs box26369_13_gram63_run0 0 0 4 7 (-50342003818984) true = box26369_13_gram63_right := by decide +kernel

private def box26369_13_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_13_gram63_left.bind (run row26369Orientation.signs 29 0xa293a953a395a932a387a832a395a374a932a497a387a932a832a387a374a832a497a3749283a93282712140a497a387a3724270327073407140))).map Grid.toRows)
private def box26369_13_gram64_run0 : Option (Grid 12) := box26369_13_gram64_run0Rows.map Grid.ofRows
private theorem box26369_13_gram64_run0_eq : (box26369_13_gram63_left.bind (run row26369Orientation.signs 29 0xa293a953a395a932a387a832a395a374a932a497a387a932a832a387a374a832a497a3749283a93282712140a497a387a3724270327073407140)) = box26369_13_gram64_run0 := by decide +kernel

private theorem box26369_13_gram64_run : box26369_13_gram63_left.bind (run row26369Orientation.signs 29 0xa293a953a395a932a387a832a395a374a932a497a387a932a832a387a374a832a497a3749283a93282712140a497a387a3724270327073407140) = box26369_13_gram64_run0 :=
  box26369_13_gram64_run0_eq

def box26369_13_gram64 : Tree 12 := .close 29 0xa293a953a395a932a387a832a395a374a932a497a387a932a832a387a374a832a497a3749283a93282712140a497a387a3724270327073407140
private theorem box26369_13_gram64_checked : box26369_13_gram64.checkToFrom row26369Orientation.signs (fun _ => false) box26369_13_gram63_left = true :=
  Tree.checkToFrom_close_eq box26369_13_gram64_run (by decide +kernel)

private def box26369_13_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_13_gram63_right.bind (run row26369Orientation.signs 30 0xa097a093a953a951a387a187a08791a5a195a8329130a395a374a982a1829072827121808270a497a387927421749074804380728471427073407140))).map Grid.toRows)
private def box26369_13_gram65_run0 : Option (Grid 12) := box26369_13_gram65_run0Rows.map Grid.ofRows
private theorem box26369_13_gram65_run0_eq : (box26369_13_gram63_right.bind (run row26369Orientation.signs 30 0xa097a093a953a951a387a187a08791a5a195a8329130a395a374a982a1829072827121808270a497a387927421749074804380728471427073407140)) = box26369_13_gram65_run0 := by decide +kernel

private theorem box26369_13_gram65_run : box26369_13_gram63_right.bind (run row26369Orientation.signs 30 0xa097a093a953a951a387a187a08791a5a195a8329130a395a374a982a1829072827121808270a497a387927421749074804380728471427073407140) = box26369_13_gram65_run0 :=
  box26369_13_gram65_run0_eq

def box26369_13_gram65 : Tree 12 := .close 30 0xa097a093a953a951a387a187a08791a5a195a8329130a395a374a982a1829072827121808270a497a387927421749074804380728471427073407140
private theorem box26369_13_gram65_checked : box26369_13_gram65.checkToFrom row26369Orientation.signs (fun _ => false) box26369_13_gram63_right = true :=
  Tree.checkToFrom_close_eq box26369_13_gram65_run (by decide +kernel)

def box26369_13_gram63 : Tree 12 := .split 4 0x7341327071407130 4 7 (-50342003818984) box26369_13_gram64 box26369_13_gram65
private theorem box26369_13_gram63_checked : box26369_13_gram63.checkToFrom row26369Orientation.signs (fun _ => false) box26369_13_gram62_left = true :=
  Tree.checkToFrom_split_eq box26369_13_gram63_run box26369_13_gram63_left_eq box26369_13_gram63_right_eq box26369_13_gram64_checked box26369_13_gram65_checked

private def box26369_13_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_13_gram62_right.bind (run row26369Orientation.signs 5 0x21303270734071307320))).map Grid.toRows)
private def box26369_13_gram66_run0 : Option (Grid 12) := box26369_13_gram66_run0Rows.map Grid.ofRows
private theorem box26369_13_gram66_run0_eq : (box26369_13_gram62_right.bind (run row26369Orientation.signs 5 0x21303270734071307320)) = box26369_13_gram66_run0 := by decide +kernel

private theorem box26369_13_gram66_run : box26369_13_gram62_right.bind (run row26369Orientation.signs 5 0x21303270734071307320) = box26369_13_gram66_run0 :=
  box26369_13_gram66_run0_eq

private def box26369_13_gram66_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_13_gram66_run0 0 0 4 7 (-50342003818984) false).map Grid.toRows)
private def box26369_13_gram66_left : Option (Grid 12) := box26369_13_gram66_leftRows.map Grid.ofRows
private theorem box26369_13_gram66_left_eq : splitChild? row26369Orientation.signs box26369_13_gram66_run0 0 0 4 7 (-50342003818984) false = box26369_13_gram66_left := by decide +kernel

private def box26369_13_gram66_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_13_gram66_run0 0 0 4 7 (-50342003818984) true).map Grid.toRows)
private def box26369_13_gram66_right : Option (Grid 12) := box26369_13_gram66_rightRows.map Grid.ofRows
private theorem box26369_13_gram66_right_eq : splitChild? row26369Orientation.signs box26369_13_gram66_run0 0 0 4 7 (-50342003818984) true = box26369_13_gram66_right := by decide +kernel

private def box26369_13_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_13_gram66_left.bind (run row26369Orientation.signs 28 0x9541541091a550a3a043a93250a1a051a497a387a187a395a074a982a832a497a395a3749283a982a47182712130a497a387327073407140))).map Grid.toRows)
private def box26369_13_gram67_run0 : Option (Grid 12) := box26369_13_gram67_run0Rows.map Grid.ofRows
private theorem box26369_13_gram67_run0_eq : (box26369_13_gram66_left.bind (run row26369Orientation.signs 28 0x9541541091a550a3a043a93250a1a051a497a387a187a395a074a982a832a497a395a3749283a982a47182712130a497a387327073407140)) = box26369_13_gram67_run0 := by decide +kernel

private theorem box26369_13_gram67_run : box26369_13_gram66_left.bind (run row26369Orientation.signs 28 0x9541541091a550a3a043a93250a1a051a497a387a187a395a074a982a832a497a395a3749283a982a47182712130a497a387327073407140) = box26369_13_gram67_run0 :=
  box26369_13_gram67_run0_eq

def box26369_13_gram67 : Tree 12 := .close 28 0x9541541091a550a3a043a93250a1a051a497a387a187a395a074a982a832a497a395a3749283a982a47182712130a497a387327073407140
private theorem box26369_13_gram67_checked : box26369_13_gram67.checkToFrom row26369Orientation.signs (fun _ => false) box26369_13_gram66_left = true :=
  Tree.checkToFrom_close_eq box26369_13_gram67_run (by decide +kernel)

private def box26369_13_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_13_gram66_right.bind (run row26369Orientation.signs 32 0x95a3a953a982a832927182719231218091a5a39581438043a9828072928182712180843084a791a58043a982a43084a7a387a187a087a07480438072a832a471a497a387a187a39592838073a982a872a3728471827173407140))).map Grid.toRows)
private def box26369_13_gram68_run0 : Option (Grid 12) := box26369_13_gram68_run0Rows.map Grid.ofRows
private theorem box26369_13_gram68_run0_eq : (box26369_13_gram66_right.bind (run row26369Orientation.signs 32 0x95a3a953a982a832927182719231218091a5a39581438043a9828072928182712180843084a791a58043a982a43084a7a387a187a087a07480438072a832a471a497a387a187a39592838073a982a872a3728471827173407140)) = box26369_13_gram68_run0 := by decide +kernel

private def box26369_13_gram68_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_13_gram68_run0.bind (run row26369Orientation.signs 13 0x95a3a953a982a832927182719231218091a5a39581438043a982))).map Grid.toRows)
private def box26369_13_gram68_run32 : Option (Grid 12) := box26369_13_gram68_run32Rows.map Grid.ofRows
private theorem box26369_13_gram68_run32_eq : (box26369_13_gram68_run0.bind (run row26369Orientation.signs 13 0x95a3a953a982a832927182719231218091a5a39581438043a982)) = box26369_13_gram68_run32 := by decide +kernel

private theorem box26369_13_gram68_run : box26369_13_gram66_right.bind (run row26369Orientation.signs 45 0x95a3a953a982a832927182719231218091a5a39581438043a9828072928182712180843084a791a58043a982a43084a7a387a187a087a07480438072a832a471a497a387a187a39592838073a982a872a3728471827173407140) = box26369_13_gram68_run32 :=
  run_from_eq row26369Orientation.signs 32 13 0x95a3a953a982a832927182719231218091a5a39581438043a9828072928182712180843084a791a58043a982a43084a7a387a187a087a07480438072a832a471a497a387a187a39592838073a982a872a3728471827173407140 box26369_13_gram68_run0_eq (box26369_13_gram68_run32_eq)

def box26369_13_gram68 : Tree 12 := .close 45 0x95a3a953a982a832927182719231218091a5a39581438043a9828072928182712180843084a791a58043a982a43084a7a387a187a087a07480438072a832a471a497a387a187a39592838073a982a872a3728471827173407140
private theorem box26369_13_gram68_checked : box26369_13_gram68.checkToFrom row26369Orientation.signs (fun _ => false) box26369_13_gram66_right = true :=
  Tree.checkToFrom_close_eq box26369_13_gram68_run (by decide +kernel)

def box26369_13_gram66 : Tree 12 := .split 5 0x21303270734071307320 4 7 (-50342003818984) box26369_13_gram67 box26369_13_gram68
private theorem box26369_13_gram66_checked : box26369_13_gram66.checkToFrom row26369Orientation.signs (fun _ => false) box26369_13_gram62_right = true :=
  Tree.checkToFrom_split_eq box26369_13_gram66_run box26369_13_gram66_left_eq box26369_13_gram66_right_eq box26369_13_gram67_checked box26369_13_gram68_checked

def box26369_13_gram62 : Tree 12 := .split 0 0x0 0 7 (186300274118917) box26369_13_gram63 box26369_13_gram66
private theorem box26369_13_gram62_checked : box26369_13_gram62.checkToFrom row26369Orientation.signs (fun _ => false) box26369_13_gram54_right = true :=
  Tree.checkToFrom_split_eq box26369_13_gram62_run box26369_13_gram62_left_eq box26369_13_gram62_right_eq box26369_13_gram63_checked box26369_13_gram66_checked

def box26369_13_gram54 : Tree 12 := .split 0 0x0 4 7 (-73001715535640) box26369_13_gram55 box26369_13_gram62
private theorem box26369_13_gram54_checked : box26369_13_gram54.checkToFrom row26369Orientation.signs (fun _ => false) box26369_13_gram38_right = true :=
  Tree.checkToFrom_split_eq box26369_13_gram54_run box26369_13_gram54_left_eq box26369_13_gram54_right_eq box26369_13_gram55_checked box26369_13_gram62_checked

def box26369_13_gram38 : Tree 12 := .split 0 0x0 0 7 (163640562402261) box26369_13_gram39 box26369_13_gram54
private theorem box26369_13_gram38_checked : box26369_13_gram38.checkToFrom row26369Orientation.signs (fun _ => false) box26369_13_gram26_right = true :=
  Tree.checkToFrom_split_eq box26369_13_gram38_run box26369_13_gram38_left_eq box26369_13_gram38_right_eq box26369_13_gram39_checked box26369_13_gram54_checked

def box26369_13_gram26 : Tree 12 := .split 0 0x0 4 7 (-118321138968951) box26369_13_gram27 box26369_13_gram38
theorem box26369_13_gram26_checked : box26369_13_gram26.checkToFrom row26369Orientation.signs (fun _ => false) box26369_13_gram0_right = true :=
  Tree.checkToFrom_split_eq box26369_13_gram26_run box26369_13_gram26_left_eq box26369_13_gram26_right_eq box26369_13_gram27_checked box26369_13_gram38_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
