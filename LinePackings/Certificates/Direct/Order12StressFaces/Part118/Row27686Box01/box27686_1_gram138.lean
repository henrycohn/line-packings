module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box01.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box01.Bounds

/-! # Gram checks for row 27686 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_1_gram138_run : box27686_1_gram137_left.bind (run row27686Orientation.signs 0 0x0) = box27686_1_gram137_left :=
  run_from_zero row27686Orientation.signs 0 box27686_1_gram137_left

private def box27686_1_gram138_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram137_left 0 0 3 7 (-38713102795591) false).map Grid.toRows)
private def box27686_1_gram138_left : Option (Grid 12) := box27686_1_gram138_leftRows.map Grid.ofRows
private theorem box27686_1_gram138_left_eq : splitChild? row27686Orientation.signs box27686_1_gram137_left 0 0 3 7 (-38713102795591) false = box27686_1_gram138_left := by decide +kernel

private def box27686_1_gram138_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram137_left 0 0 3 7 (-38713102795591) true).map Grid.toRows)
private def box27686_1_gram138_right : Option (Grid 12) := box27686_1_gram138_rightRows.map Grid.ofRows
private theorem box27686_1_gram138_right_eq : splitChild? row27686Orientation.signs box27686_1_gram137_left 0 0 3 7 (-38713102795591) true = box27686_1_gram138_right := by decide +kernel

private theorem box27686_1_gram139_run : box27686_1_gram138_left.bind (run row27686Orientation.signs 0 0x0) = box27686_1_gram138_left :=
  run_from_zero row27686Orientation.signs 0 box27686_1_gram138_left

private def box27686_1_gram139_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram138_left 0 0 1 7 (-61648127543458) false).map Grid.toRows)
private def box27686_1_gram139_left : Option (Grid 12) := box27686_1_gram139_leftRows.map Grid.ofRows
private theorem box27686_1_gram139_left_eq : splitChild? row27686Orientation.signs box27686_1_gram138_left 0 0 1 7 (-61648127543458) false = box27686_1_gram139_left := by decide +kernel

private def box27686_1_gram139_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram138_left 0 0 1 7 (-61648127543458) true).map Grid.toRows)
private def box27686_1_gram139_right : Option (Grid 12) := box27686_1_gram139_rightRows.map Grid.ofRows
private theorem box27686_1_gram139_right_eq : splitChild? row27686Orientation.signs box27686_1_gram138_left 0 0 1 7 (-61648127543458) true = box27686_1_gram139_right := by decide +kernel

private theorem box27686_1_gram140_run : box27686_1_gram139_left.bind (run row27686Orientation.signs 0 0x0) = box27686_1_gram139_left :=
  run_from_zero row27686Orientation.signs 0 box27686_1_gram139_left

private def box27686_1_gram140_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram139_left 0 0 1 10 (61648127543458) false).map Grid.toRows)
private def box27686_1_gram140_left : Option (Grid 12) := box27686_1_gram140_leftRows.map Grid.ofRows
private theorem box27686_1_gram140_left_eq : splitChild? row27686Orientation.signs box27686_1_gram139_left 0 0 1 10 (61648127543458) false = box27686_1_gram140_left := by decide +kernel

private def box27686_1_gram140_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram139_left 0 0 1 10 (61648127543458) true).map Grid.toRows)
private def box27686_1_gram140_right : Option (Grid 12) := box27686_1_gram140_rightRows.map Grid.ofRows
private theorem box27686_1_gram140_right_eq : splitChild? row27686Orientation.signs box27686_1_gram139_left 0 0 1 10 (61648127543458) true = box27686_1_gram140_right := by decide +kernel

private theorem box27686_1_gram141_run : box27686_1_gram140_left.bind (run row27686Orientation.signs 0 0x0) = box27686_1_gram140_left :=
  run_from_zero row27686Orientation.signs 0 box27686_1_gram140_left

private def box27686_1_gram141_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram140_left 0 0 1 7 (-85399659460456) false).map Grid.toRows)
private def box27686_1_gram141_left : Option (Grid 12) := box27686_1_gram141_leftRows.map Grid.ofRows
private theorem box27686_1_gram141_left_eq : splitChild? row27686Orientation.signs box27686_1_gram140_left 0 0 1 7 (-85399659460456) false = box27686_1_gram141_left := by decide +kernel

private def box27686_1_gram141_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram140_left 0 0 1 7 (-85399659460456) true).map Grid.toRows)
private def box27686_1_gram141_right : Option (Grid 12) := box27686_1_gram141_rightRows.map Grid.ofRows
private theorem box27686_1_gram141_right_eq : splitChild? row27686Orientation.signs box27686_1_gram140_left 0 0 1 7 (-85399659460456) true = box27686_1_gram141_right := by decide +kernel

private def box27686_1_gram142_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram141_left.bind (run row27686Orientation.signs 7 0x71434371734143a7a471a3717341))).map Grid.toRows)
private def box27686_1_gram142_run0 : Option (Grid 12) := box27686_1_gram142_run0Rows.map Grid.ofRows
private theorem box27686_1_gram142_run0_eq : (box27686_1_gram141_left.bind (run row27686Orientation.signs 7 0x71434371734143a7a471a3717341)) = box27686_1_gram142_run0 := by decide +kernel

private theorem box27686_1_gram142_run : box27686_1_gram141_left.bind (run row27686Orientation.signs 7 0x71434371734143a7a471a3717341) = box27686_1_gram142_run0 :=
  box27686_1_gram142_run0_eq

def box27686_1_gram142 : Tree 12 := .close 7 0x71434371734143a7a471a3717341
private theorem box27686_1_gram142_checked : box27686_1_gram142.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram141_left = true :=
  Tree.checkToFrom_close_eq box27686_1_gram142_run (by decide +kernel)

private def box27686_1_gram143_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram141_right.bind (run row27686Orientation.signs 24 0x807487938493807370324391809198718471974173413270732084a743a7a3877094917487a1a471a371734197317031))).map Grid.toRows)
private def box27686_1_gram143_run0 : Option (Grid 12) := box27686_1_gram143_run0Rows.map Grid.ofRows
private theorem box27686_1_gram143_run0_eq : (box27686_1_gram141_right.bind (run row27686Orientation.signs 24 0x807487938493807370324391809198718471974173413270732084a743a7a3877094917487a1a471a371734197317031)) = box27686_1_gram143_run0 := by decide +kernel

private theorem box27686_1_gram143_run : box27686_1_gram141_right.bind (run row27686Orientation.signs 24 0x807487938493807370324391809198718471974173413270732084a743a7a3877094917487a1a471a371734197317031) = box27686_1_gram143_run0 :=
  box27686_1_gram143_run0_eq

def box27686_1_gram143 : Tree 12 := .close 24 0x807487938493807370324391809198718471974173413270732084a743a7a3877094917487a1a471a371734197317031
private theorem box27686_1_gram143_checked : box27686_1_gram143.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram141_right = true :=
  Tree.checkToFrom_close_eq box27686_1_gram143_run (by decide +kernel)

def box27686_1_gram141 : Tree 12 := .split 0 0x0 1 7 (-85399659460456) box27686_1_gram142 box27686_1_gram143
private theorem box27686_1_gram141_checked : box27686_1_gram141.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram140_left = true :=
  Tree.checkToFrom_split_eq box27686_1_gram141_run box27686_1_gram141_left_eq box27686_1_gram141_right_eq box27686_1_gram142_checked box27686_1_gram143_checked

private def box27686_1_gram144_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram140_right.bind (run row27686Orientation.signs 1 0x75a1))).map Grid.toRows)
private def box27686_1_gram144_run0 : Option (Grid 12) := box27686_1_gram144_run0Rows.map Grid.ofRows
private theorem box27686_1_gram144_run0_eq : (box27686_1_gram140_right.bind (run row27686Orientation.signs 1 0x75a1)) = box27686_1_gram144_run0 := by decide +kernel

private theorem box27686_1_gram144_run : box27686_1_gram140_right.bind (run row27686Orientation.signs 1 0x75a1) = box27686_1_gram144_run0 :=
  box27686_1_gram144_run0_eq

private def box27686_1_gram144_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram144_run0 0 0 1 7 (-85399659460456) false).map Grid.toRows)
private def box27686_1_gram144_left : Option (Grid 12) := box27686_1_gram144_leftRows.map Grid.ofRows
private theorem box27686_1_gram144_left_eq : splitChild? row27686Orientation.signs box27686_1_gram144_run0 0 0 1 7 (-85399659460456) false = box27686_1_gram144_left := by decide +kernel

private def box27686_1_gram144_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram144_run0 0 0 1 7 (-85399659460456) true).map Grid.toRows)
private def box27686_1_gram144_right : Option (Grid 12) := box27686_1_gram144_rightRows.map Grid.ofRows
private theorem box27686_1_gram144_right_eq : splitChild? row27686Orientation.signs box27686_1_gram144_run0 0 0 1 7 (-85399659460456) true = box27686_1_gram144_right := by decide +kernel

private def box27686_1_gram145_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram144_left.bind (run row27686Orientation.signs 3 0x734143755471))).map Grid.toRows)
private def box27686_1_gram145_run0 : Option (Grid 12) := box27686_1_gram145_run0Rows.map Grid.ofRows
private theorem box27686_1_gram145_run0_eq : (box27686_1_gram144_left.bind (run row27686Orientation.signs 3 0x734143755471)) = box27686_1_gram145_run0 := by decide +kernel

private theorem box27686_1_gram145_run : box27686_1_gram144_left.bind (run row27686Orientation.signs 3 0x734143755471) = box27686_1_gram145_run0 :=
  box27686_1_gram145_run0_eq

def box27686_1_gram145 : Tree 12 := .close 3 0x734143755471
private theorem box27686_1_gram145_checked : box27686_1_gram145.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram144_left = true :=
  Tree.checkToFrom_close_eq box27686_1_gram145_run (by decide +kernel)

private def box27686_1_gram146_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram144_right.bind (run row27686Orientation.signs 6 0x7341437575a375a154a1a471))).map Grid.toRows)
private def box27686_1_gram146_run0 : Option (Grid 12) := box27686_1_gram146_run0Rows.map Grid.ofRows
private theorem box27686_1_gram146_run0_eq : (box27686_1_gram144_right.bind (run row27686Orientation.signs 6 0x7341437575a375a154a1a471)) = box27686_1_gram146_run0 := by decide +kernel

private theorem box27686_1_gram146_run : box27686_1_gram144_right.bind (run row27686Orientation.signs 6 0x7341437575a375a154a1a471) = box27686_1_gram146_run0 :=
  box27686_1_gram146_run0_eq

def box27686_1_gram146 : Tree 12 := .close 6 0x7341437575a375a154a1a471
private theorem box27686_1_gram146_checked : box27686_1_gram146.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram144_right = true :=
  Tree.checkToFrom_close_eq box27686_1_gram146_run (by decide +kernel)

def box27686_1_gram144 : Tree 12 := .split 1 0x75a1 1 7 (-85399659460456) box27686_1_gram145 box27686_1_gram146
private theorem box27686_1_gram144_checked : box27686_1_gram144.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram140_right = true :=
  Tree.checkToFrom_split_eq box27686_1_gram144_run box27686_1_gram144_left_eq box27686_1_gram144_right_eq box27686_1_gram145_checked box27686_1_gram146_checked

def box27686_1_gram140 : Tree 12 := .split 0 0x0 1 10 (61648127543458) box27686_1_gram141 box27686_1_gram144
private theorem box27686_1_gram140_checked : box27686_1_gram140.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram139_left = true :=
  Tree.checkToFrom_split_eq box27686_1_gram140_run box27686_1_gram140_left_eq box27686_1_gram140_right_eq box27686_1_gram141_checked box27686_1_gram144_checked

private def box27686_1_gram147_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram139_right.bind (run row27686Orientation.signs 20 0x70212170213071203210217370327031327021307320703270313270732070327031327073207031))).map Grid.toRows)
private def box27686_1_gram147_run0 : Option (Grid 12) := box27686_1_gram147_run0Rows.map Grid.ofRows
private theorem box27686_1_gram147_run0_eq : (box27686_1_gram139_right.bind (run row27686Orientation.signs 20 0x70212170213071203210217370327031327021307320703270313270732070327031327073207031)) = box27686_1_gram147_run0 := by decide +kernel

private theorem box27686_1_gram147_run : box27686_1_gram139_right.bind (run row27686Orientation.signs 20 0x70212170213071203210217370327031327021307320703270313270732070327031327073207031) = box27686_1_gram147_run0 :=
  box27686_1_gram147_run0_eq

def box27686_1_gram147 : Tree 12 := .close 20 0x70212170213071203210217370327031327021307320703270313270732070327031327073207031
private theorem box27686_1_gram147_checked : box27686_1_gram147.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram139_right = true :=
  Tree.checkToFrom_close_eq box27686_1_gram147_run (by decide +kernel)

def box27686_1_gram139 : Tree 12 := .split 0 0x0 1 7 (-61648127543458) box27686_1_gram140 box27686_1_gram147
private theorem box27686_1_gram139_checked : box27686_1_gram139.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram138_left = true :=
  Tree.checkToFrom_split_eq box27686_1_gram139_run box27686_1_gram139_left_eq box27686_1_gram139_right_eq box27686_1_gram140_checked box27686_1_gram147_checked

private def box27686_1_gram148_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram138_right.bind (run row27686Orientation.signs 1 0x7032))).map Grid.toRows)
private def box27686_1_gram148_run0 : Option (Grid 12) := box27686_1_gram148_run0Rows.map Grid.ofRows
private theorem box27686_1_gram148_run0_eq : (box27686_1_gram138_right.bind (run row27686Orientation.signs 1 0x7032)) = box27686_1_gram148_run0 := by decide +kernel

private theorem box27686_1_gram148_run : box27686_1_gram138_right.bind (run row27686Orientation.signs 1 0x7032) = box27686_1_gram148_run0 :=
  box27686_1_gram148_run0_eq

private def box27686_1_gram148_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram148_run0 0 0 1 7 (-61648127543458) false).map Grid.toRows)
private def box27686_1_gram148_left : Option (Grid 12) := box27686_1_gram148_leftRows.map Grid.ofRows
private theorem box27686_1_gram148_left_eq : splitChild? row27686Orientation.signs box27686_1_gram148_run0 0 0 1 7 (-61648127543458) false = box27686_1_gram148_left := by decide +kernel

private def box27686_1_gram148_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram148_run0 0 0 1 7 (-61648127543458) true).map Grid.toRows)
private def box27686_1_gram148_right : Option (Grid 12) := box27686_1_gram148_rightRows.map Grid.ofRows
private theorem box27686_1_gram148_right_eq : splitChild? row27686Orientation.signs box27686_1_gram148_run0 0 0 1 7 (-61648127543458) true = box27686_1_gram148_right := by decide +kernel

private theorem box27686_1_gram149_run : box27686_1_gram148_left.bind (run row27686Orientation.signs 0 0x0) = box27686_1_gram148_left :=
  run_from_zero row27686Orientation.signs 0 box27686_1_gram148_left

private def box27686_1_gram149_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram148_left 0 0 1 10 (61648127543458) false).map Grid.toRows)
private def box27686_1_gram149_left : Option (Grid 12) := box27686_1_gram149_leftRows.map Grid.ofRows
private theorem box27686_1_gram149_left_eq : splitChild? row27686Orientation.signs box27686_1_gram148_left 0 0 1 10 (61648127543458) false = box27686_1_gram149_left := by decide +kernel

private def box27686_1_gram149_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram148_left 0 0 1 10 (61648127543458) true).map Grid.toRows)
private def box27686_1_gram149_right : Option (Grid 12) := box27686_1_gram149_rightRows.map Grid.ofRows
private theorem box27686_1_gram149_right_eq : splitChild? row27686Orientation.signs box27686_1_gram148_left 0 0 1 10 (61648127543458) true = box27686_1_gram149_right := by decide +kernel

private theorem box27686_1_gram150_run : box27686_1_gram149_left.bind (run row27686Orientation.signs 0 0x0) = box27686_1_gram149_left :=
  run_from_zero row27686Orientation.signs 0 box27686_1_gram149_left

private def box27686_1_gram150_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram149_left 0 0 3 7 (-14426060611487) false).map Grid.toRows)
private def box27686_1_gram150_left : Option (Grid 12) := box27686_1_gram150_leftRows.map Grid.ofRows
private theorem box27686_1_gram150_left_eq : splitChild? row27686Orientation.signs box27686_1_gram149_left 0 0 3 7 (-14426060611487) false = box27686_1_gram150_left := by decide +kernel

private def box27686_1_gram150_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram149_left 0 0 3 7 (-14426060611487) true).map Grid.toRows)
private def box27686_1_gram150_right : Option (Grid 12) := box27686_1_gram150_rightRows.map Grid.ofRows
private theorem box27686_1_gram150_right_eq : splitChild? row27686Orientation.signs box27686_1_gram149_left 0 0 3 7 (-14426060611487) true = box27686_1_gram150_right := by decide +kernel

private def box27686_1_gram151_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram150_left.bind (run row27686Orientation.signs 5 0x32702130703270313270))).map Grid.toRows)
private def box27686_1_gram151_run0 : Option (Grid 12) := box27686_1_gram151_run0Rows.map Grid.ofRows
private theorem box27686_1_gram151_run0_eq : (box27686_1_gram150_left.bind (run row27686Orientation.signs 5 0x32702130703270313270)) = box27686_1_gram151_run0 := by decide +kernel

private theorem box27686_1_gram151_run : box27686_1_gram150_left.bind (run row27686Orientation.signs 5 0x32702130703270313270) = box27686_1_gram151_run0 :=
  box27686_1_gram151_run0_eq

private def box27686_1_gram151_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram151_run0 0 0 1 7 (-85399659460456) false).map Grid.toRows)
private def box27686_1_gram151_left : Option (Grid 12) := box27686_1_gram151_leftRows.map Grid.ofRows
private theorem box27686_1_gram151_left_eq : splitChild? row27686Orientation.signs box27686_1_gram151_run0 0 0 1 7 (-85399659460456) false = box27686_1_gram151_left := by decide +kernel

private def box27686_1_gram151_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram151_run0 0 0 1 7 (-85399659460456) true).map Grid.toRows)
private def box27686_1_gram151_right : Option (Grid 12) := box27686_1_gram151_rightRows.map Grid.ofRows
private theorem box27686_1_gram151_right_eq : splitChild? row27686Orientation.signs box27686_1_gram151_run0 0 0 1 7 (-85399659460456) true = box27686_1_gram151_right := by decide +kernel

private def box27686_1_gram152_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram151_left.bind (run row27686Orientation.signs 19 0x987387a19831974087a3a3719741734140319143437143919173974191739741917497317031))).map Grid.toRows)
private def box27686_1_gram152_run0 : Option (Grid 12) := box27686_1_gram152_run0Rows.map Grid.ofRows
private theorem box27686_1_gram152_run0_eq : (box27686_1_gram151_left.bind (run row27686Orientation.signs 19 0x987387a19831974087a3a3719741734140319143437143919173974191739741917497317031)) = box27686_1_gram152_run0 := by decide +kernel

private theorem box27686_1_gram152_run : box27686_1_gram151_left.bind (run row27686Orientation.signs 19 0x987387a19831974087a3a3719741734140319143437143919173974191739741917497317031) = box27686_1_gram152_run0 :=
  box27686_1_gram152_run0_eq

def box27686_1_gram152 : Tree 12 := .close 19 0x987387a19831974087a3a3719741734140319143437143919173974191739741917497317031
private theorem box27686_1_gram152_checked : box27686_1_gram152.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram151_left = true :=
  Tree.checkToFrom_close_eq box27686_1_gram152_run (by decide +kernel)

private def box27686_1_gram153_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram151_right.bind (run row27686Orientation.signs 28 0x91709740408780947094908491749074849397838073703287a143814081987184719741321084a7917481732173807387a1a47197317031))).map Grid.toRows)
private def box27686_1_gram153_run0 : Option (Grid 12) := box27686_1_gram153_run0Rows.map Grid.ofRows
private theorem box27686_1_gram153_run0_eq : (box27686_1_gram151_right.bind (run row27686Orientation.signs 28 0x91709740408780947094908491749074849397838073703287a143814081987184719741321084a7917481732173807387a1a47197317031)) = box27686_1_gram153_run0 := by decide +kernel

private theorem box27686_1_gram153_run : box27686_1_gram151_right.bind (run row27686Orientation.signs 28 0x91709740408780947094908491749074849397838073703287a143814081987184719741321084a7917481732173807387a1a47197317031) = box27686_1_gram153_run0 :=
  box27686_1_gram153_run0_eq

def box27686_1_gram153 : Tree 12 := .close 28 0x91709740408780947094908491749074849397838073703287a143814081987184719741321084a7917481732173807387a1a47197317031
private theorem box27686_1_gram153_checked : box27686_1_gram153.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram151_right = true :=
  Tree.checkToFrom_close_eq box27686_1_gram153_run (by decide +kernel)

def box27686_1_gram151 : Tree 12 := .split 5 0x32702130703270313270 1 7 (-85399659460456) box27686_1_gram152 box27686_1_gram153
private theorem box27686_1_gram151_checked : box27686_1_gram151.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram150_left = true :=
  Tree.checkToFrom_split_eq box27686_1_gram151_run box27686_1_gram151_left_eq box27686_1_gram151_right_eq box27686_1_gram152_checked box27686_1_gram153_checked

private theorem box27686_1_gram154_run : box27686_1_gram150_right.bind (run row27686Orientation.signs 0 0x0) = box27686_1_gram150_right :=
  run_from_zero row27686Orientation.signs 0 box27686_1_gram150_right

private def box27686_1_gram154_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram150_right 0 0 1 7 (-85399659460456) false).map Grid.toRows)
private def box27686_1_gram154_left : Option (Grid 12) := box27686_1_gram154_leftRows.map Grid.ofRows
private theorem box27686_1_gram154_left_eq : splitChild? row27686Orientation.signs box27686_1_gram150_right 0 0 1 7 (-85399659460456) false = box27686_1_gram154_left := by decide +kernel

private def box27686_1_gram154_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram150_right 0 0 1 7 (-85399659460456) true).map Grid.toRows)
private def box27686_1_gram154_right : Option (Grid 12) := box27686_1_gram154_rightRows.map Grid.ofRows
private theorem box27686_1_gram154_right_eq : splitChild? row27686Orientation.signs box27686_1_gram150_right 0 0 1 7 (-85399659460456) true = box27686_1_gram154_right := by decide +kernel

private def box27686_1_gram155_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram154_left.bind (run row27686Orientation.signs 2 0x84717031))).map Grid.toRows)
private def box27686_1_gram155_run0 : Option (Grid 12) := box27686_1_gram155_run0Rows.map Grid.ofRows
private theorem box27686_1_gram155_run0_eq : (box27686_1_gram154_left.bind (run row27686Orientation.signs 2 0x84717031)) = box27686_1_gram155_run0 := by decide +kernel

private theorem box27686_1_gram155_run : box27686_1_gram154_left.bind (run row27686Orientation.signs 2 0x84717031) = box27686_1_gram155_run0 :=
  box27686_1_gram155_run0_eq

private def box27686_1_gram155_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram155_run0 0 0 1 10 (37896595626460) false).map Grid.toRows)
private def box27686_1_gram155_left : Option (Grid 12) := box27686_1_gram155_leftRows.map Grid.ofRows
private theorem box27686_1_gram155_left_eq : splitChild? row27686Orientation.signs box27686_1_gram155_run0 0 0 1 10 (37896595626460) false = box27686_1_gram155_left := by decide +kernel

private def box27686_1_gram155_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram155_run0 0 0 1 10 (37896595626460) true).map Grid.toRows)
private def box27686_1_gram155_right : Option (Grid 12) := box27686_1_gram155_rightRows.map Grid.ofRows
private theorem box27686_1_gram155_right_eq : splitChild? row27686Orientation.signs box27686_1_gram155_run0 0 0 1 10 (37896595626460) true = box27686_1_gram155_right := by decide +kernel

private def box27686_1_gram156_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram155_left.bind (run row27686Orientation.signs 8 0x874184909840983084a7807387a1a471))).map Grid.toRows)
private def box27686_1_gram156_run0 : Option (Grid 12) := box27686_1_gram156_run0Rows.map Grid.ofRows
private theorem box27686_1_gram156_run0_eq : (box27686_1_gram155_left.bind (run row27686Orientation.signs 8 0x874184909840983084a7807387a1a471)) = box27686_1_gram156_run0 := by decide +kernel

private theorem box27686_1_gram156_run : box27686_1_gram155_left.bind (run row27686Orientation.signs 8 0x874184909840983084a7807387a1a471) = box27686_1_gram156_run0 :=
  box27686_1_gram156_run0_eq

def box27686_1_gram156 : Tree 12 := .close 8 0x874184909840983084a7807387a1a471
private theorem box27686_1_gram156_checked : box27686_1_gram156.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram155_left = true :=
  Tree.checkToFrom_close_eq box27686_1_gram156_run (by decide +kernel)

private def box27686_1_gram157_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram155_right.bind (run row27686Orientation.signs 13 0x849384a143719840983084a743758173807387a175a154a1a471))).map Grid.toRows)
private def box27686_1_gram157_run0 : Option (Grid 12) := box27686_1_gram157_run0Rows.map Grid.ofRows
private theorem box27686_1_gram157_run0_eq : (box27686_1_gram155_right.bind (run row27686Orientation.signs 13 0x849384a143719840983084a743758173807387a175a154a1a471)) = box27686_1_gram157_run0 := by decide +kernel

private theorem box27686_1_gram157_run : box27686_1_gram155_right.bind (run row27686Orientation.signs 13 0x849384a143719840983084a743758173807387a175a154a1a471) = box27686_1_gram157_run0 :=
  box27686_1_gram157_run0_eq

def box27686_1_gram157 : Tree 12 := .close 13 0x849384a143719840983084a743758173807387a175a154a1a471
private theorem box27686_1_gram157_checked : box27686_1_gram157.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram155_right = true :=
  Tree.checkToFrom_close_eq box27686_1_gram157_run (by decide +kernel)

def box27686_1_gram155 : Tree 12 := .split 2 0x84717031 1 10 (37896595626460) box27686_1_gram156 box27686_1_gram157
private theorem box27686_1_gram155_checked : box27686_1_gram155.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram154_left = true :=
  Tree.checkToFrom_split_eq box27686_1_gram155_run box27686_1_gram155_left_eq box27686_1_gram155_right_eq box27686_1_gram156_checked box27686_1_gram157_checked

private def box27686_1_gram158_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram154_right.bind (run row27686Orientation.signs 13 0x981091749783807387a19840983084a78173807387a1a4718471))).map Grid.toRows)
private def box27686_1_gram158_run0 : Option (Grid 12) := box27686_1_gram158_run0Rows.map Grid.ofRows
private theorem box27686_1_gram158_run0_eq : (box27686_1_gram154_right.bind (run row27686Orientation.signs 13 0x981091749783807387a19840983084a78173807387a1a4718471)) = box27686_1_gram158_run0 := by decide +kernel

private theorem box27686_1_gram158_run : box27686_1_gram154_right.bind (run row27686Orientation.signs 13 0x981091749783807387a19840983084a78173807387a1a4718471) = box27686_1_gram158_run0 :=
  box27686_1_gram158_run0_eq

def box27686_1_gram158 : Tree 12 := .close 13 0x981091749783807387a19840983084a78173807387a1a4718471
private theorem box27686_1_gram158_checked : box27686_1_gram158.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram154_right = true :=
  Tree.checkToFrom_close_eq box27686_1_gram158_run (by decide +kernel)

def box27686_1_gram154 : Tree 12 := .split 0 0x0 1 7 (-85399659460456) box27686_1_gram155 box27686_1_gram158
private theorem box27686_1_gram154_checked : box27686_1_gram154.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram150_right = true :=
  Tree.checkToFrom_split_eq box27686_1_gram154_run box27686_1_gram154_left_eq box27686_1_gram154_right_eq box27686_1_gram155_checked box27686_1_gram158_checked

def box27686_1_gram150 : Tree 12 := .split 0 0x0 3 7 (-14426060611487) box27686_1_gram151 box27686_1_gram154
private theorem box27686_1_gram150_checked : box27686_1_gram150.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram149_left = true :=
  Tree.checkToFrom_split_eq box27686_1_gram150_run box27686_1_gram150_left_eq box27686_1_gram150_right_eq box27686_1_gram151_checked box27686_1_gram154_checked

private def box27686_1_gram159_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram149_right.bind (run row27686Orientation.signs 1 0x75a1))).map Grid.toRows)
private def box27686_1_gram159_run0 : Option (Grid 12) := box27686_1_gram159_run0Rows.map Grid.ofRows
private theorem box27686_1_gram159_run0_eq : (box27686_1_gram149_right.bind (run row27686Orientation.signs 1 0x75a1)) = box27686_1_gram159_run0 := by decide +kernel

private theorem box27686_1_gram159_run : box27686_1_gram149_right.bind (run row27686Orientation.signs 1 0x75a1) = box27686_1_gram159_run0 :=
  box27686_1_gram159_run0_eq

private def box27686_1_gram159_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram159_run0 0 0 3 7 (-14426060611487) false).map Grid.toRows)
private def box27686_1_gram159_left : Option (Grid 12) := box27686_1_gram159_leftRows.map Grid.ofRows
private theorem box27686_1_gram159_left_eq : splitChild? row27686Orientation.signs box27686_1_gram159_run0 0 0 3 7 (-14426060611487) false = box27686_1_gram159_left := by decide +kernel

private def box27686_1_gram159_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram159_run0 0 0 3 7 (-14426060611487) true).map Grid.toRows)
private def box27686_1_gram159_right : Option (Grid 12) := box27686_1_gram159_rightRows.map Grid.ofRows
private theorem box27686_1_gram159_right_eq : splitChild? row27686Orientation.signs box27686_1_gram159_run0 0 0 3 7 (-14426060611487) true = box27686_1_gram159_right := by decide +kernel

private theorem box27686_1_gram160_run : box27686_1_gram159_left.bind (run row27686Orientation.signs 0 0x0) = box27686_1_gram159_left :=
  run_from_zero row27686Orientation.signs 0 box27686_1_gram159_left

private def box27686_1_gram160_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram159_left 0 0 1 7 (-85399659460456) false).map Grid.toRows)
private def box27686_1_gram160_left : Option (Grid 12) := box27686_1_gram160_leftRows.map Grid.ofRows
private theorem box27686_1_gram160_left_eq : splitChild? row27686Orientation.signs box27686_1_gram159_left 0 0 1 7 (-85399659460456) false = box27686_1_gram160_left := by decide +kernel

private def box27686_1_gram160_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram159_left 0 0 1 7 (-85399659460456) true).map Grid.toRows)
private def box27686_1_gram160_right : Option (Grid 12) := box27686_1_gram160_rightRows.map Grid.ofRows
private theorem box27686_1_gram160_right_eq : splitChild? row27686Orientation.signs box27686_1_gram159_left 0 0 1 7 (-85399659460456) true = box27686_1_gram160_right := by decide +kernel

private def box27686_1_gram161_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram160_left.bind (run row27686Orientation.signs 26 0x109491749783987387a173a887a38793a371983173a8879391739831974091409741703140319143a37143717341437575a15471))).map Grid.toRows)
private def box27686_1_gram161_run0 : Option (Grid 12) := box27686_1_gram161_run0Rows.map Grid.ofRows
private theorem box27686_1_gram161_run0_eq : (box27686_1_gram160_left.bind (run row27686Orientation.signs 26 0x109491749783987387a173a887a38793a371983173a8879391739831974091409741703140319143a37143717341437575a15471)) = box27686_1_gram161_run0 := by decide +kernel

private theorem box27686_1_gram161_run : box27686_1_gram160_left.bind (run row27686Orientation.signs 26 0x109491749783987387a173a887a38793a371983173a8879391739831974091409741703140319143a37143717341437575a15471) = box27686_1_gram161_run0 :=
  box27686_1_gram161_run0_eq

def box27686_1_gram161 : Tree 12 := .close 26 0x109491749783987387a173a887a38793a371983173a8879391739831974091409741703140319143a37143717341437575a15471
private theorem box27686_1_gram161_checked : box27686_1_gram161.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram160_left = true :=
  Tree.checkToFrom_close_eq box27686_1_gram161_run (by decide +kernel)

private def box27686_1_gram162_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram160_right.bind (run row27686Orientation.signs 21 0x71a881a7a187817487a187418174849387a198718471974184738173914387a1437143a787a3a471a371))).map Grid.toRows)
private def box27686_1_gram162_run0 : Option (Grid 12) := box27686_1_gram162_run0Rows.map Grid.ofRows
private theorem box27686_1_gram162_run0_eq : (box27686_1_gram160_right.bind (run row27686Orientation.signs 21 0x71a881a7a187817487a187418174849387a198718471974184738173914387a1437143a787a3a471a371)) = box27686_1_gram162_run0 := by decide +kernel

private theorem box27686_1_gram162_run : box27686_1_gram160_right.bind (run row27686Orientation.signs 21 0x71a881a7a187817487a187418174849387a198718471974184738173914387a1437143a787a3a471a371) = box27686_1_gram162_run0 :=
  box27686_1_gram162_run0_eq

def box27686_1_gram162 : Tree 12 := .close 21 0x71a881a7a187817487a187418174849387a198718471974184738173914387a1437143a787a3a471a371
private theorem box27686_1_gram162_checked : box27686_1_gram162.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram160_right = true :=
  Tree.checkToFrom_close_eq box27686_1_gram162_run (by decide +kernel)

def box27686_1_gram160 : Tree 12 := .split 0 0x0 1 7 (-85399659460456) box27686_1_gram161 box27686_1_gram162
private theorem box27686_1_gram160_checked : box27686_1_gram160.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram159_left = true :=
  Tree.checkToFrom_split_eq box27686_1_gram160_run box27686_1_gram160_left_eq box27686_1_gram160_right_eq box27686_1_gram161_checked box27686_1_gram162_checked

private theorem box27686_1_gram163_run : box27686_1_gram159_right.bind (run row27686Orientation.signs 0 0x0) = box27686_1_gram159_right :=
  run_from_zero row27686Orientation.signs 0 box27686_1_gram159_right

private def box27686_1_gram163_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram159_right 0 0 1 7 (-85399659460456) false).map Grid.toRows)
private def box27686_1_gram163_left : Option (Grid 12) := box27686_1_gram163_leftRows.map Grid.ofRows
private theorem box27686_1_gram163_left_eq : splitChild? row27686Orientation.signs box27686_1_gram159_right 0 0 1 7 (-85399659460456) false = box27686_1_gram163_left := by decide +kernel

private def box27686_1_gram163_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram159_right 0 0 1 7 (-85399659460456) true).map Grid.toRows)
private def box27686_1_gram163_right : Option (Grid 12) := box27686_1_gram163_rightRows.map Grid.ofRows
private theorem box27686_1_gram163_right_eq : splitChild? row27686Orientation.signs box27686_1_gram159_right 0 0 1 7 (-85399659460456) true = box27686_1_gram163_right := by decide +kernel

private def box27686_1_gram164_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram163_left.bind (run row27686Orientation.signs 7 0x849391434371437587a35471a371))).map Grid.toRows)
private def box27686_1_gram164_run0 : Option (Grid 12) := box27686_1_gram164_run0Rows.map Grid.ofRows
private theorem box27686_1_gram164_run0_eq : (box27686_1_gram163_left.bind (run row27686Orientation.signs 7 0x849391434371437587a35471a371)) = box27686_1_gram164_run0 := by decide +kernel

private theorem box27686_1_gram164_run : box27686_1_gram163_left.bind (run row27686Orientation.signs 7 0x849391434371437587a35471a371) = box27686_1_gram164_run0 :=
  box27686_1_gram164_run0_eq

private def box27686_1_gram164_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram164_run0 0 0 1 10 (85399659460456) false).map Grid.toRows)
private def box27686_1_gram164_left : Option (Grid 12) := box27686_1_gram164_leftRows.map Grid.ofRows
private theorem box27686_1_gram164_left_eq : splitChild? row27686Orientation.signs box27686_1_gram164_run0 0 0 1 10 (85399659460456) false = box27686_1_gram164_left := by decide +kernel

private def box27686_1_gram164_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram164_run0 0 0 1 10 (85399659460456) true).map Grid.toRows)
private def box27686_1_gram164_right : Option (Grid 12) := box27686_1_gram164_rightRows.map Grid.ofRows
private theorem box27686_1_gram164_right_eq : splitChild? row27686Orientation.signs box27686_1_gram164_run0 0 0 1 10 (85399659460456) true = box27686_1_gram164_right := by decide +kernel

private def box27686_1_gram165_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram164_left.bind (run row27686Orientation.signs 7 0x87418490981084738173807387a1))).map Grid.toRows)
private def box27686_1_gram165_run0 : Option (Grid 12) := box27686_1_gram165_run0Rows.map Grid.ofRows
private theorem box27686_1_gram165_run0_eq : (box27686_1_gram164_left.bind (run row27686Orientation.signs 7 0x87418490981084738173807387a1)) = box27686_1_gram165_run0 := by decide +kernel

private theorem box27686_1_gram165_run : box27686_1_gram164_left.bind (run row27686Orientation.signs 7 0x87418490981084738173807387a1) = box27686_1_gram165_run0 :=
  box27686_1_gram165_run0_eq

def box27686_1_gram165 : Tree 12 := .close 7 0x87418490981084738173807387a1
private theorem box27686_1_gram165_checked : box27686_1_gram165.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram164_left = true :=
  Tree.checkToFrom_close_eq box27686_1_gram165_run (by decide +kernel)

private def box27686_1_gram166_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram164_right.bind (run row27686Orientation.signs 9 0x8174849387a198108173807387a187a3a371))).map Grid.toRows)
private def box27686_1_gram166_run0 : Option (Grid 12) := box27686_1_gram166_run0Rows.map Grid.ofRows
private theorem box27686_1_gram166_run0_eq : (box27686_1_gram164_right.bind (run row27686Orientation.signs 9 0x8174849387a198108173807387a187a3a371)) = box27686_1_gram166_run0 := by decide +kernel

private theorem box27686_1_gram166_run : box27686_1_gram164_right.bind (run row27686Orientation.signs 9 0x8174849387a198108173807387a187a3a371) = box27686_1_gram166_run0 :=
  box27686_1_gram166_run0_eq

def box27686_1_gram166 : Tree 12 := .close 9 0x8174849387a198108173807387a187a3a371
private theorem box27686_1_gram166_checked : box27686_1_gram166.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram164_right = true :=
  Tree.checkToFrom_close_eq box27686_1_gram166_run (by decide +kernel)

def box27686_1_gram164 : Tree 12 := .split 7 0x849391434371437587a35471a371 1 10 (85399659460456) box27686_1_gram165 box27686_1_gram166
private theorem box27686_1_gram164_checked : box27686_1_gram164.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram163_left = true :=
  Tree.checkToFrom_split_eq box27686_1_gram164_run box27686_1_gram164_left_eq box27686_1_gram164_right_eq box27686_1_gram165_checked box27686_1_gram166_checked

private def box27686_1_gram167_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram163_right.bind (run row27686Orientation.signs 32 0x87a1874171a881a7a18771848174849387a1439187417184917481748493978387a1847197419810847381738073914387a143714375817387a15471537187a375a1a371))).map Grid.toRows)
private def box27686_1_gram167_run0 : Option (Grid 12) := box27686_1_gram167_run0Rows.map Grid.ofRows
private theorem box27686_1_gram167_run0_eq : (box27686_1_gram163_right.bind (run row27686Orientation.signs 32 0x87a1874171a881a7a18771848174849387a1439187417184917481748493978387a1847197419810847381738073914387a143714375817387a15471537187a375a1a371)) = box27686_1_gram167_run0 := by decide +kernel

private def box27686_1_gram167_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram167_run0.bind (run row27686Orientation.signs 2 0x87a18741))).map Grid.toRows)
private def box27686_1_gram167_run32 : Option (Grid 12) := box27686_1_gram167_run32Rows.map Grid.ofRows
private theorem box27686_1_gram167_run32_eq : (box27686_1_gram167_run0.bind (run row27686Orientation.signs 2 0x87a18741)) = box27686_1_gram167_run32 := by decide +kernel

private theorem box27686_1_gram167_run : box27686_1_gram163_right.bind (run row27686Orientation.signs 34 0x87a1874171a881a7a18771848174849387a1439187417184917481748493978387a1847197419810847381738073914387a143714375817387a15471537187a375a1a371) = box27686_1_gram167_run32 :=
  run_from_eq row27686Orientation.signs 32 2 0x87a1874171a881a7a18771848174849387a1439187417184917481748493978387a1847197419810847381738073914387a143714375817387a15471537187a375a1a371 box27686_1_gram167_run0_eq (box27686_1_gram167_run32_eq)

def box27686_1_gram167 : Tree 12 := .close 34 0x87a1874171a881a7a18771848174849387a1439187417184917481748493978387a1847197419810847381738073914387a143714375817387a15471537187a375a1a371
private theorem box27686_1_gram167_checked : box27686_1_gram167.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram163_right = true :=
  Tree.checkToFrom_close_eq box27686_1_gram167_run (by decide +kernel)

def box27686_1_gram163 : Tree 12 := .split 0 0x0 1 7 (-85399659460456) box27686_1_gram164 box27686_1_gram167
private theorem box27686_1_gram163_checked : box27686_1_gram163.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram159_right = true :=
  Tree.checkToFrom_split_eq box27686_1_gram163_run box27686_1_gram163_left_eq box27686_1_gram163_right_eq box27686_1_gram164_checked box27686_1_gram167_checked

def box27686_1_gram159 : Tree 12 := .split 1 0x75a1 3 7 (-14426060611487) box27686_1_gram160 box27686_1_gram163
private theorem box27686_1_gram159_checked : box27686_1_gram159.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram149_right = true :=
  Tree.checkToFrom_split_eq box27686_1_gram159_run box27686_1_gram159_left_eq box27686_1_gram159_right_eq box27686_1_gram160_checked box27686_1_gram163_checked

def box27686_1_gram149 : Tree 12 := .split 0 0x0 1 10 (61648127543458) box27686_1_gram150 box27686_1_gram159
private theorem box27686_1_gram149_checked : box27686_1_gram149.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram148_left = true :=
  Tree.checkToFrom_split_eq box27686_1_gram149_run box27686_1_gram149_left_eq box27686_1_gram149_right_eq box27686_1_gram150_checked box27686_1_gram159_checked

private def box27686_1_gram168_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram148_right.bind (run row27686Orientation.signs 32 0x87a375a3a983217391437132a371437198314031732121303210217391437132703243714231732121303210a9742173765363724372732163212130321042a775a32173a471a371a271732121303210a273217371327321213032102173423173212130321021737321213032102173213032102173327097317031))).map Grid.toRows)
private def box27686_1_gram168_run0 : Option (Grid 12) := box27686_1_gram168_run0Rows.map Grid.ofRows
private theorem box27686_1_gram168_run0_eq : (box27686_1_gram148_right.bind (run row27686Orientation.signs 32 0x87a375a3a983217391437132a371437198314031732121303210217391437132703243714231732121303210a9742173765363724372732163212130321042a775a32173a471a371a271732121303210a273217371327321213032102173423173212130321021737321213032102173213032102173327097317031)) = box27686_1_gram168_run0 := by decide +kernel

private def box27686_1_gram168_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram168_run0.bind (run row27686Orientation.signs 30 0x87a375a3a983217391437132a371437198314031732121303210217391437132703243714231732121303210a9742173765363724372732163212130))).map Grid.toRows)
private def box27686_1_gram168_run32 : Option (Grid 12) := box27686_1_gram168_run32Rows.map Grid.ofRows
private theorem box27686_1_gram168_run32_eq : (box27686_1_gram168_run0.bind (run row27686Orientation.signs 30 0x87a375a3a983217391437132a371437198314031732121303210217391437132703243714231732121303210a9742173765363724372732163212130)) = box27686_1_gram168_run32 := by decide +kernel

private theorem box27686_1_gram168_run : box27686_1_gram148_right.bind (run row27686Orientation.signs 62 0x87a375a3a983217391437132a371437198314031732121303210217391437132703243714231732121303210a9742173765363724372732163212130321042a775a32173a471a371a271732121303210a273217371327321213032102173423173212130321021737321213032102173213032102173327097317031) = box27686_1_gram168_run32 :=
  run_from_eq row27686Orientation.signs 32 30 0x87a375a3a983217391437132a371437198314031732121303210217391437132703243714231732121303210a9742173765363724372732163212130321042a775a32173a471a371a271732121303210a273217371327321213032102173423173212130321021737321213032102173213032102173327097317031 box27686_1_gram168_run0_eq (box27686_1_gram168_run32_eq)

private def box27686_1_gram168_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram168_run32 0 0 1 10 (61648127543458) false).map Grid.toRows)
private def box27686_1_gram168_left : Option (Grid 12) := box27686_1_gram168_leftRows.map Grid.ofRows
private theorem box27686_1_gram168_left_eq : splitChild? row27686Orientation.signs box27686_1_gram168_run32 0 0 1 10 (61648127543458) false = box27686_1_gram168_left := by decide +kernel

private def box27686_1_gram168_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram168_run32 0 0 1 10 (61648127543458) true).map Grid.toRows)
private def box27686_1_gram168_right : Option (Grid 12) := box27686_1_gram168_rightRows.map Grid.ofRows
private theorem box27686_1_gram168_right_eq : splitChild? row27686Orientation.signs box27686_1_gram168_run32 0 0 1 10 (61648127543458) true = box27686_1_gram168_right := by decide +kernel

private def box27686_1_gram169_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram168_left.bind (run row27686Orientation.signs 8 0x981091749783807398a187a1a9719731))).map Grid.toRows)
private def box27686_1_gram169_run0 : Option (Grid 12) := box27686_1_gram169_run0Rows.map Grid.ofRows
private theorem box27686_1_gram169_run0_eq : (box27686_1_gram168_left.bind (run row27686Orientation.signs 8 0x981091749783807398a187a1a9719731)) = box27686_1_gram169_run0 := by decide +kernel

private theorem box27686_1_gram169_run : box27686_1_gram168_left.bind (run row27686Orientation.signs 8 0x981091749783807398a187a1a9719731) = box27686_1_gram169_run0 :=
  box27686_1_gram169_run0_eq

def box27686_1_gram169 : Tree 12 := .close 8 0x981091749783807398a187a1a9719731
private theorem box27686_1_gram169_checked : box27686_1_gram169.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram168_left = true :=
  Tree.checkToFrom_close_eq box27686_1_gram169_run (by decide +kernel)

private def box27686_1_gram170_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram168_right.bind (run row27686Orientation.signs 32 0x61a5a695a19561956175a96591749783a67396737692a382967295626352615287a18291a981a971967195715371a2719731762173219180213098109210321096b8a68595749274917475a39783867385735273817361732173807363527632713287a175a153714271973173216321984091402130321075a3849352738173807391438432713287a175a182a18091a3714371a27142719831823140317321914021303210))).map Grid.toRows)
private def box27686_1_gram170_run0 : Option (Grid 12) := box27686_1_gram170_run0Rows.map Grid.ofRows
private theorem box27686_1_gram170_run0_eq : (box27686_1_gram168_right.bind (run row27686Orientation.signs 32 0x61a5a695a19561956175a96591749783a67396737692a382967295626352615287a18291a981a971967195715371a2719731762173219180213098109210321096b8a68595749274917475a39783867385735273817361732173807363527632713287a175a153714271973173216321984091402130321075a3849352738173807391438432713287a175a182a18091a3714371a27142719831823140317321914021303210)) = box27686_1_gram170_run0 := by decide +kernel

private def box27686_1_gram170_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram170_run0.bind (run row27686Orientation.signs 32 0x61a5a695a19561956175a96591749783a67396737692a382967295626352615287a18291a981a971967195715371a2719731762173219180213098109210321096b8a68595749274917475a39783867385735273817361732173807363527632713287a175a1))).map Grid.toRows)
private def box27686_1_gram170_run32 : Option (Grid 12) := box27686_1_gram170_run32Rows.map Grid.ofRows
private theorem box27686_1_gram170_run32_eq : (box27686_1_gram170_run0.bind (run row27686Orientation.signs 32 0x61a5a695a19561956175a96591749783a67396737692a382967295626352615287a18291a981a971967195715371a2719731762173219180213098109210321096b8a68595749274917475a39783867385735273817361732173807363527632713287a175a1)) = box27686_1_gram170_run32 := by decide +kernel

private def box27686_1_gram170_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram170_run32.bind (run row27686Orientation.signs 19 0x61a5a695a19561956175a96591749783a67396737692a382967295626352615287a18291a981))).map Grid.toRows)
private def box27686_1_gram170_run64 : Option (Grid 12) := box27686_1_gram170_run64Rows.map Grid.ofRows
private theorem box27686_1_gram170_run64_eq : (box27686_1_gram170_run32.bind (run row27686Orientation.signs 19 0x61a5a695a19561956175a96591749783a67396737692a382967295626352615287a18291a981)) = box27686_1_gram170_run64 := by decide +kernel

private theorem box27686_1_gram170_run : box27686_1_gram168_right.bind (run row27686Orientation.signs 83 0x61a5a695a19561956175a96591749783a67396737692a382967295626352615287a18291a981a971967195715371a2719731762173219180213098109210321096b8a68595749274917475a39783867385735273817361732173807363527632713287a175a153714271973173216321984091402130321075a3849352738173807391438432713287a175a182a18091a3714371a27142719831823140317321914021303210) = box27686_1_gram170_run64 :=
  run_from_eq row27686Orientation.signs 32 51 0x61a5a695a19561956175a96591749783a67396737692a382967295626352615287a18291a981a971967195715371a2719731762173219180213098109210321096b8a68595749274917475a39783867385735273817361732173807363527632713287a175a153714271973173216321984091402130321075a3849352738173807391438432713287a175a182a18091a3714371a27142719831823140317321914021303210 box27686_1_gram170_run0_eq (run_from_eq row27686Orientation.signs 32 19 0x61a5a695a19561956175a96591749783a67396737692a382967295626352615287a18291a981a971967195715371a2719731762173219180213098109210321096b8a68595749274917475a39783867385735273817361732173807363527632713287a175a1 box27686_1_gram170_run32_eq (box27686_1_gram170_run64_eq))

def box27686_1_gram170 : Tree 12 := .close 83 0x61a5a695a19561956175a96591749783a67396737692a382967295626352615287a18291a981a971967195715371a2719731762173219180213098109210321096b8a68595749274917475a39783867385735273817361732173807363527632713287a175a153714271973173216321984091402130321075a3849352738173807391438432713287a175a182a18091a3714371a27142719831823140317321914021303210
private theorem box27686_1_gram170_checked : box27686_1_gram170.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram168_right = true :=
  Tree.checkToFrom_close_eq box27686_1_gram170_run (by decide +kernel)

def box27686_1_gram168 : Tree 12 := .split 62 0x87a375a3a983217391437132a371437198314031732121303210217391437132703243714231732121303210a9742173765363724372732163212130321042a775a32173a471a371a271732121303210a273217371327321213032102173423173212130321021737321213032102173213032102173327097317031 1 10 (61648127543458) box27686_1_gram169 box27686_1_gram170
private theorem box27686_1_gram168_checked : box27686_1_gram168.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram148_right = true :=
  Tree.checkToFrom_split_eq box27686_1_gram168_run box27686_1_gram168_left_eq box27686_1_gram168_right_eq box27686_1_gram169_checked box27686_1_gram170_checked

def box27686_1_gram148 : Tree 12 := .split 1 0x7032 1 7 (-61648127543458) box27686_1_gram149 box27686_1_gram168
private theorem box27686_1_gram148_checked : box27686_1_gram148.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram138_right = true :=
  Tree.checkToFrom_split_eq box27686_1_gram148_run box27686_1_gram148_left_eq box27686_1_gram148_right_eq box27686_1_gram149_checked box27686_1_gram168_checked

def box27686_1_gram138 : Tree 12 := .split 0 0x0 3 7 (-38713102795591) box27686_1_gram139 box27686_1_gram148
theorem box27686_1_gram138_checked : box27686_1_gram138.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram137_left = true :=
  Tree.checkToFrom_split_eq box27686_1_gram138_run box27686_1_gram138_left_eq box27686_1_gram138_right_eq box27686_1_gram139_checked box27686_1_gram148_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
