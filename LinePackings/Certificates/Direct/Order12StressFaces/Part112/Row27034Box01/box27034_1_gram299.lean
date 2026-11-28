module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27034Box01.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27034Box01.Bounds

/-! # Gram checks for row 27034 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27034_1_gram299_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_1_gram298_left.bind (run row27034Orientation.signs 1 0x6320))).map Grid.toRows)
private def box27034_1_gram299_run0 : Option (Grid 12) := box27034_1_gram299_run0Rows.map Grid.ofRows
private theorem box27034_1_gram299_run0_eq : (box27034_1_gram298_left.bind (run row27034Orientation.signs 1 0x6320)) = box27034_1_gram299_run0 := by decide +kernel

private theorem box27034_1_gram299_run : box27034_1_gram298_left.bind (run row27034Orientation.signs 1 0x6320) = box27034_1_gram299_run0 :=
  box27034_1_gram299_run0_eq

private def box27034_1_gram299_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram299_run0 0 0 4 6 (-109603744591010) false).map Grid.toRows)
private def box27034_1_gram299_left : Option (Grid 12) := box27034_1_gram299_leftRows.map Grid.ofRows
private theorem box27034_1_gram299_left_eq : splitChild? row27034Orientation.signs box27034_1_gram299_run0 0 0 4 6 (-109603744591010) false = box27034_1_gram299_left := by decide +kernel

private def box27034_1_gram299_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram299_run0 0 0 4 6 (-109603744591010) true).map Grid.toRows)
private def box27034_1_gram299_right : Option (Grid 12) := box27034_1_gram299_rightRows.map Grid.ofRows
private theorem box27034_1_gram299_right_eq : splitChild? row27034Orientation.signs box27034_1_gram299_run0 0 0 4 6 (-109603744591010) true = box27034_1_gram299_right := by decide +kernel

private def box27034_1_gram300_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_1_gram299_left.bind (run row27034Orientation.signs 1 0x6394))).map Grid.toRows)
private def box27034_1_gram300_run0 : Option (Grid 12) := box27034_1_gram300_run0Rows.map Grid.ofRows
private theorem box27034_1_gram300_run0_eq : (box27034_1_gram299_left.bind (run row27034Orientation.signs 1 0x6394)) = box27034_1_gram300_run0 := by decide +kernel

private theorem box27034_1_gram300_run : box27034_1_gram299_left.bind (run row27034Orientation.signs 1 0x6394) = box27034_1_gram300_run0 :=
  box27034_1_gram300_run0_eq

private def box27034_1_gram300_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram300_run0 0 0 0 11 (156737484685073) false).map Grid.toRows)
private def box27034_1_gram300_left : Option (Grid 12) := box27034_1_gram300_leftRows.map Grid.ofRows
private theorem box27034_1_gram300_left_eq : splitChild? row27034Orientation.signs box27034_1_gram300_run0 0 0 0 11 (156737484685073) false = box27034_1_gram300_left := by decide +kernel

private def box27034_1_gram300_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram300_run0 0 0 0 11 (156737484685073) true).map Grid.toRows)
private def box27034_1_gram300_right : Option (Grid 12) := box27034_1_gram300_rightRows.map Grid.ofRows
private theorem box27034_1_gram300_right_eq : splitChild? row27034Orientation.signs box27034_1_gram300_run0 0 0 0 11 (156737484685073) true = box27034_1_gram300_right := by decide +kernel

private theorem box27034_1_gram301_run : box27034_1_gram300_left.bind (run row27034Orientation.signs 0 0x0) = box27034_1_gram300_left :=
  run_from_zero row27034Orientation.signs 0 box27034_1_gram300_left

private def box27034_1_gram301_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram300_left 0 0 0 6 (62142239410324) false).map Grid.toRows)
private def box27034_1_gram301_left : Option (Grid 12) := box27034_1_gram301_leftRows.map Grid.ofRows
private theorem box27034_1_gram301_left_eq : splitChild? row27034Orientation.signs box27034_1_gram300_left 0 0 0 6 (62142239410324) false = box27034_1_gram301_left := by decide +kernel

private def box27034_1_gram301_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram300_left 0 0 0 6 (62142239410324) true).map Grid.toRows)
private def box27034_1_gram301_right : Option (Grid 12) := box27034_1_gram301_rightRows.map Grid.ofRows
private theorem box27034_1_gram301_right_eq : splitChild? row27034Orientation.signs box27034_1_gram300_left 0 0 0 6 (62142239410324) true = box27034_1_gram301_right := by decide +kernel

private def box27034_1_gram302_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_1_gram301_left.bind (run row27034Orientation.signs 1 0x50b6))).map Grid.toRows)
private def box27034_1_gram302_run0 : Option (Grid 12) := box27034_1_gram302_run0Rows.map Grid.ofRows
private theorem box27034_1_gram302_run0_eq : (box27034_1_gram301_left.bind (run row27034Orientation.signs 1 0x50b6)) = box27034_1_gram302_run0 := by decide +kernel

private theorem box27034_1_gram302_run : box27034_1_gram301_left.bind (run row27034Orientation.signs 1 0x50b6) = box27034_1_gram302_run0 :=
  box27034_1_gram302_run0_eq

private def box27034_1_gram302_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram302_run0 0 0 4 6 (-157065249771695) false).map Grid.toRows)
private def box27034_1_gram302_left : Option (Grid 12) := box27034_1_gram302_leftRows.map Grid.ofRows
private theorem box27034_1_gram302_left_eq : splitChild? row27034Orientation.signs box27034_1_gram302_run0 0 0 4 6 (-157065249771695) false = box27034_1_gram302_left := by decide +kernel

private def box27034_1_gram302_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram302_run0 0 0 4 6 (-157065249771695) true).map Grid.toRows)
private def box27034_1_gram302_right : Option (Grid 12) := box27034_1_gram302_rightRows.map Grid.ofRows
private theorem box27034_1_gram302_right_eq : splitChild? row27034Orientation.signs box27034_1_gram302_run0 0 0 4 6 (-157065249771695) true = box27034_1_gram302_right := by decide +kernel

private def box27034_1_gram303_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_1_gram302_left.bind (run row27034Orientation.signs 2 0xb4966394))).map Grid.toRows)
private def box27034_1_gram303_run0 : Option (Grid 12) := box27034_1_gram303_run0Rows.map Grid.ofRows
private theorem box27034_1_gram303_run0_eq : (box27034_1_gram302_left.bind (run row27034Orientation.signs 2 0xb4966394)) = box27034_1_gram303_run0 := by decide +kernel

private theorem box27034_1_gram303_run : box27034_1_gram302_left.bind (run row27034Orientation.signs 2 0xb4966394) = box27034_1_gram303_run0 :=
  box27034_1_gram303_run0_eq

private def box27034_1_gram303_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram303_run0 0 0 0 11 (132842849551420) false).map Grid.toRows)
private def box27034_1_gram303_left : Option (Grid 12) := box27034_1_gram303_leftRows.map Grid.ofRows
private theorem box27034_1_gram303_left_eq : splitChild? row27034Orientation.signs box27034_1_gram303_run0 0 0 0 11 (132842849551420) false = box27034_1_gram303_left := by decide +kernel

private def box27034_1_gram303_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram303_run0 0 0 0 11 (132842849551420) true).map Grid.toRows)
private def box27034_1_gram303_right : Option (Grid 12) := box27034_1_gram303_rightRows.map Grid.ofRows
private theorem box27034_1_gram303_right_eq : splitChild? row27034Orientation.signs box27034_1_gram303_run0 0 0 0 11 (132842849551420) true = box27034_1_gram303_right := by decide +kernel

private def box27034_1_gram304_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_1_gram303_left.bind (run row27034Orientation.signs 2 0x50b665b0))).map Grid.toRows)
private def box27034_1_gram304_run0 : Option (Grid 12) := box27034_1_gram304_run0Rows.map Grid.ofRows
private theorem box27034_1_gram304_run0_eq : (box27034_1_gram303_left.bind (run row27034Orientation.signs 2 0x50b665b0)) = box27034_1_gram304_run0 := by decide +kernel

private theorem box27034_1_gram304_run : box27034_1_gram303_left.bind (run row27034Orientation.signs 2 0x50b665b0) = box27034_1_gram304_run0 :=
  box27034_1_gram304_run0_eq

private def box27034_1_gram304_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram304_run0 0 0 0 6 (38411486819982) false).map Grid.toRows)
private def box27034_1_gram304_left : Option (Grid 12) := box27034_1_gram304_leftRows.map Grid.ofRows
private theorem box27034_1_gram304_left_eq : splitChild? row27034Orientation.signs box27034_1_gram304_run0 0 0 0 6 (38411486819982) false = box27034_1_gram304_left := by decide +kernel

private def box27034_1_gram304_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram304_run0 0 0 0 6 (38411486819982) true).map Grid.toRows)
private def box27034_1_gram304_right : Option (Grid 12) := box27034_1_gram304_rightRows.map Grid.ofRows
private theorem box27034_1_gram304_right_eq : splitChild? row27034Orientation.signs box27034_1_gram304_run0 0 0 0 6 (38411486819982) true = box27034_1_gram304_right := by decide +kernel

private def box27034_1_gram305_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_1_gram304_left.bind (run row27034Orientation.signs 32 0x65b06540541050b660b5504165b05460543050b6504365b0546050b6504365b0546050b6504365b0546050b6504365b05460504365b0546050b665b050b665b0))).map Grid.toRows)
private def box27034_1_gram305_run0 : Option (Grid 12) := box27034_1_gram305_run0Rows.map Grid.ofRows
private theorem box27034_1_gram305_run0_eq : (box27034_1_gram304_left.bind (run row27034Orientation.signs 32 0x65b06540541050b660b5504165b05460543050b6504365b0546050b6504365b0546050b6504365b0546050b6504365b05460504365b0546050b665b050b665b0)) = box27034_1_gram305_run0 := by decide +kernel

private theorem box27034_1_gram305_run : box27034_1_gram304_left.bind (run row27034Orientation.signs 32 0x65b06540541050b660b5504165b05460543050b6504365b0546050b6504365b0546050b6504365b0546050b6504365b05460504365b0546050b665b050b665b0) = box27034_1_gram305_run0 :=
  box27034_1_gram305_run0_eq

def box27034_1_gram305 : Tree 12 := .close 32 0x65b06540541050b660b5504165b05460543050b6504365b0546050b6504365b0546050b6504365b0546050b6504365b05460504365b0546050b665b050b665b0
private theorem box27034_1_gram305_checked : box27034_1_gram305.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram304_left = true :=
  Tree.checkToFrom_close_eq box27034_1_gram305_run (by decide +kernel)

private def box27034_1_gram306_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_1_gram304_right.bind (run row27034Orientation.signs 20 0xb16561b021b0b16561b0b16561b0b16561b0b16565b061b050b6b16565b050b665b061b042b6b260))).map Grid.toRows)
private def box27034_1_gram306_run0 : Option (Grid 12) := box27034_1_gram306_run0Rows.map Grid.ofRows
private theorem box27034_1_gram306_run0_eq : (box27034_1_gram304_right.bind (run row27034Orientation.signs 20 0xb16561b021b0b16561b0b16561b0b16561b0b16565b061b050b6b16565b050b665b061b042b6b260)) = box27034_1_gram306_run0 := by decide +kernel

private theorem box27034_1_gram306_run : box27034_1_gram304_right.bind (run row27034Orientation.signs 20 0xb16561b021b0b16561b0b16561b0b16561b0b16565b061b050b6b16565b050b665b061b042b6b260) = box27034_1_gram306_run0 :=
  box27034_1_gram306_run0_eq

private def box27034_1_gram306_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram306_run0 0 0 4 6 (-180796002362037) false).map Grid.toRows)
private def box27034_1_gram306_left : Option (Grid 12) := box27034_1_gram306_leftRows.map Grid.ofRows
private theorem box27034_1_gram306_left_eq : splitChild? row27034Orientation.signs box27034_1_gram306_run0 0 0 4 6 (-180796002362037) false = box27034_1_gram306_left := by decide +kernel

private def box27034_1_gram306_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram306_run0 0 0 4 6 (-180796002362037) true).map Grid.toRows)
private def box27034_1_gram306_right : Option (Grid 12) := box27034_1_gram306_rightRows.map Grid.ofRows
private theorem box27034_1_gram306_right_eq : splitChild? row27034Orientation.signs box27034_1_gram306_run0 0 0 4 6 (-180796002362037) true = box27034_1_gram306_right := by decide +kernel

private def box27034_1_gram307_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_1_gram306_left.bind (run row27034Orientation.signs 11 0x4321426032606340214042b6b4966394423121b03210))).map Grid.toRows)
private def box27034_1_gram307_run0 : Option (Grid 12) := box27034_1_gram307_run0Rows.map Grid.ofRows
private theorem box27034_1_gram307_run0_eq : (box27034_1_gram306_left.bind (run row27034Orientation.signs 11 0x4321426032606340214042b6b4966394423121b03210)) = box27034_1_gram307_run0 := by decide +kernel

private theorem box27034_1_gram307_run : box27034_1_gram306_left.bind (run row27034Orientation.signs 11 0x4321426032606340214042b6b4966394423121b03210) = box27034_1_gram307_run0 :=
  box27034_1_gram307_run0_eq

def box27034_1_gram307 : Tree 12 := .close 11 0x4321426032606340214042b6b4966394423121b03210
private theorem box27034_1_gram307_checked : box27034_1_gram307.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram306_left = true :=
  Tree.checkToFrom_close_eq box27034_1_gram307_run (by decide +kernel)

private def box27034_1_gram308_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_1_gram306_right.bind (run row27034Orientation.signs 7 0x6543534164b054b0b46054606340))).map Grid.toRows)
private def box27034_1_gram308_run0 : Option (Grid 12) := box27034_1_gram308_run0Rows.map Grid.ofRows
private theorem box27034_1_gram308_run0_eq : (box27034_1_gram306_right.bind (run row27034Orientation.signs 7 0x6543534164b054b0b46054606340)) = box27034_1_gram308_run0 := by decide +kernel

private theorem box27034_1_gram308_run : box27034_1_gram306_right.bind (run row27034Orientation.signs 7 0x6543534164b054b0b46054606340) = box27034_1_gram308_run0 :=
  box27034_1_gram308_run0_eq

def box27034_1_gram308 : Tree 12 := .close 7 0x6543534164b054b0b46054606340
private theorem box27034_1_gram308_checked : box27034_1_gram308.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram306_right = true :=
  Tree.checkToFrom_close_eq box27034_1_gram308_run (by decide +kernel)

def box27034_1_gram306 : Tree 12 := .split 20 0xb16561b021b0b16561b0b16561b0b16561b0b16565b061b050b6b16565b050b665b061b042b6b260 4 6 (-180796002362037) box27034_1_gram307 box27034_1_gram308
private theorem box27034_1_gram306_checked : box27034_1_gram306.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram304_right = true :=
  Tree.checkToFrom_split_eq box27034_1_gram306_run box27034_1_gram306_left_eq box27034_1_gram306_right_eq box27034_1_gram307_checked box27034_1_gram308_checked

def box27034_1_gram304 : Tree 12 := .split 2 0x50b665b0 0 6 (38411486819982) box27034_1_gram305 box27034_1_gram306
private theorem box27034_1_gram304_checked : box27034_1_gram304.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram303_left = true :=
  Tree.checkToFrom_split_eq box27034_1_gram304_run box27034_1_gram304_left_eq box27034_1_gram304_right_eq box27034_1_gram305_checked box27034_1_gram306_checked

private def box27034_1_gram309_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_1_gram303_right.bind (run row27034Orientation.signs 1 0xb310))).map Grid.toRows)
private def box27034_1_gram309_run0 : Option (Grid 12) := box27034_1_gram309_run0Rows.map Grid.ofRows
private theorem box27034_1_gram309_run0_eq : (box27034_1_gram303_right.bind (run row27034Orientation.signs 1 0xb310)) = box27034_1_gram309_run0 := by decide +kernel

private theorem box27034_1_gram309_run : box27034_1_gram303_right.bind (run row27034Orientation.signs 1 0xb310) = box27034_1_gram309_run0 :=
  box27034_1_gram309_run0_eq

private def box27034_1_gram309_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram309_run0 0 0 0 6 (38411486819982) false).map Grid.toRows)
private def box27034_1_gram309_left : Option (Grid 12) := box27034_1_gram309_leftRows.map Grid.ofRows
private theorem box27034_1_gram309_left_eq : splitChild? row27034Orientation.signs box27034_1_gram309_run0 0 0 0 6 (38411486819982) false = box27034_1_gram309_left := by decide +kernel

private def box27034_1_gram309_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram309_run0 0 0 0 6 (38411486819982) true).map Grid.toRows)
private def box27034_1_gram309_right : Option (Grid 12) := box27034_1_gram309_rightRows.map Grid.ofRows
private theorem box27034_1_gram309_right_eq : splitChild? row27034Orientation.signs box27034_1_gram309_run0 0 0 0 6 (38411486819982) true = box27034_1_gram309_right := by decide +kernel

private def box27034_1_gram310_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_1_gram309_left.bind (run row27034Orientation.signs 12 0x60b56540541050435460543050b665b050b665b050b665b0))).map Grid.toRows)
private def box27034_1_gram310_run0 : Option (Grid 12) := box27034_1_gram310_run0Rows.map Grid.ofRows
private theorem box27034_1_gram310_run0_eq : (box27034_1_gram309_left.bind (run row27034Orientation.signs 12 0x60b56540541050435460543050b665b050b665b050b665b0)) = box27034_1_gram310_run0 := by decide +kernel

private theorem box27034_1_gram310_run : box27034_1_gram309_left.bind (run row27034Orientation.signs 12 0x60b56540541050435460543050b665b050b665b050b665b0) = box27034_1_gram310_run0 :=
  box27034_1_gram310_run0_eq

def box27034_1_gram310 : Tree 12 := .close 12 0x60b56540541050435460543050b665b050b665b050b665b0
private theorem box27034_1_gram310_checked : box27034_1_gram310.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram309_left = true :=
  Tree.checkToFrom_close_eq box27034_1_gram310_run (by decide +kernel)

private def box27034_1_gram311_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_1_gram309_right.bind (run row27034Orientation.signs 5 0x9043906292b69364b260))).map Grid.toRows)
private def box27034_1_gram311_run0 : Option (Grid 12) := box27034_1_gram311_run0Rows.map Grid.ofRows
private theorem box27034_1_gram311_run0_eq : (box27034_1_gram309_right.bind (run row27034Orientation.signs 5 0x9043906292b69364b260)) = box27034_1_gram311_run0 := by decide +kernel

private theorem box27034_1_gram311_run : box27034_1_gram309_right.bind (run row27034Orientation.signs 5 0x9043906292b69364b260) = box27034_1_gram311_run0 :=
  box27034_1_gram311_run0_eq

private def box27034_1_gram311_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram311_run0 0 0 4 6 (-180796002362037) false).map Grid.toRows)
private def box27034_1_gram311_left : Option (Grid 12) := box27034_1_gram311_leftRows.map Grid.ofRows
private theorem box27034_1_gram311_left_eq : splitChild? row27034Orientation.signs box27034_1_gram311_run0 0 0 4 6 (-180796002362037) false = box27034_1_gram311_left := by decide +kernel

private def box27034_1_gram311_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram311_run0 0 0 4 6 (-180796002362037) true).map Grid.toRows)
private def box27034_1_gram311_right : Option (Grid 12) := box27034_1_gram311_rightRows.map Grid.ofRows
private theorem box27034_1_gram311_right_eq : splitChild? row27034Orientation.signs box27034_1_gram311_run0 0 0 4 6 (-180796002362037) true = box27034_1_gram311_right := by decide +kernel

private def box27034_1_gram312_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_1_gram311_left.bind (run row27034Orientation.signs 8 0x90319360634091406394936490646340))).map Grid.toRows)
private def box27034_1_gram312_run0 : Option (Grid 12) := box27034_1_gram312_run0Rows.map Grid.ofRows
private theorem box27034_1_gram312_run0_eq : (box27034_1_gram311_left.bind (run row27034Orientation.signs 8 0x90319360634091406394936490646340)) = box27034_1_gram312_run0 := by decide +kernel

private theorem box27034_1_gram312_run : box27034_1_gram311_left.bind (run row27034Orientation.signs 8 0x90319360634091406394936490646340) = box27034_1_gram312_run0 :=
  box27034_1_gram312_run0_eq

def box27034_1_gram312 : Tree 12 := .close 8 0x90319360634091406394936490646340
private theorem box27034_1_gram312_checked : box27034_1_gram312.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram311_left = true :=
  Tree.checkToFrom_close_eq box27034_1_gram312_run (by decide +kernel)

private def box27034_1_gram313_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_1_gram311_right.bind (run row27034Orientation.signs 3 0xb463b4606340))).map Grid.toRows)
private def box27034_1_gram313_run0 : Option (Grid 12) := box27034_1_gram313_run0Rows.map Grid.ofRows
private theorem box27034_1_gram313_run0_eq : (box27034_1_gram311_right.bind (run row27034Orientation.signs 3 0xb463b4606340)) = box27034_1_gram313_run0 := by decide +kernel

private theorem box27034_1_gram313_run : box27034_1_gram311_right.bind (run row27034Orientation.signs 3 0xb463b4606340) = box27034_1_gram313_run0 :=
  box27034_1_gram313_run0_eq

def box27034_1_gram313 : Tree 12 := .close 3 0xb463b4606340
private theorem box27034_1_gram313_checked : box27034_1_gram313.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram311_right = true :=
  Tree.checkToFrom_close_eq box27034_1_gram313_run (by decide +kernel)

def box27034_1_gram311 : Tree 12 := .split 5 0x9043906292b69364b260 4 6 (-180796002362037) box27034_1_gram312 box27034_1_gram313
private theorem box27034_1_gram311_checked : box27034_1_gram311.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram309_right = true :=
  Tree.checkToFrom_split_eq box27034_1_gram311_run box27034_1_gram311_left_eq box27034_1_gram311_right_eq box27034_1_gram312_checked box27034_1_gram313_checked

def box27034_1_gram309 : Tree 12 := .split 1 0xb310 0 6 (38411486819982) box27034_1_gram310 box27034_1_gram311
private theorem box27034_1_gram309_checked : box27034_1_gram309.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram303_right = true :=
  Tree.checkToFrom_split_eq box27034_1_gram309_run box27034_1_gram309_left_eq box27034_1_gram309_right_eq box27034_1_gram310_checked box27034_1_gram311_checked

def box27034_1_gram303 : Tree 12 := .split 2 0xb4966394 0 11 (132842849551420) box27034_1_gram304 box27034_1_gram309
private theorem box27034_1_gram303_checked : box27034_1_gram303.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram302_left = true :=
  Tree.checkToFrom_split_eq box27034_1_gram303_run box27034_1_gram303_left_eq box27034_1_gram303_right_eq box27034_1_gram304_checked box27034_1_gram309_checked

private def box27034_1_gram314_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_1_gram302_right.bind (run row27034Orientation.signs 1 0x4260))).map Grid.toRows)
private def box27034_1_gram314_run0 : Option (Grid 12) := box27034_1_gram314_run0Rows.map Grid.ofRows
private theorem box27034_1_gram314_run0_eq : (box27034_1_gram302_right.bind (run row27034Orientation.signs 1 0x4260)) = box27034_1_gram314_run0 := by decide +kernel

private theorem box27034_1_gram314_run : box27034_1_gram302_right.bind (run row27034Orientation.signs 1 0x4260) = box27034_1_gram314_run0 :=
  box27034_1_gram314_run0_eq

private def box27034_1_gram314_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram314_run0 0 0 0 11 (132842849551420) false).map Grid.toRows)
private def box27034_1_gram314_left : Option (Grid 12) := box27034_1_gram314_leftRows.map Grid.ofRows
private theorem box27034_1_gram314_left_eq : splitChild? row27034Orientation.signs box27034_1_gram314_run0 0 0 0 11 (132842849551420) false = box27034_1_gram314_left := by decide +kernel

private def box27034_1_gram314_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram314_run0 0 0 0 11 (132842849551420) true).map Grid.toRows)
private def box27034_1_gram314_right : Option (Grid 12) := box27034_1_gram314_rightRows.map Grid.ofRows
private theorem box27034_1_gram314_right_eq : splitChild? row27034Orientation.signs box27034_1_gram314_run0 0 0 0 11 (132842849551420) true = box27034_1_gram314_right := by decide +kernel

private def box27034_1_gram315_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_1_gram314_left.bind (run row27034Orientation.signs 32 0x50b6504365b0546050b6504365b0546050b6504365b0546050b6504365b0546050b6504365b0546050b6504365b0546050b6504365b0546050b6504365b05460504365b0546050b665b050b665b050b665b0b260))).map Grid.toRows)
private def box27034_1_gram315_run0 : Option (Grid 12) := box27034_1_gram315_run0Rows.map Grid.ofRows
private theorem box27034_1_gram315_run0_eq : (box27034_1_gram314_left.bind (run row27034Orientation.signs 32 0x50b6504365b0546050b6504365b0546050b6504365b0546050b6504365b0546050b6504365b0546050b6504365b0546050b6504365b0546050b6504365b05460504365b0546050b665b050b665b050b665b0b260)) = box27034_1_gram315_run0 := by decide +kernel

private def box27034_1_gram315_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_1_gram315_run0.bind (run row27034Orientation.signs 10 0x50b6504365b0546050b6504365b0546050b65043))).map Grid.toRows)
private def box27034_1_gram315_run32 : Option (Grid 12) := box27034_1_gram315_run32Rows.map Grid.ofRows
private theorem box27034_1_gram315_run32_eq : (box27034_1_gram315_run0.bind (run row27034Orientation.signs 10 0x50b6504365b0546050b6504365b0546050b65043)) = box27034_1_gram315_run32 := by decide +kernel

private theorem box27034_1_gram315_run : box27034_1_gram314_left.bind (run row27034Orientation.signs 42 0x50b6504365b0546050b6504365b0546050b6504365b0546050b6504365b0546050b6504365b0546050b6504365b0546050b6504365b0546050b6504365b05460504365b0546050b665b050b665b050b665b0b260) = box27034_1_gram315_run32 :=
  run_from_eq row27034Orientation.signs 32 10 0x50b6504365b0546050b6504365b0546050b6504365b0546050b6504365b0546050b6504365b0546050b6504365b0546050b6504365b0546050b6504365b05460504365b0546050b665b050b665b050b665b0b260 box27034_1_gram315_run0_eq (box27034_1_gram315_run32_eq)

private def box27034_1_gram315_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram315_run32 0 0 4 6 (-133334497181353) false).map Grid.toRows)
private def box27034_1_gram315_left : Option (Grid 12) := box27034_1_gram315_leftRows.map Grid.ofRows
private theorem box27034_1_gram315_left_eq : splitChild? row27034Orientation.signs box27034_1_gram315_run32 0 0 4 6 (-133334497181353) false = box27034_1_gram315_left := by decide +kernel

private def box27034_1_gram315_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram315_run32 0 0 4 6 (-133334497181353) true).map Grid.toRows)
private def box27034_1_gram315_right : Option (Grid 12) := box27034_1_gram315_rightRows.map Grid.ofRows
private theorem box27034_1_gram315_right_eq : splitChild? row27034Orientation.signs box27034_1_gram315_run32 0 0 4 6 (-133334497181353) true = box27034_1_gram315_right := by decide +kernel

private def box27034_1_gram316_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_1_gram315_left.bind (run row27034Orientation.signs 7 0x54b0b460b42042b6b49650415460))).map Grid.toRows)
private def box27034_1_gram316_run0 : Option (Grid 12) := box27034_1_gram316_run0Rows.map Grid.ofRows
private theorem box27034_1_gram316_run0_eq : (box27034_1_gram315_left.bind (run row27034Orientation.signs 7 0x54b0b460b42042b6b49650415460)) = box27034_1_gram316_run0 := by decide +kernel

private theorem box27034_1_gram316_run : box27034_1_gram315_left.bind (run row27034Orientation.signs 7 0x54b0b460b42042b6b49650415460) = box27034_1_gram316_run0 :=
  box27034_1_gram316_run0_eq

def box27034_1_gram316 : Tree 12 := .close 7 0x54b0b460b42042b6b49650415460
private theorem box27034_1_gram316_checked : box27034_1_gram316.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram315_left = true :=
  Tree.checkToFrom_close_eq box27034_1_gram316_run (by decide +kernel)

private def box27034_1_gram317_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_1_gram315_right.bind (run row27034Orientation.signs 7 0x6540541050b660b5504165b05460))).map Grid.toRows)
private def box27034_1_gram317_run0 : Option (Grid 12) := box27034_1_gram317_run0Rows.map Grid.ofRows
private theorem box27034_1_gram317_run0_eq : (box27034_1_gram315_right.bind (run row27034Orientation.signs 7 0x6540541050b660b5504165b05460)) = box27034_1_gram317_run0 := by decide +kernel

private theorem box27034_1_gram317_run : box27034_1_gram315_right.bind (run row27034Orientation.signs 7 0x6540541050b660b5504165b05460) = box27034_1_gram317_run0 :=
  box27034_1_gram317_run0_eq

def box27034_1_gram317 : Tree 12 := .close 7 0x6540541050b660b5504165b05460
private theorem box27034_1_gram317_checked : box27034_1_gram317.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram315_right = true :=
  Tree.checkToFrom_close_eq box27034_1_gram317_run (by decide +kernel)

def box27034_1_gram315 : Tree 12 := .split 42 0x50b6504365b0546050b6504365b0546050b6504365b0546050b6504365b0546050b6504365b0546050b6504365b0546050b6504365b0546050b6504365b05460504365b0546050b665b050b665b050b665b0b260 4 6 (-133334497181353) box27034_1_gram316 box27034_1_gram317
private theorem box27034_1_gram315_checked : box27034_1_gram315.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram314_left = true :=
  Tree.checkToFrom_split_eq box27034_1_gram315_run box27034_1_gram315_left_eq box27034_1_gram315_right_eq box27034_1_gram316_checked box27034_1_gram317_checked

private def box27034_1_gram318_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_1_gram314_right.bind (run row27034Orientation.signs 13 0x324042303210324142312140321042b6423121b0b260b430b130))).map Grid.toRows)
private def box27034_1_gram318_run0 : Option (Grid 12) := box27034_1_gram318_run0Rows.map Grid.ofRows
private theorem box27034_1_gram318_run0_eq : (box27034_1_gram314_right.bind (run row27034Orientation.signs 13 0x324042303210324142312140321042b6423121b0b260b430b130)) = box27034_1_gram318_run0 := by decide +kernel

private theorem box27034_1_gram318_run : box27034_1_gram314_right.bind (run row27034Orientation.signs 13 0x324042303210324142312140321042b6423121b0b260b430b130) = box27034_1_gram318_run0 :=
  box27034_1_gram318_run0_eq

def box27034_1_gram318 : Tree 12 := .close 13 0x324042303210324142312140321042b6423121b0b260b430b130
private theorem box27034_1_gram318_checked : box27034_1_gram318.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram314_right = true :=
  Tree.checkToFrom_close_eq box27034_1_gram318_run (by decide +kernel)

def box27034_1_gram314 : Tree 12 := .split 1 0x4260 0 11 (132842849551420) box27034_1_gram315 box27034_1_gram318
private theorem box27034_1_gram314_checked : box27034_1_gram314.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram302_right = true :=
  Tree.checkToFrom_split_eq box27034_1_gram314_run box27034_1_gram314_left_eq box27034_1_gram314_right_eq box27034_1_gram315_checked box27034_1_gram318_checked

def box27034_1_gram302 : Tree 12 := .split 1 0x50b6 4 6 (-157065249771695) box27034_1_gram303 box27034_1_gram314
private theorem box27034_1_gram302_checked : box27034_1_gram302.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram301_left = true :=
  Tree.checkToFrom_split_eq box27034_1_gram302_run box27034_1_gram302_left_eq box27034_1_gram302_right_eq box27034_1_gram303_checked box27034_1_gram314_checked

private def box27034_1_gram319_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_1_gram301_right.bind (run row27034Orientation.signs 1 0x6120))).map Grid.toRows)
private def box27034_1_gram319_run0 : Option (Grid 12) := box27034_1_gram319_run0Rows.map Grid.ofRows
private theorem box27034_1_gram319_run0_eq : (box27034_1_gram301_right.bind (run row27034Orientation.signs 1 0x6120)) = box27034_1_gram319_run0 := by decide +kernel

private theorem box27034_1_gram319_run : box27034_1_gram301_right.bind (run row27034Orientation.signs 1 0x6120) = box27034_1_gram319_run0 :=
  box27034_1_gram319_run0_eq

private def box27034_1_gram319_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram319_run0 0 0 4 6 (-157065249771695) false).map Grid.toRows)
private def box27034_1_gram319_left : Option (Grid 12) := box27034_1_gram319_leftRows.map Grid.ofRows
private theorem box27034_1_gram319_left_eq : splitChild? row27034Orientation.signs box27034_1_gram319_run0 0 0 4 6 (-157065249771695) false = box27034_1_gram319_left := by decide +kernel

private def box27034_1_gram319_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram319_run0 0 0 4 6 (-157065249771695) true).map Grid.toRows)
private def box27034_1_gram319_right : Option (Grid 12) := box27034_1_gram319_rightRows.map Grid.ofRows
private theorem box27034_1_gram319_right_eq : splitChild? row27034Orientation.signs box27034_1_gram319_run0 0 0 4 6 (-157065249771695) true = box27034_1_gram319_right := by decide +kernel

private def box27034_1_gram320_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_1_gram319_left.bind (run row27034Orientation.signs 3 0xb49642966394))).map Grid.toRows)
private def box27034_1_gram320_run0 : Option (Grid 12) := box27034_1_gram320_run0Rows.map Grid.ofRows
private theorem box27034_1_gram320_run0_eq : (box27034_1_gram319_left.bind (run row27034Orientation.signs 3 0xb49642966394)) = box27034_1_gram320_run0 := by decide +kernel

private theorem box27034_1_gram320_run : box27034_1_gram319_left.bind (run row27034Orientation.signs 3 0xb49642966394) = box27034_1_gram320_run0 :=
  box27034_1_gram320_run0_eq

private def box27034_1_gram320_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram320_run0 0 0 0 11 (132842849551420) false).map Grid.toRows)
private def box27034_1_gram320_left : Option (Grid 12) := box27034_1_gram320_leftRows.map Grid.ofRows
private theorem box27034_1_gram320_left_eq : splitChild? row27034Orientation.signs box27034_1_gram320_run0 0 0 0 11 (132842849551420) false = box27034_1_gram320_left := by decide +kernel

private def box27034_1_gram320_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram320_run0 0 0 0 11 (132842849551420) true).map Grid.toRows)
private def box27034_1_gram320_right : Option (Grid 12) := box27034_1_gram320_rightRows.map Grid.ofRows
private theorem box27034_1_gram320_right_eq : splitChild? row27034Orientation.signs box27034_1_gram320_run0 0 0 0 11 (132842849551420) true = box27034_1_gram320_right := by decide +kernel

private def box27034_1_gram321_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_1_gram320_left.bind (run row27034Orientation.signs 4 0x321021b0b260b140))).map Grid.toRows)
private def box27034_1_gram321_run0 : Option (Grid 12) := box27034_1_gram321_run0Rows.map Grid.ofRows
private theorem box27034_1_gram321_run0_eq : (box27034_1_gram320_left.bind (run row27034Orientation.signs 4 0x321021b0b260b140)) = box27034_1_gram321_run0 := by decide +kernel

private theorem box27034_1_gram321_run : box27034_1_gram320_left.bind (run row27034Orientation.signs 4 0x321021b0b260b140) = box27034_1_gram321_run0 :=
  box27034_1_gram321_run0_eq

private def box27034_1_gram321_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram321_run0 0 0 0 6 (85872992000666) false).map Grid.toRows)
private def box27034_1_gram321_left : Option (Grid 12) := box27034_1_gram321_leftRows.map Grid.ofRows
private theorem box27034_1_gram321_left_eq : splitChild? row27034Orientation.signs box27034_1_gram321_run0 0 0 0 6 (85872992000666) false = box27034_1_gram321_left := by decide +kernel

private def box27034_1_gram321_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram321_run0 0 0 0 6 (85872992000666) true).map Grid.toRows)
private def box27034_1_gram321_right : Option (Grid 12) := box27034_1_gram321_rightRows.map Grid.ofRows
private theorem box27034_1_gram321_right_eq : splitChild? row27034Orientation.signs box27034_1_gram321_run0 0 0 0 6 (85872992000666) true = box27034_1_gram321_right := by decide +kernel

private def box27034_1_gram322_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_1_gram321_left.bind (run row27034Orientation.signs 16 0x423121b03210b16561b021b0b16561b0b16561b0b16561b0b16565b061b0b260))).map Grid.toRows)
private def box27034_1_gram322_run0 : Option (Grid 12) := box27034_1_gram322_run0Rows.map Grid.ofRows
private theorem box27034_1_gram322_run0_eq : (box27034_1_gram321_left.bind (run row27034Orientation.signs 16 0x423121b03210b16561b021b0b16561b0b16561b0b16561b0b16565b061b0b260)) = box27034_1_gram322_run0 := by decide +kernel

private theorem box27034_1_gram322_run : box27034_1_gram321_left.bind (run row27034Orientation.signs 16 0x423121b03210b16561b021b0b16561b0b16561b0b16561b0b16565b061b0b260) = box27034_1_gram322_run0 :=
  box27034_1_gram322_run0_eq

private def box27034_1_gram322_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram322_run0 0 0 4 6 (-180796002362037) false).map Grid.toRows)
private def box27034_1_gram322_left : Option (Grid 12) := box27034_1_gram322_leftRows.map Grid.ofRows
private theorem box27034_1_gram322_left_eq : splitChild? row27034Orientation.signs box27034_1_gram322_run0 0 0 4 6 (-180796002362037) false = box27034_1_gram322_left := by decide +kernel

private def box27034_1_gram322_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram322_run0 0 0 4 6 (-180796002362037) true).map Grid.toRows)
private def box27034_1_gram322_right : Option (Grid 12) := box27034_1_gram322_rightRows.map Grid.ofRows
private theorem box27034_1_gram322_right_eq : splitChild? row27034Orientation.signs box27034_1_gram322_run0 0 0 4 6 (-180796002362037) true = box27034_1_gram322_right := by decide +kernel

private def box27034_1_gram323_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_1_gram322_left.bind (run row27034Orientation.signs 4 0x642042b6b4964260))).map Grid.toRows)
private def box27034_1_gram323_run0 : Option (Grid 12) := box27034_1_gram323_run0Rows.map Grid.ofRows
private theorem box27034_1_gram323_run0_eq : (box27034_1_gram322_left.bind (run row27034Orientation.signs 4 0x642042b6b4964260)) = box27034_1_gram323_run0 := by decide +kernel

private theorem box27034_1_gram323_run : box27034_1_gram322_left.bind (run row27034Orientation.signs 4 0x642042b6b4964260) = box27034_1_gram323_run0 :=
  box27034_1_gram323_run0_eq

def box27034_1_gram323 : Tree 12 := .close 4 0x642042b6b4964260
private theorem box27034_1_gram323_checked : box27034_1_gram323.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram322_left = true :=
  Tree.checkToFrom_close_eq box27034_1_gram323_run (by decide +kernel)

private def box27034_1_gram324_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_1_gram322_right.bind (run row27034Orientation.signs 7 0xb463b462b24142b0b46042606340))).map Grid.toRows)
private def box27034_1_gram324_run0 : Option (Grid 12) := box27034_1_gram324_run0Rows.map Grid.ofRows
private theorem box27034_1_gram324_run0_eq : (box27034_1_gram322_right.bind (run row27034Orientation.signs 7 0xb463b462b24142b0b46042606340)) = box27034_1_gram324_run0 := by decide +kernel

private theorem box27034_1_gram324_run : box27034_1_gram322_right.bind (run row27034Orientation.signs 7 0xb463b462b24142b0b46042606340) = box27034_1_gram324_run0 :=
  box27034_1_gram324_run0_eq

def box27034_1_gram324 : Tree 12 := .close 7 0xb463b462b24142b0b46042606340
private theorem box27034_1_gram324_checked : box27034_1_gram324.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram322_right = true :=
  Tree.checkToFrom_close_eq box27034_1_gram324_run (by decide +kernel)

def box27034_1_gram322 : Tree 12 := .split 16 0x423121b03210b16561b021b0b16561b0b16561b0b16561b0b16565b061b0b260 4 6 (-180796002362037) box27034_1_gram323 box27034_1_gram324
private theorem box27034_1_gram322_checked : box27034_1_gram322.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram321_left = true :=
  Tree.checkToFrom_split_eq box27034_1_gram322_run box27034_1_gram322_left_eq box27034_1_gram322_right_eq box27034_1_gram323_checked box27034_1_gram324_checked

private def box27034_1_gram325_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_1_gram321_right.bind (run row27034Orientation.signs 5 0xb310b120423121b0b260))).map Grid.toRows)
private def box27034_1_gram325_run0 : Option (Grid 12) := box27034_1_gram325_run0Rows.map Grid.ofRows
private theorem box27034_1_gram325_run0_eq : (box27034_1_gram321_right.bind (run row27034Orientation.signs 5 0xb310b120423121b0b260)) = box27034_1_gram325_run0 := by decide +kernel

private theorem box27034_1_gram325_run : box27034_1_gram321_right.bind (run row27034Orientation.signs 5 0xb310b120423121b0b260) = box27034_1_gram325_run0 :=
  box27034_1_gram325_run0_eq

private def box27034_1_gram325_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram325_run0 0 0 4 6 (-180796002362037) false).map Grid.toRows)
private def box27034_1_gram325_left : Option (Grid 12) := box27034_1_gram325_leftRows.map Grid.ofRows
private theorem box27034_1_gram325_left_eq : splitChild? row27034Orientation.signs box27034_1_gram325_run0 0 0 4 6 (-180796002362037) false = box27034_1_gram325_left := by decide +kernel

private def box27034_1_gram325_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram325_run0 0 0 4 6 (-180796002362037) true).map Grid.toRows)
private def box27034_1_gram325_right : Option (Grid 12) := box27034_1_gram325_rightRows.map Grid.ofRows
private theorem box27034_1_gram325_right_eq : splitChild? row27034Orientation.signs box27034_1_gram325_run0 0 0 4 6 (-180796002362037) true = box27034_1_gram325_right := by decide +kernel

private def box27034_1_gram326_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_1_gram325_left.bind (run row27034Orientation.signs 9 0x6240429692b3b96332406394936442606340))).map Grid.toRows)
private def box27034_1_gram326_run0 : Option (Grid 12) := box27034_1_gram326_run0Rows.map Grid.ofRows
private theorem box27034_1_gram326_run0_eq : (box27034_1_gram325_left.bind (run row27034Orientation.signs 9 0x6240429692b3b96332406394936442606340)) = box27034_1_gram326_run0 := by decide +kernel

private theorem box27034_1_gram326_run : box27034_1_gram325_left.bind (run row27034Orientation.signs 9 0x6240429692b3b96332406394936442606340) = box27034_1_gram326_run0 :=
  box27034_1_gram326_run0_eq

def box27034_1_gram326 : Tree 12 := .close 9 0x6240429692b3b96332406394936442606340
private theorem box27034_1_gram326_checked : box27034_1_gram326.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram325_left = true :=
  Tree.checkToFrom_close_eq box27034_1_gram326_run (by decide +kernel)

private def box27034_1_gram327_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_1_gram325_right.bind (run row27034Orientation.signs 2 0xb041b460))).map Grid.toRows)
private def box27034_1_gram327_run0 : Option (Grid 12) := box27034_1_gram327_run0Rows.map Grid.ofRows
private theorem box27034_1_gram327_run0_eq : (box27034_1_gram325_right.bind (run row27034Orientation.signs 2 0xb041b460)) = box27034_1_gram327_run0 := by decide +kernel

private theorem box27034_1_gram327_run : box27034_1_gram325_right.bind (run row27034Orientation.signs 2 0xb041b460) = box27034_1_gram327_run0 :=
  box27034_1_gram327_run0_eq

def box27034_1_gram327 : Tree 12 := .close 2 0xb041b460
private theorem box27034_1_gram327_checked : box27034_1_gram327.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram325_right = true :=
  Tree.checkToFrom_close_eq box27034_1_gram327_run (by decide +kernel)

def box27034_1_gram325 : Tree 12 := .split 5 0xb310b120423121b0b260 4 6 (-180796002362037) box27034_1_gram326 box27034_1_gram327
private theorem box27034_1_gram325_checked : box27034_1_gram325.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram321_right = true :=
  Tree.checkToFrom_split_eq box27034_1_gram325_run box27034_1_gram325_left_eq box27034_1_gram325_right_eq box27034_1_gram326_checked box27034_1_gram327_checked

def box27034_1_gram321 : Tree 12 := .split 4 0x321021b0b260b140 0 6 (85872992000666) box27034_1_gram322 box27034_1_gram325
private theorem box27034_1_gram321_checked : box27034_1_gram321.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram320_left = true :=
  Tree.checkToFrom_split_eq box27034_1_gram321_run box27034_1_gram321_left_eq box27034_1_gram321_right_eq box27034_1_gram322_checked box27034_1_gram325_checked

private theorem box27034_1_gram328_run : box27034_1_gram320_right.bind (run row27034Orientation.signs 0 0x0) = box27034_1_gram320_right :=
  run_from_zero row27034Orientation.signs 0 box27034_1_gram320_right

private def box27034_1_gram328_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram320_right 0 0 0 6 (85872992000666) false).map Grid.toRows)
private def box27034_1_gram328_left : Option (Grid 12) := box27034_1_gram328_leftRows.map Grid.ofRows
private theorem box27034_1_gram328_left_eq : splitChild? row27034Orientation.signs box27034_1_gram320_right 0 0 0 6 (85872992000666) false = box27034_1_gram328_left := by decide +kernel

private def box27034_1_gram328_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram320_right 0 0 0 6 (85872992000666) true).map Grid.toRows)
private def box27034_1_gram328_right : Option (Grid 12) := box27034_1_gram328_rightRows.map Grid.ofRows
private theorem box27034_1_gram328_right_eq : splitChild? row27034Orientation.signs box27034_1_gram320_right 0 0 0 6 (85872992000666) true = box27034_1_gram328_right := by decide +kernel

private def box27034_1_gram329_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_1_gram328_left.bind (run row27034Orientation.signs 15 0x21b0b16565b061b050b6b16561b0b16565b0b31050b665b0b120b2606140))).map Grid.toRows)
private def box27034_1_gram329_run0 : Option (Grid 12) := box27034_1_gram329_run0Rows.map Grid.ofRows
private theorem box27034_1_gram329_run0_eq : (box27034_1_gram328_left.bind (run row27034Orientation.signs 15 0x21b0b16565b061b050b6b16561b0b16565b0b31050b665b0b120b2606140)) = box27034_1_gram329_run0 := by decide +kernel

private theorem box27034_1_gram329_run : box27034_1_gram328_left.bind (run row27034Orientation.signs 15 0x21b0b16565b061b050b6b16561b0b16565b0b31050b665b0b120b2606140) = box27034_1_gram329_run0 :=
  box27034_1_gram329_run0_eq

private def box27034_1_gram329_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram329_run0 0 0 4 6 (-180796002362037) false).map Grid.toRows)
private def box27034_1_gram329_left : Option (Grid 12) := box27034_1_gram329_leftRows.map Grid.ofRows
private theorem box27034_1_gram329_left_eq : splitChild? row27034Orientation.signs box27034_1_gram329_run0 0 0 4 6 (-180796002362037) false = box27034_1_gram329_left := by decide +kernel

private def box27034_1_gram329_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram329_run0 0 0 4 6 (-180796002362037) true).map Grid.toRows)
private def box27034_1_gram329_right : Option (Grid 12) := box27034_1_gram329_rightRows.map Grid.ofRows
private theorem box27034_1_gram329_right_eq : splitChild? row27034Orientation.signs box27034_1_gram329_run0 0 0 4 6 (-180796002362037) true = box27034_1_gram329_right := by decide +kernel

private def box27034_1_gram330_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_1_gram329_left.bind (run row27034Orientation.signs 7 0x43214260214042b6b49642313210))).map Grid.toRows)
private def box27034_1_gram330_run0 : Option (Grid 12) := box27034_1_gram330_run0Rows.map Grid.ofRows
private theorem box27034_1_gram330_run0_eq : (box27034_1_gram329_left.bind (run row27034Orientation.signs 7 0x43214260214042b6b49642313210)) = box27034_1_gram330_run0 := by decide +kernel

private theorem box27034_1_gram330_run : box27034_1_gram329_left.bind (run row27034Orientation.signs 7 0x43214260214042b6b49642313210) = box27034_1_gram330_run0 :=
  box27034_1_gram330_run0_eq

def box27034_1_gram330 : Tree 12 := .close 7 0x43214260214042b6b49642313210
private theorem box27034_1_gram330_checked : box27034_1_gram330.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram329_left = true :=
  Tree.checkToFrom_close_eq box27034_1_gram330_run (by decide +kernel)

private def box27034_1_gram331_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_1_gram329_right.bind (run row27034Orientation.signs 3 0xb463b4606340))).map Grid.toRows)
private def box27034_1_gram331_run0 : Option (Grid 12) := box27034_1_gram331_run0Rows.map Grid.ofRows
private theorem box27034_1_gram331_run0_eq : (box27034_1_gram329_right.bind (run row27034Orientation.signs 3 0xb463b4606340)) = box27034_1_gram331_run0 := by decide +kernel

private theorem box27034_1_gram331_run : box27034_1_gram329_right.bind (run row27034Orientation.signs 3 0xb463b4606340) = box27034_1_gram331_run0 :=
  box27034_1_gram331_run0_eq

def box27034_1_gram331 : Tree 12 := .close 3 0xb463b4606340
private theorem box27034_1_gram331_checked : box27034_1_gram331.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram329_right = true :=
  Tree.checkToFrom_close_eq box27034_1_gram331_run (by decide +kernel)

def box27034_1_gram329 : Tree 12 := .split 15 0x21b0b16565b061b050b6b16561b0b16565b0b31050b665b0b120b2606140 4 6 (-180796002362037) box27034_1_gram330 box27034_1_gram331
private theorem box27034_1_gram329_checked : box27034_1_gram329.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram328_left = true :=
  Tree.checkToFrom_split_eq box27034_1_gram329_run box27034_1_gram329_left_eq box27034_1_gram329_right_eq box27034_1_gram330_checked box27034_1_gram331_checked

private def box27034_1_gram332_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_1_gram328_right.bind (run row27034Orientation.signs 9 0x4231b410321021b0b120b16565b0b2606140))).map Grid.toRows)
private def box27034_1_gram332_run0 : Option (Grid 12) := box27034_1_gram332_run0Rows.map Grid.ofRows
private theorem box27034_1_gram332_run0_eq : (box27034_1_gram328_right.bind (run row27034Orientation.signs 9 0x4231b410321021b0b120b16565b0b2606140)) = box27034_1_gram332_run0 := by decide +kernel

private theorem box27034_1_gram332_run : box27034_1_gram328_right.bind (run row27034Orientation.signs 9 0x4231b410321021b0b120b16565b0b2606140) = box27034_1_gram332_run0 :=
  box27034_1_gram332_run0_eq

private def box27034_1_gram332_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram332_run0 0 0 4 6 (-180796002362037) false).map Grid.toRows)
private def box27034_1_gram332_left : Option (Grid 12) := box27034_1_gram332_leftRows.map Grid.ofRows
private theorem box27034_1_gram332_left_eq : splitChild? row27034Orientation.signs box27034_1_gram332_run0 0 0 4 6 (-180796002362037) false = box27034_1_gram332_left := by decide +kernel

private def box27034_1_gram332_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram332_run0 0 0 4 6 (-180796002362037) true).map Grid.toRows)
private def box27034_1_gram332_right : Option (Grid 12) := box27034_1_gram332_rightRows.map Grid.ofRows
private theorem box27034_1_gram332_right_eq : splitChild? row27034Orientation.signs box27034_1_gram332_run0 0 0 4 6 (-180796002362037) true = box27034_1_gram332_right := by decide +kernel

private def box27034_1_gram333_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_1_gram332_left.bind (run row27034Orientation.signs 7 0x429692b4b964b46242b6b4964260))).map Grid.toRows)
private def box27034_1_gram333_run0 : Option (Grid 12) := box27034_1_gram333_run0Rows.map Grid.ofRows
private theorem box27034_1_gram333_run0_eq : (box27034_1_gram332_left.bind (run row27034Orientation.signs 7 0x429692b4b964b46242b6b4964260)) = box27034_1_gram333_run0 := by decide +kernel

private theorem box27034_1_gram333_run : box27034_1_gram332_left.bind (run row27034Orientation.signs 7 0x429692b4b964b46242b6b4964260) = box27034_1_gram333_run0 :=
  box27034_1_gram333_run0_eq

def box27034_1_gram333 : Tree 12 := .close 7 0x429692b4b964b46242b6b4964260
private theorem box27034_1_gram333_checked : box27034_1_gram333.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram332_left = true :=
  Tree.checkToFrom_close_eq box27034_1_gram333_run (by decide +kernel)

private def box27034_1_gram334_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_1_gram332_right.bind (run row27034Orientation.signs 4 0xb462b241b4604260))).map Grid.toRows)
private def box27034_1_gram334_run0 : Option (Grid 12) := box27034_1_gram334_run0Rows.map Grid.ofRows
private theorem box27034_1_gram334_run0_eq : (box27034_1_gram332_right.bind (run row27034Orientation.signs 4 0xb462b241b4604260)) = box27034_1_gram334_run0 := by decide +kernel

private theorem box27034_1_gram334_run : box27034_1_gram332_right.bind (run row27034Orientation.signs 4 0xb462b241b4604260) = box27034_1_gram334_run0 :=
  box27034_1_gram334_run0_eq

def box27034_1_gram334 : Tree 12 := .close 4 0xb462b241b4604260
private theorem box27034_1_gram334_checked : box27034_1_gram334.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram332_right = true :=
  Tree.checkToFrom_close_eq box27034_1_gram334_run (by decide +kernel)

def box27034_1_gram332 : Tree 12 := .split 9 0x4231b410321021b0b120b16565b0b2606140 4 6 (-180796002362037) box27034_1_gram333 box27034_1_gram334
private theorem box27034_1_gram332_checked : box27034_1_gram332.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram328_right = true :=
  Tree.checkToFrom_split_eq box27034_1_gram332_run box27034_1_gram332_left_eq box27034_1_gram332_right_eq box27034_1_gram333_checked box27034_1_gram334_checked

def box27034_1_gram328 : Tree 12 := .split 0 0x0 0 6 (85872992000666) box27034_1_gram329 box27034_1_gram332
private theorem box27034_1_gram328_checked : box27034_1_gram328.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram320_right = true :=
  Tree.checkToFrom_split_eq box27034_1_gram328_run box27034_1_gram328_left_eq box27034_1_gram328_right_eq box27034_1_gram329_checked box27034_1_gram332_checked

def box27034_1_gram320 : Tree 12 := .split 3 0xb49642966394 0 11 (132842849551420) box27034_1_gram321 box27034_1_gram328
private theorem box27034_1_gram320_checked : box27034_1_gram320.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram319_left = true :=
  Tree.checkToFrom_split_eq box27034_1_gram320_run box27034_1_gram320_left_eq box27034_1_gram320_right_eq box27034_1_gram321_checked box27034_1_gram328_checked

private theorem box27034_1_gram335_run : box27034_1_gram319_right.bind (run row27034Orientation.signs 0 0x0) = box27034_1_gram319_right :=
  run_from_zero row27034Orientation.signs 0 box27034_1_gram319_right

private def box27034_1_gram335_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram319_right 0 0 0 11 (132842849551420) false).map Grid.toRows)
private def box27034_1_gram335_left : Option (Grid 12) := box27034_1_gram335_leftRows.map Grid.ofRows
private theorem box27034_1_gram335_left_eq : splitChild? row27034Orientation.signs box27034_1_gram319_right 0 0 0 11 (132842849551420) false = box27034_1_gram335_left := by decide +kernel

private def box27034_1_gram335_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram319_right 0 0 0 11 (132842849551420) true).map Grid.toRows)
private def box27034_1_gram335_right : Option (Grid 12) := box27034_1_gram335_rightRows.map Grid.ofRows
private theorem box27034_1_gram335_right_eq : splitChild? row27034Orientation.signs box27034_1_gram319_right 0 0 0 11 (132842849551420) true = box27034_1_gram335_right := by decide +kernel

private def box27034_1_gram336_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_1_gram335_left.bind (run row27034Orientation.signs 3 0xb430b130b310))).map Grid.toRows)
private def box27034_1_gram336_run0 : Option (Grid 12) := box27034_1_gram336_run0Rows.map Grid.ofRows
private theorem box27034_1_gram336_run0_eq : (box27034_1_gram335_left.bind (run row27034Orientation.signs 3 0xb430b130b310)) = box27034_1_gram336_run0 := by decide +kernel

private theorem box27034_1_gram336_run : box27034_1_gram335_left.bind (run row27034Orientation.signs 3 0xb430b130b310) = box27034_1_gram336_run0 :=
  box27034_1_gram336_run0_eq

private def box27034_1_gram336_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram336_run0 0 0 0 6 (85872992000666) false).map Grid.toRows)
private def box27034_1_gram336_left : Option (Grid 12) := box27034_1_gram336_leftRows.map Grid.ofRows
private theorem box27034_1_gram336_left_eq : splitChild? row27034Orientation.signs box27034_1_gram336_run0 0 0 0 6 (85872992000666) false = box27034_1_gram336_left := by decide +kernel

private def box27034_1_gram336_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram336_run0 0 0 0 6 (85872992000666) true).map Grid.toRows)
private def box27034_1_gram336_right : Option (Grid 12) := box27034_1_gram336_rightRows.map Grid.ofRows
private theorem box27034_1_gram336_right_eq : splitChild? row27034Orientation.signs box27034_1_gram336_run0 0 0 0 6 (85872992000666) true = box27034_1_gram336_right := by decide +kernel

private def box27034_1_gram337_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_1_gram336_left.bind (run row27034Orientation.signs 29 0xb06464b0b460b46363406310614361b06310b165614361b06310b16561b0b16561b0b16561b0b16561b0b16565b061b050b665b050b665b06340))).map Grid.toRows)
private def box27034_1_gram337_run0 : Option (Grid 12) := box27034_1_gram337_run0Rows.map Grid.ofRows
private theorem box27034_1_gram337_run0_eq : (box27034_1_gram336_left.bind (run row27034Orientation.signs 29 0xb06464b0b460b46363406310614361b06310b165614361b06310b16561b0b16561b0b16561b0b16561b0b16565b061b050b665b050b665b06340)) = box27034_1_gram337_run0 := by decide +kernel

private theorem box27034_1_gram337_run : box27034_1_gram336_left.bind (run row27034Orientation.signs 29 0xb06464b0b460b46363406310614361b06310b165614361b06310b16561b0b16561b0b16561b0b16561b0b16565b061b050b665b050b665b06340) = box27034_1_gram337_run0 :=
  box27034_1_gram337_run0_eq

def box27034_1_gram337 : Tree 12 := .close 29 0xb06464b0b460b46363406310614361b06310b165614361b06310b16561b0b16561b0b16561b0b16561b0b16565b061b050b665b050b665b06340
private theorem box27034_1_gram337_checked : box27034_1_gram337.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram336_left = true :=
  Tree.checkToFrom_close_eq box27034_1_gram337_run (by decide +kernel)

private def box27034_1_gram338_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_1_gram336_right.bind (run row27034Orientation.signs 12 0x30949364906464b0b46090b6b964b4636340631061b06120))).map Grid.toRows)
private def box27034_1_gram338_run0 : Option (Grid 12) := box27034_1_gram338_run0Rows.map Grid.ofRows
private theorem box27034_1_gram338_run0_eq : (box27034_1_gram336_right.bind (run row27034Orientation.signs 12 0x30949364906464b0b46090b6b964b4636340631061b06120)) = box27034_1_gram338_run0 := by decide +kernel

private theorem box27034_1_gram338_run : box27034_1_gram336_right.bind (run row27034Orientation.signs 12 0x30949364906464b0b46090b6b964b4636340631061b06120) = box27034_1_gram338_run0 :=
  box27034_1_gram338_run0_eq

def box27034_1_gram338 : Tree 12 := .close 12 0x30949364906464b0b46090b6b964b4636340631061b06120
private theorem box27034_1_gram338_checked : box27034_1_gram338.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram336_right = true :=
  Tree.checkToFrom_close_eq box27034_1_gram338_run (by decide +kernel)

def box27034_1_gram336 : Tree 12 := .split 3 0xb430b130b310 0 6 (85872992000666) box27034_1_gram337 box27034_1_gram338
private theorem box27034_1_gram336_checked : box27034_1_gram336.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram335_left = true :=
  Tree.checkToFrom_split_eq box27034_1_gram336_run box27034_1_gram336_left_eq box27034_1_gram336_right_eq box27034_1_gram337_checked box27034_1_gram338_checked

private def box27034_1_gram339_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_1_gram335_right.bind (run row27034Orientation.signs 14 0x43214260324042b64231b460b4204210321042b621b0b260b430b130))).map Grid.toRows)
private def box27034_1_gram339_run0 : Option (Grid 12) := box27034_1_gram339_run0Rows.map Grid.ofRows
private theorem box27034_1_gram339_run0_eq : (box27034_1_gram335_right.bind (run row27034Orientation.signs 14 0x43214260324042b64231b460b4204210321042b621b0b260b430b130)) = box27034_1_gram339_run0 := by decide +kernel

private theorem box27034_1_gram339_run : box27034_1_gram335_right.bind (run row27034Orientation.signs 14 0x43214260324042b64231b460b4204210321042b621b0b260b430b130) = box27034_1_gram339_run0 :=
  box27034_1_gram339_run0_eq

def box27034_1_gram339 : Tree 12 := .close 14 0x43214260324042b64231b460b4204210321042b621b0b260b430b130
private theorem box27034_1_gram339_checked : box27034_1_gram339.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram335_right = true :=
  Tree.checkToFrom_close_eq box27034_1_gram339_run (by decide +kernel)

def box27034_1_gram335 : Tree 12 := .split 0 0x0 0 11 (132842849551420) box27034_1_gram336 box27034_1_gram339
private theorem box27034_1_gram335_checked : box27034_1_gram335.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram319_right = true :=
  Tree.checkToFrom_split_eq box27034_1_gram335_run box27034_1_gram335_left_eq box27034_1_gram335_right_eq box27034_1_gram336_checked box27034_1_gram339_checked

def box27034_1_gram319 : Tree 12 := .split 1 0x6120 4 6 (-157065249771695) box27034_1_gram320 box27034_1_gram335
private theorem box27034_1_gram319_checked : box27034_1_gram319.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram301_right = true :=
  Tree.checkToFrom_split_eq box27034_1_gram319_run box27034_1_gram319_left_eq box27034_1_gram319_right_eq box27034_1_gram320_checked box27034_1_gram335_checked

def box27034_1_gram301 : Tree 12 := .split 0 0x0 0 6 (62142239410324) box27034_1_gram302 box27034_1_gram319
private theorem box27034_1_gram301_checked : box27034_1_gram301.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram300_left = true :=
  Tree.checkToFrom_split_eq box27034_1_gram301_run box27034_1_gram301_left_eq box27034_1_gram301_right_eq box27034_1_gram302_checked box27034_1_gram319_checked

private def box27034_1_gram340_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_1_gram300_right.bind (run row27034Orientation.signs 5 0x80b350b3b430b120b310))).map Grid.toRows)
private def box27034_1_gram340_run0 : Option (Grid 12) := box27034_1_gram340_run0Rows.map Grid.ofRows
private theorem box27034_1_gram340_run0_eq : (box27034_1_gram300_right.bind (run row27034Orientation.signs 5 0x80b350b3b430b120b310)) = box27034_1_gram340_run0 := by decide +kernel

private theorem box27034_1_gram340_run : box27034_1_gram300_right.bind (run row27034Orientation.signs 5 0x80b350b3b430b120b310) = box27034_1_gram340_run0 :=
  box27034_1_gram340_run0_eq

private def box27034_1_gram340_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram340_run0 0 0 0 6 (62142239410324) false).map Grid.toRows)
private def box27034_1_gram340_left : Option (Grid 12) := box27034_1_gram340_leftRows.map Grid.ofRows
private theorem box27034_1_gram340_left_eq : splitChild? row27034Orientation.signs box27034_1_gram340_run0 0 0 0 6 (62142239410324) false = box27034_1_gram340_left := by decide +kernel

private def box27034_1_gram340_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram340_run0 0 0 0 6 (62142239410324) true).map Grid.toRows)
private def box27034_1_gram340_right : Option (Grid 12) := box27034_1_gram340_rightRows.map Grid.ofRows
private theorem box27034_1_gram340_right_eq : splitChild? row27034Orientation.signs box27034_1_gram340_run0 0 0 0 6 (62142239410324) true = box27034_1_gram340_right := by decide +kernel

private def box27034_1_gram341_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_1_gram340_left.bind (run row27034Orientation.signs 3 0x86b063b06140))).map Grid.toRows)
private def box27034_1_gram341_run0 : Option (Grid 12) := box27034_1_gram341_run0Rows.map Grid.ofRows
private theorem box27034_1_gram341_run0_eq : (box27034_1_gram340_left.bind (run row27034Orientation.signs 3 0x86b063b06140)) = box27034_1_gram341_run0 := by decide +kernel

private theorem box27034_1_gram341_run : box27034_1_gram340_left.bind (run row27034Orientation.signs 3 0x86b063b06140) = box27034_1_gram341_run0 :=
  box27034_1_gram341_run0_eq

private def box27034_1_gram341_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram341_run0 0 0 4 6 (-157065249771695) false).map Grid.toRows)
private def box27034_1_gram341_left : Option (Grid 12) := box27034_1_gram341_leftRows.map Grid.ofRows
private theorem box27034_1_gram341_left_eq : splitChild? row27034Orientation.signs box27034_1_gram341_run0 0 0 4 6 (-157065249771695) false = box27034_1_gram341_left := by decide +kernel

private def box27034_1_gram341_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram341_run0 0 0 4 6 (-157065249771695) true).map Grid.toRows)
private def box27034_1_gram341_right : Option (Grid 12) := box27034_1_gram341_rightRows.map Grid.ofRows
private theorem box27034_1_gram341_right_eq : splitChild? row27034Orientation.signs box27034_1_gram341_run0 0 0 4 6 (-157065249771695) true = box27034_1_gram341_right := by decide +kernel

private def box27034_1_gram342_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_1_gram341_left.bind (run row27034Orientation.signs 5 0xb165618080b642606140))).map Grid.toRows)
private def box27034_1_gram342_run0 : Option (Grid 12) := box27034_1_gram342_run0Rows.map Grid.ofRows
private theorem box27034_1_gram342_run0_eq : (box27034_1_gram341_left.bind (run row27034Orientation.signs 5 0xb165618080b642606140)) = box27034_1_gram342_run0 := by decide +kernel

private theorem box27034_1_gram342_run : box27034_1_gram341_left.bind (run row27034Orientation.signs 5 0xb165618080b642606140) = box27034_1_gram342_run0 :=
  box27034_1_gram342_run0_eq

private def box27034_1_gram342_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram342_run0 0 0 0 11 (180632119818726) false).map Grid.toRows)
private def box27034_1_gram342_left : Option (Grid 12) := box27034_1_gram342_leftRows.map Grid.ofRows
private theorem box27034_1_gram342_left_eq : splitChild? row27034Orientation.signs box27034_1_gram342_run0 0 0 0 11 (180632119818726) false = box27034_1_gram342_left := by decide +kernel

private def box27034_1_gram342_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram342_run0 0 0 0 11 (180632119818726) true).map Grid.toRows)
private def box27034_1_gram342_right : Option (Grid 12) := box27034_1_gram342_rightRows.map Grid.ofRows
private theorem box27034_1_gram342_right_eq : splitChild? row27034Orientation.signs box27034_1_gram342_run0 0 0 0 11 (180632119818726) true = box27034_1_gram342_right := by decide +kernel

private def box27034_1_gram343_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_1_gram342_left.bind (run row27034Orientation.signs 29 0x32103240214042303210324121404231214042b621b0b140b42042b6b42042b6b42042b6423121b0b420321042b6b165423165b021b0b260b430))).map Grid.toRows)
private def box27034_1_gram343_run0 : Option (Grid 12) := box27034_1_gram343_run0Rows.map Grid.ofRows
private theorem box27034_1_gram343_run0_eq : (box27034_1_gram342_left.bind (run row27034Orientation.signs 29 0x32103240214042303210324121404231214042b621b0b140b42042b6b42042b6b42042b6423121b0b420321042b6b165423165b021b0b260b430)) = box27034_1_gram343_run0 := by decide +kernel

private theorem box27034_1_gram343_run : box27034_1_gram342_left.bind (run row27034Orientation.signs 29 0x32103240214042303210324121404231214042b621b0b140b42042b6b42042b6b42042b6423121b0b420321042b6b165423165b021b0b260b430) = box27034_1_gram343_run0 :=
  box27034_1_gram343_run0_eq

def box27034_1_gram343 : Tree 12 := .close 29 0x32103240214042303210324121404231214042b621b0b140b42042b6b42042b6b42042b6423121b0b420321042b6b165423165b021b0b260b430
private theorem box27034_1_gram343_checked : box27034_1_gram343.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram342_left = true :=
  Tree.checkToFrom_close_eq box27034_1_gram343_run (by decide +kernel)

private def box27034_1_gram344_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_1_gram342_right.bind (run row27034Orientation.signs 1 0xb180))).map Grid.toRows)
private def box27034_1_gram344_run0 : Option (Grid 12) := box27034_1_gram344_run0Rows.map Grid.ofRows
private theorem box27034_1_gram344_run0_eq : (box27034_1_gram342_right.bind (run row27034Orientation.signs 1 0xb180)) = box27034_1_gram344_run0 := by decide +kernel

private theorem box27034_1_gram344_run : box27034_1_gram342_right.bind (run row27034Orientation.signs 1 0xb180) = box27034_1_gram344_run0 :=
  box27034_1_gram344_run0_eq

def box27034_1_gram344 : Tree 12 := .close 1 0xb180
private theorem box27034_1_gram344_checked : box27034_1_gram344.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram342_right = true :=
  Tree.checkToFrom_close_eq box27034_1_gram344_run (by decide +kernel)

def box27034_1_gram342 : Tree 12 := .split 5 0xb165618080b642606140 0 11 (180632119818726) box27034_1_gram343 box27034_1_gram344
private theorem box27034_1_gram342_checked : box27034_1_gram342.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram341_left = true :=
  Tree.checkToFrom_split_eq box27034_1_gram342_run box27034_1_gram342_left_eq box27034_1_gram342_right_eq box27034_1_gram343_checked box27034_1_gram344_checked

private def box27034_1_gram345_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_1_gram341_right.bind (run row27034Orientation.signs 8 0x63b4b463634063106143631061436340))).map Grid.toRows)
private def box27034_1_gram345_run0 : Option (Grid 12) := box27034_1_gram345_run0Rows.map Grid.ofRows
private theorem box27034_1_gram345_run0_eq : (box27034_1_gram341_right.bind (run row27034Orientation.signs 8 0x63b4b463634063106143631061436340)) = box27034_1_gram345_run0 := by decide +kernel

private theorem box27034_1_gram345_run : box27034_1_gram341_right.bind (run row27034Orientation.signs 8 0x63b4b463634063106143631061436340) = box27034_1_gram345_run0 :=
  box27034_1_gram345_run0_eq

def box27034_1_gram345 : Tree 12 := .close 8 0x63b4b463634063106143631061436340
private theorem box27034_1_gram345_checked : box27034_1_gram345.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram341_right = true :=
  Tree.checkToFrom_close_eq box27034_1_gram345_run (by decide +kernel)

def box27034_1_gram341 : Tree 12 := .split 3 0x86b063b06140 4 6 (-157065249771695) box27034_1_gram342 box27034_1_gram345
private theorem box27034_1_gram341_checked : box27034_1_gram341.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram340_left = true :=
  Tree.checkToFrom_split_eq box27034_1_gram341_run box27034_1_gram341_left_eq box27034_1_gram341_right_eq box27034_1_gram342_checked box27034_1_gram345_checked

private theorem box27034_1_gram346_run : box27034_1_gram340_right.bind (run row27034Orientation.signs 0 0x0) = box27034_1_gram340_right :=
  run_from_zero row27034Orientation.signs 0 box27034_1_gram340_right

private def box27034_1_gram346_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram340_right 0 0 4 6 (-157065249771695) false).map Grid.toRows)
private def box27034_1_gram346_left : Option (Grid 12) := box27034_1_gram346_leftRows.map Grid.ofRows
private theorem box27034_1_gram346_left_eq : splitChild? row27034Orientation.signs box27034_1_gram340_right 0 0 4 6 (-157065249771695) false = box27034_1_gram346_left := by decide +kernel

private def box27034_1_gram346_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram340_right 0 0 4 6 (-157065249771695) true).map Grid.toRows)
private def box27034_1_gram346_right : Option (Grid 12) := box27034_1_gram346_rightRows.map Grid.ofRows
private theorem box27034_1_gram346_right_eq : splitChild? row27034Orientation.signs box27034_1_gram340_right 0 0 4 6 (-157065249771695) true = box27034_1_gram346_right := by decide +kernel

private theorem box27034_1_gram347_run : box27034_1_gram346_left.bind (run row27034Orientation.signs 0 0x0) = box27034_1_gram346_left :=
  run_from_zero row27034Orientation.signs 0 box27034_1_gram346_left

private def box27034_1_gram347_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram346_left 0 0 0 11 (180632119818726) false).map Grid.toRows)
private def box27034_1_gram347_left : Option (Grid 12) := box27034_1_gram347_leftRows.map Grid.ofRows
private theorem box27034_1_gram347_left_eq : splitChild? row27034Orientation.signs box27034_1_gram346_left 0 0 0 11 (180632119818726) false = box27034_1_gram347_left := by decide +kernel

private def box27034_1_gram347_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram346_left 0 0 0 11 (180632119818726) true).map Grid.toRows)
private def box27034_1_gram347_right : Option (Grid 12) := box27034_1_gram347_rightRows.map Grid.ofRows
private theorem box27034_1_gram347_right_eq : splitChild? row27034Orientation.signs box27034_1_gram346_left 0 0 0 11 (180632119818726) true = box27034_1_gram347_right := by decide +kernel

private def box27034_1_gram348_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_1_gram347_left.bind (run row27034Orientation.signs 4 0x42b6b260b430b130))).map Grid.toRows)
private def box27034_1_gram348_run0 : Option (Grid 12) := box27034_1_gram348_run0Rows.map Grid.ofRows
private theorem box27034_1_gram348_run0_eq : (box27034_1_gram347_left.bind (run row27034Orientation.signs 4 0x42b6b260b430b130)) = box27034_1_gram348_run0 := by decide +kernel

private theorem box27034_1_gram348_run : box27034_1_gram347_left.bind (run row27034Orientation.signs 4 0x42b6b260b430b130) = box27034_1_gram348_run0 :=
  box27034_1_gram348_run0_eq

private def box27034_1_gram348_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram348_run0 0 0 0 6 (85872992000666) false).map Grid.toRows)
private def box27034_1_gram348_left : Option (Grid 12) := box27034_1_gram348_leftRows.map Grid.ofRows
private theorem box27034_1_gram348_left_eq : splitChild? row27034Orientation.signs box27034_1_gram348_run0 0 0 0 6 (85872992000666) false = box27034_1_gram348_left := by decide +kernel

private def box27034_1_gram348_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram348_run0 0 0 0 6 (85872992000666) true).map Grid.toRows)
private def box27034_1_gram348_right : Option (Grid 12) := box27034_1_gram348_rightRows.map Grid.ofRows
private theorem box27034_1_gram348_right_eq : splitChild? row27034Orientation.signs box27034_1_gram348_run0 0 0 0 6 (85872992000666) true = box27034_1_gram348_right := by decide +kernel

private def box27034_1_gram349_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_1_gram348_left.bind (run row27034Orientation.signs 18 0x432142603240321042b6b4602140b42042b6423121b0b420b120321042b6423121b0b260))).map Grid.toRows)
private def box27034_1_gram349_run0 : Option (Grid 12) := box27034_1_gram349_run0Rows.map Grid.ofRows
private theorem box27034_1_gram349_run0_eq : (box27034_1_gram348_left.bind (run row27034Orientation.signs 18 0x432142603240321042b6b4602140b42042b6423121b0b420b120321042b6423121b0b260)) = box27034_1_gram349_run0 := by decide +kernel

private theorem box27034_1_gram349_run : box27034_1_gram348_left.bind (run row27034Orientation.signs 18 0x432142603240321042b6b4602140b42042b6423121b0b420b120321042b6423121b0b260) = box27034_1_gram349_run0 :=
  box27034_1_gram349_run0_eq

def box27034_1_gram349 : Tree 12 := .close 18 0x432142603240321042b6b4602140b42042b6423121b0b420b120321042b6423121b0b260
private theorem box27034_1_gram349_checked : box27034_1_gram349.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram348_left = true :=
  Tree.checkToFrom_close_eq box27034_1_gram349_run (by decide +kernel)

private def box27034_1_gram350_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_1_gram348_right.bind (run row27034Orientation.signs 9 0x423121b0b120b410321021b0b260b1606120))).map Grid.toRows)
private def box27034_1_gram350_run0 : Option (Grid 12) := box27034_1_gram350_run0Rows.map Grid.ofRows
private theorem box27034_1_gram350_run0_eq : (box27034_1_gram348_right.bind (run row27034Orientation.signs 9 0x423121b0b120b410321021b0b260b1606120)) = box27034_1_gram350_run0 := by decide +kernel

private theorem box27034_1_gram350_run : box27034_1_gram348_right.bind (run row27034Orientation.signs 9 0x423121b0b120b410321021b0b260b1606120) = box27034_1_gram350_run0 :=
  box27034_1_gram350_run0_eq

private def box27034_1_gram350_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram350_run0 0 0 4 6 (-180796002362037) false).map Grid.toRows)
private def box27034_1_gram350_left : Option (Grid 12) := box27034_1_gram350_leftRows.map Grid.ofRows
private theorem box27034_1_gram350_left_eq : splitChild? row27034Orientation.signs box27034_1_gram350_run0 0 0 4 6 (-180796002362037) false = box27034_1_gram350_left := by decide +kernel

private def box27034_1_gram350_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram350_run0 0 0 4 6 (-180796002362037) true).map Grid.toRows)
private def box27034_1_gram350_right : Option (Grid 12) := box27034_1_gram350_rightRows.map Grid.ofRows
private theorem box27034_1_gram350_right_eq : splitChild? row27034Orientation.signs box27034_1_gram350_run0 0 0 4 6 (-180796002362037) true = box27034_1_gram350_right := by decide +kernel

private def box27034_1_gram351_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_1_gram350_left.bind (run row27034Orientation.signs 4 0x642042b6b4964260))).map Grid.toRows)
private def box27034_1_gram351_run0 : Option (Grid 12) := box27034_1_gram351_run0Rows.map Grid.ofRows
private theorem box27034_1_gram351_run0_eq : (box27034_1_gram350_left.bind (run row27034Orientation.signs 4 0x642042b6b4964260)) = box27034_1_gram351_run0 := by decide +kernel

private theorem box27034_1_gram351_run : box27034_1_gram350_left.bind (run row27034Orientation.signs 4 0x642042b6b4964260) = box27034_1_gram351_run0 :=
  box27034_1_gram351_run0_eq

def box27034_1_gram351 : Tree 12 := .close 4 0x642042b6b4964260
private theorem box27034_1_gram351_checked : box27034_1_gram351.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram350_left = true :=
  Tree.checkToFrom_close_eq box27034_1_gram351_run (by decide +kernel)

private def box27034_1_gram352_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_1_gram350_right.bind (run row27034Orientation.signs 3 0xb462b4604260))).map Grid.toRows)
private def box27034_1_gram352_run0 : Option (Grid 12) := box27034_1_gram352_run0Rows.map Grid.ofRows
private theorem box27034_1_gram352_run0_eq : (box27034_1_gram350_right.bind (run row27034Orientation.signs 3 0xb462b4604260)) = box27034_1_gram352_run0 := by decide +kernel

private theorem box27034_1_gram352_run : box27034_1_gram350_right.bind (run row27034Orientation.signs 3 0xb462b4604260) = box27034_1_gram352_run0 :=
  box27034_1_gram352_run0_eq

def box27034_1_gram352 : Tree 12 := .close 3 0xb462b4604260
private theorem box27034_1_gram352_checked : box27034_1_gram352.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram350_right = true :=
  Tree.checkToFrom_close_eq box27034_1_gram352_run (by decide +kernel)

def box27034_1_gram350 : Tree 12 := .split 9 0x423121b0b120b410321021b0b260b1606120 4 6 (-180796002362037) box27034_1_gram351 box27034_1_gram352
private theorem box27034_1_gram350_checked : box27034_1_gram350.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram348_right = true :=
  Tree.checkToFrom_split_eq box27034_1_gram350_run box27034_1_gram350_left_eq box27034_1_gram350_right_eq box27034_1_gram351_checked box27034_1_gram352_checked

def box27034_1_gram348 : Tree 12 := .split 4 0x42b6b260b430b130 0 6 (85872992000666) box27034_1_gram349 box27034_1_gram350
private theorem box27034_1_gram348_checked : box27034_1_gram348.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram347_left = true :=
  Tree.checkToFrom_split_eq box27034_1_gram348_run box27034_1_gram348_left_eq box27034_1_gram348_right_eq box27034_1_gram349_checked box27034_1_gram350_checked

private def box27034_1_gram353_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_1_gram347_right.bind (run row27034Orientation.signs 1 0xb180))).map Grid.toRows)
private def box27034_1_gram353_run0 : Option (Grid 12) := box27034_1_gram353_run0Rows.map Grid.ofRows
private theorem box27034_1_gram353_run0_eq : (box27034_1_gram347_right.bind (run row27034Orientation.signs 1 0xb180)) = box27034_1_gram353_run0 := by decide +kernel

private theorem box27034_1_gram353_run : box27034_1_gram347_right.bind (run row27034Orientation.signs 1 0xb180) = box27034_1_gram353_run0 :=
  box27034_1_gram353_run0_eq

def box27034_1_gram353 : Tree 12 := .close 1 0xb180
private theorem box27034_1_gram353_checked : box27034_1_gram353.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram347_right = true :=
  Tree.checkToFrom_close_eq box27034_1_gram353_run (by decide +kernel)

def box27034_1_gram347 : Tree 12 := .split 0 0x0 0 11 (180632119818726) box27034_1_gram348 box27034_1_gram353
private theorem box27034_1_gram347_checked : box27034_1_gram347.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram346_left = true :=
  Tree.checkToFrom_split_eq box27034_1_gram347_run box27034_1_gram347_left_eq box27034_1_gram347_right_eq box27034_1_gram348_checked box27034_1_gram353_checked

private theorem box27034_1_gram354_run : box27034_1_gram346_right.bind (run row27034Orientation.signs 0 0x0) = box27034_1_gram346_right :=
  run_from_zero row27034Orientation.signs 0 box27034_1_gram346_right

private def box27034_1_gram354_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram346_right 0 0 0 11 (180632119818726) false).map Grid.toRows)
private def box27034_1_gram354_left : Option (Grid 12) := box27034_1_gram354_leftRows.map Grid.ofRows
private theorem box27034_1_gram354_left_eq : splitChild? row27034Orientation.signs box27034_1_gram346_right 0 0 0 11 (180632119818726) false = box27034_1_gram354_left := by decide +kernel

private def box27034_1_gram354_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram346_right 0 0 0 11 (180632119818726) true).map Grid.toRows)
private def box27034_1_gram354_right : Option (Grid 12) := box27034_1_gram354_rightRows.map Grid.ofRows
private theorem box27034_1_gram354_right_eq : splitChild? row27034Orientation.signs box27034_1_gram346_right 0 0 0 11 (180632119818726) true = box27034_1_gram354_right := by decide +kernel

private def box27034_1_gram355_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_1_gram354_left.bind (run row27034Orientation.signs 32 0x51606540614061306420541042b650b663b4b45360425041423121b054605410b2104210321042b650b665b361b021b0b140b21063b454b3b14365b0b460b310))).map Grid.toRows)
private def box27034_1_gram355_run0 : Option (Grid 12) := box27034_1_gram355_run0Rows.map Grid.ofRows
private theorem box27034_1_gram355_run0_eq : (box27034_1_gram354_left.bind (run row27034Orientation.signs 32 0x51606540614061306420541042b650b663b4b45360425041423121b054605410b2104210321042b650b665b361b021b0b140b21063b454b3b14365b0b460b310)) = box27034_1_gram355_run0 := by decide +kernel

private theorem box27034_1_gram355_run : box27034_1_gram354_left.bind (run row27034Orientation.signs 32 0x51606540614061306420541042b650b663b4b45360425041423121b054605410b2104210321042b650b665b361b021b0b140b21063b454b3b14365b0b460b310) = box27034_1_gram355_run0 :=
  box27034_1_gram355_run0_eq

def box27034_1_gram355 : Tree 12 := .close 32 0x51606540614061306420541042b650b663b4b45360425041423121b054605410b2104210321042b650b665b361b021b0b140b21063b454b3b14365b0b460b310
private theorem box27034_1_gram355_checked : box27034_1_gram355.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram354_left = true :=
  Tree.checkToFrom_close_eq box27034_1_gram355_run (by decide +kernel)

private def box27034_1_gram356_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_1_gram354_right.bind (run row27034Orientation.signs 1 0xb180))).map Grid.toRows)
private def box27034_1_gram356_run0 : Option (Grid 12) := box27034_1_gram356_run0Rows.map Grid.ofRows
private theorem box27034_1_gram356_run0_eq : (box27034_1_gram354_right.bind (run row27034Orientation.signs 1 0xb180)) = box27034_1_gram356_run0 := by decide +kernel

private theorem box27034_1_gram356_run : box27034_1_gram354_right.bind (run row27034Orientation.signs 1 0xb180) = box27034_1_gram356_run0 :=
  box27034_1_gram356_run0_eq

def box27034_1_gram356 : Tree 12 := .close 1 0xb180
private theorem box27034_1_gram356_checked : box27034_1_gram356.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram354_right = true :=
  Tree.checkToFrom_close_eq box27034_1_gram356_run (by decide +kernel)

def box27034_1_gram354 : Tree 12 := .split 0 0x0 0 11 (180632119818726) box27034_1_gram355 box27034_1_gram356
private theorem box27034_1_gram354_checked : box27034_1_gram354.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram346_right = true :=
  Tree.checkToFrom_split_eq box27034_1_gram354_run box27034_1_gram354_left_eq box27034_1_gram354_right_eq box27034_1_gram355_checked box27034_1_gram356_checked

def box27034_1_gram346 : Tree 12 := .split 0 0x0 4 6 (-157065249771695) box27034_1_gram347 box27034_1_gram354
private theorem box27034_1_gram346_checked : box27034_1_gram346.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram340_right = true :=
  Tree.checkToFrom_split_eq box27034_1_gram346_run box27034_1_gram346_left_eq box27034_1_gram346_right_eq box27034_1_gram347_checked box27034_1_gram354_checked

def box27034_1_gram340 : Tree 12 := .split 5 0x80b350b3b430b120b310 0 6 (62142239410324) box27034_1_gram341 box27034_1_gram346
private theorem box27034_1_gram340_checked : box27034_1_gram340.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram300_right = true :=
  Tree.checkToFrom_split_eq box27034_1_gram340_run box27034_1_gram340_left_eq box27034_1_gram340_right_eq box27034_1_gram341_checked box27034_1_gram346_checked

def box27034_1_gram300 : Tree 12 := .split 1 0x6394 0 11 (156737484685073) box27034_1_gram301 box27034_1_gram340
private theorem box27034_1_gram300_checked : box27034_1_gram300.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram299_left = true :=
  Tree.checkToFrom_split_eq box27034_1_gram300_run box27034_1_gram300_left_eq box27034_1_gram300_right_eq box27034_1_gram301_checked box27034_1_gram340_checked

private theorem box27034_1_gram357_run : box27034_1_gram299_right.bind (run row27034Orientation.signs 0 0x0) = box27034_1_gram299_right :=
  run_from_zero row27034Orientation.signs 0 box27034_1_gram299_right

private def box27034_1_gram357_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram299_right 0 0 0 11 (156737484685073) false).map Grid.toRows)
private def box27034_1_gram357_left : Option (Grid 12) := box27034_1_gram357_leftRows.map Grid.ofRows
private theorem box27034_1_gram357_left_eq : splitChild? row27034Orientation.signs box27034_1_gram299_right 0 0 0 11 (156737484685073) false = box27034_1_gram357_left := by decide +kernel

private def box27034_1_gram357_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram299_right 0 0 0 11 (156737484685073) true).map Grid.toRows)
private def box27034_1_gram357_right : Option (Grid 12) := box27034_1_gram357_rightRows.map Grid.ofRows
private theorem box27034_1_gram357_right_eq : splitChild? row27034Orientation.signs box27034_1_gram299_right 0 0 0 11 (156737484685073) true = box27034_1_gram357_right := by decide +kernel

private def box27034_1_gram358_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_1_gram357_left.bind (run row27034Orientation.signs 3 0x61b0b430b310))).map Grid.toRows)
private def box27034_1_gram358_run0 : Option (Grid 12) := box27034_1_gram358_run0Rows.map Grid.ofRows
private theorem box27034_1_gram358_run0_eq : (box27034_1_gram357_left.bind (run row27034Orientation.signs 3 0x61b0b430b310)) = box27034_1_gram358_run0 := by decide +kernel

private theorem box27034_1_gram358_run : box27034_1_gram357_left.bind (run row27034Orientation.signs 3 0x61b0b430b310) = box27034_1_gram358_run0 :=
  box27034_1_gram358_run0_eq

private def box27034_1_gram358_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram358_run0 0 0 4 6 (-62142239410325) false).map Grid.toRows)
private def box27034_1_gram358_left : Option (Grid 12) := box27034_1_gram358_leftRows.map Grid.ofRows
private theorem box27034_1_gram358_left_eq : splitChild? row27034Orientation.signs box27034_1_gram358_run0 0 0 4 6 (-62142239410325) false = box27034_1_gram358_left := by decide +kernel

private def box27034_1_gram358_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram358_run0 0 0 4 6 (-62142239410325) true).map Grid.toRows)
private def box27034_1_gram358_right : Option (Grid 12) := box27034_1_gram358_rightRows.map Grid.ofRows
private theorem box27034_1_gram358_right_eq : splitChild? row27034Orientation.signs box27034_1_gram358_run0 0 0 4 6 (-62142239410325) true = box27034_1_gram358_right := by decide +kernel

private theorem box27034_1_gram359_run : box27034_1_gram358_left.bind (run row27034Orientation.signs 0 0x0) = box27034_1_gram358_left :=
  run_from_zero row27034Orientation.signs 0 box27034_1_gram358_left

private def box27034_1_gram359_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram358_left 0 0 0 6 (62142239410324) false).map Grid.toRows)
private def box27034_1_gram359_left : Option (Grid 12) := box27034_1_gram359_leftRows.map Grid.ofRows
private theorem box27034_1_gram359_left_eq : splitChild? row27034Orientation.signs box27034_1_gram358_left 0 0 0 6 (62142239410324) false = box27034_1_gram359_left := by decide +kernel

private def box27034_1_gram359_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram358_left 0 0 0 6 (62142239410324) true).map Grid.toRows)
private def box27034_1_gram359_right : Option (Grid 12) := box27034_1_gram359_rightRows.map Grid.ofRows
private theorem box27034_1_gram359_right_eq : splitChild? row27034Orientation.signs box27034_1_gram358_left 0 0 0 6 (62142239410324) true = box27034_1_gram359_right := by decide +kernel

private def box27034_1_gram360_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_1_gram359_left.bind (run row27034Orientation.signs 7 0x40b6b46363406310614361b06340))).map Grid.toRows)
private def box27034_1_gram360_run0 : Option (Grid 12) := box27034_1_gram360_run0Rows.map Grid.ofRows
private theorem box27034_1_gram360_run0_eq : (box27034_1_gram359_left.bind (run row27034Orientation.signs 7 0x40b6b46363406310614361b06340)) = box27034_1_gram360_run0 := by decide +kernel

private theorem box27034_1_gram360_run : box27034_1_gram359_left.bind (run row27034Orientation.signs 7 0x40b6b46363406310614361b06340) = box27034_1_gram360_run0 :=
  box27034_1_gram360_run0_eq

def box27034_1_gram360 : Tree 12 := .close 7 0x40b6b46363406310614361b06340
private theorem box27034_1_gram360_checked : box27034_1_gram360.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram359_left = true :=
  Tree.checkToFrom_close_eq box27034_1_gram360_run (by decide +kernel)

private def box27034_1_gram361_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_1_gram359_right.bind (run row27034Orientation.signs 15 0x635163416540614050b661b06540b14054b66143504165b054b0b4606340))).map Grid.toRows)
private def box27034_1_gram361_run0 : Option (Grid 12) := box27034_1_gram361_run0Rows.map Grid.ofRows
private theorem box27034_1_gram361_run0_eq : (box27034_1_gram359_right.bind (run row27034Orientation.signs 15 0x635163416540614050b661b06540b14054b66143504165b054b0b4606340)) = box27034_1_gram361_run0 := by decide +kernel

private theorem box27034_1_gram361_run : box27034_1_gram359_right.bind (run row27034Orientation.signs 15 0x635163416540614050b661b06540b14054b66143504165b054b0b4606340) = box27034_1_gram361_run0 :=
  box27034_1_gram361_run0_eq

def box27034_1_gram361 : Tree 12 := .close 15 0x635163416540614050b661b06540b14054b66143504165b054b0b4606340
private theorem box27034_1_gram361_checked : box27034_1_gram361.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram359_right = true :=
  Tree.checkToFrom_close_eq box27034_1_gram361_run (by decide +kernel)

def box27034_1_gram359 : Tree 12 := .split 0 0x0 0 6 (62142239410324) box27034_1_gram360 box27034_1_gram361
private theorem box27034_1_gram359_checked : box27034_1_gram359.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram358_left = true :=
  Tree.checkToFrom_split_eq box27034_1_gram359_run box27034_1_gram359_left_eq box27034_1_gram359_right_eq box27034_1_gram360_checked box27034_1_gram361_checked

private def box27034_1_gram362_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_1_gram358_right.bind (run row27034Orientation.signs 8 0xb463634161b0b14063106143b4606340))).map Grid.toRows)
private def box27034_1_gram362_run0 : Option (Grid 12) := box27034_1_gram362_run0Rows.map Grid.ofRows
private theorem box27034_1_gram362_run0_eq : (box27034_1_gram358_right.bind (run row27034Orientation.signs 8 0xb463634161b0b14063106143b4606340)) = box27034_1_gram362_run0 := by decide +kernel

private theorem box27034_1_gram362_run : box27034_1_gram358_right.bind (run row27034Orientation.signs 8 0xb463634161b0b14063106143b4606340) = box27034_1_gram362_run0 :=
  box27034_1_gram362_run0_eq

def box27034_1_gram362 : Tree 12 := .close 8 0xb463634161b0b14063106143b4606340
private theorem box27034_1_gram362_checked : box27034_1_gram362.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram358_right = true :=
  Tree.checkToFrom_close_eq box27034_1_gram362_run (by decide +kernel)

def box27034_1_gram358 : Tree 12 := .split 3 0x61b0b430b310 4 6 (-62142239410325) box27034_1_gram359 box27034_1_gram362
private theorem box27034_1_gram358_checked : box27034_1_gram358.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram357_left = true :=
  Tree.checkToFrom_split_eq box27034_1_gram358_run box27034_1_gram358_left_eq box27034_1_gram358_right_eq box27034_1_gram359_checked box27034_1_gram362_checked

private def box27034_1_gram363_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_1_gram357_right.bind (run row27034Orientation.signs 5 0x843080b3b310b430b120))).map Grid.toRows)
private def box27034_1_gram363_run0 : Option (Grid 12) := box27034_1_gram363_run0Rows.map Grid.ofRows
private theorem box27034_1_gram363_run0_eq : (box27034_1_gram357_right.bind (run row27034Orientation.signs 5 0x843080b3b310b430b120)) = box27034_1_gram363_run0 := by decide +kernel

private theorem box27034_1_gram363_run : box27034_1_gram357_right.bind (run row27034Orientation.signs 5 0x843080b3b310b430b120) = box27034_1_gram363_run0 :=
  box27034_1_gram363_run0_eq

private def box27034_1_gram363_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram363_run0 0 0 4 6 (-62142239410325) false).map Grid.toRows)
private def box27034_1_gram363_left : Option (Grid 12) := box27034_1_gram363_leftRows.map Grid.ofRows
private theorem box27034_1_gram363_left_eq : splitChild? row27034Orientation.signs box27034_1_gram363_run0 0 0 4 6 (-62142239410325) false = box27034_1_gram363_left := by decide +kernel

private def box27034_1_gram363_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram363_run0 0 0 4 6 (-62142239410325) true).map Grid.toRows)
private def box27034_1_gram363_right : Option (Grid 12) := box27034_1_gram363_rightRows.map Grid.ofRows
private theorem box27034_1_gram363_right_eq : splitChild? row27034Orientation.signs box27034_1_gram363_run0 0 0 4 6 (-62142239410325) true = box27034_1_gram363_right := by decide +kernel

private def box27034_1_gram364_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_1_gram363_left.bind (run row27034Orientation.signs 8 0x63b86143864063b884b6864063406140))).map Grid.toRows)
private def box27034_1_gram364_run0 : Option (Grid 12) := box27034_1_gram364_run0Rows.map Grid.ofRows
private theorem box27034_1_gram364_run0_eq : (box27034_1_gram363_left.bind (run row27034Orientation.signs 8 0x63b86143864063b884b6864063406140)) = box27034_1_gram364_run0 := by decide +kernel

private theorem box27034_1_gram364_run : box27034_1_gram363_left.bind (run row27034Orientation.signs 8 0x63b86143864063b884b6864063406140) = box27034_1_gram364_run0 :=
  box27034_1_gram364_run0_eq

private def box27034_1_gram364_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram364_run0 0 0 0 6 (62142239410324) false).map Grid.toRows)
private def box27034_1_gram364_left : Option (Grid 12) := box27034_1_gram364_leftRows.map Grid.ofRows
private theorem box27034_1_gram364_left_eq : splitChild? row27034Orientation.signs box27034_1_gram364_run0 0 0 0 6 (62142239410324) false = box27034_1_gram364_left := by decide +kernel

private def box27034_1_gram364_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram364_run0 0 0 0 6 (62142239410324) true).map Grid.toRows)
private def box27034_1_gram364_right : Option (Grid 12) := box27034_1_gram364_rightRows.map Grid.ofRows
private theorem box27034_1_gram364_right_eq : splitChild? row27034Orientation.signs box27034_1_gram364_run0 0 0 0 6 (62142239410324) true = box27034_1_gram364_right := by decide +kernel

private def box27034_1_gram365_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_1_gram364_left.bind (run row27034Orientation.signs 5 0x64838463846063406310))).map Grid.toRows)
private def box27034_1_gram365_run0 : Option (Grid 12) := box27034_1_gram365_run0Rows.map Grid.ofRows
private theorem box27034_1_gram365_run0_eq : (box27034_1_gram364_left.bind (run row27034Orientation.signs 5 0x64838463846063406310)) = box27034_1_gram365_run0 := by decide +kernel

private theorem box27034_1_gram365_run : box27034_1_gram364_left.bind (run row27034Orientation.signs 5 0x64838463846063406310) = box27034_1_gram365_run0 :=
  box27034_1_gram365_run0_eq

def box27034_1_gram365 : Tree 12 := .close 5 0x64838463846063406310
private theorem box27034_1_gram365_checked : box27034_1_gram365.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram364_left = true :=
  Tree.checkToFrom_close_eq box27034_1_gram365_run (by decide +kernel)

private def box27034_1_gram366_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_1_gram364_right.bind (run row27034Orientation.signs 6 0xb463634063106143b4606340))).map Grid.toRows)
private def box27034_1_gram366_run0 : Option (Grid 12) := box27034_1_gram366_run0Rows.map Grid.ofRows
private theorem box27034_1_gram366_run0_eq : (box27034_1_gram364_right.bind (run row27034Orientation.signs 6 0xb463634063106143b4606340)) = box27034_1_gram366_run0 := by decide +kernel

private theorem box27034_1_gram366_run : box27034_1_gram364_right.bind (run row27034Orientation.signs 6 0xb463634063106143b4606340) = box27034_1_gram366_run0 :=
  box27034_1_gram366_run0_eq

def box27034_1_gram366 : Tree 12 := .close 6 0xb463634063106143b4606340
private theorem box27034_1_gram366_checked : box27034_1_gram366.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram364_right = true :=
  Tree.checkToFrom_close_eq box27034_1_gram366_run (by decide +kernel)

def box27034_1_gram364 : Tree 12 := .split 8 0x63b86143864063b884b6864063406140 0 6 (62142239410324) box27034_1_gram365 box27034_1_gram366
private theorem box27034_1_gram364_checked : box27034_1_gram364.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram363_left = true :=
  Tree.checkToFrom_split_eq box27034_1_gram364_run box27034_1_gram364_left_eq box27034_1_gram364_right_eq box27034_1_gram365_checked box27034_1_gram366_checked

private def box27034_1_gram367_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_1_gram363_right.bind (run row27034Orientation.signs 10 0x30b4b364b064b463604363b863b4b46386406340))).map Grid.toRows)
private def box27034_1_gram367_run0 : Option (Grid 12) := box27034_1_gram367_run0Rows.map Grid.ofRows
private theorem box27034_1_gram367_run0_eq : (box27034_1_gram363_right.bind (run row27034Orientation.signs 10 0x30b4b364b064b463604363b863b4b46386406340)) = box27034_1_gram367_run0 := by decide +kernel

private theorem box27034_1_gram367_run : box27034_1_gram363_right.bind (run row27034Orientation.signs 10 0x30b4b364b064b463604363b863b4b46386406340) = box27034_1_gram367_run0 :=
  box27034_1_gram367_run0_eq

def box27034_1_gram367 : Tree 12 := .close 10 0x30b4b364b064b463604363b863b4b46386406340
private theorem box27034_1_gram367_checked : box27034_1_gram367.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram363_right = true :=
  Tree.checkToFrom_close_eq box27034_1_gram367_run (by decide +kernel)

def box27034_1_gram363 : Tree 12 := .split 5 0x843080b3b310b430b120 4 6 (-62142239410325) box27034_1_gram364 box27034_1_gram367
private theorem box27034_1_gram363_checked : box27034_1_gram363.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram357_right = true :=
  Tree.checkToFrom_split_eq box27034_1_gram363_run box27034_1_gram363_left_eq box27034_1_gram363_right_eq box27034_1_gram364_checked box27034_1_gram367_checked

def box27034_1_gram357 : Tree 12 := .split 0 0x0 0 11 (156737484685073) box27034_1_gram358 box27034_1_gram363
private theorem box27034_1_gram357_checked : box27034_1_gram357.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram299_right = true :=
  Tree.checkToFrom_split_eq box27034_1_gram357_run box27034_1_gram357_left_eq box27034_1_gram357_right_eq box27034_1_gram358_checked box27034_1_gram363_checked

def box27034_1_gram299 : Tree 12 := .split 1 0x6320 4 6 (-109603744591010) box27034_1_gram300 box27034_1_gram357
theorem box27034_1_gram299_checked : box27034_1_gram299.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram298_left = true :=
  Tree.checkToFrom_split_eq box27034_1_gram299_run box27034_1_gram299_left_eq box27034_1_gram299_right_eq box27034_1_gram300_checked box27034_1_gram357_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
