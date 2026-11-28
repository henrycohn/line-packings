module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27034Box02.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27034Box02.Bounds

/-! # Gram checks for row 27034 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27034_2_gram311_run : box27034_2_gram310_left.bind (run row27034Orientation.signs 0 0x0) = box27034_2_gram310_left :=
  run_from_zero row27034Orientation.signs 0 box27034_2_gram310_left

private def box27034_2_gram311_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram310_left 0 0 4 6 (-110324860391599) false).map Grid.toRows)
private def box27034_2_gram311_left : Option (Grid 12) := box27034_2_gram311_leftRows.map Grid.ofRows
private theorem box27034_2_gram311_left_eq : splitChild? row27034Orientation.signs box27034_2_gram310_left 0 0 4 6 (-110324860391599) false = box27034_2_gram311_left := by decide +kernel

private def box27034_2_gram311_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram310_left 0 0 4 6 (-110324860391599) true).map Grid.toRows)
private def box27034_2_gram311_right : Option (Grid 12) := box27034_2_gram311_rightRows.map Grid.ofRows
private theorem box27034_2_gram311_right_eq : splitChild? row27034Orientation.signs box27034_2_gram310_left 0 0 4 6 (-110324860391599) true = box27034_2_gram311_right := by decide +kernel

private def box27034_2_gram312_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_2_gram311_left.bind (run row27034Orientation.signs 1 0x6394))).map Grid.toRows)
private def box27034_2_gram312_run0 : Option (Grid 12) := box27034_2_gram312_run0Rows.map Grid.ofRows
private theorem box27034_2_gram312_run0_eq : (box27034_2_gram311_left.bind (run row27034Orientation.signs 1 0x6394)) = box27034_2_gram312_run0 := by decide +kernel

private theorem box27034_2_gram312_run : box27034_2_gram311_left.bind (run row27034Orientation.signs 1 0x6394) = box27034_2_gram312_run0 :=
  box27034_2_gram312_run0_eq

private def box27034_2_gram312_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram312_run0 0 0 0 11 (157202243916071) false).map Grid.toRows)
private def box27034_2_gram312_left : Option (Grid 12) := box27034_2_gram312_leftRows.map Grid.ofRows
private theorem box27034_2_gram312_left_eq : splitChild? row27034Orientation.signs box27034_2_gram312_run0 0 0 0 11 (157202243916071) false = box27034_2_gram312_left := by decide +kernel

private def box27034_2_gram312_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram312_run0 0 0 0 11 (157202243916071) true).map Grid.toRows)
private def box27034_2_gram312_right : Option (Grid 12) := box27034_2_gram312_rightRows.map Grid.ofRows
private theorem box27034_2_gram312_right_eq : splitChild? row27034Orientation.signs box27034_2_gram312_run0 0 0 0 11 (157202243916071) true = box27034_2_gram312_right := by decide +kernel

private theorem box27034_2_gram313_run : box27034_2_gram312_left.bind (run row27034Orientation.signs 0 0x0) = box27034_2_gram312_left :=
  run_from_zero row27034Orientation.signs 0 box27034_2_gram312_left

private def box27034_2_gram313_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram312_left 0 0 0 6 (63039195157742) false).map Grid.toRows)
private def box27034_2_gram313_left : Option (Grid 12) := box27034_2_gram313_leftRows.map Grid.ofRows
private theorem box27034_2_gram313_left_eq : splitChild? row27034Orientation.signs box27034_2_gram312_left 0 0 0 6 (63039195157742) false = box27034_2_gram313_left := by decide +kernel

private def box27034_2_gram313_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram312_left 0 0 0 6 (63039195157742) true).map Grid.toRows)
private def box27034_2_gram313_right : Option (Grid 12) := box27034_2_gram313_rightRows.map Grid.ofRows
private theorem box27034_2_gram313_right_eq : splitChild? row27034Orientation.signs box27034_2_gram312_left 0 0 0 6 (63039195157742) true = box27034_2_gram313_right := by decide +kernel

private theorem box27034_2_gram314_run : box27034_2_gram313_left.bind (run row27034Orientation.signs 0 0x0) = box27034_2_gram313_left :=
  run_from_zero row27034Orientation.signs 0 box27034_2_gram313_left

private def box27034_2_gram314_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram313_left 0 0 4 6 (-157610525625456) false).map Grid.toRows)
private def box27034_2_gram314_left : Option (Grid 12) := box27034_2_gram314_leftRows.map Grid.ofRows
private theorem box27034_2_gram314_left_eq : splitChild? row27034Orientation.signs box27034_2_gram313_left 0 0 4 6 (-157610525625456) false = box27034_2_gram314_left := by decide +kernel

private def box27034_2_gram314_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram313_left 0 0 4 6 (-157610525625456) true).map Grid.toRows)
private def box27034_2_gram314_right : Option (Grid 12) := box27034_2_gram314_rightRows.map Grid.ofRows
private theorem box27034_2_gram314_right_eq : splitChild? row27034Orientation.signs box27034_2_gram313_left 0 0 4 6 (-157610525625456) true = box27034_2_gram314_right := by decide +kernel

private def box27034_2_gram315_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_2_gram314_left.bind (run row27034Orientation.signs 2 0xb4966394))).map Grid.toRows)
private def box27034_2_gram315_run0 : Option (Grid 12) := box27034_2_gram315_run0Rows.map Grid.ofRows
private theorem box27034_2_gram315_run0_eq : (box27034_2_gram314_left.bind (run row27034Orientation.signs 2 0xb4966394)) = box27034_2_gram315_run0 := by decide +kernel

private theorem box27034_2_gram315_run : box27034_2_gram314_left.bind (run row27034Orientation.signs 2 0xb4966394) = box27034_2_gram315_run0 :=
  box27034_2_gram315_run0_eq

private def box27034_2_gram315_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram315_run0 0 0 0 11 (133355270444450) false).map Grid.toRows)
private def box27034_2_gram315_left : Option (Grid 12) := box27034_2_gram315_leftRows.map Grid.ofRows
private theorem box27034_2_gram315_left_eq : splitChild? row27034Orientation.signs box27034_2_gram315_run0 0 0 0 11 (133355270444450) false = box27034_2_gram315_left := by decide +kernel

private def box27034_2_gram315_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram315_run0 0 0 0 11 (133355270444450) true).map Grid.toRows)
private def box27034_2_gram315_right : Option (Grid 12) := box27034_2_gram315_rightRows.map Grid.ofRows
private theorem box27034_2_gram315_right_eq : splitChild? row27034Orientation.signs box27034_2_gram315_run0 0 0 0 11 (133355270444450) true = box27034_2_gram315_right := by decide +kernel

private def box27034_2_gram316_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_2_gram315_left.bind (run row27034Orientation.signs 1 0xb310))).map Grid.toRows)
private def box27034_2_gram316_run0 : Option (Grid 12) := box27034_2_gram316_run0Rows.map Grid.ofRows
private theorem box27034_2_gram316_run0_eq : (box27034_2_gram315_left.bind (run row27034Orientation.signs 1 0xb310)) = box27034_2_gram316_run0 := by decide +kernel

private theorem box27034_2_gram316_run : box27034_2_gram315_left.bind (run row27034Orientation.signs 1 0xb310) = box27034_2_gram316_run0 :=
  box27034_2_gram316_run0_eq

private def box27034_2_gram316_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram316_run0 0 0 0 6 (39396362540814) false).map Grid.toRows)
private def box27034_2_gram316_left : Option (Grid 12) := box27034_2_gram316_leftRows.map Grid.ofRows
private theorem box27034_2_gram316_left_eq : splitChild? row27034Orientation.signs box27034_2_gram316_run0 0 0 0 6 (39396362540814) false = box27034_2_gram316_left := by decide +kernel

private def box27034_2_gram316_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram316_run0 0 0 0 6 (39396362540814) true).map Grid.toRows)
private def box27034_2_gram316_right : Option (Grid 12) := box27034_2_gram316_rightRows.map Grid.ofRows
private theorem box27034_2_gram316_right_eq : splitChild? row27034Orientation.signs box27034_2_gram316_run0 0 0 0 6 (39396362540814) true = box27034_2_gram316_right := by decide +kernel

private def box27034_2_gram317_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_2_gram316_left.bind (run row27034Orientation.signs 32 0x50b6504365b0546050b6504365b0546050b6504365b0546050b6504365b0546050b6504365b0546050b6504365b05460504365b0546050b65043546065b050b665b050b6904365b090b650b6936465b0))).map Grid.toRows)
private def box27034_2_gram317_run0 : Option (Grid 12) := box27034_2_gram317_run0Rows.map Grid.ofRows
private theorem box27034_2_gram317_run0_eq : (box27034_2_gram316_left.bind (run row27034Orientation.signs 32 0x50b6504365b0546050b6504365b0546050b6504365b0546050b6504365b0546050b6504365b0546050b6504365b05460504365b0546050b65043546065b050b665b050b6904365b090b650b6936465b0)) = box27034_2_gram317_run0 := by decide +kernel

private def box27034_2_gram317_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_2_gram317_run0.bind (run row27034Orientation.signs 8 0x50b6504365b0546050b6504365b05460))).map Grid.toRows)
private def box27034_2_gram317_run32 : Option (Grid 12) := box27034_2_gram317_run32Rows.map Grid.ofRows
private theorem box27034_2_gram317_run32_eq : (box27034_2_gram317_run0.bind (run row27034Orientation.signs 8 0x50b6504365b0546050b6504365b05460)) = box27034_2_gram317_run32 := by decide +kernel

private theorem box27034_2_gram317_run : box27034_2_gram316_left.bind (run row27034Orientation.signs 40 0x50b6504365b0546050b6504365b0546050b6504365b0546050b6504365b0546050b6504365b0546050b6504365b05460504365b0546050b65043546065b050b665b050b6904365b090b650b6936465b0) = box27034_2_gram317_run32 :=
  run_from_eq row27034Orientation.signs 32 8 0x50b6504365b0546050b6504365b0546050b6504365b0546050b6504365b0546050b6504365b0546050b6504365b05460504365b0546050b65043546065b050b665b050b6904365b090b650b6936465b0 box27034_2_gram317_run0_eq (box27034_2_gram317_run32_eq)

private def box27034_2_gram317_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram317_run32 0 0 4 6 (-181253358242384) false).map Grid.toRows)
private def box27034_2_gram317_left : Option (Grid 12) := box27034_2_gram317_leftRows.map Grid.ofRows
private theorem box27034_2_gram317_left_eq : splitChild? row27034Orientation.signs box27034_2_gram317_run32 0 0 4 6 (-181253358242384) false = box27034_2_gram317_left := by decide +kernel

private def box27034_2_gram317_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram317_run32 0 0 4 6 (-181253358242384) true).map Grid.toRows)
private def box27034_2_gram317_right : Option (Grid 12) := box27034_2_gram317_rightRows.map Grid.ofRows
private theorem box27034_2_gram317_right_eq : splitChild? row27034Orientation.signs box27034_2_gram317_run32 0 0 4 6 (-181253358242384) true = box27034_2_gram317_right := by decide +kernel

private def box27034_2_gram318_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_2_gram317_left.bind (run row27034Orientation.signs 6 0x903193606340914063949064))).map Grid.toRows)
private def box27034_2_gram318_run0 : Option (Grid 12) := box27034_2_gram318_run0Rows.map Grid.ofRows
private theorem box27034_2_gram318_run0_eq : (box27034_2_gram317_left.bind (run row27034Orientation.signs 6 0x903193606340914063949064)) = box27034_2_gram318_run0 := by decide +kernel

private theorem box27034_2_gram318_run : box27034_2_gram317_left.bind (run row27034Orientation.signs 6 0x903193606340914063949064) = box27034_2_gram318_run0 :=
  box27034_2_gram318_run0_eq

def box27034_2_gram318 : Tree 12 := .close 6 0x903193606340914063949064
private theorem box27034_2_gram318_checked : box27034_2_gram318.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram317_left = true :=
  Tree.checkToFrom_close_eq box27034_2_gram318_run (by decide +kernel)

private def box27034_2_gram319_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_2_gram317_right.bind (run row27034Orientation.signs 3 0x54b0b4605460))).map Grid.toRows)
private def box27034_2_gram319_run0 : Option (Grid 12) := box27034_2_gram319_run0Rows.map Grid.ofRows
private theorem box27034_2_gram319_run0_eq : (box27034_2_gram317_right.bind (run row27034Orientation.signs 3 0x54b0b4605460)) = box27034_2_gram319_run0 := by decide +kernel

private theorem box27034_2_gram319_run : box27034_2_gram317_right.bind (run row27034Orientation.signs 3 0x54b0b4605460) = box27034_2_gram319_run0 :=
  box27034_2_gram319_run0_eq

def box27034_2_gram319 : Tree 12 := .close 3 0x54b0b4605460
private theorem box27034_2_gram319_checked : box27034_2_gram319.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram317_right = true :=
  Tree.checkToFrom_close_eq box27034_2_gram319_run (by decide +kernel)

def box27034_2_gram317 : Tree 12 := .split 40 0x50b6504365b0546050b6504365b0546050b6504365b0546050b6504365b0546050b6504365b0546050b6504365b05460504365b0546050b65043546065b050b665b050b6904365b090b650b6936465b0 4 6 (-181253358242384) box27034_2_gram318 box27034_2_gram319
private theorem box27034_2_gram317_checked : box27034_2_gram317.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram316_left = true :=
  Tree.checkToFrom_split_eq box27034_2_gram317_run box27034_2_gram317_left_eq box27034_2_gram317_right_eq box27034_2_gram318_checked box27034_2_gram319_checked

private def box27034_2_gram320_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_2_gram316_right.bind (run row27034Orientation.signs 16 0xb16561b021b0b16561b0b16561b0b16561b0b16565b061b042b650b665b0b260))).map Grid.toRows)
private def box27034_2_gram320_run0 : Option (Grid 12) := box27034_2_gram320_run0Rows.map Grid.ofRows
private theorem box27034_2_gram320_run0_eq : (box27034_2_gram316_right.bind (run row27034Orientation.signs 16 0xb16561b021b0b16561b0b16561b0b16561b0b16565b061b042b650b665b0b260)) = box27034_2_gram320_run0 := by decide +kernel

private theorem box27034_2_gram320_run : box27034_2_gram316_right.bind (run row27034Orientation.signs 16 0xb16561b021b0b16561b0b16561b0b16561b0b16565b061b042b650b665b0b260) = box27034_2_gram320_run0 :=
  box27034_2_gram320_run0_eq

private def box27034_2_gram320_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram320_run0 0 0 4 6 (-181253358242384) false).map Grid.toRows)
private def box27034_2_gram320_left : Option (Grid 12) := box27034_2_gram320_leftRows.map Grid.ofRows
private theorem box27034_2_gram320_left_eq : splitChild? row27034Orientation.signs box27034_2_gram320_run0 0 0 4 6 (-181253358242384) false = box27034_2_gram320_left := by decide +kernel

private def box27034_2_gram320_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram320_run0 0 0 4 6 (-181253358242384) true).map Grid.toRows)
private def box27034_2_gram320_right : Option (Grid 12) := box27034_2_gram320_rightRows.map Grid.ofRows
private theorem box27034_2_gram320_right_eq : splitChild? row27034Orientation.signs box27034_2_gram320_run0 0 0 4 6 (-181253358242384) true = box27034_2_gram320_right := by decide +kernel

private def box27034_2_gram321_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_2_gram320_left.bind (run row27034Orientation.signs 11 0x4231426032606340214042b6b4966394423121b03210))).map Grid.toRows)
private def box27034_2_gram321_run0 : Option (Grid 12) := box27034_2_gram321_run0Rows.map Grid.ofRows
private theorem box27034_2_gram321_run0_eq : (box27034_2_gram320_left.bind (run row27034Orientation.signs 11 0x4231426032606340214042b6b4966394423121b03210)) = box27034_2_gram321_run0 := by decide +kernel

private theorem box27034_2_gram321_run : box27034_2_gram320_left.bind (run row27034Orientation.signs 11 0x4231426032606340214042b6b4966394423121b03210) = box27034_2_gram321_run0 :=
  box27034_2_gram321_run0_eq

def box27034_2_gram321 : Tree 12 := .close 11 0x4231426032606340214042b6b4966394423121b03210
private theorem box27034_2_gram321_checked : box27034_2_gram321.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram320_left = true :=
  Tree.checkToFrom_close_eq box27034_2_gram321_run (by decide +kernel)

private def box27034_2_gram322_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_2_gram320_right.bind (run row27034Orientation.signs 3 0xb463b4606340))).map Grid.toRows)
private def box27034_2_gram322_run0 : Option (Grid 12) := box27034_2_gram322_run0Rows.map Grid.ofRows
private theorem box27034_2_gram322_run0_eq : (box27034_2_gram320_right.bind (run row27034Orientation.signs 3 0xb463b4606340)) = box27034_2_gram322_run0 := by decide +kernel

private theorem box27034_2_gram322_run : box27034_2_gram320_right.bind (run row27034Orientation.signs 3 0xb463b4606340) = box27034_2_gram322_run0 :=
  box27034_2_gram322_run0_eq

def box27034_2_gram322 : Tree 12 := .close 3 0xb463b4606340
private theorem box27034_2_gram322_checked : box27034_2_gram322.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram320_right = true :=
  Tree.checkToFrom_close_eq box27034_2_gram322_run (by decide +kernel)

def box27034_2_gram320 : Tree 12 := .split 16 0xb16561b021b0b16561b0b16561b0b16561b0b16565b061b042b650b665b0b260 4 6 (-181253358242384) box27034_2_gram321 box27034_2_gram322
private theorem box27034_2_gram320_checked : box27034_2_gram320.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram316_right = true :=
  Tree.checkToFrom_split_eq box27034_2_gram320_run box27034_2_gram320_left_eq box27034_2_gram320_right_eq box27034_2_gram321_checked box27034_2_gram322_checked

def box27034_2_gram316 : Tree 12 := .split 1 0xb310 0 6 (39396362540814) box27034_2_gram317 box27034_2_gram320
private theorem box27034_2_gram316_checked : box27034_2_gram316.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram315_left = true :=
  Tree.checkToFrom_split_eq box27034_2_gram316_run box27034_2_gram316_left_eq box27034_2_gram316_right_eq box27034_2_gram317_checked box27034_2_gram320_checked

private def box27034_2_gram323_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_2_gram315_right.bind (run row27034Orientation.signs 2 0x50b6b310))).map Grid.toRows)
private def box27034_2_gram323_run0 : Option (Grid 12) := box27034_2_gram323_run0Rows.map Grid.ofRows
private theorem box27034_2_gram323_run0_eq : (box27034_2_gram315_right.bind (run row27034Orientation.signs 2 0x50b6b310)) = box27034_2_gram323_run0 := by decide +kernel

private theorem box27034_2_gram323_run : box27034_2_gram315_right.bind (run row27034Orientation.signs 2 0x50b6b310) = box27034_2_gram323_run0 :=
  box27034_2_gram323_run0_eq

private def box27034_2_gram323_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram323_run0 0 0 0 6 (39396362540814) false).map Grid.toRows)
private def box27034_2_gram323_left : Option (Grid 12) := box27034_2_gram323_leftRows.map Grid.ofRows
private theorem box27034_2_gram323_left_eq : splitChild? row27034Orientation.signs box27034_2_gram323_run0 0 0 0 6 (39396362540814) false = box27034_2_gram323_left := by decide +kernel

private def box27034_2_gram323_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram323_run0 0 0 0 6 (39396362540814) true).map Grid.toRows)
private def box27034_2_gram323_right : Option (Grid 12) := box27034_2_gram323_rightRows.map Grid.ofRows
private theorem box27034_2_gram323_right_eq : splitChild? row27034Orientation.signs box27034_2_gram323_run0 0 0 0 6 (39396362540814) true = box27034_2_gram323_right := by decide +kernel

private def box27034_2_gram324_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_2_gram323_left.bind (run row27034Orientation.signs 18 0x60b56540541050435460543050b6504365b0546050b665b050b665b050b665b050b665b0))).map Grid.toRows)
private def box27034_2_gram324_run0 : Option (Grid 12) := box27034_2_gram324_run0Rows.map Grid.ofRows
private theorem box27034_2_gram324_run0_eq : (box27034_2_gram323_left.bind (run row27034Orientation.signs 18 0x60b56540541050435460543050b6504365b0546050b665b050b665b050b665b050b665b0)) = box27034_2_gram324_run0 := by decide +kernel

private theorem box27034_2_gram324_run : box27034_2_gram323_left.bind (run row27034Orientation.signs 18 0x60b56540541050435460543050b6504365b0546050b665b050b665b050b665b050b665b0) = box27034_2_gram324_run0 :=
  box27034_2_gram324_run0_eq

def box27034_2_gram324 : Tree 12 := .close 18 0x60b56540541050435460543050b6504365b0546050b665b050b665b050b665b050b665b0
private theorem box27034_2_gram324_checked : box27034_2_gram324.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram323_left = true :=
  Tree.checkToFrom_close_eq box27034_2_gram324_run (by decide +kernel)

private def box27034_2_gram325_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_2_gram323_right.bind (run row27034Orientation.signs 6 0x9043906292b69364b2606340))).map Grid.toRows)
private def box27034_2_gram325_run0 : Option (Grid 12) := box27034_2_gram325_run0Rows.map Grid.ofRows
private theorem box27034_2_gram325_run0_eq : (box27034_2_gram323_right.bind (run row27034Orientation.signs 6 0x9043906292b69364b2606340)) = box27034_2_gram325_run0 := by decide +kernel

private theorem box27034_2_gram325_run : box27034_2_gram323_right.bind (run row27034Orientation.signs 6 0x9043906292b69364b2606340) = box27034_2_gram325_run0 :=
  box27034_2_gram325_run0_eq

private def box27034_2_gram325_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram325_run0 0 0 4 6 (-181253358242384) false).map Grid.toRows)
private def box27034_2_gram325_left : Option (Grid 12) := box27034_2_gram325_leftRows.map Grid.ofRows
private theorem box27034_2_gram325_left_eq : splitChild? row27034Orientation.signs box27034_2_gram325_run0 0 0 4 6 (-181253358242384) false = box27034_2_gram325_left := by decide +kernel

private def box27034_2_gram325_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram325_run0 0 0 4 6 (-181253358242384) true).map Grid.toRows)
private def box27034_2_gram325_right : Option (Grid 12) := box27034_2_gram325_rightRows.map Grid.ofRows
private theorem box27034_2_gram325_right_eq : splitChild? row27034Orientation.signs box27034_2_gram325_run0 0 0 4 6 (-181253358242384) true = box27034_2_gram325_right := by decide +kernel

private def box27034_2_gram326_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_2_gram325_left.bind (run row27034Orientation.signs 6 0x903193606340914063949064))).map Grid.toRows)
private def box27034_2_gram326_run0 : Option (Grid 12) := box27034_2_gram326_run0Rows.map Grid.ofRows
private theorem box27034_2_gram326_run0_eq : (box27034_2_gram325_left.bind (run row27034Orientation.signs 6 0x903193606340914063949064)) = box27034_2_gram326_run0 := by decide +kernel

private theorem box27034_2_gram326_run : box27034_2_gram325_left.bind (run row27034Orientation.signs 6 0x903193606340914063949064) = box27034_2_gram326_run0 :=
  box27034_2_gram326_run0_eq

def box27034_2_gram326 : Tree 12 := .close 6 0x903193606340914063949064
private theorem box27034_2_gram326_checked : box27034_2_gram326.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram325_left = true :=
  Tree.checkToFrom_close_eq box27034_2_gram326_run (by decide +kernel)

private def box27034_2_gram327_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_2_gram325_right.bind (run row27034Orientation.signs 3 0xb463b4606340))).map Grid.toRows)
private def box27034_2_gram327_run0 : Option (Grid 12) := box27034_2_gram327_run0Rows.map Grid.ofRows
private theorem box27034_2_gram327_run0_eq : (box27034_2_gram325_right.bind (run row27034Orientation.signs 3 0xb463b4606340)) = box27034_2_gram327_run0 := by decide +kernel

private theorem box27034_2_gram327_run : box27034_2_gram325_right.bind (run row27034Orientation.signs 3 0xb463b4606340) = box27034_2_gram327_run0 :=
  box27034_2_gram327_run0_eq

def box27034_2_gram327 : Tree 12 := .close 3 0xb463b4606340
private theorem box27034_2_gram327_checked : box27034_2_gram327.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram325_right = true :=
  Tree.checkToFrom_close_eq box27034_2_gram327_run (by decide +kernel)

def box27034_2_gram325 : Tree 12 := .split 6 0x9043906292b69364b2606340 4 6 (-181253358242384) box27034_2_gram326 box27034_2_gram327
private theorem box27034_2_gram325_checked : box27034_2_gram325.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram323_right = true :=
  Tree.checkToFrom_split_eq box27034_2_gram325_run box27034_2_gram325_left_eq box27034_2_gram325_right_eq box27034_2_gram326_checked box27034_2_gram327_checked

def box27034_2_gram323 : Tree 12 := .split 2 0x50b6b310 0 6 (39396362540814) box27034_2_gram324 box27034_2_gram325
private theorem box27034_2_gram323_checked : box27034_2_gram323.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram315_right = true :=
  Tree.checkToFrom_split_eq box27034_2_gram323_run box27034_2_gram323_left_eq box27034_2_gram323_right_eq box27034_2_gram324_checked box27034_2_gram325_checked

def box27034_2_gram315 : Tree 12 := .split 2 0xb4966394 0 11 (133355270444450) box27034_2_gram316 box27034_2_gram323
private theorem box27034_2_gram315_checked : box27034_2_gram315.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram314_left = true :=
  Tree.checkToFrom_split_eq box27034_2_gram315_run box27034_2_gram315_left_eq box27034_2_gram315_right_eq box27034_2_gram316_checked box27034_2_gram323_checked

private def box27034_2_gram328_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_2_gram314_right.bind (run row27034Orientation.signs 1 0x4260))).map Grid.toRows)
private def box27034_2_gram328_run0 : Option (Grid 12) := box27034_2_gram328_run0Rows.map Grid.ofRows
private theorem box27034_2_gram328_run0_eq : (box27034_2_gram314_right.bind (run row27034Orientation.signs 1 0x4260)) = box27034_2_gram328_run0 := by decide +kernel

private theorem box27034_2_gram328_run : box27034_2_gram314_right.bind (run row27034Orientation.signs 1 0x4260) = box27034_2_gram328_run0 :=
  box27034_2_gram328_run0_eq

private def box27034_2_gram328_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram328_run0 0 0 0 11 (133355270444450) false).map Grid.toRows)
private def box27034_2_gram328_left : Option (Grid 12) := box27034_2_gram328_leftRows.map Grid.ofRows
private theorem box27034_2_gram328_left_eq : splitChild? row27034Orientation.signs box27034_2_gram328_run0 0 0 0 11 (133355270444450) false = box27034_2_gram328_left := by decide +kernel

private def box27034_2_gram328_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram328_run0 0 0 0 11 (133355270444450) true).map Grid.toRows)
private def box27034_2_gram328_right : Option (Grid 12) := box27034_2_gram328_rightRows.map Grid.ofRows
private theorem box27034_2_gram328_right_eq : splitChild? row27034Orientation.signs box27034_2_gram328_run0 0 0 0 11 (133355270444450) true = box27034_2_gram328_right := by decide +kernel

private def box27034_2_gram329_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_2_gram328_left.bind (run row27034Orientation.signs 6 0x65b050b665b0b260b430b310))).map Grid.toRows)
private def box27034_2_gram329_run0 : Option (Grid 12) := box27034_2_gram329_run0Rows.map Grid.ofRows
private theorem box27034_2_gram329_run0_eq : (box27034_2_gram328_left.bind (run row27034Orientation.signs 6 0x65b050b665b0b260b430b310)) = box27034_2_gram329_run0 := by decide +kernel

private theorem box27034_2_gram329_run : box27034_2_gram328_left.bind (run row27034Orientation.signs 6 0x65b050b665b0b260b430b310) = box27034_2_gram329_run0 :=
  box27034_2_gram329_run0_eq

private def box27034_2_gram329_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram329_run0 0 0 4 6 (-133967693008528) false).map Grid.toRows)
private def box27034_2_gram329_left : Option (Grid 12) := box27034_2_gram329_leftRows.map Grid.ofRows
private theorem box27034_2_gram329_left_eq : splitChild? row27034Orientation.signs box27034_2_gram329_run0 0 0 4 6 (-133967693008528) false = box27034_2_gram329_left := by decide +kernel

private def box27034_2_gram329_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram329_run0 0 0 4 6 (-133967693008528) true).map Grid.toRows)
private def box27034_2_gram329_right : Option (Grid 12) := box27034_2_gram329_rightRows.map Grid.ofRows
private theorem box27034_2_gram329_right_eq : splitChild? row27034Orientation.signs box27034_2_gram329_run0 0 0 4 6 (-133967693008528) true = box27034_2_gram329_right := by decide +kernel

private def box27034_2_gram330_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_2_gram329_left.bind (run row27034Orientation.signs 12 0x631063b4b364614361b0b460b140b42042b6b49663946340))).map Grid.toRows)
private def box27034_2_gram330_run0 : Option (Grid 12) := box27034_2_gram330_run0Rows.map Grid.ofRows
private theorem box27034_2_gram330_run0_eq : (box27034_2_gram329_left.bind (run row27034Orientation.signs 12 0x631063b4b364614361b0b460b140b42042b6b49663946340)) = box27034_2_gram330_run0 := by decide +kernel

private theorem box27034_2_gram330_run : box27034_2_gram329_left.bind (run row27034Orientation.signs 12 0x631063b4b364614361b0b460b140b42042b6b49663946340) = box27034_2_gram330_run0 :=
  box27034_2_gram330_run0_eq

def box27034_2_gram330 : Tree 12 := .close 12 0x631063b4b364614361b0b460b140b42042b6b49663946340
private theorem box27034_2_gram330_checked : box27034_2_gram330.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram329_left = true :=
  Tree.checkToFrom_close_eq box27034_2_gram330_run (by decide +kernel)

private def box27034_2_gram331_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_2_gram329_right.bind (run row27034Orientation.signs 5 0x6054504154b0b4605460))).map Grid.toRows)
private def box27034_2_gram331_run0 : Option (Grid 12) := box27034_2_gram331_run0Rows.map Grid.ofRows
private theorem box27034_2_gram331_run0_eq : (box27034_2_gram329_right.bind (run row27034Orientation.signs 5 0x6054504154b0b4605460)) = box27034_2_gram331_run0 := by decide +kernel

private theorem box27034_2_gram331_run : box27034_2_gram329_right.bind (run row27034Orientation.signs 5 0x6054504154b0b4605460) = box27034_2_gram331_run0 :=
  box27034_2_gram331_run0_eq

def box27034_2_gram331 : Tree 12 := .close 5 0x6054504154b0b4605460
private theorem box27034_2_gram331_checked : box27034_2_gram331.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram329_right = true :=
  Tree.checkToFrom_close_eq box27034_2_gram331_run (by decide +kernel)

def box27034_2_gram329 : Tree 12 := .split 6 0x65b050b665b0b260b430b310 4 6 (-133967693008528) box27034_2_gram330 box27034_2_gram331
private theorem box27034_2_gram329_checked : box27034_2_gram329.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram328_left = true :=
  Tree.checkToFrom_split_eq box27034_2_gram329_run box27034_2_gram329_left_eq box27034_2_gram329_right_eq box27034_2_gram330_checked box27034_2_gram331_checked

private def box27034_2_gram332_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_2_gram328_right.bind (run row27034Orientation.signs 15 0x432132402140321042b64231b4602140b42042b6423121b0b260b430b130))).map Grid.toRows)
private def box27034_2_gram332_run0 : Option (Grid 12) := box27034_2_gram332_run0Rows.map Grid.ofRows
private theorem box27034_2_gram332_run0_eq : (box27034_2_gram328_right.bind (run row27034Orientation.signs 15 0x432132402140321042b64231b4602140b42042b6423121b0b260b430b130)) = box27034_2_gram332_run0 := by decide +kernel

private theorem box27034_2_gram332_run : box27034_2_gram328_right.bind (run row27034Orientation.signs 15 0x432132402140321042b64231b4602140b42042b6423121b0b260b430b130) = box27034_2_gram332_run0 :=
  box27034_2_gram332_run0_eq

def box27034_2_gram332 : Tree 12 := .close 15 0x432132402140321042b64231b4602140b42042b6423121b0b260b430b130
private theorem box27034_2_gram332_checked : box27034_2_gram332.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram328_right = true :=
  Tree.checkToFrom_close_eq box27034_2_gram332_run (by decide +kernel)

def box27034_2_gram328 : Tree 12 := .split 1 0x4260 0 11 (133355270444450) box27034_2_gram329 box27034_2_gram332
private theorem box27034_2_gram328_checked : box27034_2_gram328.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram314_right = true :=
  Tree.checkToFrom_split_eq box27034_2_gram328_run box27034_2_gram328_left_eq box27034_2_gram328_right_eq box27034_2_gram329_checked box27034_2_gram332_checked

def box27034_2_gram314 : Tree 12 := .split 0 0x0 4 6 (-157610525625456) box27034_2_gram315 box27034_2_gram328
private theorem box27034_2_gram314_checked : box27034_2_gram314.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram313_left = true :=
  Tree.checkToFrom_split_eq box27034_2_gram314_run box27034_2_gram314_left_eq box27034_2_gram314_right_eq box27034_2_gram315_checked box27034_2_gram328_checked

private def box27034_2_gram333_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_2_gram313_right.bind (run row27034Orientation.signs 1 0x6120))).map Grid.toRows)
private def box27034_2_gram333_run0 : Option (Grid 12) := box27034_2_gram333_run0Rows.map Grid.ofRows
private theorem box27034_2_gram333_run0_eq : (box27034_2_gram313_right.bind (run row27034Orientation.signs 1 0x6120)) = box27034_2_gram333_run0 := by decide +kernel

private theorem box27034_2_gram333_run : box27034_2_gram313_right.bind (run row27034Orientation.signs 1 0x6120) = box27034_2_gram333_run0 :=
  box27034_2_gram333_run0_eq

private def box27034_2_gram333_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram333_run0 0 0 4 6 (-157610525625456) false).map Grid.toRows)
private def box27034_2_gram333_left : Option (Grid 12) := box27034_2_gram333_leftRows.map Grid.ofRows
private theorem box27034_2_gram333_left_eq : splitChild? row27034Orientation.signs box27034_2_gram333_run0 0 0 4 6 (-157610525625456) false = box27034_2_gram333_left := by decide +kernel

private def box27034_2_gram333_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram333_run0 0 0 4 6 (-157610525625456) true).map Grid.toRows)
private def box27034_2_gram333_right : Option (Grid 12) := box27034_2_gram333_rightRows.map Grid.ofRows
private theorem box27034_2_gram333_right_eq : splitChild? row27034Orientation.signs box27034_2_gram333_run0 0 0 4 6 (-157610525625456) true = box27034_2_gram333_right := by decide +kernel

private def box27034_2_gram334_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_2_gram333_left.bind (run row27034Orientation.signs 3 0xb49642966394))).map Grid.toRows)
private def box27034_2_gram334_run0 : Option (Grid 12) := box27034_2_gram334_run0Rows.map Grid.ofRows
private theorem box27034_2_gram334_run0_eq : (box27034_2_gram333_left.bind (run row27034Orientation.signs 3 0xb49642966394)) = box27034_2_gram334_run0 := by decide +kernel

private theorem box27034_2_gram334_run : box27034_2_gram333_left.bind (run row27034Orientation.signs 3 0xb49642966394) = box27034_2_gram334_run0 :=
  box27034_2_gram334_run0_eq

private def box27034_2_gram334_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram334_run0 0 0 0 11 (133355270444450) false).map Grid.toRows)
private def box27034_2_gram334_left : Option (Grid 12) := box27034_2_gram334_leftRows.map Grid.ofRows
private theorem box27034_2_gram334_left_eq : splitChild? row27034Orientation.signs box27034_2_gram334_run0 0 0 0 11 (133355270444450) false = box27034_2_gram334_left := by decide +kernel

private def box27034_2_gram334_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram334_run0 0 0 0 11 (133355270444450) true).map Grid.toRows)
private def box27034_2_gram334_right : Option (Grid 12) := box27034_2_gram334_rightRows.map Grid.ofRows
private theorem box27034_2_gram334_right_eq : splitChild? row27034Orientation.signs box27034_2_gram334_run0 0 0 0 11 (133355270444450) true = box27034_2_gram334_right := by decide +kernel

private def box27034_2_gram335_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_2_gram334_left.bind (run row27034Orientation.signs 5 0x321021b0b260b140b310))).map Grid.toRows)
private def box27034_2_gram335_run0 : Option (Grid 12) := box27034_2_gram335_run0Rows.map Grid.ofRows
private theorem box27034_2_gram335_run0_eq : (box27034_2_gram334_left.bind (run row27034Orientation.signs 5 0x321021b0b260b140b310)) = box27034_2_gram335_run0 := by decide +kernel

private theorem box27034_2_gram335_run : box27034_2_gram334_left.bind (run row27034Orientation.signs 5 0x321021b0b260b140b310) = box27034_2_gram335_run0 :=
  box27034_2_gram335_run0_eq

private def box27034_2_gram335_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram335_run0 0 0 0 6 (86682027774670) false).map Grid.toRows)
private def box27034_2_gram335_left : Option (Grid 12) := box27034_2_gram335_leftRows.map Grid.ofRows
private theorem box27034_2_gram335_left_eq : splitChild? row27034Orientation.signs box27034_2_gram335_run0 0 0 0 6 (86682027774670) false = box27034_2_gram335_left := by decide +kernel

private def box27034_2_gram335_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram335_run0 0 0 0 6 (86682027774670) true).map Grid.toRows)
private def box27034_2_gram335_right : Option (Grid 12) := box27034_2_gram335_rightRows.map Grid.ofRows
private theorem box27034_2_gram335_right_eq : splitChild? row27034Orientation.signs box27034_2_gram335_run0 0 0 0 6 (86682027774670) true = box27034_2_gram335_right := by decide +kernel

private theorem box27034_2_gram336_run : box27034_2_gram335_left.bind (run row27034Orientation.signs 0 0x0) = box27034_2_gram335_left :=
  run_from_zero row27034Orientation.signs 0 box27034_2_gram335_left

private def box27034_2_gram336_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram335_left 0 0 4 6 (-181253358242384) false).map Grid.toRows)
private def box27034_2_gram336_left : Option (Grid 12) := box27034_2_gram336_leftRows.map Grid.ofRows
private theorem box27034_2_gram336_left_eq : splitChild? row27034Orientation.signs box27034_2_gram335_left 0 0 4 6 (-181253358242384) false = box27034_2_gram336_left := by decide +kernel

private def box27034_2_gram336_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram335_left 0 0 4 6 (-181253358242384) true).map Grid.toRows)
private def box27034_2_gram336_right : Option (Grid 12) := box27034_2_gram336_rightRows.map Grid.ofRows
private theorem box27034_2_gram336_right_eq : splitChild? row27034Orientation.signs box27034_2_gram335_left 0 0 4 6 (-181253358242384) true = box27034_2_gram336_right := by decide +kernel

private def box27034_2_gram337_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_2_gram336_left.bind (run row27034Orientation.signs 5 0xb463b4606340b4966394))).map Grid.toRows)
private def box27034_2_gram337_run0 : Option (Grid 12) := box27034_2_gram337_run0Rows.map Grid.ofRows
private theorem box27034_2_gram337_run0_eq : (box27034_2_gram336_left.bind (run row27034Orientation.signs 5 0xb463b4606340b4966394)) = box27034_2_gram337_run0 := by decide +kernel

private theorem box27034_2_gram337_run : box27034_2_gram336_left.bind (run row27034Orientation.signs 5 0xb463b4606340b4966394) = box27034_2_gram337_run0 :=
  box27034_2_gram337_run0_eq

def box27034_2_gram337 : Tree 12 := .close 5 0xb463b4606340b4966394
private theorem box27034_2_gram337_checked : box27034_2_gram337.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram336_left = true :=
  Tree.checkToFrom_close_eq box27034_2_gram337_run (by decide +kernel)

private def box27034_2_gram338_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_2_gram336_right.bind (run row27034Orientation.signs 3 0xb463b4606340))).map Grid.toRows)
private def box27034_2_gram338_run0 : Option (Grid 12) := box27034_2_gram338_run0Rows.map Grid.ofRows
private theorem box27034_2_gram338_run0_eq : (box27034_2_gram336_right.bind (run row27034Orientation.signs 3 0xb463b4606340)) = box27034_2_gram338_run0 := by decide +kernel

private theorem box27034_2_gram338_run : box27034_2_gram336_right.bind (run row27034Orientation.signs 3 0xb463b4606340) = box27034_2_gram338_run0 :=
  box27034_2_gram338_run0_eq

def box27034_2_gram338 : Tree 12 := .close 3 0xb463b4606340
private theorem box27034_2_gram338_checked : box27034_2_gram338.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram336_right = true :=
  Tree.checkToFrom_close_eq box27034_2_gram338_run (by decide +kernel)

def box27034_2_gram336 : Tree 12 := .split 0 0x0 4 6 (-181253358242384) box27034_2_gram337 box27034_2_gram338
private theorem box27034_2_gram336_checked : box27034_2_gram336.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram335_left = true :=
  Tree.checkToFrom_split_eq box27034_2_gram336_run box27034_2_gram336_left_eq box27034_2_gram336_right_eq box27034_2_gram337_checked box27034_2_gram338_checked

private def box27034_2_gram339_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_2_gram335_right.bind (run row27034Orientation.signs 6 0xb310b1203210423121b0b260))).map Grid.toRows)
private def box27034_2_gram339_run0 : Option (Grid 12) := box27034_2_gram339_run0Rows.map Grid.ofRows
private theorem box27034_2_gram339_run0_eq : (box27034_2_gram335_right.bind (run row27034Orientation.signs 6 0xb310b1203210423121b0b260)) = box27034_2_gram339_run0 := by decide +kernel

private theorem box27034_2_gram339_run : box27034_2_gram335_right.bind (run row27034Orientation.signs 6 0xb310b1203210423121b0b260) = box27034_2_gram339_run0 :=
  box27034_2_gram339_run0_eq

private def box27034_2_gram339_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram339_run0 0 0 4 6 (-181253358242384) false).map Grid.toRows)
private def box27034_2_gram339_left : Option (Grid 12) := box27034_2_gram339_leftRows.map Grid.ofRows
private theorem box27034_2_gram339_left_eq : splitChild? row27034Orientation.signs box27034_2_gram339_run0 0 0 4 6 (-181253358242384) false = box27034_2_gram339_left := by decide +kernel

private def box27034_2_gram339_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram339_run0 0 0 4 6 (-181253358242384) true).map Grid.toRows)
private def box27034_2_gram339_right : Option (Grid 12) := box27034_2_gram339_rightRows.map Grid.ofRows
private theorem box27034_2_gram339_right_eq : splitChild? row27034Orientation.signs box27034_2_gram339_run0 0 0 4 6 (-181253358242384) true = box27034_2_gram339_right := by decide +kernel

private def box27034_2_gram340_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_2_gram339_left.bind (run row27034Orientation.signs 8 0x6240429692b3b9636394936442606340))).map Grid.toRows)
private def box27034_2_gram340_run0 : Option (Grid 12) := box27034_2_gram340_run0Rows.map Grid.ofRows
private theorem box27034_2_gram340_run0_eq : (box27034_2_gram339_left.bind (run row27034Orientation.signs 8 0x6240429692b3b9636394936442606340)) = box27034_2_gram340_run0 := by decide +kernel

private theorem box27034_2_gram340_run : box27034_2_gram339_left.bind (run row27034Orientation.signs 8 0x6240429692b3b9636394936442606340) = box27034_2_gram340_run0 :=
  box27034_2_gram340_run0_eq

def box27034_2_gram340 : Tree 12 := .close 8 0x6240429692b3b9636394936442606340
private theorem box27034_2_gram340_checked : box27034_2_gram340.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram339_left = true :=
  Tree.checkToFrom_close_eq box27034_2_gram340_run (by decide +kernel)

private def box27034_2_gram341_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_2_gram339_right.bind (run row27034Orientation.signs 10 0xb1606140b130b396b9649364b064b46361436340))).map Grid.toRows)
private def box27034_2_gram341_run0 : Option (Grid 12) := box27034_2_gram341_run0Rows.map Grid.ofRows
private theorem box27034_2_gram341_run0_eq : (box27034_2_gram339_right.bind (run row27034Orientation.signs 10 0xb1606140b130b396b9649364b064b46361436340)) = box27034_2_gram341_run0 := by decide +kernel

private theorem box27034_2_gram341_run : box27034_2_gram339_right.bind (run row27034Orientation.signs 10 0xb1606140b130b396b9649364b064b46361436340) = box27034_2_gram341_run0 :=
  box27034_2_gram341_run0_eq

def box27034_2_gram341 : Tree 12 := .close 10 0xb1606140b130b396b9649364b064b46361436340
private theorem box27034_2_gram341_checked : box27034_2_gram341.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram339_right = true :=
  Tree.checkToFrom_close_eq box27034_2_gram341_run (by decide +kernel)

def box27034_2_gram339 : Tree 12 := .split 6 0xb310b1203210423121b0b260 4 6 (-181253358242384) box27034_2_gram340 box27034_2_gram341
private theorem box27034_2_gram339_checked : box27034_2_gram339.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram335_right = true :=
  Tree.checkToFrom_split_eq box27034_2_gram339_run box27034_2_gram339_left_eq box27034_2_gram339_right_eq box27034_2_gram340_checked box27034_2_gram341_checked

def box27034_2_gram335 : Tree 12 := .split 5 0x321021b0b260b140b310 0 6 (86682027774670) box27034_2_gram336 box27034_2_gram339
private theorem box27034_2_gram335_checked : box27034_2_gram335.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram334_left = true :=
  Tree.checkToFrom_split_eq box27034_2_gram335_run box27034_2_gram335_left_eq box27034_2_gram335_right_eq box27034_2_gram336_checked box27034_2_gram339_checked

private theorem box27034_2_gram342_run : box27034_2_gram334_right.bind (run row27034Orientation.signs 0 0x0) = box27034_2_gram334_right :=
  run_from_zero row27034Orientation.signs 0 box27034_2_gram334_right

private def box27034_2_gram342_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram334_right 0 0 0 6 (86682027774670) false).map Grid.toRows)
private def box27034_2_gram342_left : Option (Grid 12) := box27034_2_gram342_leftRows.map Grid.ofRows
private theorem box27034_2_gram342_left_eq : splitChild? row27034Orientation.signs box27034_2_gram334_right 0 0 0 6 (86682027774670) false = box27034_2_gram342_left := by decide +kernel

private def box27034_2_gram342_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram334_right 0 0 0 6 (86682027774670) true).map Grid.toRows)
private def box27034_2_gram342_right : Option (Grid 12) := box27034_2_gram342_rightRows.map Grid.ofRows
private theorem box27034_2_gram342_right_eq : splitChild? row27034Orientation.signs box27034_2_gram334_right 0 0 0 6 (86682027774670) true = box27034_2_gram342_right := by decide +kernel

private def box27034_2_gram343_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_2_gram342_left.bind (run row27034Orientation.signs 9 0x21b0b310b16565b0b12050b665b0b2606140))).map Grid.toRows)
private def box27034_2_gram343_run0 : Option (Grid 12) := box27034_2_gram343_run0Rows.map Grid.ofRows
private theorem box27034_2_gram343_run0_eq : (box27034_2_gram342_left.bind (run row27034Orientation.signs 9 0x21b0b310b16565b0b12050b665b0b2606140)) = box27034_2_gram343_run0 := by decide +kernel

private theorem box27034_2_gram343_run : box27034_2_gram342_left.bind (run row27034Orientation.signs 9 0x21b0b310b16565b0b12050b665b0b2606140) = box27034_2_gram343_run0 :=
  box27034_2_gram343_run0_eq

private def box27034_2_gram343_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram343_run0 0 0 4 6 (-181253358242384) false).map Grid.toRows)
private def box27034_2_gram343_left : Option (Grid 12) := box27034_2_gram343_leftRows.map Grid.ofRows
private theorem box27034_2_gram343_left_eq : splitChild? row27034Orientation.signs box27034_2_gram343_run0 0 0 4 6 (-181253358242384) false = box27034_2_gram343_left := by decide +kernel

private def box27034_2_gram343_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram343_run0 0 0 4 6 (-181253358242384) true).map Grid.toRows)
private def box27034_2_gram343_right : Option (Grid 12) := box27034_2_gram343_rightRows.map Grid.ofRows
private theorem box27034_2_gram343_right_eq : splitChild? row27034Orientation.signs box27034_2_gram343_run0 0 0 4 6 (-181253358242384) true = box27034_2_gram343_right := by decide +kernel

private def box27034_2_gram344_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_2_gram343_left.bind (run row27034Orientation.signs 7 0x42314260214042b6b49642313210))).map Grid.toRows)
private def box27034_2_gram344_run0 : Option (Grid 12) := box27034_2_gram344_run0Rows.map Grid.ofRows
private theorem box27034_2_gram344_run0_eq : (box27034_2_gram343_left.bind (run row27034Orientation.signs 7 0x42314260214042b6b49642313210)) = box27034_2_gram344_run0 := by decide +kernel

private theorem box27034_2_gram344_run : box27034_2_gram343_left.bind (run row27034Orientation.signs 7 0x42314260214042b6b49642313210) = box27034_2_gram344_run0 :=
  box27034_2_gram344_run0_eq

def box27034_2_gram344 : Tree 12 := .close 7 0x42314260214042b6b49642313210
private theorem box27034_2_gram344_checked : box27034_2_gram344.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram343_left = true :=
  Tree.checkToFrom_close_eq box27034_2_gram344_run (by decide +kernel)

private def box27034_2_gram345_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_2_gram343_right.bind (run row27034Orientation.signs 3 0xb463b4606340))).map Grid.toRows)
private def box27034_2_gram345_run0 : Option (Grid 12) := box27034_2_gram345_run0Rows.map Grid.ofRows
private theorem box27034_2_gram345_run0_eq : (box27034_2_gram343_right.bind (run row27034Orientation.signs 3 0xb463b4606340)) = box27034_2_gram345_run0 := by decide +kernel

private theorem box27034_2_gram345_run : box27034_2_gram343_right.bind (run row27034Orientation.signs 3 0xb463b4606340) = box27034_2_gram345_run0 :=
  box27034_2_gram345_run0_eq

def box27034_2_gram345 : Tree 12 := .close 3 0xb463b4606340
private theorem box27034_2_gram345_checked : box27034_2_gram345.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram343_right = true :=
  Tree.checkToFrom_close_eq box27034_2_gram345_run (by decide +kernel)

def box27034_2_gram343 : Tree 12 := .split 9 0x21b0b310b16565b0b12050b665b0b2606140 4 6 (-181253358242384) box27034_2_gram344 box27034_2_gram345
private theorem box27034_2_gram343_checked : box27034_2_gram343.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram342_left = true :=
  Tree.checkToFrom_split_eq box27034_2_gram343_run box27034_2_gram343_left_eq box27034_2_gram343_right_eq box27034_2_gram344_checked box27034_2_gram345_checked

private def box27034_2_gram346_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_2_gram342_right.bind (run row27034Orientation.signs 13 0x423121b0b4103210b16565b021b0b12050b6b16565b0b2606140))).map Grid.toRows)
private def box27034_2_gram346_run0 : Option (Grid 12) := box27034_2_gram346_run0Rows.map Grid.ofRows
private theorem box27034_2_gram346_run0_eq : (box27034_2_gram342_right.bind (run row27034Orientation.signs 13 0x423121b0b4103210b16565b021b0b12050b6b16565b0b2606140)) = box27034_2_gram346_run0 := by decide +kernel

private theorem box27034_2_gram346_run : box27034_2_gram342_right.bind (run row27034Orientation.signs 13 0x423121b0b4103210b16565b021b0b12050b6b16565b0b2606140) = box27034_2_gram346_run0 :=
  box27034_2_gram346_run0_eq

private def box27034_2_gram346_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram346_run0 0 0 4 6 (-181253358242384) false).map Grid.toRows)
private def box27034_2_gram346_left : Option (Grid 12) := box27034_2_gram346_leftRows.map Grid.ofRows
private theorem box27034_2_gram346_left_eq : splitChild? row27034Orientation.signs box27034_2_gram346_run0 0 0 4 6 (-181253358242384) false = box27034_2_gram346_left := by decide +kernel

private def box27034_2_gram346_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram346_run0 0 0 4 6 (-181253358242384) true).map Grid.toRows)
private def box27034_2_gram346_right : Option (Grid 12) := box27034_2_gram346_rightRows.map Grid.ofRows
private theorem box27034_2_gram346_right_eq : splitChild? row27034Orientation.signs box27034_2_gram346_run0 0 0 4 6 (-181253358242384) true = box27034_2_gram346_right := by decide +kernel

private def box27034_2_gram347_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_2_gram346_left.bind (run row27034Orientation.signs 7 0x429692b4b964b46242b6b4964260))).map Grid.toRows)
private def box27034_2_gram347_run0 : Option (Grid 12) := box27034_2_gram347_run0Rows.map Grid.ofRows
private theorem box27034_2_gram347_run0_eq : (box27034_2_gram346_left.bind (run row27034Orientation.signs 7 0x429692b4b964b46242b6b4964260)) = box27034_2_gram347_run0 := by decide +kernel

private theorem box27034_2_gram347_run : box27034_2_gram346_left.bind (run row27034Orientation.signs 7 0x429692b4b964b46242b6b4964260) = box27034_2_gram347_run0 :=
  box27034_2_gram347_run0_eq

def box27034_2_gram347 : Tree 12 := .close 7 0x429692b4b964b46242b6b4964260
private theorem box27034_2_gram347_checked : box27034_2_gram347.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram346_left = true :=
  Tree.checkToFrom_close_eq box27034_2_gram347_run (by decide +kernel)

private def box27034_2_gram348_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_2_gram346_right.bind (run row27034Orientation.signs 5 0xb462b24142b0b4604260))).map Grid.toRows)
private def box27034_2_gram348_run0 : Option (Grid 12) := box27034_2_gram348_run0Rows.map Grid.ofRows
private theorem box27034_2_gram348_run0_eq : (box27034_2_gram346_right.bind (run row27034Orientation.signs 5 0xb462b24142b0b4604260)) = box27034_2_gram348_run0 := by decide +kernel

private theorem box27034_2_gram348_run : box27034_2_gram346_right.bind (run row27034Orientation.signs 5 0xb462b24142b0b4604260) = box27034_2_gram348_run0 :=
  box27034_2_gram348_run0_eq

def box27034_2_gram348 : Tree 12 := .close 5 0xb462b24142b0b4604260
private theorem box27034_2_gram348_checked : box27034_2_gram348.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram346_right = true :=
  Tree.checkToFrom_close_eq box27034_2_gram348_run (by decide +kernel)

def box27034_2_gram346 : Tree 12 := .split 13 0x423121b0b4103210b16565b021b0b12050b6b16565b0b2606140 4 6 (-181253358242384) box27034_2_gram347 box27034_2_gram348
private theorem box27034_2_gram346_checked : box27034_2_gram346.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram342_right = true :=
  Tree.checkToFrom_split_eq box27034_2_gram346_run box27034_2_gram346_left_eq box27034_2_gram346_right_eq box27034_2_gram347_checked box27034_2_gram348_checked

def box27034_2_gram342 : Tree 12 := .split 0 0x0 0 6 (86682027774670) box27034_2_gram343 box27034_2_gram346
private theorem box27034_2_gram342_checked : box27034_2_gram342.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram334_right = true :=
  Tree.checkToFrom_split_eq box27034_2_gram342_run box27034_2_gram342_left_eq box27034_2_gram342_right_eq box27034_2_gram343_checked box27034_2_gram346_checked

def box27034_2_gram334 : Tree 12 := .split 3 0xb49642966394 0 11 (133355270444450) box27034_2_gram335 box27034_2_gram342
private theorem box27034_2_gram334_checked : box27034_2_gram334.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram333_left = true :=
  Tree.checkToFrom_split_eq box27034_2_gram334_run box27034_2_gram334_left_eq box27034_2_gram334_right_eq box27034_2_gram335_checked box27034_2_gram342_checked

private theorem box27034_2_gram349_run : box27034_2_gram333_right.bind (run row27034Orientation.signs 0 0x0) = box27034_2_gram333_right :=
  run_from_zero row27034Orientation.signs 0 box27034_2_gram333_right

private def box27034_2_gram349_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram333_right 0 0 0 11 (133355270444450) false).map Grid.toRows)
private def box27034_2_gram349_left : Option (Grid 12) := box27034_2_gram349_leftRows.map Grid.ofRows
private theorem box27034_2_gram349_left_eq : splitChild? row27034Orientation.signs box27034_2_gram333_right 0 0 0 11 (133355270444450) false = box27034_2_gram349_left := by decide +kernel

private def box27034_2_gram349_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram333_right 0 0 0 11 (133355270444450) true).map Grid.toRows)
private def box27034_2_gram349_right : Option (Grid 12) := box27034_2_gram349_rightRows.map Grid.ofRows
private theorem box27034_2_gram349_right_eq : splitChild? row27034Orientation.signs box27034_2_gram333_right 0 0 0 11 (133355270444450) true = box27034_2_gram349_right := by decide +kernel

private def box27034_2_gram350_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_2_gram349_left.bind (run row27034Orientation.signs 5 0x321021b0b260b430b130))).map Grid.toRows)
private def box27034_2_gram350_run0 : Option (Grid 12) := box27034_2_gram350_run0Rows.map Grid.ofRows
private theorem box27034_2_gram350_run0_eq : (box27034_2_gram349_left.bind (run row27034Orientation.signs 5 0x321021b0b260b430b130)) = box27034_2_gram350_run0 := by decide +kernel

private theorem box27034_2_gram350_run : box27034_2_gram349_left.bind (run row27034Orientation.signs 5 0x321021b0b260b430b130) = box27034_2_gram350_run0 :=
  box27034_2_gram350_run0_eq

private def box27034_2_gram350_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram350_run0 0 0 0 6 (86682027774670) false).map Grid.toRows)
private def box27034_2_gram350_left : Option (Grid 12) := box27034_2_gram350_leftRows.map Grid.ofRows
private theorem box27034_2_gram350_left_eq : splitChild? row27034Orientation.signs box27034_2_gram350_run0 0 0 0 6 (86682027774670) false = box27034_2_gram350_left := by decide +kernel

private def box27034_2_gram350_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram350_run0 0 0 0 6 (86682027774670) true).map Grid.toRows)
private def box27034_2_gram350_right : Option (Grid 12) := box27034_2_gram350_rightRows.map Grid.ofRows
private theorem box27034_2_gram350_right_eq : splitChild? row27034Orientation.signs box27034_2_gram350_run0 0 0 0 6 (86682027774670) true = box27034_2_gram350_right := by decide +kernel

private def box27034_2_gram351_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_2_gram350_left.bind (run row27034Orientation.signs 7 0x42b6423165b061b021b0b2604260))).map Grid.toRows)
private def box27034_2_gram351_run0 : Option (Grid 12) := box27034_2_gram351_run0Rows.map Grid.ofRows
private theorem box27034_2_gram351_run0_eq : (box27034_2_gram350_left.bind (run row27034Orientation.signs 7 0x42b6423165b061b021b0b2604260)) = box27034_2_gram351_run0 := by decide +kernel

private theorem box27034_2_gram351_run : box27034_2_gram350_left.bind (run row27034Orientation.signs 7 0x42b6423165b061b021b0b2604260) = box27034_2_gram351_run0 :=
  box27034_2_gram351_run0_eq

private def box27034_2_gram351_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram351_run0 0 0 4 6 (-133967693008528) false).map Grid.toRows)
private def box27034_2_gram351_left : Option (Grid 12) := box27034_2_gram351_leftRows.map Grid.ofRows
private theorem box27034_2_gram351_left_eq : splitChild? row27034Orientation.signs box27034_2_gram351_run0 0 0 4 6 (-133967693008528) false = box27034_2_gram351_left := by decide +kernel

private def box27034_2_gram351_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram351_run0 0 0 4 6 (-133967693008528) true).map Grid.toRows)
private def box27034_2_gram351_right : Option (Grid 12) := box27034_2_gram351_rightRows.map Grid.ofRows
private theorem box27034_2_gram351_right_eq : splitChild? row27034Orientation.signs box27034_2_gram351_run0 0 0 4 6 (-133967693008528) true = box27034_2_gram351_right := by decide +kernel

private def box27034_2_gram352_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_2_gram351_left.bind (run row27034Orientation.signs 3 0x429692644260))).map Grid.toRows)
private def box27034_2_gram352_run0 : Option (Grid 12) := box27034_2_gram352_run0Rows.map Grid.ofRows
private theorem box27034_2_gram352_run0_eq : (box27034_2_gram351_left.bind (run row27034Orientation.signs 3 0x429692644260)) = box27034_2_gram352_run0 := by decide +kernel

private theorem box27034_2_gram352_run : box27034_2_gram351_left.bind (run row27034Orientation.signs 3 0x429692644260) = box27034_2_gram352_run0 :=
  box27034_2_gram352_run0_eq

def box27034_2_gram352 : Tree 12 := .close 3 0x429692644260
private theorem box27034_2_gram352_checked : box27034_2_gram352.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram351_left = true :=
  Tree.checkToFrom_close_eq box27034_2_gram352_run (by decide +kernel)

private def box27034_2_gram353_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_2_gram351_right.bind (run row27034Orientation.signs 5 0x654354b0b46063406310))).map Grid.toRows)
private def box27034_2_gram353_run0 : Option (Grid 12) := box27034_2_gram353_run0Rows.map Grid.ofRows
private theorem box27034_2_gram353_run0_eq : (box27034_2_gram351_right.bind (run row27034Orientation.signs 5 0x654354b0b46063406310)) = box27034_2_gram353_run0 := by decide +kernel

private theorem box27034_2_gram353_run : box27034_2_gram351_right.bind (run row27034Orientation.signs 5 0x654354b0b46063406310) = box27034_2_gram353_run0 :=
  box27034_2_gram353_run0_eq

def box27034_2_gram353 : Tree 12 := .close 5 0x654354b0b46063406310
private theorem box27034_2_gram353_checked : box27034_2_gram353.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram351_right = true :=
  Tree.checkToFrom_close_eq box27034_2_gram353_run (by decide +kernel)

def box27034_2_gram351 : Tree 12 := .split 7 0x42b6423165b061b021b0b2604260 4 6 (-133967693008528) box27034_2_gram352 box27034_2_gram353
private theorem box27034_2_gram351_checked : box27034_2_gram351.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram350_left = true :=
  Tree.checkToFrom_split_eq box27034_2_gram351_run box27034_2_gram351_left_eq box27034_2_gram351_right_eq box27034_2_gram352_checked box27034_2_gram353_checked

private def box27034_2_gram354_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_2_gram350_right.bind (run row27034Orientation.signs 13 0x30949364906464b0b46090b6b964b4636340b310631061b06120))).map Grid.toRows)
private def box27034_2_gram354_run0 : Option (Grid 12) := box27034_2_gram354_run0Rows.map Grid.ofRows
private theorem box27034_2_gram354_run0_eq : (box27034_2_gram350_right.bind (run row27034Orientation.signs 13 0x30949364906464b0b46090b6b964b4636340b310631061b06120)) = box27034_2_gram354_run0 := by decide +kernel

private theorem box27034_2_gram354_run : box27034_2_gram350_right.bind (run row27034Orientation.signs 13 0x30949364906464b0b46090b6b964b4636340b310631061b06120) = box27034_2_gram354_run0 :=
  box27034_2_gram354_run0_eq

def box27034_2_gram354 : Tree 12 := .close 13 0x30949364906464b0b46090b6b964b4636340b310631061b06120
private theorem box27034_2_gram354_checked : box27034_2_gram354.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram350_right = true :=
  Tree.checkToFrom_close_eq box27034_2_gram354_run (by decide +kernel)

def box27034_2_gram350 : Tree 12 := .split 5 0x321021b0b260b430b130 0 6 (86682027774670) box27034_2_gram351 box27034_2_gram354
private theorem box27034_2_gram350_checked : box27034_2_gram350.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram349_left = true :=
  Tree.checkToFrom_split_eq box27034_2_gram350_run box27034_2_gram350_left_eq box27034_2_gram350_right_eq box27034_2_gram351_checked box27034_2_gram354_checked

private def box27034_2_gram355_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_2_gram349_right.bind (run row27034Orientation.signs 14 0x43213240214042b64231b460b4204210321042b621b0b260b430b130))).map Grid.toRows)
private def box27034_2_gram355_run0 : Option (Grid 12) := box27034_2_gram355_run0Rows.map Grid.ofRows
private theorem box27034_2_gram355_run0_eq : (box27034_2_gram349_right.bind (run row27034Orientation.signs 14 0x43213240214042b64231b460b4204210321042b621b0b260b430b130)) = box27034_2_gram355_run0 := by decide +kernel

private theorem box27034_2_gram355_run : box27034_2_gram349_right.bind (run row27034Orientation.signs 14 0x43213240214042b64231b460b4204210321042b621b0b260b430b130) = box27034_2_gram355_run0 :=
  box27034_2_gram355_run0_eq

def box27034_2_gram355 : Tree 12 := .close 14 0x43213240214042b64231b460b4204210321042b621b0b260b430b130
private theorem box27034_2_gram355_checked : box27034_2_gram355.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram349_right = true :=
  Tree.checkToFrom_close_eq box27034_2_gram355_run (by decide +kernel)

def box27034_2_gram349 : Tree 12 := .split 0 0x0 0 11 (133355270444450) box27034_2_gram350 box27034_2_gram355
private theorem box27034_2_gram349_checked : box27034_2_gram349.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram333_right = true :=
  Tree.checkToFrom_split_eq box27034_2_gram349_run box27034_2_gram349_left_eq box27034_2_gram349_right_eq box27034_2_gram350_checked box27034_2_gram355_checked

def box27034_2_gram333 : Tree 12 := .split 1 0x6120 4 6 (-157610525625456) box27034_2_gram334 box27034_2_gram349
private theorem box27034_2_gram333_checked : box27034_2_gram333.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram313_right = true :=
  Tree.checkToFrom_split_eq box27034_2_gram333_run box27034_2_gram333_left_eq box27034_2_gram333_right_eq box27034_2_gram334_checked box27034_2_gram349_checked

def box27034_2_gram313 : Tree 12 := .split 0 0x0 0 6 (63039195157742) box27034_2_gram314 box27034_2_gram333
private theorem box27034_2_gram313_checked : box27034_2_gram313.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram312_left = true :=
  Tree.checkToFrom_split_eq box27034_2_gram313_run box27034_2_gram313_left_eq box27034_2_gram313_right_eq box27034_2_gram314_checked box27034_2_gram333_checked

private def box27034_2_gram356_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_2_gram312_right.bind (run row27034Orientation.signs 5 0x80b350b3b430b120b310))).map Grid.toRows)
private def box27034_2_gram356_run0 : Option (Grid 12) := box27034_2_gram356_run0Rows.map Grid.ofRows
private theorem box27034_2_gram356_run0_eq : (box27034_2_gram312_right.bind (run row27034Orientation.signs 5 0x80b350b3b430b120b310)) = box27034_2_gram356_run0 := by decide +kernel

private theorem box27034_2_gram356_run : box27034_2_gram312_right.bind (run row27034Orientation.signs 5 0x80b350b3b430b120b310) = box27034_2_gram356_run0 :=
  box27034_2_gram356_run0_eq

private def box27034_2_gram356_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram356_run0 0 0 0 6 (63039195157742) false).map Grid.toRows)
private def box27034_2_gram356_left : Option (Grid 12) := box27034_2_gram356_leftRows.map Grid.ofRows
private theorem box27034_2_gram356_left_eq : splitChild? row27034Orientation.signs box27034_2_gram356_run0 0 0 0 6 (63039195157742) false = box27034_2_gram356_left := by decide +kernel

private def box27034_2_gram356_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram356_run0 0 0 0 6 (63039195157742) true).map Grid.toRows)
private def box27034_2_gram356_right : Option (Grid 12) := box27034_2_gram356_rightRows.map Grid.ofRows
private theorem box27034_2_gram356_right_eq : splitChild? row27034Orientation.signs box27034_2_gram356_run0 0 0 0 6 (63039195157742) true = box27034_2_gram356_right := by decide +kernel

private def box27034_2_gram357_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_2_gram356_left.bind (run row27034Orientation.signs 3 0x86b063b06140))).map Grid.toRows)
private def box27034_2_gram357_run0 : Option (Grid 12) := box27034_2_gram357_run0Rows.map Grid.ofRows
private theorem box27034_2_gram357_run0_eq : (box27034_2_gram356_left.bind (run row27034Orientation.signs 3 0x86b063b06140)) = box27034_2_gram357_run0 := by decide +kernel

private theorem box27034_2_gram357_run : box27034_2_gram356_left.bind (run row27034Orientation.signs 3 0x86b063b06140) = box27034_2_gram357_run0 :=
  box27034_2_gram357_run0_eq

private def box27034_2_gram357_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram357_run0 0 0 4 6 (-157610525625456) false).map Grid.toRows)
private def box27034_2_gram357_left : Option (Grid 12) := box27034_2_gram357_leftRows.map Grid.ofRows
private theorem box27034_2_gram357_left_eq : splitChild? row27034Orientation.signs box27034_2_gram357_run0 0 0 4 6 (-157610525625456) false = box27034_2_gram357_left := by decide +kernel

private def box27034_2_gram357_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram357_run0 0 0 4 6 (-157610525625456) true).map Grid.toRows)
private def box27034_2_gram357_right : Option (Grid 12) := box27034_2_gram357_rightRows.map Grid.ofRows
private theorem box27034_2_gram357_right_eq : splitChild? row27034Orientation.signs box27034_2_gram357_run0 0 0 4 6 (-157610525625456) true = box27034_2_gram357_right := by decide +kernel

private def box27034_2_gram358_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_2_gram357_left.bind (run row27034Orientation.signs 5 0xb165618080b663946140))).map Grid.toRows)
private def box27034_2_gram358_run0 : Option (Grid 12) := box27034_2_gram358_run0Rows.map Grid.ofRows
private theorem box27034_2_gram358_run0_eq : (box27034_2_gram357_left.bind (run row27034Orientation.signs 5 0xb165618080b663946140)) = box27034_2_gram358_run0 := by decide +kernel

private theorem box27034_2_gram358_run : box27034_2_gram357_left.bind (run row27034Orientation.signs 5 0xb165618080b663946140) = box27034_2_gram358_run0 :=
  box27034_2_gram358_run0_eq

private def box27034_2_gram358_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram358_run0 0 0 0 11 (181049217387691) false).map Grid.toRows)
private def box27034_2_gram358_left : Option (Grid 12) := box27034_2_gram358_leftRows.map Grid.ofRows
private theorem box27034_2_gram358_left_eq : splitChild? row27034Orientation.signs box27034_2_gram358_run0 0 0 0 11 (181049217387691) false = box27034_2_gram358_left := by decide +kernel

private def box27034_2_gram358_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram358_run0 0 0 0 11 (181049217387691) true).map Grid.toRows)
private def box27034_2_gram358_right : Option (Grid 12) := box27034_2_gram358_rightRows.map Grid.ofRows
private theorem box27034_2_gram358_right_eq : splitChild? row27034Orientation.signs box27034_2_gram358_run0 0 0 0 11 (181049217387691) true = box27034_2_gram358_right := by decide +kernel

private def box27034_2_gram359_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_2_gram358_left.bind (run row27034Orientation.signs 23 0x936463b4b42042b6b42042b6b42042b6b42042b6b42042b6b420423121b0321042b6b16565b021b0b260b430b310))).map Grid.toRows)
private def box27034_2_gram359_run0 : Option (Grid 12) := box27034_2_gram359_run0Rows.map Grid.ofRows
private theorem box27034_2_gram359_run0_eq : (box27034_2_gram358_left.bind (run row27034Orientation.signs 23 0x936463b4b42042b6b42042b6b42042b6b42042b6b42042b6b420423121b0321042b6b16565b021b0b260b430b310)) = box27034_2_gram359_run0 := by decide +kernel

private theorem box27034_2_gram359_run : box27034_2_gram358_left.bind (run row27034Orientation.signs 23 0x936463b4b42042b6b42042b6b42042b6b42042b6b42042b6b420423121b0321042b6b16565b021b0b260b430b310) = box27034_2_gram359_run0 :=
  box27034_2_gram359_run0_eq

private def box27034_2_gram359_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram359_run0 0 0 0 6 (39396362540814) false).map Grid.toRows)
private def box27034_2_gram359_left : Option (Grid 12) := box27034_2_gram359_leftRows.map Grid.ofRows
private theorem box27034_2_gram359_left_eq : splitChild? row27034Orientation.signs box27034_2_gram359_run0 0 0 0 6 (39396362540814) false = box27034_2_gram359_left := by decide +kernel

private def box27034_2_gram359_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram359_run0 0 0 0 6 (39396362540814) true).map Grid.toRows)
private def box27034_2_gram359_right : Option (Grid 12) := box27034_2_gram359_rightRows.map Grid.ofRows
private theorem box27034_2_gram359_right_eq : splitChild? row27034Orientation.signs box27034_2_gram359_run0 0 0 0 6 (39396362540814) true = box27034_2_gram359_right := by decide +kernel

private def box27034_2_gram360_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_2_gram359_left.bind (run row27034Orientation.signs 8 0x806480438460864084b680b6b4608640))).map Grid.toRows)
private def box27034_2_gram360_run0 : Option (Grid 12) := box27034_2_gram360_run0Rows.map Grid.ofRows
private theorem box27034_2_gram360_run0_eq : (box27034_2_gram359_left.bind (run row27034Orientation.signs 8 0x806480438460864084b680b6b4608640)) = box27034_2_gram360_run0 := by decide +kernel

private theorem box27034_2_gram360_run : box27034_2_gram359_left.bind (run row27034Orientation.signs 8 0x806480438460864084b680b6b4608640) = box27034_2_gram360_run0 :=
  box27034_2_gram360_run0_eq

def box27034_2_gram360 : Tree 12 := .close 8 0x806480438460864084b680b6b4608640
private theorem box27034_2_gram360_checked : box27034_2_gram360.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram359_left = true :=
  Tree.checkToFrom_close_eq box27034_2_gram360_run (by decide +kernel)

private def box27034_2_gram361_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_2_gram359_right.bind (run row27034Orientation.signs 12 0x3194918221b0b14098b693b692b682b663b4b964b943b460))).map Grid.toRows)
private def box27034_2_gram361_run0 : Option (Grid 12) := box27034_2_gram361_run0Rows.map Grid.ofRows
private theorem box27034_2_gram361_run0_eq : (box27034_2_gram359_right.bind (run row27034Orientation.signs 12 0x3194918221b0b14098b693b692b682b663b4b964b943b460)) = box27034_2_gram361_run0 := by decide +kernel

private theorem box27034_2_gram361_run : box27034_2_gram359_right.bind (run row27034Orientation.signs 12 0x3194918221b0b14098b693b692b682b663b4b964b943b460) = box27034_2_gram361_run0 :=
  box27034_2_gram361_run0_eq

def box27034_2_gram361 : Tree 12 := .close 12 0x3194918221b0b14098b693b692b682b663b4b964b943b460
private theorem box27034_2_gram361_checked : box27034_2_gram361.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram359_right = true :=
  Tree.checkToFrom_close_eq box27034_2_gram361_run (by decide +kernel)

def box27034_2_gram359 : Tree 12 := .split 23 0x936463b4b42042b6b42042b6b42042b6b42042b6b42042b6b420423121b0321042b6b16565b021b0b260b430b310 0 6 (39396362540814) box27034_2_gram360 box27034_2_gram361
private theorem box27034_2_gram359_checked : box27034_2_gram359.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram358_left = true :=
  Tree.checkToFrom_split_eq box27034_2_gram359_run box27034_2_gram359_left_eq box27034_2_gram359_right_eq box27034_2_gram360_checked box27034_2_gram361_checked

private def box27034_2_gram362_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_2_gram358_right.bind (run row27034Orientation.signs 1 0xb180))).map Grid.toRows)
private def box27034_2_gram362_run0 : Option (Grid 12) := box27034_2_gram362_run0Rows.map Grid.ofRows
private theorem box27034_2_gram362_run0_eq : (box27034_2_gram358_right.bind (run row27034Orientation.signs 1 0xb180)) = box27034_2_gram362_run0 := by decide +kernel

private theorem box27034_2_gram362_run : box27034_2_gram358_right.bind (run row27034Orientation.signs 1 0xb180) = box27034_2_gram362_run0 :=
  box27034_2_gram362_run0_eq

def box27034_2_gram362 : Tree 12 := .close 1 0xb180
private theorem box27034_2_gram362_checked : box27034_2_gram362.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram358_right = true :=
  Tree.checkToFrom_close_eq box27034_2_gram362_run (by decide +kernel)

def box27034_2_gram358 : Tree 12 := .split 5 0xb165618080b663946140 0 11 (181049217387691) box27034_2_gram359 box27034_2_gram362
private theorem box27034_2_gram358_checked : box27034_2_gram358.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram357_left = true :=
  Tree.checkToFrom_split_eq box27034_2_gram358_run box27034_2_gram358_left_eq box27034_2_gram358_right_eq box27034_2_gram359_checked box27034_2_gram362_checked

private def box27034_2_gram363_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_2_gram357_right.bind (run row27034Orientation.signs 8 0x63b4b463634063106143631061436340))).map Grid.toRows)
private def box27034_2_gram363_run0 : Option (Grid 12) := box27034_2_gram363_run0Rows.map Grid.ofRows
private theorem box27034_2_gram363_run0_eq : (box27034_2_gram357_right.bind (run row27034Orientation.signs 8 0x63b4b463634063106143631061436340)) = box27034_2_gram363_run0 := by decide +kernel

private theorem box27034_2_gram363_run : box27034_2_gram357_right.bind (run row27034Orientation.signs 8 0x63b4b463634063106143631061436340) = box27034_2_gram363_run0 :=
  box27034_2_gram363_run0_eq

def box27034_2_gram363 : Tree 12 := .close 8 0x63b4b463634063106143631061436340
private theorem box27034_2_gram363_checked : box27034_2_gram363.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram357_right = true :=
  Tree.checkToFrom_close_eq box27034_2_gram363_run (by decide +kernel)

def box27034_2_gram357 : Tree 12 := .split 3 0x86b063b06140 4 6 (-157610525625456) box27034_2_gram358 box27034_2_gram363
private theorem box27034_2_gram357_checked : box27034_2_gram357.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram356_left = true :=
  Tree.checkToFrom_split_eq box27034_2_gram357_run box27034_2_gram357_left_eq box27034_2_gram357_right_eq box27034_2_gram358_checked box27034_2_gram363_checked

private theorem box27034_2_gram364_run : box27034_2_gram356_right.bind (run row27034Orientation.signs 0 0x0) = box27034_2_gram356_right :=
  run_from_zero row27034Orientation.signs 0 box27034_2_gram356_right

private def box27034_2_gram364_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram356_right 0 0 4 6 (-157610525625456) false).map Grid.toRows)
private def box27034_2_gram364_left : Option (Grid 12) := box27034_2_gram364_leftRows.map Grid.ofRows
private theorem box27034_2_gram364_left_eq : splitChild? row27034Orientation.signs box27034_2_gram356_right 0 0 4 6 (-157610525625456) false = box27034_2_gram364_left := by decide +kernel

private def box27034_2_gram364_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram356_right 0 0 4 6 (-157610525625456) true).map Grid.toRows)
private def box27034_2_gram364_right : Option (Grid 12) := box27034_2_gram364_rightRows.map Grid.ofRows
private theorem box27034_2_gram364_right_eq : splitChild? row27034Orientation.signs box27034_2_gram356_right 0 0 4 6 (-157610525625456) true = box27034_2_gram364_right := by decide +kernel

private theorem box27034_2_gram365_run : box27034_2_gram364_left.bind (run row27034Orientation.signs 0 0x0) = box27034_2_gram364_left :=
  run_from_zero row27034Orientation.signs 0 box27034_2_gram364_left

private def box27034_2_gram365_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram364_left 0 0 0 11 (181049217387691) false).map Grid.toRows)
private def box27034_2_gram365_left : Option (Grid 12) := box27034_2_gram365_leftRows.map Grid.ofRows
private theorem box27034_2_gram365_left_eq : splitChild? row27034Orientation.signs box27034_2_gram364_left 0 0 0 11 (181049217387691) false = box27034_2_gram365_left := by decide +kernel

private def box27034_2_gram365_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram364_left 0 0 0 11 (181049217387691) true).map Grid.toRows)
private def box27034_2_gram365_right : Option (Grid 12) := box27034_2_gram365_rightRows.map Grid.ofRows
private theorem box27034_2_gram365_right_eq : splitChild? row27034Orientation.signs box27034_2_gram364_left 0 0 0 11 (181049217387691) true = box27034_2_gram365_right := by decide +kernel

private def box27034_2_gram366_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_2_gram365_left.bind (run row27034Orientation.signs 4 0x42b6b260b430b130))).map Grid.toRows)
private def box27034_2_gram366_run0 : Option (Grid 12) := box27034_2_gram366_run0Rows.map Grid.ofRows
private theorem box27034_2_gram366_run0_eq : (box27034_2_gram365_left.bind (run row27034Orientation.signs 4 0x42b6b260b430b130)) = box27034_2_gram366_run0 := by decide +kernel

private theorem box27034_2_gram366_run : box27034_2_gram365_left.bind (run row27034Orientation.signs 4 0x42b6b260b430b130) = box27034_2_gram366_run0 :=
  box27034_2_gram366_run0_eq

private def box27034_2_gram366_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram366_run0 0 0 0 6 (86682027774670) false).map Grid.toRows)
private def box27034_2_gram366_left : Option (Grid 12) := box27034_2_gram366_leftRows.map Grid.ofRows
private theorem box27034_2_gram366_left_eq : splitChild? row27034Orientation.signs box27034_2_gram366_run0 0 0 0 6 (86682027774670) false = box27034_2_gram366_left := by decide +kernel

private def box27034_2_gram366_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram366_run0 0 0 0 6 (86682027774670) true).map Grid.toRows)
private def box27034_2_gram366_right : Option (Grid 12) := box27034_2_gram366_rightRows.map Grid.ofRows
private theorem box27034_2_gram366_right_eq : splitChild? row27034Orientation.signs box27034_2_gram366_run0 0 0 0 6 (86682027774670) true = box27034_2_gram366_right := by decide +kernel

private def box27034_2_gram367_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_2_gram366_left.bind (run row27034Orientation.signs 21 0x32404230321042b632414231b4602140b42042b64231b420321042b621b0b420b12042b6423121b0b260))).map Grid.toRows)
private def box27034_2_gram367_run0 : Option (Grid 12) := box27034_2_gram367_run0Rows.map Grid.ofRows
private theorem box27034_2_gram367_run0_eq : (box27034_2_gram366_left.bind (run row27034Orientation.signs 21 0x32404230321042b632414231b4602140b42042b64231b420321042b621b0b420b12042b6423121b0b260)) = box27034_2_gram367_run0 := by decide +kernel

private theorem box27034_2_gram367_run : box27034_2_gram366_left.bind (run row27034Orientation.signs 21 0x32404230321042b632414231b4602140b42042b64231b420321042b621b0b420b12042b6423121b0b260) = box27034_2_gram367_run0 :=
  box27034_2_gram367_run0_eq

def box27034_2_gram367 : Tree 12 := .close 21 0x32404230321042b632414231b4602140b42042b64231b420321042b621b0b420b12042b6423121b0b260
private theorem box27034_2_gram367_checked : box27034_2_gram367.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram366_left = true :=
  Tree.checkToFrom_close_eq box27034_2_gram367_run (by decide +kernel)

private def box27034_2_gram368_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_2_gram366_right.bind (run row27034Orientation.signs 9 0x423121b0b120b410321021b0b260b1606120))).map Grid.toRows)
private def box27034_2_gram368_run0 : Option (Grid 12) := box27034_2_gram368_run0Rows.map Grid.ofRows
private theorem box27034_2_gram368_run0_eq : (box27034_2_gram366_right.bind (run row27034Orientation.signs 9 0x423121b0b120b410321021b0b260b1606120)) = box27034_2_gram368_run0 := by decide +kernel

private theorem box27034_2_gram368_run : box27034_2_gram366_right.bind (run row27034Orientation.signs 9 0x423121b0b120b410321021b0b260b1606120) = box27034_2_gram368_run0 :=
  box27034_2_gram368_run0_eq

private def box27034_2_gram368_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram368_run0 0 0 4 6 (-181253358242384) false).map Grid.toRows)
private def box27034_2_gram368_left : Option (Grid 12) := box27034_2_gram368_leftRows.map Grid.ofRows
private theorem box27034_2_gram368_left_eq : splitChild? row27034Orientation.signs box27034_2_gram368_run0 0 0 4 6 (-181253358242384) false = box27034_2_gram368_left := by decide +kernel

private def box27034_2_gram368_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram368_run0 0 0 4 6 (-181253358242384) true).map Grid.toRows)
private def box27034_2_gram368_right : Option (Grid 12) := box27034_2_gram368_rightRows.map Grid.ofRows
private theorem box27034_2_gram368_right_eq : splitChild? row27034Orientation.signs box27034_2_gram368_run0 0 0 4 6 (-181253358242384) true = box27034_2_gram368_right := by decide +kernel

private def box27034_2_gram369_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_2_gram368_left.bind (run row27034Orientation.signs 4 0x624042b6b4964260))).map Grid.toRows)
private def box27034_2_gram369_run0 : Option (Grid 12) := box27034_2_gram369_run0Rows.map Grid.ofRows
private theorem box27034_2_gram369_run0_eq : (box27034_2_gram368_left.bind (run row27034Orientation.signs 4 0x624042b6b4964260)) = box27034_2_gram369_run0 := by decide +kernel

private theorem box27034_2_gram369_run : box27034_2_gram368_left.bind (run row27034Orientation.signs 4 0x624042b6b4964260) = box27034_2_gram369_run0 :=
  box27034_2_gram369_run0_eq

def box27034_2_gram369 : Tree 12 := .close 4 0x624042b6b4964260
private theorem box27034_2_gram369_checked : box27034_2_gram369.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram368_left = true :=
  Tree.checkToFrom_close_eq box27034_2_gram369_run (by decide +kernel)

private def box27034_2_gram370_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_2_gram368_right.bind (run row27034Orientation.signs 3 0xb462b4604260))).map Grid.toRows)
private def box27034_2_gram370_run0 : Option (Grid 12) := box27034_2_gram370_run0Rows.map Grid.ofRows
private theorem box27034_2_gram370_run0_eq : (box27034_2_gram368_right.bind (run row27034Orientation.signs 3 0xb462b4604260)) = box27034_2_gram370_run0 := by decide +kernel

private theorem box27034_2_gram370_run : box27034_2_gram368_right.bind (run row27034Orientation.signs 3 0xb462b4604260) = box27034_2_gram370_run0 :=
  box27034_2_gram370_run0_eq

def box27034_2_gram370 : Tree 12 := .close 3 0xb462b4604260
private theorem box27034_2_gram370_checked : box27034_2_gram370.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram368_right = true :=
  Tree.checkToFrom_close_eq box27034_2_gram370_run (by decide +kernel)

def box27034_2_gram368 : Tree 12 := .split 9 0x423121b0b120b410321021b0b260b1606120 4 6 (-181253358242384) box27034_2_gram369 box27034_2_gram370
private theorem box27034_2_gram368_checked : box27034_2_gram368.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram366_right = true :=
  Tree.checkToFrom_split_eq box27034_2_gram368_run box27034_2_gram368_left_eq box27034_2_gram368_right_eq box27034_2_gram369_checked box27034_2_gram370_checked

def box27034_2_gram366 : Tree 12 := .split 4 0x42b6b260b430b130 0 6 (86682027774670) box27034_2_gram367 box27034_2_gram368
private theorem box27034_2_gram366_checked : box27034_2_gram366.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram365_left = true :=
  Tree.checkToFrom_split_eq box27034_2_gram366_run box27034_2_gram366_left_eq box27034_2_gram366_right_eq box27034_2_gram367_checked box27034_2_gram368_checked

private def box27034_2_gram371_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_2_gram365_right.bind (run row27034Orientation.signs 1 0xb180))).map Grid.toRows)
private def box27034_2_gram371_run0 : Option (Grid 12) := box27034_2_gram371_run0Rows.map Grid.ofRows
private theorem box27034_2_gram371_run0_eq : (box27034_2_gram365_right.bind (run row27034Orientation.signs 1 0xb180)) = box27034_2_gram371_run0 := by decide +kernel

private theorem box27034_2_gram371_run : box27034_2_gram365_right.bind (run row27034Orientation.signs 1 0xb180) = box27034_2_gram371_run0 :=
  box27034_2_gram371_run0_eq

def box27034_2_gram371 : Tree 12 := .close 1 0xb180
private theorem box27034_2_gram371_checked : box27034_2_gram371.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram365_right = true :=
  Tree.checkToFrom_close_eq box27034_2_gram371_run (by decide +kernel)

def box27034_2_gram365 : Tree 12 := .split 0 0x0 0 11 (181049217387691) box27034_2_gram366 box27034_2_gram371
private theorem box27034_2_gram365_checked : box27034_2_gram365.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram364_left = true :=
  Tree.checkToFrom_split_eq box27034_2_gram365_run box27034_2_gram365_left_eq box27034_2_gram365_right_eq box27034_2_gram366_checked box27034_2_gram371_checked

private theorem box27034_2_gram372_run : box27034_2_gram364_right.bind (run row27034Orientation.signs 0 0x0) = box27034_2_gram364_right :=
  run_from_zero row27034Orientation.signs 0 box27034_2_gram364_right

private def box27034_2_gram372_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram364_right 0 0 0 11 (181049217387691) false).map Grid.toRows)
private def box27034_2_gram372_left : Option (Grid 12) := box27034_2_gram372_leftRows.map Grid.ofRows
private theorem box27034_2_gram372_left_eq : splitChild? row27034Orientation.signs box27034_2_gram364_right 0 0 0 11 (181049217387691) false = box27034_2_gram372_left := by decide +kernel

private def box27034_2_gram372_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram364_right 0 0 0 11 (181049217387691) true).map Grid.toRows)
private def box27034_2_gram372_right : Option (Grid 12) := box27034_2_gram372_rightRows.map Grid.ofRows
private theorem box27034_2_gram372_right_eq : splitChild? row27034Orientation.signs box27034_2_gram364_right 0 0 0 11 (181049217387691) true = box27034_2_gram372_right := by decide +kernel

private def box27034_2_gram373_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_2_gram372_left.bind (run row27034Orientation.signs 28 0x54b0b4605460642042b650b6b45360425041423121b054605410b2104210321042b650b665b321b0b140b21063b454b3b14365b0b460b310))).map Grid.toRows)
private def box27034_2_gram373_run0 : Option (Grid 12) := box27034_2_gram373_run0Rows.map Grid.ofRows
private theorem box27034_2_gram373_run0_eq : (box27034_2_gram372_left.bind (run row27034Orientation.signs 28 0x54b0b4605460642042b650b6b45360425041423121b054605410b2104210321042b650b665b321b0b140b21063b454b3b14365b0b460b310)) = box27034_2_gram373_run0 := by decide +kernel

private theorem box27034_2_gram373_run : box27034_2_gram372_left.bind (run row27034Orientation.signs 28 0x54b0b4605460642042b650b6b45360425041423121b054605410b2104210321042b650b665b321b0b140b21063b454b3b14365b0b460b310) = box27034_2_gram373_run0 :=
  box27034_2_gram373_run0_eq

def box27034_2_gram373 : Tree 12 := .close 28 0x54b0b4605460642042b650b6b45360425041423121b054605410b2104210321042b650b665b321b0b140b21063b454b3b14365b0b460b310
private theorem box27034_2_gram373_checked : box27034_2_gram373.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram372_left = true :=
  Tree.checkToFrom_close_eq box27034_2_gram373_run (by decide +kernel)

private def box27034_2_gram374_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_2_gram372_right.bind (run row27034Orientation.signs 1 0xb180))).map Grid.toRows)
private def box27034_2_gram374_run0 : Option (Grid 12) := box27034_2_gram374_run0Rows.map Grid.ofRows
private theorem box27034_2_gram374_run0_eq : (box27034_2_gram372_right.bind (run row27034Orientation.signs 1 0xb180)) = box27034_2_gram374_run0 := by decide +kernel

private theorem box27034_2_gram374_run : box27034_2_gram372_right.bind (run row27034Orientation.signs 1 0xb180) = box27034_2_gram374_run0 :=
  box27034_2_gram374_run0_eq

def box27034_2_gram374 : Tree 12 := .close 1 0xb180
private theorem box27034_2_gram374_checked : box27034_2_gram374.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram372_right = true :=
  Tree.checkToFrom_close_eq box27034_2_gram374_run (by decide +kernel)

def box27034_2_gram372 : Tree 12 := .split 0 0x0 0 11 (181049217387691) box27034_2_gram373 box27034_2_gram374
private theorem box27034_2_gram372_checked : box27034_2_gram372.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram364_right = true :=
  Tree.checkToFrom_split_eq box27034_2_gram372_run box27034_2_gram372_left_eq box27034_2_gram372_right_eq box27034_2_gram373_checked box27034_2_gram374_checked

def box27034_2_gram364 : Tree 12 := .split 0 0x0 4 6 (-157610525625456) box27034_2_gram365 box27034_2_gram372
private theorem box27034_2_gram364_checked : box27034_2_gram364.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram356_right = true :=
  Tree.checkToFrom_split_eq box27034_2_gram364_run box27034_2_gram364_left_eq box27034_2_gram364_right_eq box27034_2_gram365_checked box27034_2_gram372_checked

def box27034_2_gram356 : Tree 12 := .split 5 0x80b350b3b430b120b310 0 6 (63039195157742) box27034_2_gram357 box27034_2_gram364
private theorem box27034_2_gram356_checked : box27034_2_gram356.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram312_right = true :=
  Tree.checkToFrom_split_eq box27034_2_gram356_run box27034_2_gram356_left_eq box27034_2_gram356_right_eq box27034_2_gram357_checked box27034_2_gram364_checked

def box27034_2_gram312 : Tree 12 := .split 1 0x6394 0 11 (157202243916071) box27034_2_gram313 box27034_2_gram356
private theorem box27034_2_gram312_checked : box27034_2_gram312.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram311_left = true :=
  Tree.checkToFrom_split_eq box27034_2_gram312_run box27034_2_gram312_left_eq box27034_2_gram312_right_eq box27034_2_gram313_checked box27034_2_gram356_checked

private theorem box27034_2_gram375_run : box27034_2_gram311_right.bind (run row27034Orientation.signs 0 0x0) = box27034_2_gram311_right :=
  run_from_zero row27034Orientation.signs 0 box27034_2_gram311_right

private def box27034_2_gram375_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram311_right 0 0 0 11 (157202243916071) false).map Grid.toRows)
private def box27034_2_gram375_left : Option (Grid 12) := box27034_2_gram375_leftRows.map Grid.ofRows
private theorem box27034_2_gram375_left_eq : splitChild? row27034Orientation.signs box27034_2_gram311_right 0 0 0 11 (157202243916071) false = box27034_2_gram375_left := by decide +kernel

private def box27034_2_gram375_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram311_right 0 0 0 11 (157202243916071) true).map Grid.toRows)
private def box27034_2_gram375_right : Option (Grid 12) := box27034_2_gram375_rightRows.map Grid.ofRows
private theorem box27034_2_gram375_right_eq : splitChild? row27034Orientation.signs box27034_2_gram311_right 0 0 0 11 (157202243916071) true = box27034_2_gram375_right := by decide +kernel

private def box27034_2_gram376_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_2_gram375_left.bind (run row27034Orientation.signs 2 0xb430b310))).map Grid.toRows)
private def box27034_2_gram376_run0 : Option (Grid 12) := box27034_2_gram376_run0Rows.map Grid.ofRows
private theorem box27034_2_gram376_run0_eq : (box27034_2_gram375_left.bind (run row27034Orientation.signs 2 0xb430b310)) = box27034_2_gram376_run0 := by decide +kernel

private theorem box27034_2_gram376_run : box27034_2_gram375_left.bind (run row27034Orientation.signs 2 0xb430b310) = box27034_2_gram376_run0 :=
  box27034_2_gram376_run0_eq

private def box27034_2_gram376_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram376_run0 0 0 0 6 (63039195157742) false).map Grid.toRows)
private def box27034_2_gram376_left : Option (Grid 12) := box27034_2_gram376_leftRows.map Grid.ofRows
private theorem box27034_2_gram376_left_eq : splitChild? row27034Orientation.signs box27034_2_gram376_run0 0 0 0 6 (63039195157742) false = box27034_2_gram376_left := by decide +kernel

private def box27034_2_gram376_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram376_run0 0 0 0 6 (63039195157742) true).map Grid.toRows)
private def box27034_2_gram376_right : Option (Grid 12) := box27034_2_gram376_rightRows.map Grid.ofRows
private theorem box27034_2_gram376_right_eq : splitChild? row27034Orientation.signs box27034_2_gram376_run0 0 0 0 6 (63039195157742) true = box27034_2_gram376_right := by decide +kernel

private def box27034_2_gram377_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_2_gram376_left.bind (run row27034Orientation.signs 15 0xb041b460b1606140b42042b6b463614363406310614361b0b26063406320))).map Grid.toRows)
private def box27034_2_gram377_run0 : Option (Grid 12) := box27034_2_gram377_run0Rows.map Grid.ofRows
private theorem box27034_2_gram377_run0_eq : (box27034_2_gram376_left.bind (run row27034Orientation.signs 15 0xb041b460b1606140b42042b6b463614363406310614361b0b26063406320)) = box27034_2_gram377_run0 := by decide +kernel

private theorem box27034_2_gram377_run : box27034_2_gram376_left.bind (run row27034Orientation.signs 15 0xb041b460b1606140b42042b6b463614363406310614361b0b26063406320) = box27034_2_gram377_run0 :=
  box27034_2_gram377_run0_eq

def box27034_2_gram377 : Tree 12 := .close 15 0xb041b460b1606140b42042b6b463614363406310614361b0b26063406320
private theorem box27034_2_gram377_checked : box27034_2_gram377.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram376_left = true :=
  Tree.checkToFrom_close_eq box27034_2_gram377_run (by decide +kernel)

private def box27034_2_gram378_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_2_gram376_right.bind (run row27034Orientation.signs 12 0x643163406310614361406320321061b021b0b140b4606340))).map Grid.toRows)
private def box27034_2_gram378_run0 : Option (Grid 12) := box27034_2_gram378_run0Rows.map Grid.ofRows
private theorem box27034_2_gram378_run0_eq : (box27034_2_gram376_right.bind (run row27034Orientation.signs 12 0x643163406310614361406320321061b021b0b140b4606340)) = box27034_2_gram378_run0 := by decide +kernel

private theorem box27034_2_gram378_run : box27034_2_gram376_right.bind (run row27034Orientation.signs 12 0x643163406310614361406320321061b021b0b140b4606340) = box27034_2_gram378_run0 :=
  box27034_2_gram378_run0_eq

def box27034_2_gram378 : Tree 12 := .close 12 0x643163406310614361406320321061b021b0b140b4606340
private theorem box27034_2_gram378_checked : box27034_2_gram378.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram376_right = true :=
  Tree.checkToFrom_close_eq box27034_2_gram378_run (by decide +kernel)

def box27034_2_gram376 : Tree 12 := .split 2 0xb430b310 0 6 (63039195157742) box27034_2_gram377 box27034_2_gram378
private theorem box27034_2_gram376_checked : box27034_2_gram376.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram375_left = true :=
  Tree.checkToFrom_split_eq box27034_2_gram376_run box27034_2_gram376_left_eq box27034_2_gram376_right_eq box27034_2_gram377_checked box27034_2_gram378_checked

private def box27034_2_gram379_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_2_gram375_right.bind (run row27034Orientation.signs 7 0x843080b3b310b143b430b120b310))).map Grid.toRows)
private def box27034_2_gram379_run0 : Option (Grid 12) := box27034_2_gram379_run0Rows.map Grid.ofRows
private theorem box27034_2_gram379_run0_eq : (box27034_2_gram375_right.bind (run row27034Orientation.signs 7 0x843080b3b310b143b430b120b310)) = box27034_2_gram379_run0 := by decide +kernel

private theorem box27034_2_gram379_run : box27034_2_gram375_right.bind (run row27034Orientation.signs 7 0x843080b3b310b143b430b120b310) = box27034_2_gram379_run0 :=
  box27034_2_gram379_run0_eq

private def box27034_2_gram379_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram379_run0 0 0 0 6 (63039195157742) false).map Grid.toRows)
private def box27034_2_gram379_left : Option (Grid 12) := box27034_2_gram379_leftRows.map Grid.ofRows
private theorem box27034_2_gram379_left_eq : splitChild? row27034Orientation.signs box27034_2_gram379_run0 0 0 0 6 (63039195157742) false = box27034_2_gram379_left := by decide +kernel

private def box27034_2_gram379_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram379_run0 0 0 0 6 (63039195157742) true).map Grid.toRows)
private def box27034_2_gram379_right : Option (Grid 12) := box27034_2_gram379_rightRows.map Grid.ofRows
private theorem box27034_2_gram379_right_eq : splitChild? row27034Orientation.signs box27034_2_gram379_run0 0 0 0 6 (63039195157742) true = box27034_2_gram379_right := by decide +kernel

private def box27034_2_gram380_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_2_gram379_left.bind (run row27034Orientation.signs 8 0x6430631063b4b463614363b061b06340))).map Grid.toRows)
private def box27034_2_gram380_run0 : Option (Grid 12) := box27034_2_gram380_run0Rows.map Grid.ofRows
private theorem box27034_2_gram380_run0_eq : (box27034_2_gram379_left.bind (run row27034Orientation.signs 8 0x6430631063b4b463614363b061b06340)) = box27034_2_gram380_run0 := by decide +kernel

private theorem box27034_2_gram380_run : box27034_2_gram379_left.bind (run row27034Orientation.signs 8 0x6430631063b4b463614363b061b06340) = box27034_2_gram380_run0 :=
  box27034_2_gram380_run0_eq

def box27034_2_gram380 : Tree 12 := .close 8 0x6430631063b4b463614363b061b06340
private theorem box27034_2_gram380_checked : box27034_2_gram380.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram379_left = true :=
  Tree.checkToFrom_close_eq box27034_2_gram380_run (by decide +kernel)

private def box27034_2_gram381_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_2_gram379_right.bind (run row27034Orientation.signs 14 0x30b4b364b463634063106143631061436310614363b861b086406340))).map Grid.toRows)
private def box27034_2_gram381_run0 : Option (Grid 12) := box27034_2_gram381_run0Rows.map Grid.ofRows
private theorem box27034_2_gram381_run0_eq : (box27034_2_gram379_right.bind (run row27034Orientation.signs 14 0x30b4b364b463634063106143631061436310614363b861b086406340)) = box27034_2_gram381_run0 := by decide +kernel

private theorem box27034_2_gram381_run : box27034_2_gram379_right.bind (run row27034Orientation.signs 14 0x30b4b364b463634063106143631061436310614363b861b086406340) = box27034_2_gram381_run0 :=
  box27034_2_gram381_run0_eq

def box27034_2_gram381 : Tree 12 := .close 14 0x30b4b364b463634063106143631061436310614363b861b086406340
private theorem box27034_2_gram381_checked : box27034_2_gram381.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram379_right = true :=
  Tree.checkToFrom_close_eq box27034_2_gram381_run (by decide +kernel)

def box27034_2_gram379 : Tree 12 := .split 7 0x843080b3b310b143b430b120b310 0 6 (63039195157742) box27034_2_gram380 box27034_2_gram381
private theorem box27034_2_gram379_checked : box27034_2_gram379.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram375_right = true :=
  Tree.checkToFrom_split_eq box27034_2_gram379_run box27034_2_gram379_left_eq box27034_2_gram379_right_eq box27034_2_gram380_checked box27034_2_gram381_checked

def box27034_2_gram375 : Tree 12 := .split 0 0x0 0 11 (157202243916071) box27034_2_gram376 box27034_2_gram379
private theorem box27034_2_gram375_checked : box27034_2_gram375.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram311_right = true :=
  Tree.checkToFrom_split_eq box27034_2_gram375_run box27034_2_gram375_left_eq box27034_2_gram375_right_eq box27034_2_gram376_checked box27034_2_gram379_checked

def box27034_2_gram311 : Tree 12 := .split 0 0x0 4 6 (-110324860391599) box27034_2_gram312 box27034_2_gram375
theorem box27034_2_gram311_checked : box27034_2_gram311.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram310_left = true :=
  Tree.checkToFrom_split_eq box27034_2_gram311_run box27034_2_gram311_left_eq box27034_2_gram311_right_eq box27034_2_gram312_checked box27034_2_gram375_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
