module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part11.Row7225Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part11.Row7225Box12.Bounds

/-! # Gram checks for row 7225 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box7225_12_gram5_run : box7225_12_gram4_left.bind (run row7225Orientation.signs 0 0x0) = box7225_12_gram4_left :=
  run_from_zero row7225Orientation.signs 0 box7225_12_gram4_left

private def box7225_12_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_12_gram4_left 0 0 3 5 (-72088758595504) false).map Grid.toRows)
private def box7225_12_gram5_left : Option (Grid 12) := box7225_12_gram5_leftRows.map Grid.ofRows
private theorem box7225_12_gram5_left_eq : splitChild? row7225Orientation.signs box7225_12_gram4_left 0 0 3 5 (-72088758595504) false = box7225_12_gram5_left := by decide +kernel

private def box7225_12_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_12_gram4_left 0 0 3 5 (-72088758595504) true).map Grid.toRows)
private def box7225_12_gram5_right : Option (Grid 12) := box7225_12_gram5_rightRows.map Grid.ofRows
private theorem box7225_12_gram5_right_eq : splitChild? row7225Orientation.signs box7225_12_gram4_left 0 0 3 5 (-72088758595504) true = box7225_12_gram5_right := by decide +kernel

private def box7225_12_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_12_gram5_left.bind (run row7225Orientation.signs 2 0x75835163))).map Grid.toRows)
private def box7225_12_gram6_run0 : Option (Grid 12) := box7225_12_gram6_run0Rows.map Grid.ofRows
private theorem box7225_12_gram6_run0_eq : (box7225_12_gram5_left.bind (run row7225Orientation.signs 2 0x75835163)) = box7225_12_gram6_run0 := by decide +kernel

private theorem box7225_12_gram6_run : box7225_12_gram5_left.bind (run row7225Orientation.signs 2 0x75835163) = box7225_12_gram6_run0 :=
  box7225_12_gram6_run0_eq

private def box7225_12_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_12_gram6_run0 0 0 3 10 (-68424420833263) false).map Grid.toRows)
private def box7225_12_gram6_left : Option (Grid 12) := box7225_12_gram6_leftRows.map Grid.ofRows
private theorem box7225_12_gram6_left_eq : splitChild? row7225Orientation.signs box7225_12_gram6_run0 0 0 3 10 (-68424420833263) false = box7225_12_gram6_left := by decide +kernel

private def box7225_12_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_12_gram6_run0 0 0 3 10 (-68424420833263) true).map Grid.toRows)
private def box7225_12_gram6_right : Option (Grid 12) := box7225_12_gram6_rightRows.map Grid.ofRows
private theorem box7225_12_gram6_right_eq : splitChild? row7225Orientation.signs box7225_12_gram6_run0 0 0 3 10 (-68424420833263) true = box7225_12_gram6_right := by decide +kernel

private def box7225_12_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_12_gram6_left.bind (run row7225Orientation.signs 6 0x875353a787a5a38575a3a873))).map Grid.toRows)
private def box7225_12_gram7_run0 : Option (Grid 12) := box7225_12_gram7_run0Rows.map Grid.ofRows
private theorem box7225_12_gram7_run0_eq : (box7225_12_gram6_left.bind (run row7225Orientation.signs 6 0x875353a787a5a38575a3a873)) = box7225_12_gram7_run0 := by decide +kernel

private theorem box7225_12_gram7_run : box7225_12_gram6_left.bind (run row7225Orientation.signs 6 0x875353a787a5a38575a3a873) = box7225_12_gram7_run0 :=
  box7225_12_gram7_run0_eq

def box7225_12_gram7 : Tree 12 := .close 6 0x875353a787a5a38575a3a873
private theorem box7225_12_gram7_checked : box7225_12_gram7.checkToFrom row7225Orientation.signs (fun _ => false) box7225_12_gram6_left = true :=
  Tree.checkToFrom_close_eq box7225_12_gram7_run (by decide +kernel)

private theorem box7225_12_gram8_run : box7225_12_gram6_right.bind (run row7225Orientation.signs 0 0x0) = box7225_12_gram6_right :=
  run_from_zero row7225Orientation.signs 0 box7225_12_gram6_right

private def box7225_12_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_12_gram6_right 0 0 0 5 (64665149757802) false).map Grid.toRows)
private def box7225_12_gram8_left : Option (Grid 12) := box7225_12_gram8_leftRows.map Grid.ofRows
private theorem box7225_12_gram8_left_eq : splitChild? row7225Orientation.signs box7225_12_gram6_right 0 0 0 5 (64665149757802) false = box7225_12_gram8_left := by decide +kernel

private def box7225_12_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_12_gram6_right 0 0 0 5 (64665149757802) true).map Grid.toRows)
private def box7225_12_gram8_right : Option (Grid 12) := box7225_12_gram8_rightRows.map Grid.ofRows
private theorem box7225_12_gram8_right_eq : splitChild? row7225Orientation.signs box7225_12_gram6_right 0 0 0 5 (64665149757802) true = box7225_12_gram8_right := by decide +kernel

private def box7225_12_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_12_gram8_left.bind (run row7225Orientation.signs 4 0x5130531051835170))).map Grid.toRows)
private def box7225_12_gram9_run0 : Option (Grid 12) := box7225_12_gram9_run0Rows.map Grid.ofRows
private theorem box7225_12_gram9_run0_eq : (box7225_12_gram8_left.bind (run row7225Orientation.signs 4 0x5130531051835170)) = box7225_12_gram9_run0 := by decide +kernel

private theorem box7225_12_gram9_run : box7225_12_gram8_left.bind (run row7225Orientation.signs 4 0x5130531051835170) = box7225_12_gram9_run0 :=
  box7225_12_gram9_run0_eq

def box7225_12_gram9 : Tree 12 := .close 4 0x5130531051835170
private theorem box7225_12_gram9_checked : box7225_12_gram9.checkToFrom row7225Orientation.signs (fun _ => false) box7225_12_gram8_left = true :=
  Tree.checkToFrom_close_eq box7225_12_gram9_run (by decide +kernel)

private theorem box7225_12_gram10_run : box7225_12_gram8_right.bind (run row7225Orientation.signs 0 0x0) = box7225_12_gram8_right :=
  run_from_zero row7225Orientation.signs 0 box7225_12_gram8_right

private def box7225_12_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_12_gram8_right 0 0 3 5 (-94839057151027) false).map Grid.toRows)
private def box7225_12_gram10_left : Option (Grid 12) := box7225_12_gram10_leftRows.map Grid.ofRows
private theorem box7225_12_gram10_left_eq : splitChild? row7225Orientation.signs box7225_12_gram8_right 0 0 3 5 (-94839057151027) false = box7225_12_gram10_left := by decide +kernel

private def box7225_12_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_12_gram8_right 0 0 3 5 (-94839057151027) true).map Grid.toRows)
private def box7225_12_gram10_right : Option (Grid 12) := box7225_12_gram10_rightRows.map Grid.ofRows
private theorem box7225_12_gram10_right_eq : splitChild? row7225Orientation.signs box7225_12_gram8_right 0 0 3 5 (-94839057151027) true = box7225_12_gram10_right := by decide +kernel

private def box7225_12_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_12_gram10_left.bind (run row7225Orientation.signs 32 0xb561b541b165b19454a34351b45054a6b586548653865186b0865086916580656083a65364816431403165808650431096b895b88653b571405140316580b8704310b0865086b165b065b571b071a631653184318031603140314310b1658153615340516531b8a7b5a7b187b5867583a1837183518386735163a85387536453))).map Grid.toRows)
private def box7225_12_gram11_run0 : Option (Grid 12) := box7225_12_gram11_run0Rows.map Grid.ofRows
private theorem box7225_12_gram11_run0_eq : (box7225_12_gram10_left.bind (run row7225Orientation.signs 32 0xb561b541b165b19454a34351b45054a6b586548653865186b0865086916580656083a65364816431403165808650431096b895b88653b571405140316580b8704310b0865086b165b065b571b071a631653184318031603140314310b1658153615340516531b8a7b5a7b187b5867583a1837183518386735163a85387536453)) = box7225_12_gram11_run0 := by decide +kernel

private def box7225_12_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_12_gram11_run0.bind (run row7225Orientation.signs 32 0xb561b541b165b19454a34351b45054a6b586548653865186b0865086916580656083a65364816431403165808650431096b895b88653b571405140316580b870))).map Grid.toRows)
private def box7225_12_gram11_run32 : Option (Grid 12) := box7225_12_gram11_run32Rows.map Grid.ofRows
private theorem box7225_12_gram11_run32_eq : (box7225_12_gram11_run0.bind (run row7225Orientation.signs 32 0xb561b541b165b19454a34351b45054a6b586548653865186b0865086916580656083a65364816431403165808650431096b895b88653b571405140316580b870)) = box7225_12_gram11_run32 := by decide +kernel

private theorem box7225_12_gram11_run : box7225_12_gram10_left.bind (run row7225Orientation.signs 64 0xb561b541b165b19454a34351b45054a6b586548653865186b0865086916580656083a65364816431403165808650431096b895b88653b571405140316580b8704310b0865086b165b065b571b071a631653184318031603140314310b1658153615340516531b8a7b5a7b187b5867583a1837183518386735163a85387536453) = box7225_12_gram11_run32 :=
  run_from_eq row7225Orientation.signs 32 32 0xb561b541b165b19454a34351b45054a6b586548653865186b0865086916580656083a65364816431403165808650431096b895b88653b571405140316580b8704310b0865086b165b065b571b071a631653184318031603140314310b1658153615340516531b8a7b5a7b187b5867583a1837183518386735163a85387536453 box7225_12_gram11_run0_eq (box7225_12_gram11_run32_eq)

def box7225_12_gram11 : Tree 12 := .close 64 0xb561b541b165b19454a34351b45054a6b586548653865186b0865086916580656083a65364816431403165808650431096b895b88653b571405140316580b8704310b0865086b165b065b571b071a631653184318031603140314310b1658153615340516531b8a7b5a7b187b5867583a1837183518386735163a85387536453
private theorem box7225_12_gram11_checked : box7225_12_gram11.checkToFrom row7225Orientation.signs (fun _ => false) box7225_12_gram10_left = true :=
  Tree.checkToFrom_close_eq box7225_12_gram11_run (by decide +kernel)

private def box7225_12_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_12_gram10_right.bind (run row7225Orientation.signs 1 0x5183))).map Grid.toRows)
private def box7225_12_gram12_run0 : Option (Grid 12) := box7225_12_gram12_run0Rows.map Grid.ofRows
private theorem box7225_12_gram12_run0_eq : (box7225_12_gram10_right.bind (run row7225Orientation.signs 1 0x5183)) = box7225_12_gram12_run0 := by decide +kernel

private theorem box7225_12_gram12_run : box7225_12_gram10_right.bind (run row7225Orientation.signs 1 0x5183) = box7225_12_gram12_run0 :=
  box7225_12_gram12_run0_eq

private def box7225_12_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_12_gram12_run0 0 0 3 10 (-47506291158861) false).map Grid.toRows)
private def box7225_12_gram12_left : Option (Grid 12) := box7225_12_gram12_leftRows.map Grid.ofRows
private theorem box7225_12_gram12_left_eq : splitChild? row7225Orientation.signs box7225_12_gram12_run0 0 0 3 10 (-47506291158861) false = box7225_12_gram12_left := by decide +kernel

private def box7225_12_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_12_gram12_run0 0 0 3 10 (-47506291158861) true).map Grid.toRows)
private def box7225_12_gram12_right : Option (Grid 12) := box7225_12_gram12_rightRows.map Grid.ofRows
private theorem box7225_12_gram12_right_eq : splitChild? row7225Orientation.signs box7225_12_gram12_run0 0 0 3 10 (-47506291158861) true = box7225_12_gram12_right := by decide +kernel

private def box7225_12_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_12_gram12_left.bind (run row7225Orientation.signs 12 0xa087a085a0835083a873807387507510708587a375a3a853))).map Grid.toRows)
private def box7225_12_gram13_run0 : Option (Grid 12) := box7225_12_gram13_run0Rows.map Grid.ofRows
private theorem box7225_12_gram13_run0_eq : (box7225_12_gram12_left.bind (run row7225Orientation.signs 12 0xa087a085a0835083a873807387507510708587a375a3a853)) = box7225_12_gram13_run0 := by decide +kernel

private theorem box7225_12_gram13_run : box7225_12_gram12_left.bind (run row7225Orientation.signs 12 0xa087a085a0835083a873807387507510708587a375a3a853) = box7225_12_gram13_run0 :=
  box7225_12_gram13_run0_eq

def box7225_12_gram13 : Tree 12 := .close 12 0xa087a085a0835083a873807387507510708587a375a3a853
private theorem box7225_12_gram13_checked : box7225_12_gram13.checkToFrom row7225Orientation.signs (fun _ => false) box7225_12_gram12_left = true :=
  Tree.checkToFrom_close_eq box7225_12_gram13_run (by decide +kernel)

private def box7225_12_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_12_gram12_right.bind (run row7225Orientation.signs 1 0x75a3))).map Grid.toRows)
private def box7225_12_gram14_run0 : Option (Grid 12) := box7225_12_gram14_run0Rows.map Grid.ofRows
private theorem box7225_12_gram14_run0_eq : (box7225_12_gram12_right.bind (run row7225Orientation.signs 1 0x75a3)) = box7225_12_gram14_run0 := by decide +kernel

private theorem box7225_12_gram14_run : box7225_12_gram12_right.bind (run row7225Orientation.signs 1 0x75a3) = box7225_12_gram14_run0 :=
  box7225_12_gram14_run0_eq

private def box7225_12_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_12_gram14_run0 0 0 0 5 (83703643894474) false).map Grid.toRows)
private def box7225_12_gram14_left : Option (Grid 12) := box7225_12_gram14_leftRows.map Grid.ofRows
private theorem box7225_12_gram14_left_eq : splitChild? row7225Orientation.signs box7225_12_gram14_run0 0 0 0 5 (83703643894474) false = box7225_12_gram14_left := by decide +kernel

private def box7225_12_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_12_gram14_run0 0 0 0 5 (83703643894474) true).map Grid.toRows)
private def box7225_12_gram14_right : Option (Grid 12) := box7225_12_gram14_rightRows.map Grid.ofRows
private theorem box7225_12_gram14_right_eq : splitChild? row7225Orientation.signs box7225_12_gram14_run0 0 0 0 5 (83703643894474) true = box7225_12_gram14_right := by decide +kernel

private def box7225_12_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_12_gram14_left.bind (run row7225Orientation.signs 1 0x5130))).map Grid.toRows)
private def box7225_12_gram15_run0 : Option (Grid 12) := box7225_12_gram15_run0Rows.map Grid.ofRows
private theorem box7225_12_gram15_run0_eq : (box7225_12_gram14_left.bind (run row7225Orientation.signs 1 0x5130)) = box7225_12_gram15_run0 := by decide +kernel

private theorem box7225_12_gram15_run : box7225_12_gram14_left.bind (run row7225Orientation.signs 1 0x5130) = box7225_12_gram15_run0 :=
  box7225_12_gram15_run0_eq

def box7225_12_gram15 : Tree 12 := .close 1 0x5130
private theorem box7225_12_gram15_checked : box7225_12_gram15.checkToFrom row7225Orientation.signs (fun _ => false) box7225_12_gram14_left = true :=
  Tree.checkToFrom_close_eq box7225_12_gram15_run (by decide +kernel)

private def box7225_12_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_12_gram14_right.bind (run row7225Orientation.signs 32 0xb561b541b580b870b165b065b194b05440539143b571b4514351b5414031b19454a3914393814351b46554a3914364514351b450b5a7b16554a3ba71b571b0714351b16554a354a1b571643140314310b187a154a1538153b1724051652121505130))).map Grid.toRows)
private def box7225_12_gram16_run0 : Option (Grid 12) := box7225_12_gram16_run0Rows.map Grid.ofRows
private theorem box7225_12_gram16_run0_eq : (box7225_12_gram14_right.bind (run row7225Orientation.signs 32 0xb561b541b580b870b165b065b194b05440539143b571b4514351b5414031b19454a3914393814351b46554a3914364514351b450b5a7b16554a3ba71b571b0714351b16554a354a1b571643140314310b187a154a1538153b1724051652121505130)) = box7225_12_gram16_run0 := by decide +kernel

private def box7225_12_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_12_gram16_run0.bind (run row7225Orientation.signs 17 0xb561b541b580b870b165b065b194b05440539143b571b4514351b5414031b19454a3))).map Grid.toRows)
private def box7225_12_gram16_run32 : Option (Grid 12) := box7225_12_gram16_run32Rows.map Grid.ofRows
private theorem box7225_12_gram16_run32_eq : (box7225_12_gram16_run0.bind (run row7225Orientation.signs 17 0xb561b541b580b870b165b065b194b05440539143b571b4514351b5414031b19454a3)) = box7225_12_gram16_run32 := by decide +kernel

private theorem box7225_12_gram16_run : box7225_12_gram14_right.bind (run row7225Orientation.signs 49 0xb561b541b580b870b165b065b194b05440539143b571b4514351b5414031b19454a3914393814351b46554a3914364514351b450b5a7b16554a3ba71b571b0714351b16554a354a1b571643140314310b187a154a1538153b1724051652121505130) = box7225_12_gram16_run32 :=
  run_from_eq row7225Orientation.signs 32 17 0xb561b541b580b870b165b065b194b05440539143b571b4514351b5414031b19454a3914393814351b46554a3914364514351b450b5a7b16554a3ba71b571b0714351b16554a354a1b571643140314310b187a154a1538153b1724051652121505130 box7225_12_gram16_run0_eq (box7225_12_gram16_run32_eq)

def box7225_12_gram16 : Tree 12 := .close 49 0xb561b541b580b870b165b065b194b05440539143b571b4514351b5414031b19454a3914393814351b46554a3914364514351b450b5a7b16554a3ba71b571b0714351b16554a354a1b571643140314310b187a154a1538153b1724051652121505130
private theorem box7225_12_gram16_checked : box7225_12_gram16.checkToFrom row7225Orientation.signs (fun _ => false) box7225_12_gram14_right = true :=
  Tree.checkToFrom_close_eq box7225_12_gram16_run (by decide +kernel)

def box7225_12_gram14 : Tree 12 := .split 1 0x75a3 0 5 (83703643894474) box7225_12_gram15 box7225_12_gram16
private theorem box7225_12_gram14_checked : box7225_12_gram14.checkToFrom row7225Orientation.signs (fun _ => false) box7225_12_gram12_right = true :=
  Tree.checkToFrom_split_eq box7225_12_gram14_run box7225_12_gram14_left_eq box7225_12_gram14_right_eq box7225_12_gram15_checked box7225_12_gram16_checked

def box7225_12_gram12 : Tree 12 := .split 1 0x5183 3 10 (-47506291158861) box7225_12_gram13 box7225_12_gram14
private theorem box7225_12_gram12_checked : box7225_12_gram12.checkToFrom row7225Orientation.signs (fun _ => false) box7225_12_gram10_right = true :=
  Tree.checkToFrom_split_eq box7225_12_gram12_run box7225_12_gram12_left_eq box7225_12_gram12_right_eq box7225_12_gram13_checked box7225_12_gram14_checked

def box7225_12_gram10 : Tree 12 := .split 0 0x0 3 5 (-94839057151027) box7225_12_gram11 box7225_12_gram12
private theorem box7225_12_gram10_checked : box7225_12_gram10.checkToFrom row7225Orientation.signs (fun _ => false) box7225_12_gram8_right = true :=
  Tree.checkToFrom_split_eq box7225_12_gram10_run box7225_12_gram10_left_eq box7225_12_gram10_right_eq box7225_12_gram11_checked box7225_12_gram12_checked

def box7225_12_gram8 : Tree 12 := .split 0 0x0 0 5 (64665149757802) box7225_12_gram9 box7225_12_gram10
private theorem box7225_12_gram8_checked : box7225_12_gram8.checkToFrom row7225Orientation.signs (fun _ => false) box7225_12_gram6_right = true :=
  Tree.checkToFrom_split_eq box7225_12_gram8_run box7225_12_gram8_left_eq box7225_12_gram8_right_eq box7225_12_gram9_checked box7225_12_gram10_checked

def box7225_12_gram6 : Tree 12 := .split 2 0x75835163 3 10 (-68424420833263) box7225_12_gram7 box7225_12_gram8
private theorem box7225_12_gram6_checked : box7225_12_gram6.checkToFrom row7225Orientation.signs (fun _ => false) box7225_12_gram5_left = true :=
  Tree.checkToFrom_split_eq box7225_12_gram6_run box7225_12_gram6_left_eq box7225_12_gram6_right_eq box7225_12_gram7_checked box7225_12_gram8_checked

private def box7225_12_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_12_gram5_right.bind (run row7225Orientation.signs 1 0x5183))).map Grid.toRows)
private def box7225_12_gram17_run0 : Option (Grid 12) := box7225_12_gram17_run0Rows.map Grid.ofRows
private theorem box7225_12_gram17_run0_eq : (box7225_12_gram5_right.bind (run row7225Orientation.signs 1 0x5183)) = box7225_12_gram17_run0 := by decide +kernel

private theorem box7225_12_gram17_run : box7225_12_gram5_right.bind (run row7225Orientation.signs 1 0x5183) = box7225_12_gram17_run0 :=
  box7225_12_gram17_run0_eq

private def box7225_12_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_12_gram17_run0 0 0 3 10 (-68424420833263) false).map Grid.toRows)
private def box7225_12_gram17_left : Option (Grid 12) := box7225_12_gram17_leftRows.map Grid.ofRows
private theorem box7225_12_gram17_left_eq : splitChild? row7225Orientation.signs box7225_12_gram17_run0 0 0 3 10 (-68424420833263) false = box7225_12_gram17_left := by decide +kernel

private def box7225_12_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_12_gram17_run0 0 0 3 10 (-68424420833263) true).map Grid.toRows)
private def box7225_12_gram17_right : Option (Grid 12) := box7225_12_gram17_rightRows.map Grid.ofRows
private theorem box7225_12_gram17_right_eq : splitChild? row7225Orientation.signs box7225_12_gram17_run0 0 0 3 10 (-68424420833263) true = box7225_12_gram17_right := by decide +kernel

private def box7225_12_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_12_gram17_left.bind (run row7225Orientation.signs 8 0x403143a554a1a15375a1517075a351a3))).map Grid.toRows)
private def box7225_12_gram18_run0 : Option (Grid 12) := box7225_12_gram18_run0Rows.map Grid.ofRows
private theorem box7225_12_gram18_run0_eq : (box7225_12_gram17_left.bind (run row7225Orientation.signs 8 0x403143a554a1a15375a1517075a351a3)) = box7225_12_gram18_run0 := by decide +kernel

private theorem box7225_12_gram18_run : box7225_12_gram17_left.bind (run row7225Orientation.signs 8 0x403143a554a1a15375a1517075a351a3) = box7225_12_gram18_run0 :=
  box7225_12_gram18_run0_eq

private def box7225_12_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_12_gram18_run0 0 0 0 5 (65527905112799) false).map Grid.toRows)
private def box7225_12_gram18_left : Option (Grid 12) := box7225_12_gram18_leftRows.map Grid.ofRows
private theorem box7225_12_gram18_left_eq : splitChild? row7225Orientation.signs box7225_12_gram18_run0 0 0 0 5 (65527905112799) false = box7225_12_gram18_left := by decide +kernel

private def box7225_12_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_12_gram18_run0 0 0 0 5 (65527905112799) true).map Grid.toRows)
private def box7225_12_gram18_right : Option (Grid 12) := box7225_12_gram18_rightRows.map Grid.ofRows
private theorem box7225_12_gram18_right_eq : splitChild? row7225Orientation.signs box7225_12_gram18_run0 0 0 0 5 (65527905112799) true = box7225_12_gram18_right := by decide +kernel

private def box7225_12_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_12_gram18_left.bind (run row7225Orientation.signs 6 0x875353a17580875051305310))).map Grid.toRows)
private def box7225_12_gram19_run0 : Option (Grid 12) := box7225_12_gram19_run0Rows.map Grid.ofRows
private theorem box7225_12_gram19_run0_eq : (box7225_12_gram18_left.bind (run row7225Orientation.signs 6 0x875353a17580875051305310)) = box7225_12_gram19_run0 := by decide +kernel

private theorem box7225_12_gram19_run : box7225_12_gram18_left.bind (run row7225Orientation.signs 6 0x875353a17580875051305310) = box7225_12_gram19_run0 :=
  box7225_12_gram19_run0_eq

def box7225_12_gram19 : Tree 12 := .close 6 0x875353a17580875051305310
private theorem box7225_12_gram19_checked : box7225_12_gram19.checkToFrom row7225Orientation.signs (fun _ => false) box7225_12_gram18_left = true :=
  Tree.checkToFrom_close_eq box7225_12_gram19_run (by decide +kernel)

private def box7225_12_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_12_gram18_right.bind (run row7225Orientation.signs 7 0x3150518353414310405151305120))).map Grid.toRows)
private def box7225_12_gram20_run0 : Option (Grid 12) := box7225_12_gram20_run0Rows.map Grid.ofRows
private theorem box7225_12_gram20_run0_eq : (box7225_12_gram18_right.bind (run row7225Orientation.signs 7 0x3150518353414310405151305120)) = box7225_12_gram20_run0 := by decide +kernel

private theorem box7225_12_gram20_run : box7225_12_gram18_right.bind (run row7225Orientation.signs 7 0x3150518353414310405151305120) = box7225_12_gram20_run0 :=
  box7225_12_gram20_run0_eq

def box7225_12_gram20 : Tree 12 := .close 7 0x3150518353414310405151305120
private theorem box7225_12_gram20_checked : box7225_12_gram20.checkToFrom row7225Orientation.signs (fun _ => false) box7225_12_gram18_right = true :=
  Tree.checkToFrom_close_eq box7225_12_gram20_run (by decide +kernel)

def box7225_12_gram18 : Tree 12 := .split 8 0x403143a554a1a15375a1517075a351a3 0 5 (65527905112799) box7225_12_gram19 box7225_12_gram20
private theorem box7225_12_gram18_checked : box7225_12_gram18.checkToFrom row7225Orientation.signs (fun _ => false) box7225_12_gram17_left = true :=
  Tree.checkToFrom_split_eq box7225_12_gram18_run box7225_12_gram18_left_eq box7225_12_gram18_right_eq box7225_12_gram19_checked box7225_12_gram20_checked

private theorem box7225_12_gram21_run : box7225_12_gram17_right.bind (run row7225Orientation.signs 0 0x0) = box7225_12_gram17_right :=
  run_from_zero row7225Orientation.signs 0 box7225_12_gram17_right

private def box7225_12_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_12_gram17_right 0 0 0 5 (64665149757802) false).map Grid.toRows)
private def box7225_12_gram21_left : Option (Grid 12) := box7225_12_gram21_leftRows.map Grid.ofRows
private theorem box7225_12_gram21_left_eq : splitChild? row7225Orientation.signs box7225_12_gram17_right 0 0 0 5 (64665149757802) false = box7225_12_gram21_left := by decide +kernel

private def box7225_12_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_12_gram17_right 0 0 0 5 (64665149757802) true).map Grid.toRows)
private def box7225_12_gram21_right : Option (Grid 12) := box7225_12_gram21_rightRows.map Grid.ofRows
private theorem box7225_12_gram21_right_eq : splitChild? row7225Orientation.signs box7225_12_gram17_right 0 0 0 5 (64665149757802) true = box7225_12_gram21_right := by decide +kernel

private def box7225_12_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_12_gram21_left.bind (run row7225Orientation.signs 6 0x543054104310435140515130))).map Grid.toRows)
private def box7225_12_gram22_run0 : Option (Grid 12) := box7225_12_gram22_run0Rows.map Grid.ofRows
private theorem box7225_12_gram22_run0_eq : (box7225_12_gram21_left.bind (run row7225Orientation.signs 6 0x543054104310435140515130)) = box7225_12_gram22_run0 := by decide +kernel

private theorem box7225_12_gram22_run : box7225_12_gram21_left.bind (run row7225Orientation.signs 6 0x543054104310435140515130) = box7225_12_gram22_run0 :=
  box7225_12_gram22_run0_eq

def box7225_12_gram22 : Tree 12 := .close 6 0x543054104310435140515130
private theorem box7225_12_gram22_checked : box7225_12_gram22.checkToFrom row7225Orientation.signs (fun _ => false) box7225_12_gram21_left = true :=
  Tree.checkToFrom_close_eq box7225_12_gram22_run (by decide +kernel)

private theorem box7225_12_gram23_run : box7225_12_gram21_right.bind (run row7225Orientation.signs 0 0x0) = box7225_12_gram21_right :=
  run_from_zero row7225Orientation.signs 0 box7225_12_gram21_right

private def box7225_12_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_12_gram21_right 0 0 3 5 (-49338460039981) false).map Grid.toRows)
private def box7225_12_gram23_left : Option (Grid 12) := box7225_12_gram23_leftRows.map Grid.ofRows
private theorem box7225_12_gram23_left_eq : splitChild? row7225Orientation.signs box7225_12_gram21_right 0 0 3 5 (-49338460039981) false = box7225_12_gram23_left := by decide +kernel

private def box7225_12_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_12_gram21_right 0 0 3 5 (-49338460039981) true).map Grid.toRows)
private def box7225_12_gram23_right : Option (Grid 12) := box7225_12_gram23_rightRows.map Grid.ofRows
private theorem box7225_12_gram23_right_eq : splitChild? row7225Orientation.signs box7225_12_gram21_right 0 0 3 5 (-49338460039981) true = box7225_12_gram23_right := by decide +kernel

private def box7225_12_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_12_gram23_left.bind (run row7225Orientation.signs 4 0x3150513051835163))).map Grid.toRows)
private def box7225_12_gram24_run0 : Option (Grid 12) := box7225_12_gram24_run0Rows.map Grid.ofRows
private theorem box7225_12_gram24_run0_eq : (box7225_12_gram23_left.bind (run row7225Orientation.signs 4 0x3150513051835163)) = box7225_12_gram24_run0 := by decide +kernel

private theorem box7225_12_gram24_run : box7225_12_gram23_left.bind (run row7225Orientation.signs 4 0x3150513051835163) = box7225_12_gram24_run0 :=
  box7225_12_gram24_run0_eq

def box7225_12_gram24 : Tree 12 := .close 4 0x3150513051835163
private theorem box7225_12_gram24_checked : box7225_12_gram24.checkToFrom row7225Orientation.signs (fun _ => false) box7225_12_gram23_left = true :=
  Tree.checkToFrom_close_eq box7225_12_gram24_run (by decide +kernel)

private def box7225_12_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_12_gram23_right.bind (run row7225Orientation.signs 4 0x5341431040515130))).map Grid.toRows)
private def box7225_12_gram25_run0 : Option (Grid 12) := box7225_12_gram25_run0Rows.map Grid.ofRows
private theorem box7225_12_gram25_run0_eq : (box7225_12_gram23_right.bind (run row7225Orientation.signs 4 0x5341431040515130)) = box7225_12_gram25_run0 := by decide +kernel

private theorem box7225_12_gram25_run : box7225_12_gram23_right.bind (run row7225Orientation.signs 4 0x5341431040515130) = box7225_12_gram25_run0 :=
  box7225_12_gram25_run0_eq

def box7225_12_gram25 : Tree 12 := .close 4 0x5341431040515130
private theorem box7225_12_gram25_checked : box7225_12_gram25.checkToFrom row7225Orientation.signs (fun _ => false) box7225_12_gram23_right = true :=
  Tree.checkToFrom_close_eq box7225_12_gram25_run (by decide +kernel)

def box7225_12_gram23 : Tree 12 := .split 0 0x0 3 5 (-49338460039981) box7225_12_gram24 box7225_12_gram25
private theorem box7225_12_gram23_checked : box7225_12_gram23.checkToFrom row7225Orientation.signs (fun _ => false) box7225_12_gram21_right = true :=
  Tree.checkToFrom_split_eq box7225_12_gram23_run box7225_12_gram23_left_eq box7225_12_gram23_right_eq box7225_12_gram24_checked box7225_12_gram25_checked

def box7225_12_gram21 : Tree 12 := .split 0 0x0 0 5 (64665149757802) box7225_12_gram22 box7225_12_gram23
private theorem box7225_12_gram21_checked : box7225_12_gram21.checkToFrom row7225Orientation.signs (fun _ => false) box7225_12_gram17_right = true :=
  Tree.checkToFrom_split_eq box7225_12_gram21_run box7225_12_gram21_left_eq box7225_12_gram21_right_eq box7225_12_gram22_checked box7225_12_gram23_checked

def box7225_12_gram17 : Tree 12 := .split 1 0x5183 3 10 (-68424420833263) box7225_12_gram18 box7225_12_gram21
private theorem box7225_12_gram17_checked : box7225_12_gram17.checkToFrom row7225Orientation.signs (fun _ => false) box7225_12_gram5_right = true :=
  Tree.checkToFrom_split_eq box7225_12_gram17_run box7225_12_gram17_left_eq box7225_12_gram17_right_eq box7225_12_gram18_checked box7225_12_gram21_checked

def box7225_12_gram5 : Tree 12 := .split 0 0x0 3 5 (-72088758595504) box7225_12_gram6 box7225_12_gram17
theorem box7225_12_gram5_checked : box7225_12_gram5.checkToFrom row7225Orientation.signs (fun _ => false) box7225_12_gram4_left = true :=
  Tree.checkToFrom_split_eq box7225_12_gram5_run box7225_12_gram5_left_eq box7225_12_gram5_right_eq box7225_12_gram6_checked box7225_12_gram17_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
