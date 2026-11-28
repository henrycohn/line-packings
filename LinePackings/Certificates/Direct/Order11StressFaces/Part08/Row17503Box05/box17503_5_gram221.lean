module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box05.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box05.Bounds

/-! # Gram checks for row 17503 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_5_gram221_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram220_left.bind (run row17503Orientation.signs 2 0x75a8a285))).map Grid.toRows)
private def box17503_5_gram221_run0 : Option (Grid 11) := box17503_5_gram221_run0Rows.map Grid.ofRows
private theorem box17503_5_gram221_run0_eq : (box17503_5_gram220_left.bind (run row17503Orientation.signs 2 0x75a8a285)) = box17503_5_gram221_run0 := by decide +kernel

private theorem box17503_5_gram221_run : box17503_5_gram220_left.bind (run row17503Orientation.signs 2 0x75a8a285) = box17503_5_gram221_run0 :=
  box17503_5_gram221_run0_eq

private def box17503_5_gram221_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram221_run0 0 0 1 8 (172069478299726) false).map Grid.toRows)
private def box17503_5_gram221_left : Option (Grid 11) := box17503_5_gram221_leftRows.map Grid.ofRows
private theorem box17503_5_gram221_left_eq : splitChild? row17503Orientation.signs box17503_5_gram221_run0 0 0 1 8 (172069478299726) false = box17503_5_gram221_left := by decide +kernel

private def box17503_5_gram221_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram221_run0 0 0 1 8 (172069478299726) true).map Grid.toRows)
private def box17503_5_gram221_right : Option (Grid 11) := box17503_5_gram221_rightRows.map Grid.ofRows
private theorem box17503_5_gram221_right_eq : splitChild? row17503Orientation.signs box17503_5_gram221_run0 0 0 1 8 (172069478299726) true = box17503_5_gram221_right := by decide +kernel

private def box17503_5_gram222_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram221_left.bind (run row17503Orientation.signs 2 0x51a88031))).map Grid.toRows)
private def box17503_5_gram222_run0 : Option (Grid 11) := box17503_5_gram222_run0Rows.map Grid.ofRows
private theorem box17503_5_gram222_run0_eq : (box17503_5_gram221_left.bind (run row17503Orientation.signs 2 0x51a88031)) = box17503_5_gram222_run0 := by decide +kernel

private theorem box17503_5_gram222_run : box17503_5_gram221_left.bind (run row17503Orientation.signs 2 0x51a88031) = box17503_5_gram222_run0 :=
  box17503_5_gram222_run0_eq

private def box17503_5_gram222_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram222_run0 0 0 1 10 (81885787159368) false).map Grid.toRows)
private def box17503_5_gram222_left : Option (Grid 11) := box17503_5_gram222_leftRows.map Grid.ofRows
private theorem box17503_5_gram222_left_eq : splitChild? row17503Orientation.signs box17503_5_gram222_run0 0 0 1 10 (81885787159368) false = box17503_5_gram222_left := by decide +kernel

private def box17503_5_gram222_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram222_run0 0 0 1 10 (81885787159368) true).map Grid.toRows)
private def box17503_5_gram222_right : Option (Grid 11) := box17503_5_gram222_rightRows.map Grid.ofRows
private theorem box17503_5_gram222_right_eq : splitChild? row17503Orientation.signs box17503_5_gram222_run0 0 0 1 10 (81885787159368) true = box17503_5_gram222_right := by decide +kernel

private def box17503_5_gram223_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram222_left.bind (run row17503Orientation.signs 1 0x75a1))).map Grid.toRows)
private def box17503_5_gram223_run0 : Option (Grid 11) := box17503_5_gram223_run0Rows.map Grid.ofRows
private theorem box17503_5_gram223_run0_eq : (box17503_5_gram222_left.bind (run row17503Orientation.signs 1 0x75a1)) = box17503_5_gram223_run0 := by decide +kernel

private theorem box17503_5_gram223_run : box17503_5_gram222_left.bind (run row17503Orientation.signs 1 0x75a1) = box17503_5_gram223_run0 :=
  box17503_5_gram223_run0_eq

private def box17503_5_gram223_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram223_run0 0 0 8 10 (-132957403678016) false).map Grid.toRows)
private def box17503_5_gram223_left : Option (Grid 11) := box17503_5_gram223_leftRows.map Grid.ofRows
private theorem box17503_5_gram223_left_eq : splitChild? row17503Orientation.signs box17503_5_gram223_run0 0 0 8 10 (-132957403678016) false = box17503_5_gram223_left := by decide +kernel

private def box17503_5_gram223_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram223_run0 0 0 8 10 (-132957403678016) true).map Grid.toRows)
private def box17503_5_gram223_right : Option (Grid 11) := box17503_5_gram223_rightRows.map Grid.ofRows
private theorem box17503_5_gram223_right_eq : splitChild? row17503Orientation.signs box17503_5_gram223_run0 0 0 8 10 (-132957403678016) true = box17503_5_gram223_right := by decide +kernel

private def box17503_5_gram224_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram223_left.bind (run row17503Orientation.signs 6 0xa0414031438182a5a28584a1))).map Grid.toRows)
private def box17503_5_gram224_run0 : Option (Grid 11) := box17503_5_gram224_run0Rows.map Grid.ofRows
private theorem box17503_5_gram224_run0_eq : (box17503_5_gram223_left.bind (run row17503Orientation.signs 6 0xa0414031438182a5a28584a1)) = box17503_5_gram224_run0 := by decide +kernel

private theorem box17503_5_gram224_run : box17503_5_gram223_left.bind (run row17503Orientation.signs 6 0xa0414031438182a5a28584a1) = box17503_5_gram224_run0 :=
  box17503_5_gram224_run0_eq

private def box17503_5_gram224_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram224_run0 0 0 1 8 (159705755286427) false).map Grid.toRows)
private def box17503_5_gram224_left : Option (Grid 11) := box17503_5_gram224_leftRows.map Grid.ofRows
private theorem box17503_5_gram224_left_eq : splitChild? row17503Orientation.signs box17503_5_gram224_run0 0 0 1 8 (159705755286427) false = box17503_5_gram224_left := by decide +kernel

private def box17503_5_gram224_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram224_run0 0 0 1 8 (159705755286427) true).map Grid.toRows)
private def box17503_5_gram224_right : Option (Grid 11) := box17503_5_gram224_rightRows.map Grid.ofRows
private theorem box17503_5_gram224_right_eq : splitChild? row17503Orientation.signs box17503_5_gram224_run0 0 0 1 8 (159705755286427) true = box17503_5_gram224_right := by decide +kernel

private def box17503_5_gram225_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram224_left.bind (run row17503Orientation.signs 8 0x21a7729697a192a1a981a25121a051a85187918487a384a1a381a0818031))).map Grid.toRows)
private def box17503_5_gram225_run0 : Option (Grid 11) := box17503_5_gram225_run0Rows.map Grid.ofRows
private theorem box17503_5_gram225_run0_eq : (box17503_5_gram224_left.bind (run row17503Orientation.signs 8 0x21a7729697a192a1a981a25121a051a85187918487a384a1a381a0818031)) = box17503_5_gram225_run0 := by decide +kernel

private def box17503_5_gram225_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram225_run0.bind (run row17503Orientation.signs 7 0x21a7729697a192a1a981a25121a0))).map Grid.toRows)
private def box17503_5_gram225_run8 : Option (Grid 11) := box17503_5_gram225_run8Rows.map Grid.ofRows
private theorem box17503_5_gram225_run8_eq : (box17503_5_gram225_run0.bind (run row17503Orientation.signs 7 0x21a7729697a192a1a981a25121a0)) = box17503_5_gram225_run8 := by decide +kernel

private theorem box17503_5_gram225_run : box17503_5_gram224_left.bind (run row17503Orientation.signs 15 0x21a7729697a192a1a981a25121a051a85187918487a384a1a381a0818031) = box17503_5_gram225_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x21a7729697a192a1a981a25121a051a85187918487a384a1a381a0818031 box17503_5_gram225_run0_eq (box17503_5_gram225_run8_eq)

def box17503_5_gram225 : Tree 11 := .close 15 0x21a7729697a192a1a981a25121a051a85187918487a384a1a381a0818031
private theorem box17503_5_gram225_checked : box17503_5_gram225.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram224_left = true :=
  Tree.checkToFrom_close_eq box17503_5_gram225_run (by decide +kernel)

private def box17503_5_gram226_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram224_right.bind (run row17503Orientation.signs 8 0x70a2a09270929762905297a192a172a170a1a271a251a9802130321021a932a851a872969276a28571a4908497a174a192a172a190a17481a251a941904182a021a0512051a850a8918487a384a140a1a381a0818031))).map Grid.toRows)
private def box17503_5_gram226_run0 : Option (Grid 11) := box17503_5_gram226_run0Rows.map Grid.ofRows
private theorem box17503_5_gram226_run0_eq : (box17503_5_gram224_right.bind (run row17503Orientation.signs 8 0x70a2a09270929762905297a192a172a170a1a271a251a9802130321021a932a851a872969276a28571a4908497a174a192a172a190a17481a251a941904182a021a0512051a850a8918487a384a140a1a381a0818031)) = box17503_5_gram226_run0 := by decide +kernel

private def box17503_5_gram226_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram226_run0.bind (run row17503Orientation.signs 8 0x70a2a09270929762905297a192a172a170a1a271a251a9802130321021a932a851a872969276a28571a4908497a174a192a172a190a17481a251a941904182a021a0512051a8))).map Grid.toRows)
private def box17503_5_gram226_run8 : Option (Grid 11) := box17503_5_gram226_run8Rows.map Grid.ofRows
private theorem box17503_5_gram226_run8_eq : (box17503_5_gram226_run0.bind (run row17503Orientation.signs 8 0x70a2a09270929762905297a192a172a170a1a271a251a9802130321021a932a851a872969276a28571a4908497a174a192a172a190a17481a251a941904182a021a0512051a8)) = box17503_5_gram226_run8 := by decide +kernel

private def box17503_5_gram226_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram226_run8.bind (run row17503Orientation.signs 8 0x70a2a09270929762905297a192a172a170a1a271a251a9802130321021a932a851a872969276a28571a4908497a174a192a172a190a1))).map Grid.toRows)
private def box17503_5_gram226_run16 : Option (Grid 11) := box17503_5_gram226_run16Rows.map Grid.ofRows
private theorem box17503_5_gram226_run16_eq : (box17503_5_gram226_run8.bind (run row17503Orientation.signs 8 0x70a2a09270929762905297a192a172a170a1a271a251a9802130321021a932a851a872969276a28571a4908497a174a192a172a190a1)) = box17503_5_gram226_run16 := by decide +kernel

private def box17503_5_gram226_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram226_run16.bind (run row17503Orientation.signs 8 0x70a2a09270929762905297a192a172a170a1a271a251a9802130321021a932a851a872969276))).map Grid.toRows)
private def box17503_5_gram226_run24 : Option (Grid 11) := box17503_5_gram226_run24Rows.map Grid.ofRows
private theorem box17503_5_gram226_run24_eq : (box17503_5_gram226_run16.bind (run row17503Orientation.signs 8 0x70a2a09270929762905297a192a172a170a1a271a251a9802130321021a932a851a872969276)) = box17503_5_gram226_run24 := by decide +kernel

private def box17503_5_gram226_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram226_run24.bind (run row17503Orientation.signs 8 0x70a2a09270929762905297a192a172a170a1a271a251))).map Grid.toRows)
private def box17503_5_gram226_run32 : Option (Grid 11) := box17503_5_gram226_run32Rows.map Grid.ofRows
private theorem box17503_5_gram226_run32_eq : (box17503_5_gram226_run24.bind (run row17503Orientation.signs 8 0x70a2a09270929762905297a192a172a170a1a271a251)) = box17503_5_gram226_run32 := by decide +kernel

private def box17503_5_gram226_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram226_run32.bind (run row17503Orientation.signs 3 0x70a2a0927092))).map Grid.toRows)
private def box17503_5_gram226_run40 : Option (Grid 11) := box17503_5_gram226_run40Rows.map Grid.ofRows
private theorem box17503_5_gram226_run40_eq : (box17503_5_gram226_run32.bind (run row17503Orientation.signs 3 0x70a2a0927092)) = box17503_5_gram226_run40 := by decide +kernel

private theorem box17503_5_gram226_run : box17503_5_gram224_right.bind (run row17503Orientation.signs 43 0x70a2a09270929762905297a192a172a170a1a271a251a9802130321021a932a851a872969276a28571a4908497a174a192a172a190a17481a251a941904182a021a0512051a850a8918487a384a140a1a381a0818031) = box17503_5_gram226_run40 :=
  run_from_eq row17503Orientation.signs 8 35 0x70a2a09270929762905297a192a172a170a1a271a251a9802130321021a932a851a872969276a28571a4908497a174a192a172a190a17481a251a941904182a021a0512051a850a8918487a384a140a1a381a0818031 box17503_5_gram226_run0_eq (run_from_eq row17503Orientation.signs 8 27 0x70a2a09270929762905297a192a172a170a1a271a251a9802130321021a932a851a872969276a28571a4908497a174a192a172a190a17481a251a941904182a021a0512051a8 box17503_5_gram226_run8_eq (run_from_eq row17503Orientation.signs 8 19 0x70a2a09270929762905297a192a172a170a1a271a251a9802130321021a932a851a872969276a28571a4908497a174a192a172a190a1 box17503_5_gram226_run16_eq (run_from_eq row17503Orientation.signs 8 11 0x70a2a09270929762905297a192a172a170a1a271a251a9802130321021a932a851a872969276 box17503_5_gram226_run24_eq (run_from_eq row17503Orientation.signs 8 3 0x70a2a09270929762905297a192a172a170a1a271a251 box17503_5_gram226_run32_eq (box17503_5_gram226_run40_eq)))))

def box17503_5_gram226 : Tree 11 := .close 43 0x70a2a09270929762905297a192a172a170a1a271a251a9802130321021a932a851a872969276a28571a4908497a174a192a172a190a17481a251a941904182a021a0512051a850a8918487a384a140a1a381a0818031
private theorem box17503_5_gram226_checked : box17503_5_gram226.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram224_right = true :=
  Tree.checkToFrom_close_eq box17503_5_gram226_run (by decide +kernel)

def box17503_5_gram224 : Tree 11 := .split 6 0xa0414031438182a5a28584a1 1 8 (159705755286427) box17503_5_gram225 box17503_5_gram226
private theorem box17503_5_gram224_checked : box17503_5_gram224.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram223_left = true :=
  Tree.checkToFrom_split_eq box17503_5_gram224_run box17503_5_gram224_left_eq box17503_5_gram224_right_eq box17503_5_gram225_checked box17503_5_gram226_checked

private def box17503_5_gram227_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram223_right.bind (run row17503Orientation.signs 8 0x312032942194924391a292a142a121a042989276a28597a474a174517251425182a021a082a5a985954375a154a1a25151a8938451834381a081a03153a884a1a381))).map Grid.toRows)
private def box17503_5_gram227_run0 : Option (Grid 11) := box17503_5_gram227_run0Rows.map Grid.ofRows
private theorem box17503_5_gram227_run0_eq : (box17503_5_gram223_right.bind (run row17503Orientation.signs 8 0x312032942194924391a292a142a121a042989276a28597a474a174517251425182a021a082a5a985954375a154a1a25151a8938451834381a081a03153a884a1a381)) = box17503_5_gram227_run0 := by decide +kernel

private def box17503_5_gram227_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram227_run0.bind (run row17503Orientation.signs 8 0x312032942194924391a292a142a121a042989276a28597a474a174517251425182a021a082a5a985954375a154a1a25151a8))).map Grid.toRows)
private def box17503_5_gram227_run8 : Option (Grid 11) := box17503_5_gram227_run8Rows.map Grid.ofRows
private theorem box17503_5_gram227_run8_eq : (box17503_5_gram227_run0.bind (run row17503Orientation.signs 8 0x312032942194924391a292a142a121a042989276a28597a474a174517251425182a021a082a5a985954375a154a1a25151a8)) = box17503_5_gram227_run8 := by decide +kernel

private def box17503_5_gram227_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram227_run8.bind (run row17503Orientation.signs 8 0x312032942194924391a292a142a121a042989276a28597a474a174517251425182a0))).map Grid.toRows)
private def box17503_5_gram227_run16 : Option (Grid 11) := box17503_5_gram227_run16Rows.map Grid.ofRows
private theorem box17503_5_gram227_run16_eq : (box17503_5_gram227_run8.bind (run row17503Orientation.signs 8 0x312032942194924391a292a142a121a042989276a28597a474a174517251425182a0)) = box17503_5_gram227_run16 := by decide +kernel

private def box17503_5_gram227_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram227_run16.bind (run row17503Orientation.signs 8 0x312032942194924391a292a142a121a04298))).map Grid.toRows)
private def box17503_5_gram227_run24 : Option (Grid 11) := box17503_5_gram227_run24Rows.map Grid.ofRows
private theorem box17503_5_gram227_run24_eq : (box17503_5_gram227_run16.bind (run row17503Orientation.signs 8 0x312032942194924391a292a142a121a04298)) = box17503_5_gram227_run24 := by decide +kernel

private def box17503_5_gram227_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram227_run24.bind (run row17503Orientation.signs 1 0x3120))).map Grid.toRows)
private def box17503_5_gram227_run32 : Option (Grid 11) := box17503_5_gram227_run32Rows.map Grid.ofRows
private theorem box17503_5_gram227_run32_eq : (box17503_5_gram227_run24.bind (run row17503Orientation.signs 1 0x3120)) = box17503_5_gram227_run32 := by decide +kernel

private theorem box17503_5_gram227_run : box17503_5_gram223_right.bind (run row17503Orientation.signs 33 0x312032942194924391a292a142a121a042989276a28597a474a174517251425182a021a082a5a985954375a154a1a25151a8938451834381a081a03153a884a1a381) = box17503_5_gram227_run32 :=
  run_from_eq row17503Orientation.signs 8 25 0x312032942194924391a292a142a121a042989276a28597a474a174517251425182a021a082a5a985954375a154a1a25151a8938451834381a081a03153a884a1a381 box17503_5_gram227_run0_eq (run_from_eq row17503Orientation.signs 8 17 0x312032942194924391a292a142a121a042989276a28597a474a174517251425182a021a082a5a985954375a154a1a25151a8 box17503_5_gram227_run8_eq (run_from_eq row17503Orientation.signs 8 9 0x312032942194924391a292a142a121a042989276a28597a474a174517251425182a0 box17503_5_gram227_run16_eq (run_from_eq row17503Orientation.signs 8 1 0x312032942194924391a292a142a121a04298 box17503_5_gram227_run24_eq (box17503_5_gram227_run32_eq))))

def box17503_5_gram227 : Tree 11 := .close 33 0x312032942194924391a292a142a121a042989276a28597a474a174517251425182a021a082a5a985954375a154a1a25151a8938451834381a081a03153a884a1a381
private theorem box17503_5_gram227_checked : box17503_5_gram227.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram223_right = true :=
  Tree.checkToFrom_close_eq box17503_5_gram227_run (by decide +kernel)

def box17503_5_gram223 : Tree 11 := .split 1 0x75a1 8 10 (-132957403678016) box17503_5_gram224 box17503_5_gram227
private theorem box17503_5_gram223_checked : box17503_5_gram223.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram222_left = true :=
  Tree.checkToFrom_split_eq box17503_5_gram223_run box17503_5_gram223_left_eq box17503_5_gram223_right_eq box17503_5_gram224_checked box17503_5_gram227_checked

private def box17503_5_gram228_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram222_right.bind (run row17503Orientation.signs 4 0x4031438191a451a4))).map Grid.toRows)
private def box17503_5_gram228_run0 : Option (Grid 11) := box17503_5_gram228_run0Rows.map Grid.ofRows
private theorem box17503_5_gram228_run0_eq : (box17503_5_gram222_right.bind (run row17503Orientation.signs 4 0x4031438191a451a4)) = box17503_5_gram228_run0 := by decide +kernel

private theorem box17503_5_gram228_run : box17503_5_gram222_right.bind (run row17503Orientation.signs 4 0x4031438191a451a4) = box17503_5_gram228_run0 :=
  box17503_5_gram228_run0_eq

private def box17503_5_gram228_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram228_run0 0 0 8 10 (-132957403678016) false).map Grid.toRows)
private def box17503_5_gram228_left : Option (Grid 11) := box17503_5_gram228_leftRows.map Grid.ofRows
private theorem box17503_5_gram228_left_eq : splitChild? row17503Orientation.signs box17503_5_gram228_run0 0 0 8 10 (-132957403678016) false = box17503_5_gram228_left := by decide +kernel

private def box17503_5_gram228_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram228_run0 0 0 8 10 (-132957403678016) true).map Grid.toRows)
private def box17503_5_gram228_right : Option (Grid 11) := box17503_5_gram228_rightRows.map Grid.ofRows
private theorem box17503_5_gram228_right_eq : splitChild? row17503Orientation.signs box17503_5_gram228_run0 0 0 8 10 (-132957403678016) true = box17503_5_gram228_right := by decide +kernel

private def box17503_5_gram229_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram228_left.bind (run row17503Orientation.signs 8 0xa341a04140319083504354a193814381a94153a891a851a882a5a28584a1))).map Grid.toRows)
private def box17503_5_gram229_run0 : Option (Grid 11) := box17503_5_gram229_run0Rows.map Grid.ofRows
private theorem box17503_5_gram229_run0_eq : (box17503_5_gram228_left.bind (run row17503Orientation.signs 8 0xa341a04140319083504354a193814381a94153a891a851a882a5a28584a1)) = box17503_5_gram229_run0 := by decide +kernel

private def box17503_5_gram229_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram229_run0.bind (run row17503Orientation.signs 7 0xa341a04140319083504354a19381))).map Grid.toRows)
private def box17503_5_gram229_run8 : Option (Grid 11) := box17503_5_gram229_run8Rows.map Grid.ofRows
private theorem box17503_5_gram229_run8_eq : (box17503_5_gram229_run0.bind (run row17503Orientation.signs 7 0xa341a04140319083504354a19381)) = box17503_5_gram229_run8 := by decide +kernel

private theorem box17503_5_gram229_run : box17503_5_gram228_left.bind (run row17503Orientation.signs 15 0xa341a04140319083504354a193814381a94153a891a851a882a5a28584a1) = box17503_5_gram229_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0xa341a04140319083504354a193814381a94153a891a851a882a5a28584a1 box17503_5_gram229_run0_eq (box17503_5_gram229_run8_eq)

private def box17503_5_gram229_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram229_run8 0 0 1 8 (159705755286427) false).map Grid.toRows)
private def box17503_5_gram229_left : Option (Grid 11) := box17503_5_gram229_leftRows.map Grid.ofRows
private theorem box17503_5_gram229_left_eq : splitChild? row17503Orientation.signs box17503_5_gram229_run8 0 0 1 8 (159705755286427) false = box17503_5_gram229_left := by decide +kernel

private def box17503_5_gram229_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram229_run8 0 0 1 8 (159705755286427) true).map Grid.toRows)
private def box17503_5_gram229_right : Option (Grid 11) := box17503_5_gram229_rightRows.map Grid.ofRows
private theorem box17503_5_gram229_right_eq : splitChild? row17503Orientation.signs box17503_5_gram229_run8 0 0 1 8 (159705755286427) true = box17503_5_gram229_right := by decide +kernel

private def box17503_5_gram230_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram229_left.bind (run row17503Orientation.signs 8 0x809490a2905292a1a271213032a87296927672a5a28597a175a192a1a25182a021a0a980512050a89184908484a190a140a1a381a0818031))).map Grid.toRows)
private def box17503_5_gram230_run0 : Option (Grid 11) := box17503_5_gram230_run0Rows.map Grid.ofRows
private theorem box17503_5_gram230_run0_eq : (box17503_5_gram229_left.bind (run row17503Orientation.signs 8 0x809490a2905292a1a271213032a87296927672a5a28597a175a192a1a25182a021a0a980512050a89184908484a190a140a1a381a0818031)) = box17503_5_gram230_run0 := by decide +kernel

private def box17503_5_gram230_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram230_run0.bind (run row17503Orientation.signs 8 0x809490a2905292a1a271213032a87296927672a5a28597a175a192a1a25182a021a0a980512050a8))).map Grid.toRows)
private def box17503_5_gram230_run8 : Option (Grid 11) := box17503_5_gram230_run8Rows.map Grid.ofRows
private theorem box17503_5_gram230_run8_eq : (box17503_5_gram230_run0.bind (run row17503Orientation.signs 8 0x809490a2905292a1a271213032a87296927672a5a28597a175a192a1a25182a021a0a980512050a8)) = box17503_5_gram230_run8 := by decide +kernel

private def box17503_5_gram230_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram230_run8.bind (run row17503Orientation.signs 8 0x809490a2905292a1a271213032a87296927672a5a28597a1))).map Grid.toRows)
private def box17503_5_gram230_run16 : Option (Grid 11) := box17503_5_gram230_run16Rows.map Grid.ofRows
private theorem box17503_5_gram230_run16_eq : (box17503_5_gram230_run8.bind (run row17503Orientation.signs 8 0x809490a2905292a1a271213032a87296927672a5a28597a1)) = box17503_5_gram230_run16 := by decide +kernel

private def box17503_5_gram230_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram230_run16.bind (run row17503Orientation.signs 4 0x809490a2905292a1))).map Grid.toRows)
private def box17503_5_gram230_run24 : Option (Grid 11) := box17503_5_gram230_run24Rows.map Grid.ofRows
private theorem box17503_5_gram230_run24_eq : (box17503_5_gram230_run16.bind (run row17503Orientation.signs 4 0x809490a2905292a1)) = box17503_5_gram230_run24 := by decide +kernel

private theorem box17503_5_gram230_run : box17503_5_gram229_left.bind (run row17503Orientation.signs 28 0x809490a2905292a1a271213032a87296927672a5a28597a175a192a1a25182a021a0a980512050a89184908484a190a140a1a381a0818031) = box17503_5_gram230_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0x809490a2905292a1a271213032a87296927672a5a28597a175a192a1a25182a021a0a980512050a89184908484a190a140a1a381a0818031 box17503_5_gram230_run0_eq (run_from_eq row17503Orientation.signs 8 12 0x809490a2905292a1a271213032a87296927672a5a28597a175a192a1a25182a021a0a980512050a8 box17503_5_gram230_run8_eq (run_from_eq row17503Orientation.signs 8 4 0x809490a2905292a1a271213032a87296927672a5a28597a1 box17503_5_gram230_run16_eq (box17503_5_gram230_run24_eq)))

def box17503_5_gram230 : Tree 11 := .close 28 0x809490a2905292a1a271213032a87296927672a5a28597a175a192a1a25182a021a0a980512050a89184908484a190a140a1a381a0818031
private theorem box17503_5_gram230_checked : box17503_5_gram230.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram229_left = true :=
  Tree.checkToFrom_close_eq box17503_5_gram230_run (by decide +kernel)

private def box17503_5_gram231_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram229_right.bind (run row17503Orientation.signs 8 0x312021a932a89276a2517251213032a875a1a25121a051a85198954397a154a1a38193814381a941a341a0414031512053a891a851a850a884a1a3814381a08184318031))).map Grid.toRows)
private def box17503_5_gram231_run0 : Option (Grid 11) := box17503_5_gram231_run0Rows.map Grid.ofRows
private theorem box17503_5_gram231_run0_eq : (box17503_5_gram229_right.bind (run row17503Orientation.signs 8 0x312021a932a89276a2517251213032a875a1a25121a051a85198954397a154a1a38193814381a941a341a0414031512053a891a851a850a884a1a3814381a08184318031)) = box17503_5_gram231_run0 := by decide +kernel

private def box17503_5_gram231_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram231_run0.bind (run row17503Orientation.signs 8 0x312021a932a89276a2517251213032a875a1a25121a051a85198954397a154a1a38193814381a941a341a0414031512053a891a8))).map Grid.toRows)
private def box17503_5_gram231_run8 : Option (Grid 11) := box17503_5_gram231_run8Rows.map Grid.ofRows
private theorem box17503_5_gram231_run8_eq : (box17503_5_gram231_run0.bind (run row17503Orientation.signs 8 0x312021a932a89276a2517251213032a875a1a25121a051a85198954397a154a1a38193814381a941a341a0414031512053a891a8)) = box17503_5_gram231_run8 := by decide +kernel

private def box17503_5_gram231_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram231_run8.bind (run row17503Orientation.signs 8 0x312021a932a89276a2517251213032a875a1a25121a051a85198954397a154a1a3819381))).map Grid.toRows)
private def box17503_5_gram231_run16 : Option (Grid 11) := box17503_5_gram231_run16Rows.map Grid.ofRows
private theorem box17503_5_gram231_run16_eq : (box17503_5_gram231_run8.bind (run row17503Orientation.signs 8 0x312021a932a89276a2517251213032a875a1a25121a051a85198954397a154a1a3819381)) = box17503_5_gram231_run16 := by decide +kernel

private def box17503_5_gram231_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram231_run16.bind (run row17503Orientation.signs 8 0x312021a932a89276a2517251213032a875a1a251))).map Grid.toRows)
private def box17503_5_gram231_run24 : Option (Grid 11) := box17503_5_gram231_run24Rows.map Grid.ofRows
private theorem box17503_5_gram231_run24_eq : (box17503_5_gram231_run16.bind (run row17503Orientation.signs 8 0x312021a932a89276a2517251213032a875a1a251)) = box17503_5_gram231_run24 := by decide +kernel

private def box17503_5_gram231_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram231_run24.bind (run row17503Orientation.signs 2 0x312021a9))).map Grid.toRows)
private def box17503_5_gram231_run32 : Option (Grid 11) := box17503_5_gram231_run32Rows.map Grid.ofRows
private theorem box17503_5_gram231_run32_eq : (box17503_5_gram231_run24.bind (run row17503Orientation.signs 2 0x312021a9)) = box17503_5_gram231_run32 := by decide +kernel

private theorem box17503_5_gram231_run : box17503_5_gram229_right.bind (run row17503Orientation.signs 34 0x312021a932a89276a2517251213032a875a1a25121a051a85198954397a154a1a38193814381a941a341a0414031512053a891a851a850a884a1a3814381a08184318031) = box17503_5_gram231_run32 :=
  run_from_eq row17503Orientation.signs 8 26 0x312021a932a89276a2517251213032a875a1a25121a051a85198954397a154a1a38193814381a941a341a0414031512053a891a851a850a884a1a3814381a08184318031 box17503_5_gram231_run0_eq (run_from_eq row17503Orientation.signs 8 18 0x312021a932a89276a2517251213032a875a1a25121a051a85198954397a154a1a38193814381a941a341a0414031512053a891a8 box17503_5_gram231_run8_eq (run_from_eq row17503Orientation.signs 8 10 0x312021a932a89276a2517251213032a875a1a25121a051a85198954397a154a1a3819381 box17503_5_gram231_run16_eq (run_from_eq row17503Orientation.signs 8 2 0x312021a932a89276a2517251213032a875a1a251 box17503_5_gram231_run24_eq (box17503_5_gram231_run32_eq))))

def box17503_5_gram231 : Tree 11 := .close 34 0x312021a932a89276a2517251213032a875a1a25121a051a85198954397a154a1a38193814381a941a341a0414031512053a891a851a850a884a1a3814381a08184318031
private theorem box17503_5_gram231_checked : box17503_5_gram231.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram229_right = true :=
  Tree.checkToFrom_close_eq box17503_5_gram231_run (by decide +kernel)

def box17503_5_gram229 : Tree 11 := .split 15 0xa341a04140319083504354a193814381a94153a891a851a882a5a28584a1 1 8 (159705755286427) box17503_5_gram230 box17503_5_gram231
private theorem box17503_5_gram229_checked : box17503_5_gram229.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram228_left = true :=
  Tree.checkToFrom_split_eq box17503_5_gram229_run box17503_5_gram229_left_eq box17503_5_gram229_right_eq box17503_5_gram230_checked box17503_5_gram231_checked

private def box17503_5_gram232_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram228_right.bind (run row17503Orientation.signs 2 0xa031a381))).map Grid.toRows)
private def box17503_5_gram232_run0 : Option (Grid 11) := box17503_5_gram232_run0Rows.map Grid.ofRows
private theorem box17503_5_gram232_run0_eq : (box17503_5_gram228_right.bind (run row17503Orientation.signs 2 0xa031a381)) = box17503_5_gram232_run0 := by decide +kernel

private theorem box17503_5_gram232_run : box17503_5_gram228_right.bind (run row17503Orientation.signs 2 0xa031a381) = box17503_5_gram232_run0 :=
  box17503_5_gram232_run0_eq

private def box17503_5_gram232_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram232_run0 0 0 1 8 (159705755286427) false).map Grid.toRows)
private def box17503_5_gram232_left : Option (Grid 11) := box17503_5_gram232_leftRows.map Grid.ofRows
private theorem box17503_5_gram232_left_eq : splitChild? row17503Orientation.signs box17503_5_gram232_run0 0 0 1 8 (159705755286427) false = box17503_5_gram232_left := by decide +kernel

private def box17503_5_gram232_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram232_run0 0 0 1 8 (159705755286427) true).map Grid.toRows)
private def box17503_5_gram232_right : Option (Grid 11) := box17503_5_gram232_rightRows.map Grid.ofRows
private theorem box17503_5_gram232_right_eq : splitChild? row17503Orientation.signs box17503_5_gram232_run0 0 0 1 8 (159705755286427) true = box17503_5_gram232_right := by decide +kernel

private def box17503_5_gram233_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram232_left.bind (run row17503Orientation.signs 8 0x21a77296a28597a192a1a251a94182a0215051a850a8918484a1a0818031))).map Grid.toRows)
private def box17503_5_gram233_run0 : Option (Grid 11) := box17503_5_gram233_run0Rows.map Grid.ofRows
private theorem box17503_5_gram233_run0_eq : (box17503_5_gram232_left.bind (run row17503Orientation.signs 8 0x21a77296a28597a192a1a251a94182a0215051a850a8918484a1a0818031)) = box17503_5_gram233_run0 := by decide +kernel

private def box17503_5_gram233_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram233_run0.bind (run row17503Orientation.signs 7 0x21a77296a28597a192a1a251a941))).map Grid.toRows)
private def box17503_5_gram233_run8 : Option (Grid 11) := box17503_5_gram233_run8Rows.map Grid.ofRows
private theorem box17503_5_gram233_run8_eq : (box17503_5_gram233_run0.bind (run row17503Orientation.signs 7 0x21a77296a28597a192a1a251a941)) = box17503_5_gram233_run8 := by decide +kernel

private theorem box17503_5_gram233_run : box17503_5_gram232_left.bind (run row17503Orientation.signs 15 0x21a77296a28597a192a1a251a94182a0215051a850a8918484a1a0818031) = box17503_5_gram233_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x21a77296a28597a192a1a251a94182a0215051a850a8918484a1a0818031 box17503_5_gram233_run0_eq (box17503_5_gram233_run8_eq)

def box17503_5_gram233 : Tree 11 := .close 15 0x21a77296a28597a192a1a251a94182a0215051a850a8918484a1a0818031
private theorem box17503_5_gram233_checked : box17503_5_gram233.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram232_left = true :=
  Tree.checkToFrom_close_eq box17503_5_gram233_run (by decide +kernel)

private def box17503_5_gram234_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram232_right.bind (run row17503Orientation.signs 8 0x7296927697a192a172a1a25121a0a98051a85198a28571a49084954354a190a1748193814381904182a053a891a851a8918487a384a140a1a981a381a0818031))).map Grid.toRows)
private def box17503_5_gram234_run0 : Option (Grid 11) := box17503_5_gram234_run0Rows.map Grid.ofRows
private theorem box17503_5_gram234_run0_eq : (box17503_5_gram232_right.bind (run row17503Orientation.signs 8 0x7296927697a192a172a1a25121a0a98051a85198a28571a49084954354a190a1748193814381904182a053a891a851a8918487a384a140a1a981a381a0818031)) = box17503_5_gram234_run0 := by decide +kernel

private def box17503_5_gram234_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram234_run0.bind (run row17503Orientation.signs 8 0x7296927697a192a172a1a25121a0a98051a85198a28571a49084954354a190a1748193814381904182a053a891a851a8))).map Grid.toRows)
private def box17503_5_gram234_run8 : Option (Grid 11) := box17503_5_gram234_run8Rows.map Grid.ofRows
private theorem box17503_5_gram234_run8_eq : (box17503_5_gram234_run0.bind (run row17503Orientation.signs 8 0x7296927697a192a172a1a25121a0a98051a85198a28571a49084954354a190a1748193814381904182a053a891a851a8)) = box17503_5_gram234_run8 := by decide +kernel

private def box17503_5_gram234_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram234_run8.bind (run row17503Orientation.signs 8 0x7296927697a192a172a1a25121a0a98051a85198a28571a49084954354a190a1))).map Grid.toRows)
private def box17503_5_gram234_run16 : Option (Grid 11) := box17503_5_gram234_run16Rows.map Grid.ofRows
private theorem box17503_5_gram234_run16_eq : (box17503_5_gram234_run8.bind (run row17503Orientation.signs 8 0x7296927697a192a172a1a25121a0a98051a85198a28571a49084954354a190a1)) = box17503_5_gram234_run16 := by decide +kernel

private def box17503_5_gram234_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram234_run16.bind (run row17503Orientation.signs 8 0x7296927697a192a172a1a25121a0a980))).map Grid.toRows)
private def box17503_5_gram234_run24 : Option (Grid 11) := box17503_5_gram234_run24Rows.map Grid.ofRows
private theorem box17503_5_gram234_run24_eq : (box17503_5_gram234_run16.bind (run row17503Orientation.signs 8 0x7296927697a192a172a1a25121a0a980)) = box17503_5_gram234_run24 := by decide +kernel

private theorem box17503_5_gram234_run : box17503_5_gram232_right.bind (run row17503Orientation.signs 32 0x7296927697a192a172a1a25121a0a98051a85198a28571a49084954354a190a1748193814381904182a053a891a851a8918487a384a140a1a981a381a0818031) = box17503_5_gram234_run24 :=
  run_from_eq row17503Orientation.signs 8 24 0x7296927697a192a172a1a25121a0a98051a85198a28571a49084954354a190a1748193814381904182a053a891a851a8918487a384a140a1a981a381a0818031 box17503_5_gram234_run0_eq (run_from_eq row17503Orientation.signs 8 16 0x7296927697a192a172a1a25121a0a98051a85198a28571a49084954354a190a1748193814381904182a053a891a851a8 box17503_5_gram234_run8_eq (run_from_eq row17503Orientation.signs 8 8 0x7296927697a192a172a1a25121a0a98051a85198a28571a49084954354a190a1 box17503_5_gram234_run16_eq (box17503_5_gram234_run24_eq)))

def box17503_5_gram234 : Tree 11 := .close 32 0x7296927697a192a172a1a25121a0a98051a85198a28571a49084954354a190a1748193814381904182a053a891a851a8918487a384a140a1a981a381a0818031
private theorem box17503_5_gram234_checked : box17503_5_gram234.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram232_right = true :=
  Tree.checkToFrom_close_eq box17503_5_gram234_run (by decide +kernel)

def box17503_5_gram232 : Tree 11 := .split 2 0xa031a381 1 8 (159705755286427) box17503_5_gram233 box17503_5_gram234
private theorem box17503_5_gram232_checked : box17503_5_gram232.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram228_right = true :=
  Tree.checkToFrom_split_eq box17503_5_gram232_run box17503_5_gram232_left_eq box17503_5_gram232_right_eq box17503_5_gram233_checked box17503_5_gram234_checked

def box17503_5_gram228 : Tree 11 := .split 4 0x4031438191a451a4 8 10 (-132957403678016) box17503_5_gram229 box17503_5_gram232
private theorem box17503_5_gram228_checked : box17503_5_gram228.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram222_right = true :=
  Tree.checkToFrom_split_eq box17503_5_gram228_run box17503_5_gram228_left_eq box17503_5_gram228_right_eq box17503_5_gram229_checked box17503_5_gram232_checked

def box17503_5_gram222 : Tree 11 := .split 2 0x51a88031 1 10 (81885787159368) box17503_5_gram223 box17503_5_gram228
private theorem box17503_5_gram222_checked : box17503_5_gram222.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram221_left = true :=
  Tree.checkToFrom_split_eq box17503_5_gram222_run box17503_5_gram222_left_eq box17503_5_gram222_right_eq box17503_5_gram223_checked box17503_5_gram228_checked

private def box17503_5_gram235_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram221_right.bind (run row17503Orientation.signs 1 0x8431))).map Grid.toRows)
private def box17503_5_gram235_run0 : Option (Grid 11) := box17503_5_gram235_run0Rows.map Grid.ofRows
private theorem box17503_5_gram235_run0_eq : (box17503_5_gram221_right.bind (run row17503Orientation.signs 1 0x8431)) = box17503_5_gram235_run0 := by decide +kernel

private theorem box17503_5_gram235_run : box17503_5_gram221_right.bind (run row17503Orientation.signs 1 0x8431) = box17503_5_gram235_run0 :=
  box17503_5_gram235_run0_eq

private def box17503_5_gram235_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram235_run0 0 0 1 10 (81885787159368) false).map Grid.toRows)
private def box17503_5_gram235_left : Option (Grid 11) := box17503_5_gram235_leftRows.map Grid.ofRows
private theorem box17503_5_gram235_left_eq : splitChild? row17503Orientation.signs box17503_5_gram235_run0 0 0 1 10 (81885787159368) false = box17503_5_gram235_left := by decide +kernel

private def box17503_5_gram235_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram235_run0 0 0 1 10 (81885787159368) true).map Grid.toRows)
private def box17503_5_gram235_right : Option (Grid 11) := box17503_5_gram235_rightRows.map Grid.ofRows
private theorem box17503_5_gram235_right_eq : splitChild? row17503Orientation.signs box17503_5_gram235_run0 0 0 1 10 (81885787159368) true = box17503_5_gram235_right := by decide +kernel

private def box17503_5_gram236_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram235_left.bind (run row17503Orientation.signs 4 0xa0414031438184a1))).map Grid.toRows)
private def box17503_5_gram236_run0 : Option (Grid 11) := box17503_5_gram236_run0Rows.map Grid.ofRows
private theorem box17503_5_gram236_run0_eq : (box17503_5_gram235_left.bind (run row17503Orientation.signs 4 0xa0414031438184a1)) = box17503_5_gram236_run0 := by decide +kernel

private theorem box17503_5_gram236_run : box17503_5_gram235_left.bind (run row17503Orientation.signs 4 0xa0414031438184a1) = box17503_5_gram236_run0 :=
  box17503_5_gram236_run0_eq

private def box17503_5_gram236_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram236_run0 0 0 8 10 (-132957403678016) false).map Grid.toRows)
private def box17503_5_gram236_left : Option (Grid 11) := box17503_5_gram236_leftRows.map Grid.ofRows
private theorem box17503_5_gram236_left_eq : splitChild? row17503Orientation.signs box17503_5_gram236_run0 0 0 8 10 (-132957403678016) false = box17503_5_gram236_left := by decide +kernel

private def box17503_5_gram236_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram236_run0 0 0 8 10 (-132957403678016) true).map Grid.toRows)
private def box17503_5_gram236_right : Option (Grid 11) := box17503_5_gram236_rightRows.map Grid.ofRows
private theorem box17503_5_gram236_right_eq : splitChild? row17503Orientation.signs box17503_5_gram236_run0 0 0 8 10 (-132957403678016) true = box17503_5_gram236_right := by decide +kernel

private def box17503_5_gram237_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram236_left.bind (run row17503Orientation.signs 8 0x21a77296a28592a182312130321032a882a5a27121a0a3107296a08292a1a271729682a592a1a271729692a121a0a341a041403197a14381a94191a8a28584a1a081))).map Grid.toRows)
private def box17503_5_gram237_run0 : Option (Grid 11) := box17503_5_gram237_run0Rows.map Grid.ofRows
private theorem box17503_5_gram237_run0_eq : (box17503_5_gram236_left.bind (run row17503Orientation.signs 8 0x21a77296a28592a182312130321032a882a5a27121a0a3107296a08292a1a271729682a592a1a271729692a121a0a341a041403197a14381a94191a8a28584a1a081)) = box17503_5_gram237_run0 := by decide +kernel

private def box17503_5_gram237_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram237_run0.bind (run row17503Orientation.signs 8 0x21a77296a28592a182312130321032a882a5a27121a0a3107296a08292a1a271729682a592a1a271729692a121a0a341a041))).map Grid.toRows)
private def box17503_5_gram237_run8 : Option (Grid 11) := box17503_5_gram237_run8Rows.map Grid.ofRows
private theorem box17503_5_gram237_run8_eq : (box17503_5_gram237_run0.bind (run row17503Orientation.signs 8 0x21a77296a28592a182312130321032a882a5a27121a0a3107296a08292a1a271729682a592a1a271729692a121a0a341a041)) = box17503_5_gram237_run8 := by decide +kernel

private def box17503_5_gram237_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram237_run8.bind (run row17503Orientation.signs 8 0x21a77296a28592a182312130321032a882a5a27121a0a3107296a08292a1a2717296))).map Grid.toRows)
private def box17503_5_gram237_run16 : Option (Grid 11) := box17503_5_gram237_run16Rows.map Grid.ofRows
private theorem box17503_5_gram237_run16_eq : (box17503_5_gram237_run8.bind (run row17503Orientation.signs 8 0x21a77296a28592a182312130321032a882a5a27121a0a3107296a08292a1a2717296)) = box17503_5_gram237_run16 := by decide +kernel

private def box17503_5_gram237_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram237_run16.bind (run row17503Orientation.signs 8 0x21a77296a28592a182312130321032a882a5))).map Grid.toRows)
private def box17503_5_gram237_run24 : Option (Grid 11) := box17503_5_gram237_run24Rows.map Grid.ofRows
private theorem box17503_5_gram237_run24_eq : (box17503_5_gram237_run16.bind (run row17503Orientation.signs 8 0x21a77296a28592a182312130321032a882a5)) = box17503_5_gram237_run24 := by decide +kernel

private def box17503_5_gram237_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram237_run24.bind (run row17503Orientation.signs 1 0x21a7))).map Grid.toRows)
private def box17503_5_gram237_run32 : Option (Grid 11) := box17503_5_gram237_run32Rows.map Grid.ofRows
private theorem box17503_5_gram237_run32_eq : (box17503_5_gram237_run24.bind (run row17503Orientation.signs 1 0x21a7)) = box17503_5_gram237_run32 := by decide +kernel

private theorem box17503_5_gram237_run : box17503_5_gram236_left.bind (run row17503Orientation.signs 33 0x21a77296a28592a182312130321032a882a5a27121a0a3107296a08292a1a271729682a592a1a271729692a121a0a341a041403197a14381a94191a8a28584a1a081) = box17503_5_gram237_run32 :=
  run_from_eq row17503Orientation.signs 8 25 0x21a77296a28592a182312130321032a882a5a27121a0a3107296a08292a1a271729682a592a1a271729692a121a0a341a041403197a14381a94191a8a28584a1a081 box17503_5_gram237_run0_eq (run_from_eq row17503Orientation.signs 8 17 0x21a77296a28592a182312130321032a882a5a27121a0a3107296a08292a1a271729682a592a1a271729692a121a0a341a041 box17503_5_gram237_run8_eq (run_from_eq row17503Orientation.signs 8 9 0x21a77296a28592a182312130321032a882a5a27121a0a3107296a08292a1a2717296 box17503_5_gram237_run16_eq (run_from_eq row17503Orientation.signs 8 1 0x21a77296a28592a182312130321032a882a5 box17503_5_gram237_run24_eq (box17503_5_gram237_run32_eq))))

def box17503_5_gram237 : Tree 11 := .close 33 0x21a77296a28592a182312130321032a882a5a27121a0a3107296a08292a1a271729682a592a1a271729692a121a0a341a041403197a14381a94191a8a28584a1a081
private theorem box17503_5_gram237_checked : box17503_5_gram237.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram236_left = true :=
  Tree.checkToFrom_close_eq box17503_5_gram237_run (by decide +kernel)

private def box17503_5_gram238_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram236_right.bind (run row17503Orientation.signs 6 0x75a154a1a94153a891a851a8))).map Grid.toRows)
private def box17503_5_gram238_run0 : Option (Grid 11) := box17503_5_gram238_run0Rows.map Grid.ofRows
private theorem box17503_5_gram238_run0_eq : (box17503_5_gram236_right.bind (run row17503Orientation.signs 6 0x75a154a1a94153a891a851a8)) = box17503_5_gram238_run0 := by decide +kernel

private theorem box17503_5_gram238_run : box17503_5_gram236_right.bind (run row17503Orientation.signs 6 0x75a154a1a94153a891a851a8) = box17503_5_gram238_run0 :=
  box17503_5_gram238_run0_eq

private def box17503_5_gram238_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram238_run0 0 0 1 8 (184433201313025) false).map Grid.toRows)
private def box17503_5_gram238_left : Option (Grid 11) := box17503_5_gram238_leftRows.map Grid.ofRows
private theorem box17503_5_gram238_left_eq : splitChild? row17503Orientation.signs box17503_5_gram238_run0 0 0 1 8 (184433201313025) false = box17503_5_gram238_left := by decide +kernel

private def box17503_5_gram238_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram238_run0 0 0 1 8 (184433201313025) true).map Grid.toRows)
private def box17503_5_gram238_right : Option (Grid 11) := box17503_5_gram238_rightRows.map Grid.ofRows
private theorem box17503_5_gram238_right_eq : splitChild? row17503Orientation.signs box17503_5_gram238_run0 0 0 1 8 (184433201313025) true = box17503_5_gram238_right := by decide +kernel

private def box17503_5_gram239_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram238_left.bind (run row17503Orientation.signs 8 0x8051512021a99276a985954397a154a172a1a25121a051a871a474a174814381a25121a0512053a851a850a887a3745387a184a1a3819381a0818031))).map Grid.toRows)
private def box17503_5_gram239_run0 : Option (Grid 11) := box17503_5_gram239_run0Rows.map Grid.ofRows
private theorem box17503_5_gram239_run0_eq : (box17503_5_gram238_left.bind (run row17503Orientation.signs 8 0x8051512021a99276a985954397a154a172a1a25121a051a871a474a174814381a25121a0512053a851a850a887a3745387a184a1a3819381a0818031)) = box17503_5_gram239_run0 := by decide +kernel

private def box17503_5_gram239_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram239_run0.bind (run row17503Orientation.signs 8 0x8051512021a99276a985954397a154a172a1a25121a051a871a474a174814381a25121a0512053a851a850a8))).map Grid.toRows)
private def box17503_5_gram239_run8 : Option (Grid 11) := box17503_5_gram239_run8Rows.map Grid.ofRows
private theorem box17503_5_gram239_run8_eq : (box17503_5_gram239_run0.bind (run row17503Orientation.signs 8 0x8051512021a99276a985954397a154a172a1a25121a051a871a474a174814381a25121a0512053a851a850a8)) = box17503_5_gram239_run8 := by decide +kernel

private def box17503_5_gram239_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram239_run8.bind (run row17503Orientation.signs 8 0x8051512021a99276a985954397a154a172a1a25121a051a871a474a1))).map Grid.toRows)
private def box17503_5_gram239_run16 : Option (Grid 11) := box17503_5_gram239_run16Rows.map Grid.ofRows
private theorem box17503_5_gram239_run16_eq : (box17503_5_gram239_run8.bind (run row17503Orientation.signs 8 0x8051512021a99276a985954397a154a172a1a25121a051a871a474a1)) = box17503_5_gram239_run16 := by decide +kernel

private def box17503_5_gram239_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram239_run16.bind (run row17503Orientation.signs 6 0x8051512021a99276a9859543))).map Grid.toRows)
private def box17503_5_gram239_run24 : Option (Grid 11) := box17503_5_gram239_run24Rows.map Grid.ofRows
private theorem box17503_5_gram239_run24_eq : (box17503_5_gram239_run16.bind (run row17503Orientation.signs 6 0x8051512021a99276a9859543)) = box17503_5_gram239_run24 := by decide +kernel

private theorem box17503_5_gram239_run : box17503_5_gram238_left.bind (run row17503Orientation.signs 30 0x8051512021a99276a985954397a154a172a1a25121a051a871a474a174814381a25121a0512053a851a850a887a3745387a184a1a3819381a0818031) = box17503_5_gram239_run24 :=
  run_from_eq row17503Orientation.signs 8 22 0x8051512021a99276a985954397a154a172a1a25121a051a871a474a174814381a25121a0512053a851a850a887a3745387a184a1a3819381a0818031 box17503_5_gram239_run0_eq (run_from_eq row17503Orientation.signs 8 14 0x8051512021a99276a985954397a154a172a1a25121a051a871a474a174814381a25121a0512053a851a850a8 box17503_5_gram239_run8_eq (run_from_eq row17503Orientation.signs 8 6 0x8051512021a99276a985954397a154a172a1a25121a051a871a474a1 box17503_5_gram239_run16_eq (box17503_5_gram239_run24_eq)))

def box17503_5_gram239 : Tree 11 := .close 30 0x8051512021a99276a985954397a154a172a1a25121a051a871a474a174814381a25121a0512053a851a850a887a3745387a184a1a3819381a0818031
private theorem box17503_5_gram239_checked : box17503_5_gram239.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram238_left = true :=
  Tree.checkToFrom_close_eq box17503_5_gram239_run (by decide +kernel)

private def box17503_5_gram240_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram238_right.bind (run row17503Orientation.signs 8 0x21a77296a28592a1a271a251823121a0321051987296954397a154a192a1a251a941a041403121a0512091a851a850a893844381a08184318031))).map Grid.toRows)
private def box17503_5_gram240_run0 : Option (Grid 11) := box17503_5_gram240_run0Rows.map Grid.ofRows
private theorem box17503_5_gram240_run0_eq : (box17503_5_gram238_right.bind (run row17503Orientation.signs 8 0x21a77296a28592a1a271a251823121a0321051987296954397a154a192a1a251a941a041403121a0512091a851a850a893844381a08184318031)) = box17503_5_gram240_run0 := by decide +kernel

private def box17503_5_gram240_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram240_run0.bind (run row17503Orientation.signs 8 0x21a77296a28592a1a271a251823121a0321051987296954397a154a192a1a251a941a041403121a05120))).map Grid.toRows)
private def box17503_5_gram240_run8 : Option (Grid 11) := box17503_5_gram240_run8Rows.map Grid.ofRows
private theorem box17503_5_gram240_run8_eq : (box17503_5_gram240_run0.bind (run row17503Orientation.signs 8 0x21a77296a28592a1a271a251823121a0321051987296954397a154a192a1a251a941a041403121a05120)) = box17503_5_gram240_run8 := by decide +kernel

private def box17503_5_gram240_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram240_run8.bind (run row17503Orientation.signs 8 0x21a77296a28592a1a271a251823121a0321051987296954397a1))).map Grid.toRows)
private def box17503_5_gram240_run16 : Option (Grid 11) := box17503_5_gram240_run16Rows.map Grid.ofRows
private theorem box17503_5_gram240_run16_eq : (box17503_5_gram240_run8.bind (run row17503Orientation.signs 8 0x21a77296a28592a1a271a251823121a0321051987296954397a1)) = box17503_5_gram240_run16 := by decide +kernel

private def box17503_5_gram240_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram240_run16.bind (run row17503Orientation.signs 5 0x21a77296a28592a1a271))).map Grid.toRows)
private def box17503_5_gram240_run24 : Option (Grid 11) := box17503_5_gram240_run24Rows.map Grid.ofRows
private theorem box17503_5_gram240_run24_eq : (box17503_5_gram240_run16.bind (run row17503Orientation.signs 5 0x21a77296a28592a1a271)) = box17503_5_gram240_run24 := by decide +kernel

private theorem box17503_5_gram240_run : box17503_5_gram238_right.bind (run row17503Orientation.signs 29 0x21a77296a28592a1a271a251823121a0321051987296954397a154a192a1a251a941a041403121a0512091a851a850a893844381a08184318031) = box17503_5_gram240_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0x21a77296a28592a1a271a251823121a0321051987296954397a154a192a1a251a941a041403121a0512091a851a850a893844381a08184318031 box17503_5_gram240_run0_eq (run_from_eq row17503Orientation.signs 8 13 0x21a77296a28592a1a271a251823121a0321051987296954397a154a192a1a251a941a041403121a05120 box17503_5_gram240_run8_eq (run_from_eq row17503Orientation.signs 8 5 0x21a77296a28592a1a271a251823121a0321051987296954397a1 box17503_5_gram240_run16_eq (box17503_5_gram240_run24_eq)))

def box17503_5_gram240 : Tree 11 := .close 29 0x21a77296a28592a1a271a251823121a0321051987296954397a154a192a1a251a941a041403121a0512091a851a850a893844381a08184318031
private theorem box17503_5_gram240_checked : box17503_5_gram240.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram238_right = true :=
  Tree.checkToFrom_close_eq box17503_5_gram240_run (by decide +kernel)

def box17503_5_gram238 : Tree 11 := .split 6 0x75a154a1a94153a891a851a8 1 8 (184433201313025) box17503_5_gram239 box17503_5_gram240
private theorem box17503_5_gram238_checked : box17503_5_gram238.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram236_right = true :=
  Tree.checkToFrom_split_eq box17503_5_gram238_run box17503_5_gram238_left_eq box17503_5_gram238_right_eq box17503_5_gram239_checked box17503_5_gram240_checked

def box17503_5_gram236 : Tree 11 := .split 4 0xa0414031438184a1 8 10 (-132957403678016) box17503_5_gram237 box17503_5_gram238
private theorem box17503_5_gram236_checked : box17503_5_gram236.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram235_left = true :=
  Tree.checkToFrom_split_eq box17503_5_gram236_run box17503_5_gram236_left_eq box17503_5_gram236_right_eq box17503_5_gram237_checked box17503_5_gram238_checked

private def box17503_5_gram241_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram235_right.bind (run row17503Orientation.signs 8 0xa341a041403197a175a14381a94191a851a891a451a484a1a371))).map Grid.toRows)
private def box17503_5_gram241_run0 : Option (Grid 11) := box17503_5_gram241_run0Rows.map Grid.ofRows
private theorem box17503_5_gram241_run0_eq : (box17503_5_gram235_right.bind (run row17503Orientation.signs 8 0xa341a041403197a175a14381a94191a851a891a451a484a1a371)) = box17503_5_gram241_run0 := by decide +kernel

private def box17503_5_gram241_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram241_run0.bind (run row17503Orientation.signs 5 0xa341a041403197a175a1))).map Grid.toRows)
private def box17503_5_gram241_run8 : Option (Grid 11) := box17503_5_gram241_run8Rows.map Grid.ofRows
private theorem box17503_5_gram241_run8_eq : (box17503_5_gram241_run0.bind (run row17503Orientation.signs 5 0xa341a041403197a175a1)) = box17503_5_gram241_run8 := by decide +kernel

private theorem box17503_5_gram241_run : box17503_5_gram235_right.bind (run row17503Orientation.signs 13 0xa341a041403197a175a14381a94191a851a891a451a484a1a371) = box17503_5_gram241_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0xa341a041403197a175a14381a94191a851a891a451a484a1a371 box17503_5_gram241_run0_eq (box17503_5_gram241_run8_eq)

private def box17503_5_gram241_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram241_run8 0 0 8 10 (-132957403678016) false).map Grid.toRows)
private def box17503_5_gram241_left : Option (Grid 11) := box17503_5_gram241_leftRows.map Grid.ofRows
private theorem box17503_5_gram241_left_eq : splitChild? row17503Orientation.signs box17503_5_gram241_run8 0 0 8 10 (-132957403678016) false = box17503_5_gram241_left := by decide +kernel

private def box17503_5_gram241_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram241_run8 0 0 8 10 (-132957403678016) true).map Grid.toRows)
private def box17503_5_gram241_right : Option (Grid 11) := box17503_5_gram241_rightRows.map Grid.ofRows
private theorem box17503_5_gram241_right_eq : splitChild? row17503Orientation.signs box17503_5_gram241_run8 0 0 8 10 (-132957403678016) true = box17503_5_gram241_right := by decide +kernel

private def box17503_5_gram242_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram241_left.bind (run row17503Orientation.signs 8 0x5198954354a15198954354a1321053a851987296954354a192a121a0a310519864a7954374a154a1a341a0414031519871a4954374a154a193814381a94153a891a851a8a285748387a184a1a381a081))).map Grid.toRows)
private def box17503_5_gram242_run0 : Option (Grid 11) := box17503_5_gram242_run0Rows.map Grid.ofRows
private theorem box17503_5_gram242_run0_eq : (box17503_5_gram241_left.bind (run row17503Orientation.signs 8 0x5198954354a15198954354a1321053a851987296954354a192a121a0a310519864a7954374a154a1a341a0414031519871a4954374a154a193814381a94153a891a851a8a285748387a184a1a381a081)) = box17503_5_gram242_run0 := by decide +kernel

private def box17503_5_gram242_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram242_run0.bind (run row17503Orientation.signs 8 0x5198954354a15198954354a1321053a851987296954354a192a121a0a310519864a7954374a154a1a341a0414031519871a4954374a154a193814381a94153a8))).map Grid.toRows)
private def box17503_5_gram242_run8 : Option (Grid 11) := box17503_5_gram242_run8Rows.map Grid.ofRows
private theorem box17503_5_gram242_run8_eq : (box17503_5_gram242_run0.bind (run row17503Orientation.signs 8 0x5198954354a15198954354a1321053a851987296954354a192a121a0a310519864a7954374a154a1a341a0414031519871a4954374a154a193814381a94153a8)) = box17503_5_gram242_run8 := by decide +kernel

private def box17503_5_gram242_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram242_run8.bind (run row17503Orientation.signs 8 0x5198954354a15198954354a1321053a851987296954354a192a121a0a310519864a7954374a154a1a341a04140315198))).map Grid.toRows)
private def box17503_5_gram242_run16 : Option (Grid 11) := box17503_5_gram242_run16Rows.map Grid.ofRows
private theorem box17503_5_gram242_run16_eq : (box17503_5_gram242_run8.bind (run row17503Orientation.signs 8 0x5198954354a15198954354a1321053a851987296954354a192a121a0a310519864a7954374a154a1a341a04140315198)) = box17503_5_gram242_run16 := by decide +kernel

private def box17503_5_gram242_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram242_run16.bind (run row17503Orientation.signs 8 0x5198954354a15198954354a1321053a851987296954354a192a121a0a3105198))).map Grid.toRows)
private def box17503_5_gram242_run24 : Option (Grid 11) := box17503_5_gram242_run24Rows.map Grid.ofRows
private theorem box17503_5_gram242_run24_eq : (box17503_5_gram242_run16.bind (run row17503Orientation.signs 8 0x5198954354a15198954354a1321053a851987296954354a192a121a0a3105198)) = box17503_5_gram242_run24 := by decide +kernel

private def box17503_5_gram242_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram242_run24.bind (run row17503Orientation.signs 8 0x5198954354a15198954354a1321053a8))).map Grid.toRows)
private def box17503_5_gram242_run32 : Option (Grid 11) := box17503_5_gram242_run32Rows.map Grid.ofRows
private theorem box17503_5_gram242_run32_eq : (box17503_5_gram242_run24.bind (run row17503Orientation.signs 8 0x5198954354a15198954354a1321053a8)) = box17503_5_gram242_run32 := by decide +kernel

private theorem box17503_5_gram242_run : box17503_5_gram241_left.bind (run row17503Orientation.signs 40 0x5198954354a15198954354a1321053a851987296954354a192a121a0a310519864a7954374a154a1a341a0414031519871a4954374a154a193814381a94153a891a851a8a285748387a184a1a381a081) = box17503_5_gram242_run32 :=
  run_from_eq row17503Orientation.signs 8 32 0x5198954354a15198954354a1321053a851987296954354a192a121a0a310519864a7954374a154a1a341a0414031519871a4954374a154a193814381a94153a891a851a8a285748387a184a1a381a081 box17503_5_gram242_run0_eq (run_from_eq row17503Orientation.signs 8 24 0x5198954354a15198954354a1321053a851987296954354a192a121a0a310519864a7954374a154a1a341a0414031519871a4954374a154a193814381a94153a8 box17503_5_gram242_run8_eq (run_from_eq row17503Orientation.signs 8 16 0x5198954354a15198954354a1321053a851987296954354a192a121a0a310519864a7954374a154a1a341a04140315198 box17503_5_gram242_run16_eq (run_from_eq row17503Orientation.signs 8 8 0x5198954354a15198954354a1321053a851987296954354a192a121a0a3105198 box17503_5_gram242_run24_eq (box17503_5_gram242_run32_eq))))

private def box17503_5_gram242_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram242_run32 0 0 1 8 (184433201313025) false).map Grid.toRows)
private def box17503_5_gram242_left : Option (Grid 11) := box17503_5_gram242_leftRows.map Grid.ofRows
private theorem box17503_5_gram242_left_eq : splitChild? row17503Orientation.signs box17503_5_gram242_run32 0 0 1 8 (184433201313025) false = box17503_5_gram242_left := by decide +kernel

private def box17503_5_gram242_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram242_run32 0 0 1 8 (184433201313025) true).map Grid.toRows)
private def box17503_5_gram242_right : Option (Grid 11) := box17503_5_gram242_rightRows.map Grid.ofRows
private theorem box17503_5_gram242_right_eq : splitChild? row17503Orientation.signs box17503_5_gram242_run32 0 0 1 8 (184433201313025) true = box17503_5_gram242_right := by decide +kernel

private def box17503_5_gram243_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram242_left.bind (run row17503Orientation.signs 8 0xa2977296927672a5a2858243976275a192a142a1a271a25172514251752121a032105198729692764276954375a154a192a14381a271a2517251a041403121a051a85198954375a184a154a193814381a0818031))).map Grid.toRows)
private def box17503_5_gram243_run0 : Option (Grid 11) := box17503_5_gram243_run0Rows.map Grid.ofRows
private theorem box17503_5_gram243_run0_eq : (box17503_5_gram242_left.bind (run row17503Orientation.signs 8 0xa2977296927672a5a2858243976275a192a142a1a271a25172514251752121a032105198729692764276954375a154a192a14381a271a2517251a041403121a051a85198954375a184a154a193814381a0818031)) = box17503_5_gram243_run0 := by decide +kernel

private def box17503_5_gram243_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram243_run0.bind (run row17503Orientation.signs 8 0xa2977296927672a5a2858243976275a192a142a1a271a25172514251752121a032105198729692764276954375a154a192a14381a271a2517251a041403121a051a85198))).map Grid.toRows)
private def box17503_5_gram243_run8 : Option (Grid 11) := box17503_5_gram243_run8Rows.map Grid.ofRows
private theorem box17503_5_gram243_run8_eq : (box17503_5_gram243_run0.bind (run row17503Orientation.signs 8 0xa2977296927672a5a2858243976275a192a142a1a271a25172514251752121a032105198729692764276954375a154a192a14381a271a2517251a041403121a051a85198)) = box17503_5_gram243_run8 := by decide +kernel

private def box17503_5_gram243_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram243_run8.bind (run row17503Orientation.signs 8 0xa2977296927672a5a2858243976275a192a142a1a271a25172514251752121a032105198729692764276954375a154a192a14381))).map Grid.toRows)
private def box17503_5_gram243_run16 : Option (Grid 11) := box17503_5_gram243_run16Rows.map Grid.ofRows
private theorem box17503_5_gram243_run16_eq : (box17503_5_gram243_run8.bind (run row17503Orientation.signs 8 0xa2977296927672a5a2858243976275a192a142a1a271a25172514251752121a032105198729692764276954375a154a192a14381)) = box17503_5_gram243_run16 := by decide +kernel

private def box17503_5_gram243_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram243_run16.bind (run row17503Orientation.signs 8 0xa2977296927672a5a2858243976275a192a142a1a271a25172514251752121a032105198))).map Grid.toRows)
private def box17503_5_gram243_run24 : Option (Grid 11) := box17503_5_gram243_run24Rows.map Grid.ofRows
private theorem box17503_5_gram243_run24_eq : (box17503_5_gram243_run16.bind (run row17503Orientation.signs 8 0xa2977296927672a5a2858243976275a192a142a1a271a25172514251752121a032105198)) = box17503_5_gram243_run24 := by decide +kernel

private def box17503_5_gram243_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram243_run24.bind (run row17503Orientation.signs 8 0xa2977296927672a5a2858243976275a192a142a1))).map Grid.toRows)
private def box17503_5_gram243_run32 : Option (Grid 11) := box17503_5_gram243_run32Rows.map Grid.ofRows
private theorem box17503_5_gram243_run32_eq : (box17503_5_gram243_run24.bind (run row17503Orientation.signs 8 0xa2977296927672a5a2858243976275a192a142a1)) = box17503_5_gram243_run32 := by decide +kernel

private def box17503_5_gram243_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram243_run32.bind (run row17503Orientation.signs 2 0xa2977296))).map Grid.toRows)
private def box17503_5_gram243_run40 : Option (Grid 11) := box17503_5_gram243_run40Rows.map Grid.ofRows
private theorem box17503_5_gram243_run40_eq : (box17503_5_gram243_run32.bind (run row17503Orientation.signs 2 0xa2977296)) = box17503_5_gram243_run40 := by decide +kernel

private theorem box17503_5_gram243_run : box17503_5_gram242_left.bind (run row17503Orientation.signs 42 0xa2977296927672a5a2858243976275a192a142a1a271a25172514251752121a032105198729692764276954375a154a192a14381a271a2517251a041403121a051a85198954375a184a154a193814381a0818031) = box17503_5_gram243_run40 :=
  run_from_eq row17503Orientation.signs 8 34 0xa2977296927672a5a2858243976275a192a142a1a271a25172514251752121a032105198729692764276954375a154a192a14381a271a2517251a041403121a051a85198954375a184a154a193814381a0818031 box17503_5_gram243_run0_eq (run_from_eq row17503Orientation.signs 8 26 0xa2977296927672a5a2858243976275a192a142a1a271a25172514251752121a032105198729692764276954375a154a192a14381a271a2517251a041403121a051a85198 box17503_5_gram243_run8_eq (run_from_eq row17503Orientation.signs 8 18 0xa2977296927672a5a2858243976275a192a142a1a271a25172514251752121a032105198729692764276954375a154a192a14381 box17503_5_gram243_run16_eq (run_from_eq row17503Orientation.signs 8 10 0xa2977296927672a5a2858243976275a192a142a1a271a25172514251752121a032105198 box17503_5_gram243_run24_eq (run_from_eq row17503Orientation.signs 8 2 0xa2977296927672a5a2858243976275a192a142a1 box17503_5_gram243_run32_eq (box17503_5_gram243_run40_eq)))))

def box17503_5_gram243 : Tree 11 := .close 42 0xa2977296927672a5a2858243976275a192a142a1a271a25172514251752121a032105198729692764276954375a154a192a14381a271a2517251a041403121a051a85198954375a184a154a193814381a0818031
private theorem box17503_5_gram243_checked : box17503_5_gram243.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram242_left = true :=
  Tree.checkToFrom_close_eq box17503_5_gram243_run (by decide +kernel)

private def box17503_5_gram244_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram242_right.bind (run row17503Orientation.signs 8 0xa285824342a14381a25142a021a0a21042105198954384a154a140a193814381a0818431))).map Grid.toRows)
private def box17503_5_gram244_run0 : Option (Grid 11) := box17503_5_gram244_run0Rows.map Grid.ofRows
private theorem box17503_5_gram244_run0_eq : (box17503_5_gram242_right.bind (run row17503Orientation.signs 8 0xa285824342a14381a25142a021a0a21042105198954384a154a140a193814381a0818431)) = box17503_5_gram244_run0 := by decide +kernel

private def box17503_5_gram244_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram244_run0.bind (run row17503Orientation.signs 8 0xa285824342a14381a25142a021a0a21042105198))).map Grid.toRows)
private def box17503_5_gram244_run8 : Option (Grid 11) := box17503_5_gram244_run8Rows.map Grid.ofRows
private theorem box17503_5_gram244_run8_eq : (box17503_5_gram244_run0.bind (run row17503Orientation.signs 8 0xa285824342a14381a25142a021a0a21042105198)) = box17503_5_gram244_run8 := by decide +kernel

private def box17503_5_gram244_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram244_run8.bind (run row17503Orientation.signs 2 0xa2858243))).map Grid.toRows)
private def box17503_5_gram244_run16 : Option (Grid 11) := box17503_5_gram244_run16Rows.map Grid.ofRows
private theorem box17503_5_gram244_run16_eq : (box17503_5_gram244_run8.bind (run row17503Orientation.signs 2 0xa2858243)) = box17503_5_gram244_run16 := by decide +kernel

private theorem box17503_5_gram244_run : box17503_5_gram242_right.bind (run row17503Orientation.signs 18 0xa285824342a14381a25142a021a0a21042105198954384a154a140a193814381a0818431) = box17503_5_gram244_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0xa285824342a14381a25142a021a0a21042105198954384a154a140a193814381a0818431 box17503_5_gram244_run0_eq (run_from_eq row17503Orientation.signs 8 2 0xa285824342a14381a25142a021a0a21042105198 box17503_5_gram244_run8_eq (box17503_5_gram244_run16_eq))

def box17503_5_gram244 : Tree 11 := .close 18 0xa285824342a14381a25142a021a0a21042105198954384a154a140a193814381a0818431
private theorem box17503_5_gram244_checked : box17503_5_gram244.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram242_right = true :=
  Tree.checkToFrom_close_eq box17503_5_gram244_run (by decide +kernel)

def box17503_5_gram242 : Tree 11 := .split 40 0x5198954354a15198954354a1321053a851987296954354a192a121a0a310519864a7954374a154a1a341a0414031519871a4954374a154a193814381a94153a891a851a8a285748387a184a1a381a081 1 8 (184433201313025) box17503_5_gram243 box17503_5_gram244
private theorem box17503_5_gram242_checked : box17503_5_gram242.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram241_left = true :=
  Tree.checkToFrom_split_eq box17503_5_gram242_run box17503_5_gram242_left_eq box17503_5_gram242_right_eq box17503_5_gram243_checked box17503_5_gram244_checked

private def box17503_5_gram245_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram241_right.bind (run row17503Orientation.signs 3 0x54a153a851a8))).map Grid.toRows)
private def box17503_5_gram245_run0 : Option (Grid 11) := box17503_5_gram245_run0Rows.map Grid.ofRows
private theorem box17503_5_gram245_run0_eq : (box17503_5_gram241_right.bind (run row17503Orientation.signs 3 0x54a153a851a8)) = box17503_5_gram245_run0 := by decide +kernel

private theorem box17503_5_gram245_run : box17503_5_gram241_right.bind (run row17503Orientation.signs 3 0x54a153a851a8) = box17503_5_gram245_run0 :=
  box17503_5_gram245_run0_eq

private def box17503_5_gram245_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram245_run0 0 0 1 8 (184433201313025) false).map Grid.toRows)
private def box17503_5_gram245_left : Option (Grid 11) := box17503_5_gram245_leftRows.map Grid.ofRows
private theorem box17503_5_gram245_left_eq : splitChild? row17503Orientation.signs box17503_5_gram245_run0 0 0 1 8 (184433201313025) false = box17503_5_gram245_left := by decide +kernel

private def box17503_5_gram245_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram245_run0 0 0 1 8 (184433201313025) true).map Grid.toRows)
private def box17503_5_gram245_right : Option (Grid 11) := box17503_5_gram245_rightRows.map Grid.ofRows
private theorem box17503_5_gram245_right_eq : splitChild? row17503Orientation.signs box17503_5_gram245_run0 0 0 1 8 (184433201313025) true = box17503_5_gram245_right := by decide +kernel

private def box17503_5_gram246_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram245_left.bind (run row17503Orientation.signs 8 0x5031502121a05120a21021a9927691a497a1a2517251a94121a091a8a9859543504375a154a1a251a041403121a051a8519871a4954374a14381a041403153a8745384a1a38193814381a0818031))).map Grid.toRows)
private def box17503_5_gram246_run0 : Option (Grid 11) := box17503_5_gram246_run0Rows.map Grid.ofRows
private theorem box17503_5_gram246_run0_eq : (box17503_5_gram245_left.bind (run row17503Orientation.signs 8 0x5031502121a05120a21021a9927691a497a1a2517251a94121a091a8a9859543504375a154a1a251a041403121a051a8519871a4954374a14381a041403153a8745384a1a38193814381a0818031)) = box17503_5_gram246_run0 := by decide +kernel

private def box17503_5_gram246_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram246_run0.bind (run row17503Orientation.signs 8 0x5031502121a05120a21021a9927691a497a1a2517251a94121a091a8a9859543504375a154a1a251a041403121a051a8519871a4954374a14381a0414031))).map Grid.toRows)
private def box17503_5_gram246_run8 : Option (Grid 11) := box17503_5_gram246_run8Rows.map Grid.ofRows
private theorem box17503_5_gram246_run8_eq : (box17503_5_gram246_run0.bind (run row17503Orientation.signs 8 0x5031502121a05120a21021a9927691a497a1a2517251a94121a091a8a9859543504375a154a1a251a041403121a051a8519871a4954374a14381a0414031)) = box17503_5_gram246_run8 := by decide +kernel

private def box17503_5_gram246_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram246_run8.bind (run row17503Orientation.signs 8 0x5031502121a05120a21021a9927691a497a1a2517251a94121a091a8a9859543504375a154a1a251a041403121a0))).map Grid.toRows)
private def box17503_5_gram246_run16 : Option (Grid 11) := box17503_5_gram246_run16Rows.map Grid.ofRows
private theorem box17503_5_gram246_run16_eq : (box17503_5_gram246_run8.bind (run row17503Orientation.signs 8 0x5031502121a05120a21021a9927691a497a1a2517251a94121a091a8a9859543504375a154a1a251a041403121a0)) = box17503_5_gram246_run16 := by decide +kernel

private def box17503_5_gram246_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram246_run16.bind (run row17503Orientation.signs 8 0x5031502121a05120a21021a9927691a497a1a2517251a94121a091a8a985))).map Grid.toRows)
private def box17503_5_gram246_run24 : Option (Grid 11) := box17503_5_gram246_run24Rows.map Grid.ofRows
private theorem box17503_5_gram246_run24_eq : (box17503_5_gram246_run16.bind (run row17503Orientation.signs 8 0x5031502121a05120a21021a9927691a497a1a2517251a94121a091a8a985)) = box17503_5_gram246_run24 := by decide +kernel

private def box17503_5_gram246_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram246_run24.bind (run row17503Orientation.signs 7 0x5031502121a05120a21021a99276))).map Grid.toRows)
private def box17503_5_gram246_run32 : Option (Grid 11) := box17503_5_gram246_run32Rows.map Grid.ofRows
private theorem box17503_5_gram246_run32_eq : (box17503_5_gram246_run24.bind (run row17503Orientation.signs 7 0x5031502121a05120a21021a99276)) = box17503_5_gram246_run32 := by decide +kernel

private theorem box17503_5_gram246_run : box17503_5_gram245_left.bind (run row17503Orientation.signs 39 0x5031502121a05120a21021a9927691a497a1a2517251a94121a091a8a9859543504375a154a1a251a041403121a051a8519871a4954374a14381a041403153a8745384a1a38193814381a0818031) = box17503_5_gram246_run32 :=
  run_from_eq row17503Orientation.signs 8 31 0x5031502121a05120a21021a9927691a497a1a2517251a94121a091a8a9859543504375a154a1a251a041403121a051a8519871a4954374a14381a041403153a8745384a1a38193814381a0818031 box17503_5_gram246_run0_eq (run_from_eq row17503Orientation.signs 8 23 0x5031502121a05120a21021a9927691a497a1a2517251a94121a091a8a9859543504375a154a1a251a041403121a051a8519871a4954374a14381a0414031 box17503_5_gram246_run8_eq (run_from_eq row17503Orientation.signs 8 15 0x5031502121a05120a21021a9927691a497a1a2517251a94121a091a8a9859543504375a154a1a251a041403121a0 box17503_5_gram246_run16_eq (run_from_eq row17503Orientation.signs 8 7 0x5031502121a05120a21021a9927691a497a1a2517251a94121a091a8a985 box17503_5_gram246_run24_eq (box17503_5_gram246_run32_eq))))

def box17503_5_gram246 : Tree 11 := .close 39 0x5031502121a05120a21021a9927691a497a1a2517251a94121a091a8a9859543504375a154a1a251a041403121a051a8519871a4954374a14381a041403153a8745384a1a38193814381a0818031
private theorem box17503_5_gram246_checked : box17503_5_gram246.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram245_left = true :=
  Tree.checkToFrom_close_eq box17503_5_gram246_run (by decide +kernel)

private def box17503_5_gram247_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram245_right.bind (run row17503Orientation.signs 8 0x21a772969276a28592a172a1a251a94182312130321032a8519882a5954354a1a251a34121a05120a21053a891a850a89384a3814381a08184318031))).map Grid.toRows)
private def box17503_5_gram247_run0 : Option (Grid 11) := box17503_5_gram247_run0Rows.map Grid.ofRows
private theorem box17503_5_gram247_run0_eq : (box17503_5_gram245_right.bind (run row17503Orientation.signs 8 0x21a772969276a28592a172a1a251a94182312130321032a8519882a5954354a1a251a34121a05120a21053a891a850a89384a3814381a08184318031)) = box17503_5_gram247_run0 := by decide +kernel

private def box17503_5_gram247_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram247_run0.bind (run row17503Orientation.signs 8 0x21a772969276a28592a172a1a251a94182312130321032a8519882a5954354a1a251a34121a05120a21053a8))).map Grid.toRows)
private def box17503_5_gram247_run8 : Option (Grid 11) := box17503_5_gram247_run8Rows.map Grid.ofRows
private theorem box17503_5_gram247_run8_eq : (box17503_5_gram247_run0.bind (run row17503Orientation.signs 8 0x21a772969276a28592a172a1a251a94182312130321032a8519882a5954354a1a251a34121a05120a21053a8)) = box17503_5_gram247_run8 := by decide +kernel

private def box17503_5_gram247_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram247_run8.bind (run row17503Orientation.signs 8 0x21a772969276a28592a172a1a251a94182312130321032a8519882a5))).map Grid.toRows)
private def box17503_5_gram247_run16 : Option (Grid 11) := box17503_5_gram247_run16Rows.map Grid.ofRows
private theorem box17503_5_gram247_run16_eq : (box17503_5_gram247_run8.bind (run row17503Orientation.signs 8 0x21a772969276a28592a172a1a251a94182312130321032a8519882a5)) = box17503_5_gram247_run16 := by decide +kernel

private def box17503_5_gram247_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram247_run16.bind (run row17503Orientation.signs 6 0x21a772969276a28592a172a1))).map Grid.toRows)
private def box17503_5_gram247_run24 : Option (Grid 11) := box17503_5_gram247_run24Rows.map Grid.ofRows
private theorem box17503_5_gram247_run24_eq : (box17503_5_gram247_run16.bind (run row17503Orientation.signs 6 0x21a772969276a28592a172a1)) = box17503_5_gram247_run24 := by decide +kernel

private theorem box17503_5_gram247_run : box17503_5_gram245_right.bind (run row17503Orientation.signs 30 0x21a772969276a28592a172a1a251a94182312130321032a8519882a5954354a1a251a34121a05120a21053a891a850a89384a3814381a08184318031) = box17503_5_gram247_run24 :=
  run_from_eq row17503Orientation.signs 8 22 0x21a772969276a28592a172a1a251a94182312130321032a8519882a5954354a1a251a34121a05120a21053a891a850a89384a3814381a08184318031 box17503_5_gram247_run0_eq (run_from_eq row17503Orientation.signs 8 14 0x21a772969276a28592a172a1a251a94182312130321032a8519882a5954354a1a251a34121a05120a21053a8 box17503_5_gram247_run8_eq (run_from_eq row17503Orientation.signs 8 6 0x21a772969276a28592a172a1a251a94182312130321032a8519882a5 box17503_5_gram247_run16_eq (box17503_5_gram247_run24_eq)))

def box17503_5_gram247 : Tree 11 := .close 30 0x21a772969276a28592a172a1a251a94182312130321032a8519882a5954354a1a251a34121a05120a21053a891a850a89384a3814381a08184318031
private theorem box17503_5_gram247_checked : box17503_5_gram247.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram245_right = true :=
  Tree.checkToFrom_close_eq box17503_5_gram247_run (by decide +kernel)

def box17503_5_gram245 : Tree 11 := .split 3 0x54a153a851a8 1 8 (184433201313025) box17503_5_gram246 box17503_5_gram247
private theorem box17503_5_gram245_checked : box17503_5_gram245.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram241_right = true :=
  Tree.checkToFrom_split_eq box17503_5_gram245_run box17503_5_gram245_left_eq box17503_5_gram245_right_eq box17503_5_gram246_checked box17503_5_gram247_checked

def box17503_5_gram241 : Tree 11 := .split 13 0xa341a041403197a175a14381a94191a851a891a451a484a1a371 8 10 (-132957403678016) box17503_5_gram242 box17503_5_gram245
private theorem box17503_5_gram241_checked : box17503_5_gram241.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram235_right = true :=
  Tree.checkToFrom_split_eq box17503_5_gram241_run box17503_5_gram241_left_eq box17503_5_gram241_right_eq box17503_5_gram242_checked box17503_5_gram245_checked

def box17503_5_gram235 : Tree 11 := .split 1 0x8431 1 10 (81885787159368) box17503_5_gram236 box17503_5_gram241
private theorem box17503_5_gram235_checked : box17503_5_gram235.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram221_right = true :=
  Tree.checkToFrom_split_eq box17503_5_gram235_run box17503_5_gram235_left_eq box17503_5_gram235_right_eq box17503_5_gram236_checked box17503_5_gram241_checked

def box17503_5_gram221 : Tree 11 := .split 2 0x75a8a285 1 8 (172069478299726) box17503_5_gram222 box17503_5_gram235
theorem box17503_5_gram221_checked : box17503_5_gram221.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram220_left = true :=
  Tree.checkToFrom_split_eq box17503_5_gram221_run box17503_5_gram221_left_eq box17503_5_gram221_right_eq box17503_5_gram222_checked box17503_5_gram235_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
