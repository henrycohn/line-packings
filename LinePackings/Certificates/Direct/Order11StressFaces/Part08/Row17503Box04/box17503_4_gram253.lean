module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box04.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box04.Bounds

/-! # Gram checks for row 17503 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box17503_4_gram253_run : box17503_4_gram1_right.bind (run row17503Orientation.signs 0 0x0) = box17503_4_gram1_right :=
  run_from_zero row17503Orientation.signs 0 box17503_4_gram1_right

private def box17503_4_gram253_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram1_right 0 0 1 8 (97124048803928) false).map Grid.toRows)
private def box17503_4_gram253_left : Option (Grid 11) := box17503_4_gram253_leftRows.map Grid.ofRows
private theorem box17503_4_gram253_left_eq : splitChild? row17503Orientation.signs box17503_4_gram1_right 0 0 1 8 (97124048803928) false = box17503_4_gram253_left := by decide +kernel

private def box17503_4_gram253_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram1_right 0 0 1 8 (97124048803928) true).map Grid.toRows)
private def box17503_4_gram253_right : Option (Grid 11) := box17503_4_gram253_rightRows.map Grid.ofRows
private theorem box17503_4_gram253_right_eq : splitChild? row17503Orientation.signs box17503_4_gram1_right 0 0 1 8 (97124048803928) true = box17503_4_gram253_right := by decide +kernel

private def box17503_4_gram254_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram253_left.bind (run row17503Orientation.signs 8 0xa052a281a081a87181a7a18787a3a871a38787a3a871a38787a3a871a38787a3a87187a3a38787a1a87187a1))).map Grid.toRows)
private def box17503_4_gram254_run0 : Option (Grid 11) := box17503_4_gram254_run0Rows.map Grid.ofRows
private theorem box17503_4_gram254_run0_eq : (box17503_4_gram253_left.bind (run row17503Orientation.signs 8 0xa052a281a081a87181a7a18787a3a871a38787a3a871a38787a3a871a38787a3a87187a3a38787a1a87187a1)) = box17503_4_gram254_run0 := by decide +kernel

private def box17503_4_gram254_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram254_run0.bind (run row17503Orientation.signs 8 0xa052a281a081a87181a7a18787a3a871a38787a3a871a38787a3a871))).map Grid.toRows)
private def box17503_4_gram254_run8 : Option (Grid 11) := box17503_4_gram254_run8Rows.map Grid.ofRows
private theorem box17503_4_gram254_run8_eq : (box17503_4_gram254_run0.bind (run row17503Orientation.signs 8 0xa052a281a081a87181a7a18787a3a871a38787a3a871a38787a3a871)) = box17503_4_gram254_run8 := by decide +kernel

private def box17503_4_gram254_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram254_run8.bind (run row17503Orientation.signs 6 0xa052a281a081a87181a7a187))).map Grid.toRows)
private def box17503_4_gram254_run16 : Option (Grid 11) := box17503_4_gram254_run16Rows.map Grid.ofRows
private theorem box17503_4_gram254_run16_eq : (box17503_4_gram254_run8.bind (run row17503Orientation.signs 6 0xa052a281a081a87181a7a187)) = box17503_4_gram254_run16 := by decide +kernel

private theorem box17503_4_gram254_run : box17503_4_gram253_left.bind (run row17503Orientation.signs 22 0xa052a281a081a87181a7a18787a3a871a38787a3a871a38787a3a871a38787a3a87187a3a38787a1a87187a1) = box17503_4_gram254_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0xa052a281a081a87181a7a18787a3a871a38787a3a871a38787a3a871a38787a3a87187a3a38787a1a87187a1 box17503_4_gram254_run0_eq (run_from_eq row17503Orientation.signs 8 6 0xa052a281a081a87181a7a18787a3a871a38787a3a871a38787a3a871 box17503_4_gram254_run8_eq (box17503_4_gram254_run16_eq))

def box17503_4_gram254 : Tree 11 := .close 22 0xa052a281a081a87181a7a18787a3a871a38787a3a871a38787a3a871a38787a3a87187a3a38787a1a87187a1
private theorem box17503_4_gram254_checked : box17503_4_gram254.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram253_left = true :=
  Tree.checkToFrom_close_eq box17503_4_gram254_run (by decide +kernel)

private theorem box17503_4_gram255_run : box17503_4_gram253_right.bind (run row17503Orientation.signs 0 0x0) = box17503_4_gram253_right :=
  run_from_zero row17503Orientation.signs 0 box17503_4_gram253_right

private def box17503_4_gram255_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram253_right 0 0 1 10 (42575925275774) false).map Grid.toRows)
private def box17503_4_gram255_left : Option (Grid 11) := box17503_4_gram255_leftRows.map Grid.ofRows
private theorem box17503_4_gram255_left_eq : splitChild? row17503Orientation.signs box17503_4_gram253_right 0 0 1 10 (42575925275774) false = box17503_4_gram255_left := by decide +kernel

private def box17503_4_gram255_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram253_right 0 0 1 10 (42575925275774) true).map Grid.toRows)
private def box17503_4_gram255_right : Option (Grid 11) := box17503_4_gram255_rightRows.map Grid.ofRows
private theorem box17503_4_gram255_right_eq : splitChild? row17503Orientation.signs box17503_4_gram253_right 0 0 1 10 (42575925275774) true = box17503_4_gram255_right := by decide +kernel

private def box17503_4_gram256_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram255_left.bind (run row17503Orientation.signs 1 0xa371))).map Grid.toRows)
private def box17503_4_gram256_run0 : Option (Grid 11) := box17503_4_gram256_run0Rows.map Grid.ofRows
private theorem box17503_4_gram256_run0_eq : (box17503_4_gram255_left.bind (run row17503Orientation.signs 1 0xa371)) = box17503_4_gram256_run0 := by decide +kernel

private theorem box17503_4_gram256_run : box17503_4_gram255_left.bind (run row17503Orientation.signs 1 0xa371) = box17503_4_gram256_run0 :=
  box17503_4_gram256_run0_eq

private def box17503_4_gram256_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram256_run0 0 0 8 10 (-42575925275775) false).map Grid.toRows)
private def box17503_4_gram256_left : Option (Grid 11) := box17503_4_gram256_leftRows.map Grid.ofRows
private theorem box17503_4_gram256_left_eq : splitChild? row17503Orientation.signs box17503_4_gram256_run0 0 0 8 10 (-42575925275775) false = box17503_4_gram256_left := by decide +kernel

private def box17503_4_gram256_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram256_run0 0 0 8 10 (-42575925275775) true).map Grid.toRows)
private def box17503_4_gram256_right : Option (Grid 11) := box17503_4_gram256_rightRows.map Grid.ofRows
private theorem box17503_4_gram256_right_eq : splitChild? row17503Orientation.signs box17503_4_gram256_run0 0 0 8 10 (-42575925275775) true = box17503_4_gram256_right := by decide +kernel

private theorem box17503_4_gram257_run : box17503_4_gram256_left.bind (run row17503Orientation.signs 0 0x0) = box17503_4_gram256_left :=
  run_from_zero row17503Orientation.signs 0 box17503_4_gram256_left

private def box17503_4_gram257_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram256_left 0 0 1 8 (146745554032128) false).map Grid.toRows)
private def box17503_4_gram257_left : Option (Grid 11) := box17503_4_gram257_leftRows.map Grid.ofRows
private theorem box17503_4_gram257_left_eq : splitChild? row17503Orientation.signs box17503_4_gram256_left 0 0 1 8 (146745554032128) false = box17503_4_gram257_left := by decide +kernel

private def box17503_4_gram257_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram256_left 0 0 1 8 (146745554032128) true).map Grid.toRows)
private def box17503_4_gram257_right : Option (Grid 11) := box17503_4_gram257_rightRows.map Grid.ofRows
private theorem box17503_4_gram257_right_eq : splitChild? row17503Orientation.signs box17503_4_gram256_left 0 0 1 8 (146745554032128) true = box17503_4_gram257_right := by decide +kernel

private def box17503_4_gram258_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram257_left.bind (run row17503Orientation.signs 3 0xa87387a1a381))).map Grid.toRows)
private def box17503_4_gram258_run0 : Option (Grid 11) := box17503_4_gram258_run0Rows.map Grid.ofRows
private theorem box17503_4_gram258_run0_eq : (box17503_4_gram257_left.bind (run row17503Orientation.signs 3 0xa87387a1a381)) = box17503_4_gram258_run0 := by decide +kernel

private theorem box17503_4_gram258_run : box17503_4_gram257_left.bind (run row17503Orientation.signs 3 0xa87387a1a381) = box17503_4_gram258_run0 :=
  box17503_4_gram258_run0_eq

def box17503_4_gram258 : Tree 11 := .close 3 0xa87387a1a381
private theorem box17503_4_gram258_checked : box17503_4_gram258.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram257_left = true :=
  Tree.checkToFrom_close_eq box17503_4_gram258_run (by decide +kernel)

private theorem box17503_4_gram259_run : box17503_4_gram257_right.bind (run row17503Orientation.signs 0 0x0) = box17503_4_gram257_right :=
  run_from_zero row17503Orientation.signs 0 box17503_4_gram257_right

private def box17503_4_gram259_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram257_right 0 0 1 10 (16944069611682) false).map Grid.toRows)
private def box17503_4_gram259_left : Option (Grid 11) := box17503_4_gram259_leftRows.map Grid.ofRows
private theorem box17503_4_gram259_left_eq : splitChild? row17503Orientation.signs box17503_4_gram257_right 0 0 1 10 (16944069611682) false = box17503_4_gram259_left := by decide +kernel

private def box17503_4_gram259_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram257_right 0 0 1 10 (16944069611682) true).map Grid.toRows)
private def box17503_4_gram259_right : Option (Grid 11) := box17503_4_gram259_rightRows.map Grid.ofRows
private theorem box17503_4_gram259_right_eq : splitChild? row17503Orientation.signs box17503_4_gram257_right 0 0 1 10 (16944069611682) true = box17503_4_gram259_right := by decide +kernel

private def box17503_4_gram260_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram259_left.bind (run row17503Orientation.signs 3 0xa87387a1a381))).map Grid.toRows)
private def box17503_4_gram260_run0 : Option (Grid 11) := box17503_4_gram260_run0Rows.map Grid.ofRows
private theorem box17503_4_gram260_run0_eq : (box17503_4_gram259_left.bind (run row17503Orientation.signs 3 0xa87387a1a381)) = box17503_4_gram260_run0 := by decide +kernel

private theorem box17503_4_gram260_run : box17503_4_gram259_left.bind (run row17503Orientation.signs 3 0xa87387a1a381) = box17503_4_gram260_run0 :=
  box17503_4_gram260_run0_eq

def box17503_4_gram260 : Tree 11 := .close 3 0xa87387a1a381
private theorem box17503_4_gram260_checked : box17503_4_gram260.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram259_left = true :=
  Tree.checkToFrom_close_eq box17503_4_gram260_run (by decide +kernel)

private theorem box17503_4_gram261_run : box17503_4_gram259_right.bind (run row17503Orientation.signs 0 0x0) = box17503_4_gram259_right :=
  run_from_zero row17503Orientation.signs 0 box17503_4_gram259_right

private def box17503_4_gram261_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram259_right 0 0 8 10 (-68207780939867) false).map Grid.toRows)
private def box17503_4_gram261_left : Option (Grid 11) := box17503_4_gram261_leftRows.map Grid.ofRows
private theorem box17503_4_gram261_left_eq : splitChild? row17503Orientation.signs box17503_4_gram259_right 0 0 8 10 (-68207780939867) false = box17503_4_gram261_left := by decide +kernel

private def box17503_4_gram261_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram259_right 0 0 8 10 (-68207780939867) true).map Grid.toRows)
private def box17503_4_gram261_right : Option (Grid 11) := box17503_4_gram261_rightRows.map Grid.ofRows
private theorem box17503_4_gram261_right_eq : splitChild? row17503Orientation.signs box17503_4_gram259_right 0 0 8 10 (-68207780939867) true = box17503_4_gram261_right := by decide +kernel

private def box17503_4_gram262_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram261_left.bind (run row17503Orientation.signs 8 0x91849183934284a142a13271a2517251425121a043a781a7a1875187a087927697a49384a08387a175a184a174a154a174814381a081a871a371a25172518731843171a851a881a7a187518787a575a151a8518353a8a381))).map Grid.toRows)
private def box17503_4_gram262_run0 : Option (Grid 11) := box17503_4_gram262_run0Rows.map Grid.ofRows
private theorem box17503_4_gram262_run0_eq : (box17503_4_gram261_left.bind (run row17503Orientation.signs 8 0x91849183934284a142a13271a2517251425121a043a781a7a1875187a087927697a49384a08387a175a184a174a154a174814381a081a871a371a25172518731843171a851a881a7a187518787a575a151a8518353a8a381)) = box17503_4_gram262_run0 := by decide +kernel

private def box17503_4_gram262_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram262_run0.bind (run row17503Orientation.signs 8 0x91849183934284a142a13271a2517251425121a043a781a7a1875187a087927697a49384a08387a175a184a174a154a174814381a081a871a371a25172518731843171a851a881a7))).map Grid.toRows)
private def box17503_4_gram262_run8 : Option (Grid 11) := box17503_4_gram262_run8Rows.map Grid.ofRows
private theorem box17503_4_gram262_run8_eq : (box17503_4_gram262_run0.bind (run row17503Orientation.signs 8 0x91849183934284a142a13271a2517251425121a043a781a7a1875187a087927697a49384a08387a175a184a174a154a174814381a081a871a371a25172518731843171a851a881a7)) = box17503_4_gram262_run8 := by decide +kernel

private def box17503_4_gram262_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram262_run8.bind (run row17503Orientation.signs 8 0x91849183934284a142a13271a2517251425121a043a781a7a1875187a087927697a49384a08387a175a184a174a154a174814381a081a871))).map Grid.toRows)
private def box17503_4_gram262_run16 : Option (Grid 11) := box17503_4_gram262_run16Rows.map Grid.ofRows
private theorem box17503_4_gram262_run16_eq : (box17503_4_gram262_run8.bind (run row17503Orientation.signs 8 0x91849183934284a142a13271a2517251425121a043a781a7a1875187a087927697a49384a08387a175a184a174a154a174814381a081a871)) = box17503_4_gram262_run16 := by decide +kernel

private def box17503_4_gram262_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram262_run16.bind (run row17503Orientation.signs 8 0x91849183934284a142a13271a2517251425121a043a781a7a1875187a087927697a49384a08387a1))).map Grid.toRows)
private def box17503_4_gram262_run24 : Option (Grid 11) := box17503_4_gram262_run24Rows.map Grid.ofRows
private theorem box17503_4_gram262_run24_eq : (box17503_4_gram262_run16.bind (run row17503Orientation.signs 8 0x91849183934284a142a13271a2517251425121a043a781a7a1875187a087927697a49384a08387a1)) = box17503_4_gram262_run24 := by decide +kernel

private def box17503_4_gram262_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram262_run24.bind (run row17503Orientation.signs 8 0x91849183934284a142a13271a2517251425121a043a781a7))).map Grid.toRows)
private def box17503_4_gram262_run32 : Option (Grid 11) := box17503_4_gram262_run32Rows.map Grid.ofRows
private theorem box17503_4_gram262_run32_eq : (box17503_4_gram262_run24.bind (run row17503Orientation.signs 8 0x91849183934284a142a13271a2517251425121a043a781a7)) = box17503_4_gram262_run32 := by decide +kernel

private def box17503_4_gram262_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram262_run32.bind (run row17503Orientation.signs 4 0x91849183934284a1))).map Grid.toRows)
private def box17503_4_gram262_run40 : Option (Grid 11) := box17503_4_gram262_run40Rows.map Grid.ofRows
private theorem box17503_4_gram262_run40_eq : (box17503_4_gram262_run32.bind (run row17503Orientation.signs 4 0x91849183934284a1)) = box17503_4_gram262_run40 := by decide +kernel

private theorem box17503_4_gram262_run : box17503_4_gram261_left.bind (run row17503Orientation.signs 44 0x91849183934284a142a13271a2517251425121a043a781a7a1875187a087927697a49384a08387a175a184a174a154a174814381a081a871a371a25172518731843171a851a881a7a187518787a575a151a8518353a8a381) = box17503_4_gram262_run40 :=
  run_from_eq row17503Orientation.signs 8 36 0x91849183934284a142a13271a2517251425121a043a781a7a1875187a087927697a49384a08387a175a184a174a154a174814381a081a871a371a25172518731843171a851a881a7a187518787a575a151a8518353a8a381 box17503_4_gram262_run0_eq (run_from_eq row17503Orientation.signs 8 28 0x91849183934284a142a13271a2517251425121a043a781a7a1875187a087927697a49384a08387a175a184a174a154a174814381a081a871a371a25172518731843171a851a881a7 box17503_4_gram262_run8_eq (run_from_eq row17503Orientation.signs 8 20 0x91849183934284a142a13271a2517251425121a043a781a7a1875187a087927697a49384a08387a175a184a174a154a174814381a081a871 box17503_4_gram262_run16_eq (run_from_eq row17503Orientation.signs 8 12 0x91849183934284a142a13271a2517251425121a043a781a7a1875187a087927697a49384a08387a1 box17503_4_gram262_run24_eq (run_from_eq row17503Orientation.signs 8 4 0x91849183934284a142a13271a2517251425121a043a781a7 box17503_4_gram262_run32_eq (box17503_4_gram262_run40_eq)))))

def box17503_4_gram262 : Tree 11 := .close 44 0x91849183934284a142a13271a2517251425121a043a781a7a1875187a087927697a49384a08387a175a184a174a154a174814381a081a871a371a25172518731843171a851a881a7a187518787a575a151a8518353a8a381
private theorem box17503_4_gram262_checked : box17503_4_gram262.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram261_left = true :=
  Tree.checkToFrom_close_eq box17503_4_gram262_run (by decide +kernel)

private def box17503_4_gram263_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram261_right.bind (run row17503Orientation.signs 3 0xa87387a1a381))).map Grid.toRows)
private def box17503_4_gram263_run0 : Option (Grid 11) := box17503_4_gram263_run0Rows.map Grid.ofRows
private theorem box17503_4_gram263_run0_eq : (box17503_4_gram261_right.bind (run row17503Orientation.signs 3 0xa87387a1a381)) = box17503_4_gram263_run0 := by decide +kernel

private theorem box17503_4_gram263_run : box17503_4_gram261_right.bind (run row17503Orientation.signs 3 0xa87387a1a381) = box17503_4_gram263_run0 :=
  box17503_4_gram263_run0_eq

def box17503_4_gram263 : Tree 11 := .close 3 0xa87387a1a381
private theorem box17503_4_gram263_checked : box17503_4_gram263.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram261_right = true :=
  Tree.checkToFrom_close_eq box17503_4_gram263_run (by decide +kernel)

def box17503_4_gram261 : Tree 11 := .split 0 0x0 8 10 (-68207780939867) box17503_4_gram262 box17503_4_gram263
private theorem box17503_4_gram261_checked : box17503_4_gram261.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram259_right = true :=
  Tree.checkToFrom_split_eq box17503_4_gram261_run box17503_4_gram261_left_eq box17503_4_gram261_right_eq box17503_4_gram262_checked box17503_4_gram263_checked

def box17503_4_gram259 : Tree 11 := .split 0 0x0 1 10 (16944069611682) box17503_4_gram260 box17503_4_gram261
private theorem box17503_4_gram259_checked : box17503_4_gram259.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram257_right = true :=
  Tree.checkToFrom_split_eq box17503_4_gram259_run box17503_4_gram259_left_eq box17503_4_gram259_right_eq box17503_4_gram260_checked box17503_4_gram261_checked

def box17503_4_gram257 : Tree 11 := .split 0 0x0 1 8 (146745554032128) box17503_4_gram258 box17503_4_gram259
private theorem box17503_4_gram257_checked : box17503_4_gram257.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram256_left = true :=
  Tree.checkToFrom_split_eq box17503_4_gram257_run box17503_4_gram257_left_eq box17503_4_gram257_right_eq box17503_4_gram258_checked box17503_4_gram259_checked

private def box17503_4_gram264_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram256_right.bind (run row17503Orientation.signs 7 0x31a881a7a38787a3a87387a1a381))).map Grid.toRows)
private def box17503_4_gram264_run0 : Option (Grid 11) := box17503_4_gram264_run0Rows.map Grid.ofRows
private theorem box17503_4_gram264_run0_eq : (box17503_4_gram256_right.bind (run row17503Orientation.signs 7 0x31a881a7a38787a3a87387a1a381)) = box17503_4_gram264_run0 := by decide +kernel

private theorem box17503_4_gram264_run : box17503_4_gram256_right.bind (run row17503Orientation.signs 7 0x31a881a7a38787a3a87387a1a381) = box17503_4_gram264_run0 :=
  box17503_4_gram264_run0_eq

def box17503_4_gram264 : Tree 11 := .close 7 0x31a881a7a38787a3a87387a1a381
private theorem box17503_4_gram264_checked : box17503_4_gram264.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram256_right = true :=
  Tree.checkToFrom_close_eq box17503_4_gram264_run (by decide +kernel)

def box17503_4_gram256 : Tree 11 := .split 1 0xa371 8 10 (-42575925275775) box17503_4_gram257 box17503_4_gram264
private theorem box17503_4_gram256_checked : box17503_4_gram256.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram255_left = true :=
  Tree.checkToFrom_split_eq box17503_4_gram256_run box17503_4_gram256_left_eq box17503_4_gram256_right_eq box17503_4_gram257_checked box17503_4_gram264_checked

private theorem box17503_4_gram265_run : box17503_4_gram255_right.bind (run row17503Orientation.signs 0 0x0) = box17503_4_gram255_right :=
  run_from_zero row17503Orientation.signs 0 box17503_4_gram255_right

private def box17503_4_gram265_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram255_right 0 0 8 10 (-42575925275775) false).map Grid.toRows)
private def box17503_4_gram265_left : Option (Grid 11) := box17503_4_gram265_leftRows.map Grid.ofRows
private theorem box17503_4_gram265_left_eq : splitChild? row17503Orientation.signs box17503_4_gram255_right 0 0 8 10 (-42575925275775) false = box17503_4_gram265_left := by decide +kernel

private def box17503_4_gram265_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram255_right 0 0 8 10 (-42575925275775) true).map Grid.toRows)
private def box17503_4_gram265_right : Option (Grid 11) := box17503_4_gram265_rightRows.map Grid.ofRows
private theorem box17503_4_gram265_right_eq : splitChild? row17503Orientation.signs box17503_4_gram255_right 0 0 8 10 (-42575925275775) true = box17503_4_gram265_right := by decide +kernel

private theorem box17503_4_gram266_run : box17503_4_gram265_left.bind (run row17503Orientation.signs 0 0x0) = box17503_4_gram265_left :=
  run_from_zero row17503Orientation.signs 0 box17503_4_gram265_left

private def box17503_4_gram266_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram265_left 0 0 1 8 (146745554032128) false).map Grid.toRows)
private def box17503_4_gram266_left : Option (Grid 11) := box17503_4_gram266_leftRows.map Grid.ofRows
private theorem box17503_4_gram266_left_eq : splitChild? row17503Orientation.signs box17503_4_gram265_left 0 0 1 8 (146745554032128) false = box17503_4_gram266_left := by decide +kernel

private def box17503_4_gram266_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram265_left 0 0 1 8 (146745554032128) true).map Grid.toRows)
private def box17503_4_gram266_right : Option (Grid 11) := box17503_4_gram266_rightRows.map Grid.ofRows
private theorem box17503_4_gram266_right_eq : splitChild? row17503Orientation.signs box17503_4_gram265_left 0 0 1 8 (146745554032128) true = box17503_4_gram266_right := by decide +kernel

private def box17503_4_gram267_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram266_left.bind (run row17503Orientation.signs 1 0x8031))).map Grid.toRows)
private def box17503_4_gram267_run0 : Option (Grid 11) := box17503_4_gram267_run0Rows.map Grid.ofRows
private theorem box17503_4_gram267_run0_eq : (box17503_4_gram266_left.bind (run row17503Orientation.signs 1 0x8031)) = box17503_4_gram267_run0 := by decide +kernel

private theorem box17503_4_gram267_run : box17503_4_gram266_left.bind (run row17503Orientation.signs 1 0x8031) = box17503_4_gram267_run0 :=
  box17503_4_gram267_run0_eq

private def box17503_4_gram267_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram267_run0 0 0 1 10 (68207780939866) false).map Grid.toRows)
private def box17503_4_gram267_left : Option (Grid 11) := box17503_4_gram267_leftRows.map Grid.ofRows
private theorem box17503_4_gram267_left_eq : splitChild? row17503Orientation.signs box17503_4_gram267_run0 0 0 1 10 (68207780939866) false = box17503_4_gram267_left := by decide +kernel

private def box17503_4_gram267_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram267_run0 0 0 1 10 (68207780939866) true).map Grid.toRows)
private def box17503_4_gram267_right : Option (Grid 11) := box17503_4_gram267_rightRows.map Grid.ofRows
private theorem box17503_4_gram267_right_eq : splitChild? row17503Orientation.signs box17503_4_gram267_run0 0 0 1 10 (68207780939866) true = box17503_4_gram267_right := by decide +kernel

private def box17503_4_gram268_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram267_left.bind (run row17503Orientation.signs 3 0xa87387a1a381))).map Grid.toRows)
private def box17503_4_gram268_run0 : Option (Grid 11) := box17503_4_gram268_run0Rows.map Grid.ofRows
private theorem box17503_4_gram268_run0_eq : (box17503_4_gram267_left.bind (run row17503Orientation.signs 3 0xa87387a1a381)) = box17503_4_gram268_run0 := by decide +kernel

private theorem box17503_4_gram268_run : box17503_4_gram267_left.bind (run row17503Orientation.signs 3 0xa87387a1a381) = box17503_4_gram268_run0 :=
  box17503_4_gram268_run0_eq

def box17503_4_gram268 : Tree 11 := .close 3 0xa87387a1a381
private theorem box17503_4_gram268_checked : box17503_4_gram268.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram267_left = true :=
  Tree.checkToFrom_close_eq box17503_4_gram268_run (by decide +kernel)

private def box17503_4_gram269_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram267_right.bind (run row17503Orientation.signs 2 0xa371a041))).map Grid.toRows)
private def box17503_4_gram269_run0 : Option (Grid 11) := box17503_4_gram269_run0Rows.map Grid.ofRows
private theorem box17503_4_gram269_run0_eq : (box17503_4_gram267_right.bind (run row17503Orientation.signs 2 0xa371a041)) = box17503_4_gram269_run0 := by decide +kernel

private theorem box17503_4_gram269_run : box17503_4_gram267_right.bind (run row17503Orientation.signs 2 0xa371a041) = box17503_4_gram269_run0 :=
  box17503_4_gram269_run0_eq

private def box17503_4_gram269_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram269_run0 0 0 8 10 (-68207780939867) false).map Grid.toRows)
private def box17503_4_gram269_left : Option (Grid 11) := box17503_4_gram269_leftRows.map Grid.ofRows
private theorem box17503_4_gram269_left_eq : splitChild? row17503Orientation.signs box17503_4_gram269_run0 0 0 8 10 (-68207780939867) false = box17503_4_gram269_left := by decide +kernel

private def box17503_4_gram269_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram269_run0 0 0 8 10 (-68207780939867) true).map Grid.toRows)
private def box17503_4_gram269_right : Option (Grid 11) := box17503_4_gram269_rightRows.map Grid.ofRows
private theorem box17503_4_gram269_right_eq : splitChild? row17503Orientation.signs box17503_4_gram269_run0 0 0 8 10 (-68207780939867) true = box17503_4_gram269_right := by decide +kernel

private def box17503_4_gram270_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram269_left.bind (run row17503Orientation.signs 8 0xa28582a1a28582a1a28582a1a25151a8518353a8a083a381))).map Grid.toRows)
private def box17503_4_gram270_run0 : Option (Grid 11) := box17503_4_gram270_run0Rows.map Grid.ofRows
private theorem box17503_4_gram270_run0_eq : (box17503_4_gram269_left.bind (run row17503Orientation.signs 8 0xa28582a1a28582a1a28582a1a25151a8518353a8a083a381)) = box17503_4_gram270_run0 := by decide +kernel

private def box17503_4_gram270_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram270_run0.bind (run row17503Orientation.signs 4 0xa28582a1a28582a1))).map Grid.toRows)
private def box17503_4_gram270_run8 : Option (Grid 11) := box17503_4_gram270_run8Rows.map Grid.ofRows
private theorem box17503_4_gram270_run8_eq : (box17503_4_gram270_run0.bind (run row17503Orientation.signs 4 0xa28582a1a28582a1)) = box17503_4_gram270_run8 := by decide +kernel

private theorem box17503_4_gram270_run : box17503_4_gram269_left.bind (run row17503Orientation.signs 12 0xa28582a1a28582a1a28582a1a25151a8518353a8a083a381) = box17503_4_gram270_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0xa28582a1a28582a1a28582a1a25151a8518353a8a083a381 box17503_4_gram270_run0_eq (box17503_4_gram270_run8_eq)

private def box17503_4_gram270_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram270_run8 0 0 1 8 (121934801418028) false).map Grid.toRows)
private def box17503_4_gram270_left : Option (Grid 11) := box17503_4_gram270_leftRows.map Grid.ofRows
private theorem box17503_4_gram270_left_eq : splitChild? row17503Orientation.signs box17503_4_gram270_run8 0 0 1 8 (121934801418028) false = box17503_4_gram270_left := by decide +kernel

private def box17503_4_gram270_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram270_run8 0 0 1 8 (121934801418028) true).map Grid.toRows)
private def box17503_4_gram270_right : Option (Grid 11) := box17503_4_gram270_rightRows.map Grid.ofRows
private theorem box17503_4_gram270_right_eq : splitChild? row17503Orientation.signs box17503_4_gram270_run8 0 0 1 8 (121934801418028) true = box17503_4_gram270_right := by decide +kernel

private def box17503_4_gram271_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram270_left.bind (run row17503Orientation.signs 3 0xa87387a18731))).map Grid.toRows)
private def box17503_4_gram271_run0 : Option (Grid 11) := box17503_4_gram271_run0Rows.map Grid.ofRows
private theorem box17503_4_gram271_run0_eq : (box17503_4_gram270_left.bind (run row17503Orientation.signs 3 0xa87387a18731)) = box17503_4_gram271_run0 := by decide +kernel

private theorem box17503_4_gram271_run : box17503_4_gram270_left.bind (run row17503Orientation.signs 3 0xa87387a18731) = box17503_4_gram271_run0 :=
  box17503_4_gram271_run0_eq

def box17503_4_gram271 : Tree 11 := .close 3 0xa87387a18731
private theorem box17503_4_gram271_checked : box17503_4_gram271.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram270_left = true :=
  Tree.checkToFrom_close_eq box17503_4_gram271_run (by decide +kernel)

private def box17503_4_gram272_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram270_right.bind (run row17503Orientation.signs 8 0x976297a192a172a19781a251a92121a05187a0879276a2857285a97487a175a174a197817481873182a075a871a851a8a285918487a384a182a1a381a0818031))).map Grid.toRows)
private def box17503_4_gram272_run0 : Option (Grid 11) := box17503_4_gram272_run0Rows.map Grid.ofRows
private theorem box17503_4_gram272_run0_eq : (box17503_4_gram270_right.bind (run row17503Orientation.signs 8 0x976297a192a172a19781a251a92121a05187a0879276a2857285a97487a175a174a197817481873182a075a871a851a8a285918487a384a182a1a381a0818031)) = box17503_4_gram272_run0 := by decide +kernel

private def box17503_4_gram272_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram272_run0.bind (run row17503Orientation.signs 8 0x976297a192a172a19781a251a92121a05187a0879276a2857285a97487a175a174a197817481873182a075a871a851a8))).map Grid.toRows)
private def box17503_4_gram272_run8 : Option (Grid 11) := box17503_4_gram272_run8Rows.map Grid.ofRows
private theorem box17503_4_gram272_run8_eq : (box17503_4_gram272_run0.bind (run row17503Orientation.signs 8 0x976297a192a172a19781a251a92121a05187a0879276a2857285a97487a175a174a197817481873182a075a871a851a8)) = box17503_4_gram272_run8 := by decide +kernel

private def box17503_4_gram272_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram272_run8.bind (run row17503Orientation.signs 8 0x976297a192a172a19781a251a92121a05187a0879276a2857285a97487a175a1))).map Grid.toRows)
private def box17503_4_gram272_run16 : Option (Grid 11) := box17503_4_gram272_run16Rows.map Grid.ofRows
private theorem box17503_4_gram272_run16_eq : (box17503_4_gram272_run8.bind (run row17503Orientation.signs 8 0x976297a192a172a19781a251a92121a05187a0879276a2857285a97487a175a1)) = box17503_4_gram272_run16 := by decide +kernel

private def box17503_4_gram272_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram272_run16.bind (run row17503Orientation.signs 8 0x976297a192a172a19781a251a92121a0))).map Grid.toRows)
private def box17503_4_gram272_run24 : Option (Grid 11) := box17503_4_gram272_run24Rows.map Grid.ofRows
private theorem box17503_4_gram272_run24_eq : (box17503_4_gram272_run16.bind (run row17503Orientation.signs 8 0x976297a192a172a19781a251a92121a0)) = box17503_4_gram272_run24 := by decide +kernel

private theorem box17503_4_gram272_run : box17503_4_gram270_right.bind (run row17503Orientation.signs 32 0x976297a192a172a19781a251a92121a05187a0879276a2857285a97487a175a174a197817481873182a075a871a851a8a285918487a384a182a1a381a0818031) = box17503_4_gram272_run24 :=
  run_from_eq row17503Orientation.signs 8 24 0x976297a192a172a19781a251a92121a05187a0879276a2857285a97487a175a174a197817481873182a075a871a851a8a285918487a384a182a1a381a0818031 box17503_4_gram272_run0_eq (run_from_eq row17503Orientation.signs 8 16 0x976297a192a172a19781a251a92121a05187a0879276a2857285a97487a175a174a197817481873182a075a871a851a8 box17503_4_gram272_run8_eq (run_from_eq row17503Orientation.signs 8 8 0x976297a192a172a19781a251a92121a05187a0879276a2857285a97487a175a1 box17503_4_gram272_run16_eq (box17503_4_gram272_run24_eq)))

def box17503_4_gram272 : Tree 11 := .close 32 0x976297a192a172a19781a251a92121a05187a0879276a2857285a97487a175a174a197817481873182a075a871a851a8a285918487a384a182a1a381a0818031
private theorem box17503_4_gram272_checked : box17503_4_gram272.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram270_right = true :=
  Tree.checkToFrom_close_eq box17503_4_gram272_run (by decide +kernel)

def box17503_4_gram270 : Tree 11 := .split 12 0xa28582a1a28582a1a28582a1a25151a8518353a8a083a381 1 8 (121934801418028) box17503_4_gram271 box17503_4_gram272
private theorem box17503_4_gram270_checked : box17503_4_gram270.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram269_left = true :=
  Tree.checkToFrom_split_eq box17503_4_gram270_run box17503_4_gram270_left_eq box17503_4_gram270_right_eq box17503_4_gram271_checked box17503_4_gram272_checked

private def box17503_4_gram273_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram269_right.bind (run row17503Orientation.signs 8 0x817387a1873171a887a3a3718731a3212130321071a821a8a28587a382a02130321021a8a28582a02130321021a8a28582a0a28582a0a285a07382a1a37171a8a28587a382a1a371a251873171a851a870a887a35183a081a371873153a871a887a3a083a381))).map Grid.toRows)
private def box17503_4_gram273_run0 : Option (Grid 11) := box17503_4_gram273_run0Rows.map Grid.ofRows
private theorem box17503_4_gram273_run0_eq : (box17503_4_gram269_right.bind (run row17503Orientation.signs 8 0x817387a1873171a887a3a3718731a3212130321071a821a8a28587a382a02130321021a8a28582a02130321021a8a28582a0a28582a0a285a07382a1a37171a8a28587a382a1a371a251873171a851a870a887a35183a081a371873153a871a887a3a083a381)) = box17503_4_gram273_run0 := by decide +kernel

private def box17503_4_gram273_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram273_run0.bind (run row17503Orientation.signs 8 0x817387a1873171a887a3a3718731a3212130321071a821a8a28587a382a02130321021a8a28582a02130321021a8a28582a0a28582a0a285a07382a1a37171a8a28587a382a1a371a251873171a851a870a887a35183))).map Grid.toRows)
private def box17503_4_gram273_run8 : Option (Grid 11) := box17503_4_gram273_run8Rows.map Grid.ofRows
private theorem box17503_4_gram273_run8_eq : (box17503_4_gram273_run0.bind (run row17503Orientation.signs 8 0x817387a1873171a887a3a3718731a3212130321071a821a8a28587a382a02130321021a8a28582a02130321021a8a28582a0a28582a0a285a07382a1a37171a8a28587a382a1a371a251873171a851a870a887a35183)) = box17503_4_gram273_run8 := by decide +kernel

private def box17503_4_gram273_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram273_run8.bind (run row17503Orientation.signs 8 0x817387a1873171a887a3a3718731a3212130321071a821a8a28587a382a02130321021a8a28582a02130321021a8a28582a0a28582a0a285a07382a1a37171a8a28587a382a1))).map Grid.toRows)
private def box17503_4_gram273_run16 : Option (Grid 11) := box17503_4_gram273_run16Rows.map Grid.ofRows
private theorem box17503_4_gram273_run16_eq : (box17503_4_gram273_run8.bind (run row17503Orientation.signs 8 0x817387a1873171a887a3a3718731a3212130321071a821a8a28587a382a02130321021a8a28582a02130321021a8a28582a0a28582a0a285a07382a1a37171a8a28587a382a1)) = box17503_4_gram273_run16 := by decide +kernel

private def box17503_4_gram273_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram273_run16.bind (run row17503Orientation.signs 8 0x817387a1873171a887a3a3718731a3212130321071a821a8a28587a382a02130321021a8a28582a02130321021a8a28582a0a28582a0))).map Grid.toRows)
private def box17503_4_gram273_run24 : Option (Grid 11) := box17503_4_gram273_run24Rows.map Grid.ofRows
private theorem box17503_4_gram273_run24_eq : (box17503_4_gram273_run16.bind (run row17503Orientation.signs 8 0x817387a1873171a887a3a3718731a3212130321071a821a8a28587a382a02130321021a8a28582a02130321021a8a28582a0a28582a0)) = box17503_4_gram273_run24 := by decide +kernel

private def box17503_4_gram273_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram273_run24.bind (run row17503Orientation.signs 8 0x817387a1873171a887a3a3718731a3212130321071a821a8a28587a382a02130321021a8a285))).map Grid.toRows)
private def box17503_4_gram273_run32 : Option (Grid 11) := box17503_4_gram273_run32Rows.map Grid.ofRows
private theorem box17503_4_gram273_run32_eq : (box17503_4_gram273_run24.bind (run row17503Orientation.signs 8 0x817387a1873171a887a3a3718731a3212130321071a821a8a28587a382a02130321021a8a285)) = box17503_4_gram273_run32 := by decide +kernel

private def box17503_4_gram273_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram273_run32.bind (run row17503Orientation.signs 8 0x817387a1873171a887a3a3718731a3212130321071a8))).map Grid.toRows)
private def box17503_4_gram273_run40 : Option (Grid 11) := box17503_4_gram273_run40Rows.map Grid.ofRows
private theorem box17503_4_gram273_run40_eq : (box17503_4_gram273_run32.bind (run row17503Orientation.signs 8 0x817387a1873171a887a3a3718731a3212130321071a8)) = box17503_4_gram273_run40 := by decide +kernel

private def box17503_4_gram273_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram273_run40.bind (run row17503Orientation.signs 3 0x817387a18731))).map Grid.toRows)
private def box17503_4_gram273_run48 : Option (Grid 11) := box17503_4_gram273_run48Rows.map Grid.ofRows
private theorem box17503_4_gram273_run48_eq : (box17503_4_gram273_run40.bind (run row17503Orientation.signs 3 0x817387a18731)) = box17503_4_gram273_run48 := by decide +kernel

private theorem box17503_4_gram273_run : box17503_4_gram269_right.bind (run row17503Orientation.signs 51 0x817387a1873171a887a3a3718731a3212130321071a821a8a28587a382a02130321021a8a28582a02130321021a8a28582a0a28582a0a285a07382a1a37171a8a28587a382a1a371a251873171a851a870a887a35183a081a371873153a871a887a3a083a381) = box17503_4_gram273_run48 :=
  run_from_eq row17503Orientation.signs 8 43 0x817387a1873171a887a3a3718731a3212130321071a821a8a28587a382a02130321021a8a28582a02130321021a8a28582a0a28582a0a285a07382a1a37171a8a28587a382a1a371a251873171a851a870a887a35183a081a371873153a871a887a3a083a381 box17503_4_gram273_run0_eq (run_from_eq row17503Orientation.signs 8 35 0x817387a1873171a887a3a3718731a3212130321071a821a8a28587a382a02130321021a8a28582a02130321021a8a28582a0a28582a0a285a07382a1a37171a8a28587a382a1a371a251873171a851a870a887a35183 box17503_4_gram273_run8_eq (run_from_eq row17503Orientation.signs 8 27 0x817387a1873171a887a3a3718731a3212130321071a821a8a28587a382a02130321021a8a28582a02130321021a8a28582a0a28582a0a285a07382a1a37171a8a28587a382a1 box17503_4_gram273_run16_eq (run_from_eq row17503Orientation.signs 8 19 0x817387a1873171a887a3a3718731a3212130321071a821a8a28587a382a02130321021a8a28582a02130321021a8a28582a0a28582a0 box17503_4_gram273_run24_eq (run_from_eq row17503Orientation.signs 8 11 0x817387a1873171a887a3a3718731a3212130321071a821a8a28587a382a02130321021a8a285 box17503_4_gram273_run32_eq (run_from_eq row17503Orientation.signs 8 3 0x817387a1873171a887a3a3718731a3212130321071a8 box17503_4_gram273_run40_eq (box17503_4_gram273_run48_eq))))))

def box17503_4_gram273 : Tree 11 := .close 51 0x817387a1873171a887a3a3718731a3212130321071a821a8a28587a382a02130321021a8a28582a02130321021a8a28582a0a28582a0a285a07382a1a37171a8a28587a382a1a371a251873171a851a870a887a35183a081a371873153a871a887a3a083a381
private theorem box17503_4_gram273_checked : box17503_4_gram273.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram269_right = true :=
  Tree.checkToFrom_close_eq box17503_4_gram273_run (by decide +kernel)

def box17503_4_gram269 : Tree 11 := .split 2 0xa371a041 8 10 (-68207780939867) box17503_4_gram270 box17503_4_gram273
private theorem box17503_4_gram269_checked : box17503_4_gram269.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram267_right = true :=
  Tree.checkToFrom_split_eq box17503_4_gram269_run box17503_4_gram269_left_eq box17503_4_gram269_right_eq box17503_4_gram270_checked box17503_4_gram273_checked

def box17503_4_gram267 : Tree 11 := .split 1 0x8031 1 10 (68207780939866) box17503_4_gram268 box17503_4_gram269
private theorem box17503_4_gram267_checked : box17503_4_gram267.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram266_left = true :=
  Tree.checkToFrom_split_eq box17503_4_gram267_run box17503_4_gram267_left_eq box17503_4_gram267_right_eq box17503_4_gram268_checked box17503_4_gram269_checked

private def box17503_4_gram274_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram266_right.bind (run row17503Orientation.signs 2 0x91838431))).map Grid.toRows)
private def box17503_4_gram274_run0 : Option (Grid 11) := box17503_4_gram274_run0Rows.map Grid.ofRows
private theorem box17503_4_gram274_run0_eq : (box17503_4_gram266_right.bind (run row17503Orientation.signs 2 0x91838431)) = box17503_4_gram274_run0 := by decide +kernel

private theorem box17503_4_gram274_run : box17503_4_gram266_right.bind (run row17503Orientation.signs 2 0x91838431) = box17503_4_gram274_run0 :=
  box17503_4_gram274_run0_eq

private def box17503_4_gram274_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram274_run0 0 0 1 10 (68207780939866) false).map Grid.toRows)
private def box17503_4_gram274_left : Option (Grid 11) := box17503_4_gram274_leftRows.map Grid.ofRows
private theorem box17503_4_gram274_left_eq : splitChild? row17503Orientation.signs box17503_4_gram274_run0 0 0 1 10 (68207780939866) false = box17503_4_gram274_left := by decide +kernel

private def box17503_4_gram274_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram274_run0 0 0 1 10 (68207780939866) true).map Grid.toRows)
private def box17503_4_gram274_right : Option (Grid 11) := box17503_4_gram274_rightRows.map Grid.ofRows
private theorem box17503_4_gram274_right_eq : splitChild? row17503Orientation.signs box17503_4_gram274_run0 0 0 1 10 (68207780939866) true = box17503_4_gram274_right := by decide +kernel

private theorem box17503_4_gram275_run : box17503_4_gram274_left.bind (run row17503Orientation.signs 0 0x0) = box17503_4_gram274_left :=
  run_from_zero row17503Orientation.signs 0 box17503_4_gram274_left

private def box17503_4_gram275_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram274_left 0 0 8 10 (-68207780939867) false).map Grid.toRows)
private def box17503_4_gram275_left : Option (Grid 11) := box17503_4_gram275_leftRows.map Grid.ofRows
private theorem box17503_4_gram275_left_eq : splitChild? row17503Orientation.signs box17503_4_gram274_left 0 0 8 10 (-68207780939867) false = box17503_4_gram275_left := by decide +kernel

private def box17503_4_gram275_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram274_left 0 0 8 10 (-68207780939867) true).map Grid.toRows)
private def box17503_4_gram275_right : Option (Grid 11) := box17503_4_gram275_rightRows.map Grid.ofRows
private theorem box17503_4_gram275_right_eq : splitChild? row17503Orientation.signs box17503_4_gram274_left 0 0 8 10 (-68207780939867) true = box17503_4_gram275_right := by decide +kernel

private def box17503_4_gram276_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram275_left.bind (run row17503Orientation.signs 2 0x53a8a381))).map Grid.toRows)
private def box17503_4_gram276_run0 : Option (Grid 11) := box17503_4_gram276_run0Rows.map Grid.ofRows
private theorem box17503_4_gram276_run0_eq : (box17503_4_gram275_left.bind (run row17503Orientation.signs 2 0x53a8a381)) = box17503_4_gram276_run0 := by decide +kernel

private theorem box17503_4_gram276_run : box17503_4_gram275_left.bind (run row17503Orientation.signs 2 0x53a8a381) = box17503_4_gram276_run0 :=
  box17503_4_gram276_run0_eq

private def box17503_4_gram276_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram276_run0 0 0 1 8 (171556306646228) false).map Grid.toRows)
private def box17503_4_gram276_left : Option (Grid 11) := box17503_4_gram276_leftRows.map Grid.ofRows
private theorem box17503_4_gram276_left_eq : splitChild? row17503Orientation.signs box17503_4_gram276_run0 0 0 1 8 (171556306646228) false = box17503_4_gram276_left := by decide +kernel

private def box17503_4_gram276_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram276_run0 0 0 1 8 (171556306646228) true).map Grid.toRows)
private def box17503_4_gram276_right : Option (Grid 11) := box17503_4_gram276_rightRows.map Grid.ofRows
private theorem box17503_4_gram276_right_eq : splitChild? row17503Orientation.signs box17503_4_gram276_run0 0 0 1 8 (171556306646228) true = box17503_4_gram276_right := by decide +kernel

private def box17503_4_gram277_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram276_left.bind (run row17503Orientation.signs 8 0x92a1a291a251a92121a021a9a1875187a0879276728591a49184a97487a175a184a174a182a197817481a081a871a251873171a851a870a887a391835183a083a3819381a0818031))).map Grid.toRows)
private def box17503_4_gram277_run0 : Option (Grid 11) := box17503_4_gram277_run0Rows.map Grid.ofRows
private theorem box17503_4_gram277_run0_eq : (box17503_4_gram276_left.bind (run row17503Orientation.signs 8 0x92a1a291a251a92121a021a9a1875187a0879276728591a49184a97487a175a184a174a182a197817481a081a871a251873171a851a870a887a391835183a083a3819381a0818031)) = box17503_4_gram277_run0 := by decide +kernel

private def box17503_4_gram277_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram277_run0.bind (run row17503Orientation.signs 8 0x92a1a291a251a92121a021a9a1875187a0879276728591a49184a97487a175a184a174a182a197817481a081a871a251873171a851a870a8))).map Grid.toRows)
private def box17503_4_gram277_run8 : Option (Grid 11) := box17503_4_gram277_run8Rows.map Grid.ofRows
private theorem box17503_4_gram277_run8_eq : (box17503_4_gram277_run0.bind (run row17503Orientation.signs 8 0x92a1a291a251a92121a021a9a1875187a0879276728591a49184a97487a175a184a174a182a197817481a081a871a251873171a851a870a8)) = box17503_4_gram277_run8 := by decide +kernel

private def box17503_4_gram277_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram277_run8.bind (run row17503Orientation.signs 8 0x92a1a291a251a92121a021a9a1875187a0879276728591a49184a97487a175a184a174a182a19781))).map Grid.toRows)
private def box17503_4_gram277_run16 : Option (Grid 11) := box17503_4_gram277_run16Rows.map Grid.ofRows
private theorem box17503_4_gram277_run16_eq : (box17503_4_gram277_run8.bind (run row17503Orientation.signs 8 0x92a1a291a251a92121a021a9a1875187a0879276728591a49184a97487a175a184a174a182a19781)) = box17503_4_gram277_run16 := by decide +kernel

private def box17503_4_gram277_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram277_run16.bind (run row17503Orientation.signs 8 0x92a1a291a251a92121a021a9a1875187a0879276728591a4))).map Grid.toRows)
private def box17503_4_gram277_run24 : Option (Grid 11) := box17503_4_gram277_run24Rows.map Grid.ofRows
private theorem box17503_4_gram277_run24_eq : (box17503_4_gram277_run16.bind (run row17503Orientation.signs 8 0x92a1a291a251a92121a021a9a1875187a0879276728591a4)) = box17503_4_gram277_run24 := by decide +kernel

private def box17503_4_gram277_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram277_run24.bind (run row17503Orientation.signs 4 0x92a1a291a251a921))).map Grid.toRows)
private def box17503_4_gram277_run32 : Option (Grid 11) := box17503_4_gram277_run32Rows.map Grid.ofRows
private theorem box17503_4_gram277_run32_eq : (box17503_4_gram277_run24.bind (run row17503Orientation.signs 4 0x92a1a291a251a921)) = box17503_4_gram277_run32 := by decide +kernel

private theorem box17503_4_gram277_run : box17503_4_gram276_left.bind (run row17503Orientation.signs 36 0x92a1a291a251a92121a021a9a1875187a0879276728591a49184a97487a175a184a174a182a197817481a081a871a251873171a851a870a887a391835183a083a3819381a0818031) = box17503_4_gram277_run32 :=
  run_from_eq row17503Orientation.signs 8 28 0x92a1a291a251a92121a021a9a1875187a0879276728591a49184a97487a175a184a174a182a197817481a081a871a251873171a851a870a887a391835183a083a3819381a0818031 box17503_4_gram277_run0_eq (run_from_eq row17503Orientation.signs 8 20 0x92a1a291a251a92121a021a9a1875187a0879276728591a49184a97487a175a184a174a182a197817481a081a871a251873171a851a870a8 box17503_4_gram277_run8_eq (run_from_eq row17503Orientation.signs 8 12 0x92a1a291a251a92121a021a9a1875187a0879276728591a49184a97487a175a184a174a182a19781 box17503_4_gram277_run16_eq (run_from_eq row17503Orientation.signs 8 4 0x92a1a291a251a92121a021a9a1875187a0879276728591a4 box17503_4_gram277_run24_eq (box17503_4_gram277_run32_eq))))

def box17503_4_gram277 : Tree 11 := .close 36 0x92a1a291a251a92121a021a9a1875187a0879276728591a49184a97487a175a184a174a182a197817481a081a871a251873171a851a870a887a391835183a083a3819381a0818031
private theorem box17503_4_gram277_checked : box17503_4_gram277.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram276_left = true :=
  Tree.checkToFrom_close_eq box17503_4_gram277_run (by decide +kernel)

private def box17503_4_gram278_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram276_right.bind (run row17503Orientation.signs 8 0x9183938191835183938153a887a39183a38184318031))).map Grid.toRows)
private def box17503_4_gram278_run0 : Option (Grid 11) := box17503_4_gram278_run0Rows.map Grid.ofRows
private theorem box17503_4_gram278_run0_eq : (box17503_4_gram276_right.bind (run row17503Orientation.signs 8 0x9183938191835183938153a887a39183a38184318031)) = box17503_4_gram278_run0 := by decide +kernel

private def box17503_4_gram278_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram278_run0.bind (run row17503Orientation.signs 3 0x918393819183))).map Grid.toRows)
private def box17503_4_gram278_run8 : Option (Grid 11) := box17503_4_gram278_run8Rows.map Grid.ofRows
private theorem box17503_4_gram278_run8_eq : (box17503_4_gram278_run0.bind (run row17503Orientation.signs 3 0x918393819183)) = box17503_4_gram278_run8 := by decide +kernel

private theorem box17503_4_gram278_run : box17503_4_gram276_right.bind (run row17503Orientation.signs 11 0x9183938191835183938153a887a39183a38184318031) = box17503_4_gram278_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0x9183938191835183938153a887a39183a38184318031 box17503_4_gram278_run0_eq (box17503_4_gram278_run8_eq)

private def box17503_4_gram278_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram278_run8 0 0 1 10 (55391853107820) false).map Grid.toRows)
private def box17503_4_gram278_left : Option (Grid 11) := box17503_4_gram278_leftRows.map Grid.ofRows
private theorem box17503_4_gram278_left_eq : splitChild? row17503Orientation.signs box17503_4_gram278_run8 0 0 1 10 (55391853107820) false = box17503_4_gram278_left := by decide +kernel

private def box17503_4_gram278_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram278_run8 0 0 1 10 (55391853107820) true).map Grid.toRows)
private def box17503_4_gram278_right : Option (Grid 11) := box17503_4_gram278_rightRows.map Grid.ofRows
private theorem box17503_4_gram278_right_eq : splitChild? row17503Orientation.signs box17503_4_gram278_run8 0 0 1 10 (55391853107820) true = box17503_4_gram278_right := by decide +kernel

private def box17503_4_gram279_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram278_left.bind (run row17503Orientation.signs 8 0xa94292a142a1a291a2514251a92121a0512021a950879276a974a07375a174a154a197817481a371a251725175a871a85187a08791849183708387a175a184a19381))).map Grid.toRows)
private def box17503_4_gram279_run0 : Option (Grid 11) := box17503_4_gram279_run0Rows.map Grid.ofRows
private theorem box17503_4_gram279_run0_eq : (box17503_4_gram278_left.bind (run row17503Orientation.signs 8 0xa94292a142a1a291a2514251a92121a0512021a950879276a974a07375a174a154a197817481a371a251725175a871a85187a08791849183708387a175a184a19381)) = box17503_4_gram279_run0 := by decide +kernel

private def box17503_4_gram279_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram279_run0.bind (run row17503Orientation.signs 8 0xa94292a142a1a291a2514251a92121a0512021a950879276a974a07375a174a154a197817481a371a251725175a871a85187))).map Grid.toRows)
private def box17503_4_gram279_run8 : Option (Grid 11) := box17503_4_gram279_run8Rows.map Grid.ofRows
private theorem box17503_4_gram279_run8_eq : (box17503_4_gram279_run0.bind (run row17503Orientation.signs 8 0xa94292a142a1a291a2514251a92121a0512021a950879276a974a07375a174a154a197817481a371a251725175a871a85187)) = box17503_4_gram279_run8 := by decide +kernel

private def box17503_4_gram279_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram279_run8.bind (run row17503Orientation.signs 8 0xa94292a142a1a291a2514251a92121a0512021a950879276a974a07375a174a154a1))).map Grid.toRows)
private def box17503_4_gram279_run16 : Option (Grid 11) := box17503_4_gram279_run16Rows.map Grid.ofRows
private theorem box17503_4_gram279_run16_eq : (box17503_4_gram279_run8.bind (run row17503Orientation.signs 8 0xa94292a142a1a291a2514251a92121a0512021a950879276a974a07375a174a154a1)) = box17503_4_gram279_run16 := by decide +kernel

private def box17503_4_gram279_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram279_run16.bind (run row17503Orientation.signs 8 0xa94292a142a1a291a2514251a92121a05120))).map Grid.toRows)
private def box17503_4_gram279_run24 : Option (Grid 11) := box17503_4_gram279_run24Rows.map Grid.ofRows
private theorem box17503_4_gram279_run24_eq : (box17503_4_gram279_run16.bind (run row17503Orientation.signs 8 0xa94292a142a1a291a2514251a92121a05120)) = box17503_4_gram279_run24 := by decide +kernel

private def box17503_4_gram279_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram279_run24.bind (run row17503Orientation.signs 1 0xa942))).map Grid.toRows)
private def box17503_4_gram279_run32 : Option (Grid 11) := box17503_4_gram279_run32Rows.map Grid.ofRows
private theorem box17503_4_gram279_run32_eq : (box17503_4_gram279_run24.bind (run row17503Orientation.signs 1 0xa942)) = box17503_4_gram279_run32 := by decide +kernel

private theorem box17503_4_gram279_run : box17503_4_gram278_left.bind (run row17503Orientation.signs 33 0xa94292a142a1a291a2514251a92121a0512021a950879276a974a07375a174a154a197817481a371a251725175a871a85187a08791849183708387a175a184a19381) = box17503_4_gram279_run32 :=
  run_from_eq row17503Orientation.signs 8 25 0xa94292a142a1a291a2514251a92121a0512021a950879276a974a07375a174a154a197817481a371a251725175a871a85187a08791849183708387a175a184a19381 box17503_4_gram279_run0_eq (run_from_eq row17503Orientation.signs 8 17 0xa94292a142a1a291a2514251a92121a0512021a950879276a974a07375a174a154a197817481a371a251725175a871a85187 box17503_4_gram279_run8_eq (run_from_eq row17503Orientation.signs 8 9 0xa94292a142a1a291a2514251a92121a0512021a950879276a974a07375a174a154a1 box17503_4_gram279_run16_eq (run_from_eq row17503Orientation.signs 8 1 0xa94292a142a1a291a2514251a92121a05120 box17503_4_gram279_run24_eq (box17503_4_gram279_run32_eq))))

def box17503_4_gram279 : Tree 11 := .close 33 0xa94292a142a1a291a2514251a92121a0512021a950879276a974a07375a174a154a197817481a371a251725175a871a85187a08791849183708387a175a184a19381
private theorem box17503_4_gram279_checked : box17503_4_gram279.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram278_left = true :=
  Tree.checkToFrom_close_eq box17503_4_gram279_run (by decide +kernel)

private def box17503_4_gram280_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram278_right.bind (run row17503Orientation.signs 8 0x512021a95087927697a4a97475a174a1a251725121a0518797a471a475a174a17481a25151a8a0875183708387a153a8918487a3a07384a1a381))).map Grid.toRows)
private def box17503_4_gram280_run0 : Option (Grid 11) := box17503_4_gram280_run0Rows.map Grid.ofRows
private theorem box17503_4_gram280_run0_eq : (box17503_4_gram278_right.bind (run row17503Orientation.signs 8 0x512021a95087927697a4a97475a174a1a251725121a0518797a471a475a174a17481a25151a8a0875183708387a153a8918487a3a07384a1a381)) = box17503_4_gram280_run0 := by decide +kernel

private def box17503_4_gram280_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram280_run0.bind (run row17503Orientation.signs 8 0x512021a95087927697a4a97475a174a1a251725121a0518797a471a475a174a17481a25151a8a0875183))).map Grid.toRows)
private def box17503_4_gram280_run8 : Option (Grid 11) := box17503_4_gram280_run8Rows.map Grid.ofRows
private theorem box17503_4_gram280_run8_eq : (box17503_4_gram280_run0.bind (run row17503Orientation.signs 8 0x512021a95087927697a4a97475a174a1a251725121a0518797a471a475a174a17481a25151a8a0875183)) = box17503_4_gram280_run8 := by decide +kernel

private def box17503_4_gram280_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram280_run8.bind (run row17503Orientation.signs 8 0x512021a95087927697a4a97475a174a1a251725121a0518797a4))).map Grid.toRows)
private def box17503_4_gram280_run16 : Option (Grid 11) := box17503_4_gram280_run16Rows.map Grid.ofRows
private theorem box17503_4_gram280_run16_eq : (box17503_4_gram280_run8.bind (run row17503Orientation.signs 8 0x512021a95087927697a4a97475a174a1a251725121a0518797a4)) = box17503_4_gram280_run16 := by decide +kernel

private def box17503_4_gram280_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram280_run16.bind (run row17503Orientation.signs 5 0x512021a95087927697a4))).map Grid.toRows)
private def box17503_4_gram280_run24 : Option (Grid 11) := box17503_4_gram280_run24Rows.map Grid.ofRows
private theorem box17503_4_gram280_run24_eq : (box17503_4_gram280_run16.bind (run row17503Orientation.signs 5 0x512021a95087927697a4)) = box17503_4_gram280_run24 := by decide +kernel

private theorem box17503_4_gram280_run : box17503_4_gram278_right.bind (run row17503Orientation.signs 29 0x512021a95087927697a4a97475a174a1a251725121a0518797a471a475a174a17481a25151a8a0875183708387a153a8918487a3a07384a1a381) = box17503_4_gram280_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0x512021a95087927697a4a97475a174a1a251725121a0518797a471a475a174a17481a25151a8a0875183708387a153a8918487a3a07384a1a381 box17503_4_gram280_run0_eq (run_from_eq row17503Orientation.signs 8 13 0x512021a95087927697a4a97475a174a1a251725121a0518797a471a475a174a17481a25151a8a0875183 box17503_4_gram280_run8_eq (run_from_eq row17503Orientation.signs 8 5 0x512021a95087927697a4a97475a174a1a251725121a0518797a4 box17503_4_gram280_run16_eq (box17503_4_gram280_run24_eq)))

def box17503_4_gram280 : Tree 11 := .close 29 0x512021a95087927697a4a97475a174a1a251725121a0518797a471a475a174a17481a25151a8a0875183708387a153a8918487a3a07384a1a381
private theorem box17503_4_gram280_checked : box17503_4_gram280.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram278_right = true :=
  Tree.checkToFrom_close_eq box17503_4_gram280_run (by decide +kernel)

def box17503_4_gram278 : Tree 11 := .split 11 0x9183938191835183938153a887a39183a38184318031 1 10 (55391853107820) box17503_4_gram279 box17503_4_gram280
private theorem box17503_4_gram278_checked : box17503_4_gram278.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram276_right = true :=
  Tree.checkToFrom_split_eq box17503_4_gram278_run box17503_4_gram278_left_eq box17503_4_gram278_right_eq box17503_4_gram279_checked box17503_4_gram280_checked

def box17503_4_gram276 : Tree 11 := .split 2 0x53a8a381 1 8 (171556306646228) box17503_4_gram277 box17503_4_gram278
private theorem box17503_4_gram276_checked : box17503_4_gram276.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram275_left = true :=
  Tree.checkToFrom_split_eq box17503_4_gram276_run box17503_4_gram276_left_eq box17503_4_gram276_right_eq box17503_4_gram277_checked box17503_4_gram278_checked

private theorem box17503_4_gram281_run : box17503_4_gram275_right.bind (run row17503Orientation.signs 0 0x0) = box17503_4_gram275_right :=
  run_from_zero row17503Orientation.signs 0 box17503_4_gram275_right

private def box17503_4_gram281_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram275_right 0 0 1 8 (171556306646228) false).map Grid.toRows)
private def box17503_4_gram281_left : Option (Grid 11) := box17503_4_gram281_leftRows.map Grid.ofRows
private theorem box17503_4_gram281_left_eq : splitChild? row17503Orientation.signs box17503_4_gram275_right 0 0 1 8 (171556306646228) false = box17503_4_gram281_left := by decide +kernel

private def box17503_4_gram281_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram275_right 0 0 1 8 (171556306646228) true).map Grid.toRows)
private def box17503_4_gram281_right : Option (Grid 11) := box17503_4_gram281_rightRows.map Grid.ofRows
private theorem box17503_4_gram281_right_eq : splitChild? row17503Orientation.signs box17503_4_gram275_right 0 0 1 8 (171556306646228) true = box17503_4_gram281_right := by decide +kernel

private def box17503_4_gram282_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram281_left.bind (run row17503Orientation.signs 3 0xa87387a1a381))).map Grid.toRows)
private def box17503_4_gram282_run0 : Option (Grid 11) := box17503_4_gram282_run0Rows.map Grid.ofRows
private theorem box17503_4_gram282_run0_eq : (box17503_4_gram281_left.bind (run row17503Orientation.signs 3 0xa87387a1a381)) = box17503_4_gram282_run0 := by decide +kernel

private theorem box17503_4_gram282_run : box17503_4_gram281_left.bind (run row17503Orientation.signs 3 0xa87387a1a381) = box17503_4_gram282_run0 :=
  box17503_4_gram282_run0_eq

def box17503_4_gram282 : Tree 11 := .close 3 0xa87387a1a381
private theorem box17503_4_gram282_checked : box17503_4_gram282.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram281_left = true :=
  Tree.checkToFrom_close_eq box17503_4_gram282_run (by decide +kernel)

private def box17503_4_gram283_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram281_right.bind (run row17503Orientation.signs 8 0x21a991a892769785a974957474a154a19781a251725175a871a851a881a7a1879183518387a17481a871873153a871a887a3a3818431))).map Grid.toRows)
private def box17503_4_gram283_run0 : Option (Grid 11) := box17503_4_gram283_run0Rows.map Grid.ofRows
private theorem box17503_4_gram283_run0_eq : (box17503_4_gram281_right.bind (run row17503Orientation.signs 8 0x21a991a892769785a974957474a154a19781a251725175a871a851a881a7a1879183518387a17481a871873153a871a887a3a3818431)) = box17503_4_gram283_run0 := by decide +kernel

private def box17503_4_gram283_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram283_run0.bind (run row17503Orientation.signs 8 0x21a991a892769785a974957474a154a19781a251725175a871a851a881a7a1879183518387a1))).map Grid.toRows)
private def box17503_4_gram283_run8 : Option (Grid 11) := box17503_4_gram283_run8Rows.map Grid.ofRows
private theorem box17503_4_gram283_run8_eq : (box17503_4_gram283_run0.bind (run row17503Orientation.signs 8 0x21a991a892769785a974957474a154a19781a251725175a871a851a881a7a1879183518387a1)) = box17503_4_gram283_run8 := by decide +kernel

private def box17503_4_gram283_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram283_run8.bind (run row17503Orientation.signs 8 0x21a991a892769785a974957474a154a19781a2517251))).map Grid.toRows)
private def box17503_4_gram283_run16 : Option (Grid 11) := box17503_4_gram283_run16Rows.map Grid.ofRows
private theorem box17503_4_gram283_run16_eq : (box17503_4_gram283_run8.bind (run row17503Orientation.signs 8 0x21a991a892769785a974957474a154a19781a2517251)) = box17503_4_gram283_run16 := by decide +kernel

private def box17503_4_gram283_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram283_run16.bind (run row17503Orientation.signs 3 0x21a991a89276))).map Grid.toRows)
private def box17503_4_gram283_run24 : Option (Grid 11) := box17503_4_gram283_run24Rows.map Grid.ofRows
private theorem box17503_4_gram283_run24_eq : (box17503_4_gram283_run16.bind (run row17503Orientation.signs 3 0x21a991a89276)) = box17503_4_gram283_run24 := by decide +kernel

private theorem box17503_4_gram283_run : box17503_4_gram281_right.bind (run row17503Orientation.signs 27 0x21a991a892769785a974957474a154a19781a251725175a871a851a881a7a1879183518387a17481a871873153a871a887a3a3818431) = box17503_4_gram283_run24 :=
  run_from_eq row17503Orientation.signs 8 19 0x21a991a892769785a974957474a154a19781a251725175a871a851a881a7a1879183518387a17481a871873153a871a887a3a3818431 box17503_4_gram283_run0_eq (run_from_eq row17503Orientation.signs 8 11 0x21a991a892769785a974957474a154a19781a251725175a871a851a881a7a1879183518387a1 box17503_4_gram283_run8_eq (run_from_eq row17503Orientation.signs 8 3 0x21a991a892769785a974957474a154a19781a2517251 box17503_4_gram283_run16_eq (box17503_4_gram283_run24_eq)))

def box17503_4_gram283 : Tree 11 := .close 27 0x21a991a892769785a974957474a154a19781a251725175a871a851a881a7a1879183518387a17481a871873153a871a887a3a3818431
private theorem box17503_4_gram283_checked : box17503_4_gram283.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram281_right = true :=
  Tree.checkToFrom_close_eq box17503_4_gram283_run (by decide +kernel)

def box17503_4_gram281 : Tree 11 := .split 0 0x0 1 8 (171556306646228) box17503_4_gram282 box17503_4_gram283
private theorem box17503_4_gram281_checked : box17503_4_gram281.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram275_right = true :=
  Tree.checkToFrom_split_eq box17503_4_gram281_run box17503_4_gram281_left_eq box17503_4_gram281_right_eq box17503_4_gram282_checked box17503_4_gram283_checked

def box17503_4_gram275 : Tree 11 := .split 0 0x0 8 10 (-68207780939867) box17503_4_gram276 box17503_4_gram281
private theorem box17503_4_gram275_checked : box17503_4_gram275.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram274_left = true :=
  Tree.checkToFrom_split_eq box17503_4_gram275_run box17503_4_gram275_left_eq box17503_4_gram275_right_eq box17503_4_gram276_checked box17503_4_gram281_checked

private def box17503_4_gram284_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram274_right.bind (run row17503Orientation.signs 2 0x51a4a371))).map Grid.toRows)
private def box17503_4_gram284_run0 : Option (Grid 11) := box17503_4_gram284_run0Rows.map Grid.ofRows
private theorem box17503_4_gram284_run0_eq : (box17503_4_gram274_right.bind (run row17503Orientation.signs 2 0x51a4a371)) = box17503_4_gram284_run0 := by decide +kernel

private theorem box17503_4_gram284_run : box17503_4_gram274_right.bind (run row17503Orientation.signs 2 0x51a4a371) = box17503_4_gram284_run0 :=
  box17503_4_gram284_run0_eq

private def box17503_4_gram284_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram284_run0 0 0 8 10 (-68207780939867) false).map Grid.toRows)
private def box17503_4_gram284_left : Option (Grid 11) := box17503_4_gram284_leftRows.map Grid.ofRows
private theorem box17503_4_gram284_left_eq : splitChild? row17503Orientation.signs box17503_4_gram284_run0 0 0 8 10 (-68207780939867) false = box17503_4_gram284_left := by decide +kernel

private def box17503_4_gram284_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram284_run0 0 0 8 10 (-68207780939867) true).map Grid.toRows)
private def box17503_4_gram284_right : Option (Grid 11) := box17503_4_gram284_rightRows.map Grid.ofRows
private theorem box17503_4_gram284_right_eq : splitChild? row17503Orientation.signs box17503_4_gram284_run0 0 0 8 10 (-68207780939867) true = box17503_4_gram284_right := by decide +kernel

private theorem box17503_4_gram285_run : box17503_4_gram284_left.bind (run row17503Orientation.signs 0 0x0) = box17503_4_gram284_left :=
  run_from_zero row17503Orientation.signs 0 box17503_4_gram284_left

private def box17503_4_gram285_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram284_left 0 0 1 8 (171556306646228) false).map Grid.toRows)
private def box17503_4_gram285_left : Option (Grid 11) := box17503_4_gram285_leftRows.map Grid.ofRows
private theorem box17503_4_gram285_left_eq : splitChild? row17503Orientation.signs box17503_4_gram284_left 0 0 1 8 (171556306646228) false = box17503_4_gram285_left := by decide +kernel

private def box17503_4_gram285_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram284_left 0 0 1 8 (171556306646228) true).map Grid.toRows)
private def box17503_4_gram285_right : Option (Grid 11) := box17503_4_gram285_rightRows.map Grid.ofRows
private theorem box17503_4_gram285_right_eq : splitChild? row17503Orientation.signs box17503_4_gram284_left 0 0 1 8 (171556306646228) true = box17503_4_gram285_right := by decide +kernel

private def box17503_4_gram286_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram285_left.bind (run row17503Orientation.signs 8 0xa52121a0a1205120a21021a950879276a28572859184a97475a174a1978184a082a05187a087a28571a487a14081745182a0a08787a575a154a1a25151a870a891835183a081403153a8a08384a1a381938143818031))).map Grid.toRows)
private def box17503_4_gram286_run0 : Option (Grid 11) := box17503_4_gram286_run0Rows.map Grid.ofRows
private theorem box17503_4_gram286_run0_eq : (box17503_4_gram285_left.bind (run row17503Orientation.signs 8 0xa52121a0a1205120a21021a950879276a28572859184a97475a174a1978184a082a05187a087a28571a487a14081745182a0a08787a575a154a1a25151a870a891835183a081403153a8a08384a1a381938143818031)) = box17503_4_gram286_run0 := by decide +kernel

private def box17503_4_gram286_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram286_run0.bind (run row17503Orientation.signs 8 0xa52121a0a1205120a21021a950879276a28572859184a97475a174a1978184a082a05187a087a28571a487a14081745182a0a08787a575a154a1a25151a870a891835183a081))).map Grid.toRows)
private def box17503_4_gram286_run8 : Option (Grid 11) := box17503_4_gram286_run8Rows.map Grid.ofRows
private theorem box17503_4_gram286_run8_eq : (box17503_4_gram286_run0.bind (run row17503Orientation.signs 8 0xa52121a0a1205120a21021a950879276a28572859184a97475a174a1978184a082a05187a087a28571a487a14081745182a0a08787a575a154a1a25151a870a891835183a081)) = box17503_4_gram286_run8 := by decide +kernel

private def box17503_4_gram286_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram286_run8.bind (run row17503Orientation.signs 8 0xa52121a0a1205120a21021a950879276a28572859184a97475a174a1978184a082a05187a087a28571a487a14081745182a0a08787a5))).map Grid.toRows)
private def box17503_4_gram286_run16 : Option (Grid 11) := box17503_4_gram286_run16Rows.map Grid.ofRows
private theorem box17503_4_gram286_run16_eq : (box17503_4_gram286_run8.bind (run row17503Orientation.signs 8 0xa52121a0a1205120a21021a950879276a28572859184a97475a174a1978184a082a05187a087a28571a487a14081745182a0a08787a5)) = box17503_4_gram286_run16 := by decide +kernel

private def box17503_4_gram286_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram286_run16.bind (run row17503Orientation.signs 8 0xa52121a0a1205120a21021a950879276a28572859184a97475a174a1978184a082a05187a087))).map Grid.toRows)
private def box17503_4_gram286_run24 : Option (Grid 11) := box17503_4_gram286_run24Rows.map Grid.ofRows
private theorem box17503_4_gram286_run24_eq : (box17503_4_gram286_run16.bind (run row17503Orientation.signs 8 0xa52121a0a1205120a21021a950879276a28572859184a97475a174a1978184a082a05187a087)) = box17503_4_gram286_run24 := by decide +kernel

private def box17503_4_gram286_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram286_run24.bind (run row17503Orientation.signs 8 0xa52121a0a1205120a21021a950879276a28572859184))).map Grid.toRows)
private def box17503_4_gram286_run32 : Option (Grid 11) := box17503_4_gram286_run32Rows.map Grid.ofRows
private theorem box17503_4_gram286_run32_eq : (box17503_4_gram286_run24.bind (run row17503Orientation.signs 8 0xa52121a0a1205120a21021a950879276a28572859184)) = box17503_4_gram286_run32 := by decide +kernel

private def box17503_4_gram286_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram286_run32.bind (run row17503Orientation.signs 3 0xa52121a0a120))).map Grid.toRows)
private def box17503_4_gram286_run40 : Option (Grid 11) := box17503_4_gram286_run40Rows.map Grid.ofRows
private theorem box17503_4_gram286_run40_eq : (box17503_4_gram286_run32.bind (run row17503Orientation.signs 3 0xa52121a0a120)) = box17503_4_gram286_run40 := by decide +kernel

private theorem box17503_4_gram286_run : box17503_4_gram285_left.bind (run row17503Orientation.signs 43 0xa52121a0a1205120a21021a950879276a28572859184a97475a174a1978184a082a05187a087a28571a487a14081745182a0a08787a575a154a1a25151a870a891835183a081403153a8a08384a1a381938143818031) = box17503_4_gram286_run40 :=
  run_from_eq row17503Orientation.signs 8 35 0xa52121a0a1205120a21021a950879276a28572859184a97475a174a1978184a082a05187a087a28571a487a14081745182a0a08787a575a154a1a25151a870a891835183a081403153a8a08384a1a381938143818031 box17503_4_gram286_run0_eq (run_from_eq row17503Orientation.signs 8 27 0xa52121a0a1205120a21021a950879276a28572859184a97475a174a1978184a082a05187a087a28571a487a14081745182a0a08787a575a154a1a25151a870a891835183a081 box17503_4_gram286_run8_eq (run_from_eq row17503Orientation.signs 8 19 0xa52121a0a1205120a21021a950879276a28572859184a97475a174a1978184a082a05187a087a28571a487a14081745182a0a08787a5 box17503_4_gram286_run16_eq (run_from_eq row17503Orientation.signs 8 11 0xa52121a0a1205120a21021a950879276a28572859184a97475a174a1978184a082a05187a087 box17503_4_gram286_run24_eq (run_from_eq row17503Orientation.signs 8 3 0xa52121a0a1205120a21021a950879276a28572859184 box17503_4_gram286_run32_eq (box17503_4_gram286_run40_eq)))))

def box17503_4_gram286 : Tree 11 := .close 43 0xa52121a0a1205120a21021a950879276a28572859184a97475a174a1978184a082a05187a087a28571a487a14081745182a0a08787a575a154a1a25151a870a891835183a081403153a8a08384a1a381938143818031
private theorem box17503_4_gram286_checked : box17503_4_gram286.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram285_left = true :=
  Tree.checkToFrom_close_eq box17503_4_gram286_run (by decide +kernel)

private def box17503_4_gram287_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram285_right.bind (run row17503Orientation.signs 2 0x84318031))).map Grid.toRows)
private def box17503_4_gram287_run0 : Option (Grid 11) := box17503_4_gram287_run0Rows.map Grid.ofRows
private theorem box17503_4_gram287_run0_eq : (box17503_4_gram285_right.bind (run row17503Orientation.signs 2 0x84318031)) = box17503_4_gram287_run0 := by decide +kernel

private theorem box17503_4_gram287_run : box17503_4_gram285_right.bind (run row17503Orientation.signs 2 0x84318031) = box17503_4_gram287_run0 :=
  box17503_4_gram287_run0_eq

private def box17503_4_gram287_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram287_run0 0 0 1 10 (81023708771912) false).map Grid.toRows)
private def box17503_4_gram287_left : Option (Grid 11) := box17503_4_gram287_leftRows.map Grid.ofRows
private theorem box17503_4_gram287_left_eq : splitChild? row17503Orientation.signs box17503_4_gram287_run0 0 0 1 10 (81023708771912) false = box17503_4_gram287_left := by decide +kernel

private def box17503_4_gram287_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram287_run0 0 0 1 10 (81023708771912) true).map Grid.toRows)
private def box17503_4_gram287_right : Option (Grid 11) := box17503_4_gram287_rightRows.map Grid.ofRows
private theorem box17503_4_gram287_right_eq : splitChild? row17503Orientation.signs box17503_4_gram287_run0 0 0 1 10 (81023708771912) true = box17503_4_gram287_right := by decide +kernel

private def box17503_4_gram288_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram287_left.bind (run row17503Orientation.signs 4 0x54a151a8a083a381))).map Grid.toRows)
private def box17503_4_gram288_run0 : Option (Grid 11) := box17503_4_gram288_run0Rows.map Grid.ofRows
private theorem box17503_4_gram288_run0_eq : (box17503_4_gram287_left.bind (run row17503Orientation.signs 4 0x54a151a8a083a381)) = box17503_4_gram288_run0 := by decide +kernel

private theorem box17503_4_gram288_run : box17503_4_gram287_left.bind (run row17503Orientation.signs 4 0x54a151a8a083a381) = box17503_4_gram288_run0 :=
  box17503_4_gram288_run0_eq

private def box17503_4_gram288_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram288_run0 0 0 8 10 (-81023708771913) false).map Grid.toRows)
private def box17503_4_gram288_left : Option (Grid 11) := box17503_4_gram288_leftRows.map Grid.ofRows
private theorem box17503_4_gram288_left_eq : splitChild? row17503Orientation.signs box17503_4_gram288_run0 0 0 8 10 (-81023708771913) false = box17503_4_gram288_left := by decide +kernel

private def box17503_4_gram288_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram288_run0 0 0 8 10 (-81023708771913) true).map Grid.toRows)
private def box17503_4_gram288_right : Option (Grid 11) := box17503_4_gram288_rightRows.map Grid.ofRows
private theorem box17503_4_gram288_right_eq : splitChild? row17503Orientation.signs box17503_4_gram288_run0 0 0 8 10 (-81023708771913) true = box17503_4_gram288_right := by decide +kernel

private def box17503_4_gram289_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram288_left.bind (run row17503Orientation.signs 8 0x9183934242a1a251425121a0321021a942969276a285a974725182a021a097a471a475a174a154a17481a25151a8a0879384518387a1438153a8918487a384a1a381a081))).map Grid.toRows)
private def box17503_4_gram289_run0 : Option (Grid 11) := box17503_4_gram289_run0Rows.map Grid.ofRows
private theorem box17503_4_gram289_run0_eq : (box17503_4_gram288_left.bind (run row17503Orientation.signs 8 0x9183934242a1a251425121a0321021a942969276a285a974725182a021a097a471a475a174a154a17481a25151a8a0879384518387a1438153a8918487a384a1a381a081)) = box17503_4_gram289_run0 := by decide +kernel

private def box17503_4_gram289_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram289_run0.bind (run row17503Orientation.signs 8 0x9183934242a1a251425121a0321021a942969276a285a974725182a021a097a471a475a174a154a17481a25151a8a08793845183))).map Grid.toRows)
private def box17503_4_gram289_run8 : Option (Grid 11) := box17503_4_gram289_run8Rows.map Grid.ofRows
private theorem box17503_4_gram289_run8_eq : (box17503_4_gram289_run0.bind (run row17503Orientation.signs 8 0x9183934242a1a251425121a0321021a942969276a285a974725182a021a097a471a475a174a154a17481a25151a8a08793845183)) = box17503_4_gram289_run8 := by decide +kernel

private def box17503_4_gram289_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram289_run8.bind (run row17503Orientation.signs 8 0x9183934242a1a251425121a0321021a942969276a285a974725182a021a097a471a475a1))).map Grid.toRows)
private def box17503_4_gram289_run16 : Option (Grid 11) := box17503_4_gram289_run16Rows.map Grid.ofRows
private theorem box17503_4_gram289_run16_eq : (box17503_4_gram289_run8.bind (run row17503Orientation.signs 8 0x9183934242a1a251425121a0321021a942969276a285a974725182a021a097a471a475a1)) = box17503_4_gram289_run16 := by decide +kernel

private def box17503_4_gram289_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram289_run16.bind (run row17503Orientation.signs 8 0x9183934242a1a251425121a0321021a942969276))).map Grid.toRows)
private def box17503_4_gram289_run24 : Option (Grid 11) := box17503_4_gram289_run24Rows.map Grid.ofRows
private theorem box17503_4_gram289_run24_eq : (box17503_4_gram289_run16.bind (run row17503Orientation.signs 8 0x9183934242a1a251425121a0321021a942969276)) = box17503_4_gram289_run24 := by decide +kernel

private def box17503_4_gram289_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram289_run24.bind (run row17503Orientation.signs 2 0x91839342))).map Grid.toRows)
private def box17503_4_gram289_run32 : Option (Grid 11) := box17503_4_gram289_run32Rows.map Grid.ofRows
private theorem box17503_4_gram289_run32_eq : (box17503_4_gram289_run24.bind (run row17503Orientation.signs 2 0x91839342)) = box17503_4_gram289_run32 := by decide +kernel

private theorem box17503_4_gram289_run : box17503_4_gram288_left.bind (run row17503Orientation.signs 34 0x9183934242a1a251425121a0321021a942969276a285a974725182a021a097a471a475a174a154a17481a25151a8a0879384518387a1438153a8918487a384a1a381a081) = box17503_4_gram289_run32 :=
  run_from_eq row17503Orientation.signs 8 26 0x9183934242a1a251425121a0321021a942969276a285a974725182a021a097a471a475a174a154a17481a25151a8a0879384518387a1438153a8918487a384a1a381a081 box17503_4_gram289_run0_eq (run_from_eq row17503Orientation.signs 8 18 0x9183934242a1a251425121a0321021a942969276a285a974725182a021a097a471a475a174a154a17481a25151a8a08793845183 box17503_4_gram289_run8_eq (run_from_eq row17503Orientation.signs 8 10 0x9183934242a1a251425121a0321021a942969276a285a974725182a021a097a471a475a1 box17503_4_gram289_run16_eq (run_from_eq row17503Orientation.signs 8 2 0x9183934242a1a251425121a0321021a942969276 box17503_4_gram289_run24_eq (box17503_4_gram289_run32_eq))))

def box17503_4_gram289 : Tree 11 := .close 34 0x9183934242a1a251425121a0321021a942969276a285a974725182a021a097a471a475a174a154a17481a25151a8a0879384518387a1438153a8918487a384a1a381a081
private theorem box17503_4_gram289_checked : box17503_4_gram289.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram288_left = true :=
  Tree.checkToFrom_close_eq box17503_4_gram289_run (by decide +kernel)

private def box17503_4_gram290_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram288_right.bind (run row17503Orientation.signs 8 0xa21021a9927697a4a97474a1a251725121a05187a08797a471a487a175a174a17451a25175a851a8918487a384a1a381a081))).map Grid.toRows)
private def box17503_4_gram290_run0 : Option (Grid 11) := box17503_4_gram290_run0Rows.map Grid.ofRows
private theorem box17503_4_gram290_run0_eq : (box17503_4_gram288_right.bind (run row17503Orientation.signs 8 0xa21021a9927697a4a97474a1a251725121a05187a08797a471a487a175a174a17451a25175a851a8918487a384a1a381a081)) = box17503_4_gram290_run0 := by decide +kernel

private def box17503_4_gram290_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram290_run0.bind (run row17503Orientation.signs 8 0xa21021a9927697a4a97474a1a251725121a05187a08797a471a487a175a174a17451))).map Grid.toRows)
private def box17503_4_gram290_run8 : Option (Grid 11) := box17503_4_gram290_run8Rows.map Grid.ofRows
private theorem box17503_4_gram290_run8_eq : (box17503_4_gram290_run0.bind (run row17503Orientation.signs 8 0xa21021a9927697a4a97474a1a251725121a05187a08797a471a487a175a174a17451)) = box17503_4_gram290_run8 := by decide +kernel

private def box17503_4_gram290_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram290_run8.bind (run row17503Orientation.signs 8 0xa21021a9927697a4a97474a1a251725121a0))).map Grid.toRows)
private def box17503_4_gram290_run16 : Option (Grid 11) := box17503_4_gram290_run16Rows.map Grid.ofRows
private theorem box17503_4_gram290_run16_eq : (box17503_4_gram290_run8.bind (run row17503Orientation.signs 8 0xa21021a9927697a4a97474a1a251725121a0)) = box17503_4_gram290_run16 := by decide +kernel

private def box17503_4_gram290_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram290_run16.bind (run row17503Orientation.signs 1 0xa210))).map Grid.toRows)
private def box17503_4_gram290_run24 : Option (Grid 11) := box17503_4_gram290_run24Rows.map Grid.ofRows
private theorem box17503_4_gram290_run24_eq : (box17503_4_gram290_run16.bind (run row17503Orientation.signs 1 0xa210)) = box17503_4_gram290_run24 := by decide +kernel

private theorem box17503_4_gram290_run : box17503_4_gram288_right.bind (run row17503Orientation.signs 25 0xa21021a9927697a4a97474a1a251725121a05187a08797a471a487a175a174a17451a25175a851a8918487a384a1a381a081) = box17503_4_gram290_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0xa21021a9927697a4a97474a1a251725121a05187a08797a471a487a175a174a17451a25175a851a8918487a384a1a381a081 box17503_4_gram290_run0_eq (run_from_eq row17503Orientation.signs 8 9 0xa21021a9927697a4a97474a1a251725121a05187a08797a471a487a175a174a17451 box17503_4_gram290_run8_eq (run_from_eq row17503Orientation.signs 8 1 0xa21021a9927697a4a97474a1a251725121a0 box17503_4_gram290_run16_eq (box17503_4_gram290_run24_eq)))

def box17503_4_gram290 : Tree 11 := .close 25 0xa21021a9927697a4a97474a1a251725121a05187a08797a471a487a175a174a17451a25175a851a8918487a384a1a381a081
private theorem box17503_4_gram290_checked : box17503_4_gram290.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram288_right = true :=
  Tree.checkToFrom_close_eq box17503_4_gram290_run (by decide +kernel)

def box17503_4_gram288 : Tree 11 := .split 4 0x54a151a8a083a381 8 10 (-81023708771913) box17503_4_gram289 box17503_4_gram290
private theorem box17503_4_gram288_checked : box17503_4_gram288.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram287_left = true :=
  Tree.checkToFrom_split_eq box17503_4_gram288_run box17503_4_gram288_left_eq box17503_4_gram288_right_eq box17503_4_gram289_checked box17503_4_gram290_checked

private def box17503_4_gram291_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram287_right.bind (run row17503Orientation.signs 4 0x54a1438151a851a4))).map Grid.toRows)
private def box17503_4_gram291_run0 : Option (Grid 11) := box17503_4_gram291_run0Rows.map Grid.ofRows
private theorem box17503_4_gram291_run0_eq : (box17503_4_gram287_right.bind (run row17503Orientation.signs 4 0x54a1438151a851a4)) = box17503_4_gram291_run0 := by decide +kernel

private theorem box17503_4_gram291_run : box17503_4_gram287_right.bind (run row17503Orientation.signs 4 0x54a1438151a851a4) = box17503_4_gram291_run0 :=
  box17503_4_gram291_run0_eq

private def box17503_4_gram291_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram291_run0 0 0 8 10 (-81023708771913) false).map Grid.toRows)
private def box17503_4_gram291_left : Option (Grid 11) := box17503_4_gram291_leftRows.map Grid.ofRows
private theorem box17503_4_gram291_left_eq : splitChild? row17503Orientation.signs box17503_4_gram291_run0 0 0 8 10 (-81023708771913) false = box17503_4_gram291_left := by decide +kernel

private def box17503_4_gram291_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram291_run0 0 0 8 10 (-81023708771913) true).map Grid.toRows)
private def box17503_4_gram291_right : Option (Grid 11) := box17503_4_gram291_rightRows.map Grid.ofRows
private theorem box17503_4_gram291_right_eq : splitChild? row17503Orientation.signs box17503_4_gram291_run0 0 0 8 10 (-81023708771913) true = box17503_4_gram291_right := by decide +kernel

private def box17503_4_gram292_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram291_left.bind (run row17503Orientation.signs 3 0xa08384a1a381))).map Grid.toRows)
private def box17503_4_gram292_run0 : Option (Grid 11) := box17503_4_gram292_run0Rows.map Grid.ofRows
private theorem box17503_4_gram292_run0_eq : (box17503_4_gram291_left.bind (run row17503Orientation.signs 3 0xa08384a1a381)) = box17503_4_gram292_run0 := by decide +kernel

private theorem box17503_4_gram292_run : box17503_4_gram291_left.bind (run row17503Orientation.signs 3 0xa08384a1a381) = box17503_4_gram292_run0 :=
  box17503_4_gram292_run0_eq

private def box17503_4_gram292_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram292_run0 0 0 1 8 (183961682953278) false).map Grid.toRows)
private def box17503_4_gram292_left : Option (Grid 11) := box17503_4_gram292_leftRows.map Grid.ofRows
private theorem box17503_4_gram292_left_eq : splitChild? row17503Orientation.signs box17503_4_gram292_run0 0 0 1 8 (183961682953278) false = box17503_4_gram292_left := by decide +kernel

private def box17503_4_gram292_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram292_run0 0 0 1 8 (183961682953278) true).map Grid.toRows)
private def box17503_4_gram292_right : Option (Grid 11) := box17503_4_gram292_rightRows.map Grid.ofRows
private theorem box17503_4_gram292_right_eq : splitChild? row17503Orientation.signs box17503_4_gram292_run0 0 0 1 8 (183961682953278) true = box17503_4_gram292_right := by decide +kernel

private def box17503_4_gram293_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram292_left.bind (run row17503Orientation.signs 8 0x512021a99276a9859785954387a175a154a1a251725175a853a851a850a89384918487a384a1a3814381a081))).map Grid.toRows)
private def box17503_4_gram293_run0 : Option (Grid 11) := box17503_4_gram293_run0Rows.map Grid.ofRows
private theorem box17503_4_gram293_run0_eq : (box17503_4_gram292_left.bind (run row17503Orientation.signs 8 0x512021a99276a9859785954387a175a154a1a251725175a853a851a850a89384918487a384a1a3814381a081)) = box17503_4_gram293_run0 := by decide +kernel

private def box17503_4_gram293_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram293_run0.bind (run row17503Orientation.signs 8 0x512021a99276a9859785954387a175a154a1a251725175a853a851a8))).map Grid.toRows)
private def box17503_4_gram293_run8 : Option (Grid 11) := box17503_4_gram293_run8Rows.map Grid.ofRows
private theorem box17503_4_gram293_run8_eq : (box17503_4_gram293_run0.bind (run row17503Orientation.signs 8 0x512021a99276a9859785954387a175a154a1a251725175a853a851a8)) = box17503_4_gram293_run8 := by decide +kernel

private def box17503_4_gram293_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram293_run8.bind (run row17503Orientation.signs 6 0x512021a99276a98597859543))).map Grid.toRows)
private def box17503_4_gram293_run16 : Option (Grid 11) := box17503_4_gram293_run16Rows.map Grid.ofRows
private theorem box17503_4_gram293_run16_eq : (box17503_4_gram293_run8.bind (run row17503Orientation.signs 6 0x512021a99276a98597859543)) = box17503_4_gram293_run16 := by decide +kernel

private theorem box17503_4_gram293_run : box17503_4_gram292_left.bind (run row17503Orientation.signs 22 0x512021a99276a9859785954387a175a154a1a251725175a853a851a850a89384918487a384a1a3814381a081) = box17503_4_gram293_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x512021a99276a9859785954387a175a154a1a251725175a853a851a850a89384918487a384a1a3814381a081 box17503_4_gram293_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x512021a99276a9859785954387a175a154a1a251725175a853a851a8 box17503_4_gram293_run8_eq (box17503_4_gram293_run16_eq))

def box17503_4_gram293 : Tree 11 := .close 22 0x512021a99276a9859785954387a175a154a1a251725175a853a851a850a89384918487a384a1a3814381a081
private theorem box17503_4_gram293_checked : box17503_4_gram293.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram292_left = true :=
  Tree.checkToFrom_close_eq box17503_4_gram293_run (by decide +kernel)

private def box17503_4_gram294_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram292_right.bind (run row17503Orientation.signs 8 0x809490a2905292a1a251a94121a091a89276a985954397a154a14381a2517251a9419031215075a853a891a851a850a89384918487a384a140a1a3814381a0818031))).map Grid.toRows)
private def box17503_4_gram294_run0 : Option (Grid 11) := box17503_4_gram294_run0Rows.map Grid.ofRows
private theorem box17503_4_gram294_run0_eq : (box17503_4_gram292_right.bind (run row17503Orientation.signs 8 0x809490a2905292a1a251a94121a091a89276a985954397a154a14381a2517251a9419031215075a853a891a851a850a89384918487a384a140a1a3814381a0818031)) = box17503_4_gram294_run0 := by decide +kernel

private def box17503_4_gram294_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram294_run0.bind (run row17503Orientation.signs 8 0x809490a2905292a1a251a94121a091a89276a985954397a154a14381a2517251a9419031215075a853a891a851a850a89384))).map Grid.toRows)
private def box17503_4_gram294_run8 : Option (Grid 11) := box17503_4_gram294_run8Rows.map Grid.ofRows
private theorem box17503_4_gram294_run8_eq : (box17503_4_gram294_run0.bind (run row17503Orientation.signs 8 0x809490a2905292a1a251a94121a091a89276a985954397a154a14381a2517251a9419031215075a853a891a851a850a89384)) = box17503_4_gram294_run8 := by decide +kernel

private def box17503_4_gram294_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram294_run8.bind (run row17503Orientation.signs 8 0x809490a2905292a1a251a94121a091a89276a985954397a154a14381a2517251a941))).map Grid.toRows)
private def box17503_4_gram294_run16 : Option (Grid 11) := box17503_4_gram294_run16Rows.map Grid.ofRows
private theorem box17503_4_gram294_run16_eq : (box17503_4_gram294_run8.bind (run row17503Orientation.signs 8 0x809490a2905292a1a251a94121a091a89276a985954397a154a14381a2517251a941)) = box17503_4_gram294_run16 := by decide +kernel

private def box17503_4_gram294_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram294_run16.bind (run row17503Orientation.signs 8 0x809490a2905292a1a251a94121a091a89276))).map Grid.toRows)
private def box17503_4_gram294_run24 : Option (Grid 11) := box17503_4_gram294_run24Rows.map Grid.ofRows
private theorem box17503_4_gram294_run24_eq : (box17503_4_gram294_run16.bind (run row17503Orientation.signs 8 0x809490a2905292a1a251a94121a091a89276)) = box17503_4_gram294_run24 := by decide +kernel

private def box17503_4_gram294_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram294_run24.bind (run row17503Orientation.signs 1 0x8094))).map Grid.toRows)
private def box17503_4_gram294_run32 : Option (Grid 11) := box17503_4_gram294_run32Rows.map Grid.ofRows
private theorem box17503_4_gram294_run32_eq : (box17503_4_gram294_run24.bind (run row17503Orientation.signs 1 0x8094)) = box17503_4_gram294_run32 := by decide +kernel

private theorem box17503_4_gram294_run : box17503_4_gram292_right.bind (run row17503Orientation.signs 33 0x809490a2905292a1a251a94121a091a89276a985954397a154a14381a2517251a9419031215075a853a891a851a850a89384918487a384a140a1a3814381a0818031) = box17503_4_gram294_run32 :=
  run_from_eq row17503Orientation.signs 8 25 0x809490a2905292a1a251a94121a091a89276a985954397a154a14381a2517251a9419031215075a853a891a851a850a89384918487a384a140a1a3814381a0818031 box17503_4_gram294_run0_eq (run_from_eq row17503Orientation.signs 8 17 0x809490a2905292a1a251a94121a091a89276a985954397a154a14381a2517251a9419031215075a853a891a851a850a89384 box17503_4_gram294_run8_eq (run_from_eq row17503Orientation.signs 8 9 0x809490a2905292a1a251a94121a091a89276a985954397a154a14381a2517251a941 box17503_4_gram294_run16_eq (run_from_eq row17503Orientation.signs 8 1 0x809490a2905292a1a251a94121a091a89276 box17503_4_gram294_run24_eq (box17503_4_gram294_run32_eq))))

def box17503_4_gram294 : Tree 11 := .close 33 0x809490a2905292a1a251a94121a091a89276a985954397a154a14381a2517251a9419031215075a853a891a851a850a89384918487a384a140a1a3814381a0818031
private theorem box17503_4_gram294_checked : box17503_4_gram294.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram292_right = true :=
  Tree.checkToFrom_close_eq box17503_4_gram294_run (by decide +kernel)

def box17503_4_gram292 : Tree 11 := .split 3 0xa08384a1a381 1 8 (183961682953278) box17503_4_gram293 box17503_4_gram294
private theorem box17503_4_gram292_checked : box17503_4_gram292.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram291_left = true :=
  Tree.checkToFrom_split_eq box17503_4_gram292_run box17503_4_gram292_left_eq box17503_4_gram292_right_eq box17503_4_gram293_checked box17503_4_gram294_checked

private def box17503_4_gram295_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram291_right.bind (run row17503Orientation.signs 8 0x4392934292a142a19381a94121a0321021a942969276a28591a27251425182a021a09276a28582a0a285a97482a0a08797a487a174a1725187a571a475a174a1a0817451a25175a851a8918487a3a08384a1a381))).map Grid.toRows)
private def box17503_4_gram295_run0 : Option (Grid 11) := box17503_4_gram295_run0Rows.map Grid.ofRows
private theorem box17503_4_gram295_run0_eq : (box17503_4_gram291_right.bind (run row17503Orientation.signs 8 0x4392934292a142a19381a94121a0321021a942969276a28591a27251425182a021a09276a28582a0a285a97482a0a08797a487a174a1725187a571a475a174a1a0817451a25175a851a8918487a3a08384a1a381)) = box17503_4_gram295_run0 := by decide +kernel

private def box17503_4_gram295_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram295_run0.bind (run row17503Orientation.signs 8 0x4392934292a142a19381a94121a0321021a942969276a28591a27251425182a021a09276a28582a0a285a97482a0a08797a487a174a1725187a571a475a174a1a0817451))).map Grid.toRows)
private def box17503_4_gram295_run8 : Option (Grid 11) := box17503_4_gram295_run8Rows.map Grid.ofRows
private theorem box17503_4_gram295_run8_eq : (box17503_4_gram295_run0.bind (run row17503Orientation.signs 8 0x4392934292a142a19381a94121a0321021a942969276a28591a27251425182a021a09276a28582a0a285a97482a0a08797a487a174a1725187a571a475a174a1a0817451)) = box17503_4_gram295_run8 := by decide +kernel

private def box17503_4_gram295_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram295_run8.bind (run row17503Orientation.signs 8 0x4392934292a142a19381a94121a0321021a942969276a28591a27251425182a021a09276a28582a0a285a97482a0a08797a487a1))).map Grid.toRows)
private def box17503_4_gram295_run16 : Option (Grid 11) := box17503_4_gram295_run16Rows.map Grid.ofRows
private theorem box17503_4_gram295_run16_eq : (box17503_4_gram295_run8.bind (run row17503Orientation.signs 8 0x4392934292a142a19381a94121a0321021a942969276a28591a27251425182a021a09276a28582a0a285a97482a0a08797a487a1)) = box17503_4_gram295_run16 := by decide +kernel

private def box17503_4_gram295_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram295_run16.bind (run row17503Orientation.signs 8 0x4392934292a142a19381a94121a0321021a942969276a28591a27251425182a021a09276))).map Grid.toRows)
private def box17503_4_gram295_run24 : Option (Grid 11) := box17503_4_gram295_run24Rows.map Grid.ofRows
private theorem box17503_4_gram295_run24_eq : (box17503_4_gram295_run16.bind (run row17503Orientation.signs 8 0x4392934292a142a19381a94121a0321021a942969276a28591a27251425182a021a09276)) = box17503_4_gram295_run24 := by decide +kernel

private def box17503_4_gram295_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram295_run24.bind (run row17503Orientation.signs 8 0x4392934292a142a19381a94121a0321021a94296))).map Grid.toRows)
private def box17503_4_gram295_run32 : Option (Grid 11) := box17503_4_gram295_run32Rows.map Grid.ofRows
private theorem box17503_4_gram295_run32_eq : (box17503_4_gram295_run24.bind (run row17503Orientation.signs 8 0x4392934292a142a19381a94121a0321021a94296)) = box17503_4_gram295_run32 := by decide +kernel

private def box17503_4_gram295_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram295_run32.bind (run row17503Orientation.signs 2 0x43929342))).map Grid.toRows)
private def box17503_4_gram295_run40 : Option (Grid 11) := box17503_4_gram295_run40Rows.map Grid.ofRows
private theorem box17503_4_gram295_run40_eq : (box17503_4_gram295_run32.bind (run row17503Orientation.signs 2 0x43929342)) = box17503_4_gram295_run40 := by decide +kernel

private theorem box17503_4_gram295_run : box17503_4_gram291_right.bind (run row17503Orientation.signs 42 0x4392934292a142a19381a94121a0321021a942969276a28591a27251425182a021a09276a28582a0a285a97482a0a08797a487a174a1725187a571a475a174a1a0817451a25175a851a8918487a3a08384a1a381) = box17503_4_gram295_run40 :=
  run_from_eq row17503Orientation.signs 8 34 0x4392934292a142a19381a94121a0321021a942969276a28591a27251425182a021a09276a28582a0a285a97482a0a08797a487a174a1725187a571a475a174a1a0817451a25175a851a8918487a3a08384a1a381 box17503_4_gram295_run0_eq (run_from_eq row17503Orientation.signs 8 26 0x4392934292a142a19381a94121a0321021a942969276a28591a27251425182a021a09276a28582a0a285a97482a0a08797a487a174a1725187a571a475a174a1a0817451 box17503_4_gram295_run8_eq (run_from_eq row17503Orientation.signs 8 18 0x4392934292a142a19381a94121a0321021a942969276a28591a27251425182a021a09276a28582a0a285a97482a0a08797a487a1 box17503_4_gram295_run16_eq (run_from_eq row17503Orientation.signs 8 10 0x4392934292a142a19381a94121a0321021a942969276a28591a27251425182a021a09276 box17503_4_gram295_run24_eq (run_from_eq row17503Orientation.signs 8 2 0x4392934292a142a19381a94121a0321021a94296 box17503_4_gram295_run32_eq (box17503_4_gram295_run40_eq)))))

def box17503_4_gram295 : Tree 11 := .close 42 0x4392934292a142a19381a94121a0321021a942969276a28591a27251425182a021a09276a28582a0a285a97482a0a08797a487a174a1725187a571a475a174a1a0817451a25175a851a8918487a3a08384a1a381
private theorem box17503_4_gram295_checked : box17503_4_gram295.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram291_right = true :=
  Tree.checkToFrom_close_eq box17503_4_gram295_run (by decide +kernel)

def box17503_4_gram291 : Tree 11 := .split 4 0x54a1438151a851a4 8 10 (-81023708771913) box17503_4_gram292 box17503_4_gram295
private theorem box17503_4_gram291_checked : box17503_4_gram291.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram287_right = true :=
  Tree.checkToFrom_split_eq box17503_4_gram291_run box17503_4_gram291_left_eq box17503_4_gram291_right_eq box17503_4_gram292_checked box17503_4_gram295_checked

def box17503_4_gram287 : Tree 11 := .split 2 0x84318031 1 10 (81023708771912) box17503_4_gram288 box17503_4_gram291
private theorem box17503_4_gram287_checked : box17503_4_gram287.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram285_right = true :=
  Tree.checkToFrom_split_eq box17503_4_gram287_run box17503_4_gram287_left_eq box17503_4_gram287_right_eq box17503_4_gram288_checked box17503_4_gram291_checked

def box17503_4_gram285 : Tree 11 := .split 0 0x0 1 8 (171556306646228) box17503_4_gram286 box17503_4_gram287
private theorem box17503_4_gram285_checked : box17503_4_gram285.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram284_left = true :=
  Tree.checkToFrom_split_eq box17503_4_gram285_run box17503_4_gram285_left_eq box17503_4_gram285_right_eq box17503_4_gram286_checked box17503_4_gram287_checked

private theorem box17503_4_gram296_run : box17503_4_gram284_right.bind (run row17503Orientation.signs 0 0x0) = box17503_4_gram284_right :=
  run_from_zero row17503Orientation.signs 0 box17503_4_gram284_right

private def box17503_4_gram296_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram284_right 0 0 1 8 (171556306646228) false).map Grid.toRows)
private def box17503_4_gram296_left : Option (Grid 11) := box17503_4_gram296_leftRows.map Grid.ofRows
private theorem box17503_4_gram296_left_eq : splitChild? row17503Orientation.signs box17503_4_gram284_right 0 0 1 8 (171556306646228) false = box17503_4_gram296_left := by decide +kernel

private def box17503_4_gram296_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram284_right 0 0 1 8 (171556306646228) true).map Grid.toRows)
private def box17503_4_gram296_right : Option (Grid 11) := box17503_4_gram296_rightRows.map Grid.ofRows
private theorem box17503_4_gram296_right_eq : splitChild? row17503Orientation.signs box17503_4_gram284_right 0 0 1 8 (171556306646228) true = box17503_4_gram296_right := by decide +kernel

private def box17503_4_gram297_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram296_left.bind (run row17503Orientation.signs 8 0xa21021a9a0879276a2857285a97497818270723075a871a8708387a174a17481873171a8918487a384a1a3818031))).map Grid.toRows)
private def box17503_4_gram297_run0 : Option (Grid 11) := box17503_4_gram297_run0Rows.map Grid.ofRows
private theorem box17503_4_gram297_run0_eq : (box17503_4_gram296_left.bind (run row17503Orientation.signs 8 0xa21021a9a0879276a2857285a97497818270723075a871a8708387a174a17481873171a8918487a384a1a3818031)) = box17503_4_gram297_run0 := by decide +kernel

private def box17503_4_gram297_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram297_run0.bind (run row17503Orientation.signs 8 0xa21021a9a0879276a2857285a97497818270723075a871a8708387a174a1))).map Grid.toRows)
private def box17503_4_gram297_run8 : Option (Grid 11) := box17503_4_gram297_run8Rows.map Grid.ofRows
private theorem box17503_4_gram297_run8_eq : (box17503_4_gram297_run0.bind (run row17503Orientation.signs 8 0xa21021a9a0879276a2857285a97497818270723075a871a8708387a174a1)) = box17503_4_gram297_run8 := by decide +kernel

private def box17503_4_gram297_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram297_run8.bind (run row17503Orientation.signs 7 0xa21021a9a0879276a2857285a974))).map Grid.toRows)
private def box17503_4_gram297_run16 : Option (Grid 11) := box17503_4_gram297_run16Rows.map Grid.ofRows
private theorem box17503_4_gram297_run16_eq : (box17503_4_gram297_run8.bind (run row17503Orientation.signs 7 0xa21021a9a0879276a2857285a974)) = box17503_4_gram297_run16 := by decide +kernel

private theorem box17503_4_gram297_run : box17503_4_gram296_left.bind (run row17503Orientation.signs 23 0xa21021a9a0879276a2857285a97497818270723075a871a8708387a174a17481873171a8918487a384a1a3818031) = box17503_4_gram297_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0xa21021a9a0879276a2857285a97497818270723075a871a8708387a174a17481873171a8918487a384a1a3818031 box17503_4_gram297_run0_eq (run_from_eq row17503Orientation.signs 8 7 0xa21021a9a0879276a2857285a97497818270723075a871a8708387a174a1 box17503_4_gram297_run8_eq (box17503_4_gram297_run16_eq))

def box17503_4_gram297 : Tree 11 := .close 23 0xa21021a9a0879276a2857285a97497818270723075a871a8708387a174a17481873171a8918487a384a1a3818031
private theorem box17503_4_gram297_checked : box17503_4_gram297.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram296_left = true :=
  Tree.checkToFrom_close_eq box17503_4_gram297_run (by decide +kernel)

private def box17503_4_gram298_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram296_right.bind (run row17503Orientation.signs 5 0xa083a381438184318031))).map Grid.toRows)
private def box17503_4_gram298_run0 : Option (Grid 11) := box17503_4_gram298_run0Rows.map Grid.ofRows
private theorem box17503_4_gram298_run0_eq : (box17503_4_gram296_right.bind (run row17503Orientation.signs 5 0xa083a381438184318031)) = box17503_4_gram298_run0 := by decide +kernel

private theorem box17503_4_gram298_run : box17503_4_gram296_right.bind (run row17503Orientation.signs 5 0xa083a381438184318031) = box17503_4_gram298_run0 :=
  box17503_4_gram298_run0_eq

private def box17503_4_gram298_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram298_run0 0 0 1 10 (81023708771912) false).map Grid.toRows)
private def box17503_4_gram298_left : Option (Grid 11) := box17503_4_gram298_leftRows.map Grid.ofRows
private theorem box17503_4_gram298_left_eq : splitChild? row17503Orientation.signs box17503_4_gram298_run0 0 0 1 10 (81023708771912) false = box17503_4_gram298_left := by decide +kernel

private def box17503_4_gram298_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram298_run0 0 0 1 10 (81023708771912) true).map Grid.toRows)
private def box17503_4_gram298_right : Option (Grid 11) := box17503_4_gram298_rightRows.map Grid.ofRows
private theorem box17503_4_gram298_right_eq : splitChild? row17503Orientation.signs box17503_4_gram298_run0 0 0 1 10 (81023708771912) true = box17503_4_gram298_right := by decide +kernel

private def box17503_4_gram299_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram298_left.bind (run row17503Orientation.signs 8 0x809490a2905292a1a251904121a0518750879276a974a08375a174a140a197817481a371a251725175a871a851a8a08791835183708387a1938153a8918487a3918384a1a381))).map Grid.toRows)
private def box17503_4_gram299_run0 : Option (Grid 11) := box17503_4_gram299_run0Rows.map Grid.ofRows
private theorem box17503_4_gram299_run0_eq : (box17503_4_gram298_left.bind (run row17503Orientation.signs 8 0x809490a2905292a1a251904121a0518750879276a974a08375a174a140a197817481a371a251725175a871a851a8a08791835183708387a1938153a8918487a3918384a1a381)) = box17503_4_gram299_run0 := by decide +kernel

private def box17503_4_gram299_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram299_run0.bind (run row17503Orientation.signs 8 0x809490a2905292a1a251904121a0518750879276a974a08375a174a140a197817481a371a251725175a871a851a8a087918351837083))).map Grid.toRows)
private def box17503_4_gram299_run8 : Option (Grid 11) := box17503_4_gram299_run8Rows.map Grid.ofRows
private theorem box17503_4_gram299_run8_eq : (box17503_4_gram299_run0.bind (run row17503Orientation.signs 8 0x809490a2905292a1a251904121a0518750879276a974a08375a174a140a197817481a371a251725175a871a851a8a087918351837083)) = box17503_4_gram299_run8 := by decide +kernel

private def box17503_4_gram299_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram299_run8.bind (run row17503Orientation.signs 8 0x809490a2905292a1a251904121a0518750879276a974a08375a174a140a197817481a371a251))).map Grid.toRows)
private def box17503_4_gram299_run16 : Option (Grid 11) := box17503_4_gram299_run16Rows.map Grid.ofRows
private theorem box17503_4_gram299_run16_eq : (box17503_4_gram299_run8.bind (run row17503Orientation.signs 8 0x809490a2905292a1a251904121a0518750879276a974a08375a174a140a197817481a371a251)) = box17503_4_gram299_run16 := by decide +kernel

private def box17503_4_gram299_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram299_run16.bind (run row17503Orientation.signs 8 0x809490a2905292a1a251904121a0518750879276a974))).map Grid.toRows)
private def box17503_4_gram299_run24 : Option (Grid 11) := box17503_4_gram299_run24Rows.map Grid.ofRows
private theorem box17503_4_gram299_run24_eq : (box17503_4_gram299_run16.bind (run row17503Orientation.signs 8 0x809490a2905292a1a251904121a0518750879276a974)) = box17503_4_gram299_run24 := by decide +kernel

private def box17503_4_gram299_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram299_run24.bind (run row17503Orientation.signs 3 0x809490a29052))).map Grid.toRows)
private def box17503_4_gram299_run32 : Option (Grid 11) := box17503_4_gram299_run32Rows.map Grid.ofRows
private theorem box17503_4_gram299_run32_eq : (box17503_4_gram299_run24.bind (run row17503Orientation.signs 3 0x809490a29052)) = box17503_4_gram299_run32 := by decide +kernel

private theorem box17503_4_gram299_run : box17503_4_gram298_left.bind (run row17503Orientation.signs 35 0x809490a2905292a1a251904121a0518750879276a974a08375a174a140a197817481a371a251725175a871a851a8a08791835183708387a1938153a8918487a3918384a1a381) = box17503_4_gram299_run32 :=
  run_from_eq row17503Orientation.signs 8 27 0x809490a2905292a1a251904121a0518750879276a974a08375a174a140a197817481a371a251725175a871a851a8a08791835183708387a1938153a8918487a3918384a1a381 box17503_4_gram299_run0_eq (run_from_eq row17503Orientation.signs 8 19 0x809490a2905292a1a251904121a0518750879276a974a08375a174a140a197817481a371a251725175a871a851a8a087918351837083 box17503_4_gram299_run8_eq (run_from_eq row17503Orientation.signs 8 11 0x809490a2905292a1a251904121a0518750879276a974a08375a174a140a197817481a371a251 box17503_4_gram299_run16_eq (run_from_eq row17503Orientation.signs 8 3 0x809490a2905292a1a251904121a0518750879276a974 box17503_4_gram299_run24_eq (box17503_4_gram299_run32_eq))))

def box17503_4_gram299 : Tree 11 := .close 35 0x809490a2905292a1a251904121a0518750879276a974a08375a174a140a197817481a371a251725175a871a851a8a08791835183708387a1938153a8918487a3918384a1a381
private theorem box17503_4_gram299_checked : box17503_4_gram299.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram298_left = true :=
  Tree.checkToFrom_close_eq box17503_4_gram299_run (by decide +kernel)

private def box17503_4_gram300_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram298_right.bind (run row17503Orientation.signs 8 0x934242a1938121a0321021a942969276a285728591a275a192a1a251425182a021a051879276a2857285a97482a064a7a28597a4918375a174a182a0518771a475a174a17451a25175a851a85187a08787a175a154a175a851a8918487a384a1a381a081a371))).map Grid.toRows)
private def box17503_4_gram300_run0 : Option (Grid 11) := box17503_4_gram300_run0Rows.map Grid.ofRows
private theorem box17503_4_gram300_run0_eq : (box17503_4_gram298_right.bind (run row17503Orientation.signs 8 0x934242a1938121a0321021a942969276a285728591a275a192a1a251425182a021a051879276a2857285a97482a064a7a28597a4918375a174a182a0518771a475a174a17451a25175a851a85187a08787a175a154a175a851a8918487a384a1a381a081a371)) = box17503_4_gram300_run0 := by decide +kernel

private def box17503_4_gram300_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram300_run0.bind (run row17503Orientation.signs 8 0x934242a1938121a0321021a942969276a285728591a275a192a1a251425182a021a051879276a2857285a97482a064a7a28597a4918375a174a182a0518771a475a174a17451a25175a851a85187a08787a175a154a1))).map Grid.toRows)
private def box17503_4_gram300_run8 : Option (Grid 11) := box17503_4_gram300_run8Rows.map Grid.ofRows
private theorem box17503_4_gram300_run8_eq : (box17503_4_gram300_run0.bind (run row17503Orientation.signs 8 0x934242a1938121a0321021a942969276a285728591a275a192a1a251425182a021a051879276a2857285a97482a064a7a28597a4918375a174a182a0518771a475a174a17451a25175a851a85187a08787a175a154a1)) = box17503_4_gram300_run8 := by decide +kernel

private def box17503_4_gram300_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram300_run8.bind (run row17503Orientation.signs 8 0x934242a1938121a0321021a942969276a285728591a275a192a1a251425182a021a051879276a2857285a97482a064a7a28597a4918375a174a182a0518771a475a174a17451))).map Grid.toRows)
private def box17503_4_gram300_run16 : Option (Grid 11) := box17503_4_gram300_run16Rows.map Grid.ofRows
private theorem box17503_4_gram300_run16_eq : (box17503_4_gram300_run8.bind (run row17503Orientation.signs 8 0x934242a1938121a0321021a942969276a285728591a275a192a1a251425182a021a051879276a2857285a97482a064a7a28597a4918375a174a182a0518771a475a174a17451)) = box17503_4_gram300_run16 := by decide +kernel

private def box17503_4_gram300_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram300_run16.bind (run row17503Orientation.signs 8 0x934242a1938121a0321021a942969276a285728591a275a192a1a251425182a021a051879276a2857285a97482a064a7a28597a49183))).map Grid.toRows)
private def box17503_4_gram300_run24 : Option (Grid 11) := box17503_4_gram300_run24Rows.map Grid.ofRows
private theorem box17503_4_gram300_run24_eq : (box17503_4_gram300_run16.bind (run row17503Orientation.signs 8 0x934242a1938121a0321021a942969276a285728591a275a192a1a251425182a021a051879276a2857285a97482a064a7a28597a49183)) = box17503_4_gram300_run24 := by decide +kernel

private def box17503_4_gram300_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram300_run24.bind (run row17503Orientation.signs 8 0x934242a1938121a0321021a942969276a285728591a275a192a1a251425182a021a051879276))).map Grid.toRows)
private def box17503_4_gram300_run32 : Option (Grid 11) := box17503_4_gram300_run32Rows.map Grid.ofRows
private theorem box17503_4_gram300_run32_eq : (box17503_4_gram300_run24.bind (run row17503Orientation.signs 8 0x934242a1938121a0321021a942969276a285728591a275a192a1a251425182a021a051879276)) = box17503_4_gram300_run32 := by decide +kernel

private def box17503_4_gram300_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram300_run32.bind (run row17503Orientation.signs 8 0x934242a1938121a0321021a942969276a285728591a2))).map Grid.toRows)
private def box17503_4_gram300_run40 : Option (Grid 11) := box17503_4_gram300_run40Rows.map Grid.ofRows
private theorem box17503_4_gram300_run40_eq : (box17503_4_gram300_run32.bind (run row17503Orientation.signs 8 0x934242a1938121a0321021a942969276a285728591a2)) = box17503_4_gram300_run40 := by decide +kernel

private def box17503_4_gram300_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram300_run40.bind (run row17503Orientation.signs 3 0x934242a19381))).map Grid.toRows)
private def box17503_4_gram300_run48 : Option (Grid 11) := box17503_4_gram300_run48Rows.map Grid.ofRows
private theorem box17503_4_gram300_run48_eq : (box17503_4_gram300_run40.bind (run row17503Orientation.signs 3 0x934242a19381)) = box17503_4_gram300_run48 := by decide +kernel

private theorem box17503_4_gram300_run : box17503_4_gram298_right.bind (run row17503Orientation.signs 51 0x934242a1938121a0321021a942969276a285728591a275a192a1a251425182a021a051879276a2857285a97482a064a7a28597a4918375a174a182a0518771a475a174a17451a25175a851a85187a08787a175a154a175a851a8918487a384a1a381a081a371) = box17503_4_gram300_run48 :=
  run_from_eq row17503Orientation.signs 8 43 0x934242a1938121a0321021a942969276a285728591a275a192a1a251425182a021a051879276a2857285a97482a064a7a28597a4918375a174a182a0518771a475a174a17451a25175a851a85187a08787a175a154a175a851a8918487a384a1a381a081a371 box17503_4_gram300_run0_eq (run_from_eq row17503Orientation.signs 8 35 0x934242a1938121a0321021a942969276a285728591a275a192a1a251425182a021a051879276a2857285a97482a064a7a28597a4918375a174a182a0518771a475a174a17451a25175a851a85187a08787a175a154a1 box17503_4_gram300_run8_eq (run_from_eq row17503Orientation.signs 8 27 0x934242a1938121a0321021a942969276a285728591a275a192a1a251425182a021a051879276a2857285a97482a064a7a28597a4918375a174a182a0518771a475a174a17451 box17503_4_gram300_run16_eq (run_from_eq row17503Orientation.signs 8 19 0x934242a1938121a0321021a942969276a285728591a275a192a1a251425182a021a051879276a2857285a97482a064a7a28597a49183 box17503_4_gram300_run24_eq (run_from_eq row17503Orientation.signs 8 11 0x934242a1938121a0321021a942969276a285728591a275a192a1a251425182a021a051879276 box17503_4_gram300_run32_eq (run_from_eq row17503Orientation.signs 8 3 0x934242a1938121a0321021a942969276a285728591a2 box17503_4_gram300_run40_eq (box17503_4_gram300_run48_eq))))))

def box17503_4_gram300 : Tree 11 := .close 51 0x934242a1938121a0321021a942969276a285728591a275a192a1a251425182a021a051879276a2857285a97482a064a7a28597a4918375a174a182a0518771a475a174a17451a25175a851a85187a08787a175a154a175a851a8918487a384a1a381a081a371
private theorem box17503_4_gram300_checked : box17503_4_gram300.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram298_right = true :=
  Tree.checkToFrom_close_eq box17503_4_gram300_run (by decide +kernel)

def box17503_4_gram298 : Tree 11 := .split 5 0xa083a381438184318031 1 10 (81023708771912) box17503_4_gram299 box17503_4_gram300
private theorem box17503_4_gram298_checked : box17503_4_gram298.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram296_right = true :=
  Tree.checkToFrom_split_eq box17503_4_gram298_run box17503_4_gram298_left_eq box17503_4_gram298_right_eq box17503_4_gram299_checked box17503_4_gram300_checked

def box17503_4_gram296 : Tree 11 := .split 0 0x0 1 8 (171556306646228) box17503_4_gram297 box17503_4_gram298
private theorem box17503_4_gram296_checked : box17503_4_gram296.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram284_right = true :=
  Tree.checkToFrom_split_eq box17503_4_gram296_run box17503_4_gram296_left_eq box17503_4_gram296_right_eq box17503_4_gram297_checked box17503_4_gram298_checked

def box17503_4_gram284 : Tree 11 := .split 2 0x51a4a371 8 10 (-68207780939867) box17503_4_gram285 box17503_4_gram296
private theorem box17503_4_gram284_checked : box17503_4_gram284.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram274_right = true :=
  Tree.checkToFrom_split_eq box17503_4_gram284_run box17503_4_gram284_left_eq box17503_4_gram284_right_eq box17503_4_gram285_checked box17503_4_gram296_checked

def box17503_4_gram274 : Tree 11 := .split 2 0x91838431 1 10 (68207780939866) box17503_4_gram275 box17503_4_gram284
private theorem box17503_4_gram274_checked : box17503_4_gram274.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram266_right = true :=
  Tree.checkToFrom_split_eq box17503_4_gram274_run box17503_4_gram274_left_eq box17503_4_gram274_right_eq box17503_4_gram275_checked box17503_4_gram284_checked

def box17503_4_gram266 : Tree 11 := .split 0 0x0 1 8 (146745554032128) box17503_4_gram267 box17503_4_gram274
private theorem box17503_4_gram266_checked : box17503_4_gram266.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram265_left = true :=
  Tree.checkToFrom_split_eq box17503_4_gram266_run box17503_4_gram266_left_eq box17503_4_gram266_right_eq box17503_4_gram267_checked box17503_4_gram274_checked

private theorem box17503_4_gram301_run : box17503_4_gram265_right.bind (run row17503Orientation.signs 0 0x0) = box17503_4_gram265_right :=
  run_from_zero row17503Orientation.signs 0 box17503_4_gram265_right

private def box17503_4_gram301_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram265_right 0 0 1 8 (146745554032128) false).map Grid.toRows)
private def box17503_4_gram301_left : Option (Grid 11) := box17503_4_gram301_leftRows.map Grid.ofRows
private theorem box17503_4_gram301_left_eq : splitChild? row17503Orientation.signs box17503_4_gram265_right 0 0 1 8 (146745554032128) false = box17503_4_gram301_left := by decide +kernel

private def box17503_4_gram301_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram265_right 0 0 1 8 (146745554032128) true).map Grid.toRows)
private def box17503_4_gram301_right : Option (Grid 11) := box17503_4_gram301_rightRows.map Grid.ofRows
private theorem box17503_4_gram301_right_eq : splitChild? row17503Orientation.signs box17503_4_gram265_right 0 0 1 8 (146745554032128) true = box17503_4_gram301_right := by decide +kernel

private def box17503_4_gram302_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram301_left.bind (run row17503Orientation.signs 3 0xa87387a1a381))).map Grid.toRows)
private def box17503_4_gram302_run0 : Option (Grid 11) := box17503_4_gram302_run0Rows.map Grid.ofRows
private theorem box17503_4_gram302_run0_eq : (box17503_4_gram301_left.bind (run row17503Orientation.signs 3 0xa87387a1a381)) = box17503_4_gram302_run0 := by decide +kernel

private theorem box17503_4_gram302_run : box17503_4_gram301_left.bind (run row17503Orientation.signs 3 0xa87387a1a381) = box17503_4_gram302_run0 :=
  box17503_4_gram302_run0_eq

def box17503_4_gram302 : Tree 11 := .close 3 0xa87387a1a381
private theorem box17503_4_gram302_checked : box17503_4_gram302.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram301_left = true :=
  Tree.checkToFrom_close_eq box17503_4_gram302_run (by decide +kernel)

private theorem box17503_4_gram303_run : box17503_4_gram301_right.bind (run row17503Orientation.signs 0 0x0) = box17503_4_gram301_right :=
  run_from_zero row17503Orientation.signs 0 box17503_4_gram301_right

private def box17503_4_gram303_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram301_right 0 0 1 10 (68207780939866) false).map Grid.toRows)
private def box17503_4_gram303_left : Option (Grid 11) := box17503_4_gram303_leftRows.map Grid.ofRows
private theorem box17503_4_gram303_left_eq : splitChild? row17503Orientation.signs box17503_4_gram301_right 0 0 1 10 (68207780939866) false = box17503_4_gram303_left := by decide +kernel

private def box17503_4_gram303_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram301_right 0 0 1 10 (68207780939866) true).map Grid.toRows)
private def box17503_4_gram303_right : Option (Grid 11) := box17503_4_gram303_rightRows.map Grid.ofRows
private theorem box17503_4_gram303_right_eq : splitChild? row17503Orientation.signs box17503_4_gram301_right 0 0 1 10 (68207780939866) true = box17503_4_gram303_right := by decide +kernel

private def box17503_4_gram304_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram303_left.bind (run row17503Orientation.signs 3 0xa87387a1a381))).map Grid.toRows)
private def box17503_4_gram304_run0 : Option (Grid 11) := box17503_4_gram304_run0Rows.map Grid.ofRows
private theorem box17503_4_gram304_run0_eq : (box17503_4_gram303_left.bind (run row17503Orientation.signs 3 0xa87387a1a381)) = box17503_4_gram304_run0 := by decide +kernel

private theorem box17503_4_gram304_run : box17503_4_gram303_left.bind (run row17503Orientation.signs 3 0xa87387a1a381) = box17503_4_gram304_run0 :=
  box17503_4_gram304_run0_eq

def box17503_4_gram304 : Tree 11 := .close 3 0xa87387a1a381
private theorem box17503_4_gram304_checked : box17503_4_gram304.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram303_left = true :=
  Tree.checkToFrom_close_eq box17503_4_gram304_run (by decide +kernel)

private theorem box17503_4_gram305_run : box17503_4_gram303_right.bind (run row17503Orientation.signs 0 0x0) = box17503_4_gram303_right :=
  run_from_zero row17503Orientation.signs 0 box17503_4_gram303_right

private def box17503_4_gram305_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram303_right 0 0 8 10 (-16944069611683) false).map Grid.toRows)
private def box17503_4_gram305_left : Option (Grid 11) := box17503_4_gram305_leftRows.map Grid.ofRows
private theorem box17503_4_gram305_left_eq : splitChild? row17503Orientation.signs box17503_4_gram303_right 0 0 8 10 (-16944069611683) false = box17503_4_gram305_left := by decide +kernel

private def box17503_4_gram305_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram303_right 0 0 8 10 (-16944069611683) true).map Grid.toRows)
private def box17503_4_gram305_right : Option (Grid 11) := box17503_4_gram305_rightRows.map Grid.ofRows
private theorem box17503_4_gram305_right_eq : splitChild? row17503Orientation.signs box17503_4_gram303_right 0 0 8 10 (-16944069611683) true = box17503_4_gram305_right := by decide +kernel

private def box17503_4_gram306_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram305_left.bind (run row17503Orientation.signs 3 0xa38787a3a381))).map Grid.toRows)
private def box17503_4_gram306_run0 : Option (Grid 11) := box17503_4_gram306_run0Rows.map Grid.ofRows
private theorem box17503_4_gram306_run0_eq : (box17503_4_gram305_left.bind (run row17503Orientation.signs 3 0xa38787a3a381)) = box17503_4_gram306_run0 := by decide +kernel

private theorem box17503_4_gram306_run : box17503_4_gram305_left.bind (run row17503Orientation.signs 3 0xa38787a3a381) = box17503_4_gram306_run0 :=
  box17503_4_gram306_run0_eq

private def box17503_4_gram306_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram306_run0 0 0 1 8 (171556306646228) false).map Grid.toRows)
private def box17503_4_gram306_left : Option (Grid 11) := box17503_4_gram306_leftRows.map Grid.ofRows
private theorem box17503_4_gram306_left_eq : splitChild? row17503Orientation.signs box17503_4_gram306_run0 0 0 1 8 (171556306646228) false = box17503_4_gram306_left := by decide +kernel

private def box17503_4_gram306_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram306_run0 0 0 1 8 (171556306646228) true).map Grid.toRows)
private def box17503_4_gram306_right : Option (Grid 11) := box17503_4_gram306_rightRows.map Grid.ofRows
private theorem box17503_4_gram306_right_eq : splitChild? row17503Orientation.signs box17503_4_gram306_run0 0 0 1 8 (171556306646228) true = box17503_4_gram306_right := by decide +kernel

private def box17503_4_gram307_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram306_left.bind (run row17503Orientation.signs 2 0xa87387a1))).map Grid.toRows)
private def box17503_4_gram307_run0 : Option (Grid 11) := box17503_4_gram307_run0Rows.map Grid.ofRows
private theorem box17503_4_gram307_run0_eq : (box17503_4_gram306_left.bind (run row17503Orientation.signs 2 0xa87387a1)) = box17503_4_gram307_run0 := by decide +kernel

private theorem box17503_4_gram307_run : box17503_4_gram306_left.bind (run row17503Orientation.signs 2 0xa87387a1) = box17503_4_gram307_run0 :=
  box17503_4_gram307_run0_eq

def box17503_4_gram307 : Tree 11 := .close 2 0xa87387a1
private theorem box17503_4_gram307_checked : box17503_4_gram307.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram306_left = true :=
  Tree.checkToFrom_close_eq box17503_4_gram307_run (by decide +kernel)

private def box17503_4_gram308_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram306_right.bind (run row17503Orientation.signs 8 0x905292a1a251958090a850a85187a08792769184a974a08384a174a19781a081a871a37174517251903175a871a851a881a7a1879183518387a1938154a853a871a8918487a3918384a1a38184318031))).map Grid.toRows)
private def box17503_4_gram308_run0 : Option (Grid 11) := box17503_4_gram308_run0Rows.map Grid.ofRows
private theorem box17503_4_gram308_run0_eq : (box17503_4_gram306_right.bind (run row17503Orientation.signs 8 0x905292a1a251958090a850a85187a08792769184a974a08384a174a19781a081a871a37174517251903175a871a851a881a7a1879183518387a1938154a853a871a8918487a3918384a1a38184318031)) = box17503_4_gram308_run0 := by decide +kernel

private def box17503_4_gram308_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram308_run0.bind (run row17503Orientation.signs 8 0x905292a1a251958090a850a85187a08792769184a974a08384a174a19781a081a871a37174517251903175a871a851a881a7a1879183518387a1938154a853a8))).map Grid.toRows)
private def box17503_4_gram308_run8 : Option (Grid 11) := box17503_4_gram308_run8Rows.map Grid.ofRows
private theorem box17503_4_gram308_run8_eq : (box17503_4_gram308_run0.bind (run row17503Orientation.signs 8 0x905292a1a251958090a850a85187a08792769184a974a08384a174a19781a081a871a37174517251903175a871a851a881a7a1879183518387a1938154a853a8)) = box17503_4_gram308_run8 := by decide +kernel

private def box17503_4_gram308_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram308_run8.bind (run row17503Orientation.signs 8 0x905292a1a251958090a850a85187a08792769184a974a08384a174a19781a081a871a37174517251903175a871a851a8))).map Grid.toRows)
private def box17503_4_gram308_run16 : Option (Grid 11) := box17503_4_gram308_run16Rows.map Grid.ofRows
private theorem box17503_4_gram308_run16_eq : (box17503_4_gram308_run8.bind (run row17503Orientation.signs 8 0x905292a1a251958090a850a85187a08792769184a974a08384a174a19781a081a871a37174517251903175a871a851a8)) = box17503_4_gram308_run16 := by decide +kernel

private def box17503_4_gram308_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram308_run16.bind (run row17503Orientation.signs 8 0x905292a1a251958090a850a85187a08792769184a974a08384a174a19781a081))).map Grid.toRows)
private def box17503_4_gram308_run24 : Option (Grid 11) := box17503_4_gram308_run24Rows.map Grid.ofRows
private theorem box17503_4_gram308_run24_eq : (box17503_4_gram308_run16.bind (run row17503Orientation.signs 8 0x905292a1a251958090a850a85187a08792769184a974a08384a174a19781a081)) = box17503_4_gram308_run24 := by decide +kernel

private def box17503_4_gram308_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram308_run24.bind (run row17503Orientation.signs 8 0x905292a1a251958090a850a85187a087))).map Grid.toRows)
private def box17503_4_gram308_run32 : Option (Grid 11) := box17503_4_gram308_run32Rows.map Grid.ofRows
private theorem box17503_4_gram308_run32_eq : (box17503_4_gram308_run24.bind (run row17503Orientation.signs 8 0x905292a1a251958090a850a85187a087)) = box17503_4_gram308_run32 := by decide +kernel

private theorem box17503_4_gram308_run : box17503_4_gram306_right.bind (run row17503Orientation.signs 40 0x905292a1a251958090a850a85187a08792769184a974a08384a174a19781a081a871a37174517251903175a871a851a881a7a1879183518387a1938154a853a871a8918487a3918384a1a38184318031) = box17503_4_gram308_run32 :=
  run_from_eq row17503Orientation.signs 8 32 0x905292a1a251958090a850a85187a08792769184a974a08384a174a19781a081a871a37174517251903175a871a851a881a7a1879183518387a1938154a853a871a8918487a3918384a1a38184318031 box17503_4_gram308_run0_eq (run_from_eq row17503Orientation.signs 8 24 0x905292a1a251958090a850a85187a08792769184a974a08384a174a19781a081a871a37174517251903175a871a851a881a7a1879183518387a1938154a853a8 box17503_4_gram308_run8_eq (run_from_eq row17503Orientation.signs 8 16 0x905292a1a251958090a850a85187a08792769184a974a08384a174a19781a081a871a37174517251903175a871a851a8 box17503_4_gram308_run16_eq (run_from_eq row17503Orientation.signs 8 8 0x905292a1a251958090a850a85187a08792769184a974a08384a174a19781a081 box17503_4_gram308_run24_eq (box17503_4_gram308_run32_eq))))

def box17503_4_gram308 : Tree 11 := .close 40 0x905292a1a251958090a850a85187a08792769184a974a08384a174a19781a081a871a37174517251903175a871a851a881a7a1879183518387a1938154a853a871a8918487a3918384a1a38184318031
private theorem box17503_4_gram308_checked : box17503_4_gram308.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram306_right = true :=
  Tree.checkToFrom_close_eq box17503_4_gram308_run (by decide +kernel)

def box17503_4_gram306 : Tree 11 := .split 3 0xa38787a3a381 1 8 (171556306646228) box17503_4_gram307 box17503_4_gram308
private theorem box17503_4_gram306_checked : box17503_4_gram306.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram305_left = true :=
  Tree.checkToFrom_split_eq box17503_4_gram306_run box17503_4_gram306_left_eq box17503_4_gram306_right_eq box17503_4_gram307_checked box17503_4_gram308_checked

private def box17503_4_gram309_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram305_right.bind (run row17503Orientation.signs 3 0xa87387a1a381))).map Grid.toRows)
private def box17503_4_gram309_run0 : Option (Grid 11) := box17503_4_gram309_run0Rows.map Grid.ofRows
private theorem box17503_4_gram309_run0_eq : (box17503_4_gram305_right.bind (run row17503Orientation.signs 3 0xa87387a1a381)) = box17503_4_gram309_run0 := by decide +kernel

private theorem box17503_4_gram309_run : box17503_4_gram305_right.bind (run row17503Orientation.signs 3 0xa87387a1a381) = box17503_4_gram309_run0 :=
  box17503_4_gram309_run0_eq

def box17503_4_gram309 : Tree 11 := .close 3 0xa87387a1a381
private theorem box17503_4_gram309_checked : box17503_4_gram309.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram305_right = true :=
  Tree.checkToFrom_close_eq box17503_4_gram309_run (by decide +kernel)

def box17503_4_gram305 : Tree 11 := .split 0 0x0 8 10 (-16944069611683) box17503_4_gram306 box17503_4_gram309
private theorem box17503_4_gram305_checked : box17503_4_gram305.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram303_right = true :=
  Tree.checkToFrom_split_eq box17503_4_gram305_run box17503_4_gram305_left_eq box17503_4_gram305_right_eq box17503_4_gram306_checked box17503_4_gram309_checked

def box17503_4_gram303 : Tree 11 := .split 0 0x0 1 10 (68207780939866) box17503_4_gram304 box17503_4_gram305
private theorem box17503_4_gram303_checked : box17503_4_gram303.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram301_right = true :=
  Tree.checkToFrom_split_eq box17503_4_gram303_run box17503_4_gram303_left_eq box17503_4_gram303_right_eq box17503_4_gram304_checked box17503_4_gram305_checked

def box17503_4_gram301 : Tree 11 := .split 0 0x0 1 8 (146745554032128) box17503_4_gram302 box17503_4_gram303
private theorem box17503_4_gram301_checked : box17503_4_gram301.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram265_right = true :=
  Tree.checkToFrom_split_eq box17503_4_gram301_run box17503_4_gram301_left_eq box17503_4_gram301_right_eq box17503_4_gram302_checked box17503_4_gram303_checked

def box17503_4_gram265 : Tree 11 := .split 0 0x0 8 10 (-42575925275775) box17503_4_gram266 box17503_4_gram301
private theorem box17503_4_gram265_checked : box17503_4_gram265.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram255_right = true :=
  Tree.checkToFrom_split_eq box17503_4_gram265_run box17503_4_gram265_left_eq box17503_4_gram265_right_eq box17503_4_gram266_checked box17503_4_gram301_checked

def box17503_4_gram255 : Tree 11 := .split 0 0x0 1 10 (42575925275774) box17503_4_gram256 box17503_4_gram265
private theorem box17503_4_gram255_checked : box17503_4_gram255.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram253_right = true :=
  Tree.checkToFrom_split_eq box17503_4_gram255_run box17503_4_gram255_left_eq box17503_4_gram255_right_eq box17503_4_gram256_checked box17503_4_gram265_checked

def box17503_4_gram253 : Tree 11 := .split 0 0x0 1 8 (97124048803928) box17503_4_gram254 box17503_4_gram255
theorem box17503_4_gram253_checked : box17503_4_gram253.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram1_right = true :=
  Tree.checkToFrom_split_eq box17503_4_gram253_run box17503_4_gram253_left_eq box17503_4_gram253_right_eq box17503_4_gram254_checked box17503_4_gram255_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
