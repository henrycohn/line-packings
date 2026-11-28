module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12134Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12134Box12.Bounds

/-! # Gram checks for row 12134 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12134_12_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_12_gram33_left.bind (run row12134Orientation.signs 1 0xb4a9))).map Grid.toRows)
private def box12134_12_gram34_run0 : Option (Grid 12) := box12134_12_gram34_run0Rows.map Grid.ofRows
private theorem box12134_12_gram34_run0_eq : (box12134_12_gram33_left.bind (run row12134Orientation.signs 1 0xb4a9)) = box12134_12_gram34_run0 := by decide +kernel

private theorem box12134_12_gram34_run : box12134_12_gram33_left.bind (run row12134Orientation.signs 1 0xb4a9) = box12134_12_gram34_run0 :=
  box12134_12_gram34_run0_eq

private def box12134_12_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_12_gram34_run0 0 0 3 9 (72088758595503) false).map Grid.toRows)
private def box12134_12_gram34_left : Option (Grid 12) := box12134_12_gram34_leftRows.map Grid.ofRows
private theorem box12134_12_gram34_left_eq : splitChild? row12134Orientation.signs box12134_12_gram34_run0 0 0 3 9 (72088758595503) false = box12134_12_gram34_left := by decide +kernel

private def box12134_12_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_12_gram34_run0 0 0 3 9 (72088758595503) true).map Grid.toRows)
private def box12134_12_gram34_right : Option (Grid 12) := box12134_12_gram34_rightRows.map Grid.ofRows
private theorem box12134_12_gram34_right_eq : splitChild? row12134Orientation.signs box12134_12_gram34_run0 0 0 3 9 (72088758595503) true = box12134_12_gram34_right := by decide +kernel

private def box12134_12_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_12_gram34_left.bind (run row12134Orientation.signs 2 0xb3945398))).map Grid.toRows)
private def box12134_12_gram35_run0 : Option (Grid 12) := box12134_12_gram35_run0Rows.map Grid.ofRows
private theorem box12134_12_gram35_run0_eq : (box12134_12_gram34_left.bind (run row12134Orientation.signs 2 0xb3945398)) = box12134_12_gram35_run0 := by decide +kernel

private theorem box12134_12_gram35_run : box12134_12_gram34_left.bind (run row12134Orientation.signs 2 0xb3945398) = box12134_12_gram35_run0 :=
  box12134_12_gram35_run0_eq

private def box12134_12_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_12_gram35_run0 0 0 3 10 (-72088758595504) false).map Grid.toRows)
private def box12134_12_gram35_left : Option (Grid 12) := box12134_12_gram35_leftRows.map Grid.ofRows
private theorem box12134_12_gram35_left_eq : splitChild? row12134Orientation.signs box12134_12_gram35_run0 0 0 3 10 (-72088758595504) false = box12134_12_gram35_left := by decide +kernel

private def box12134_12_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_12_gram35_run0 0 0 3 10 (-72088758595504) true).map Grid.toRows)
private def box12134_12_gram35_right : Option (Grid 12) := box12134_12_gram35_rightRows.map Grid.ofRows
private theorem box12134_12_gram35_right_eq : splitChild? row12134Orientation.signs box12134_12_gram35_run0 0 0 3 10 (-72088758595504) true = box12134_12_gram35_right := by decide +kernel

private def box12134_12_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_12_gram35_left.bind (run row12134Orientation.signs 2 0x43b9b3a7))).map Grid.toRows)
private def box12134_12_gram36_run0 : Option (Grid 12) := box12134_12_gram36_run0Rows.map Grid.ofRows
private theorem box12134_12_gram36_run0_eq : (box12134_12_gram35_left.bind (run row12134Orientation.signs 2 0x43b9b3a7)) = box12134_12_gram36_run0 := by decide +kernel

private theorem box12134_12_gram36_run : box12134_12_gram35_left.bind (run row12134Orientation.signs 2 0x43b9b3a7) = box12134_12_gram36_run0 :=
  box12134_12_gram36_run0_eq

private def box12134_12_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_12_gram36_run0 0 0 9 10 (72088758595503) false).map Grid.toRows)
private def box12134_12_gram36_left : Option (Grid 12) := box12134_12_gram36_leftRows.map Grid.ofRows
private theorem box12134_12_gram36_left_eq : splitChild? row12134Orientation.signs box12134_12_gram36_run0 0 0 9 10 (72088758595503) false = box12134_12_gram36_left := by decide +kernel

private def box12134_12_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_12_gram36_run0 0 0 9 10 (72088758595503) true).map Grid.toRows)
private def box12134_12_gram36_right : Option (Grid 12) := box12134_12_gram36_rightRows.map Grid.ofRows
private theorem box12134_12_gram36_right_eq : splitChild? row12134Orientation.signs box12134_12_gram36_run0 0 0 9 10 (72088758595503) true = box12134_12_gram36_right := by decide +kernel

private def box12134_12_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_12_gram36_left.bind (run row12134Orientation.signs 25 0xa7939783874093ba84b9a3b9b3a7a9b4b894b79497a387a3a893403184b9a3b9b4a943a9a9b4b894b3948493b4a943a997a4))).map Grid.toRows)
private def box12134_12_gram37_run0 : Option (Grid 12) := box12134_12_gram37_run0Rows.map Grid.ofRows
private theorem box12134_12_gram37_run0_eq : (box12134_12_gram36_left.bind (run row12134Orientation.signs 25 0xa7939783874093ba84b9a3b9b3a7a9b4b894b79497a387a3a893403184b9a3b9b4a943a9a9b4b894b3948493b4a943a997a4)) = box12134_12_gram37_run0 := by decide +kernel

private theorem box12134_12_gram37_run : box12134_12_gram36_left.bind (run row12134Orientation.signs 25 0xa7939783874093ba84b9a3b9b3a7a9b4b894b79497a387a3a893403184b9a3b9b4a943a9a9b4b894b3948493b4a943a997a4) = box12134_12_gram37_run0 :=
  box12134_12_gram37_run0_eq

def box12134_12_gram37 : Tree 12 := .close 25 0xa7939783874093ba84b9a3b9b3a7a9b4b894b79497a387a3a893403184b9a3b9b4a943a9a9b4b894b3948493b4a943a997a4
private theorem box12134_12_gram37_checked : box12134_12_gram37.checkToFrom row12134Orientation.signs (fun _ => false) box12134_12_gram36_left = true :=
  Tree.checkToFrom_close_eq box12134_12_gram37_run (by decide +kernel)

private def box12134_12_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_12_gram36_right.bind (run row12134Orientation.signs 9 0xb39443104031431040314310403187a3a893))).map Grid.toRows)
private def box12134_12_gram38_run0 : Option (Grid 12) := box12134_12_gram38_run0Rows.map Grid.ofRows
private theorem box12134_12_gram38_run0_eq : (box12134_12_gram36_right.bind (run row12134Orientation.signs 9 0xb39443104031431040314310403187a3a893)) = box12134_12_gram38_run0 := by decide +kernel

private theorem box12134_12_gram38_run : box12134_12_gram36_right.bind (run row12134Orientation.signs 9 0xb39443104031431040314310403187a3a893) = box12134_12_gram38_run0 :=
  box12134_12_gram38_run0_eq

private def box12134_12_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_12_gram38_run0 0 0 9 10 (94839057151026) false).map Grid.toRows)
private def box12134_12_gram38_left : Option (Grid 12) := box12134_12_gram38_leftRows.map Grid.ofRows
private theorem box12134_12_gram38_left_eq : splitChild? row12134Orientation.signs box12134_12_gram38_run0 0 0 9 10 (94839057151026) false = box12134_12_gram38_left := by decide +kernel

private def box12134_12_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_12_gram38_run0 0 0 9 10 (94839057151026) true).map Grid.toRows)
private def box12134_12_gram38_right : Option (Grid 12) := box12134_12_gram38_rightRows.map Grid.ofRows
private theorem box12134_12_gram38_right_eq : splitChild? row12134Orientation.signs box12134_12_gram38_run0 0 0 9 10 (94839057151026) true = box12134_12_gram38_right := by decide +kernel

private def box12134_12_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_12_gram38_left.bind (run row12134Orientation.signs 16 0x91878794917497a387a3a893849381939783914393ba43baa3b9b4a9b3a997a4))).map Grid.toRows)
private def box12134_12_gram39_run0 : Option (Grid 12) := box12134_12_gram39_run0Rows.map Grid.ofRows
private theorem box12134_12_gram39_run0_eq : (box12134_12_gram38_left.bind (run row12134Orientation.signs 16 0x91878794917497a387a3a893849381939783914393ba43baa3b9b4a9b3a997a4)) = box12134_12_gram39_run0 := by decide +kernel

private theorem box12134_12_gram39_run : box12134_12_gram38_left.bind (run row12134Orientation.signs 16 0x91878794917497a387a3a893849381939783914393ba43baa3b9b4a9b3a997a4) = box12134_12_gram39_run0 :=
  box12134_12_gram39_run0_eq

def box12134_12_gram39 : Tree 12 := .close 16 0x91878794917497a387a3a893849381939783914393ba43baa3b9b4a9b3a997a4
private theorem box12134_12_gram39_checked : box12134_12_gram39.checkToFrom row12134Orientation.signs (fun _ => false) box12134_12_gram38_left = true :=
  Tree.checkToFrom_close_eq box12134_12_gram39_run (by decide +kernel)

private def box12134_12_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_12_gram38_right.bind (run row12134Orientation.signs 2 0xa3b9b3a9))).map Grid.toRows)
private def box12134_12_gram40_run0 : Option (Grid 12) := box12134_12_gram40_run0Rows.map Grid.ofRows
private theorem box12134_12_gram40_run0_eq : (box12134_12_gram38_right.bind (run row12134Orientation.signs 2 0xa3b9b3a9)) = box12134_12_gram40_run0 := by decide +kernel

private theorem box12134_12_gram40_run : box12134_12_gram38_right.bind (run row12134Orientation.signs 2 0xa3b9b3a9) = box12134_12_gram40_run0 :=
  box12134_12_gram40_run0_eq

def box12134_12_gram40 : Tree 12 := .close 2 0xa3b9b3a9
private theorem box12134_12_gram40_checked : box12134_12_gram40.checkToFrom row12134Orientation.signs (fun _ => false) box12134_12_gram38_right = true :=
  Tree.checkToFrom_close_eq box12134_12_gram40_run (by decide +kernel)

def box12134_12_gram38 : Tree 12 := .split 9 0xb39443104031431040314310403187a3a893 9 10 (94839057151026) box12134_12_gram39 box12134_12_gram40
private theorem box12134_12_gram38_checked : box12134_12_gram38.checkToFrom row12134Orientation.signs (fun _ => false) box12134_12_gram36_right = true :=
  Tree.checkToFrom_split_eq box12134_12_gram38_run box12134_12_gram38_left_eq box12134_12_gram38_right_eq box12134_12_gram39_checked box12134_12_gram40_checked

def box12134_12_gram36 : Tree 12 := .split 2 0x43b9b3a7 9 10 (72088758595503) box12134_12_gram37 box12134_12_gram38
private theorem box12134_12_gram36_checked : box12134_12_gram36.checkToFrom row12134Orientation.signs (fun _ => false) box12134_12_gram35_left = true :=
  Tree.checkToFrom_split_eq box12134_12_gram36_run box12134_12_gram36_left_eq box12134_12_gram36_right_eq box12134_12_gram37_checked box12134_12_gram38_checked

private theorem box12134_12_gram41_run : box12134_12_gram35_right.bind (run row12134Orientation.signs 0 0x0) = box12134_12_gram35_right :=
  run_from_zero row12134Orientation.signs 0 box12134_12_gram35_right

private def box12134_12_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_12_gram35_right 0 0 9 10 (72088758595503) false).map Grid.toRows)
private def box12134_12_gram41_left : Option (Grid 12) := box12134_12_gram41_leftRows.map Grid.ofRows
private theorem box12134_12_gram41_left_eq : splitChild? row12134Orientation.signs box12134_12_gram35_right 0 0 9 10 (72088758595503) false = box12134_12_gram41_left := by decide +kernel

private def box12134_12_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_12_gram35_right 0 0 9 10 (72088758595503) true).map Grid.toRows)
private def box12134_12_gram41_right : Option (Grid 12) := box12134_12_gram41_rightRows.map Grid.ofRows
private theorem box12134_12_gram41_right_eq : splitChild? row12134Orientation.signs box12134_12_gram35_right 0 0 9 10 (72088758595503) true = box12134_12_gram41_right := by decide +kernel

private def box12134_12_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_12_gram41_left.bind (run row12134Orientation.signs 11 0xb4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9))).map Grid.toRows)
private def box12134_12_gram42_run0 : Option (Grid 12) := box12134_12_gram42_run0Rows.map Grid.ofRows
private theorem box12134_12_gram42_run0_eq : (box12134_12_gram41_left.bind (run row12134Orientation.signs 11 0xb4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9)) = box12134_12_gram42_run0 := by decide +kernel

private theorem box12134_12_gram42_run : box12134_12_gram41_left.bind (run row12134Orientation.signs 11 0xb4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9) = box12134_12_gram42_run0 :=
  box12134_12_gram42_run0_eq

def box12134_12_gram42 : Tree 12 := .close 11 0xb4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9
private theorem box12134_12_gram42_checked : box12134_12_gram42.checkToFrom row12134Orientation.signs (fun _ => false) box12134_12_gram41_left = true :=
  Tree.checkToFrom_close_eq box12134_12_gram42_run (by decide +kernel)

private def box12134_12_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_12_gram41_right.bind (run row12134Orientation.signs 4 0xb394439884b9b4a9))).map Grid.toRows)
private def box12134_12_gram43_run0 : Option (Grid 12) := box12134_12_gram43_run0Rows.map Grid.ofRows
private theorem box12134_12_gram43_run0_eq : (box12134_12_gram41_right.bind (run row12134Orientation.signs 4 0xb394439884b9b4a9)) = box12134_12_gram43_run0 := by decide +kernel

private theorem box12134_12_gram43_run : box12134_12_gram41_right.bind (run row12134Orientation.signs 4 0xb394439884b9b4a9) = box12134_12_gram43_run0 :=
  box12134_12_gram43_run0_eq

private def box12134_12_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_12_gram43_run0 0 0 3 10 (-49338460039981) false).map Grid.toRows)
private def box12134_12_gram43_left : Option (Grid 12) := box12134_12_gram43_leftRows.map Grid.ofRows
private theorem box12134_12_gram43_left_eq : splitChild? row12134Orientation.signs box12134_12_gram43_run0 0 0 3 10 (-49338460039981) false = box12134_12_gram43_left := by decide +kernel

private def box12134_12_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_12_gram43_run0 0 0 3 10 (-49338460039981) true).map Grid.toRows)
private def box12134_12_gram43_right : Option (Grid 12) := box12134_12_gram43_rightRows.map Grid.ofRows
private theorem box12134_12_gram43_right_eq : splitChild? row12134Orientation.signs box12134_12_gram43_run0 0 0 3 10 (-49338460039981) true = box12134_12_gram43_right := by decide +kernel

private def box12134_12_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_12_gram43_left.bind (run row12134Orientation.signs 15 0xa3b9b3a7b394431093bab765b39475a3403143b953a8b3a7b76575a3a893))).map Grid.toRows)
private def box12134_12_gram44_run0 : Option (Grid 12) := box12134_12_gram44_run0Rows.map Grid.ofRows
private theorem box12134_12_gram44_run0_eq : (box12134_12_gram43_left.bind (run row12134Orientation.signs 15 0xa3b9b3a7b394431093bab765b39475a3403143b953a8b3a7b76575a3a893)) = box12134_12_gram44_run0 := by decide +kernel

private theorem box12134_12_gram44_run : box12134_12_gram43_left.bind (run row12134Orientation.signs 15 0xa3b9b3a7b394431093bab765b39475a3403143b953a8b3a7b76575a3a893) = box12134_12_gram44_run0 :=
  box12134_12_gram44_run0_eq

def box12134_12_gram44 : Tree 12 := .close 15 0xa3b9b3a7b394431093bab765b39475a3403143b953a8b3a7b76575a3a893
private theorem box12134_12_gram44_checked : box12134_12_gram44.checkToFrom row12134Orientation.signs (fun _ => false) box12134_12_gram43_left = true :=
  Tree.checkToFrom_close_eq box12134_12_gram44_run (by decide +kernel)

private def box12134_12_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_12_gram43_right.bind (run row12134Orientation.signs 27 0x95b8b394b8a3b4a343104031431040314310403143104031431040314310403143104031431043bab3a9b39440314310403143bab3a7))).map Grid.toRows)
private def box12134_12_gram45_run0 : Option (Grid 12) := box12134_12_gram45_run0Rows.map Grid.ofRows
private theorem box12134_12_gram45_run0_eq : (box12134_12_gram43_right.bind (run row12134Orientation.signs 27 0x95b8b394b8a3b4a343104031431040314310403143104031431040314310403143104031431043bab3a9b39440314310403143bab3a7)) = box12134_12_gram45_run0 := by decide +kernel

private theorem box12134_12_gram45_run : box12134_12_gram43_right.bind (run row12134Orientation.signs 27 0x95b8b394b8a3b4a343104031431040314310403143104031431040314310403143104031431043bab3a9b39440314310403143bab3a7) = box12134_12_gram45_run0 :=
  box12134_12_gram45_run0_eq

private def box12134_12_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_12_gram45_run0 0 0 9 10 (94839057151026) false).map Grid.toRows)
private def box12134_12_gram45_left : Option (Grid 12) := box12134_12_gram45_leftRows.map Grid.ofRows
private theorem box12134_12_gram45_left_eq : splitChild? row12134Orientation.signs box12134_12_gram45_run0 0 0 9 10 (94839057151026) false = box12134_12_gram45_left := by decide +kernel

private def box12134_12_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_12_gram45_run0 0 0 9 10 (94839057151026) true).map Grid.toRows)
private def box12134_12_gram45_right : Option (Grid 12) := box12134_12_gram45_rightRows.map Grid.ofRows
private theorem box12134_12_gram45_right_eq : splitChild? row12134Orientation.signs box12134_12_gram45_run0 0 0 9 10 (94839057151026) true = box12134_12_gram45_right := by decide +kernel

private def box12134_12_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_12_gram45_left.bind (run row12134Orientation.signs 3 0x84b9b4a99143))).map Grid.toRows)
private def box12134_12_gram46_run0 : Option (Grid 12) := box12134_12_gram46_run0Rows.map Grid.ofRows
private theorem box12134_12_gram46_run0_eq : (box12134_12_gram45_left.bind (run row12134Orientation.signs 3 0x84b9b4a99143)) = box12134_12_gram46_run0 := by decide +kernel

private theorem box12134_12_gram46_run : box12134_12_gram45_left.bind (run row12134Orientation.signs 3 0x84b9b4a99143) = box12134_12_gram46_run0 :=
  box12134_12_gram46_run0_eq

private def box12134_12_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_12_gram46_run0 0 0 3 9 (49338460039980) false).map Grid.toRows)
private def box12134_12_gram46_left : Option (Grid 12) := box12134_12_gram46_leftRows.map Grid.ofRows
private theorem box12134_12_gram46_left_eq : splitChild? row12134Orientation.signs box12134_12_gram46_run0 0 0 3 9 (49338460039980) false = box12134_12_gram46_left := by decide +kernel

private def box12134_12_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_12_gram46_run0 0 0 3 9 (49338460039980) true).map Grid.toRows)
private def box12134_12_gram46_right : Option (Grid 12) := box12134_12_gram46_rightRows.map Grid.ofRows
private theorem box12134_12_gram46_right_eq : splitChild? row12134Orientation.signs box12134_12_gram46_run0 0 0 3 9 (49338460039980) true = box12134_12_gram46_right := by decide +kernel

private def box12134_12_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_12_gram46_left.bind (run row12134Orientation.signs 7 0x7065758387435398439887a38493))).map Grid.toRows)
private def box12134_12_gram47_run0 : Option (Grid 12) := box12134_12_gram47_run0Rows.map Grid.ofRows
private theorem box12134_12_gram47_run0_eq : (box12134_12_gram46_left.bind (run row12134Orientation.signs 7 0x7065758387435398439887a38493)) = box12134_12_gram47_run0 := by decide +kernel

private theorem box12134_12_gram47_run : box12134_12_gram46_left.bind (run row12134Orientation.signs 7 0x7065758387435398439887a38493) = box12134_12_gram47_run0 :=
  box12134_12_gram47_run0_eq

def box12134_12_gram47 : Tree 12 := .close 7 0x7065758387435398439887a38493
private theorem box12134_12_gram47_checked : box12134_12_gram47.checkToFrom row12134Orientation.signs (fun _ => false) box12134_12_gram46_left = true :=
  Tree.checkToFrom_close_eq box12134_12_gram47_run (by decide +kernel)

private def box12134_12_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_12_gram46_right.bind (run row12134Orientation.signs 32 0x84b995b891a4b8a372a3a193719332a591a4b394a19340315340431053985098a29791a4a19392719031403197ba95b891a4b8a3b7a372a3a193b39443109783403143a991a487a3a893a193))).map Grid.toRows)
private def box12134_12_gram48_run0 : Option (Grid 12) := box12134_12_gram48_run0Rows.map Grid.ofRows
private theorem box12134_12_gram48_run0_eq : (box12134_12_gram46_right.bind (run row12134Orientation.signs 32 0x84b995b891a4b8a372a3a193719332a591a4b394a19340315340431053985098a29791a4a19392719031403197ba95b891a4b8a3b7a372a3a193b39443109783403143a991a487a3a893a193)) = box12134_12_gram48_run0 := by decide +kernel

private def box12134_12_gram48_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_12_gram48_run0.bind (run row12134Orientation.signs 6 0x84b995b891a4b8a372a3a193))).map Grid.toRows)
private def box12134_12_gram48_run32 : Option (Grid 12) := box12134_12_gram48_run32Rows.map Grid.ofRows
private theorem box12134_12_gram48_run32_eq : (box12134_12_gram48_run0.bind (run row12134Orientation.signs 6 0x84b995b891a4b8a372a3a193)) = box12134_12_gram48_run32 := by decide +kernel

private theorem box12134_12_gram48_run : box12134_12_gram46_right.bind (run row12134Orientation.signs 38 0x84b995b891a4b8a372a3a193719332a591a4b394a19340315340431053985098a29791a4a19392719031403197ba95b891a4b8a3b7a372a3a193b39443109783403143a991a487a3a893a193) = box12134_12_gram48_run32 :=
  run_from_eq row12134Orientation.signs 32 6 0x84b995b891a4b8a372a3a193719332a591a4b394a19340315340431053985098a29791a4a19392719031403197ba95b891a4b8a3b7a372a3a193b39443109783403143a991a487a3a893a193 box12134_12_gram48_run0_eq (box12134_12_gram48_run32_eq)

private def box12134_12_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_12_gram48_run32 0 0 3 9 (60713609317741) false).map Grid.toRows)
private def box12134_12_gram48_left : Option (Grid 12) := box12134_12_gram48_leftRows.map Grid.ofRows
private theorem box12134_12_gram48_left_eq : splitChild? row12134Orientation.signs box12134_12_gram48_run32 0 0 3 9 (60713609317741) false = box12134_12_gram48_left := by decide +kernel

private def box12134_12_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_12_gram48_run32 0 0 3 9 (60713609317741) true).map Grid.toRows)
private def box12134_12_gram48_right : Option (Grid 12) := box12134_12_gram48_rightRows.map Grid.ofRows
private theorem box12134_12_gram48_right_eq : splitChild? row12134Orientation.signs box12134_12_gram48_run32 0 0 3 9 (60713609317741) true = box12134_12_gram48_right := by decide +kernel

private def box12134_12_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_12_gram48_left.bind (run row12134Orientation.signs 32 0x604242714031213064204310321064b942b93297219772b6b26591a460846574b7a37593a1937193978374a296526452b27142718741923140315480213043104210321053ba84b964b9b8a995b853985098219772b696b5b1a491a4a894b394b7a38493a193819371939783804365b2b27187419031403195802130431084b9b8a995b8b27672a532a5b1a491a4a894b394b7a375938493a1938193719390314031431053ba84b9b8a9b3a943a995b8539886a7a29772a591a4b89487a3a89375938493a19397839271403121304310))).map Grid.toRows)
private def box12134_12_gram49_run0 : Option (Grid 12) := box12134_12_gram49_run0Rows.map Grid.ofRows
private theorem box12134_12_gram49_run0_eq : (box12134_12_gram48_left.bind (run row12134Orientation.signs 32 0x604242714031213064204310321064b942b93297219772b6b26591a460846574b7a37593a1937193978374a296526452b27142718741923140315480213043104210321053ba84b964b9b8a995b853985098219772b696b5b1a491a4a894b394b7a38493a193819371939783804365b2b27187419031403195802130431084b9b8a995b8b27672a532a5b1a491a4a894b394b7a375938493a1938193719390314031431053ba84b9b8a9b3a943a995b8539886a7a29772a591a4b89487a3a89375938493a19397839271403121304310)) = box12134_12_gram49_run0 := by decide +kernel

private def box12134_12_gram49_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_12_gram49_run0.bind (run row12134Orientation.signs 32 0x604242714031213064204310321064b942b93297219772b6b26591a460846574b7a37593a1937193978374a296526452b27142718741923140315480213043104210321053ba84b964b9b8a995b853985098219772b696b5b1a491a4a894b394b7a38493a193819371939783804365b2b27187419031403195802130431084b9b8a995b8b27672a532a5b1a491a4a894))).map Grid.toRows)
private def box12134_12_gram49_run32 : Option (Grid 12) := box12134_12_gram49_run32Rows.map Grid.ofRows
private theorem box12134_12_gram49_run32_eq : (box12134_12_gram49_run0.bind (run row12134Orientation.signs 32 0x604242714031213064204310321064b942b93297219772b6b26591a460846574b7a37593a1937193978374a296526452b27142718741923140315480213043104210321053ba84b964b9b8a995b853985098219772b696b5b1a491a4a894b394b7a38493a193819371939783804365b2b27187419031403195802130431084b9b8a995b8b27672a532a5b1a491a4a894)) = box12134_12_gram49_run32 := by decide +kernel

private def box12134_12_gram49_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_12_gram49_run32.bind (run row12134Orientation.signs 32 0x604242714031213064204310321064b942b93297219772b6b26591a460846574b7a37593a1937193978374a296526452b27142718741923140315480213043104210321053ba84b964b9b8a995b85398))).map Grid.toRows)
private def box12134_12_gram49_run64 : Option (Grid 12) := box12134_12_gram49_run64Rows.map Grid.ofRows
private theorem box12134_12_gram49_run64_eq : (box12134_12_gram49_run32.bind (run row12134Orientation.signs 32 0x604242714031213064204310321064b942b93297219772b6b26591a460846574b7a37593a1937193978374a296526452b27142718741923140315480213043104210321053ba84b964b9b8a995b85398)) = box12134_12_gram49_run64 := by decide +kernel

private def box12134_12_gram49_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_12_gram49_run64.bind (run row12134Orientation.signs 8 0x604242714031213064204310321064b9))).map Grid.toRows)
private def box12134_12_gram49_run96 : Option (Grid 12) := box12134_12_gram49_run96Rows.map Grid.ofRows
private theorem box12134_12_gram49_run96_eq : (box12134_12_gram49_run64.bind (run row12134Orientation.signs 8 0x604242714031213064204310321064b9)) = box12134_12_gram49_run96 := by decide +kernel

private theorem box12134_12_gram49_run : box12134_12_gram48_left.bind (run row12134Orientation.signs 104 0x604242714031213064204310321064b942b93297219772b6b26591a460846574b7a37593a1937193978374a296526452b27142718741923140315480213043104210321053ba84b964b9b8a995b853985098219772b696b5b1a491a4a894b394b7a38493a193819371939783804365b2b27187419031403195802130431084b9b8a995b8b27672a532a5b1a491a4a894b394b7a375938493a1938193719390314031431053ba84b9b8a9b3a943a995b8539886a7a29772a591a4b89487a3a89375938493a19397839271403121304310) = box12134_12_gram49_run96 :=
  run_from_eq row12134Orientation.signs 32 72 0x604242714031213064204310321064b942b93297219772b6b26591a460846574b7a37593a1937193978374a296526452b27142718741923140315480213043104210321053ba84b964b9b8a995b853985098219772b696b5b1a491a4a894b394b7a38493a193819371939783804365b2b27187419031403195802130431084b9b8a995b8b27672a532a5b1a491a4a894b394b7a375938493a1938193719390314031431053ba84b9b8a9b3a943a995b8539886a7a29772a591a4b89487a3a89375938493a19397839271403121304310 box12134_12_gram49_run0_eq (run_from_eq row12134Orientation.signs 32 40 0x604242714031213064204310321064b942b93297219772b6b26591a460846574b7a37593a1937193978374a296526452b27142718741923140315480213043104210321053ba84b964b9b8a995b853985098219772b696b5b1a491a4a894b394b7a38493a193819371939783804365b2b27187419031403195802130431084b9b8a995b8b27672a532a5b1a491a4a894 box12134_12_gram49_run32_eq (run_from_eq row12134Orientation.signs 32 8 0x604242714031213064204310321064b942b93297219772b6b26591a460846574b7a37593a1937193978374a296526452b27142718741923140315480213043104210321053ba84b964b9b8a995b85398 box12134_12_gram49_run64_eq (box12134_12_gram49_run96_eq)))

def box12134_12_gram49 : Tree 12 := .close 104 0x604242714031213064204310321064b942b93297219772b6b26591a460846574b7a37593a1937193978374a296526452b27142718741923140315480213043104210321053ba84b964b9b8a995b853985098219772b696b5b1a491a4a894b394b7a38493a193819371939783804365b2b27187419031403195802130431084b9b8a995b8b27672a532a5b1a491a4a894b394b7a375938493a1938193719390314031431053ba84b9b8a9b3a943a995b8539886a7a29772a591a4b89487a3a89375938493a19397839271403121304310
private theorem box12134_12_gram49_checked : box12134_12_gram49.checkToFrom row12134Orientation.signs (fun _ => false) box12134_12_gram48_left = true :=
  Tree.checkToFrom_close_eq box12134_12_gram49_run (by decide +kernel)

private def box12134_12_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_12_gram48_right.bind (run row12134Orientation.signs 32 0xb076b0a4a09460746054b4a354a390a3b79397837081403154a0534043ba64b95098b3a796b5b394a39487a3a8938193a0437043879190317031431091a4a094a19381937193974391434031958043109031403143a9))).map Grid.toRows)
private def box12134_12_gram50_run0 : Option (Grid 12) := box12134_12_gram50_run0Rows.map Grid.ofRows
private theorem box12134_12_gram50_run0_eq : (box12134_12_gram48_right.bind (run row12134Orientation.signs 32 0xb076b0a4a09460746054b4a354a390a3b79397837081403154a0534043ba64b95098b3a796b5b394a39487a3a8938193a0437043879190317031431091a4a094a19381937193974391434031958043109031403143a9)) = box12134_12_gram50_run0 := by decide +kernel

private def box12134_12_gram50_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_12_gram50_run0.bind (run row12134Orientation.signs 11 0xb076b0a4a09460746054b4a354a390a3b79397837081))).map Grid.toRows)
private def box12134_12_gram50_run32 : Option (Grid 12) := box12134_12_gram50_run32Rows.map Grid.ofRows
private theorem box12134_12_gram50_run32_eq : (box12134_12_gram50_run0.bind (run row12134Orientation.signs 11 0xb076b0a4a09460746054b4a354a390a3b79397837081)) = box12134_12_gram50_run32 := by decide +kernel

private theorem box12134_12_gram50_run : box12134_12_gram48_right.bind (run row12134Orientation.signs 43 0xb076b0a4a09460746054b4a354a390a3b79397837081403154a0534043ba64b95098b3a796b5b394a39487a3a8938193a0437043879190317031431091a4a094a19381937193974391434031958043109031403143a9) = box12134_12_gram50_run32 :=
  run_from_eq row12134Orientation.signs 32 11 0xb076b0a4a09460746054b4a354a390a3b79397837081403154a0534043ba64b95098b3a796b5b394a39487a3a8938193a0437043879190317031431091a4a094a19381937193974391434031958043109031403143a9 box12134_12_gram50_run0_eq (box12134_12_gram50_run32_eq)

def box12134_12_gram50 : Tree 12 := .close 43 0xb076b0a4a09460746054b4a354a390a3b79397837081403154a0534043ba64b95098b3a796b5b394a39487a3a8938193a0437043879190317031431091a4a094a19381937193974391434031958043109031403143a9
private theorem box12134_12_gram50_checked : box12134_12_gram50.checkToFrom row12134Orientation.signs (fun _ => false) box12134_12_gram48_right = true :=
  Tree.checkToFrom_close_eq box12134_12_gram50_run (by decide +kernel)

def box12134_12_gram48 : Tree 12 := .split 38 0x84b995b891a4b8a372a3a193719332a591a4b394a19340315340431053985098a29791a4a19392719031403197ba95b891a4b8a3b7a372a3a193b39443109783403143a991a487a3a893a193 3 9 (60713609317741) box12134_12_gram49 box12134_12_gram50
private theorem box12134_12_gram48_checked : box12134_12_gram48.checkToFrom row12134Orientation.signs (fun _ => false) box12134_12_gram46_right = true :=
  Tree.checkToFrom_split_eq box12134_12_gram48_run box12134_12_gram48_left_eq box12134_12_gram48_right_eq box12134_12_gram49_checked box12134_12_gram50_checked

def box12134_12_gram46 : Tree 12 := .split 3 0x84b9b4a99143 3 9 (49338460039980) box12134_12_gram47 box12134_12_gram48
private theorem box12134_12_gram46_checked : box12134_12_gram46.checkToFrom row12134Orientation.signs (fun _ => false) box12134_12_gram45_left = true :=
  Tree.checkToFrom_split_eq box12134_12_gram46_run box12134_12_gram46_left_eq box12134_12_gram46_right_eq box12134_12_gram47_checked box12134_12_gram48_checked

private def box12134_12_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_12_gram45_right.bind (run row12134Orientation.signs 32 0x407664b5657460747054b4a354a3758374838743704364524231403154a084902170534032404310421074ba5398509842a772a590a4b7a387a375a3a073a04370434031431074ba53ba43ba84b964b9b4a9b3a995b8539893a4b8a3b7a3a8934031))).map Grid.toRows)
private def box12134_12_gram51_run0 : Option (Grid 12) := box12134_12_gram51_run0Rows.map Grid.ofRows
private theorem box12134_12_gram51_run0_eq : (box12134_12_gram45_right.bind (run row12134Orientation.signs 32 0x407664b5657460747054b4a354a3758374838743704364524231403154a084902170534032404310421074ba5398509842a772a590a4b7a387a375a3a073a04370434031431074ba53ba43ba84b964b9b4a9b3a995b8539893a4b8a3b7a3a8934031)) = box12134_12_gram51_run0 := by decide +kernel

private def box12134_12_gram51_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_12_gram51_run0.bind (run row12134Orientation.signs 17 0x407664b5657460747054b4a354a3758374838743704364524231403154a084902170))).map Grid.toRows)
private def box12134_12_gram51_run32 : Option (Grid 12) := box12134_12_gram51_run32Rows.map Grid.ofRows
private theorem box12134_12_gram51_run32_eq : (box12134_12_gram51_run0.bind (run row12134Orientation.signs 17 0x407664b5657460747054b4a354a3758374838743704364524231403154a084902170)) = box12134_12_gram51_run32 := by decide +kernel

private theorem box12134_12_gram51_run : box12134_12_gram45_right.bind (run row12134Orientation.signs 49 0x407664b5657460747054b4a354a3758374838743704364524231403154a084902170534032404310421074ba5398509842a772a590a4b7a387a375a3a073a04370434031431074ba53ba43ba84b964b9b4a9b3a995b8539893a4b8a3b7a3a8934031) = box12134_12_gram51_run32 :=
  run_from_eq row12134Orientation.signs 32 17 0x407664b5657460747054b4a354a3758374838743704364524231403154a084902170534032404310421074ba5398509842a772a590a4b7a387a375a3a073a04370434031431074ba53ba43ba84b964b9b4a9b3a995b8539893a4b8a3b7a3a8934031 box12134_12_gram51_run0_eq (box12134_12_gram51_run32_eq)

def box12134_12_gram51 : Tree 12 := .close 49 0x407664b5657460747054b4a354a3758374838743704364524231403154a084902170534032404310421074ba5398509842a772a590a4b7a387a375a3a073a04370434031431074ba53ba43ba84b964b9b4a9b3a995b8539893a4b8a3b7a3a8934031
private theorem box12134_12_gram51_checked : box12134_12_gram51.checkToFrom row12134Orientation.signs (fun _ => false) box12134_12_gram45_right = true :=
  Tree.checkToFrom_close_eq box12134_12_gram51_run (by decide +kernel)

def box12134_12_gram45 : Tree 12 := .split 27 0x95b8b394b8a3b4a343104031431040314310403143104031431040314310403143104031431043bab3a9b39440314310403143bab3a7 9 10 (94839057151026) box12134_12_gram46 box12134_12_gram51
private theorem box12134_12_gram45_checked : box12134_12_gram45.checkToFrom row12134Orientation.signs (fun _ => false) box12134_12_gram43_right = true :=
  Tree.checkToFrom_split_eq box12134_12_gram45_run box12134_12_gram45_left_eq box12134_12_gram45_right_eq box12134_12_gram46_checked box12134_12_gram51_checked

def box12134_12_gram43 : Tree 12 := .split 4 0xb394439884b9b4a9 3 10 (-49338460039981) box12134_12_gram44 box12134_12_gram45
private theorem box12134_12_gram43_checked : box12134_12_gram43.checkToFrom row12134Orientation.signs (fun _ => false) box12134_12_gram41_right = true :=
  Tree.checkToFrom_split_eq box12134_12_gram43_run box12134_12_gram43_left_eq box12134_12_gram43_right_eq box12134_12_gram44_checked box12134_12_gram45_checked

def box12134_12_gram41 : Tree 12 := .split 0 0x0 9 10 (72088758595503) box12134_12_gram42 box12134_12_gram43
private theorem box12134_12_gram41_checked : box12134_12_gram41.checkToFrom row12134Orientation.signs (fun _ => false) box12134_12_gram35_right = true :=
  Tree.checkToFrom_split_eq box12134_12_gram41_run box12134_12_gram41_left_eq box12134_12_gram41_right_eq box12134_12_gram42_checked box12134_12_gram43_checked

def box12134_12_gram35 : Tree 12 := .split 2 0xb3945398 3 10 (-72088758595504) box12134_12_gram36 box12134_12_gram41
private theorem box12134_12_gram35_checked : box12134_12_gram35.checkToFrom row12134Orientation.signs (fun _ => false) box12134_12_gram34_left = true :=
  Tree.checkToFrom_split_eq box12134_12_gram35_run box12134_12_gram35_left_eq box12134_12_gram35_right_eq box12134_12_gram36_checked box12134_12_gram41_checked

private theorem box12134_12_gram52_run : box12134_12_gram34_right.bind (run row12134Orientation.signs 0 0x0) = box12134_12_gram34_right :=
  run_from_zero row12134Orientation.signs 0 box12134_12_gram34_right

private def box12134_12_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_12_gram34_right 0 0 3 10 (-72088758595504) false).map Grid.toRows)
private def box12134_12_gram52_left : Option (Grid 12) := box12134_12_gram52_leftRows.map Grid.ofRows
private theorem box12134_12_gram52_left_eq : splitChild? row12134Orientation.signs box12134_12_gram34_right 0 0 3 10 (-72088758595504) false = box12134_12_gram52_left := by decide +kernel

private def box12134_12_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_12_gram34_right 0 0 3 10 (-72088758595504) true).map Grid.toRows)
private def box12134_12_gram52_right : Option (Grid 12) := box12134_12_gram52_rightRows.map Grid.ofRows
private theorem box12134_12_gram52_right_eq : splitChild? row12134Orientation.signs box12134_12_gram34_right 0 0 3 10 (-72088758595504) true = box12134_12_gram52_right := by decide +kernel

private theorem box12134_12_gram53_run : box12134_12_gram52_left.bind (run row12134Orientation.signs 0 0x0) = box12134_12_gram52_left :=
  run_from_zero row12134Orientation.signs 0 box12134_12_gram52_left

private def box12134_12_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_12_gram52_left 0 0 9 10 (72088758595503) false).map Grid.toRows)
private def box12134_12_gram53_left : Option (Grid 12) := box12134_12_gram53_leftRows.map Grid.ofRows
private theorem box12134_12_gram53_left_eq : splitChild? row12134Orientation.signs box12134_12_gram52_left 0 0 9 10 (72088758595503) false = box12134_12_gram53_left := by decide +kernel

private def box12134_12_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_12_gram52_left 0 0 9 10 (72088758595503) true).map Grid.toRows)
private def box12134_12_gram53_right : Option (Grid 12) := box12134_12_gram53_rightRows.map Grid.ofRows
private theorem box12134_12_gram53_right_eq : splitChild? row12134Orientation.signs box12134_12_gram52_left 0 0 9 10 (72088758595503) true = box12134_12_gram53_right := by decide +kernel

private def box12134_12_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_12_gram53_left.bind (run row12134Orientation.signs 11 0xb4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9))).map Grid.toRows)
private def box12134_12_gram54_run0 : Option (Grid 12) := box12134_12_gram54_run0Rows.map Grid.ofRows
private theorem box12134_12_gram54_run0_eq : (box12134_12_gram53_left.bind (run row12134Orientation.signs 11 0xb4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9)) = box12134_12_gram54_run0 := by decide +kernel

private theorem box12134_12_gram54_run : box12134_12_gram53_left.bind (run row12134Orientation.signs 11 0xb4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9) = box12134_12_gram54_run0 :=
  box12134_12_gram54_run0_eq

def box12134_12_gram54 : Tree 12 := .close 11 0xb4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9
private theorem box12134_12_gram54_checked : box12134_12_gram54.checkToFrom row12134Orientation.signs (fun _ => false) box12134_12_gram53_left = true :=
  Tree.checkToFrom_close_eq box12134_12_gram54_run (by decide +kernel)

private theorem box12134_12_gram55_run : box12134_12_gram53_right.bind (run row12134Orientation.signs 0 0x0) = box12134_12_gram53_right :=
  run_from_zero row12134Orientation.signs 0 box12134_12_gram53_right

private def box12134_12_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_12_gram53_right 0 0 3 9 (94839057151026) false).map Grid.toRows)
private def box12134_12_gram55_left : Option (Grid 12) := box12134_12_gram55_leftRows.map Grid.ofRows
private theorem box12134_12_gram55_left_eq : splitChild? row12134Orientation.signs box12134_12_gram53_right 0 0 3 9 (94839057151026) false = box12134_12_gram55_left := by decide +kernel

private def box12134_12_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_12_gram53_right 0 0 3 9 (94839057151026) true).map Grid.toRows)
private def box12134_12_gram55_right : Option (Grid 12) := box12134_12_gram55_rightRows.map Grid.ofRows
private theorem box12134_12_gram55_right_eq : splitChild? row12134Orientation.signs box12134_12_gram53_right 0 0 3 9 (94839057151026) true = box12134_12_gram55_right := by decide +kernel

private theorem box12134_12_gram56_run : box12134_12_gram55_left.bind (run row12134Orientation.signs 0 0x0) = box12134_12_gram55_left :=
  run_from_zero row12134Orientation.signs 0 box12134_12_gram55_left

private def box12134_12_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_12_gram55_left 0 0 9 10 (94839057151026) false).map Grid.toRows)
private def box12134_12_gram56_left : Option (Grid 12) := box12134_12_gram56_leftRows.map Grid.ofRows
private theorem box12134_12_gram56_left_eq : splitChild? row12134Orientation.signs box12134_12_gram55_left 0 0 9 10 (94839057151026) false = box12134_12_gram56_left := by decide +kernel

private def box12134_12_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_12_gram55_left 0 0 9 10 (94839057151026) true).map Grid.toRows)
private def box12134_12_gram56_right : Option (Grid 12) := box12134_12_gram56_rightRows.map Grid.ofRows
private theorem box12134_12_gram56_right_eq : splitChild? row12134Orientation.signs box12134_12_gram55_left 0 0 9 10 (94839057151026) true = box12134_12_gram56_right := by decide +kernel

private def box12134_12_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_12_gram56_left.bind (run row12134Orientation.signs 4 0xb394b4a943a997a4))).map Grid.toRows)
private def box12134_12_gram57_run0 : Option (Grid 12) := box12134_12_gram57_run0Rows.map Grid.ofRows
private theorem box12134_12_gram57_run0_eq : (box12134_12_gram56_left.bind (run row12134Orientation.signs 4 0xb394b4a943a997a4)) = box12134_12_gram57_run0 := by decide +kernel

private theorem box12134_12_gram57_run : box12134_12_gram56_left.bind (run row12134Orientation.signs 4 0xb394b4a943a997a4) = box12134_12_gram57_run0 :=
  box12134_12_gram57_run0_eq

private def box12134_12_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_12_gram57_run0 0 0 3 10 (-94839057151027) false).map Grid.toRows)
private def box12134_12_gram57_left : Option (Grid 12) := box12134_12_gram57_leftRows.map Grid.ofRows
private theorem box12134_12_gram57_left_eq : splitChild? row12134Orientation.signs box12134_12_gram57_run0 0 0 3 10 (-94839057151027) false = box12134_12_gram57_left := by decide +kernel

private def box12134_12_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_12_gram57_run0 0 0 3 10 (-94839057151027) true).map Grid.toRows)
private def box12134_12_gram57_right : Option (Grid 12) := box12134_12_gram57_rightRows.map Grid.ofRows
private theorem box12134_12_gram57_right_eq : splitChild? row12134Orientation.signs box12134_12_gram57_run0 0 0 3 10 (-94839057151027) true = box12134_12_gram57_right := by decide +kernel

private def box12134_12_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_12_gram57_left.bind (run row12134Orientation.signs 14 0xb197b1a491a4b794a194917497a39783a173a3b9b3a9b3a787a3a893))).map Grid.toRows)
private def box12134_12_gram58_run0 : Option (Grid 12) := box12134_12_gram58_run0Rows.map Grid.ofRows
private theorem box12134_12_gram58_run0_eq : (box12134_12_gram57_left.bind (run row12134Orientation.signs 14 0xb197b1a491a4b794a194917497a39783a173a3b9b3a9b3a787a3a893)) = box12134_12_gram58_run0 := by decide +kernel

private theorem box12134_12_gram58_run : box12134_12_gram57_left.bind (run row12134Orientation.signs 14 0xb197b1a491a4b794a194917497a39783a173a3b9b3a9b3a787a3a893) = box12134_12_gram58_run0 :=
  box12134_12_gram58_run0_eq

def box12134_12_gram58 : Tree 12 := .close 14 0xb197b1a491a4b794a194917497a39783a173a3b9b3a9b3a787a3a893
private theorem box12134_12_gram58_checked : box12134_12_gram58.checkToFrom row12134Orientation.signs (fun _ => false) box12134_12_gram57_left = true :=
  Tree.checkToFrom_close_eq box12134_12_gram58_run (by decide +kernel)

private def box12134_12_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_12_gram57_right.bind (run row12134Orientation.signs 6 0xb3a7b7949783b3a987a3a893))).map Grid.toRows)
private def box12134_12_gram59_run0 : Option (Grid 12) := box12134_12_gram59_run0Rows.map Grid.ofRows
private theorem box12134_12_gram59_run0_eq : (box12134_12_gram57_right.bind (run row12134Orientation.signs 6 0xb3a7b7949783b3a987a3a893)) = box12134_12_gram59_run0 := by decide +kernel

private theorem box12134_12_gram59_run : box12134_12_gram57_right.bind (run row12134Orientation.signs 6 0xb3a7b7949783b3a987a3a893) = box12134_12_gram59_run0 :=
  box12134_12_gram59_run0_eq

def box12134_12_gram59 : Tree 12 := .close 6 0xb3a7b7949783b3a987a3a893
private theorem box12134_12_gram59_checked : box12134_12_gram59.checkToFrom row12134Orientation.signs (fun _ => false) box12134_12_gram57_right = true :=
  Tree.checkToFrom_close_eq box12134_12_gram59_run (by decide +kernel)

def box12134_12_gram57 : Tree 12 := .split 4 0xb394b4a943a997a4 3 10 (-94839057151027) box12134_12_gram58 box12134_12_gram59
private theorem box12134_12_gram57_checked : box12134_12_gram57.checkToFrom row12134Orientation.signs (fun _ => false) box12134_12_gram56_left = true :=
  Tree.checkToFrom_split_eq box12134_12_gram57_run box12134_12_gram57_left_eq box12134_12_gram57_right_eq box12134_12_gram58_checked box12134_12_gram59_checked

private def box12134_12_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_12_gram56_right.bind (run row12134Orientation.signs 11 0xa3b9b3a9b3a7b794b394978397bab4a943a987a3a893))).map Grid.toRows)
private def box12134_12_gram60_run0 : Option (Grid 12) := box12134_12_gram60_run0Rows.map Grid.ofRows
private theorem box12134_12_gram60_run0_eq : (box12134_12_gram56_right.bind (run row12134Orientation.signs 11 0xa3b9b3a9b3a7b794b394978397bab4a943a987a3a893)) = box12134_12_gram60_run0 := by decide +kernel

private theorem box12134_12_gram60_run : box12134_12_gram56_right.bind (run row12134Orientation.signs 11 0xa3b9b3a9b3a7b794b394978397bab4a943a987a3a893) = box12134_12_gram60_run0 :=
  box12134_12_gram60_run0_eq

def box12134_12_gram60 : Tree 12 := .close 11 0xa3b9b3a9b3a7b794b394978397bab4a943a987a3a893
private theorem box12134_12_gram60_checked : box12134_12_gram60.checkToFrom row12134Orientation.signs (fun _ => false) box12134_12_gram56_right = true :=
  Tree.checkToFrom_close_eq box12134_12_gram60_run (by decide +kernel)

def box12134_12_gram56 : Tree 12 := .split 0 0x0 9 10 (94839057151026) box12134_12_gram57 box12134_12_gram60
private theorem box12134_12_gram56_checked : box12134_12_gram56.checkToFrom row12134Orientation.signs (fun _ => false) box12134_12_gram55_left = true :=
  Tree.checkToFrom_split_eq box12134_12_gram56_run box12134_12_gram56_left_eq box12134_12_gram56_right_eq box12134_12_gram57_checked box12134_12_gram60_checked

private theorem box12134_12_gram61_run : box12134_12_gram55_right.bind (run row12134Orientation.signs 0 0x0) = box12134_12_gram55_right :=
  run_from_zero row12134Orientation.signs 0 box12134_12_gram55_right

private def box12134_12_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_12_gram55_right 0 0 9 10 (94839057151026) false).map Grid.toRows)
private def box12134_12_gram61_left : Option (Grid 12) := box12134_12_gram61_leftRows.map Grid.ofRows
private theorem box12134_12_gram61_left_eq : splitChild? row12134Orientation.signs box12134_12_gram55_right 0 0 9 10 (94839057151026) false = box12134_12_gram61_left := by decide +kernel

private def box12134_12_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_12_gram55_right 0 0 9 10 (94839057151026) true).map Grid.toRows)
private def box12134_12_gram61_right : Option (Grid 12) := box12134_12_gram61_rightRows.map Grid.ofRows
private theorem box12134_12_gram61_right_eq : splitChild? row12134Orientation.signs box12134_12_gram55_right 0 0 9 10 (94839057151026) true = box12134_12_gram61_right := by decide +kernel

private def box12134_12_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_12_gram61_left.bind (run row12134Orientation.signs 4 0xb394b4a943a997a4))).map Grid.toRows)
private def box12134_12_gram62_run0 : Option (Grid 12) := box12134_12_gram62_run0Rows.map Grid.ofRows
private theorem box12134_12_gram62_run0_eq : (box12134_12_gram61_left.bind (run row12134Orientation.signs 4 0xb394b4a943a997a4)) = box12134_12_gram62_run0 := by decide +kernel

private theorem box12134_12_gram62_run : box12134_12_gram61_left.bind (run row12134Orientation.signs 4 0xb394b4a943a997a4) = box12134_12_gram62_run0 :=
  box12134_12_gram62_run0_eq

private def box12134_12_gram62_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_12_gram62_run0 0 0 3 10 (-94839057151027) false).map Grid.toRows)
private def box12134_12_gram62_left : Option (Grid 12) := box12134_12_gram62_leftRows.map Grid.ofRows
private theorem box12134_12_gram62_left_eq : splitChild? row12134Orientation.signs box12134_12_gram62_run0 0 0 3 10 (-94839057151027) false = box12134_12_gram62_left := by decide +kernel

private def box12134_12_gram62_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_12_gram62_run0 0 0 3 10 (-94839057151027) true).map Grid.toRows)
private def box12134_12_gram62_right : Option (Grid 12) := box12134_12_gram62_rightRows.map Grid.ofRows
private theorem box12134_12_gram62_right_eq : splitChild? row12134Orientation.signs box12134_12_gram62_run0 0 0 3 10 (-94839057151027) true = box12134_12_gram62_right := by decide +kernel

private def box12134_12_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_12_gram62_left.bind (run row12134Orientation.signs 8 0xb3a7a397b79497a39783b3a987a3a893))).map Grid.toRows)
private def box12134_12_gram63_run0 : Option (Grid 12) := box12134_12_gram63_run0Rows.map Grid.ofRows
private theorem box12134_12_gram63_run0_eq : (box12134_12_gram62_left.bind (run row12134Orientation.signs 8 0xb3a7a397b79497a39783b3a987a3a893)) = box12134_12_gram63_run0 := by decide +kernel

private theorem box12134_12_gram63_run : box12134_12_gram62_left.bind (run row12134Orientation.signs 8 0xb3a7a397b79497a39783b3a987a3a893) = box12134_12_gram63_run0 :=
  box12134_12_gram63_run0_eq

def box12134_12_gram63 : Tree 12 := .close 8 0xb3a7a397b79497a39783b3a987a3a893
private theorem box12134_12_gram63_checked : box12134_12_gram63.checkToFrom row12134Orientation.signs (fun _ => false) box12134_12_gram62_left = true :=
  Tree.checkToFrom_close_eq box12134_12_gram63_run (by decide +kernel)

private def box12134_12_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_12_gram62_right.bind (run row12134Orientation.signs 7 0xa3b9b3a7b7949783b3a987a3a893))).map Grid.toRows)
private def box12134_12_gram64_run0 : Option (Grid 12) := box12134_12_gram64_run0Rows.map Grid.ofRows
private theorem box12134_12_gram64_run0_eq : (box12134_12_gram62_right.bind (run row12134Orientation.signs 7 0xa3b9b3a7b7949783b3a987a3a893)) = box12134_12_gram64_run0 := by decide +kernel

private theorem box12134_12_gram64_run : box12134_12_gram62_right.bind (run row12134Orientation.signs 7 0xa3b9b3a7b7949783b3a987a3a893) = box12134_12_gram64_run0 :=
  box12134_12_gram64_run0_eq

def box12134_12_gram64 : Tree 12 := .close 7 0xa3b9b3a7b7949783b3a987a3a893
private theorem box12134_12_gram64_checked : box12134_12_gram64.checkToFrom row12134Orientation.signs (fun _ => false) box12134_12_gram62_right = true :=
  Tree.checkToFrom_close_eq box12134_12_gram64_run (by decide +kernel)

def box12134_12_gram62 : Tree 12 := .split 4 0xb394b4a943a997a4 3 10 (-94839057151027) box12134_12_gram63 box12134_12_gram64
private theorem box12134_12_gram62_checked : box12134_12_gram62.checkToFrom row12134Orientation.signs (fun _ => false) box12134_12_gram61_left = true :=
  Tree.checkToFrom_split_eq box12134_12_gram62_run box12134_12_gram62_left_eq box12134_12_gram62_right_eq box12134_12_gram63_checked box12134_12_gram64_checked

private def box12134_12_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_12_gram61_right.bind (run row12134Orientation.signs 3 0xb394b4a943a9))).map Grid.toRows)
private def box12134_12_gram65_run0 : Option (Grid 12) := box12134_12_gram65_run0Rows.map Grid.ofRows
private theorem box12134_12_gram65_run0_eq : (box12134_12_gram61_right.bind (run row12134Orientation.signs 3 0xb394b4a943a9)) = box12134_12_gram65_run0 := by decide +kernel

private theorem box12134_12_gram65_run : box12134_12_gram61_right.bind (run row12134Orientation.signs 3 0xb394b4a943a9) = box12134_12_gram65_run0 :=
  box12134_12_gram65_run0_eq

private def box12134_12_gram65_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_12_gram65_run0 0 0 3 10 (-94839057151027) false).map Grid.toRows)
private def box12134_12_gram65_left : Option (Grid 12) := box12134_12_gram65_leftRows.map Grid.ofRows
private theorem box12134_12_gram65_left_eq : splitChild? row12134Orientation.signs box12134_12_gram65_run0 0 0 3 10 (-94839057151027) false = box12134_12_gram65_left := by decide +kernel

private def box12134_12_gram65_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_12_gram65_run0 0 0 3 10 (-94839057151027) true).map Grid.toRows)
private def box12134_12_gram65_right : Option (Grid 12) := box12134_12_gram65_rightRows.map Grid.ofRows
private theorem box12134_12_gram65_right_eq : splitChild? row12134Orientation.signs box12134_12_gram65_run0 0 0 3 10 (-94839057151027) true = box12134_12_gram65_right := by decide +kernel

private def box12134_12_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_12_gram65_left.bind (run row12134Orientation.signs 7 0xb3a7b79497a39783b3a987a3a893))).map Grid.toRows)
private def box12134_12_gram66_run0 : Option (Grid 12) := box12134_12_gram66_run0Rows.map Grid.ofRows
private theorem box12134_12_gram66_run0_eq : (box12134_12_gram65_left.bind (run row12134Orientation.signs 7 0xb3a7b79497a39783b3a987a3a893)) = box12134_12_gram66_run0 := by decide +kernel

private theorem box12134_12_gram66_run : box12134_12_gram65_left.bind (run row12134Orientation.signs 7 0xb3a7b79497a39783b3a987a3a893) = box12134_12_gram66_run0 :=
  box12134_12_gram66_run0_eq

def box12134_12_gram66 : Tree 12 := .close 7 0xb3a7b79497a39783b3a987a3a893
private theorem box12134_12_gram66_checked : box12134_12_gram66.checkToFrom row12134Orientation.signs (fun _ => false) box12134_12_gram65_left = true :=
  Tree.checkToFrom_close_eq box12134_12_gram66_run (by decide +kernel)

private def box12134_12_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_12_gram65_right.bind (run row12134Orientation.signs 8 0xa3b9b3a7b79497a39783b3a987a3a893))).map Grid.toRows)
private def box12134_12_gram67_run0 : Option (Grid 12) := box12134_12_gram67_run0Rows.map Grid.ofRows
private theorem box12134_12_gram67_run0_eq : (box12134_12_gram65_right.bind (run row12134Orientation.signs 8 0xa3b9b3a7b79497a39783b3a987a3a893)) = box12134_12_gram67_run0 := by decide +kernel

private theorem box12134_12_gram67_run : box12134_12_gram65_right.bind (run row12134Orientation.signs 8 0xa3b9b3a7b79497a39783b3a987a3a893) = box12134_12_gram67_run0 :=
  box12134_12_gram67_run0_eq

def box12134_12_gram67 : Tree 12 := .close 8 0xa3b9b3a7b79497a39783b3a987a3a893
private theorem box12134_12_gram67_checked : box12134_12_gram67.checkToFrom row12134Orientation.signs (fun _ => false) box12134_12_gram65_right = true :=
  Tree.checkToFrom_close_eq box12134_12_gram67_run (by decide +kernel)

def box12134_12_gram65 : Tree 12 := .split 3 0xb394b4a943a9 3 10 (-94839057151027) box12134_12_gram66 box12134_12_gram67
private theorem box12134_12_gram65_checked : box12134_12_gram65.checkToFrom row12134Orientation.signs (fun _ => false) box12134_12_gram61_right = true :=
  Tree.checkToFrom_split_eq box12134_12_gram65_run box12134_12_gram65_left_eq box12134_12_gram65_right_eq box12134_12_gram66_checked box12134_12_gram67_checked

def box12134_12_gram61 : Tree 12 := .split 0 0x0 9 10 (94839057151026) box12134_12_gram62 box12134_12_gram65
private theorem box12134_12_gram61_checked : box12134_12_gram61.checkToFrom row12134Orientation.signs (fun _ => false) box12134_12_gram55_right = true :=
  Tree.checkToFrom_split_eq box12134_12_gram61_run box12134_12_gram61_left_eq box12134_12_gram61_right_eq box12134_12_gram62_checked box12134_12_gram65_checked

def box12134_12_gram55 : Tree 12 := .split 0 0x0 3 9 (94839057151026) box12134_12_gram56 box12134_12_gram61
private theorem box12134_12_gram55_checked : box12134_12_gram55.checkToFrom row12134Orientation.signs (fun _ => false) box12134_12_gram53_right = true :=
  Tree.checkToFrom_split_eq box12134_12_gram55_run box12134_12_gram55_left_eq box12134_12_gram55_right_eq box12134_12_gram56_checked box12134_12_gram61_checked

def box12134_12_gram53 : Tree 12 := .split 0 0x0 9 10 (72088758595503) box12134_12_gram54 box12134_12_gram55
private theorem box12134_12_gram53_checked : box12134_12_gram53.checkToFrom row12134Orientation.signs (fun _ => false) box12134_12_gram52_left = true :=
  Tree.checkToFrom_split_eq box12134_12_gram53_run box12134_12_gram53_left_eq box12134_12_gram53_right_eq box12134_12_gram54_checked box12134_12_gram55_checked

private theorem box12134_12_gram68_run : box12134_12_gram52_right.bind (run row12134Orientation.signs 0 0x0) = box12134_12_gram52_right :=
  run_from_zero row12134Orientation.signs 0 box12134_12_gram52_right

private def box12134_12_gram68_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_12_gram52_right 0 0 9 10 (72088758595503) false).map Grid.toRows)
private def box12134_12_gram68_left : Option (Grid 12) := box12134_12_gram68_leftRows.map Grid.ofRows
private theorem box12134_12_gram68_left_eq : splitChild? row12134Orientation.signs box12134_12_gram52_right 0 0 9 10 (72088758595503) false = box12134_12_gram68_left := by decide +kernel

private def box12134_12_gram68_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_12_gram52_right 0 0 9 10 (72088758595503) true).map Grid.toRows)
private def box12134_12_gram68_right : Option (Grid 12) := box12134_12_gram68_rightRows.map Grid.ofRows
private theorem box12134_12_gram68_right_eq : splitChild? row12134Orientation.signs box12134_12_gram52_right 0 0 9 10 (72088758595503) true = box12134_12_gram68_right := by decide +kernel

private def box12134_12_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_12_gram68_left.bind (run row12134Orientation.signs 11 0xb4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9))).map Grid.toRows)
private def box12134_12_gram69_run0 : Option (Grid 12) := box12134_12_gram69_run0Rows.map Grid.ofRows
private theorem box12134_12_gram69_run0_eq : (box12134_12_gram68_left.bind (run row12134Orientation.signs 11 0xb4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9)) = box12134_12_gram69_run0 := by decide +kernel

private theorem box12134_12_gram69_run : box12134_12_gram68_left.bind (run row12134Orientation.signs 11 0xb4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9) = box12134_12_gram69_run0 :=
  box12134_12_gram69_run0_eq

def box12134_12_gram69 : Tree 12 := .close 11 0xb4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9
private theorem box12134_12_gram69_checked : box12134_12_gram69.checkToFrom row12134Orientation.signs (fun _ => false) box12134_12_gram68_left = true :=
  Tree.checkToFrom_close_eq box12134_12_gram69_run (by decide +kernel)

private def box12134_12_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_12_gram68_right.bind (run row12134Orientation.signs 2 0xb4a943a9))).map Grid.toRows)
private def box12134_12_gram70_run0 : Option (Grid 12) := box12134_12_gram70_run0Rows.map Grid.ofRows
private theorem box12134_12_gram70_run0_eq : (box12134_12_gram68_right.bind (run row12134Orientation.signs 2 0xb4a943a9)) = box12134_12_gram70_run0 := by decide +kernel

private theorem box12134_12_gram70_run : box12134_12_gram68_right.bind (run row12134Orientation.signs 2 0xb4a943a9) = box12134_12_gram70_run0 :=
  box12134_12_gram70_run0_eq

private def box12134_12_gram70_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_12_gram70_run0 0 0 3 9 (94839057151026) false).map Grid.toRows)
private def box12134_12_gram70_left : Option (Grid 12) := box12134_12_gram70_leftRows.map Grid.ofRows
private theorem box12134_12_gram70_left_eq : splitChild? row12134Orientation.signs box12134_12_gram70_run0 0 0 3 9 (94839057151026) false = box12134_12_gram70_left := by decide +kernel

private def box12134_12_gram70_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_12_gram70_run0 0 0 3 9 (94839057151026) true).map Grid.toRows)
private def box12134_12_gram70_right : Option (Grid 12) := box12134_12_gram70_rightRows.map Grid.ofRows
private theorem box12134_12_gram70_right_eq : splitChild? row12134Orientation.signs box12134_12_gram70_run0 0 0 3 9 (94839057151026) true = box12134_12_gram70_right := by decide +kernel

private def box12134_12_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_12_gram70_left.bind (run row12134Orientation.signs 4 0xb3944310403143a9))).map Grid.toRows)
private def box12134_12_gram71_run0 : Option (Grid 12) := box12134_12_gram71_run0Rows.map Grid.ofRows
private theorem box12134_12_gram71_run0_eq : (box12134_12_gram70_left.bind (run row12134Orientation.signs 4 0xb3944310403143a9)) = box12134_12_gram71_run0 := by decide +kernel

private theorem box12134_12_gram71_run : box12134_12_gram70_left.bind (run row12134Orientation.signs 4 0xb3944310403143a9) = box12134_12_gram71_run0 :=
  box12134_12_gram71_run0_eq

private def box12134_12_gram71_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_12_gram71_run0 0 0 3 10 (-49338460039981) false).map Grid.toRows)
private def box12134_12_gram71_left : Option (Grid 12) := box12134_12_gram71_leftRows.map Grid.ofRows
private theorem box12134_12_gram71_left_eq : splitChild? row12134Orientation.signs box12134_12_gram71_run0 0 0 3 10 (-49338460039981) false = box12134_12_gram71_left := by decide +kernel

private def box12134_12_gram71_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_12_gram71_run0 0 0 3 10 (-49338460039981) true).map Grid.toRows)
private def box12134_12_gram71_right : Option (Grid 12) := box12134_12_gram71_rightRows.map Grid.ofRows
private theorem box12134_12_gram71_right_eq : splitChild? row12134Orientation.signs box12134_12_gram71_run0 0 0 3 10 (-49338460039981) true = box12134_12_gram71_right := by decide +kernel

private def box12134_12_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_12_gram71_left.bind (run row12134Orientation.signs 8 0x304143b9b3a7b794978397ba87a3a893))).map Grid.toRows)
private def box12134_12_gram72_run0 : Option (Grid 12) := box12134_12_gram72_run0Rows.map Grid.ofRows
private theorem box12134_12_gram72_run0_eq : (box12134_12_gram71_left.bind (run row12134Orientation.signs 8 0x304143b9b3a7b794978397ba87a3a893)) = box12134_12_gram72_run0 := by decide +kernel

private theorem box12134_12_gram72_run : box12134_12_gram71_left.bind (run row12134Orientation.signs 8 0x304143b9b3a7b794978397ba87a3a893) = box12134_12_gram72_run0 :=
  box12134_12_gram72_run0_eq

def box12134_12_gram72 : Tree 12 := .close 8 0x304143b9b3a7b794978397ba87a3a893
private theorem box12134_12_gram72_checked : box12134_12_gram72.checkToFrom row12134Orientation.signs (fun _ => false) box12134_12_gram71_left = true :=
  Tree.checkToFrom_close_eq box12134_12_gram72_run (by decide +kernel)

private def box12134_12_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_12_gram71_right.bind (run row12134Orientation.signs 14 0x4031431040314310403143104031431040314310403143bab3a9b3a7))).map Grid.toRows)
private def box12134_12_gram73_run0 : Option (Grid 12) := box12134_12_gram73_run0Rows.map Grid.ofRows
private theorem box12134_12_gram73_run0_eq : (box12134_12_gram71_right.bind (run row12134Orientation.signs 14 0x4031431040314310403143104031431040314310403143bab3a9b3a7)) = box12134_12_gram73_run0 := by decide +kernel

private theorem box12134_12_gram73_run : box12134_12_gram71_right.bind (run row12134Orientation.signs 14 0x4031431040314310403143104031431040314310403143bab3a9b3a7) = box12134_12_gram73_run0 :=
  box12134_12_gram73_run0_eq

private def box12134_12_gram73_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_12_gram73_run0 0 0 9 10 (91915705616702) false).map Grid.toRows)
private def box12134_12_gram73_left : Option (Grid 12) := box12134_12_gram73_leftRows.map Grid.ofRows
private theorem box12134_12_gram73_left_eq : splitChild? row12134Orientation.signs box12134_12_gram73_run0 0 0 9 10 (91915705616702) false = box12134_12_gram73_left := by decide +kernel

private def box12134_12_gram73_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_12_gram73_run0 0 0 9 10 (91915705616702) true).map Grid.toRows)
private def box12134_12_gram73_right : Option (Grid 12) := box12134_12_gram73_rightRows.map Grid.ofRows
private theorem box12134_12_gram73_right_eq : splitChild? row12134Orientation.signs box12134_12_gram73_run0 0 0 9 10 (91915705616702) true = box12134_12_gram73_right := by decide +kernel

private def box12134_12_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_12_gram73_left.bind (run row12134Orientation.signs 8 0x304143bab3a7a394b7a34310403143a9))).map Grid.toRows)
private def box12134_12_gram74_run0 : Option (Grid 12) := box12134_12_gram74_run0Rows.map Grid.ofRows
private theorem box12134_12_gram74_run0_eq : (box12134_12_gram73_left.bind (run row12134Orientation.signs 8 0x304143bab3a7a394b7a34310403143a9)) = box12134_12_gram74_run0 := by decide +kernel

private theorem box12134_12_gram74_run : box12134_12_gram73_left.bind (run row12134Orientation.signs 8 0x304143bab3a7a394b7a34310403143a9) = box12134_12_gram74_run0 :=
  box12134_12_gram74_run0_eq

def box12134_12_gram74 : Tree 12 := .close 8 0x304143bab3a7a394b7a34310403143a9
private theorem box12134_12_gram74_checked : box12134_12_gram74.checkToFrom row12134Orientation.signs (fun _ => false) box12134_12_gram73_left = true :=
  Tree.checkToFrom_close_eq box12134_12_gram74_run (by decide +kernel)

private def box12134_12_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_12_gram73_right.bind (run row12134Orientation.signs 2 0x93a44310))).map Grid.toRows)
private def box12134_12_gram75_run0 : Option (Grid 12) := box12134_12_gram75_run0Rows.map Grid.ofRows
private theorem box12134_12_gram75_run0_eq : (box12134_12_gram73_right.bind (run row12134Orientation.signs 2 0x93a44310)) = box12134_12_gram75_run0 := by decide +kernel

private theorem box12134_12_gram75_run : box12134_12_gram73_right.bind (run row12134Orientation.signs 2 0x93a44310) = box12134_12_gram75_run0 :=
  box12134_12_gram75_run0_eq

def box12134_12_gram75 : Tree 12 := .close 2 0x93a44310
private theorem box12134_12_gram75_checked : box12134_12_gram75.checkToFrom row12134Orientation.signs (fun _ => false) box12134_12_gram73_right = true :=
  Tree.checkToFrom_close_eq box12134_12_gram75_run (by decide +kernel)

def box12134_12_gram73 : Tree 12 := .split 14 0x4031431040314310403143104031431040314310403143bab3a9b3a7 9 10 (91915705616702) box12134_12_gram74 box12134_12_gram75
private theorem box12134_12_gram73_checked : box12134_12_gram73.checkToFrom row12134Orientation.signs (fun _ => false) box12134_12_gram71_right = true :=
  Tree.checkToFrom_split_eq box12134_12_gram73_run box12134_12_gram73_left_eq box12134_12_gram73_right_eq box12134_12_gram74_checked box12134_12_gram75_checked

def box12134_12_gram71 : Tree 12 := .split 4 0xb3944310403143a9 3 10 (-49338460039981) box12134_12_gram72 box12134_12_gram73
private theorem box12134_12_gram71_checked : box12134_12_gram71.checkToFrom row12134Orientation.signs (fun _ => false) box12134_12_gram70_left = true :=
  Tree.checkToFrom_split_eq box12134_12_gram71_run box12134_12_gram71_left_eq box12134_12_gram71_right_eq box12134_12_gram72_checked box12134_12_gram73_checked

private def box12134_12_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_12_gram70_right.bind (run row12134Orientation.signs 13 0x403143104031431040314310b394403143104031431043a94031))).map Grid.toRows)
private def box12134_12_gram76_run0 : Option (Grid 12) := box12134_12_gram76_run0Rows.map Grid.ofRows
private theorem box12134_12_gram76_run0_eq : (box12134_12_gram70_right.bind (run row12134Orientation.signs 13 0x403143104031431040314310b394403143104031431043a94031)) = box12134_12_gram76_run0 := by decide +kernel

private theorem box12134_12_gram76_run : box12134_12_gram70_right.bind (run row12134Orientation.signs 13 0x403143104031431040314310b394403143104031431043a94031) = box12134_12_gram76_run0 :=
  box12134_12_gram76_run0_eq

private def box12134_12_gram76_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_12_gram76_run0 0 0 3 10 (-49338460039981) false).map Grid.toRows)
private def box12134_12_gram76_left : Option (Grid 12) := box12134_12_gram76_leftRows.map Grid.ofRows
private theorem box12134_12_gram76_left_eq : splitChild? row12134Orientation.signs box12134_12_gram76_run0 0 0 3 10 (-49338460039981) false = box12134_12_gram76_left := by decide +kernel

private def box12134_12_gram76_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_12_gram76_run0 0 0 3 10 (-49338460039981) true).map Grid.toRows)
private def box12134_12_gram76_right : Option (Grid 12) := box12134_12_gram76_rightRows.map Grid.ofRows
private theorem box12134_12_gram76_right_eq : splitChild? row12134Orientation.signs box12134_12_gram76_run0 0 0 3 10 (-49338460039981) true = box12134_12_gram76_right := by decide +kernel

private def box12134_12_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_12_gram76_left.bind (run row12134Orientation.signs 22 0xa09490a3a0737043403143104031431043bab3a790a4b7949783a043403197ba43bab3a9b3a787a3a893a073))).map Grid.toRows)
private def box12134_12_gram77_run0 : Option (Grid 12) := box12134_12_gram77_run0Rows.map Grid.ofRows
private theorem box12134_12_gram77_run0_eq : (box12134_12_gram76_left.bind (run row12134Orientation.signs 22 0xa09490a3a0737043403143104031431043bab3a790a4b7949783a043403197ba43bab3a9b3a787a3a893a073)) = box12134_12_gram77_run0 := by decide +kernel

private theorem box12134_12_gram77_run : box12134_12_gram76_left.bind (run row12134Orientation.signs 22 0xa09490a3a0737043403143104031431043bab3a790a4b7949783a043403197ba43bab3a9b3a787a3a893a073) = box12134_12_gram77_run0 :=
  box12134_12_gram77_run0_eq

def box12134_12_gram77 : Tree 12 := .close 22 0xa09490a3a0737043403143104031431043bab3a790a4b7949783a043403197ba43bab3a9b3a787a3a893a073
private theorem box12134_12_gram77_checked : box12134_12_gram77.checkToFrom row12134Orientation.signs (fun _ => false) box12134_12_gram76_left = true :=
  Tree.checkToFrom_close_eq box12134_12_gram77_run (by decide +kernel)

private def box12134_12_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_12_gram76_right.bind (run row12134Orientation.signs 25 0x304143bab3a7b3a4a394b7a3a943431043bab3a7b3a4b394a394b4a340314310b76575a34031431043bab3a9b3a740314310))).map Grid.toRows)
private def box12134_12_gram78_run0 : Option (Grid 12) := box12134_12_gram78_run0Rows.map Grid.ofRows
private theorem box12134_12_gram78_run0_eq : (box12134_12_gram76_right.bind (run row12134Orientation.signs 25 0x304143bab3a7b3a4a394b7a3a943431043bab3a7b3a4b394a394b4a340314310b76575a34031431043bab3a9b3a740314310)) = box12134_12_gram78_run0 := by decide +kernel

private theorem box12134_12_gram78_run : box12134_12_gram76_right.bind (run row12134Orientation.signs 25 0x304143bab3a7b3a4a394b7a3a943431043bab3a7b3a4b394a394b4a340314310b76575a34031431043bab3a9b3a740314310) = box12134_12_gram78_run0 :=
  box12134_12_gram78_run0_eq

def box12134_12_gram78 : Tree 12 := .close 25 0x304143bab3a7b3a4a394b7a3a943431043bab3a7b3a4b394a394b4a340314310b76575a34031431043bab3a9b3a740314310
private theorem box12134_12_gram78_checked : box12134_12_gram78.checkToFrom row12134Orientation.signs (fun _ => false) box12134_12_gram76_right = true :=
  Tree.checkToFrom_close_eq box12134_12_gram78_run (by decide +kernel)

def box12134_12_gram76 : Tree 12 := .split 13 0x403143104031431040314310b394403143104031431043a94031 3 10 (-49338460039981) box12134_12_gram77 box12134_12_gram78
private theorem box12134_12_gram76_checked : box12134_12_gram76.checkToFrom row12134Orientation.signs (fun _ => false) box12134_12_gram70_right = true :=
  Tree.checkToFrom_split_eq box12134_12_gram76_run box12134_12_gram76_left_eq box12134_12_gram76_right_eq box12134_12_gram77_checked box12134_12_gram78_checked

def box12134_12_gram70 : Tree 12 := .split 2 0xb4a943a9 3 9 (94839057151026) box12134_12_gram71 box12134_12_gram76
private theorem box12134_12_gram70_checked : box12134_12_gram70.checkToFrom row12134Orientation.signs (fun _ => false) box12134_12_gram68_right = true :=
  Tree.checkToFrom_split_eq box12134_12_gram70_run box12134_12_gram70_left_eq box12134_12_gram70_right_eq box12134_12_gram71_checked box12134_12_gram76_checked

def box12134_12_gram68 : Tree 12 := .split 0 0x0 9 10 (72088758595503) box12134_12_gram69 box12134_12_gram70
private theorem box12134_12_gram68_checked : box12134_12_gram68.checkToFrom row12134Orientation.signs (fun _ => false) box12134_12_gram52_right = true :=
  Tree.checkToFrom_split_eq box12134_12_gram68_run box12134_12_gram68_left_eq box12134_12_gram68_right_eq box12134_12_gram69_checked box12134_12_gram70_checked

def box12134_12_gram52 : Tree 12 := .split 0 0x0 3 10 (-72088758595504) box12134_12_gram53 box12134_12_gram68
private theorem box12134_12_gram52_checked : box12134_12_gram52.checkToFrom row12134Orientation.signs (fun _ => false) box12134_12_gram34_right = true :=
  Tree.checkToFrom_split_eq box12134_12_gram52_run box12134_12_gram52_left_eq box12134_12_gram52_right_eq box12134_12_gram53_checked box12134_12_gram68_checked

def box12134_12_gram34 : Tree 12 := .split 1 0xb4a9 3 9 (72088758595503) box12134_12_gram35 box12134_12_gram52
theorem box12134_12_gram34_checked : box12134_12_gram34.checkToFrom row12134Orientation.signs (fun _ => false) box12134_12_gram33_left = true :=
  Tree.checkToFrom_split_eq box12134_12_gram34_run box12134_12_gram34_left_eq box12134_12_gram34_right_eq box12134_12_gram35_checked box12134_12_gram52_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
