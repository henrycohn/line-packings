module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part34.Row12898Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part34.Row12898Box11.Bounds

/-! # Gram checks for row 12898 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box12898_11_gram33_run : box12898_11_gram1_right.bind (run row12898Orientation.signs 0 0x0) = box12898_11_gram1_right :=
  run_from_zero row12898Orientation.signs 0 box12898_11_gram1_right

private def box12898_11_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_11_gram1_right 0 0 6 7 (71177256309250) false).map Grid.toRows)
private def box12898_11_gram33_left : Option (Grid 12) := box12898_11_gram33_leftRows.map Grid.ofRows
private theorem box12898_11_gram33_left_eq : splitChild? row12898Orientation.signs box12898_11_gram1_right 0 0 6 7 (71177256309250) false = box12898_11_gram33_left := by decide +kernel

private def box12898_11_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_11_gram1_right 0 0 6 7 (71177256309250) true).map Grid.toRows)
private def box12898_11_gram33_right : Option (Grid 12) := box12898_11_gram33_rightRows.map Grid.ofRows
private theorem box12898_11_gram33_right_eq : splitChild? row12898Orientation.signs box12898_11_gram1_right 0 0 6 7 (71177256309250) true = box12898_11_gram33_right := by decide +kernel

private theorem box12898_11_gram34_run : box12898_11_gram33_left.bind (run row12898Orientation.signs 0 0x0) = box12898_11_gram33_left :=
  run_from_zero row12898Orientation.signs 0 box12898_11_gram33_left

private def box12898_11_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_11_gram33_left 0 0 7 8 (160862829727333) false).map Grid.toRows)
private def box12898_11_gram34_left : Option (Grid 12) := box12898_11_gram34_leftRows.map Grid.ofRows
private theorem box12898_11_gram34_left_eq : splitChild? row12898Orientation.signs box12898_11_gram33_left 0 0 7 8 (160862829727333) false = box12898_11_gram34_left := by decide +kernel

private def box12898_11_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_11_gram33_left 0 0 7 8 (160862829727333) true).map Grid.toRows)
private def box12898_11_gram34_right : Option (Grid 12) := box12898_11_gram34_rightRows.map Grid.ofRows
private theorem box12898_11_gram34_right_eq : splitChild? row12898Orientation.signs box12898_11_gram33_left 0 0 7 8 (160862829727333) true = box12898_11_gram34_right := by decide +kernel

private def box12898_11_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_11_gram34_left.bind (run row12898Orientation.signs 1 0x8173))).map Grid.toRows)
private def box12898_11_gram35_run0 : Option (Grid 12) := box12898_11_gram35_run0Rows.map Grid.ofRows
private theorem box12898_11_gram35_run0_eq : (box12898_11_gram34_left.bind (run row12898Orientation.signs 1 0x8173)) = box12898_11_gram35_run0 := by decide +kernel

private theorem box12898_11_gram35_run : box12898_11_gram34_left.bind (run row12898Orientation.signs 1 0x8173) = box12898_11_gram35_run0 :=
  box12898_11_gram35_run0_eq

private def box12898_11_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_11_gram35_run0 0 0 6 7 (48336613357174) false).map Grid.toRows)
private def box12898_11_gram35_left : Option (Grid 12) := box12898_11_gram35_leftRows.map Grid.ofRows
private theorem box12898_11_gram35_left_eq : splitChild? row12898Orientation.signs box12898_11_gram35_run0 0 0 6 7 (48336613357174) false = box12898_11_gram35_left := by decide +kernel

private def box12898_11_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_11_gram35_run0 0 0 6 7 (48336613357174) true).map Grid.toRows)
private def box12898_11_gram35_right : Option (Grid 12) := box12898_11_gram35_rightRows.map Grid.ofRows
private theorem box12898_11_gram35_right_eq : splitChild? row12898Orientation.signs box12898_11_gram35_run0 0 0 6 7 (48336613357174) true = box12898_11_gram35_right := by decide +kernel

private def box12898_11_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_11_gram35_left.bind (run row12898Orientation.signs 1 0x61a7))).map Grid.toRows)
private def box12898_11_gram36_run0 : Option (Grid 12) := box12898_11_gram36_run0Rows.map Grid.ofRows
private theorem box12898_11_gram36_run0_eq : (box12898_11_gram35_left.bind (run row12898Orientation.signs 1 0x61a7)) = box12898_11_gram36_run0 := by decide +kernel

private theorem box12898_11_gram36_run : box12898_11_gram35_left.bind (run row12898Orientation.signs 1 0x61a7) = box12898_11_gram36_run0 :=
  box12898_11_gram36_run0_eq

private def box12898_11_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_11_gram36_run0 0 0 7 8 (138989706259904) false).map Grid.toRows)
private def box12898_11_gram36_left : Option (Grid 12) := box12898_11_gram36_leftRows.map Grid.ofRows
private theorem box12898_11_gram36_left_eq : splitChild? row12898Orientation.signs box12898_11_gram36_run0 0 0 7 8 (138989706259904) false = box12898_11_gram36_left := by decide +kernel

private def box12898_11_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_11_gram36_run0 0 0 7 8 (138989706259904) true).map Grid.toRows)
private def box12898_11_gram36_right : Option (Grid 12) := box12898_11_gram36_rightRows.map Grid.ofRows
private theorem box12898_11_gram36_right_eq : splitChild? row12898Orientation.signs box12898_11_gram36_run0 0 0 7 8 (138989706259904) true = box12898_11_gram36_right := by decide +kernel

private def box12898_11_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_11_gram36_left.bind (run row12898Orientation.signs 3 0x978393b8b387))).map Grid.toRows)
private def box12898_11_gram37_run0 : Option (Grid 12) := box12898_11_gram37_run0Rows.map Grid.ofRows
private theorem box12898_11_gram37_run0_eq : (box12898_11_gram36_left.bind (run row12898Orientation.signs 3 0x978393b8b387)) = box12898_11_gram37_run0 := by decide +kernel

private theorem box12898_11_gram37_run : box12898_11_gram36_left.bind (run row12898Orientation.signs 3 0x978393b8b387) = box12898_11_gram37_run0 :=
  box12898_11_gram37_run0_eq

private def box12898_11_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_11_gram37_run0 0 0 6 7 (36916291881136) false).map Grid.toRows)
private def box12898_11_gram37_left : Option (Grid 12) := box12898_11_gram37_leftRows.map Grid.ofRows
private theorem box12898_11_gram37_left_eq : splitChild? row12898Orientation.signs box12898_11_gram37_run0 0 0 6 7 (36916291881136) false = box12898_11_gram37_left := by decide +kernel

private def box12898_11_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_11_gram37_run0 0 0 6 7 (36916291881136) true).map Grid.toRows)
private def box12898_11_gram37_right : Option (Grid 12) := box12898_11_gram37_rightRows.map Grid.ofRows
private theorem box12898_11_gram37_right_eq : splitChild? row12898Orientation.signs box12898_11_gram37_run0 0 0 6 7 (36916291881136) true = box12898_11_gram37_right := by decide +kernel

private def box12898_11_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_11_gram37_left.bind (run row12898Orientation.signs 32 0xb9329321213032109276917621767263716361722130321061972176726371633260609861979076619490316498849693769176619464a3a3769176619464a37063917272b963b861a7b68772a69786a376b673))).map Grid.toRows)
private def box12898_11_gram38_run0 : Option (Grid 12) := box12898_11_gram38_run0Rows.map Grid.ofRows
private theorem box12898_11_gram38_run0_eq : (box12898_11_gram37_left.bind (run row12898Orientation.signs 32 0xb9329321213032109276917621767263716361722130321061972176726371633260609861979076619490316498849693769176619464a3a3769176619464a37063917272b963b861a7b68772a69786a376b673)) = box12898_11_gram38_run0 := by decide +kernel

private def box12898_11_gram38_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_11_gram38_run0.bind (run row12898Orientation.signs 10 0xb932932121303210927691762176726371636172))).map Grid.toRows)
private def box12898_11_gram38_run32 : Option (Grid 12) := box12898_11_gram38_run32Rows.map Grid.ofRows
private theorem box12898_11_gram38_run32_eq : (box12898_11_gram38_run0.bind (run row12898Orientation.signs 10 0xb932932121303210927691762176726371636172)) = box12898_11_gram38_run32 := by decide +kernel

private theorem box12898_11_gram38_run : box12898_11_gram37_left.bind (run row12898Orientation.signs 42 0xb9329321213032109276917621767263716361722130321061972176726371633260609861979076619490316498849693769176619464a3a3769176619464a37063917272b963b861a7b68772a69786a376b673) = box12898_11_gram38_run32 :=
  run_from_eq row12898Orientation.signs 32 10 0xb9329321213032109276917621767263716361722130321061972176726371633260609861979076619490316498849693769176619464a3a3769176619464a37063917272b963b861a7b68772a69786a376b673 box12898_11_gram38_run0_eq (box12898_11_gram38_run32_eq)

def box12898_11_gram38 : Tree 12 := .close 42 0xb9329321213032109276917621767263716361722130321061972176726371633260609861979076619490316498849693769176619464a3a3769176619464a37063917272b963b861a7b68772a69786a376b673
private theorem box12898_11_gram38_checked : box12898_11_gram38.checkToFrom row12898Orientation.signs (fun _ => false) box12898_11_gram37_left = true :=
  Tree.checkToFrom_close_eq box12898_11_gram38_run (by decide +kernel)

private def box12898_11_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_11_gram37_right.bind (run row12898Orientation.signs 1 0xb673))).map Grid.toRows)
private def box12898_11_gram39_run0 : Option (Grid 12) := box12898_11_gram39_run0Rows.map Grid.ofRows
private theorem box12898_11_gram39_run0_eq : (box12898_11_gram37_right.bind (run row12898Orientation.signs 1 0xb673)) = box12898_11_gram39_run0 := by decide +kernel

private theorem box12898_11_gram39_run : box12898_11_gram37_right.bind (run row12898Orientation.signs 1 0xb673) = box12898_11_gram39_run0 :=
  box12898_11_gram39_run0_eq

private def box12898_11_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_11_gram39_run0 0 0 7 8 (128053144526190) false).map Grid.toRows)
private def box12898_11_gram39_left : Option (Grid 12) := box12898_11_gram39_leftRows.map Grid.ofRows
private theorem box12898_11_gram39_left_eq : splitChild? row12898Orientation.signs box12898_11_gram39_run0 0 0 7 8 (128053144526190) false = box12898_11_gram39_left := by decide +kernel

private def box12898_11_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_11_gram39_run0 0 0 7 8 (128053144526190) true).map Grid.toRows)
private def box12898_11_gram39_right : Option (Grid 12) := box12898_11_gram39_rightRows.map Grid.ofRows
private theorem box12898_11_gram39_right_eq : splitChild? row12898Orientation.signs box12898_11_gram39_run0 0 0 7 8 (128053144526190) true = box12898_11_gram39_right := by decide +kernel

private def box12898_11_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_11_gram39_left.bind (run row12898Orientation.signs 27 0x9752729121307210321075b9219797a6b986a976927632769176729571836183b673726381637063613075b963b8b687b38797867083))).map Grid.toRows)
private def box12898_11_gram40_run0 : Option (Grid 12) := box12898_11_gram40_run0Rows.map Grid.ofRows
private theorem box12898_11_gram40_run0_eq : (box12898_11_gram39_left.bind (run row12898Orientation.signs 27 0x9752729121307210321075b9219797a6b986a976927632769176729571836183b673726381637063613075b963b8b687b38797867083)) = box12898_11_gram40_run0 := by decide +kernel

private theorem box12898_11_gram40_run : box12898_11_gram39_left.bind (run row12898Orientation.signs 27 0x9752729121307210321075b9219797a6b986a976927632769176729571836183b673726381637063613075b963b8b687b38797867083) = box12898_11_gram40_run0 :=
  box12898_11_gram40_run0_eq

def box12898_11_gram40 : Tree 12 := .close 27 0x9752729121307210321075b9219797a6b986a976927632769176729571836183b673726381637063613075b963b8b687b38797867083
private theorem box12898_11_gram40_checked : box12898_11_gram40.checkToFrom row12898Orientation.signs (fun _ => false) box12898_11_gram39_left = true :=
  Tree.checkToFrom_close_eq box12898_11_gram40_run (by decide +kernel)

private def box12898_11_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_11_gram39_right.bind (run row12898Orientation.signs 26 0xb263b2535362321053b953b765972197937692767263321075b972b963b82197b68797869783b673726372b993b8b38763879786))).map Grid.toRows)
private def box12898_11_gram41_run0 : Option (Grid 12) := box12898_11_gram41_run0Rows.map Grid.ofRows
private theorem box12898_11_gram41_run0_eq : (box12898_11_gram39_right.bind (run row12898Orientation.signs 26 0xb263b2535362321053b953b765972197937692767263321075b972b963b82197b68797869783b673726372b993b8b38763879786)) = box12898_11_gram41_run0 := by decide +kernel

private theorem box12898_11_gram41_run : box12898_11_gram39_right.bind (run row12898Orientation.signs 26 0xb263b2535362321053b953b765972197937692767263321075b972b963b82197b68797869783b673726372b993b8b38763879786) = box12898_11_gram41_run0 :=
  box12898_11_gram41_run0_eq

def box12898_11_gram41 : Tree 12 := .close 26 0xb263b2535362321053b953b765972197937692767263321075b972b963b82197b68797869783b673726372b993b8b38763879786
private theorem box12898_11_gram41_checked : box12898_11_gram41.checkToFrom row12898Orientation.signs (fun _ => false) box12898_11_gram39_right = true :=
  Tree.checkToFrom_close_eq box12898_11_gram41_run (by decide +kernel)

def box12898_11_gram39 : Tree 12 := .split 1 0xb673 7 8 (128053144526190) box12898_11_gram40 box12898_11_gram41
private theorem box12898_11_gram39_checked : box12898_11_gram39.checkToFrom row12898Orientation.signs (fun _ => false) box12898_11_gram37_right = true :=
  Tree.checkToFrom_split_eq box12898_11_gram39_run box12898_11_gram39_left_eq box12898_11_gram39_right_eq box12898_11_gram40_checked box12898_11_gram41_checked

def box12898_11_gram37 : Tree 12 := .split 3 0x978393b8b387 6 7 (36916291881136) box12898_11_gram38 box12898_11_gram39
private theorem box12898_11_gram37_checked : box12898_11_gram37.checkToFrom row12898Orientation.signs (fun _ => false) box12898_11_gram36_left = true :=
  Tree.checkToFrom_split_eq box12898_11_gram37_run box12898_11_gram37_left_eq box12898_11_gram37_right_eq box12898_11_gram38_checked box12898_11_gram39_checked

private def box12898_11_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_11_gram36_right.bind (run row12898Orientation.signs 2 0x93b8b387))).map Grid.toRows)
private def box12898_11_gram42_run0 : Option (Grid 12) := box12898_11_gram42_run0Rows.map Grid.ofRows
private theorem box12898_11_gram42_run0_eq : (box12898_11_gram36_right.bind (run row12898Orientation.signs 2 0x93b8b387)) = box12898_11_gram42_run0 := by decide +kernel

private theorem box12898_11_gram42_run : box12898_11_gram36_right.bind (run row12898Orientation.signs 2 0x93b8b387) = box12898_11_gram42_run0 :=
  box12898_11_gram42_run0_eq

private def box12898_11_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_11_gram42_run0 0 0 6 7 (36916291881136) false).map Grid.toRows)
private def box12898_11_gram42_left : Option (Grid 12) := box12898_11_gram42_leftRows.map Grid.ofRows
private theorem box12898_11_gram42_left_eq : splitChild? row12898Orientation.signs box12898_11_gram42_run0 0 0 6 7 (36916291881136) false = box12898_11_gram42_left := by decide +kernel

private def box12898_11_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_11_gram42_run0 0 0 6 7 (36916291881136) true).map Grid.toRows)
private def box12898_11_gram42_right : Option (Grid 12) := box12898_11_gram42_rightRows.map Grid.ofRows
private theorem box12898_11_gram42_right_eq : splitChild? row12898Orientation.signs box12898_11_gram42_run0 0 0 6 7 (36916291881136) true = box12898_11_gram42_right := by decide +kernel

private def box12898_11_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_11_gram42_left.bind (run row12898Orientation.signs 21 0x91766194649884969376917661949783649884969376917272b96498849664a3978361a772a69786a376))).map Grid.toRows)
private def box12898_11_gram43_run0 : Option (Grid 12) := box12898_11_gram43_run0Rows.map Grid.ofRows
private theorem box12898_11_gram43_run0_eq : (box12898_11_gram42_left.bind (run row12898Orientation.signs 21 0x91766194649884969376917661949783649884969376917272b96498849664a3978361a772a69786a376)) = box12898_11_gram43_run0 := by decide +kernel

private theorem box12898_11_gram43_run : box12898_11_gram42_left.bind (run row12898Orientation.signs 21 0x91766194649884969376917661949783649884969376917272b96498849664a3978361a772a69786a376) = box12898_11_gram43_run0 :=
  box12898_11_gram43_run0_eq

private def box12898_11_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_11_gram43_run0 0 0 7 8 (149926267993618) false).map Grid.toRows)
private def box12898_11_gram43_left : Option (Grid 12) := box12898_11_gram43_leftRows.map Grid.ofRows
private theorem box12898_11_gram43_left_eq : splitChild? row12898Orientation.signs box12898_11_gram43_run0 0 0 7 8 (149926267993618) false = box12898_11_gram43_left := by decide +kernel

private def box12898_11_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_11_gram43_run0 0 0 7 8 (149926267993618) true).map Grid.toRows)
private def box12898_11_gram43_right : Option (Grid 12) := box12898_11_gram43_rightRows.map Grid.ofRows
private theorem box12898_11_gram43_right_eq : splitChild? row12898Orientation.signs box12898_11_gram43_run0 0 0 7 8 (149926267993618) true = box12898_11_gram43_right := by decide +kernel

private def box12898_11_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_11_gram43_left.bind (run row12898Orientation.signs 11 0x32103276217672632130321072b96197219763879786))).map Grid.toRows)
private def box12898_11_gram44_run0 : Option (Grid 12) := box12898_11_gram44_run0Rows.map Grid.ofRows
private theorem box12898_11_gram44_run0_eq : (box12898_11_gram43_left.bind (run row12898Orientation.signs 11 0x32103276217672632130321072b96197219763879786)) = box12898_11_gram44_run0 := by decide +kernel

private theorem box12898_11_gram44_run : box12898_11_gram43_left.bind (run row12898Orientation.signs 11 0x32103276217672632130321072b96197219763879786) = box12898_11_gram44_run0 :=
  box12898_11_gram44_run0_eq

def box12898_11_gram44 : Tree 12 := .close 11 0x32103276217672632130321072b96197219763879786
private theorem box12898_11_gram44_checked : box12898_11_gram44.checkToFrom row12898Orientation.signs (fun _ => false) box12898_11_gram43_left = true :=
  Tree.checkToFrom_close_eq box12898_11_gram44_run (by decide +kernel)

private def box12898_11_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_11_gram43_right.bind (run row12898Orientation.signs 12 0x312021767263321021a6a27672b961979786917661949783))).map Grid.toRows)
private def box12898_11_gram45_run0 : Option (Grid 12) := box12898_11_gram45_run0Rows.map Grid.ofRows
private theorem box12898_11_gram45_run0_eq : (box12898_11_gram43_right.bind (run row12898Orientation.signs 12 0x312021767263321021a6a27672b961979786917661949783)) = box12898_11_gram45_run0 := by decide +kernel

private theorem box12898_11_gram45_run : box12898_11_gram43_right.bind (run row12898Orientation.signs 12 0x312021767263321021a6a27672b961979786917661949783) = box12898_11_gram45_run0 :=
  box12898_11_gram45_run0_eq

def box12898_11_gram45 : Tree 12 := .close 12 0x312021767263321021a6a27672b961979786917661949783
private theorem box12898_11_gram45_checked : box12898_11_gram45.checkToFrom row12898Orientation.signs (fun _ => false) box12898_11_gram43_right = true :=
  Tree.checkToFrom_close_eq box12898_11_gram45_run (by decide +kernel)

def box12898_11_gram43 : Tree 12 := .split 21 0x91766194649884969376917661949783649884969376917272b96498849664a3978361a772a69786a376 7 8 (149926267993618) box12898_11_gram44 box12898_11_gram45
private theorem box12898_11_gram43_checked : box12898_11_gram43.checkToFrom row12898Orientation.signs (fun _ => false) box12898_11_gram42_left = true :=
  Tree.checkToFrom_split_eq box12898_11_gram43_run box12898_11_gram43_left_eq box12898_11_gram43_right_eq box12898_11_gram44_checked box12898_11_gram45_checked

private def box12898_11_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_11_gram42_right.bind (run row12898Orientation.signs 1 0x9786))).map Grid.toRows)
private def box12898_11_gram46_run0 : Option (Grid 12) := box12898_11_gram46_run0Rows.map Grid.ofRows
private theorem box12898_11_gram46_run0_eq : (box12898_11_gram42_right.bind (run row12898Orientation.signs 1 0x9786)) = box12898_11_gram46_run0 := by decide +kernel

private theorem box12898_11_gram46_run : box12898_11_gram42_right.bind (run row12898Orientation.signs 1 0x9786) = box12898_11_gram46_run0 :=
  box12898_11_gram46_run0_eq

private def box12898_11_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_11_gram46_run0 0 0 7 8 (149926267993618) false).map Grid.toRows)
private def box12898_11_gram46_left : Option (Grid 12) := box12898_11_gram46_leftRows.map Grid.ofRows
private theorem box12898_11_gram46_left_eq : splitChild? row12898Orientation.signs box12898_11_gram46_run0 0 0 7 8 (149926267993618) false = box12898_11_gram46_left := by decide +kernel

private def box12898_11_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_11_gram46_run0 0 0 7 8 (149926267993618) true).map Grid.toRows)
private def box12898_11_gram46_right : Option (Grid 12) := box12898_11_gram46_rightRows.map Grid.ofRows
private theorem box12898_11_gram46_right_eq : splitChild? row12898Orientation.signs box12898_11_gram46_run0 0 0 7 8 (149926267993618) true = box12898_11_gram46_right := by decide +kernel

private def box12898_11_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_11_gram46_left.bind (run row12898Orientation.signs 7 0x75b972b997869783b38793769783))).map Grid.toRows)
private def box12898_11_gram47_run0 : Option (Grid 12) := box12898_11_gram47_run0Rows.map Grid.ofRows
private theorem box12898_11_gram47_run0_eq : (box12898_11_gram46_left.bind (run row12898Orientation.signs 7 0x75b972b997869783b38793769783)) = box12898_11_gram47_run0 := by decide +kernel

private theorem box12898_11_gram47_run : box12898_11_gram46_left.bind (run row12898Orientation.signs 7 0x75b972b997869783b38793769783) = box12898_11_gram47_run0 :=
  box12898_11_gram47_run0_eq

private def box12898_11_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_11_gram47_run0 0 0 6 7 (42626452619155) false).map Grid.toRows)
private def box12898_11_gram47_left : Option (Grid 12) := box12898_11_gram47_leftRows.map Grid.ofRows
private theorem box12898_11_gram47_left_eq : splitChild? row12898Orientation.signs box12898_11_gram47_run0 0 0 6 7 (42626452619155) false = box12898_11_gram47_left := by decide +kernel

private def box12898_11_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_11_gram47_run0 0 0 6 7 (42626452619155) true).map Grid.toRows)
private def box12898_11_gram47_right : Option (Grid 12) := box12898_11_gram47_rightRows.map Grid.ofRows
private theorem box12898_11_gram47_right_eq : splitChild? row12898Orientation.signs box12898_11_gram47_run0 0 0 6 7 (42626452619155) true = box12898_11_gram47_right := by decide +kernel

private def box12898_11_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_11_gram47_left.bind (run row12898Orientation.signs 12 0x321021979276327672957263213032102197638772a69786))).map Grid.toRows)
private def box12898_11_gram48_run0 : Option (Grid 12) := box12898_11_gram48_run0Rows.map Grid.ofRows
private theorem box12898_11_gram48_run0_eq : (box12898_11_gram47_left.bind (run row12898Orientation.signs 12 0x321021979276327672957263213032102197638772a69786)) = box12898_11_gram48_run0 := by decide +kernel

private theorem box12898_11_gram48_run : box12898_11_gram47_left.bind (run row12898Orientation.signs 12 0x321021979276327672957263213032102197638772a69786) = box12898_11_gram48_run0 :=
  box12898_11_gram48_run0_eq

def box12898_11_gram48 : Tree 12 := .close 12 0x321021979276327672957263213032102197638772a69786
private theorem box12898_11_gram48_checked : box12898_11_gram48.checkToFrom row12898Orientation.signs (fun _ => false) box12898_11_gram47_left = true :=
  Tree.checkToFrom_close_eq box12898_11_gram48_run (by decide +kernel)

private def box12898_11_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_11_gram47_right.bind (run row12898Orientation.signs 26 0xb263b653b253536265325320321053ba53b76597b2972197ba76a576a376927672632130321075b972b9b6976597219772a69786))).map Grid.toRows)
private def box12898_11_gram49_run0 : Option (Grid 12) := box12898_11_gram49_run0Rows.map Grid.ofRows
private theorem box12898_11_gram49_run0_eq : (box12898_11_gram47_right.bind (run row12898Orientation.signs 26 0xb263b653b253536265325320321053ba53b76597b2972197ba76a576a376927672632130321075b972b9b6976597219772a69786)) = box12898_11_gram49_run0 := by decide +kernel

private theorem box12898_11_gram49_run : box12898_11_gram47_right.bind (run row12898Orientation.signs 26 0xb263b653b253536265325320321053ba53b76597b2972197ba76a576a376927672632130321075b972b9b6976597219772a69786) = box12898_11_gram49_run0 :=
  box12898_11_gram49_run0_eq

def box12898_11_gram49 : Tree 12 := .close 26 0xb263b653b253536265325320321053ba53b76597b2972197ba76a576a376927672632130321075b972b9b6976597219772a69786
private theorem box12898_11_gram49_checked : box12898_11_gram49.checkToFrom row12898Orientation.signs (fun _ => false) box12898_11_gram47_right = true :=
  Tree.checkToFrom_close_eq box12898_11_gram49_run (by decide +kernel)

def box12898_11_gram47 : Tree 12 := .split 7 0x75b972b997869783b38793769783 6 7 (42626452619155) box12898_11_gram48 box12898_11_gram49
private theorem box12898_11_gram47_checked : box12898_11_gram47.checkToFrom row12898Orientation.signs (fun _ => false) box12898_11_gram46_left = true :=
  Tree.checkToFrom_split_eq box12898_11_gram47_run box12898_11_gram47_left_eq box12898_11_gram47_right_eq box12898_11_gram48_checked box12898_11_gram49_checked

private def box12898_11_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_11_gram46_right.bind (run row12898Orientation.signs 32 0x632121303210619721979276917661947263917261722130321072b964a8649821978496726332102197978372b964a893767295978363b893b7b687b3879786a876))).map Grid.toRows)
private def box12898_11_gram50_run0 : Option (Grid 12) := box12898_11_gram50_run0Rows.map Grid.ofRows
private theorem box12898_11_gram50_run0_eq : (box12898_11_gram46_right.bind (run row12898Orientation.signs 32 0x632121303210619721979276917661947263917261722130321072b964a8649821978496726332102197978372b964a893767295978363b893b7b687b3879786a876)) = box12898_11_gram50_run0 := by decide +kernel

private def box12898_11_gram50_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_11_gram50_run0.bind (run row12898Orientation.signs 1 0x6321))).map Grid.toRows)
private def box12898_11_gram50_run32 : Option (Grid 12) := box12898_11_gram50_run32Rows.map Grid.ofRows
private theorem box12898_11_gram50_run32_eq : (box12898_11_gram50_run0.bind (run row12898Orientation.signs 1 0x6321)) = box12898_11_gram50_run32 := by decide +kernel

private theorem box12898_11_gram50_run : box12898_11_gram46_right.bind (run row12898Orientation.signs 33 0x632121303210619721979276917661947263917261722130321072b964a8649821978496726332102197978372b964a893767295978363b893b7b687b3879786a876) = box12898_11_gram50_run32 :=
  run_from_eq row12898Orientation.signs 32 1 0x632121303210619721979276917661947263917261722130321072b964a8649821978496726332102197978372b964a893767295978363b893b7b687b3879786a876 box12898_11_gram50_run0_eq (box12898_11_gram50_run32_eq)

def box12898_11_gram50 : Tree 12 := .close 33 0x632121303210619721979276917661947263917261722130321072b964a8649821978496726332102197978372b964a893767295978363b893b7b687b3879786a876
private theorem box12898_11_gram50_checked : box12898_11_gram50.checkToFrom row12898Orientation.signs (fun _ => false) box12898_11_gram46_right = true :=
  Tree.checkToFrom_close_eq box12898_11_gram50_run (by decide +kernel)

def box12898_11_gram46 : Tree 12 := .split 1 0x9786 7 8 (149926267993618) box12898_11_gram47 box12898_11_gram50
private theorem box12898_11_gram46_checked : box12898_11_gram46.checkToFrom row12898Orientation.signs (fun _ => false) box12898_11_gram42_right = true :=
  Tree.checkToFrom_split_eq box12898_11_gram46_run box12898_11_gram46_left_eq box12898_11_gram46_right_eq box12898_11_gram47_checked box12898_11_gram50_checked

def box12898_11_gram42 : Tree 12 := .split 2 0x93b8b387 6 7 (36916291881136) box12898_11_gram43 box12898_11_gram46
private theorem box12898_11_gram42_checked : box12898_11_gram42.checkToFrom row12898Orientation.signs (fun _ => false) box12898_11_gram36_right = true :=
  Tree.checkToFrom_split_eq box12898_11_gram42_run box12898_11_gram42_left_eq box12898_11_gram42_right_eq box12898_11_gram43_checked box12898_11_gram46_checked

def box12898_11_gram36 : Tree 12 := .split 1 0x61a7 7 8 (138989706259904) box12898_11_gram37 box12898_11_gram42
private theorem box12898_11_gram36_checked : box12898_11_gram36.checkToFrom row12898Orientation.signs (fun _ => false) box12898_11_gram35_left = true :=
  Tree.checkToFrom_split_eq box12898_11_gram36_run box12898_11_gram36_left_eq box12898_11_gram36_right_eq box12898_11_gram37_checked box12898_11_gram42_checked

private theorem box12898_11_gram51_run : box12898_11_gram35_right.bind (run row12898Orientation.signs 0 0x0) = box12898_11_gram35_right :=
  run_from_zero row12898Orientation.signs 0 box12898_11_gram35_right

private def box12898_11_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_11_gram35_right 0 0 7 8 (138989706259904) false).map Grid.toRows)
private def box12898_11_gram51_left : Option (Grid 12) := box12898_11_gram51_leftRows.map Grid.ofRows
private theorem box12898_11_gram51_left_eq : splitChild? row12898Orientation.signs box12898_11_gram35_right 0 0 7 8 (138989706259904) false = box12898_11_gram51_left := by decide +kernel

private def box12898_11_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_11_gram35_right 0 0 7 8 (138989706259904) true).map Grid.toRows)
private def box12898_11_gram51_right : Option (Grid 12) := box12898_11_gram51_rightRows.map Grid.ofRows
private theorem box12898_11_gram51_right_eq : splitChild? row12898Orientation.signs box12898_11_gram35_right 0 0 7 8 (138989706259904) true = box12898_11_gram51_right := by decide +kernel

private def box12898_11_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_11_gram51_left.bind (run row12898Orientation.signs 3 0xb183b3878173))).map Grid.toRows)
private def box12898_11_gram52_run0 : Option (Grid 12) := box12898_11_gram52_run0Rows.map Grid.ofRows
private theorem box12898_11_gram52_run0_eq : (box12898_11_gram51_left.bind (run row12898Orientation.signs 3 0xb183b3878173)) = box12898_11_gram52_run0 := by decide +kernel

private theorem box12898_11_gram52_run : box12898_11_gram51_left.bind (run row12898Orientation.signs 3 0xb183b3878173) = box12898_11_gram52_run0 :=
  box12898_11_gram52_run0_eq

private def box12898_11_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_11_gram52_run0 0 0 6 7 (59756934833212) false).map Grid.toRows)
private def box12898_11_gram52_left : Option (Grid 12) := box12898_11_gram52_leftRows.map Grid.ofRows
private theorem box12898_11_gram52_left_eq : splitChild? row12898Orientation.signs box12898_11_gram52_run0 0 0 6 7 (59756934833212) false = box12898_11_gram52_left := by decide +kernel

private def box12898_11_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_11_gram52_run0 0 0 6 7 (59756934833212) true).map Grid.toRows)
private def box12898_11_gram52_right : Option (Grid 12) := box12898_11_gram52_rightRows.map Grid.ofRows
private theorem box12898_11_gram52_right_eq : splitChild? row12898Orientation.signs box12898_11_gram52_run0 0 0 6 7 (59756934833212) true = box12898_11_gram52_right := by decide +kernel

private theorem box12898_11_gram53_run : box12898_11_gram52_left.bind (run row12898Orientation.signs 0 0x0) = box12898_11_gram52_left :=
  run_from_zero row12898Orientation.signs 0 box12898_11_gram52_left

private def box12898_11_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_11_gram52_left 0 0 7 8 (128053144526190) false).map Grid.toRows)
private def box12898_11_gram53_left : Option (Grid 12) := box12898_11_gram53_leftRows.map Grid.ofRows
private theorem box12898_11_gram53_left_eq : splitChild? row12898Orientation.signs box12898_11_gram52_left 0 0 7 8 (128053144526190) false = box12898_11_gram53_left := by decide +kernel

private def box12898_11_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_11_gram52_left 0 0 7 8 (128053144526190) true).map Grid.toRows)
private def box12898_11_gram53_right : Option (Grid 12) := box12898_11_gram53_rightRows.map Grid.ofRows
private theorem box12898_11_gram53_right_eq : splitChild? row12898Orientation.signs box12898_11_gram52_left 0 0 7 8 (128053144526190) true = box12898_11_gram53_right := by decide +kernel

private def box12898_11_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_11_gram53_left.bind (run row12898Orientation.signs 23 0x3210219792763276729572632130321075b9219797a6b986a97672b963b8b68797869783b673726393b8b3876387))).map Grid.toRows)
private def box12898_11_gram54_run0 : Option (Grid 12) := box12898_11_gram54_run0Rows.map Grid.ofRows
private theorem box12898_11_gram54_run0_eq : (box12898_11_gram53_left.bind (run row12898Orientation.signs 23 0x3210219792763276729572632130321075b9219797a6b986a97672b963b8b68797869783b673726393b8b3876387)) = box12898_11_gram54_run0 := by decide +kernel

private theorem box12898_11_gram54_run : box12898_11_gram53_left.bind (run row12898Orientation.signs 23 0x3210219792763276729572632130321075b9219797a6b986a97672b963b8b68797869783b673726393b8b3876387) = box12898_11_gram54_run0 :=
  box12898_11_gram54_run0_eq

def box12898_11_gram54 : Tree 12 := .close 23 0x3210219792763276729572632130321075b9219797a6b986a97672b963b8b68797869783b673726393b8b3876387
private theorem box12898_11_gram54_checked : box12898_11_gram54.checkToFrom row12898Orientation.signs (fun _ => false) box12898_11_gram53_left = true :=
  Tree.checkToFrom_close_eq box12898_11_gram54_run (by decide +kernel)

private def box12898_11_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_11_gram53_right.bind (run row12898Orientation.signs 7 0x72b9978697839376978393b79786))).map Grid.toRows)
private def box12898_11_gram55_run0 : Option (Grid 12) := box12898_11_gram55_run0Rows.map Grid.ofRows
private theorem box12898_11_gram55_run0_eq : (box12898_11_gram53_right.bind (run row12898Orientation.signs 7 0x72b9978697839376978393b79786)) = box12898_11_gram55_run0 := by decide +kernel

private theorem box12898_11_gram55_run : box12898_11_gram53_right.bind (run row12898Orientation.signs 7 0x72b9978697839376978393b79786) = box12898_11_gram55_run0 :=
  box12898_11_gram55_run0_eq

private def box12898_11_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_11_gram55_run0 0 0 6 7 (54046774095193) false).map Grid.toRows)
private def box12898_11_gram55_left : Option (Grid 12) := box12898_11_gram55_leftRows.map Grid.ofRows
private theorem box12898_11_gram55_left_eq : splitChild? row12898Orientation.signs box12898_11_gram55_run0 0 0 6 7 (54046774095193) false = box12898_11_gram55_left := by decide +kernel

private def box12898_11_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_11_gram55_run0 0 0 6 7 (54046774095193) true).map Grid.toRows)
private def box12898_11_gram55_right : Option (Grid 12) := box12898_11_gram55_rightRows.map Grid.ofRows
private theorem box12898_11_gram55_right_eq : splitChild? row12898Orientation.signs box12898_11_gram55_run0 0 0 6 7 (54046774095193) true = box12898_11_gram55_right := by decide +kernel

private def box12898_11_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_11_gram55_left.bind (run row12898Orientation.signs 15 0x97212130321072b921979276729572632130321075b92197638772a69786))).map Grid.toRows)
private def box12898_11_gram56_run0 : Option (Grid 12) := box12898_11_gram56_run0Rows.map Grid.ofRows
private theorem box12898_11_gram56_run0_eq : (box12898_11_gram55_left.bind (run row12898Orientation.signs 15 0x97212130321072b921979276729572632130321075b92197638772a69786)) = box12898_11_gram56_run0 := by decide +kernel

private theorem box12898_11_gram56_run : box12898_11_gram55_left.bind (run row12898Orientation.signs 15 0x97212130321072b921979276729572632130321075b92197638772a69786) = box12898_11_gram56_run0 :=
  box12898_11_gram56_run0_eq

def box12898_11_gram56 : Tree 12 := .close 15 0x97212130321072b921979276729572632130321075b92197638772a69786
private theorem box12898_11_gram56_checked : box12898_11_gram56.checkToFrom row12898Orientation.signs (fun _ => false) box12898_11_gram55_left = true :=
  Tree.checkToFrom_close_eq box12898_11_gram56_run (by decide +kernel)

private def box12898_11_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_11_gram55_right.bind (run row12898Orientation.signs 15 0x3120219792767263321072b921977263213032102197729575b963879786))).map Grid.toRows)
private def box12898_11_gram57_run0 : Option (Grid 12) := box12898_11_gram57_run0Rows.map Grid.ofRows
private theorem box12898_11_gram57_run0_eq : (box12898_11_gram55_right.bind (run row12898Orientation.signs 15 0x3120219792767263321072b921977263213032102197729575b963879786)) = box12898_11_gram57_run0 := by decide +kernel

private theorem box12898_11_gram57_run : box12898_11_gram55_right.bind (run row12898Orientation.signs 15 0x3120219792767263321072b921977263213032102197729575b963879786) = box12898_11_gram57_run0 :=
  box12898_11_gram57_run0_eq

def box12898_11_gram57 : Tree 12 := .close 15 0x3120219792767263321072b921977263213032102197729575b963879786
private theorem box12898_11_gram57_checked : box12898_11_gram57.checkToFrom row12898Orientation.signs (fun _ => false) box12898_11_gram55_right = true :=
  Tree.checkToFrom_close_eq box12898_11_gram57_run (by decide +kernel)

def box12898_11_gram55 : Tree 12 := .split 7 0x72b9978697839376978393b79786 6 7 (54046774095193) box12898_11_gram56 box12898_11_gram57
private theorem box12898_11_gram55_checked : box12898_11_gram55.checkToFrom row12898Orientation.signs (fun _ => false) box12898_11_gram53_right = true :=
  Tree.checkToFrom_split_eq box12898_11_gram55_run box12898_11_gram55_left_eq box12898_11_gram55_right_eq box12898_11_gram56_checked box12898_11_gram57_checked

def box12898_11_gram53 : Tree 12 := .split 0 0x0 7 8 (128053144526190) box12898_11_gram54 box12898_11_gram55
private theorem box12898_11_gram53_checked : box12898_11_gram53.checkToFrom row12898Orientation.signs (fun _ => false) box12898_11_gram52_left = true :=
  Tree.checkToFrom_split_eq box12898_11_gram53_run box12898_11_gram53_left_eq box12898_11_gram53_right_eq box12898_11_gram54_checked box12898_11_gram55_checked

private def box12898_11_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_11_gram52_right.bind (run row12898Orientation.signs 3 0x81a39786a376))).map Grid.toRows)
private def box12898_11_gram58_run0 : Option (Grid 12) := box12898_11_gram58_run0Rows.map Grid.ofRows
private theorem box12898_11_gram58_run0_eq : (box12898_11_gram52_right.bind (run row12898Orientation.signs 3 0x81a39786a376)) = box12898_11_gram58_run0 := by decide +kernel

private theorem box12898_11_gram58_run : box12898_11_gram52_right.bind (run row12898Orientation.signs 3 0x81a39786a376) = box12898_11_gram58_run0 :=
  box12898_11_gram58_run0_eq

private def box12898_11_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_11_gram58_run0 0 0 7 8 (128053144526190) false).map Grid.toRows)
private def box12898_11_gram58_left : Option (Grid 12) := box12898_11_gram58_leftRows.map Grid.ofRows
private theorem box12898_11_gram58_left_eq : splitChild? row12898Orientation.signs box12898_11_gram58_run0 0 0 7 8 (128053144526190) false = box12898_11_gram58_left := by decide +kernel

private def box12898_11_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_11_gram58_run0 0 0 7 8 (128053144526190) true).map Grid.toRows)
private def box12898_11_gram58_right : Option (Grid 12) := box12898_11_gram58_rightRows.map Grid.ofRows
private theorem box12898_11_gram58_right_eq : splitChild? row12898Orientation.signs box12898_11_gram58_run0 0 0 7 8 (128053144526190) true = box12898_11_gram58_right := by decide +kernel

private def box12898_11_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_11_gram58_left.bind (run row12898Orientation.signs 11 0x61a7619881a3978391b2a376b18393b7b38763878173))).map Grid.toRows)
private def box12898_11_gram59_run0 : Option (Grid 12) := box12898_11_gram59_run0Rows.map Grid.ofRows
private theorem box12898_11_gram59_run0_eq : (box12898_11_gram58_left.bind (run row12898Orientation.signs 11 0x61a7619881a3978391b2a376b18393b7b38763878173)) = box12898_11_gram59_run0 := by decide +kernel

private theorem box12898_11_gram59_run : box12898_11_gram58_left.bind (run row12898Orientation.signs 11 0x61a7619881a3978391b2a376b18393b7b38763878173) = box12898_11_gram59_run0 :=
  box12898_11_gram59_run0_eq

private def box12898_11_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_11_gram59_run0 0 0 6 7 (65467095571231) false).map Grid.toRows)
private def box12898_11_gram59_left : Option (Grid 12) := box12898_11_gram59_leftRows.map Grid.ofRows
private theorem box12898_11_gram59_left_eq : splitChild? row12898Orientation.signs box12898_11_gram59_run0 0 0 6 7 (65467095571231) false = box12898_11_gram59_left := by decide +kernel

private def box12898_11_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_11_gram59_run0 0 0 6 7 (65467095571231) true).map Grid.toRows)
private def box12898_11_gram59_right : Option (Grid 12) := box12898_11_gram59_rightRows.map Grid.ofRows
private theorem box12898_11_gram59_right_eq : splitChild? row12898Orientation.signs box12898_11_gram59_run0 0 0 6 7 (65467095571231) true = box12898_11_gram59_right := by decide +kernel

private def box12898_11_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_11_gram59_left.bind (run row12898Orientation.signs 22 0x219797a6927672957263a9712130321075b9b98797a621767295a9837263613075b993b763879786a3769376))).map Grid.toRows)
private def box12898_11_gram60_run0 : Option (Grid 12) := box12898_11_gram60_run0Rows.map Grid.ofRows
private theorem box12898_11_gram60_run0_eq : (box12898_11_gram59_left.bind (run row12898Orientation.signs 22 0x219797a6927672957263a9712130321075b9b98797a621767295a9837263613075b993b763879786a3769376)) = box12898_11_gram60_run0 := by decide +kernel

private theorem box12898_11_gram60_run : box12898_11_gram59_left.bind (run row12898Orientation.signs 22 0x219797a6927672957263a9712130321075b9b98797a621767295a9837263613075b993b763879786a3769376) = box12898_11_gram60_run0 :=
  box12898_11_gram60_run0_eq

def box12898_11_gram60 : Tree 12 := .close 22 0x219797a6927672957263a9712130321075b9b98797a621767295a9837263613075b993b763879786a3769376
private theorem box12898_11_gram60_checked : box12898_11_gram60.checkToFrom row12898Orientation.signs (fun _ => false) box12898_11_gram59_left = true :=
  Tree.checkToFrom_close_eq box12898_11_gram60_run (by decide +kernel)

private def box12898_11_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_11_gram59_right.bind (run row12898Orientation.signs 32 0x72a1a27172612130321072b961a797a6a27692762176a983718372632130321072b9639893b72197938797a69786729581a3a983978372b993b761a79786a3766173))).map Grid.toRows)
private def box12898_11_gram61_run0 : Option (Grid 12) := box12898_11_gram61_run0Rows.map Grid.ofRows
private theorem box12898_11_gram61_run0_eq : (box12898_11_gram59_right.bind (run row12898Orientation.signs 32 0x72a1a27172612130321072b961a797a6a27692762176a983718372632130321072b9639893b72197938797a69786729581a3a983978372b993b761a79786a3766173)) = box12898_11_gram61_run0 := by decide +kernel

private def box12898_11_gram61_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_11_gram61_run0.bind (run row12898Orientation.signs 1 0x72a1))).map Grid.toRows)
private def box12898_11_gram61_run32 : Option (Grid 12) := box12898_11_gram61_run32Rows.map Grid.ofRows
private theorem box12898_11_gram61_run32_eq : (box12898_11_gram61_run0.bind (run row12898Orientation.signs 1 0x72a1)) = box12898_11_gram61_run32 := by decide +kernel

private theorem box12898_11_gram61_run : box12898_11_gram59_right.bind (run row12898Orientation.signs 33 0x72a1a27172612130321072b961a797a6a27692762176a983718372632130321072b9639893b72197938797a69786729581a3a983978372b993b761a79786a3766173) = box12898_11_gram61_run32 :=
  run_from_eq row12898Orientation.signs 32 1 0x72a1a27172612130321072b961a797a6a27692762176a983718372632130321072b9639893b72197938797a69786729581a3a983978372b993b761a79786a3766173 box12898_11_gram61_run0_eq (box12898_11_gram61_run32_eq)

def box12898_11_gram61 : Tree 12 := .close 33 0x72a1a27172612130321072b961a797a6a27692762176a983718372632130321072b9639893b72197938797a69786729581a3a983978372b993b761a79786a3766173
private theorem box12898_11_gram61_checked : box12898_11_gram61.checkToFrom row12898Orientation.signs (fun _ => false) box12898_11_gram59_right = true :=
  Tree.checkToFrom_close_eq box12898_11_gram61_run (by decide +kernel)

def box12898_11_gram59 : Tree 12 := .split 11 0x61a7619881a3978391b2a376b18393b7b38763878173 6 7 (65467095571231) box12898_11_gram60 box12898_11_gram61
private theorem box12898_11_gram59_checked : box12898_11_gram59.checkToFrom row12898Orientation.signs (fun _ => false) box12898_11_gram58_left = true :=
  Tree.checkToFrom_split_eq box12898_11_gram59_run box12898_11_gram59_left_eq box12898_11_gram59_right_eq box12898_11_gram60_checked box12898_11_gram61_checked

private def box12898_11_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_11_gram58_right.bind (run row12898Orientation.signs 17 0x61a772b96198917697836198937672959783617391b263b893b7b687b387b1879786))).map Grid.toRows)
private def box12898_11_gram62_run0 : Option (Grid 12) := box12898_11_gram62_run0Rows.map Grid.ofRows
private theorem box12898_11_gram62_run0_eq : (box12898_11_gram58_right.bind (run row12898Orientation.signs 17 0x61a772b96198917697836198937672959783617391b263b893b7b687b387b1879786)) = box12898_11_gram62_run0 := by decide +kernel

private theorem box12898_11_gram62_run : box12898_11_gram58_right.bind (run row12898Orientation.signs 17 0x61a772b96198917697836198937672959783617391b263b893b7b687b387b1879786) = box12898_11_gram62_run0 :=
  box12898_11_gram62_run0_eq

private def box12898_11_gram62_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_11_gram62_run0 0 0 6 7 (65467095571231) false).map Grid.toRows)
private def box12898_11_gram62_left : Option (Grid 12) := box12898_11_gram62_leftRows.map Grid.ofRows
private theorem box12898_11_gram62_left_eq : splitChild? row12898Orientation.signs box12898_11_gram62_run0 0 0 6 7 (65467095571231) false = box12898_11_gram62_left := by decide +kernel

private def box12898_11_gram62_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_11_gram62_run0 0 0 6 7 (65467095571231) true).map Grid.toRows)
private def box12898_11_gram62_right : Option (Grid 12) := box12898_11_gram62_rightRows.map Grid.ofRows
private theorem box12898_11_gram62_right_eq : splitChild? row12898Orientation.signs box12898_11_gram62_run0 0 0 6 7 (65467095571231) true = box12898_11_gram62_right := by decide +kernel

private def box12898_11_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_11_gram62_left.bind (run row12898Orientation.signs 17 0x76526532726121303210217672632130321053b7659721767263321075b997862176))).map Grid.toRows)
private def box12898_11_gram63_run0 : Option (Grid 12) := box12898_11_gram63_run0Rows.map Grid.ofRows
private theorem box12898_11_gram63_run0_eq : (box12898_11_gram62_left.bind (run row12898Orientation.signs 17 0x76526532726121303210217672632130321053b7659721767263321075b997862176)) = box12898_11_gram63_run0 := by decide +kernel

private theorem box12898_11_gram63_run : box12898_11_gram62_left.bind (run row12898Orientation.signs 17 0x76526532726121303210217672632130321053b7659721767263321075b997862176) = box12898_11_gram63_run0 :=
  box12898_11_gram63_run0_eq

def box12898_11_gram63 : Tree 12 := .close 17 0x76526532726121303210217672632130321053b7659721767263321075b997862176
private theorem box12898_11_gram63_checked : box12898_11_gram63.checkToFrom row12898Orientation.signs (fun _ => false) box12898_11_gram62_left = true :=
  Tree.checkToFrom_close_eq box12898_11_gram63_run (by decide +kernel)

private def box12898_11_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_11_gram62_right.bind (run row12898Orientation.signs 19 0x21a6a176a2636132a23121303210a3762176617372632130321072b963b861a7b68797862176))).map Grid.toRows)
private def box12898_11_gram64_run0 : Option (Grid 12) := box12898_11_gram64_run0Rows.map Grid.ofRows
private theorem box12898_11_gram64_run0_eq : (box12898_11_gram62_right.bind (run row12898Orientation.signs 19 0x21a6a176a2636132a23121303210a3762176617372632130321072b963b861a7b68797862176)) = box12898_11_gram64_run0 := by decide +kernel

private theorem box12898_11_gram64_run : box12898_11_gram62_right.bind (run row12898Orientation.signs 19 0x21a6a176a2636132a23121303210a3762176617372632130321072b963b861a7b68797862176) = box12898_11_gram64_run0 :=
  box12898_11_gram64_run0_eq

def box12898_11_gram64 : Tree 12 := .close 19 0x21a6a176a2636132a23121303210a3762176617372632130321072b963b861a7b68797862176
private theorem box12898_11_gram64_checked : box12898_11_gram64.checkToFrom row12898Orientation.signs (fun _ => false) box12898_11_gram62_right = true :=
  Tree.checkToFrom_close_eq box12898_11_gram64_run (by decide +kernel)

def box12898_11_gram62 : Tree 12 := .split 17 0x61a772b96198917697836198937672959783617391b263b893b7b687b387b1879786 6 7 (65467095571231) box12898_11_gram63 box12898_11_gram64
private theorem box12898_11_gram62_checked : box12898_11_gram62.checkToFrom row12898Orientation.signs (fun _ => false) box12898_11_gram58_right = true :=
  Tree.checkToFrom_split_eq box12898_11_gram62_run box12898_11_gram62_left_eq box12898_11_gram62_right_eq box12898_11_gram63_checked box12898_11_gram64_checked

def box12898_11_gram58 : Tree 12 := .split 3 0x81a39786a376 7 8 (128053144526190) box12898_11_gram59 box12898_11_gram62
private theorem box12898_11_gram58_checked : box12898_11_gram58.checkToFrom row12898Orientation.signs (fun _ => false) box12898_11_gram52_right = true :=
  Tree.checkToFrom_split_eq box12898_11_gram58_run box12898_11_gram58_left_eq box12898_11_gram58_right_eq box12898_11_gram59_checked box12898_11_gram62_checked

def box12898_11_gram52 : Tree 12 := .split 3 0xb183b3878173 6 7 (59756934833212) box12898_11_gram53 box12898_11_gram58
private theorem box12898_11_gram52_checked : box12898_11_gram52.checkToFrom row12898Orientation.signs (fun _ => false) box12898_11_gram51_left = true :=
  Tree.checkToFrom_split_eq box12898_11_gram52_run box12898_11_gram52_left_eq box12898_11_gram52_right_eq box12898_11_gram53_checked box12898_11_gram58_checked

private def box12898_11_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_11_gram51_right.bind (run row12898Orientation.signs 3 0x978393b8b387))).map Grid.toRows)
private def box12898_11_gram65_run0 : Option (Grid 12) := box12898_11_gram65_run0Rows.map Grid.ofRows
private theorem box12898_11_gram65_run0_eq : (box12898_11_gram51_right.bind (run row12898Orientation.signs 3 0x978393b8b387)) = box12898_11_gram65_run0 := by decide +kernel

private theorem box12898_11_gram65_run : box12898_11_gram51_right.bind (run row12898Orientation.signs 3 0x978393b8b387) = box12898_11_gram65_run0 :=
  box12898_11_gram65_run0_eq

private def box12898_11_gram65_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_11_gram65_run0 0 0 6 7 (59756934833212) false).map Grid.toRows)
private def box12898_11_gram65_left : Option (Grid 12) := box12898_11_gram65_leftRows.map Grid.ofRows
private theorem box12898_11_gram65_left_eq : splitChild? row12898Orientation.signs box12898_11_gram65_run0 0 0 6 7 (59756934833212) false = box12898_11_gram65_left := by decide +kernel

private def box12898_11_gram65_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_11_gram65_run0 0 0 6 7 (59756934833212) true).map Grid.toRows)
private def box12898_11_gram65_right : Option (Grid 12) := box12898_11_gram65_rightRows.map Grid.ofRows
private theorem box12898_11_gram65_right_eq : splitChild? row12898Orientation.signs box12898_11_gram65_run0 0 0 6 7 (59756934833212) true = box12898_11_gram65_right := by decide +kernel

private def box12898_11_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_11_gram65_left.bind (run row12898Orientation.signs 9 0x75b972b99376978393767295978393b79786))).map Grid.toRows)
private def box12898_11_gram66_run0 : Option (Grid 12) := box12898_11_gram66_run0Rows.map Grid.ofRows
private theorem box12898_11_gram66_run0_eq : (box12898_11_gram65_left.bind (run row12898Orientation.signs 9 0x75b972b99376978393767295978393b79786)) = box12898_11_gram66_run0 := by decide +kernel

private theorem box12898_11_gram66_run : box12898_11_gram65_left.bind (run row12898Orientation.signs 9 0x75b972b99376978393767295978393b79786) = box12898_11_gram66_run0 :=
  box12898_11_gram66_run0_eq

private def box12898_11_gram66_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_11_gram66_run0 0 0 7 8 (149926267993618) false).map Grid.toRows)
private def box12898_11_gram66_left : Option (Grid 12) := box12898_11_gram66_leftRows.map Grid.ofRows
private theorem box12898_11_gram66_left_eq : splitChild? row12898Orientation.signs box12898_11_gram66_run0 0 0 7 8 (149926267993618) false = box12898_11_gram66_left := by decide +kernel

private def box12898_11_gram66_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_11_gram66_run0 0 0 7 8 (149926267993618) true).map Grid.toRows)
private def box12898_11_gram66_right : Option (Grid 12) := box12898_11_gram66_rightRows.map Grid.ofRows
private theorem box12898_11_gram66_right_eq : splitChild? row12898Orientation.signs box12898_11_gram66_run0 0 0 7 8 (149926267993618) true = box12898_11_gram66_right := by decide +kernel

private def box12898_11_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_11_gram66_left.bind (run row12898Orientation.signs 7 0x2130326072b963b8b687b3879783))).map Grid.toRows)
private def box12898_11_gram67_run0 : Option (Grid 12) := box12898_11_gram67_run0Rows.map Grid.ofRows
private theorem box12898_11_gram67_run0_eq : (box12898_11_gram66_left.bind (run row12898Orientation.signs 7 0x2130326072b963b8b687b3879783)) = box12898_11_gram67_run0 := by decide +kernel

private theorem box12898_11_gram67_run : box12898_11_gram66_left.bind (run row12898Orientation.signs 7 0x2130326072b963b8b687b3879783) = box12898_11_gram67_run0 :=
  box12898_11_gram67_run0_eq

private def box12898_11_gram67_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_11_gram67_run0 0 0 6 7 (54046774095193) false).map Grid.toRows)
private def box12898_11_gram67_left : Option (Grid 12) := box12898_11_gram67_leftRows.map Grid.ofRows
private theorem box12898_11_gram67_left_eq : splitChild? row12898Orientation.signs box12898_11_gram67_run0 0 0 6 7 (54046774095193) false = box12898_11_gram67_left := by decide +kernel

private def box12898_11_gram67_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_11_gram67_run0 0 0 6 7 (54046774095193) true).map Grid.toRows)
private def box12898_11_gram67_right : Option (Grid 12) := box12898_11_gram67_rightRows.map Grid.ofRows
private theorem box12898_11_gram67_right_eq : splitChild? row12898Orientation.signs box12898_11_gram67_run0 0 0 6 7 (54046774095193) true = box12898_11_gram67_right := by decide +kernel

private def box12898_11_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_11_gram67_left.bind (run row12898Orientation.signs 29 0x21766173726371622130321072b96197219792769176726361722130321061982197917581a3617372632130321075b972b921979786a876a376))).map Grid.toRows)
private def box12898_11_gram68_run0 : Option (Grid 12) := box12898_11_gram68_run0Rows.map Grid.ofRows
private theorem box12898_11_gram68_run0_eq : (box12898_11_gram67_left.bind (run row12898Orientation.signs 29 0x21766173726371622130321072b96197219792769176726361722130321061982197917581a3617372632130321075b972b921979786a876a376)) = box12898_11_gram68_run0 := by decide +kernel

private theorem box12898_11_gram68_run : box12898_11_gram67_left.bind (run row12898Orientation.signs 29 0x21766173726371622130321072b96197219792769176726361722130321061982197917581a3617372632130321075b972b921979786a876a376) = box12898_11_gram68_run0 :=
  box12898_11_gram68_run0_eq

def box12898_11_gram68 : Tree 12 := .close 29 0x21766173726371622130321072b96197219792769176726361722130321061982197917581a3617372632130321075b972b921979786a876a376
private theorem box12898_11_gram68_checked : box12898_11_gram68.checkToFrom row12898Orientation.signs (fun _ => false) box12898_11_gram67_left = true :=
  Tree.checkToFrom_close_eq box12898_11_gram68_run (by decide +kernel)

private def box12898_11_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_11_gram67_right.bind (run row12898Orientation.signs 10 0x3120219792767263321021977263321021979786))).map Grid.toRows)
private def box12898_11_gram69_run0 : Option (Grid 12) := box12898_11_gram69_run0Rows.map Grid.ofRows
private theorem box12898_11_gram69_run0_eq : (box12898_11_gram67_right.bind (run row12898Orientation.signs 10 0x3120219792767263321021977263321021979786)) = box12898_11_gram69_run0 := by decide +kernel

private theorem box12898_11_gram69_run : box12898_11_gram67_right.bind (run row12898Orientation.signs 10 0x3120219792767263321021977263321021979786) = box12898_11_gram69_run0 :=
  box12898_11_gram69_run0_eq

def box12898_11_gram69 : Tree 12 := .close 10 0x3120219792767263321021977263321021979786
private theorem box12898_11_gram69_checked : box12898_11_gram69.checkToFrom row12898Orientation.signs (fun _ => false) box12898_11_gram67_right = true :=
  Tree.checkToFrom_close_eq box12898_11_gram69_run (by decide +kernel)

def box12898_11_gram67 : Tree 12 := .split 7 0x2130326072b963b8b687b3879783 6 7 (54046774095193) box12898_11_gram68 box12898_11_gram69
private theorem box12898_11_gram67_checked : box12898_11_gram67.checkToFrom row12898Orientation.signs (fun _ => false) box12898_11_gram66_left = true :=
  Tree.checkToFrom_split_eq box12898_11_gram67_run box12898_11_gram67_left_eq box12898_11_gram67_right_eq box12898_11_gram68_checked box12898_11_gram69_checked

private def box12898_11_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_11_gram66_right.bind (run row12898Orientation.signs 32 0x10636172607271627062726160316130213032106197219772959175619497839183726360322130321075b963b864a851972197b987b687b38793879786a8769783))).map Grid.toRows)
private def box12898_11_gram70_run0 : Option (Grid 12) := box12898_11_gram70_run0Rows.map Grid.ofRows
private theorem box12898_11_gram70_run0_eq : (box12898_11_gram66_right.bind (run row12898Orientation.signs 32 0x10636172607271627062726160316130213032106197219772959175619497839183726360322130321075b963b864a851972197b987b687b38793879786a8769783)) = box12898_11_gram70_run0 := by decide +kernel

private def box12898_11_gram70_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_11_gram70_run0.bind (run row12898Orientation.signs 1 0x1063))).map Grid.toRows)
private def box12898_11_gram70_run32 : Option (Grid 12) := box12898_11_gram70_run32Rows.map Grid.ofRows
private theorem box12898_11_gram70_run32_eq : (box12898_11_gram70_run0.bind (run row12898Orientation.signs 1 0x1063)) = box12898_11_gram70_run32 := by decide +kernel

private theorem box12898_11_gram70_run : box12898_11_gram66_right.bind (run row12898Orientation.signs 33 0x10636172607271627062726160316130213032106197219772959175619497839183726360322130321075b963b864a851972197b987b687b38793879786a8769783) = box12898_11_gram70_run32 :=
  run_from_eq row12898Orientation.signs 32 1 0x10636172607271627062726160316130213032106197219772959175619497839183726360322130321075b963b864a851972197b987b687b38793879786a8769783 box12898_11_gram70_run0_eq (box12898_11_gram70_run32_eq)

def box12898_11_gram70 : Tree 12 := .close 33 0x10636172607271627062726160316130213032106197219772959175619497839183726360322130321075b963b864a851972197b987b687b38793879786a8769783
private theorem box12898_11_gram70_checked : box12898_11_gram70.checkToFrom row12898Orientation.signs (fun _ => false) box12898_11_gram66_right = true :=
  Tree.checkToFrom_close_eq box12898_11_gram70_run (by decide +kernel)

def box12898_11_gram66 : Tree 12 := .split 9 0x75b972b99376978393767295978393b79786 7 8 (149926267993618) box12898_11_gram67 box12898_11_gram70
private theorem box12898_11_gram66_checked : box12898_11_gram66.checkToFrom row12898Orientation.signs (fun _ => false) box12898_11_gram65_left = true :=
  Tree.checkToFrom_split_eq box12898_11_gram66_run box12898_11_gram66_left_eq box12898_11_gram66_right_eq box12898_11_gram67_checked box12898_11_gram70_checked

private def box12898_11_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_11_gram65_right.bind (run row12898Orientation.signs 32 0x219771969286917661a3978382737263617272a17291a2312130321072b9619821979376a2767295917581a372632130321075b92197a3767295978372b963b893b7b6879786a876))).map Grid.toRows)
private def box12898_11_gram71_run0 : Option (Grid 12) := box12898_11_gram71_run0Rows.map Grid.ofRows
private theorem box12898_11_gram71_run0_eq : (box12898_11_gram65_right.bind (run row12898Orientation.signs 32 0x219771969286917661a3978382737263617272a17291a2312130321072b9619821979376a2767295917581a372632130321075b92197a3767295978372b963b893b7b6879786a876)) = box12898_11_gram71_run0 := by decide +kernel

private def box12898_11_gram71_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_11_gram71_run0.bind (run row12898Orientation.signs 4 0x2197719692869176))).map Grid.toRows)
private def box12898_11_gram71_run32 : Option (Grid 12) := box12898_11_gram71_run32Rows.map Grid.ofRows
private theorem box12898_11_gram71_run32_eq : (box12898_11_gram71_run0.bind (run row12898Orientation.signs 4 0x2197719692869176)) = box12898_11_gram71_run32 := by decide +kernel

private theorem box12898_11_gram71_run : box12898_11_gram65_right.bind (run row12898Orientation.signs 36 0x219771969286917661a3978382737263617272a17291a2312130321072b9619821979376a2767295917581a372632130321075b92197a3767295978372b963b893b7b6879786a876) = box12898_11_gram71_run32 :=
  run_from_eq row12898Orientation.signs 32 4 0x219771969286917661a3978382737263617272a17291a2312130321072b9619821979376a2767295917581a372632130321075b92197a3767295978372b963b893b7b6879786a876 box12898_11_gram71_run0_eq (box12898_11_gram71_run32_eq)

def box12898_11_gram71 : Tree 12 := .close 36 0x219771969286917661a3978382737263617272a17291a2312130321072b9619821979376a2767295917581a372632130321075b92197a3767295978372b963b893b7b6879786a876
private theorem box12898_11_gram71_checked : box12898_11_gram71.checkToFrom row12898Orientation.signs (fun _ => false) box12898_11_gram65_right = true :=
  Tree.checkToFrom_close_eq box12898_11_gram71_run (by decide +kernel)

def box12898_11_gram65 : Tree 12 := .split 3 0x978393b8b387 6 7 (59756934833212) box12898_11_gram66 box12898_11_gram71
private theorem box12898_11_gram65_checked : box12898_11_gram65.checkToFrom row12898Orientation.signs (fun _ => false) box12898_11_gram51_right = true :=
  Tree.checkToFrom_split_eq box12898_11_gram65_run box12898_11_gram65_left_eq box12898_11_gram65_right_eq box12898_11_gram66_checked box12898_11_gram71_checked

def box12898_11_gram51 : Tree 12 := .split 0 0x0 7 8 (138989706259904) box12898_11_gram52 box12898_11_gram65
private theorem box12898_11_gram51_checked : box12898_11_gram51.checkToFrom row12898Orientation.signs (fun _ => false) box12898_11_gram35_right = true :=
  Tree.checkToFrom_split_eq box12898_11_gram51_run box12898_11_gram51_left_eq box12898_11_gram51_right_eq box12898_11_gram52_checked box12898_11_gram65_checked

def box12898_11_gram35 : Tree 12 := .split 1 0x8173 6 7 (48336613357174) box12898_11_gram36 box12898_11_gram51
private theorem box12898_11_gram35_checked : box12898_11_gram35.checkToFrom row12898Orientation.signs (fun _ => false) box12898_11_gram34_left = true :=
  Tree.checkToFrom_split_eq box12898_11_gram35_run box12898_11_gram35_left_eq box12898_11_gram35_right_eq box12898_11_gram36_checked box12898_11_gram51_checked

private theorem box12898_11_gram72_run : box12898_11_gram34_right.bind (run row12898Orientation.signs 0 0x0) = box12898_11_gram34_right :=
  run_from_zero row12898Orientation.signs 0 box12898_11_gram34_right

private def box12898_11_gram72_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_11_gram34_right 0 0 6 7 (48336613357174) false).map Grid.toRows)
private def box12898_11_gram72_left : Option (Grid 12) := box12898_11_gram72_leftRows.map Grid.ofRows
private theorem box12898_11_gram72_left_eq : splitChild? row12898Orientation.signs box12898_11_gram34_right 0 0 6 7 (48336613357174) false = box12898_11_gram72_left := by decide +kernel

private def box12898_11_gram72_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_11_gram34_right 0 0 6 7 (48336613357174) true).map Grid.toRows)
private def box12898_11_gram72_right : Option (Grid 12) := box12898_11_gram72_rightRows.map Grid.ofRows
private theorem box12898_11_gram72_right_eq : splitChild? row12898Orientation.signs box12898_11_gram34_right 0 0 6 7 (48336613357174) true = box12898_11_gram72_right := by decide +kernel

private def box12898_11_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_11_gram72_left.bind (run row12898Orientation.signs 2 0x9786a876))).map Grid.toRows)
private def box12898_11_gram73_run0 : Option (Grid 12) := box12898_11_gram73_run0Rows.map Grid.ofRows
private theorem box12898_11_gram73_run0_eq : (box12898_11_gram72_left.bind (run row12898Orientation.signs 2 0x9786a876)) = box12898_11_gram73_run0 := by decide +kernel

private theorem box12898_11_gram73_run : box12898_11_gram72_left.bind (run row12898Orientation.signs 2 0x9786a876) = box12898_11_gram73_run0 :=
  box12898_11_gram73_run0_eq

private def box12898_11_gram73_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_11_gram73_run0 0 0 7 8 (182735953194762) false).map Grid.toRows)
private def box12898_11_gram73_left : Option (Grid 12) := box12898_11_gram73_leftRows.map Grid.ofRows
private theorem box12898_11_gram73_left_eq : splitChild? row12898Orientation.signs box12898_11_gram73_run0 0 0 7 8 (182735953194762) false = box12898_11_gram73_left := by decide +kernel

private def box12898_11_gram73_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_11_gram73_run0 0 0 7 8 (182735953194762) true).map Grid.toRows)
private def box12898_11_gram73_right : Option (Grid 12) := box12898_11_gram73_rightRows.map Grid.ofRows
private theorem box12898_11_gram73_right_eq : splitChild? row12898Orientation.signs box12898_11_gram73_run0 0 0 7 8 (182735953194762) true = box12898_11_gram73_right := by decide +kernel

private def box12898_11_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_11_gram73_left.bind (run row12898Orientation.signs 9 0x6498849672b964a88496978393b864a8b387))).map Grid.toRows)
private def box12898_11_gram74_run0 : Option (Grid 12) := box12898_11_gram74_run0Rows.map Grid.ofRows
private theorem box12898_11_gram74_run0_eq : (box12898_11_gram73_left.bind (run row12898Orientation.signs 9 0x6498849672b964a88496978393b864a8b387)) = box12898_11_gram74_run0 := by decide +kernel

private theorem box12898_11_gram74_run : box12898_11_gram73_left.bind (run row12898Orientation.signs 9 0x6498849672b964a88496978393b864a8b387) = box12898_11_gram74_run0 :=
  box12898_11_gram74_run0_eq

private def box12898_11_gram74_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_11_gram74_run0 0 0 6 7 (36916291881136) false).map Grid.toRows)
private def box12898_11_gram74_left : Option (Grid 12) := box12898_11_gram74_leftRows.map Grid.ofRows
private theorem box12898_11_gram74_left_eq : splitChild? row12898Orientation.signs box12898_11_gram74_run0 0 0 6 7 (36916291881136) false = box12898_11_gram74_left := by decide +kernel

private def box12898_11_gram74_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_11_gram74_run0 0 0 6 7 (36916291881136) true).map Grid.toRows)
private def box12898_11_gram74_right : Option (Grid 12) := box12898_11_gram74_rightRows.map Grid.ofRows
private theorem box12898_11_gram74_right_eq : splitChild? row12898Orientation.signs box12898_11_gram74_run0 0 0 6 7 (36916291881136) true = box12898_11_gram74_right := by decide +kernel

private def box12898_11_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_11_gram74_left.bind (run row12898Orientation.signs 32 0x7621213061203210619721769783726360312130321072b96197219772a693769176a29461949783917264a842a8649861a772a68496a9869786a8769376a276))).map Grid.toRows)
private def box12898_11_gram75_run0 : Option (Grid 12) := box12898_11_gram75_run0Rows.map Grid.ofRows
private theorem box12898_11_gram75_run0_eq : (box12898_11_gram74_left.bind (run row12898Orientation.signs 32 0x7621213061203210619721769783726360312130321072b96197219772a693769176a29461949783917264a842a8649861a772a68496a9869786a8769376a276)) = box12898_11_gram75_run0 := by decide +kernel

private theorem box12898_11_gram75_run : box12898_11_gram74_left.bind (run row12898Orientation.signs 32 0x7621213061203210619721769783726360312130321072b96197219772a693769176a29461949783917264a842a8649861a772a68496a9869786a8769376a276) = box12898_11_gram75_run0 :=
  box12898_11_gram75_run0_eq

def box12898_11_gram75 : Tree 12 := .close 32 0x7621213061203210619721769783726360312130321072b96197219772a693769176a29461949783917264a842a8649861a772a68496a9869786a8769376a276
private theorem box12898_11_gram75_checked : box12898_11_gram75.checkToFrom row12898Orientation.signs (fun _ => false) box12898_11_gram74_left = true :=
  Tree.checkToFrom_close_eq box12898_11_gram75_run (by decide +kernel)

private def box12898_11_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_11_gram74_right.bind (run row12898Orientation.signs 1 0x7386))).map Grid.toRows)
private def box12898_11_gram76_run0 : Option (Grid 12) := box12898_11_gram76_run0Rows.map Grid.ofRows
private theorem box12898_11_gram76_run0_eq : (box12898_11_gram74_right.bind (run row12898Orientation.signs 1 0x7386)) = box12898_11_gram76_run0 := by decide +kernel

private theorem box12898_11_gram76_run : box12898_11_gram74_right.bind (run row12898Orientation.signs 1 0x7386) = box12898_11_gram76_run0 :=
  box12898_11_gram76_run0_eq

def box12898_11_gram76 : Tree 12 := .close 1 0x7386
private theorem box12898_11_gram76_checked : box12898_11_gram76.checkToFrom row12898Orientation.signs (fun _ => false) box12898_11_gram74_right = true :=
  Tree.checkToFrom_close_eq box12898_11_gram76_run (by decide +kernel)

def box12898_11_gram74 : Tree 12 := .split 9 0x6498849672b964a88496978393b864a8b387 6 7 (36916291881136) box12898_11_gram75 box12898_11_gram76
private theorem box12898_11_gram74_checked : box12898_11_gram74.checkToFrom row12898Orientation.signs (fun _ => false) box12898_11_gram73_left = true :=
  Tree.checkToFrom_split_eq box12898_11_gram74_run box12898_11_gram74_left_eq box12898_11_gram74_right_eq box12898_11_gram75_checked box12898_11_gram76_checked

private def box12898_11_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_11_gram73_right.bind (run row12898Orientation.signs 1 0x8076))).map Grid.toRows)
private def box12898_11_gram77_run0 : Option (Grid 12) := box12898_11_gram77_run0Rows.map Grid.ofRows
private theorem box12898_11_gram77_run0_eq : (box12898_11_gram73_right.bind (run row12898Orientation.signs 1 0x8076)) = box12898_11_gram77_run0 := by decide +kernel

private theorem box12898_11_gram77_run : box12898_11_gram73_right.bind (run row12898Orientation.signs 1 0x8076) = box12898_11_gram77_run0 :=
  box12898_11_gram77_run0_eq

def box12898_11_gram77 : Tree 12 := .close 1 0x8076
private theorem box12898_11_gram77_checked : box12898_11_gram77.checkToFrom row12898Orientation.signs (fun _ => false) box12898_11_gram73_right = true :=
  Tree.checkToFrom_close_eq box12898_11_gram77_run (by decide +kernel)

def box12898_11_gram73 : Tree 12 := .split 2 0x9786a876 7 8 (182735953194762) box12898_11_gram74 box12898_11_gram77
private theorem box12898_11_gram73_checked : box12898_11_gram73.checkToFrom row12898Orientation.signs (fun _ => false) box12898_11_gram72_left = true :=
  Tree.checkToFrom_split_eq box12898_11_gram73_run box12898_11_gram73_left_eq box12898_11_gram73_right_eq box12898_11_gram74_checked box12898_11_gram77_checked

private def box12898_11_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_11_gram72_right.bind (run row12898Orientation.signs 1 0x8076))).map Grid.toRows)
private def box12898_11_gram78_run0 : Option (Grid 12) := box12898_11_gram78_run0Rows.map Grid.ofRows
private theorem box12898_11_gram78_run0_eq : (box12898_11_gram72_right.bind (run row12898Orientation.signs 1 0x8076)) = box12898_11_gram78_run0 := by decide +kernel

private theorem box12898_11_gram78_run : box12898_11_gram72_right.bind (run row12898Orientation.signs 1 0x8076) = box12898_11_gram78_run0 :=
  box12898_11_gram78_run0_eq

def box12898_11_gram78 : Tree 12 := .close 1 0x8076
private theorem box12898_11_gram78_checked : box12898_11_gram78.checkToFrom row12898Orientation.signs (fun _ => false) box12898_11_gram72_right = true :=
  Tree.checkToFrom_close_eq box12898_11_gram78_run (by decide +kernel)

def box12898_11_gram72 : Tree 12 := .split 0 0x0 6 7 (48336613357174) box12898_11_gram73 box12898_11_gram78
private theorem box12898_11_gram72_checked : box12898_11_gram72.checkToFrom row12898Orientation.signs (fun _ => false) box12898_11_gram34_right = true :=
  Tree.checkToFrom_split_eq box12898_11_gram72_run box12898_11_gram72_left_eq box12898_11_gram72_right_eq box12898_11_gram73_checked box12898_11_gram78_checked

def box12898_11_gram34 : Tree 12 := .split 0 0x0 7 8 (160862829727333) box12898_11_gram35 box12898_11_gram72
private theorem box12898_11_gram34_checked : box12898_11_gram34.checkToFrom row12898Orientation.signs (fun _ => false) box12898_11_gram33_left = true :=
  Tree.checkToFrom_split_eq box12898_11_gram34_run box12898_11_gram34_left_eq box12898_11_gram34_right_eq box12898_11_gram35_checked box12898_11_gram72_checked

private def box12898_11_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_11_gram33_right.bind (run row12898Orientation.signs 1 0x6173))).map Grid.toRows)
private def box12898_11_gram79_run0 : Option (Grid 12) := box12898_11_gram79_run0Rows.map Grid.ofRows
private theorem box12898_11_gram79_run0_eq : (box12898_11_gram33_right.bind (run row12898Orientation.signs 1 0x6173)) = box12898_11_gram79_run0 := by decide +kernel

private theorem box12898_11_gram79_run : box12898_11_gram33_right.bind (run row12898Orientation.signs 1 0x6173) = box12898_11_gram79_run0 :=
  box12898_11_gram79_run0_eq

private def box12898_11_gram79_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_11_gram79_run0 0 0 7 8 (143812449040586) false).map Grid.toRows)
private def box12898_11_gram79_left : Option (Grid 12) := box12898_11_gram79_leftRows.map Grid.ofRows
private theorem box12898_11_gram79_left_eq : splitChild? row12898Orientation.signs box12898_11_gram79_run0 0 0 7 8 (143812449040586) false = box12898_11_gram79_left := by decide +kernel

private def box12898_11_gram79_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_11_gram79_run0 0 0 7 8 (143812449040586) true).map Grid.toRows)
private def box12898_11_gram79_right : Option (Grid 12) := box12898_11_gram79_rightRows.map Grid.ofRows
private theorem box12898_11_gram79_right_eq : splitChild? row12898Orientation.signs box12898_11_gram79_run0 0 0 7 8 (143812449040586) true = box12898_11_gram79_right := by decide +kernel

private def box12898_11_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_11_gram79_left.bind (run row12898Orientation.signs 1 0x8173))).map Grid.toRows)
private def box12898_11_gram80_run0 : Option (Grid 12) := box12898_11_gram80_run0Rows.map Grid.ofRows
private theorem box12898_11_gram80_run0_eq : (box12898_11_gram79_left.bind (run row12898Orientation.signs 1 0x8173)) = box12898_11_gram80_run0 := by decide +kernel

private theorem box12898_11_gram80_run : box12898_11_gram79_left.bind (run row12898Orientation.signs 1 0x8173) = box12898_11_gram80_run0 :=
  box12898_11_gram80_run0_eq

private def box12898_11_gram80_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_11_gram80_run0 0 0 6 7 (94017899261326) false).map Grid.toRows)
private def box12898_11_gram80_left : Option (Grid 12) := box12898_11_gram80_leftRows.map Grid.ofRows
private theorem box12898_11_gram80_left_eq : splitChild? row12898Orientation.signs box12898_11_gram80_run0 0 0 6 7 (94017899261326) false = box12898_11_gram80_left := by decide +kernel

private def box12898_11_gram80_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_11_gram80_run0 0 0 6 7 (94017899261326) true).map Grid.toRows)
private def box12898_11_gram80_right : Option (Grid 12) := box12898_11_gram80_rightRows.map Grid.ofRows
private theorem box12898_11_gram80_right_eq : splitChild? row12898Orientation.signs box12898_11_gram80_run0 0 0 6 7 (94017899261326) true = box12898_11_gram80_right := by decide +kernel

private def box12898_11_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_11_gram80_left.bind (run row12898Orientation.signs 2 0x81a3a376))).map Grid.toRows)
private def box12898_11_gram81_run0 : Option (Grid 12) := box12898_11_gram81_run0Rows.map Grid.ofRows
private theorem box12898_11_gram81_run0_eq : (box12898_11_gram80_left.bind (run row12898Orientation.signs 2 0x81a3a376)) = box12898_11_gram81_run0 := by decide +kernel

private theorem box12898_11_gram81_run : box12898_11_gram80_left.bind (run row12898Orientation.signs 2 0x81a3a376) = box12898_11_gram81_run0 :=
  box12898_11_gram81_run0_eq

private def box12898_11_gram81_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_11_gram81_run0 0 0 7 8 (130464515916531) false).map Grid.toRows)
private def box12898_11_gram81_left : Option (Grid 12) := box12898_11_gram81_leftRows.map Grid.ofRows
private theorem box12898_11_gram81_left_eq : splitChild? row12898Orientation.signs box12898_11_gram81_run0 0 0 7 8 (130464515916531) false = box12898_11_gram81_left := by decide +kernel

private def box12898_11_gram81_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_11_gram81_run0 0 0 7 8 (130464515916531) true).map Grid.toRows)
private def box12898_11_gram81_right : Option (Grid 12) := box12898_11_gram81_rightRows.map Grid.ofRows
private theorem box12898_11_gram81_right_eq : splitChild? row12898Orientation.signs box12898_11_gram81_run0 0 0 7 8 (130464515916531) true = box12898_11_gram81_right := by decide +kernel

private def box12898_11_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_11_gram81_left.bind (run row12898Orientation.signs 3 0x91b2b183b387))).map Grid.toRows)
private def box12898_11_gram82_run0 : Option (Grid 12) := box12898_11_gram82_run0Rows.map Grid.ofRows
private theorem box12898_11_gram82_run0_eq : (box12898_11_gram81_left.bind (run row12898Orientation.signs 3 0x91b2b183b387)) = box12898_11_gram82_run0 := by decide +kernel

private theorem box12898_11_gram82_run : box12898_11_gram81_left.bind (run row12898Orientation.signs 3 0x91b2b183b387) = box12898_11_gram82_run0 :=
  box12898_11_gram82_run0_eq

private def box12898_11_gram82_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_11_gram82_run0 0 0 6 7 (82597577785288) false).map Grid.toRows)
private def box12898_11_gram82_left : Option (Grid 12) := box12898_11_gram82_leftRows.map Grid.ofRows
private theorem box12898_11_gram82_left_eq : splitChild? row12898Orientation.signs box12898_11_gram82_run0 0 0 6 7 (82597577785288) false = box12898_11_gram82_left := by decide +kernel

private def box12898_11_gram82_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_11_gram82_run0 0 0 6 7 (82597577785288) true).map Grid.toRows)
private def box12898_11_gram82_right : Option (Grid 12) := box12898_11_gram82_rightRows.map Grid.ofRows
private theorem box12898_11_gram82_right_eq : splitChild? row12898Orientation.signs box12898_11_gram82_run0 0 0 6 7 (82597577785288) true = box12898_11_gram82_right := by decide +kernel

private def box12898_11_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_11_gram82_left.bind (run row12898Orientation.signs 21 0x6321213061203210217672632130321021767295603172b961a797837183619893b681a3b6879786a376))).map Grid.toRows)
private def box12898_11_gram83_run0 : Option (Grid 12) := box12898_11_gram83_run0Rows.map Grid.ofRows
private theorem box12898_11_gram83_run0_eq : (box12898_11_gram82_left.bind (run row12898Orientation.signs 21 0x6321213061203210217672632130321021767295603172b961a797837183619893b681a3b6879786a376)) = box12898_11_gram83_run0 := by decide +kernel

private theorem box12898_11_gram83_run : box12898_11_gram82_left.bind (run row12898Orientation.signs 21 0x6321213061203210217672632130321021767295603172b961a797837183619893b681a3b6879786a376) = box12898_11_gram83_run0 :=
  box12898_11_gram83_run0_eq

def box12898_11_gram83 : Tree 12 := .close 21 0x6321213061203210217672632130321021767295603172b961a797837183619893b681a3b6879786a376
private theorem box12898_11_gram83_checked : box12898_11_gram83.checkToFrom row12898Orientation.signs (fun _ => false) box12898_11_gram82_left = true :=
  Tree.checkToFrom_close_eq box12898_11_gram83_run (by decide +kernel)

private def box12898_11_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_11_gram82_right.bind (run row12898Orientation.signs 19 0x312021767263321061a7219772632130321072b961982197918772959783918372b993b79786))).map Grid.toRows)
private def box12898_11_gram84_run0 : Option (Grid 12) := box12898_11_gram84_run0Rows.map Grid.ofRows
private theorem box12898_11_gram84_run0_eq : (box12898_11_gram82_right.bind (run row12898Orientation.signs 19 0x312021767263321061a7219772632130321072b961982197918772959783918372b993b79786)) = box12898_11_gram84_run0 := by decide +kernel

private theorem box12898_11_gram84_run : box12898_11_gram82_right.bind (run row12898Orientation.signs 19 0x312021767263321061a7219772632130321072b961982197918772959783918372b993b79786) = box12898_11_gram84_run0 :=
  box12898_11_gram84_run0_eq

def box12898_11_gram84 : Tree 12 := .close 19 0x312021767263321061a7219772632130321072b961982197918772959783918372b993b79786
private theorem box12898_11_gram84_checked : box12898_11_gram84.checkToFrom row12898Orientation.signs (fun _ => false) box12898_11_gram82_right = true :=
  Tree.checkToFrom_close_eq box12898_11_gram84_run (by decide +kernel)

def box12898_11_gram82 : Tree 12 := .split 3 0x91b2b183b387 6 7 (82597577785288) box12898_11_gram83 box12898_11_gram84
private theorem box12898_11_gram82_checked : box12898_11_gram82.checkToFrom row12898Orientation.signs (fun _ => false) box12898_11_gram81_left = true :=
  Tree.checkToFrom_split_eq box12898_11_gram82_run box12898_11_gram82_left_eq box12898_11_gram82_right_eq box12898_11_gram83_checked box12898_11_gram84_checked

private def box12898_11_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_11_gram81_right.bind (run row12898Orientation.signs 20 0x72612130321061a76197219791877263213032106198219772959783918375b993b7b38761879786))).map Grid.toRows)
private def box12898_11_gram85_run0 : Option (Grid 12) := box12898_11_gram85_run0Rows.map Grid.ofRows
private theorem box12898_11_gram85_run0_eq : (box12898_11_gram81_right.bind (run row12898Orientation.signs 20 0x72612130321061a76197219791877263213032106198219772959783918375b993b7b38761879786)) = box12898_11_gram85_run0 := by decide +kernel

private theorem box12898_11_gram85_run : box12898_11_gram81_right.bind (run row12898Orientation.signs 20 0x72612130321061a76197219791877263213032106198219772959783918375b993b7b38761879786) = box12898_11_gram85_run0 :=
  box12898_11_gram85_run0_eq

def box12898_11_gram85 : Tree 12 := .close 20 0x72612130321061a76197219791877263213032106198219772959783918375b993b7b38761879786
private theorem box12898_11_gram85_checked : box12898_11_gram85.checkToFrom row12898Orientation.signs (fun _ => false) box12898_11_gram81_right = true :=
  Tree.checkToFrom_close_eq box12898_11_gram85_run (by decide +kernel)

def box12898_11_gram81 : Tree 12 := .split 2 0x81a3a376 7 8 (130464515916531) box12898_11_gram82 box12898_11_gram85
private theorem box12898_11_gram81_checked : box12898_11_gram81.checkToFrom row12898Orientation.signs (fun _ => false) box12898_11_gram80_left = true :=
  Tree.checkToFrom_split_eq box12898_11_gram81_run box12898_11_gram81_left_eq box12898_11_gram81_right_eq box12898_11_gram82_checked box12898_11_gram85_checked

private def box12898_11_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_11_gram80_right.bind (run row12898Orientation.signs 1 0x8076))).map Grid.toRows)
private def box12898_11_gram86_run0 : Option (Grid 12) := box12898_11_gram86_run0Rows.map Grid.ofRows
private theorem box12898_11_gram86_run0_eq : (box12898_11_gram80_right.bind (run row12898Orientation.signs 1 0x8076)) = box12898_11_gram86_run0 := by decide +kernel

private theorem box12898_11_gram86_run : box12898_11_gram80_right.bind (run row12898Orientation.signs 1 0x8076) = box12898_11_gram86_run0 :=
  box12898_11_gram86_run0_eq

def box12898_11_gram86 : Tree 12 := .close 1 0x8076
private theorem box12898_11_gram86_checked : box12898_11_gram86.checkToFrom row12898Orientation.signs (fun _ => false) box12898_11_gram80_right = true :=
  Tree.checkToFrom_close_eq box12898_11_gram86_run (by decide +kernel)

def box12898_11_gram80 : Tree 12 := .split 1 0x8173 6 7 (94017899261326) box12898_11_gram81 box12898_11_gram86
private theorem box12898_11_gram80_checked : box12898_11_gram80.checkToFrom row12898Orientation.signs (fun _ => false) box12898_11_gram79_left = true :=
  Tree.checkToFrom_split_eq box12898_11_gram80_run box12898_11_gram80_left_eq box12898_11_gram80_right_eq box12898_11_gram81_checked box12898_11_gram86_checked

private def box12898_11_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_11_gram79_right.bind (run row12898Orientation.signs 1 0x8076))).map Grid.toRows)
private def box12898_11_gram87_run0 : Option (Grid 12) := box12898_11_gram87_run0Rows.map Grid.ofRows
private theorem box12898_11_gram87_run0_eq : (box12898_11_gram79_right.bind (run row12898Orientation.signs 1 0x8076)) = box12898_11_gram87_run0 := by decide +kernel

private theorem box12898_11_gram87_run : box12898_11_gram79_right.bind (run row12898Orientation.signs 1 0x8076) = box12898_11_gram87_run0 :=
  box12898_11_gram87_run0_eq

def box12898_11_gram87 : Tree 12 := .close 1 0x8076
private theorem box12898_11_gram87_checked : box12898_11_gram87.checkToFrom row12898Orientation.signs (fun _ => false) box12898_11_gram79_right = true :=
  Tree.checkToFrom_close_eq box12898_11_gram87_run (by decide +kernel)

def box12898_11_gram79 : Tree 12 := .split 1 0x6173 7 8 (143812449040586) box12898_11_gram80 box12898_11_gram87
private theorem box12898_11_gram79_checked : box12898_11_gram79.checkToFrom row12898Orientation.signs (fun _ => false) box12898_11_gram33_right = true :=
  Tree.checkToFrom_split_eq box12898_11_gram79_run box12898_11_gram79_left_eq box12898_11_gram79_right_eq box12898_11_gram80_checked box12898_11_gram87_checked

def box12898_11_gram33 : Tree 12 := .split 0 0x0 6 7 (71177256309250) box12898_11_gram34 box12898_11_gram79
theorem box12898_11_gram33_checked : box12898_11_gram33.checkToFrom row12898Orientation.signs (fun _ => false) box12898_11_gram1_right = true :=
  Tree.checkToFrom_split_eq box12898_11_gram33_run box12898_11_gram33_left_eq box12898_11_gram33_right_eq box12898_11_gram34_checked box12898_11_gram79_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
