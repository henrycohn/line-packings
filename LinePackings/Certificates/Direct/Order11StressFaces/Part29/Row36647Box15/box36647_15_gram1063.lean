module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box15.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box15.Bounds

/-! # Gram checks for row 36647 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box36647_15_gram1063_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1035_right.bind (run row36647Orientation.signs 3 0x429692767652))).map Grid.toRows)
private def box36647_15_gram1063_run0 : Option (Grid 11) := box36647_15_gram1063_run0Rows.map Grid.ofRows
private theorem box36647_15_gram1063_run0_eq : (box36647_15_gram1035_right.bind (run row36647Orientation.signs 3 0x429692767652)) = box36647_15_gram1063_run0 := by decide +kernel

private theorem box36647_15_gram1063_run : box36647_15_gram1035_right.bind (run row36647Orientation.signs 3 0x429692767652) = box36647_15_gram1063_run0 :=
  box36647_15_gram1063_run0_eq

private def box36647_15_gram1063_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram1063_run0 0 0 4 5 (53751889668118) false).map Grid.toRows)
private def box36647_15_gram1063_left : Option (Grid 11) := box36647_15_gram1063_leftRows.map Grid.ofRows
private theorem box36647_15_gram1063_left_eq : splitChild? row36647Orientation.signs box36647_15_gram1063_run0 0 0 4 5 (53751889668118) false = box36647_15_gram1063_left := by decide +kernel

private def box36647_15_gram1063_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram1063_run0 0 0 4 5 (53751889668118) true).map Grid.toRows)
private def box36647_15_gram1063_right : Option (Grid 11) := box36647_15_gram1063_rightRows.map Grid.ofRows
private theorem box36647_15_gram1063_right_eq : splitChild? row36647Orientation.signs box36647_15_gram1063_run0 0 0 4 5 (53751889668118) true = box36647_15_gram1063_right := by decide +kernel

private def box36647_15_gram1064_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1063_left.bind (run row36647Orientation.signs 1 0x4251))).map Grid.toRows)
private def box36647_15_gram1064_run0 : Option (Grid 11) := box36647_15_gram1064_run0Rows.map Grid.ofRows
private theorem box36647_15_gram1064_run0_eq : (box36647_15_gram1063_left.bind (run row36647Orientation.signs 1 0x4251)) = box36647_15_gram1064_run0 := by decide +kernel

private theorem box36647_15_gram1064_run : box36647_15_gram1063_left.bind (run row36647Orientation.signs 1 0x4251) = box36647_15_gram1064_run0 :=
  box36647_15_gram1064_run0_eq

private def box36647_15_gram1064_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram1064_run0 0 0 5 6 (151981013213558) false).map Grid.toRows)
private def box36647_15_gram1064_left : Option (Grid 11) := box36647_15_gram1064_leftRows.map Grid.ofRows
private theorem box36647_15_gram1064_left_eq : splitChild? row36647Orientation.signs box36647_15_gram1064_run0 0 0 5 6 (151981013213558) false = box36647_15_gram1064_left := by decide +kernel

private def box36647_15_gram1064_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram1064_run0 0 0 5 6 (151981013213558) true).map Grid.toRows)
private def box36647_15_gram1064_right : Option (Grid 11) := box36647_15_gram1064_rightRows.map Grid.ofRows
private theorem box36647_15_gram1064_right_eq : splitChild? row36647Orientation.signs box36647_15_gram1064_run0 0 0 5 6 (151981013213558) true = box36647_15_gram1064_right := by decide +kernel

private def box36647_15_gram1065_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1064_left.bind (run row36647Orientation.signs 5 0x2154426542a6a2656452))).map Grid.toRows)
private def box36647_15_gram1065_run0 : Option (Grid 11) := box36647_15_gram1065_run0Rows.map Grid.ofRows
private theorem box36647_15_gram1065_run0_eq : (box36647_15_gram1064_left.bind (run row36647Orientation.signs 5 0x2154426542a6a2656452)) = box36647_15_gram1065_run0 := by decide +kernel

private theorem box36647_15_gram1065_run : box36647_15_gram1064_left.bind (run row36647Orientation.signs 5 0x2154426542a6a2656452) = box36647_15_gram1065_run0 :=
  box36647_15_gram1065_run0_eq

private def box36647_15_gram1065_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram1065_run0 0 0 4 5 (29194608781758) false).map Grid.toRows)
private def box36647_15_gram1065_left : Option (Grid 11) := box36647_15_gram1065_leftRows.map Grid.ofRows
private theorem box36647_15_gram1065_left_eq : splitChild? row36647Orientation.signs box36647_15_gram1065_run0 0 0 4 5 (29194608781758) false = box36647_15_gram1065_left := by decide +kernel

private def box36647_15_gram1065_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram1065_run0 0 0 4 5 (29194608781758) true).map Grid.toRows)
private def box36647_15_gram1065_right : Option (Grid 11) := box36647_15_gram1065_rightRows.map Grid.ofRows
private theorem box36647_15_gram1065_right_eq : splitChild? row36647Orientation.signs box36647_15_gram1065_run0 0 0 4 5 (29194608781758) true = box36647_15_gram1065_right := by decide +kernel

private def box36647_15_gram1066_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1065_left.bind (run row36647Orientation.signs 8 0x65424210406560545062605250616041408180618164605286a1506181648194619498649164615221a686a5a26542656194856491546452615265424251))).map Grid.toRows)
private def box36647_15_gram1066_run0 : Option (Grid 11) := box36647_15_gram1066_run0Rows.map Grid.ofRows
private theorem box36647_15_gram1066_run0_eq : (box36647_15_gram1065_left.bind (run row36647Orientation.signs 8 0x65424210406560545062605250616041408180618164605286a1506181648194619498649164615221a686a5a26542656194856491546452615265424251)) = box36647_15_gram1066_run0 := by decide +kernel

private def box36647_15_gram1066_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1066_run0.bind (run row36647Orientation.signs 8 0x65424210406560545062605250616041408180618164605286a1506181648194619498649164615221a686a5a265))).map Grid.toRows)
private def box36647_15_gram1066_run8 : Option (Grid 11) := box36647_15_gram1066_run8Rows.map Grid.ofRows
private theorem box36647_15_gram1066_run8_eq : (box36647_15_gram1066_run0.bind (run row36647Orientation.signs 8 0x65424210406560545062605250616041408180618164605286a1506181648194619498649164615221a686a5a265)) = box36647_15_gram1066_run8 := by decide +kernel

private def box36647_15_gram1066_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1066_run8.bind (run row36647Orientation.signs 8 0x65424210406560545062605250616041408180618164605286a150618164))).map Grid.toRows)
private def box36647_15_gram1066_run16 : Option (Grid 11) := box36647_15_gram1066_run16Rows.map Grid.ofRows
private theorem box36647_15_gram1066_run16_eq : (box36647_15_gram1066_run8.bind (run row36647Orientation.signs 8 0x65424210406560545062605250616041408180618164605286a150618164)) = box36647_15_gram1066_run16 := by decide +kernel

private def box36647_15_gram1066_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1066_run16.bind (run row36647Orientation.signs 7 0x6542421040656054506260525061))).map Grid.toRows)
private def box36647_15_gram1066_run24 : Option (Grid 11) := box36647_15_gram1066_run24Rows.map Grid.ofRows
private theorem box36647_15_gram1066_run24_eq : (box36647_15_gram1066_run16.bind (run row36647Orientation.signs 7 0x6542421040656054506260525061)) = box36647_15_gram1066_run24 := by decide +kernel

private theorem box36647_15_gram1066_run : box36647_15_gram1065_left.bind (run row36647Orientation.signs 31 0x65424210406560545062605250616041408180618164605286a1506181648194619498649164615221a686a5a26542656194856491546452615265424251) = box36647_15_gram1066_run24 :=
  run_from_eq row36647Orientation.signs 8 23 0x65424210406560545062605250616041408180618164605286a1506181648194619498649164615221a686a5a26542656194856491546452615265424251 box36647_15_gram1066_run0_eq (run_from_eq row36647Orientation.signs 8 15 0x65424210406560545062605250616041408180618164605286a1506181648194619498649164615221a686a5a265 box36647_15_gram1066_run8_eq (run_from_eq row36647Orientation.signs 8 7 0x65424210406560545062605250616041408180618164605286a150618164 box36647_15_gram1066_run16_eq (box36647_15_gram1066_run24_eq)))

def box36647_15_gram1066 : Tree 11 := .close 31 0x65424210406560545062605250616041408180618164605286a1506181648194619498649164615221a686a5a26542656194856491546452615265424251
private theorem box36647_15_gram1066_checked : box36647_15_gram1066.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram1065_left = true :=
  Tree.checkToFrom_close_eq box36647_15_gram1066_run (by decide +kernel)

private def box36647_15_gram1067_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1065_right.bind (run row36647Orientation.signs 2 0x65424251))).map Grid.toRows)
private def box36647_15_gram1067_run0 : Option (Grid 11) := box36647_15_gram1067_run0Rows.map Grid.ofRows
private theorem box36647_15_gram1067_run0_eq : (box36647_15_gram1065_right.bind (run row36647Orientation.signs 2 0x65424251)) = box36647_15_gram1067_run0 := by decide +kernel

private theorem box36647_15_gram1067_run : box36647_15_gram1065_right.bind (run row36647Orientation.signs 2 0x65424251) = box36647_15_gram1067_run0 :=
  box36647_15_gram1067_run0_eq

def box36647_15_gram1067 : Tree 11 := .close 2 0x65424251
private theorem box36647_15_gram1067_checked : box36647_15_gram1067.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram1065_right = true :=
  Tree.checkToFrom_close_eq box36647_15_gram1067_run (by decide +kernel)

def box36647_15_gram1065 : Tree 11 := .split 5 0x2154426542a6a2656452 4 5 (29194608781758) box36647_15_gram1066 box36647_15_gram1067
private theorem box36647_15_gram1065_checked : box36647_15_gram1065.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram1064_left = true :=
  Tree.checkToFrom_split_eq box36647_15_gram1065_run box36647_15_gram1065_left_eq box36647_15_gram1065_right_eq box36647_15_gram1066_checked box36647_15_gram1067_checked

private def box36647_15_gram1068_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1064_right.bind (run row36647Orientation.signs 8 0x21505062605250626052506260525062))).map Grid.toRows)
private def box36647_15_gram1068_run0 : Option (Grid 11) := box36647_15_gram1068_run0Rows.map Grid.ofRows
private theorem box36647_15_gram1068_run0_eq : (box36647_15_gram1064_right.bind (run row36647Orientation.signs 8 0x21505062605250626052506260525062)) = box36647_15_gram1068_run0 := by decide +kernel

private theorem box36647_15_gram1068_run : box36647_15_gram1064_right.bind (run row36647Orientation.signs 8 0x21505062605250626052506260525062) = box36647_15_gram1068_run0 :=
  box36647_15_gram1068_run0_eq

private def box36647_15_gram1068_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram1068_run0 0 0 4 6 (-63501764174772) false).map Grid.toRows)
private def box36647_15_gram1068_left : Option (Grid 11) := box36647_15_gram1068_leftRows.map Grid.ofRows
private theorem box36647_15_gram1068_left_eq : splitChild? row36647Orientation.signs box36647_15_gram1068_run0 0 0 4 6 (-63501764174772) false = box36647_15_gram1068_left := by decide +kernel

private def box36647_15_gram1068_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram1068_run0 0 0 4 6 (-63501764174772) true).map Grid.toRows)
private def box36647_15_gram1068_right : Option (Grid 11) := box36647_15_gram1068_rightRows.map Grid.ofRows
private theorem box36647_15_gram1068_right_eq : splitChild? row36647Orientation.signs box36647_15_gram1068_run0 0 0 4 6 (-63501764174772) true = box36647_15_gram1068_right := by decide +kernel

private def box36647_15_gram1069_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1068_left.bind (run row36647Orientation.signs 1 0x9564))).map Grid.toRows)
private def box36647_15_gram1069_run0 : Option (Grid 11) := box36647_15_gram1069_run0Rows.map Grid.ofRows
private theorem box36647_15_gram1069_run0_eq : (box36647_15_gram1068_left.bind (run row36647Orientation.signs 1 0x9564)) = box36647_15_gram1069_run0 := by decide +kernel

private theorem box36647_15_gram1069_run : box36647_15_gram1068_left.bind (run row36647Orientation.signs 1 0x9564) = box36647_15_gram1069_run0 :=
  box36647_15_gram1069_run0_eq

private def box36647_15_gram1069_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram1069_run0 0 0 4 5 (29194608781758) false).map Grid.toRows)
private def box36647_15_gram1069_left : Option (Grid 11) := box36647_15_gram1069_leftRows.map Grid.ofRows
private theorem box36647_15_gram1069_left_eq : splitChild? row36647Orientation.signs box36647_15_gram1069_run0 0 0 4 5 (29194608781758) false = box36647_15_gram1069_left := by decide +kernel

private def box36647_15_gram1069_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram1069_run0 0 0 4 5 (29194608781758) true).map Grid.toRows)
private def box36647_15_gram1069_right : Option (Grid 11) := box36647_15_gram1069_rightRows.map Grid.ofRows
private theorem box36647_15_gram1069_right_eq : splitChild? row36647Orientation.signs box36647_15_gram1069_run0 0 0 4 5 (29194608781758) true = box36647_15_gram1069_right := by decide +kernel

private def box36647_15_gram1070_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1069_left.bind (run row36647Orientation.signs 8 0x916491546154546264526152654242652154654242654251))).map Grid.toRows)
private def box36647_15_gram1070_run0 : Option (Grid 11) := box36647_15_gram1070_run0Rows.map Grid.ofRows
private theorem box36647_15_gram1070_run0_eq : (box36647_15_gram1069_left.bind (run row36647Orientation.signs 8 0x916491546154546264526152654242652154654242654251)) = box36647_15_gram1070_run0 := by decide +kernel

private def box36647_15_gram1070_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1070_run0.bind (run row36647Orientation.signs 4 0x9164915461545462))).map Grid.toRows)
private def box36647_15_gram1070_run8 : Option (Grid 11) := box36647_15_gram1070_run8Rows.map Grid.ofRows
private theorem box36647_15_gram1070_run8_eq : (box36647_15_gram1070_run0.bind (run row36647Orientation.signs 4 0x9164915461545462)) = box36647_15_gram1070_run8 := by decide +kernel

private theorem box36647_15_gram1070_run : box36647_15_gram1069_left.bind (run row36647Orientation.signs 12 0x916491546154546264526152654242652154654242654251) = box36647_15_gram1070_run8 :=
  run_from_eq row36647Orientation.signs 8 4 0x916491546154546264526152654242652154654242654251 box36647_15_gram1070_run0_eq (box36647_15_gram1070_run8_eq)

def box36647_15_gram1070 : Tree 11 := .close 12 0x916491546154546264526152654242652154654242654251
private theorem box36647_15_gram1070_checked : box36647_15_gram1070.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram1069_left = true :=
  Tree.checkToFrom_close_eq box36647_15_gram1070_run (by decide +kernel)

private def box36647_15_gram1071_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1069_right.bind (run row36647Orientation.signs 8 0x76527642654242514296927621a57495a26595649254765265424251))).map Grid.toRows)
private def box36647_15_gram1071_run0 : Option (Grid 11) := box36647_15_gram1071_run0Rows.map Grid.ofRows
private theorem box36647_15_gram1071_run0_eq : (box36647_15_gram1069_right.bind (run row36647Orientation.signs 8 0x76527642654242514296927621a57495a26595649254765265424251)) = box36647_15_gram1071_run0 := by decide +kernel

private def box36647_15_gram1071_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1071_run0.bind (run row36647Orientation.signs 6 0x765276426542425142969276))).map Grid.toRows)
private def box36647_15_gram1071_run8 : Option (Grid 11) := box36647_15_gram1071_run8Rows.map Grid.ofRows
private theorem box36647_15_gram1071_run8_eq : (box36647_15_gram1071_run0.bind (run row36647Orientation.signs 6 0x765276426542425142969276)) = box36647_15_gram1071_run8 := by decide +kernel

private theorem box36647_15_gram1071_run : box36647_15_gram1069_right.bind (run row36647Orientation.signs 14 0x76527642654242514296927621a57495a26595649254765265424251) = box36647_15_gram1071_run8 :=
  run_from_eq row36647Orientation.signs 8 6 0x76527642654242514296927621a57495a26595649254765265424251 box36647_15_gram1071_run0_eq (box36647_15_gram1071_run8_eq)

def box36647_15_gram1071 : Tree 11 := .close 14 0x76527642654242514296927621a57495a26595649254765265424251
private theorem box36647_15_gram1071_checked : box36647_15_gram1071.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram1069_right = true :=
  Tree.checkToFrom_close_eq box36647_15_gram1071_run (by decide +kernel)

def box36647_15_gram1069 : Tree 11 := .split 1 0x9564 4 5 (29194608781758) box36647_15_gram1070 box36647_15_gram1071
private theorem box36647_15_gram1069_checked : box36647_15_gram1069.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram1068_left = true :=
  Tree.checkToFrom_split_eq box36647_15_gram1069_run box36647_15_gram1069_left_eq box36647_15_gram1069_right_eq box36647_15_gram1070_checked box36647_15_gram1071_checked

private def box36647_15_gram1072_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1068_right.bind (run row36647Orientation.signs 8 0x425121a5a265426554626542429692767652))).map Grid.toRows)
private def box36647_15_gram1072_run0 : Option (Grid 11) := box36647_15_gram1072_run0Rows.map Grid.ofRows
private theorem box36647_15_gram1072_run0_eq : (box36647_15_gram1068_right.bind (run row36647Orientation.signs 8 0x425121a5a265426554626542429692767652)) = box36647_15_gram1072_run0 := by decide +kernel

private def box36647_15_gram1072_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1072_run0.bind (run row36647Orientation.signs 1 0x4251))).map Grid.toRows)
private def box36647_15_gram1072_run8 : Option (Grid 11) := box36647_15_gram1072_run8Rows.map Grid.ofRows
private theorem box36647_15_gram1072_run8_eq : (box36647_15_gram1072_run0.bind (run row36647Orientation.signs 1 0x4251)) = box36647_15_gram1072_run8 := by decide +kernel

private theorem box36647_15_gram1072_run : box36647_15_gram1068_right.bind (run row36647Orientation.signs 9 0x425121a5a265426554626542429692767652) = box36647_15_gram1072_run8 :=
  run_from_eq row36647Orientation.signs 8 1 0x425121a5a265426554626542429692767652 box36647_15_gram1072_run0_eq (box36647_15_gram1072_run8_eq)

def box36647_15_gram1072 : Tree 11 := .close 9 0x425121a5a265426554626542429692767652
private theorem box36647_15_gram1072_checked : box36647_15_gram1072.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram1068_right = true :=
  Tree.checkToFrom_close_eq box36647_15_gram1072_run (by decide +kernel)

def box36647_15_gram1068 : Tree 11 := .split 8 0x21505062605250626052506260525062 4 6 (-63501764174772) box36647_15_gram1069 box36647_15_gram1072
private theorem box36647_15_gram1068_checked : box36647_15_gram1068.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram1064_right = true :=
  Tree.checkToFrom_split_eq box36647_15_gram1068_run box36647_15_gram1068_left_eq box36647_15_gram1068_right_eq box36647_15_gram1069_checked box36647_15_gram1072_checked

def box36647_15_gram1064 : Tree 11 := .split 1 0x4251 5 6 (151981013213558) box36647_15_gram1065 box36647_15_gram1068
private theorem box36647_15_gram1064_checked : box36647_15_gram1064.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram1063_left = true :=
  Tree.checkToFrom_split_eq box36647_15_gram1064_run box36647_15_gram1064_left_eq box36647_15_gram1064_right_eq box36647_15_gram1065_checked box36647_15_gram1068_checked

private def box36647_15_gram1073_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1063_right.bind (run row36647Orientation.signs 1 0x4251))).map Grid.toRows)
private def box36647_15_gram1073_run0 : Option (Grid 11) := box36647_15_gram1073_run0Rows.map Grid.ofRows
private theorem box36647_15_gram1073_run0_eq : (box36647_15_gram1063_right.bind (run row36647Orientation.signs 1 0x4251)) = box36647_15_gram1073_run0 := by decide +kernel

private theorem box36647_15_gram1073_run : box36647_15_gram1063_right.bind (run row36647Orientation.signs 1 0x4251) = box36647_15_gram1073_run0 :=
  box36647_15_gram1073_run0_eq

private def box36647_15_gram1073_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram1073_run0 0 0 4 6 (-53751889668118) false).map Grid.toRows)
private def box36647_15_gram1073_left : Option (Grid 11) := box36647_15_gram1073_leftRows.map Grid.ofRows
private theorem box36647_15_gram1073_left_eq : splitChild? row36647Orientation.signs box36647_15_gram1073_run0 0 0 4 6 (-53751889668118) false = box36647_15_gram1073_left := by decide +kernel

private def box36647_15_gram1073_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram1073_run0 0 0 4 6 (-53751889668118) true).map Grid.toRows)
private def box36647_15_gram1073_right : Option (Grid 11) := box36647_15_gram1073_rightRows.map Grid.ofRows
private theorem box36647_15_gram1073_right_eq : splitChild? row36647Orientation.signs box36647_15_gram1073_run0 0 0 4 6 (-53751889668118) true = box36647_15_gram1073_right := by decide +kernel

private theorem box36647_15_gram1074_run : box36647_15_gram1073_left.bind (run row36647Orientation.signs 0 0x0) = box36647_15_gram1073_left :=
  run_from_zero row36647Orientation.signs 0 box36647_15_gram1073_left

private def box36647_15_gram1074_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram1073_left 0 0 5 6 (151981013213558) false).map Grid.toRows)
private def box36647_15_gram1074_left : Option (Grid 11) := box36647_15_gram1074_leftRows.map Grid.ofRows
private theorem box36647_15_gram1074_left_eq : splitChild? row36647Orientation.signs box36647_15_gram1073_left 0 0 5 6 (151981013213558) false = box36647_15_gram1074_left := by decide +kernel

private def box36647_15_gram1074_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram1073_left 0 0 5 6 (151981013213558) true).map Grid.toRows)
private def box36647_15_gram1074_right : Option (Grid 11) := box36647_15_gram1074_rightRows.map Grid.ofRows
private theorem box36647_15_gram1074_right_eq : splitChild? row36647Orientation.signs box36647_15_gram1073_left 0 0 5 6 (151981013213558) true = box36647_15_gram1074_right := by decide +kernel

private def box36647_15_gram1075_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1074_left.bind (run row36647Orientation.signs 5 0x4265645242a6a465a265))).map Grid.toRows)
private def box36647_15_gram1075_run0 : Option (Grid 11) := box36647_15_gram1075_run0Rows.map Grid.ofRows
private theorem box36647_15_gram1075_run0_eq : (box36647_15_gram1074_left.bind (run row36647Orientation.signs 5 0x4265645242a6a465a265)) = box36647_15_gram1075_run0 := by decide +kernel

private theorem box36647_15_gram1075_run : box36647_15_gram1074_left.bind (run row36647Orientation.signs 5 0x4265645242a6a465a265) = box36647_15_gram1075_run0 :=
  box36647_15_gram1075_run0_eq

private def box36647_15_gram1075_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram1075_run0 0 0 4 5 (78309170554478) false).map Grid.toRows)
private def box36647_15_gram1075_left : Option (Grid 11) := box36647_15_gram1075_leftRows.map Grid.ofRows
private theorem box36647_15_gram1075_left_eq : splitChild? row36647Orientation.signs box36647_15_gram1075_run0 0 0 4 5 (78309170554478) false = box36647_15_gram1075_left := by decide +kernel

private def box36647_15_gram1075_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram1075_run0 0 0 4 5 (78309170554478) true).map Grid.toRows)
private def box36647_15_gram1075_right : Option (Grid 11) := box36647_15_gram1075_rightRows.map Grid.ofRows
private theorem box36647_15_gram1075_right_eq : splitChild? row36647Orientation.signs box36647_15_gram1075_run0 0 0 4 5 (78309170554478) true = box36647_15_gram1075_right := by decide +kernel

private def box36647_15_gram1076_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1075_left.bind (run row36647Orientation.signs 2 0x65424251))).map Grid.toRows)
private def box36647_15_gram1076_run0 : Option (Grid 11) := box36647_15_gram1076_run0Rows.map Grid.ofRows
private theorem box36647_15_gram1076_run0_eq : (box36647_15_gram1075_left.bind (run row36647Orientation.signs 2 0x65424251)) = box36647_15_gram1076_run0 := by decide +kernel

private theorem box36647_15_gram1076_run : box36647_15_gram1075_left.bind (run row36647Orientation.signs 2 0x65424251) = box36647_15_gram1076_run0 :=
  box36647_15_gram1076_run0_eq

def box36647_15_gram1076 : Tree 11 := .close 2 0x65424251
private theorem box36647_15_gram1076_checked : box36647_15_gram1076.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram1075_left = true :=
  Tree.checkToFrom_close_eq box36647_15_gram1076_run (by decide +kernel)

private def box36647_15_gram1077_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1075_right.bind (run row36647Orientation.signs 6 0x425121a5a265426565424251))).map Grid.toRows)
private def box36647_15_gram1077_run0 : Option (Grid 11) := box36647_15_gram1077_run0Rows.map Grid.ofRows
private theorem box36647_15_gram1077_run0_eq : (box36647_15_gram1075_right.bind (run row36647Orientation.signs 6 0x425121a5a265426565424251)) = box36647_15_gram1077_run0 := by decide +kernel

private theorem box36647_15_gram1077_run : box36647_15_gram1075_right.bind (run row36647Orientation.signs 6 0x425121a5a265426565424251) = box36647_15_gram1077_run0 :=
  box36647_15_gram1077_run0_eq

def box36647_15_gram1077 : Tree 11 := .close 6 0x425121a5a265426565424251
private theorem box36647_15_gram1077_checked : box36647_15_gram1077.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram1075_right = true :=
  Tree.checkToFrom_close_eq box36647_15_gram1077_run (by decide +kernel)

def box36647_15_gram1075 : Tree 11 := .split 5 0x4265645242a6a465a265 4 5 (78309170554478) box36647_15_gram1076 box36647_15_gram1077
private theorem box36647_15_gram1075_checked : box36647_15_gram1075.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram1074_left = true :=
  Tree.checkToFrom_split_eq box36647_15_gram1075_run box36647_15_gram1075_left_eq box36647_15_gram1075_right_eq box36647_15_gram1076_checked box36647_15_gram1077_checked

private def box36647_15_gram1078_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1074_right.bind (run row36647Orientation.signs 8 0x2150506260525062605250626052927650627652))).map Grid.toRows)
private def box36647_15_gram1078_run0 : Option (Grid 11) := box36647_15_gram1078_run0Rows.map Grid.ofRows
private theorem box36647_15_gram1078_run0_eq : (box36647_15_gram1074_right.bind (run row36647Orientation.signs 8 0x2150506260525062605250626052927650627652)) = box36647_15_gram1078_run0 := by decide +kernel

private def box36647_15_gram1078_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1078_run0.bind (run row36647Orientation.signs 2 0x21505062))).map Grid.toRows)
private def box36647_15_gram1078_run8 : Option (Grid 11) := box36647_15_gram1078_run8Rows.map Grid.ofRows
private theorem box36647_15_gram1078_run8_eq : (box36647_15_gram1078_run0.bind (run row36647Orientation.signs 2 0x21505062)) = box36647_15_gram1078_run8 := by decide +kernel

private theorem box36647_15_gram1078_run : box36647_15_gram1074_right.bind (run row36647Orientation.signs 10 0x2150506260525062605250626052927650627652) = box36647_15_gram1078_run8 :=
  run_from_eq row36647Orientation.signs 8 2 0x2150506260525062605250626052927650627652 box36647_15_gram1078_run0_eq (box36647_15_gram1078_run8_eq)

private def box36647_15_gram1078_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram1078_run8 0 0 4 5 (78309170554478) false).map Grid.toRows)
private def box36647_15_gram1078_left : Option (Grid 11) := box36647_15_gram1078_leftRows.map Grid.ofRows
private theorem box36647_15_gram1078_left_eq : splitChild? row36647Orientation.signs box36647_15_gram1078_run8 0 0 4 5 (78309170554478) false = box36647_15_gram1078_left := by decide +kernel

private def box36647_15_gram1078_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram1078_run8 0 0 4 5 (78309170554478) true).map Grid.toRows)
private def box36647_15_gram1078_right : Option (Grid 11) := box36647_15_gram1078_rightRows.map Grid.ofRows
private theorem box36647_15_gram1078_right_eq : splitChild? row36647Orientation.signs box36647_15_gram1078_run8 0 0 4 5 (78309170554478) true = box36647_15_gram1078_right := by decide +kernel

private def box36647_15_gram1079_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1078_left.bind (run row36647Orientation.signs 8 0x427672646472746276526542429692544297956474624251))).map Grid.toRows)
private def box36647_15_gram1079_run0 : Option (Grid 11) := box36647_15_gram1079_run0Rows.map Grid.ofRows
private theorem box36647_15_gram1079_run0_eq : (box36647_15_gram1078_left.bind (run row36647Orientation.signs 8 0x427672646472746276526542429692544297956474624251)) = box36647_15_gram1079_run0 := by decide +kernel

private def box36647_15_gram1079_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1079_run0.bind (run row36647Orientation.signs 4 0x4276726464727462))).map Grid.toRows)
private def box36647_15_gram1079_run8 : Option (Grid 11) := box36647_15_gram1079_run8Rows.map Grid.ofRows
private theorem box36647_15_gram1079_run8_eq : (box36647_15_gram1079_run0.bind (run row36647Orientation.signs 4 0x4276726464727462)) = box36647_15_gram1079_run8 := by decide +kernel

private theorem box36647_15_gram1079_run : box36647_15_gram1078_left.bind (run row36647Orientation.signs 12 0x427672646472746276526542429692544297956474624251) = box36647_15_gram1079_run8 :=
  run_from_eq row36647Orientation.signs 8 4 0x427672646472746276526542429692544297956474624251 box36647_15_gram1079_run0_eq (box36647_15_gram1079_run8_eq)

def box36647_15_gram1079 : Tree 11 := .close 12 0x427672646472746276526542429692544297956474624251
private theorem box36647_15_gram1079_checked : box36647_15_gram1079.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram1078_left = true :=
  Tree.checkToFrom_close_eq box36647_15_gram1079_run (by decide +kernel)

private def box36647_15_gram1080_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1078_right.bind (run row36647Orientation.signs 7 0x4297746242977462429774624251))).map Grid.toRows)
private def box36647_15_gram1080_run0 : Option (Grid 11) := box36647_15_gram1080_run0Rows.map Grid.ofRows
private theorem box36647_15_gram1080_run0_eq : (box36647_15_gram1078_right.bind (run row36647Orientation.signs 7 0x4297746242977462429774624251)) = box36647_15_gram1080_run0 := by decide +kernel

private theorem box36647_15_gram1080_run : box36647_15_gram1078_right.bind (run row36647Orientation.signs 7 0x4297746242977462429774624251) = box36647_15_gram1080_run0 :=
  box36647_15_gram1080_run0_eq

private def box36647_15_gram1080_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram1080_run0 0 0 4 6 (-78309170554478) false).map Grid.toRows)
private def box36647_15_gram1080_left : Option (Grid 11) := box36647_15_gram1080_leftRows.map Grid.ofRows
private theorem box36647_15_gram1080_left_eq : splitChild? row36647Orientation.signs box36647_15_gram1080_run0 0 0 4 6 (-78309170554478) false = box36647_15_gram1080_left := by decide +kernel

private def box36647_15_gram1080_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram1080_run0 0 0 4 6 (-78309170554478) true).map Grid.toRows)
private def box36647_15_gram1080_right : Option (Grid 11) := box36647_15_gram1080_rightRows.map Grid.ofRows
private theorem box36647_15_gram1080_right_eq : splitChild? row36647Orientation.signs box36647_15_gram1080_run0 0 0 4 6 (-78309170554478) true = box36647_15_gram1080_right := by decide +kernel

private def box36647_15_gram1081_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1080_left.bind (run row36647Orientation.signs 3 0x764242767694))).map Grid.toRows)
private def box36647_15_gram1081_run0 : Option (Grid 11) := box36647_15_gram1081_run0Rows.map Grid.ofRows
private theorem box36647_15_gram1081_run0_eq : (box36647_15_gram1080_left.bind (run row36647Orientation.signs 3 0x764242767694)) = box36647_15_gram1081_run0 := by decide +kernel

private theorem box36647_15_gram1081_run : box36647_15_gram1080_left.bind (run row36647Orientation.signs 3 0x764242767694) = box36647_15_gram1081_run0 :=
  box36647_15_gram1081_run0_eq

def box36647_15_gram1081 : Tree 11 := .close 3 0x764242767694
private theorem box36647_15_gram1081_checked : box36647_15_gram1081.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram1080_left = true :=
  Tree.checkToFrom_close_eq box36647_15_gram1081_run (by decide +kernel)

private def box36647_15_gram1082_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1080_right.bind (run row36647Orientation.signs 6 0x769464727462765276426542))).map Grid.toRows)
private def box36647_15_gram1082_run0 : Option (Grid 11) := box36647_15_gram1082_run0Rows.map Grid.ofRows
private theorem box36647_15_gram1082_run0_eq : (box36647_15_gram1080_right.bind (run row36647Orientation.signs 6 0x769464727462765276426542)) = box36647_15_gram1082_run0 := by decide +kernel

private theorem box36647_15_gram1082_run : box36647_15_gram1080_right.bind (run row36647Orientation.signs 6 0x769464727462765276426542) = box36647_15_gram1082_run0 :=
  box36647_15_gram1082_run0_eq

def box36647_15_gram1082 : Tree 11 := .close 6 0x769464727462765276426542
private theorem box36647_15_gram1082_checked : box36647_15_gram1082.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram1080_right = true :=
  Tree.checkToFrom_close_eq box36647_15_gram1082_run (by decide +kernel)

def box36647_15_gram1080 : Tree 11 := .split 7 0x4297746242977462429774624251 4 6 (-78309170554478) box36647_15_gram1081 box36647_15_gram1082
private theorem box36647_15_gram1080_checked : box36647_15_gram1080.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram1078_right = true :=
  Tree.checkToFrom_split_eq box36647_15_gram1080_run box36647_15_gram1080_left_eq box36647_15_gram1080_right_eq box36647_15_gram1081_checked box36647_15_gram1082_checked

def box36647_15_gram1078 : Tree 11 := .split 10 0x2150506260525062605250626052927650627652 4 5 (78309170554478) box36647_15_gram1079 box36647_15_gram1080
private theorem box36647_15_gram1078_checked : box36647_15_gram1078.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram1074_right = true :=
  Tree.checkToFrom_split_eq box36647_15_gram1078_run box36647_15_gram1078_left_eq box36647_15_gram1078_right_eq box36647_15_gram1079_checked box36647_15_gram1080_checked

def box36647_15_gram1074 : Tree 11 := .split 0 0x0 5 6 (151981013213558) box36647_15_gram1075 box36647_15_gram1078
private theorem box36647_15_gram1074_checked : box36647_15_gram1074.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram1073_left = true :=
  Tree.checkToFrom_split_eq box36647_15_gram1074_run box36647_15_gram1074_left_eq box36647_15_gram1074_right_eq box36647_15_gram1075_checked box36647_15_gram1078_checked

private def box36647_15_gram1083_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1073_right.bind (run row36647Orientation.signs 8 0x76527642654242514296927621a5a2657652645265424296))).map Grid.toRows)
private def box36647_15_gram1083_run0 : Option (Grid 11) := box36647_15_gram1083_run0Rows.map Grid.ofRows
private theorem box36647_15_gram1083_run0_eq : (box36647_15_gram1073_right.bind (run row36647Orientation.signs 8 0x76527642654242514296927621a5a2657652645265424296)) = box36647_15_gram1083_run0 := by decide +kernel

private def box36647_15_gram1083_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1083_run0.bind (run row36647Orientation.signs 4 0x7652764265424251))).map Grid.toRows)
private def box36647_15_gram1083_run8 : Option (Grid 11) := box36647_15_gram1083_run8Rows.map Grid.ofRows
private theorem box36647_15_gram1083_run8_eq : (box36647_15_gram1083_run0.bind (run row36647Orientation.signs 4 0x7652764265424251)) = box36647_15_gram1083_run8 := by decide +kernel

private theorem box36647_15_gram1083_run : box36647_15_gram1073_right.bind (run row36647Orientation.signs 12 0x76527642654242514296927621a5a2657652645265424296) = box36647_15_gram1083_run8 :=
  run_from_eq row36647Orientation.signs 8 4 0x76527642654242514296927621a5a2657652645265424296 box36647_15_gram1083_run0_eq (box36647_15_gram1083_run8_eq)

def box36647_15_gram1083 : Tree 11 := .close 12 0x76527642654242514296927621a5a2657652645265424296
private theorem box36647_15_gram1083_checked : box36647_15_gram1083.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram1073_right = true :=
  Tree.checkToFrom_close_eq box36647_15_gram1083_run (by decide +kernel)

def box36647_15_gram1073 : Tree 11 := .split 1 0x4251 4 6 (-53751889668118) box36647_15_gram1074 box36647_15_gram1083
private theorem box36647_15_gram1073_checked : box36647_15_gram1073.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram1063_right = true :=
  Tree.checkToFrom_split_eq box36647_15_gram1073_run box36647_15_gram1073_left_eq box36647_15_gram1073_right_eq box36647_15_gram1074_checked box36647_15_gram1083_checked

def box36647_15_gram1063 : Tree 11 := .split 3 0x429692767652 4 5 (53751889668118) box36647_15_gram1064 box36647_15_gram1073
theorem box36647_15_gram1063_checked : box36647_15_gram1063.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram1035_right = true :=
  Tree.checkToFrom_split_eq box36647_15_gram1063_run box36647_15_gram1063_left_eq box36647_15_gram1063_right_eq box36647_15_gram1064_checked box36647_15_gram1073_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
