module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box31.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box31.Bounds

/-! # Gram checks for row 12112 on coherence interval 31

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_31_gram1229_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram1039_right.bind (run row12112Orientation.signs 17 0x21304210321021303210213032102130321021303210613021303210603272302130))).map Grid.toRows)
private def box12112_31_gram1229_run0 : Option (Grid 12) := box12112_31_gram1229_run0Rows.map Grid.ofRows
private theorem box12112_31_gram1229_run0_eq : (box12112_31_gram1039_right.bind (run row12112Orientation.signs 17 0x21304210321021303210213032102130321021303210613021303210603272302130)) = box12112_31_gram1229_run0 := by decide +kernel

private theorem box12112_31_gram1229_run : box12112_31_gram1039_right.bind (run row12112Orientation.signs 17 0x21304210321021303210213032102130321021303210613021303210603272302130) = box12112_31_gram1229_run0 :=
  box12112_31_gram1229_run0_eq

private def box12112_31_gram1229_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram1229_run0 0 0 3 6 (69102182796533) false).map Grid.toRows)
private def box12112_31_gram1229_left : Option (Grid 12) := box12112_31_gram1229_leftRows.map Grid.ofRows
private theorem box12112_31_gram1229_left_eq : splitChild? row12112Orientation.signs box12112_31_gram1229_run0 0 0 3 6 (69102182796533) false = box12112_31_gram1229_left := by decide +kernel

private def box12112_31_gram1229_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram1229_run0 0 0 3 6 (69102182796533) true).map Grid.toRows)
private def box12112_31_gram1229_right : Option (Grid 12) := box12112_31_gram1229_rightRows.map Grid.ofRows
private theorem box12112_31_gram1229_right_eq : splitChild? row12112Orientation.signs box12112_31_gram1229_run0 0 0 3 6 (69102182796533) true = box12112_31_gram1229_right := by decide +kernel

private def box12112_31_gram1230_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram1229_left.bind (run row12112Orientation.signs 1 0x8673))).map Grid.toRows)
private def box12112_31_gram1230_run0 : Option (Grid 12) := box12112_31_gram1230_run0Rows.map Grid.ofRows
private theorem box12112_31_gram1230_run0_eq : (box12112_31_gram1229_left.bind (run row12112Orientation.signs 1 0x8673)) = box12112_31_gram1230_run0 := by decide +kernel

private theorem box12112_31_gram1230_run : box12112_31_gram1229_left.bind (run row12112Orientation.signs 1 0x8673) = box12112_31_gram1230_run0 :=
  box12112_31_gram1230_run0_eq

private def box12112_31_gram1230_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram1230_run0 0 0 2 8 (-75244292508353) false).map Grid.toRows)
private def box12112_31_gram1230_left : Option (Grid 12) := box12112_31_gram1230_leftRows.map Grid.ofRows
private theorem box12112_31_gram1230_left_eq : splitChild? row12112Orientation.signs box12112_31_gram1230_run0 0 0 2 8 (-75244292508353) false = box12112_31_gram1230_left := by decide +kernel

private def box12112_31_gram1230_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram1230_run0 0 0 2 8 (-75244292508353) true).map Grid.toRows)
private def box12112_31_gram1230_right : Option (Grid 12) := box12112_31_gram1230_rightRows.map Grid.ofRows
private theorem box12112_31_gram1230_right_eq : splitChild? row12112Orientation.signs box12112_31_gram1230_run0 0 0 2 8 (-75244292508353) true = box12112_31_gram1230_right := by decide +kernel

private def box12112_31_gram1231_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram1230_left.bind (run row12112Orientation.signs 2 0x72836582))).map Grid.toRows)
private def box12112_31_gram1231_run0 : Option (Grid 12) := box12112_31_gram1231_run0Rows.map Grid.ofRows
private theorem box12112_31_gram1231_run0_eq : (box12112_31_gram1230_left.bind (run row12112Orientation.signs 2 0x72836582)) = box12112_31_gram1231_run0 := by decide +kernel

private theorem box12112_31_gram1231_run : box12112_31_gram1230_left.bind (run row12112Orientation.signs 2 0x72836582) = box12112_31_gram1231_run0 :=
  box12112_31_gram1231_run0_eq

private def box12112_31_gram1231_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram1231_run0 0 0 3 6 (45669403654382) false).map Grid.toRows)
private def box12112_31_gram1231_left : Option (Grid 12) := box12112_31_gram1231_leftRows.map Grid.ofRows
private theorem box12112_31_gram1231_left_eq : splitChild? row12112Orientation.signs box12112_31_gram1231_run0 0 0 3 6 (45669403654382) false = box12112_31_gram1231_left := by decide +kernel

private def box12112_31_gram1231_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram1231_run0 0 0 3 6 (45669403654382) true).map Grid.toRows)
private def box12112_31_gram1231_right : Option (Grid 12) := box12112_31_gram1231_rightRows.map Grid.ofRows
private theorem box12112_31_gram1231_right_eq : splitChild? row12112Orientation.signs box12112_31_gram1231_run0 0 0 3 6 (45669403654382) true = box12112_31_gram1231_right := by decide +kernel

private def box12112_31_gram1232_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram1231_left.bind (run row12112Orientation.signs 4 0x5132516265326132))).map Grid.toRows)
private def box12112_31_gram1232_run0 : Option (Grid 12) := box12112_31_gram1232_run0Rows.map Grid.ofRows
private theorem box12112_31_gram1232_run0_eq : (box12112_31_gram1231_left.bind (run row12112Orientation.signs 4 0x5132516265326132)) = box12112_31_gram1232_run0 := by decide +kernel

private theorem box12112_31_gram1232_run : box12112_31_gram1231_left.bind (run row12112Orientation.signs 4 0x5132516265326132) = box12112_31_gram1232_run0 :=
  box12112_31_gram1232_run0_eq

private def box12112_31_gram1232_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram1232_run0 0 0 2 8 (-97653386698534) false).map Grid.toRows)
private def box12112_31_gram1232_left : Option (Grid 12) := box12112_31_gram1232_leftRows.map Grid.ofRows
private theorem box12112_31_gram1232_left_eq : splitChild? row12112Orientation.signs box12112_31_gram1232_run0 0 0 2 8 (-97653386698534) false = box12112_31_gram1232_left := by decide +kernel

private def box12112_31_gram1232_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram1232_run0 0 0 2 8 (-97653386698534) true).map Grid.toRows)
private def box12112_31_gram1232_right : Option (Grid 12) := box12112_31_gram1232_rightRows.map Grid.ofRows
private theorem box12112_31_gram1232_right_eq : splitChild? row12112Orientation.signs box12112_31_gram1232_run0 0 0 2 8 (-97653386698534) true = box12112_31_gram1232_right := by decide +kernel

private def box12112_31_gram1233_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram1232_left.bind (run row12112Orientation.signs 1 0x7283))).map Grid.toRows)
private def box12112_31_gram1233_run0 : Option (Grid 12) := box12112_31_gram1233_run0Rows.map Grid.ofRows
private theorem box12112_31_gram1233_run0_eq : (box12112_31_gram1232_left.bind (run row12112Orientation.signs 1 0x7283)) = box12112_31_gram1233_run0 := by decide +kernel

private theorem box12112_31_gram1233_run : box12112_31_gram1232_left.bind (run row12112Orientation.signs 1 0x7283) = box12112_31_gram1233_run0 :=
  box12112_31_gram1233_run0_eq

private def box12112_31_gram1233_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram1233_run0 0 0 3 6 (33953014083306) false).map Grid.toRows)
private def box12112_31_gram1233_left : Option (Grid 12) := box12112_31_gram1233_leftRows.map Grid.ofRows
private theorem box12112_31_gram1233_left_eq : splitChild? row12112Orientation.signs box12112_31_gram1233_run0 0 0 3 6 (33953014083306) false = box12112_31_gram1233_left := by decide +kernel

private def box12112_31_gram1233_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram1233_run0 0 0 3 6 (33953014083306) true).map Grid.toRows)
private def box12112_31_gram1233_right : Option (Grid 12) := box12112_31_gram1233_rightRows.map Grid.ofRows
private theorem box12112_31_gram1233_right_eq : splitChild? row12112Orientation.signs box12112_31_gram1233_run0 0 0 3 6 (33953014083306) true = box12112_31_gram1233_right := by decide +kernel

private def box12112_31_gram1234_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram1233_left.bind (run row12112Orientation.signs 3 0x867386326032))).map Grid.toRows)
private def box12112_31_gram1234_run0 : Option (Grid 12) := box12112_31_gram1234_run0Rows.map Grid.ofRows
private theorem box12112_31_gram1234_run0_eq : (box12112_31_gram1233_left.bind (run row12112Orientation.signs 3 0x867386326032)) = box12112_31_gram1234_run0 := by decide +kernel

private theorem box12112_31_gram1234_run : box12112_31_gram1233_left.bind (run row12112Orientation.signs 3 0x867386326032) = box12112_31_gram1234_run0 :=
  box12112_31_gram1234_run0_eq

private def box12112_31_gram1234_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram1234_run0 0 0 2 8 (-108857933793625) false).map Grid.toRows)
private def box12112_31_gram1234_left : Option (Grid 12) := box12112_31_gram1234_leftRows.map Grid.ofRows
private theorem box12112_31_gram1234_left_eq : splitChild? row12112Orientation.signs box12112_31_gram1234_run0 0 0 2 8 (-108857933793625) false = box12112_31_gram1234_left := by decide +kernel

private def box12112_31_gram1234_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram1234_run0 0 0 2 8 (-108857933793625) true).map Grid.toRows)
private def box12112_31_gram1234_right : Option (Grid 12) := box12112_31_gram1234_rightRows.map Grid.ofRows
private theorem box12112_31_gram1234_right_eq : splitChild? row12112Orientation.signs box12112_31_gram1234_run0 0 0 2 8 (-108857933793625) true = box12112_31_gram1234_right := by decide +kernel

private def box12112_31_gram1235_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram1234_left.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_31_gram1235_run0 : Option (Grid 12) := box12112_31_gram1235_run0Rows.map Grid.ofRows
private theorem box12112_31_gram1235_run0_eq : (box12112_31_gram1234_left.bind (run row12112Orientation.signs 1 0x8032)) = box12112_31_gram1235_run0 := by decide +kernel

private theorem box12112_31_gram1235_run : box12112_31_gram1234_left.bind (run row12112Orientation.signs 1 0x8032) = box12112_31_gram1235_run0 :=
  box12112_31_gram1235_run0_eq

def box12112_31_gram1235 : Tree 12 := .close 1 0x8032
private theorem box12112_31_gram1235_checked : box12112_31_gram1235.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram1234_left = true :=
  Tree.checkToFrom_close_eq box12112_31_gram1235_run (by decide +kernel)

private def box12112_31_gram1236_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram1234_right.bind (run row12112Orientation.signs 12 0x619464304031432143919183938293629271425192868132))).map Grid.toRows)
private def box12112_31_gram1236_run0 : Option (Grid 12) := box12112_31_gram1236_run0Rows.map Grid.ofRows
private theorem box12112_31_gram1236_run0_eq : (box12112_31_gram1234_right.bind (run row12112Orientation.signs 12 0x619464304031432143919183938293629271425192868132)) = box12112_31_gram1236_run0 := by decide +kernel

private theorem box12112_31_gram1236_run : box12112_31_gram1234_right.bind (run row12112Orientation.signs 12 0x619464304031432143919183938293629271425192868132) = box12112_31_gram1236_run0 :=
  box12112_31_gram1236_run0_eq

def box12112_31_gram1236 : Tree 12 := .close 12 0x619464304031432143919183938293629271425192868132
private theorem box12112_31_gram1236_checked : box12112_31_gram1236.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram1234_right = true :=
  Tree.checkToFrom_close_eq box12112_31_gram1236_run (by decide +kernel)

def box12112_31_gram1234 : Tree 12 := .split 3 0x867386326032 2 8 (-108857933793625) box12112_31_gram1235 box12112_31_gram1236
private theorem box12112_31_gram1234_checked : box12112_31_gram1234.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram1233_left = true :=
  Tree.checkToFrom_split_eq box12112_31_gram1234_run box12112_31_gram1234_left_eq box12112_31_gram1234_right_eq box12112_31_gram1235_checked box12112_31_gram1236_checked

private def box12112_31_gram1237_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram1233_right.bind (run row12112Orientation.signs 2 0x93629271))).map Grid.toRows)
private def box12112_31_gram1237_run0 : Option (Grid 12) := box12112_31_gram1237_run0Rows.map Grid.ofRows
private theorem box12112_31_gram1237_run0_eq : (box12112_31_gram1233_right.bind (run row12112Orientation.signs 2 0x93629271)) = box12112_31_gram1237_run0 := by decide +kernel

private theorem box12112_31_gram1237_run : box12112_31_gram1233_right.bind (run row12112Orientation.signs 2 0x93629271) = box12112_31_gram1237_run0 :=
  box12112_31_gram1237_run0_eq

private def box12112_31_gram1237_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram1237_run0 0 0 2 8 (-108857933793625) false).map Grid.toRows)
private def box12112_31_gram1237_left : Option (Grid 12) := box12112_31_gram1237_leftRows.map Grid.ofRows
private theorem box12112_31_gram1237_left_eq : splitChild? row12112Orientation.signs box12112_31_gram1237_run0 0 0 2 8 (-108857933793625) false = box12112_31_gram1237_left := by decide +kernel

private def box12112_31_gram1237_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram1237_run0 0 0 2 8 (-108857933793625) true).map Grid.toRows)
private def box12112_31_gram1237_right : Option (Grid 12) := box12112_31_gram1237_rightRows.map Grid.ofRows
private theorem box12112_31_gram1237_right_eq : splitChild? row12112Orientation.signs box12112_31_gram1237_run0 0 0 2 8 (-108857933793625) true = box12112_31_gram1237_right := by decide +kernel

private def box12112_31_gram1238_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram1237_left.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_31_gram1238_run0 : Option (Grid 12) := box12112_31_gram1238_run0Rows.map Grid.ofRows
private theorem box12112_31_gram1238_run0_eq : (box12112_31_gram1237_left.bind (run row12112Orientation.signs 1 0x8032)) = box12112_31_gram1238_run0 := by decide +kernel

private theorem box12112_31_gram1238_run : box12112_31_gram1237_left.bind (run row12112Orientation.signs 1 0x8032) = box12112_31_gram1238_run0 :=
  box12112_31_gram1238_run0_eq

def box12112_31_gram1238 : Tree 12 := .close 1 0x8032
private theorem box12112_31_gram1238_checked : box12112_31_gram1238.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram1237_left = true :=
  Tree.checkToFrom_close_eq box12112_31_gram1238_run (by decide +kernel)

private def box12112_31_gram1239_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram1237_right.bind (run row12112Orientation.signs 3 0x425191838132))).map Grid.toRows)
private def box12112_31_gram1239_run0 : Option (Grid 12) := box12112_31_gram1239_run0Rows.map Grid.ofRows
private theorem box12112_31_gram1239_run0_eq : (box12112_31_gram1237_right.bind (run row12112Orientation.signs 3 0x425191838132)) = box12112_31_gram1239_run0 := by decide +kernel

private theorem box12112_31_gram1239_run : box12112_31_gram1237_right.bind (run row12112Orientation.signs 3 0x425191838132) = box12112_31_gram1239_run0 :=
  box12112_31_gram1239_run0_eq

private def box12112_31_gram1239_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram1239_run0 0 0 2 3 (99639504804146) false).map Grid.toRows)
private def box12112_31_gram1239_left : Option (Grid 12) := box12112_31_gram1239_leftRows.map Grid.ofRows
private theorem box12112_31_gram1239_left_eq : splitChild? row12112Orientation.signs box12112_31_gram1239_run0 0 0 2 3 (99639504804146) false = box12112_31_gram1239_left := by decide +kernel

private def box12112_31_gram1239_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram1239_run0 0 0 2 3 (99639504804146) true).map Grid.toRows)
private def box12112_31_gram1239_right : Option (Grid 12) := box12112_31_gram1239_rightRows.map Grid.ofRows
private theorem box12112_31_gram1239_right_eq : splitChild? row12112Orientation.signs box12112_31_gram1239_run0 0 0 2 3 (99639504804146) true = box12112_31_gram1239_right := by decide +kernel

private def box12112_31_gram1240_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram1239_left.bind (run row12112Orientation.signs 8 0x61946430403143214310603240212130))).map Grid.toRows)
private def box12112_31_gram1240_run0 : Option (Grid 12) := box12112_31_gram1240_run0Rows.map Grid.ofRows
private theorem box12112_31_gram1240_run0_eq : (box12112_31_gram1239_left.bind (run row12112Orientation.signs 8 0x61946430403143214310603240212130)) = box12112_31_gram1240_run0 := by decide +kernel

private theorem box12112_31_gram1240_run : box12112_31_gram1239_left.bind (run row12112Orientation.signs 8 0x61946430403143214310603240212130) = box12112_31_gram1240_run0 :=
  box12112_31_gram1240_run0_eq

def box12112_31_gram1240 : Tree 12 := .close 8 0x61946430403143214310603240212130
private theorem box12112_31_gram1240_checked : box12112_31_gram1240.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram1239_left = true :=
  Tree.checkToFrom_close_eq box12112_31_gram1240_run (by decide +kernel)

private def box12112_31_gram1241_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram1239_right.bind (run row12112Orientation.signs 6 0x803282969286863292712130))).map Grid.toRows)
private def box12112_31_gram1241_run0 : Option (Grid 12) := box12112_31_gram1241_run0Rows.map Grid.ofRows
private theorem box12112_31_gram1241_run0_eq : (box12112_31_gram1239_right.bind (run row12112Orientation.signs 6 0x803282969286863292712130)) = box12112_31_gram1241_run0 := by decide +kernel

private theorem box12112_31_gram1241_run : box12112_31_gram1239_right.bind (run row12112Orientation.signs 6 0x803282969286863292712130) = box12112_31_gram1241_run0 :=
  box12112_31_gram1241_run0_eq

def box12112_31_gram1241 : Tree 12 := .close 6 0x803282969286863292712130
private theorem box12112_31_gram1241_checked : box12112_31_gram1241.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram1239_right = true :=
  Tree.checkToFrom_close_eq box12112_31_gram1241_run (by decide +kernel)

def box12112_31_gram1239 : Tree 12 := .split 3 0x425191838132 2 3 (99639504804146) box12112_31_gram1240 box12112_31_gram1241
private theorem box12112_31_gram1239_checked : box12112_31_gram1239.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram1237_right = true :=
  Tree.checkToFrom_split_eq box12112_31_gram1239_run box12112_31_gram1239_left_eq box12112_31_gram1239_right_eq box12112_31_gram1240_checked box12112_31_gram1241_checked

def box12112_31_gram1237 : Tree 12 := .split 2 0x93629271 2 8 (-108857933793625) box12112_31_gram1238 box12112_31_gram1239
private theorem box12112_31_gram1237_checked : box12112_31_gram1237.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram1233_right = true :=
  Tree.checkToFrom_split_eq box12112_31_gram1237_run box12112_31_gram1237_left_eq box12112_31_gram1237_right_eq box12112_31_gram1238_checked box12112_31_gram1239_checked

def box12112_31_gram1233 : Tree 12 := .split 1 0x7283 3 6 (33953014083306) box12112_31_gram1234 box12112_31_gram1237
private theorem box12112_31_gram1233_checked : box12112_31_gram1233.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram1232_left = true :=
  Tree.checkToFrom_split_eq box12112_31_gram1233_run box12112_31_gram1233_left_eq box12112_31_gram1233_right_eq box12112_31_gram1234_checked box12112_31_gram1237_checked

private def box12112_31_gram1242_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram1232_right.bind (run row12112Orientation.signs 2 0x40214285))).map Grid.toRows)
private def box12112_31_gram1242_run0 : Option (Grid 12) := box12112_31_gram1242_run0Rows.map Grid.ofRows
private theorem box12112_31_gram1242_run0_eq : (box12112_31_gram1232_right.bind (run row12112Orientation.signs 2 0x40214285)) = box12112_31_gram1242_run0 := by decide +kernel

private theorem box12112_31_gram1242_run : box12112_31_gram1232_right.bind (run row12112Orientation.signs 2 0x40214285) = box12112_31_gram1242_run0 :=
  box12112_31_gram1242_run0_eq

private def box12112_31_gram1242_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram1242_run0 0 0 3 6 (33953014083306) false).map Grid.toRows)
private def box12112_31_gram1242_left : Option (Grid 12) := box12112_31_gram1242_leftRows.map Grid.ofRows
private theorem box12112_31_gram1242_left_eq : splitChild? row12112Orientation.signs box12112_31_gram1242_run0 0 0 3 6 (33953014083306) false = box12112_31_gram1242_left := by decide +kernel

private def box12112_31_gram1242_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram1242_run0 0 0 3 6 (33953014083306) true).map Grid.toRows)
private def box12112_31_gram1242_right : Option (Grid 12) := box12112_31_gram1242_rightRows.map Grid.ofRows
private theorem box12112_31_gram1242_right_eq : splitChild? row12112Orientation.signs box12112_31_gram1242_run0 0 0 3 6 (33953014083306) true = box12112_31_gram1242_right := by decide +kernel

private def box12112_31_gram1243_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram1242_left.bind (run row12112Orientation.signs 3 0x431040314310))).map Grid.toRows)
private def box12112_31_gram1243_run0 : Option (Grid 12) := box12112_31_gram1243_run0Rows.map Grid.ofRows
private theorem box12112_31_gram1243_run0_eq : (box12112_31_gram1242_left.bind (run row12112Orientation.signs 3 0x431040314310)) = box12112_31_gram1243_run0 := by decide +kernel

private theorem box12112_31_gram1243_run : box12112_31_gram1242_left.bind (run row12112Orientation.signs 3 0x431040314310) = box12112_31_gram1243_run0 :=
  box12112_31_gram1243_run0_eq

private def box12112_31_gram1243_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram1243_run0 0 0 2 8 (-86448839603444) false).map Grid.toRows)
private def box12112_31_gram1243_left : Option (Grid 12) := box12112_31_gram1243_leftRows.map Grid.ofRows
private theorem box12112_31_gram1243_left_eq : splitChild? row12112Orientation.signs box12112_31_gram1243_run0 0 0 2 8 (-86448839603444) false = box12112_31_gram1243_left := by decide +kernel

private def box12112_31_gram1243_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram1243_run0 0 0 2 8 (-86448839603444) true).map Grid.toRows)
private def box12112_31_gram1243_right : Option (Grid 12) := box12112_31_gram1243_rightRows.map Grid.ofRows
private theorem box12112_31_gram1243_right_eq : splitChild? row12112Orientation.signs box12112_31_gram1243_run0 0 0 2 8 (-86448839603444) true = box12112_31_gram1243_right := by decide +kernel

private theorem box12112_31_gram1244_run : box12112_31_gram1243_left.bind (run row12112Orientation.signs 0 0x0) = box12112_31_gram1243_left :=
  run_from_zero row12112Orientation.signs 0 box12112_31_gram1243_left

private def box12112_31_gram1244_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram1243_left 0 0 2 3 (99639504804146) false).map Grid.toRows)
private def box12112_31_gram1244_left : Option (Grid 12) := box12112_31_gram1244_leftRows.map Grid.ofRows
private theorem box12112_31_gram1244_left_eq : splitChild? row12112Orientation.signs box12112_31_gram1243_left 0 0 2 3 (99639504804146) false = box12112_31_gram1244_left := by decide +kernel

private def box12112_31_gram1244_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram1243_left 0 0 2 3 (99639504804146) true).map Grid.toRows)
private def box12112_31_gram1244_right : Option (Grid 12) := box12112_31_gram1244_rightRows.map Grid.ofRows
private theorem box12112_31_gram1244_right_eq : splitChild? row12112Orientation.signs box12112_31_gram1243_left 0 0 2 3 (99639504804146) true = box12112_31_gram1244_right := by decide +kernel

private def box12112_31_gram1245_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram1244_left.bind (run row12112Orientation.signs 10 0x6194643091839362813260329271403143212130))).map Grid.toRows)
private def box12112_31_gram1245_run0 : Option (Grid 12) := box12112_31_gram1245_run0Rows.map Grid.ofRows
private theorem box12112_31_gram1245_run0_eq : (box12112_31_gram1244_left.bind (run row12112Orientation.signs 10 0x6194643091839362813260329271403143212130)) = box12112_31_gram1245_run0 := by decide +kernel

private theorem box12112_31_gram1245_run : box12112_31_gram1244_left.bind (run row12112Orientation.signs 10 0x6194643091839362813260329271403143212130) = box12112_31_gram1245_run0 :=
  box12112_31_gram1245_run0_eq

def box12112_31_gram1245 : Tree 12 := .close 10 0x6194643091839362813260329271403143212130
private theorem box12112_31_gram1245_checked : box12112_31_gram1245.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram1244_left = true :=
  Tree.checkToFrom_close_eq box12112_31_gram1245_run (by decide +kernel)

private def box12112_31_gram1246_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram1244_right.bind (run row12112Orientation.signs 18 0x916491838163643061326032403143212130431042103210425393628632927140212130))).map Grid.toRows)
private def box12112_31_gram1246_run0 : Option (Grid 12) := box12112_31_gram1246_run0Rows.map Grid.ofRows
private theorem box12112_31_gram1246_run0_eq : (box12112_31_gram1244_right.bind (run row12112Orientation.signs 18 0x916491838163643061326032403143212130431042103210425393628632927140212130)) = box12112_31_gram1246_run0 := by decide +kernel

private theorem box12112_31_gram1246_run : box12112_31_gram1244_right.bind (run row12112Orientation.signs 18 0x916491838163643061326032403143212130431042103210425393628632927140212130) = box12112_31_gram1246_run0 :=
  box12112_31_gram1246_run0_eq

def box12112_31_gram1246 : Tree 12 := .close 18 0x916491838163643061326032403143212130431042103210425393628632927140212130
private theorem box12112_31_gram1246_checked : box12112_31_gram1246.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram1244_right = true :=
  Tree.checkToFrom_close_eq box12112_31_gram1246_run (by decide +kernel)

def box12112_31_gram1244 : Tree 12 := .split 0 0x0 2 3 (99639504804146) box12112_31_gram1245 box12112_31_gram1246
private theorem box12112_31_gram1244_checked : box12112_31_gram1244.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram1243_left = true :=
  Tree.checkToFrom_split_eq box12112_31_gram1244_run box12112_31_gram1244_left_eq box12112_31_gram1244_right_eq box12112_31_gram1245_checked box12112_31_gram1246_checked

private def box12112_31_gram1247_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram1243_right.bind (run row12112Orientation.signs 13 0x4362643242818421432142308453813240314321813042858032))).map Grid.toRows)
private def box12112_31_gram1247_run0 : Option (Grid 12) := box12112_31_gram1247_run0Rows.map Grid.ofRows
private theorem box12112_31_gram1247_run0_eq : (box12112_31_gram1243_right.bind (run row12112Orientation.signs 13 0x4362643242818421432142308453813240314321813042858032)) = box12112_31_gram1247_run0 := by decide +kernel

private theorem box12112_31_gram1247_run : box12112_31_gram1243_right.bind (run row12112Orientation.signs 13 0x4362643242818421432142308453813240314321813042858032) = box12112_31_gram1247_run0 :=
  box12112_31_gram1247_run0_eq

def box12112_31_gram1247 : Tree 12 := .close 13 0x4362643242818421432142308453813240314321813042858032
private theorem box12112_31_gram1247_checked : box12112_31_gram1247.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram1243_right = true :=
  Tree.checkToFrom_close_eq box12112_31_gram1247_run (by decide +kernel)

def box12112_31_gram1243 : Tree 12 := .split 3 0x431040314310 2 8 (-86448839603444) box12112_31_gram1244 box12112_31_gram1247
private theorem box12112_31_gram1243_checked : box12112_31_gram1243.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram1242_left = true :=
  Tree.checkToFrom_split_eq box12112_31_gram1243_run box12112_31_gram1243_left_eq box12112_31_gram1243_right_eq box12112_31_gram1244_checked box12112_31_gram1247_checked

private def box12112_31_gram1248_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram1242_right.bind (run row12112Orientation.signs 6 0x706343107683603240314310))).map Grid.toRows)
private def box12112_31_gram1248_run0 : Option (Grid 12) := box12112_31_gram1248_run0Rows.map Grid.ofRows
private theorem box12112_31_gram1248_run0_eq : (box12112_31_gram1242_right.bind (run row12112Orientation.signs 6 0x706343107683603240314310)) = box12112_31_gram1248_run0 := by decide +kernel

private theorem box12112_31_gram1248_run : box12112_31_gram1242_right.bind (run row12112Orientation.signs 6 0x706343107683603240314310) = box12112_31_gram1248_run0 :=
  box12112_31_gram1248_run0_eq

private def box12112_31_gram1248_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram1248_run0 0 0 2 8 (-86448839603444) false).map Grid.toRows)
private def box12112_31_gram1248_left : Option (Grid 12) := box12112_31_gram1248_leftRows.map Grid.ofRows
private theorem box12112_31_gram1248_left_eq : splitChild? row12112Orientation.signs box12112_31_gram1248_run0 0 0 2 8 (-86448839603444) false = box12112_31_gram1248_left := by decide +kernel

private def box12112_31_gram1248_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram1248_run0 0 0 2 8 (-86448839603444) true).map Grid.toRows)
private def box12112_31_gram1248_right : Option (Grid 12) := box12112_31_gram1248_rightRows.map Grid.ofRows
private theorem box12112_31_gram1248_right_eq : splitChild? row12112Orientation.signs box12112_31_gram1248_run0 0 0 2 8 (-86448839603444) true = box12112_31_gram1248_right := by decide +kernel

private theorem box12112_31_gram1249_run : box12112_31_gram1248_left.bind (run row12112Orientation.signs 0 0x0) = box12112_31_gram1248_left :=
  run_from_zero row12112Orientation.signs 0 box12112_31_gram1248_left

private def box12112_31_gram1249_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram1248_left 0 0 2 3 (99639504804146) false).map Grid.toRows)
private def box12112_31_gram1249_left : Option (Grid 12) := box12112_31_gram1249_leftRows.map Grid.ofRows
private theorem box12112_31_gram1249_left_eq : splitChild? row12112Orientation.signs box12112_31_gram1248_left 0 0 2 3 (99639504804146) false = box12112_31_gram1249_left := by decide +kernel

private def box12112_31_gram1249_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram1248_left 0 0 2 3 (99639504804146) true).map Grid.toRows)
private def box12112_31_gram1249_right : Option (Grid 12) := box12112_31_gram1249_rightRows.map Grid.ofRows
private theorem box12112_31_gram1249_right_eq : splitChild? row12112Orientation.signs box12112_31_gram1248_left 0 0 2 3 (99639504804146) true = box12112_31_gram1249_right := by decide +kernel

private def box12112_31_gram1250_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram1249_left.bind (run row12112Orientation.signs 9 0x619464309183936281329271403143212130))).map Grid.toRows)
private def box12112_31_gram1250_run0 : Option (Grid 12) := box12112_31_gram1250_run0Rows.map Grid.ofRows
private theorem box12112_31_gram1250_run0_eq : (box12112_31_gram1249_left.bind (run row12112Orientation.signs 9 0x619464309183936281329271403143212130)) = box12112_31_gram1250_run0 := by decide +kernel

private theorem box12112_31_gram1250_run : box12112_31_gram1249_left.bind (run row12112Orientation.signs 9 0x619464309183936281329271403143212130) = box12112_31_gram1250_run0 :=
  box12112_31_gram1250_run0_eq

def box12112_31_gram1250 : Tree 12 := .close 9 0x619464309183936281329271403143212130
private theorem box12112_31_gram1250_checked : box12112_31_gram1250.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram1249_left = true :=
  Tree.checkToFrom_close_eq box12112_31_gram1250_run (by decide +kernel)

private def box12112_31_gram1251_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram1249_right.bind (run row12112Orientation.signs 12 0x619491839362813261326430432143106032927140212130))).map Grid.toRows)
private def box12112_31_gram1251_run0 : Option (Grid 12) := box12112_31_gram1251_run0Rows.map Grid.ofRows
private theorem box12112_31_gram1251_run0_eq : (box12112_31_gram1249_right.bind (run row12112Orientation.signs 12 0x619491839362813261326430432143106032927140212130)) = box12112_31_gram1251_run0 := by decide +kernel

private theorem box12112_31_gram1251_run : box12112_31_gram1249_right.bind (run row12112Orientation.signs 12 0x619491839362813261326430432143106032927140212130) = box12112_31_gram1251_run0 :=
  box12112_31_gram1251_run0_eq

def box12112_31_gram1251 : Tree 12 := .close 12 0x619491839362813261326430432143106032927140212130
private theorem box12112_31_gram1251_checked : box12112_31_gram1251.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram1249_right = true :=
  Tree.checkToFrom_close_eq box12112_31_gram1251_run (by decide +kernel)

def box12112_31_gram1249 : Tree 12 := .split 0 0x0 2 3 (99639504804146) box12112_31_gram1250 box12112_31_gram1251
private theorem box12112_31_gram1249_checked : box12112_31_gram1249.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram1248_left = true :=
  Tree.checkToFrom_split_eq box12112_31_gram1249_run box12112_31_gram1249_left_eq box12112_31_gram1249_right_eq box12112_31_gram1250_checked box12112_31_gram1251_checked

private def box12112_31_gram1252_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram1248_right.bind (run row12112Orientation.signs 17 0x84624281864184216430423086738453763281324031432181304285728380327280))).map Grid.toRows)
private def box12112_31_gram1252_run0 : Option (Grid 12) := box12112_31_gram1252_run0Rows.map Grid.ofRows
private theorem box12112_31_gram1252_run0_eq : (box12112_31_gram1248_right.bind (run row12112Orientation.signs 17 0x84624281864184216430423086738453763281324031432181304285728380327280)) = box12112_31_gram1252_run0 := by decide +kernel

private theorem box12112_31_gram1252_run : box12112_31_gram1248_right.bind (run row12112Orientation.signs 17 0x84624281864184216430423086738453763281324031432181304285728380327280) = box12112_31_gram1252_run0 :=
  box12112_31_gram1252_run0_eq

def box12112_31_gram1252 : Tree 12 := .close 17 0x84624281864184216430423086738453763281324031432181304285728380327280
private theorem box12112_31_gram1252_checked : box12112_31_gram1252.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram1248_right = true :=
  Tree.checkToFrom_close_eq box12112_31_gram1252_run (by decide +kernel)

def box12112_31_gram1248 : Tree 12 := .split 6 0x706343107683603240314310 2 8 (-86448839603444) box12112_31_gram1249 box12112_31_gram1252
private theorem box12112_31_gram1248_checked : box12112_31_gram1248.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram1242_right = true :=
  Tree.checkToFrom_split_eq box12112_31_gram1248_run box12112_31_gram1248_left_eq box12112_31_gram1248_right_eq box12112_31_gram1249_checked box12112_31_gram1252_checked

def box12112_31_gram1242 : Tree 12 := .split 2 0x40214285 3 6 (33953014083306) box12112_31_gram1243 box12112_31_gram1248
private theorem box12112_31_gram1242_checked : box12112_31_gram1242.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram1232_right = true :=
  Tree.checkToFrom_split_eq box12112_31_gram1242_run box12112_31_gram1242_left_eq box12112_31_gram1242_right_eq box12112_31_gram1243_checked box12112_31_gram1248_checked

def box12112_31_gram1232 : Tree 12 := .split 4 0x5132516265326132 2 8 (-97653386698534) box12112_31_gram1233 box12112_31_gram1242
private theorem box12112_31_gram1232_checked : box12112_31_gram1232.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram1231_left = true :=
  Tree.checkToFrom_split_eq box12112_31_gram1232_run box12112_31_gram1232_left_eq box12112_31_gram1232_right_eq box12112_31_gram1233_checked box12112_31_gram1242_checked

private def box12112_31_gram1253_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram1231_right.bind (run row12112Orientation.signs 9 0x916393625132927151205062653261326032))).map Grid.toRows)
private def box12112_31_gram1253_run0 : Option (Grid 12) := box12112_31_gram1253_run0Rows.map Grid.ofRows
private theorem box12112_31_gram1253_run0_eq : (box12112_31_gram1231_right.bind (run row12112Orientation.signs 9 0x916393625132927151205062653261326032)) = box12112_31_gram1253_run0 := by decide +kernel

private theorem box12112_31_gram1253_run : box12112_31_gram1231_right.bind (run row12112Orientation.signs 9 0x916393625132927151205062653261326032) = box12112_31_gram1253_run0 :=
  box12112_31_gram1253_run0_eq

private def box12112_31_gram1253_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram1253_run0 0 0 2 8 (-97653386698534) false).map Grid.toRows)
private def box12112_31_gram1253_left : Option (Grid 12) := box12112_31_gram1253_leftRows.map Grid.ofRows
private theorem box12112_31_gram1253_left_eq : splitChild? row12112Orientation.signs box12112_31_gram1253_run0 0 0 2 8 (-97653386698534) false = box12112_31_gram1253_left := by decide +kernel

private def box12112_31_gram1253_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram1253_run0 0 0 2 8 (-97653386698534) true).map Grid.toRows)
private def box12112_31_gram1253_right : Option (Grid 12) := box12112_31_gram1253_rightRows.map Grid.ofRows
private theorem box12112_31_gram1253_right_eq : splitChild? row12112Orientation.signs box12112_31_gram1253_run0 0 0 2 8 (-97653386698534) true = box12112_31_gram1253_right := by decide +kernel

private def box12112_31_gram1254_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram1253_left.bind (run row12112Orientation.signs 2 0x81329271))).map Grid.toRows)
private def box12112_31_gram1254_run0 : Option (Grid 12) := box12112_31_gram1254_run0Rows.map Grid.ofRows
private theorem box12112_31_gram1254_run0_eq : (box12112_31_gram1253_left.bind (run row12112Orientation.signs 2 0x81329271)) = box12112_31_gram1254_run0 := by decide +kernel

private theorem box12112_31_gram1254_run : box12112_31_gram1253_left.bind (run row12112Orientation.signs 2 0x81329271) = box12112_31_gram1254_run0 :=
  box12112_31_gram1254_run0_eq

private def box12112_31_gram1254_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram1254_run0 0 0 3 6 (57385793225457) false).map Grid.toRows)
private def box12112_31_gram1254_left : Option (Grid 12) := box12112_31_gram1254_leftRows.map Grid.ofRows
private theorem box12112_31_gram1254_left_eq : splitChild? row12112Orientation.signs box12112_31_gram1254_run0 0 0 3 6 (57385793225457) false = box12112_31_gram1254_left := by decide +kernel

private def box12112_31_gram1254_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram1254_run0 0 0 3 6 (57385793225457) true).map Grid.toRows)
private def box12112_31_gram1254_right : Option (Grid 12) := box12112_31_gram1254_rightRows.map Grid.ofRows
private theorem box12112_31_gram1254_right_eq : splitChild? row12112Orientation.signs box12112_31_gram1254_run0 0 0 3 6 (57385793225457) true = box12112_31_gram1254_right := by decide +kernel

private def box12112_31_gram1255_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram1254_left.bind (run row12112Orientation.signs 9 0x706393629271768391839362906286326032))).map Grid.toRows)
private def box12112_31_gram1255_run0 : Option (Grid 12) := box12112_31_gram1255_run0Rows.map Grid.ofRows
private theorem box12112_31_gram1255_run0_eq : (box12112_31_gram1254_left.bind (run row12112Orientation.signs 9 0x706393629271768391839362906286326032)) = box12112_31_gram1255_run0 := by decide +kernel

private theorem box12112_31_gram1255_run : box12112_31_gram1254_left.bind (run row12112Orientation.signs 9 0x706393629271768391839362906286326032) = box12112_31_gram1255_run0 :=
  box12112_31_gram1255_run0_eq

private def box12112_31_gram1255_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram1255_run0 0 0 2 8 (-108857933793625) false).map Grid.toRows)
private def box12112_31_gram1255_left : Option (Grid 12) := box12112_31_gram1255_leftRows.map Grid.ofRows
private theorem box12112_31_gram1255_left_eq : splitChild? row12112Orientation.signs box12112_31_gram1255_run0 0 0 2 8 (-108857933793625) false = box12112_31_gram1255_left := by decide +kernel

private def box12112_31_gram1255_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram1255_run0 0 0 2 8 (-108857933793625) true).map Grid.toRows)
private def box12112_31_gram1255_right : Option (Grid 12) := box12112_31_gram1255_rightRows.map Grid.ofRows
private theorem box12112_31_gram1255_right_eq : splitChild? row12112Orientation.signs box12112_31_gram1255_run0 0 0 2 8 (-108857933793625) true = box12112_31_gram1255_right := by decide +kernel

private def box12112_31_gram1256_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram1255_left.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_31_gram1256_run0 : Option (Grid 12) := box12112_31_gram1256_run0Rows.map Grid.ofRows
private theorem box12112_31_gram1256_run0_eq : (box12112_31_gram1255_left.bind (run row12112Orientation.signs 1 0x8032)) = box12112_31_gram1256_run0 := by decide +kernel

private theorem box12112_31_gram1256_run : box12112_31_gram1255_left.bind (run row12112Orientation.signs 1 0x8032) = box12112_31_gram1256_run0 :=
  box12112_31_gram1256_run0_eq

def box12112_31_gram1256 : Tree 12 := .close 1 0x8032
private theorem box12112_31_gram1256_checked : box12112_31_gram1256.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram1255_left = true :=
  Tree.checkToFrom_close_eq box12112_31_gram1256_run (by decide +kernel)

private def box12112_31_gram1257_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram1255_right.bind (run row12112Orientation.signs 6 0x869090714251918371838132))).map Grid.toRows)
private def box12112_31_gram1257_run0 : Option (Grid 12) := box12112_31_gram1257_run0Rows.map Grid.ofRows
private theorem box12112_31_gram1257_run0_eq : (box12112_31_gram1255_right.bind (run row12112Orientation.signs 6 0x869090714251918371838132)) = box12112_31_gram1257_run0 := by decide +kernel

private theorem box12112_31_gram1257_run : box12112_31_gram1255_right.bind (run row12112Orientation.signs 6 0x869090714251918371838132) = box12112_31_gram1257_run0 :=
  box12112_31_gram1257_run0_eq

private def box12112_31_gram1257_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram1257_run0 0 0 2 3 (99639504804146) false).map Grid.toRows)
private def box12112_31_gram1257_left : Option (Grid 12) := box12112_31_gram1257_leftRows.map Grid.ofRows
private theorem box12112_31_gram1257_left_eq : splitChild? row12112Orientation.signs box12112_31_gram1257_run0 0 0 2 3 (99639504804146) false = box12112_31_gram1257_left := by decide +kernel

private def box12112_31_gram1257_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram1257_run0 0 0 2 3 (99639504804146) true).map Grid.toRows)
private def box12112_31_gram1257_right : Option (Grid 12) := box12112_31_gram1257_rightRows.map Grid.ofRows
private theorem box12112_31_gram1257_right_eq : splitChild? row12112Orientation.signs box12112_31_gram1257_run0 0 0 2 3 (99639504804146) true = box12112_31_gram1257_right := by decide +kernel

private def box12112_31_gram1258_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram1257_left.bind (run row12112Orientation.signs 8 0x61946430403143214310613240212130))).map Grid.toRows)
private def box12112_31_gram1258_run0 : Option (Grid 12) := box12112_31_gram1258_run0Rows.map Grid.ofRows
private theorem box12112_31_gram1258_run0_eq : (box12112_31_gram1257_left.bind (run row12112Orientation.signs 8 0x61946430403143214310613240212130)) = box12112_31_gram1258_run0 := by decide +kernel

private theorem box12112_31_gram1258_run : box12112_31_gram1257_left.bind (run row12112Orientation.signs 8 0x61946430403143214310613240212130) = box12112_31_gram1258_run0 :=
  box12112_31_gram1258_run0_eq

def box12112_31_gram1258 : Tree 12 := .close 8 0x61946430403143214310613240212130
private theorem box12112_31_gram1258_checked : box12112_31_gram1258.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram1257_left = true :=
  Tree.checkToFrom_close_eq box12112_31_gram1258_run (by decide +kernel)

private def box12112_31_gram1259_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram1257_right.bind (run row12112Orientation.signs 21 0x819681939183869293829362813261329271213032109286728391837183936286328132927172302130))).map Grid.toRows)
private def box12112_31_gram1259_run0 : Option (Grid 12) := box12112_31_gram1259_run0Rows.map Grid.ofRows
private theorem box12112_31_gram1259_run0_eq : (box12112_31_gram1257_right.bind (run row12112Orientation.signs 21 0x819681939183869293829362813261329271213032109286728391837183936286328132927172302130)) = box12112_31_gram1259_run0 := by decide +kernel

private theorem box12112_31_gram1259_run : box12112_31_gram1257_right.bind (run row12112Orientation.signs 21 0x819681939183869293829362813261329271213032109286728391837183936286328132927172302130) = box12112_31_gram1259_run0 :=
  box12112_31_gram1259_run0_eq

def box12112_31_gram1259 : Tree 12 := .close 21 0x819681939183869293829362813261329271213032109286728391837183936286328132927172302130
private theorem box12112_31_gram1259_checked : box12112_31_gram1259.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram1257_right = true :=
  Tree.checkToFrom_close_eq box12112_31_gram1259_run (by decide +kernel)

def box12112_31_gram1257 : Tree 12 := .split 6 0x869090714251918371838132 2 3 (99639504804146) box12112_31_gram1258 box12112_31_gram1259
private theorem box12112_31_gram1257_checked : box12112_31_gram1257.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram1255_right = true :=
  Tree.checkToFrom_split_eq box12112_31_gram1257_run box12112_31_gram1257_left_eq box12112_31_gram1257_right_eq box12112_31_gram1258_checked box12112_31_gram1259_checked

def box12112_31_gram1255 : Tree 12 := .split 9 0x706393629271768391839362906286326032 2 8 (-108857933793625) box12112_31_gram1256 box12112_31_gram1257
private theorem box12112_31_gram1255_checked : box12112_31_gram1255.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram1254_left = true :=
  Tree.checkToFrom_split_eq box12112_31_gram1255_run box12112_31_gram1255_left_eq box12112_31_gram1255_right_eq box12112_31_gram1256_checked box12112_31_gram1257_checked

private theorem box12112_31_gram1260_run : box12112_31_gram1254_right.bind (run row12112Orientation.signs 0 0x0) = box12112_31_gram1254_right :=
  run_from_zero row12112Orientation.signs 0 box12112_31_gram1254_right

private def box12112_31_gram1260_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram1254_right 0 0 2 8 (-108857933793625) false).map Grid.toRows)
private def box12112_31_gram1260_left : Option (Grid 12) := box12112_31_gram1260_leftRows.map Grid.ofRows
private theorem box12112_31_gram1260_left_eq : splitChild? row12112Orientation.signs box12112_31_gram1254_right 0 0 2 8 (-108857933793625) false = box12112_31_gram1260_left := by decide +kernel

private def box12112_31_gram1260_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram1254_right 0 0 2 8 (-108857933793625) true).map Grid.toRows)
private def box12112_31_gram1260_right : Option (Grid 12) := box12112_31_gram1260_rightRows.map Grid.ofRows
private theorem box12112_31_gram1260_right_eq : splitChild? row12112Orientation.signs box12112_31_gram1254_right 0 0 2 8 (-108857933793625) true = box12112_31_gram1260_right := by decide +kernel

private def box12112_31_gram1261_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram1260_left.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_31_gram1261_run0 : Option (Grid 12) := box12112_31_gram1261_run0Rows.map Grid.ofRows
private theorem box12112_31_gram1261_run0_eq : (box12112_31_gram1260_left.bind (run row12112Orientation.signs 1 0x8032)) = box12112_31_gram1261_run0 := by decide +kernel

private theorem box12112_31_gram1261_run : box12112_31_gram1260_left.bind (run row12112Orientation.signs 1 0x8032) = box12112_31_gram1261_run0 :=
  box12112_31_gram1261_run0_eq

def box12112_31_gram1261 : Tree 12 := .close 1 0x8032
private theorem box12112_31_gram1261_checked : box12112_31_gram1261.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram1260_left = true :=
  Tree.checkToFrom_close_eq box12112_31_gram1261_run (by decide +kernel)

private def box12112_31_gram1262_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram1260_right.bind (run row12112Orientation.signs 1 0x4251))).map Grid.toRows)
private def box12112_31_gram1262_run0 : Option (Grid 12) := box12112_31_gram1262_run0Rows.map Grid.ofRows
private theorem box12112_31_gram1262_run0_eq : (box12112_31_gram1260_right.bind (run row12112Orientation.signs 1 0x4251)) = box12112_31_gram1262_run0 := by decide +kernel

private theorem box12112_31_gram1262_run : box12112_31_gram1260_right.bind (run row12112Orientation.signs 1 0x4251) = box12112_31_gram1262_run0 :=
  box12112_31_gram1262_run0_eq

private def box12112_31_gram1262_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram1262_run0 0 0 2 3 (99639504804146) false).map Grid.toRows)
private def box12112_31_gram1262_left : Option (Grid 12) := box12112_31_gram1262_leftRows.map Grid.ofRows
private theorem box12112_31_gram1262_left_eq : splitChild? row12112Orientation.signs box12112_31_gram1262_run0 0 0 2 3 (99639504804146) false = box12112_31_gram1262_left := by decide +kernel

private def box12112_31_gram1262_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram1262_run0 0 0 2 3 (99639504804146) true).map Grid.toRows)
private def box12112_31_gram1262_right : Option (Grid 12) := box12112_31_gram1262_rightRows.map Grid.ofRows
private theorem box12112_31_gram1262_right_eq : splitChild? row12112Orientation.signs box12112_31_gram1262_run0 0 0 2 3 (99639504804146) true = box12112_31_gram1262_right := by decide +kernel

private def box12112_31_gram1263_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram1262_left.bind (run row12112Orientation.signs 11 0x61946430406340314321431091626132603240212130))).map Grid.toRows)
private def box12112_31_gram1263_run0 : Option (Grid 12) := box12112_31_gram1263_run0Rows.map Grid.ofRows
private theorem box12112_31_gram1263_run0_eq : (box12112_31_gram1262_left.bind (run row12112Orientation.signs 11 0x61946430406340314321431091626132603240212130)) = box12112_31_gram1263_run0 := by decide +kernel

private theorem box12112_31_gram1263_run : box12112_31_gram1262_left.bind (run row12112Orientation.signs 11 0x61946430406340314321431091626132603240212130) = box12112_31_gram1263_run0 :=
  box12112_31_gram1263_run0_eq

def box12112_31_gram1263 : Tree 12 := .close 11 0x61946430406340314321431091626132603240212130
private theorem box12112_31_gram1263_checked : box12112_31_gram1263.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram1262_left = true :=
  Tree.checkToFrom_close_eq box12112_31_gram1263_run (by decide +kernel)

private def box12112_31_gram1264_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram1262_right.bind (run row12112Orientation.signs 12 0x619491839362613264304031432143104210321040212130))).map Grid.toRows)
private def box12112_31_gram1264_run0 : Option (Grid 12) := box12112_31_gram1264_run0Rows.map Grid.ofRows
private theorem box12112_31_gram1264_run0_eq : (box12112_31_gram1262_right.bind (run row12112Orientation.signs 12 0x619491839362613264304031432143104210321040212130)) = box12112_31_gram1264_run0 := by decide +kernel

private theorem box12112_31_gram1264_run : box12112_31_gram1262_right.bind (run row12112Orientation.signs 12 0x619491839362613264304031432143104210321040212130) = box12112_31_gram1264_run0 :=
  box12112_31_gram1264_run0_eq

def box12112_31_gram1264 : Tree 12 := .close 12 0x619491839362613264304031432143104210321040212130
private theorem box12112_31_gram1264_checked : box12112_31_gram1264.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram1262_right = true :=
  Tree.checkToFrom_close_eq box12112_31_gram1264_run (by decide +kernel)

def box12112_31_gram1262 : Tree 12 := .split 1 0x4251 2 3 (99639504804146) box12112_31_gram1263 box12112_31_gram1264
private theorem box12112_31_gram1262_checked : box12112_31_gram1262.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram1260_right = true :=
  Tree.checkToFrom_split_eq box12112_31_gram1262_run box12112_31_gram1262_left_eq box12112_31_gram1262_right_eq box12112_31_gram1263_checked box12112_31_gram1264_checked

def box12112_31_gram1260 : Tree 12 := .split 0 0x0 2 8 (-108857933793625) box12112_31_gram1261 box12112_31_gram1262
private theorem box12112_31_gram1260_checked : box12112_31_gram1260.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram1254_right = true :=
  Tree.checkToFrom_split_eq box12112_31_gram1260_run box12112_31_gram1260_left_eq box12112_31_gram1260_right_eq box12112_31_gram1261_checked box12112_31_gram1262_checked

def box12112_31_gram1254 : Tree 12 := .split 2 0x81329271 3 6 (57385793225457) box12112_31_gram1255 box12112_31_gram1260
private theorem box12112_31_gram1254_checked : box12112_31_gram1254.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram1253_left = true :=
  Tree.checkToFrom_split_eq box12112_31_gram1254_run box12112_31_gram1254_left_eq box12112_31_gram1254_right_eq box12112_31_gram1255_checked box12112_31_gram1260_checked

private def box12112_31_gram1265_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram1253_right.bind (run row12112Orientation.signs 2 0x40214285))).map Grid.toRows)
private def box12112_31_gram1265_run0 : Option (Grid 12) := box12112_31_gram1265_run0Rows.map Grid.ofRows
private theorem box12112_31_gram1265_run0_eq : (box12112_31_gram1253_right.bind (run row12112Orientation.signs 2 0x40214285)) = box12112_31_gram1265_run0 := by decide +kernel

private theorem box12112_31_gram1265_run : box12112_31_gram1253_right.bind (run row12112Orientation.signs 2 0x40214285) = box12112_31_gram1265_run0 :=
  box12112_31_gram1265_run0_eq

private def box12112_31_gram1265_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram1265_run0 0 0 3 6 (57385793225457) false).map Grid.toRows)
private def box12112_31_gram1265_left : Option (Grid 12) := box12112_31_gram1265_leftRows.map Grid.ofRows
private theorem box12112_31_gram1265_left_eq : splitChild? row12112Orientation.signs box12112_31_gram1265_run0 0 0 3 6 (57385793225457) false = box12112_31_gram1265_left := by decide +kernel

private def box12112_31_gram1265_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram1265_run0 0 0 3 6 (57385793225457) true).map Grid.toRows)
private def box12112_31_gram1265_right : Option (Grid 12) := box12112_31_gram1265_rightRows.map Grid.ofRows
private theorem box12112_31_gram1265_right_eq : splitChild? row12112Orientation.signs box12112_31_gram1265_run0 0 0 3 6 (57385793225457) true = box12112_31_gram1265_right := by decide +kernel

private def box12112_31_gram1266_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram1265_left.bind (run row12112Orientation.signs 3 0x431040314310))).map Grid.toRows)
private def box12112_31_gram1266_run0 : Option (Grid 12) := box12112_31_gram1266_run0Rows.map Grid.ofRows
private theorem box12112_31_gram1266_run0_eq : (box12112_31_gram1265_left.bind (run row12112Orientation.signs 3 0x431040314310)) = box12112_31_gram1266_run0 := by decide +kernel

private theorem box12112_31_gram1266_run : box12112_31_gram1265_left.bind (run row12112Orientation.signs 3 0x431040314310) = box12112_31_gram1266_run0 :=
  box12112_31_gram1266_run0_eq

private def box12112_31_gram1266_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram1266_run0 0 0 2 8 (-86448839603444) false).map Grid.toRows)
private def box12112_31_gram1266_left : Option (Grid 12) := box12112_31_gram1266_leftRows.map Grid.ofRows
private theorem box12112_31_gram1266_left_eq : splitChild? row12112Orientation.signs box12112_31_gram1266_run0 0 0 2 8 (-86448839603444) false = box12112_31_gram1266_left := by decide +kernel

private def box12112_31_gram1266_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram1266_run0 0 0 2 8 (-86448839603444) true).map Grid.toRows)
private def box12112_31_gram1266_right : Option (Grid 12) := box12112_31_gram1266_rightRows.map Grid.ofRows
private theorem box12112_31_gram1266_right_eq : splitChild? row12112Orientation.signs box12112_31_gram1266_run0 0 0 2 8 (-86448839603444) true = box12112_31_gram1266_right := by decide +kernel

private theorem box12112_31_gram1267_run : box12112_31_gram1266_left.bind (run row12112Orientation.signs 0 0x0) = box12112_31_gram1266_left :=
  run_from_zero row12112Orientation.signs 0 box12112_31_gram1266_left

private def box12112_31_gram1267_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram1266_left 0 0 2 3 (99639504804146) false).map Grid.toRows)
private def box12112_31_gram1267_left : Option (Grid 12) := box12112_31_gram1267_leftRows.map Grid.ofRows
private theorem box12112_31_gram1267_left_eq : splitChild? row12112Orientation.signs box12112_31_gram1266_left 0 0 2 3 (99639504804146) false = box12112_31_gram1267_left := by decide +kernel

private def box12112_31_gram1267_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram1266_left 0 0 2 3 (99639504804146) true).map Grid.toRows)
private def box12112_31_gram1267_right : Option (Grid 12) := box12112_31_gram1267_rightRows.map Grid.ofRows
private theorem box12112_31_gram1267_right_eq : splitChild? row12112Orientation.signs box12112_31_gram1266_left 0 0 2 3 (99639504804146) true = box12112_31_gram1267_right := by decide +kernel

private def box12112_31_gram1268_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram1267_left.bind (run row12112Orientation.signs 8 0x61946430916261329271403143212130))).map Grid.toRows)
private def box12112_31_gram1268_run0 : Option (Grid 12) := box12112_31_gram1268_run0Rows.map Grid.ofRows
private theorem box12112_31_gram1268_run0_eq : (box12112_31_gram1267_left.bind (run row12112Orientation.signs 8 0x61946430916261329271403143212130)) = box12112_31_gram1268_run0 := by decide +kernel

private theorem box12112_31_gram1268_run : box12112_31_gram1267_left.bind (run row12112Orientation.signs 8 0x61946430916261329271403143212130) = box12112_31_gram1268_run0 :=
  box12112_31_gram1268_run0_eq

def box12112_31_gram1268 : Tree 12 := .close 8 0x61946430916261329271403143212130
private theorem box12112_31_gram1268_checked : box12112_31_gram1268.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram1267_left = true :=
  Tree.checkToFrom_close_eq box12112_31_gram1268_run (by decide +kernel)

private def box12112_31_gram1269_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram1267_right.bind (run row12112Orientation.signs 11 0x61949162613264303210403143214310927140212130))).map Grid.toRows)
private def box12112_31_gram1269_run0 : Option (Grid 12) := box12112_31_gram1269_run0Rows.map Grid.ofRows
private theorem box12112_31_gram1269_run0_eq : (box12112_31_gram1267_right.bind (run row12112Orientation.signs 11 0x61949162613264303210403143214310927140212130)) = box12112_31_gram1269_run0 := by decide +kernel

private theorem box12112_31_gram1269_run : box12112_31_gram1267_right.bind (run row12112Orientation.signs 11 0x61949162613264303210403143214310927140212130) = box12112_31_gram1269_run0 :=
  box12112_31_gram1269_run0_eq

def box12112_31_gram1269 : Tree 12 := .close 11 0x61949162613264303210403143214310927140212130
private theorem box12112_31_gram1269_checked : box12112_31_gram1269.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram1267_right = true :=
  Tree.checkToFrom_close_eq box12112_31_gram1269_run (by decide +kernel)

def box12112_31_gram1267 : Tree 12 := .split 0 0x0 2 3 (99639504804146) box12112_31_gram1268 box12112_31_gram1269
private theorem box12112_31_gram1267_checked : box12112_31_gram1267.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram1266_left = true :=
  Tree.checkToFrom_split_eq box12112_31_gram1267_run box12112_31_gram1267_left_eq box12112_31_gram1267_right_eq box12112_31_gram1268_checked box12112_31_gram1269_checked

private def box12112_31_gram1270_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram1266_right.bind (run row12112Orientation.signs 15 0x846242818641842164304230845381324031432181308620428586528032))).map Grid.toRows)
private def box12112_31_gram1270_run0 : Option (Grid 12) := box12112_31_gram1270_run0Rows.map Grid.ofRows
private theorem box12112_31_gram1270_run0_eq : (box12112_31_gram1266_right.bind (run row12112Orientation.signs 15 0x846242818641842164304230845381324031432181308620428586528032)) = box12112_31_gram1270_run0 := by decide +kernel

private theorem box12112_31_gram1270_run : box12112_31_gram1266_right.bind (run row12112Orientation.signs 15 0x846242818641842164304230845381324031432181308620428586528032) = box12112_31_gram1270_run0 :=
  box12112_31_gram1270_run0_eq

def box12112_31_gram1270 : Tree 12 := .close 15 0x846242818641842164304230845381324031432181308620428586528032
private theorem box12112_31_gram1270_checked : box12112_31_gram1270.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram1266_right = true :=
  Tree.checkToFrom_close_eq box12112_31_gram1270_run (by decide +kernel)

def box12112_31_gram1266 : Tree 12 := .split 3 0x431040314310 2 8 (-86448839603444) box12112_31_gram1267 box12112_31_gram1270
private theorem box12112_31_gram1266_checked : box12112_31_gram1266.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram1265_left = true :=
  Tree.checkToFrom_split_eq box12112_31_gram1266_run box12112_31_gram1266_left_eq box12112_31_gram1266_right_eq box12112_31_gram1267_checked box12112_31_gram1270_checked

private def box12112_31_gram1271_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram1265_right.bind (run row12112Orientation.signs 6 0x706343107683603240314310))).map Grid.toRows)
private def box12112_31_gram1271_run0 : Option (Grid 12) := box12112_31_gram1271_run0Rows.map Grid.ofRows
private theorem box12112_31_gram1271_run0_eq : (box12112_31_gram1265_right.bind (run row12112Orientation.signs 6 0x706343107683603240314310)) = box12112_31_gram1271_run0 := by decide +kernel

private theorem box12112_31_gram1271_run : box12112_31_gram1265_right.bind (run row12112Orientation.signs 6 0x706343107683603240314310) = box12112_31_gram1271_run0 :=
  box12112_31_gram1271_run0_eq

private def box12112_31_gram1271_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram1271_run0 0 0 2 8 (-86448839603444) false).map Grid.toRows)
private def box12112_31_gram1271_left : Option (Grid 12) := box12112_31_gram1271_leftRows.map Grid.ofRows
private theorem box12112_31_gram1271_left_eq : splitChild? row12112Orientation.signs box12112_31_gram1271_run0 0 0 2 8 (-86448839603444) false = box12112_31_gram1271_left := by decide +kernel

private def box12112_31_gram1271_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram1271_run0 0 0 2 8 (-86448839603444) true).map Grid.toRows)
private def box12112_31_gram1271_right : Option (Grid 12) := box12112_31_gram1271_rightRows.map Grid.ofRows
private theorem box12112_31_gram1271_right_eq : splitChild? row12112Orientation.signs box12112_31_gram1271_run0 0 0 2 8 (-86448839603444) true = box12112_31_gram1271_right := by decide +kernel

private theorem box12112_31_gram1272_run : box12112_31_gram1271_left.bind (run row12112Orientation.signs 0 0x0) = box12112_31_gram1271_left :=
  run_from_zero row12112Orientation.signs 0 box12112_31_gram1271_left

private def box12112_31_gram1272_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram1271_left 0 0 2 3 (99639504804146) false).map Grid.toRows)
private def box12112_31_gram1272_left : Option (Grid 12) := box12112_31_gram1272_leftRows.map Grid.ofRows
private theorem box12112_31_gram1272_left_eq : splitChild? row12112Orientation.signs box12112_31_gram1271_left 0 0 2 3 (99639504804146) false = box12112_31_gram1272_left := by decide +kernel

private def box12112_31_gram1272_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram1271_left 0 0 2 3 (99639504804146) true).map Grid.toRows)
private def box12112_31_gram1272_right : Option (Grid 12) := box12112_31_gram1272_rightRows.map Grid.ofRows
private theorem box12112_31_gram1272_right_eq : splitChild? row12112Orientation.signs box12112_31_gram1271_left 0 0 2 3 (99639504804146) true = box12112_31_gram1272_right := by decide +kernel

private def box12112_31_gram1273_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram1272_left.bind (run row12112Orientation.signs 9 0x619464304063916261326032403143212130))).map Grid.toRows)
private def box12112_31_gram1273_run0 : Option (Grid 12) := box12112_31_gram1273_run0Rows.map Grid.ofRows
private theorem box12112_31_gram1273_run0_eq : (box12112_31_gram1272_left.bind (run row12112Orientation.signs 9 0x619464304063916261326032403143212130)) = box12112_31_gram1273_run0 := by decide +kernel

private theorem box12112_31_gram1273_run : box12112_31_gram1272_left.bind (run row12112Orientation.signs 9 0x619464304063916261326032403143212130) = box12112_31_gram1273_run0 :=
  box12112_31_gram1273_run0_eq

def box12112_31_gram1273 : Tree 12 := .close 9 0x619464304063916261326032403143212130
private theorem box12112_31_gram1273_checked : box12112_31_gram1273.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram1272_left = true :=
  Tree.checkToFrom_close_eq box12112_31_gram1273_run (by decide +kernel)

private def box12112_31_gram1274_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram1272_right.bind (run row12112Orientation.signs 10 0x6194916261326430321040314321431040212130))).map Grid.toRows)
private def box12112_31_gram1274_run0 : Option (Grid 12) := box12112_31_gram1274_run0Rows.map Grid.ofRows
private theorem box12112_31_gram1274_run0_eq : (box12112_31_gram1272_right.bind (run row12112Orientation.signs 10 0x6194916261326430321040314321431040212130)) = box12112_31_gram1274_run0 := by decide +kernel

private theorem box12112_31_gram1274_run : box12112_31_gram1272_right.bind (run row12112Orientation.signs 10 0x6194916261326430321040314321431040212130) = box12112_31_gram1274_run0 :=
  box12112_31_gram1274_run0_eq

def box12112_31_gram1274 : Tree 12 := .close 10 0x6194916261326430321040314321431040212130
private theorem box12112_31_gram1274_checked : box12112_31_gram1274.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram1272_right = true :=
  Tree.checkToFrom_close_eq box12112_31_gram1274_run (by decide +kernel)

def box12112_31_gram1272 : Tree 12 := .split 0 0x0 2 3 (99639504804146) box12112_31_gram1273 box12112_31_gram1274
private theorem box12112_31_gram1272_checked : box12112_31_gram1272.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram1271_left = true :=
  Tree.checkToFrom_split_eq box12112_31_gram1272_run box12112_31_gram1272_left_eq box12112_31_gram1272_right_eq box12112_31_gram1273_checked box12112_31_gram1274_checked

private def box12112_31_gram1275_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram1271_right.bind (run row12112Orientation.signs 19 0x8632864184216430423086738163845361827632813240314321813086204285728380327280))).map Grid.toRows)
private def box12112_31_gram1275_run0 : Option (Grid 12) := box12112_31_gram1275_run0Rows.map Grid.ofRows
private theorem box12112_31_gram1275_run0_eq : (box12112_31_gram1271_right.bind (run row12112Orientation.signs 19 0x8632864184216430423086738163845361827632813240314321813086204285728380327280)) = box12112_31_gram1275_run0 := by decide +kernel

private theorem box12112_31_gram1275_run : box12112_31_gram1271_right.bind (run row12112Orientation.signs 19 0x8632864184216430423086738163845361827632813240314321813086204285728380327280) = box12112_31_gram1275_run0 :=
  box12112_31_gram1275_run0_eq

def box12112_31_gram1275 : Tree 12 := .close 19 0x8632864184216430423086738163845361827632813240314321813086204285728380327280
private theorem box12112_31_gram1275_checked : box12112_31_gram1275.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram1271_right = true :=
  Tree.checkToFrom_close_eq box12112_31_gram1275_run (by decide +kernel)

def box12112_31_gram1271 : Tree 12 := .split 6 0x706343107683603240314310 2 8 (-86448839603444) box12112_31_gram1272 box12112_31_gram1275
private theorem box12112_31_gram1271_checked : box12112_31_gram1271.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram1265_right = true :=
  Tree.checkToFrom_split_eq box12112_31_gram1271_run box12112_31_gram1271_left_eq box12112_31_gram1271_right_eq box12112_31_gram1272_checked box12112_31_gram1275_checked

def box12112_31_gram1265 : Tree 12 := .split 2 0x40214285 3 6 (57385793225457) box12112_31_gram1266 box12112_31_gram1271
private theorem box12112_31_gram1265_checked : box12112_31_gram1265.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram1253_right = true :=
  Tree.checkToFrom_split_eq box12112_31_gram1265_run box12112_31_gram1265_left_eq box12112_31_gram1265_right_eq box12112_31_gram1266_checked box12112_31_gram1271_checked

def box12112_31_gram1253 : Tree 12 := .split 9 0x916393625132927151205062653261326032 2 8 (-97653386698534) box12112_31_gram1254 box12112_31_gram1265
private theorem box12112_31_gram1253_checked : box12112_31_gram1253.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram1231_right = true :=
  Tree.checkToFrom_split_eq box12112_31_gram1253_run box12112_31_gram1253_left_eq box12112_31_gram1253_right_eq box12112_31_gram1254_checked box12112_31_gram1265_checked

def box12112_31_gram1231 : Tree 12 := .split 2 0x72836582 3 6 (45669403654382) box12112_31_gram1232 box12112_31_gram1253
private theorem box12112_31_gram1231_checked : box12112_31_gram1231.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram1230_left = true :=
  Tree.checkToFrom_split_eq box12112_31_gram1231_run box12112_31_gram1231_left_eq box12112_31_gram1231_right_eq box12112_31_gram1232_checked box12112_31_gram1253_checked

private def box12112_31_gram1276_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram1230_right.bind (run row12112Orientation.signs 8 0x80418431403184214321402142858132))).map Grid.toRows)
private def box12112_31_gram1276_run0 : Option (Grid 12) := box12112_31_gram1276_run0Rows.map Grid.ofRows
private theorem box12112_31_gram1276_run0_eq : (box12112_31_gram1230_right.bind (run row12112Orientation.signs 8 0x80418431403184214321402142858132)) = box12112_31_gram1276_run0 := by decide +kernel

private theorem box12112_31_gram1276_run : box12112_31_gram1230_right.bind (run row12112Orientation.signs 8 0x80418431403184214321402142858132) = box12112_31_gram1276_run0 :=
  box12112_31_gram1276_run0_eq

def box12112_31_gram1276 : Tree 12 := .close 8 0x80418431403184214321402142858132
private theorem box12112_31_gram1276_checked : box12112_31_gram1276.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram1230_right = true :=
  Tree.checkToFrom_close_eq box12112_31_gram1276_run (by decide +kernel)

def box12112_31_gram1230 : Tree 12 := .split 1 0x8673 2 8 (-75244292508353) box12112_31_gram1231 box12112_31_gram1276
private theorem box12112_31_gram1230_checked : box12112_31_gram1230.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram1229_left = true :=
  Tree.checkToFrom_split_eq box12112_31_gram1230_run box12112_31_gram1230_left_eq box12112_31_gram1230_right_eq box12112_31_gram1231_checked box12112_31_gram1276_checked

private def box12112_31_gram1277_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram1229_right.bind (run row12112Orientation.signs 3 0x768386736132))).map Grid.toRows)
private def box12112_31_gram1277_run0 : Option (Grid 12) := box12112_31_gram1277_run0Rows.map Grid.ofRows
private theorem box12112_31_gram1277_run0_eq : (box12112_31_gram1229_right.bind (run row12112Orientation.signs 3 0x768386736132)) = box12112_31_gram1277_run0 := by decide +kernel

private theorem box12112_31_gram1277_run : box12112_31_gram1229_right.bind (run row12112Orientation.signs 3 0x768386736132) = box12112_31_gram1277_run0 :=
  box12112_31_gram1277_run0_eq

private def box12112_31_gram1277_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram1277_run0 0 0 2 8 (-75244292508353) false).map Grid.toRows)
private def box12112_31_gram1277_left : Option (Grid 12) := box12112_31_gram1277_leftRows.map Grid.ofRows
private theorem box12112_31_gram1277_left_eq : splitChild? row12112Orientation.signs box12112_31_gram1277_run0 0 0 2 8 (-75244292508353) false = box12112_31_gram1277_left := by decide +kernel

private def box12112_31_gram1277_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram1277_run0 0 0 2 8 (-75244292508353) true).map Grid.toRows)
private def box12112_31_gram1277_right : Option (Grid 12) := box12112_31_gram1277_rightRows.map Grid.ofRows
private theorem box12112_31_gram1277_right_eq : splitChild? row12112Orientation.signs box12112_31_gram1277_run0 0 0 2 8 (-75244292508353) true = box12112_31_gram1277_right := by decide +kernel

private def box12112_31_gram1278_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram1277_left.bind (run row12112Orientation.signs 3 0x927172836582))).map Grid.toRows)
private def box12112_31_gram1278_run0 : Option (Grid 12) := box12112_31_gram1278_run0Rows.map Grid.ofRows
private theorem box12112_31_gram1278_run0_eq : (box12112_31_gram1277_left.bind (run row12112Orientation.signs 3 0x927172836582)) = box12112_31_gram1278_run0 := by decide +kernel

private theorem box12112_31_gram1278_run : box12112_31_gram1277_left.bind (run row12112Orientation.signs 3 0x927172836582) = box12112_31_gram1278_run0 :=
  box12112_31_gram1278_run0_eq

private def box12112_31_gram1278_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram1278_run0 0 0 3 6 (92534961938684) false).map Grid.toRows)
private def box12112_31_gram1278_left : Option (Grid 12) := box12112_31_gram1278_leftRows.map Grid.ofRows
private theorem box12112_31_gram1278_left_eq : splitChild? row12112Orientation.signs box12112_31_gram1278_run0 0 0 3 6 (92534961938684) false = box12112_31_gram1278_left := by decide +kernel

private def box12112_31_gram1278_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram1278_run0 0 0 3 6 (92534961938684) true).map Grid.toRows)
private def box12112_31_gram1278_right : Option (Grid 12) := box12112_31_gram1278_rightRows.map Grid.ofRows
private theorem box12112_31_gram1278_right_eq : splitChild? row12112Orientation.signs box12112_31_gram1278_run0 0 0 3 6 (92534961938684) true = box12112_31_gram1278_right := by decide +kernel

private def box12112_31_gram1279_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram1278_left.bind (run row12112Orientation.signs 18 0xb387b860916292714251726391625132b120512076839163b06350639362653261326032))).map Grid.toRows)
private def box12112_31_gram1279_run0 : Option (Grid 12) := box12112_31_gram1279_run0Rows.map Grid.ofRows
private theorem box12112_31_gram1279_run0_eq : (box12112_31_gram1278_left.bind (run row12112Orientation.signs 18 0xb387b860916292714251726391625132b120512076839163b06350639362653261326032)) = box12112_31_gram1279_run0 := by decide +kernel

private theorem box12112_31_gram1279_run : box12112_31_gram1278_left.bind (run row12112Orientation.signs 18 0xb387b860916292714251726391625132b120512076839163b06350639362653261326032) = box12112_31_gram1279_run0 :=
  box12112_31_gram1279_run0_eq

private def box12112_31_gram1279_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram1279_run0 0 0 2 8 (-97653386698534) false).map Grid.toRows)
private def box12112_31_gram1279_left : Option (Grid 12) := box12112_31_gram1279_leftRows.map Grid.ofRows
private theorem box12112_31_gram1279_left_eq : splitChild? row12112Orientation.signs box12112_31_gram1279_run0 0 0 2 8 (-97653386698534) false = box12112_31_gram1279_left := by decide +kernel

private def box12112_31_gram1279_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram1279_run0 0 0 2 8 (-97653386698534) true).map Grid.toRows)
private def box12112_31_gram1279_right : Option (Grid 12) := box12112_31_gram1279_rightRows.map Grid.ofRows
private theorem box12112_31_gram1279_right_eq : splitChild? row12112Orientation.signs box12112_31_gram1279_run0 0 0 2 8 (-97653386698534) true = box12112_31_gram1279_right := by decide +kernel

private def box12112_31_gram1280_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram1279_left.bind (run row12112Orientation.signs 9 0x4210b3874031b860b0634391936292717283))).map Grid.toRows)
private def box12112_31_gram1280_run0 : Option (Grid 12) := box12112_31_gram1280_run0Rows.map Grid.ofRows
private theorem box12112_31_gram1280_run0_eq : (box12112_31_gram1279_left.bind (run row12112Orientation.signs 9 0x4210b3874031b860b0634391936292717283)) = box12112_31_gram1280_run0 := by decide +kernel

private theorem box12112_31_gram1280_run : box12112_31_gram1279_left.bind (run row12112Orientation.signs 9 0x4210b3874031b860b0634391936292717283) = box12112_31_gram1280_run0 :=
  box12112_31_gram1280_run0_eq

private def box12112_31_gram1280_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram1280_run0 0 0 3 6 (80818572367608) false).map Grid.toRows)
private def box12112_31_gram1280_left : Option (Grid 12) := box12112_31_gram1280_leftRows.map Grid.ofRows
private theorem box12112_31_gram1280_left_eq : splitChild? row12112Orientation.signs box12112_31_gram1280_run0 0 0 3 6 (80818572367608) false = box12112_31_gram1280_left := by decide +kernel

private def box12112_31_gram1280_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram1280_run0 0 0 3 6 (80818572367608) true).map Grid.toRows)
private def box12112_31_gram1280_right : Option (Grid 12) := box12112_31_gram1280_rightRows.map Grid.ofRows
private theorem box12112_31_gram1280_right_eq : splitChild? row12112Orientation.signs box12112_31_gram1280_run0 0 0 3 6 (80818572367608) true = box12112_31_gram1280_right := by decide +kernel

private def box12112_31_gram1281_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram1280_left.bind (run row12112Orientation.signs 32 0xb172b142b432b2614261326143214230b387b1a4a1946194a9649164b873b463b172b342a142a632b4326432b2614261a2414031a321432164304230b3876194a1544263b172403154214321b86064304230b263b0634063643240314321b3874391b860b063916261326032))).map Grid.toRows)
private def box12112_31_gram1281_run0 : Option (Grid 12) := box12112_31_gram1281_run0Rows.map Grid.ofRows
private theorem box12112_31_gram1281_run0_eq : (box12112_31_gram1280_left.bind (run row12112Orientation.signs 32 0xb172b142b432b2614261326143214230b387b1a4a1946194a9649164b873b463b172b342a142a632b4326432b2614261a2414031a321432164304230b3876194a1544263b172403154214321b86064304230b263b0634063643240314321b3874391b860b063916261326032)) = box12112_31_gram1281_run0 := by decide +kernel

private def box12112_31_gram1281_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram1281_run0.bind (run row12112Orientation.signs 22 0xb172b142b432b2614261326143214230b387b1a4a1946194a9649164b873b463b172b342a142a632b4326432))).map Grid.toRows)
private def box12112_31_gram1281_run32 : Option (Grid 12) := box12112_31_gram1281_run32Rows.map Grid.ofRows
private theorem box12112_31_gram1281_run32_eq : (box12112_31_gram1281_run0.bind (run row12112Orientation.signs 22 0xb172b142b432b2614261326143214230b387b1a4a1946194a9649164b873b463b172b342a142a632b4326432)) = box12112_31_gram1281_run32 := by decide +kernel

private theorem box12112_31_gram1281_run : box12112_31_gram1280_left.bind (run row12112Orientation.signs 54 0xb172b142b432b2614261326143214230b387b1a4a1946194a9649164b873b463b172b342a142a632b4326432b2614261a2414031a321432164304230b3876194a1544263b172403154214321b86064304230b263b0634063643240314321b3874391b860b063916261326032) = box12112_31_gram1281_run32 :=
  run_from_eq row12112Orientation.signs 32 22 0xb172b142b432b2614261326143214230b387b1a4a1946194a9649164b873b463b172b342a142a632b4326432b2614261a2414031a321432164304230b3876194a1544263b172403154214321b86064304230b263b0634063643240314321b3874391b860b063916261326032 box12112_31_gram1281_run0_eq (box12112_31_gram1281_run32_eq)

def box12112_31_gram1281 : Tree 12 := .close 54 0xb172b142b432b2614261326143214230b387b1a4a1946194a9649164b873b463b172b342a142a632b4326432b2614261a2414031a321432164304230b3876194a1544263b172403154214321b86064304230b263b0634063643240314321b3874391b860b063916261326032
private theorem box12112_31_gram1281_checked : box12112_31_gram1281.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram1280_left = true :=
  Tree.checkToFrom_close_eq box12112_31_gram1281_run (by decide +kernel)

private def box12112_31_gram1282_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram1280_right.bind (run row12112Orientation.signs 32 0x632161b776b371b2b172b342b142b432b2614261762143214230b387b1a4a19461949164b8734263b172b342a142b4324031432164304230b263426340634031432164304230b387b86340314321439193626032))).map Grid.toRows)
private def box12112_31_gram1282_run0 : Option (Grid 12) := box12112_31_gram1282_run0Rows.map Grid.ofRows
private theorem box12112_31_gram1282_run0_eq : (box12112_31_gram1280_right.bind (run row12112Orientation.signs 32 0x632161b776b371b2b172b342b142b432b2614261762143214230b387b1a4a19461949164b8734263b172b342a142b4324031432164304230b263426340634031432164304230b387b86340314321439193626032)) = box12112_31_gram1282_run0 := by decide +kernel

private def box12112_31_gram1282_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram1282_run0.bind (run row12112Orientation.signs 10 0x632161b776b371b2b172b342b142b432b2614261))).map Grid.toRows)
private def box12112_31_gram1282_run32 : Option (Grid 12) := box12112_31_gram1282_run32Rows.map Grid.ofRows
private theorem box12112_31_gram1282_run32_eq : (box12112_31_gram1282_run0.bind (run row12112Orientation.signs 10 0x632161b776b371b2b172b342b142b432b2614261)) = box12112_31_gram1282_run32 := by decide +kernel

private theorem box12112_31_gram1282_run : box12112_31_gram1280_right.bind (run row12112Orientation.signs 42 0x632161b776b371b2b172b342b142b432b2614261762143214230b387b1a4a19461949164b8734263b172b342a142b4324031432164304230b263426340634031432164304230b387b86340314321439193626032) = box12112_31_gram1282_run32 :=
  run_from_eq row12112Orientation.signs 32 10 0x632161b776b371b2b172b342b142b432b2614261762143214230b387b1a4a19461949164b8734263b172b342a142b4324031432164304230b263426340634031432164304230b387b86340314321439193626032 box12112_31_gram1282_run0_eq (box12112_31_gram1282_run32_eq)

def box12112_31_gram1282 : Tree 12 := .close 42 0x632161b776b371b2b172b342b142b432b2614261762143214230b387b1a4a19461949164b8734263b172b342a142b4324031432164304230b263426340634031432164304230b387b86340314321439193626032
private theorem box12112_31_gram1282_checked : box12112_31_gram1282.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram1280_right = true :=
  Tree.checkToFrom_close_eq box12112_31_gram1282_run (by decide +kernel)

def box12112_31_gram1280 : Tree 12 := .split 9 0x4210b3874031b860b0634391936292717283 3 6 (80818572367608) box12112_31_gram1281 box12112_31_gram1282
private theorem box12112_31_gram1280_checked : box12112_31_gram1280.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram1279_left = true :=
  Tree.checkToFrom_split_eq box12112_31_gram1280_run box12112_31_gram1280_left_eq box12112_31_gram1280_right_eq box12112_31_gram1281_checked box12112_31_gram1282_checked

private def box12112_31_gram1283_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram1279_right.bind (run row12112Orientation.signs 23 0x4031431040314310b3874031b8604310b06340314310b3874031b8604310b06340314310b3874021b8604285b063))).map Grid.toRows)
private def box12112_31_gram1283_run0 : Option (Grid 12) := box12112_31_gram1283_run0Rows.map Grid.ofRows
private theorem box12112_31_gram1283_run0_eq : (box12112_31_gram1279_right.bind (run row12112Orientation.signs 23 0x4031431040314310b3874031b8604310b06340314310b3874031b8604310b06340314310b3874021b8604285b063)) = box12112_31_gram1283_run0 := by decide +kernel

private theorem box12112_31_gram1283_run : box12112_31_gram1279_right.bind (run row12112Orientation.signs 23 0x4031431040314310b3874031b8604310b06340314310b3874031b8604310b06340314310b3874021b8604285b063) = box12112_31_gram1283_run0 :=
  box12112_31_gram1283_run0_eq

private def box12112_31_gram1283_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram1283_run0 0 0 3 6 (80818572367608) false).map Grid.toRows)
private def box12112_31_gram1283_left : Option (Grid 12) := box12112_31_gram1283_leftRows.map Grid.ofRows
private theorem box12112_31_gram1283_left_eq : splitChild? row12112Orientation.signs box12112_31_gram1283_run0 0 0 3 6 (80818572367608) false = box12112_31_gram1283_left := by decide +kernel

private def box12112_31_gram1283_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram1283_run0 0 0 3 6 (80818572367608) true).map Grid.toRows)
private def box12112_31_gram1283_right : Option (Grid 12) := box12112_31_gram1283_rightRows.map Grid.ofRows
private theorem box12112_31_gram1283_right_eq : splitChild? row12112Orientation.signs box12112_31_gram1283_run0 0 0 3 6 (80818572367608) true = box12112_31_gram1283_right := by decide +kernel

private def box12112_31_gram1284_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram1283_left.bind (run row12112Orientation.signs 32 0xb172b142b432b2614261326143214230b387b1a4a19461949164a954b873b463426395825482b172b342a142b4326432b261926142614031432164304230b38761944263b17240314321b86064304230b263b06340634031432172804210b3877263706343914031b86043107683b063936291626132603240314310))).map Grid.toRows)
private def box12112_31_gram1284_run0 : Option (Grid 12) := box12112_31_gram1284_run0Rows.map Grid.ofRows
private theorem box12112_31_gram1284_run0_eq : (box12112_31_gram1283_left.bind (run row12112Orientation.signs 32 0xb172b142b432b2614261326143214230b387b1a4a19461949164a954b873b463426395825482b172b342a142b4326432b261926142614031432164304230b38761944263b17240314321b86064304230b263b06340634031432172804210b3877263706343914031b86043107683b063936291626132603240314310)) = box12112_31_gram1284_run0 := by decide +kernel

private def box12112_31_gram1284_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram1284_run0.bind (run row12112Orientation.signs 30 0xb172b142b432b2614261326143214230b387b1a4a19461949164a954b873b463426395825482b172b342a142b4326432b26192614261403143216430))).map Grid.toRows)
private def box12112_31_gram1284_run32 : Option (Grid 12) := box12112_31_gram1284_run32Rows.map Grid.ofRows
private theorem box12112_31_gram1284_run32_eq : (box12112_31_gram1284_run0.bind (run row12112Orientation.signs 30 0xb172b142b432b2614261326143214230b387b1a4a19461949164a954b873b463426395825482b172b342a142b4326432b26192614261403143216430)) = box12112_31_gram1284_run32 := by decide +kernel

private theorem box12112_31_gram1284_run : box12112_31_gram1283_left.bind (run row12112Orientation.signs 62 0xb172b142b432b2614261326143214230b387b1a4a19461949164a954b873b463426395825482b172b342a142b4326432b261926142614031432164304230b38761944263b17240314321b86064304230b263b06340634031432172804210b3877263706343914031b86043107683b063936291626132603240314310) = box12112_31_gram1284_run32 :=
  run_from_eq row12112Orientation.signs 32 30 0xb172b142b432b2614261326143214230b387b1a4a19461949164a954b873b463426395825482b172b342a142b4326432b261926142614031432164304230b38761944263b17240314321b86064304230b263b06340634031432172804210b3877263706343914031b86043107683b063936291626132603240314310 box12112_31_gram1284_run0_eq (box12112_31_gram1284_run32_eq)

def box12112_31_gram1284 : Tree 12 := .close 62 0xb172b142b432b2614261326143214230b387b1a4a19461949164a954b873b463426395825482b172b342a142b4326432b261926142614031432164304230b38761944263b17240314321b86064304230b263b06340634031432172804210b3877263706343914031b86043107683b063936291626132603240314310
private theorem box12112_31_gram1284_checked : box12112_31_gram1284.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram1283_left = true :=
  Tree.checkToFrom_close_eq box12112_31_gram1284_run (by decide +kernel)

private def box12112_31_gram1285_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram1283_right.bind (run row12112Orientation.signs 32 0x40b770b6b074b073b463b06370634063764374b2b372b342b432b2614261403176217421432164304230b387b1a4a19461949164a9547483b8734263406395825482b172b342a142b43292614031432164304230b263426340634031432164304230b387b8634031432172804210b387b8637263706343919271b3877683b86372639362916261326032))).map Grid.toRows)
private def box12112_31_gram1285_run0 : Option (Grid 12) := box12112_31_gram1285_run0Rows.map Grid.ofRows
private theorem box12112_31_gram1285_run0_eq : (box12112_31_gram1283_right.bind (run row12112Orientation.signs 32 0x40b770b6b074b073b463b06370634063764374b2b372b342b432b2614261403176217421432164304230b387b1a4a19461949164a9547483b8734263406395825482b172b342a142b43292614031432164304230b263426340634031432164304230b387b8634031432172804210b387b8637263706343919271b3877683b86372639362916261326032)) = box12112_31_gram1285_run0 := by decide +kernel

private def box12112_31_gram1285_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram1285_run0.bind (run row12112Orientation.signs 32 0x40b770b6b074b073b463b06370634063764374b2b372b342b432b2614261403176217421432164304230b387b1a4a19461949164a9547483b8734263406395825482b172b342a142b432))).map Grid.toRows)
private def box12112_31_gram1285_run32 : Option (Grid 12) := box12112_31_gram1285_run32Rows.map Grid.ofRows
private theorem box12112_31_gram1285_run32_eq : (box12112_31_gram1285_run0.bind (run row12112Orientation.signs 32 0x40b770b6b074b073b463b06370634063764374b2b372b342b432b2614261403176217421432164304230b387b1a4a19461949164a9547483b8734263406395825482b172b342a142b432)) = box12112_31_gram1285_run32 := by decide +kernel

private def box12112_31_gram1285_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram1285_run32.bind (run row12112Orientation.signs 5 0x40b770b6b074b073b463))).map Grid.toRows)
private def box12112_31_gram1285_run64 : Option (Grid 12) := box12112_31_gram1285_run64Rows.map Grid.ofRows
private theorem box12112_31_gram1285_run64_eq : (box12112_31_gram1285_run32.bind (run row12112Orientation.signs 5 0x40b770b6b074b073b463)) = box12112_31_gram1285_run64 := by decide +kernel

private theorem box12112_31_gram1285_run : box12112_31_gram1283_right.bind (run row12112Orientation.signs 69 0x40b770b6b074b073b463b06370634063764374b2b372b342b432b2614261403176217421432164304230b387b1a4a19461949164a9547483b8734263406395825482b172b342a142b43292614031432164304230b263426340634031432164304230b387b8634031432172804210b387b8637263706343919271b3877683b86372639362916261326032) = box12112_31_gram1285_run64 :=
  run_from_eq row12112Orientation.signs 32 37 0x40b770b6b074b073b463b06370634063764374b2b372b342b432b2614261403176217421432164304230b387b1a4a19461949164a9547483b8734263406395825482b172b342a142b43292614031432164304230b263426340634031432164304230b387b8634031432172804210b387b8637263706343919271b3877683b86372639362916261326032 box12112_31_gram1285_run0_eq (run_from_eq row12112Orientation.signs 32 5 0x40b770b6b074b073b463b06370634063764374b2b372b342b432b2614261403176217421432164304230b387b1a4a19461949164a9547483b8734263406395825482b172b342a142b432 box12112_31_gram1285_run32_eq (box12112_31_gram1285_run64_eq))

def box12112_31_gram1285 : Tree 12 := .close 69 0x40b770b6b074b073b463b06370634063764374b2b372b342b432b2614261403176217421432164304230b387b1a4a19461949164a9547483b8734263406395825482b172b342a142b43292614031432164304230b263426340634031432164304230b387b8634031432172804210b387b8637263706343919271b3877683b86372639362916261326032
private theorem box12112_31_gram1285_checked : box12112_31_gram1285.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram1283_right = true :=
  Tree.checkToFrom_close_eq box12112_31_gram1285_run (by decide +kernel)

def box12112_31_gram1283 : Tree 12 := .split 23 0x4031431040314310b3874031b8604310b06340314310b3874031b8604310b06340314310b3874021b8604285b063 3 6 (80818572367608) box12112_31_gram1284 box12112_31_gram1285
private theorem box12112_31_gram1283_checked : box12112_31_gram1283.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram1279_right = true :=
  Tree.checkToFrom_split_eq box12112_31_gram1283_run box12112_31_gram1283_left_eq box12112_31_gram1283_right_eq box12112_31_gram1284_checked box12112_31_gram1285_checked

def box12112_31_gram1279 : Tree 12 := .split 18 0xb387b860916292714251726391625132b120512076839163b06350639362653261326032 2 8 (-97653386698534) box12112_31_gram1280 box12112_31_gram1283
private theorem box12112_31_gram1279_checked : box12112_31_gram1279.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram1278_left = true :=
  Tree.checkToFrom_split_eq box12112_31_gram1279_run box12112_31_gram1279_left_eq box12112_31_gram1279_right_eq box12112_31_gram1280_checked box12112_31_gram1283_checked

private def box12112_31_gram1286_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram1278_right.bind (run row12112Orientation.signs 32 0x6194917474b272b142b1b271b241b421742171b2b172b14272b1b261643042304296b172b1426432b2614031b4214321402142304296b1a4b172a1426432b2614031b421432142304296b1a4a154b172a142b43240315421432164304230b3874296b863b2636432403143214230b387403143214210b863439142514031726393629162513243919271b1205120b3877683b8637263b063506393629162653261326032))).map Grid.toRows)
private def box12112_31_gram1286_run0 : Option (Grid 12) := box12112_31_gram1286_run0Rows.map Grid.ofRows
private theorem box12112_31_gram1286_run0_eq : (box12112_31_gram1278_right.bind (run row12112Orientation.signs 32 0x6194917474b272b142b1b271b241b421742171b2b172b14272b1b261643042304296b172b1426432b2614031b4214321402142304296b1a4b172a1426432b2614031b421432142304296b1a4a154b172a142b43240315421432164304230b3874296b863b2636432403143214230b387403143214210b863439142514031726393629162513243919271b1205120b3877683b8637263b063506393629162653261326032)) = box12112_31_gram1286_run0 := by decide +kernel

private def box12112_31_gram1286_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram1286_run0.bind (run row12112Orientation.signs 32 0x6194917474b272b142b1b271b241b421742171b2b172b14272b1b261643042304296b172b1426432b2614031b4214321402142304296b1a4b172a1426432b2614031b421432142304296b1a4a154b172a142b43240315421432164304230b3874296b863))).map Grid.toRows)
private def box12112_31_gram1286_run32 : Option (Grid 12) := box12112_31_gram1286_run32Rows.map Grid.ofRows
private theorem box12112_31_gram1286_run32_eq : (box12112_31_gram1286_run0.bind (run row12112Orientation.signs 32 0x6194917474b272b142b1b271b241b421742171b2b172b14272b1b261643042304296b172b1426432b2614031b4214321402142304296b1a4b172a1426432b2614031b421432142304296b1a4a154b172a142b43240315421432164304230b3874296b863)) = box12112_31_gram1286_run32 := by decide +kernel

private def box12112_31_gram1286_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram1286_run32.bind (run row12112Orientation.signs 18 0x6194917474b272b142b1b271b241b421742171b2b172b14272b1b261643042304296b172))).map Grid.toRows)
private def box12112_31_gram1286_run64 : Option (Grid 12) := box12112_31_gram1286_run64Rows.map Grid.ofRows
private theorem box12112_31_gram1286_run64_eq : (box12112_31_gram1286_run32.bind (run row12112Orientation.signs 18 0x6194917474b272b142b1b271b241b421742171b2b172b14272b1b261643042304296b172)) = box12112_31_gram1286_run64 := by decide +kernel

private theorem box12112_31_gram1286_run : box12112_31_gram1278_right.bind (run row12112Orientation.signs 82 0x6194917474b272b142b1b271b241b421742171b2b172b14272b1b261643042304296b172b1426432b2614031b4214321402142304296b1a4b172a1426432b2614031b421432142304296b1a4a154b172a142b43240315421432164304230b3874296b863b2636432403143214230b387403143214210b863439142514031726393629162513243919271b1205120b3877683b8637263b063506393629162653261326032) = box12112_31_gram1286_run64 :=
  run_from_eq row12112Orientation.signs 32 50 0x6194917474b272b142b1b271b241b421742171b2b172b14272b1b261643042304296b172b1426432b2614031b4214321402142304296b1a4b172a1426432b2614031b421432142304296b1a4a154b172a142b43240315421432164304230b3874296b863b2636432403143214230b387403143214210b863439142514031726393629162513243919271b1205120b3877683b8637263b063506393629162653261326032 box12112_31_gram1286_run0_eq (run_from_eq row12112Orientation.signs 32 18 0x6194917474b272b142b1b271b241b421742171b2b172b14272b1b261643042304296b172b1426432b2614031b4214321402142304296b1a4b172a1426432b2614031b421432142304296b1a4a154b172a142b43240315421432164304230b3874296b863 box12112_31_gram1286_run32_eq (box12112_31_gram1286_run64_eq))

def box12112_31_gram1286 : Tree 12 := .close 82 0x6194917474b272b142b1b271b241b421742171b2b172b14272b1b261643042304296b172b1426432b2614031b4214321402142304296b1a4b172a1426432b2614031b421432142304296b1a4a154b172a142b43240315421432164304230b3874296b863b2636432403143214230b387403143214210b863439142514031726393629162513243919271b1205120b3877683b8637263b063506393629162653261326032
private theorem box12112_31_gram1286_checked : box12112_31_gram1286.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram1278_right = true :=
  Tree.checkToFrom_close_eq box12112_31_gram1286_run (by decide +kernel)

def box12112_31_gram1278 : Tree 12 := .split 3 0x927172836582 3 6 (92534961938684) box12112_31_gram1279 box12112_31_gram1286
private theorem box12112_31_gram1278_checked : box12112_31_gram1278.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram1277_left = true :=
  Tree.checkToFrom_split_eq box12112_31_gram1278_run box12112_31_gram1278_left_eq box12112_31_gram1278_right_eq box12112_31_gram1279_checked box12112_31_gram1286_checked

private def box12112_31_gram1287_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram1277_right.bind (run row12112Orientation.signs 3 0x862161838132))).map Grid.toRows)
private def box12112_31_gram1287_run0 : Option (Grid 12) := box12112_31_gram1287_run0Rows.map Grid.ofRows
private theorem box12112_31_gram1287_run0_eq : (box12112_31_gram1277_right.bind (run row12112Orientation.signs 3 0x862161838132)) = box12112_31_gram1287_run0 := by decide +kernel

private theorem box12112_31_gram1287_run : box12112_31_gram1277_right.bind (run row12112Orientation.signs 3 0x862161838132) = box12112_31_gram1287_run0 :=
  box12112_31_gram1287_run0_eq

def box12112_31_gram1287 : Tree 12 := .close 3 0x862161838132
private theorem box12112_31_gram1287_checked : box12112_31_gram1287.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram1277_right = true :=
  Tree.checkToFrom_close_eq box12112_31_gram1287_run (by decide +kernel)

def box12112_31_gram1277 : Tree 12 := .split 3 0x768386736132 2 8 (-75244292508353) box12112_31_gram1278 box12112_31_gram1287
private theorem box12112_31_gram1277_checked : box12112_31_gram1277.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram1229_right = true :=
  Tree.checkToFrom_split_eq box12112_31_gram1277_run box12112_31_gram1277_left_eq box12112_31_gram1277_right_eq box12112_31_gram1278_checked box12112_31_gram1287_checked

def box12112_31_gram1229 : Tree 12 := .split 17 0x21304210321021303210213032102130321021303210613021303210603272302130 3 6 (69102182796533) box12112_31_gram1230 box12112_31_gram1277
theorem box12112_31_gram1229_checked : box12112_31_gram1229.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram1039_right = true :=
  Tree.checkToFrom_split_eq box12112_31_gram1229_run box12112_31_gram1229_left_eq box12112_31_gram1229_right_eq box12112_31_gram1230_checked box12112_31_gram1277_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
