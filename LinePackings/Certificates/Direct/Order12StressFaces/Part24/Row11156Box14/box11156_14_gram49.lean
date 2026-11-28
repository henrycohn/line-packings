module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part24.Row11156Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part24.Row11156Box14.Bounds

/-! # Gram checks for row 11156 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box11156_14_gram49_run : box11156_14_gram27_right.bind (run row11156Orientation.signs 0 0x0) = box11156_14_gram27_right :=
  run_from_zero row11156Orientation.signs 0 box11156_14_gram27_right

private def box11156_14_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_14_gram27_right 0 0 3 4 (47975763900004) false).map Grid.toRows)
private def box11156_14_gram49_left : Option (Grid 12) := box11156_14_gram49_leftRows.map Grid.ofRows
private theorem box11156_14_gram49_left_eq : splitChild? row11156Orientation.signs box11156_14_gram27_right 0 0 3 4 (47975763900004) false = box11156_14_gram49_left := by decide +kernel

private def box11156_14_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_14_gram27_right 0 0 3 4 (47975763900004) true).map Grid.toRows)
private def box11156_14_gram49_right : Option (Grid 12) := box11156_14_gram49_rightRows.map Grid.ofRows
private theorem box11156_14_gram49_right_eq : splitChild? row11156Orientation.signs box11156_14_gram27_right 0 0 3 4 (47975763900004) true = box11156_14_gram49_right := by decide +kernel

private def box11156_14_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_14_gram49_left.bind (run row11156Orientation.signs 2 0x90414031))).map Grid.toRows)
private def box11156_14_gram50_run0 : Option (Grid 12) := box11156_14_gram50_run0Rows.map Grid.ofRows
private theorem box11156_14_gram50_run0_eq : (box11156_14_gram49_left.bind (run row11156Orientation.signs 2 0x90414031)) = box11156_14_gram50_run0 := by decide +kernel

private theorem box11156_14_gram50_run : box11156_14_gram49_left.bind (run row11156Orientation.signs 2 0x90414031) = box11156_14_gram50_run0 :=
  box11156_14_gram50_run0_eq

private def box11156_14_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_14_gram50_run0 0 0 3 6 (101722855118350) false).map Grid.toRows)
private def box11156_14_gram50_left : Option (Grid 12) := box11156_14_gram50_leftRows.map Grid.ofRows
private theorem box11156_14_gram50_left_eq : splitChild? row11156Orientation.signs box11156_14_gram50_run0 0 0 3 6 (101722855118350) false = box11156_14_gram50_left := by decide +kernel

private def box11156_14_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_14_gram50_run0 0 0 3 6 (101722855118350) true).map Grid.toRows)
private def box11156_14_gram50_right : Option (Grid 12) := box11156_14_gram50_rightRows.map Grid.ofRows
private theorem box11156_14_gram50_right_eq : splitChild? row11156Orientation.signs box11156_14_gram50_run0 0 0 3 6 (101722855118350) true = box11156_14_gram50_right := by decide +kernel

private def box11156_14_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_14_gram50_left.bind (run row11156Orientation.signs 2 0x93647163))).map Grid.toRows)
private def box11156_14_gram51_run0 : Option (Grid 12) := box11156_14_gram51_run0Rows.map Grid.ofRows
private theorem box11156_14_gram51_run0_eq : (box11156_14_gram50_left.bind (run row11156Orientation.signs 2 0x93647163)) = box11156_14_gram51_run0 := by decide +kernel

private theorem box11156_14_gram51_run : box11156_14_gram50_left.bind (run row11156Orientation.signs 2 0x93647163) = box11156_14_gram51_run0 :=
  box11156_14_gram51_run0_eq

private def box11156_14_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_14_gram51_run0 0 0 3 4 (38377063079357) false).map Grid.toRows)
private def box11156_14_gram51_left : Option (Grid 12) := box11156_14_gram51_leftRows.map Grid.ofRows
private theorem box11156_14_gram51_left_eq : splitChild? row11156Orientation.signs box11156_14_gram51_run0 0 0 3 4 (38377063079357) false = box11156_14_gram51_left := by decide +kernel

private def box11156_14_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_14_gram51_run0 0 0 3 4 (38377063079357) true).map Grid.toRows)
private def box11156_14_gram51_right : Option (Grid 12) := box11156_14_gram51_rightRows.map Grid.ofRows
private theorem box11156_14_gram51_right_eq : splitChild? row11156Orientation.signs box11156_14_gram51_run0 0 0 3 4 (38377063079357) true = box11156_14_gram51_right := by decide +kernel

private def box11156_14_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_14_gram51_left.bind (run row11156Orientation.signs 10 0xa398a3643240a098a67493647463904374314031))).map Grid.toRows)
private def box11156_14_gram52_run0 : Option (Grid 12) := box11156_14_gram52_run0Rows.map Grid.ofRows
private theorem box11156_14_gram52_run0_eq : (box11156_14_gram51_left.bind (run row11156Orientation.signs 10 0xa398a3643240a098a67493647463904374314031)) = box11156_14_gram52_run0 := by decide +kernel

private theorem box11156_14_gram52_run : box11156_14_gram51_left.bind (run row11156Orientation.signs 10 0xa398a3643240a098a67493647463904374314031) = box11156_14_gram52_run0 :=
  box11156_14_gram52_run0_eq

private def box11156_14_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_14_gram52_run0 0 0 3 6 (96512534199804) false).map Grid.toRows)
private def box11156_14_gram52_left : Option (Grid 12) := box11156_14_gram52_leftRows.map Grid.ofRows
private theorem box11156_14_gram52_left_eq : splitChild? row11156Orientation.signs box11156_14_gram52_run0 0 0 3 6 (96512534199804) false = box11156_14_gram52_left := by decide +kernel

private def box11156_14_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_14_gram52_run0 0 0 3 6 (96512534199804) true).map Grid.toRows)
private def box11156_14_gram52_right : Option (Grid 12) := box11156_14_gram52_rightRows.map Grid.ofRows
private theorem box11156_14_gram52_right_eq : splitChild? row11156Orientation.signs box11156_14_gram52_run0 0 0 3 6 (96512534199804) true = box11156_14_gram52_right := by decide +kernel

private def box11156_14_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_14_gram52_left.bind (run row11156Orientation.signs 9 0x87909043b4a5976493647463546370636043))).map Grid.toRows)
private def box11156_14_gram53_run0 : Option (Grid 12) := box11156_14_gram53_run0Rows.map Grid.ofRows
private theorem box11156_14_gram53_run0_eq : (box11156_14_gram52_left.bind (run row11156Orientation.signs 9 0x87909043b4a5976493647463546370636043)) = box11156_14_gram53_run0 := by decide +kernel

private theorem box11156_14_gram53_run : box11156_14_gram52_left.bind (run row11156Orientation.signs 9 0x87909043b4a5976493647463546370636043) = box11156_14_gram53_run0 :=
  box11156_14_gram53_run0_eq

private def box11156_14_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_14_gram53_run0 0 0 3 4 (33577712669033) false).map Grid.toRows)
private def box11156_14_gram53_left : Option (Grid 12) := box11156_14_gram53_leftRows.map Grid.ofRows
private theorem box11156_14_gram53_left_eq : splitChild? row11156Orientation.signs box11156_14_gram53_run0 0 0 3 4 (33577712669033) false = box11156_14_gram53_left := by decide +kernel

private def box11156_14_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_14_gram53_run0 0 0 3 4 (33577712669033) true).map Grid.toRows)
private def box11156_14_gram53_right : Option (Grid 12) := box11156_14_gram53_rightRows.map Grid.ofRows
private theorem box11156_14_gram53_right_eq : splitChild? row11156Orientation.signs box11156_14_gram53_run0 0 0 3 4 (33577712669033) true = box11156_14_gram53_right := by decide +kernel

private def box11156_14_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_14_gram53_left.bind (run row11156Orientation.signs 32 0x42b7b476b4a5b2a5b68565a4b854a254b873b3426521217054bab476b4a5b2a5b685a254b8737263a243b3426521321054bab4a6518651a4a1648763a643864321704276a38484937263726132613260a340a084b67493648493746370636543814361436043a3414031))).map Grid.toRows)
private def box11156_14_gram54_run0 : Option (Grid 12) := box11156_14_gram54_run0Rows.map Grid.ofRows
private theorem box11156_14_gram54_run0_eq : (box11156_14_gram53_left.bind (run row11156Orientation.signs 32 0x42b7b476b4a5b2a5b68565a4b854a254b873b3426521217054bab476b4a5b2a5b685a254b8737263a243b3426521321054bab4a6518651a4a1648763a643864321704276a38484937263726132613260a340a084b67493648493746370636543814361436043a3414031)) = box11156_14_gram54_run0 := by decide +kernel

private def box11156_14_gram54_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_14_gram54_run0.bind (run row11156Orientation.signs 21 0x42b7b476b4a5b2a5b68565a4b854a254b873b3426521217054bab476b4a5b2a5b685a254b8737263a243))).map Grid.toRows)
private def box11156_14_gram54_run32 : Option (Grid 12) := box11156_14_gram54_run32Rows.map Grid.ofRows
private theorem box11156_14_gram54_run32_eq : (box11156_14_gram54_run0.bind (run row11156Orientation.signs 21 0x42b7b476b4a5b2a5b68565a4b854a254b873b3426521217054bab476b4a5b2a5b685a254b8737263a243)) = box11156_14_gram54_run32 := by decide +kernel

private theorem box11156_14_gram54_run : box11156_14_gram53_left.bind (run row11156Orientation.signs 53 0x42b7b476b4a5b2a5b68565a4b854a254b873b3426521217054bab476b4a5b2a5b685a254b8737263a243b3426521321054bab4a6518651a4a1648763a643864321704276a38484937263726132613260a340a084b67493648493746370636543814361436043a3414031) = box11156_14_gram54_run32 :=
  run_from_eq row11156Orientation.signs 32 21 0x42b7b476b4a5b2a5b68565a4b854a254b873b3426521217054bab476b4a5b2a5b685a254b8737263a243b3426521321054bab4a6518651a4a1648763a643864321704276a38484937263726132613260a340a084b67493648493746370636543814361436043a3414031 box11156_14_gram54_run0_eq (box11156_14_gram54_run32_eq)

def box11156_14_gram54 : Tree 12 := .close 53 0x42b7b476b4a5b2a5b68565a4b854a254b873b3426521217054bab476b4a5b2a5b685a254b8737263a243b3426521321054bab4a6518651a4a1648763a643864321704276a38484937263726132613260a340a084b67493648493746370636543814361436043a3414031
private theorem box11156_14_gram54_checked : box11156_14_gram54.checkToFrom row11156Orientation.signs (fun _ => false) box11156_14_gram53_left = true :=
  Tree.checkToFrom_close_eq box11156_14_gram54_run (by decide +kernel)

private def box11156_14_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_14_gram53_right.bind (run row11156Orientation.signs 23 0x42b7b476b2a5b685a254b8738763726342638643a243b34272613240b4a5a38484937463546365436143a3414031))).map Grid.toRows)
private def box11156_14_gram55_run0 : Option (Grid 12) := box11156_14_gram55_run0Rows.map Grid.ofRows
private theorem box11156_14_gram55_run0_eq : (box11156_14_gram53_right.bind (run row11156Orientation.signs 23 0x42b7b476b2a5b685a254b8738763726342638643a243b34272613240b4a5a38484937463546365436143a3414031)) = box11156_14_gram55_run0 := by decide +kernel

private theorem box11156_14_gram55_run : box11156_14_gram53_right.bind (run row11156Orientation.signs 23 0x42b7b476b2a5b685a254b8738763726342638643a243b34272613240b4a5a38484937463546365436143a3414031) = box11156_14_gram55_run0 :=
  box11156_14_gram55_run0_eq

def box11156_14_gram55 : Tree 12 := .close 23 0x42b7b476b2a5b685a254b8738763726342638643a243b34272613240b4a5a38484937463546365436143a3414031
private theorem box11156_14_gram55_checked : box11156_14_gram55.checkToFrom row11156Orientation.signs (fun _ => false) box11156_14_gram53_right = true :=
  Tree.checkToFrom_close_eq box11156_14_gram55_run (by decide +kernel)

def box11156_14_gram53 : Tree 12 := .split 9 0x87909043b4a5976493647463546370636043 3 4 (33577712669033) box11156_14_gram54 box11156_14_gram55
private theorem box11156_14_gram53_checked : box11156_14_gram53.checkToFrom row11156Orientation.signs (fun _ => false) box11156_14_gram52_left = true :=
  Tree.checkToFrom_split_eq box11156_14_gram53_run box11156_14_gram53_left_eq box11156_14_gram53_right_eq box11156_14_gram54_checked box11156_14_gram55_checked

private def box11156_14_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_14_gram52_right.bind (run row11156Orientation.signs 15 0x2170a164a64372618790619491439043b4a5976493645463726370636043))).map Grid.toRows)
private def box11156_14_gram56_run0 : Option (Grid 12) := box11156_14_gram56_run0Rows.map Grid.ofRows
private theorem box11156_14_gram56_run0_eq : (box11156_14_gram52_right.bind (run row11156Orientation.signs 15 0x2170a164a64372618790619491439043b4a5976493645463726370636043)) = box11156_14_gram56_run0 := by decide +kernel

private theorem box11156_14_gram56_run : box11156_14_gram52_right.bind (run row11156Orientation.signs 15 0x2170a164a64372618790619491439043b4a5976493645463726370636043) = box11156_14_gram56_run0 :=
  box11156_14_gram56_run0_eq

private def box11156_14_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_14_gram56_run0 0 0 3 4 (33577712669033) false).map Grid.toRows)
private def box11156_14_gram56_left : Option (Grid 12) := box11156_14_gram56_leftRows.map Grid.ofRows
private theorem box11156_14_gram56_left_eq : splitChild? row11156Orientation.signs box11156_14_gram56_run0 0 0 3 4 (33577712669033) false = box11156_14_gram56_left := by decide +kernel

private def box11156_14_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_14_gram56_run0 0 0 3 4 (33577712669033) true).map Grid.toRows)
private def box11156_14_gram56_right : Option (Grid 12) := box11156_14_gram56_rightRows.map Grid.ofRows
private theorem box11156_14_gram56_right_eq : splitChild? row11156Orientation.signs box11156_14_gram56_run0 0 0 3 4 (33577712669033) true = box11156_14_gram56_right := by decide +kernel

private def box11156_14_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_14_gram56_left.bind (run row11156Orientation.signs 32 0x6342324042b7b476b4a5b2a5b68565a4b864a2547263a243b67165212170321054bab1a65186b476b68551a4a1647183b87387637263a64386438143b342b1422170a3403210a384a08484937263726132612170b1749364b673746372637063654361436043b342a34140313210))).map Grid.toRows)
private def box11156_14_gram57_run0 : Option (Grid 12) := box11156_14_gram57_run0Rows.map Grid.ofRows
private theorem box11156_14_gram57_run0_eq : (box11156_14_gram56_left.bind (run row11156Orientation.signs 32 0x6342324042b7b476b4a5b2a5b68565a4b864a2547263a243b67165212170321054bab1a65186b476b68551a4a1647183b87387637263a64386438143b342b1422170a3403210a384a08484937263726132612170b1749364b673746372637063654361436043b342a34140313210)) = box11156_14_gram57_run0 := by decide +kernel

private def box11156_14_gram57_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_14_gram57_run0.bind (run row11156Orientation.signs 23 0x6342324042b7b476b4a5b2a5b68565a4b864a2547263a243b67165212170321054bab1a65186b476b68551a4a164))).map Grid.toRows)
private def box11156_14_gram57_run32 : Option (Grid 12) := box11156_14_gram57_run32Rows.map Grid.ofRows
private theorem box11156_14_gram57_run32_eq : (box11156_14_gram57_run0.bind (run row11156Orientation.signs 23 0x6342324042b7b476b4a5b2a5b68565a4b864a2547263a243b67165212170321054bab1a65186b476b68551a4a164)) = box11156_14_gram57_run32 := by decide +kernel

private theorem box11156_14_gram57_run : box11156_14_gram56_left.bind (run row11156Orientation.signs 55 0x6342324042b7b476b4a5b2a5b68565a4b864a2547263a243b67165212170321054bab1a65186b476b68551a4a1647183b87387637263a64386438143b342b1422170a3403210a384a08484937263726132612170b1749364b673746372637063654361436043b342a34140313210) = box11156_14_gram57_run32 :=
  run_from_eq row11156Orientation.signs 32 23 0x6342324042b7b476b4a5b2a5b68565a4b864a2547263a243b67165212170321054bab1a65186b476b68551a4a1647183b87387637263a64386438143b342b1422170a3403210a384a08484937263726132612170b1749364b673746372637063654361436043b342a34140313210 box11156_14_gram57_run0_eq (box11156_14_gram57_run32_eq)

def box11156_14_gram57 : Tree 12 := .close 55 0x6342324042b7b476b4a5b2a5b68565a4b864a2547263a243b67165212170321054bab1a65186b476b68551a4a1647183b87387637263a64386438143b342b1422170a3403210a384a08484937263726132612170b1749364b673746372637063654361436043b342a34140313210
private theorem box11156_14_gram57_checked : box11156_14_gram57.checkToFrom row11156Orientation.signs (fun _ => false) box11156_14_gram56_left = true :=
  Tree.checkToFrom_close_eq box11156_14_gram57_run (by decide +kernel)

private def box11156_14_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_14_gram56_right.bind (run row11156Orientation.signs 21 0x32b7b376b2a5b685a254b873b6738763726342638643a243b3423240b4a5a384849354636543a3414031))).map Grid.toRows)
private def box11156_14_gram58_run0 : Option (Grid 12) := box11156_14_gram58_run0Rows.map Grid.ofRows
private theorem box11156_14_gram58_run0_eq : (box11156_14_gram56_right.bind (run row11156Orientation.signs 21 0x32b7b376b2a5b685a254b873b6738763726342638643a243b3423240b4a5a384849354636543a3414031)) = box11156_14_gram58_run0 := by decide +kernel

private theorem box11156_14_gram58_run : box11156_14_gram56_right.bind (run row11156Orientation.signs 21 0x32b7b376b2a5b685a254b873b6738763726342638643a243b3423240b4a5a384849354636543a3414031) = box11156_14_gram58_run0 :=
  box11156_14_gram58_run0_eq

def box11156_14_gram58 : Tree 12 := .close 21 0x32b7b376b2a5b685a254b873b6738763726342638643a243b3423240b4a5a384849354636543a3414031
private theorem box11156_14_gram58_checked : box11156_14_gram58.checkToFrom row11156Orientation.signs (fun _ => false) box11156_14_gram56_right = true :=
  Tree.checkToFrom_close_eq box11156_14_gram58_run (by decide +kernel)

def box11156_14_gram56 : Tree 12 := .split 15 0x2170a164a64372618790619491439043b4a5976493645463726370636043 3 4 (33577712669033) box11156_14_gram57 box11156_14_gram58
private theorem box11156_14_gram56_checked : box11156_14_gram56.checkToFrom row11156Orientation.signs (fun _ => false) box11156_14_gram52_right = true :=
  Tree.checkToFrom_split_eq box11156_14_gram56_run box11156_14_gram56_left_eq box11156_14_gram56_right_eq box11156_14_gram57_checked box11156_14_gram58_checked

def box11156_14_gram52 : Tree 12 := .split 10 0xa398a3643240a098a67493647463904374314031 3 6 (96512534199804) box11156_14_gram53 box11156_14_gram56
private theorem box11156_14_gram52_checked : box11156_14_gram52.checkToFrom row11156Orientation.signs (fun _ => false) box11156_14_gram51_left = true :=
  Tree.checkToFrom_split_eq box11156_14_gram52_run box11156_14_gram52_left_eq box11156_14_gram52_right_eq box11156_14_gram53_checked box11156_14_gram56_checked

private def box11156_14_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_14_gram51_right.bind (run row11156Orientation.signs 32 0x32b7b376b2a5a254b673b342b63254bab2a5a243b480a3988043b042b032a340a084a2548493b07372634263b3423240a097b4a593645463706390436043a3414031))).map Grid.toRows)
private def box11156_14_gram59_run0 : Option (Grid 12) := box11156_14_gram59_run0Rows.map Grid.ofRows
private theorem box11156_14_gram59_run0_eq : (box11156_14_gram51_right.bind (run row11156Orientation.signs 32 0x32b7b376b2a5a254b673b342b63254bab2a5a243b480a3988043b042b032a340a084a2548493b07372634263b3423240a097b4a593645463706390436043a3414031)) = box11156_14_gram59_run0 := by decide +kernel

private def box11156_14_gram59_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_14_gram59_run0.bind (run row11156Orientation.signs 1 0x32b7))).map Grid.toRows)
private def box11156_14_gram59_run32 : Option (Grid 12) := box11156_14_gram59_run32Rows.map Grid.ofRows
private theorem box11156_14_gram59_run32_eq : (box11156_14_gram59_run0.bind (run row11156Orientation.signs 1 0x32b7)) = box11156_14_gram59_run32 := by decide +kernel

private theorem box11156_14_gram59_run : box11156_14_gram51_right.bind (run row11156Orientation.signs 33 0x32b7b376b2a5a254b673b342b63254bab2a5a243b480a3988043b042b032a340a084a2548493b07372634263b3423240a097b4a593645463706390436043a3414031) = box11156_14_gram59_run32 :=
  run_from_eq row11156Orientation.signs 32 1 0x32b7b376b2a5a254b673b342b63254bab2a5a243b480a3988043b042b032a340a084a2548493b07372634263b3423240a097b4a593645463706390436043a3414031 box11156_14_gram59_run0_eq (box11156_14_gram59_run32_eq)

def box11156_14_gram59 : Tree 12 := .close 33 0x32b7b376b2a5a254b673b342b63254bab2a5a243b480a3988043b042b032a340a084a2548493b07372634263b3423240a097b4a593645463706390436043a3414031
private theorem box11156_14_gram59_checked : box11156_14_gram59.checkToFrom row11156Orientation.signs (fun _ => false) box11156_14_gram51_right = true :=
  Tree.checkToFrom_close_eq box11156_14_gram59_run (by decide +kernel)

def box11156_14_gram51 : Tree 12 := .split 2 0x93647163 3 4 (38377063079357) box11156_14_gram52 box11156_14_gram59
private theorem box11156_14_gram51_checked : box11156_14_gram51.checkToFrom row11156Orientation.signs (fun _ => false) box11156_14_gram50_left = true :=
  Tree.checkToFrom_split_eq box11156_14_gram51_run box11156_14_gram51_left_eq box11156_14_gram51_right_eq box11156_14_gram52_checked box11156_14_gram59_checked

private def box11156_14_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_14_gram50_right.bind (run row11156Orientation.signs 1 0x7163))).map Grid.toRows)
private def box11156_14_gram60_run0 : Option (Grid 12) := box11156_14_gram60_run0Rows.map Grid.ofRows
private theorem box11156_14_gram60_run0_eq : (box11156_14_gram50_right.bind (run row11156Orientation.signs 1 0x7163)) = box11156_14_gram60_run0 := by decide +kernel

private theorem box11156_14_gram60_run : box11156_14_gram50_right.bind (run row11156Orientation.signs 1 0x7163) = box11156_14_gram60_run0 :=
  box11156_14_gram60_run0_eq

private def box11156_14_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_14_gram60_run0 0 0 3 4 (38377063079357) false).map Grid.toRows)
private def box11156_14_gram60_left : Option (Grid 12) := box11156_14_gram60_leftRows.map Grid.ofRows
private theorem box11156_14_gram60_left_eq : splitChild? row11156Orientation.signs box11156_14_gram60_run0 0 0 3 4 (38377063079357) false = box11156_14_gram60_left := by decide +kernel

private def box11156_14_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_14_gram60_run0 0 0 3 4 (38377063079357) true).map Grid.toRows)
private def box11156_14_gram60_right : Option (Grid 12) := box11156_14_gram60_rightRows.map Grid.ofRows
private theorem box11156_14_gram60_right_eq : splitChild? row11156Orientation.signs box11156_14_gram60_run0 0 0 3 4 (38377063079357) true = box11156_14_gram60_right := by decide +kernel

private def box11156_14_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_14_gram60_left.bind (run row11156Orientation.signs 8 0xa36472613240a6747463614374314031))).map Grid.toRows)
private def box11156_14_gram61_run0 : Option (Grid 12) := box11156_14_gram61_run0Rows.map Grid.ofRows
private theorem box11156_14_gram61_run0_eq : (box11156_14_gram60_left.bind (run row11156Orientation.signs 8 0xa36472613240a6747463614374314031)) = box11156_14_gram61_run0 := by decide +kernel

private theorem box11156_14_gram61_run : box11156_14_gram60_left.bind (run row11156Orientation.signs 8 0xa36472613240a6747463614374314031) = box11156_14_gram61_run0 :=
  box11156_14_gram61_run0_eq

private def box11156_14_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_14_gram61_run0 0 0 3 6 (106933176036896) false).map Grid.toRows)
private def box11156_14_gram61_left : Option (Grid 12) := box11156_14_gram61_leftRows.map Grid.ofRows
private theorem box11156_14_gram61_left_eq : splitChild? row11156Orientation.signs box11156_14_gram61_run0 0 0 3 6 (106933176036896) false = box11156_14_gram61_left := by decide +kernel

private def box11156_14_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_14_gram61_run0 0 0 3 6 (106933176036896) true).map Grid.toRows)
private def box11156_14_gram61_right : Option (Grid 12) := box11156_14_gram61_rightRows.map Grid.ofRows
private theorem box11156_14_gram61_right_eq : splitChild? row11156Orientation.signs box11156_14_gram61_run0 0 0 3 6 (106933176036896) true = box11156_14_gram61_right := by decide +kernel

private def box11156_14_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_14_gram61_left.bind (run row11156Orientation.signs 21 0x21708793876372638643726187903210849390432170a398b4a597649364746354637263706361436043))).map Grid.toRows)
private def box11156_14_gram62_run0 : Option (Grid 12) := box11156_14_gram62_run0Rows.map Grid.ofRows
private theorem box11156_14_gram62_run0_eq : (box11156_14_gram61_left.bind (run row11156Orientation.signs 21 0x21708793876372638643726187903210849390432170a398b4a597649364746354637263706361436043)) = box11156_14_gram62_run0 := by decide +kernel

private theorem box11156_14_gram62_run : box11156_14_gram61_left.bind (run row11156Orientation.signs 21 0x21708793876372638643726187903210849390432170a398b4a597649364746354637263706361436043) = box11156_14_gram62_run0 :=
  box11156_14_gram62_run0_eq

private def box11156_14_gram62_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_14_gram62_run0 0 0 3 4 (33577712669033) false).map Grid.toRows)
private def box11156_14_gram62_left : Option (Grid 12) := box11156_14_gram62_leftRows.map Grid.ofRows
private theorem box11156_14_gram62_left_eq : splitChild? row11156Orientation.signs box11156_14_gram62_run0 0 0 3 4 (33577712669033) false = box11156_14_gram62_left := by decide +kernel

private def box11156_14_gram62_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_14_gram62_run0 0 0 3 4 (33577712669033) true).map Grid.toRows)
private def box11156_14_gram62_right : Option (Grid 12) := box11156_14_gram62_rightRows.map Grid.ofRows
private theorem box11156_14_gram62_right_eq : splitChild? row11156Orientation.signs box11156_14_gram62_run0 0 0 3 4 (33577712669033) true = box11156_14_gram62_right := by decide +kernel

private def box11156_14_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_14_gram62_left.bind (run row11156Orientation.signs 32 0x42b7b476b4a5b2a5b685a254b873726342638643a243b342321054bab476b4a5b685a3848493864372613261217054bab476b68593648493b873746370638643654361436043b342a34140313210))).map Grid.toRows)
private def box11156_14_gram63_run0 : Option (Grid 12) := box11156_14_gram63_run0Rows.map Grid.ofRows
private theorem box11156_14_gram63_run0_eq : (box11156_14_gram62_left.bind (run row11156Orientation.signs 32 0x42b7b476b4a5b2a5b685a254b873726342638643a243b342321054bab476b4a5b685a3848493864372613261217054bab476b68593648493b873746370638643654361436043b342a34140313210)) = box11156_14_gram63_run0 := by decide +kernel

private def box11156_14_gram63_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_14_gram63_run0.bind (run row11156Orientation.signs 7 0x42b7b476b4a5b2a5b685a254b873))).map Grid.toRows)
private def box11156_14_gram63_run32 : Option (Grid 12) := box11156_14_gram63_run32Rows.map Grid.ofRows
private theorem box11156_14_gram63_run32_eq : (box11156_14_gram63_run0.bind (run row11156Orientation.signs 7 0x42b7b476b4a5b2a5b685a254b873)) = box11156_14_gram63_run32 := by decide +kernel

private theorem box11156_14_gram63_run : box11156_14_gram62_left.bind (run row11156Orientation.signs 39 0x42b7b476b4a5b2a5b685a254b873726342638643a243b342321054bab476b4a5b685a3848493864372613261217054bab476b68593648493b873746370638643654361436043b342a34140313210) = box11156_14_gram63_run32 :=
  run_from_eq row11156Orientation.signs 32 7 0x42b7b476b4a5b2a5b685a254b873726342638643a243b342321054bab476b4a5b685a3848493864372613261217054bab476b68593648493b873746370638643654361436043b342a34140313210 box11156_14_gram63_run0_eq (box11156_14_gram63_run32_eq)

def box11156_14_gram63 : Tree 12 := .close 39 0x42b7b476b4a5b2a5b685a254b873726342638643a243b342321054bab476b4a5b685a3848493864372613261217054bab476b68593648493b873746370638643654361436043b342a34140313210
private theorem box11156_14_gram63_checked : box11156_14_gram63.checkToFrom row11156Orientation.signs (fun _ => false) box11156_14_gram62_left = true :=
  Tree.checkToFrom_close_eq box11156_14_gram63_run (by decide +kernel)

private def box11156_14_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_14_gram62_right.bind (run row11156Orientation.signs 15 0x32b7b376b2a5b685a254b87372634263a243b342a3413240a38465434031))).map Grid.toRows)
private def box11156_14_gram64_run0 : Option (Grid 12) := box11156_14_gram64_run0Rows.map Grid.ofRows
private theorem box11156_14_gram64_run0_eq : (box11156_14_gram62_right.bind (run row11156Orientation.signs 15 0x32b7b376b2a5b685a254b87372634263a243b342a3413240a38465434031)) = box11156_14_gram64_run0 := by decide +kernel

private theorem box11156_14_gram64_run : box11156_14_gram62_right.bind (run row11156Orientation.signs 15 0x32b7b376b2a5b685a254b87372634263a243b342a3413240a38465434031) = box11156_14_gram64_run0 :=
  box11156_14_gram64_run0_eq

def box11156_14_gram64 : Tree 12 := .close 15 0x32b7b376b2a5b685a254b87372634263a243b342a3413240a38465434031
private theorem box11156_14_gram64_checked : box11156_14_gram64.checkToFrom row11156Orientation.signs (fun _ => false) box11156_14_gram62_right = true :=
  Tree.checkToFrom_close_eq box11156_14_gram64_run (by decide +kernel)

def box11156_14_gram62 : Tree 12 := .split 21 0x21708793876372638643726187903210849390432170a398b4a597649364746354637263706361436043 3 4 (33577712669033) box11156_14_gram63 box11156_14_gram64
private theorem box11156_14_gram62_checked : box11156_14_gram62.checkToFrom row11156Orientation.signs (fun _ => false) box11156_14_gram61_left = true :=
  Tree.checkToFrom_split_eq box11156_14_gram62_run box11156_14_gram62_left_eq box11156_14_gram62_right_eq box11156_14_gram63_checked box11156_14_gram64_checked

private def box11156_14_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_14_gram61_right.bind (run row11156Orientation.signs 32 0x54b3b376b4a5b685b354b873b673b34254bab476b376b4a5b6855384b674b8734263b342321054bab476b685b873b342217087938763726342638643726132618790321061948493914390432170b4a59764936453648463746354637263706365436043))).map Grid.toRows)
private def box11156_14_gram65_run0 : Option (Grid 12) := box11156_14_gram65_run0Rows.map Grid.ofRows
private theorem box11156_14_gram65_run0_eq : (box11156_14_gram61_right.bind (run row11156Orientation.signs 32 0x54b3b376b4a5b685b354b873b673b34254bab476b376b4a5b6855384b674b8734263b342321054bab476b685b873b342217087938763726342638643726132618790321061948493914390432170b4a59764936453648463746354637263706365436043)) = box11156_14_gram65_run0 := by decide +kernel

private def box11156_14_gram65_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_14_gram65_run0.bind (run row11156Orientation.signs 18 0x54b3b376b4a5b685b354b873b673b34254bab476b376b4a5b6855384b674b8734263b342))).map Grid.toRows)
private def box11156_14_gram65_run32 : Option (Grid 12) := box11156_14_gram65_run32Rows.map Grid.ofRows
private theorem box11156_14_gram65_run32_eq : (box11156_14_gram65_run0.bind (run row11156Orientation.signs 18 0x54b3b376b4a5b685b354b873b673b34254bab476b376b4a5b6855384b674b8734263b342)) = box11156_14_gram65_run32 := by decide +kernel

private theorem box11156_14_gram65_run : box11156_14_gram61_right.bind (run row11156Orientation.signs 50 0x54b3b376b4a5b685b354b873b673b34254bab476b376b4a5b6855384b674b8734263b342321054bab476b685b873b342217087938763726342638643726132618790321061948493914390432170b4a59764936453648463746354637263706365436043) = box11156_14_gram65_run32 :=
  run_from_eq row11156Orientation.signs 32 18 0x54b3b376b4a5b685b354b873b673b34254bab476b376b4a5b6855384b674b8734263b342321054bab476b685b873b342217087938763726342638643726132618790321061948493914390432170b4a59764936453648463746354637263706365436043 box11156_14_gram65_run0_eq (box11156_14_gram65_run32_eq)

def box11156_14_gram65 : Tree 12 := .close 50 0x54b3b376b4a5b685b354b873b673b34254bab476b376b4a5b6855384b674b8734263b342321054bab476b685b873b342217087938763726342638643726132618790321061948493914390432170b4a59764936453648463746354637263706365436043
private theorem box11156_14_gram65_checked : box11156_14_gram65.checkToFrom row11156Orientation.signs (fun _ => false) box11156_14_gram61_right = true :=
  Tree.checkToFrom_close_eq box11156_14_gram65_run (by decide +kernel)

def box11156_14_gram61 : Tree 12 := .split 8 0xa36472613240a6747463614374314031 3 6 (106933176036896) box11156_14_gram62 box11156_14_gram65
private theorem box11156_14_gram61_checked : box11156_14_gram61.checkToFrom row11156Orientation.signs (fun _ => false) box11156_14_gram60_left = true :=
  Tree.checkToFrom_split_eq box11156_14_gram61_run box11156_14_gram61_left_eq box11156_14_gram61_right_eq box11156_14_gram62_checked box11156_14_gram65_checked

private def box11156_14_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_14_gram60_right.bind (run row11156Orientation.signs 10 0x3241213032b77263b3423240b4a5326454634031))).map Grid.toRows)
private def box11156_14_gram66_run0 : Option (Grid 12) := box11156_14_gram66_run0Rows.map Grid.ofRows
private theorem box11156_14_gram66_run0_eq : (box11156_14_gram60_right.bind (run row11156Orientation.signs 10 0x3241213032b77263b3423240b4a5326454634031)) = box11156_14_gram66_run0 := by decide +kernel

private theorem box11156_14_gram66_run : box11156_14_gram60_right.bind (run row11156Orientation.signs 10 0x3241213032b77263b3423240b4a5326454634031) = box11156_14_gram66_run0 :=
  box11156_14_gram66_run0_eq

def box11156_14_gram66 : Tree 12 := .close 10 0x3241213032b77263b3423240b4a5326454634031
private theorem box11156_14_gram66_checked : box11156_14_gram66.checkToFrom row11156Orientation.signs (fun _ => false) box11156_14_gram60_right = true :=
  Tree.checkToFrom_close_eq box11156_14_gram66_run (by decide +kernel)

def box11156_14_gram60 : Tree 12 := .split 1 0x7163 3 4 (38377063079357) box11156_14_gram61 box11156_14_gram66
private theorem box11156_14_gram60_checked : box11156_14_gram60.checkToFrom row11156Orientation.signs (fun _ => false) box11156_14_gram50_right = true :=
  Tree.checkToFrom_split_eq box11156_14_gram60_run box11156_14_gram60_left_eq box11156_14_gram60_right_eq box11156_14_gram61_checked box11156_14_gram66_checked

def box11156_14_gram50 : Tree 12 := .split 2 0x90414031 3 6 (101722855118350) box11156_14_gram51 box11156_14_gram60
private theorem box11156_14_gram50_checked : box11156_14_gram50.checkToFrom row11156Orientation.signs (fun _ => false) box11156_14_gram49_left = true :=
  Tree.checkToFrom_split_eq box11156_14_gram50_run box11156_14_gram50_left_eq box11156_14_gram50_right_eq box11156_14_gram51_checked box11156_14_gram60_checked

private def box11156_14_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_14_gram49_right.bind (run row11156Orientation.signs 16 0x804384909062b342604260329264426392433240b4a593643264846354634031))).map Grid.toRows)
private def box11156_14_gram67_run0 : Option (Grid 12) := box11156_14_gram67_run0Rows.map Grid.ofRows
private theorem box11156_14_gram67_run0_eq : (box11156_14_gram49_right.bind (run row11156Orientation.signs 16 0x804384909062b342604260329264426392433240b4a593643264846354634031)) = box11156_14_gram67_run0 := by decide +kernel

private theorem box11156_14_gram67_run : box11156_14_gram49_right.bind (run row11156Orientation.signs 16 0x804384909062b342604260329264426392433240b4a593643264846354634031) = box11156_14_gram67_run0 :=
  box11156_14_gram67_run0_eq

private def box11156_14_gram67_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_14_gram67_run0 0 0 3 6 (101722855118350) false).map Grid.toRows)
private def box11156_14_gram67_left : Option (Grid 12) := box11156_14_gram67_leftRows.map Grid.ofRows
private theorem box11156_14_gram67_left_eq : splitChild? row11156Orientation.signs box11156_14_gram67_run0 0 0 3 6 (101722855118350) false = box11156_14_gram67_left := by decide +kernel

private def box11156_14_gram67_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_14_gram67_run0 0 0 3 6 (101722855118350) true).map Grid.toRows)
private def box11156_14_gram67_right : Option (Grid 12) := box11156_14_gram67_rightRows.map Grid.ofRows
private theorem box11156_14_gram67_right_eq : splitChild? row11156Orientation.signs box11156_14_gram67_run0 0 0 3 6 (101722855118350) true = box11156_14_gram67_right := by decide +kernel

private def box11156_14_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_14_gram67_left.bind (run row11156Orientation.signs 32 0x32b7b376b285b67372638243b342b6328490b840b4a554bab4a580438490b48054ba80438490b480b07380438490706380439062b342b042603184903240b4a59264b073546342637063614380436043906260318490))).map Grid.toRows)
private def box11156_14_gram68_run0 : Option (Grid 12) := box11156_14_gram68_run0Rows.map Grid.ofRows
private theorem box11156_14_gram68_run0_eq : (box11156_14_gram67_left.bind (run row11156Orientation.signs 32 0x32b7b376b285b67372638243b342b6328490b840b4a554bab4a580438490b48054ba80438490b480b07380438490706380439062b342b042603184903240b4a59264b073546342637063614380436043906260318490)) = box11156_14_gram68_run0 := by decide +kernel

private def box11156_14_gram68_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_14_gram68_run0.bind (run row11156Orientation.signs 11 0x32b7b376b285b67372638243b342b6328490b840b4a5))).map Grid.toRows)
private def box11156_14_gram68_run32 : Option (Grid 12) := box11156_14_gram68_run32Rows.map Grid.ofRows
private theorem box11156_14_gram68_run32_eq : (box11156_14_gram68_run0.bind (run row11156Orientation.signs 11 0x32b7b376b285b67372638243b342b6328490b840b4a5)) = box11156_14_gram68_run32 := by decide +kernel

private theorem box11156_14_gram68_run : box11156_14_gram67_left.bind (run row11156Orientation.signs 43 0x32b7b376b285b67372638243b342b6328490b840b4a554bab4a580438490b48054ba80438490b480b07380438490706380439062b342b042603184903240b4a59264b073546342637063614380436043906260318490) = box11156_14_gram68_run32 :=
  run_from_eq row11156Orientation.signs 32 11 0x32b7b376b285b67372638243b342b6328490b840b4a554bab4a580438490b48054ba80438490b480b07380438490706380439062b342b042603184903240b4a59264b073546342637063614380436043906260318490 box11156_14_gram68_run0_eq (box11156_14_gram68_run32_eq)

def box11156_14_gram68 : Tree 12 := .close 43 0x32b7b376b285b67372638243b342b6328490b840b4a554bab4a580438490b48054ba80438490b480b07380438490706380439062b342b042603184903240b4a59264b073546342637063614380436043906260318490
private theorem box11156_14_gram68_checked : box11156_14_gram68.checkToFrom row11156Orientation.signs (fun _ => false) box11156_14_gram67_left = true :=
  Tree.checkToFrom_close_eq box11156_14_gram68_run (by decide +kernel)

private def box11156_14_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_14_gram67_right.bind (run row11156Orientation.signs 3 0x32b732647263))).map Grid.toRows)
private def box11156_14_gram69_run0 : Option (Grid 12) := box11156_14_gram69_run0Rows.map Grid.ofRows
private theorem box11156_14_gram69_run0_eq : (box11156_14_gram67_right.bind (run row11156Orientation.signs 3 0x32b732647263)) = box11156_14_gram69_run0 := by decide +kernel

private theorem box11156_14_gram69_run : box11156_14_gram67_right.bind (run row11156Orientation.signs 3 0x32b732647263) = box11156_14_gram69_run0 :=
  box11156_14_gram69_run0_eq

def box11156_14_gram69 : Tree 12 := .close 3 0x32b732647263
private theorem box11156_14_gram69_checked : box11156_14_gram69.checkToFrom row11156Orientation.signs (fun _ => false) box11156_14_gram67_right = true :=
  Tree.checkToFrom_close_eq box11156_14_gram69_run (by decide +kernel)

def box11156_14_gram67 : Tree 12 := .split 16 0x804384909062b342604260329264426392433240b4a593643264846354634031 3 6 (101722855118350) box11156_14_gram68 box11156_14_gram69
private theorem box11156_14_gram67_checked : box11156_14_gram67.checkToFrom row11156Orientation.signs (fun _ => false) box11156_14_gram49_right = true :=
  Tree.checkToFrom_split_eq box11156_14_gram67_run box11156_14_gram67_left_eq box11156_14_gram67_right_eq box11156_14_gram68_checked box11156_14_gram69_checked

def box11156_14_gram49 : Tree 12 := .split 0 0x0 3 4 (47975763900004) box11156_14_gram50 box11156_14_gram67
theorem box11156_14_gram49_checked : box11156_14_gram49.checkToFrom row11156Orientation.signs (fun _ => false) box11156_14_gram27_right = true :=
  Tree.checkToFrom_split_eq box11156_14_gram49_run box11156_14_gram49_left_eq box11156_14_gram49_right_eq box11156_14_gram50_checked box11156_14_gram67_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
