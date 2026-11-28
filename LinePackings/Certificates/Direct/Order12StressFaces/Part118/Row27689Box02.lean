module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27689Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27689Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27689 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27689_2_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27689Pattern row27689Cuts (204526754952379, 204896190859312)))).map Grid.toRows)
private def box27689_2_start : Option (Grid 12) := box27689_2_startRows.map Grid.ofRows
private theorem box27689_2_start_eq : (some (angleStart row27689Pattern row27689Cuts (204526754952379, 204896190859312))) = box27689_2_start := by decide +kernel

private def box27689_2_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_2_start.bind (run row27689Orientation.signs 7 0x76b221303210b276439021303210))).map Grid.toRows)
private def box27689_2_gram0_run0 : Option (Grid 12) := box27689_2_gram0_run0Rows.map Grid.ofRows
private theorem box27689_2_gram0_run0_eq : (box27689_2_start.bind (run row27689Orientation.signs 7 0x76b221303210b276439021303210)) = box27689_2_gram0_run0 := by decide +kernel

private theorem box27689_2_gram0_run : box27689_2_start.bind (run row27689Orientation.signs 7 0x76b221303210b276439021303210) = box27689_2_gram0_run0 :=
  box27689_2_gram0_run0_eq

private def box27689_2_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_2_gram0_run0 0 0 1 7 (-110324860391599) false).map Grid.toRows)
private def box27689_2_gram0_left : Option (Grid 12) := box27689_2_gram0_leftRows.map Grid.ofRows
private theorem box27689_2_gram0_left_eq : splitChild? row27689Orientation.signs box27689_2_gram0_run0 0 0 1 7 (-110324860391599) false = box27689_2_gram0_left := by decide +kernel

private def box27689_2_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_2_gram0_run0 0 0 1 7 (-110324860391599) true).map Grid.toRows)
private def box27689_2_gram0_right : Option (Grid 12) := box27689_2_gram0_rightRows.map Grid.ofRows
private theorem box27689_2_gram0_right_eq : splitChild? row27689Orientation.signs box27689_2_gram0_run0 0 0 1 7 (-110324860391599) true = box27689_2_gram0_right := by decide +kernel

private def box27689_2_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_2_gram0_left.bind (run row27689Orientation.signs 2 0x52a37531))).map Grid.toRows)
private def box27689_2_gram1_run0 : Option (Grid 12) := box27689_2_gram1_run0Rows.map Grid.ofRows
private theorem box27689_2_gram1_run0_eq : (box27689_2_gram0_left.bind (run row27689Orientation.signs 2 0x52a37531)) = box27689_2_gram1_run0 := by decide +kernel

private theorem box27689_2_gram1_run : box27689_2_gram0_left.bind (run row27689Orientation.signs 2 0x52a37531) = box27689_2_gram1_run0 :=
  box27689_2_gram1_run0_eq

private def box27689_2_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_2_gram1_run0 0 0 3 7 (87243375283237) false).map Grid.toRows)
private def box27689_2_gram1_left : Option (Grid 12) := box27689_2_gram1_leftRows.map Grid.ofRows
private theorem box27689_2_gram1_left_eq : splitChild? row27689Orientation.signs box27689_2_gram1_run0 0 0 3 7 (87243375283237) false = box27689_2_gram1_left := by decide +kernel

private def box27689_2_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_2_gram1_run0 0 0 3 7 (87243375283237) true).map Grid.toRows)
private def box27689_2_gram1_right : Option (Grid 12) := box27689_2_gram1_rightRows.map Grid.ofRows
private theorem box27689_2_gram1_right_eq : splitChild? row27689Orientation.signs box27689_2_gram1_run0 0 0 3 7 (87243375283237) true = box27689_2_gram1_right := by decide +kernel

private def box27689_2_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_2_gram1_left.bind (run row27689Orientation.signs 16 0x7541543143b9b387b475b493b57354717351b375437575a371535471735175a3))).map Grid.toRows)
private def box27689_2_gram2_run0 : Option (Grid 12) := box27689_2_gram2_run0Rows.map Grid.ofRows
private theorem box27689_2_gram2_run0_eq : (box27689_2_gram1_left.bind (run row27689Orientation.signs 16 0x7541543143b9b387b475b493b57354717351b375437575a371535471735175a3)) = box27689_2_gram2_run0 := by decide +kernel

private theorem box27689_2_gram2_run : box27689_2_gram1_left.bind (run row27689Orientation.signs 16 0x7541543143b9b387b475b493b57354717351b375437575a371535471735175a3) = box27689_2_gram2_run0 :=
  box27689_2_gram2_run0_eq

def box27689_2_gram2 : Tree 12 := .close 16 0x7541543143b9b387b475b493b57354717351b375437575a371535471735175a3
private theorem box27689_2_gram2_checked : box27689_2_gram2.checkToFrom row27689Orientation.signs (fun _ => false) box27689_2_gram1_left = true :=
  Tree.checkToFrom_close_eq box27689_2_gram2_run (by decide +kernel)

private def box27689_2_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_2_gram1_right.bind (run row27689Orientation.signs 2 0x70527531))).map Grid.toRows)
private def box27689_2_gram3_run0 : Option (Grid 12) := box27689_2_gram3_run0Rows.map Grid.ofRows
private theorem box27689_2_gram3_run0_eq : (box27689_2_gram1_right.bind (run row27689Orientation.signs 2 0x70527531)) = box27689_2_gram3_run0 := by decide +kernel

private theorem box27689_2_gram3_run : box27689_2_gram1_right.bind (run row27689Orientation.signs 2 0x70527531) = box27689_2_gram3_run0 :=
  box27689_2_gram3_run0_eq

def box27689_2_gram3 : Tree 12 := .close 2 0x70527531
private theorem box27689_2_gram3_checked : box27689_2_gram3.checkToFrom row27689Orientation.signs (fun _ => false) box27689_2_gram1_right = true :=
  Tree.checkToFrom_close_eq box27689_2_gram3_run (by decide +kernel)

def box27689_2_gram1 : Tree 12 := .split 2 0x52a37531 3 7 (87243375283237) box27689_2_gram2 box27689_2_gram3
private theorem box27689_2_gram1_checked : box27689_2_gram1.checkToFrom row27689Orientation.signs (fun _ => false) box27689_2_gram0_left = true :=
  Tree.checkToFrom_split_eq box27689_2_gram1_run box27689_2_gram1_left_eq box27689_2_gram1_right_eq box27689_2_gram2_checked box27689_2_gram3_checked

private theorem box27689_2_gram4_run : box27689_2_gram0_right.bind (run row27689Orientation.signs 0 0x0) = box27689_2_gram0_right :=
  run_from_zero row27689Orientation.signs 0 box27689_2_gram0_right

private def box27689_2_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_2_gram0_right 0 0 3 7 (112690954108126) false).map Grid.toRows)
private def box27689_2_gram4_left : Option (Grid 12) := box27689_2_gram4_leftRows.map Grid.ofRows
private theorem box27689_2_gram4_left_eq : splitChild? row27689Orientation.signs box27689_2_gram0_right 0 0 3 7 (112690954108126) false = box27689_2_gram4_left := by decide +kernel

private def box27689_2_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_2_gram0_right 0 0 3 7 (112690954108126) true).map Grid.toRows)
private def box27689_2_gram4_right : Option (Grid 12) := box27689_2_gram4_rightRows.map Grid.ofRows
private theorem box27689_2_gram4_right_eq : splitChild? row27689Orientation.signs box27689_2_gram0_right 0 0 3 7 (112690954108126) true = box27689_2_gram4_right := by decide +kernel

private theorem box27689_2_gram5_run : box27689_2_gram4_left.bind (run row27689Orientation.signs 0 0x0) = box27689_2_gram4_left :=
  run_from_zero row27689Orientation.signs 0 box27689_2_gram4_left

private def box27689_2_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_2_gram4_left 0 0 1 7 (-63039195157743) false).map Grid.toRows)
private def box27689_2_gram5_left : Option (Grid 12) := box27689_2_gram5_leftRows.map Grid.ofRows
private theorem box27689_2_gram5_left_eq : splitChild? row27689Orientation.signs box27689_2_gram4_left 0 0 1 7 (-63039195157743) false = box27689_2_gram5_left := by decide +kernel

private def box27689_2_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_2_gram4_left 0 0 1 7 (-63039195157743) true).map Grid.toRows)
private def box27689_2_gram5_right : Option (Grid 12) := box27689_2_gram5_rightRows.map Grid.ofRows
private theorem box27689_2_gram5_right_eq : splitChild? row27689Orientation.signs box27689_2_gram4_left 0 0 1 7 (-63039195157743) true = box27689_2_gram5_right := by decide +kernel

private def box27689_2_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_2_gram5_left.bind (run row27689Orientation.signs 1 0x8271))).map Grid.toRows)
private def box27689_2_gram6_run0 : Option (Grid 12) := box27689_2_gram6_run0Rows.map Grid.ofRows
private theorem box27689_2_gram6_run0_eq : (box27689_2_gram5_left.bind (run row27689Orientation.signs 1 0x8271)) = box27689_2_gram6_run0 := by decide +kernel

private theorem box27689_2_gram6_run : box27689_2_gram5_left.bind (run row27689Orientation.signs 1 0x8271) = box27689_2_gram6_run0 :=
  box27689_2_gram6_run0_eq

private def box27689_2_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_2_gram6_run0 0 0 3 7 (66588335732533) false).map Grid.toRows)
private def box27689_2_gram6_left : Option (Grid 12) := box27689_2_gram6_leftRows.map Grid.ofRows
private theorem box27689_2_gram6_left_eq : splitChild? row27689Orientation.signs box27689_2_gram6_run0 0 0 3 7 (66588335732533) false = box27689_2_gram6_left := by decide +kernel

private def box27689_2_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_2_gram6_run0 0 0 3 7 (66588335732533) true).map Grid.toRows)
private def box27689_2_gram6_right : Option (Grid 12) := box27689_2_gram6_rightRows.map Grid.ofRows
private theorem box27689_2_gram6_right_eq : splitChild? row27689Orientation.signs box27689_2_gram6_run0 0 0 3 7 (66588335732533) true = box27689_2_gram6_right := by decide +kernel

private def box27689_2_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_2_gram6_left.bind (run row27689Orientation.signs 4 0x43755471b38775a3))).map Grid.toRows)
private def box27689_2_gram7_run0 : Option (Grid 12) := box27689_2_gram7_run0Rows.map Grid.ofRows
private theorem box27689_2_gram7_run0_eq : (box27689_2_gram6_left.bind (run row27689Orientation.signs 4 0x43755471b38775a3)) = box27689_2_gram7_run0 := by decide +kernel

private theorem box27689_2_gram7_run : box27689_2_gram6_left.bind (run row27689Orientation.signs 4 0x43755471b38775a3) = box27689_2_gram7_run0 :=
  box27689_2_gram7_run0_eq

private def box27689_2_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_2_gram7_run0 0 0 1 7 (-86682027774671) false).map Grid.toRows)
private def box27689_2_gram7_left : Option (Grid 12) := box27689_2_gram7_leftRows.map Grid.ofRows
private theorem box27689_2_gram7_left_eq : splitChild? row27689Orientation.signs box27689_2_gram7_run0 0 0 1 7 (-86682027774671) false = box27689_2_gram7_left := by decide +kernel

private def box27689_2_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_2_gram7_run0 0 0 1 7 (-86682027774671) true).map Grid.toRows)
private def box27689_2_gram7_right : Option (Grid 12) := box27689_2_gram7_rightRows.map Grid.ofRows
private theorem box27689_2_gram7_right_eq : splitChild? row27689Orientation.signs box27689_2_gram7_run0 0 0 1 7 (-86682027774671) true = box27689_2_gram7_right := by decide +kernel

private theorem box27689_2_gram8_run : box27689_2_gram7_left.bind (run row27689Orientation.signs 0 0x0) = box27689_2_gram7_left :=
  run_from_zero row27689Orientation.signs 0 box27689_2_gram7_left

private def box27689_2_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_2_gram7_left 0 0 3 7 (43537026544736) false).map Grid.toRows)
private def box27689_2_gram8_left : Option (Grid 12) := box27689_2_gram8_leftRows.map Grid.ofRows
private theorem box27689_2_gram8_left_eq : splitChild? row27689Orientation.signs box27689_2_gram7_left 0 0 3 7 (43537026544736) false = box27689_2_gram8_left := by decide +kernel

private def box27689_2_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_2_gram7_left 0 0 3 7 (43537026544736) true).map Grid.toRows)
private def box27689_2_gram8_right : Option (Grid 12) := box27689_2_gram8_rightRows.map Grid.ofRows
private theorem box27689_2_gram8_right_eq : splitChild? row27689Orientation.signs box27689_2_gram7_left 0 0 3 7 (43537026544736) true = box27689_2_gram8_right := by decide +kernel

private def box27689_2_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_2_gram8_left.bind (run row27689Orientation.signs 24 0xb793b3417341b490974043b9b38770b4b174b074b493b193b0838073904373417041403143b9b38797b4b49343717031))).map Grid.toRows)
private def box27689_2_gram9_run0 : Option (Grid 12) := box27689_2_gram9_run0Rows.map Grid.ofRows
private theorem box27689_2_gram9_run0_eq : (box27689_2_gram8_left.bind (run row27689Orientation.signs 24 0xb793b3417341b490974043b9b38770b4b174b074b493b193b0838073904373417041403143b9b38797b4b49343717031)) = box27689_2_gram9_run0 := by decide +kernel

private theorem box27689_2_gram9_run : box27689_2_gram8_left.bind (run row27689Orientation.signs 24 0xb793b3417341b490974043b9b38770b4b174b074b493b193b0838073904373417041403143b9b38797b4b49343717031) = box27689_2_gram9_run0 :=
  box27689_2_gram9_run0_eq

def box27689_2_gram9 : Tree 12 := .close 24 0xb793b3417341b490974043b9b38770b4b174b074b493b193b0838073904373417041403143b9b38797b4b49343717031
private theorem box27689_2_gram9_checked : box27689_2_gram9.checkToFrom row27689Orientation.signs (fun _ => false) box27689_2_gram8_left = true :=
  Tree.checkToFrom_close_eq box27689_2_gram9_run (by decide +kernel)

private def box27689_2_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_2_gram8_right.bind (run row27689Orientation.signs 20 0x43b943a7b475a475b375a375a45354717541543143b9b475b37575a3b5735471537175a35371a387))).map Grid.toRows)
private def box27689_2_gram10_run0 : Option (Grid 12) := box27689_2_gram10_run0Rows.map Grid.ofRows
private theorem box27689_2_gram10_run0_eq : (box27689_2_gram8_right.bind (run row27689Orientation.signs 20 0x43b943a7b475a475b375a375a45354717541543143b9b475b37575a3b5735471537175a35371a387)) = box27689_2_gram10_run0 := by decide +kernel

private theorem box27689_2_gram10_run : box27689_2_gram8_right.bind (run row27689Orientation.signs 20 0x43b943a7b475a475b375a375a45354717541543143b9b475b37575a3b5735471537175a35371a387) = box27689_2_gram10_run0 :=
  box27689_2_gram10_run0_eq

def box27689_2_gram10 : Tree 12 := .close 20 0x43b943a7b475a475b375a375a45354717541543143b9b475b37575a3b5735471537175a35371a387
private theorem box27689_2_gram10_checked : box27689_2_gram10.checkToFrom row27689Orientation.signs (fun _ => false) box27689_2_gram8_right = true :=
  Tree.checkToFrom_close_eq box27689_2_gram10_run (by decide +kernel)

def box27689_2_gram8 : Tree 12 := .split 0 0x0 3 7 (43537026544736) box27689_2_gram9 box27689_2_gram10
private theorem box27689_2_gram8_checked : box27689_2_gram8.checkToFrom row27689Orientation.signs (fun _ => false) box27689_2_gram7_left = true :=
  Tree.checkToFrom_split_eq box27689_2_gram8_run box27689_2_gram8_left_eq box27689_2_gram8_right_eq box27689_2_gram9_checked box27689_2_gram10_checked

private theorem box27689_2_gram11_run : box27689_2_gram7_right.bind (run row27689Orientation.signs 0 0x0) = box27689_2_gram7_right :=
  run_from_zero row27689Orientation.signs 0 box27689_2_gram7_right

private def box27689_2_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_2_gram7_right 0 0 3 7 (43537026544736) false).map Grid.toRows)
private def box27689_2_gram11_left : Option (Grid 12) := box27689_2_gram11_leftRows.map Grid.ofRows
private theorem box27689_2_gram11_left_eq : splitChild? row27689Orientation.signs box27689_2_gram7_right 0 0 3 7 (43537026544736) false = box27689_2_gram11_left := by decide +kernel

private def box27689_2_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_2_gram7_right 0 0 3 7 (43537026544736) true).map Grid.toRows)
private def box27689_2_gram11_right : Option (Grid 12) := box27689_2_gram11_rightRows.map Grid.ofRows
private theorem box27689_2_gram11_right_eq : splitChild? row27689Orientation.signs box27689_2_gram7_right 0 0 3 7 (43537026544736) true = box27689_2_gram11_right := by decide +kernel

private def box27689_2_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_2_gram11_left.bind (run row27689Orientation.signs 9 0x3174714343b9b387734143b9b387b4934371))).map Grid.toRows)
private def box27689_2_gram12_run0 : Option (Grid 12) := box27689_2_gram12_run0Rows.map Grid.ofRows
private theorem box27689_2_gram12_run0_eq : (box27689_2_gram11_left.bind (run row27689Orientation.signs 9 0x3174714343b9b387734143b9b387b4934371)) = box27689_2_gram12_run0 := by decide +kernel

private theorem box27689_2_gram12_run : box27689_2_gram11_left.bind (run row27689Orientation.signs 9 0x3174714343b9b387734143b9b387b4934371) = box27689_2_gram12_run0 :=
  box27689_2_gram12_run0_eq

def box27689_2_gram12 : Tree 12 := .close 9 0x3174714343b9b387734143b9b387b4934371
private theorem box27689_2_gram12_checked : box27689_2_gram12.checkToFrom row27689Orientation.signs (fun _ => false) box27689_2_gram11_left = true :=
  Tree.checkToFrom_close_eq box27689_2_gram12_run (by decide +kernel)

private def box27689_2_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_2_gram11_right.bind (run row27689Orientation.signs 23 0xb265527332707051503152b6b5735371b37575a3b573537175a3537175a35041403143a7a387b083807343717031))).map Grid.toRows)
private def box27689_2_gram13_run0 : Option (Grid 12) := box27689_2_gram13_run0Rows.map Grid.ofRows
private theorem box27689_2_gram13_run0_eq : (box27689_2_gram11_right.bind (run row27689Orientation.signs 23 0xb265527332707051503152b6b5735371b37575a3b573537175a3537175a35041403143a7a387b083807343717031)) = box27689_2_gram13_run0 := by decide +kernel

private theorem box27689_2_gram13_run : box27689_2_gram11_right.bind (run row27689Orientation.signs 23 0xb265527332707051503152b6b5735371b37575a3b573537175a3537175a35041403143a7a387b083807343717031) = box27689_2_gram13_run0 :=
  box27689_2_gram13_run0_eq

private def box27689_2_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_2_gram13_run0 0 0 1 7 (-74860611466207) false).map Grid.toRows)
private def box27689_2_gram13_left : Option (Grid 12) := box27689_2_gram13_leftRows.map Grid.ofRows
private theorem box27689_2_gram13_left_eq : splitChild? row27689Orientation.signs box27689_2_gram13_run0 0 0 1 7 (-74860611466207) false = box27689_2_gram13_left := by decide +kernel

private def box27689_2_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_2_gram13_run0 0 0 1 7 (-74860611466207) true).map Grid.toRows)
private def box27689_2_gram13_right : Option (Grid 12) := box27689_2_gram13_rightRows.map Grid.ofRows
private theorem box27689_2_gram13_right_eq : splitChild? row27689Orientation.signs box27689_2_gram13_run0 0 0 1 7 (-74860611466207) true = box27689_2_gram13_right := by decide +kernel

private def box27689_2_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_2_gram13_left.bind (run row27689Orientation.signs 12 0x52b6b573b273b394b490327043b9b475b072547143717031))).map Grid.toRows)
private def box27689_2_gram14_run0 : Option (Grid 12) := box27689_2_gram14_run0Rows.map Grid.ofRows
private theorem box27689_2_gram14_run0_eq : (box27689_2_gram13_left.bind (run row27689Orientation.signs 12 0x52b6b573b273b394b490327043b9b475b072547143717031)) = box27689_2_gram14_run0 := by decide +kernel

private theorem box27689_2_gram14_run : box27689_2_gram13_left.bind (run row27689Orientation.signs 12 0x52b6b573b273b394b490327043b9b475b072547143717031) = box27689_2_gram14_run0 :=
  box27689_2_gram14_run0_eq

def box27689_2_gram14 : Tree 12 := .close 12 0x52b6b573b273b394b490327043b9b475b072547143717031
private theorem box27689_2_gram14_checked : box27689_2_gram14.checkToFrom row27689Orientation.signs (fun _ => false) box27689_2_gram13_left = true :=
  Tree.checkToFrom_close_eq box27689_2_gram14_run (by decide +kernel)

private def box27689_2_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_2_gram13_right.bind (run row27689Orientation.signs 17 0x735252b6b57475a3b273527354715371b4903270b37575a3b0838073b07253717031))).map Grid.toRows)
private def box27689_2_gram15_run0 : Option (Grid 12) := box27689_2_gram15_run0Rows.map Grid.ofRows
private theorem box27689_2_gram15_run0_eq : (box27689_2_gram13_right.bind (run row27689Orientation.signs 17 0x735252b6b57475a3b273527354715371b4903270b37575a3b0838073b07253717031)) = box27689_2_gram15_run0 := by decide +kernel

private theorem box27689_2_gram15_run : box27689_2_gram13_right.bind (run row27689Orientation.signs 17 0x735252b6b57475a3b273527354715371b4903270b37575a3b0838073b07253717031) = box27689_2_gram15_run0 :=
  box27689_2_gram15_run0_eq

def box27689_2_gram15 : Tree 12 := .close 17 0x735252b6b57475a3b273527354715371b4903270b37575a3b0838073b07253717031
private theorem box27689_2_gram15_checked : box27689_2_gram15.checkToFrom row27689Orientation.signs (fun _ => false) box27689_2_gram13_right = true :=
  Tree.checkToFrom_close_eq box27689_2_gram15_run (by decide +kernel)

def box27689_2_gram13 : Tree 12 := .split 23 0xb265527332707051503152b6b5735371b37575a3b573537175a3537175a35041403143a7a387b083807343717031 1 7 (-74860611466207) box27689_2_gram14 box27689_2_gram15
private theorem box27689_2_gram13_checked : box27689_2_gram13.checkToFrom row27689Orientation.signs (fun _ => false) box27689_2_gram11_right = true :=
  Tree.checkToFrom_split_eq box27689_2_gram13_run box27689_2_gram13_left_eq box27689_2_gram13_right_eq box27689_2_gram14_checked box27689_2_gram15_checked

def box27689_2_gram11 : Tree 12 := .split 0 0x0 3 7 (43537026544736) box27689_2_gram12 box27689_2_gram13
private theorem box27689_2_gram11_checked : box27689_2_gram11.checkToFrom row27689Orientation.signs (fun _ => false) box27689_2_gram7_right = true :=
  Tree.checkToFrom_split_eq box27689_2_gram11_run box27689_2_gram11_left_eq box27689_2_gram11_right_eq box27689_2_gram12_checked box27689_2_gram13_checked

def box27689_2_gram7 : Tree 12 := .split 4 0x43755471b38775a3 1 7 (-86682027774671) box27689_2_gram8 box27689_2_gram11
private theorem box27689_2_gram7_checked : box27689_2_gram7.checkToFrom row27689Orientation.signs (fun _ => false) box27689_2_gram6_left = true :=
  Tree.checkToFrom_split_eq box27689_2_gram7_run box27689_2_gram7_left_eq box27689_2_gram7_right_eq box27689_2_gram8_checked box27689_2_gram11_checked

private def box27689_2_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_2_gram6_right.bind (run row27689Orientation.signs 4 0x75a375a252a3a387))).map Grid.toRows)
private def box27689_2_gram16_run0 : Option (Grid 12) := box27689_2_gram16_run0Rows.map Grid.ofRows
private theorem box27689_2_gram16_run0_eq : (box27689_2_gram6_right.bind (run row27689Orientation.signs 4 0x75a375a252a3a387)) = box27689_2_gram16_run0 := by decide +kernel

private theorem box27689_2_gram16_run : box27689_2_gram6_right.bind (run row27689Orientation.signs 4 0x75a375a252a3a387) = box27689_2_gram16_run0 :=
  box27689_2_gram16_run0_eq

private def box27689_2_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_2_gram16_run0 0 0 1 7 (-86682027774671) false).map Grid.toRows)
private def box27689_2_gram16_left : Option (Grid 12) := box27689_2_gram16_leftRows.map Grid.ofRows
private theorem box27689_2_gram16_left_eq : splitChild? row27689Orientation.signs box27689_2_gram16_run0 0 0 1 7 (-86682027774671) false = box27689_2_gram16_left := by decide +kernel

private def box27689_2_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_2_gram16_run0 0 0 1 7 (-86682027774671) true).map Grid.toRows)
private def box27689_2_gram16_right : Option (Grid 12) := box27689_2_gram16_rightRows.map Grid.ofRows
private theorem box27689_2_gram16_right_eq : splitChild? row27689Orientation.signs box27689_2_gram16_run0 0 0 1 7 (-86682027774671) true = box27689_2_gram16_right := by decide +kernel

private def box27689_2_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_2_gram16_left.bind (run row27689Orientation.signs 2 0xa3757531))).map Grid.toRows)
private def box27689_2_gram17_run0 : Option (Grid 12) := box27689_2_gram17_run0Rows.map Grid.ofRows
private theorem box27689_2_gram17_run0_eq : (box27689_2_gram16_left.bind (run row27689Orientation.signs 2 0xa3757531)) = box27689_2_gram17_run0 := by decide +kernel

private theorem box27689_2_gram17_run : box27689_2_gram16_left.bind (run row27689Orientation.signs 2 0xa3757531) = box27689_2_gram17_run0 :=
  box27689_2_gram17_run0_eq

def box27689_2_gram17 : Tree 12 := .close 2 0xa3757531
private theorem box27689_2_gram17_checked : box27689_2_gram17.checkToFrom row27689Orientation.signs (fun _ => false) box27689_2_gram16_left = true :=
  Tree.checkToFrom_close_eq box27689_2_gram17_run (by decide +kernel)

private def box27689_2_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_2_gram16_right.bind (run row27689Orientation.signs 2 0x50737051))).map Grid.toRows)
private def box27689_2_gram18_run0 : Option (Grid 12) := box27689_2_gram18_run0Rows.map Grid.ofRows
private theorem box27689_2_gram18_run0_eq : (box27689_2_gram16_right.bind (run row27689Orientation.signs 2 0x50737051)) = box27689_2_gram18_run0 := by decide +kernel

private theorem box27689_2_gram18_run : box27689_2_gram16_right.bind (run row27689Orientation.signs 2 0x50737051) = box27689_2_gram18_run0 :=
  box27689_2_gram18_run0_eq

private def box27689_2_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_2_gram18_run0 0 0 3 7 (89639644920329) false).map Grid.toRows)
private def box27689_2_gram18_left : Option (Grid 12) := box27689_2_gram18_leftRows.map Grid.ofRows
private theorem box27689_2_gram18_left_eq : splitChild? row27689Orientation.signs box27689_2_gram18_run0 0 0 3 7 (89639644920329) false = box27689_2_gram18_left := by decide +kernel

private def box27689_2_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_2_gram18_run0 0 0 3 7 (89639644920329) true).map Grid.toRows)
private def box27689_2_gram18_right : Option (Grid 12) := box27689_2_gram18_rightRows.map Grid.ofRows
private theorem box27689_2_gram18_right_eq : splitChild? row27689Orientation.signs box27689_2_gram18_run0 0 0 3 7 (89639644920329) true = box27689_2_gram18_right := by decide +kernel

private def box27689_2_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_2_gram18_left.bind (run row27689Orientation.signs 32 0x61a5a675b375b265b57382735273a153537150314031327052b6437575a3b493b573547153714351705154315031b37575a35471537175a35371a387a18775a3537143717031))).map Grid.toRows)
private def box27689_2_gram19_run0 : Option (Grid 12) := box27689_2_gram19_run0Rows.map Grid.ofRows
private theorem box27689_2_gram19_run0_eq : (box27689_2_gram18_left.bind (run row27689Orientation.signs 32 0x61a5a675b375b265b57382735273a153537150314031327052b6437575a3b493b573547153714351705154315031b37575a35471537175a35371a387a18775a3537143717031)) = box27689_2_gram19_run0 := by decide +kernel

private def box27689_2_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_2_gram19_run0.bind (run row27689Orientation.signs 3 0x61a5a675b375))).map Grid.toRows)
private def box27689_2_gram19_run32 : Option (Grid 12) := box27689_2_gram19_run32Rows.map Grid.ofRows
private theorem box27689_2_gram19_run32_eq : (box27689_2_gram19_run0.bind (run row27689Orientation.signs 3 0x61a5a675b375)) = box27689_2_gram19_run32 := by decide +kernel

private theorem box27689_2_gram19_run : box27689_2_gram18_left.bind (run row27689Orientation.signs 35 0x61a5a675b375b265b57382735273a153537150314031327052b6437575a3b493b573547153714351705154315031b37575a35471537175a35371a387a18775a3537143717031) = box27689_2_gram19_run32 :=
  run_from_eq row27689Orientation.signs 32 3 0x61a5a675b375b265b57382735273a153537150314031327052b6437575a3b493b573547153714351705154315031b37575a35471537175a35371a387a18775a3537143717031 box27689_2_gram19_run0_eq (box27689_2_gram19_run32_eq)

private def box27689_2_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_2_gram19_run32 0 0 1 7 (-74860611466207) false).map Grid.toRows)
private def box27689_2_gram19_left : Option (Grid 12) := box27689_2_gram19_leftRows.map Grid.ofRows
private theorem box27689_2_gram19_left_eq : splitChild? row27689Orientation.signs box27689_2_gram19_run32 0 0 1 7 (-74860611466207) false = box27689_2_gram19_left := by decide +kernel

private def box27689_2_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_2_gram19_run32 0 0 1 7 (-74860611466207) true).map Grid.toRows)
private def box27689_2_gram19_right : Option (Grid 12) := box27689_2_gram19_rightRows.map Grid.ofRows
private theorem box27689_2_gram19_right_eq : splitChild? row27689Orientation.signs box27689_2_gram19_run32 0 0 1 7 (-74860611466207) true = box27689_2_gram19_right := by decide +kernel

private def box27689_2_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_2_gram19_left.bind (run row27689Orientation.signs 4 0xa38773a5a3757531))).map Grid.toRows)
private def box27689_2_gram20_run0 : Option (Grid 12) := box27689_2_gram20_run0Rows.map Grid.ofRows
private theorem box27689_2_gram20_run0_eq : (box27689_2_gram19_left.bind (run row27689Orientation.signs 4 0xa38773a5a3757531)) = box27689_2_gram20_run0 := by decide +kernel

private theorem box27689_2_gram20_run : box27689_2_gram19_left.bind (run row27689Orientation.signs 4 0xa38773a5a3757531) = box27689_2_gram20_run0 :=
  box27689_2_gram20_run0_eq

def box27689_2_gram20 : Tree 12 := .close 4 0xa38773a5a3757531
private theorem box27689_2_gram20_checked : box27689_2_gram20.checkToFrom row27689Orientation.signs (fun _ => false) box27689_2_gram19_left = true :=
  Tree.checkToFrom_close_eq box27689_2_gram20_run (by decide +kernel)

private def box27689_2_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_2_gram19_right.bind (run row27689Orientation.signs 32 0x7562765276b17621215052b6b1756175b584b17475a38573b2735273547153717621b4902180327085a784a7a475b375617575a3b0838073a453b0725471537170517031))).map Grid.toRows)
private def box27689_2_gram21_run0 : Option (Grid 12) := box27689_2_gram21_run0Rows.map Grid.ofRows
private theorem box27689_2_gram21_run0_eq : (box27689_2_gram19_right.bind (run row27689Orientation.signs 32 0x7562765276b17621215052b6b1756175b584b17475a38573b2735273547153717621b4902180327085a784a7a475b375617575a3b0838073a453b0725471537170517031)) = box27689_2_gram21_run0 := by decide +kernel

private def box27689_2_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_2_gram21_run0.bind (run row27689Orientation.signs 2 0x75627652))).map Grid.toRows)
private def box27689_2_gram21_run32 : Option (Grid 12) := box27689_2_gram21_run32Rows.map Grid.ofRows
private theorem box27689_2_gram21_run32_eq : (box27689_2_gram21_run0.bind (run row27689Orientation.signs 2 0x75627652)) = box27689_2_gram21_run32 := by decide +kernel

private theorem box27689_2_gram21_run : box27689_2_gram19_right.bind (run row27689Orientation.signs 34 0x7562765276b17621215052b6b1756175b584b17475a38573b2735273547153717621b4902180327085a784a7a475b375617575a3b0838073a453b0725471537170517031) = box27689_2_gram21_run32 :=
  run_from_eq row27689Orientation.signs 32 2 0x7562765276b17621215052b6b1756175b584b17475a38573b2735273547153717621b4902180327085a784a7a475b375617575a3b0838073a453b0725471537170517031 box27689_2_gram21_run0_eq (box27689_2_gram21_run32_eq)

def box27689_2_gram21 : Tree 12 := .close 34 0x7562765276b17621215052b6b1756175b584b17475a38573b2735273547153717621b4902180327085a784a7a475b375617575a3b0838073a453b0725471537170517031
private theorem box27689_2_gram21_checked : box27689_2_gram21.checkToFrom row27689Orientation.signs (fun _ => false) box27689_2_gram19_right = true :=
  Tree.checkToFrom_close_eq box27689_2_gram21_run (by decide +kernel)

def box27689_2_gram19 : Tree 12 := .split 35 0x61a5a675b375b265b57382735273a153537150314031327052b6437575a3b493b573547153714351705154315031b37575a35471537175a35371a387a18775a3537143717031 1 7 (-74860611466207) box27689_2_gram20 box27689_2_gram21
private theorem box27689_2_gram19_checked : box27689_2_gram19.checkToFrom row27689Orientation.signs (fun _ => false) box27689_2_gram18_left = true :=
  Tree.checkToFrom_split_eq box27689_2_gram19_run box27689_2_gram19_left_eq box27689_2_gram19_right_eq box27689_2_gram20_checked box27689_2_gram21_checked

private def box27689_2_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_2_gram18_right.bind (run row27689Orientation.signs 4 0x73a575a353717531))).map Grid.toRows)
private def box27689_2_gram22_run0 : Option (Grid 12) := box27689_2_gram22_run0Rows.map Grid.ofRows
private theorem box27689_2_gram22_run0_eq : (box27689_2_gram18_right.bind (run row27689Orientation.signs 4 0x73a575a353717531)) = box27689_2_gram22_run0 := by decide +kernel

private theorem box27689_2_gram22_run : box27689_2_gram18_right.bind (run row27689Orientation.signs 4 0x73a575a353717531) = box27689_2_gram22_run0 :=
  box27689_2_gram22_run0_eq

def box27689_2_gram22 : Tree 12 := .close 4 0x73a575a353717531
private theorem box27689_2_gram22_checked : box27689_2_gram22.checkToFrom row27689Orientation.signs (fun _ => false) box27689_2_gram18_right = true :=
  Tree.checkToFrom_close_eq box27689_2_gram22_run (by decide +kernel)

def box27689_2_gram18 : Tree 12 := .split 2 0x50737051 3 7 (89639644920329) box27689_2_gram19 box27689_2_gram22
private theorem box27689_2_gram18_checked : box27689_2_gram18.checkToFrom row27689Orientation.signs (fun _ => false) box27689_2_gram16_right = true :=
  Tree.checkToFrom_split_eq box27689_2_gram18_run box27689_2_gram18_left_eq box27689_2_gram18_right_eq box27689_2_gram19_checked box27689_2_gram22_checked

def box27689_2_gram16 : Tree 12 := .split 4 0x75a375a252a3a387 1 7 (-86682027774671) box27689_2_gram17 box27689_2_gram18
private theorem box27689_2_gram16_checked : box27689_2_gram16.checkToFrom row27689Orientation.signs (fun _ => false) box27689_2_gram6_right = true :=
  Tree.checkToFrom_split_eq box27689_2_gram16_run box27689_2_gram16_left_eq box27689_2_gram16_right_eq box27689_2_gram17_checked box27689_2_gram18_checked

def box27689_2_gram6 : Tree 12 := .split 1 0x8271 3 7 (66588335732533) box27689_2_gram7 box27689_2_gram16
private theorem box27689_2_gram6_checked : box27689_2_gram6.checkToFrom row27689Orientation.signs (fun _ => false) box27689_2_gram5_left = true :=
  Tree.checkToFrom_split_eq box27689_2_gram6_run box27689_2_gram6_left_eq box27689_2_gram6_right_eq box27689_2_gram7_checked box27689_2_gram16_checked

private theorem box27689_2_gram23_run : box27689_2_gram5_right.bind (run row27689Orientation.signs 0 0x0) = box27689_2_gram5_right :=
  run_from_zero row27689Orientation.signs 0 box27689_2_gram5_right

private def box27689_2_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_2_gram5_right 0 0 3 7 (66588335732533) false).map Grid.toRows)
private def box27689_2_gram23_left : Option (Grid 12) := box27689_2_gram23_leftRows.map Grid.ofRows
private theorem box27689_2_gram23_left_eq : splitChild? row27689Orientation.signs box27689_2_gram5_right 0 0 3 7 (66588335732533) false = box27689_2_gram23_left := by decide +kernel

private def box27689_2_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_2_gram5_right 0 0 3 7 (66588335732533) true).map Grid.toRows)
private def box27689_2_gram23_right : Option (Grid 12) := box27689_2_gram23_rightRows.map Grid.ofRows
private theorem box27689_2_gram23_right_eq : splitChild? row27689Orientation.signs box27689_2_gram5_right 0 0 3 7 (66588335732533) true = box27689_2_gram23_right := by decide +kernel

private def box27689_2_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_2_gram23_left.bind (run row27689Orientation.signs 7 0xb375b175b5737032327075a37031))).map Grid.toRows)
private def box27689_2_gram24_run0 : Option (Grid 12) := box27689_2_gram24_run0Rows.map Grid.ofRows
private theorem box27689_2_gram24_run0_eq : (box27689_2_gram23_left.bind (run row27689Orientation.signs 7 0xb375b175b5737032327075a37031)) = box27689_2_gram24_run0 := by decide +kernel

private theorem box27689_2_gram24_run : box27689_2_gram23_left.bind (run row27689Orientation.signs 7 0xb375b175b5737032327075a37031) = box27689_2_gram24_run0 :=
  box27689_2_gram24_run0_eq

private def box27689_2_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_2_gram24_run0 0 0 1 7 (-39396362540815) false).map Grid.toRows)
private def box27689_2_gram24_left : Option (Grid 12) := box27689_2_gram24_leftRows.map Grid.ofRows
private theorem box27689_2_gram24_left_eq : splitChild? row27689Orientation.signs box27689_2_gram24_run0 0 0 1 7 (-39396362540815) false = box27689_2_gram24_left := by decide +kernel

private def box27689_2_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_2_gram24_run0 0 0 1 7 (-39396362540815) true).map Grid.toRows)
private def box27689_2_gram24_right : Option (Grid 12) := box27689_2_gram24_rightRows.map Grid.ofRows
private theorem box27689_2_gram24_right_eq : splitChild? row27689Orientation.signs box27689_2_gram24_run0 0 0 1 7 (-39396362540815) true = box27689_2_gram24_right := by decide +kernel

private def box27689_2_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_2_gram24_left.bind (run row27689Orientation.signs 8 0x2130a08775a35371327075a353717031))).map Grid.toRows)
private def box27689_2_gram25_run0 : Option (Grid 12) := box27689_2_gram25_run0Rows.map Grid.ofRows
private theorem box27689_2_gram25_run0_eq : (box27689_2_gram24_left.bind (run row27689Orientation.signs 8 0x2130a08775a35371327075a353717031)) = box27689_2_gram25_run0 := by decide +kernel

private theorem box27689_2_gram25_run : box27689_2_gram24_left.bind (run row27689Orientation.signs 8 0x2130a08775a35371327075a353717031) = box27689_2_gram25_run0 :=
  box27689_2_gram25_run0_eq

private def box27689_2_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_2_gram25_run0 0 0 3 7 (43537026544736) false).map Grid.toRows)
private def box27689_2_gram25_left : Option (Grid 12) := box27689_2_gram25_leftRows.map Grid.ofRows
private theorem box27689_2_gram25_left_eq : splitChild? row27689Orientation.signs box27689_2_gram25_run0 0 0 3 7 (43537026544736) false = box27689_2_gram25_left := by decide +kernel

private def box27689_2_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_2_gram25_run0 0 0 3 7 (43537026544736) true).map Grid.toRows)
private def box27689_2_gram25_right : Option (Grid 12) := box27689_2_gram25_rightRows.map Grid.ofRows
private theorem box27689_2_gram25_right_eq : splitChild? row27689Orientation.signs box27689_2_gram25_run0 0 0 3 7 (43537026544736) true = box27689_2_gram25_right := by decide +kernel

private def box27689_2_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_2_gram25_left.bind (run row27689Orientation.signs 10 0x52b6b573b27352733210b38775a3217353713270))).map Grid.toRows)
private def box27689_2_gram26_run0 : Option (Grid 12) := box27689_2_gram26_run0Rows.map Grid.ofRows
private theorem box27689_2_gram26_run0_eq : (box27689_2_gram25_left.bind (run row27689Orientation.signs 10 0x52b6b573b27352733210b38775a3217353713270)) = box27689_2_gram26_run0 := by decide +kernel

private theorem box27689_2_gram26_run : box27689_2_gram25_left.bind (run row27689Orientation.signs 10 0x52b6b573b27352733210b38775a3217353713270) = box27689_2_gram26_run0 :=
  box27689_2_gram26_run0_eq

def box27689_2_gram26 : Tree 12 := .close 10 0x52b6b573b27352733210b38775a3217353713270
private theorem box27689_2_gram26_checked : box27689_2_gram26.checkToFrom row27689Orientation.signs (fun _ => false) box27689_2_gram25_left = true :=
  Tree.checkToFrom_close_eq box27689_2_gram26_run (by decide +kernel)

private def box27689_2_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_2_gram25_right.bind (run row27689Orientation.signs 32 0x32b7b3753275b26575a3527353a2b56232a052b6b265b573b273a273527332a052b6b37575a3b573b273a273a0735371705132a0b37575a3a273a073537170513270a38775a3b57350737031))).map Grid.toRows)
private def box27689_2_gram27_run0 : Option (Grid 12) := box27689_2_gram27_run0Rows.map Grid.ofRows
private theorem box27689_2_gram27_run0_eq : (box27689_2_gram25_right.bind (run row27689Orientation.signs 32 0x32b7b3753275b26575a3527353a2b56232a052b6b265b573b273a273527332a052b6b37575a3b573b273a273a0735371705132a0b37575a3a273a073537170513270a38775a3b57350737031)) = box27689_2_gram27_run0 := by decide +kernel

private def box27689_2_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_2_gram27_run0.bind (run row27689Orientation.signs 6 0x32b7b3753275b26575a35273))).map Grid.toRows)
private def box27689_2_gram27_run32 : Option (Grid 12) := box27689_2_gram27_run32Rows.map Grid.ofRows
private theorem box27689_2_gram27_run32_eq : (box27689_2_gram27_run0.bind (run row27689Orientation.signs 6 0x32b7b3753275b26575a35273)) = box27689_2_gram27_run32 := by decide +kernel

private theorem box27689_2_gram27_run : box27689_2_gram25_right.bind (run row27689Orientation.signs 38 0x32b7b3753275b26575a3527353a2b56232a052b6b265b573b273a273527332a052b6b37575a3b573b273a273a0735371705132a0b37575a3a273a073537170513270a38775a3b57350737031) = box27689_2_gram27_run32 :=
  run_from_eq row27689Orientation.signs 32 6 0x32b7b3753275b26575a3527353a2b56232a052b6b265b573b273a273527332a052b6b37575a3b573b273a273a0735371705132a0b37575a3a273a073537170513270a38775a3b57350737031 box27689_2_gram27_run0_eq (box27689_2_gram27_run32_eq)

def box27689_2_gram27 : Tree 12 := .close 38 0x32b7b3753275b26575a3527353a2b56232a052b6b265b573b273a273527332a052b6b37575a3b573b273a273a0735371705132a0b37575a3a273a073537170513270a38775a3b57350737031
private theorem box27689_2_gram27_checked : box27689_2_gram27.checkToFrom row27689Orientation.signs (fun _ => false) box27689_2_gram25_right = true :=
  Tree.checkToFrom_close_eq box27689_2_gram27_run (by decide +kernel)

def box27689_2_gram25 : Tree 12 := .split 8 0x2130a08775a35371327075a353717031 3 7 (43537026544736) box27689_2_gram26 box27689_2_gram27
private theorem box27689_2_gram25_checked : box27689_2_gram25.checkToFrom row27689Orientation.signs (fun _ => false) box27689_2_gram24_left = true :=
  Tree.checkToFrom_split_eq box27689_2_gram25_run box27689_2_gram25_left_eq box27689_2_gram25_right_eq box27689_2_gram26_checked box27689_2_gram27_checked

private def box27689_2_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_2_gram24_right.bind (run row27689Orientation.signs 17 0x7532321052b675a352732173b5715371b27121303210b17575a3b173217353713270))).map Grid.toRows)
private def box27689_2_gram28_run0 : Option (Grid 12) := box27689_2_gram28_run0Rows.map Grid.ofRows
private theorem box27689_2_gram28_run0_eq : (box27689_2_gram24_right.bind (run row27689Orientation.signs 17 0x7532321052b675a352732173b5715371b27121303210b17575a3b173217353713270)) = box27689_2_gram28_run0 := by decide +kernel

private theorem box27689_2_gram28_run : box27689_2_gram24_right.bind (run row27689Orientation.signs 17 0x7532321052b675a352732173b5715371b27121303210b17575a3b173217353713270) = box27689_2_gram28_run0 :=
  box27689_2_gram28_run0_eq

def box27689_2_gram28 : Tree 12 := .close 17 0x7532321052b675a352732173b5715371b27121303210b17575a3b173217353713270
private theorem box27689_2_gram28_checked : box27689_2_gram28.checkToFrom row27689Orientation.signs (fun _ => false) box27689_2_gram24_right = true :=
  Tree.checkToFrom_close_eq box27689_2_gram28_run (by decide +kernel)

def box27689_2_gram24 : Tree 12 := .split 7 0xb375b175b5737032327075a37031 1 7 (-39396362540815) box27689_2_gram25 box27689_2_gram28
private theorem box27689_2_gram24_checked : box27689_2_gram24.checkToFrom row27689Orientation.signs (fun _ => false) box27689_2_gram23_left = true :=
  Tree.checkToFrom_split_eq box27689_2_gram24_run box27689_2_gram24_left_eq box27689_2_gram24_right_eq box27689_2_gram25_checked box27689_2_gram28_checked

private def box27689_2_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_2_gram23_right.bind (run row27689Orientation.signs 5 0xb37575a375a252a3a387))).map Grid.toRows)
private def box27689_2_gram29_run0 : Option (Grid 12) := box27689_2_gram29_run0Rows.map Grid.ofRows
private theorem box27689_2_gram29_run0_eq : (box27689_2_gram23_right.bind (run row27689Orientation.signs 5 0xb37575a375a252a3a387)) = box27689_2_gram29_run0 := by decide +kernel

private theorem box27689_2_gram29_run : box27689_2_gram23_right.bind (run row27689Orientation.signs 5 0xb37575a375a252a3a387) = box27689_2_gram29_run0 :=
  box27689_2_gram29_run0_eq

private def box27689_2_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_2_gram29_run0 0 0 1 7 (-39396362540815) false).map Grid.toRows)
private def box27689_2_gram29_left : Option (Grid 12) := box27689_2_gram29_leftRows.map Grid.ofRows
private theorem box27689_2_gram29_left_eq : splitChild? row27689Orientation.signs box27689_2_gram29_run0 0 0 1 7 (-39396362540815) false = box27689_2_gram29_left := by decide +kernel

private def box27689_2_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_2_gram29_run0 0 0 1 7 (-39396362540815) true).map Grid.toRows)
private def box27689_2_gram29_right : Option (Grid 12) := box27689_2_gram29_rightRows.map Grid.ofRows
private theorem box27689_2_gram29_right_eq : splitChild? row27689Orientation.signs box27689_2_gram29_run0 0 0 1 7 (-39396362540815) true = box27689_2_gram29_right := by decide +kernel

private def box27689_2_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_2_gram29_left.bind (run row27689Orientation.signs 4 0x4351954154718271))).map Grid.toRows)
private def box27689_2_gram30_run0 : Option (Grid 12) := box27689_2_gram30_run0Rows.map Grid.ofRows
private theorem box27689_2_gram30_run0_eq : (box27689_2_gram29_left.bind (run row27689Orientation.signs 4 0x4351954154718271)) = box27689_2_gram30_run0 := by decide +kernel

private theorem box27689_2_gram30_run : box27689_2_gram29_left.bind (run row27689Orientation.signs 4 0x4351954154718271) = box27689_2_gram30_run0 :=
  box27689_2_gram30_run0_eq

private def box27689_2_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_2_gram30_run0 0 0 3 7 (89639644920329) false).map Grid.toRows)
private def box27689_2_gram30_left : Option (Grid 12) := box27689_2_gram30_leftRows.map Grid.ofRows
private theorem box27689_2_gram30_left_eq : splitChild? row27689Orientation.signs box27689_2_gram30_run0 0 0 3 7 (89639644920329) false = box27689_2_gram30_left := by decide +kernel

private def box27689_2_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_2_gram30_run0 0 0 3 7 (89639644920329) true).map Grid.toRows)
private def box27689_2_gram30_right : Option (Grid 12) := box27689_2_gram30_rightRows.map Grid.ofRows
private theorem box27689_2_gram30_right_eq : splitChild? row27689Orientation.signs box27689_2_gram30_run0 0 0 3 7 (89639644920329) true = box27689_2_gram30_right := by decide +kernel

private def box27689_2_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_2_gram30_left.bind (run row27689Orientation.signs 32 0xb2a882a7b26552a38273a25353a2b56232a052b6b265b573b273a27332a052b6b37575a352a3ba73b573b273a2735371a05132a0b375a17575a3a273a0735073a05170513270a387a187a17575a3817350737031))).map Grid.toRows)
private def box27689_2_gram31_run0 : Option (Grid 12) := box27689_2_gram31_run0Rows.map Grid.ofRows
private theorem box27689_2_gram31_run0_eq : (box27689_2_gram30_left.bind (run row27689Orientation.signs 32 0xb2a882a7b26552a38273a25353a2b56232a052b6b265b573b273a27332a052b6b37575a352a3ba73b573b273a2735371a05132a0b375a17575a3a273a0735073a05170513270a387a187a17575a3817350737031)) = box27689_2_gram31_run0 := by decide +kernel

private def box27689_2_gram31_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_2_gram31_run0.bind (run row27689Orientation.signs 10 0xb2a882a7b26552a38273a25353a2b56232a052b6))).map Grid.toRows)
private def box27689_2_gram31_run32 : Option (Grid 12) := box27689_2_gram31_run32Rows.map Grid.ofRows
private theorem box27689_2_gram31_run32_eq : (box27689_2_gram31_run0.bind (run row27689Orientation.signs 10 0xb2a882a7b26552a38273a25353a2b56232a052b6)) = box27689_2_gram31_run32 := by decide +kernel

private theorem box27689_2_gram31_run : box27689_2_gram30_left.bind (run row27689Orientation.signs 42 0xb2a882a7b26552a38273a25353a2b56232a052b6b265b573b273a27332a052b6b37575a352a3ba73b573b273a2735371a05132a0b375a17575a3a273a0735073a05170513270a387a187a17575a3817350737031) = box27689_2_gram31_run32 :=
  run_from_eq row27689Orientation.signs 32 10 0xb2a882a7b26552a38273a25353a2b56232a052b6b265b573b273a27332a052b6b37575a352a3ba73b573b273a2735371a05132a0b375a17575a3a273a0735073a05170513270a387a187a17575a3817350737031 box27689_2_gram31_run0_eq (box27689_2_gram31_run32_eq)

def box27689_2_gram31 : Tree 12 := .close 42 0xb2a882a7b26552a38273a25353a2b56232a052b6b265b573b273a27332a052b6b37575a352a3ba73b573b273a2735371a05132a0b375a17575a3a273a0735073a05170513270a387a187a17575a3817350737031
private theorem box27689_2_gram31_checked : box27689_2_gram31.checkToFrom row27689Orientation.signs (fun _ => false) box27689_2_gram30_left = true :=
  Tree.checkToFrom_close_eq box27689_2_gram31_run (by decide +kernel)

private def box27689_2_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_2_gram30_right.bind (run row27689Orientation.signs 32 0x8562853286b18621213032b882a752b6b3753275b1756175b26575a3a253b5625371b2617621b2a885a752b6b276b176b175617575a352a3ba93b193b5738273914353714351762132a02180a940b2a8b375617575a3ba9382738073a45354715371a0517051503132a0a94061a5b375a17575a3a973b573a073a4715371a0514031a387a187a175a97475a3817350739753537143717031))).map Grid.toRows)
private def box27689_2_gram32_run0 : Option (Grid 12) := box27689_2_gram32_run0Rows.map Grid.ofRows
private theorem box27689_2_gram32_run0_eq : (box27689_2_gram30_right.bind (run row27689Orientation.signs 32 0x8562853286b18621213032b882a752b6b3753275b1756175b26575a3a253b5625371b2617621b2a885a752b6b276b176b175617575a352a3ba93b193b5738273914353714351762132a02180a940b2a8b375617575a3ba9382738073a45354715371a0517051503132a0a94061a5b375a17575a3a973b573a073a4715371a0514031a387a187a175a97475a3817350739753537143717031)) = box27689_2_gram32_run0 := by decide +kernel

private def box27689_2_gram32_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_2_gram32_run0.bind (run row27689Orientation.signs 32 0x8562853286b18621213032b882a752b6b3753275b1756175b26575a3a253b5625371b2617621b2a885a752b6b276b176b175617575a352a3ba93b193b5738273914353714351762132a02180a940b2a8b375617575a3ba93))).map Grid.toRows)
private def box27689_2_gram32_run32 : Option (Grid 12) := box27689_2_gram32_run32Rows.map Grid.ofRows
private theorem box27689_2_gram32_run32_eq : (box27689_2_gram32_run0.bind (run row27689Orientation.signs 32 0x8562853286b18621213032b882a752b6b3753275b1756175b26575a3a253b5625371b2617621b2a885a752b6b276b176b175617575a352a3ba93b193b5738273914353714351762132a02180a940b2a8b375617575a3ba93)) = box27689_2_gram32_run32 := by decide +kernel

private def box27689_2_gram32_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_2_gram32_run32.bind (run row27689Orientation.signs 12 0x8562853286b18621213032b882a752b6b3753275b1756175))).map Grid.toRows)
private def box27689_2_gram32_run64 : Option (Grid 12) := box27689_2_gram32_run64Rows.map Grid.ofRows
private theorem box27689_2_gram32_run64_eq : (box27689_2_gram32_run32.bind (run row27689Orientation.signs 12 0x8562853286b18621213032b882a752b6b3753275b1756175)) = box27689_2_gram32_run64 := by decide +kernel

private theorem box27689_2_gram32_run : box27689_2_gram30_right.bind (run row27689Orientation.signs 76 0x8562853286b18621213032b882a752b6b3753275b1756175b26575a3a253b5625371b2617621b2a885a752b6b276b176b175617575a352a3ba93b193b5738273914353714351762132a02180a940b2a8b375617575a3ba9382738073a45354715371a0517051503132a0a94061a5b375a17575a3a973b573a073a4715371a0514031a387a187a175a97475a3817350739753537143717031) = box27689_2_gram32_run64 :=
  run_from_eq row27689Orientation.signs 32 44 0x8562853286b18621213032b882a752b6b3753275b1756175b26575a3a253b5625371b2617621b2a885a752b6b276b176b175617575a352a3ba93b193b5738273914353714351762132a02180a940b2a8b375617575a3ba9382738073a45354715371a0517051503132a0a94061a5b375a17575a3a973b573a073a4715371a0514031a387a187a175a97475a3817350739753537143717031 box27689_2_gram32_run0_eq (run_from_eq row27689Orientation.signs 32 12 0x8562853286b18621213032b882a752b6b3753275b1756175b26575a3a253b5625371b2617621b2a885a752b6b276b176b175617575a352a3ba93b193b5738273914353714351762132a02180a940b2a8b375617575a3ba93 box27689_2_gram32_run32_eq (box27689_2_gram32_run64_eq))

def box27689_2_gram32 : Tree 12 := .close 76 0x8562853286b18621213032b882a752b6b3753275b1756175b26575a3a253b5625371b2617621b2a885a752b6b276b176b175617575a352a3ba93b193b5738273914353714351762132a02180a940b2a8b375617575a3ba9382738073a45354715371a0517051503132a0a94061a5b375a17575a3a973b573a073a4715371a0514031a387a187a175a97475a3817350739753537143717031
private theorem box27689_2_gram32_checked : box27689_2_gram32.checkToFrom row27689Orientation.signs (fun _ => false) box27689_2_gram30_right = true :=
  Tree.checkToFrom_close_eq box27689_2_gram32_run (by decide +kernel)

def box27689_2_gram30 : Tree 12 := .split 4 0x4351954154718271 3 7 (89639644920329) box27689_2_gram31 box27689_2_gram32
private theorem box27689_2_gram30_checked : box27689_2_gram30.checkToFrom row27689Orientation.signs (fun _ => false) box27689_2_gram29_left = true :=
  Tree.checkToFrom_split_eq box27689_2_gram30_run box27689_2_gram30_left_eq box27689_2_gram30_right_eq box27689_2_gram31_checked box27689_2_gram32_checked

private def box27689_2_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_2_gram29_right.bind (run row27689Orientation.signs 6 0xb193a031a187817491434371))).map Grid.toRows)
private def box27689_2_gram33_run0 : Option (Grid 12) := box27689_2_gram33_run0Rows.map Grid.ofRows
private theorem box27689_2_gram33_run0_eq : (box27689_2_gram29_right.bind (run row27689Orientation.signs 6 0xb193a031a187817491434371)) = box27689_2_gram33_run0 := by decide +kernel

private theorem box27689_2_gram33_run : box27689_2_gram29_right.bind (run row27689Orientation.signs 6 0xb193a031a187817491434371) = box27689_2_gram33_run0 :=
  box27689_2_gram33_run0_eq

private def box27689_2_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_2_gram33_run0 0 0 3 7 (89639644920329) false).map Grid.toRows)
private def box27689_2_gram33_left : Option (Grid 12) := box27689_2_gram33_leftRows.map Grid.ofRows
private theorem box27689_2_gram33_left_eq : splitChild? row27689Orientation.signs box27689_2_gram33_run0 0 0 3 7 (89639644920329) false = box27689_2_gram33_left := by decide +kernel

private def box27689_2_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_2_gram33_run0 0 0 3 7 (89639644920329) true).map Grid.toRows)
private def box27689_2_gram33_right : Option (Grid 12) := box27689_2_gram33_rightRows.map Grid.ofRows
private theorem box27689_2_gram33_right_eq : splitChild? row27689Orientation.signs box27689_2_gram33_run0 0 0 3 7 (89639644920329) true = box27689_2_gram33_right := by decide +kernel

private def box27689_2_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_2_gram33_left.bind (run row27689Orientation.signs 17 0x52b652a3b273a273b57132a0b375b17575a3a273a073b57153713270a387b1737031))).map Grid.toRows)
private def box27689_2_gram34_run0 : Option (Grid 12) := box27689_2_gram34_run0Rows.map Grid.ofRows
private theorem box27689_2_gram34_run0_eq : (box27689_2_gram33_left.bind (run row27689Orientation.signs 17 0x52b652a3b273a273b57132a0b375b17575a3a273a073b57153713270a387b1737031)) = box27689_2_gram34_run0 := by decide +kernel

private theorem box27689_2_gram34_run : box27689_2_gram33_left.bind (run row27689Orientation.signs 17 0x52b652a3b273a273b57132a0b375b17575a3a273a073b57153713270a387b1737031) = box27689_2_gram34_run0 :=
  box27689_2_gram34_run0_eq

def box27689_2_gram34 : Tree 12 := .close 17 0x52b652a3b273a273b57132a0b375b17575a3a273a073b57153713270a387b1737031
private theorem box27689_2_gram34_checked : box27689_2_gram34.checkToFrom row27689Orientation.signs (fun _ => false) box27689_2_gram33_left = true :=
  Tree.checkToFrom_close_eq box27689_2_gram34_run (by decide +kernel)

private def box27689_2_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_2_gram33_right.bind (run row27689Orientation.signs 3 0x817471838173))).map Grid.toRows)
private def box27689_2_gram35_run0 : Option (Grid 12) := box27689_2_gram35_run0Rows.map Grid.ofRows
private theorem box27689_2_gram35_run0_eq : (box27689_2_gram33_right.bind (run row27689Orientation.signs 3 0x817471838173)) = box27689_2_gram35_run0 := by decide +kernel

private theorem box27689_2_gram35_run : box27689_2_gram33_right.bind (run row27689Orientation.signs 3 0x817471838173) = box27689_2_gram35_run0 :=
  box27689_2_gram35_run0_eq

def box27689_2_gram35 : Tree 12 := .close 3 0x817471838173
private theorem box27689_2_gram35_checked : box27689_2_gram35.checkToFrom row27689Orientation.signs (fun _ => false) box27689_2_gram33_right = true :=
  Tree.checkToFrom_close_eq box27689_2_gram35_run (by decide +kernel)

def box27689_2_gram33 : Tree 12 := .split 6 0xb193a031a187817491434371 3 7 (89639644920329) box27689_2_gram34 box27689_2_gram35
private theorem box27689_2_gram33_checked : box27689_2_gram33.checkToFrom row27689Orientation.signs (fun _ => false) box27689_2_gram29_right = true :=
  Tree.checkToFrom_split_eq box27689_2_gram33_run box27689_2_gram33_left_eq box27689_2_gram33_right_eq box27689_2_gram34_checked box27689_2_gram35_checked

def box27689_2_gram29 : Tree 12 := .split 5 0xb37575a375a252a3a387 1 7 (-39396362540815) box27689_2_gram30 box27689_2_gram33
private theorem box27689_2_gram29_checked : box27689_2_gram29.checkToFrom row27689Orientation.signs (fun _ => false) box27689_2_gram23_right = true :=
  Tree.checkToFrom_split_eq box27689_2_gram29_run box27689_2_gram29_left_eq box27689_2_gram29_right_eq box27689_2_gram30_checked box27689_2_gram33_checked

def box27689_2_gram23 : Tree 12 := .split 0 0x0 3 7 (66588335732533) box27689_2_gram24 box27689_2_gram29
private theorem box27689_2_gram23_checked : box27689_2_gram23.checkToFrom row27689Orientation.signs (fun _ => false) box27689_2_gram5_right = true :=
  Tree.checkToFrom_split_eq box27689_2_gram23_run box27689_2_gram23_left_eq box27689_2_gram23_right_eq box27689_2_gram24_checked box27689_2_gram29_checked

def box27689_2_gram5 : Tree 12 := .split 0 0x0 1 7 (-63039195157743) box27689_2_gram6 box27689_2_gram23
private theorem box27689_2_gram5_checked : box27689_2_gram5.checkToFrom row27689Orientation.signs (fun _ => false) box27689_2_gram4_left = true :=
  Tree.checkToFrom_split_eq box27689_2_gram5_run box27689_2_gram5_left_eq box27689_2_gram5_right_eq box27689_2_gram6_checked box27689_2_gram23_checked

private def box27689_2_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_2_gram4_right.bind (run row27689Orientation.signs 1 0xb397))).map Grid.toRows)
private def box27689_2_gram36_run0 : Option (Grid 12) := box27689_2_gram36_run0Rows.map Grid.ofRows
private theorem box27689_2_gram36_run0_eq : (box27689_2_gram4_right.bind (run row27689Orientation.signs 1 0xb397)) = box27689_2_gram36_run0 := by decide +kernel

private theorem box27689_2_gram36_run : box27689_2_gram4_right.bind (run row27689Orientation.signs 1 0xb397) = box27689_2_gram36_run0 :=
  box27689_2_gram36_run0_eq

private def box27689_2_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_2_gram36_run0 0 0 1 7 (-63039195157743) false).map Grid.toRows)
private def box27689_2_gram36_left : Option (Grid 12) := box27689_2_gram36_leftRows.map Grid.ofRows
private theorem box27689_2_gram36_left_eq : splitChild? row27689Orientation.signs box27689_2_gram36_run0 0 0 1 7 (-63039195157743) false = box27689_2_gram36_left := by decide +kernel

private def box27689_2_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_2_gram36_run0 0 0 1 7 (-63039195157743) true).map Grid.toRows)
private def box27689_2_gram36_right : Option (Grid 12) := box27689_2_gram36_rightRows.map Grid.ofRows
private theorem box27689_2_gram36_right_eq : splitChild? row27689Orientation.signs box27689_2_gram36_run0 0 0 1 7 (-63039195157743) true = box27689_2_gram36_right := by decide +kernel

private def box27689_2_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_2_gram36_left.bind (run row27689Orientation.signs 12 0x75a3758373212130321075a885a7213075a885a732717531))).map Grid.toRows)
private def box27689_2_gram37_run0 : Option (Grid 12) := box27689_2_gram37_run0Rows.map Grid.ofRows
private theorem box27689_2_gram37_run0_eq : (box27689_2_gram36_left.bind (run row27689Orientation.signs 12 0x75a3758373212130321075a885a7213075a885a732717531)) = box27689_2_gram37_run0 := by decide +kernel

private theorem box27689_2_gram37_run : box27689_2_gram36_left.bind (run row27689Orientation.signs 12 0x75a3758373212130321075a885a7213075a885a732717531) = box27689_2_gram37_run0 :=
  box27689_2_gram37_run0_eq

def box27689_2_gram37 : Tree 12 := .close 12 0x75a3758373212130321075a885a7213075a885a732717531
private theorem box27689_2_gram37_checked : box27689_2_gram37.checkToFrom row27689Orientation.signs (fun _ => false) box27689_2_gram36_left = true :=
  Tree.checkToFrom_close_eq box27689_2_gram37_run (by decide +kernel)

private def box27689_2_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_2_gram36_right.bind (run row27689Orientation.signs 1 0xa187))).map Grid.toRows)
private def box27689_2_gram38_run0 : Option (Grid 12) := box27689_2_gram38_run0Rows.map Grid.ofRows
private theorem box27689_2_gram38_run0_eq : (box27689_2_gram36_right.bind (run row27689Orientation.signs 1 0xa187)) = box27689_2_gram38_run0 := by decide +kernel

private theorem box27689_2_gram38_run : box27689_2_gram36_right.bind (run row27689Orientation.signs 1 0xa187) = box27689_2_gram38_run0 :=
  box27689_2_gram38_run0_eq

private def box27689_2_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_2_gram38_run0 0 0 3 7 (158793572483719) false).map Grid.toRows)
private def box27689_2_gram38_left : Option (Grid 12) := box27689_2_gram38_leftRows.map Grid.ofRows
private theorem box27689_2_gram38_left_eq : splitChild? row27689Orientation.signs box27689_2_gram38_run0 0 0 3 7 (158793572483719) false = box27689_2_gram38_left := by decide +kernel

private def box27689_2_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_2_gram38_run0 0 0 3 7 (158793572483719) true).map Grid.toRows)
private def box27689_2_gram38_right : Option (Grid 12) := box27689_2_gram38_rightRows.map Grid.ofRows
private theorem box27689_2_gram38_right_eq : splitChild? row27689Orientation.signs box27689_2_gram38_run0 0 0 3 7 (158793572483719) true = box27689_2_gram38_right := by decide +kernel

private def box27689_2_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_2_gram38_left.bind (run row27689Orientation.signs 3 0xa38782738073))).map Grid.toRows)
private def box27689_2_gram39_run0 : Option (Grid 12) := box27689_2_gram39_run0Rows.map Grid.ofRows
private theorem box27689_2_gram39_run0_eq : (box27689_2_gram38_left.bind (run row27689Orientation.signs 3 0xa38782738073)) = box27689_2_gram39_run0 := by decide +kernel

private theorem box27689_2_gram39_run : box27689_2_gram38_left.bind (run row27689Orientation.signs 3 0xa38782738073) = box27689_2_gram39_run0 :=
  box27689_2_gram39_run0_eq

private def box27689_2_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_2_gram39_run0 0 0 1 7 (-39396362540815) false).map Grid.toRows)
private def box27689_2_gram39_left : Option (Grid 12) := box27689_2_gram39_leftRows.map Grid.ofRows
private theorem box27689_2_gram39_left_eq : splitChild? row27689Orientation.signs box27689_2_gram39_run0 0 0 1 7 (-39396362540815) false = box27689_2_gram39_left := by decide +kernel

private def box27689_2_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_2_gram39_run0 0 0 1 7 (-39396362540815) true).map Grid.toRows)
private def box27689_2_gram39_right : Option (Grid 12) := box27689_2_gram39_rightRows.map Grid.ofRows
private theorem box27689_2_gram39_right_eq : splitChild? row27689Orientation.signs box27689_2_gram39_run0 0 0 1 7 (-39396362540815) true = box27689_2_gram39_right := by decide +kernel

private def box27689_2_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_2_gram39_left.bind (run row27689Orientation.signs 9 0x758385a77583857385a775a375a1a1877531))).map Grid.toRows)
private def box27689_2_gram40_run0 : Option (Grid 12) := box27689_2_gram40_run0Rows.map Grid.ofRows
private theorem box27689_2_gram40_run0_eq : (box27689_2_gram39_left.bind (run row27689Orientation.signs 9 0x758385a77583857385a775a375a1a1877531)) = box27689_2_gram40_run0 := by decide +kernel

private theorem box27689_2_gram40_run : box27689_2_gram39_left.bind (run row27689Orientation.signs 9 0x758385a77583857385a775a375a1a1877531) = box27689_2_gram40_run0 :=
  box27689_2_gram40_run0_eq

def box27689_2_gram40 : Tree 12 := .close 9 0x758385a77583857385a775a375a1a1877531
private theorem box27689_2_gram40_checked : box27689_2_gram40.checkToFrom row27689Orientation.signs (fun _ => false) box27689_2_gram39_left = true :=
  Tree.checkToFrom_close_eq box27689_2_gram40_run (by decide +kernel)

private def box27689_2_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_2_gram39_right.bind (run row27689Orientation.signs 28 0x52b652a3b281b571827121803210b197b17575a38193978382712180984075a18471827180312180b174a1748174b1939143804343718271))).map Grid.toRows)
private def box27689_2_gram41_run0 : Option (Grid 12) := box27689_2_gram41_run0Rows.map Grid.ofRows
private theorem box27689_2_gram41_run0_eq : (box27689_2_gram39_right.bind (run row27689Orientation.signs 28 0x52b652a3b281b571827121803210b197b17575a38193978382712180984075a18471827180312180b174a1748174b1939143804343718271)) = box27689_2_gram41_run0 := by decide +kernel

private theorem box27689_2_gram41_run : box27689_2_gram39_right.bind (run row27689Orientation.signs 28 0x52b652a3b281b571827121803210b197b17575a38193978382712180984075a18471827180312180b174a1748174b1939143804343718271) = box27689_2_gram41_run0 :=
  box27689_2_gram41_run0_eq

def box27689_2_gram41 : Tree 12 := .close 28 0x52b652a3b281b571827121803210b197b17575a38193978382712180984075a18471827180312180b174a1748174b1939143804343718271
private theorem box27689_2_gram41_checked : box27689_2_gram41.checkToFrom row27689Orientation.signs (fun _ => false) box27689_2_gram39_right = true :=
  Tree.checkToFrom_close_eq box27689_2_gram41_run (by decide +kernel)

def box27689_2_gram39 : Tree 12 := .split 3 0xa38782738073 1 7 (-39396362540815) box27689_2_gram40 box27689_2_gram41
private theorem box27689_2_gram39_checked : box27689_2_gram39.checkToFrom row27689Orientation.signs (fun _ => false) box27689_2_gram38_left = true :=
  Tree.checkToFrom_split_eq box27689_2_gram39_run box27689_2_gram39_left_eq box27689_2_gram39_right_eq box27689_2_gram40_checked box27689_2_gram41_checked

private def box27689_2_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_2_gram38_right.bind (run row27689Orientation.signs 7 0x108771a5a1757093804343717531))).map Grid.toRows)
private def box27689_2_gram42_run0 : Option (Grid 12) := box27689_2_gram42_run0Rows.map Grid.ofRows
private theorem box27689_2_gram42_run0_eq : (box27689_2_gram38_right.bind (run row27689Orientation.signs 7 0x108771a5a1757093804343717531)) = box27689_2_gram42_run0 := by decide +kernel

private theorem box27689_2_gram42_run : box27689_2_gram38_right.bind (run row27689Orientation.signs 7 0x108771a5a1757093804343717531) = box27689_2_gram42_run0 :=
  box27689_2_gram42_run0_eq

def box27689_2_gram42 : Tree 12 := .close 7 0x108771a5a1757093804343717531
private theorem box27689_2_gram42_checked : box27689_2_gram42.checkToFrom row27689Orientation.signs (fun _ => false) box27689_2_gram38_right = true :=
  Tree.checkToFrom_close_eq box27689_2_gram42_run (by decide +kernel)

def box27689_2_gram38 : Tree 12 := .split 1 0xa187 3 7 (158793572483719) box27689_2_gram39 box27689_2_gram42
private theorem box27689_2_gram38_checked : box27689_2_gram38.checkToFrom row27689Orientation.signs (fun _ => false) box27689_2_gram36_right = true :=
  Tree.checkToFrom_split_eq box27689_2_gram38_run box27689_2_gram38_left_eq box27689_2_gram38_right_eq box27689_2_gram39_checked box27689_2_gram42_checked

def box27689_2_gram36 : Tree 12 := .split 1 0xb397 1 7 (-63039195157743) box27689_2_gram37 box27689_2_gram38
private theorem box27689_2_gram36_checked : box27689_2_gram36.checkToFrom row27689Orientation.signs (fun _ => false) box27689_2_gram4_right = true :=
  Tree.checkToFrom_split_eq box27689_2_gram36_run box27689_2_gram36_left_eq box27689_2_gram36_right_eq box27689_2_gram37_checked box27689_2_gram38_checked

def box27689_2_gram4 : Tree 12 := .split 0 0x0 3 7 (112690954108126) box27689_2_gram5 box27689_2_gram36
private theorem box27689_2_gram4_checked : box27689_2_gram4.checkToFrom row27689Orientation.signs (fun _ => false) box27689_2_gram0_right = true :=
  Tree.checkToFrom_split_eq box27689_2_gram4_run box27689_2_gram4_left_eq box27689_2_gram4_right_eq box27689_2_gram5_checked box27689_2_gram36_checked

def box27689_2_gram0 : Tree 12 := .split 7 0x76b221303210b276439021303210 1 7 (-110324860391599) box27689_2_gram1 box27689_2_gram4
private theorem box27689_2_gram0_checked : box27689_2_gram0.checkToFrom row27689Orientation.signs (fun _ => false) box27689_2_start = true :=
  Tree.checkToFrom_split_eq box27689_2_gram0_run box27689_2_gram0_left_eq box27689_2_gram0_right_eq box27689_2_gram1_checked box27689_2_gram4_checked

def box27689_2 : CoherenceTree 12 := .box box27689_2_gram0

theorem box27689_2_checked : box27689_2.withAngles row27689Pattern row27689Orientation.signs row27689Cuts
    (fun _ _ => false) (204526754952379, 204896190859312) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27689Pattern) (s := row27689Orientation.signs) (cuts := row27689Cuts)
    (finish := (fun _ _ => false)) (b := (204526754952379, 204896190859312)) (t := box27689_2_gram0)
    box27689_2_start_eq box27689_2_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
