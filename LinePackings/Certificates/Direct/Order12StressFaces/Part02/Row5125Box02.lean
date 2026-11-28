module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part02.Row5125Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part02.Row5125Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 5125 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box5125_2_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row5125Pattern row5125Cuts (204526754952379, 204896190859312)))).map Grid.toRows)
private def box5125_2_start : Option (Grid 12) := box5125_2_startRows.map Grid.ofRows
private theorem box5125_2_start_eq : (some (angleStart row5125Pattern row5125Cuts (204526754952379, 204896190859312))) = box5125_2_start := by decide +kernel

private def box5125_2_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_2_start.bind (run row5125Orientation.signs 8 0x326121303210326121303210714332612130a1745163326121303210))).map Grid.toRows)
private def box5125_2_gram0_run0 : Option (Grid 12) := box5125_2_gram0_run0Rows.map Grid.ofRows
private theorem box5125_2_gram0_run0_eq : (box5125_2_start.bind (run row5125Orientation.signs 8 0x326121303210326121303210714332612130a1745163326121303210)) = box5125_2_gram0_run0 := by decide +kernel

private def box5125_2_gram0_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_2_gram0_run0.bind (run row5125Orientation.signs 6 0x326121303210326121303210))).map Grid.toRows)
private def box5125_2_gram0_run8 : Option (Grid 12) := box5125_2_gram0_run8Rows.map Grid.ofRows
private theorem box5125_2_gram0_run8_eq : (box5125_2_gram0_run0.bind (run row5125Orientation.signs 6 0x326121303210326121303210)) = box5125_2_gram0_run8 := by decide +kernel

private theorem box5125_2_gram0_run : box5125_2_start.bind (run row5125Orientation.signs 14 0x326121303210326121303210714332612130a1745163326121303210) = box5125_2_gram0_run8 :=
  run_from_eq row5125Orientation.signs 8 6 0x326121303210326121303210714332612130a1745163326121303210 box5125_2_gram0_run0_eq (box5125_2_gram0_run8_eq)

private def box5125_2_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5125Orientation.signs box5125_2_gram0_run8 0 0 6 9 (-110324860391599) false).map Grid.toRows)
private def box5125_2_gram0_left : Option (Grid 12) := box5125_2_gram0_leftRows.map Grid.ofRows
private theorem box5125_2_gram0_left_eq : splitChild? row5125Orientation.signs box5125_2_gram0_run8 0 0 6 9 (-110324860391599) false = box5125_2_gram0_left := by decide +kernel

private def box5125_2_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5125Orientation.signs box5125_2_gram0_run8 0 0 6 9 (-110324860391599) true).map Grid.toRows)
private def box5125_2_gram0_right : Option (Grid 12) := box5125_2_gram0_rightRows.map Grid.ofRows
private theorem box5125_2_gram0_right_eq : splitChild? row5125Orientation.signs box5125_2_gram0_run8 0 0 6 9 (-110324860391599) true = box5125_2_gram0_right := by decide +kernel

private def box5125_2_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_2_gram0_left.bind (run row5125Orientation.signs 8 0x4031213042103210437140312130a695))).map Grid.toRows)
private def box5125_2_gram1_run0 : Option (Grid 12) := box5125_2_gram1_run0Rows.map Grid.ofRows
private theorem box5125_2_gram1_run0_eq : (box5125_2_gram0_left.bind (run row5125Orientation.signs 8 0x4031213042103210437140312130a695)) = box5125_2_gram1_run0 := by decide +kernel

private theorem box5125_2_gram1_run : box5125_2_gram0_left.bind (run row5125Orientation.signs 8 0x4031213042103210437140312130a695) = box5125_2_gram1_run0 :=
  box5125_2_gram1_run0_eq

private def box5125_2_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5125Orientation.signs box5125_2_gram1_run0 0 0 10 11 (95688525046292) false).map Grid.toRows)
private def box5125_2_gram1_left : Option (Grid 12) := box5125_2_gram1_leftRows.map Grid.ofRows
private theorem box5125_2_gram1_left_eq : splitChild? row5125Orientation.signs box5125_2_gram1_run0 0 0 10 11 (95688525046292) false = box5125_2_gram1_left := by decide +kernel

private def box5125_2_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5125Orientation.signs box5125_2_gram1_run0 0 0 10 11 (95688525046292) true).map Grid.toRows)
private def box5125_2_gram1_right : Option (Grid 12) := box5125_2_gram1_rightRows.map Grid.ofRows
private theorem box5125_2_gram1_right_eq : splitChild? row5125Orientation.signs box5125_2_gram1_run0 0 0 10 11 (95688525046292) true = box5125_2_gram1_right := by decide +kernel

private def box5125_2_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_2_gram1_left.bind (run row5125Orientation.signs 3 0x76b9a4b9b7a5))).map Grid.toRows)
private def box5125_2_gram2_run0 : Option (Grid 12) := box5125_2_gram2_run0Rows.map Grid.ofRows
private theorem box5125_2_gram2_run0_eq : (box5125_2_gram1_left.bind (run row5125Orientation.signs 3 0x76b9a4b9b7a5)) = box5125_2_gram2_run0 := by decide +kernel

private theorem box5125_2_gram2_run : box5125_2_gram1_left.bind (run row5125Orientation.signs 3 0x76b9a4b9b7a5) = box5125_2_gram2_run0 :=
  box5125_2_gram2_run0_eq

private def box5125_2_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5125Orientation.signs box5125_2_gram2_run0 0 0 6 9 (-157610525625456) false).map Grid.toRows)
private def box5125_2_gram2_left : Option (Grid 12) := box5125_2_gram2_leftRows.map Grid.ofRows
private theorem box5125_2_gram2_left_eq : splitChild? row5125Orientation.signs box5125_2_gram2_run0 0 0 6 9 (-157610525625456) false = box5125_2_gram2_left := by decide +kernel

private def box5125_2_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5125Orientation.signs box5125_2_gram2_run0 0 0 6 9 (-157610525625456) true).map Grid.toRows)
private def box5125_2_gram2_right : Option (Grid 12) := box5125_2_gram2_rightRows.map Grid.ofRows
private theorem box5125_2_gram2_right_eq : splitChild? row5125Orientation.signs box5125_2_gram2_run0 0 0 6 9 (-157610525625456) true = box5125_2_gram2_right := by decide +kernel

private def box5125_2_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_2_gram2_left.bind (run row5125Orientation.signs 8 0x76b9b7a9ba97b79676a5a69565929261))).map Grid.toRows)
private def box5125_2_gram3_run0 : Option (Grid 12) := box5125_2_gram3_run0Rows.map Grid.ofRows
private theorem box5125_2_gram3_run0_eq : (box5125_2_gram2_left.bind (run row5125Orientation.signs 8 0x76b9b7a9ba97b79676a5a69565929261)) = box5125_2_gram3_run0 := by decide +kernel

private theorem box5125_2_gram3_run : box5125_2_gram2_left.bind (run row5125Orientation.signs 8 0x76b9b7a9ba97b79676a5a69565929261) = box5125_2_gram3_run0 :=
  box5125_2_gram3_run0_eq

def box5125_2_gram3 : Tree 12 := .close 8 0x76b9b7a9ba97b79676a5a69565929261
private theorem box5125_2_gram3_checked : box5125_2_gram3.checkToFrom row5125Orientation.signs (fun _ => false) box5125_2_gram2_left = true :=
  Tree.checkToFrom_close_eq box5125_2_gram3_run (by decide +kernel)

private def box5125_2_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_2_gram2_right.bind (run row5125Orientation.signs 1 0xa697))).map Grid.toRows)
private def box5125_2_gram4_run0 : Option (Grid 12) := box5125_2_gram4_run0Rows.map Grid.ofRows
private theorem box5125_2_gram4_run0_eq : (box5125_2_gram2_right.bind (run row5125Orientation.signs 1 0xa697)) = box5125_2_gram4_run0 := by decide +kernel

private theorem box5125_2_gram4_run : box5125_2_gram2_right.bind (run row5125Orientation.signs 1 0xa697) = box5125_2_gram4_run0 :=
  box5125_2_gram4_run0_eq

private def box5125_2_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5125Orientation.signs box5125_2_gram4_run0 0 0 10 11 (55721027485089) false).map Grid.toRows)
private def box5125_2_gram4_left : Option (Grid 12) := box5125_2_gram4_leftRows.map Grid.ofRows
private theorem box5125_2_gram4_left_eq : splitChild? row5125Orientation.signs box5125_2_gram4_run0 0 0 10 11 (55721027485089) false = box5125_2_gram4_left := by decide +kernel

private def box5125_2_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5125Orientation.signs box5125_2_gram4_run0 0 0 10 11 (55721027485089) true).map Grid.toRows)
private def box5125_2_gram4_right : Option (Grid 12) := box5125_2_gram4_rightRows.map Grid.ofRows
private theorem box5125_2_gram4_right_eq : splitChild? row5125Orientation.signs box5125_2_gram4_run0 0 0 10 11 (55721027485089) true = box5125_2_gram4_right := by decide +kernel

private def box5125_2_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_2_gram4_left.bind (run row5125Orientation.signs 1 0xa6b9))).map Grid.toRows)
private def box5125_2_gram5_run0 : Option (Grid 12) := box5125_2_gram5_run0Rows.map Grid.ofRows
private theorem box5125_2_gram5_run0_eq : (box5125_2_gram4_left.bind (run row5125Orientation.signs 1 0xa6b9)) = box5125_2_gram5_run0 := by decide +kernel

private theorem box5125_2_gram5_run : box5125_2_gram4_left.bind (run row5125Orientation.signs 1 0xa6b9) = box5125_2_gram5_run0 :=
  box5125_2_gram5_run0_eq

def box5125_2_gram5 : Tree 12 := .close 1 0xa6b9
private theorem box5125_2_gram5_checked : box5125_2_gram5.checkToFrom row5125Orientation.signs (fun _ => false) box5125_2_gram4_left = true :=
  Tree.checkToFrom_close_eq box5125_2_gram5_run (by decide +kernel)

private def box5125_2_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_2_gram4_right.bind (run row5125Orientation.signs 8 0x432043b9b4a942a9a4b8b4a692a642a6ba96b3964296a4869376a27696a576a592a5a2656573647386baa6b976b964b9b7a9b4a9))).map Grid.toRows)
private def box5125_2_gram6_run0 : Option (Grid 12) := box5125_2_gram6_run0Rows.map Grid.ofRows
private theorem box5125_2_gram6_run0_eq : (box5125_2_gram4_right.bind (run row5125Orientation.signs 8 0x432043b9b4a942a9a4b8b4a692a642a6ba96b3964296a4869376a27696a576a592a5a2656573647386baa6b976b964b9b7a9b4a9)) = box5125_2_gram6_run0 := by decide +kernel

private def box5125_2_gram6_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_2_gram6_run0.bind (run row5125Orientation.signs 8 0x432043b9b4a942a9a4b8b4a692a642a6ba96b3964296a4869376a27696a576a592a5a265))).map Grid.toRows)
private def box5125_2_gram6_run8 : Option (Grid 12) := box5125_2_gram6_run8Rows.map Grid.ofRows
private theorem box5125_2_gram6_run8_eq : (box5125_2_gram6_run0.bind (run row5125Orientation.signs 8 0x432043b9b4a942a9a4b8b4a692a642a6ba96b3964296a4869376a27696a576a592a5a265)) = box5125_2_gram6_run8 := by decide +kernel

private def box5125_2_gram6_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_2_gram6_run8.bind (run row5125Orientation.signs 8 0x432043b9b4a942a9a4b8b4a692a642a6ba96b396))).map Grid.toRows)
private def box5125_2_gram6_run16 : Option (Grid 12) := box5125_2_gram6_run16Rows.map Grid.ofRows
private theorem box5125_2_gram6_run16_eq : (box5125_2_gram6_run8.bind (run row5125Orientation.signs 8 0x432043b9b4a942a9a4b8b4a692a642a6ba96b396)) = box5125_2_gram6_run16 := by decide +kernel

private def box5125_2_gram6_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_2_gram6_run16.bind (run row5125Orientation.signs 2 0x432043b9))).map Grid.toRows)
private def box5125_2_gram6_run24 : Option (Grid 12) := box5125_2_gram6_run24Rows.map Grid.ofRows
private theorem box5125_2_gram6_run24_eq : (box5125_2_gram6_run16.bind (run row5125Orientation.signs 2 0x432043b9)) = box5125_2_gram6_run24 := by decide +kernel

private theorem box5125_2_gram6_run : box5125_2_gram4_right.bind (run row5125Orientation.signs 26 0x432043b9b4a942a9a4b8b4a692a642a6ba96b3964296a4869376a27696a576a592a5a2656573647386baa6b976b964b9b7a9b4a9) = box5125_2_gram6_run24 :=
  run_from_eq row5125Orientation.signs 8 18 0x432043b9b4a942a9a4b8b4a692a642a6ba96b3964296a4869376a27696a576a592a5a2656573647386baa6b976b964b9b7a9b4a9 box5125_2_gram6_run0_eq (run_from_eq row5125Orientation.signs 8 10 0x432043b9b4a942a9a4b8b4a692a642a6ba96b3964296a4869376a27696a576a592a5a265 box5125_2_gram6_run8_eq (run_from_eq row5125Orientation.signs 8 2 0x432043b9b4a942a9a4b8b4a692a642a6ba96b396 box5125_2_gram6_run16_eq (box5125_2_gram6_run24_eq)))

def box5125_2_gram6 : Tree 12 := .close 26 0x432043b9b4a942a9a4b8b4a692a642a6ba96b3964296a4869376a27696a576a592a5a2656573647386baa6b976b964b9b7a9b4a9
private theorem box5125_2_gram6_checked : box5125_2_gram6.checkToFrom row5125Orientation.signs (fun _ => false) box5125_2_gram4_right = true :=
  Tree.checkToFrom_close_eq box5125_2_gram6_run (by decide +kernel)

def box5125_2_gram4 : Tree 12 := .split 1 0xa697 10 11 (55721027485089) box5125_2_gram5 box5125_2_gram6
private theorem box5125_2_gram4_checked : box5125_2_gram4.checkToFrom row5125Orientation.signs (fun _ => false) box5125_2_gram2_right = true :=
  Tree.checkToFrom_split_eq box5125_2_gram4_run box5125_2_gram4_left_eq box5125_2_gram4_right_eq box5125_2_gram5_checked box5125_2_gram6_checked

def box5125_2_gram2 : Tree 12 := .split 3 0x76b9a4b9b7a5 6 9 (-157610525625456) box5125_2_gram3 box5125_2_gram4
private theorem box5125_2_gram2_checked : box5125_2_gram2.checkToFrom row5125Orientation.signs (fun _ => false) box5125_2_gram1_left = true :=
  Tree.checkToFrom_split_eq box5125_2_gram2_run box5125_2_gram2_left_eq box5125_2_gram2_right_eq box5125_2_gram3_checked box5125_2_gram4_checked

private def box5125_2_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_2_gram1_right.bind (run row5125Orientation.signs 8 0x40314321402142704320429574a954a9a4b854b7b7a9b4a9))).map Grid.toRows)
private def box5125_2_gram7_run0 : Option (Grid 12) := box5125_2_gram7_run0Rows.map Grid.ofRows
private theorem box5125_2_gram7_run0_eq : (box5125_2_gram1_right.bind (run row5125Orientation.signs 8 0x40314321402142704320429574a954a9a4b854b7b7a9b4a9)) = box5125_2_gram7_run0 := by decide +kernel

private def box5125_2_gram7_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_2_gram7_run0.bind (run row5125Orientation.signs 4 0x4031432140214270))).map Grid.toRows)
private def box5125_2_gram7_run8 : Option (Grid 12) := box5125_2_gram7_run8Rows.map Grid.ofRows
private theorem box5125_2_gram7_run8_eq : (box5125_2_gram7_run0.bind (run row5125Orientation.signs 4 0x4031432140214270)) = box5125_2_gram7_run8 := by decide +kernel

private theorem box5125_2_gram7_run : box5125_2_gram1_right.bind (run row5125Orientation.signs 12 0x40314321402142704320429574a954a9a4b854b7b7a9b4a9) = box5125_2_gram7_run8 :=
  run_from_eq row5125Orientation.signs 8 4 0x40314321402142704320429574a954a9a4b854b7b7a9b4a9 box5125_2_gram7_run0_eq (box5125_2_gram7_run8_eq)

def box5125_2_gram7 : Tree 12 := .close 12 0x40314321402142704320429574a954a9a4b854b7b7a9b4a9
private theorem box5125_2_gram7_checked : box5125_2_gram7.checkToFrom row5125Orientation.signs (fun _ => false) box5125_2_gram1_right = true :=
  Tree.checkToFrom_close_eq box5125_2_gram7_run (by decide +kernel)

def box5125_2_gram1 : Tree 12 := .split 8 0x4031213042103210437140312130a695 10 11 (95688525046292) box5125_2_gram2 box5125_2_gram7
private theorem box5125_2_gram1_checked : box5125_2_gram1.checkToFrom row5125Orientation.signs (fun _ => false) box5125_2_gram0_left = true :=
  Tree.checkToFrom_split_eq box5125_2_gram1_run box5125_2_gram1_left_eq box5125_2_gram1_right_eq box5125_2_gram2_checked box5125_2_gram7_checked

private def box5125_2_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_2_gram0_right.bind (run row5125Orientation.signs 8 0xa6975173713232107621213032107132603232614031213032103261213032104371326121303210))).map Grid.toRows)
private def box5125_2_gram8_run0 : Option (Grid 12) := box5125_2_gram8_run0Rows.map Grid.ofRows
private theorem box5125_2_gram8_run0_eq : (box5125_2_gram0_right.bind (run row5125Orientation.signs 8 0xa6975173713232107621213032107132603232614031213032103261213032104371326121303210)) = box5125_2_gram8_run0 := by decide +kernel

private def box5125_2_gram8_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_2_gram8_run0.bind (run row5125Orientation.signs 8 0xa69751737132321076212130321071326032326140312130))).map Grid.toRows)
private def box5125_2_gram8_run8 : Option (Grid 12) := box5125_2_gram8_run8Rows.map Grid.ofRows
private theorem box5125_2_gram8_run8_eq : (box5125_2_gram8_run0.bind (run row5125Orientation.signs 8 0xa69751737132321076212130321071326032326140312130)) = box5125_2_gram8_run8 := by decide +kernel

private def box5125_2_gram8_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_2_gram8_run8.bind (run row5125Orientation.signs 4 0xa697517371323210))).map Grid.toRows)
private def box5125_2_gram8_run16 : Option (Grid 12) := box5125_2_gram8_run16Rows.map Grid.ofRows
private theorem box5125_2_gram8_run16_eq : (box5125_2_gram8_run8.bind (run row5125Orientation.signs 4 0xa697517371323210)) = box5125_2_gram8_run16 := by decide +kernel

private theorem box5125_2_gram8_run : box5125_2_gram0_right.bind (run row5125Orientation.signs 20 0xa6975173713232107621213032107132603232614031213032103261213032104371326121303210) = box5125_2_gram8_run16 :=
  run_from_eq row5125Orientation.signs 8 12 0xa6975173713232107621213032107132603232614031213032103261213032104371326121303210 box5125_2_gram8_run0_eq (run_from_eq row5125Orientation.signs 8 4 0xa69751737132321076212130321071326032326140312130 box5125_2_gram8_run8_eq (box5125_2_gram8_run16_eq))

private def box5125_2_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5125Orientation.signs box5125_2_gram8_run16 0 0 10 11 (95688525046292) false).map Grid.toRows)
private def box5125_2_gram8_left : Option (Grid 12) := box5125_2_gram8_leftRows.map Grid.ofRows
private theorem box5125_2_gram8_left_eq : splitChild? row5125Orientation.signs box5125_2_gram8_run16 0 0 10 11 (95688525046292) false = box5125_2_gram8_left := by decide +kernel

private def box5125_2_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5125Orientation.signs box5125_2_gram8_run16 0 0 10 11 (95688525046292) true).map Grid.toRows)
private def box5125_2_gram8_right : Option (Grid 12) := box5125_2_gram8_rightRows.map Grid.ofRows
private theorem box5125_2_gram8_right_eq : splitChild? row5125Orientation.signs box5125_2_gram8_run16 0 0 10 11 (95688525046292) true = box5125_2_gram8_right := by decide +kernel

private def box5125_2_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_2_gram8_left.bind (run row5125Orientation.signs 1 0xb7a5))).map Grid.toRows)
private def box5125_2_gram9_run0 : Option (Grid 12) := box5125_2_gram9_run0Rows.map Grid.ofRows
private theorem box5125_2_gram9_run0_eq : (box5125_2_gram8_left.bind (run row5125Orientation.signs 1 0xb7a5)) = box5125_2_gram9_run0 := by decide +kernel

private theorem box5125_2_gram9_run : box5125_2_gram8_left.bind (run row5125Orientation.signs 1 0xb7a5) = box5125_2_gram9_run0 :=
  box5125_2_gram9_run0_eq

private def box5125_2_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5125Orientation.signs box5125_2_gram9_run0 0 0 6 9 (-63039195157743) false).map Grid.toRows)
private def box5125_2_gram9_left : Option (Grid 12) := box5125_2_gram9_leftRows.map Grid.ofRows
private theorem box5125_2_gram9_left_eq : splitChild? row5125Orientation.signs box5125_2_gram9_run0 0 0 6 9 (-63039195157743) false = box5125_2_gram9_left := by decide +kernel

private def box5125_2_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5125Orientation.signs box5125_2_gram9_run0 0 0 6 9 (-63039195157743) true).map Grid.toRows)
private def box5125_2_gram9_right : Option (Grid 12) := box5125_2_gram9_rightRows.map Grid.ofRows
private theorem box5125_2_gram9_right_eq : splitChild? row5125Orientation.signs box5125_2_gram9_run0 0 0 6 9 (-63039195157743) true = box5125_2_gram9_right := by decide +kernel

private def box5125_2_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_2_gram9_left.bind (run row5125Orientation.signs 3 0x65a9a6b9a695))).map Grid.toRows)
private def box5125_2_gram10_run0 : Option (Grid 12) := box5125_2_gram10_run0Rows.map Grid.ofRows
private theorem box5125_2_gram10_run0_eq : (box5125_2_gram9_left.bind (run row5125Orientation.signs 3 0x65a9a6b9a695)) = box5125_2_gram10_run0 := by decide +kernel

private theorem box5125_2_gram10_run : box5125_2_gram9_left.bind (run row5125Orientation.signs 3 0x65a9a6b9a695) = box5125_2_gram10_run0 :=
  box5125_2_gram10_run0_eq

private def box5125_2_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5125Orientation.signs box5125_2_gram10_run0 0 0 10 11 (55721027485089) false).map Grid.toRows)
private def box5125_2_gram10_left : Option (Grid 12) := box5125_2_gram10_leftRows.map Grid.ofRows
private theorem box5125_2_gram10_left_eq : splitChild? row5125Orientation.signs box5125_2_gram10_run0 0 0 10 11 (55721027485089) false = box5125_2_gram10_left := by decide +kernel

private def box5125_2_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5125Orientation.signs box5125_2_gram10_run0 0 0 10 11 (55721027485089) true).map Grid.toRows)
private def box5125_2_gram10_right : Option (Grid 12) := box5125_2_gram10_rightRows.map Grid.ofRows
private theorem box5125_2_gram10_right_eq : splitChild? row5125Orientation.signs box5125_2_gram10_run0 0 0 10 11 (55721027485089) true = box5125_2_gram10_right := by decide +kernel

private def box5125_2_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_2_gram10_left.bind (run row5125Orientation.signs 8 0x109791b661b5b165b1945194917471646473b17374b964b965a9b48791a6b376a6b976b9b7a9b5a9))).map Grid.toRows)
private def box5125_2_gram11_run0 : Option (Grid 12) := box5125_2_gram11_run0Rows.map Grid.ofRows
private theorem box5125_2_gram11_run0_eq : (box5125_2_gram10_left.bind (run row5125Orientation.signs 8 0x109791b661b5b165b1945194917471646473b17374b964b965a9b48791a6b376a6b976b9b7a9b5a9)) = box5125_2_gram11_run0 := by decide +kernel

private def box5125_2_gram11_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_2_gram11_run0.bind (run row5125Orientation.signs 8 0x109791b661b5b165b1945194917471646473b17374b964b9))).map Grid.toRows)
private def box5125_2_gram11_run8 : Option (Grid 12) := box5125_2_gram11_run8Rows.map Grid.ofRows
private theorem box5125_2_gram11_run8_eq : (box5125_2_gram11_run0.bind (run row5125Orientation.signs 8 0x109791b661b5b165b1945194917471646473b17374b964b9)) = box5125_2_gram11_run8 := by decide +kernel

private def box5125_2_gram11_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_2_gram11_run8.bind (run row5125Orientation.signs 4 0x109791b661b5b165))).map Grid.toRows)
private def box5125_2_gram11_run16 : Option (Grid 12) := box5125_2_gram11_run16Rows.map Grid.ofRows
private theorem box5125_2_gram11_run16_eq : (box5125_2_gram11_run8.bind (run row5125Orientation.signs 4 0x109791b661b5b165)) = box5125_2_gram11_run16 := by decide +kernel

private theorem box5125_2_gram11_run : box5125_2_gram10_left.bind (run row5125Orientation.signs 20 0x109791b661b5b165b1945194917471646473b17374b964b965a9b48791a6b376a6b976b9b7a9b5a9) = box5125_2_gram11_run16 :=
  run_from_eq row5125Orientation.signs 8 12 0x109791b661b5b165b1945194917471646473b17374b964b965a9b48791a6b376a6b976b9b7a9b5a9 box5125_2_gram11_run0_eq (run_from_eq row5125Orientation.signs 8 4 0x109791b661b5b165b1945194917471646473b17374b964b9 box5125_2_gram11_run8_eq (box5125_2_gram11_run16_eq))

def box5125_2_gram11 : Tree 12 := .close 20 0x109791b661b5b165b1945194917471646473b17374b964b965a9b48791a6b376a6b976b9b7a9b5a9
private theorem box5125_2_gram11_checked : box5125_2_gram11.checkToFrom row5125Orientation.signs (fun _ => false) box5125_2_gram10_left = true :=
  Tree.checkToFrom_close_eq box5125_2_gram11_run (by decide +kernel)

private def box5125_2_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_2_gram10_right.bind (run row5125Orientation.signs 8 0xb15353b251b2b182b3528271b261b321213082b532b581b5b1949184b372b26181b5b1949184b16281b5b253b162b396b253b17293a7b396a396b173b25393b7b365b1949184b3969875816593b791a687b5a6b586b5b26585bab7a9b5a9b4a9))).map Grid.toRows)
private def box5125_2_gram12_run0 : Option (Grid 12) := box5125_2_gram12_run0Rows.map Grid.ofRows
private theorem box5125_2_gram12_run0_eq : (box5125_2_gram10_right.bind (run row5125Orientation.signs 8 0xb15353b251b2b182b3528271b261b321213082b532b581b5b1949184b372b26181b5b1949184b16281b5b253b162b396b253b17293a7b396a396b173b25393b7b365b1949184b3969875816593b791a687b5a6b586b5b26585bab7a9b5a9b4a9)) = box5125_2_gram12_run0 := by decide +kernel

private def box5125_2_gram12_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_2_gram12_run0.bind (run row5125Orientation.signs 8 0xb15353b251b2b182b3528271b261b321213082b532b581b5b1949184b372b26181b5b1949184b16281b5b253b162b396b253b17293a7b396a396b173b25393b7b365b1949184b3969875816593b791a6))).map Grid.toRows)
private def box5125_2_gram12_run8 : Option (Grid 12) := box5125_2_gram12_run8Rows.map Grid.ofRows
private theorem box5125_2_gram12_run8_eq : (box5125_2_gram12_run0.bind (run row5125Orientation.signs 8 0xb15353b251b2b182b3528271b261b321213082b532b581b5b1949184b372b26181b5b1949184b16281b5b253b162b396b253b17293a7b396a396b173b25393b7b365b1949184b3969875816593b791a6)) = box5125_2_gram12_run8 := by decide +kernel

private def box5125_2_gram12_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_2_gram12_run8.bind (run row5125Orientation.signs 8 0xb15353b251b2b182b3528271b261b321213082b532b581b5b1949184b372b26181b5b1949184b16281b5b253b162b396b253b17293a7b396a396b173b25393b7))).map Grid.toRows)
private def box5125_2_gram12_run16 : Option (Grid 12) := box5125_2_gram12_run16Rows.map Grid.ofRows
private theorem box5125_2_gram12_run16_eq : (box5125_2_gram12_run8.bind (run row5125Orientation.signs 8 0xb15353b251b2b182b3528271b261b321213082b532b581b5b1949184b372b26181b5b1949184b16281b5b253b162b396b253b17293a7b396a396b173b25393b7)) = box5125_2_gram12_run16 := by decide +kernel

private def box5125_2_gram12_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_2_gram12_run16.bind (run row5125Orientation.signs 8 0xb15353b251b2b182b3528271b261b321213082b532b581b5b1949184b372b26181b5b1949184b16281b5b253b162b396))).map Grid.toRows)
private def box5125_2_gram12_run24 : Option (Grid 12) := box5125_2_gram12_run24Rows.map Grid.ofRows
private theorem box5125_2_gram12_run24_eq : (box5125_2_gram12_run16.bind (run row5125Orientation.signs 8 0xb15353b251b2b182b3528271b261b321213082b532b581b5b1949184b372b26181b5b1949184b16281b5b253b162b396)) = box5125_2_gram12_run24 := by decide +kernel

private def box5125_2_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_2_gram12_run24.bind (run row5125Orientation.signs 8 0xb15353b251b2b182b3528271b261b321213082b532b581b5b1949184b372b261))).map Grid.toRows)
private def box5125_2_gram12_run32 : Option (Grid 12) := box5125_2_gram12_run32Rows.map Grid.ofRows
private theorem box5125_2_gram12_run32_eq : (box5125_2_gram12_run24.bind (run row5125Orientation.signs 8 0xb15353b251b2b182b3528271b261b321213082b532b581b5b1949184b372b261)) = box5125_2_gram12_run32 := by decide +kernel

private def box5125_2_gram12_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_2_gram12_run32.bind (run row5125Orientation.signs 8 0xb15353b251b2b182b3528271b261b321))).map Grid.toRows)
private def box5125_2_gram12_run40 : Option (Grid 12) := box5125_2_gram12_run40Rows.map Grid.ofRows
private theorem box5125_2_gram12_run40_eq : (box5125_2_gram12_run32.bind (run row5125Orientation.signs 8 0xb15353b251b2b182b3528271b261b321)) = box5125_2_gram12_run40 := by decide +kernel

private theorem box5125_2_gram12_run : box5125_2_gram10_right.bind (run row5125Orientation.signs 48 0xb15353b251b2b182b3528271b261b321213082b532b581b5b1949184b372b26181b5b1949184b16281b5b253b162b396b253b17293a7b396a396b173b25393b7b365b1949184b3969875816593b791a687b5a6b586b5b26585bab7a9b5a9b4a9) = box5125_2_gram12_run40 :=
  run_from_eq row5125Orientation.signs 8 40 0xb15353b251b2b182b3528271b261b321213082b532b581b5b1949184b372b26181b5b1949184b16281b5b253b162b396b253b17293a7b396a396b173b25393b7b365b1949184b3969875816593b791a687b5a6b586b5b26585bab7a9b5a9b4a9 box5125_2_gram12_run0_eq (run_from_eq row5125Orientation.signs 8 32 0xb15353b251b2b182b3528271b261b321213082b532b581b5b1949184b372b26181b5b1949184b16281b5b253b162b396b253b17293a7b396a396b173b25393b7b365b1949184b3969875816593b791a6 box5125_2_gram12_run8_eq (run_from_eq row5125Orientation.signs 8 24 0xb15353b251b2b182b3528271b261b321213082b532b581b5b1949184b372b26181b5b1949184b16281b5b253b162b396b253b17293a7b396a396b173b25393b7 box5125_2_gram12_run16_eq (run_from_eq row5125Orientation.signs 8 16 0xb15353b251b2b182b3528271b261b321213082b532b581b5b1949184b372b26181b5b1949184b16281b5b253b162b396 box5125_2_gram12_run24_eq (run_from_eq row5125Orientation.signs 8 8 0xb15353b251b2b182b3528271b261b321213082b532b581b5b1949184b372b261 box5125_2_gram12_run32_eq (box5125_2_gram12_run40_eq)))))

def box5125_2_gram12 : Tree 12 := .close 48 0xb15353b251b2b182b3528271b261b321213082b532b581b5b1949184b372b26181b5b1949184b16281b5b253b162b396b253b17293a7b396a396b173b25393b7b365b1949184b3969875816593b791a687b5a6b586b5b26585bab7a9b5a9b4a9
private theorem box5125_2_gram12_checked : box5125_2_gram12.checkToFrom row5125Orientation.signs (fun _ => false) box5125_2_gram10_right = true :=
  Tree.checkToFrom_close_eq box5125_2_gram12_run (by decide +kernel)

def box5125_2_gram10 : Tree 12 := .split 3 0x65a9a6b9a695 10 11 (55721027485089) box5125_2_gram11 box5125_2_gram12
private theorem box5125_2_gram10_checked : box5125_2_gram10.checkToFrom row5125Orientation.signs (fun _ => false) box5125_2_gram9_left = true :=
  Tree.checkToFrom_split_eq box5125_2_gram10_run box5125_2_gram10_left_eq box5125_2_gram10_right_eq box5125_2_gram11_checked box5125_2_gram12_checked

private def box5125_2_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_2_gram9_right.bind (run row5125Orientation.signs 6 0x91a6a196a6b9a697b3969163))).map Grid.toRows)
private def box5125_2_gram13_run0 : Option (Grid 12) := box5125_2_gram13_run0Rows.map Grid.ofRows
private theorem box5125_2_gram13_run0_eq : (box5125_2_gram9_right.bind (run row5125Orientation.signs 6 0x91a6a196a6b9a697b3969163)) = box5125_2_gram13_run0 := by decide +kernel

private theorem box5125_2_gram13_run : box5125_2_gram9_right.bind (run row5125Orientation.signs 6 0x91a6a196a6b9a697b3969163) = box5125_2_gram13_run0 :=
  box5125_2_gram13_run0_eq

private def box5125_2_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5125Orientation.signs box5125_2_gram13_run0 0 0 10 11 (55721027485089) false).map Grid.toRows)
private def box5125_2_gram13_left : Option (Grid 12) := box5125_2_gram13_leftRows.map Grid.ofRows
private theorem box5125_2_gram13_left_eq : splitChild? row5125Orientation.signs box5125_2_gram13_run0 0 0 10 11 (55721027485089) false = box5125_2_gram13_left := by decide +kernel

private def box5125_2_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5125Orientation.signs box5125_2_gram13_run0 0 0 10 11 (55721027485089) true).map Grid.toRows)
private def box5125_2_gram13_right : Option (Grid 12) := box5125_2_gram13_rightRows.map Grid.ofRows
private theorem box5125_2_gram13_right_eq : splitChild? row5125Orientation.signs box5125_2_gram13_run0 0 0 10 11 (55721027485089) true = box5125_2_gram13_right := by decide +kernel

private def box5125_2_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_2_gram13_left.bind (run row5125Orientation.signs 8 0xb184817242108174407174b993b7b48782b587bab7a9))).map Grid.toRows)
private def box5125_2_gram14_run0 : Option (Grid 12) := box5125_2_gram14_run0Rows.map Grid.ofRows
private theorem box5125_2_gram14_run0_eq : (box5125_2_gram13_left.bind (run row5125Orientation.signs 8 0xb184817242108174407174b993b7b48782b587bab7a9)) = box5125_2_gram14_run0 := by decide +kernel

private def box5125_2_gram14_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_2_gram14_run0.bind (run row5125Orientation.signs 3 0xb18481724210))).map Grid.toRows)
private def box5125_2_gram14_run8 : Option (Grid 12) := box5125_2_gram14_run8Rows.map Grid.ofRows
private theorem box5125_2_gram14_run8_eq : (box5125_2_gram14_run0.bind (run row5125Orientation.signs 3 0xb18481724210)) = box5125_2_gram14_run8 := by decide +kernel

private theorem box5125_2_gram14_run : box5125_2_gram13_left.bind (run row5125Orientation.signs 11 0xb184817242108174407174b993b7b48782b587bab7a9) = box5125_2_gram14_run8 :=
  run_from_eq row5125Orientation.signs 8 3 0xb184817242108174407174b993b7b48782b587bab7a9 box5125_2_gram14_run0_eq (box5125_2_gram14_run8_eq)

private def box5125_2_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5125Orientation.signs box5125_2_gram14_run8 0 0 6 9 (-39396362540815) false).map Grid.toRows)
private def box5125_2_gram14_left : Option (Grid 12) := box5125_2_gram14_leftRows.map Grid.ofRows
private theorem box5125_2_gram14_left_eq : splitChild? row5125Orientation.signs box5125_2_gram14_run8 0 0 6 9 (-39396362540815) false = box5125_2_gram14_left := by decide +kernel

private def box5125_2_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5125Orientation.signs box5125_2_gram14_run8 0 0 6 9 (-39396362540815) true).map Grid.toRows)
private def box5125_2_gram14_right : Option (Grid 12) := box5125_2_gram14_rightRows.map Grid.ofRows
private theorem box5125_2_gram14_right_eq : splitChild? row5125Orientation.signs box5125_2_gram14_run8 0 0 6 9 (-39396362540815) true = box5125_2_gram14_right := by decide +kernel

private def box5125_2_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_2_gram14_left.bind (run row5125Orientation.signs 8 0x91646452427065a991a67063a6b976b964b976a9a693))).map Grid.toRows)
private def box5125_2_gram15_run0 : Option (Grid 12) := box5125_2_gram15_run0Rows.map Grid.ofRows
private theorem box5125_2_gram15_run0_eq : (box5125_2_gram14_left.bind (run row5125Orientation.signs 8 0x91646452427065a991a67063a6b976b964b976a9a693)) = box5125_2_gram15_run0 := by decide +kernel

private def box5125_2_gram15_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_2_gram15_run0.bind (run row5125Orientation.signs 3 0x916464524270))).map Grid.toRows)
private def box5125_2_gram15_run8 : Option (Grid 12) := box5125_2_gram15_run8Rows.map Grid.ofRows
private theorem box5125_2_gram15_run8_eq : (box5125_2_gram15_run0.bind (run row5125Orientation.signs 3 0x916464524270)) = box5125_2_gram15_run8 := by decide +kernel

private theorem box5125_2_gram15_run : box5125_2_gram14_left.bind (run row5125Orientation.signs 11 0x91646452427065a991a67063a6b976b964b976a9a693) = box5125_2_gram15_run8 :=
  run_from_eq row5125Orientation.signs 8 3 0x91646452427065a991a67063a6b976b964b976a9a693 box5125_2_gram15_run0_eq (box5125_2_gram15_run8_eq)

def box5125_2_gram15 : Tree 12 := .close 11 0x91646452427065a991a67063a6b976b964b976a9a693
private theorem box5125_2_gram15_checked : box5125_2_gram15.checkToFrom row5125Orientation.signs (fun _ => false) box5125_2_gram14_left = true :=
  Tree.checkToFrom_close_eq box5125_2_gram15_run (by decide +kernel)

private def box5125_2_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_2_gram14_right.bind (run row5125Orientation.signs 8 0x321021ba32a7b2a6a396a196a295b194b172b2619261a6b9a697a29791a6b296b19691639261))).map Grid.toRows)
private def box5125_2_gram16_run0 : Option (Grid 12) := box5125_2_gram16_run0Rows.map Grid.ofRows
private theorem box5125_2_gram16_run0_eq : (box5125_2_gram14_right.bind (run row5125Orientation.signs 8 0x321021ba32a7b2a6a396a196a295b194b172b2619261a6b9a697a29791a6b296b19691639261)) = box5125_2_gram16_run0 := by decide +kernel

private def box5125_2_gram16_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_2_gram16_run0.bind (run row5125Orientation.signs 8 0x321021ba32a7b2a6a396a196a295b194b172b2619261))).map Grid.toRows)
private def box5125_2_gram16_run8 : Option (Grid 12) := box5125_2_gram16_run8Rows.map Grid.ofRows
private theorem box5125_2_gram16_run8_eq : (box5125_2_gram16_run0.bind (run row5125Orientation.signs 8 0x321021ba32a7b2a6a396a196a295b194b172b2619261)) = box5125_2_gram16_run8 := by decide +kernel

private def box5125_2_gram16_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_2_gram16_run8.bind (run row5125Orientation.signs 3 0x321021ba32a7))).map Grid.toRows)
private def box5125_2_gram16_run16 : Option (Grid 12) := box5125_2_gram16_run16Rows.map Grid.ofRows
private theorem box5125_2_gram16_run16_eq : (box5125_2_gram16_run8.bind (run row5125Orientation.signs 3 0x321021ba32a7)) = box5125_2_gram16_run16 := by decide +kernel

private theorem box5125_2_gram16_run : box5125_2_gram14_right.bind (run row5125Orientation.signs 19 0x321021ba32a7b2a6a396a196a295b194b172b2619261a6b9a697a29791a6b296b19691639261) = box5125_2_gram16_run16 :=
  run_from_eq row5125Orientation.signs 8 11 0x321021ba32a7b2a6a396a196a295b194b172b2619261a6b9a697a29791a6b296b19691639261 box5125_2_gram16_run0_eq (run_from_eq row5125Orientation.signs 8 3 0x321021ba32a7b2a6a396a196a295b194b172b2619261 box5125_2_gram16_run8_eq (box5125_2_gram16_run16_eq))

def box5125_2_gram16 : Tree 12 := .close 19 0x321021ba32a7b2a6a396a196a295b194b172b2619261a6b9a697a29791a6b296b19691639261
private theorem box5125_2_gram16_checked : box5125_2_gram16.checkToFrom row5125Orientation.signs (fun _ => false) box5125_2_gram14_right = true :=
  Tree.checkToFrom_close_eq box5125_2_gram16_run (by decide +kernel)

def box5125_2_gram14 : Tree 12 := .split 11 0xb184817242108174407174b993b7b48782b587bab7a9 6 9 (-39396362540815) box5125_2_gram15 box5125_2_gram16
private theorem box5125_2_gram14_checked : box5125_2_gram14.checkToFrom row5125Orientation.signs (fun _ => false) box5125_2_gram13_left = true :=
  Tree.checkToFrom_split_eq box5125_2_gram14_run box5125_2_gram14_left_eq box5125_2_gram14_right_eq box5125_2_gram15_checked box5125_2_gram16_checked

private def box5125_2_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_2_gram13_right.bind (run row5125Orientation.signs 8 0x51a751b671b5b1855162652151b051ba51b6a19681b5b075b194918450626521b470b176b07681b5987581655163b0637621652165a951a7b376b17687b5b194716386ba85baa6b976b9b7a9b5a9b4a9b1a9))).map Grid.toRows)
private def box5125_2_gram17_run0 : Option (Grid 12) := box5125_2_gram17_run0Rows.map Grid.ofRows
private theorem box5125_2_gram17_run0_eq : (box5125_2_gram13_right.bind (run row5125Orientation.signs 8 0x51a751b671b5b1855162652151b051ba51b6a19681b5b075b194918450626521b470b176b07681b5987581655163b0637621652165a951a7b376b17687b5b194716386ba85baa6b976b9b7a9b5a9b4a9b1a9)) = box5125_2_gram17_run0 := by decide +kernel

private def box5125_2_gram17_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_2_gram17_run0.bind (run row5125Orientation.signs 8 0x51a751b671b5b1855162652151b051ba51b6a19681b5b075b194918450626521b470b176b07681b5987581655163b0637621652165a951a7b376b17687b5b1947163))).map Grid.toRows)
private def box5125_2_gram17_run8 : Option (Grid 12) := box5125_2_gram17_run8Rows.map Grid.ofRows
private theorem box5125_2_gram17_run8_eq : (box5125_2_gram17_run0.bind (run row5125Orientation.signs 8 0x51a751b671b5b1855162652151b051ba51b6a19681b5b075b194918450626521b470b176b07681b5987581655163b0637621652165a951a7b376b17687b5b1947163)) = box5125_2_gram17_run8 := by decide +kernel

private def box5125_2_gram17_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_2_gram17_run8.bind (run row5125Orientation.signs 8 0x51a751b671b5b1855162652151b051ba51b6a19681b5b075b194918450626521b470b176b07681b5987581655163b0637621))).map Grid.toRows)
private def box5125_2_gram17_run16 : Option (Grid 12) := box5125_2_gram17_run16Rows.map Grid.ofRows
private theorem box5125_2_gram17_run16_eq : (box5125_2_gram17_run8.bind (run row5125Orientation.signs 8 0x51a751b671b5b1855162652151b051ba51b6a19681b5b075b194918450626521b470b176b07681b5987581655163b0637621)) = box5125_2_gram17_run16 := by decide +kernel

private def box5125_2_gram17_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_2_gram17_run16.bind (run row5125Orientation.signs 8 0x51a751b671b5b1855162652151b051ba51b6a19681b5b075b194918450626521b470))).map Grid.toRows)
private def box5125_2_gram17_run24 : Option (Grid 12) := box5125_2_gram17_run24Rows.map Grid.ofRows
private theorem box5125_2_gram17_run24_eq : (box5125_2_gram17_run16.bind (run row5125Orientation.signs 8 0x51a751b671b5b1855162652151b051ba51b6a19681b5b075b194918450626521b470)) = box5125_2_gram17_run24 := by decide +kernel

private def box5125_2_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_2_gram17_run24.bind (run row5125Orientation.signs 8 0x51a751b671b5b1855162652151b051ba51b6))).map Grid.toRows)
private def box5125_2_gram17_run32 : Option (Grid 12) := box5125_2_gram17_run32Rows.map Grid.ofRows
private theorem box5125_2_gram17_run32_eq : (box5125_2_gram17_run24.bind (run row5125Orientation.signs 8 0x51a751b671b5b1855162652151b051ba51b6)) = box5125_2_gram17_run32 := by decide +kernel

private def box5125_2_gram17_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_2_gram17_run32.bind (run row5125Orientation.signs 1 0x51a7))).map Grid.toRows)
private def box5125_2_gram17_run40 : Option (Grid 12) := box5125_2_gram17_run40Rows.map Grid.ofRows
private theorem box5125_2_gram17_run40_eq : (box5125_2_gram17_run32.bind (run row5125Orientation.signs 1 0x51a7)) = box5125_2_gram17_run40 := by decide +kernel

private theorem box5125_2_gram17_run : box5125_2_gram13_right.bind (run row5125Orientation.signs 41 0x51a751b671b5b1855162652151b051ba51b6a19681b5b075b194918450626521b470b176b07681b5987581655163b0637621652165a951a7b376b17687b5b194716386ba85baa6b976b9b7a9b5a9b4a9b1a9) = box5125_2_gram17_run40 :=
  run_from_eq row5125Orientation.signs 8 33 0x51a751b671b5b1855162652151b051ba51b6a19681b5b075b194918450626521b470b176b07681b5987581655163b0637621652165a951a7b376b17687b5b194716386ba85baa6b976b9b7a9b5a9b4a9b1a9 box5125_2_gram17_run0_eq (run_from_eq row5125Orientation.signs 8 25 0x51a751b671b5b1855162652151b051ba51b6a19681b5b075b194918450626521b470b176b07681b5987581655163b0637621652165a951a7b376b17687b5b1947163 box5125_2_gram17_run8_eq (run_from_eq row5125Orientation.signs 8 17 0x51a751b671b5b1855162652151b051ba51b6a19681b5b075b194918450626521b470b176b07681b5987581655163b0637621 box5125_2_gram17_run16_eq (run_from_eq row5125Orientation.signs 8 9 0x51a751b671b5b1855162652151b051ba51b6a19681b5b075b194918450626521b470 box5125_2_gram17_run24_eq (run_from_eq row5125Orientation.signs 8 1 0x51a751b671b5b1855162652151b051ba51b6 box5125_2_gram17_run32_eq (box5125_2_gram17_run40_eq)))))

def box5125_2_gram17 : Tree 12 := .close 41 0x51a751b671b5b1855162652151b051ba51b6a19681b5b075b194918450626521b470b176b07681b5987581655163b0637621652165a951a7b376b17687b5b194716386ba85baa6b976b9b7a9b5a9b4a9b1a9
private theorem box5125_2_gram17_checked : box5125_2_gram17.checkToFrom row5125Orientation.signs (fun _ => false) box5125_2_gram13_right = true :=
  Tree.checkToFrom_close_eq box5125_2_gram17_run (by decide +kernel)

def box5125_2_gram13 : Tree 12 := .split 6 0x91a6a196a6b9a697b3969163 10 11 (55721027485089) box5125_2_gram14 box5125_2_gram17
private theorem box5125_2_gram13_checked : box5125_2_gram13.checkToFrom row5125Orientation.signs (fun _ => false) box5125_2_gram9_right = true :=
  Tree.checkToFrom_split_eq box5125_2_gram13_run box5125_2_gram13_left_eq box5125_2_gram13_right_eq box5125_2_gram14_checked box5125_2_gram17_checked

def box5125_2_gram9 : Tree 12 := .split 1 0xb7a5 6 9 (-63039195157743) box5125_2_gram10 box5125_2_gram13
private theorem box5125_2_gram9_checked : box5125_2_gram9.checkToFrom row5125Orientation.signs (fun _ => false) box5125_2_gram8_left = true :=
  Tree.checkToFrom_split_eq box5125_2_gram9_run box5125_2_gram9_left_eq box5125_2_gram9_right_eq box5125_2_gram10_checked box5125_2_gram13_checked

private def box5125_2_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_2_gram8_right.bind (run row5125Orientation.signs 8 0x4031432140214270429574a954a9a4b854b7b7a9b4a9))).map Grid.toRows)
private def box5125_2_gram18_run0 : Option (Grid 12) := box5125_2_gram18_run0Rows.map Grid.ofRows
private theorem box5125_2_gram18_run0_eq : (box5125_2_gram8_right.bind (run row5125Orientation.signs 8 0x4031432140214270429574a954a9a4b854b7b7a9b4a9)) = box5125_2_gram18_run0 := by decide +kernel

private def box5125_2_gram18_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_2_gram18_run0.bind (run row5125Orientation.signs 3 0x403143214021))).map Grid.toRows)
private def box5125_2_gram18_run8 : Option (Grid 12) := box5125_2_gram18_run8Rows.map Grid.ofRows
private theorem box5125_2_gram18_run8_eq : (box5125_2_gram18_run0.bind (run row5125Orientation.signs 3 0x403143214021)) = box5125_2_gram18_run8 := by decide +kernel

private theorem box5125_2_gram18_run : box5125_2_gram8_right.bind (run row5125Orientation.signs 11 0x4031432140214270429574a954a9a4b854b7b7a9b4a9) = box5125_2_gram18_run8 :=
  run_from_eq row5125Orientation.signs 8 3 0x4031432140214270429574a954a9a4b854b7b7a9b4a9 box5125_2_gram18_run0_eq (box5125_2_gram18_run8_eq)

def box5125_2_gram18 : Tree 12 := .close 11 0x4031432140214270429574a954a9a4b854b7b7a9b4a9
private theorem box5125_2_gram18_checked : box5125_2_gram18.checkToFrom row5125Orientation.signs (fun _ => false) box5125_2_gram8_right = true :=
  Tree.checkToFrom_close_eq box5125_2_gram18_run (by decide +kernel)

def box5125_2_gram8 : Tree 12 := .split 20 0xa6975173713232107621213032107132603232614031213032103261213032104371326121303210 10 11 (95688525046292) box5125_2_gram9 box5125_2_gram18
private theorem box5125_2_gram8_checked : box5125_2_gram8.checkToFrom row5125Orientation.signs (fun _ => false) box5125_2_gram0_right = true :=
  Tree.checkToFrom_split_eq box5125_2_gram8_run box5125_2_gram8_left_eq box5125_2_gram8_right_eq box5125_2_gram9_checked box5125_2_gram18_checked

def box5125_2_gram0 : Tree 12 := .split 14 0x326121303210326121303210714332612130a1745163326121303210 6 9 (-110324860391599) box5125_2_gram1 box5125_2_gram8
private theorem box5125_2_gram0_checked : box5125_2_gram0.checkToFrom row5125Orientation.signs (fun _ => false) box5125_2_start = true :=
  Tree.checkToFrom_split_eq box5125_2_gram0_run box5125_2_gram0_left_eq box5125_2_gram0_right_eq box5125_2_gram1_checked box5125_2_gram8_checked

def box5125_2 : CoherenceTree 12 := .box box5125_2_gram0

theorem box5125_2_checked : box5125_2.withAngles row5125Pattern row5125Orientation.signs row5125Cuts
    (fun _ _ => false) (204526754952379, 204896190859312) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row5125Pattern) (s := row5125Orientation.signs) (cuts := row5125Cuts)
    (finish := (fun _ _ => false)) (b := (204526754952379, 204896190859312)) (t := box5125_2_gram0)
    box5125_2_start_eq box5125_2_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
