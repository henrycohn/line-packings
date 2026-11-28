module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part69.Row19567Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part69.Row19567Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 19567 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box19567_3_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row19567Pattern row19567Cuts (204896190859312, 205265626766245)))).map Grid.toRows)
private def box19567_3_start : Option (Grid 12) := box19567_3_startRows.map Grid.ofRows
private theorem box19567_3_start_eq : (some (angleStart row19567Pattern row19567Cuts (204896190859312, 205265626766245))) = box19567_3_start := by decide +kernel

private def box19567_3_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_3_start.bind (run row19567Orientation.signs 14 0x21303210a174215321303210215321303210215387b1635121303210))).map Grid.toRows)
private def box19567_3_gram0_run0 : Option (Grid 12) := box19567_3_gram0_run0Rows.map Grid.ofRows
private theorem box19567_3_gram0_run0_eq : (box19567_3_start.bind (run row19567Orientation.signs 14 0x21303210a174215321303210215321303210215387b1635121303210)) = box19567_3_gram0_run0 := by decide +kernel

private theorem box19567_3_gram0_run : box19567_3_start.bind (run row19567Orientation.signs 14 0x21303210a174215321303210215321303210215387b1635121303210) = box19567_3_gram0_run0 :=
  box19567_3_gram0_run0_eq

private def box19567_3_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_3_gram0_run0 0 0 3 9 (111046945961443) false).map Grid.toRows)
private def box19567_3_gram0_left : Option (Grid 12) := box19567_3_gram0_leftRows.map Grid.ofRows
private theorem box19567_3_gram0_left_eq : splitChild? row19567Orientation.signs box19567_3_gram0_run0 0 0 3 9 (111046945961443) false = box19567_3_gram0_left := by decide +kernel

private def box19567_3_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_3_gram0_run0 0 0 3 9 (111046945961443) true).map Grid.toRows)
private def box19567_3_gram0_right : Option (Grid 12) := box19567_3_gram0_rightRows.map Grid.ofRows
private theorem box19567_3_gram0_right_eq : splitChild? row19567Orientation.signs box19567_3_gram0_run0 0 0 3 9 (111046945961443) true = box19567_3_gram0_right := by decide +kernel

private def box19567_3_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_3_gram0_left.bind (run row19567Orientation.signs 5 0x6394a2949243432143a9))).map Grid.toRows)
private def box19567_3_gram1_run0 : Option (Grid 12) := box19567_3_gram1_run0Rows.map Grid.ofRows
private theorem box19567_3_gram1_run0_eq : (box19567_3_gram0_left.bind (run row19567Orientation.signs 5 0x6394a2949243432143a9)) = box19567_3_gram1_run0 := by decide +kernel

private theorem box19567_3_gram1_run : box19567_3_gram0_left.bind (run row19567Orientation.signs 5 0x6394a2949243432143a9) = box19567_3_gram1_run0 :=
  box19567_3_gram1_run0_eq

private def box19567_3_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_3_gram1_run0 0 0 3 4 (75932727917758) false).map Grid.toRows)
private def box19567_3_gram1_left : Option (Grid 12) := box19567_3_gram1_leftRows.map Grid.ofRows
private theorem box19567_3_gram1_left_eq : splitChild? row19567Orientation.signs box19567_3_gram1_run0 0 0 3 4 (75932727917758) false = box19567_3_gram1_left := by decide +kernel

private def box19567_3_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_3_gram1_run0 0 0 3 4 (75932727917758) true).map Grid.toRows)
private def box19567_3_gram1_right : Option (Grid 12) := box19567_3_gram1_rightRows.map Grid.ofRows
private theorem box19567_3_gram1_right_eq : splitChild? row19567Orientation.signs box19567_3_gram1_run0 0 0 3 4 (75932727917758) true = box19567_3_gram1_right := by decide +kernel

private def box19567_3_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_3_gram1_left.bind (run row19567Orientation.signs 7 0x5362321021535362639465323240))).map Grid.toRows)
private def box19567_3_gram2_run0 : Option (Grid 12) := box19567_3_gram2_run0Rows.map Grid.ofRows
private theorem box19567_3_gram2_run0_eq : (box19567_3_gram1_left.bind (run row19567Orientation.signs 7 0x5362321021535362639465323240)) = box19567_3_gram2_run0 := by decide +kernel

private theorem box19567_3_gram2_run : box19567_3_gram1_left.bind (run row19567Orientation.signs 7 0x5362321021535362639465323240) = box19567_3_gram2_run0 :=
  box19567_3_gram2_run0_eq

def box19567_3_gram2 : Tree 12 := .close 7 0x5362321021535362639465323240
private theorem box19567_3_gram2_checked : box19567_3_gram2.checkToFrom row19567Orientation.signs (fun _ => false) box19567_3_gram1_left = true :=
  Tree.checkToFrom_close_eq box19567_3_gram2_run (by decide +kernel)

private def box19567_3_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_3_gram1_right.bind (run row19567Orientation.signs 5 0x312032a9a296a3949243))).map Grid.toRows)
private def box19567_3_gram3_run0 : Option (Grid 12) := box19567_3_gram3_run0Rows.map Grid.ofRows
private theorem box19567_3_gram3_run0_eq : (box19567_3_gram1_right.bind (run row19567Orientation.signs 5 0x312032a9a296a3949243)) = box19567_3_gram3_run0 := by decide +kernel

private theorem box19567_3_gram3_run : box19567_3_gram1_right.bind (run row19567Orientation.signs 5 0x312032a9a296a3949243) = box19567_3_gram3_run0 :=
  box19567_3_gram3_run0_eq

def box19567_3_gram3 : Tree 12 := .close 5 0x312032a9a296a3949243
private theorem box19567_3_gram3_checked : box19567_3_gram3.checkToFrom row19567Orientation.signs (fun _ => false) box19567_3_gram1_right = true :=
  Tree.checkToFrom_close_eq box19567_3_gram3_run (by decide +kernel)

def box19567_3_gram1 : Tree 12 := .split 5 0x6394a2949243432143a9 3 4 (75932727917758) box19567_3_gram2 box19567_3_gram3
private theorem box19567_3_gram1_checked : box19567_3_gram1.checkToFrom row19567Orientation.signs (fun _ => false) box19567_3_gram0_left = true :=
  Tree.checkToFrom_split_eq box19567_3_gram1_run box19567_3_gram1_left_eq box19567_3_gram1_right_eq box19567_3_gram2_checked box19567_3_gram3_checked

private def box19567_3_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_3_gram0_right.bind (run row19567Orientation.signs 15 0x213032102153502121303210215321303210215321303210215321303210))).map Grid.toRows)
private def box19567_3_gram4_run0 : Option (Grid 12) := box19567_3_gram4_run0Rows.map Grid.ofRows
private theorem box19567_3_gram4_run0_eq : (box19567_3_gram0_right.bind (run row19567Orientation.signs 15 0x213032102153502121303210215321303210215321303210215321303210)) = box19567_3_gram4_run0 := by decide +kernel

private theorem box19567_3_gram4_run : box19567_3_gram0_right.bind (run row19567Orientation.signs 15 0x213032102153502121303210215321303210215321303210215321303210) = box19567_3_gram4_run0 :=
  box19567_3_gram4_run0_eq

private def box19567_3_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_3_gram4_run0 0 0 3 4 (113378073571005) false).map Grid.toRows)
private def box19567_3_gram4_left : Option (Grid 12) := box19567_3_gram4_leftRows.map Grid.ofRows
private theorem box19567_3_gram4_left_eq : splitChild? row19567Orientation.signs box19567_3_gram4_run0 0 0 3 4 (113378073571005) false = box19567_3_gram4_left := by decide +kernel

private def box19567_3_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_3_gram4_run0 0 0 3 4 (113378073571005) true).map Grid.toRows)
private def box19567_3_gram4_right : Option (Grid 12) := box19567_3_gram4_rightRows.map Grid.ofRows
private theorem box19567_3_gram4_right_eq : splitChild? row19567Orientation.signs box19567_3_gram4_run0 0 0 3 4 (113378073571005) true = box19567_3_gram4_right := by decide +kernel

private theorem box19567_3_gram5_run : box19567_3_gram4_left.bind (run row19567Orientation.signs 0 0x0) = box19567_3_gram4_left :=
  run_from_zero row19567Orientation.signs 0 box19567_3_gram4_left

private def box19567_3_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_3_gram4_left 0 0 3 9 (158156286363844) false).map Grid.toRows)
private def box19567_3_gram5_left : Option (Grid 12) := box19567_3_gram5_leftRows.map Grid.ofRows
private theorem box19567_3_gram5_left_eq : splitChild? row19567Orientation.signs box19567_3_gram4_left 0 0 3 9 (158156286363844) false = box19567_3_gram5_left := by decide +kernel

private def box19567_3_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_3_gram4_left 0 0 3 9 (158156286363844) true).map Grid.toRows)
private def box19567_3_gram5_right : Option (Grid 12) := box19567_3_gram5_rightRows.map Grid.ofRows
private theorem box19567_3_gram5_right_eq : splitChild? row19567Orientation.signs box19567_3_gram4_left 0 0 3 9 (158156286363844) true = box19567_3_gram5_right := by decide +kernel

private def box19567_3_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_3_gram5_left.bind (run row19567Orientation.signs 6 0xa06260516532639481939031))).map Grid.toRows)
private def box19567_3_gram6_run0 : Option (Grid 12) := box19567_3_gram6_run0Rows.map Grid.ofRows
private theorem box19567_3_gram6_run0_eq : (box19567_3_gram5_left.bind (run row19567Orientation.signs 6 0xa06260516532639481939031)) = box19567_3_gram6_run0 := by decide +kernel

private theorem box19567_3_gram6_run : box19567_3_gram5_left.bind (run row19567Orientation.signs 6 0xa06260516532639481939031) = box19567_3_gram6_run0 :=
  box19567_3_gram6_run0_eq

private def box19567_3_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_3_gram6_run0 0 0 3 4 (67434296973385) false).map Grid.toRows)
private def box19567_3_gram6_left : Option (Grid 12) := box19567_3_gram6_leftRows.map Grid.ofRows
private theorem box19567_3_gram6_left_eq : splitChild? row19567Orientation.signs box19567_3_gram6_run0 0 0 3 4 (67434296973385) false = box19567_3_gram6_left := by decide +kernel

private def box19567_3_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_3_gram6_run0 0 0 3 4 (67434296973385) true).map Grid.toRows)
private def box19567_3_gram6_right : Option (Grid 12) := box19567_3_gram6_rightRows.map Grid.ofRows
private theorem box19567_3_gram6_right_eq : splitChild? row19567Orientation.signs box19567_3_gram6_run0 0 0 3 4 (67434296973385) true = box19567_3_gram6_right := by decide +kernel

private def box19567_3_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_3_gram6_left.bind (run row19567Orientation.signs 21 0xa194917497a174a171a991a7a197976497837483876197a674a676a176a474a18694a194849391438143))).map Grid.toRows)
private def box19567_3_gram7_run0 : Option (Grid 12) := box19567_3_gram7_run0Rows.map Grid.ofRows
private theorem box19567_3_gram7_run0_eq : (box19567_3_gram6_left.bind (run row19567Orientation.signs 21 0xa194917497a174a171a991a7a197976497837483876197a674a676a176a474a18694a194849391438143)) = box19567_3_gram7_run0 := by decide +kernel

private theorem box19567_3_gram7_run : box19567_3_gram6_left.bind (run row19567Orientation.signs 21 0xa194917497a174a171a991a7a197976497837483876197a674a676a176a474a18694a194849391438143) = box19567_3_gram7_run0 :=
  box19567_3_gram7_run0_eq

def box19567_3_gram7 : Tree 12 := .close 21 0xa194917497a174a171a991a7a197976497837483876197a674a676a176a474a18694a194849391438143
private theorem box19567_3_gram7_checked : box19567_3_gram7.checkToFrom row19567Orientation.signs (fun _ => false) box19567_3_gram6_left = true :=
  Tree.checkToFrom_close_eq box19567_3_gram7_run (by decide +kernel)

private def box19567_3_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_3_gram6_right.bind (run row19567Orientation.signs 32 0xa873708187318143a8908490906260949062609490626052a342a04250212130a2966094725321539243906260523240a894a394a294a0948493924390434031))).map Grid.toRows)
private def box19567_3_gram8_run0 : Option (Grid 12) := box19567_3_gram8_run0Rows.map Grid.ofRows
private theorem box19567_3_gram8_run0_eq : (box19567_3_gram6_right.bind (run row19567Orientation.signs 32 0xa873708187318143a8908490906260949062609490626052a342a04250212130a2966094725321539243906260523240a894a394a294a0948493924390434031)) = box19567_3_gram8_run0 := by decide +kernel

private theorem box19567_3_gram8_run : box19567_3_gram6_right.bind (run row19567Orientation.signs 32 0xa873708187318143a8908490906260949062609490626052a342a04250212130a2966094725321539243906260523240a894a394a294a0948493924390434031) = box19567_3_gram8_run0 :=
  box19567_3_gram8_run0_eq

private def box19567_3_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_3_gram8_run0 0 0 3 9 (134601616162643) false).map Grid.toRows)
private def box19567_3_gram8_left : Option (Grid 12) := box19567_3_gram8_leftRows.map Grid.ofRows
private theorem box19567_3_gram8_left_eq : splitChild? row19567Orientation.signs box19567_3_gram8_run0 0 0 3 9 (134601616162643) false = box19567_3_gram8_left := by decide +kernel

private def box19567_3_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_3_gram8_run0 0 0 3 9 (134601616162643) true).map Grid.toRows)
private def box19567_3_gram8_right : Option (Grid 12) := box19567_3_gram8_rightRows.map Grid.ofRows
private theorem box19567_3_gram8_right_eq : splitChild? row19567Orientation.signs box19567_3_gram8_run0 0 0 3 9 (134601616162643) true = box19567_3_gram8_right := by decide +kernel

private def box19567_3_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_3_gram8_left.bind (run row19567Orientation.signs 11 0x327676a474a276307430723070a96394a09497839043))).map Grid.toRows)
private def box19567_3_gram9_run0 : Option (Grid 12) := box19567_3_gram9_run0Rows.map Grid.ofRows
private theorem box19567_3_gram9_run0_eq : (box19567_3_gram8_left.bind (run row19567Orientation.signs 11 0x327676a474a276307430723070a96394a09497839043)) = box19567_3_gram9_run0 := by decide +kernel

private theorem box19567_3_gram9_run : box19567_3_gram8_left.bind (run row19567Orientation.signs 11 0x327676a474a276307430723070a96394a09497839043) = box19567_3_gram9_run0 :=
  box19567_3_gram9_run0_eq

def box19567_3_gram9 : Tree 12 := .close 11 0x327676a474a276307430723070a96394a09497839043
private theorem box19567_3_gram9_checked : box19567_3_gram9.checkToFrom row19567Orientation.signs (fun _ => false) box19567_3_gram8_left = true :=
  Tree.checkToFrom_close_eq box19567_3_gram9_run (by decide +kernel)

private def box19567_3_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_3_gram8_right.bind (run row19567Orientation.signs 6 0x90a4a07370a9a398a3949783))).map Grid.toRows)
private def box19567_3_gram10_run0 : Option (Grid 12) := box19567_3_gram10_run0Rows.map Grid.ofRows
private theorem box19567_3_gram10_run0_eq : (box19567_3_gram8_right.bind (run row19567Orientation.signs 6 0x90a4a07370a9a398a3949783)) = box19567_3_gram10_run0 := by decide +kernel

private theorem box19567_3_gram10_run : box19567_3_gram8_right.bind (run row19567Orientation.signs 6 0x90a4a07370a9a398a3949783) = box19567_3_gram10_run0 :=
  box19567_3_gram10_run0_eq

def box19567_3_gram10 : Tree 12 := .close 6 0x90a4a07370a9a398a3949783
private theorem box19567_3_gram10_checked : box19567_3_gram10.checkToFrom row19567Orientation.signs (fun _ => false) box19567_3_gram8_right = true :=
  Tree.checkToFrom_close_eq box19567_3_gram10_run (by decide +kernel)

def box19567_3_gram8 : Tree 12 := .split 32 0xa873708187318143a8908490906260949062609490626052a342a04250212130a2966094725321539243906260523240a894a394a294a0948493924390434031 3 9 (134601616162643) box19567_3_gram9 box19567_3_gram10
private theorem box19567_3_gram8_checked : box19567_3_gram8.checkToFrom row19567Orientation.signs (fun _ => false) box19567_3_gram6_right = true :=
  Tree.checkToFrom_split_eq box19567_3_gram8_run box19567_3_gram8_left_eq box19567_3_gram8_right_eq box19567_3_gram9_checked box19567_3_gram10_checked

def box19567_3_gram6 : Tree 12 := .split 6 0xa06260516532639481939031 3 4 (67434296973385) box19567_3_gram7 box19567_3_gram8
private theorem box19567_3_gram6_checked : box19567_3_gram6.checkToFrom row19567Orientation.signs (fun _ => false) box19567_3_gram5_left = true :=
  Tree.checkToFrom_split_eq box19567_3_gram6_run box19567_3_gram6_left_eq box19567_3_gram6_right_eq box19567_3_gram7_checked box19567_3_gram8_checked

private def box19567_3_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_3_gram5_right.bind (run row19567Orientation.signs 2 0x81939143))).map Grid.toRows)
private def box19567_3_gram11_run0 : Option (Grid 12) := box19567_3_gram11_run0Rows.map Grid.ofRows
private theorem box19567_3_gram11_run0_eq : (box19567_3_gram5_right.bind (run row19567Orientation.signs 2 0x81939143)) = box19567_3_gram11_run0 := by decide +kernel

private theorem box19567_3_gram11_run : box19567_3_gram5_right.bind (run row19567Orientation.signs 2 0x81939143) = box19567_3_gram11_run0 :=
  box19567_3_gram11_run0_eq

private def box19567_3_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_3_gram11_run0 0 0 3 4 (67434296973385) false).map Grid.toRows)
private def box19567_3_gram11_left : Option (Grid 12) := box19567_3_gram11_leftRows.map Grid.ofRows
private theorem box19567_3_gram11_left_eq : splitChild? row19567Orientation.signs box19567_3_gram11_run0 0 0 3 4 (67434296973385) false = box19567_3_gram11_left := by decide +kernel

private def box19567_3_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_3_gram11_run0 0 0 3 4 (67434296973385) true).map Grid.toRows)
private def box19567_3_gram11_right : Option (Grid 12) := box19567_3_gram11_rightRows.map Grid.ofRows
private theorem box19567_3_gram11_right_eq : splitChild? row19567Orientation.signs box19567_3_gram11_run0 0 0 3 4 (67434296973385) true = box19567_3_gram11_right := by decide +kernel

private def box19567_3_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_3_gram11_left.bind (run row19567Orientation.signs 14 0xa197978397a187619764976376a174a186946394a194914363418431))).map Grid.toRows)
private def box19567_3_gram12_run0 : Option (Grid 12) := box19567_3_gram12_run0Rows.map Grid.ofRows
private theorem box19567_3_gram12_run0_eq : (box19567_3_gram11_left.bind (run row19567Orientation.signs 14 0xa197978397a187619764976376a174a186946394a194914363418431)) = box19567_3_gram12_run0 := by decide +kernel

private theorem box19567_3_gram12_run : box19567_3_gram11_left.bind (run row19567Orientation.signs 14 0xa197978397a187619764976376a174a186946394a194914363418431) = box19567_3_gram12_run0 :=
  box19567_3_gram12_run0_eq

def box19567_3_gram12 : Tree 12 := .close 14 0xa197978397a187619764976376a174a186946394a194914363418431
private theorem box19567_3_gram12_checked : box19567_3_gram12.checkToFrom row19567Orientation.signs (fun _ => false) box19567_3_gram11_left = true :=
  Tree.checkToFrom_close_eq box19567_3_gram12_run (by decide +kernel)

private def box19567_3_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_3_gram11_right.bind (run row19567Orientation.signs 5 0x63212130324063944031))).map Grid.toRows)
private def box19567_3_gram13_run0 : Option (Grid 12) := box19567_3_gram13_run0Rows.map Grid.ofRows
private theorem box19567_3_gram13_run0_eq : (box19567_3_gram11_right.bind (run row19567Orientation.signs 5 0x63212130324063944031)) = box19567_3_gram13_run0 := by decide +kernel

private theorem box19567_3_gram13_run : box19567_3_gram11_right.bind (run row19567Orientation.signs 5 0x63212130324063944031) = box19567_3_gram13_run0 :=
  box19567_3_gram13_run0_eq

private def box19567_3_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_3_gram13_run0 0 0 3 9 (181710956565044) false).map Grid.toRows)
private def box19567_3_gram13_left : Option (Grid 12) := box19567_3_gram13_leftRows.map Grid.ofRows
private theorem box19567_3_gram13_left_eq : splitChild? row19567Orientation.signs box19567_3_gram13_run0 0 0 3 9 (181710956565044) false = box19567_3_gram13_left := by decide +kernel

private def box19567_3_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_3_gram13_run0 0 0 3 9 (181710956565044) true).map Grid.toRows)
private def box19567_3_gram13_right : Option (Grid 12) := box19567_3_gram13_rightRows.map Grid.ofRows
private theorem box19567_3_gram13_right_eq : splitChild? row19567Orientation.signs box19567_3_gram13_run0 0 0 3 9 (181710956565044) true = box19567_3_gram13_right := by decide +kernel

private def box19567_3_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_3_gram13_left.bind (run row19567Orientation.signs 24 0x987397a1876171a991a7a197a194976491649783976376a174a1873191a6a16481436152653286946394a19484939143))).map Grid.toRows)
private def box19567_3_gram14_run0 : Option (Grid 12) := box19567_3_gram14_run0Rows.map Grid.ofRows
private theorem box19567_3_gram14_run0_eq : (box19567_3_gram13_left.bind (run row19567Orientation.signs 24 0x987397a1876171a991a7a197a194976491649783976376a174a1873191a6a16481436152653286946394a19484939143)) = box19567_3_gram14_run0 := by decide +kernel

private theorem box19567_3_gram14_run : box19567_3_gram13_left.bind (run row19567Orientation.signs 24 0x987397a1876171a991a7a197a194976491649783976376a174a1873191a6a16481436152653286946394a19484939143) = box19567_3_gram14_run0 :=
  box19567_3_gram14_run0_eq

def box19567_3_gram14 : Tree 12 := .close 24 0x987397a1876171a991a7a197a194976491649783976376a174a1873191a6a16481436152653286946394a19484939143
private theorem box19567_3_gram14_checked : box19567_3_gram14.checkToFrom row19567Orientation.signs (fun _ => false) box19567_3_gram13_left = true :=
  Tree.checkToFrom_close_eq box19567_3_gram14_run (by decide +kernel)

private def box19567_3_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_3_gram13_right.bind (run row19567Orientation.signs 24 0x41a991a7a19791769764978387a176a174a1a1949164a87361526532a8618731a8948694a3946394a194849381939143))).map Grid.toRows)
private def box19567_3_gram15_run0 : Option (Grid 12) := box19567_3_gram15_run0Rows.map Grid.ofRows
private theorem box19567_3_gram15_run0_eq : (box19567_3_gram13_right.bind (run row19567Orientation.signs 24 0x41a991a7a19791769764978387a176a174a1a1949164a87361526532a8618731a8948694a3946394a194849381939143)) = box19567_3_gram15_run0 := by decide +kernel

private theorem box19567_3_gram15_run : box19567_3_gram13_right.bind (run row19567Orientation.signs 24 0x41a991a7a19791769764978387a176a174a1a1949164a87361526532a8618731a8948694a3946394a194849381939143) = box19567_3_gram15_run0 :=
  box19567_3_gram15_run0_eq

def box19567_3_gram15 : Tree 12 := .close 24 0x41a991a7a19791769764978387a176a174a1a1949164a87361526532a8618731a8948694a3946394a194849381939143
private theorem box19567_3_gram15_checked : box19567_3_gram15.checkToFrom row19567Orientation.signs (fun _ => false) box19567_3_gram13_right = true :=
  Tree.checkToFrom_close_eq box19567_3_gram15_run (by decide +kernel)

def box19567_3_gram13 : Tree 12 := .split 5 0x63212130324063944031 3 9 (181710956565044) box19567_3_gram14 box19567_3_gram15
private theorem box19567_3_gram13_checked : box19567_3_gram13.checkToFrom row19567Orientation.signs (fun _ => false) box19567_3_gram11_right = true :=
  Tree.checkToFrom_split_eq box19567_3_gram13_run box19567_3_gram13_left_eq box19567_3_gram13_right_eq box19567_3_gram14_checked box19567_3_gram15_checked

def box19567_3_gram11 : Tree 12 := .split 2 0x81939143 3 4 (67434296973385) box19567_3_gram12 box19567_3_gram13
private theorem box19567_3_gram11_checked : box19567_3_gram11.checkToFrom row19567Orientation.signs (fun _ => false) box19567_3_gram5_right = true :=
  Tree.checkToFrom_split_eq box19567_3_gram11_run box19567_3_gram11_left_eq box19567_3_gram11_right_eq box19567_3_gram12_checked box19567_3_gram13_checked

def box19567_3_gram5 : Tree 12 := .split 0 0x0 3 9 (158156286363844) box19567_3_gram6 box19567_3_gram11
private theorem box19567_3_gram5_checked : box19567_3_gram5.checkToFrom row19567Orientation.signs (fun _ => false) box19567_3_gram4_left = true :=
  Tree.checkToFrom_split_eq box19567_3_gram5_run box19567_3_gram5_left_eq box19567_3_gram5_right_eq box19567_3_gram6_checked box19567_3_gram11_checked

private def box19567_3_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_3_gram4_right.bind (run row19567Orientation.signs 1 0x4231))).map Grid.toRows)
private def box19567_3_gram16_run0 : Option (Grid 12) := box19567_3_gram16_run0Rows.map Grid.ofRows
private theorem box19567_3_gram16_run0_eq : (box19567_3_gram4_right.bind (run row19567Orientation.signs 1 0x4231)) = box19567_3_gram16_run0 := by decide +kernel

private theorem box19567_3_gram16_run : box19567_3_gram4_right.bind (run row19567Orientation.signs 1 0x4231) = box19567_3_gram16_run0 :=
  box19567_3_gram16_run0_eq

private def box19567_3_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_3_gram16_run0 0 0 3 9 (158156286363844) false).map Grid.toRows)
private def box19567_3_gram16_left : Option (Grid 12) := box19567_3_gram16_leftRows.map Grid.ofRows
private theorem box19567_3_gram16_left_eq : splitChild? row19567Orientation.signs box19567_3_gram16_run0 0 0 3 9 (158156286363844) false = box19567_3_gram16_left := by decide +kernel

private def box19567_3_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_3_gram16_run0 0 0 3 9 (158156286363844) true).map Grid.toRows)
private def box19567_3_gram16_right : Option (Grid 12) := box19567_3_gram16_rightRows.map Grid.ofRows
private theorem box19567_3_gram16_right_eq : splitChild? row19567Orientation.signs box19567_3_gram16_run0 0 0 3 9 (158156286363844) true = box19567_3_gram16_right := by decide +kernel

private def box19567_3_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_3_gram16_left.bind (run row19567Orientation.signs 20 0x81a991a891a4a894a19484938193a873914393a2a342a14232414231432143a9a296a29492649243))).map Grid.toRows)
private def box19567_3_gram17_run0 : Option (Grid 12) := box19567_3_gram17_run0Rows.map Grid.ofRows
private theorem box19567_3_gram17_run0_eq : (box19567_3_gram16_left.bind (run row19567Orientation.signs 20 0x81a991a891a4a894a19484938193a873914393a2a342a14232414231432143a9a296a29492649243)) = box19567_3_gram17_run0 := by decide +kernel

private theorem box19567_3_gram17_run : box19567_3_gram16_left.bind (run row19567Orientation.signs 20 0x81a991a891a4a894a19484938193a873914393a2a342a14232414231432143a9a296a29492649243) = box19567_3_gram17_run0 :=
  box19567_3_gram17_run0_eq

def box19567_3_gram17 : Tree 12 := .close 20 0x81a991a891a4a894a19484938193a873914393a2a342a14232414231432143a9a296a29492649243
private theorem box19567_3_gram17_checked : box19567_3_gram17.checkToFrom row19567Orientation.signs (fun _ => false) box19567_3_gram16_left = true :=
  Tree.checkToFrom_close_eq box19567_3_gram17_run (by decide +kernel)

private def box19567_3_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_3_gram16_right.bind (run row19567Orientation.signs 1 0x43a9))).map Grid.toRows)
private def box19567_3_gram18_run0 : Option (Grid 12) := box19567_3_gram18_run0Rows.map Grid.ofRows
private theorem box19567_3_gram18_run0_eq : (box19567_3_gram16_right.bind (run row19567Orientation.signs 1 0x43a9)) = box19567_3_gram18_run0 := by decide +kernel

private theorem box19567_3_gram18_run : box19567_3_gram16_right.bind (run row19567Orientation.signs 1 0x43a9) = box19567_3_gram18_run0 :=
  box19567_3_gram18_run0_eq

private def box19567_3_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_3_gram18_run0 0 0 3 4 (158306808124095) false).map Grid.toRows)
private def box19567_3_gram18_left : Option (Grid 12) := box19567_3_gram18_leftRows.map Grid.ofRows
private theorem box19567_3_gram18_left_eq : splitChild? row19567Orientation.signs box19567_3_gram18_run0 0 0 3 4 (158306808124095) false = box19567_3_gram18_left := by decide +kernel

private def box19567_3_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_3_gram18_run0 0 0 3 4 (158306808124095) true).map Grid.toRows)
private def box19567_3_gram18_right : Option (Grid 12) := box19567_3_gram18_rightRows.map Grid.ofRows
private theorem box19567_3_gram18_right_eq : splitChild? row19567Orientation.signs box19567_3_gram18_run0 0 0 3 4 (158306808124095) true = box19567_3_gram18_right := by decide +kernel

private def box19567_3_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_3_gram18_left.bind (run row19567Orientation.signs 3 0x432121303241))).map Grid.toRows)
private def box19567_3_gram19_run0 : Option (Grid 12) := box19567_3_gram19_run0Rows.map Grid.ofRows
private theorem box19567_3_gram19_run0_eq : (box19567_3_gram18_left.bind (run row19567Orientation.signs 3 0x432121303241)) = box19567_3_gram19_run0 := by decide +kernel

private theorem box19567_3_gram19_run : box19567_3_gram18_left.bind (run row19567Orientation.signs 3 0x432121303241) = box19567_3_gram19_run0 :=
  box19567_3_gram19_run0_eq

def box19567_3_gram19 : Tree 12 := .close 3 0x432121303241
private theorem box19567_3_gram19_checked : box19567_3_gram19.checkToFrom row19567Orientation.signs (fun _ => false) box19567_3_gram18_left = true :=
  Tree.checkToFrom_close_eq box19567_3_gram19_run (by decide +kernel)

private def box19567_3_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_3_gram18_right.bind (run row19567Orientation.signs 5 0x40323241423140314321))).map Grid.toRows)
private def box19567_3_gram20_run0 : Option (Grid 12) := box19567_3_gram20_run0Rows.map Grid.ofRows
private theorem box19567_3_gram20_run0_eq : (box19567_3_gram18_right.bind (run row19567Orientation.signs 5 0x40323241423140314321)) = box19567_3_gram20_run0 := by decide +kernel

private theorem box19567_3_gram20_run : box19567_3_gram18_right.bind (run row19567Orientation.signs 5 0x40323241423140314321) = box19567_3_gram20_run0 :=
  box19567_3_gram20_run0_eq

def box19567_3_gram20 : Tree 12 := .close 5 0x40323241423140314321
private theorem box19567_3_gram20_checked : box19567_3_gram20.checkToFrom row19567Orientation.signs (fun _ => false) box19567_3_gram18_right = true :=
  Tree.checkToFrom_close_eq box19567_3_gram20_run (by decide +kernel)

def box19567_3_gram18 : Tree 12 := .split 1 0x43a9 3 4 (158306808124095) box19567_3_gram19 box19567_3_gram20
private theorem box19567_3_gram18_checked : box19567_3_gram18.checkToFrom row19567Orientation.signs (fun _ => false) box19567_3_gram16_right = true :=
  Tree.checkToFrom_split_eq box19567_3_gram18_run box19567_3_gram18_left_eq box19567_3_gram18_right_eq box19567_3_gram19_checked box19567_3_gram20_checked

def box19567_3_gram16 : Tree 12 := .split 1 0x4231 3 9 (158156286363844) box19567_3_gram17 box19567_3_gram18
private theorem box19567_3_gram16_checked : box19567_3_gram16.checkToFrom row19567Orientation.signs (fun _ => false) box19567_3_gram4_right = true :=
  Tree.checkToFrom_split_eq box19567_3_gram16_run box19567_3_gram16_left_eq box19567_3_gram16_right_eq box19567_3_gram17_checked box19567_3_gram18_checked

def box19567_3_gram4 : Tree 12 := .split 15 0x213032102153502121303210215321303210215321303210215321303210 3 4 (113378073571005) box19567_3_gram5 box19567_3_gram16
private theorem box19567_3_gram4_checked : box19567_3_gram4.checkToFrom row19567Orientation.signs (fun _ => false) box19567_3_gram0_right = true :=
  Tree.checkToFrom_split_eq box19567_3_gram4_run box19567_3_gram4_left_eq box19567_3_gram4_right_eq box19567_3_gram5_checked box19567_3_gram16_checked

def box19567_3_gram0 : Tree 12 := .split 14 0x21303210a174215321303210215321303210215387b1635121303210 3 9 (111046945961443) box19567_3_gram1 box19567_3_gram4
private theorem box19567_3_gram0_checked : box19567_3_gram0.checkToFrom row19567Orientation.signs (fun _ => false) box19567_3_start = true :=
  Tree.checkToFrom_split_eq box19567_3_gram0_run box19567_3_gram0_left_eq box19567_3_gram0_right_eq box19567_3_gram1_checked box19567_3_gram4_checked

def box19567_3 : CoherenceTree 12 := .box box19567_3_gram0

theorem box19567_3_checked : box19567_3.withAngles row19567Pattern row19567Orientation.signs row19567Cuts
    (fun _ _ => false) (204896190859312, 205265626766245) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row19567Pattern) (s := row19567Orientation.signs) (cuts := row19567Cuts)
    (finish := (fun _ _ => false)) (b := (204896190859312, 205265626766245)) (t := box19567_3_gram0)
    box19567_3_start_eq box19567_3_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
