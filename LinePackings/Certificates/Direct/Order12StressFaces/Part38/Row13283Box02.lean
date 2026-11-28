module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part38.Row13283Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part38.Row13283Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 13283 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box13283_2_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row13283Pattern row13283Cuts (204526754952379, 204896190859312)))).map Grid.toRows)
private def box13283_2_start : Option (Grid 12) := box13283_2_startRows.map Grid.ofRows
private theorem box13283_2_start_eq : (some (angleStart row13283Pattern row13283Cuts (204526754952379, 204896190859312))) = box13283_2_start := by decide +kernel

private def box13283_2_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_2_start.bind (run row13283Orientation.signs 12 0x213032105062605221303210506260524031213032109582))).map Grid.toRows)
private def box13283_2_gram0_run0 : Option (Grid 12) := box13283_2_gram0_run0Rows.map Grid.ofRows
private theorem box13283_2_gram0_run0_eq : (box13283_2_start.bind (run row13283Orientation.signs 12 0x213032105062605221303210506260524031213032109582)) = box13283_2_gram0_run0 := by decide +kernel

private theorem box13283_2_gram0_run : box13283_2_start.bind (run row13283Orientation.signs 12 0x213032105062605221303210506260524031213032109582) = box13283_2_gram0_run0 :=
  box13283_2_gram0_run0_eq

private def box13283_2_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_2_gram0_run0 0 0 4 5 (110324860391599) false).map Grid.toRows)
private def box13283_2_gram0_left : Option (Grid 12) := box13283_2_gram0_leftRows.map Grid.ofRows
private theorem box13283_2_gram0_left_eq : splitChild? row13283Orientation.signs box13283_2_gram0_run0 0 0 4 5 (110324860391599) false = box13283_2_gram0_left := by decide +kernel

private def box13283_2_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_2_gram0_run0 0 0 4 5 (110324860391599) true).map Grid.toRows)
private def box13283_2_gram0_right : Option (Grid 12) := box13283_2_gram0_rightRows.map Grid.ofRows
private theorem box13283_2_gram0_right_eq : splitChild? row13283Orientation.signs box13283_2_gram0_run0 0 0 4 5 (110324860391599) true = box13283_2_gram0_right := by decide +kernel

private theorem box13283_2_gram1_run : box13283_2_gram0_left.bind (run row13283Orientation.signs 0 0x0) = box13283_2_gram0_left :=
  run_from_zero row13283Orientation.signs 0 box13283_2_gram0_left

private def box13283_2_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_2_gram0_left 0 0 4 6 (-110324860391599) false).map Grid.toRows)
private def box13283_2_gram1_left : Option (Grid 12) := box13283_2_gram1_leftRows.map Grid.ofRows
private theorem box13283_2_gram1_left_eq : splitChild? row13283Orientation.signs box13283_2_gram0_left 0 0 4 6 (-110324860391599) false = box13283_2_gram1_left := by decide +kernel

private def box13283_2_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_2_gram0_left 0 0 4 6 (-110324860391599) true).map Grid.toRows)
private def box13283_2_gram1_right : Option (Grid 12) := box13283_2_gram1_rightRows.map Grid.ofRows
private theorem box13283_2_gram1_right_eq : splitChild? row13283Orientation.signs box13283_2_gram0_left 0 0 4 6 (-110324860391599) true = box13283_2_gram1_right := by decide +kernel

private def box13283_2_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_2_gram1_left.bind (run row13283Orientation.signs 4 0x4031437174b68654))).map Grid.toRows)
private def box13283_2_gram2_run0 : Option (Grid 12) := box13283_2_gram2_run0Rows.map Grid.ofRows
private theorem box13283_2_gram2_run0_eq : (box13283_2_gram1_left.bind (run row13283Orientation.signs 4 0x4031437174b68654)) = box13283_2_gram2_run0 := by decide +kernel

private theorem box13283_2_gram2_run : box13283_2_gram1_left.bind (run row13283Orientation.signs 4 0x4031437174b68654) = box13283_2_gram2_run0 :=
  box13283_2_gram2_run0_eq

private def box13283_2_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_2_gram2_run0 0 0 4 5 (63039195157742) false).map Grid.toRows)
private def box13283_2_gram2_left : Option (Grid 12) := box13283_2_gram2_leftRows.map Grid.ofRows
private theorem box13283_2_gram2_left_eq : splitChild? row13283Orientation.signs box13283_2_gram2_run0 0 0 4 5 (63039195157742) false = box13283_2_gram2_left := by decide +kernel

private def box13283_2_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_2_gram2_run0 0 0 4 5 (63039195157742) true).map Grid.toRows)
private def box13283_2_gram2_right : Option (Grid 12) := box13283_2_gram2_rightRows.map Grid.ofRows
private theorem box13283_2_gram2_right_eq : splitChild? row13283Orientation.signs box13283_2_gram2_run0 0 0 4 5 (63039195157742) true = box13283_2_gram2_right := by decide +kernel

private theorem box13283_2_gram3_run : box13283_2_gram2_left.bind (run row13283Orientation.signs 0 0x0) = box13283_2_gram2_left :=
  run_from_zero row13283Orientation.signs 0 box13283_2_gram2_left

private def box13283_2_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_2_gram2_left 0 0 4 6 (-157610525625456) false).map Grid.toRows)
private def box13283_2_gram3_left : Option (Grid 12) := box13283_2_gram3_leftRows.map Grid.ofRows
private theorem box13283_2_gram3_left_eq : splitChild? row13283Orientation.signs box13283_2_gram2_left 0 0 4 6 (-157610525625456) false = box13283_2_gram3_left := by decide +kernel

private def box13283_2_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_2_gram2_left 0 0 4 6 (-157610525625456) true).map Grid.toRows)
private def box13283_2_gram3_right : Option (Grid 12) := box13283_2_gram3_rightRows.map Grid.ofRows
private theorem box13283_2_gram3_right_eq : splitChild? row13283Orientation.signs box13283_2_gram2_left 0 0 4 6 (-157610525625456) true = box13283_2_gram3_right := by decide +kernel

private def box13283_2_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_2_gram3_left.bind (run row13283Orientation.signs 21 0x8065809290829062506260529041402142808265869450848492408242a68496a296426591a4a9648654))).map Grid.toRows)
private def box13283_2_gram4_run0 : Option (Grid 12) := box13283_2_gram4_run0Rows.map Grid.ofRows
private theorem box13283_2_gram4_run0_eq : (box13283_2_gram3_left.bind (run row13283Orientation.signs 21 0x8065809290829062506260529041402142808265869450848492408242a68496a296426591a4a9648654)) = box13283_2_gram4_run0 := by decide +kernel

private theorem box13283_2_gram4_run : box13283_2_gram3_left.bind (run row13283Orientation.signs 21 0x8065809290829062506260529041402142808265869450848492408242a68496a296426591a4a9648654) = box13283_2_gram4_run0 :=
  box13283_2_gram4_run0_eq

def box13283_2_gram4 : Tree 12 := .close 21 0x8065809290829062506260529041402142808265869450848492408242a68496a296426591a4a9648654
private theorem box13283_2_gram4_checked : box13283_2_gram4.checkToFrom row13283Orientation.signs (fun _ => false) box13283_2_gram3_left = true :=
  Tree.checkToFrom_close_eq box13283_2_gram4_run (by decide +kernel)

private theorem box13283_2_gram5_run : box13283_2_gram3_right.bind (run row13283Orientation.signs 0 0x0) = box13283_2_gram3_right :=
  run_from_zero row13283Orientation.signs 0 box13283_2_gram3_right

private def box13283_2_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_2_gram3_right 0 0 4 6 (-133967693008528) false).map Grid.toRows)
private def box13283_2_gram5_left : Option (Grid 12) := box13283_2_gram5_leftRows.map Grid.ofRows
private theorem box13283_2_gram5_left_eq : splitChild? row13283Orientation.signs box13283_2_gram3_right 0 0 4 6 (-133967693008528) false = box13283_2_gram5_left := by decide +kernel

private def box13283_2_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_2_gram3_right 0 0 4 6 (-133967693008528) true).map Grid.toRows)
private def box13283_2_gram5_right : Option (Grid 12) := box13283_2_gram5_rightRows.map Grid.ofRows
private theorem box13283_2_gram5_right_eq : splitChild? row13283Orientation.signs box13283_2_gram3_right 0 0 4 6 (-133967693008528) true = box13283_2_gram5_right := by decide +kernel

private def box13283_2_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_2_gram5_left.bind (run row13283Orientation.signs 24 0x60949084805484929082408250626052904140314280431050844082506260525084849242a68496a296426591a4a964))).map Grid.toRows)
private def box13283_2_gram6_run0 : Option (Grid 12) := box13283_2_gram6_run0Rows.map Grid.ofRows
private theorem box13283_2_gram6_run0_eq : (box13283_2_gram5_left.bind (run row13283Orientation.signs 24 0x60949084805484929082408250626052904140314280431050844082506260525084849242a68496a296426591a4a964)) = box13283_2_gram6_run0 := by decide +kernel

private theorem box13283_2_gram6_run : box13283_2_gram5_left.bind (run row13283Orientation.signs 24 0x60949084805484929082408250626052904140314280431050844082506260525084849242a68496a296426591a4a964) = box13283_2_gram6_run0 :=
  box13283_2_gram6_run0_eq

def box13283_2_gram6 : Tree 12 := .close 24 0x60949084805484929082408250626052904140314280431050844082506260525084849242a68496a296426591a4a964
private theorem box13283_2_gram6_checked : box13283_2_gram6.checkToFrom row13283Orientation.signs (fun _ => false) box13283_2_gram5_left = true :=
  Tree.checkToFrom_close_eq box13283_2_gram6_run (by decide +kernel)

private def box13283_2_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_2_gram5_right.bind (run row13283Orientation.signs 6 0x42a68496a29691a46194a964))).map Grid.toRows)
private def box13283_2_gram7_run0 : Option (Grid 12) := box13283_2_gram7_run0Rows.map Grid.ofRows
private theorem box13283_2_gram7_run0_eq : (box13283_2_gram5_right.bind (run row13283Orientation.signs 6 0x42a68496a29691a46194a964)) = box13283_2_gram7_run0 := by decide +kernel

private theorem box13283_2_gram7_run : box13283_2_gram5_right.bind (run row13283Orientation.signs 6 0x42a68496a29691a46194a964) = box13283_2_gram7_run0 :=
  box13283_2_gram7_run0_eq

private def box13283_2_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_2_gram7_run0 0 0 4 5 (39396362540814) false).map Grid.toRows)
private def box13283_2_gram7_left : Option (Grid 12) := box13283_2_gram7_leftRows.map Grid.ofRows
private theorem box13283_2_gram7_left_eq : splitChild? row13283Orientation.signs box13283_2_gram7_run0 0 0 4 5 (39396362540814) false = box13283_2_gram7_left := by decide +kernel

private def box13283_2_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_2_gram7_run0 0 0 4 5 (39396362540814) true).map Grid.toRows)
private def box13283_2_gram7_right : Option (Grid 12) := box13283_2_gram7_rightRows.map Grid.ofRows
private theorem box13283_2_gram7_right_eq : splitChild? row13283Orientation.signs box13283_2_gram7_run0 0 0 4 5 (39396362540814) true = box13283_2_gram7_right := by decide +kernel

private def box13283_2_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_2_gram7_left.bind (run row13283Orientation.signs 20 0x5420421021a9408691a56085869450848654a254849260525142504242808420a596426595a45164))).map Grid.toRows)
private def box13283_2_gram8_run0 : Option (Grid 12) := box13283_2_gram8_run0Rows.map Grid.ofRows
private theorem box13283_2_gram8_run0_eq : (box13283_2_gram7_left.bind (run row13283Orientation.signs 20 0x5420421021a9408691a56085869450848654a254849260525142504242808420a596426595a45164)) = box13283_2_gram8_run0 := by decide +kernel

private theorem box13283_2_gram8_run : box13283_2_gram7_left.bind (run row13283Orientation.signs 20 0x5420421021a9408691a56085869450848654a254849260525142504242808420a596426595a45164) = box13283_2_gram8_run0 :=
  box13283_2_gram8_run0_eq

def box13283_2_gram8 : Tree 12 := .close 20 0x5420421021a9408691a56085869450848654a254849260525142504242808420a596426595a45164
private theorem box13283_2_gram8_checked : box13283_2_gram8.checkToFrom row13283Orientation.signs (fun _ => false) box13283_2_gram7_left = true :=
  Tree.checkToFrom_close_eq box13283_2_gram8_run (by decide +kernel)

private def box13283_2_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_2_gram7_right.bind (run row13283Orientation.signs 2 0x84924265))).map Grid.toRows)
private def box13283_2_gram9_run0 : Option (Grid 12) := box13283_2_gram9_run0Rows.map Grid.ofRows
private theorem box13283_2_gram9_run0_eq : (box13283_2_gram7_right.bind (run row13283Orientation.signs 2 0x84924265)) = box13283_2_gram9_run0 := by decide +kernel

private theorem box13283_2_gram9_run : box13283_2_gram7_right.bind (run row13283Orientation.signs 2 0x84924265) = box13283_2_gram9_run0 :=
  box13283_2_gram9_run0_eq

private def box13283_2_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_2_gram9_run0 0 0 4 6 (-122146276700064) false).map Grid.toRows)
private def box13283_2_gram9_left : Option (Grid 12) := box13283_2_gram9_leftRows.map Grid.ofRows
private theorem box13283_2_gram9_left_eq : splitChild? row13283Orientation.signs box13283_2_gram9_run0 0 0 4 6 (-122146276700064) false = box13283_2_gram9_left := by decide +kernel

private def box13283_2_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_2_gram9_run0 0 0 4 6 (-122146276700064) true).map Grid.toRows)
private def box13283_2_gram9_right : Option (Grid 12) := box13283_2_gram9_rightRows.map Grid.ofRows
private theorem box13283_2_gram9_right_eq : splitChild? row13283Orientation.signs box13283_2_gram9_run0 0 0 4 6 (-122146276700064) true = box13283_2_gram9_right := by decide +kernel

private def box13283_2_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_2_gram9_left.bind (run row13283Orientation.signs 11 0x842042658492408242a68496a295426595a4a9648654))).map Grid.toRows)
private def box13283_2_gram10_run0 : Option (Grid 12) := box13283_2_gram10_run0Rows.map Grid.ofRows
private theorem box13283_2_gram10_run0_eq : (box13283_2_gram9_left.bind (run row13283Orientation.signs 11 0x842042658492408242a68496a295426595a4a9648654)) = box13283_2_gram10_run0 := by decide +kernel

private theorem box13283_2_gram10_run : box13283_2_gram9_left.bind (run row13283Orientation.signs 11 0x842042658492408242a68496a295426595a4a9648654) = box13283_2_gram10_run0 :=
  box13283_2_gram10_run0_eq

def box13283_2_gram10 : Tree 12 := .close 11 0x842042658492408242a68496a295426595a4a9648654
private theorem box13283_2_gram10_checked : box13283_2_gram10.checkToFrom row13283Orientation.signs (fun _ => false) box13283_2_gram9_left = true :=
  Tree.checkToFrom_close_eq box13283_2_gram10_run (by decide +kernel)

private def box13283_2_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_2_gram9_right.bind (run row13283Orientation.signs 5 0x40824052428084204265))).map Grid.toRows)
private def box13283_2_gram11_run0 : Option (Grid 12) := box13283_2_gram11_run0Rows.map Grid.ofRows
private theorem box13283_2_gram11_run0_eq : (box13283_2_gram9_right.bind (run row13283Orientation.signs 5 0x40824052428084204265)) = box13283_2_gram11_run0 := by decide +kernel

private theorem box13283_2_gram11_run : box13283_2_gram9_right.bind (run row13283Orientation.signs 5 0x40824052428084204265) = box13283_2_gram11_run0 :=
  box13283_2_gram11_run0_eq

def box13283_2_gram11 : Tree 12 := .close 5 0x40824052428084204265
private theorem box13283_2_gram11_checked : box13283_2_gram11.checkToFrom row13283Orientation.signs (fun _ => false) box13283_2_gram9_right = true :=
  Tree.checkToFrom_close_eq box13283_2_gram11_run (by decide +kernel)

def box13283_2_gram9 : Tree 12 := .split 2 0x84924265 4 6 (-122146276700064) box13283_2_gram10 box13283_2_gram11
private theorem box13283_2_gram9_checked : box13283_2_gram9.checkToFrom row13283Orientation.signs (fun _ => false) box13283_2_gram7_right = true :=
  Tree.checkToFrom_split_eq box13283_2_gram9_run box13283_2_gram9_left_eq box13283_2_gram9_right_eq box13283_2_gram10_checked box13283_2_gram11_checked

def box13283_2_gram7 : Tree 12 := .split 6 0x42a68496a29691a46194a964 4 5 (39396362540814) box13283_2_gram8 box13283_2_gram9
private theorem box13283_2_gram7_checked : box13283_2_gram7.checkToFrom row13283Orientation.signs (fun _ => false) box13283_2_gram5_right = true :=
  Tree.checkToFrom_split_eq box13283_2_gram7_run box13283_2_gram7_left_eq box13283_2_gram7_right_eq box13283_2_gram8_checked box13283_2_gram9_checked

def box13283_2_gram5 : Tree 12 := .split 0 0x0 4 6 (-133967693008528) box13283_2_gram6 box13283_2_gram7
private theorem box13283_2_gram5_checked : box13283_2_gram5.checkToFrom row13283Orientation.signs (fun _ => false) box13283_2_gram3_right = true :=
  Tree.checkToFrom_split_eq box13283_2_gram5_run box13283_2_gram5_left_eq box13283_2_gram5_right_eq box13283_2_gram6_checked box13283_2_gram7_checked

def box13283_2_gram3 : Tree 12 := .split 0 0x0 4 6 (-157610525625456) box13283_2_gram4 box13283_2_gram5
private theorem box13283_2_gram3_checked : box13283_2_gram3.checkToFrom row13283Orientation.signs (fun _ => false) box13283_2_gram2_left = true :=
  Tree.checkToFrom_split_eq box13283_2_gram3_run box13283_2_gram3_left_eq box13283_2_gram3_right_eq box13283_2_gram4_checked box13283_2_gram5_checked

private def box13283_2_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_2_gram2_right.bind (run row13283Orientation.signs 4 0x403143a542858654))).map Grid.toRows)
private def box13283_2_gram12_run0 : Option (Grid 12) := box13283_2_gram12_run0Rows.map Grid.ofRows
private theorem box13283_2_gram12_run0_eq : (box13283_2_gram2_right.bind (run row13283Orientation.signs 4 0x403143a542858654)) = box13283_2_gram12_run0 := by decide +kernel

private theorem box13283_2_gram12_run : box13283_2_gram2_right.bind (run row13283Orientation.signs 4 0x403143a542858654) = box13283_2_gram12_run0 :=
  box13283_2_gram12_run0_eq

private def box13283_2_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_2_gram12_run0 0 0 4 6 (-152515988288664) false).map Grid.toRows)
private def box13283_2_gram12_left : Option (Grid 12) := box13283_2_gram12_leftRows.map Grid.ofRows
private theorem box13283_2_gram12_left_eq : splitChild? row13283Orientation.signs box13283_2_gram12_run0 0 0 4 6 (-152515988288664) false = box13283_2_gram12_left := by decide +kernel

private def box13283_2_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_2_gram12_run0 0 0 4 6 (-152515988288664) true).map Grid.toRows)
private def box13283_2_gram12_right : Option (Grid 12) := box13283_2_gram12_rightRows.map Grid.ofRows
private theorem box13283_2_gram12_right_eq : splitChild? row13283Orientation.signs box13283_2_gram12_run0 0 0 4 6 (-152515988288664) true = box13283_2_gram12_right := by decide +kernel

private def box13283_2_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_2_gram12_left.bind (run row13283Orientation.signs 1 0x6054))).map Grid.toRows)
private def box13283_2_gram13_run0 : Option (Grid 12) := box13283_2_gram13_run0Rows.map Grid.ofRows
private theorem box13283_2_gram13_run0_eq : (box13283_2_gram12_left.bind (run row13283Orientation.signs 1 0x6054)) = box13283_2_gram13_run0 := by decide +kernel

private theorem box13283_2_gram13_run : box13283_2_gram12_left.bind (run row13283Orientation.signs 1 0x6054) = box13283_2_gram13_run0 :=
  box13283_2_gram13_run0_eq

def box13283_2_gram13 : Tree 12 := .close 1 0x6054
private theorem box13283_2_gram13_checked : box13283_2_gram13.checkToFrom row13283Orientation.signs (fun _ => false) box13283_2_gram12_left = true :=
  Tree.checkToFrom_close_eq box13283_2_gram13_run (by decide +kernel)

private def box13283_2_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_2_gram12_right.bind (run row13283Orientation.signs 1 0x8496))).map Grid.toRows)
private def box13283_2_gram14_run0 : Option (Grid 12) := box13283_2_gram14_run0Rows.map Grid.ofRows
private theorem box13283_2_gram14_run0_eq : (box13283_2_gram12_right.bind (run row13283Orientation.signs 1 0x8496)) = box13283_2_gram14_run0 := by decide +kernel

private theorem box13283_2_gram14_run : box13283_2_gram12_right.bind (run row13283Orientation.signs 1 0x8496) = box13283_2_gram14_run0 :=
  box13283_2_gram14_run0_eq

private def box13283_2_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_2_gram14_run0 0 0 4 5 (86682027774670) false).map Grid.toRows)
private def box13283_2_gram14_left : Option (Grid 12) := box13283_2_gram14_leftRows.map Grid.ofRows
private theorem box13283_2_gram14_left_eq : splitChild? row13283Orientation.signs box13283_2_gram14_run0 0 0 4 5 (86682027774670) false = box13283_2_gram14_left := by decide +kernel

private def box13283_2_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_2_gram14_run0 0 0 4 5 (86682027774670) true).map Grid.toRows)
private def box13283_2_gram14_right : Option (Grid 12) := box13283_2_gram14_rightRows.map Grid.ofRows
private theorem box13283_2_gram14_right_eq : splitChild? row13283Orientation.signs box13283_2_gram14_run0 0 0 4 5 (86682027774670) true = box13283_2_gram14_right := by decide +kernel

private def box13283_2_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_2_gram14_left.bind (run row13283Orientation.signs 16 0x2065609490845084408384925062605280425042904140314280431040824265))).map Grid.toRows)
private def box13283_2_gram15_run0 : Option (Grid 12) := box13283_2_gram15_run0Rows.map Grid.ofRows
private theorem box13283_2_gram15_run0_eq : (box13283_2_gram14_left.bind (run row13283Orientation.signs 16 0x2065609490845084408384925062605280425042904140314280431040824265)) = box13283_2_gram15_run0 := by decide +kernel

private theorem box13283_2_gram15_run : box13283_2_gram14_left.bind (run row13283Orientation.signs 16 0x2065609490845084408384925062605280425042904140314280431040824265) = box13283_2_gram15_run0 :=
  box13283_2_gram15_run0_eq

def box13283_2_gram15 : Tree 12 := .close 16 0x2065609490845084408384925062605280425042904140314280431040824265
private theorem box13283_2_gram15_checked : box13283_2_gram15.checkToFrom row13283Orientation.signs (fun _ => false) box13283_2_gram14_left = true :=
  Tree.checkToFrom_close_eq box13283_2_gram15_run (by decide +kernel)

private def box13283_2_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_2_gram14_right.bind (run row13283Orientation.signs 13 0x1083814384928142804240214280849643a54285826542658654))).map Grid.toRows)
private def box13283_2_gram16_run0 : Option (Grid 12) := box13283_2_gram16_run0Rows.map Grid.ofRows
private theorem box13283_2_gram16_run0_eq : (box13283_2_gram14_right.bind (run row13283Orientation.signs 13 0x1083814384928142804240214280849643a54285826542658654)) = box13283_2_gram16_run0 := by decide +kernel

private theorem box13283_2_gram16_run : box13283_2_gram14_right.bind (run row13283Orientation.signs 13 0x1083814384928142804240214280849643a54285826542658654) = box13283_2_gram16_run0 :=
  box13283_2_gram16_run0_eq

def box13283_2_gram16 : Tree 12 := .close 13 0x1083814384928142804240214280849643a54285826542658654
private theorem box13283_2_gram16_checked : box13283_2_gram16.checkToFrom row13283Orientation.signs (fun _ => false) box13283_2_gram14_right = true :=
  Tree.checkToFrom_close_eq box13283_2_gram16_run (by decide +kernel)

def box13283_2_gram14 : Tree 12 := .split 1 0x8496 4 5 (86682027774670) box13283_2_gram15 box13283_2_gram16
private theorem box13283_2_gram14_checked : box13283_2_gram14.checkToFrom row13283Orientation.signs (fun _ => false) box13283_2_gram12_right = true :=
  Tree.checkToFrom_split_eq box13283_2_gram14_run box13283_2_gram14_left_eq box13283_2_gram14_right_eq box13283_2_gram15_checked box13283_2_gram16_checked

def box13283_2_gram12 : Tree 12 := .split 4 0x403143a542858654 4 6 (-152515988288664) box13283_2_gram13 box13283_2_gram14
private theorem box13283_2_gram12_checked : box13283_2_gram12.checkToFrom row13283Orientation.signs (fun _ => false) box13283_2_gram2_right = true :=
  Tree.checkToFrom_split_eq box13283_2_gram12_run box13283_2_gram12_left_eq box13283_2_gram12_right_eq box13283_2_gram13_checked box13283_2_gram14_checked

def box13283_2_gram2 : Tree 12 := .split 4 0x4031437174b68654 4 5 (63039195157742) box13283_2_gram3 box13283_2_gram12
private theorem box13283_2_gram2_checked : box13283_2_gram2.checkToFrom row13283Orientation.signs (fun _ => false) box13283_2_gram1_left = true :=
  Tree.checkToFrom_split_eq box13283_2_gram2_run box13283_2_gram2_left_eq box13283_2_gram2_right_eq box13283_2_gram3_checked box13283_2_gram12_checked

private def box13283_2_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_2_gram1_right.bind (run row13283Orientation.signs 1 0x4296))).map Grid.toRows)
private def box13283_2_gram17_run0 : Option (Grid 12) := box13283_2_gram17_run0Rows.map Grid.ofRows
private theorem box13283_2_gram17_run0_eq : (box13283_2_gram1_right.bind (run row13283Orientation.signs 1 0x4296)) = box13283_2_gram17_run0 := by decide +kernel

private theorem box13283_2_gram17_run : box13283_2_gram1_right.bind (run row13283Orientation.signs 1 0x4296) = box13283_2_gram17_run0 :=
  box13283_2_gram17_run0_eq

private def box13283_2_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_2_gram17_run0 0 0 4 5 (63039195157742) false).map Grid.toRows)
private def box13283_2_gram17_left : Option (Grid 12) := box13283_2_gram17_leftRows.map Grid.ofRows
private theorem box13283_2_gram17_left_eq : splitChild? row13283Orientation.signs box13283_2_gram17_run0 0 0 4 5 (63039195157742) false = box13283_2_gram17_left := by decide +kernel

private def box13283_2_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_2_gram17_run0 0 0 4 5 (63039195157742) true).map Grid.toRows)
private def box13283_2_gram17_right : Option (Grid 12) := box13283_2_gram17_rightRows.map Grid.ofRows
private theorem box13283_2_gram17_right_eq : splitChild? row13283Orientation.signs box13283_2_gram17_run0 0 0 4 5 (63039195157742) true = box13283_2_gram17_right := by decide +kernel

private theorem box13283_2_gram18_run : box13283_2_gram17_left.bind (run row13283Orientation.signs 0 0x0) = box13283_2_gram17_left :=
  run_from_zero row13283Orientation.signs 0 box13283_2_gram17_left

private def box13283_2_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_2_gram17_left 0 0 4 6 (-63039195157743) false).map Grid.toRows)
private def box13283_2_gram18_left : Option (Grid 12) := box13283_2_gram18_leftRows.map Grid.ofRows
private theorem box13283_2_gram18_left_eq : splitChild? row13283Orientation.signs box13283_2_gram17_left 0 0 4 6 (-63039195157743) false = box13283_2_gram18_left := by decide +kernel

private def box13283_2_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_2_gram17_left 0 0 4 6 (-63039195157743) true).map Grid.toRows)
private def box13283_2_gram18_right : Option (Grid 12) := box13283_2_gram18_rightRows.map Grid.ofRows
private theorem box13283_2_gram18_right_eq : splitChild? row13283Orientation.signs box13283_2_gram17_left 0 0 4 6 (-63039195157743) true = box13283_2_gram18_right := by decide +kernel

private def box13283_2_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_2_gram18_left.bind (run row13283Orientation.signs 2 0xba96a964))).map Grid.toRows)
private def box13283_2_gram19_run0 : Option (Grid 12) := box13283_2_gram19_run0Rows.map Grid.ofRows
private theorem box13283_2_gram19_run0_eq : (box13283_2_gram18_left.bind (run row13283Orientation.signs 2 0xba96a964)) = box13283_2_gram19_run0 := by decide +kernel

private theorem box13283_2_gram19_run : box13283_2_gram18_left.bind (run row13283Orientation.signs 2 0xba96a964) = box13283_2_gram19_run0 :=
  box13283_2_gram19_run0_eq

private def box13283_2_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_2_gram19_run0 0 0 4 5 (39396362540814) false).map Grid.toRows)
private def box13283_2_gram19_left : Option (Grid 12) := box13283_2_gram19_leftRows.map Grid.ofRows
private theorem box13283_2_gram19_left_eq : splitChild? row13283Orientation.signs box13283_2_gram19_run0 0 0 4 5 (39396362540814) false = box13283_2_gram19_left := by decide +kernel

private def box13283_2_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_2_gram19_run0 0 0 4 5 (39396362540814) true).map Grid.toRows)
private def box13283_2_gram19_right : Option (Grid 12) := box13283_2_gram19_rightRows.map Grid.ofRows
private theorem box13283_2_gram19_right_eq : splitChild? row13283Orientation.signs box13283_2_gram19_run0 0 0 4 5 (39396362540814) true = box13283_2_gram19_right := by decide +kernel

private def box13283_2_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_2_gram19_left.bind (run row13283Orientation.signs 17 0x5420509890a6a054605460525042a0419041403143104052504240314320426595a4))).map Grid.toRows)
private def box13283_2_gram20_run0 : Option (Grid 12) := box13283_2_gram20_run0Rows.map Grid.ofRows
private theorem box13283_2_gram20_run0_eq : (box13283_2_gram19_left.bind (run row13283Orientation.signs 17 0x5420509890a6a054605460525042a0419041403143104052504240314320426595a4)) = box13283_2_gram20_run0 := by decide +kernel

private theorem box13283_2_gram20_run : box13283_2_gram19_left.bind (run row13283Orientation.signs 17 0x5420509890a6a054605460525042a0419041403143104052504240314320426595a4) = box13283_2_gram20_run0 :=
  box13283_2_gram20_run0_eq

def box13283_2_gram20 : Tree 12 := .close 17 0x5420509890a6a054605460525042a0419041403143104052504240314320426595a4
private theorem box13283_2_gram20_checked : box13283_2_gram20.checkToFrom row13283Orientation.signs (fun _ => false) box13283_2_gram19_left = true :=
  Tree.checkToFrom_close_eq box13283_2_gram20_run (by decide +kernel)

private def box13283_2_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_2_gram19_right.bind (run row13283Orientation.signs 4 0x403143a54285ba54))).map Grid.toRows)
private def box13283_2_gram21_run0 : Option (Grid 12) := box13283_2_gram21_run0Rows.map Grid.ofRows
private theorem box13283_2_gram21_run0_eq : (box13283_2_gram19_right.bind (run row13283Orientation.signs 4 0x403143a54285ba54)) = box13283_2_gram21_run0 := by decide +kernel

private theorem box13283_2_gram21_run : box13283_2_gram19_right.bind (run row13283Orientation.signs 4 0x403143a54285ba54) = box13283_2_gram21_run0 :=
  box13283_2_gram21_run0_eq

private def box13283_2_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_2_gram21_run0 0 0 4 6 (-86682027774671) false).map Grid.toRows)
private def box13283_2_gram21_left : Option (Grid 12) := box13283_2_gram21_leftRows.map Grid.ofRows
private theorem box13283_2_gram21_left_eq : splitChild? row13283Orientation.signs box13283_2_gram21_run0 0 0 4 6 (-86682027774671) false = box13283_2_gram21_left := by decide +kernel

private def box13283_2_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_2_gram21_run0 0 0 4 6 (-86682027774671) true).map Grid.toRows)
private def box13283_2_gram21_right : Option (Grid 12) := box13283_2_gram21_rightRows.map Grid.ofRows
private theorem box13283_2_gram21_right_eq : splitChild? row13283Orientation.signs box13283_2_gram21_run0 0 0 4 6 (-86682027774671) true = box13283_2_gram21_right := by decide +kernel

private def box13283_2_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_2_gram21_left.bind (run row13283Orientation.signs 20 0x80424251405121303210849621a551b48654a2544052514250428420b1a7a596426595a4ba64a964))).map Grid.toRows)
private def box13283_2_gram22_run0 : Option (Grid 12) := box13283_2_gram22_run0Rows.map Grid.ofRows
private theorem box13283_2_gram22_run0_eq : (box13283_2_gram21_left.bind (run row13283Orientation.signs 20 0x80424251405121303210849621a551b48654a2544052514250428420b1a7a596426595a4ba64a964)) = box13283_2_gram22_run0 := by decide +kernel

private theorem box13283_2_gram22_run : box13283_2_gram21_left.bind (run row13283Orientation.signs 20 0x80424251405121303210849621a551b48654a2544052514250428420b1a7a596426595a4ba64a964) = box13283_2_gram22_run0 :=
  box13283_2_gram22_run0_eq

def box13283_2_gram22 : Tree 12 := .close 20 0x80424251405121303210849621a551b48654a2544052514250428420b1a7a596426595a4ba64a964
private theorem box13283_2_gram22_checked : box13283_2_gram22.checkToFrom row13283Orientation.signs (fun _ => false) box13283_2_gram21_left = true :=
  Tree.checkToFrom_close_eq box13283_2_gram22_run (by decide +kernel)

private def box13283_2_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_2_gram21_right.bind (run row13283Orientation.signs 10 0x3120216561b451b461545142b1a7426561a4ba64))).map Grid.toRows)
private def box13283_2_gram23_run0 : Option (Grid 12) := box13283_2_gram23_run0Rows.map Grid.ofRows
private theorem box13283_2_gram23_run0_eq : (box13283_2_gram21_right.bind (run row13283Orientation.signs 10 0x3120216561b451b461545142b1a7426561a4ba64)) = box13283_2_gram23_run0 := by decide +kernel

private theorem box13283_2_gram23_run : box13283_2_gram21_right.bind (run row13283Orientation.signs 10 0x3120216561b451b461545142b1a7426561a4ba64) = box13283_2_gram23_run0 :=
  box13283_2_gram23_run0_eq

def box13283_2_gram23 : Tree 12 := .close 10 0x3120216561b451b461545142b1a7426561a4ba64
private theorem box13283_2_gram23_checked : box13283_2_gram23.checkToFrom row13283Orientation.signs (fun _ => false) box13283_2_gram21_right = true :=
  Tree.checkToFrom_close_eq box13283_2_gram23_run (by decide +kernel)

def box13283_2_gram21 : Tree 12 := .split 4 0x403143a54285ba54 4 6 (-86682027774671) box13283_2_gram22 box13283_2_gram23
private theorem box13283_2_gram21_checked : box13283_2_gram21.checkToFrom row13283Orientation.signs (fun _ => false) box13283_2_gram19_right = true :=
  Tree.checkToFrom_split_eq box13283_2_gram21_run box13283_2_gram21_left_eq box13283_2_gram21_right_eq box13283_2_gram22_checked box13283_2_gram23_checked

def box13283_2_gram19 : Tree 12 := .split 2 0xba96a964 4 5 (39396362540814) box13283_2_gram20 box13283_2_gram21
private theorem box13283_2_gram19_checked : box13283_2_gram19.checkToFrom row13283Orientation.signs (fun _ => false) box13283_2_gram18_left = true :=
  Tree.checkToFrom_split_eq box13283_2_gram19_run box13283_2_gram19_left_eq box13283_2_gram19_right_eq box13283_2_gram20_checked box13283_2_gram21_checked

private def box13283_2_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_2_gram18_right.bind (run row13283Orientation.signs 17 0xb0646052b042b0414031431042a9b1a7ba64a96440524031432064a9ba964265a964))).map Grid.toRows)
private def box13283_2_gram24_run0 : Option (Grid 12) := box13283_2_gram24_run0Rows.map Grid.ofRows
private theorem box13283_2_gram24_run0_eq : (box13283_2_gram18_right.bind (run row13283Orientation.signs 17 0xb0646052b042b0414031431042a9b1a7ba64a96440524031432064a9ba964265a964)) = box13283_2_gram24_run0 := by decide +kernel

private theorem box13283_2_gram24_run : box13283_2_gram18_right.bind (run row13283Orientation.signs 17 0xb0646052b042b0414031431042a9b1a7ba64a96440524031432064a9ba964265a964) = box13283_2_gram24_run0 :=
  box13283_2_gram24_run0_eq

def box13283_2_gram24 : Tree 12 := .close 17 0xb0646052b042b0414031431042a9b1a7ba64a96440524031432064a9ba964265a964
private theorem box13283_2_gram24_checked : box13283_2_gram24.checkToFrom row13283Orientation.signs (fun _ => false) box13283_2_gram18_right = true :=
  Tree.checkToFrom_close_eq box13283_2_gram24_run (by decide +kernel)

def box13283_2_gram18 : Tree 12 := .split 0 0x0 4 6 (-63039195157743) box13283_2_gram19 box13283_2_gram24
private theorem box13283_2_gram18_checked : box13283_2_gram18.checkToFrom row13283Orientation.signs (fun _ => false) box13283_2_gram17_left = true :=
  Tree.checkToFrom_split_eq box13283_2_gram18_run box13283_2_gram18_left_eq box13283_2_gram18_right_eq box13283_2_gram19_checked box13283_2_gram24_checked

private def box13283_2_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_2_gram17_right.bind (run row13283Orientation.signs 3 0x403143a54285))).map Grid.toRows)
private def box13283_2_gram25_run0 : Option (Grid 12) := box13283_2_gram25_run0Rows.map Grid.ofRows
private theorem box13283_2_gram25_run0_eq : (box13283_2_gram17_right.bind (run row13283Orientation.signs 3 0x403143a54285)) = box13283_2_gram25_run0 := by decide +kernel

private theorem box13283_2_gram25_run : box13283_2_gram17_right.bind (run row13283Orientation.signs 3 0x403143a54285) = box13283_2_gram25_run0 :=
  box13283_2_gram25_run0_eq

private def box13283_2_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_2_gram25_run0 0 0 4 6 (-63039195157743) false).map Grid.toRows)
private def box13283_2_gram25_left : Option (Grid 12) := box13283_2_gram25_leftRows.map Grid.ofRows
private theorem box13283_2_gram25_left_eq : splitChild? row13283Orientation.signs box13283_2_gram25_run0 0 0 4 6 (-63039195157743) false = box13283_2_gram25_left := by decide +kernel

private def box13283_2_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_2_gram25_run0 0 0 4 6 (-63039195157743) true).map Grid.toRows)
private def box13283_2_gram25_right : Option (Grid 12) := box13283_2_gram25_rightRows.map Grid.ofRows
private theorem box13283_2_gram25_right_eq : splitChild? row13283Orientation.signs box13283_2_gram25_run0 0 0 4 6 (-63039195157743) true = box13283_2_gram25_right := by decide +kernel

private def box13283_2_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_2_gram25_left.bind (run row13283Orientation.signs 2 0xba96a964))).map Grid.toRows)
private def box13283_2_gram26_run0 : Option (Grid 12) := box13283_2_gram26_run0Rows.map Grid.ofRows
private theorem box13283_2_gram26_run0_eq : (box13283_2_gram25_left.bind (run row13283Orientation.signs 2 0xba96a964)) = box13283_2_gram26_run0 := by decide +kernel

private theorem box13283_2_gram26_run : box13283_2_gram25_left.bind (run row13283Orientation.signs 2 0xba96a964) = box13283_2_gram26_run0 :=
  box13283_2_gram26_run0_eq

private def box13283_2_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_2_gram26_run0 0 0 4 5 (86682027774670) false).map Grid.toRows)
private def box13283_2_gram26_left : Option (Grid 12) := box13283_2_gram26_leftRows.map Grid.ofRows
private theorem box13283_2_gram26_left_eq : splitChild? row13283Orientation.signs box13283_2_gram26_run0 0 0 4 5 (86682027774670) false = box13283_2_gram26_left := by decide +kernel

private def box13283_2_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_2_gram26_run0 0 0 4 5 (86682027774670) true).map Grid.toRows)
private def box13283_2_gram26_right : Option (Grid 12) := box13283_2_gram26_rightRows.map Grid.ofRows
private theorem box13283_2_gram26_right_eq : splitChild? row13283Orientation.signs box13283_2_gram26_run0 0 0 4 5 (86682027774670) true = box13283_2_gram26_right := by decide +kernel

private def box13283_2_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_2_gram26_left.bind (run row13283Orientation.signs 3 0x51b4b1a7ba54))).map Grid.toRows)
private def box13283_2_gram27_run0 : Option (Grid 12) := box13283_2_gram27_run0Rows.map Grid.ofRows
private theorem box13283_2_gram27_run0_eq : (box13283_2_gram26_left.bind (run row13283Orientation.signs 3 0x51b4b1a7ba54)) = box13283_2_gram27_run0 := by decide +kernel

private theorem box13283_2_gram27_run : box13283_2_gram26_left.bind (run row13283Orientation.signs 3 0x51b4b1a7ba54) = box13283_2_gram27_run0 :=
  box13283_2_gram27_run0_eq

private def box13283_2_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_2_gram27_run0 0 0 4 6 (-86682027774671) false).map Grid.toRows)
private def box13283_2_gram27_left : Option (Grid 12) := box13283_2_gram27_leftRows.map Grid.ofRows
private theorem box13283_2_gram27_left_eq : splitChild? row13283Orientation.signs box13283_2_gram27_run0 0 0 4 6 (-86682027774671) false = box13283_2_gram27_left := by decide +kernel

private def box13283_2_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_2_gram27_run0 0 0 4 6 (-86682027774671) true).map Grid.toRows)
private def box13283_2_gram27_right : Option (Grid 12) := box13283_2_gram27_rightRows.map Grid.ofRows
private theorem box13283_2_gram27_right_eq : splitChild? row13283Orientation.signs box13283_2_gram27_run0 0 0 4 6 (-86682027774671) true = box13283_2_gram27_right := by decide +kernel

private def box13283_2_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_2_gram27_left.bind (run row13283Orientation.signs 3 0x8496a9648654))).map Grid.toRows)
private def box13283_2_gram28_run0 : Option (Grid 12) := box13283_2_gram28_run0Rows.map Grid.ofRows
private theorem box13283_2_gram28_run0_eq : (box13283_2_gram27_left.bind (run row13283Orientation.signs 3 0x8496a9648654)) = box13283_2_gram28_run0 := by decide +kernel

private theorem box13283_2_gram28_run : box13283_2_gram27_left.bind (run row13283Orientation.signs 3 0x8496a9648654) = box13283_2_gram28_run0 :=
  box13283_2_gram28_run0_eq

private def box13283_2_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_2_gram28_run0 0 0 4 5 (74860611466206) false).map Grid.toRows)
private def box13283_2_gram28_left : Option (Grid 12) := box13283_2_gram28_leftRows.map Grid.ofRows
private theorem box13283_2_gram28_left_eq : splitChild? row13283Orientation.signs box13283_2_gram28_run0 0 0 4 5 (74860611466206) false = box13283_2_gram28_left := by decide +kernel

private def box13283_2_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_2_gram28_run0 0 0 4 5 (74860611466206) true).map Grid.toRows)
private def box13283_2_gram28_right : Option (Grid 12) := box13283_2_gram28_rightRows.map Grid.ofRows
private theorem box13283_2_gram28_right_eq : splitChild? row13283Orientation.signs box13283_2_gram28_run0 0 0 4 5 (74860611466206) true = box13283_2_gram28_right := by decide +kernel

private def box13283_2_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_2_gram28_left.bind (run row13283Orientation.signs 6 0xb15451424280b1a74265ba54))).map Grid.toRows)
private def box13283_2_gram29_run0 : Option (Grid 12) := box13283_2_gram29_run0Rows.map Grid.ofRows
private theorem box13283_2_gram29_run0_eq : (box13283_2_gram28_left.bind (run row13283Orientation.signs 6 0xb15451424280b1a74265ba54)) = box13283_2_gram29_run0 := by decide +kernel

private theorem box13283_2_gram29_run : box13283_2_gram28_left.bind (run row13283Orientation.signs 6 0xb15451424280b1a74265ba54) = box13283_2_gram29_run0 :=
  box13283_2_gram29_run0_eq

def box13283_2_gram29 : Tree 12 := .close 6 0xb15451424280b1a74265ba54
private theorem box13283_2_gram29_checked : box13283_2_gram29.checkToFrom row13283Orientation.signs (fun _ => false) box13283_2_gram28_left = true :=
  Tree.checkToFrom_close_eq box13283_2_gram29_run (by decide +kernel)

private def box13283_2_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_2_gram28_right.bind (run row13283Orientation.signs 21 0xb2414280218021303210b1a781a54265a1b451b4b254b1542154b1a7a89684964285426551b4ba548654))).map Grid.toRows)
private def box13283_2_gram30_run0 : Option (Grid 12) := box13283_2_gram30_run0Rows.map Grid.ofRows
private theorem box13283_2_gram30_run0_eq : (box13283_2_gram28_right.bind (run row13283Orientation.signs 21 0xb2414280218021303210b1a781a54265a1b451b4b254b1542154b1a7a89684964285426551b4ba548654)) = box13283_2_gram30_run0 := by decide +kernel

private theorem box13283_2_gram30_run : box13283_2_gram28_right.bind (run row13283Orientation.signs 21 0xb2414280218021303210b1a781a54265a1b451b4b254b1542154b1a7a89684964285426551b4ba548654) = box13283_2_gram30_run0 :=
  box13283_2_gram30_run0_eq

def box13283_2_gram30 : Tree 12 := .close 21 0xb2414280218021303210b1a781a54265a1b451b4b254b1542154b1a7a89684964285426551b4ba548654
private theorem box13283_2_gram30_checked : box13283_2_gram30.checkToFrom row13283Orientation.signs (fun _ => false) box13283_2_gram28_right = true :=
  Tree.checkToFrom_close_eq box13283_2_gram30_run (by decide +kernel)

def box13283_2_gram28 : Tree 12 := .split 3 0x8496a9648654 4 5 (74860611466206) box13283_2_gram29 box13283_2_gram30
private theorem box13283_2_gram28_checked : box13283_2_gram28.checkToFrom row13283Orientation.signs (fun _ => false) box13283_2_gram27_left = true :=
  Tree.checkToFrom_split_eq box13283_2_gram28_run box13283_2_gram28_left_eq box13283_2_gram28_right_eq box13283_2_gram29_checked box13283_2_gram30_checked

private def box13283_2_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_2_gram27_right.bind (run row13283Orientation.signs 11 0x216551b45164615461525142b1a7426561a4ba64b654))).map Grid.toRows)
private def box13283_2_gram31_run0 : Option (Grid 12) := box13283_2_gram31_run0Rows.map Grid.ofRows
private theorem box13283_2_gram31_run0_eq : (box13283_2_gram27_right.bind (run row13283Orientation.signs 11 0x216551b45164615461525142b1a7426561a4ba64b654)) = box13283_2_gram31_run0 := by decide +kernel

private theorem box13283_2_gram31_run : box13283_2_gram27_right.bind (run row13283Orientation.signs 11 0x216551b45164615461525142b1a7426561a4ba64b654) = box13283_2_gram31_run0 :=
  box13283_2_gram31_run0_eq

def box13283_2_gram31 : Tree 12 := .close 11 0x216551b45164615461525142b1a7426561a4ba64b654
private theorem box13283_2_gram31_checked : box13283_2_gram31.checkToFrom row13283Orientation.signs (fun _ => false) box13283_2_gram27_right = true :=
  Tree.checkToFrom_close_eq box13283_2_gram31_run (by decide +kernel)

def box13283_2_gram27 : Tree 12 := .split 3 0x51b4b1a7ba54 4 6 (-86682027774671) box13283_2_gram28 box13283_2_gram31
private theorem box13283_2_gram27_checked : box13283_2_gram27.checkToFrom row13283Orientation.signs (fun _ => false) box13283_2_gram26_left = true :=
  Tree.checkToFrom_split_eq box13283_2_gram27_run box13283_2_gram27_left_eq box13283_2_gram27_right_eq box13283_2_gram28_checked box13283_2_gram31_checked

private def box13283_2_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_2_gram26_right.bind (run row13283Orientation.signs 16 0x8452843242514321213032102154514221303210215451b4b1a742854265ba54))).map Grid.toRows)
private def box13283_2_gram32_run0 : Option (Grid 12) := box13283_2_gram32_run0Rows.map Grid.ofRows
private theorem box13283_2_gram32_run0_eq : (box13283_2_gram26_right.bind (run row13283Orientation.signs 16 0x8452843242514321213032102154514221303210215451b4b1a742854265ba54)) = box13283_2_gram32_run0 := by decide +kernel

private theorem box13283_2_gram32_run : box13283_2_gram26_right.bind (run row13283Orientation.signs 16 0x8452843242514321213032102154514221303210215451b4b1a742854265ba54) = box13283_2_gram32_run0 :=
  box13283_2_gram32_run0_eq

def box13283_2_gram32 : Tree 12 := .close 16 0x8452843242514321213032102154514221303210215451b4b1a742854265ba54
private theorem box13283_2_gram32_checked : box13283_2_gram32.checkToFrom row13283Orientation.signs (fun _ => false) box13283_2_gram26_right = true :=
  Tree.checkToFrom_close_eq box13283_2_gram32_run (by decide +kernel)

def box13283_2_gram26 : Tree 12 := .split 2 0xba96a964 4 5 (86682027774670) box13283_2_gram27 box13283_2_gram32
private theorem box13283_2_gram26_checked : box13283_2_gram26.checkToFrom row13283Orientation.signs (fun _ => false) box13283_2_gram25_left = true :=
  Tree.checkToFrom_split_eq box13283_2_gram26_run box13283_2_gram26_left_eq box13283_2_gram26_right_eq box13283_2_gram27_checked box13283_2_gram32_checked

private def box13283_2_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_2_gram25_right.bind (run row13283Orientation.signs 16 0x216561b451b46152514242a9b1a7426551b4ba64a96464a9b1a7ba9661a4a964))).map Grid.toRows)
private def box13283_2_gram33_run0 : Option (Grid 12) := box13283_2_gram33_run0Rows.map Grid.ofRows
private theorem box13283_2_gram33_run0_eq : (box13283_2_gram25_right.bind (run row13283Orientation.signs 16 0x216561b451b46152514242a9b1a7426551b4ba64a96464a9b1a7ba9661a4a964)) = box13283_2_gram33_run0 := by decide +kernel

private theorem box13283_2_gram33_run : box13283_2_gram25_right.bind (run row13283Orientation.signs 16 0x216561b451b46152514242a9b1a7426551b4ba64a96464a9b1a7ba9661a4a964) = box13283_2_gram33_run0 :=
  box13283_2_gram33_run0_eq

def box13283_2_gram33 : Tree 12 := .close 16 0x216561b451b46152514242a9b1a7426551b4ba64a96464a9b1a7ba9661a4a964
private theorem box13283_2_gram33_checked : box13283_2_gram33.checkToFrom row13283Orientation.signs (fun _ => false) box13283_2_gram25_right = true :=
  Tree.checkToFrom_close_eq box13283_2_gram33_run (by decide +kernel)

def box13283_2_gram25 : Tree 12 := .split 3 0x403143a54285 4 6 (-63039195157743) box13283_2_gram26 box13283_2_gram33
private theorem box13283_2_gram25_checked : box13283_2_gram25.checkToFrom row13283Orientation.signs (fun _ => false) box13283_2_gram17_right = true :=
  Tree.checkToFrom_split_eq box13283_2_gram25_run box13283_2_gram25_left_eq box13283_2_gram25_right_eq box13283_2_gram26_checked box13283_2_gram33_checked

def box13283_2_gram17 : Tree 12 := .split 1 0x4296 4 5 (63039195157742) box13283_2_gram18 box13283_2_gram25
private theorem box13283_2_gram17_checked : box13283_2_gram17.checkToFrom row13283Orientation.signs (fun _ => false) box13283_2_gram1_right = true :=
  Tree.checkToFrom_split_eq box13283_2_gram17_run box13283_2_gram17_left_eq box13283_2_gram17_right_eq box13283_2_gram18_checked box13283_2_gram25_checked

def box13283_2_gram1 : Tree 12 := .split 0 0x0 4 6 (-110324860391599) box13283_2_gram2 box13283_2_gram17
private theorem box13283_2_gram1_checked : box13283_2_gram1.checkToFrom row13283Orientation.signs (fun _ => false) box13283_2_gram0_left = true :=
  Tree.checkToFrom_split_eq box13283_2_gram1_run box13283_2_gram1_left_eq box13283_2_gram1_right_eq box13283_2_gram2_checked box13283_2_gram17_checked

private def box13283_2_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_2_gram0_right.bind (run row13283Orientation.signs 32 0xa5215180213081203210218381a2a24142802130321021a8a854a2414031428021304320321021a884a5a241428054a8a89684a5a954a854403154a8a89643a5428551a4a954a8548654))).map Grid.toRows)
private def box13283_2_gram34_run0 : Option (Grid 12) := box13283_2_gram34_run0Rows.map Grid.ofRows
private theorem box13283_2_gram34_run0_eq : (box13283_2_gram0_right.bind (run row13283Orientation.signs 32 0xa5215180213081203210218381a2a24142802130321021a8a854a2414031428021304320321021a884a5a241428054a8a89684a5a954a854403154a8a89643a5428551a4a954a8548654)) = box13283_2_gram34_run0 := by decide +kernel

private def box13283_2_gram34_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_2_gram34_run0.bind (run row13283Orientation.signs 5 0xa5215180213081203210))).map Grid.toRows)
private def box13283_2_gram34_run32 : Option (Grid 12) := box13283_2_gram34_run32Rows.map Grid.ofRows
private theorem box13283_2_gram34_run32_eq : (box13283_2_gram34_run0.bind (run row13283Orientation.signs 5 0xa5215180213081203210)) = box13283_2_gram34_run32 := by decide +kernel

private theorem box13283_2_gram34_run : box13283_2_gram0_right.bind (run row13283Orientation.signs 37 0xa5215180213081203210218381a2a24142802130321021a8a854a2414031428021304320321021a884a5a241428054a8a89684a5a954a854403154a8a89643a5428551a4a954a8548654) = box13283_2_gram34_run32 :=
  run_from_eq row13283Orientation.signs 32 5 0xa5215180213081203210218381a2a24142802130321021a8a854a2414031428021304320321021a884a5a241428054a8a89684a5a954a854403154a8a89643a5428551a4a954a8548654 box13283_2_gram34_run0_eq (box13283_2_gram34_run32_eq)

def box13283_2_gram34 : Tree 12 := .close 37 0xa5215180213081203210218381a2a24142802130321021a8a854a2414031428021304320321021a884a5a241428054a8a89684a5a954a854403154a8a89643a5428551a4a954a8548654
private theorem box13283_2_gram34_checked : box13283_2_gram34.checkToFrom row13283Orientation.signs (fun _ => false) box13283_2_gram0_right = true :=
  Tree.checkToFrom_close_eq box13283_2_gram34_run (by decide +kernel)

def box13283_2_gram0 : Tree 12 := .split 12 0x213032105062605221303210506260524031213032109582 4 5 (110324860391599) box13283_2_gram1 box13283_2_gram34
private theorem box13283_2_gram0_checked : box13283_2_gram0.checkToFrom row13283Orientation.signs (fun _ => false) box13283_2_start = true :=
  Tree.checkToFrom_split_eq box13283_2_gram0_run box13283_2_gram0_left_eq box13283_2_gram0_right_eq box13283_2_gram1_checked box13283_2_gram34_checked

def box13283_2 : CoherenceTree 12 := .box box13283_2_gram0

theorem box13283_2_checked : box13283_2.withAngles row13283Pattern row13283Orientation.signs row13283Cuts
    (fun _ _ => false) (204526754952379, 204896190859312) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row13283Pattern) (s := row13283Orientation.signs) (cuts := row13283Cuts)
    (finish := (fun _ _ => false)) (b := (204526754952379, 204896190859312)) (t := box13283_2_gram0)
    box13283_2_start_eq box13283_2_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
