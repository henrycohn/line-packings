module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part38.Row13302Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part38.Row13302Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 13302 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box13302_2_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row13302Pattern row13302Cuts (204526754952379, 204896190859312)))).map Grid.toRows)
private def box13302_2_start : Option (Grid 12) := box13302_2_startRows.map Grid.ofRows
private theorem box13302_2_start_eq : (some (angleStart row13302Pattern row13302Cuts (204526754952379, 204896190859312))) = box13302_2_start := by decide +kernel

private def box13302_2_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13302_2_start.bind (run row13302Orientation.signs 14 0x605221303210506260522130321050626052213032105062428561a4))).map Grid.toRows)
private def box13302_2_gram0_run0 : Option (Grid 12) := box13302_2_gram0_run0Rows.map Grid.ofRows
private theorem box13302_2_gram0_run0_eq : (box13302_2_start.bind (run row13302Orientation.signs 14 0x605221303210506260522130321050626052213032105062428561a4)) = box13302_2_gram0_run0 := by decide +kernel

private theorem box13302_2_gram0_run : box13302_2_start.bind (run row13302Orientation.signs 14 0x605221303210506260522130321050626052213032105062428561a4) = box13302_2_gram0_run0 :=
  box13302_2_gram0_run0_eq

private def box13302_2_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13302Orientation.signs box13302_2_gram0_run0 0 0 3 10 (-110324860391599) false).map Grid.toRows)
private def box13302_2_gram0_left : Option (Grid 12) := box13302_2_gram0_leftRows.map Grid.ofRows
private theorem box13302_2_gram0_left_eq : splitChild? row13302Orientation.signs box13302_2_gram0_run0 0 0 3 10 (-110324860391599) false = box13302_2_gram0_left := by decide +kernel

private def box13302_2_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13302Orientation.signs box13302_2_gram0_run0 0 0 3 10 (-110324860391599) true).map Grid.toRows)
private def box13302_2_gram0_right : Option (Grid 12) := box13302_2_gram0_rightRows.map Grid.ofRows
private theorem box13302_2_gram0_right_eq : splitChild? row13302Orientation.signs box13302_2_gram0_run0 0 0 3 10 (-110324860391599) true = box13302_2_gram0_right := by decide +kernel

private def box13302_2_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13302_2_gram0_left.bind (run row13302Orientation.signs 3 0x84a943a1a831))).map Grid.toRows)
private def box13302_2_gram1_run0 : Option (Grid 12) := box13302_2_gram1_run0Rows.map Grid.ofRows
private theorem box13302_2_gram1_run0_eq : (box13302_2_gram0_left.bind (run row13302Orientation.signs 3 0x84a943a1a831)) = box13302_2_gram1_run0 := by decide +kernel

private theorem box13302_2_gram1_run : box13302_2_gram0_left.bind (run row13302Orientation.signs 3 0x84a943a1a831) = box13302_2_gram1_run0 :=
  box13302_2_gram1_run0_eq

private def box13302_2_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13302Orientation.signs box13302_2_gram1_run0 0 0 3 4 (77747045627367) false).map Grid.toRows)
private def box13302_2_gram1_left : Option (Grid 12) := box13302_2_gram1_leftRows.map Grid.ofRows
private theorem box13302_2_gram1_left_eq : splitChild? row13302Orientation.signs box13302_2_gram1_run0 0 0 3 4 (77747045627367) false = box13302_2_gram1_left := by decide +kernel

private def box13302_2_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13302Orientation.signs box13302_2_gram1_run0 0 0 3 4 (77747045627367) true).map Grid.toRows)
private def box13302_2_gram1_right : Option (Grid 12) := box13302_2_gram1_rightRows.map Grid.ofRows
private theorem box13302_2_gram1_right_eq : splitChild? row13302Orientation.signs box13302_2_gram1_run0 0 0 3 4 (77747045627367) true = box13302_2_gram1_right := by decide +kernel

private def box13302_2_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13302_2_gram1_left.bind (run row13302Orientation.signs 14 0x8650863086206310608550626052613050626380864063a460844031))).map Grid.toRows)
private def box13302_2_gram2_run0 : Option (Grid 12) := box13302_2_gram2_run0Rows.map Grid.ofRows
private theorem box13302_2_gram2_run0_eq : (box13302_2_gram1_left.bind (run row13302Orientation.signs 14 0x8650863086206310608550626052613050626380864063a460844031)) = box13302_2_gram2_run0 := by decide +kernel

private theorem box13302_2_gram2_run : box13302_2_gram1_left.bind (run row13302Orientation.signs 14 0x8650863086206310608550626052613050626380864063a460844031) = box13302_2_gram2_run0 :=
  box13302_2_gram2_run0_eq

def box13302_2_gram2 : Tree 12 := .close 14 0x8650863086206310608550626052613050626380864063a460844031
private theorem box13302_2_gram2_checked : box13302_2_gram2.checkToFrom row13302Orientation.signs (fun _ => false) box13302_2_gram1_left = true :=
  Tree.checkToFrom_close_eq box13302_2_gram2_run (by decide +kernel)

private def box13302_2_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13302_2_gram1_right.bind (run row13302Orientation.signs 5 0x408686a4a89484a34031))).map Grid.toRows)
private def box13302_2_gram3_run0 : Option (Grid 12) := box13302_2_gram3_run0Rows.map Grid.ofRows
private theorem box13302_2_gram3_run0_eq : (box13302_2_gram1_right.bind (run row13302Orientation.signs 5 0x408686a4a89484a34031)) = box13302_2_gram3_run0 := by decide +kernel

private theorem box13302_2_gram3_run : box13302_2_gram1_right.bind (run row13302Orientation.signs 5 0x408686a4a89484a34031) = box13302_2_gram3_run0 :=
  box13302_2_gram3_run0_eq

def box13302_2_gram3 : Tree 12 := .close 5 0x408686a4a89484a34031
private theorem box13302_2_gram3_checked : box13302_2_gram3.checkToFrom row13302Orientation.signs (fun _ => false) box13302_2_gram1_right = true :=
  Tree.checkToFrom_close_eq box13302_2_gram3_run (by decide +kernel)

def box13302_2_gram1 : Tree 12 := .split 3 0x84a943a1a831 3 4 (77747045627367) box13302_2_gram2 box13302_2_gram3
private theorem box13302_2_gram1_checked : box13302_2_gram1.checkToFrom row13302Orientation.signs (fun _ => false) box13302_2_gram0_left = true :=
  Tree.checkToFrom_split_eq box13302_2_gram1_run box13302_2_gram1_left_eq box13302_2_gram1_right_eq box13302_2_gram2_checked box13302_2_gram3_checked

private theorem box13302_2_gram4_run : box13302_2_gram0_right.bind (run row13302Orientation.signs 0 0x0) = box13302_2_gram0_right :=
  run_from_zero row13302Orientation.signs 0 box13302_2_gram0_right

private def box13302_2_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13302Orientation.signs box13302_2_gram0_right 0 0 3 4 (105053565890281) false).map Grid.toRows)
private def box13302_2_gram4_left : Option (Grid 12) := box13302_2_gram4_leftRows.map Grid.ofRows
private theorem box13302_2_gram4_left_eq : splitChild? row13302Orientation.signs box13302_2_gram0_right 0 0 3 4 (105053565890281) false = box13302_2_gram4_left := by decide +kernel

private def box13302_2_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13302Orientation.signs box13302_2_gram0_right 0 0 3 4 (105053565890281) true).map Grid.toRows)
private def box13302_2_gram4_right : Option (Grid 12) := box13302_2_gram4_rightRows.map Grid.ofRows
private theorem box13302_2_gram4_right_eq : splitChild? row13302Orientation.signs box13302_2_gram0_right 0 0 3 4 (105053565890281) true = box13302_2_gram4_right := by decide +kernel

private theorem box13302_2_gram5_run : box13302_2_gram4_left.bind (run row13302Orientation.signs 0 0x0) = box13302_2_gram4_left :=
  run_from_zero row13302Orientation.signs 0 box13302_2_gram4_left

private def box13302_2_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13302Orientation.signs box13302_2_gram4_left 0 0 3 10 (-63039195157743) false).map Grid.toRows)
private def box13302_2_gram5_left : Option (Grid 12) := box13302_2_gram5_leftRows.map Grid.ofRows
private theorem box13302_2_gram5_left_eq : splitChild? row13302Orientation.signs box13302_2_gram4_left 0 0 3 10 (-63039195157743) false = box13302_2_gram5_left := by decide +kernel

private def box13302_2_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13302Orientation.signs box13302_2_gram4_left 0 0 3 10 (-63039195157743) true).map Grid.toRows)
private def box13302_2_gram5_right : Option (Grid 12) := box13302_2_gram5_rightRows.map Grid.ofRows
private theorem box13302_2_gram5_right_eq : splitChild? row13302Orientation.signs box13302_2_gram4_left 0 0 3 10 (-63039195157743) true = box13302_2_gram5_right := by decide +kernel

private def box13302_2_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13302_2_gram5_left.bind (run row13302Orientation.signs 3 0x84a9a083a831))).map Grid.toRows)
private def box13302_2_gram6_run0 : Option (Grid 12) := box13302_2_gram6_run0Rows.map Grid.ofRows
private theorem box13302_2_gram6_run0_eq : (box13302_2_gram5_left.bind (run row13302Orientation.signs 3 0x84a9a083a831)) = box13302_2_gram6_run0 := by decide +kernel

private theorem box13302_2_gram6_run : box13302_2_gram5_left.bind (run row13302Orientation.signs 3 0x84a9a083a831) = box13302_2_gram6_run0 :=
  box13302_2_gram6_run0_eq

private def box13302_2_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13302Orientation.signs box13302_2_gram6_run0 0 0 3 4 (60403547907083) false).map Grid.toRows)
private def box13302_2_gram6_left : Option (Grid 12) := box13302_2_gram6_leftRows.map Grid.ofRows
private theorem box13302_2_gram6_left_eq : splitChild? row13302Orientation.signs box13302_2_gram6_run0 0 0 3 4 (60403547907083) false = box13302_2_gram6_left := by decide +kernel

private def box13302_2_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13302Orientation.signs box13302_2_gram6_run0 0 0 3 4 (60403547907083) true).map Grid.toRows)
private def box13302_2_gram6_right : Option (Grid 12) := box13302_2_gram6_rightRows.map Grid.ofRows
private theorem box13302_2_gram6_right_eq : splitChild? row13302Orientation.signs box13302_2_gram6_run0 0 0 3 4 (60403547907083) true = box13302_2_gram6_right := by decide +kernel

private def box13302_2_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13302_2_gram6_left.bind (run row13302Orientation.signs 5 0x6380864063a4a5434031))).map Grid.toRows)
private def box13302_2_gram7_run0 : Option (Grid 12) := box13302_2_gram7_run0Rows.map Grid.ofRows
private theorem box13302_2_gram7_run0_eq : (box13302_2_gram6_left.bind (run row13302Orientation.signs 5 0x6380864063a4a5434031)) = box13302_2_gram7_run0 := by decide +kernel

private theorem box13302_2_gram7_run : box13302_2_gram6_left.bind (run row13302Orientation.signs 5 0x6380864063a4a5434031) = box13302_2_gram7_run0 :=
  box13302_2_gram7_run0_eq

private def box13302_2_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13302Orientation.signs box13302_2_gram7_run0 0 0 3 10 (-86682027774671) false).map Grid.toRows)
private def box13302_2_gram7_left : Option (Grid 12) := box13302_2_gram7_leftRows.map Grid.ofRows
private theorem box13302_2_gram7_left_eq : splitChild? row13302Orientation.signs box13302_2_gram7_run0 0 0 3 10 (-86682027774671) false = box13302_2_gram7_left := by decide +kernel

private def box13302_2_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13302Orientation.signs box13302_2_gram7_run0 0 0 3 10 (-86682027774671) true).map Grid.toRows)
private def box13302_2_gram7_right : Option (Grid 12) := box13302_2_gram7_rightRows.map Grid.ofRows
private theorem box13302_2_gram7_right_eq : splitChild? row13302Orientation.signs box13302_2_gram7_run0 0 0 3 10 (-86682027774671) true = box13302_2_gram7_right := by decide +kernel

private def box13302_2_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13302_2_gram7_left.bind (run row13302Orientation.signs 14 0x652060855062603163a061306043a0316380864084a963a4a083a831))).map Grid.toRows)
private def box13302_2_gram8_run0 : Option (Grid 12) := box13302_2_gram8_run0Rows.map Grid.ofRows
private theorem box13302_2_gram8_run0_eq : (box13302_2_gram7_left.bind (run row13302Orientation.signs 14 0x652060855062603163a061306043a0316380864084a963a4a083a831)) = box13302_2_gram8_run0 := by decide +kernel

private theorem box13302_2_gram8_run : box13302_2_gram7_left.bind (run row13302Orientation.signs 14 0x652060855062603163a061306043a0316380864084a963a4a083a831) = box13302_2_gram8_run0 :=
  box13302_2_gram8_run0_eq

def box13302_2_gram8 : Tree 12 := .close 14 0x652060855062603163a061306043a0316380864084a963a4a083a831
private theorem box13302_2_gram8_checked : box13302_2_gram8.checkToFrom row13302Orientation.signs (fun _ => false) box13302_2_gram7_left = true :=
  Tree.checkToFrom_close_eq box13302_2_gram8_run (by decide +kernel)

private def box13302_2_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13302_2_gram7_right.bind (run row13302Orientation.signs 15 0x6130632063106085506260528620612060435062605263a050a660a3a031))).map Grid.toRows)
private def box13302_2_gram9_run0 : Option (Grid 12) := box13302_2_gram9_run0Rows.map Grid.ofRows
private theorem box13302_2_gram9_run0_eq : (box13302_2_gram7_right.bind (run row13302Orientation.signs 15 0x6130632063106085506260528620612060435062605263a050a660a3a031)) = box13302_2_gram9_run0 := by decide +kernel

private theorem box13302_2_gram9_run : box13302_2_gram7_right.bind (run row13302Orientation.signs 15 0x6130632063106085506260528620612060435062605263a050a660a3a031) = box13302_2_gram9_run0 :=
  box13302_2_gram9_run0_eq

def box13302_2_gram9 : Tree 12 := .close 15 0x6130632063106085506260528620612060435062605263a050a660a3a031
private theorem box13302_2_gram9_checked : box13302_2_gram9.checkToFrom row13302Orientation.signs (fun _ => false) box13302_2_gram7_right = true :=
  Tree.checkToFrom_close_eq box13302_2_gram9_run (by decide +kernel)

def box13302_2_gram7 : Tree 12 := .split 5 0x6380864063a4a5434031 3 10 (-86682027774671) box13302_2_gram8 box13302_2_gram9
private theorem box13302_2_gram7_checked : box13302_2_gram7.checkToFrom row13302Orientation.signs (fun _ => false) box13302_2_gram6_left = true :=
  Tree.checkToFrom_split_eq box13302_2_gram7_run box13302_2_gram7_left_eq box13302_2_gram7_right_eq box13302_2_gram8_checked box13302_2_gram9_checked

private def box13302_2_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13302_2_gram6_right.bind (run row13302Orientation.signs 13 0x806286326031638086406340324084206120421063a460844031))).map Grid.toRows)
private def box13302_2_gram10_run0 : Option (Grid 12) := box13302_2_gram10_run0Rows.map Grid.ofRows
private theorem box13302_2_gram10_run0_eq : (box13302_2_gram6_right.bind (run row13302Orientation.signs 13 0x806286326031638086406340324084206120421063a460844031)) = box13302_2_gram10_run0 := by decide +kernel

private theorem box13302_2_gram10_run : box13302_2_gram6_right.bind (run row13302Orientation.signs 13 0x806286326031638086406340324084206120421063a460844031) = box13302_2_gram10_run0 :=
  box13302_2_gram10_run0_eq

def box13302_2_gram10 : Tree 12 := .close 13 0x806286326031638086406340324084206120421063a460844031
private theorem box13302_2_gram10_checked : box13302_2_gram10.checkToFrom row13302Orientation.signs (fun _ => false) box13302_2_gram6_right = true :=
  Tree.checkToFrom_close_eq box13302_2_gram10_run (by decide +kernel)

def box13302_2_gram6 : Tree 12 := .split 3 0x84a9a083a831 3 4 (60403547907083) box13302_2_gram7 box13302_2_gram10
private theorem box13302_2_gram6_checked : box13302_2_gram6.checkToFrom row13302Orientation.signs (fun _ => false) box13302_2_gram5_left = true :=
  Tree.checkToFrom_split_eq box13302_2_gram6_run box13302_2_gram6_left_eq box13302_2_gram6_right_eq box13302_2_gram7_checked box13302_2_gram10_checked

private theorem box13302_2_gram11_run : box13302_2_gram5_right.bind (run row13302Orientation.signs 0 0x0) = box13302_2_gram5_right :=
  run_from_zero row13302Orientation.signs 0 box13302_2_gram5_right

private def box13302_2_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13302Orientation.signs box13302_2_gram5_right 0 0 3 4 (60403547907083) false).map Grid.toRows)
private def box13302_2_gram11_left : Option (Grid 12) := box13302_2_gram11_leftRows.map Grid.ofRows
private theorem box13302_2_gram11_left_eq : splitChild? row13302Orientation.signs box13302_2_gram5_right 0 0 3 4 (60403547907083) false = box13302_2_gram11_left := by decide +kernel

private def box13302_2_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13302Orientation.signs box13302_2_gram5_right 0 0 3 4 (60403547907083) true).map Grid.toRows)
private def box13302_2_gram11_right : Option (Grid 12) := box13302_2_gram11_rightRows.map Grid.ofRows
private theorem box13302_2_gram11_right_eq : splitChild? row13302Orientation.signs box13302_2_gram5_right 0 0 3 4 (60403547907083) true = box13302_2_gram11_right := by decide +kernel

private def box13302_2_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13302_2_gram11_left.bind (run row13302Orientation.signs 16 0x4398843242a132a121303210a26521a3a562a265a562a230a03193a4a0414031))).map Grid.toRows)
private def box13302_2_gram12_run0 : Option (Grid 12) := box13302_2_gram12_run0Rows.map Grid.ofRows
private theorem box13302_2_gram12_run0_eq : (box13302_2_gram11_left.bind (run row13302Orientation.signs 16 0x4398843242a132a121303210a26521a3a562a265a562a230a03193a4a0414031)) = box13302_2_gram12_run0 := by decide +kernel

private theorem box13302_2_gram12_run : box13302_2_gram11_left.bind (run row13302Orientation.signs 16 0x4398843242a132a121303210a26521a3a562a265a562a230a03193a4a0414031) = box13302_2_gram12_run0 :=
  box13302_2_gram12_run0_eq

def box13302_2_gram12 : Tree 12 := .close 16 0x4398843242a132a121303210a26521a3a562a265a562a230a03193a4a0414031
private theorem box13302_2_gram12_checked : box13302_2_gram12.checkToFrom row13302Orientation.signs (fun _ => false) box13302_2_gram11_left = true :=
  Tree.checkToFrom_close_eq box13302_2_gram12_run (by decide +kernel)

private def box13302_2_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13302_2_gram11_right.bind (run row13302Orientation.signs 10 0x324142802130842084a942853240842042104031))).map Grid.toRows)
private def box13302_2_gram13_run0 : Option (Grid 12) := box13302_2_gram13_run0Rows.map Grid.ofRows
private theorem box13302_2_gram13_run0_eq : (box13302_2_gram11_right.bind (run row13302Orientation.signs 10 0x324142802130842084a942853240842042104031)) = box13302_2_gram13_run0 := by decide +kernel

private theorem box13302_2_gram13_run : box13302_2_gram11_right.bind (run row13302Orientation.signs 10 0x324142802130842084a942853240842042104031) = box13302_2_gram13_run0 :=
  box13302_2_gram13_run0_eq

def box13302_2_gram13 : Tree 12 := .close 10 0x324142802130842084a942853240842042104031
private theorem box13302_2_gram13_checked : box13302_2_gram13.checkToFrom row13302Orientation.signs (fun _ => false) box13302_2_gram11_right = true :=
  Tree.checkToFrom_close_eq box13302_2_gram13_run (by decide +kernel)

def box13302_2_gram11 : Tree 12 := .split 0 0x0 3 4 (60403547907083) box13302_2_gram12 box13302_2_gram13
private theorem box13302_2_gram11_checked : box13302_2_gram11.checkToFrom row13302Orientation.signs (fun _ => false) box13302_2_gram5_right = true :=
  Tree.checkToFrom_split_eq box13302_2_gram11_run box13302_2_gram11_left_eq box13302_2_gram11_right_eq box13302_2_gram12_checked box13302_2_gram13_checked

def box13302_2_gram5 : Tree 12 := .split 0 0x0 3 10 (-63039195157743) box13302_2_gram6 box13302_2_gram11
private theorem box13302_2_gram5_checked : box13302_2_gram5.checkToFrom row13302Orientation.signs (fun _ => false) box13302_2_gram4_left = true :=
  Tree.checkToFrom_split_eq box13302_2_gram5_run box13302_2_gram5_left_eq box13302_2_gram5_right_eq box13302_2_gram6_checked box13302_2_gram11_checked

private def box13302_2_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13302_2_gram4_right.bind (run row13302Orientation.signs 1 0x3041))).map Grid.toRows)
private def box13302_2_gram14_run0 : Option (Grid 12) := box13302_2_gram14_run0Rows.map Grid.ofRows
private theorem box13302_2_gram14_run0_eq : (box13302_2_gram4_right.bind (run row13302Orientation.signs 1 0x3041)) = box13302_2_gram14_run0 := by decide +kernel

private theorem box13302_2_gram14_run : box13302_2_gram4_right.bind (run row13302Orientation.signs 1 0x3041) = box13302_2_gram14_run0 :=
  box13302_2_gram14_run0_eq

def box13302_2_gram14 : Tree 12 := .close 1 0x3041
private theorem box13302_2_gram14_checked : box13302_2_gram14.checkToFrom row13302Orientation.signs (fun _ => false) box13302_2_gram4_right = true :=
  Tree.checkToFrom_close_eq box13302_2_gram14_run (by decide +kernel)

def box13302_2_gram4 : Tree 12 := .split 0 0x0 3 4 (105053565890281) box13302_2_gram5 box13302_2_gram14
private theorem box13302_2_gram4_checked : box13302_2_gram4.checkToFrom row13302Orientation.signs (fun _ => false) box13302_2_gram0_right = true :=
  Tree.checkToFrom_split_eq box13302_2_gram4_run box13302_2_gram4_left_eq box13302_2_gram4_right_eq box13302_2_gram5_checked box13302_2_gram14_checked

def box13302_2_gram0 : Tree 12 := .split 14 0x605221303210506260522130321050626052213032105062428561a4 3 10 (-110324860391599) box13302_2_gram1 box13302_2_gram4
private theorem box13302_2_gram0_checked : box13302_2_gram0.checkToFrom row13302Orientation.signs (fun _ => false) box13302_2_start = true :=
  Tree.checkToFrom_split_eq box13302_2_gram0_run box13302_2_gram0_left_eq box13302_2_gram0_right_eq box13302_2_gram1_checked box13302_2_gram4_checked

def box13302_2 : CoherenceTree 12 := .box box13302_2_gram0

theorem box13302_2_checked : box13302_2.withAngles row13302Pattern row13302Orientation.signs row13302Cuts
    (fun _ _ => false) (204526754952379, 204896190859312) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row13302Pattern) (s := row13302Orientation.signs) (cuts := row13302Cuts)
    (finish := (fun _ _ => false)) (b := (204526754952379, 204896190859312)) (t := box13302_2_gram0)
    box13302_2_start_eq box13302_2_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
