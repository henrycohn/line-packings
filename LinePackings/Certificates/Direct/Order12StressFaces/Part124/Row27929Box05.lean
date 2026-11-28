module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part124.Row27929Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part124.Row27929Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27929 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27929_5_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27929Pattern row27929Cuts (206004498580110, 206373934487043)))).map Grid.toRows)
private def box27929_5_start : Option (Grid 12) := box27929_5_startRows.map Grid.ofRows
private theorem box27929_5_start_eq : (some (angleStart row27929Pattern row27929Cuts (206004498580110, 206373934487043))) = box27929_5_start := by decide +kernel

private def box27929_5_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_5_start.bind (run row27929Orientation.signs 3 0x7563b6537092))).map Grid.toRows)
private def box27929_5_gram0_run0 : Option (Grid 12) := box27929_5_gram0_run0Rows.map Grid.ofRows
private theorem box27929_5_gram0_run0_eq : (box27929_5_start.bind (run row27929Orientation.signs 3 0x7563b6537092)) = box27929_5_gram0_run0 := by decide +kernel

private theorem box27929_5_gram0_run : box27929_5_start.bind (run row27929Orientation.signs 3 0x7563b6537092) = box27929_5_gram0_run0 :=
  box27929_5_gram0_run0_eq

private def box27929_5_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27929Orientation.signs box27929_5_gram0_run0 0 0 3 7 (115447380884958) false).map Grid.toRows)
private def box27929_5_gram0_left : Option (Grid 12) := box27929_5_gram0_leftRows.map Grid.ofRows
private theorem box27929_5_gram0_left_eq : splitChild? row27929Orientation.signs box27929_5_gram0_run0 0 0 3 7 (115447380884958) false = box27929_5_gram0_left := by decide +kernel

private def box27929_5_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27929Orientation.signs box27929_5_gram0_run0 0 0 3 7 (115447380884958) true).map Grid.toRows)
private def box27929_5_gram0_right : Option (Grid 12) := box27929_5_gram0_rightRows.map Grid.ofRows
private theorem box27929_5_gram0_right_eq : splitChild? row27929Orientation.signs box27929_5_gram0_run0 0 0 3 7 (115447380884958) true = box27929_5_gram0_right := by decide +kernel

private def box27929_5_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_5_gram0_left.bind (run row27929Orientation.signs 3 0x54a885b775b3))).map Grid.toRows)
private def box27929_5_gram1_run0 : Option (Grid 12) := box27929_5_gram1_run0Rows.map Grid.ofRows
private theorem box27929_5_gram1_run0_eq : (box27929_5_gram0_left.bind (run row27929Orientation.signs 3 0x54a885b775b3)) = box27929_5_gram1_run0 := by decide +kernel

private theorem box27929_5_gram1_run : box27929_5_gram0_left.bind (run row27929Orientation.signs 3 0x54a885b775b3) = box27929_5_gram1_run0 :=
  box27929_5_gram1_run0_eq

private def box27929_5_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27929Orientation.signs box27929_5_gram1_run0 0 0 0 7 (74161304470273) false).map Grid.toRows)
private def box27929_5_gram1_left : Option (Grid 12) := box27929_5_gram1_leftRows.map Grid.ofRows
private theorem box27929_5_gram1_left_eq : splitChild? row27929Orientation.signs box27929_5_gram1_run0 0 0 0 7 (74161304470273) false = box27929_5_gram1_left := by decide +kernel

private def box27929_5_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27929Orientation.signs box27929_5_gram1_run0 0 0 0 7 (74161304470273) true).map Grid.toRows)
private def box27929_5_gram1_right : Option (Grid 12) := box27929_5_gram1_rightRows.map Grid.ofRows
private theorem box27929_5_gram1_right_eq : splitChild? row27929Orientation.signs box27929_5_gram1_run0 0 0 0 7 (74161304470273) true = box27929_5_gram1_right := by decide +kernel

private def box27929_5_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_5_gram1_left.bind (run row27929Orientation.signs 23 0x64a994a6769464a994a652b3321064a994a62130321064a994a62130321064a994a6213064a994a664a994703270))).map Grid.toRows)
private def box27929_5_gram2_run0 : Option (Grid 12) := box27929_5_gram2_run0Rows.map Grid.ofRows
private theorem box27929_5_gram2_run0_eq : (box27929_5_gram1_left.bind (run row27929Orientation.signs 23 0x64a994a6769464a994a652b3321064a994a62130321064a994a62130321064a994a6213064a994a664a994703270)) = box27929_5_gram2_run0 := by decide +kernel

private theorem box27929_5_gram2_run : box27929_5_gram1_left.bind (run row27929Orientation.signs 23 0x64a994a6769464a994a652b3321064a994a62130321064a994a62130321064a994a6213064a994a664a994703270) = box27929_5_gram2_run0 :=
  box27929_5_gram2_run0_eq

private def box27929_5_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27929Orientation.signs box27929_5_gram2_run0 0 0 3 7 (69984104083915) false).map Grid.toRows)
private def box27929_5_gram2_left : Option (Grid 12) := box27929_5_gram2_leftRows.map Grid.ofRows
private theorem box27929_5_gram2_left_eq : splitChild? row27929Orientation.signs box27929_5_gram2_run0 0 0 3 7 (69984104083915) false = box27929_5_gram2_left := by decide +kernel

private def box27929_5_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27929Orientation.signs box27929_5_gram2_run0 0 0 3 7 (69984104083915) true).map Grid.toRows)
private def box27929_5_gram2_right : Option (Grid 12) := box27929_5_gram2_rightRows.map Grid.ofRows
private theorem box27929_5_gram2_right_eq : splitChild? row27929Orientation.signs box27929_5_gram2_run0 0 0 3 7 (69984104083915) true = box27929_5_gram2_right := by decide +kernel

private def box27929_5_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_5_gram2_left.bind (run row27929Orientation.signs 8 0x321021656174715476b3547175417130))).map Grid.toRows)
private def box27929_5_gram3_run0 : Option (Grid 12) := box27929_5_gram3_run0Rows.map Grid.ofRows
private theorem box27929_5_gram3_run0_eq : (box27929_5_gram2_left.bind (run row27929Orientation.signs 8 0x321021656174715476b3547175417130)) = box27929_5_gram3_run0 := by decide +kernel

private theorem box27929_5_gram3_run : box27929_5_gram2_left.bind (run row27929Orientation.signs 8 0x321021656174715476b3547175417130) = box27929_5_gram3_run0 :=
  box27929_5_gram3_run0_eq

def box27929_5_gram3 : Tree 12 := .close 8 0x321021656174715476b3547175417130
private theorem box27929_5_gram3_checked : box27929_5_gram3.checkToFrom row27929Orientation.signs (fun _ => false) box27929_5_gram2_left = true :=
  Tree.checkToFrom_close_eq box27929_5_gram3_run (by decide +kernel)

private def box27929_5_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_5_gram2_right.bind (run row27929Orientation.signs 16 0x705171207510716476b375b35073b653763261327032532171302130b3873270))).map Grid.toRows)
private def box27929_5_gram4_run0 : Option (Grid 12) := box27929_5_gram4_run0Rows.map Grid.ofRows
private theorem box27929_5_gram4_run0_eq : (box27929_5_gram2_right.bind (run row27929Orientation.signs 16 0x705171207510716476b375b35073b653763261327032532171302130b3873270)) = box27929_5_gram4_run0 := by decide +kernel

private theorem box27929_5_gram4_run : box27929_5_gram2_right.bind (run row27929Orientation.signs 16 0x705171207510716476b375b35073b653763261327032532171302130b3873270) = box27929_5_gram4_run0 :=
  box27929_5_gram4_run0_eq

def box27929_5_gram4 : Tree 12 := .close 16 0x705171207510716476b375b35073b653763261327032532171302130b3873270
private theorem box27929_5_gram4_checked : box27929_5_gram4.checkToFrom row27929Orientation.signs (fun _ => false) box27929_5_gram2_right = true :=
  Tree.checkToFrom_close_eq box27929_5_gram4_run (by decide +kernel)

def box27929_5_gram2 : Tree 12 := .split 23 0x64a994a6769464a994a652b3321064a994a62130321064a994a62130321064a994a6213064a994a664a994703270 3 7 (69984104083915) box27929_5_gram3 box27929_5_gram4
private theorem box27929_5_gram2_checked : box27929_5_gram2.checkToFrom row27929Orientation.signs (fun _ => false) box27929_5_gram1_left = true :=
  Tree.checkToFrom_split_eq box27929_5_gram2_run box27929_5_gram2_left_eq box27929_5_gram2_right_eq box27929_5_gram3_checked box27929_5_gram4_checked

private theorem box27929_5_gram5_run : box27929_5_gram1_right.bind (run row27929Orientation.signs 0 0x0) = box27929_5_gram1_right :=
  run_from_zero row27929Orientation.signs 0 box27929_5_gram1_right

private def box27929_5_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27929Orientation.signs box27929_5_gram1_right 0 0 3 7 (69984104083915) false).map Grid.toRows)
private def box27929_5_gram5_left : Option (Grid 12) := box27929_5_gram5_leftRows.map Grid.ofRows
private theorem box27929_5_gram5_left_eq : splitChild? row27929Orientation.signs box27929_5_gram1_right 0 0 3 7 (69984104083915) false = box27929_5_gram5_left := by decide +kernel

private def box27929_5_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27929Orientation.signs box27929_5_gram1_right 0 0 3 7 (69984104083915) true).map Grid.toRows)
private def box27929_5_gram5_right : Option (Grid 12) := box27929_5_gram5_rightRows.map Grid.ofRows
private theorem box27929_5_gram5_right_eq : splitChild? row27929Orientation.signs box27929_5_gram1_right 0 0 3 7 (69984104083915) true = box27929_5_gram5_right := by decide +kernel

private def box27929_5_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_5_gram5_left.bind (run row27929Orientation.signs 9 0x213054a885b73297917576b375b386739573))).map Grid.toRows)
private def box27929_5_gram6_run0 : Option (Grid 12) := box27929_5_gram6_run0Rows.map Grid.ofRows
private theorem box27929_5_gram6_run0_eq : (box27929_5_gram5_left.bind (run row27929Orientation.signs 9 0x213054a885b73297917576b375b386739573)) = box27929_5_gram6_run0 := by decide +kernel

private theorem box27929_5_gram6_run : box27929_5_gram5_left.bind (run row27929Orientation.signs 9 0x213054a885b73297917576b375b386739573) = box27929_5_gram6_run0 :=
  box27929_5_gram6_run0_eq

private def box27929_5_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27929Orientation.signs box27929_5_gram6_run0 0 0 0 7 (100320907865853) false).map Grid.toRows)
private def box27929_5_gram6_left : Option (Grid 12) := box27929_5_gram6_leftRows.map Grid.ofRows
private theorem box27929_5_gram6_left_eq : splitChild? row27929Orientation.signs box27929_5_gram6_run0 0 0 0 7 (100320907865853) false = box27929_5_gram6_left := by decide +kernel

private def box27929_5_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27929Orientation.signs box27929_5_gram6_run0 0 0 0 7 (100320907865853) true).map Grid.toRows)
private def box27929_5_gram6_right : Option (Grid 12) := box27929_5_gram6_rightRows.map Grid.ofRows
private theorem box27929_5_gram6_right_eq : splitChild? row27929Orientation.signs box27929_5_gram6_run0 0 0 0 7 (100320907865853) true = box27929_5_gram6_right := by decide +kernel

private def box27929_5_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_5_gram6_left.bind (run row27929Orientation.signs 10 0xa875a7545471754154a885b77154547175417130))).map Grid.toRows)
private def box27929_5_gram7_run0 : Option (Grid 12) := box27929_5_gram7_run0Rows.map Grid.ofRows
private theorem box27929_5_gram7_run0_eq : (box27929_5_gram6_left.bind (run row27929Orientation.signs 10 0xa875a7545471754154a885b77154547175417130)) = box27929_5_gram7_run0 := by decide +kernel

private theorem box27929_5_gram7_run : box27929_5_gram6_left.bind (run row27929Orientation.signs 10 0xa875a7545471754154a885b77154547175417130) = box27929_5_gram7_run0 :=
  box27929_5_gram7_run0_eq

def box27929_5_gram7 : Tree 12 := .close 10 0xa875a7545471754154a885b77154547175417130
private theorem box27929_5_gram7_checked : box27929_5_gram7.checkToFrom row27929Orientation.signs (fun _ => false) box27929_5_gram6_left = true :=
  Tree.checkToFrom_close_eq box27929_5_gram7_run (by decide +kernel)

private def box27929_5_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_5_gram6_right.bind (run row27929Orientation.signs 24 0x81a661b5a1748693b6737632b1327190219063703270736076309130a79676b3b273607390726072b632763291323270))).map Grid.toRows)
private def box27929_5_gram8_run0 : Option (Grid 12) := box27929_5_gram8_run0Rows.map Grid.ofRows
private theorem box27929_5_gram8_run0_eq : (box27929_5_gram6_right.bind (run row27929Orientation.signs 24 0x81a661b5a1748693b6737632b1327190219063703270736076309130a79676b3b273607390726072b632763291323270)) = box27929_5_gram8_run0 := by decide +kernel

private theorem box27929_5_gram8_run : box27929_5_gram6_right.bind (run row27929Orientation.signs 24 0x81a661b5a1748693b6737632b1327190219063703270736076309130a79676b3b273607390726072b632763291323270) = box27929_5_gram8_run0 :=
  box27929_5_gram8_run0_eq

def box27929_5_gram8 : Tree 12 := .close 24 0x81a661b5a1748693b6737632b1327190219063703270736076309130a79676b3b273607390726072b632763291323270
private theorem box27929_5_gram8_checked : box27929_5_gram8.checkToFrom row27929Orientation.signs (fun _ => false) box27929_5_gram6_right = true :=
  Tree.checkToFrom_close_eq box27929_5_gram8_run (by decide +kernel)

def box27929_5_gram6 : Tree 12 := .split 9 0x213054a885b73297917576b375b386739573 0 7 (100320907865853) box27929_5_gram7 box27929_5_gram8
private theorem box27929_5_gram6_checked : box27929_5_gram6.checkToFrom row27929Orientation.signs (fun _ => false) box27929_5_gram5_left = true :=
  Tree.checkToFrom_split_eq box27929_5_gram6_run box27929_5_gram6_left_eq box27929_5_gram6_right_eq box27929_5_gram7_checked box27929_5_gram8_checked

private def box27929_5_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_5_gram5_right.bind (run row27929Orientation.signs 11 0x32108293213032102130321021303297b38797833270))).map Grid.toRows)
private def box27929_5_gram9_run0 : Option (Grid 12) := box27929_5_gram9_run0Rows.map Grid.ofRows
private theorem box27929_5_gram9_run0_eq : (box27929_5_gram5_right.bind (run row27929Orientation.signs 11 0x32108293213032102130321021303297b38797833270)) = box27929_5_gram9_run0 := by decide +kernel

private theorem box27929_5_gram9_run : box27929_5_gram5_right.bind (run row27929Orientation.signs 11 0x32108293213032102130321021303297b38797833270) = box27929_5_gram9_run0 :=
  box27929_5_gram9_run0_eq

private def box27929_5_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27929Orientation.signs box27929_5_gram9_run0 0 0 3 7 (92715742484436) false).map Grid.toRows)
private def box27929_5_gram9_left : Option (Grid 12) := box27929_5_gram9_leftRows.map Grid.ofRows
private theorem box27929_5_gram9_left_eq : splitChild? row27929Orientation.signs box27929_5_gram9_run0 0 0 3 7 (92715742484436) false = box27929_5_gram9_left := by decide +kernel

private def box27929_5_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27929Orientation.signs box27929_5_gram9_run0 0 0 3 7 (92715742484436) true).map Grid.toRows)
private def box27929_5_gram9_right : Option (Grid 12) := box27929_5_gram9_rightRows.map Grid.ofRows
private theorem box27929_5_gram9_right_eq : splitChild? row27929Orientation.signs box27929_5_gram9_run0 0 0 3 7 (92715742484436) true = box27929_5_gram9_right := by decide +kernel

private def box27929_5_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_5_gram9_left.bind (run row27929Orientation.signs 5 0x70937092907297839073))).map Grid.toRows)
private def box27929_5_gram10_run0 : Option (Grid 12) := box27929_5_gram10_run0Rows.map Grid.ofRows
private theorem box27929_5_gram10_run0_eq : (box27929_5_gram9_left.bind (run row27929Orientation.signs 5 0x70937092907297839073)) = box27929_5_gram10_run0 := by decide +kernel

private theorem box27929_5_gram10_run : box27929_5_gram9_left.bind (run row27929Orientation.signs 5 0x70937092907297839073) = box27929_5_gram10_run0 :=
  box27929_5_gram10_run0_eq

def box27929_5_gram10 : Tree 12 := .close 5 0x70937092907297839073
private theorem box27929_5_gram10_checked : box27929_5_gram10.checkToFrom row27929Orientation.signs (fun _ => false) box27929_5_gram9_left = true :=
  Tree.checkToFrom_close_eq box27929_5_gram10_run (by decide +kernel)

private def box27929_5_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_5_gram9_right.bind (run row27929Orientation.signs 9 0xb532523121303297b387b28752b397838273))).map Grid.toRows)
private def box27929_5_gram11_run0 : Option (Grid 12) := box27929_5_gram11_run0Rows.map Grid.ofRows
private theorem box27929_5_gram11_run0_eq : (box27929_5_gram9_right.bind (run row27929Orientation.signs 9 0xb532523121303297b387b28752b397838273)) = box27929_5_gram11_run0 := by decide +kernel

private theorem box27929_5_gram11_run : box27929_5_gram9_right.bind (run row27929Orientation.signs 9 0xb532523121303297b387b28752b397838273) = box27929_5_gram11_run0 :=
  box27929_5_gram11_run0_eq

def box27929_5_gram11 : Tree 12 := .close 9 0xb532523121303297b387b28752b397838273
private theorem box27929_5_gram11_checked : box27929_5_gram11.checkToFrom row27929Orientation.signs (fun _ => false) box27929_5_gram9_right = true :=
  Tree.checkToFrom_close_eq box27929_5_gram11_run (by decide +kernel)

def box27929_5_gram9 : Tree 12 := .split 11 0x32108293213032102130321021303297b38797833270 3 7 (92715742484436) box27929_5_gram10 box27929_5_gram11
private theorem box27929_5_gram9_checked : box27929_5_gram9.checkToFrom row27929Orientation.signs (fun _ => false) box27929_5_gram5_right = true :=
  Tree.checkToFrom_split_eq box27929_5_gram9_run box27929_5_gram9_left_eq box27929_5_gram9_right_eq box27929_5_gram10_checked box27929_5_gram11_checked

def box27929_5_gram5 : Tree 12 := .split 0 0x0 3 7 (69984104083915) box27929_5_gram6 box27929_5_gram9
private theorem box27929_5_gram5_checked : box27929_5_gram5.checkToFrom row27929Orientation.signs (fun _ => false) box27929_5_gram1_right = true :=
  Tree.checkToFrom_split_eq box27929_5_gram5_run box27929_5_gram5_left_eq box27929_5_gram5_right_eq box27929_5_gram6_checked box27929_5_gram9_checked

def box27929_5_gram1 : Tree 12 := .split 3 0x54a885b775b3 0 7 (74161304470273) box27929_5_gram2 box27929_5_gram5
private theorem box27929_5_gram1_checked : box27929_5_gram1.checkToFrom row27929Orientation.signs (fun _ => false) box27929_5_gram0_left = true :=
  Tree.checkToFrom_split_eq box27929_5_gram1_run box27929_5_gram1_left_eq box27929_5_gram1_right_eq box27929_5_gram2_checked box27929_5_gram5_checked

private theorem box27929_5_gram12_run : box27929_5_gram0_right.bind (run row27929Orientation.signs 0 0x0) = box27929_5_gram0_right :=
  run_from_zero row27929Orientation.signs 0 box27929_5_gram0_right

private def box27929_5_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27929Orientation.signs box27929_5_gram0_right 0 0 0 7 (79774291090373) false).map Grid.toRows)
private def box27929_5_gram12_left : Option (Grid 12) := box27929_5_gram12_leftRows.map Grid.ofRows
private theorem box27929_5_gram12_left_eq : splitChild? row27929Orientation.signs box27929_5_gram0_right 0 0 0 7 (79774291090373) false = box27929_5_gram12_left := by decide +kernel

private def box27929_5_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27929Orientation.signs box27929_5_gram0_right 0 0 0 7 (79774291090373) true).map Grid.toRows)
private def box27929_5_gram12_right : Option (Grid 12) := box27929_5_gram12_rightRows.map Grid.ofRows
private theorem box27929_5_gram12_right_eq : splitChild? row27929Orientation.signs box27929_5_gram0_right 0 0 0 7 (79774291090373) true = box27929_5_gram12_right := by decide +kernel

private def box27929_5_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_5_gram12_left.bind (run row27929Orientation.signs 2 0x31203270))).map Grid.toRows)
private def box27929_5_gram13_run0 : Option (Grid 12) := box27929_5_gram13_run0Rows.map Grid.ofRows
private theorem box27929_5_gram13_run0_eq : (box27929_5_gram12_left.bind (run row27929Orientation.signs 2 0x31203270)) = box27929_5_gram13_run0 := by decide +kernel

private theorem box27929_5_gram13_run : box27929_5_gram12_left.bind (run row27929Orientation.signs 2 0x31203270) = box27929_5_gram13_run0 :=
  box27929_5_gram13_run0_eq

def box27929_5_gram13 : Tree 12 := .close 2 0x31203270
private theorem box27929_5_gram13_checked : box27929_5_gram13.checkToFrom row27929Orientation.signs (fun _ => false) box27929_5_gram12_left = true :=
  Tree.checkToFrom_close_eq box27929_5_gram13_run (by decide +kernel)

private def box27929_5_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_5_gram12_right.bind (run row27929Orientation.signs 10 0x321052b321303210213032102130321021303270))).map Grid.toRows)
private def box27929_5_gram14_run0 : Option (Grid 12) := box27929_5_gram14_run0Rows.map Grid.ofRows
private theorem box27929_5_gram14_run0_eq : (box27929_5_gram12_right.bind (run row27929Orientation.signs 10 0x321052b321303210213032102130321021303270)) = box27929_5_gram14_run0 := by decide +kernel

private theorem box27929_5_gram14_run : box27929_5_gram12_right.bind (run row27929Orientation.signs 10 0x321052b321303210213032102130321021303270) = box27929_5_gram14_run0 :=
  box27929_5_gram14_run0_eq

private def box27929_5_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27929Orientation.signs box27929_5_gram14_run0 0 0 3 7 (152113257845808) false).map Grid.toRows)
private def box27929_5_gram14_left : Option (Grid 12) := box27929_5_gram14_leftRows.map Grid.ofRows
private theorem box27929_5_gram14_left_eq : splitChild? row27929Orientation.signs box27929_5_gram14_run0 0 0 3 7 (152113257845808) false = box27929_5_gram14_left := by decide +kernel

private def box27929_5_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27929Orientation.signs box27929_5_gram14_run0 0 0 3 7 (152113257845808) true).map Grid.toRows)
private def box27929_5_gram14_right : Option (Grid 12) := box27929_5_gram14_rightRows.map Grid.ofRows
private theorem box27929_5_gram14_right_eq : splitChild? row27929Orientation.signs box27929_5_gram14_run0 0 0 3 7 (152113257845808) true = box27929_5_gram14_right := by decide +kernel

private def box27929_5_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_5_gram14_left.bind (run row27929Orientation.signs 11 0x82b7b28782938273b2535231532121303297b3879783))).map Grid.toRows)
private def box27929_5_gram15_run0 : Option (Grid 12) := box27929_5_gram15_run0Rows.map Grid.ofRows
private theorem box27929_5_gram15_run0_eq : (box27929_5_gram14_left.bind (run row27929Orientation.signs 11 0x82b7b28782938273b2535231532121303297b3879783)) = box27929_5_gram15_run0 := by decide +kernel

private theorem box27929_5_gram15_run : box27929_5_gram14_left.bind (run row27929Orientation.signs 11 0x82b7b28782938273b2535231532121303297b3879783) = box27929_5_gram15_run0 :=
  box27929_5_gram15_run0_eq

def box27929_5_gram15 : Tree 12 := .close 11 0x82b7b28782938273b2535231532121303297b3879783
private theorem box27929_5_gram15_checked : box27929_5_gram15.checkToFrom row27929Orientation.signs (fun _ => false) box27929_5_gram14_left = true :=
  Tree.checkToFrom_close_eq box27929_5_gram15_run (by decide +kernel)

private def box27929_5_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_5_gram14_right.bind (run row27929Orientation.signs 3 0x328782933271))).map Grid.toRows)
private def box27929_5_gram16_run0 : Option (Grid 12) := box27929_5_gram16_run0Rows.map Grid.ofRows
private theorem box27929_5_gram16_run0_eq : (box27929_5_gram14_right.bind (run row27929Orientation.signs 3 0x328782933271)) = box27929_5_gram16_run0 := by decide +kernel

private theorem box27929_5_gram16_run : box27929_5_gram14_right.bind (run row27929Orientation.signs 3 0x328782933271) = box27929_5_gram16_run0 :=
  box27929_5_gram16_run0_eq

def box27929_5_gram16 : Tree 12 := .close 3 0x328782933271
private theorem box27929_5_gram16_checked : box27929_5_gram16.checkToFrom row27929Orientation.signs (fun _ => false) box27929_5_gram14_right = true :=
  Tree.checkToFrom_close_eq box27929_5_gram16_run (by decide +kernel)

def box27929_5_gram14 : Tree 12 := .split 10 0x321052b321303210213032102130321021303270 3 7 (152113257845808) box27929_5_gram15 box27929_5_gram16
private theorem box27929_5_gram14_checked : box27929_5_gram14.checkToFrom row27929Orientation.signs (fun _ => false) box27929_5_gram12_right = true :=
  Tree.checkToFrom_split_eq box27929_5_gram14_run box27929_5_gram14_left_eq box27929_5_gram14_right_eq box27929_5_gram15_checked box27929_5_gram16_checked

def box27929_5_gram12 : Tree 12 := .split 0 0x0 0 7 (79774291090373) box27929_5_gram13 box27929_5_gram14
private theorem box27929_5_gram12_checked : box27929_5_gram12.checkToFrom row27929Orientation.signs (fun _ => false) box27929_5_gram0_right = true :=
  Tree.checkToFrom_split_eq box27929_5_gram12_run box27929_5_gram12_left_eq box27929_5_gram12_right_eq box27929_5_gram13_checked box27929_5_gram14_checked

def box27929_5_gram0 : Tree 12 := .split 3 0x7563b6537092 3 7 (115447380884958) box27929_5_gram1 box27929_5_gram12
private theorem box27929_5_gram0_checked : box27929_5_gram0.checkToFrom row27929Orientation.signs (fun _ => false) box27929_5_start = true :=
  Tree.checkToFrom_split_eq box27929_5_gram0_run box27929_5_gram0_left_eq box27929_5_gram0_right_eq box27929_5_gram1_checked box27929_5_gram12_checked

def box27929_5 : CoherenceTree 12 := .box box27929_5_gram0

theorem box27929_5_checked : box27929_5.withAngles row27929Pattern row27929Orientation.signs row27929Cuts
    (fun _ _ => false) (206004498580110, 206373934487043) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27929Pattern) (s := row27929Orientation.signs) (cuts := row27929Cuts)
    (finish := (fun _ _ => false)) (b := (206004498580110, 206373934487043)) (t := box27929_5_gram0)
    box27929_5_start_eq box27929_5_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
