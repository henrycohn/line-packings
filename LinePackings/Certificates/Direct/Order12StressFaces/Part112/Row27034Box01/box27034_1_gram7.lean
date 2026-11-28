module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27034Box01.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27034Box01.Bounds

/-! # Gram checks for row 27034 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27034_1_gram7_run : box27034_1_gram1_right.bind (run row27034Orientation.signs 0 0x0) = box27034_1_gram1_right :=
  run_from_zero row27034Orientation.signs 0 box27034_1_gram1_right

private def box27034_1_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram1_right 0 0 4 6 (-109603744591010) false).map Grid.toRows)
private def box27034_1_gram7_left : Option (Grid 12) := box27034_1_gram7_leftRows.map Grid.ofRows
private theorem box27034_1_gram7_left_eq : splitChild? row27034Orientation.signs box27034_1_gram1_right 0 0 4 6 (-109603744591010) false = box27034_1_gram7_left := by decide +kernel

private def box27034_1_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram1_right 0 0 4 6 (-109603744591010) true).map Grid.toRows)
private def box27034_1_gram7_right : Option (Grid 12) := box27034_1_gram7_rightRows.map Grid.ofRows
private theorem box27034_1_gram7_right_eq : splitChild? row27034Orientation.signs box27034_1_gram1_right 0 0 4 6 (-109603744591010) true = box27034_1_gram7_right := by decide +kernel

private def box27034_1_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_1_gram7_left.bind (run row27034Orientation.signs 1 0xb496))).map Grid.toRows)
private def box27034_1_gram8_run0 : Option (Grid 12) := box27034_1_gram8_run0Rows.map Grid.ofRows
private theorem box27034_1_gram8_run0_eq : (box27034_1_gram7_left.bind (run row27034Orientation.signs 1 0xb496)) = box27034_1_gram8_run0 := by decide +kernel

private theorem box27034_1_gram8_run : box27034_1_gram7_left.bind (run row27034Orientation.signs 1 0xb496) = box27034_1_gram8_run0 :=
  box27034_1_gram8_run0_eq

private def box27034_1_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram8_run0 0 0 0 6 (83633224128178) false).map Grid.toRows)
private def box27034_1_gram8_left : Option (Grid 12) := box27034_1_gram8_leftRows.map Grid.ofRows
private theorem box27034_1_gram8_left_eq : splitChild? row27034Orientation.signs box27034_1_gram8_run0 0 0 0 6 (83633224128178) false = box27034_1_gram8_left := by decide +kernel

private def box27034_1_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram8_run0 0 0 0 6 (83633224128178) true).map Grid.toRows)
private def box27034_1_gram8_right : Option (Grid 12) := box27034_1_gram8_rightRows.map Grid.ofRows
private theorem box27034_1_gram8_right_eq : splitChild? row27034Orientation.signs box27034_1_gram8_run0 0 0 0 6 (83633224128178) true = box27034_1_gram8_right := by decide +kernel

private def box27034_1_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_1_gram8_left.bind (run row27034Orientation.signs 2 0x90626140))).map Grid.toRows)
private def box27034_1_gram9_run0 : Option (Grid 12) := box27034_1_gram9_run0Rows.map Grid.ofRows
private theorem box27034_1_gram9_run0_eq : (box27034_1_gram8_left.bind (run row27034Orientation.signs 2 0x90626140)) = box27034_1_gram9_run0 := by decide +kernel

private theorem box27034_1_gram9_run : box27034_1_gram8_left.bind (run row27034Orientation.signs 2 0x90626140) = box27034_1_gram9_run0 :=
  box27034_1_gram9_run0_eq

private def box27034_1_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram9_run0 0 0 0 11 (-34419596384150) false).map Grid.toRows)
private def box27034_1_gram9_left : Option (Grid 12) := box27034_1_gram9_leftRows.map Grid.ofRows
private theorem box27034_1_gram9_left_eq : splitChild? row27034Orientation.signs box27034_1_gram9_run0 0 0 0 11 (-34419596384150) false = box27034_1_gram9_left := by decide +kernel

private def box27034_1_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram9_run0 0 0 0 11 (-34419596384150) true).map Grid.toRows)
private def box27034_1_gram9_right : Option (Grid 12) := box27034_1_gram9_rightRows.map Grid.ofRows
private theorem box27034_1_gram9_right_eq : splitChild? row27034Orientation.signs box27034_1_gram9_run0 0 0 0 11 (-34419596384150) true = box27034_1_gram9_right := by decide +kernel

private def box27034_1_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_1_gram9_left.bind (run row27034Orientation.signs 3 0x631061b0b410))).map Grid.toRows)
private def box27034_1_gram10_run0 : Option (Grid 12) := box27034_1_gram10_run0Rows.map Grid.ofRows
private theorem box27034_1_gram10_run0_eq : (box27034_1_gram9_left.bind (run row27034Orientation.signs 3 0x631061b0b410)) = box27034_1_gram10_run0 := by decide +kernel

private theorem box27034_1_gram10_run : box27034_1_gram9_left.bind (run row27034Orientation.signs 3 0x631061b0b410) = box27034_1_gram10_run0 :=
  box27034_1_gram10_run0_eq

private def box27034_1_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram10_run0 0 0 4 6 (-157065249771695) false).map Grid.toRows)
private def box27034_1_gram10_left : Option (Grid 12) := box27034_1_gram10_leftRows.map Grid.ofRows
private theorem box27034_1_gram10_left_eq : splitChild? row27034Orientation.signs box27034_1_gram10_run0 0 0 4 6 (-157065249771695) false = box27034_1_gram10_left := by decide +kernel

private def box27034_1_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram10_run0 0 0 4 6 (-157065249771695) true).map Grid.toRows)
private def box27034_1_gram10_right : Option (Grid 12) := box27034_1_gram10_rightRows.map Grid.ofRows
private theorem box27034_1_gram10_right_eq : splitChild? row27034Orientation.signs box27034_1_gram10_run0 0 0 4 6 (-157065249771695) true = box27034_1_gram10_right := by decide +kernel

private def box27034_1_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_1_gram10_left.bind (run row27034Orientation.signs 31 0xb084804384b0b490b960b94090b4b084b9649083b4808430b41098b480b4b084b964843080b4b480843080b4843080b484b3b340b3109364b140b4966394))).map Grid.toRows)
private def box27034_1_gram11_run0 : Option (Grid 12) := box27034_1_gram11_run0Rows.map Grid.ofRows
private theorem box27034_1_gram11_run0_eq : (box27034_1_gram10_left.bind (run row27034Orientation.signs 31 0xb084804384b0b490b960b94090b4b084b9649083b4808430b41098b480b4b084b964843080b4b480843080b4843080b484b3b340b3109364b140b4966394)) = box27034_1_gram11_run0 := by decide +kernel

private theorem box27034_1_gram11_run : box27034_1_gram10_left.bind (run row27034Orientation.signs 31 0xb084804384b0b490b960b94090b4b084b9649083b4808430b41098b480b4b084b964843080b4b480843080b4843080b484b3b340b3109364b140b4966394) = box27034_1_gram11_run0 :=
  box27034_1_gram11_run0_eq

def box27034_1_gram11 : Tree 12 := .close 31 0xb084804384b0b490b960b94090b4b084b9649083b4808430b41098b480b4b084b964843080b4b480843080b4843080b484b3b340b3109364b140b4966394
private theorem box27034_1_gram11_checked : box27034_1_gram11.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram10_left = true :=
  Tree.checkToFrom_close_eq box27034_1_gram11_run (by decide +kernel)

private def box27034_1_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_1_gram10_right.bind (run row27034Orientation.signs 3 0x90439364b460))).map Grid.toRows)
private def box27034_1_gram12_run0 : Option (Grid 12) := box27034_1_gram12_run0Rows.map Grid.ofRows
private theorem box27034_1_gram12_run0_eq : (box27034_1_gram10_right.bind (run row27034Orientation.signs 3 0x90439364b460)) = box27034_1_gram12_run0 := by decide +kernel

private theorem box27034_1_gram12_run : box27034_1_gram10_right.bind (run row27034Orientation.signs 3 0x90439364b460) = box27034_1_gram12_run0 :=
  box27034_1_gram12_run0_eq

private def box27034_1_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram12_run0 0 0 0 6 (49156979178909) false).map Grid.toRows)
private def box27034_1_gram12_left : Option (Grid 12) := box27034_1_gram12_leftRows.map Grid.ofRows
private theorem box27034_1_gram12_left_eq : splitChild? row27034Orientation.signs box27034_1_gram12_run0 0 0 0 6 (49156979178909) false = box27034_1_gram12_left := by decide +kernel

private def box27034_1_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram12_run0 0 0 0 6 (49156979178909) true).map Grid.toRows)
private def box27034_1_gram12_right : Option (Grid 12) := box27034_1_gram12_rightRows.map Grid.ofRows
private theorem box27034_1_gram12_right_eq : splitChild? row27034Orientation.signs box27034_1_gram12_run0 0 0 0 6 (49156979178909) true = box27034_1_gram12_right := by decide +kernel

private def box27034_1_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_1_gram12_left.bind (run row27034Orientation.signs 6 0xb496b940b496b9409062b460))).map Grid.toRows)
private def box27034_1_gram13_run0 : Option (Grid 12) := box27034_1_gram13_run0Rows.map Grid.ofRows
private theorem box27034_1_gram13_run0_eq : (box27034_1_gram12_left.bind (run row27034Orientation.signs 6 0xb496b940b496b9409062b460)) = box27034_1_gram13_run0 := by decide +kernel

private theorem box27034_1_gram13_run : box27034_1_gram12_left.bind (run row27034Orientation.signs 6 0xb496b940b496b9409062b460) = box27034_1_gram13_run0 :=
  box27034_1_gram13_run0_eq

def box27034_1_gram13 : Tree 12 := .close 6 0xb496b940b496b9409062b460
private theorem box27034_1_gram13_checked : box27034_1_gram13.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram12_left = true :=
  Tree.checkToFrom_close_eq box27034_1_gram13_run (by decide +kernel)

private def box27034_1_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_1_gram12_right.bind (run row27034Orientation.signs 3 0x936463406310))).map Grid.toRows)
private def box27034_1_gram14_run0 : Option (Grid 12) := box27034_1_gram14_run0Rows.map Grid.ofRows
private theorem box27034_1_gram14_run0_eq : (box27034_1_gram12_right.bind (run row27034Orientation.signs 3 0x936463406310)) = box27034_1_gram14_run0 := by decide +kernel

private theorem box27034_1_gram14_run : box27034_1_gram12_right.bind (run row27034Orientation.signs 3 0x936463406310) = box27034_1_gram14_run0 :=
  box27034_1_gram14_run0_eq

private def box27034_1_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram14_run0 0 0 0 11 (-58314231517803) false).map Grid.toRows)
private def box27034_1_gram14_left : Option (Grid 12) := box27034_1_gram14_leftRows.map Grid.ofRows
private theorem box27034_1_gram14_left_eq : splitChild? row27034Orientation.signs box27034_1_gram14_run0 0 0 0 11 (-58314231517803) false = box27034_1_gram14_left := by decide +kernel

private def box27034_1_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram14_run0 0 0 0 11 (-58314231517803) true).map Grid.toRows)
private def box27034_1_gram14_right : Option (Grid 12) := box27034_1_gram14_rightRows.map Grid.ofRows
private theorem box27034_1_gram14_right_eq : splitChild? row27034Orientation.signs box27034_1_gram14_run0 0 0 0 11 (-58314231517803) true = box27034_1_gram14_right := by decide +kernel

private def box27034_1_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_1_gram14_left.bind (run row27034Orientation.signs 7 0x40b884b3b483804184b0b460b340))).map Grid.toRows)
private def box27034_1_gram15_run0 : Option (Grid 12) := box27034_1_gram15_run0Rows.map Grid.ofRows
private theorem box27034_1_gram15_run0_eq : (box27034_1_gram14_left.bind (run row27034Orientation.signs 7 0x40b884b3b483804184b0b460b340)) = box27034_1_gram15_run0 := by decide +kernel

private theorem box27034_1_gram15_run : box27034_1_gram14_left.bind (run row27034Orientation.signs 7 0x40b884b3b483804184b0b460b340) = box27034_1_gram15_run0 :=
  box27034_1_gram15_run0_eq

def box27034_1_gram15 : Tree 12 := .close 7 0x40b884b3b483804184b0b460b340
private theorem box27034_1_gram15_checked : box27034_1_gram15.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram14_left = true :=
  Tree.checkToFrom_close_eq box27034_1_gram15_run (by decide +kernel)

private def box27034_1_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_1_gram14_right.bind (run row27034Orientation.signs 32 0x906490839843906284b064b0b480b460843092b680b4b084b964b481b140843080b4b483b340843080b4b483b340843080b4b483b340843080b4b483b340843080b4b483b340843080b484b3b483b340b483b340b4838043b34084b3b460b260b340))).map Grid.toRows)
private def box27034_1_gram16_run0 : Option (Grid 12) := box27034_1_gram16_run0Rows.map Grid.ofRows
private theorem box27034_1_gram16_run0_eq : (box27034_1_gram14_right.bind (run row27034Orientation.signs 32 0x906490839843906284b064b0b480b460843092b680b4b084b964b481b140843080b4b483b340843080b4b483b340843080b4b483b340843080b4b483b340843080b4b483b340843080b484b3b483b340b483b340b4838043b34084b3b460b260b340)) = box27034_1_gram16_run0 := by decide +kernel

private def box27034_1_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_1_gram16_run0.bind (run row27034Orientation.signs 17 0x906490839843906284b064b0b480b460843092b680b4b084b964b481b140843080b4))).map Grid.toRows)
private def box27034_1_gram16_run32 : Option (Grid 12) := box27034_1_gram16_run32Rows.map Grid.ofRows
private theorem box27034_1_gram16_run32_eq : (box27034_1_gram16_run0.bind (run row27034Orientation.signs 17 0x906490839843906284b064b0b480b460843092b680b4b084b964b481b140843080b4)) = box27034_1_gram16_run32 := by decide +kernel

private theorem box27034_1_gram16_run : box27034_1_gram14_right.bind (run row27034Orientation.signs 49 0x906490839843906284b064b0b480b460843092b680b4b084b964b481b140843080b4b483b340843080b4b483b340843080b4b483b340843080b4b483b340843080b4b483b340843080b484b3b483b340b483b340b4838043b34084b3b460b260b340) = box27034_1_gram16_run32 :=
  run_from_eq row27034Orientation.signs 32 17 0x906490839843906284b064b0b480b460843092b680b4b084b964b481b140843080b4b483b340843080b4b483b340843080b4b483b340843080b4b483b340843080b4b483b340843080b484b3b483b340b483b340b4838043b34084b3b460b260b340 box27034_1_gram16_run0_eq (box27034_1_gram16_run32_eq)

def box27034_1_gram16 : Tree 12 := .close 49 0x906490839843906284b064b0b480b460843092b680b4b084b964b481b140843080b4b483b340843080b4b483b340843080b4b483b340843080b4b483b340843080b4b483b340843080b484b3b483b340b483b340b4838043b34084b3b460b260b340
private theorem box27034_1_gram16_checked : box27034_1_gram16.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram14_right = true :=
  Tree.checkToFrom_close_eq box27034_1_gram16_run (by decide +kernel)

def box27034_1_gram14 : Tree 12 := .split 3 0x936463406310 0 11 (-58314231517803) box27034_1_gram15 box27034_1_gram16
private theorem box27034_1_gram14_checked : box27034_1_gram14.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram12_right = true :=
  Tree.checkToFrom_split_eq box27034_1_gram14_run box27034_1_gram14_left_eq box27034_1_gram14_right_eq box27034_1_gram15_checked box27034_1_gram16_checked

def box27034_1_gram12 : Tree 12 := .split 3 0x90439364b460 0 6 (49156979178909) box27034_1_gram13 box27034_1_gram14
private theorem box27034_1_gram12_checked : box27034_1_gram12.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram10_right = true :=
  Tree.checkToFrom_split_eq box27034_1_gram12_run box27034_1_gram12_left_eq box27034_1_gram12_right_eq box27034_1_gram13_checked box27034_1_gram14_checked

def box27034_1_gram10 : Tree 12 := .split 3 0x631061b0b410 4 6 (-157065249771695) box27034_1_gram11 box27034_1_gram12
private theorem box27034_1_gram10_checked : box27034_1_gram10.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram9_left = true :=
  Tree.checkToFrom_split_eq box27034_1_gram10_run box27034_1_gram10_left_eq box27034_1_gram10_right_eq box27034_1_gram11_checked box27034_1_gram12_checked

private def box27034_1_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_1_gram9_right.bind (run row27034Orientation.signs 1 0xb410))).map Grid.toRows)
private def box27034_1_gram17_run0 : Option (Grid 12) := box27034_1_gram17_run0Rows.map Grid.ofRows
private theorem box27034_1_gram17_run0_eq : (box27034_1_gram9_right.bind (run row27034Orientation.signs 1 0xb410)) = box27034_1_gram17_run0 := by decide +kernel

private theorem box27034_1_gram17_run : box27034_1_gram9_right.bind (run row27034Orientation.signs 1 0xb410) = box27034_1_gram17_run0 :=
  box27034_1_gram17_run0_eq

private def box27034_1_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram17_run0 0 0 4 6 (-157065249771695) false).map Grid.toRows)
private def box27034_1_gram17_left : Option (Grid 12) := box27034_1_gram17_leftRows.map Grid.ofRows
private theorem box27034_1_gram17_left_eq : splitChild? row27034Orientation.signs box27034_1_gram17_run0 0 0 4 6 (-157065249771695) false = box27034_1_gram17_left := by decide +kernel

private def box27034_1_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram17_run0 0 0 4 6 (-157065249771695) true).map Grid.toRows)
private def box27034_1_gram17_right : Option (Grid 12) := box27034_1_gram17_rightRows.map Grid.ofRows
private theorem box27034_1_gram17_right_eq : splitChild? row27034Orientation.signs box27034_1_gram17_run0 0 0 4 6 (-157065249771695) true = box27034_1_gram17_right := by decide +kernel

private def box27034_1_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_1_gram17_left.bind (run row27034Orientation.signs 2 0xb496b460))).map Grid.toRows)
private def box27034_1_gram18_run0 : Option (Grid 12) := box27034_1_gram18_run0Rows.map Grid.ofRows
private theorem box27034_1_gram18_run0_eq : (box27034_1_gram17_left.bind (run row27034Orientation.signs 2 0xb496b460)) = box27034_1_gram18_run0 := by decide +kernel

private theorem box27034_1_gram18_run : box27034_1_gram17_left.bind (run row27034Orientation.signs 2 0xb496b460) = box27034_1_gram18_run0 :=
  box27034_1_gram18_run0_eq

private def box27034_1_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram18_run0 0 0 0 6 (49156979178909) false).map Grid.toRows)
private def box27034_1_gram18_left : Option (Grid 12) := box27034_1_gram18_leftRows.map Grid.ofRows
private theorem box27034_1_gram18_left_eq : splitChild? row27034Orientation.signs box27034_1_gram18_run0 0 0 0 6 (49156979178909) false = box27034_1_gram18_left := by decide +kernel

private def box27034_1_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram18_run0 0 0 0 6 (49156979178909) true).map Grid.toRows)
private def box27034_1_gram18_right : Option (Grid 12) := box27034_1_gram18_rightRows.map Grid.ofRows
private theorem box27034_1_gram18_right_eq : splitChild? row27034Orientation.signs box27034_1_gram18_run0 0 0 0 6 (49156979178909) true = box27034_1_gram18_right := by decide +kernel

private def box27034_1_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_1_gram18_left.bind (run row27034Orientation.signs 8 0xb964b94064b990b6b496b96464b0b460))).map Grid.toRows)
private def box27034_1_gram19_run0 : Option (Grid 12) := box27034_1_gram19_run0Rows.map Grid.ofRows
private theorem box27034_1_gram19_run0_eq : (box27034_1_gram18_left.bind (run row27034Orientation.signs 8 0xb964b94064b990b6b496b96464b0b460)) = box27034_1_gram19_run0 := by decide +kernel

private theorem box27034_1_gram19_run : box27034_1_gram18_left.bind (run row27034Orientation.signs 8 0xb964b94064b990b6b496b96464b0b460) = box27034_1_gram19_run0 :=
  box27034_1_gram19_run0_eq

def box27034_1_gram19 : Tree 12 := .close 8 0xb964b94064b990b6b496b96464b0b460
private theorem box27034_1_gram19_checked : box27034_1_gram19.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram18_left = true :=
  Tree.checkToFrom_close_eq box27034_1_gram19_run (by decide +kernel)

private theorem box27034_1_gram20_run : box27034_1_gram18_right.bind (run row27034Orientation.signs 0 0x0) = box27034_1_gram18_right :=
  run_from_zero row27034Orientation.signs 0 box27034_1_gram18_right

private def box27034_1_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram18_right 0 0 0 11 (-10524961250497) false).map Grid.toRows)
private def box27034_1_gram20_left : Option (Grid 12) := box27034_1_gram20_leftRows.map Grid.ofRows
private theorem box27034_1_gram20_left_eq : splitChild? row27034Orientation.signs box27034_1_gram18_right 0 0 0 11 (-10524961250497) false = box27034_1_gram20_left := by decide +kernel

private def box27034_1_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram18_right 0 0 0 11 (-10524961250497) true).map Grid.toRows)
private def box27034_1_gram20_right : Option (Grid 12) := box27034_1_gram20_rightRows.map Grid.ofRows
private theorem box27034_1_gram20_right_eq : splitChild? row27034Orientation.signs box27034_1_gram18_right 0 0 0 11 (-10524961250497) true = box27034_1_gram20_right := by decide +kernel

private def box27034_1_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_1_gram20_left.bind (run row27034Orientation.signs 17 0x843080b49043843080b49364634084308230631080b484b361b0b260b340b140b310))).map Grid.toRows)
private def box27034_1_gram21_run0 : Option (Grid 12) := box27034_1_gram21_run0Rows.map Grid.ofRows
private theorem box27034_1_gram21_run0_eq : (box27034_1_gram20_left.bind (run row27034Orientation.signs 17 0x843080b49043843080b49364634084308230631080b484b361b0b260b340b140b310)) = box27034_1_gram21_run0 := by decide +kernel

private theorem box27034_1_gram21_run : box27034_1_gram20_left.bind (run row27034Orientation.signs 17 0x843080b49043843080b49364634084308230631080b484b361b0b260b340b140b310) = box27034_1_gram21_run0 :=
  box27034_1_gram21_run0_eq

private def box27034_1_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram21_run0 0 0 4 6 (-180796002362037) false).map Grid.toRows)
private def box27034_1_gram21_left : Option (Grid 12) := box27034_1_gram21_leftRows.map Grid.ofRows
private theorem box27034_1_gram21_left_eq : splitChild? row27034Orientation.signs box27034_1_gram21_run0 0 0 4 6 (-180796002362037) false = box27034_1_gram21_left := by decide +kernel

private def box27034_1_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram21_run0 0 0 4 6 (-180796002362037) true).map Grid.toRows)
private def box27034_1_gram21_right : Option (Grid 12) := box27034_1_gram21_rightRows.map Grid.ofRows
private theorem box27034_1_gram21_right_eq : splitChild? row27034Orientation.signs box27034_1_gram21_run0 0 0 4 6 (-180796002362037) true = box27034_1_gram21_right := by decide +kernel

private def box27034_1_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_1_gram21_left.bind (run row27034Orientation.signs 3 0x964090b4b964))).map Grid.toRows)
private def box27034_1_gram22_run0 : Option (Grid 12) := box27034_1_gram22_run0Rows.map Grid.ofRows
private theorem box27034_1_gram22_run0_eq : (box27034_1_gram21_left.bind (run row27034Orientation.signs 3 0x964090b4b964)) = box27034_1_gram22_run0 := by decide +kernel

private theorem box27034_1_gram22_run : box27034_1_gram21_left.bind (run row27034Orientation.signs 3 0x964090b4b964) = box27034_1_gram22_run0 :=
  box27034_1_gram22_run0_eq

def box27034_1_gram22 : Tree 12 := .close 3 0x964090b4b964
private theorem box27034_1_gram22_checked : box27034_1_gram22.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram21_left = true :=
  Tree.checkToFrom_close_eq box27034_1_gram22_run (by decide +kernel)

private def box27034_1_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_1_gram21_right.bind (run row27034Orientation.signs 15 0x42b992b642969286b9649864986386b182b142b0b4602160864063406140))).map Grid.toRows)
private def box27034_1_gram23_run0 : Option (Grid 12) := box27034_1_gram23_run0Rows.map Grid.ofRows
private theorem box27034_1_gram23_run0_eq : (box27034_1_gram21_right.bind (run row27034Orientation.signs 15 0x42b992b642969286b9649864986386b182b142b0b4602160864063406140)) = box27034_1_gram23_run0 := by decide +kernel

private theorem box27034_1_gram23_run : box27034_1_gram21_right.bind (run row27034Orientation.signs 15 0x42b992b642969286b9649864986386b182b142b0b4602160864063406140) = box27034_1_gram23_run0 :=
  box27034_1_gram23_run0_eq

def box27034_1_gram23 : Tree 12 := .close 15 0x42b992b642969286b9649864986386b182b142b0b4602160864063406140
private theorem box27034_1_gram23_checked : box27034_1_gram23.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram21_right = true :=
  Tree.checkToFrom_close_eq box27034_1_gram23_run (by decide +kernel)

def box27034_1_gram21 : Tree 12 := .split 17 0x843080b49043843080b49364634084308230631080b484b361b0b260b340b140b310 4 6 (-180796002362037) box27034_1_gram22 box27034_1_gram23
private theorem box27034_1_gram21_checked : box27034_1_gram21.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram20_left = true :=
  Tree.checkToFrom_split_eq box27034_1_gram21_run box27034_1_gram21_left_eq box27034_1_gram21_right_eq box27034_1_gram22_checked box27034_1_gram23_checked

private def box27034_1_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_1_gram20_right.bind (run row27034Orientation.signs 3 0xb496b940b460))).map Grid.toRows)
private def box27034_1_gram24_run0 : Option (Grid 12) := box27034_1_gram24_run0Rows.map Grid.ofRows
private theorem box27034_1_gram24_run0_eq : (box27034_1_gram20_right.bind (run row27034Orientation.signs 3 0xb496b940b460)) = box27034_1_gram24_run0 := by decide +kernel

private theorem box27034_1_gram24_run : box27034_1_gram20_right.bind (run row27034Orientation.signs 3 0xb496b940b460) = box27034_1_gram24_run0 :=
  box27034_1_gram24_run0_eq

def box27034_1_gram24 : Tree 12 := .close 3 0xb496b940b460
private theorem box27034_1_gram24_checked : box27034_1_gram24.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram20_right = true :=
  Tree.checkToFrom_close_eq box27034_1_gram24_run (by decide +kernel)

def box27034_1_gram20 : Tree 12 := .split 0 0x0 0 11 (-10524961250497) box27034_1_gram21 box27034_1_gram24
private theorem box27034_1_gram20_checked : box27034_1_gram20.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram18_right = true :=
  Tree.checkToFrom_split_eq box27034_1_gram20_run box27034_1_gram20_left_eq box27034_1_gram20_right_eq box27034_1_gram21_checked box27034_1_gram24_checked

def box27034_1_gram18 : Tree 12 := .split 2 0xb496b460 0 6 (49156979178909) box27034_1_gram19 box27034_1_gram20
private theorem box27034_1_gram18_checked : box27034_1_gram18.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram17_left = true :=
  Tree.checkToFrom_split_eq box27034_1_gram18_run box27034_1_gram18_left_eq box27034_1_gram18_right_eq box27034_1_gram19_checked box27034_1_gram20_checked

private def box27034_1_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_1_gram17_right.bind (run row27034Orientation.signs 6 0xb96464b0b940b496b940b460))).map Grid.toRows)
private def box27034_1_gram25_run0 : Option (Grid 12) := box27034_1_gram25_run0Rows.map Grid.ofRows
private theorem box27034_1_gram25_run0_eq : (box27034_1_gram17_right.bind (run row27034Orientation.signs 6 0xb96464b0b940b496b940b460)) = box27034_1_gram25_run0 := by decide +kernel

private theorem box27034_1_gram25_run : box27034_1_gram17_right.bind (run row27034Orientation.signs 6 0xb96464b0b940b496b940b460) = box27034_1_gram25_run0 :=
  box27034_1_gram25_run0_eq

def box27034_1_gram25 : Tree 12 := .close 6 0xb96464b0b940b496b940b460
private theorem box27034_1_gram25_checked : box27034_1_gram25.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram17_right = true :=
  Tree.checkToFrom_close_eq box27034_1_gram25_run (by decide +kernel)

def box27034_1_gram17 : Tree 12 := .split 1 0xb410 4 6 (-157065249771695) box27034_1_gram18 box27034_1_gram25
private theorem box27034_1_gram17_checked : box27034_1_gram17.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram9_right = true :=
  Tree.checkToFrom_split_eq box27034_1_gram17_run box27034_1_gram17_left_eq box27034_1_gram17_right_eq box27034_1_gram18_checked box27034_1_gram25_checked

def box27034_1_gram9 : Tree 12 := .split 2 0x90626140 0 11 (-34419596384150) box27034_1_gram10 box27034_1_gram17
private theorem box27034_1_gram9_checked : box27034_1_gram9.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram8_left = true :=
  Tree.checkToFrom_split_eq box27034_1_gram9_run box27034_1_gram9_left_eq box27034_1_gram9_right_eq box27034_1_gram10_checked box27034_1_gram17_checked

private theorem box27034_1_gram26_run : box27034_1_gram8_right.bind (run row27034Orientation.signs 0 0x0) = box27034_1_gram8_right :=
  run_from_zero row27034Orientation.signs 0 box27034_1_gram8_right

private def box27034_1_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram8_right 0 0 0 11 (-34419596384150) false).map Grid.toRows)
private def box27034_1_gram26_left : Option (Grid 12) := box27034_1_gram26_leftRows.map Grid.ofRows
private theorem box27034_1_gram26_left_eq : splitChild? row27034Orientation.signs box27034_1_gram8_right 0 0 0 11 (-34419596384150) false = box27034_1_gram26_left := by decide +kernel

private def box27034_1_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram8_right 0 0 0 11 (-34419596384150) true).map Grid.toRows)
private def box27034_1_gram26_right : Option (Grid 12) := box27034_1_gram26_rightRows.map Grid.ofRows
private theorem box27034_1_gram26_right_eq : splitChild? row27034Orientation.signs box27034_1_gram8_right 0 0 0 11 (-34419596384150) true = box27034_1_gram26_right := by decide +kernel

private def box27034_1_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_1_gram26_left.bind (run row27034Orientation.signs 10 0x631060b2b260614060b2b26060b261b021b0b410))).map Grid.toRows)
private def box27034_1_gram27_run0 : Option (Grid 12) := box27034_1_gram27_run0Rows.map Grid.ofRows
private theorem box27034_1_gram27_run0_eq : (box27034_1_gram26_left.bind (run row27034Orientation.signs 10 0x631060b2b260614060b2b26060b261b021b0b410)) = box27034_1_gram27_run0 := by decide +kernel

private theorem box27034_1_gram27_run : box27034_1_gram26_left.bind (run row27034Orientation.signs 10 0x631060b2b260614060b2b26060b261b021b0b410) = box27034_1_gram27_run0 :=
  box27034_1_gram27_run0_eq

private def box27034_1_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram27_run0 0 0 4 6 (-157065249771695) false).map Grid.toRows)
private def box27034_1_gram27_left : Option (Grid 12) := box27034_1_gram27_leftRows.map Grid.ofRows
private theorem box27034_1_gram27_left_eq : splitChild? row27034Orientation.signs box27034_1_gram27_run0 0 0 4 6 (-157065249771695) false = box27034_1_gram27_left := by decide +kernel

private def box27034_1_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram27_run0 0 0 4 6 (-157065249771695) true).map Grid.toRows)
private def box27034_1_gram27_right : Option (Grid 12) := box27034_1_gram27_rightRows.map Grid.ofRows
private theorem box27034_1_gram27_right_eq : splitChild? row27034Orientation.signs box27034_1_gram27_run0 0 0 4 6 (-157065249771695) true = box27034_1_gram27_right := by decide +kernel

private def box27034_1_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_1_gram27_left.bind (run row27034Orientation.signs 24 0x609460b2906292b1b26191b02160b14090b4b084b964b4806140843080b4843080b484b3b340b341b14090b6b964b460))).map Grid.toRows)
private def box27034_1_gram28_run0 : Option (Grid 12) := box27034_1_gram28_run0Rows.map Grid.ofRows
private theorem box27034_1_gram28_run0_eq : (box27034_1_gram27_left.bind (run row27034Orientation.signs 24 0x609460b2906292b1b26191b02160b14090b4b084b964b4806140843080b4843080b484b3b340b341b14090b6b964b460)) = box27034_1_gram28_run0 := by decide +kernel

private theorem box27034_1_gram28_run : box27034_1_gram27_left.bind (run row27034Orientation.signs 24 0x609460b2906292b1b26191b02160b14090b4b084b964b4806140843080b4843080b484b3b340b341b14090b6b964b460) = box27034_1_gram28_run0 :=
  box27034_1_gram28_run0_eq

def box27034_1_gram28 : Tree 12 := .close 24 0x609460b2906292b1b26191b02160b14090b4b084b964b4806140843080b4843080b484b3b340b341b14090b6b964b460
private theorem box27034_1_gram28_checked : box27034_1_gram28.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram27_left = true :=
  Tree.checkToFrom_close_eq box27034_1_gram28_run (by decide +kernel)

private def box27034_1_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_1_gram27_right.bind (run row27034Orientation.signs 3 0x914393646340))).map Grid.toRows)
private def box27034_1_gram29_run0 : Option (Grid 12) := box27034_1_gram29_run0Rows.map Grid.ofRows
private theorem box27034_1_gram29_run0_eq : (box27034_1_gram27_right.bind (run row27034Orientation.signs 3 0x914393646340)) = box27034_1_gram29_run0 := by decide +kernel

private theorem box27034_1_gram29_run : box27034_1_gram27_right.bind (run row27034Orientation.signs 3 0x914393646340) = box27034_1_gram29_run0 :=
  box27034_1_gram29_run0_eq

private def box27034_1_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram29_run0 0 0 0 6 (107541025905900) false).map Grid.toRows)
private def box27034_1_gram29_left : Option (Grid 12) := box27034_1_gram29_leftRows.map Grid.ofRows
private theorem box27034_1_gram29_left_eq : splitChild? row27034Orientation.signs box27034_1_gram29_run0 0 0 0 6 (107541025905900) false = box27034_1_gram29_left := by decide +kernel

private def box27034_1_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram29_run0 0 0 0 6 (107541025905900) true).map Grid.toRows)
private def box27034_1_gram29_right : Option (Grid 12) := box27034_1_gram29_rightRows.map Grid.ofRows
private theorem box27034_1_gram29_right_eq : splitChild? row27034Orientation.signs box27034_1_gram29_run0 0 0 0 6 (107541025905900) true = box27034_1_gram29_right := by decide +kernel

private def box27034_1_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_1_gram29_left.bind (run row27034Orientation.signs 10 0x9143904393644260631032104231426021606140))).map Grid.toRows)
private def box27034_1_gram30_run0 : Option (Grid 12) := box27034_1_gram30_run0Rows.map Grid.ofRows
private theorem box27034_1_gram30_run0_eq : (box27034_1_gram29_left.bind (run row27034Orientation.signs 10 0x9143904393644260631032104231426021606140)) = box27034_1_gram30_run0 := by decide +kernel

private theorem box27034_1_gram30_run : box27034_1_gram29_left.bind (run row27034Orientation.signs 10 0x9143904393644260631032104231426021606140) = box27034_1_gram30_run0 :=
  box27034_1_gram30_run0_eq

private def box27034_1_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram30_run0 0 0 0 11 (-58314231517803) false).map Grid.toRows)
private def box27034_1_gram30_left : Option (Grid 12) := box27034_1_gram30_leftRows.map Grid.ofRows
private theorem box27034_1_gram30_left_eq : splitChild? row27034Orientation.signs box27034_1_gram30_run0 0 0 0 11 (-58314231517803) false = box27034_1_gram30_left := by decide +kernel

private def box27034_1_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram30_run0 0 0 0 11 (-58314231517803) true).map Grid.toRows)
private def box27034_1_gram30_right : Option (Grid 12) := box27034_1_gram30_rightRows.map Grid.ofRows
private theorem box27034_1_gram30_right_eq : splitChild? row27034Orientation.signs box27034_1_gram30_run0 0 0 0 11 (-58314231517803) true = box27034_1_gram30_right := by decide +kernel

private def box27034_1_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_1_gram30_left.bind (run row27034Orientation.signs 12 0xb094b96490649062923132b021b0b460b260b340b410b310))).map Grid.toRows)
private def box27034_1_gram31_run0 : Option (Grid 12) := box27034_1_gram31_run0Rows.map Grid.ofRows
private theorem box27034_1_gram31_run0_eq : (box27034_1_gram30_left.bind (run row27034Orientation.signs 12 0xb094b96490649062923132b021b0b460b260b340b410b310)) = box27034_1_gram31_run0 := by decide +kernel

private theorem box27034_1_gram31_run : box27034_1_gram30_left.bind (run row27034Orientation.signs 12 0xb094b96490649062923132b021b0b460b260b340b410b310) = box27034_1_gram31_run0 :=
  box27034_1_gram31_run0_eq

def box27034_1_gram31 : Tree 12 := .close 12 0xb094b96490649062923132b021b0b460b260b340b410b310
private theorem box27034_1_gram31_checked : box27034_1_gram31.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram30_left = true :=
  Tree.checkToFrom_close_eq box27034_1_gram31_run (by decide +kernel)

private def box27034_1_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_1_gram30_right.bind (run row27034Orientation.signs 9 0x64204296923132b021b0b260b340b410b310))).map Grid.toRows)
private def box27034_1_gram32_run0 : Option (Grid 12) := box27034_1_gram32_run0Rows.map Grid.ofRows
private theorem box27034_1_gram32_run0_eq : (box27034_1_gram30_right.bind (run row27034Orientation.signs 9 0x64204296923132b021b0b260b340b410b310)) = box27034_1_gram32_run0 := by decide +kernel

private theorem box27034_1_gram32_run : box27034_1_gram30_right.bind (run row27034Orientation.signs 9 0x64204296923132b021b0b260b340b410b310) = box27034_1_gram32_run0 :=
  box27034_1_gram32_run0_eq

def box27034_1_gram32 : Tree 12 := .close 9 0x64204296923132b021b0b260b340b410b310
private theorem box27034_1_gram32_checked : box27034_1_gram32.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram30_right = true :=
  Tree.checkToFrom_close_eq box27034_1_gram32_run (by decide +kernel)

def box27034_1_gram30 : Tree 12 := .split 10 0x9143904393644260631032104231426021606140 0 11 (-58314231517803) box27034_1_gram31 box27034_1_gram32
private theorem box27034_1_gram30_checked : box27034_1_gram30.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram29_left = true :=
  Tree.checkToFrom_split_eq box27034_1_gram30_run box27034_1_gram30_left_eq box27034_1_gram30_right_eq box27034_1_gram31_checked box27034_1_gram32_checked

private def box27034_1_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_1_gram29_right.bind (run row27034Orientation.signs 18 0x906460b29062923132b0b2602160b3406140b310321090b4b96493649063b062b4606340))).map Grid.toRows)
private def box27034_1_gram33_run0 : Option (Grid 12) := box27034_1_gram33_run0Rows.map Grid.ofRows
private theorem box27034_1_gram33_run0_eq : (box27034_1_gram29_right.bind (run row27034Orientation.signs 18 0x906460b29062923132b0b2602160b3406140b310321090b4b96493649063b062b4606340)) = box27034_1_gram33_run0 := by decide +kernel

private theorem box27034_1_gram33_run : box27034_1_gram29_right.bind (run row27034Orientation.signs 18 0x906460b29062923132b0b2602160b3406140b310321090b4b96493649063b062b4606340) = box27034_1_gram33_run0 :=
  box27034_1_gram33_run0_eq

def box27034_1_gram33 : Tree 12 := .close 18 0x906460b29062923132b0b2602160b3406140b310321090b4b96493649063b062b4606340
private theorem box27034_1_gram33_checked : box27034_1_gram33.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram29_right = true :=
  Tree.checkToFrom_close_eq box27034_1_gram33_run (by decide +kernel)

def box27034_1_gram29 : Tree 12 := .split 3 0x914393646340 0 6 (107541025905900) box27034_1_gram30 box27034_1_gram33
private theorem box27034_1_gram29_checked : box27034_1_gram29.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram27_right = true :=
  Tree.checkToFrom_split_eq box27034_1_gram29_run box27034_1_gram29_left_eq box27034_1_gram29_right_eq box27034_1_gram30_checked box27034_1_gram33_checked

def box27034_1_gram27 : Tree 12 := .split 10 0x631060b2b260614060b2b26060b261b021b0b410 4 6 (-157065249771695) box27034_1_gram28 box27034_1_gram29
private theorem box27034_1_gram27_checked : box27034_1_gram27.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram26_left = true :=
  Tree.checkToFrom_split_eq box27034_1_gram27_run box27034_1_gram27_left_eq box27034_1_gram27_right_eq box27034_1_gram28_checked box27034_1_gram29_checked

private def box27034_1_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_1_gram26_right.bind (run row27034Orientation.signs 1 0xb410))).map Grid.toRows)
private def box27034_1_gram34_run0 : Option (Grid 12) := box27034_1_gram34_run0Rows.map Grid.ofRows
private theorem box27034_1_gram34_run0_eq : (box27034_1_gram26_right.bind (run row27034Orientation.signs 1 0xb410)) = box27034_1_gram34_run0 := by decide +kernel

private theorem box27034_1_gram34_run : box27034_1_gram26_right.bind (run row27034Orientation.signs 1 0xb410) = box27034_1_gram34_run0 :=
  box27034_1_gram34_run0_eq

private def box27034_1_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram34_run0 0 0 4 6 (-157065249771695) false).map Grid.toRows)
private def box27034_1_gram34_left : Option (Grid 12) := box27034_1_gram34_leftRows.map Grid.ofRows
private theorem box27034_1_gram34_left_eq : splitChild? row27034Orientation.signs box27034_1_gram34_run0 0 0 4 6 (-157065249771695) false = box27034_1_gram34_left := by decide +kernel

private def box27034_1_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram34_run0 0 0 4 6 (-157065249771695) true).map Grid.toRows)
private def box27034_1_gram34_right : Option (Grid 12) := box27034_1_gram34_rightRows.map Grid.ofRows
private theorem box27034_1_gram34_right_eq : splitChild? row27034Orientation.signs box27034_1_gram34_run0 0 0 4 6 (-157065249771695) true = box27034_1_gram34_right := by decide +kernel

private def box27034_1_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_1_gram34_left.bind (run row27034Orientation.signs 2 0xb4966394))).map Grid.toRows)
private def box27034_1_gram35_run0 : Option (Grid 12) := box27034_1_gram35_run0Rows.map Grid.ofRows
private theorem box27034_1_gram35_run0_eq : (box27034_1_gram34_left.bind (run row27034Orientation.signs 2 0xb4966394)) = box27034_1_gram35_run0 := by decide +kernel

private theorem box27034_1_gram35_run : box27034_1_gram34_left.bind (run row27034Orientation.signs 2 0xb4966394) = box27034_1_gram35_run0 :=
  box27034_1_gram35_run0_eq

private def box27034_1_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram35_run0 0 0 0 6 (117372370851143) false).map Grid.toRows)
private def box27034_1_gram35_left : Option (Grid 12) := box27034_1_gram35_leftRows.map Grid.ofRows
private theorem box27034_1_gram35_left_eq : splitChild? row27034Orientation.signs box27034_1_gram35_run0 0 0 0 6 (117372370851143) false = box27034_1_gram35_left := by decide +kernel

private def box27034_1_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram35_run0 0 0 0 6 (117372370851143) true).map Grid.toRows)
private def box27034_1_gram35_right : Option (Grid 12) := box27034_1_gram35_rightRows.map Grid.ofRows
private theorem box27034_1_gram35_right_eq : splitChild? row27034Orientation.signs box27034_1_gram35_run0 0 0 0 6 (117372370851143) true = box27034_1_gram35_right := by decide +kernel

private def box27034_1_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_1_gram35_left.bind (run row27034Orientation.signs 2 0x93649062))).map Grid.toRows)
private def box27034_1_gram36_run0 : Option (Grid 12) := box27034_1_gram36_run0Rows.map Grid.ofRows
private theorem box27034_1_gram36_run0_eq : (box27034_1_gram35_left.bind (run row27034Orientation.signs 2 0x93649062)) = box27034_1_gram36_run0 := by decide +kernel

private theorem box27034_1_gram36_run : box27034_1_gram35_left.bind (run row27034Orientation.signs 2 0x93649062) = box27034_1_gram36_run0 :=
  box27034_1_gram36_run0_eq

private def box27034_1_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram36_run0 0 0 0 11 (-10524961250497) false).map Grid.toRows)
private def box27034_1_gram36_left : Option (Grid 12) := box27034_1_gram36_leftRows.map Grid.ofRows
private theorem box27034_1_gram36_left_eq : splitChild? row27034Orientation.signs box27034_1_gram36_run0 0 0 0 11 (-10524961250497) false = box27034_1_gram36_left := by decide +kernel

private def box27034_1_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram36_run0 0 0 0 11 (-10524961250497) true).map Grid.toRows)
private def box27034_1_gram36_right : Option (Grid 12) := box27034_1_gram36_rightRows.map Grid.ofRows
private theorem box27034_1_gram36_right_eq : splitChild? row27034Orientation.signs box27034_1_gram36_run0 0 0 0 11 (-10524961250497) true = box27034_1_gram36_right := by decide +kernel

private def box27034_1_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_1_gram36_left.bind (run row27034Orientation.signs 6 0x90439364631061b0b260b410))).map Grid.toRows)
private def box27034_1_gram37_run0 : Option (Grid 12) := box27034_1_gram37_run0Rows.map Grid.ofRows
private theorem box27034_1_gram37_run0_eq : (box27034_1_gram36_left.bind (run row27034Orientation.signs 6 0x90439364631061b0b260b410)) = box27034_1_gram37_run0 := by decide +kernel

private theorem box27034_1_gram37_run : box27034_1_gram36_left.bind (run row27034Orientation.signs 6 0x90439364631061b0b260b410) = box27034_1_gram37_run0 :=
  box27034_1_gram37_run0_eq

private def box27034_1_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram37_run0 0 0 4 6 (-180796002362037) false).map Grid.toRows)
private def box27034_1_gram37_left : Option (Grid 12) := box27034_1_gram37_leftRows.map Grid.ofRows
private theorem box27034_1_gram37_left_eq : splitChild? row27034Orientation.signs box27034_1_gram37_run0 0 0 4 6 (-180796002362037) false = box27034_1_gram37_left := by decide +kernel

private def box27034_1_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram37_run0 0 0 4 6 (-180796002362037) true).map Grid.toRows)
private def box27034_1_gram37_right : Option (Grid 12) := box27034_1_gram37_rightRows.map Grid.ofRows
private theorem box27034_1_gram37_right_eq : splitChild? row27034Orientation.signs box27034_1_gram37_run0 0 0 4 6 (-180796002362037) true = box27034_1_gram37_right := by decide +kernel

private def box27034_1_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_1_gram37_left.bind (run row27034Orientation.signs 8 0x92b0b290b960b92092b690b4b964b460))).map Grid.toRows)
private def box27034_1_gram38_run0 : Option (Grid 12) := box27034_1_gram38_run0Rows.map Grid.ofRows
private theorem box27034_1_gram38_run0_eq : (box27034_1_gram37_left.bind (run row27034Orientation.signs 8 0x92b0b290b960b92092b690b4b964b460)) = box27034_1_gram38_run0 := by decide +kernel

private theorem box27034_1_gram38_run : box27034_1_gram37_left.bind (run row27034Orientation.signs 8 0x92b0b290b960b92092b690b4b964b460) = box27034_1_gram38_run0 :=
  box27034_1_gram38_run0_eq

def box27034_1_gram38 : Tree 12 := .close 8 0x92b0b290b960b92092b690b4b964b460
private theorem box27034_1_gram38_checked : box27034_1_gram38.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram37_left = true :=
  Tree.checkToFrom_close_eq box27034_1_gram38_run (by decide +kernel)

private def box27034_1_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_1_gram37_right.bind (run row27034Orientation.signs 5 0x906292b690b4b964b460))).map Grid.toRows)
private def box27034_1_gram39_run0 : Option (Grid 12) := box27034_1_gram39_run0Rows.map Grid.ofRows
private theorem box27034_1_gram39_run0_eq : (box27034_1_gram37_right.bind (run row27034Orientation.signs 5 0x906292b690b4b964b460)) = box27034_1_gram39_run0 := by decide +kernel

private theorem box27034_1_gram39_run : box27034_1_gram37_right.bind (run row27034Orientation.signs 5 0x906292b690b4b964b460) = box27034_1_gram39_run0 :=
  box27034_1_gram39_run0_eq

def box27034_1_gram39 : Tree 12 := .close 5 0x906292b690b4b964b460
private theorem box27034_1_gram39_checked : box27034_1_gram39.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram37_right = true :=
  Tree.checkToFrom_close_eq box27034_1_gram39_run (by decide +kernel)

def box27034_1_gram37 : Tree 12 := .split 6 0x90439364631061b0b260b410 4 6 (-180796002362037) box27034_1_gram38 box27034_1_gram39
private theorem box27034_1_gram37_checked : box27034_1_gram37.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram36_left = true :=
  Tree.checkToFrom_split_eq box27034_1_gram37_run box27034_1_gram37_left_eq box27034_1_gram37_right_eq box27034_1_gram38_checked box27034_1_gram39_checked

private def box27034_1_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_1_gram36_right.bind (run row27034Orientation.signs 2 0xb260b410))).map Grid.toRows)
private def box27034_1_gram40_run0 : Option (Grid 12) := box27034_1_gram40_run0Rows.map Grid.ofRows
private theorem box27034_1_gram40_run0_eq : (box27034_1_gram36_right.bind (run row27034Orientation.signs 2 0xb260b410)) = box27034_1_gram40_run0 := by decide +kernel

private theorem box27034_1_gram40_run : box27034_1_gram36_right.bind (run row27034Orientation.signs 2 0xb260b410) = box27034_1_gram40_run0 :=
  box27034_1_gram40_run0_eq

private def box27034_1_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram40_run0 0 0 4 6 (-180796002362037) false).map Grid.toRows)
private def box27034_1_gram40_left : Option (Grid 12) := box27034_1_gram40_leftRows.map Grid.ofRows
private theorem box27034_1_gram40_left_eq : splitChild? row27034Orientation.signs box27034_1_gram40_run0 0 0 4 6 (-180796002362037) false = box27034_1_gram40_left := by decide +kernel

private def box27034_1_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram40_run0 0 0 4 6 (-180796002362037) true).map Grid.toRows)
private def box27034_1_gram40_right : Option (Grid 12) := box27034_1_gram40_rightRows.map Grid.ofRows
private theorem box27034_1_gram40_right_eq : splitChild? row27034Orientation.signs box27034_1_gram40_run0 0 0 4 6 (-180796002362037) true = box27034_1_gram40_right := by decide +kernel

private def box27034_1_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_1_gram40_left.bind (run row27034Orientation.signs 8 0xb094b964906292b690b6b496b964b460))).map Grid.toRows)
private def box27034_1_gram41_run0 : Option (Grid 12) := box27034_1_gram41_run0Rows.map Grid.ofRows
private theorem box27034_1_gram41_run0_eq : (box27034_1_gram40_left.bind (run row27034Orientation.signs 8 0xb094b964906292b690b6b496b964b460)) = box27034_1_gram41_run0 := by decide +kernel

private theorem box27034_1_gram41_run : box27034_1_gram40_left.bind (run row27034Orientation.signs 8 0xb094b964906292b690b6b496b964b460) = box27034_1_gram41_run0 :=
  box27034_1_gram41_run0_eq

def box27034_1_gram41 : Tree 12 := .close 8 0xb094b964906292b690b6b496b964b460
private theorem box27034_1_gram41_checked : box27034_1_gram41.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram40_left = true :=
  Tree.checkToFrom_close_eq box27034_1_gram41_run (by decide +kernel)

private def box27034_1_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_1_gram40_right.bind (run row27034Orientation.signs 7 0xb960b92090b4b9649063b4606340))).map Grid.toRows)
private def box27034_1_gram42_run0 : Option (Grid 12) := box27034_1_gram42_run0Rows.map Grid.ofRows
private theorem box27034_1_gram42_run0_eq : (box27034_1_gram40_right.bind (run row27034Orientation.signs 7 0xb960b92090b4b9649063b4606340)) = box27034_1_gram42_run0 := by decide +kernel

private theorem box27034_1_gram42_run : box27034_1_gram40_right.bind (run row27034Orientation.signs 7 0xb960b92090b4b9649063b4606340) = box27034_1_gram42_run0 :=
  box27034_1_gram42_run0_eq

def box27034_1_gram42 : Tree 12 := .close 7 0xb960b92090b4b9649063b4606340
private theorem box27034_1_gram42_checked : box27034_1_gram42.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram40_right = true :=
  Tree.checkToFrom_close_eq box27034_1_gram42_run (by decide +kernel)

def box27034_1_gram40 : Tree 12 := .split 2 0xb260b410 4 6 (-180796002362037) box27034_1_gram41 box27034_1_gram42
private theorem box27034_1_gram40_checked : box27034_1_gram40.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram36_right = true :=
  Tree.checkToFrom_split_eq box27034_1_gram40_run box27034_1_gram40_left_eq box27034_1_gram40_right_eq box27034_1_gram41_checked box27034_1_gram42_checked

def box27034_1_gram36 : Tree 12 := .split 2 0x93649062 0 11 (-10524961250497) box27034_1_gram37 box27034_1_gram40
private theorem box27034_1_gram36_checked : box27034_1_gram36.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram35_left = true :=
  Tree.checkToFrom_split_eq box27034_1_gram36_run box27034_1_gram36_left_eq box27034_1_gram36_right_eq box27034_1_gram37_checked box27034_1_gram40_checked

private def box27034_1_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_1_gram35_right.bind (run row27034Orientation.signs 3 0x90b6906260b2))).map Grid.toRows)
private def box27034_1_gram43_run0 : Option (Grid 12) := box27034_1_gram43_run0Rows.map Grid.ofRows
private theorem box27034_1_gram43_run0_eq : (box27034_1_gram35_right.bind (run row27034Orientation.signs 3 0x90b6906260b2)) = box27034_1_gram43_run0 := by decide +kernel

private theorem box27034_1_gram43_run : box27034_1_gram35_right.bind (run row27034Orientation.signs 3 0x90b6906260b2) = box27034_1_gram43_run0 :=
  box27034_1_gram43_run0_eq

private def box27034_1_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram43_run0 0 0 0 11 (-10524961250497) false).map Grid.toRows)
private def box27034_1_gram43_left : Option (Grid 12) := box27034_1_gram43_leftRows.map Grid.ofRows
private theorem box27034_1_gram43_left_eq : splitChild? row27034Orientation.signs box27034_1_gram43_run0 0 0 0 11 (-10524961250497) false = box27034_1_gram43_left := by decide +kernel

private def box27034_1_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram43_run0 0 0 0 11 (-10524961250497) true).map Grid.toRows)
private def box27034_1_gram43_right : Option (Grid 12) := box27034_1_gram43_rightRows.map Grid.ofRows
private theorem box27034_1_gram43_right_eq : splitChild? row27034Orientation.signs box27034_1_gram43_run0 0 0 0 11 (-10524961250497) true = box27034_1_gram43_right := by decide +kernel

private def box27034_1_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_1_gram43_left.bind (run row27034Orientation.signs 11 0x906292b0b960b26092b690b4b96460b2b460b260b410))).map Grid.toRows)
private def box27034_1_gram44_run0 : Option (Grid 12) := box27034_1_gram44_run0Rows.map Grid.ofRows
private theorem box27034_1_gram44_run0_eq : (box27034_1_gram43_left.bind (run row27034Orientation.signs 11 0x906292b0b960b26092b690b4b96460b2b460b260b410)) = box27034_1_gram44_run0 := by decide +kernel

private theorem box27034_1_gram44_run : box27034_1_gram43_left.bind (run row27034Orientation.signs 11 0x906292b0b960b26092b690b4b96460b2b460b260b410) = box27034_1_gram44_run0 :=
  box27034_1_gram44_run0_eq

def box27034_1_gram44 : Tree 12 := .close 11 0x906292b0b960b26092b690b4b96460b2b460b260b410
private theorem box27034_1_gram44_checked : box27034_1_gram44.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram43_left = true :=
  Tree.checkToFrom_close_eq box27034_1_gram44_run (by decide +kernel)

private def box27034_1_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_1_gram43_right.bind (run row27034Orientation.signs 4 0xb26090b6b964b460))).map Grid.toRows)
private def box27034_1_gram45_run0 : Option (Grid 12) := box27034_1_gram45_run0Rows.map Grid.ofRows
private theorem box27034_1_gram45_run0_eq : (box27034_1_gram43_right.bind (run row27034Orientation.signs 4 0xb26090b6b964b460)) = box27034_1_gram45_run0 := by decide +kernel

private theorem box27034_1_gram45_run : box27034_1_gram43_right.bind (run row27034Orientation.signs 4 0xb26090b6b964b460) = box27034_1_gram45_run0 :=
  box27034_1_gram45_run0_eq

private def box27034_1_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram45_run0 0 0 4 6 (-180796002362037) false).map Grid.toRows)
private def box27034_1_gram45_left : Option (Grid 12) := box27034_1_gram45_leftRows.map Grid.ofRows
private theorem box27034_1_gram45_left_eq : splitChild? row27034Orientation.signs box27034_1_gram45_run0 0 0 4 6 (-180796002362037) false = box27034_1_gram45_left := by decide +kernel

private def box27034_1_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram45_run0 0 0 4 6 (-180796002362037) true).map Grid.toRows)
private def box27034_1_gram45_right : Option (Grid 12) := box27034_1_gram45_rightRows.map Grid.ofRows
private theorem box27034_1_gram45_right_eq : splitChild? row27034Orientation.signs box27034_1_gram45_run0 0 0 4 6 (-180796002362037) true = box27034_1_gram45_right := by decide +kernel

private def box27034_1_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_1_gram45_left.bind (run row27034Orientation.signs 6 0x906292b092b690b4b964b460))).map Grid.toRows)
private def box27034_1_gram46_run0 : Option (Grid 12) := box27034_1_gram46_run0Rows.map Grid.ofRows
private theorem box27034_1_gram46_run0_eq : (box27034_1_gram45_left.bind (run row27034Orientation.signs 6 0x906292b092b690b4b964b460)) = box27034_1_gram46_run0 := by decide +kernel

private theorem box27034_1_gram46_run : box27034_1_gram45_left.bind (run row27034Orientation.signs 6 0x906292b092b690b4b964b460) = box27034_1_gram46_run0 :=
  box27034_1_gram46_run0_eq

def box27034_1_gram46 : Tree 12 := .close 6 0x906292b092b690b4b964b460
private theorem box27034_1_gram46_checked : box27034_1_gram46.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram45_left = true :=
  Tree.checkToFrom_close_eq box27034_1_gram46_run (by decide +kernel)

private def box27034_1_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_1_gram45_right.bind (run row27034Orientation.signs 5 0x906292b092b690b4b964))).map Grid.toRows)
private def box27034_1_gram47_run0 : Option (Grid 12) := box27034_1_gram47_run0Rows.map Grid.ofRows
private theorem box27034_1_gram47_run0_eq : (box27034_1_gram45_right.bind (run row27034Orientation.signs 5 0x906292b092b690b4b964)) = box27034_1_gram47_run0 := by decide +kernel

private theorem box27034_1_gram47_run : box27034_1_gram45_right.bind (run row27034Orientation.signs 5 0x906292b092b690b4b964) = box27034_1_gram47_run0 :=
  box27034_1_gram47_run0_eq

def box27034_1_gram47 : Tree 12 := .close 5 0x906292b092b690b4b964
private theorem box27034_1_gram47_checked : box27034_1_gram47.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram45_right = true :=
  Tree.checkToFrom_close_eq box27034_1_gram47_run (by decide +kernel)

def box27034_1_gram45 : Tree 12 := .split 4 0xb26090b6b964b460 4 6 (-180796002362037) box27034_1_gram46 box27034_1_gram47
private theorem box27034_1_gram45_checked : box27034_1_gram45.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram43_right = true :=
  Tree.checkToFrom_split_eq box27034_1_gram45_run box27034_1_gram45_left_eq box27034_1_gram45_right_eq box27034_1_gram46_checked box27034_1_gram47_checked

def box27034_1_gram43 : Tree 12 := .split 3 0x90b6906260b2 0 11 (-10524961250497) box27034_1_gram44 box27034_1_gram45
private theorem box27034_1_gram43_checked : box27034_1_gram43.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram35_right = true :=
  Tree.checkToFrom_split_eq box27034_1_gram43_run box27034_1_gram43_left_eq box27034_1_gram43_right_eq box27034_1_gram44_checked box27034_1_gram45_checked

def box27034_1_gram35 : Tree 12 := .split 2 0xb4966394 0 6 (117372370851143) box27034_1_gram36 box27034_1_gram43
private theorem box27034_1_gram35_checked : box27034_1_gram35.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram34_left = true :=
  Tree.checkToFrom_split_eq box27034_1_gram35_run box27034_1_gram35_left_eq box27034_1_gram35_right_eq box27034_1_gram36_checked box27034_1_gram43_checked

private theorem box27034_1_gram48_run : box27034_1_gram34_right.bind (run row27034Orientation.signs 0 0x0) = box27034_1_gram34_right :=
  run_from_zero row27034Orientation.signs 0 box27034_1_gram34_right

private def box27034_1_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram34_right 0 0 0 6 (117372370851143) false).map Grid.toRows)
private def box27034_1_gram48_left : Option (Grid 12) := box27034_1_gram48_leftRows.map Grid.ofRows
private theorem box27034_1_gram48_left_eq : splitChild? row27034Orientation.signs box27034_1_gram34_right 0 0 0 6 (117372370851143) false = box27034_1_gram48_left := by decide +kernel

private def box27034_1_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram34_right 0 0 0 6 (117372370851143) true).map Grid.toRows)
private def box27034_1_gram48_right : Option (Grid 12) := box27034_1_gram48_rightRows.map Grid.ofRows
private theorem box27034_1_gram48_right_eq : splitChild? row27034Orientation.signs box27034_1_gram34_right 0 0 0 6 (117372370851143) true = box27034_1_gram48_right := by decide +kernel

private def box27034_1_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_1_gram48_left.bind (run row27034Orientation.signs 6 0x904393646340631061b06140))).map Grid.toRows)
private def box27034_1_gram49_run0 : Option (Grid 12) := box27034_1_gram49_run0Rows.map Grid.ofRows
private theorem box27034_1_gram49_run0_eq : (box27034_1_gram48_left.bind (run row27034Orientation.signs 6 0x904393646340631061b06140)) = box27034_1_gram49_run0 := by decide +kernel

private theorem box27034_1_gram49_run : box27034_1_gram48_left.bind (run row27034Orientation.signs 6 0x904393646340631061b06140) = box27034_1_gram49_run0 :=
  box27034_1_gram49_run0_eq

private def box27034_1_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram49_run0 0 0 0 11 (-10524961250497) false).map Grid.toRows)
private def box27034_1_gram49_left : Option (Grid 12) := box27034_1_gram49_leftRows.map Grid.ofRows
private theorem box27034_1_gram49_left_eq : splitChild? row27034Orientation.signs box27034_1_gram49_run0 0 0 0 11 (-10524961250497) false = box27034_1_gram49_left := by decide +kernel

private def box27034_1_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram49_run0 0 0 0 11 (-10524961250497) true).map Grid.toRows)
private def box27034_1_gram49_right : Option (Grid 12) := box27034_1_gram49_rightRows.map Grid.ofRows
private theorem box27034_1_gram49_right_eq : splitChild? row27034Orientation.signs box27034_1_gram49_run0 0 0 0 11 (-10524961250497) true = box27034_1_gram49_right := by decide +kernel

private def box27034_1_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_1_gram49_left.bind (run row27034Orientation.signs 1 0xb260))).map Grid.toRows)
private def box27034_1_gram50_run0 : Option (Grid 12) := box27034_1_gram50_run0Rows.map Grid.ofRows
private theorem box27034_1_gram50_run0_eq : (box27034_1_gram49_left.bind (run row27034Orientation.signs 1 0xb260)) = box27034_1_gram50_run0 := by decide +kernel

private theorem box27034_1_gram50_run : box27034_1_gram49_left.bind (run row27034Orientation.signs 1 0xb260) = box27034_1_gram50_run0 :=
  box27034_1_gram50_run0_eq

private def box27034_1_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram50_run0 0 0 4 6 (-133334497181353) false).map Grid.toRows)
private def box27034_1_gram50_left : Option (Grid 12) := box27034_1_gram50_leftRows.map Grid.ofRows
private theorem box27034_1_gram50_left_eq : splitChild? row27034Orientation.signs box27034_1_gram50_run0 0 0 4 6 (-133334497181353) false = box27034_1_gram50_left := by decide +kernel

private def box27034_1_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram50_run0 0 0 4 6 (-133334497181353) true).map Grid.toRows)
private def box27034_1_gram50_right : Option (Grid 12) := box27034_1_gram50_rightRows.map Grid.ofRows
private theorem box27034_1_gram50_right_eq : splitChild? row27034Orientation.signs box27034_1_gram50_run0 0 0 4 6 (-133334497181353) true = box27034_1_gram50_right := by decide +kernel

private def box27034_1_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_1_gram50_left.bind (run row27034Orientation.signs 7 0x906292b0b96090b4b9649062b460))).map Grid.toRows)
private def box27034_1_gram51_run0 : Option (Grid 12) := box27034_1_gram51_run0Rows.map Grid.ofRows
private theorem box27034_1_gram51_run0_eq : (box27034_1_gram50_left.bind (run row27034Orientation.signs 7 0x906292b0b96090b4b9649062b460)) = box27034_1_gram51_run0 := by decide +kernel

private theorem box27034_1_gram51_run : box27034_1_gram50_left.bind (run row27034Orientation.signs 7 0x906292b0b96090b4b9649062b460) = box27034_1_gram51_run0 :=
  box27034_1_gram51_run0_eq

def box27034_1_gram51 : Tree 12 := .close 7 0x906292b0b96090b4b9649062b460
private theorem box27034_1_gram51_checked : box27034_1_gram51.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram50_left = true :=
  Tree.checkToFrom_close_eq box27034_1_gram51_run (by decide +kernel)

private def box27034_1_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_1_gram50_right.bind (run row27034Orientation.signs 6 0x906292b092b690b4b964b460))).map Grid.toRows)
private def box27034_1_gram52_run0 : Option (Grid 12) := box27034_1_gram52_run0Rows.map Grid.ofRows
private theorem box27034_1_gram52_run0_eq : (box27034_1_gram50_right.bind (run row27034Orientation.signs 6 0x906292b092b690b4b964b460)) = box27034_1_gram52_run0 := by decide +kernel

private theorem box27034_1_gram52_run : box27034_1_gram50_right.bind (run row27034Orientation.signs 6 0x906292b092b690b4b964b460) = box27034_1_gram52_run0 :=
  box27034_1_gram52_run0_eq

def box27034_1_gram52 : Tree 12 := .close 6 0x906292b092b690b4b964b460
private theorem box27034_1_gram52_checked : box27034_1_gram52.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram50_right = true :=
  Tree.checkToFrom_close_eq box27034_1_gram52_run (by decide +kernel)

def box27034_1_gram50 : Tree 12 := .split 1 0xb260 4 6 (-133334497181353) box27034_1_gram51 box27034_1_gram52
private theorem box27034_1_gram50_checked : box27034_1_gram50.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram49_left = true :=
  Tree.checkToFrom_split_eq box27034_1_gram50_run box27034_1_gram50_left_eq box27034_1_gram50_right_eq box27034_1_gram51_checked box27034_1_gram52_checked

private def box27034_1_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_1_gram49_right.bind (run row27034Orientation.signs 8 0x429692b3b96332b0b34042b0b460b260))).map Grid.toRows)
private def box27034_1_gram53_run0 : Option (Grid 12) := box27034_1_gram53_run0Rows.map Grid.ofRows
private theorem box27034_1_gram53_run0_eq : (box27034_1_gram49_right.bind (run row27034Orientation.signs 8 0x429692b3b96332b0b34042b0b460b260)) = box27034_1_gram53_run0 := by decide +kernel

private theorem box27034_1_gram53_run : box27034_1_gram49_right.bind (run row27034Orientation.signs 8 0x429692b3b96332b0b34042b0b460b260) = box27034_1_gram53_run0 :=
  box27034_1_gram53_run0_eq

def box27034_1_gram53 : Tree 12 := .close 8 0x429692b3b96332b0b34042b0b460b260
private theorem box27034_1_gram53_checked : box27034_1_gram53.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram49_right = true :=
  Tree.checkToFrom_close_eq box27034_1_gram53_run (by decide +kernel)

def box27034_1_gram49 : Tree 12 := .split 6 0x904393646340631061b06140 0 11 (-10524961250497) box27034_1_gram50 box27034_1_gram53
private theorem box27034_1_gram49_checked : box27034_1_gram49.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram48_left = true :=
  Tree.checkToFrom_split_eq box27034_1_gram49_run box27034_1_gram49_left_eq box27034_1_gram49_right_eq box27034_1_gram50_checked box27034_1_gram53_checked

private def box27034_1_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_1_gram48_right.bind (run row27034Orientation.signs 2 0x60b26140))).map Grid.toRows)
private def box27034_1_gram54_run0 : Option (Grid 12) := box27034_1_gram54_run0Rows.map Grid.ofRows
private theorem box27034_1_gram54_run0_eq : (box27034_1_gram48_right.bind (run row27034Orientation.signs 2 0x60b26140)) = box27034_1_gram54_run0 := by decide +kernel

private theorem box27034_1_gram54_run : box27034_1_gram48_right.bind (run row27034Orientation.signs 2 0x60b26140) = box27034_1_gram54_run0 :=
  box27034_1_gram54_run0_eq

private def box27034_1_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram54_run0 0 0 0 11 (-10524961250497) false).map Grid.toRows)
private def box27034_1_gram54_left : Option (Grid 12) := box27034_1_gram54_leftRows.map Grid.ofRows
private theorem box27034_1_gram54_left_eq : splitChild? row27034Orientation.signs box27034_1_gram54_run0 0 0 0 11 (-10524961250497) false = box27034_1_gram54_left := by decide +kernel

private def box27034_1_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram54_run0 0 0 0 11 (-10524961250497) true).map Grid.toRows)
private def box27034_1_gram54_right : Option (Grid 12) := box27034_1_gram54_rightRows.map Grid.ofRows
private theorem box27034_1_gram54_right_eq : splitChild? row27034Orientation.signs box27034_1_gram54_run0 0 0 0 11 (-10524961250497) true = box27034_1_gram54_right := by decide +kernel

private def box27034_1_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_1_gram54_left.bind (run row27034Orientation.signs 20 0x609490649062923190313210906391436340936460b2b260216063406140631060b261b021b0b260))).map Grid.toRows)
private def box27034_1_gram55_run0 : Option (Grid 12) := box27034_1_gram55_run0Rows.map Grid.ofRows
private theorem box27034_1_gram55_run0_eq : (box27034_1_gram54_left.bind (run row27034Orientation.signs 20 0x609490649062923190313210906391436340936460b2b260216063406140631060b261b021b0b260)) = box27034_1_gram55_run0 := by decide +kernel

private theorem box27034_1_gram55_run : box27034_1_gram54_left.bind (run row27034Orientation.signs 20 0x609490649062923190313210906391436340936460b2b260216063406140631060b261b021b0b260) = box27034_1_gram55_run0 :=
  box27034_1_gram55_run0_eq

def box27034_1_gram55 : Tree 12 := .close 20 0x609490649062923190313210906391436340936460b2b260216063406140631060b261b021b0b260
private theorem box27034_1_gram55_checked : box27034_1_gram55.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram54_left = true :=
  Tree.checkToFrom_close_eq box27034_1_gram55_run (by decide +kernel)

private def box27034_1_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_1_gram54_right.bind (run row27034Orientation.signs 2 0x60b2b260))).map Grid.toRows)
private def box27034_1_gram56_run0 : Option (Grid 12) := box27034_1_gram56_run0Rows.map Grid.ofRows
private theorem box27034_1_gram56_run0_eq : (box27034_1_gram54_right.bind (run row27034Orientation.signs 2 0x60b2b260)) = box27034_1_gram56_run0 := by decide +kernel

private theorem box27034_1_gram56_run : box27034_1_gram54_right.bind (run row27034Orientation.signs 2 0x60b2b260) = box27034_1_gram56_run0 :=
  box27034_1_gram56_run0_eq

private def box27034_1_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram56_run0 0 0 4 6 (-133334497181353) false).map Grid.toRows)
private def box27034_1_gram56_left : Option (Grid 12) := box27034_1_gram56_leftRows.map Grid.ofRows
private theorem box27034_1_gram56_left_eq : splitChild? row27034Orientation.signs box27034_1_gram56_run0 0 0 4 6 (-133334497181353) false = box27034_1_gram56_left := by decide +kernel

private def box27034_1_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram56_run0 0 0 4 6 (-133334497181353) true).map Grid.toRows)
private def box27034_1_gram56_right : Option (Grid 12) := box27034_1_gram56_rightRows.map Grid.ofRows
private theorem box27034_1_gram56_right_eq : splitChild? row27034Orientation.signs box27034_1_gram56_run0 0 0 4 6 (-133334497181353) true = box27034_1_gram56_right := by decide +kernel

private def box27034_1_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_1_gram56_left.bind (run row27034Orientation.signs 6 0xb0949064906292b6b964b460))).map Grid.toRows)
private def box27034_1_gram57_run0 : Option (Grid 12) := box27034_1_gram57_run0Rows.map Grid.ofRows
private theorem box27034_1_gram57_run0_eq : (box27034_1_gram56_left.bind (run row27034Orientation.signs 6 0xb0949064906292b6b964b460)) = box27034_1_gram57_run0 := by decide +kernel

private theorem box27034_1_gram57_run : box27034_1_gram56_left.bind (run row27034Orientation.signs 6 0xb0949064906292b6b964b460) = box27034_1_gram57_run0 :=
  box27034_1_gram57_run0_eq

def box27034_1_gram57 : Tree 12 := .close 6 0xb0949064906292b6b964b460
private theorem box27034_1_gram57_checked : box27034_1_gram57.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram56_left = true :=
  Tree.checkToFrom_close_eq box27034_1_gram57_run (by decide +kernel)

private def box27034_1_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_1_gram56_right.bind (run row27034Orientation.signs 5 0x64204296926442b0b460))).map Grid.toRows)
private def box27034_1_gram58_run0 : Option (Grid 12) := box27034_1_gram58_run0Rows.map Grid.ofRows
private theorem box27034_1_gram58_run0_eq : (box27034_1_gram56_right.bind (run row27034Orientation.signs 5 0x64204296926442b0b460)) = box27034_1_gram58_run0 := by decide +kernel

private theorem box27034_1_gram58_run : box27034_1_gram56_right.bind (run row27034Orientation.signs 5 0x64204296926442b0b460) = box27034_1_gram58_run0 :=
  box27034_1_gram58_run0_eq

def box27034_1_gram58 : Tree 12 := .close 5 0x64204296926442b0b460
private theorem box27034_1_gram58_checked : box27034_1_gram58.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram56_right = true :=
  Tree.checkToFrom_close_eq box27034_1_gram58_run (by decide +kernel)

def box27034_1_gram56 : Tree 12 := .split 2 0x60b2b260 4 6 (-133334497181353) box27034_1_gram57 box27034_1_gram58
private theorem box27034_1_gram56_checked : box27034_1_gram56.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram54_right = true :=
  Tree.checkToFrom_split_eq box27034_1_gram56_run box27034_1_gram56_left_eq box27034_1_gram56_right_eq box27034_1_gram57_checked box27034_1_gram58_checked

def box27034_1_gram54 : Tree 12 := .split 2 0x60b26140 0 11 (-10524961250497) box27034_1_gram55 box27034_1_gram56
private theorem box27034_1_gram54_checked : box27034_1_gram54.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram48_right = true :=
  Tree.checkToFrom_split_eq box27034_1_gram54_run box27034_1_gram54_left_eq box27034_1_gram54_right_eq box27034_1_gram55_checked box27034_1_gram56_checked

def box27034_1_gram48 : Tree 12 := .split 0 0x0 0 6 (117372370851143) box27034_1_gram49 box27034_1_gram54
private theorem box27034_1_gram48_checked : box27034_1_gram48.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram34_right = true :=
  Tree.checkToFrom_split_eq box27034_1_gram48_run box27034_1_gram48_left_eq box27034_1_gram48_right_eq box27034_1_gram49_checked box27034_1_gram54_checked

def box27034_1_gram34 : Tree 12 := .split 1 0xb410 4 6 (-157065249771695) box27034_1_gram35 box27034_1_gram48
private theorem box27034_1_gram34_checked : box27034_1_gram34.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram26_right = true :=
  Tree.checkToFrom_split_eq box27034_1_gram34_run box27034_1_gram34_left_eq box27034_1_gram34_right_eq box27034_1_gram35_checked box27034_1_gram48_checked

def box27034_1_gram26 : Tree 12 := .split 0 0x0 0 11 (-34419596384150) box27034_1_gram27 box27034_1_gram34
private theorem box27034_1_gram26_checked : box27034_1_gram26.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram8_right = true :=
  Tree.checkToFrom_split_eq box27034_1_gram26_run box27034_1_gram26_left_eq box27034_1_gram26_right_eq box27034_1_gram27_checked box27034_1_gram34_checked

def box27034_1_gram8 : Tree 12 := .split 1 0xb496 0 6 (83633224128178) box27034_1_gram9 box27034_1_gram26
private theorem box27034_1_gram8_checked : box27034_1_gram8.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram7_left = true :=
  Tree.checkToFrom_split_eq box27034_1_gram8_run box27034_1_gram8_left_eq box27034_1_gram8_right_eq box27034_1_gram9_checked box27034_1_gram26_checked

private theorem box27034_1_gram59_run : box27034_1_gram7_right.bind (run row27034Orientation.signs 0 0x0) = box27034_1_gram7_right :=
  run_from_zero row27034Orientation.signs 0 box27034_1_gram7_right

private def box27034_1_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram7_right 0 0 0 6 (83633224128178) false).map Grid.toRows)
private def box27034_1_gram59_left : Option (Grid 12) := box27034_1_gram59_leftRows.map Grid.ofRows
private theorem box27034_1_gram59_left_eq : splitChild? row27034Orientation.signs box27034_1_gram7_right 0 0 0 6 (83633224128178) false = box27034_1_gram59_left := by decide +kernel

private def box27034_1_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram7_right 0 0 0 6 (83633224128178) true).map Grid.toRows)
private def box27034_1_gram59_right : Option (Grid 12) := box27034_1_gram59_rightRows.map Grid.ofRows
private theorem box27034_1_gram59_right_eq : splitChild? row27034Orientation.signs box27034_1_gram7_right 0 0 0 6 (83633224128178) true = box27034_1_gram59_right := by decide +kernel

private def box27034_1_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_1_gram59_left.bind (run row27034Orientation.signs 1 0x6140))).map Grid.toRows)
private def box27034_1_gram60_run0 : Option (Grid 12) := box27034_1_gram60_run0Rows.map Grid.ofRows
private theorem box27034_1_gram60_run0_eq : (box27034_1_gram59_left.bind (run row27034Orientation.signs 1 0x6140)) = box27034_1_gram60_run0 := by decide +kernel

private theorem box27034_1_gram60_run : box27034_1_gram59_left.bind (run row27034Orientation.signs 1 0x6140) = box27034_1_gram60_run0 :=
  box27034_1_gram60_run0_eq

private def box27034_1_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram60_run0 0 0 0 11 (-34419596384150) false).map Grid.toRows)
private def box27034_1_gram60_left : Option (Grid 12) := box27034_1_gram60_leftRows.map Grid.ofRows
private theorem box27034_1_gram60_left_eq : splitChild? row27034Orientation.signs box27034_1_gram60_run0 0 0 0 11 (-34419596384150) false = box27034_1_gram60_left := by decide +kernel

private def box27034_1_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram60_run0 0 0 0 11 (-34419596384150) true).map Grid.toRows)
private def box27034_1_gram60_right : Option (Grid 12) := box27034_1_gram60_rightRows.map Grid.ofRows
private theorem box27034_1_gram60_right_eq : splitChild? row27034Orientation.signs box27034_1_gram60_run0 0 0 0 11 (-34419596384150) true = box27034_1_gram60_right := by decide +kernel

private def box27034_1_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_1_gram60_left.bind (run row27034Orientation.signs 8 0x50b1b12021306310321061b021b0b410))).map Grid.toRows)
private def box27034_1_gram61_run0 : Option (Grid 12) := box27034_1_gram61_run0Rows.map Grid.ofRows
private theorem box27034_1_gram61_run0_eq : (box27034_1_gram60_left.bind (run row27034Orientation.signs 8 0x50b1b12021306310321061b021b0b410)) = box27034_1_gram61_run0 := by decide +kernel

private theorem box27034_1_gram61_run : box27034_1_gram60_left.bind (run row27034Orientation.signs 8 0x50b1b12021306310321061b021b0b410) = box27034_1_gram61_run0 :=
  box27034_1_gram61_run0_eq

private def box27034_1_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram61_run0 0 0 4 6 (-62142239410325) false).map Grid.toRows)
private def box27034_1_gram61_left : Option (Grid 12) := box27034_1_gram61_leftRows.map Grid.ofRows
private theorem box27034_1_gram61_left_eq : splitChild? row27034Orientation.signs box27034_1_gram61_run0 0 0 4 6 (-62142239410325) false = box27034_1_gram61_left := by decide +kernel

private def box27034_1_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram61_run0 0 0 4 6 (-62142239410325) true).map Grid.toRows)
private def box27034_1_gram61_right : Option (Grid 12) := box27034_1_gram61_rightRows.map Grid.ofRows
private theorem box27034_1_gram61_right_eq : splitChild? row27034Orientation.signs box27034_1_gram61_run0 0 0 4 6 (-62142239410325) true = box27034_1_gram61_right := by decide +kernel

private def box27034_1_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_1_gram61_left.bind (run row27034Orientation.signs 8 0x42302130321021606140631061436340))).map Grid.toRows)
private def box27034_1_gram62_run0 : Option (Grid 12) := box27034_1_gram62_run0Rows.map Grid.ofRows
private theorem box27034_1_gram62_run0_eq : (box27034_1_gram61_left.bind (run row27034Orientation.signs 8 0x42302130321021606140631061436340)) = box27034_1_gram62_run0 := by decide +kernel

private theorem box27034_1_gram62_run : box27034_1_gram61_left.bind (run row27034Orientation.signs 8 0x42302130321021606140631061436340) = box27034_1_gram62_run0 :=
  box27034_1_gram62_run0_eq

private def box27034_1_gram62_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram62_run0 0 0 0 6 (49156979178909) false).map Grid.toRows)
private def box27034_1_gram62_left : Option (Grid 12) := box27034_1_gram62_leftRows.map Grid.ofRows
private theorem box27034_1_gram62_left_eq : splitChild? row27034Orientation.signs box27034_1_gram62_run0 0 0 0 6 (49156979178909) false = box27034_1_gram62_left := by decide +kernel

private def box27034_1_gram62_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram62_run0 0 0 0 6 (49156979178909) true).map Grid.toRows)
private def box27034_1_gram62_right : Option (Grid 12) := box27034_1_gram62_rightRows.map Grid.ofRows
private theorem box27034_1_gram62_right_eq : splitChild? row27034Orientation.signs box27034_1_gram62_run0 0 0 0 6 (49156979178909) true = box27034_1_gram62_right := by decide +kernel

private def box27034_1_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_1_gram62_left.bind (run row27034Orientation.signs 19 0x3194936491629231214021306320612032104296926491434231213032109364216063406140))).map Grid.toRows)
private def box27034_1_gram63_run0 : Option (Grid 12) := box27034_1_gram63_run0Rows.map Grid.ofRows
private theorem box27034_1_gram63_run0_eq : (box27034_1_gram62_left.bind (run row27034Orientation.signs 19 0x3194936491629231214021306320612032104296926491434231213032109364216063406140)) = box27034_1_gram63_run0 := by decide +kernel

private theorem box27034_1_gram63_run : box27034_1_gram62_left.bind (run row27034Orientation.signs 19 0x3194936491629231214021306320612032104296926491434231213032109364216063406140) = box27034_1_gram63_run0 :=
  box27034_1_gram63_run0_eq

def box27034_1_gram63 : Tree 12 := .close 19 0x3194936491629231214021306320612032104296926491434231213032109364216063406140
private theorem box27034_1_gram63_checked : box27034_1_gram63.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram62_left = true :=
  Tree.checkToFrom_close_eq box27034_1_gram63_run (by decide +kernel)

private def box27034_1_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_1_gram62_right.bind (run row27034Orientation.signs 18 0x4210b48380432130b320321021303210426021303210936484634231b460216063406140))).map Grid.toRows)
private def box27034_1_gram64_run0 : Option (Grid 12) := box27034_1_gram64_run0Rows.map Grid.ofRows
private theorem box27034_1_gram64_run0_eq : (box27034_1_gram62_right.bind (run row27034Orientation.signs 18 0x4210b48380432130b320321021303210426021303210936484634231b460216063406140)) = box27034_1_gram64_run0 := by decide +kernel

private theorem box27034_1_gram64_run : box27034_1_gram62_right.bind (run row27034Orientation.signs 18 0x4210b48380432130b320321021303210426021303210936484634231b460216063406140) = box27034_1_gram64_run0 :=
  box27034_1_gram64_run0_eq

private def box27034_1_gram64_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram64_run0 0 0 0 11 (-58314231517803) false).map Grid.toRows)
private def box27034_1_gram64_left : Option (Grid 12) := box27034_1_gram64_leftRows.map Grid.ofRows
private theorem box27034_1_gram64_left_eq : splitChild? row27034Orientation.signs box27034_1_gram64_run0 0 0 0 11 (-58314231517803) false = box27034_1_gram64_left := by decide +kernel

private def box27034_1_gram64_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram64_run0 0 0 0 11 (-58314231517803) true).map Grid.toRows)
private def box27034_1_gram64_right : Option (Grid 12) := box27034_1_gram64_rightRows.map Grid.ofRows
private theorem box27034_1_gram64_right_eq : splitChild? row27034Orientation.signs box27034_1_gram64_run0 0 0 0 11 (-58314231517803) true = box27034_1_gram64_right := by decide +kernel

private def box27034_1_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_1_gram64_left.bind (run row27034Orientation.signs 10 0xb064b483b083804384b0b34084b3b483b340b320))).map Grid.toRows)
private def box27034_1_gram65_run0 : Option (Grid 12) := box27034_1_gram65_run0Rows.map Grid.ofRows
private theorem box27034_1_gram65_run0_eq : (box27034_1_gram64_left.bind (run row27034Orientation.signs 10 0xb064b483b083804384b0b34084b3b483b340b320)) = box27034_1_gram65_run0 := by decide +kernel

private theorem box27034_1_gram65_run : box27034_1_gram64_left.bind (run row27034Orientation.signs 10 0xb064b483b083804384b0b34084b3b483b340b320) = box27034_1_gram65_run0 :=
  box27034_1_gram65_run0_eq

def box27034_1_gram65 : Tree 12 := .close 10 0xb064b483b083804384b0b34084b3b483b340b320
private theorem box27034_1_gram65_checked : box27034_1_gram65.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram64_left = true :=
  Tree.checkToFrom_close_eq box27034_1_gram65_run (by decide +kernel)

private def box27034_1_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_1_gram64_right.bind (run row27034Orientation.signs 12 0x429692b34231324021406420429692b3b340b964b460b260))).map Grid.toRows)
private def box27034_1_gram66_run0 : Option (Grid 12) := box27034_1_gram66_run0Rows.map Grid.ofRows
private theorem box27034_1_gram66_run0_eq : (box27034_1_gram64_right.bind (run row27034Orientation.signs 12 0x429692b34231324021406420429692b3b340b964b460b260)) = box27034_1_gram66_run0 := by decide +kernel

private theorem box27034_1_gram66_run : box27034_1_gram64_right.bind (run row27034Orientation.signs 12 0x429692b34231324021406420429692b3b340b964b460b260) = box27034_1_gram66_run0 :=
  box27034_1_gram66_run0_eq

def box27034_1_gram66 : Tree 12 := .close 12 0x429692b34231324021406420429692b3b340b964b460b260
private theorem box27034_1_gram66_checked : box27034_1_gram66.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram64_right = true :=
  Tree.checkToFrom_close_eq box27034_1_gram66_run (by decide +kernel)

def box27034_1_gram64 : Tree 12 := .split 18 0x4210b48380432130b320321021303210426021303210936484634231b460216063406140 0 11 (-58314231517803) box27034_1_gram65 box27034_1_gram66
private theorem box27034_1_gram64_checked : box27034_1_gram64.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram62_right = true :=
  Tree.checkToFrom_split_eq box27034_1_gram64_run box27034_1_gram64_left_eq box27034_1_gram64_right_eq box27034_1_gram65_checked box27034_1_gram66_checked

def box27034_1_gram62 : Tree 12 := .split 8 0x42302130321021606140631061436340 0 6 (49156979178909) box27034_1_gram63 box27034_1_gram64
private theorem box27034_1_gram62_checked : box27034_1_gram62.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram61_left = true :=
  Tree.checkToFrom_split_eq box27034_1_gram62_run box27034_1_gram62_left_eq box27034_1_gram62_right_eq box27034_1_gram63_checked box27034_1_gram64_checked

private def box27034_1_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_1_gram61_right.bind (run row27034Orientation.signs 32 0x219091402140913093109210421091439043906293419231216061402130321060b4b48391439341b350504154b0b45091439341504154b091439341504154b0b4839143934150419031546065402130b320321091439341904150414231546065402130321091439341504154606540213032109143504154602160654061404296936461435041b460546065406340))).map Grid.toRows)
private def box27034_1_gram67_run0 : Option (Grid 12) := box27034_1_gram67_run0Rows.map Grid.ofRows
private theorem box27034_1_gram67_run0_eq : (box27034_1_gram61_right.bind (run row27034Orientation.signs 32 0x219091402140913093109210421091439043906293419231216061402130321060b4b48391439341b350504154b0b45091439341504154b091439341504154b0b4839143934150419031546065402130b320321091439341904150414231546065402130321091439341504154606540213032109143504154602160654061404296936461435041b460546065406340)) = box27034_1_gram67_run0 := by decide +kernel

private def box27034_1_gram67_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_1_gram67_run0.bind (run row27034Orientation.signs 32 0x219091402140913093109210421091439043906293419231216061402130321060b4b48391439341b350504154b0b45091439341504154b091439341504154b0b4839143934150419031546065402130))).map Grid.toRows)
private def box27034_1_gram67_run32 : Option (Grid 12) := box27034_1_gram67_run32Rows.map Grid.ofRows
private theorem box27034_1_gram67_run32_eq : (box27034_1_gram67_run0.bind (run row27034Orientation.signs 32 0x219091402140913093109210421091439043906293419231216061402130321060b4b48391439341b350504154b0b45091439341504154b091439341504154b0b4839143934150419031546065402130)) = box27034_1_gram67_run32 := by decide +kernel

private def box27034_1_gram67_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_1_gram67_run32.bind (run row27034Orientation.signs 8 0x21909140214091309310921042109143))).map Grid.toRows)
private def box27034_1_gram67_run64 : Option (Grid 12) := box27034_1_gram67_run64Rows.map Grid.ofRows
private theorem box27034_1_gram67_run64_eq : (box27034_1_gram67_run32.bind (run row27034Orientation.signs 8 0x21909140214091309310921042109143)) = box27034_1_gram67_run64 := by decide +kernel

private theorem box27034_1_gram67_run : box27034_1_gram61_right.bind (run row27034Orientation.signs 72 0x219091402140913093109210421091439043906293419231216061402130321060b4b48391439341b350504154b0b45091439341504154b091439341504154b0b4839143934150419031546065402130b320321091439341904150414231546065402130321091439341504154606540213032109143504154602160654061404296936461435041b460546065406340) = box27034_1_gram67_run64 :=
  run_from_eq row27034Orientation.signs 32 40 0x219091402140913093109210421091439043906293419231216061402130321060b4b48391439341b350504154b0b45091439341504154b091439341504154b0b4839143934150419031546065402130b320321091439341904150414231546065402130321091439341504154606540213032109143504154602160654061404296936461435041b460546065406340 box27034_1_gram67_run0_eq (run_from_eq row27034Orientation.signs 32 8 0x219091402140913093109210421091439043906293419231216061402130321060b4b48391439341b350504154b0b45091439341504154b091439341504154b0b4839143934150419031546065402130 box27034_1_gram67_run32_eq (box27034_1_gram67_run64_eq))

def box27034_1_gram67 : Tree 12 := .close 72 0x219091402140913093109210421091439043906293419231216061402130321060b4b48391439341b350504154b0b45091439341504154b091439341504154b0b4839143934150419031546065402130b320321091439341904150414231546065402130321091439341504154606540213032109143504154602160654061404296936461435041b460546065406340
private theorem box27034_1_gram67_checked : box27034_1_gram67.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram61_right = true :=
  Tree.checkToFrom_close_eq box27034_1_gram67_run (by decide +kernel)

def box27034_1_gram61 : Tree 12 := .split 8 0x50b1b12021306310321061b021b0b410 4 6 (-62142239410325) box27034_1_gram62 box27034_1_gram67
private theorem box27034_1_gram61_checked : box27034_1_gram61.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram60_left = true :=
  Tree.checkToFrom_split_eq box27034_1_gram61_run box27034_1_gram61_left_eq box27034_1_gram61_right_eq box27034_1_gram62_checked box27034_1_gram67_checked

private def box27034_1_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_1_gram60_right.bind (run row27034Orientation.signs 3 0x65b050b1b410))).map Grid.toRows)
private def box27034_1_gram68_run0 : Option (Grid 12) := box27034_1_gram68_run0Rows.map Grid.ofRows
private theorem box27034_1_gram68_run0_eq : (box27034_1_gram60_right.bind (run row27034Orientation.signs 3 0x65b050b1b410)) = box27034_1_gram68_run0 := by decide +kernel

private theorem box27034_1_gram68_run : box27034_1_gram60_right.bind (run row27034Orientation.signs 3 0x65b050b1b410) = box27034_1_gram68_run0 :=
  box27034_1_gram68_run0_eq

private def box27034_1_gram68_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram68_run0 0 0 4 6 (-62142239410325) false).map Grid.toRows)
private def box27034_1_gram68_left : Option (Grid 12) := box27034_1_gram68_leftRows.map Grid.ofRows
private theorem box27034_1_gram68_left_eq : splitChild? row27034Orientation.signs box27034_1_gram68_run0 0 0 4 6 (-62142239410325) false = box27034_1_gram68_left := by decide +kernel

private def box27034_1_gram68_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram68_run0 0 0 4 6 (-62142239410325) true).map Grid.toRows)
private def box27034_1_gram68_right : Option (Grid 12) := box27034_1_gram68_rightRows.map Grid.ofRows
private theorem box27034_1_gram68_right_eq : splitChild? row27034Orientation.signs box27034_1_gram68_run0 0 0 4 6 (-62142239410325) true = box27034_1_gram68_right := by decide +kernel

private def box27034_1_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_1_gram68_left.bind (run row27034Orientation.signs 10 0x40b5504154b0504154b0546050b1b140b496b460))).map Grid.toRows)
private def box27034_1_gram69_run0 : Option (Grid 12) := box27034_1_gram69_run0Rows.map Grid.ofRows
private theorem box27034_1_gram69_run0_eq : (box27034_1_gram68_left.bind (run row27034Orientation.signs 10 0x40b5504154b0504154b0546050b1b140b496b460)) = box27034_1_gram69_run0 := by decide +kernel

private theorem box27034_1_gram69_run : box27034_1_gram68_left.bind (run row27034Orientation.signs 10 0x40b5504154b0504154b0546050b1b140b496b460) = box27034_1_gram69_run0 :=
  box27034_1_gram69_run0_eq

def box27034_1_gram69 : Tree 12 := .close 10 0x40b5504154b0504154b0546050b1b140b496b460
private theorem box27034_1_gram69_checked : box27034_1_gram69.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram68_left = true :=
  Tree.checkToFrom_close_eq box27034_1_gram69_run (by decide +kernel)

private def box27034_1_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_1_gram68_right.bind (run row27034Orientation.signs 5 0x506465b0504154606540))).map Grid.toRows)
private def box27034_1_gram70_run0 : Option (Grid 12) := box27034_1_gram70_run0Rows.map Grid.ofRows
private theorem box27034_1_gram70_run0_eq : (box27034_1_gram68_right.bind (run row27034Orientation.signs 5 0x506465b0504154606540)) = box27034_1_gram70_run0 := by decide +kernel

private theorem box27034_1_gram70_run : box27034_1_gram68_right.bind (run row27034Orientation.signs 5 0x506465b0504154606540) = box27034_1_gram70_run0 :=
  box27034_1_gram70_run0_eq

def box27034_1_gram70 : Tree 12 := .close 5 0x506465b0504154606540
private theorem box27034_1_gram70_checked : box27034_1_gram70.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram68_right = true :=
  Tree.checkToFrom_close_eq box27034_1_gram70_run (by decide +kernel)

def box27034_1_gram68 : Tree 12 := .split 3 0x65b050b1b410 4 6 (-62142239410325) box27034_1_gram69 box27034_1_gram70
private theorem box27034_1_gram68_checked : box27034_1_gram68.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram60_right = true :=
  Tree.checkToFrom_split_eq box27034_1_gram68_run box27034_1_gram68_left_eq box27034_1_gram68_right_eq box27034_1_gram69_checked box27034_1_gram70_checked

def box27034_1_gram60 : Tree 12 := .split 1 0x6140 0 11 (-34419596384150) box27034_1_gram61 box27034_1_gram68
private theorem box27034_1_gram60_checked : box27034_1_gram60.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram59_left = true :=
  Tree.checkToFrom_split_eq box27034_1_gram60_run box27034_1_gram60_left_eq box27034_1_gram60_right_eq box27034_1_gram61_checked box27034_1_gram68_checked

private theorem box27034_1_gram71_run : box27034_1_gram59_right.bind (run row27034Orientation.signs 0 0x0) = box27034_1_gram59_right :=
  run_from_zero row27034Orientation.signs 0 box27034_1_gram59_right

private def box27034_1_gram71_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram59_right 0 0 0 11 (-34419596384150) false).map Grid.toRows)
private def box27034_1_gram71_left : Option (Grid 12) := box27034_1_gram71_leftRows.map Grid.ofRows
private theorem box27034_1_gram71_left_eq : splitChild? row27034Orientation.signs box27034_1_gram59_right 0 0 0 11 (-34419596384150) false = box27034_1_gram71_left := by decide +kernel

private def box27034_1_gram71_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram59_right 0 0 0 11 (-34419596384150) true).map Grid.toRows)
private def box27034_1_gram71_right : Option (Grid 12) := box27034_1_gram71_rightRows.map Grid.ofRows
private theorem box27034_1_gram71_right_eq : splitChild? row27034Orientation.signs box27034_1_gram59_right 0 0 0 11 (-34419596384150) true = box27034_1_gram71_right := by decide +kernel

private def box27034_1_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_1_gram71_left.bind (run row27034Orientation.signs 7 0x631060b2b26060b261b0b410b210))).map Grid.toRows)
private def box27034_1_gram72_run0 : Option (Grid 12) := box27034_1_gram72_run0Rows.map Grid.ofRows
private theorem box27034_1_gram72_run0_eq : (box27034_1_gram71_left.bind (run row27034Orientation.signs 7 0x631060b2b26060b261b0b410b210)) = box27034_1_gram72_run0 := by decide +kernel

private theorem box27034_1_gram72_run : box27034_1_gram71_left.bind (run row27034Orientation.signs 7 0x631060b2b26060b261b0b410b210) = box27034_1_gram72_run0 :=
  box27034_1_gram72_run0_eq

private def box27034_1_gram72_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram72_run0 0 0 4 6 (-62142239410325) false).map Grid.toRows)
private def box27034_1_gram72_left : Option (Grid 12) := box27034_1_gram72_leftRows.map Grid.ofRows
private theorem box27034_1_gram72_left_eq : splitChild? row27034Orientation.signs box27034_1_gram72_run0 0 0 4 6 (-62142239410325) false = box27034_1_gram72_left := by decide +kernel

private def box27034_1_gram72_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram72_run0 0 0 4 6 (-62142239410325) true).map Grid.toRows)
private def box27034_1_gram72_right : Option (Grid 12) := box27034_1_gram72_rightRows.map Grid.ofRows
private theorem box27034_1_gram72_right_eq : splitChild? row27034Orientation.signs box27034_1_gram72_run0 0 0 4 6 (-62142239410325) true = box27034_1_gram72_right := by decide +kernel

private def box27034_1_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_1_gram72_left.bind (run row27034Orientation.signs 1 0x4296))).map Grid.toRows)
private def box27034_1_gram73_run0 : Option (Grid 12) := box27034_1_gram73_run0Rows.map Grid.ofRows
private theorem box27034_1_gram73_run0_eq : (box27034_1_gram72_left.bind (run row27034Orientation.signs 1 0x4296)) = box27034_1_gram73_run0 := by decide +kernel

private theorem box27034_1_gram73_run : box27034_1_gram72_left.bind (run row27034Orientation.signs 1 0x4296) = box27034_1_gram73_run0 :=
  box27034_1_gram73_run0_eq

private def box27034_1_gram73_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram73_run0 0 0 0 6 (107541025905900) false).map Grid.toRows)
private def box27034_1_gram73_left : Option (Grid 12) := box27034_1_gram73_leftRows.map Grid.ofRows
private theorem box27034_1_gram73_left_eq : splitChild? row27034Orientation.signs box27034_1_gram73_run0 0 0 0 6 (107541025905900) false = box27034_1_gram73_left := by decide +kernel

private def box27034_1_gram73_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram73_run0 0 0 0 6 (107541025905900) true).map Grid.toRows)
private def box27034_1_gram73_right : Option (Grid 12) := box27034_1_gram73_rightRows.map Grid.ofRows
private theorem box27034_1_gram73_right_eq : splitChild? row27034Orientation.signs box27034_1_gram73_run0 0 0 0 6 (107541025905900) true = box27034_1_gram73_right := by decide +kernel

private def box27034_1_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_1_gram73_left.bind (run row27034Orientation.signs 13 0xb094b96490649062b46064204296926442604230321021606140))).map Grid.toRows)
private def box27034_1_gram74_run0 : Option (Grid 12) := box27034_1_gram74_run0Rows.map Grid.ofRows
private theorem box27034_1_gram74_run0_eq : (box27034_1_gram73_left.bind (run row27034Orientation.signs 13 0xb094b96490649062b46064204296926442604230321021606140)) = box27034_1_gram74_run0 := by decide +kernel

private theorem box27034_1_gram74_run : box27034_1_gram73_left.bind (run row27034Orientation.signs 13 0xb094b96490649062b46064204296926442604230321021606140) = box27034_1_gram74_run0 :=
  box27034_1_gram74_run0_eq

def box27034_1_gram74 : Tree 12 := .close 13 0xb094b96490649062b46064204296926442604230321021606140
private theorem box27034_1_gram74_checked : box27034_1_gram74.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram73_left = true :=
  Tree.checkToFrom_close_eq box27034_1_gram74_run (by decide +kernel)

private def box27034_1_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_1_gram73_right.bind (run row27034Orientation.signs 7 0x64204296926442b0b460b260b062))).map Grid.toRows)
private def box27034_1_gram75_run0 : Option (Grid 12) := box27034_1_gram75_run0Rows.map Grid.ofRows
private theorem box27034_1_gram75_run0_eq : (box27034_1_gram73_right.bind (run row27034Orientation.signs 7 0x64204296926442b0b460b260b062)) = box27034_1_gram75_run0 := by decide +kernel

private theorem box27034_1_gram75_run : box27034_1_gram73_right.bind (run row27034Orientation.signs 7 0x64204296926442b0b460b260b062) = box27034_1_gram75_run0 :=
  box27034_1_gram75_run0_eq

def box27034_1_gram75 : Tree 12 := .close 7 0x64204296926442b0b460b260b062
private theorem box27034_1_gram75_checked : box27034_1_gram75.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram73_right = true :=
  Tree.checkToFrom_close_eq box27034_1_gram75_run (by decide +kernel)

def box27034_1_gram73 : Tree 12 := .split 1 0x4296 0 6 (107541025905900) box27034_1_gram74 box27034_1_gram75
private theorem box27034_1_gram73_checked : box27034_1_gram73.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram72_left = true :=
  Tree.checkToFrom_split_eq box27034_1_gram73_run box27034_1_gram73_left_eq box27034_1_gram73_right_eq box27034_1_gram74_checked box27034_1_gram75_checked

private def box27034_1_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_1_gram72_right.bind (run row27034Orientation.signs 9 0x423032102130321021606140429661436340))).map Grid.toRows)
private def box27034_1_gram76_run0 : Option (Grid 12) := box27034_1_gram76_run0Rows.map Grid.ofRows
private theorem box27034_1_gram76_run0_eq : (box27034_1_gram72_right.bind (run row27034Orientation.signs 9 0x423032102130321021606140429661436340)) = box27034_1_gram76_run0 := by decide +kernel

private theorem box27034_1_gram76_run : box27034_1_gram72_right.bind (run row27034Orientation.signs 9 0x423032102130321021606140429661436340) = box27034_1_gram76_run0 :=
  box27034_1_gram76_run0_eq

private def box27034_1_gram76_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram76_run0 0 0 0 6 (107541025905900) false).map Grid.toRows)
private def box27034_1_gram76_left : Option (Grid 12) := box27034_1_gram76_leftRows.map Grid.ofRows
private theorem box27034_1_gram76_left_eq : splitChild? row27034Orientation.signs box27034_1_gram76_run0 0 0 0 6 (107541025905900) false = box27034_1_gram76_left := by decide +kernel

private def box27034_1_gram76_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram76_run0 0 0 0 6 (107541025905900) true).map Grid.toRows)
private def box27034_1_gram76_right : Option (Grid 12) := box27034_1_gram76_rightRows.map Grid.ofRows
private theorem box27034_1_gram76_right_eq : splitChild? row27034Orientation.signs box27034_1_gram76_run0 0 0 0 6 (107541025905900) true = box27034_1_gram76_right := by decide +kernel

private def box27034_1_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_1_gram76_left.bind (run row27034Orientation.signs 12 0x319493623210926442602130321093644231216063406140))).map Grid.toRows)
private def box27034_1_gram77_run0 : Option (Grid 12) := box27034_1_gram77_run0Rows.map Grid.ofRows
private theorem box27034_1_gram77_run0_eq : (box27034_1_gram76_left.bind (run row27034Orientation.signs 12 0x319493623210926442602130321093644231216063406140)) = box27034_1_gram77_run0 := by decide +kernel

private theorem box27034_1_gram77_run : box27034_1_gram76_left.bind (run row27034Orientation.signs 12 0x319493623210926442602130321093644231216063406140) = box27034_1_gram77_run0 :=
  box27034_1_gram77_run0_eq

def box27034_1_gram77 : Tree 12 := .close 12 0x319493623210926442602130321093644231216063406140
private theorem box27034_1_gram77_checked : box27034_1_gram77.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram76_left = true :=
  Tree.checkToFrom_close_eq box27034_1_gram77_run (by decide +kernel)

private def box27034_1_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_1_gram76_right.bind (run row27034Orientation.signs 12 0x319493626340324032109264426021303210423121606140))).map Grid.toRows)
private def box27034_1_gram78_run0 : Option (Grid 12) := box27034_1_gram78_run0Rows.map Grid.ofRows
private theorem box27034_1_gram78_run0_eq : (box27034_1_gram76_right.bind (run row27034Orientation.signs 12 0x319493626340324032109264426021303210423121606140)) = box27034_1_gram78_run0 := by decide +kernel

private theorem box27034_1_gram78_run : box27034_1_gram76_right.bind (run row27034Orientation.signs 12 0x319493626340324032109264426021303210423121606140) = box27034_1_gram78_run0 :=
  box27034_1_gram78_run0_eq

def box27034_1_gram78 : Tree 12 := .close 12 0x319493626340324032109264426021303210423121606140
private theorem box27034_1_gram78_checked : box27034_1_gram78.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram76_right = true :=
  Tree.checkToFrom_close_eq box27034_1_gram78_run (by decide +kernel)

def box27034_1_gram76 : Tree 12 := .split 9 0x423032102130321021606140429661436340 0 6 (107541025905900) box27034_1_gram77 box27034_1_gram78
private theorem box27034_1_gram76_checked : box27034_1_gram76.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram72_right = true :=
  Tree.checkToFrom_split_eq box27034_1_gram76_run box27034_1_gram76_left_eq box27034_1_gram76_right_eq box27034_1_gram77_checked box27034_1_gram78_checked

def box27034_1_gram72 : Tree 12 := .split 7 0x631060b2b26060b261b0b410b210 4 6 (-62142239410325) box27034_1_gram73 box27034_1_gram76
private theorem box27034_1_gram72_checked : box27034_1_gram72.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram71_left = true :=
  Tree.checkToFrom_split_eq box27034_1_gram72_run box27034_1_gram72_left_eq box27034_1_gram72_right_eq box27034_1_gram73_checked box27034_1_gram76_checked

private def box27034_1_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_1_gram71_right.bind (run row27034Orientation.signs 6 0x60b2b2606140632060b2b410))).map Grid.toRows)
private def box27034_1_gram79_run0 : Option (Grid 12) := box27034_1_gram79_run0Rows.map Grid.ofRows
private theorem box27034_1_gram79_run0_eq : (box27034_1_gram71_right.bind (run row27034Orientation.signs 6 0x60b2b2606140632060b2b410)) = box27034_1_gram79_run0 := by decide +kernel

private theorem box27034_1_gram79_run : box27034_1_gram71_right.bind (run row27034Orientation.signs 6 0x60b2b2606140632060b2b410) = box27034_1_gram79_run0 :=
  box27034_1_gram79_run0_eq

private def box27034_1_gram79_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram79_run0 0 0 4 6 (-62142239410325) false).map Grid.toRows)
private def box27034_1_gram79_left : Option (Grid 12) := box27034_1_gram79_leftRows.map Grid.ofRows
private theorem box27034_1_gram79_left_eq : splitChild? row27034Orientation.signs box27034_1_gram79_run0 0 0 4 6 (-62142239410325) false = box27034_1_gram79_left := by decide +kernel

private def box27034_1_gram79_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram79_run0 0 0 4 6 (-62142239410325) true).map Grid.toRows)
private def box27034_1_gram79_right : Option (Grid 12) := box27034_1_gram79_rightRows.map Grid.ofRows
private theorem box27034_1_gram79_right_eq : splitChild? row27034Orientation.signs box27034_1_gram79_run0 0 0 4 6 (-62142239410325) true = box27034_1_gram79_right := by decide +kernel

private def box27034_1_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_1_gram79_left.bind (run row27034Orientation.signs 1 0x4296))).map Grid.toRows)
private def box27034_1_gram80_run0 : Option (Grid 12) := box27034_1_gram80_run0Rows.map Grid.ofRows
private theorem box27034_1_gram80_run0_eq : (box27034_1_gram79_left.bind (run row27034Orientation.signs 1 0x4296)) = box27034_1_gram80_run0 := by decide +kernel

private theorem box27034_1_gram80_run : box27034_1_gram79_left.bind (run row27034Orientation.signs 1 0x4296) = box27034_1_gram80_run0 :=
  box27034_1_gram80_run0_eq

private def box27034_1_gram80_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram80_run0 0 0 0 6 (117372370851143) false).map Grid.toRows)
private def box27034_1_gram80_left : Option (Grid 12) := box27034_1_gram80_leftRows.map Grid.ofRows
private theorem box27034_1_gram80_left_eq : splitChild? row27034Orientation.signs box27034_1_gram80_run0 0 0 0 6 (117372370851143) false = box27034_1_gram80_left := by decide +kernel

private def box27034_1_gram80_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram80_run0 0 0 0 6 (117372370851143) true).map Grid.toRows)
private def box27034_1_gram80_right : Option (Grid 12) := box27034_1_gram80_rightRows.map Grid.ofRows
private theorem box27034_1_gram80_right_eq : splitChild? row27034Orientation.signs box27034_1_gram80_run0 0 0 0 6 (117372370851143) true = box27034_1_gram80_right := by decide +kernel

private def box27034_1_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_1_gram80_left.bind (run row27034Orientation.signs 11 0x4296926464204296926442969264426042b0b460b260))).map Grid.toRows)
private def box27034_1_gram81_run0 : Option (Grid 12) := box27034_1_gram81_run0Rows.map Grid.ofRows
private theorem box27034_1_gram81_run0_eq : (box27034_1_gram80_left.bind (run row27034Orientation.signs 11 0x4296926464204296926442969264426042b0b460b260)) = box27034_1_gram81_run0 := by decide +kernel

private theorem box27034_1_gram81_run : box27034_1_gram80_left.bind (run row27034Orientation.signs 11 0x4296926464204296926442969264426042b0b460b260) = box27034_1_gram81_run0 :=
  box27034_1_gram81_run0_eq

def box27034_1_gram81 : Tree 12 := .close 11 0x4296926464204296926442969264426042b0b460b260
private theorem box27034_1_gram81_checked : box27034_1_gram81.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram80_left = true :=
  Tree.checkToFrom_close_eq box27034_1_gram81_run (by decide +kernel)

private def box27034_1_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_1_gram80_right.bind (run row27034Orientation.signs 12 0x642042969264426042314210216061436340631061b06140))).map Grid.toRows)
private def box27034_1_gram82_run0 : Option (Grid 12) := box27034_1_gram82_run0Rows.map Grid.ofRows
private theorem box27034_1_gram82_run0_eq : (box27034_1_gram80_right.bind (run row27034Orientation.signs 12 0x642042969264426042314210216061436340631061b06140)) = box27034_1_gram82_run0 := by decide +kernel

private theorem box27034_1_gram82_run : box27034_1_gram80_right.bind (run row27034Orientation.signs 12 0x642042969264426042314210216061436340631061b06140) = box27034_1_gram82_run0 :=
  box27034_1_gram82_run0_eq

def box27034_1_gram82 : Tree 12 := .close 12 0x642042969264426042314210216061436340631061b06140
private theorem box27034_1_gram82_checked : box27034_1_gram82.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram80_right = true :=
  Tree.checkToFrom_close_eq box27034_1_gram82_run (by decide +kernel)

def box27034_1_gram80 : Tree 12 := .split 1 0x4296 0 6 (117372370851143) box27034_1_gram81 box27034_1_gram82
private theorem box27034_1_gram80_checked : box27034_1_gram80.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram79_left = true :=
  Tree.checkToFrom_split_eq box27034_1_gram80_run box27034_1_gram80_left_eq box27034_1_gram80_right_eq box27034_1_gram81_checked box27034_1_gram82_checked

private def box27034_1_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_1_gram79_right.bind (run row27034Orientation.signs 8 0x61436340631061436310429661436340))).map Grid.toRows)
private def box27034_1_gram83_run0 : Option (Grid 12) := box27034_1_gram83_run0Rows.map Grid.ofRows
private theorem box27034_1_gram83_run0_eq : (box27034_1_gram79_right.bind (run row27034Orientation.signs 8 0x61436340631061436310429661436340)) = box27034_1_gram83_run0 := by decide +kernel

private theorem box27034_1_gram83_run : box27034_1_gram79_right.bind (run row27034Orientation.signs 8 0x61436340631061436310429661436340) = box27034_1_gram83_run0 :=
  box27034_1_gram83_run0_eq

private def box27034_1_gram83_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram83_run0 0 0 0 6 (117372370851143) false).map Grid.toRows)
private def box27034_1_gram83_left : Option (Grid 12) := box27034_1_gram83_leftRows.map Grid.ofRows
private theorem box27034_1_gram83_left_eq : splitChild? row27034Orientation.signs box27034_1_gram83_run0 0 0 0 6 (117372370851143) false = box27034_1_gram83_left := by decide +kernel

private def box27034_1_gram83_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram83_run0 0 0 0 6 (117372370851143) true).map Grid.toRows)
private def box27034_1_gram83_right : Option (Grid 12) := box27034_1_gram83_rightRows.map Grid.ofRows
private theorem box27034_1_gram83_right_eq : splitChild? row27034Orientation.signs box27034_1_gram83_run0 0 0 0 6 (117372370851143) true = box27034_1_gram83_right := by decide +kernel

private def box27034_1_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_1_gram83_left.bind (run row27034Orientation.signs 13 0x40b5504154b05061b45165b0b46054606540b4105061b1606140))).map Grid.toRows)
private def box27034_1_gram84_run0 : Option (Grid 12) := box27034_1_gram84_run0Rows.map Grid.ofRows
private theorem box27034_1_gram84_run0_eq : (box27034_1_gram83_left.bind (run row27034Orientation.signs 13 0x40b5504154b05061b45165b0b46054606540b4105061b1606140)) = box27034_1_gram84_run0 := by decide +kernel

private theorem box27034_1_gram84_run : box27034_1_gram83_left.bind (run row27034Orientation.signs 13 0x40b5504154b05061b45165b0b46054606540b4105061b1606140) = box27034_1_gram84_run0 :=
  box27034_1_gram84_run0_eq

def box27034_1_gram84 : Tree 12 := .close 13 0x40b5504154b05061b45165b0b46054606540b4105061b1606140
private theorem box27034_1_gram84_checked : box27034_1_gram84.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram83_left = true :=
  Tree.checkToFrom_close_eq box27034_1_gram84_run (by decide +kernel)

private def box27034_1_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_1_gram83_right.bind (run row27034Orientation.signs 4 0x4230321021606140))).map Grid.toRows)
private def box27034_1_gram85_run0 : Option (Grid 12) := box27034_1_gram85_run0Rows.map Grid.ofRows
private theorem box27034_1_gram85_run0_eq : (box27034_1_gram83_right.bind (run row27034Orientation.signs 4 0x4230321021606140)) = box27034_1_gram85_run0 := by decide +kernel

private theorem box27034_1_gram85_run : box27034_1_gram83_right.bind (run row27034Orientation.signs 4 0x4230321021606140) = box27034_1_gram85_run0 :=
  box27034_1_gram85_run0_eq

private def box27034_1_gram85_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram85_run0 0 0 0 11 (-10524961250497) false).map Grid.toRows)
private def box27034_1_gram85_left : Option (Grid 12) := box27034_1_gram85_leftRows.map Grid.ofRows
private theorem box27034_1_gram85_left_eq : splitChild? row27034Orientation.signs box27034_1_gram85_run0 0 0 0 11 (-10524961250497) false = box27034_1_gram85_left := by decide +kernel

private def box27034_1_gram85_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram85_run0 0 0 0 11 (-10524961250497) true).map Grid.toRows)
private def box27034_1_gram85_right : Option (Grid 12) := box27034_1_gram85_rightRows.map Grid.ofRows
private theorem box27034_1_gram85_right_eq : splitChild? row27034Orientation.signs box27034_1_gram85_run0 0 0 0 11 (-10524961250497) true = box27034_1_gram85_right := by decide +kernel

private def box27034_1_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_1_gram85_left.bind (run row27034Orientation.signs 24 0x9043936290629341926490649143936242606340324064203210926442b0b260216061404230321060b221b0b460b260))).map Grid.toRows)
private def box27034_1_gram86_run0 : Option (Grid 12) := box27034_1_gram86_run0Rows.map Grid.ofRows
private theorem box27034_1_gram86_run0_eq : (box27034_1_gram85_left.bind (run row27034Orientation.signs 24 0x9043936290629341926490649143936242606340324064203210926442b0b260216061404230321060b221b0b460b260)) = box27034_1_gram86_run0 := by decide +kernel

private theorem box27034_1_gram86_run : box27034_1_gram85_left.bind (run row27034Orientation.signs 24 0x9043936290629341926490649143936242606340324064203210926442b0b260216061404230321060b221b0b460b260) = box27034_1_gram86_run0 :=
  box27034_1_gram86_run0_eq

def box27034_1_gram86 : Tree 12 := .close 24 0x9043936290629341926490649143936242606340324064203210926442b0b260216061404230321060b221b0b460b260
private theorem box27034_1_gram86_checked : box27034_1_gram86.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram85_left = true :=
  Tree.checkToFrom_close_eq box27034_1_gram86_run (by decide +kernel)

private def box27034_1_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_1_gram85_right.bind (run row27034Orientation.signs 28 0x9043936290626042934192b032404296b964906491439362906232b0b4604260b3406340b4206420b410926460b242b0b260b160b430b410))).map Grid.toRows)
private def box27034_1_gram87_run0 : Option (Grid 12) := box27034_1_gram87_run0Rows.map Grid.ofRows
private theorem box27034_1_gram87_run0_eq : (box27034_1_gram85_right.bind (run row27034Orientation.signs 28 0x9043936290626042934192b032404296b964906491439362906232b0b4604260b3406340b4206420b410926460b242b0b260b160b430b410)) = box27034_1_gram87_run0 := by decide +kernel

private theorem box27034_1_gram87_run : box27034_1_gram85_right.bind (run row27034Orientation.signs 28 0x9043936290626042934192b032404296b964906491439362906232b0b4604260b3406340b4206420b410926460b242b0b260b160b430b410) = box27034_1_gram87_run0 :=
  box27034_1_gram87_run0_eq

def box27034_1_gram87 : Tree 12 := .close 28 0x9043936290626042934192b032404296b964906491439362906232b0b4604260b3406340b4206420b410926460b242b0b260b160b430b410
private theorem box27034_1_gram87_checked : box27034_1_gram87.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram85_right = true :=
  Tree.checkToFrom_close_eq box27034_1_gram87_run (by decide +kernel)

def box27034_1_gram85 : Tree 12 := .split 4 0x4230321021606140 0 11 (-10524961250497) box27034_1_gram86 box27034_1_gram87
private theorem box27034_1_gram85_checked : box27034_1_gram85.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram83_right = true :=
  Tree.checkToFrom_split_eq box27034_1_gram85_run box27034_1_gram85_left_eq box27034_1_gram85_right_eq box27034_1_gram86_checked box27034_1_gram87_checked

def box27034_1_gram83 : Tree 12 := .split 8 0x61436340631061436310429661436340 0 6 (117372370851143) box27034_1_gram84 box27034_1_gram85
private theorem box27034_1_gram83_checked : box27034_1_gram83.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram79_right = true :=
  Tree.checkToFrom_split_eq box27034_1_gram83_run box27034_1_gram83_left_eq box27034_1_gram83_right_eq box27034_1_gram84_checked box27034_1_gram85_checked

def box27034_1_gram79 : Tree 12 := .split 6 0x60b2b2606140632060b2b410 4 6 (-62142239410325) box27034_1_gram80 box27034_1_gram83
private theorem box27034_1_gram79_checked : box27034_1_gram79.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram71_right = true :=
  Tree.checkToFrom_split_eq box27034_1_gram79_run box27034_1_gram79_left_eq box27034_1_gram79_right_eq box27034_1_gram80_checked box27034_1_gram83_checked

def box27034_1_gram71 : Tree 12 := .split 0 0x0 0 11 (-34419596384150) box27034_1_gram72 box27034_1_gram79
private theorem box27034_1_gram71_checked : box27034_1_gram71.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram59_right = true :=
  Tree.checkToFrom_split_eq box27034_1_gram71_run box27034_1_gram71_left_eq box27034_1_gram71_right_eq box27034_1_gram72_checked box27034_1_gram79_checked

def box27034_1_gram59 : Tree 12 := .split 0 0x0 0 6 (83633224128178) box27034_1_gram60 box27034_1_gram71
private theorem box27034_1_gram59_checked : box27034_1_gram59.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram7_right = true :=
  Tree.checkToFrom_split_eq box27034_1_gram59_run box27034_1_gram59_left_eq box27034_1_gram59_right_eq box27034_1_gram60_checked box27034_1_gram71_checked

def box27034_1_gram7 : Tree 12 := .split 0 0x0 4 6 (-109603744591010) box27034_1_gram8 box27034_1_gram59
theorem box27034_1_gram7_checked : box27034_1_gram7.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram1_right = true :=
  Tree.checkToFrom_split_eq box27034_1_gram7_run box27034_1_gram7_left_eq box27034_1_gram7_right_eq box27034_1_gram8_checked box27034_1_gram59_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
