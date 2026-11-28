module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27034Box08.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27034Box08.Bounds

/-! # Gram checks for row 27034 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27034_8_gram424_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram352_right.bind (run row27034Orientation.signs 1 0x6120))).map Grid.toRows)
private def box27034_8_gram424_run0 : Option (Grid 12) := box27034_8_gram424_run0Rows.map Grid.ofRows
private theorem box27034_8_gram424_run0_eq : (box27034_8_gram352_right.bind (run row27034Orientation.signs 1 0x6120)) = box27034_8_gram424_run0 := by decide +kernel

private theorem box27034_8_gram424_run : box27034_8_gram352_right.bind (run row27034Orientation.signs 1 0x6120) = box27034_8_gram424_run0 :=
  box27034_8_gram424_run0_eq

private def box27034_8_gram424_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram424_run0 0 0 4 6 (-114671920349500) false).map Grid.toRows)
private def box27034_8_gram424_left : Option (Grid 12) := box27034_8_gram424_leftRows.map Grid.ofRows
private theorem box27034_8_gram424_left_eq : splitChild? row27034Orientation.signs box27034_8_gram424_run0 0 0 4 6 (-114671920349500) false = box27034_8_gram424_left := by decide +kernel

private def box27034_8_gram424_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram424_run0 0 0 4 6 (-114671920349500) true).map Grid.toRows)
private def box27034_8_gram424_right : Option (Grid 12) := box27034_8_gram424_rightRows.map Grid.ofRows
private theorem box27034_8_gram424_right_eq : splitChild? row27034Orientation.signs box27034_8_gram424_run0 0 0 4 6 (-114671920349500) true = box27034_8_gram424_right := by decide +kernel

private def box27034_8_gram425_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram424_left.bind (run row27034Orientation.signs 1 0x6394))).map Grid.toRows)
private def box27034_8_gram425_run0 : Option (Grid 12) := box27034_8_gram425_run0Rows.map Grid.ofRows
private theorem box27034_8_gram425_run0_eq : (box27034_8_gram424_left.bind (run row27034Orientation.signs 1 0x6394)) = box27034_8_gram425_run0 := by decide +kernel

private theorem box27034_8_gram425_run : box27034_8_gram424_left.bind (run row27034Orientation.signs 1 0x6394) = box27034_8_gram425_run0 :=
  box27034_8_gram425_run0_eq

private def box27034_8_gram425_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram425_run0 0 0 0 11 (160014801029818) false).map Grid.toRows)
private def box27034_8_gram425_left : Option (Grid 12) := box27034_8_gram425_leftRows.map Grid.ofRows
private theorem box27034_8_gram425_left_eq : splitChild? row27034Orientation.signs box27034_8_gram425_run0 0 0 0 11 (160014801029818) false = box27034_8_gram425_left := by decide +kernel

private def box27034_8_gram425_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram425_run0 0 0 0 11 (160014801029818) true).map Grid.toRows)
private def box27034_8_gram425_right : Option (Grid 12) := box27034_8_gram425_rightRows.map Grid.ofRows
private theorem box27034_8_gram425_right_eq : splitChild? row27034Orientation.signs box27034_8_gram425_run0 0 0 0 11 (160014801029818) true = box27034_8_gram425_right := by decide +kernel

private theorem box27034_8_gram426_run : box27034_8_gram425_left.bind (run row27034Orientation.signs 0 0x0) = box27034_8_gram425_left :=
  run_from_zero row27034Orientation.signs 0 box27034_8_gram425_left

private def box27034_8_gram426_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram425_left 0 0 0 6 (160892363325204) false).map Grid.toRows)
private def box27034_8_gram426_left : Option (Grid 12) := box27034_8_gram426_leftRows.map Grid.ofRows
private theorem box27034_8_gram426_left_eq : splitChild? row27034Orientation.signs box27034_8_gram425_left 0 0 0 6 (160892363325204) false = box27034_8_gram426_left := by decide +kernel

private def box27034_8_gram426_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram425_left 0 0 0 6 (160892363325204) true).map Grid.toRows)
private def box27034_8_gram426_right : Option (Grid 12) := box27034_8_gram426_rightRows.map Grid.ofRows
private theorem box27034_8_gram426_right_eq : splitChild? row27034Orientation.signs box27034_8_gram425_left 0 0 0 6 (160892363325204) true = box27034_8_gram426_right := by decide +kernel

private theorem box27034_8_gram427_run : box27034_8_gram426_left.bind (run row27034Orientation.signs 0 0x0) = box27034_8_gram426_left :=
  run_from_zero row27034Orientation.signs 0 box27034_8_gram426_left

private def box27034_8_gram427_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram426_left 0 0 4 6 (-160892363325204) false).map Grid.toRows)
private def box27034_8_gram427_left : Option (Grid 12) := box27034_8_gram427_leftRows.map Grid.ofRows
private theorem box27034_8_gram427_left_eq : splitChild? row27034Orientation.signs box27034_8_gram426_left 0 0 4 6 (-160892363325204) false = box27034_8_gram427_left := by decide +kernel

private def box27034_8_gram427_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram426_left 0 0 4 6 (-160892363325204) true).map Grid.toRows)
private def box27034_8_gram427_right : Option (Grid 12) := box27034_8_gram427_rightRows.map Grid.ofRows
private theorem box27034_8_gram427_right_eq : splitChild? row27034Orientation.signs box27034_8_gram426_left 0 0 4 6 (-160892363325204) true = box27034_8_gram427_right := by decide +kernel

private def box27034_8_gram428_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram427_left.bind (run row27034Orientation.signs 4 0x9364b49663946340))).map Grid.toRows)
private def box27034_8_gram428_run0 : Option (Grid 12) := box27034_8_gram428_run0Rows.map Grid.ofRows
private theorem box27034_8_gram428_run0_eq : (box27034_8_gram427_left.bind (run row27034Orientation.signs 4 0x9364b49663946340)) = box27034_8_gram428_run0 := by decide +kernel

private theorem box27034_8_gram428_run : box27034_8_gram427_left.bind (run row27034Orientation.signs 4 0x9364b49663946340) = box27034_8_gram428_run0 :=
  box27034_8_gram428_run0_eq

private def box27034_8_gram428_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram428_run0 0 0 0 11 (136465798394273) false).map Grid.toRows)
private def box27034_8_gram428_left : Option (Grid 12) := box27034_8_gram428_leftRows.map Grid.ofRows
private theorem box27034_8_gram428_left_eq : splitChild? row27034Orientation.signs box27034_8_gram428_run0 0 0 0 11 (136465798394273) false = box27034_8_gram428_left := by decide +kernel

private def box27034_8_gram428_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram428_run0 0 0 0 11 (136465798394273) true).map Grid.toRows)
private def box27034_8_gram428_right : Option (Grid 12) := box27034_8_gram428_rightRows.map Grid.ofRows
private theorem box27034_8_gram428_right_eq : splitChild? row27034Orientation.signs box27034_8_gram428_run0 0 0 0 11 (136465798394273) true = box27034_8_gram428_right := by decide +kernel

private def box27034_8_gram429_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram428_left.bind (run row27034Orientation.signs 1 0xb140))).map Grid.toRows)
private def box27034_8_gram429_run0 : Option (Grid 12) := box27034_8_gram429_run0Rows.map Grid.ofRows
private theorem box27034_8_gram429_run0_eq : (box27034_8_gram428_left.bind (run row27034Orientation.signs 1 0xb140)) = box27034_8_gram429_run0 := by decide +kernel

private theorem box27034_8_gram429_run : box27034_8_gram428_left.bind (run row27034Orientation.signs 1 0xb140) = box27034_8_gram429_run0 :=
  box27034_8_gram429_run0_eq

private def box27034_8_gram429_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram429_run0 0 0 0 6 (137782141837352) false).map Grid.toRows)
private def box27034_8_gram429_left : Option (Grid 12) := box27034_8_gram429_leftRows.map Grid.ofRows
private theorem box27034_8_gram429_left_eq : splitChild? row27034Orientation.signs box27034_8_gram429_run0 0 0 0 6 (137782141837352) false = box27034_8_gram429_left := by decide +kernel

private def box27034_8_gram429_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram429_run0 0 0 0 6 (137782141837352) true).map Grid.toRows)
private def box27034_8_gram429_right : Option (Grid 12) := box27034_8_gram429_rightRows.map Grid.ofRows
private theorem box27034_8_gram429_right_eq : splitChild? row27034Orientation.signs box27034_8_gram429_run0 0 0 0 6 (137782141837352) true = box27034_8_gram429_right := by decide +kernel

private def box27034_8_gram430_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram429_left.bind (run row27034Orientation.signs 32 0x32403210429692b4b9634231632132402140429692b3324142312140321042312140429692b342312140321042312140429692b3b9634231b410b3103210429621b0b1209364b26063406140))).map Grid.toRows)
private def box27034_8_gram430_run0 : Option (Grid 12) := box27034_8_gram430_run0Rows.map Grid.ofRows
private theorem box27034_8_gram430_run0_eq : (box27034_8_gram429_left.bind (run row27034Orientation.signs 32 0x32403210429692b4b9634231632132402140429692b3324142312140321042312140429692b342312140321042312140429692b3b9634231b410b3103210429621b0b1209364b26063406140)) = box27034_8_gram430_run0 := by decide +kernel

private def box27034_8_gram430_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram430_run0.bind (run row27034Orientation.signs 6 0x32403210429692b4b9634231))).map Grid.toRows)
private def box27034_8_gram430_run32 : Option (Grid 12) := box27034_8_gram430_run32Rows.map Grid.ofRows
private theorem box27034_8_gram430_run32_eq : (box27034_8_gram430_run0.bind (run row27034Orientation.signs 6 0x32403210429692b4b9634231)) = box27034_8_gram430_run32 := by decide +kernel

private theorem box27034_8_gram430_run : box27034_8_gram429_left.bind (run row27034Orientation.signs 38 0x32403210429692b4b9634231632132402140429692b3324142312140321042312140429692b342312140321042312140429692b3b9634231b410b3103210429621b0b1209364b26063406140) = box27034_8_gram430_run32 :=
  run_from_eq row27034Orientation.signs 32 6 0x32403210429692b4b9634231632132402140429692b3324142312140321042312140429692b342312140321042312140429692b3b9634231b410b3103210429621b0b1209364b26063406140 box27034_8_gram430_run0_eq (box27034_8_gram430_run32_eq)

def box27034_8_gram430 : Tree 12 := .close 38 0x32403210429692b4b9634231632132402140429692b3324142312140321042312140429692b342312140321042312140429692b3b9634231b410b3103210429621b0b1209364b26063406140
private theorem box27034_8_gram430_checked : box27034_8_gram430.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram429_left = true :=
  Tree.checkToFrom_close_eq box27034_8_gram430_run (by decide +kernel)

private def box27034_8_gram431_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram429_right.bind (run row27034Orientation.signs 21 0x32403210429692b4324142312140b410429692b3b9634231b120b3103210429621b0b260b16061206310))).map Grid.toRows)
private def box27034_8_gram431_run0 : Option (Grid 12) := box27034_8_gram431_run0Rows.map Grid.ofRows
private theorem box27034_8_gram431_run0_eq : (box27034_8_gram429_right.bind (run row27034Orientation.signs 21 0x32403210429692b4324142312140b410429692b3b9634231b120b3103210429621b0b260b16061206310)) = box27034_8_gram431_run0 := by decide +kernel

private theorem box27034_8_gram431_run : box27034_8_gram429_right.bind (run row27034Orientation.signs 21 0x32403210429692b4324142312140b410429692b3b9634231b120b3103210429621b0b260b16061206310) = box27034_8_gram431_run0 :=
  box27034_8_gram431_run0_eq

def box27034_8_gram431 : Tree 12 := .close 21 0x32403210429692b4324142312140b410429692b3b9634231b120b3103210429621b0b260b16061206310
private theorem box27034_8_gram431_checked : box27034_8_gram431.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram429_right = true :=
  Tree.checkToFrom_close_eq box27034_8_gram431_run (by decide +kernel)

def box27034_8_gram429 : Tree 12 := .split 1 0xb140 0 6 (137782141837352) box27034_8_gram430 box27034_8_gram431
private theorem box27034_8_gram429_checked : box27034_8_gram429.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram428_left = true :=
  Tree.checkToFrom_split_eq box27034_8_gram429_run box27034_8_gram429_left_eq box27034_8_gram429_right_eq box27034_8_gram430_checked box27034_8_gram431_checked

private def box27034_8_gram432_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram428_right.bind (run row27034Orientation.signs 8 0x4296b310321021b0b120b210b260b140))).map Grid.toRows)
private def box27034_8_gram432_run0 : Option (Grid 12) := box27034_8_gram432_run0Rows.map Grid.ofRows
private theorem box27034_8_gram432_run0_eq : (box27034_8_gram428_right.bind (run row27034Orientation.signs 8 0x4296b310321021b0b120b210b260b140)) = box27034_8_gram432_run0 := by decide +kernel

private theorem box27034_8_gram432_run : box27034_8_gram428_right.bind (run row27034Orientation.signs 8 0x4296b310321021b0b120b210b260b140) = box27034_8_gram432_run0 :=
  box27034_8_gram432_run0_eq

private def box27034_8_gram432_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram432_run0 0 0 0 6 (137782141837352) false).map Grid.toRows)
private def box27034_8_gram432_left : Option (Grid 12) := box27034_8_gram432_leftRows.map Grid.ofRows
private theorem box27034_8_gram432_left_eq : splitChild? row27034Orientation.signs box27034_8_gram432_run0 0 0 0 6 (137782141837352) false = box27034_8_gram432_left := by decide +kernel

private def box27034_8_gram432_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram432_run0 0 0 0 6 (137782141837352) true).map Grid.toRows)
private def box27034_8_gram432_right : Option (Grid 12) := box27034_8_gram432_rightRows.map Grid.ofRows
private theorem box27034_8_gram432_right_eq : splitChild? row27034Orientation.signs box27034_8_gram432_run0 0 0 0 6 (137782141837352) true = box27034_8_gram432_right := by decide +kernel

private def box27034_8_gram433_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram432_left.bind (run row27034Orientation.signs 25 0x32103240214042303210429692b4324142312140b4103210429692b3b963423121b0b120b3103210936421b0b260b1606340))).map Grid.toRows)
private def box27034_8_gram433_run0 : Option (Grid 12) := box27034_8_gram433_run0Rows.map Grid.ofRows
private theorem box27034_8_gram433_run0_eq : (box27034_8_gram432_left.bind (run row27034Orientation.signs 25 0x32103240214042303210429692b4324142312140b4103210429692b3b963423121b0b120b3103210936421b0b260b1606340)) = box27034_8_gram433_run0 := by decide +kernel

private theorem box27034_8_gram433_run : box27034_8_gram432_left.bind (run row27034Orientation.signs 25 0x32103240214042303210429692b4324142312140b4103210429692b3b963423121b0b120b3103210936421b0b260b1606340) = box27034_8_gram433_run0 :=
  box27034_8_gram433_run0_eq

def box27034_8_gram433 : Tree 12 := .close 25 0x32103240214042303210429692b4324142312140b4103210429692b3b963423121b0b120b3103210936421b0b260b1606340
private theorem box27034_8_gram433_checked : box27034_8_gram433.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram432_left = true :=
  Tree.checkToFrom_close_eq box27034_8_gram433_run (by decide +kernel)

private def box27034_8_gram434_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram432_right.bind (run row27034Orientation.signs 17 0x32403210429692b4324142312140b410429692b3b963423121b0b260b16063406120))).map Grid.toRows)
private def box27034_8_gram434_run0 : Option (Grid 12) := box27034_8_gram434_run0Rows.map Grid.ofRows
private theorem box27034_8_gram434_run0_eq : (box27034_8_gram432_right.bind (run row27034Orientation.signs 17 0x32403210429692b4324142312140b410429692b3b963423121b0b260b16063406120)) = box27034_8_gram434_run0 := by decide +kernel

private theorem box27034_8_gram434_run : box27034_8_gram432_right.bind (run row27034Orientation.signs 17 0x32403210429692b4324142312140b410429692b3b963423121b0b260b16063406120) = box27034_8_gram434_run0 :=
  box27034_8_gram434_run0_eq

def box27034_8_gram434 : Tree 12 := .close 17 0x32403210429692b4324142312140b410429692b3b963423121b0b260b16063406120
private theorem box27034_8_gram434_checked : box27034_8_gram434.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram432_right = true :=
  Tree.checkToFrom_close_eq box27034_8_gram434_run (by decide +kernel)

def box27034_8_gram432 : Tree 12 := .split 8 0x4296b310321021b0b120b210b260b140 0 6 (137782141837352) box27034_8_gram433 box27034_8_gram434
private theorem box27034_8_gram432_checked : box27034_8_gram432.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram428_right = true :=
  Tree.checkToFrom_split_eq box27034_8_gram432_run box27034_8_gram432_left_eq box27034_8_gram432_right_eq box27034_8_gram433_checked box27034_8_gram434_checked

def box27034_8_gram428 : Tree 12 := .split 4 0x9364b49663946340 0 11 (136465798394273) box27034_8_gram429 box27034_8_gram432
private theorem box27034_8_gram428_checked : box27034_8_gram428.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram427_left = true :=
  Tree.checkToFrom_split_eq box27034_8_gram428_run box27034_8_gram428_left_eq box27034_8_gram428_right_eq box27034_8_gram429_checked box27034_8_gram432_checked

private theorem box27034_8_gram435_run : box27034_8_gram427_right.bind (run row27034Orientation.signs 0 0x0) = box27034_8_gram427_right :=
  run_from_zero row27034Orientation.signs 0 box27034_8_gram427_right

private def box27034_8_gram435_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram427_right 0 0 0 11 (136465798394273) false).map Grid.toRows)
private def box27034_8_gram435_left : Option (Grid 12) := box27034_8_gram435_leftRows.map Grid.ofRows
private theorem box27034_8_gram435_left_eq : splitChild? row27034Orientation.signs box27034_8_gram427_right 0 0 0 11 (136465798394273) false = box27034_8_gram435_left := by decide +kernel

private def box27034_8_gram435_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram427_right 0 0 0 11 (136465798394273) true).map Grid.toRows)
private def box27034_8_gram435_right : Option (Grid 12) := box27034_8_gram435_rightRows.map Grid.ofRows
private theorem box27034_8_gram435_right_eq : splitChild? row27034Orientation.signs box27034_8_gram427_right 0 0 0 11 (136465798394273) true = box27034_8_gram435_right := by decide +kernel

private def box27034_8_gram436_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram435_left.bind (run row27034Orientation.signs 7 0x42314210321021b0b260b430b130))).map Grid.toRows)
private def box27034_8_gram436_run0 : Option (Grid 12) := box27034_8_gram436_run0Rows.map Grid.ofRows
private theorem box27034_8_gram436_run0_eq : (box27034_8_gram435_left.bind (run row27034Orientation.signs 7 0x42314210321021b0b260b430b130)) = box27034_8_gram436_run0 := by decide +kernel

private theorem box27034_8_gram436_run : box27034_8_gram435_left.bind (run row27034Orientation.signs 7 0x42314210321021b0b260b430b130) = box27034_8_gram436_run0 :=
  box27034_8_gram436_run0_eq

private def box27034_8_gram436_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram436_run0 0 0 0 6 (137782141837352) false).map Grid.toRows)
private def box27034_8_gram436_left : Option (Grid 12) := box27034_8_gram436_leftRows.map Grid.ofRows
private theorem box27034_8_gram436_left_eq : splitChild? row27034Orientation.signs box27034_8_gram436_run0 0 0 0 6 (137782141837352) false = box27034_8_gram436_left := by decide +kernel

private def box27034_8_gram436_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram436_run0 0 0 0 6 (137782141837352) true).map Grid.toRows)
private def box27034_8_gram436_right : Option (Grid 12) := box27034_8_gram436_rightRows.map Grid.ofRows
private theorem box27034_8_gram436_right_eq : splitChild? row27034Orientation.signs box27034_8_gram436_run0 0 0 0 6 (137782141837352) true = box27034_8_gram436_right := by decide +kernel

private def box27034_8_gram437_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram436_left.bind (run row27034Orientation.signs 9 0xb3103210936421b0b120631061b0b2606340))).map Grid.toRows)
private def box27034_8_gram437_run0 : Option (Grid 12) := box27034_8_gram437_run0Rows.map Grid.ofRows
private theorem box27034_8_gram437_run0_eq : (box27034_8_gram436_left.bind (run row27034Orientation.signs 9 0xb3103210936421b0b120631061b0b2606340)) = box27034_8_gram437_run0 := by decide +kernel

private theorem box27034_8_gram437_run : box27034_8_gram436_left.bind (run row27034Orientation.signs 9 0xb3103210936421b0b120631061b0b2606340) = box27034_8_gram437_run0 :=
  box27034_8_gram437_run0_eq

private def box27034_8_gram437_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram437_run0 0 0 4 6 (-137782141837352) false).map Grid.toRows)
private def box27034_8_gram437_left : Option (Grid 12) := box27034_8_gram437_leftRows.map Grid.ofRows
private theorem box27034_8_gram437_left_eq : splitChild? row27034Orientation.signs box27034_8_gram437_run0 0 0 4 6 (-137782141837352) false = box27034_8_gram437_left := by decide +kernel

private def box27034_8_gram437_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram437_run0 0 0 4 6 (-137782141837352) true).map Grid.toRows)
private def box27034_8_gram437_right : Option (Grid 12) := box27034_8_gram437_rightRows.map Grid.ofRows
private theorem box27034_8_gram437_right_eq : splitChild? row27034Orientation.signs box27034_8_gram437_run0 0 0 4 6 (-137782141837352) true = box27034_8_gram437_right := by decide +kernel

private def box27034_8_gram438_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram437_left.bind (run row27034Orientation.signs 14 0x6294926492b3b963b31063104296936492b3b9634260b16063406140))).map Grid.toRows)
private def box27034_8_gram438_run0 : Option (Grid 12) := box27034_8_gram438_run0Rows.map Grid.ofRows
private theorem box27034_8_gram438_run0_eq : (box27034_8_gram437_left.bind (run row27034Orientation.signs 14 0x6294926492b3b963b31063104296936492b3b9634260b16063406140)) = box27034_8_gram438_run0 := by decide +kernel

private theorem box27034_8_gram438_run : box27034_8_gram437_left.bind (run row27034Orientation.signs 14 0x6294926492b3b963b31063104296936492b3b9634260b16063406140) = box27034_8_gram438_run0 :=
  box27034_8_gram438_run0_eq

def box27034_8_gram438 : Tree 12 := .close 14 0x6294926492b3b963b31063104296936492b3b9634260b16063406140
private theorem box27034_8_gram438_checked : box27034_8_gram438.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram437_left = true :=
  Tree.checkToFrom_close_eq box27034_8_gram438_run (by decide +kernel)

private def box27034_8_gram439_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram437_right.bind (run row27034Orientation.signs 4 0x41b0b460b1606140))).map Grid.toRows)
private def box27034_8_gram439_run0 : Option (Grid 12) := box27034_8_gram439_run0Rows.map Grid.ofRows
private theorem box27034_8_gram439_run0_eq : (box27034_8_gram437_right.bind (run row27034Orientation.signs 4 0x41b0b460b1606140)) = box27034_8_gram439_run0 := by decide +kernel

private theorem box27034_8_gram439_run : box27034_8_gram437_right.bind (run row27034Orientation.signs 4 0x41b0b460b1606140) = box27034_8_gram439_run0 :=
  box27034_8_gram439_run0_eq

def box27034_8_gram439 : Tree 12 := .close 4 0x41b0b460b1606140
private theorem box27034_8_gram439_checked : box27034_8_gram439.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram437_right = true :=
  Tree.checkToFrom_close_eq box27034_8_gram439_run (by decide +kernel)

def box27034_8_gram437 : Tree 12 := .split 9 0xb3103210936421b0b120631061b0b2606340 4 6 (-137782141837352) box27034_8_gram438 box27034_8_gram439
private theorem box27034_8_gram437_checked : box27034_8_gram437.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram436_left = true :=
  Tree.checkToFrom_split_eq box27034_8_gram437_run box27034_8_gram437_left_eq box27034_8_gram437_right_eq box27034_8_gram438_checked box27034_8_gram439_checked

private def box27034_8_gram440_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram436_right.bind (run row27034Orientation.signs 14 0x429692b3b963b410b3103210936421b0b1206310b260634061406120))).map Grid.toRows)
private def box27034_8_gram440_run0 : Option (Grid 12) := box27034_8_gram440_run0Rows.map Grid.ofRows
private theorem box27034_8_gram440_run0_eq : (box27034_8_gram436_right.bind (run row27034Orientation.signs 14 0x429692b3b963b410b3103210936421b0b1206310b260634061406120)) = box27034_8_gram440_run0 := by decide +kernel

private theorem box27034_8_gram440_run : box27034_8_gram436_right.bind (run row27034Orientation.signs 14 0x429692b3b963b410b3103210936421b0b1206310b260634061406120) = box27034_8_gram440_run0 :=
  box27034_8_gram440_run0_eq

private def box27034_8_gram440_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram440_run0 0 0 4 6 (-137782141837352) false).map Grid.toRows)
private def box27034_8_gram440_left : Option (Grid 12) := box27034_8_gram440_leftRows.map Grid.ofRows
private theorem box27034_8_gram440_left_eq : splitChild? row27034Orientation.signs box27034_8_gram440_run0 0 0 4 6 (-137782141837352) false = box27034_8_gram440_left := by decide +kernel

private def box27034_8_gram440_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram440_run0 0 0 4 6 (-137782141837352) true).map Grid.toRows)
private def box27034_8_gram440_right : Option (Grid 12) := box27034_8_gram440_rightRows.map Grid.ofRows
private theorem box27034_8_gram440_right_eq : splitChild? row27034Orientation.signs box27034_8_gram440_run0 0 0 4 6 (-137782141837352) true = box27034_8_gram440_right := by decide +kernel

private def box27034_8_gram441_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram440_left.bind (run row27034Orientation.signs 6 0x6240429692b3b96342606340))).map Grid.toRows)
private def box27034_8_gram441_run0 : Option (Grid 12) := box27034_8_gram441_run0Rows.map Grid.ofRows
private theorem box27034_8_gram441_run0_eq : (box27034_8_gram440_left.bind (run row27034Orientation.signs 6 0x6240429692b3b96342606340)) = box27034_8_gram441_run0 := by decide +kernel

private theorem box27034_8_gram441_run : box27034_8_gram440_left.bind (run row27034Orientation.signs 6 0x6240429692b3b96342606340) = box27034_8_gram441_run0 :=
  box27034_8_gram441_run0_eq

def box27034_8_gram441 : Tree 12 := .close 6 0x6240429692b3b96342606340
private theorem box27034_8_gram441_checked : box27034_8_gram441.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram440_left = true :=
  Tree.checkToFrom_close_eq box27034_8_gram441_run (by decide +kernel)

private def box27034_8_gram442_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram440_right.bind (run row27034Orientation.signs 7 0xb294b96492b3b963b46042606340))).map Grid.toRows)
private def box27034_8_gram442_run0 : Option (Grid 12) := box27034_8_gram442_run0Rows.map Grid.ofRows
private theorem box27034_8_gram442_run0_eq : (box27034_8_gram440_right.bind (run row27034Orientation.signs 7 0xb294b96492b3b963b46042606340)) = box27034_8_gram442_run0 := by decide +kernel

private theorem box27034_8_gram442_run : box27034_8_gram440_right.bind (run row27034Orientation.signs 7 0xb294b96492b3b963b46042606340) = box27034_8_gram442_run0 :=
  box27034_8_gram442_run0_eq

def box27034_8_gram442 : Tree 12 := .close 7 0xb294b96492b3b963b46042606340
private theorem box27034_8_gram442_checked : box27034_8_gram442.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram440_right = true :=
  Tree.checkToFrom_close_eq box27034_8_gram442_run (by decide +kernel)

def box27034_8_gram440 : Tree 12 := .split 14 0x429692b3b963b410b3103210936421b0b1206310b260634061406120 4 6 (-137782141837352) box27034_8_gram441 box27034_8_gram442
private theorem box27034_8_gram440_checked : box27034_8_gram440.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram436_right = true :=
  Tree.checkToFrom_split_eq box27034_8_gram440_run box27034_8_gram440_left_eq box27034_8_gram440_right_eq box27034_8_gram441_checked box27034_8_gram442_checked

def box27034_8_gram436 : Tree 12 := .split 7 0x42314210321021b0b260b430b130 0 6 (137782141837352) box27034_8_gram437 box27034_8_gram440
private theorem box27034_8_gram436_checked : box27034_8_gram436.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram435_left = true :=
  Tree.checkToFrom_split_eq box27034_8_gram436_run box27034_8_gram436_left_eq box27034_8_gram436_right_eq box27034_8_gram437_checked box27034_8_gram440_checked

private def box27034_8_gram443_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram435_right.bind (run row27034Orientation.signs 11 0x423161b021b0b120b3104210321021b0b260b430b130))).map Grid.toRows)
private def box27034_8_gram443_run0 : Option (Grid 12) := box27034_8_gram443_run0Rows.map Grid.ofRows
private theorem box27034_8_gram443_run0_eq : (box27034_8_gram435_right.bind (run row27034Orientation.signs 11 0x423161b021b0b120b3104210321021b0b260b430b130)) = box27034_8_gram443_run0 := by decide +kernel

private theorem box27034_8_gram443_run : box27034_8_gram435_right.bind (run row27034Orientation.signs 11 0x423161b021b0b120b3104210321021b0b260b430b130) = box27034_8_gram443_run0 :=
  box27034_8_gram443_run0_eq

private def box27034_8_gram443_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram443_run0 0 0 0 6 (137782141837352) false).map Grid.toRows)
private def box27034_8_gram443_left : Option (Grid 12) := box27034_8_gram443_leftRows.map Grid.ofRows
private theorem box27034_8_gram443_left_eq : splitChild? row27034Orientation.signs box27034_8_gram443_run0 0 0 0 6 (137782141837352) false = box27034_8_gram443_left := by decide +kernel

private def box27034_8_gram443_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram443_run0 0 0 0 6 (137782141837352) true).map Grid.toRows)
private def box27034_8_gram443_right : Option (Grid 12) := box27034_8_gram443_rightRows.map Grid.ofRows
private theorem box27034_8_gram443_right_eq : splitChild? row27034Orientation.signs box27034_8_gram443_run0 0 0 0 6 (137782141837352) true = box27034_8_gram443_right := by decide +kernel

private def box27034_8_gram444_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram443_left.bind (run row27034Orientation.signs 4 0xb463b46063406310))).map Grid.toRows)
private def box27034_8_gram444_run0 : Option (Grid 12) := box27034_8_gram444_run0Rows.map Grid.ofRows
private theorem box27034_8_gram444_run0_eq : (box27034_8_gram443_left.bind (run row27034Orientation.signs 4 0xb463b46063406310)) = box27034_8_gram444_run0 := by decide +kernel

private theorem box27034_8_gram444_run : box27034_8_gram443_left.bind (run row27034Orientation.signs 4 0xb463b46063406310) = box27034_8_gram444_run0 :=
  box27034_8_gram444_run0_eq

def box27034_8_gram444 : Tree 12 := .close 4 0xb463b46063406310
private theorem box27034_8_gram444_checked : box27034_8_gram444.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram443_left = true :=
  Tree.checkToFrom_close_eq box27034_8_gram444_run (by decide +kernel)

private def box27034_8_gram445_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram443_right.bind (run row27034Orientation.signs 14 0x429692b3b963b31093646310321061b021b0b2604260b16063406120))).map Grid.toRows)
private def box27034_8_gram445_run0 : Option (Grid 12) := box27034_8_gram445_run0Rows.map Grid.ofRows
private theorem box27034_8_gram445_run0_eq : (box27034_8_gram443_right.bind (run row27034Orientation.signs 14 0x429692b3b963b31093646310321061b021b0b2604260b16063406120)) = box27034_8_gram445_run0 := by decide +kernel

private theorem box27034_8_gram445_run : box27034_8_gram443_right.bind (run row27034Orientation.signs 14 0x429692b3b963b31093646310321061b021b0b2604260b16063406120) = box27034_8_gram445_run0 :=
  box27034_8_gram445_run0_eq

def box27034_8_gram445 : Tree 12 := .close 14 0x429692b3b963b31093646310321061b021b0b2604260b16063406120
private theorem box27034_8_gram445_checked : box27034_8_gram445.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram443_right = true :=
  Tree.checkToFrom_close_eq box27034_8_gram445_run (by decide +kernel)

def box27034_8_gram443 : Tree 12 := .split 11 0x423161b021b0b120b3104210321021b0b260b430b130 0 6 (137782141837352) box27034_8_gram444 box27034_8_gram445
private theorem box27034_8_gram443_checked : box27034_8_gram443.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram435_right = true :=
  Tree.checkToFrom_split_eq box27034_8_gram443_run box27034_8_gram443_left_eq box27034_8_gram443_right_eq box27034_8_gram444_checked box27034_8_gram445_checked

def box27034_8_gram435 : Tree 12 := .split 0 0x0 0 11 (136465798394273) box27034_8_gram436 box27034_8_gram443
private theorem box27034_8_gram435_checked : box27034_8_gram435.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram427_right = true :=
  Tree.checkToFrom_split_eq box27034_8_gram435_run box27034_8_gram435_left_eq box27034_8_gram435_right_eq box27034_8_gram436_checked box27034_8_gram443_checked

def box27034_8_gram427 : Tree 12 := .split 0 0x0 4 6 (-160892363325204) box27034_8_gram428 box27034_8_gram435
private theorem box27034_8_gram427_checked : box27034_8_gram427.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram426_left = true :=
  Tree.checkToFrom_split_eq box27034_8_gram427_run box27034_8_gram427_left_eq box27034_8_gram427_right_eq box27034_8_gram428_checked box27034_8_gram435_checked

private def box27034_8_gram446_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram426_right.bind (run row27034Orientation.signs 6 0xb3104261b120b26061406120))).map Grid.toRows)
private def box27034_8_gram446_run0 : Option (Grid 12) := box27034_8_gram446_run0Rows.map Grid.ofRows
private theorem box27034_8_gram446_run0_eq : (box27034_8_gram426_right.bind (run row27034Orientation.signs 6 0xb3104261b120b26061406120)) = box27034_8_gram446_run0 := by decide +kernel

private theorem box27034_8_gram446_run : box27034_8_gram426_right.bind (run row27034Orientation.signs 6 0xb3104261b120b26061406120) = box27034_8_gram446_run0 :=
  box27034_8_gram446_run0_eq

private def box27034_8_gram446_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram446_run0 0 0 4 6 (-160892363325204) false).map Grid.toRows)
private def box27034_8_gram446_left : Option (Grid 12) := box27034_8_gram446_leftRows.map Grid.ofRows
private theorem box27034_8_gram446_left_eq : splitChild? row27034Orientation.signs box27034_8_gram446_run0 0 0 4 6 (-160892363325204) false = box27034_8_gram446_left := by decide +kernel

private def box27034_8_gram446_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram446_run0 0 0 4 6 (-160892363325204) true).map Grid.toRows)
private def box27034_8_gram446_right : Option (Grid 12) := box27034_8_gram446_rightRows.map Grid.ofRows
private theorem box27034_8_gram446_right_eq : splitChild? row27034Orientation.signs box27034_8_gram446_run0 0 0 4 6 (-160892363325204) true = box27034_8_gram446_right := by decide +kernel

private def box27034_8_gram447_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram446_left.bind (run row27034Orientation.signs 32 0x42303210429692b3b96332416431614021404230b3106310321042963296936492b3b963643142316031b260216063406140b12032104296936464316031b260216061406310603163946140))).map Grid.toRows)
private def box27034_8_gram447_run0 : Option (Grid 12) := box27034_8_gram447_run0Rows.map Grid.ofRows
private theorem box27034_8_gram447_run0_eq : (box27034_8_gram446_left.bind (run row27034Orientation.signs 32 0x42303210429692b3b96332416431614021404230b3106310321042963296936492b3b963643142316031b260216063406140b12032104296936464316031b260216061406310603163946140)) = box27034_8_gram447_run0 := by decide +kernel

private def box27034_8_gram447_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram447_run0.bind (run row27034Orientation.signs 6 0x42303210429692b3b9633241))).map Grid.toRows)
private def box27034_8_gram447_run32 : Option (Grid 12) := box27034_8_gram447_run32Rows.map Grid.ofRows
private theorem box27034_8_gram447_run32_eq : (box27034_8_gram447_run0.bind (run row27034Orientation.signs 6 0x42303210429692b3b9633241)) = box27034_8_gram447_run32 := by decide +kernel

private theorem box27034_8_gram447_run : box27034_8_gram446_left.bind (run row27034Orientation.signs 38 0x42303210429692b3b96332416431614021404230b3106310321042963296936492b3b963643142316031b260216063406140b12032104296936464316031b260216061406310603163946140) = box27034_8_gram447_run32 :=
  run_from_eq row27034Orientation.signs 32 6 0x42303210429692b3b96332416431614021404230b3106310321042963296936492b3b963643142316031b260216063406140b12032104296936464316031b260216061406310603163946140 box27034_8_gram447_run0_eq (box27034_8_gram447_run32_eq)

def box27034_8_gram447 : Tree 12 := .close 38 0x42303210429692b3b96332416431614021404230b3106310321042963296936492b3b963643142316031b260216063406140b12032104296936464316031b260216061406310603163946140
private theorem box27034_8_gram447_checked : box27034_8_gram447.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram446_left = true :=
  Tree.checkToFrom_close_eq box27034_8_gram447_run (by decide +kernel)

private def box27034_8_gram448_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram446_right.bind (run row27034Orientation.signs 2 0x93646340))).map Grid.toRows)
private def box27034_8_gram448_run0 : Option (Grid 12) := box27034_8_gram448_run0Rows.map Grid.ofRows
private theorem box27034_8_gram448_run0_eq : (box27034_8_gram446_right.bind (run row27034Orientation.signs 2 0x93646340)) = box27034_8_gram448_run0 := by decide +kernel

private theorem box27034_8_gram448_run : box27034_8_gram446_right.bind (run row27034Orientation.signs 2 0x93646340) = box27034_8_gram448_run0 :=
  box27034_8_gram448_run0_eq

private def box27034_8_gram448_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram448_run0 0 0 0 11 (136465798394273) false).map Grid.toRows)
private def box27034_8_gram448_left : Option (Grid 12) := box27034_8_gram448_leftRows.map Grid.ofRows
private theorem box27034_8_gram448_left_eq : splitChild? row27034Orientation.signs box27034_8_gram448_run0 0 0 0 11 (136465798394273) false = box27034_8_gram448_left := by decide +kernel

private def box27034_8_gram448_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram448_run0 0 0 0 11 (136465798394273) true).map Grid.toRows)
private def box27034_8_gram448_right : Option (Grid 12) := box27034_8_gram448_rightRows.map Grid.ofRows
private theorem box27034_8_gram448_right_eq : splitChild? row27034Orientation.signs box27034_8_gram448_run0 0 0 0 11 (136465798394273) true = box27034_8_gram448_right := by decide +kernel

private def box27034_8_gram449_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram448_left.bind (run row27034Orientation.signs 2 0xb430b130))).map Grid.toRows)
private def box27034_8_gram449_run0 : Option (Grid 12) := box27034_8_gram449_run0Rows.map Grid.ofRows
private theorem box27034_8_gram449_run0_eq : (box27034_8_gram448_left.bind (run row27034Orientation.signs 2 0xb430b130)) = box27034_8_gram449_run0 := by decide +kernel

private theorem box27034_8_gram449_run : box27034_8_gram448_left.bind (run row27034Orientation.signs 2 0xb430b130) = box27034_8_gram449_run0 :=
  box27034_8_gram449_run0_eq

private def box27034_8_gram449_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram449_run0 0 0 0 6 (184002584813056) false).map Grid.toRows)
private def box27034_8_gram449_left : Option (Grid 12) := box27034_8_gram449_leftRows.map Grid.ofRows
private theorem box27034_8_gram449_left_eq : splitChild? row27034Orientation.signs box27034_8_gram449_run0 0 0 0 6 (184002584813056) false = box27034_8_gram449_left := by decide +kernel

private def box27034_8_gram449_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram449_run0 0 0 0 6 (184002584813056) true).map Grid.toRows)
private def box27034_8_gram449_right : Option (Grid 12) := box27034_8_gram449_rightRows.map Grid.ofRows
private theorem box27034_8_gram449_right_eq : splitChild? row27034Orientation.signs box27034_8_gram449_run0 0 0 0 6 (184002584813056) true = box27034_8_gram449_right := by decide +kernel

private def box27034_8_gram450_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram449_left.bind (run row27034Orientation.signs 8 0xb410b3104231b120321032b021b0b260))).map Grid.toRows)
private def box27034_8_gram450_run0 : Option (Grid 12) := box27034_8_gram450_run0Rows.map Grid.ofRows
private theorem box27034_8_gram450_run0_eq : (box27034_8_gram449_left.bind (run row27034Orientation.signs 8 0xb410b3104231b120321032b021b0b260)) = box27034_8_gram450_run0 := by decide +kernel

private theorem box27034_8_gram450_run : box27034_8_gram449_left.bind (run row27034Orientation.signs 8 0xb410b3104231b120321032b021b0b260) = box27034_8_gram450_run0 :=
  box27034_8_gram450_run0_eq

private def box27034_8_gram450_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram450_run0 0 0 4 6 (-137782141837352) false).map Grid.toRows)
private def box27034_8_gram450_left : Option (Grid 12) := box27034_8_gram450_leftRows.map Grid.ofRows
private theorem box27034_8_gram450_left_eq : splitChild? row27034Orientation.signs box27034_8_gram450_run0 0 0 4 6 (-137782141837352) false = box27034_8_gram450_left := by decide +kernel

private def box27034_8_gram450_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram450_run0 0 0 4 6 (-137782141837352) true).map Grid.toRows)
private def box27034_8_gram450_right : Option (Grid 12) := box27034_8_gram450_rightRows.map Grid.ofRows
private theorem box27034_8_gram450_right_eq : splitChild? row27034Orientation.signs box27034_8_gram450_run0 0 0 4 6 (-137782141837352) true = box27034_8_gram450_right := by decide +kernel

private def box27034_8_gram451_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram450_left.bind (run row27034Orientation.signs 11 0x4230321042963296936492b3b96321b0639493646340))).map Grid.toRows)
private def box27034_8_gram451_run0 : Option (Grid 12) := box27034_8_gram451_run0Rows.map Grid.ofRows
private theorem box27034_8_gram451_run0_eq : (box27034_8_gram450_left.bind (run row27034Orientation.signs 11 0x4230321042963296936492b3b96321b0639493646340)) = box27034_8_gram451_run0 := by decide +kernel

private theorem box27034_8_gram451_run : box27034_8_gram450_left.bind (run row27034Orientation.signs 11 0x4230321042963296936492b3b96321b0639493646340) = box27034_8_gram451_run0 :=
  box27034_8_gram451_run0_eq

def box27034_8_gram451 : Tree 12 := .close 11 0x4230321042963296936492b3b96321b0639493646340
private theorem box27034_8_gram451_checked : box27034_8_gram451.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram450_left = true :=
  Tree.checkToFrom_close_eq box27034_8_gram451_run (by decide +kernel)

private def box27034_8_gram452_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram450_right.bind (run row27034Orientation.signs 8 0x429692b4b96492b3b963b46042606340))).map Grid.toRows)
private def box27034_8_gram452_run0 : Option (Grid 12) := box27034_8_gram452_run0Rows.map Grid.ofRows
private theorem box27034_8_gram452_run0_eq : (box27034_8_gram450_right.bind (run row27034Orientation.signs 8 0x429692b4b96492b3b963b46042606340)) = box27034_8_gram452_run0 := by decide +kernel

private theorem box27034_8_gram452_run : box27034_8_gram450_right.bind (run row27034Orientation.signs 8 0x429692b4b96492b3b963b46042606340) = box27034_8_gram452_run0 :=
  box27034_8_gram452_run0_eq

def box27034_8_gram452 : Tree 12 := .close 8 0x429692b4b96492b3b963b46042606340
private theorem box27034_8_gram452_checked : box27034_8_gram452.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram450_right = true :=
  Tree.checkToFrom_close_eq box27034_8_gram452_run (by decide +kernel)

def box27034_8_gram450 : Tree 12 := .split 8 0xb410b3104231b120321032b021b0b260 4 6 (-137782141837352) box27034_8_gram451 box27034_8_gram452
private theorem box27034_8_gram450_checked : box27034_8_gram450.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram449_left = true :=
  Tree.checkToFrom_split_eq box27034_8_gram450_run box27034_8_gram450_left_eq box27034_8_gram450_right_eq box27034_8_gram451_checked box27034_8_gram452_checked

private def box27034_8_gram453_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram449_right.bind (run row27034Orientation.signs 21 0x429692b4b96442312140b420b410429692b3b963423121b0b120b3103210936421b0b260b16063406120))).map Grid.toRows)
private def box27034_8_gram453_run0 : Option (Grid 12) := box27034_8_gram453_run0Rows.map Grid.ofRows
private theorem box27034_8_gram453_run0_eq : (box27034_8_gram449_right.bind (run row27034Orientation.signs 21 0x429692b4b96442312140b420b410429692b3b963423121b0b120b3103210936421b0b260b16063406120)) = box27034_8_gram453_run0 := by decide +kernel

private theorem box27034_8_gram453_run : box27034_8_gram449_right.bind (run row27034Orientation.signs 21 0x429692b4b96442312140b420b410429692b3b963423121b0b120b3103210936421b0b260b16063406120) = box27034_8_gram453_run0 :=
  box27034_8_gram453_run0_eq

def box27034_8_gram453 : Tree 12 := .close 21 0x429692b4b96442312140b420b410429692b3b963423121b0b120b3103210936421b0b260b16063406120
private theorem box27034_8_gram453_checked : box27034_8_gram453.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram449_right = true :=
  Tree.checkToFrom_close_eq box27034_8_gram453_run (by decide +kernel)

def box27034_8_gram449 : Tree 12 := .split 2 0xb430b130 0 6 (184002584813056) box27034_8_gram450 box27034_8_gram453
private theorem box27034_8_gram449_checked : box27034_8_gram449.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram448_left = true :=
  Tree.checkToFrom_split_eq box27034_8_gram449_run box27034_8_gram449_left_eq box27034_8_gram449_right_eq box27034_8_gram450_checked box27034_8_gram453_checked

private def box27034_8_gram454_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram448_right.bind (run row27034Orientation.signs 24 0x31203240429692b3324142312140321042312140429692b3b964423132b0b410b310321021b0b120b210b260b430b130))).map Grid.toRows)
private def box27034_8_gram454_run0 : Option (Grid 12) := box27034_8_gram454_run0Rows.map Grid.ofRows
private theorem box27034_8_gram454_run0_eq : (box27034_8_gram448_right.bind (run row27034Orientation.signs 24 0x31203240429692b3324142312140321042312140429692b3b964423132b0b410b310321021b0b120b210b260b430b130)) = box27034_8_gram454_run0 := by decide +kernel

private theorem box27034_8_gram454_run : box27034_8_gram448_right.bind (run row27034Orientation.signs 24 0x31203240429692b3324142312140321042312140429692b3b964423132b0b410b310321021b0b120b210b260b430b130) = box27034_8_gram454_run0 :=
  box27034_8_gram454_run0_eq

def box27034_8_gram454 : Tree 12 := .close 24 0x31203240429692b3324142312140321042312140429692b3b964423132b0b410b310321021b0b120b210b260b430b130
private theorem box27034_8_gram454_checked : box27034_8_gram454.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram448_right = true :=
  Tree.checkToFrom_close_eq box27034_8_gram454_run (by decide +kernel)

def box27034_8_gram448 : Tree 12 := .split 2 0x93646340 0 11 (136465798394273) box27034_8_gram449 box27034_8_gram454
private theorem box27034_8_gram448_checked : box27034_8_gram448.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram446_right = true :=
  Tree.checkToFrom_split_eq box27034_8_gram448_run box27034_8_gram448_left_eq box27034_8_gram448_right_eq box27034_8_gram449_checked box27034_8_gram454_checked

def box27034_8_gram446 : Tree 12 := .split 6 0xb3104261b120b26061406120 4 6 (-160892363325204) box27034_8_gram447 box27034_8_gram448
private theorem box27034_8_gram446_checked : box27034_8_gram446.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram426_right = true :=
  Tree.checkToFrom_split_eq box27034_8_gram446_run box27034_8_gram446_left_eq box27034_8_gram446_right_eq box27034_8_gram447_checked box27034_8_gram448_checked

def box27034_8_gram426 : Tree 12 := .split 0 0x0 0 6 (160892363325204) box27034_8_gram427 box27034_8_gram446
private theorem box27034_8_gram426_checked : box27034_8_gram426.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram425_left = true :=
  Tree.checkToFrom_split_eq box27034_8_gram426_run box27034_8_gram426_left_eq box27034_8_gram426_right_eq box27034_8_gram427_checked box27034_8_gram446_checked

private def box27034_8_gram455_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram425_right.bind (run row27034Orientation.signs 5 0xb210b143b310b430b120))).map Grid.toRows)
private def box27034_8_gram455_run0 : Option (Grid 12) := box27034_8_gram455_run0Rows.map Grid.ofRows
private theorem box27034_8_gram455_run0_eq : (box27034_8_gram425_right.bind (run row27034Orientation.signs 5 0xb210b143b310b430b120)) = box27034_8_gram455_run0 := by decide +kernel

private theorem box27034_8_gram455_run : box27034_8_gram425_right.bind (run row27034Orientation.signs 5 0xb210b143b310b430b120) = box27034_8_gram455_run0 :=
  box27034_8_gram455_run0_eq

private def box27034_8_gram455_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram455_run0 0 0 0 6 (160892363325204) false).map Grid.toRows)
private def box27034_8_gram455_left : Option (Grid 12) := box27034_8_gram455_leftRows.map Grid.ofRows
private theorem box27034_8_gram455_left_eq : splitChild? row27034Orientation.signs box27034_8_gram455_run0 0 0 0 6 (160892363325204) false = box27034_8_gram455_left := by decide +kernel

private def box27034_8_gram455_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram455_run0 0 0 0 6 (160892363325204) true).map Grid.toRows)
private def box27034_8_gram455_right : Option (Grid 12) := box27034_8_gram455_rightRows.map Grid.ofRows
private theorem box27034_8_gram455_right_eq : splitChild? row27034Orientation.signs box27034_8_gram455_run0 0 0 0 6 (160892363325204) true = box27034_8_gram455_right := by decide +kernel

private def box27034_8_gram456_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram455_left.bind (run row27034Orientation.signs 2 0xb120b260))).map Grid.toRows)
private def box27034_8_gram456_run0 : Option (Grid 12) := box27034_8_gram456_run0Rows.map Grid.ofRows
private theorem box27034_8_gram456_run0_eq : (box27034_8_gram455_left.bind (run row27034Orientation.signs 2 0xb120b260)) = box27034_8_gram456_run0 := by decide +kernel

private theorem box27034_8_gram456_run : box27034_8_gram455_left.bind (run row27034Orientation.signs 2 0xb120b260) = box27034_8_gram456_run0 :=
  box27034_8_gram456_run0_eq

private def box27034_8_gram456_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram456_run0 0 0 4 6 (-160892363325204) false).map Grid.toRows)
private def box27034_8_gram456_left : Option (Grid 12) := box27034_8_gram456_leftRows.map Grid.ofRows
private theorem box27034_8_gram456_left_eq : splitChild? row27034Orientation.signs box27034_8_gram456_run0 0 0 4 6 (-160892363325204) false = box27034_8_gram456_left := by decide +kernel

private def box27034_8_gram456_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram456_run0 0 0 4 6 (-160892363325204) true).map Grid.toRows)
private def box27034_8_gram456_right : Option (Grid 12) := box27034_8_gram456_rightRows.map Grid.ofRows
private theorem box27034_8_gram456_right_eq : splitChild? row27034Orientation.signs box27034_8_gram456_run0 0 0 4 6 (-160892363325204) true = box27034_8_gram456_right := by decide +kernel

private def box27034_8_gram457_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram456_left.bind (run row27034Orientation.signs 3 0x936463946340))).map Grid.toRows)
private def box27034_8_gram457_run0 : Option (Grid 12) := box27034_8_gram457_run0Rows.map Grid.ofRows
private theorem box27034_8_gram457_run0_eq : (box27034_8_gram456_left.bind (run row27034Orientation.signs 3 0x936463946340)) = box27034_8_gram457_run0 := by decide +kernel

private theorem box27034_8_gram457_run : box27034_8_gram456_left.bind (run row27034Orientation.signs 3 0x936463946340) = box27034_8_gram457_run0 :=
  box27034_8_gram457_run0_eq

private def box27034_8_gram457_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram457_run0 0 0 0 11 (183563803665363) false).map Grid.toRows)
private def box27034_8_gram457_left : Option (Grid 12) := box27034_8_gram457_leftRows.map Grid.ofRows
private theorem box27034_8_gram457_left_eq : splitChild? row27034Orientation.signs box27034_8_gram457_run0 0 0 0 11 (183563803665363) false = box27034_8_gram457_left := by decide +kernel

private def box27034_8_gram457_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram457_run0 0 0 0 11 (183563803665363) true).map Grid.toRows)
private def box27034_8_gram457_right : Option (Grid 12) := box27034_8_gram457_rightRows.map Grid.ofRows
private theorem box27034_8_gram457_right_eq : splitChild? row27034Orientation.signs box27034_8_gram457_run0 0 0 0 11 (183563803665363) true = box27034_8_gram457_right := by decide +kernel

private def box27034_8_gram458_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram457_left.bind (run row27034Orientation.signs 32 0x321032402140429692b3b963b943b2613241423161b02140321092b693b4b963b94342312140b410b310321042b6b431423121b0b120b210321042b621b0b260b430b130))).map Grid.toRows)
private def box27034_8_gram458_run0 : Option (Grid 12) := box27034_8_gram458_run0Rows.map Grid.ofRows
private theorem box27034_8_gram458_run0_eq : (box27034_8_gram457_left.bind (run row27034Orientation.signs 32 0x321032402140429692b3b963b943b2613241423161b02140321092b693b4b963b94342312140b410b310321042b6b431423121b0b120b210321042b621b0b260b430b130)) = box27034_8_gram458_run0 := by decide +kernel

private def box27034_8_gram458_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram458_run0.bind (run row27034Orientation.signs 2 0x32103240))).map Grid.toRows)
private def box27034_8_gram458_run32 : Option (Grid 12) := box27034_8_gram458_run32Rows.map Grid.ofRows
private theorem box27034_8_gram458_run32_eq : (box27034_8_gram458_run0.bind (run row27034Orientation.signs 2 0x32103240)) = box27034_8_gram458_run32 := by decide +kernel

private theorem box27034_8_gram458_run : box27034_8_gram457_left.bind (run row27034Orientation.signs 34 0x321032402140429692b3b963b943b2613241423161b02140321092b693b4b963b94342312140b410b310321042b6b431423121b0b120b210321042b621b0b260b430b130) = box27034_8_gram458_run32 :=
  run_from_eq row27034Orientation.signs 32 2 0x321032402140429692b3b963b943b2613241423161b02140321092b693b4b963b94342312140b410b310321042b6b431423121b0b120b210321042b621b0b260b430b130 box27034_8_gram458_run0_eq (box27034_8_gram458_run32_eq)

def box27034_8_gram458 : Tree 12 := .close 34 0x321032402140429692b3b963b943b2613241423161b02140321092b693b4b963b94342312140b410b310321042b6b431423121b0b120b210321042b621b0b260b430b130
private theorem box27034_8_gram458_checked : box27034_8_gram458.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram457_left = true :=
  Tree.checkToFrom_close_eq box27034_8_gram458_run (by decide +kernel)

private def box27034_8_gram459_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram457_right.bind (run row27034Orientation.signs 1 0xb130))).map Grid.toRows)
private def box27034_8_gram459_run0 : Option (Grid 12) := box27034_8_gram459_run0Rows.map Grid.ofRows
private theorem box27034_8_gram459_run0_eq : (box27034_8_gram457_right.bind (run row27034Orientation.signs 1 0xb130)) = box27034_8_gram459_run0 := by decide +kernel

private theorem box27034_8_gram459_run : box27034_8_gram457_right.bind (run row27034Orientation.signs 1 0xb130) = box27034_8_gram459_run0 :=
  box27034_8_gram459_run0_eq

def box27034_8_gram459 : Tree 12 := .close 1 0xb130
private theorem box27034_8_gram459_checked : box27034_8_gram459.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram457_right = true :=
  Tree.checkToFrom_close_eq box27034_8_gram459_run (by decide +kernel)

def box27034_8_gram457 : Tree 12 := .split 3 0x936463946340 0 11 (183563803665363) box27034_8_gram458 box27034_8_gram459
private theorem box27034_8_gram457_checked : box27034_8_gram457.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram456_left = true :=
  Tree.checkToFrom_split_eq box27034_8_gram457_run box27034_8_gram457_left_eq box27034_8_gram457_right_eq box27034_8_gram458_checked box27034_8_gram459_checked

private theorem box27034_8_gram460_run : box27034_8_gram456_right.bind (run row27034Orientation.signs 0 0x0) = box27034_8_gram456_right :=
  run_from_zero row27034Orientation.signs 0 box27034_8_gram456_right

private def box27034_8_gram460_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram456_right 0 0 0 11 (183563803665363) false).map Grid.toRows)
private def box27034_8_gram460_left : Option (Grid 12) := box27034_8_gram460_leftRows.map Grid.ofRows
private theorem box27034_8_gram460_left_eq : splitChild? row27034Orientation.signs box27034_8_gram456_right 0 0 0 11 (183563803665363) false = box27034_8_gram460_left := by decide +kernel

private def box27034_8_gram460_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram456_right 0 0 0 11 (183563803665363) true).map Grid.toRows)
private def box27034_8_gram460_right : Option (Grid 12) := box27034_8_gram460_rightRows.map Grid.ofRows
private theorem box27034_8_gram460_right_eq : splitChild? row27034Orientation.signs box27034_8_gram456_right 0 0 0 11 (183563803665363) true = box27034_8_gram460_right := by decide +kernel

private def box27034_8_gram461_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram460_left.bind (run row27034Orientation.signs 13 0x40323241423121b03240b1204210321042b621b0b460b260b410))).map Grid.toRows)
private def box27034_8_gram461_run0 : Option (Grid 12) := box27034_8_gram461_run0Rows.map Grid.ofRows
private theorem box27034_8_gram461_run0_eq : (box27034_8_gram460_left.bind (run row27034Orientation.signs 13 0x40323241423121b03240b1204210321042b621b0b460b260b410)) = box27034_8_gram461_run0 := by decide +kernel

private theorem box27034_8_gram461_run : box27034_8_gram460_left.bind (run row27034Orientation.signs 13 0x40323241423121b03240b1204210321042b621b0b460b260b410) = box27034_8_gram461_run0 :=
  box27034_8_gram461_run0_eq

def box27034_8_gram461 : Tree 12 := .close 13 0x40323241423121b03240b1204210321042b621b0b460b260b410
private theorem box27034_8_gram461_checked : box27034_8_gram461.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram460_left = true :=
  Tree.checkToFrom_close_eq box27034_8_gram461_run (by decide +kernel)

private def box27034_8_gram462_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram460_right.bind (run row27034Orientation.signs 1 0xb130))).map Grid.toRows)
private def box27034_8_gram462_run0 : Option (Grid 12) := box27034_8_gram462_run0Rows.map Grid.ofRows
private theorem box27034_8_gram462_run0_eq : (box27034_8_gram460_right.bind (run row27034Orientation.signs 1 0xb130)) = box27034_8_gram462_run0 := by decide +kernel

private theorem box27034_8_gram462_run : box27034_8_gram460_right.bind (run row27034Orientation.signs 1 0xb130) = box27034_8_gram462_run0 :=
  box27034_8_gram462_run0_eq

def box27034_8_gram462 : Tree 12 := .close 1 0xb130
private theorem box27034_8_gram462_checked : box27034_8_gram462.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram460_right = true :=
  Tree.checkToFrom_close_eq box27034_8_gram462_run (by decide +kernel)

def box27034_8_gram460 : Tree 12 := .split 0 0x0 0 11 (183563803665363) box27034_8_gram461 box27034_8_gram462
private theorem box27034_8_gram460_checked : box27034_8_gram460.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram456_right = true :=
  Tree.checkToFrom_split_eq box27034_8_gram460_run box27034_8_gram460_left_eq box27034_8_gram460_right_eq box27034_8_gram461_checked box27034_8_gram462_checked

def box27034_8_gram456 : Tree 12 := .split 2 0xb120b260 4 6 (-160892363325204) box27034_8_gram457 box27034_8_gram460
private theorem box27034_8_gram456_checked : box27034_8_gram456.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram455_left = true :=
  Tree.checkToFrom_split_eq box27034_8_gram456_run box27034_8_gram456_left_eq box27034_8_gram456_right_eq box27034_8_gram457_checked box27034_8_gram460_checked

private def box27034_8_gram463_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram455_right.bind (run row27034Orientation.signs 5 0x612021b6b16061406120))).map Grid.toRows)
private def box27034_8_gram463_run0 : Option (Grid 12) := box27034_8_gram463_run0Rows.map Grid.ofRows
private theorem box27034_8_gram463_run0_eq : (box27034_8_gram455_right.bind (run row27034Orientation.signs 5 0x612021b6b16061406120)) = box27034_8_gram463_run0 := by decide +kernel

private theorem box27034_8_gram463_run : box27034_8_gram455_right.bind (run row27034Orientation.signs 5 0x612021b6b16061406120) = box27034_8_gram463_run0 :=
  box27034_8_gram463_run0_eq

def box27034_8_gram463 : Tree 12 := .close 5 0x612021b6b16061406120
private theorem box27034_8_gram463_checked : box27034_8_gram463.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram455_right = true :=
  Tree.checkToFrom_close_eq box27034_8_gram463_run (by decide +kernel)

def box27034_8_gram455 : Tree 12 := .split 5 0xb210b143b310b430b120 0 6 (160892363325204) box27034_8_gram456 box27034_8_gram463
private theorem box27034_8_gram455_checked : box27034_8_gram455.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram425_right = true :=
  Tree.checkToFrom_split_eq box27034_8_gram455_run box27034_8_gram455_left_eq box27034_8_gram455_right_eq box27034_8_gram456_checked box27034_8_gram463_checked

def box27034_8_gram425 : Tree 12 := .split 1 0x6394 0 11 (160014801029818) box27034_8_gram426 box27034_8_gram455
private theorem box27034_8_gram425_checked : box27034_8_gram425.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram424_left = true :=
  Tree.checkToFrom_split_eq box27034_8_gram425_run box27034_8_gram425_left_eq box27034_8_gram425_right_eq box27034_8_gram426_checked box27034_8_gram455_checked

private theorem box27034_8_gram464_run : box27034_8_gram424_right.bind (run row27034Orientation.signs 0 0x0) = box27034_8_gram424_right :=
  run_from_zero row27034Orientation.signs 0 box27034_8_gram424_right

private def box27034_8_gram464_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram424_right 0 0 0 11 (160014801029818) false).map Grid.toRows)
private def box27034_8_gram464_left : Option (Grid 12) := box27034_8_gram464_leftRows.map Grid.ofRows
private theorem box27034_8_gram464_left_eq : splitChild? row27034Orientation.signs box27034_8_gram424_right 0 0 0 11 (160014801029818) false = box27034_8_gram464_left := by decide +kernel

private def box27034_8_gram464_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram424_right 0 0 0 11 (160014801029818) true).map Grid.toRows)
private def box27034_8_gram464_right : Option (Grid 12) := box27034_8_gram464_rightRows.map Grid.ofRows
private theorem box27034_8_gram464_right_eq : splitChild? row27034Orientation.signs box27034_8_gram424_right 0 0 0 11 (160014801029818) true = box27034_8_gram464_right := by decide +kernel

private def box27034_8_gram465_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram464_left.bind (run row27034Orientation.signs 2 0xb430b130))).map Grid.toRows)
private def box27034_8_gram465_run0 : Option (Grid 12) := box27034_8_gram465_run0Rows.map Grid.ofRows
private theorem box27034_8_gram465_run0_eq : (box27034_8_gram464_left.bind (run row27034Orientation.signs 2 0xb430b130)) = box27034_8_gram465_run0 := by decide +kernel

private theorem box27034_8_gram465_run : box27034_8_gram464_left.bind (run row27034Orientation.signs 2 0xb430b130) = box27034_8_gram465_run0 :=
  box27034_8_gram465_run0_eq

private def box27034_8_gram465_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram465_run0 0 0 0 6 (160892363325204) false).map Grid.toRows)
private def box27034_8_gram465_left : Option (Grid 12) := box27034_8_gram465_leftRows.map Grid.ofRows
private theorem box27034_8_gram465_left_eq : splitChild? row27034Orientation.signs box27034_8_gram465_run0 0 0 0 6 (160892363325204) false = box27034_8_gram465_left := by decide +kernel

private def box27034_8_gram465_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram465_run0 0 0 0 6 (160892363325204) true).map Grid.toRows)
private def box27034_8_gram465_right : Option (Grid 12) := box27034_8_gram465_rightRows.map Grid.ofRows
private theorem box27034_8_gram465_right_eq : splitChild? row27034Orientation.signs box27034_8_gram465_run0 0 0 0 6 (160892363325204) true = box27034_8_gram465_right := by decide +kernel

private def box27034_8_gram466_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram465_left.bind (run row27034Orientation.signs 1 0xb260))).map Grid.toRows)
private def box27034_8_gram466_run0 : Option (Grid 12) := box27034_8_gram466_run0Rows.map Grid.ofRows
private theorem box27034_8_gram466_run0_eq : (box27034_8_gram465_left.bind (run row27034Orientation.signs 1 0xb260)) = box27034_8_gram466_run0 := by decide +kernel

private theorem box27034_8_gram466_run : box27034_8_gram465_left.bind (run row27034Orientation.signs 1 0xb260) = box27034_8_gram466_run0 :=
  box27034_8_gram466_run0_eq

private def box27034_8_gram466_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram466_run0 0 0 4 6 (-68451477373796) false).map Grid.toRows)
private def box27034_8_gram466_left : Option (Grid 12) := box27034_8_gram466_leftRows.map Grid.ofRows
private theorem box27034_8_gram466_left_eq : splitChild? row27034Orientation.signs box27034_8_gram466_run0 0 0 4 6 (-68451477373796) false = box27034_8_gram466_left := by decide +kernel

private def box27034_8_gram466_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram466_run0 0 0 4 6 (-68451477373796) true).map Grid.toRows)
private def box27034_8_gram466_right : Option (Grid 12) := box27034_8_gram466_rightRows.map Grid.ofRows
private theorem box27034_8_gram466_right_eq : splitChild? row27034Orientation.signs box27034_8_gram466_run0 0 0 4 6 (-68451477373796) true = box27034_8_gram466_right := by decide +kernel

private theorem box27034_8_gram467_run : box27034_8_gram466_left.bind (run row27034Orientation.signs 0 0x0) = box27034_8_gram466_left :=
  run_from_zero row27034Orientation.signs 0 box27034_8_gram466_left

private def box27034_8_gram467_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram466_left 0 0 0 11 (136465798394273) false).map Grid.toRows)
private def box27034_8_gram467_left : Option (Grid 12) := box27034_8_gram467_leftRows.map Grid.ofRows
private theorem box27034_8_gram467_left_eq : splitChild? row27034Orientation.signs box27034_8_gram466_left 0 0 0 11 (136465798394273) false = box27034_8_gram467_left := by decide +kernel

private def box27034_8_gram467_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram466_left 0 0 0 11 (136465798394273) true).map Grid.toRows)
private def box27034_8_gram467_right : Option (Grid 12) := box27034_8_gram467_rightRows.map Grid.ofRows
private theorem box27034_8_gram467_right_eq : splitChild? row27034Orientation.signs box27034_8_gram466_left 0 0 0 11 (136465798394273) true = box27034_8_gram467_right := by decide +kernel

private def box27034_8_gram468_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram467_left.bind (run row27034Orientation.signs 19 0x603232616341324161b021b0b1406320b120b2104210321042b663b4b14321b0b460b260b310))).map Grid.toRows)
private def box27034_8_gram468_run0 : Option (Grid 12) := box27034_8_gram468_run0Rows.map Grid.ofRows
private theorem box27034_8_gram468_run0_eq : (box27034_8_gram467_left.bind (run row27034Orientation.signs 19 0x603232616341324161b021b0b1406320b120b2104210321042b663b4b14321b0b460b260b310)) = box27034_8_gram468_run0 := by decide +kernel

private theorem box27034_8_gram468_run : box27034_8_gram467_left.bind (run row27034Orientation.signs 19 0x603232616341324161b021b0b1406320b120b2104210321042b663b4b14321b0b460b260b310) = box27034_8_gram468_run0 :=
  box27034_8_gram468_run0_eq

def box27034_8_gram468 : Tree 12 := .close 19 0x603232616341324161b021b0b1406320b120b2104210321042b663b4b14321b0b460b260b310
private theorem box27034_8_gram468_checked : box27034_8_gram468.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram467_left = true :=
  Tree.checkToFrom_close_eq box27034_8_gram468_run (by decide +kernel)

private def box27034_8_gram469_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram467_right.bind (run row27034Orientation.signs 11 0x6042423121b0b120b2104210321042b6b14321b0b460))).map Grid.toRows)
private def box27034_8_gram469_run0 : Option (Grid 12) := box27034_8_gram469_run0Rows.map Grid.ofRows
private theorem box27034_8_gram469_run0_eq : (box27034_8_gram467_right.bind (run row27034Orientation.signs 11 0x6042423121b0b120b2104210321042b6b14321b0b460)) = box27034_8_gram469_run0 := by decide +kernel

private theorem box27034_8_gram469_run : box27034_8_gram467_right.bind (run row27034Orientation.signs 11 0x6042423121b0b120b2104210321042b6b14321b0b460) = box27034_8_gram469_run0 :=
  box27034_8_gram469_run0_eq

def box27034_8_gram469 : Tree 12 := .close 11 0x6042423121b0b120b2104210321042b6b14321b0b460
private theorem box27034_8_gram469_checked : box27034_8_gram469.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram467_right = true :=
  Tree.checkToFrom_close_eq box27034_8_gram469_run (by decide +kernel)

def box27034_8_gram467 : Tree 12 := .split 0 0x0 0 11 (136465798394273) box27034_8_gram468 box27034_8_gram469
private theorem box27034_8_gram467_checked : box27034_8_gram467.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram466_left = true :=
  Tree.checkToFrom_split_eq box27034_8_gram467_run box27034_8_gram467_left_eq box27034_8_gram467_right_eq box27034_8_gram468_checked box27034_8_gram469_checked

private def box27034_8_gram470_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram466_right.bind (run row27034Orientation.signs 11 0x2041423121b042606420b210421042b621b0b140b460))).map Grid.toRows)
private def box27034_8_gram470_run0 : Option (Grid 12) := box27034_8_gram470_run0Rows.map Grid.ofRows
private theorem box27034_8_gram470_run0_eq : (box27034_8_gram466_right.bind (run row27034Orientation.signs 11 0x2041423121b042606420b210421042b621b0b140b460)) = box27034_8_gram470_run0 := by decide +kernel

private theorem box27034_8_gram470_run : box27034_8_gram466_right.bind (run row27034Orientation.signs 11 0x2041423121b042606420b210421042b621b0b140b460) = box27034_8_gram470_run0 :=
  box27034_8_gram470_run0_eq

def box27034_8_gram470 : Tree 12 := .close 11 0x2041423121b042606420b210421042b621b0b140b460
private theorem box27034_8_gram470_checked : box27034_8_gram470.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram466_right = true :=
  Tree.checkToFrom_close_eq box27034_8_gram470_run (by decide +kernel)

def box27034_8_gram466 : Tree 12 := .split 1 0xb260 4 6 (-68451477373796) box27034_8_gram467 box27034_8_gram470
private theorem box27034_8_gram466_checked : box27034_8_gram466.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram465_left = true :=
  Tree.checkToFrom_split_eq box27034_8_gram466_run box27034_8_gram466_left_eq box27034_8_gram466_right_eq box27034_8_gram467_checked box27034_8_gram470_checked

private def box27034_8_gram471_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram465_right.bind (run row27034Orientation.signs 5 0x421021b0b120b2606120))).map Grid.toRows)
private def box27034_8_gram471_run0 : Option (Grid 12) := box27034_8_gram471_run0Rows.map Grid.ofRows
private theorem box27034_8_gram471_run0_eq : (box27034_8_gram465_right.bind (run row27034Orientation.signs 5 0x421021b0b120b2606120)) = box27034_8_gram471_run0 := by decide +kernel

private theorem box27034_8_gram471_run : box27034_8_gram465_right.bind (run row27034Orientation.signs 5 0x421021b0b120b2606120) = box27034_8_gram471_run0 :=
  box27034_8_gram471_run0_eq

private def box27034_8_gram471_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram471_run0 0 0 4 6 (-68451477373796) false).map Grid.toRows)
private def box27034_8_gram471_left : Option (Grid 12) := box27034_8_gram471_leftRows.map Grid.ofRows
private theorem box27034_8_gram471_left_eq : splitChild? row27034Orientation.signs box27034_8_gram471_run0 0 0 4 6 (-68451477373796) false = box27034_8_gram471_left := by decide +kernel

private def box27034_8_gram471_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram471_run0 0 0 4 6 (-68451477373796) true).map Grid.toRows)
private def box27034_8_gram471_right : Option (Grid 12) := box27034_8_gram471_rightRows.map Grid.ofRows
private theorem box27034_8_gram471_right_eq : splitChild? row27034Orientation.signs box27034_8_gram471_run0 0 0 4 6 (-68451477373796) true = box27034_8_gram471_right := by decide +kernel

private theorem box27034_8_gram472_run : box27034_8_gram471_left.bind (run row27034Orientation.signs 0 0x0) = box27034_8_gram471_left :=
  run_from_zero row27034Orientation.signs 0 box27034_8_gram471_left

private def box27034_8_gram472_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram471_left 0 0 0 11 (136465798394273) false).map Grid.toRows)
private def box27034_8_gram472_left : Option (Grid 12) := box27034_8_gram472_leftRows.map Grid.ofRows
private theorem box27034_8_gram472_left_eq : splitChild? row27034Orientation.signs box27034_8_gram471_left 0 0 0 11 (136465798394273) false = box27034_8_gram472_left := by decide +kernel

private def box27034_8_gram472_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram471_left 0 0 0 11 (136465798394273) true).map Grid.toRows)
private def box27034_8_gram472_right : Option (Grid 12) := box27034_8_gram472_rightRows.map Grid.ofRows
private theorem box27034_8_gram472_right_eq : splitChild? row27034Orientation.signs box27034_8_gram471_left 0 0 0 11 (136465798394273) true = box27034_8_gram472_right := by decide +kernel

private def box27034_8_gram473_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram472_left.bind (run row27034Orientation.signs 1 0x61b0))).map Grid.toRows)
private def box27034_8_gram473_run0 : Option (Grid 12) := box27034_8_gram473_run0Rows.map Grid.ofRows
private theorem box27034_8_gram473_run0_eq : (box27034_8_gram472_left.bind (run row27034Orientation.signs 1 0x61b0)) = box27034_8_gram473_run0 := by decide +kernel

private theorem box27034_8_gram473_run : box27034_8_gram472_left.bind (run row27034Orientation.signs 1 0x61b0) = box27034_8_gram473_run0 :=
  box27034_8_gram473_run0_eq

private def box27034_8_gram473_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram473_run0 0 0 0 6 (184002584813056) false).map Grid.toRows)
private def box27034_8_gram473_left : Option (Grid 12) := box27034_8_gram473_leftRows.map Grid.ofRows
private theorem box27034_8_gram473_left_eq : splitChild? row27034Orientation.signs box27034_8_gram473_run0 0 0 0 6 (184002584813056) false = box27034_8_gram473_left := by decide +kernel

private def box27034_8_gram473_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram473_run0 0 0 0 6 (184002584813056) true).map Grid.toRows)
private def box27034_8_gram473_right : Option (Grid 12) := box27034_8_gram473_rightRows.map Grid.ofRows
private theorem box27034_8_gram473_right_eq : splitChild? row27034Orientation.signs box27034_8_gram473_run0 0 0 0 6 (184002584813056) true = box27034_8_gram473_right := by decide +kernel

private def box27034_8_gram474_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram473_left.bind (run row27034Orientation.signs 18 0x926492b3b96364b042b032b0b460b260b3109364b064b431b32121b0b160634061406310))).map Grid.toRows)
private def box27034_8_gram474_run0 : Option (Grid 12) := box27034_8_gram474_run0Rows.map Grid.ofRows
private theorem box27034_8_gram474_run0_eq : (box27034_8_gram473_left.bind (run row27034Orientation.signs 18 0x926492b3b96364b042b032b0b460b260b3109364b064b431b32121b0b160634061406310)) = box27034_8_gram474_run0 := by decide +kernel

private theorem box27034_8_gram474_run : box27034_8_gram473_left.bind (run row27034Orientation.signs 18 0x926492b3b96364b042b032b0b460b260b3109364b064b431b32121b0b160634061406310) = box27034_8_gram474_run0 :=
  box27034_8_gram474_run0_eq

def box27034_8_gram474 : Tree 12 := .close 18 0x926492b3b96364b042b032b0b460b260b3109364b064b431b32121b0b160634061406310
private theorem box27034_8_gram474_checked : box27034_8_gram474.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram473_left = true :=
  Tree.checkToFrom_close_eq box27034_8_gram474_run (by decide +kernel)

private def box27034_8_gram475_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram473_right.bind (run row27034Orientation.signs 15 0x6240429692b342313210b9649364b410b310631021b0b260b16061406120))).map Grid.toRows)
private def box27034_8_gram475_run0 : Option (Grid 12) := box27034_8_gram475_run0Rows.map Grid.ofRows
private theorem box27034_8_gram475_run0_eq : (box27034_8_gram473_right.bind (run row27034Orientation.signs 15 0x6240429692b342313210b9649364b410b310631021b0b260b16061406120)) = box27034_8_gram475_run0 := by decide +kernel

private theorem box27034_8_gram475_run : box27034_8_gram473_right.bind (run row27034Orientation.signs 15 0x6240429692b342313210b9649364b410b310631021b0b260b16061406120) = box27034_8_gram475_run0 :=
  box27034_8_gram475_run0_eq

def box27034_8_gram475 : Tree 12 := .close 15 0x6240429692b342313210b9649364b410b310631021b0b260b16061406120
private theorem box27034_8_gram475_checked : box27034_8_gram475.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram473_right = true :=
  Tree.checkToFrom_close_eq box27034_8_gram475_run (by decide +kernel)

def box27034_8_gram473 : Tree 12 := .split 1 0x61b0 0 6 (184002584813056) box27034_8_gram474 box27034_8_gram475
private theorem box27034_8_gram473_checked : box27034_8_gram473.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram472_left = true :=
  Tree.checkToFrom_split_eq box27034_8_gram473_run box27034_8_gram473_left_eq box27034_8_gram473_right_eq box27034_8_gram474_checked box27034_8_gram475_checked

private def box27034_8_gram476_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram472_right.bind (run row27034Orientation.signs 32 0x429692b4b964b26492b3b4636420b3206320321042b6b9649364b26432414231634021406420b410321042b6423121b0b120b410b210321021b0b260b430b130b120))).map Grid.toRows)
private def box27034_8_gram476_run0 : Option (Grid 12) := box27034_8_gram476_run0Rows.map Grid.ofRows
private theorem box27034_8_gram476_run0_eq : (box27034_8_gram472_right.bind (run row27034Orientation.signs 32 0x429692b4b964b26492b3b4636420b3206320321042b6b9649364b26432414231634021406420b410321042b6423121b0b120b410b210321021b0b260b430b130b120)) = box27034_8_gram476_run0 := by decide +kernel

private def box27034_8_gram476_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram476_run0.bind (run row27034Orientation.signs 1 0x4296))).map Grid.toRows)
private def box27034_8_gram476_run32 : Option (Grid 12) := box27034_8_gram476_run32Rows.map Grid.ofRows
private theorem box27034_8_gram476_run32_eq : (box27034_8_gram476_run0.bind (run row27034Orientation.signs 1 0x4296)) = box27034_8_gram476_run32 := by decide +kernel

private theorem box27034_8_gram476_run : box27034_8_gram472_right.bind (run row27034Orientation.signs 33 0x429692b4b964b26492b3b4636420b3206320321042b6b9649364b26432414231634021406420b410321042b6423121b0b120b410b210321021b0b260b430b130b120) = box27034_8_gram476_run32 :=
  run_from_eq row27034Orientation.signs 32 1 0x429692b4b964b26492b3b4636420b3206320321042b6b9649364b26432414231634021406420b410321042b6423121b0b120b410b210321021b0b260b430b130b120 box27034_8_gram476_run0_eq (box27034_8_gram476_run32_eq)

def box27034_8_gram476 : Tree 12 := .close 33 0x429692b4b964b26492b3b4636420b3206320321042b6b9649364b26432414231634021406420b410321042b6423121b0b120b410b210321021b0b260b430b130b120
private theorem box27034_8_gram476_checked : box27034_8_gram476.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram472_right = true :=
  Tree.checkToFrom_close_eq box27034_8_gram476_run (by decide +kernel)

def box27034_8_gram472 : Tree 12 := .split 0 0x0 0 11 (136465798394273) box27034_8_gram473 box27034_8_gram476
private theorem box27034_8_gram472_checked : box27034_8_gram472.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram471_left = true :=
  Tree.checkToFrom_split_eq box27034_8_gram472_run box27034_8_gram472_left_eq box27034_8_gram472_right_eq box27034_8_gram473_checked box27034_8_gram476_checked

private def box27034_8_gram477_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram471_right.bind (run row27034Orientation.signs 11 0x2140423021303210324121b03240b140214042b6b460))).map Grid.toRows)
private def box27034_8_gram477_run0 : Option (Grid 12) := box27034_8_gram477_run0Rows.map Grid.ofRows
private theorem box27034_8_gram477_run0_eq : (box27034_8_gram471_right.bind (run row27034Orientation.signs 11 0x2140423021303210324121b03240b140214042b6b460)) = box27034_8_gram477_run0 := by decide +kernel

private theorem box27034_8_gram477_run : box27034_8_gram471_right.bind (run row27034Orientation.signs 11 0x2140423021303210324121b03240b140214042b6b460) = box27034_8_gram477_run0 :=
  box27034_8_gram477_run0_eq

def box27034_8_gram477 : Tree 12 := .close 11 0x2140423021303210324121b03240b140214042b6b460
private theorem box27034_8_gram477_checked : box27034_8_gram477.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram471_right = true :=
  Tree.checkToFrom_close_eq box27034_8_gram477_run (by decide +kernel)

def box27034_8_gram471 : Tree 12 := .split 5 0x421021b0b120b2606120 4 6 (-68451477373796) box27034_8_gram472 box27034_8_gram477
private theorem box27034_8_gram471_checked : box27034_8_gram471.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram465_right = true :=
  Tree.checkToFrom_split_eq box27034_8_gram471_run box27034_8_gram471_left_eq box27034_8_gram471_right_eq box27034_8_gram472_checked box27034_8_gram477_checked

def box27034_8_gram465 : Tree 12 := .split 2 0xb430b130 0 6 (160892363325204) box27034_8_gram466 box27034_8_gram471
private theorem box27034_8_gram465_checked : box27034_8_gram465.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram464_left = true :=
  Tree.checkToFrom_split_eq box27034_8_gram465_run box27034_8_gram465_left_eq box27034_8_gram465_right_eq box27034_8_gram466_checked box27034_8_gram471_checked

private def box27034_8_gram478_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram464_right.bind (run row27034Orientation.signs 5 0xb210b143b310b430b120))).map Grid.toRows)
private def box27034_8_gram478_run0 : Option (Grid 12) := box27034_8_gram478_run0Rows.map Grid.ofRows
private theorem box27034_8_gram478_run0_eq : (box27034_8_gram464_right.bind (run row27034Orientation.signs 5 0xb210b143b310b430b120)) = box27034_8_gram478_run0 := by decide +kernel

private theorem box27034_8_gram478_run : box27034_8_gram464_right.bind (run row27034Orientation.signs 5 0xb210b143b310b430b120) = box27034_8_gram478_run0 :=
  box27034_8_gram478_run0_eq

private def box27034_8_gram478_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram478_run0 0 0 0 6 (160892363325204) false).map Grid.toRows)
private def box27034_8_gram478_left : Option (Grid 12) := box27034_8_gram478_leftRows.map Grid.ofRows
private theorem box27034_8_gram478_left_eq : splitChild? row27034Orientation.signs box27034_8_gram478_run0 0 0 0 6 (160892363325204) false = box27034_8_gram478_left := by decide +kernel

private def box27034_8_gram478_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram478_run0 0 0 0 6 (160892363325204) true).map Grid.toRows)
private def box27034_8_gram478_right : Option (Grid 12) := box27034_8_gram478_rightRows.map Grid.ofRows
private theorem box27034_8_gram478_right_eq : splitChild? row27034Orientation.signs box27034_8_gram478_run0 0 0 0 6 (160892363325204) true = box27034_8_gram478_right := by decide +kernel

private def box27034_8_gram479_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram478_left.bind (run row27034Orientation.signs 10 0x63b886408430b21080b3b143b31061b0b120b260))).map Grid.toRows)
private def box27034_8_gram479_run0 : Option (Grid 12) := box27034_8_gram479_run0Rows.map Grid.ofRows
private theorem box27034_8_gram479_run0_eq : (box27034_8_gram478_left.bind (run row27034Orientation.signs 10 0x63b886408430b21080b3b143b31061b0b120b260)) = box27034_8_gram479_run0 := by decide +kernel

private theorem box27034_8_gram479_run : box27034_8_gram478_left.bind (run row27034Orientation.signs 10 0x63b886408430b21080b3b143b31061b0b120b260) = box27034_8_gram479_run0 :=
  box27034_8_gram479_run0_eq

private def box27034_8_gram479_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram479_run0 0 0 4 6 (-68451477373796) false).map Grid.toRows)
private def box27034_8_gram479_left : Option (Grid 12) := box27034_8_gram479_leftRows.map Grid.ofRows
private theorem box27034_8_gram479_left_eq : splitChild? row27034Orientation.signs box27034_8_gram479_run0 0 0 4 6 (-68451477373796) false = box27034_8_gram479_left := by decide +kernel

private def box27034_8_gram479_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram479_run0 0 0 4 6 (-68451477373796) true).map Grid.toRows)
private def box27034_8_gram479_right : Option (Grid 12) := box27034_8_gram479_rightRows.map Grid.ofRows
private theorem box27034_8_gram479_right_eq : splitChild? row27034Orientation.signs box27034_8_gram479_run0 0 0 4 6 (-68451477373796) true = box27034_8_gram479_right := by decide +kernel

private def box27034_8_gram480_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram479_left.bind (run row27034Orientation.signs 5 0x4210218082b642b68640))).map Grid.toRows)
private def box27034_8_gram480_run0 : Option (Grid 12) := box27034_8_gram480_run0Rows.map Grid.ofRows
private theorem box27034_8_gram480_run0_eq : (box27034_8_gram479_left.bind (run row27034Orientation.signs 5 0x4210218082b642b68640)) = box27034_8_gram480_run0 := by decide +kernel

private theorem box27034_8_gram480_run : box27034_8_gram479_left.bind (run row27034Orientation.signs 5 0x4210218082b642b68640) = box27034_8_gram480_run0 :=
  box27034_8_gram480_run0_eq

private def box27034_8_gram480_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram480_run0 0 0 0 11 (183563803665363) false).map Grid.toRows)
private def box27034_8_gram480_left : Option (Grid 12) := box27034_8_gram480_leftRows.map Grid.ofRows
private theorem box27034_8_gram480_left_eq : splitChild? row27034Orientation.signs box27034_8_gram480_run0 0 0 0 11 (183563803665363) false = box27034_8_gram480_left := by decide +kernel

private def box27034_8_gram480_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram480_run0 0 0 0 11 (183563803665363) true).map Grid.toRows)
private def box27034_8_gram480_right : Option (Grid 12) := box27034_8_gram480_rightRows.map Grid.ofRows
private theorem box27034_8_gram480_right_eq : splitChild? row27034Orientation.signs box27034_8_gram480_run0 0 0 0 11 (183563803665363) true = box27034_8_gram480_right := by decide +kernel

private def box27034_8_gram481_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram480_left.bind (run row27034Orientation.signs 7 0x21404230213042b6324121b0b260))).map Grid.toRows)
private def box27034_8_gram481_run0 : Option (Grid 12) := box27034_8_gram481_run0Rows.map Grid.ofRows
private theorem box27034_8_gram481_run0_eq : (box27034_8_gram480_left.bind (run row27034Orientation.signs 7 0x21404230213042b6324121b0b260)) = box27034_8_gram481_run0 := by decide +kernel

private theorem box27034_8_gram481_run : box27034_8_gram480_left.bind (run row27034Orientation.signs 7 0x21404230213042b6324121b0b260) = box27034_8_gram481_run0 :=
  box27034_8_gram481_run0_eq

def box27034_8_gram481 : Tree 12 := .close 7 0x21404230213042b6324121b0b260
private theorem box27034_8_gram481_checked : box27034_8_gram481.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram480_left = true :=
  Tree.checkToFrom_close_eq box27034_8_gram481_run (by decide +kernel)

private def box27034_8_gram482_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram480_right.bind (run row27034Orientation.signs 1 0xb130))).map Grid.toRows)
private def box27034_8_gram482_run0 : Option (Grid 12) := box27034_8_gram482_run0Rows.map Grid.ofRows
private theorem box27034_8_gram482_run0_eq : (box27034_8_gram480_right.bind (run row27034Orientation.signs 1 0xb130)) = box27034_8_gram482_run0 := by decide +kernel

private theorem box27034_8_gram482_run : box27034_8_gram480_right.bind (run row27034Orientation.signs 1 0xb130) = box27034_8_gram482_run0 :=
  box27034_8_gram482_run0_eq

def box27034_8_gram482 : Tree 12 := .close 1 0xb130
private theorem box27034_8_gram482_checked : box27034_8_gram482.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram480_right = true :=
  Tree.checkToFrom_close_eq box27034_8_gram482_run (by decide +kernel)

def box27034_8_gram480 : Tree 12 := .split 5 0x4210218082b642b68640 0 11 (183563803665363) box27034_8_gram481 box27034_8_gram482
private theorem box27034_8_gram480_checked : box27034_8_gram480.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram479_left = true :=
  Tree.checkToFrom_split_eq box27034_8_gram480_run box27034_8_gram480_left_eq box27034_8_gram480_right_eq box27034_8_gram481_checked box27034_8_gram482_checked

private def box27034_8_gram483_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram479_right.bind (run row27034Orientation.signs 12 0x432142602160324061402140613042b663b4b46361436340))).map Grid.toRows)
private def box27034_8_gram483_run0 : Option (Grid 12) := box27034_8_gram483_run0Rows.map Grid.ofRows
private theorem box27034_8_gram483_run0_eq : (box27034_8_gram479_right.bind (run row27034Orientation.signs 12 0x432142602160324061402140613042b663b4b46361436340)) = box27034_8_gram483_run0 := by decide +kernel

private theorem box27034_8_gram483_run : box27034_8_gram479_right.bind (run row27034Orientation.signs 12 0x432142602160324061402140613042b663b4b46361436340) = box27034_8_gram483_run0 :=
  box27034_8_gram483_run0_eq

def box27034_8_gram483 : Tree 12 := .close 12 0x432142602160324061402140613042b663b4b46361436340
private theorem box27034_8_gram483_checked : box27034_8_gram483.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram479_right = true :=
  Tree.checkToFrom_close_eq box27034_8_gram483_run (by decide +kernel)

def box27034_8_gram479 : Tree 12 := .split 10 0x63b886408430b21080b3b143b31061b0b120b260 4 6 (-68451477373796) box27034_8_gram480 box27034_8_gram483
private theorem box27034_8_gram479_checked : box27034_8_gram479.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram478_left = true :=
  Tree.checkToFrom_split_eq box27034_8_gram479_run box27034_8_gram479_left_eq box27034_8_gram479_right_eq box27034_8_gram480_checked box27034_8_gram483_checked

private def box27034_8_gram484_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram478_right.bind (run row27034Orientation.signs 12 0xb061b05161b0b160612021b650b3b06261b0b260b1606120))).map Grid.toRows)
private def box27034_8_gram484_run0 : Option (Grid 12) := box27034_8_gram484_run0Rows.map Grid.ofRows
private theorem box27034_8_gram484_run0_eq : (box27034_8_gram478_right.bind (run row27034Orientation.signs 12 0xb061b05161b0b160612021b650b3b06261b0b260b1606120)) = box27034_8_gram484_run0 := by decide +kernel

private theorem box27034_8_gram484_run : box27034_8_gram478_right.bind (run row27034Orientation.signs 12 0xb061b05161b0b160612021b650b3b06261b0b260b1606120) = box27034_8_gram484_run0 :=
  box27034_8_gram484_run0_eq

def box27034_8_gram484 : Tree 12 := .close 12 0xb061b05161b0b160612021b650b3b06261b0b260b1606120
private theorem box27034_8_gram484_checked : box27034_8_gram484.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram478_right = true :=
  Tree.checkToFrom_close_eq box27034_8_gram484_run (by decide +kernel)

def box27034_8_gram478 : Tree 12 := .split 5 0xb210b143b310b430b120 0 6 (160892363325204) box27034_8_gram479 box27034_8_gram484
private theorem box27034_8_gram478_checked : box27034_8_gram478.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram464_right = true :=
  Tree.checkToFrom_split_eq box27034_8_gram478_run box27034_8_gram478_left_eq box27034_8_gram478_right_eq box27034_8_gram479_checked box27034_8_gram484_checked

def box27034_8_gram464 : Tree 12 := .split 0 0x0 0 11 (160014801029818) box27034_8_gram465 box27034_8_gram478
private theorem box27034_8_gram464_checked : box27034_8_gram464.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram424_right = true :=
  Tree.checkToFrom_split_eq box27034_8_gram464_run box27034_8_gram464_left_eq box27034_8_gram464_right_eq box27034_8_gram465_checked box27034_8_gram478_checked

def box27034_8_gram424 : Tree 12 := .split 1 0x6120 4 6 (-114671920349500) box27034_8_gram425 box27034_8_gram464
theorem box27034_8_gram424_checked : box27034_8_gram424.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram352_right = true :=
  Tree.checkToFrom_split_eq box27034_8_gram424_run box27034_8_gram424_left_eq box27034_8_gram424_right_eq box27034_8_gram425_checked box27034_8_gram464_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
