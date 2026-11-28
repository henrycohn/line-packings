module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part113.Row27074Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part113.Row27074Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27074 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27074_6_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27074Pattern row27074Cuts (206004498580110, 206373934487043)))).map Grid.toRows)
private def box27074_6_start : Option (Grid 12) := box27074_6_startRows.map Grid.ofRows
private theorem box27074_6_start_eq : (some (angleStart row27074Pattern row27074Cuts (206004498580110, 206373934487043))) = box27074_6_start := by decide +kernel

private def box27074_6_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27074_6_start.bind (run row27074Orientation.signs 11 0xa25332102150a573a043705298b18271904150212150))).map Grid.toRows)
private def box27074_6_gram0_run0 : Option (Grid 12) := box27074_6_gram0_run0Rows.map Grid.ofRows
private theorem box27074_6_gram0_run0_eq : (box27074_6_start.bind (run row27074Orientation.signs 11 0xa25332102150a573a043705298b18271904150212150)) = box27074_6_gram0_run0 := by decide +kernel

private theorem box27074_6_gram0_run : box27074_6_start.bind (run row27074Orientation.signs 11 0xa25332102150a573a043705298b18271904150212150) = box27074_6_gram0_run0 :=
  box27074_6_gram0_run0_eq

private def box27074_6_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27074Orientation.signs box27074_6_gram0_run0 0 0 4 7 (-113219021286511) false).map Grid.toRows)
private def box27074_6_gram0_left : Option (Grid 12) := box27074_6_gram0_leftRows.map Grid.ofRows
private theorem box27074_6_gram0_left_eq : splitChild? row27074Orientation.signs box27074_6_gram0_run0 0 0 4 7 (-113219021286511) false = box27074_6_gram0_left := by decide +kernel

private def box27074_6_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27074Orientation.signs box27074_6_gram0_run0 0 0 4 7 (-113219021286511) true).map Grid.toRows)
private def box27074_6_gram0_right : Option (Grid 12) := box27074_6_gram0_rightRows.map Grid.ofRows
private theorem box27074_6_gram0_right_eq : splitChild? row27074Orientation.signs box27074_6_gram0_run0 0 0 4 7 (-113219021286511) true = box27074_6_gram0_right := by decide +kernel

private def box27074_6_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27074_6_gram0_left.bind (run row27074Orientation.signs 2 0x804384a7))).map Grid.toRows)
private def box27074_6_gram1_run0 : Option (Grid 12) := box27074_6_gram1_run0Rows.map Grid.ofRows
private theorem box27074_6_gram1_run0_eq : (box27074_6_gram0_left.bind (run row27074Orientation.signs 2 0x804384a7)) = box27074_6_gram1_run0 := by decide +kernel

private theorem box27074_6_gram1_run : box27074_6_gram0_left.bind (run row27074Orientation.signs 2 0x804384a7) = box27074_6_gram1_run0 :=
  box27074_6_gram1_run0_eq

private def box27074_6_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27074Orientation.signs box27074_6_gram1_run0 0 0 0 7 (113065928756824) false).map Grid.toRows)
private def box27074_6_gram1_left : Option (Grid 12) := box27074_6_gram1_leftRows.map Grid.ofRows
private theorem box27074_6_gram1_left_eq : splitChild? row27074Orientation.signs box27074_6_gram1_run0 0 0 0 7 (113065928756824) false = box27074_6_gram1_left := by decide +kernel

private def box27074_6_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27074Orientation.signs box27074_6_gram1_run0 0 0 0 7 (113065928756824) true).map Grid.toRows)
private def box27074_6_gram1_right : Option (Grid 12) := box27074_6_gram1_rightRows.map Grid.ofRows
private theorem box27074_6_gram1_right_eq : splitChild? row27074Orientation.signs box27074_6_gram1_run0 0 0 0 7 (113065928756824) true = box27074_6_gram1_right := by decide +kernel

private theorem box27074_6_gram2_run : box27074_6_gram1_left.bind (run row27074Orientation.signs 0 0x0) = box27074_6_gram1_left :=
  run_from_zero row27074Orientation.signs 0 box27074_6_gram1_left

private def box27074_6_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27074Orientation.signs box27074_6_gram1_left 0 0 4 7 (-159796477886777) false).map Grid.toRows)
private def box27074_6_gram2_left : Option (Grid 12) := box27074_6_gram2_leftRows.map Grid.ofRows
private theorem box27074_6_gram2_left_eq : splitChild? row27074Orientation.signs box27074_6_gram1_left 0 0 4 7 (-159796477886777) false = box27074_6_gram2_left := by decide +kernel

private def box27074_6_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27074Orientation.signs box27074_6_gram1_left 0 0 4 7 (-159796477886777) true).map Grid.toRows)
private def box27074_6_gram2_right : Option (Grid 12) := box27074_6_gram2_rightRows.map Grid.ofRows
private theorem box27074_6_gram2_right_eq : splitChild? row27074Orientation.signs box27074_6_gram1_left 0 0 4 7 (-159796477886777) true = box27074_6_gram2_right := by decide +kernel

private def box27074_6_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27074_6_gram2_left.bind (run row27074Orientation.signs 5 0x7430732032a770437340))).map Grid.toRows)
private def box27074_6_gram3_run0 : Option (Grid 12) := box27074_6_gram3_run0Rows.map Grid.ofRows
private theorem box27074_6_gram3_run0_eq : (box27074_6_gram2_left.bind (run row27074Orientation.signs 5 0x7430732032a770437340)) = box27074_6_gram3_run0 := by decide +kernel

private theorem box27074_6_gram3_run : box27074_6_gram2_left.bind (run row27074Orientation.signs 5 0x7430732032a770437340) = box27074_6_gram3_run0 :=
  box27074_6_gram3_run0_eq

def box27074_6_gram3 : Tree 12 := .close 5 0x7430732032a770437340
private theorem box27074_6_gram3_checked : box27074_6_gram3.checkToFrom row27074Orientation.signs (fun _ => false) box27074_6_gram2_left = true :=
  Tree.checkToFrom_close_eq box27074_6_gram3_run (by decide +kernel)

private def box27074_6_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27074_6_gram2_right.bind (run row27074Orientation.signs 8 0x432132402140423132403210214042a7))).map Grid.toRows)
private def box27074_6_gram4_run0 : Option (Grid 12) := box27074_6_gram4_run0Rows.map Grid.ofRows
private theorem box27074_6_gram4_run0_eq : (box27074_6_gram2_right.bind (run row27074Orientation.signs 8 0x432132402140423132403210214042a7)) = box27074_6_gram4_run0 := by decide +kernel

private theorem box27074_6_gram4_run : box27074_6_gram2_right.bind (run row27074Orientation.signs 8 0x432132402140423132403210214042a7) = box27074_6_gram4_run0 :=
  box27074_6_gram4_run0_eq

def box27074_6_gram4 : Tree 12 := .close 8 0x432132402140423132403210214042a7
private theorem box27074_6_gram4_checked : box27074_6_gram4.checkToFrom row27074Orientation.signs (fun _ => false) box27074_6_gram2_right = true :=
  Tree.checkToFrom_close_eq box27074_6_gram4_run (by decide +kernel)

def box27074_6_gram2 : Tree 12 := .split 0 0x0 4 7 (-159796477886777) box27074_6_gram3 box27074_6_gram4
private theorem box27074_6_gram2_checked : box27074_6_gram2.checkToFrom row27074Orientation.signs (fun _ => false) box27074_6_gram1_left = true :=
  Tree.checkToFrom_split_eq box27074_6_gram2_run box27074_6_gram2_left_eq box27074_6_gram2_right_eq box27074_6_gram3_checked box27074_6_gram4_checked

private def box27074_6_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27074_6_gram1_right.bind (run row27074Orientation.signs 2 0xa0729740))).map Grid.toRows)
private def box27074_6_gram5_run0 : Option (Grid 12) := box27074_6_gram5_run0Rows.map Grid.ofRows
private theorem box27074_6_gram5_run0_eq : (box27074_6_gram1_right.bind (run row27074Orientation.signs 2 0xa0729740)) = box27074_6_gram5_run0 := by decide +kernel

private theorem box27074_6_gram5_run : box27074_6_gram1_right.bind (run row27074Orientation.signs 2 0xa0729740) = box27074_6_gram5_run0 :=
  box27074_6_gram5_run0_eq

private def box27074_6_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27074Orientation.signs box27074_6_gram5_run0 0 0 4 7 (-159796477886777) false).map Grid.toRows)
private def box27074_6_gram5_left : Option (Grid 12) := box27074_6_gram5_leftRows.map Grid.ofRows
private theorem box27074_6_gram5_left_eq : splitChild? row27074Orientation.signs box27074_6_gram5_run0 0 0 4 7 (-159796477886777) false = box27074_6_gram5_left := by decide +kernel

private def box27074_6_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27074Orientation.signs box27074_6_gram5_run0 0 0 4 7 (-159796477886777) true).map Grid.toRows)
private def box27074_6_gram5_right : Option (Grid 12) := box27074_6_gram5_rightRows.map Grid.ofRows
private theorem box27074_6_gram5_right_eq : splitChild? row27074Orientation.signs box27074_6_gram5_run0 0 0 4 7 (-159796477886777) true = box27074_6_gram5_right := by decide +kernel

private def box27074_6_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27074_6_gram5_left.bind (run row27074Orientation.signs 3 0x732032a773a4))).map Grid.toRows)
private def box27074_6_gram6_run0 : Option (Grid 12) := box27074_6_gram6_run0Rows.map Grid.ofRows
private theorem box27074_6_gram6_run0_eq : (box27074_6_gram5_left.bind (run row27074Orientation.signs 3 0x732032a773a4)) = box27074_6_gram6_run0 := by decide +kernel

private theorem box27074_6_gram6_run : box27074_6_gram5_left.bind (run row27074Orientation.signs 3 0x732032a773a4) = box27074_6_gram6_run0 :=
  box27074_6_gram6_run0_eq

def box27074_6_gram6 : Tree 12 := .close 3 0x732032a773a4
private theorem box27074_6_gram6_checked : box27074_6_gram6.checkToFrom row27074Orientation.signs (fun _ => false) box27074_6_gram5_left = true :=
  Tree.checkToFrom_close_eq box27074_6_gram6_run (by decide +kernel)

private def box27074_6_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27074_6_gram5_right.bind (run row27074Orientation.signs 16 0x8072704242318240324021403210429797a480a3a981a031214042a7a1747140))).map Grid.toRows)
private def box27074_6_gram7_run0 : Option (Grid 12) := box27074_6_gram7_run0Rows.map Grid.ofRows
private theorem box27074_6_gram7_run0_eq : (box27074_6_gram5_right.bind (run row27074Orientation.signs 16 0x8072704242318240324021403210429797a480a3a981a031214042a7a1747140)) = box27074_6_gram7_run0 := by decide +kernel

private theorem box27074_6_gram7_run : box27074_6_gram5_right.bind (run row27074Orientation.signs 16 0x8072704242318240324021403210429797a480a3a981a031214042a7a1747140) = box27074_6_gram7_run0 :=
  box27074_6_gram7_run0_eq

def box27074_6_gram7 : Tree 12 := .close 16 0x8072704242318240324021403210429797a480a3a981a031214042a7a1747140
private theorem box27074_6_gram7_checked : box27074_6_gram7.checkToFrom row27074Orientation.signs (fun _ => false) box27074_6_gram5_right = true :=
  Tree.checkToFrom_close_eq box27074_6_gram7_run (by decide +kernel)

def box27074_6_gram5 : Tree 12 := .split 2 0xa0729740 4 7 (-159796477886777) box27074_6_gram6 box27074_6_gram7
private theorem box27074_6_gram5_checked : box27074_6_gram5.checkToFrom row27074Orientation.signs (fun _ => false) box27074_6_gram1_right = true :=
  Tree.checkToFrom_split_eq box27074_6_gram5_run box27074_6_gram5_left_eq box27074_6_gram5_right_eq box27074_6_gram6_checked box27074_6_gram7_checked

def box27074_6_gram1 : Tree 12 := .split 2 0x804384a7 0 7 (113065928756824) box27074_6_gram2 box27074_6_gram5
private theorem box27074_6_gram1_checked : box27074_6_gram1.checkToFrom row27074Orientation.signs (fun _ => false) box27074_6_gram0_left = true :=
  Tree.checkToFrom_split_eq box27074_6_gram1_run box27074_6_gram1_left_eq box27074_6_gram1_right_eq box27074_6_gram2_checked box27074_6_gram5_checked

private theorem box27074_6_gram8_run : box27074_6_gram0_right.bind (run row27074Orientation.signs 0 0x0) = box27074_6_gram0_right :=
  run_from_zero row27074Orientation.signs 0 box27074_6_gram0_right

private def box27074_6_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27074Orientation.signs box27074_6_gram0_right 0 0 0 7 (108879662988638) false).map Grid.toRows)
private def box27074_6_gram8_left : Option (Grid 12) := box27074_6_gram8_leftRows.map Grid.ofRows
private theorem box27074_6_gram8_left_eq : splitChild? row27074Orientation.signs box27074_6_gram0_right 0 0 0 7 (108879662988638) false = box27074_6_gram8_left := by decide +kernel

private def box27074_6_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27074Orientation.signs box27074_6_gram0_right 0 0 0 7 (108879662988638) true).map Grid.toRows)
private def box27074_6_gram8_right : Option (Grid 12) := box27074_6_gram8_rightRows.map Grid.ofRows
private theorem box27074_6_gram8_right_eq : splitChild? row27074Orientation.signs box27074_6_gram0_right 0 0 0 7 (108879662988638) true = box27074_6_gram8_right := by decide +kernel

private theorem box27074_6_gram9_run : box27074_6_gram8_left.bind (run row27074Orientation.signs 0 0x0) = box27074_6_gram8_left :=
  run_from_zero row27074Orientation.signs 0 box27074_6_gram8_left

private def box27074_6_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27074Orientation.signs box27074_6_gram8_left 0 0 4 7 (-66641564686245) false).map Grid.toRows)
private def box27074_6_gram9_left : Option (Grid 12) := box27074_6_gram9_leftRows.map Grid.ofRows
private theorem box27074_6_gram9_left_eq : splitChild? row27074Orientation.signs box27074_6_gram8_left 0 0 4 7 (-66641564686245) false = box27074_6_gram9_left := by decide +kernel

private def box27074_6_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27074Orientation.signs box27074_6_gram8_left 0 0 4 7 (-66641564686245) true).map Grid.toRows)
private def box27074_6_gram9_right : Option (Grid 12) := box27074_6_gram9_rightRows.map Grid.ofRows
private theorem box27074_6_gram9_right_eq : splitChild? row27074Orientation.signs box27074_6_gram8_left 0 0 4 7 (-66641564686245) true = box27074_6_gram9_right := by decide +kernel

private def box27074_6_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27074_6_gram9_left.bind (run row27074Orientation.signs 1 0x42a7))).map Grid.toRows)
private def box27074_6_gram10_run0 : Option (Grid 12) := box27074_6_gram10_run0Rows.map Grid.ofRows
private theorem box27074_6_gram10_run0_eq : (box27074_6_gram9_left.bind (run row27074Orientation.signs 1 0x42a7)) = box27074_6_gram10_run0 := by decide +kernel

private theorem box27074_6_gram10_run : box27074_6_gram9_left.bind (run row27074Orientation.signs 1 0x42a7) = box27074_6_gram10_run0 :=
  box27074_6_gram10_run0_eq

private def box27074_6_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27074Orientation.signs box27074_6_gram10_run0 0 0 0 7 (64471885537308) false).map Grid.toRows)
private def box27074_6_gram10_left : Option (Grid 12) := box27074_6_gram10_leftRows.map Grid.ofRows
private theorem box27074_6_gram10_left_eq : splitChild? row27074Orientation.signs box27074_6_gram10_run0 0 0 0 7 (64471885537308) false = box27074_6_gram10_left := by decide +kernel

private def box27074_6_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27074Orientation.signs box27074_6_gram10_run0 0 0 0 7 (64471885537308) true).map Grid.toRows)
private def box27074_6_gram10_right : Option (Grid 12) := box27074_6_gram10_rightRows.map Grid.ofRows
private theorem box27074_6_gram10_right_eq : splitChild? row27074Orientation.signs box27074_6_gram10_run0 0 0 0 7 (64471885537308) true = box27074_6_gram10_right := by decide +kernel

private def box27074_6_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27074_6_gram10_left.bind (run row27074Orientation.signs 5 0x31203241213042703270))).map Grid.toRows)
private def box27074_6_gram11_run0 : Option (Grid 12) := box27074_6_gram11_run0Rows.map Grid.ofRows
private theorem box27074_6_gram11_run0_eq : (box27074_6_gram10_left.bind (run row27074Orientation.signs 5 0x31203241213042703270)) = box27074_6_gram11_run0 := by decide +kernel

private theorem box27074_6_gram11_run : box27074_6_gram10_left.bind (run row27074Orientation.signs 5 0x31203241213042703270) = box27074_6_gram11_run0 :=
  box27074_6_gram11_run0_eq

def box27074_6_gram11 : Tree 12 := .close 5 0x31203241213042703270
private theorem box27074_6_gram11_checked : box27074_6_gram11.checkToFrom row27074Orientation.signs (fun _ => false) box27074_6_gram10_left = true :=
  Tree.checkToFrom_close_eq box27074_6_gram11_run (by decide +kernel)

private def box27074_6_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27074_6_gram10_right.bind (run row27074Orientation.signs 2 0x70a4a072))).map Grid.toRows)
private def box27074_6_gram12_run0 : Option (Grid 12) := box27074_6_gram12_run0Rows.map Grid.ofRows
private theorem box27074_6_gram12_run0_eq : (box27074_6_gram10_right.bind (run row27074Orientation.signs 2 0x70a4a072)) = box27074_6_gram12_run0 := by decide +kernel

private theorem box27074_6_gram12_run : box27074_6_gram10_right.bind (run row27074Orientation.signs 2 0x70a4a072) = box27074_6_gram12_run0 :=
  box27074_6_gram12_run0_eq

def box27074_6_gram12 : Tree 12 := .close 2 0x70a4a072
private theorem box27074_6_gram12_checked : box27074_6_gram12.checkToFrom row27074Orientation.signs (fun _ => false) box27074_6_gram10_right = true :=
  Tree.checkToFrom_close_eq box27074_6_gram12_run (by decide +kernel)

def box27074_6_gram10 : Tree 12 := .split 1 0x42a7 0 7 (64471885537308) box27074_6_gram11 box27074_6_gram12
private theorem box27074_6_gram10_checked : box27074_6_gram10.checkToFrom row27074Orientation.signs (fun _ => false) box27074_6_gram9_left = true :=
  Tree.checkToFrom_split_eq box27074_6_gram10_run box27074_6_gram10_left_eq box27074_6_gram10_right_eq box27074_6_gram11_checked box27074_6_gram12_checked

private theorem box27074_6_gram13_run : box27074_6_gram9_right.bind (run row27074Orientation.signs 0 0x0) = box27074_6_gram9_right :=
  run_from_zero row27074Orientation.signs 0 box27074_6_gram9_right

private def box27074_6_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27074Orientation.signs box27074_6_gram9_right 0 0 0 7 (64471885537308) false).map Grid.toRows)
private def box27074_6_gram13_left : Option (Grid 12) := box27074_6_gram13_leftRows.map Grid.ofRows
private theorem box27074_6_gram13_left_eq : splitChild? row27074Orientation.signs box27074_6_gram9_right 0 0 0 7 (64471885537308) false = box27074_6_gram13_left := by decide +kernel

private def box27074_6_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27074Orientation.signs box27074_6_gram9_right 0 0 0 7 (64471885537308) true).map Grid.toRows)
private def box27074_6_gram13_right : Option (Grid 12) := box27074_6_gram13_rightRows.map Grid.ofRows
private theorem box27074_6_gram13_right_eq : splitChild? row27074Orientation.signs box27074_6_gram9_right 0 0 0 7 (64471885537308) true = box27074_6_gram13_right := by decide +kernel

private def box27074_6_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27074_6_gram13_left.bind (run row27074Orientation.signs 19 0x50a3a573a043a372a0727042a24142315321502142702130732032102130a174327073407140))).map Grid.toRows)
private def box27074_6_gram14_run0 : Option (Grid 12) := box27074_6_gram14_run0Rows.map Grid.ofRows
private theorem box27074_6_gram14_run0_eq : (box27074_6_gram13_left.bind (run row27074Orientation.signs 19 0x50a3a573a043a372a0727042a24142315321502142702130732032102130a174327073407140)) = box27074_6_gram14_run0 := by decide +kernel

private theorem box27074_6_gram14_run : box27074_6_gram13_left.bind (run row27074Orientation.signs 19 0x50a3a573a043a372a0727042a24142315321502142702130732032102130a174327073407140) = box27074_6_gram14_run0 :=
  box27074_6_gram14_run0_eq

def box27074_6_gram14 : Tree 12 := .close 19 0x50a3a573a043a372a0727042a24142315321502142702130732032102130a174327073407140
private theorem box27074_6_gram14_checked : box27074_6_gram14.checkToFrom row27074Orientation.signs (fun _ => false) box27074_6_gram13_left = true :=
  Tree.checkToFrom_close_eq box27074_6_gram14_run (by decide +kernel)

private def box27074_6_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27074_6_gram13_right.bind (run row27074Orientation.signs 12 0x32104231a530423021303210a13021308073a07232707340))).map Grid.toRows)
private def box27074_6_gram15_run0 : Option (Grid 12) := box27074_6_gram15_run0Rows.map Grid.ofRows
private theorem box27074_6_gram15_run0_eq : (box27074_6_gram13_right.bind (run row27074Orientation.signs 12 0x32104231a530423021303210a13021308073a07232707340)) = box27074_6_gram15_run0 := by decide +kernel

private theorem box27074_6_gram15_run : box27074_6_gram13_right.bind (run row27074Orientation.signs 12 0x32104231a530423021303210a13021308073a07232707340) = box27074_6_gram15_run0 :=
  box27074_6_gram15_run0_eq

private def box27074_6_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27074Orientation.signs box27074_6_gram15_run0 0 0 4 7 (-43352836386112) false).map Grid.toRows)
private def box27074_6_gram15_left : Option (Grid 12) := box27074_6_gram15_leftRows.map Grid.ofRows
private theorem box27074_6_gram15_left_eq : splitChild? row27074Orientation.signs box27074_6_gram15_run0 0 0 4 7 (-43352836386112) false = box27074_6_gram15_left := by decide +kernel

private def box27074_6_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27074Orientation.signs box27074_6_gram15_run0 0 0 4 7 (-43352836386112) true).map Grid.toRows)
private def box27074_6_gram15_right : Option (Grid 12) := box27074_6_gram15_rightRows.map Grid.ofRows
private theorem box27074_6_gram15_right_eq : splitChild? row27074Orientation.signs box27074_6_gram15_run0 0 0 4 7 (-43352836386112) true = box27074_6_gram15_right := by decide +kernel

private def box27074_6_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27074_6_gram15_left.bind (run row27074Orientation.signs 4 0x10a4a174a0747140))).map Grid.toRows)
private def box27074_6_gram16_run0 : Option (Grid 12) := box27074_6_gram16_run0Rows.map Grid.ofRows
private theorem box27074_6_gram16_run0_eq : (box27074_6_gram15_left.bind (run row27074Orientation.signs 4 0x10a4a174a0747140)) = box27074_6_gram16_run0 := by decide +kernel

private theorem box27074_6_gram16_run : box27074_6_gram15_left.bind (run row27074Orientation.signs 4 0x10a4a174a0747140) = box27074_6_gram16_run0 :=
  box27074_6_gram16_run0_eq

def box27074_6_gram16 : Tree 12 := .close 4 0x10a4a174a0747140
private theorem box27074_6_gram16_checked : box27074_6_gram16.checkToFrom row27074Orientation.signs (fun _ => false) box27074_6_gram15_left = true :=
  Tree.checkToFrom_close_eq box27074_6_gram16_run (by decide +kernel)

private def box27074_6_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27074_6_gram15_right.bind (run row27074Orientation.signs 32 0x97b5b78597a4a9628532829192818271a2414231952153212130321085b995b892a65274a17491749843a962974271428532813282919781a241423198219521842154219321532193408230423021307120321092a691749074a25381438043a96297427142904297819281a241982153218470a5408230423021305410321097b892a6a2539843814380435032542193215321502184703240214080434231972184702140423032102140423042a792a697a4b753a253804382718470327073407140))).map Grid.toRows)
private def box27074_6_gram17_run0 : Option (Grid 12) := box27074_6_gram17_run0Rows.map Grid.ofRows
private theorem box27074_6_gram17_run0_eq : (box27074_6_gram15_right.bind (run row27074Orientation.signs 32 0x97b5b78597a4a9628532829192818271a2414231952153212130321085b995b892a65274a17491749843a962974271428532813282919781a241423198219521842154219321532193408230423021307120321092a691749074a25381438043a96297427142904297819281a241982153218470a5408230423021305410321097b892a6a2539843814380435032542193215321502184703240214080434231972184702140423032102140423042a792a697a4b753a253804382718470327073407140)) = box27074_6_gram17_run0 := by decide +kernel

private def box27074_6_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27074_6_gram17_run0.bind (run row27074Orientation.signs 32 0x97b5b78597a4a9628532829192818271a2414231952153212130321085b995b892a65274a17491749843a962974271428532813282919781a241423198219521842154219321532193408230423021307120321092a691749074a25381438043a96297427142904297819281a241982153218470a5408230423021305410321097b892a6))).map Grid.toRows)
private def box27074_6_gram17_run32 : Option (Grid 12) := box27074_6_gram17_run32Rows.map Grid.ofRows
private theorem box27074_6_gram17_run32_eq : (box27074_6_gram17_run0.bind (run row27074Orientation.signs 32 0x97b5b78597a4a9628532829192818271a2414231952153212130321085b995b892a65274a17491749843a962974271428532813282919781a241423198219521842154219321532193408230423021307120321092a691749074a25381438043a96297427142904297819281a241982153218470a5408230423021305410321097b892a6)) = box27074_6_gram17_run32 := by decide +kernel

private def box27074_6_gram17_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27074_6_gram17_run32.bind (run row27074Orientation.signs 32 0x97b5b78597a4a9628532829192818271a2414231952153212130321085b995b892a65274a17491749843a962974271428532813282919781a24142319821952184215421))).map Grid.toRows)
private def box27074_6_gram17_run64 : Option (Grid 12) := box27074_6_gram17_run64Rows.map Grid.ofRows
private theorem box27074_6_gram17_run64_eq : (box27074_6_gram17_run32.bind (run row27074Orientation.signs 32 0x97b5b78597a4a9628532829192818271a2414231952153212130321085b995b892a65274a17491749843a962974271428532813282919781a24142319821952184215421)) = box27074_6_gram17_run64 := by decide +kernel

private def box27074_6_gram17_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27074_6_gram17_run64.bind (run row27074Orientation.signs 2 0x97b5b785))).map Grid.toRows)
private def box27074_6_gram17_run96 : Option (Grid 12) := box27074_6_gram17_run96Rows.map Grid.ofRows
private theorem box27074_6_gram17_run96_eq : (box27074_6_gram17_run64.bind (run row27074Orientation.signs 2 0x97b5b785)) = box27074_6_gram17_run96 := by decide +kernel

private theorem box27074_6_gram17_run : box27074_6_gram15_right.bind (run row27074Orientation.signs 98 0x97b5b78597a4a9628532829192818271a2414231952153212130321085b995b892a65274a17491749843a962974271428532813282919781a241423198219521842154219321532193408230423021307120321092a691749074a25381438043a96297427142904297819281a241982153218470a5408230423021305410321097b892a6a2539843814380435032542193215321502184703240214080434231972184702140423032102140423042a792a697a4b753a253804382718470327073407140) = box27074_6_gram17_run96 :=
  run_from_eq row27074Orientation.signs 32 66 0x97b5b78597a4a9628532829192818271a2414231952153212130321085b995b892a65274a17491749843a962974271428532813282919781a241423198219521842154219321532193408230423021307120321092a691749074a25381438043a96297427142904297819281a241982153218470a5408230423021305410321097b892a6a2539843814380435032542193215321502184703240214080434231972184702140423032102140423042a792a697a4b753a253804382718470327073407140 box27074_6_gram17_run0_eq (run_from_eq row27074Orientation.signs 32 34 0x97b5b78597a4a9628532829192818271a2414231952153212130321085b995b892a65274a17491749843a962974271428532813282919781a241423198219521842154219321532193408230423021307120321092a691749074a25381438043a96297427142904297819281a241982153218470a5408230423021305410321097b892a6 box27074_6_gram17_run32_eq (run_from_eq row27074Orientation.signs 32 2 0x97b5b78597a4a9628532829192818271a2414231952153212130321085b995b892a65274a17491749843a962974271428532813282919781a24142319821952184215421 box27074_6_gram17_run64_eq (box27074_6_gram17_run96_eq)))

def box27074_6_gram17 : Tree 12 := .close 98 0x97b5b78597a4a9628532829192818271a2414231952153212130321085b995b892a65274a17491749843a962974271428532813282919781a241423198219521842154219321532193408230423021307120321092a691749074a25381438043a96297427142904297819281a241982153218470a5408230423021305410321097b892a6a2539843814380435032542193215321502184703240214080434231972184702140423032102140423042a792a697a4b753a253804382718470327073407140
private theorem box27074_6_gram17_checked : box27074_6_gram17.checkToFrom row27074Orientation.signs (fun _ => false) box27074_6_gram15_right = true :=
  Tree.checkToFrom_close_eq box27074_6_gram17_run (by decide +kernel)

def box27074_6_gram15 : Tree 12 := .split 12 0x32104231a530423021303210a13021308073a07232707340 4 7 (-43352836386112) box27074_6_gram16 box27074_6_gram17
private theorem box27074_6_gram15_checked : box27074_6_gram15.checkToFrom row27074Orientation.signs (fun _ => false) box27074_6_gram13_right = true :=
  Tree.checkToFrom_split_eq box27074_6_gram15_run box27074_6_gram15_left_eq box27074_6_gram15_right_eq box27074_6_gram16_checked box27074_6_gram17_checked

def box27074_6_gram13 : Tree 12 := .split 0 0x0 0 7 (64471885537308) box27074_6_gram14 box27074_6_gram15
private theorem box27074_6_gram13_checked : box27074_6_gram13.checkToFrom row27074Orientation.signs (fun _ => false) box27074_6_gram9_right = true :=
  Tree.checkToFrom_split_eq box27074_6_gram13_run box27074_6_gram13_left_eq box27074_6_gram13_right_eq box27074_6_gram14_checked box27074_6_gram15_checked

def box27074_6_gram9 : Tree 12 := .split 0 0x0 4 7 (-66641564686245) box27074_6_gram10 box27074_6_gram13
private theorem box27074_6_gram9_checked : box27074_6_gram9.checkToFrom row27074Orientation.signs (fun _ => false) box27074_6_gram8_left = true :=
  Tree.checkToFrom_split_eq box27074_6_gram9_run box27074_6_gram9_left_eq box27074_6_gram9_right_eq box27074_6_gram10_checked box27074_6_gram13_checked

private theorem box27074_6_gram18_run : box27074_6_gram8_right.bind (run row27074Orientation.signs 0 0x0) = box27074_6_gram8_right :=
  run_from_zero row27074Orientation.signs 0 box27074_6_gram8_right

private def box27074_6_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27074Orientation.signs box27074_6_gram8_right 0 0 4 7 (-66641564686245) false).map Grid.toRows)
private def box27074_6_gram18_left : Option (Grid 12) := box27074_6_gram18_leftRows.map Grid.ofRows
private theorem box27074_6_gram18_left_eq : splitChild? row27074Orientation.signs box27074_6_gram8_right 0 0 4 7 (-66641564686245) false = box27074_6_gram18_left := by decide +kernel

private def box27074_6_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27074Orientation.signs box27074_6_gram8_right 0 0 4 7 (-66641564686245) true).map Grid.toRows)
private def box27074_6_gram18_right : Option (Grid 12) := box27074_6_gram18_rightRows.map Grid.ofRows
private theorem box27074_6_gram18_right_eq : splitChild? row27074Orientation.signs box27074_6_gram8_right 0 0 4 7 (-66641564686245) true = box27074_6_gram18_right := by decide +kernel

private def box27074_6_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27074_6_gram18_left.bind (run row27074Orientation.signs 13 0xa17474a1a1407140a13070a4a041a031a130a174a07270417140))).map Grid.toRows)
private def box27074_6_gram19_run0 : Option (Grid 12) := box27074_6_gram19_run0Rows.map Grid.ofRows
private theorem box27074_6_gram19_run0_eq : (box27074_6_gram18_left.bind (run row27074Orientation.signs 13 0xa17474a1a1407140a13070a4a041a031a130a174a07270417140)) = box27074_6_gram19_run0 := by decide +kernel

private theorem box27074_6_gram19_run : box27074_6_gram18_left.bind (run row27074Orientation.signs 13 0xa17474a1a1407140a13070a4a041a031a130a174a07270417140) = box27074_6_gram19_run0 :=
  box27074_6_gram19_run0_eq

def box27074_6_gram19 : Tree 12 := .close 13 0xa17474a1a1407140a13070a4a041a031a130a174a07270417140
private theorem box27074_6_gram19_checked : box27074_6_gram19.checkToFrom row27074Orientation.signs (fun _ => false) box27074_6_gram18_left = true :=
  Tree.checkToFrom_close_eq box27074_6_gram19_run (by decide +kernel)

private def box27074_6_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27074_6_gram18_right.bind (run row27074Orientation.signs 18 0x4283a253a04184a0a1403210a174a041218082707140a530a130a17480a3a07270417140))).map Grid.toRows)
private def box27074_6_gram20_run0 : Option (Grid 12) := box27074_6_gram20_run0Rows.map Grid.ofRows
private theorem box27074_6_gram20_run0_eq : (box27074_6_gram18_right.bind (run row27074Orientation.signs 18 0x4283a253a04184a0a1403210a174a041218082707140a530a130a17480a3a07270417140)) = box27074_6_gram20_run0 := by decide +kernel

private theorem box27074_6_gram20_run : box27074_6_gram18_right.bind (run row27074Orientation.signs 18 0x4283a253a04184a0a1403210a174a041218082707140a530a130a17480a3a07270417140) = box27074_6_gram20_run0 :=
  box27074_6_gram20_run0_eq

private def box27074_6_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27074Orientation.signs box27074_6_gram20_run0 0 0 0 7 (138157575960310) false).map Grid.toRows)
private def box27074_6_gram20_left : Option (Grid 12) := box27074_6_gram20_leftRows.map Grid.ofRows
private theorem box27074_6_gram20_left_eq : splitChild? row27074Orientation.signs box27074_6_gram20_run0 0 0 0 7 (138157575960310) false = box27074_6_gram20_left := by decide +kernel

private def box27074_6_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27074Orientation.signs box27074_6_gram20_run0 0 0 0 7 (138157575960310) true).map Grid.toRows)
private def box27074_6_gram20_right : Option (Grid 12) := box27074_6_gram20_rightRows.map Grid.ofRows
private theorem box27074_6_gram20_right_eq : splitChild? row27074Orientation.signs box27074_6_gram20_run0 0 0 0 7 (138157575960310) true = box27074_6_gram20_right := by decide +kernel

private def box27074_6_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27074_6_gram20_left.bind (run row27074Orientation.signs 32 0x74204296928121808270427064a992a68043a962a9819281982184a02180a270827092a681438043a981a041982184a021808470a2708270a14092a6a17480a3a0727140))).map Grid.toRows)
private def box27074_6_gram21_run0 : Option (Grid 12) := box27074_6_gram21_run0Rows.map Grid.ofRows
private theorem box27074_6_gram21_run0_eq : (box27074_6_gram20_left.bind (run row27074Orientation.signs 32 0x74204296928121808270427064a992a68043a962a9819281982184a02180a270827092a681438043a981a041982184a021808470a2708270a14092a6a17480a3a0727140)) = box27074_6_gram21_run0 := by decide +kernel

private def box27074_6_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27074_6_gram21_run0.bind (run row27074Orientation.signs 2 0x74204296))).map Grid.toRows)
private def box27074_6_gram21_run32 : Option (Grid 12) := box27074_6_gram21_run32Rows.map Grid.ofRows
private theorem box27074_6_gram21_run32_eq : (box27074_6_gram21_run0.bind (run row27074Orientation.signs 2 0x74204296)) = box27074_6_gram21_run32 := by decide +kernel

private theorem box27074_6_gram21_run : box27074_6_gram20_left.bind (run row27074Orientation.signs 34 0x74204296928121808270427064a992a68043a962a9819281982184a02180a270827092a681438043a981a041982184a021808470a2708270a14092a6a17480a3a0727140) = box27074_6_gram21_run32 :=
  run_from_eq row27074Orientation.signs 32 2 0x74204296928121808270427064a992a68043a962a9819281982184a02180a270827092a681438043a981a041982184a021808470a2708270a14092a6a17480a3a0727140 box27074_6_gram21_run0_eq (box27074_6_gram21_run32_eq)

def box27074_6_gram21 : Tree 12 := .close 34 0x74204296928121808270427064a992a68043a962a9819281982184a02180a270827092a681438043a981a041982184a021808470a2708270a14092a6a17480a3a0727140
private theorem box27074_6_gram21_checked : box27074_6_gram21.checkToFrom row27074Orientation.signs (fun _ => false) box27074_6_gram20_left = true :=
  Tree.checkToFrom_close_eq box27074_6_gram21_run (by decide +kernel)

private def box27074_6_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27074_6_gram20_right.bind (run row27074Orientation.signs 14 0x1075504154a0a5305410508750a3a053a072a5718571807150717140))).map Grid.toRows)
private def box27074_6_gram22_run0 : Option (Grid 12) := box27074_6_gram22_run0Rows.map Grid.ofRows
private theorem box27074_6_gram22_run0_eq : (box27074_6_gram20_right.bind (run row27074Orientation.signs 14 0x1075504154a0a5305410508750a3a053a072a5718571807150717140)) = box27074_6_gram22_run0 := by decide +kernel

private theorem box27074_6_gram22_run : box27074_6_gram20_right.bind (run row27074Orientation.signs 14 0x1075504154a0a5305410508750a3a053a072a5718571807150717140) = box27074_6_gram22_run0 :=
  box27074_6_gram22_run0_eq

def box27074_6_gram22 : Tree 12 := .close 14 0x1075504154a0a5305410508750a3a053a072a5718571807150717140
private theorem box27074_6_gram22_checked : box27074_6_gram22.checkToFrom row27074Orientation.signs (fun _ => false) box27074_6_gram20_right = true :=
  Tree.checkToFrom_close_eq box27074_6_gram22_run (by decide +kernel)

def box27074_6_gram20 : Tree 12 := .split 18 0x4283a253a04184a0a1403210a174a041218082707140a530a130a17480a3a07270417140 0 7 (138157575960310) box27074_6_gram21 box27074_6_gram22
private theorem box27074_6_gram20_checked : box27074_6_gram20.checkToFrom row27074Orientation.signs (fun _ => false) box27074_6_gram18_right = true :=
  Tree.checkToFrom_split_eq box27074_6_gram20_run box27074_6_gram20_left_eq box27074_6_gram20_right_eq box27074_6_gram21_checked box27074_6_gram22_checked

def box27074_6_gram18 : Tree 12 := .split 0 0x0 4 7 (-66641564686245) box27074_6_gram19 box27074_6_gram20
private theorem box27074_6_gram18_checked : box27074_6_gram18.checkToFrom row27074Orientation.signs (fun _ => false) box27074_6_gram8_right = true :=
  Tree.checkToFrom_split_eq box27074_6_gram18_run box27074_6_gram18_left_eq box27074_6_gram18_right_eq box27074_6_gram19_checked box27074_6_gram20_checked

def box27074_6_gram8 : Tree 12 := .split 0 0x0 0 7 (108879662988638) box27074_6_gram9 box27074_6_gram18
private theorem box27074_6_gram8_checked : box27074_6_gram8.checkToFrom row27074Orientation.signs (fun _ => false) box27074_6_gram0_right = true :=
  Tree.checkToFrom_split_eq box27074_6_gram8_run box27074_6_gram8_left_eq box27074_6_gram8_right_eq box27074_6_gram9_checked box27074_6_gram18_checked

def box27074_6_gram0 : Tree 12 := .split 11 0xa25332102150a573a043705298b18271904150212150 4 7 (-113219021286511) box27074_6_gram1 box27074_6_gram8
private theorem box27074_6_gram0_checked : box27074_6_gram0.checkToFrom row27074Orientation.signs (fun _ => false) box27074_6_start = true :=
  Tree.checkToFrom_split_eq box27074_6_gram0_run box27074_6_gram0_left_eq box27074_6_gram0_right_eq box27074_6_gram1_checked box27074_6_gram8_checked

def box27074_6 : CoherenceTree 12 := .box box27074_6_gram0

theorem box27074_6_checked : box27074_6.withAngles row27074Pattern row27074Orientation.signs row27074Cuts
    (fun _ _ => false) (206004498580110, 206373934487043) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27074Pattern) (s := row27074Orientation.signs) (cuts := row27074Cuts)
    (finish := (fun _ _ => false)) (b := (206004498580110, 206373934487043)) (t := box27074_6_gram0)
    box27074_6_start_eq box27074_6_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
