module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27133Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27133Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27133 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27133_6_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27133Pattern row27133Cuts (206004498580110, 206373934487043)))).map Grid.toRows)
private def box27133_6_start : Option (Grid 12) := box27133_6_startRows.map Grid.ofRows
private theorem box27133_6_start_eq : (some (angleStart row27133Pattern row27133Cuts (206004498580110, 206373934487043))) = box27133_6_start := by decide +kernel

private def box27133_6_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27133_6_start.bind (run row27133Orientation.signs 22 0x4210321092812130321084938043903121303210938484932130321093848493a053a0439381904121303210))).map Grid.toRows)
private def box27133_6_gram0_run0 : Option (Grid 12) := box27133_6_gram0_run0Rows.map Grid.ofRows
private theorem box27133_6_gram0_run0_eq : (box27133_6_start.bind (run row27133Orientation.signs 22 0x4210321092812130321084938043903121303210938484932130321093848493a053a0439381904121303210)) = box27133_6_gram0_run0 := by decide +kernel

private theorem box27133_6_gram0_run : box27133_6_start.bind (run row27133Orientation.signs 22 0x4210321092812130321084938043903121303210938484932130321093848493a053a0439381904121303210) = box27133_6_gram0_run0 :=
  box27133_6_gram0_run0_eq

private def box27133_6_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27133Orientation.signs box27133_6_gram0_run0 0 0 0 7 (113219021286510) false).map Grid.toRows)
private def box27133_6_gram0_left : Option (Grid 12) := box27133_6_gram0_leftRows.map Grid.ofRows
private theorem box27133_6_gram0_left_eq : splitChild? row27133Orientation.signs box27133_6_gram0_run0 0 0 0 7 (113219021286510) false = box27133_6_gram0_left := by decide +kernel

private def box27133_6_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27133Orientation.signs box27133_6_gram0_run0 0 0 0 7 (113219021286510) true).map Grid.toRows)
private def box27133_6_gram0_right : Option (Grid 12) := box27133_6_gram0_rightRows.map Grid.ofRows
private theorem box27133_6_gram0_right_eq : splitChild? row27133Orientation.signs box27133_6_gram0_run0 0 0 0 7 (113219021286510) true = box27133_6_gram0_right := by decide +kernel

private def box27133_6_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27133_6_gram0_left.bind (run row27133Orientation.signs 4 0x213032a0a0729072))).map Grid.toRows)
private def box27133_6_gram1_run0 : Option (Grid 12) := box27133_6_gram1_run0Rows.map Grid.ofRows
private theorem box27133_6_gram1_run0_eq : (box27133_6_gram0_left.bind (run row27133Orientation.signs 4 0x213032a0a0729072)) = box27133_6_gram1_run0 := by decide +kernel

private theorem box27133_6_gram1_run : box27133_6_gram0_left.bind (run row27133Orientation.signs 4 0x213032a0a0729072) = box27133_6_gram1_run0 :=
  box27133_6_gram1_run0_eq

private def box27133_6_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27133Orientation.signs box27133_6_gram1_run0 0 0 4 7 (-113219021286511) false).map Grid.toRows)
private def box27133_6_gram1_left : Option (Grid 12) := box27133_6_gram1_leftRows.map Grid.ofRows
private theorem box27133_6_gram1_left_eq : splitChild? row27133Orientation.signs box27133_6_gram1_run0 0 0 4 7 (-113219021286511) false = box27133_6_gram1_left := by decide +kernel

private def box27133_6_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27133Orientation.signs box27133_6_gram1_run0 0 0 4 7 (-113219021286511) true).map Grid.toRows)
private def box27133_6_gram1_right : Option (Grid 12) := box27133_6_gram1_rightRows.map Grid.ofRows
private theorem box27133_6_gram1_right_eq : splitChild? row27133Orientation.signs box27133_6_gram1_run0 0 0 4 7 (-113219021286511) true = box27133_6_gram1_right := by decide +kernel

private def box27133_6_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27133_6_gram1_left.bind (run row27133Orientation.signs 4 0x70949072928170a4))).map Grid.toRows)
private def box27133_6_gram2_run0 : Option (Grid 12) := box27133_6_gram2_run0Rows.map Grid.ofRows
private theorem box27133_6_gram2_run0_eq : (box27133_6_gram1_left.bind (run row27133Orientation.signs 4 0x70949072928170a4)) = box27133_6_gram2_run0 := by decide +kernel

private theorem box27133_6_gram2_run : box27133_6_gram1_left.bind (run row27133Orientation.signs 4 0x70949072928170a4) = box27133_6_gram2_run0 :=
  box27133_6_gram2_run0_eq

def box27133_6_gram2 : Tree 12 := .close 4 0x70949072928170a4
private theorem box27133_6_gram2_checked : box27133_6_gram2.checkToFrom row27133Orientation.signs (fun _ => false) box27133_6_gram1_left = true :=
  Tree.checkToFrom_close_eq box27133_6_gram2_run (by decide +kernel)

private def box27133_6_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27133_6_gram1_right.bind (run row27133Orientation.signs 7 0x90727032923173a032a0a097a974))).map Grid.toRows)
private def box27133_6_gram3_run0 : Option (Grid 12) := box27133_6_gram3_run0Rows.map Grid.ofRows
private theorem box27133_6_gram3_run0_eq : (box27133_6_gram1_right.bind (run row27133Orientation.signs 7 0x90727032923173a032a0a097a974)) = box27133_6_gram3_run0 := by decide +kernel

private theorem box27133_6_gram3_run : box27133_6_gram1_right.bind (run row27133Orientation.signs 7 0x90727032923173a032a0a097a974) = box27133_6_gram3_run0 :=
  box27133_6_gram3_run0_eq

def box27133_6_gram3 : Tree 12 := .close 7 0x90727032923173a032a0a097a974
private theorem box27133_6_gram3_checked : box27133_6_gram3.checkToFrom row27133Orientation.signs (fun _ => false) box27133_6_gram1_right = true :=
  Tree.checkToFrom_close_eq box27133_6_gram3_run (by decide +kernel)

def box27133_6_gram1 : Tree 12 := .split 4 0x213032a0a0729072 4 7 (-113219021286511) box27133_6_gram2 box27133_6_gram3
private theorem box27133_6_gram1_checked : box27133_6_gram1.checkToFrom row27133Orientation.signs (fun _ => false) box27133_6_gram0_left = true :=
  Tree.checkToFrom_split_eq box27133_6_gram1_run box27133_6_gram1_left_eq box27133_6_gram1_right_eq box27133_6_gram2_checked box27133_6_gram3_checked

private theorem box27133_6_gram4_run : box27133_6_gram0_right.bind (run row27133Orientation.signs 0 0x0) = box27133_6_gram0_right :=
  run_from_zero row27133Orientation.signs 0 box27133_6_gram0_right

private def box27133_6_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27133Orientation.signs box27133_6_gram0_right 0 0 4 7 (-113219021286511) false).map Grid.toRows)
private def box27133_6_gram4_left : Option (Grid 12) := box27133_6_gram4_leftRows.map Grid.ofRows
private theorem box27133_6_gram4_left_eq : splitChild? row27133Orientation.signs box27133_6_gram0_right 0 0 4 7 (-113219021286511) false = box27133_6_gram4_left := by decide +kernel

private def box27133_6_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27133Orientation.signs box27133_6_gram0_right 0 0 4 7 (-113219021286511) true).map Grid.toRows)
private def box27133_6_gram4_right : Option (Grid 12) := box27133_6_gram4_rightRows.map Grid.ofRows
private theorem box27133_6_gram4_right_eq : splitChild? row27133Orientation.signs box27133_6_gram0_right 0 0 4 7 (-113219021286511) true = box27133_6_gram4_right := by decide +kernel

private theorem box27133_6_gram5_run : box27133_6_gram4_left.bind (run row27133Orientation.signs 0 0x0) = box27133_6_gram4_left :=
  run_from_zero row27133Orientation.signs 0 box27133_6_gram4_left

private def box27133_6_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27133Orientation.signs box27133_6_gram4_left 0 0 0 7 (159796477886776) false).map Grid.toRows)
private def box27133_6_gram5_left : Option (Grid 12) := box27133_6_gram5_leftRows.map Grid.ofRows
private theorem box27133_6_gram5_left_eq : splitChild? row27133Orientation.signs box27133_6_gram4_left 0 0 0 7 (159796477886776) false = box27133_6_gram5_left := by decide +kernel

private def box27133_6_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27133Orientation.signs box27133_6_gram4_left 0 0 0 7 (159796477886776) true).map Grid.toRows)
private def box27133_6_gram5_right : Option (Grid 12) := box27133_6_gram5_rightRows.map Grid.ofRows
private theorem box27133_6_gram5_right_eq : splitChild? row27133Orientation.signs box27133_6_gram4_left 0 0 0 7 (159796477886776) true = box27133_6_gram5_right := by decide +kernel

private def box27133_6_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27133_6_gram5_left.bind (run row27133Orientation.signs 9 0x904390729281934021309310907232707340))).map Grid.toRows)
private def box27133_6_gram6_run0 : Option (Grid 12) := box27133_6_gram6_run0Rows.map Grid.ofRows
private theorem box27133_6_gram6_run0_eq : (box27133_6_gram5_left.bind (run row27133Orientation.signs 9 0x904390729281934021309310907232707340)) = box27133_6_gram6_run0 := by decide +kernel

private theorem box27133_6_gram6_run : box27133_6_gram5_left.bind (run row27133Orientation.signs 9 0x904390729281934021309310907232707340) = box27133_6_gram6_run0 :=
  box27133_6_gram6_run0_eq

def box27133_6_gram6 : Tree 12 := .close 9 0x904390729281934021309310907232707340
private theorem box27133_6_gram6_checked : box27133_6_gram6.checkToFrom row27133Orientation.signs (fun _ => false) box27133_6_gram5_left = true :=
  Tree.checkToFrom_close_eq box27133_6_gram6_run (by decide +kernel)

private def box27133_6_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27133_6_gram5_right.bind (run row27133Orientation.signs 12 0x907292818270809190729281827021308074327073407320))).map Grid.toRows)
private def box27133_6_gram7_run0 : Option (Grid 12) := box27133_6_gram7_run0Rows.map Grid.ofRows
private theorem box27133_6_gram7_run0_eq : (box27133_6_gram5_right.bind (run row27133Orientation.signs 12 0x907292818270809190729281827021308074327073407320)) = box27133_6_gram7_run0 := by decide +kernel

private theorem box27133_6_gram7_run : box27133_6_gram5_right.bind (run row27133Orientation.signs 12 0x907292818270809190729281827021308074327073407320) = box27133_6_gram7_run0 :=
  box27133_6_gram7_run0_eq

private def box27133_6_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27133Orientation.signs box27133_6_gram7_run0 0 0 4 7 (-159796477886777) false).map Grid.toRows)
private def box27133_6_gram7_left : Option (Grid 12) := box27133_6_gram7_leftRows.map Grid.ofRows
private theorem box27133_6_gram7_left_eq : splitChild? row27133Orientation.signs box27133_6_gram7_run0 0 0 4 7 (-159796477886777) false = box27133_6_gram7_left := by decide +kernel

private def box27133_6_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27133Orientation.signs box27133_6_gram7_run0 0 0 4 7 (-159796477886777) true).map Grid.toRows)
private def box27133_6_gram7_right : Option (Grid 12) := box27133_6_gram7_rightRows.map Grid.ofRows
private theorem box27133_6_gram7_right_eq : splitChild? row27133Orientation.signs box27133_6_gram7_run0 0 0 4 7 (-159796477886777) true = box27133_6_gram7_right := by decide +kernel

private def box27133_6_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27133_6_gram7_left.bind (run row27133Orientation.signs 10 0x2140213042103210429721974287718484737140))).map Grid.toRows)
private def box27133_6_gram8_run0 : Option (Grid 12) := box27133_6_gram8_run0Rows.map Grid.ofRows
private theorem box27133_6_gram8_run0_eq : (box27133_6_gram7_left.bind (run row27133Orientation.signs 10 0x2140213042103210429721974287718484737140)) = box27133_6_gram8_run0 := by decide +kernel

private theorem box27133_6_gram8_run : box27133_6_gram7_left.bind (run row27133Orientation.signs 10 0x2140213042103210429721974287718484737140) = box27133_6_gram8_run0 :=
  box27133_6_gram8_run0_eq

def box27133_6_gram8 : Tree 12 := .close 10 0x2140213042103210429721974287718484737140
private theorem box27133_6_gram8_checked : box27133_6_gram8.checkToFrom row27133Orientation.signs (fun _ => false) box27133_6_gram7_left = true :=
  Tree.checkToFrom_close_eq box27133_6_gram8_run (by decide +kernel)

private def box27133_6_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27133_6_gram7_right.bind (run row27133Orientation.signs 12 0x421021a4a132423121402130429792818270324042978091))).map Grid.toRows)
private def box27133_6_gram9_run0 : Option (Grid 12) := box27133_6_gram9_run0Rows.map Grid.ofRows
private theorem box27133_6_gram9_run0_eq : (box27133_6_gram7_right.bind (run row27133Orientation.signs 12 0x421021a4a132423121402130429792818270324042978091)) = box27133_6_gram9_run0 := by decide +kernel

private theorem box27133_6_gram9_run : box27133_6_gram7_right.bind (run row27133Orientation.signs 12 0x421021a4a132423121402130429792818270324042978091) = box27133_6_gram9_run0 :=
  box27133_6_gram9_run0_eq

def box27133_6_gram9 : Tree 12 := .close 12 0x421021a4a132423121402130429792818270324042978091
private theorem box27133_6_gram9_checked : box27133_6_gram9.checkToFrom row27133Orientation.signs (fun _ => false) box27133_6_gram7_right = true :=
  Tree.checkToFrom_close_eq box27133_6_gram9_run (by decide +kernel)

def box27133_6_gram7 : Tree 12 := .split 12 0x907292818270809190729281827021308074327073407320 4 7 (-159796477886777) box27133_6_gram8 box27133_6_gram9
private theorem box27133_6_gram7_checked : box27133_6_gram7.checkToFrom row27133Orientation.signs (fun _ => false) box27133_6_gram5_right = true :=
  Tree.checkToFrom_split_eq box27133_6_gram7_run box27133_6_gram7_left_eq box27133_6_gram7_right_eq box27133_6_gram8_checked box27133_6_gram9_checked

def box27133_6_gram5 : Tree 12 := .split 0 0x0 0 7 (159796477886776) box27133_6_gram6 box27133_6_gram7
private theorem box27133_6_gram5_checked : box27133_6_gram5.checkToFrom row27133Orientation.signs (fun _ => false) box27133_6_gram4_left = true :=
  Tree.checkToFrom_split_eq box27133_6_gram5_run box27133_6_gram5_left_eq box27133_6_gram5_right_eq box27133_6_gram6_checked box27133_6_gram7_checked

private def box27133_6_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27133_6_gram4_right.bind (run row27133Orientation.signs 1 0xa974))).map Grid.toRows)
private def box27133_6_gram10_run0 : Option (Grid 12) := box27133_6_gram10_run0Rows.map Grid.ofRows
private theorem box27133_6_gram10_run0_eq : (box27133_6_gram4_right.bind (run row27133Orientation.signs 1 0xa974)) = box27133_6_gram10_run0 := by decide +kernel

private theorem box27133_6_gram10_run : box27133_6_gram4_right.bind (run row27133Orientation.signs 1 0xa974) = box27133_6_gram10_run0 :=
  box27133_6_gram10_run0_eq

private def box27133_6_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27133Orientation.signs box27133_6_gram10_run0 0 0 0 7 (159796477886776) false).map Grid.toRows)
private def box27133_6_gram10_left : Option (Grid 12) := box27133_6_gram10_leftRows.map Grid.ofRows
private theorem box27133_6_gram10_left_eq : splitChild? row27133Orientation.signs box27133_6_gram10_run0 0 0 0 7 (159796477886776) false = box27133_6_gram10_left := by decide +kernel

private def box27133_6_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27133Orientation.signs box27133_6_gram10_run0 0 0 0 7 (159796477886776) true).map Grid.toRows)
private def box27133_6_gram10_right : Option (Grid 12) := box27133_6_gram10_rightRows.map Grid.ofRows
private theorem box27133_6_gram10_right_eq : splitChild? row27133Orientation.signs box27133_6_gram10_run0 0 0 0 7 (159796477886776) true = box27133_6_gram10_right := by decide +kernel

private def box27133_6_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27133_6_gram10_left.bind (run row27133Orientation.signs 3 0xa097a0949072))).map Grid.toRows)
private def box27133_6_gram11_run0 : Option (Grid 12) := box27133_6_gram11_run0Rows.map Grid.ofRows
private theorem box27133_6_gram11_run0_eq : (box27133_6_gram10_left.bind (run row27133Orientation.signs 3 0xa097a0949072)) = box27133_6_gram11_run0 := by decide +kernel

private theorem box27133_6_gram11_run : box27133_6_gram10_left.bind (run row27133Orientation.signs 3 0xa097a0949072) = box27133_6_gram11_run0 :=
  box27133_6_gram11_run0_eq

def box27133_6_gram11 : Tree 12 := .close 3 0xa097a0949072
private theorem box27133_6_gram11_checked : box27133_6_gram11.checkToFrom row27133Orientation.signs (fun _ => false) box27133_6_gram10_left = true :=
  Tree.checkToFrom_close_eq box27133_6_gram11_run (by decide +kernel)

private def box27133_6_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27133_6_gram10_right.bind (run row27133Orientation.signs 1 0x8270))).map Grid.toRows)
private def box27133_6_gram12_run0 : Option (Grid 12) := box27133_6_gram12_run0Rows.map Grid.ofRows
private theorem box27133_6_gram12_run0_eq : (box27133_6_gram10_right.bind (run row27133Orientation.signs 1 0x8270)) = box27133_6_gram12_run0 := by decide +kernel

private theorem box27133_6_gram12_run : box27133_6_gram10_right.bind (run row27133Orientation.signs 1 0x8270) = box27133_6_gram12_run0 :=
  box27133_6_gram12_run0_eq

private def box27133_6_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27133Orientation.signs box27133_6_gram12_run0 0 0 4 7 (-66641564686245) false).map Grid.toRows)
private def box27133_6_gram12_left : Option (Grid 12) := box27133_6_gram12_leftRows.map Grid.ofRows
private theorem box27133_6_gram12_left_eq : splitChild? row27133Orientation.signs box27133_6_gram12_run0 0 0 4 7 (-66641564686245) false = box27133_6_gram12_left := by decide +kernel

private def box27133_6_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27133Orientation.signs box27133_6_gram12_run0 0 0 4 7 (-66641564686245) true).map Grid.toRows)
private def box27133_6_gram12_right : Option (Grid 12) := box27133_6_gram12_rightRows.map Grid.ofRows
private theorem box27133_6_gram12_right_eq : splitChild? row27133Orientation.signs box27133_6_gram12_run0 0 0 4 7 (-66641564686245) true = box27133_6_gram12_right := by decide +kernel

private def box27133_6_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27133_6_gram12_left.bind (run row27133Orientation.signs 1 0x7340))).map Grid.toRows)
private def box27133_6_gram13_run0 : Option (Grid 12) := box27133_6_gram13_run0Rows.map Grid.ofRows
private theorem box27133_6_gram13_run0_eq : (box27133_6_gram12_left.bind (run row27133Orientation.signs 1 0x7340)) = box27133_6_gram13_run0 := by decide +kernel

private theorem box27133_6_gram13_run : box27133_6_gram12_left.bind (run row27133Orientation.signs 1 0x7340) = box27133_6_gram13_run0 :=
  box27133_6_gram13_run0_eq

private def box27133_6_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27133Orientation.signs box27133_6_gram13_run0 0 0 0 7 (183085206186909) false).map Grid.toRows)
private def box27133_6_gram13_left : Option (Grid 12) := box27133_6_gram13_leftRows.map Grid.ofRows
private theorem box27133_6_gram13_left_eq : splitChild? row27133Orientation.signs box27133_6_gram13_run0 0 0 0 7 (183085206186909) false = box27133_6_gram13_left := by decide +kernel

private def box27133_6_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27133Orientation.signs box27133_6_gram13_run0 0 0 0 7 (183085206186909) true).map Grid.toRows)
private def box27133_6_gram13_right : Option (Grid 12) := box27133_6_gram13_rightRows.map Grid.ofRows
private theorem box27133_6_gram13_right_eq : splitChild? row27133Orientation.signs box27133_6_gram13_run0 0 0 0 7 (183085206186909) true = box27133_6_gram13_right := by decide +kernel

private def box27133_6_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27133_6_gram13_left.bind (run row27133Orientation.signs 5 0x40979074907292818270))).map Grid.toRows)
private def box27133_6_gram14_run0 : Option (Grid 12) := box27133_6_gram14_run0Rows.map Grid.ofRows
private theorem box27133_6_gram14_run0_eq : (box27133_6_gram13_left.bind (run row27133Orientation.signs 5 0x40979074907292818270)) = box27133_6_gram14_run0 := by decide +kernel

private theorem box27133_6_gram14_run : box27133_6_gram13_left.bind (run row27133Orientation.signs 5 0x40979074907292818270) = box27133_6_gram14_run0 :=
  box27133_6_gram14_run0_eq

def box27133_6_gram14 : Tree 12 := .close 5 0x40979074907292818270
private theorem box27133_6_gram14_checked : box27133_6_gram14.checkToFrom row27133Orientation.signs (fun _ => false) box27133_6_gram13_left = true :=
  Tree.checkToFrom_close_eq box27133_6_gram14_run (by decide +kernel)

private def box27133_6_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27133_6_gram13_right.bind (run row27133Orientation.signs 17 0x82919271827171402140423071302130321042972197928182707340714071307320))).map Grid.toRows)
private def box27133_6_gram15_run0 : Option (Grid 12) := box27133_6_gram15_run0Rows.map Grid.ofRows
private theorem box27133_6_gram15_run0_eq : (box27133_6_gram13_right.bind (run row27133Orientation.signs 17 0x82919271827171402140423071302130321042972197928182707340714071307320)) = box27133_6_gram15_run0 := by decide +kernel

private theorem box27133_6_gram15_run : box27133_6_gram13_right.bind (run row27133Orientation.signs 17 0x82919271827171402140423071302130321042972197928182707340714071307320) = box27133_6_gram15_run0 :=
  box27133_6_gram15_run0_eq

def box27133_6_gram15 : Tree 12 := .close 17 0x82919271827171402140423071302130321042972197928182707340714071307320
private theorem box27133_6_gram15_checked : box27133_6_gram15.checkToFrom row27133Orientation.signs (fun _ => false) box27133_6_gram13_right = true :=
  Tree.checkToFrom_close_eq box27133_6_gram15_run (by decide +kernel)

def box27133_6_gram13 : Tree 12 := .split 1 0x7340 0 7 (183085206186909) box27133_6_gram14 box27133_6_gram15
private theorem box27133_6_gram13_checked : box27133_6_gram13.checkToFrom row27133Orientation.signs (fun _ => false) box27133_6_gram12_left = true :=
  Tree.checkToFrom_split_eq box27133_6_gram13_run box27133_6_gram13_left_eq box27133_6_gram13_right_eq box27133_6_gram14_checked box27133_6_gram15_checked

private def box27133_6_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27133_6_gram12_right.bind (run row27133Orientation.signs 9 0x20744283824142703240214074a942a7a974))).map Grid.toRows)
private def box27133_6_gram16_run0 : Option (Grid 12) := box27133_6_gram16_run0Rows.map Grid.ofRows
private theorem box27133_6_gram16_run0_eq : (box27133_6_gram12_right.bind (run row27133Orientation.signs 9 0x20744283824142703240214074a942a7a974)) = box27133_6_gram16_run0 := by decide +kernel

private theorem box27133_6_gram16_run : box27133_6_gram12_right.bind (run row27133Orientation.signs 9 0x20744283824142703240214074a942a7a974) = box27133_6_gram16_run0 :=
  box27133_6_gram16_run0_eq

def box27133_6_gram16 : Tree 12 := .close 9 0x20744283824142703240214074a942a7a974
private theorem box27133_6_gram16_checked : box27133_6_gram16.checkToFrom row27133Orientation.signs (fun _ => false) box27133_6_gram12_right = true :=
  Tree.checkToFrom_close_eq box27133_6_gram16_run (by decide +kernel)

def box27133_6_gram12 : Tree 12 := .split 1 0x8270 4 7 (-66641564686245) box27133_6_gram13 box27133_6_gram16
private theorem box27133_6_gram12_checked : box27133_6_gram12.checkToFrom row27133Orientation.signs (fun _ => false) box27133_6_gram10_right = true :=
  Tree.checkToFrom_split_eq box27133_6_gram12_run box27133_6_gram12_left_eq box27133_6_gram12_right_eq box27133_6_gram13_checked box27133_6_gram16_checked

def box27133_6_gram10 : Tree 12 := .split 1 0xa974 0 7 (159796477886776) box27133_6_gram11 box27133_6_gram12
private theorem box27133_6_gram10_checked : box27133_6_gram10.checkToFrom row27133Orientation.signs (fun _ => false) box27133_6_gram4_right = true :=
  Tree.checkToFrom_split_eq box27133_6_gram10_run box27133_6_gram10_left_eq box27133_6_gram10_right_eq box27133_6_gram11_checked box27133_6_gram12_checked

def box27133_6_gram4 : Tree 12 := .split 0 0x0 4 7 (-113219021286511) box27133_6_gram5 box27133_6_gram10
private theorem box27133_6_gram4_checked : box27133_6_gram4.checkToFrom row27133Orientation.signs (fun _ => false) box27133_6_gram0_right = true :=
  Tree.checkToFrom_split_eq box27133_6_gram4_run box27133_6_gram4_left_eq box27133_6_gram4_right_eq box27133_6_gram5_checked box27133_6_gram10_checked

def box27133_6_gram0 : Tree 12 := .split 22 0x4210321092812130321084938043903121303210938484932130321093848493a053a0439381904121303210 0 7 (113219021286510) box27133_6_gram1 box27133_6_gram4
private theorem box27133_6_gram0_checked : box27133_6_gram0.checkToFrom row27133Orientation.signs (fun _ => false) box27133_6_start = true :=
  Tree.checkToFrom_split_eq box27133_6_gram0_run box27133_6_gram0_left_eq box27133_6_gram0_right_eq box27133_6_gram1_checked box27133_6_gram4_checked

def box27133_6 : CoherenceTree 12 := .box box27133_6_gram0

theorem box27133_6_checked : box27133_6.withAngles row27133Pattern row27133Orientation.signs row27133Cuts
    (fun _ _ => false) (206004498580110, 206373934487043) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27133Pattern) (s := row27133Orientation.signs) (cuts := row27133Cuts)
    (finish := (fun _ _ => false)) (b := (206004498580110, 206373934487043)) (t := box27133_6_gram0)
    box27133_6_start_eq box27133_6_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
