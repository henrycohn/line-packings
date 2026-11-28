module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27133Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27133Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27133 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27133_7_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27133Pattern row27133Cuts (206373934487043, 206743370393976)))).map Grid.toRows)
private def box27133_7_start : Option (Grid 12) := box27133_7_startRows.map Grid.ofRows
private theorem box27133_7_start_eq : (some (angleStart row27133Pattern row27133Cuts (206373934487043, 206743370393976))) = box27133_7_start := by decide +kernel

private def box27133_7_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27133_7_start.bind (run row27133Orientation.signs 16 0x90314230213032108493804392812130321093848493a053a043904121303210))).map Grid.toRows)
private def box27133_7_gram0_run0 : Option (Grid 12) := box27133_7_gram0_run0Rows.map Grid.ofRows
private theorem box27133_7_gram0_run0_eq : (box27133_7_start.bind (run row27133Orientation.signs 16 0x90314230213032108493804392812130321093848493a053a043904121303210)) = box27133_7_gram0_run0 := by decide +kernel

private theorem box27133_7_gram0_run : box27133_7_start.bind (run row27133Orientation.signs 16 0x90314230213032108493804392812130321093848493a053a043904121303210) = box27133_7_gram0_run0 :=
  box27133_7_gram0_run0_eq

private def box27133_7_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27133Orientation.signs box27133_7_gram0_run0 0 0 0 7 (113944985933378) false).map Grid.toRows)
private def box27133_7_gram0_left : Option (Grid 12) := box27133_7_gram0_leftRows.map Grid.ofRows
private theorem box27133_7_gram0_left_eq : splitChild? row27133Orientation.signs box27133_7_gram0_run0 0 0 0 7 (113944985933378) false = box27133_7_gram0_left := by decide +kernel

private def box27133_7_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27133Orientation.signs box27133_7_gram0_run0 0 0 0 7 (113944985933378) true).map Grid.toRows)
private def box27133_7_gram0_right : Option (Grid 12) := box27133_7_gram0_rightRows.map Grid.ofRows
private theorem box27133_7_gram0_right_eq : splitChild? row27133Orientation.signs box27133_7_gram0_run0 0 0 0 7 (113944985933378) true = box27133_7_gram0_right := by decide +kernel

private def box27133_7_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27133_7_gram0_left.bind (run row27133Orientation.signs 5 0xa132213032a0a0729072))).map Grid.toRows)
private def box27133_7_gram1_run0 : Option (Grid 12) := box27133_7_gram1_run0Rows.map Grid.ofRows
private theorem box27133_7_gram1_run0_eq : (box27133_7_gram0_left.bind (run row27133Orientation.signs 5 0xa132213032a0a0729072)) = box27133_7_gram1_run0 := by decide +kernel

private theorem box27133_7_gram1_run : box27133_7_gram0_left.bind (run row27133Orientation.signs 5 0xa132213032a0a0729072) = box27133_7_gram1_run0 :=
  box27133_7_gram1_run0_eq

private def box27133_7_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27133Orientation.signs box27133_7_gram1_run0 0 0 4 7 (-113944985933378) false).map Grid.toRows)
private def box27133_7_gram1_left : Option (Grid 12) := box27133_7_gram1_leftRows.map Grid.ofRows
private theorem box27133_7_gram1_left_eq : splitChild? row27133Orientation.signs box27133_7_gram1_run0 0 0 4 7 (-113944985933378) false = box27133_7_gram1_left := by decide +kernel

private def box27133_7_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27133Orientation.signs box27133_7_gram1_run0 0 0 4 7 (-113944985933378) true).map Grid.toRows)
private def box27133_7_gram1_right : Option (Grid 12) := box27133_7_gram1_rightRows.map Grid.ofRows
private theorem box27133_7_gram1_right_eq : splitChild? row27133Orientation.signs box27133_7_gram1_run0 0 0 4 7 (-113944985933378) true = box27133_7_gram1_right := by decide +kernel

private def box27133_7_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27133_7_gram1_left.bind (run row27133Orientation.signs 2 0x71a47340))).map Grid.toRows)
private def box27133_7_gram2_run0 : Option (Grid 12) := box27133_7_gram2_run0Rows.map Grid.ofRows
private theorem box27133_7_gram2_run0_eq : (box27133_7_gram1_left.bind (run row27133Orientation.signs 2 0x71a47340)) = box27133_7_gram2_run0 := by decide +kernel

private theorem box27133_7_gram2_run : box27133_7_gram1_left.bind (run row27133Orientation.signs 2 0x71a47340) = box27133_7_gram2_run0 :=
  box27133_7_gram2_run0_eq

private def box27133_7_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27133Orientation.signs box27133_7_gram2_run0 0 0 0 7 (67545793703079) false).map Grid.toRows)
private def box27133_7_gram2_left : Option (Grid 12) := box27133_7_gram2_leftRows.map Grid.ofRows
private theorem box27133_7_gram2_left_eq : splitChild? row27133Orientation.signs box27133_7_gram2_run0 0 0 0 7 (67545793703079) false = box27133_7_gram2_left := by decide +kernel

private def box27133_7_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27133Orientation.signs box27133_7_gram2_run0 0 0 0 7 (67545793703079) true).map Grid.toRows)
private def box27133_7_gram2_right : Option (Grid 12) := box27133_7_gram2_rightRows.map Grid.ofRows
private theorem box27133_7_gram2_right_eq : splitChild? row27133Orientation.signs box27133_7_gram2_run0 0 0 0 7 (67545793703079) true = box27133_7_gram2_right := by decide +kernel

private def box27133_7_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27133_7_gram2_left.bind (run row27133Orientation.signs 11 0x9072928182717041903174a093707140743071307310))).map Grid.toRows)
private def box27133_7_gram3_run0 : Option (Grid 12) := box27133_7_gram3_run0Rows.map Grid.ofRows
private theorem box27133_7_gram3_run0_eq : (box27133_7_gram2_left.bind (run row27133Orientation.signs 11 0x9072928182717041903174a093707140743071307310)) = box27133_7_gram3_run0 := by decide +kernel

private theorem box27133_7_gram3_run : box27133_7_gram2_left.bind (run row27133Orientation.signs 11 0x9072928182717041903174a093707140743071307310) = box27133_7_gram3_run0 :=
  box27133_7_gram3_run0_eq

def box27133_7_gram3 : Tree 12 := .close 11 0x9072928182717041903174a093707140743071307310
private theorem box27133_7_gram3_checked : box27133_7_gram3.checkToFrom row27133Orientation.signs (fun _ => false) box27133_7_gram2_left = true :=
  Tree.checkToFrom_close_eq box27133_7_gram3_run (by decide +kernel)

private def box27133_7_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27133_7_gram2_right.bind (run row27133Orientation.signs 3 0x709490729281))).map Grid.toRows)
private def box27133_7_gram4_run0 : Option (Grid 12) := box27133_7_gram4_run0Rows.map Grid.ofRows
private theorem box27133_7_gram4_run0_eq : (box27133_7_gram2_right.bind (run row27133Orientation.signs 3 0x709490729281)) = box27133_7_gram4_run0 := by decide +kernel

private theorem box27133_7_gram4_run : box27133_7_gram2_right.bind (run row27133Orientation.signs 3 0x709490729281) = box27133_7_gram4_run0 :=
  box27133_7_gram4_run0_eq

def box27133_7_gram4 : Tree 12 := .close 3 0x709490729281
private theorem box27133_7_gram4_checked : box27133_7_gram4.checkToFrom row27133Orientation.signs (fun _ => false) box27133_7_gram2_right = true :=
  Tree.checkToFrom_close_eq box27133_7_gram4_run (by decide +kernel)

def box27133_7_gram2 : Tree 12 := .split 2 0x71a47340 0 7 (67545793703079) box27133_7_gram3 box27133_7_gram4
private theorem box27133_7_gram2_checked : box27133_7_gram2.checkToFrom row27133Orientation.signs (fun _ => false) box27133_7_gram1_left = true :=
  Tree.checkToFrom_split_eq box27133_7_gram2_run box27133_7_gram2_left_eq box27133_7_gram2_right_eq box27133_7_gram3_checked box27133_7_gram4_checked

private def box27133_7_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27133_7_gram1_right.bind (run row27133Orientation.signs 6 0x9072703232a090a7a097a974))).map Grid.toRows)
private def box27133_7_gram5_run0 : Option (Grid 12) := box27133_7_gram5_run0Rows.map Grid.ofRows
private theorem box27133_7_gram5_run0_eq : (box27133_7_gram1_right.bind (run row27133Orientation.signs 6 0x9072703232a090a7a097a974)) = box27133_7_gram5_run0 := by decide +kernel

private theorem box27133_7_gram5_run : box27133_7_gram1_right.bind (run row27133Orientation.signs 6 0x9072703232a090a7a097a974) = box27133_7_gram5_run0 :=
  box27133_7_gram5_run0_eq

def box27133_7_gram5 : Tree 12 := .close 6 0x9072703232a090a7a097a974
private theorem box27133_7_gram5_checked : box27133_7_gram5.checkToFrom row27133Orientation.signs (fun _ => false) box27133_7_gram1_right = true :=
  Tree.checkToFrom_close_eq box27133_7_gram5_run (by decide +kernel)

def box27133_7_gram1 : Tree 12 := .split 5 0xa132213032a0a0729072 4 7 (-113944985933378) box27133_7_gram2 box27133_7_gram5
private theorem box27133_7_gram1_checked : box27133_7_gram1.checkToFrom row27133Orientation.signs (fun _ => false) box27133_7_gram0_left = true :=
  Tree.checkToFrom_split_eq box27133_7_gram1_run box27133_7_gram1_left_eq box27133_7_gram1_right_eq box27133_7_gram2_checked box27133_7_gram5_checked

private theorem box27133_7_gram6_run : box27133_7_gram0_right.bind (run row27133Orientation.signs 0 0x0) = box27133_7_gram0_right :=
  run_from_zero row27133Orientation.signs 0 box27133_7_gram0_right

private def box27133_7_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27133Orientation.signs box27133_7_gram0_right 0 0 4 7 (-113944985933378) false).map Grid.toRows)
private def box27133_7_gram6_left : Option (Grid 12) := box27133_7_gram6_leftRows.map Grid.ofRows
private theorem box27133_7_gram6_left_eq : splitChild? row27133Orientation.signs box27133_7_gram0_right 0 0 4 7 (-113944985933378) false = box27133_7_gram6_left := by decide +kernel

private def box27133_7_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27133Orientation.signs box27133_7_gram0_right 0 0 4 7 (-113944985933378) true).map Grid.toRows)
private def box27133_7_gram6_right : Option (Grid 12) := box27133_7_gram6_rightRows.map Grid.ofRows
private theorem box27133_7_gram6_right_eq : splitChild? row27133Orientation.signs box27133_7_gram0_right 0 0 4 7 (-113944985933378) true = box27133_7_gram6_right := by decide +kernel

private theorem box27133_7_gram7_run : box27133_7_gram6_left.bind (run row27133Orientation.signs 0 0x0) = box27133_7_gram6_left :=
  run_from_zero row27133Orientation.signs 0 box27133_7_gram6_left

private def box27133_7_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27133Orientation.signs box27133_7_gram6_left 0 0 0 7 (160344178163677) false).map Grid.toRows)
private def box27133_7_gram7_left : Option (Grid 12) := box27133_7_gram7_leftRows.map Grid.ofRows
private theorem box27133_7_gram7_left_eq : splitChild? row27133Orientation.signs box27133_7_gram6_left 0 0 0 7 (160344178163677) false = box27133_7_gram7_left := by decide +kernel

private def box27133_7_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27133Orientation.signs box27133_7_gram6_left 0 0 0 7 (160344178163677) true).map Grid.toRows)
private def box27133_7_gram7_right : Option (Grid 12) := box27133_7_gram7_rightRows.map Grid.ofRows
private theorem box27133_7_gram7_right_eq : splitChild? row27133Orientation.signs box27133_7_gram6_left 0 0 0 7 (160344178163677) true = box27133_7_gram7_right := by decide +kernel

private def box27133_7_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27133_7_gram7_left.bind (run row27133Orientation.signs 11 0x90439072928198319340914021309310907232707340))).map Grid.toRows)
private def box27133_7_gram8_run0 : Option (Grid 12) := box27133_7_gram8_run0Rows.map Grid.ofRows
private theorem box27133_7_gram8_run0_eq : (box27133_7_gram7_left.bind (run row27133Orientation.signs 11 0x90439072928198319340914021309310907232707340)) = box27133_7_gram8_run0 := by decide +kernel

private theorem box27133_7_gram8_run : box27133_7_gram7_left.bind (run row27133Orientation.signs 11 0x90439072928198319340914021309310907232707340) = box27133_7_gram8_run0 :=
  box27133_7_gram8_run0_eq

def box27133_7_gram8 : Tree 12 := .close 11 0x90439072928198319340914021309310907232707340
private theorem box27133_7_gram8_checked : box27133_7_gram8.checkToFrom row27133Orientation.signs (fun _ => false) box27133_7_gram7_left = true :=
  Tree.checkToFrom_close_eq box27133_7_gram8_run (by decide +kernel)

private def box27133_7_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27133_7_gram7_right.bind (run row27133Orientation.signs 20 0x90729281827080919072928182708091907292818270809190729281827021308074327073407320))).map Grid.toRows)
private def box27133_7_gram9_run0 : Option (Grid 12) := box27133_7_gram9_run0Rows.map Grid.ofRows
private theorem box27133_7_gram9_run0_eq : (box27133_7_gram7_right.bind (run row27133Orientation.signs 20 0x90729281827080919072928182708091907292818270809190729281827021308074327073407320)) = box27133_7_gram9_run0 := by decide +kernel

private theorem box27133_7_gram9_run : box27133_7_gram7_right.bind (run row27133Orientation.signs 20 0x90729281827080919072928182708091907292818270809190729281827021308074327073407320) = box27133_7_gram9_run0 :=
  box27133_7_gram9_run0_eq

private def box27133_7_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27133Orientation.signs box27133_7_gram9_run0 0 0 4 7 (-160344178163677) false).map Grid.toRows)
private def box27133_7_gram9_left : Option (Grid 12) := box27133_7_gram9_leftRows.map Grid.ofRows
private theorem box27133_7_gram9_left_eq : splitChild? row27133Orientation.signs box27133_7_gram9_run0 0 0 4 7 (-160344178163677) false = box27133_7_gram9_left := by decide +kernel

private def box27133_7_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27133Orientation.signs box27133_7_gram9_run0 0 0 4 7 (-160344178163677) true).map Grid.toRows)
private def box27133_7_gram9_right : Option (Grid 12) := box27133_7_gram9_rightRows.map Grid.ofRows
private theorem box27133_7_gram9_right_eq : splitChild? row27133Orientation.signs box27133_7_gram9_run0 0 0 4 7 (-160344178163677) true = box27133_7_gram9_right := by decide +kernel

private def box27133_7_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27133_7_gram9_left.bind (run row27133Orientation.signs 10 0x2140213042103210429721974287718484737140))).map Grid.toRows)
private def box27133_7_gram10_run0 : Option (Grid 12) := box27133_7_gram10_run0Rows.map Grid.ofRows
private theorem box27133_7_gram10_run0_eq : (box27133_7_gram9_left.bind (run row27133Orientation.signs 10 0x2140213042103210429721974287718484737140)) = box27133_7_gram10_run0 := by decide +kernel

private theorem box27133_7_gram10_run : box27133_7_gram9_left.bind (run row27133Orientation.signs 10 0x2140213042103210429721974287718484737140) = box27133_7_gram10_run0 :=
  box27133_7_gram10_run0_eq

def box27133_7_gram10 : Tree 12 := .close 10 0x2140213042103210429721974287718484737140
private theorem box27133_7_gram10_checked : box27133_7_gram10.checkToFrom row27133Orientation.signs (fun _ => false) box27133_7_gram9_left = true :=
  Tree.checkToFrom_close_eq box27133_7_gram10_run (by decide +kernel)

private def box27133_7_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27133_7_gram9_right.bind (run row27133Orientation.signs 19 0x421021a4a1323241423132402140213042979281324021304297827492818270324042978091))).map Grid.toRows)
private def box27133_7_gram11_run0 : Option (Grid 12) := box27133_7_gram11_run0Rows.map Grid.ofRows
private theorem box27133_7_gram11_run0_eq : (box27133_7_gram9_right.bind (run row27133Orientation.signs 19 0x421021a4a1323241423132402140213042979281324021304297827492818270324042978091)) = box27133_7_gram11_run0 := by decide +kernel

private theorem box27133_7_gram11_run : box27133_7_gram9_right.bind (run row27133Orientation.signs 19 0x421021a4a1323241423132402140213042979281324021304297827492818270324042978091) = box27133_7_gram11_run0 :=
  box27133_7_gram11_run0_eq

def box27133_7_gram11 : Tree 12 := .close 19 0x421021a4a1323241423132402140213042979281324021304297827492818270324042978091
private theorem box27133_7_gram11_checked : box27133_7_gram11.checkToFrom row27133Orientation.signs (fun _ => false) box27133_7_gram9_right = true :=
  Tree.checkToFrom_close_eq box27133_7_gram11_run (by decide +kernel)

def box27133_7_gram9 : Tree 12 := .split 20 0x90729281827080919072928182708091907292818270809190729281827021308074327073407320 4 7 (-160344178163677) box27133_7_gram10 box27133_7_gram11
private theorem box27133_7_gram9_checked : box27133_7_gram9.checkToFrom row27133Orientation.signs (fun _ => false) box27133_7_gram7_right = true :=
  Tree.checkToFrom_split_eq box27133_7_gram9_run box27133_7_gram9_left_eq box27133_7_gram9_right_eq box27133_7_gram10_checked box27133_7_gram11_checked

def box27133_7_gram7 : Tree 12 := .split 0 0x0 0 7 (160344178163677) box27133_7_gram8 box27133_7_gram9
private theorem box27133_7_gram7_checked : box27133_7_gram7.checkToFrom row27133Orientation.signs (fun _ => false) box27133_7_gram6_left = true :=
  Tree.checkToFrom_split_eq box27133_7_gram7_run box27133_7_gram7_left_eq box27133_7_gram7_right_eq box27133_7_gram8_checked box27133_7_gram9_checked

private def box27133_7_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27133_7_gram6_right.bind (run row27133Orientation.signs 1 0xa974))).map Grid.toRows)
private def box27133_7_gram12_run0 : Option (Grid 12) := box27133_7_gram12_run0Rows.map Grid.ofRows
private theorem box27133_7_gram12_run0_eq : (box27133_7_gram6_right.bind (run row27133Orientation.signs 1 0xa974)) = box27133_7_gram12_run0 := by decide +kernel

private theorem box27133_7_gram12_run : box27133_7_gram6_right.bind (run row27133Orientation.signs 1 0xa974) = box27133_7_gram12_run0 :=
  box27133_7_gram12_run0_eq

private def box27133_7_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27133Orientation.signs box27133_7_gram12_run0 0 0 0 7 (160344178163677) false).map Grid.toRows)
private def box27133_7_gram12_left : Option (Grid 12) := box27133_7_gram12_leftRows.map Grid.ofRows
private theorem box27133_7_gram12_left_eq : splitChild? row27133Orientation.signs box27133_7_gram12_run0 0 0 0 7 (160344178163677) false = box27133_7_gram12_left := by decide +kernel

private def box27133_7_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27133Orientation.signs box27133_7_gram12_run0 0 0 0 7 (160344178163677) true).map Grid.toRows)
private def box27133_7_gram12_right : Option (Grid 12) := box27133_7_gram12_rightRows.map Grid.ofRows
private theorem box27133_7_gram12_right_eq : splitChild? row27133Orientation.signs box27133_7_gram12_run0 0 0 0 7 (160344178163677) true = box27133_7_gram12_right := by decide +kernel

private def box27133_7_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27133_7_gram12_left.bind (run row27133Orientation.signs 3 0xa097a0949072))).map Grid.toRows)
private def box27133_7_gram13_run0 : Option (Grid 12) := box27133_7_gram13_run0Rows.map Grid.ofRows
private theorem box27133_7_gram13_run0_eq : (box27133_7_gram12_left.bind (run row27133Orientation.signs 3 0xa097a0949072)) = box27133_7_gram13_run0 := by decide +kernel

private theorem box27133_7_gram13_run : box27133_7_gram12_left.bind (run row27133Orientation.signs 3 0xa097a0949072) = box27133_7_gram13_run0 :=
  box27133_7_gram13_run0_eq

def box27133_7_gram13 : Tree 12 := .close 3 0xa097a0949072
private theorem box27133_7_gram13_checked : box27133_7_gram13.checkToFrom row27133Orientation.signs (fun _ => false) box27133_7_gram12_left = true :=
  Tree.checkToFrom_close_eq box27133_7_gram13_run (by decide +kernel)

private theorem box27133_7_gram14_run : box27133_7_gram12_right.bind (run row27133Orientation.signs 0 0x0) = box27133_7_gram12_right :=
  run_from_zero row27133Orientation.signs 0 box27133_7_gram12_right

private def box27133_7_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27133Orientation.signs box27133_7_gram12_right 0 0 4 7 (-67545793703079) false).map Grid.toRows)
private def box27133_7_gram14_left : Option (Grid 12) := box27133_7_gram14_leftRows.map Grid.ofRows
private theorem box27133_7_gram14_left_eq : splitChild? row27133Orientation.signs box27133_7_gram12_right 0 0 4 7 (-67545793703079) false = box27133_7_gram14_left := by decide +kernel

private def box27133_7_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27133Orientation.signs box27133_7_gram12_right 0 0 4 7 (-67545793703079) true).map Grid.toRows)
private def box27133_7_gram14_right : Option (Grid 12) := box27133_7_gram14_rightRows.map Grid.ofRows
private theorem box27133_7_gram14_right_eq : splitChild? row27133Orientation.signs box27133_7_gram12_right 0 0 4 7 (-67545793703079) true = box27133_7_gram14_right := by decide +kernel

private def box27133_7_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27133_7_gram14_left.bind (run row27133Orientation.signs 2 0xa9747340))).map Grid.toRows)
private def box27133_7_gram15_run0 : Option (Grid 12) := box27133_7_gram15_run0Rows.map Grid.ofRows
private theorem box27133_7_gram15_run0_eq : (box27133_7_gram14_left.bind (run row27133Orientation.signs 2 0xa9747340)) = box27133_7_gram15_run0 := by decide +kernel

private theorem box27133_7_gram15_run : box27133_7_gram14_left.bind (run row27133Orientation.signs 2 0xa9747340) = box27133_7_gram15_run0 :=
  box27133_7_gram15_run0_eq

private def box27133_7_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27133Orientation.signs box27133_7_gram15_run0 0 0 0 7 (183543774278826) false).map Grid.toRows)
private def box27133_7_gram15_left : Option (Grid 12) := box27133_7_gram15_leftRows.map Grid.ofRows
private theorem box27133_7_gram15_left_eq : splitChild? row27133Orientation.signs box27133_7_gram15_run0 0 0 0 7 (183543774278826) false = box27133_7_gram15_left := by decide +kernel

private def box27133_7_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27133Orientation.signs box27133_7_gram15_run0 0 0 0 7 (183543774278826) true).map Grid.toRows)
private def box27133_7_gram15_right : Option (Grid 12) := box27133_7_gram15_rightRows.map Grid.ofRows
private theorem box27133_7_gram15_right_eq : splitChild? row27133Orientation.signs box27133_7_gram15_run0 0 0 0 7 (183543774278826) true = box27133_7_gram15_right := by decide +kernel

private def box27133_7_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27133_7_gram15_left.bind (run row27133Orientation.signs 6 0x40a7a097a094907292818270))).map Grid.toRows)
private def box27133_7_gram16_run0 : Option (Grid 12) := box27133_7_gram16_run0Rows.map Grid.ofRows
private theorem box27133_7_gram16_run0_eq : (box27133_7_gram15_left.bind (run row27133Orientation.signs 6 0x40a7a097a094907292818270)) = box27133_7_gram16_run0 := by decide +kernel

private theorem box27133_7_gram16_run : box27133_7_gram15_left.bind (run row27133Orientation.signs 6 0x40a7a097a094907292818270) = box27133_7_gram16_run0 :=
  box27133_7_gram16_run0_eq

def box27133_7_gram16 : Tree 12 := .close 6 0x40a7a097a094907292818270
private theorem box27133_7_gram16_checked : box27133_7_gram16.checkToFrom row27133Orientation.signs (fun _ => false) box27133_7_gram15_left = true :=
  Tree.checkToFrom_close_eq box27133_7_gram16_run (by decide +kernel)

private def box27133_7_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27133_7_gram15_right.bind (run row27133Orientation.signs 14 0x70323241214042302130321042972197928182707340714071307320))).map Grid.toRows)
private def box27133_7_gram17_run0 : Option (Grid 12) := box27133_7_gram17_run0Rows.map Grid.ofRows
private theorem box27133_7_gram17_run0_eq : (box27133_7_gram15_right.bind (run row27133Orientation.signs 14 0x70323241214042302130321042972197928182707340714071307320)) = box27133_7_gram17_run0 := by decide +kernel

private theorem box27133_7_gram17_run : box27133_7_gram15_right.bind (run row27133Orientation.signs 14 0x70323241214042302130321042972197928182707340714071307320) = box27133_7_gram17_run0 :=
  box27133_7_gram17_run0_eq

def box27133_7_gram17 : Tree 12 := .close 14 0x70323241214042302130321042972197928182707340714071307320
private theorem box27133_7_gram17_checked : box27133_7_gram17.checkToFrom row27133Orientation.signs (fun _ => false) box27133_7_gram15_right = true :=
  Tree.checkToFrom_close_eq box27133_7_gram17_run (by decide +kernel)

def box27133_7_gram15 : Tree 12 := .split 2 0xa9747340 0 7 (183543774278826) box27133_7_gram16 box27133_7_gram17
private theorem box27133_7_gram15_checked : box27133_7_gram15.checkToFrom row27133Orientation.signs (fun _ => false) box27133_7_gram14_left = true :=
  Tree.checkToFrom_split_eq box27133_7_gram15_run box27133_7_gram15_left_eq box27133_7_gram15_right_eq box27133_7_gram16_checked box27133_7_gram17_checked

private def box27133_7_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27133_7_gram14_right.bind (run row27133Orientation.signs 12 0x31202198829692744283824142703240214074a942a7a974))).map Grid.toRows)
private def box27133_7_gram18_run0 : Option (Grid 12) := box27133_7_gram18_run0Rows.map Grid.ofRows
private theorem box27133_7_gram18_run0_eq : (box27133_7_gram14_right.bind (run row27133Orientation.signs 12 0x31202198829692744283824142703240214074a942a7a974)) = box27133_7_gram18_run0 := by decide +kernel

private theorem box27133_7_gram18_run : box27133_7_gram14_right.bind (run row27133Orientation.signs 12 0x31202198829692744283824142703240214074a942a7a974) = box27133_7_gram18_run0 :=
  box27133_7_gram18_run0_eq

def box27133_7_gram18 : Tree 12 := .close 12 0x31202198829692744283824142703240214074a942a7a974
private theorem box27133_7_gram18_checked : box27133_7_gram18.checkToFrom row27133Orientation.signs (fun _ => false) box27133_7_gram14_right = true :=
  Tree.checkToFrom_close_eq box27133_7_gram18_run (by decide +kernel)

def box27133_7_gram14 : Tree 12 := .split 0 0x0 4 7 (-67545793703079) box27133_7_gram15 box27133_7_gram18
private theorem box27133_7_gram14_checked : box27133_7_gram14.checkToFrom row27133Orientation.signs (fun _ => false) box27133_7_gram12_right = true :=
  Tree.checkToFrom_split_eq box27133_7_gram14_run box27133_7_gram14_left_eq box27133_7_gram14_right_eq box27133_7_gram15_checked box27133_7_gram18_checked

def box27133_7_gram12 : Tree 12 := .split 1 0xa974 0 7 (160344178163677) box27133_7_gram13 box27133_7_gram14
private theorem box27133_7_gram12_checked : box27133_7_gram12.checkToFrom row27133Orientation.signs (fun _ => false) box27133_7_gram6_right = true :=
  Tree.checkToFrom_split_eq box27133_7_gram12_run box27133_7_gram12_left_eq box27133_7_gram12_right_eq box27133_7_gram13_checked box27133_7_gram14_checked

def box27133_7_gram6 : Tree 12 := .split 0 0x0 4 7 (-113944985933378) box27133_7_gram7 box27133_7_gram12
private theorem box27133_7_gram6_checked : box27133_7_gram6.checkToFrom row27133Orientation.signs (fun _ => false) box27133_7_gram0_right = true :=
  Tree.checkToFrom_split_eq box27133_7_gram6_run box27133_7_gram6_left_eq box27133_7_gram6_right_eq box27133_7_gram7_checked box27133_7_gram12_checked

def box27133_7_gram0 : Tree 12 := .split 16 0x90314230213032108493804392812130321093848493a053a043904121303210 0 7 (113944985933378) box27133_7_gram1 box27133_7_gram6
private theorem box27133_7_gram0_checked : box27133_7_gram0.checkToFrom row27133Orientation.signs (fun _ => false) box27133_7_start = true :=
  Tree.checkToFrom_split_eq box27133_7_gram0_run box27133_7_gram0_left_eq box27133_7_gram0_right_eq box27133_7_gram1_checked box27133_7_gram6_checked

def box27133_7 : CoherenceTree 12 := .box box27133_7_gram0

theorem box27133_7_checked : box27133_7.withAngles row27133Pattern row27133Orientation.signs row27133Cuts
    (fun _ _ => false) (206373934487043, 206743370393976) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27133Pattern) (s := row27133Orientation.signs) (cuts := row27133Cuts)
    (finish := (fun _ _ => false)) (b := (206373934487043, 206743370393976)) (t := box27133_7_gram0)
    box27133_7_start_eq box27133_7_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
