module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12132Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12132Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12132 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box12132_7_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12132Pattern row12132Cuts (206373934487043, 206743370393976)))).map Grid.toRows)
private def box12132_7_start : Option (Grid 12) := box12132_7_startRows.map Grid.ofRows
private theorem box12132_7_start_eq : (some (angleStart row12132Pattern row12132Cuts (206373934487043, 206743370393976))) = box12132_7_start := by decide +kernel

private def box12132_7_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_7_start.bind (run row12132Orientation.signs 7 0x21303210a1942130321091a451a4))).map Grid.toRows)
private def box12132_7_gram0_run0 : Option (Grid 12) := box12132_7_gram0_run0Rows.map Grid.ofRows
private theorem box12132_7_gram0_run0_eq : (box12132_7_start.bind (run row12132Orientation.signs 7 0x21303210a1942130321091a451a4)) = box12132_7_gram0_run0 := by decide +kernel

private theorem box12132_7_gram0_run : box12132_7_start.bind (run row12132Orientation.signs 7 0x21303210a1942130321091a451a4) = box12132_7_gram0_run0 :=
  box12132_7_gram0_run0_eq

private def box12132_7_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_7_gram0_run0 0 0 1 5 (17936332745845) false).map Grid.toRows)
private def box12132_7_gram0_left : Option (Grid 12) := box12132_7_gram0_leftRows.map Grid.ofRows
private theorem box12132_7_gram0_left_eq : splitChild? row12132Orientation.signs box12132_7_gram0_run0 0 0 1 5 (17936332745845) false = box12132_7_gram0_left := by decide +kernel

private def box12132_7_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_7_gram0_run0 0 0 1 5 (17936332745845) true).map Grid.toRows)
private def box12132_7_gram0_right : Option (Grid 12) := box12132_7_gram0_rightRows.map Grid.ofRows
private theorem box12132_7_gram0_right_eq : splitChild? row12132Orientation.signs box12132_7_gram0_run0 0 0 1 5 (17936332745845) true = box12132_7_gram0_right := by decide +kernel

private theorem box12132_7_gram1_run : box12132_7_gram0_left.bind (run row12132Orientation.signs 0 0x0) = box12132_7_gram0_left :=
  run_from_zero row12132Orientation.signs 0 box12132_7_gram0_left

private def box12132_7_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_7_gram0_left 0 0 1 5 (-76467186078221) false).map Grid.toRows)
private def box12132_7_gram1_left : Option (Grid 12) := box12132_7_gram1_leftRows.map Grid.ofRows
private theorem box12132_7_gram1_left_eq : splitChild? row12132Orientation.signs box12132_7_gram0_left 0 0 1 5 (-76467186078221) false = box12132_7_gram1_left := by decide +kernel

private def box12132_7_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_7_gram0_left 0 0 1 5 (-76467186078221) true).map Grid.toRows)
private def box12132_7_gram1_right : Option (Grid 12) := box12132_7_gram1_rightRows.map Grid.ofRows
private theorem box12132_7_gram1_right_eq : splitChild? row12132Orientation.signs box12132_7_gram0_left 0 0 1 5 (-76467186078221) true = box12132_7_gram1_right := by decide +kernel

private def box12132_7_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_7_gram1_left.bind (run row12132Orientation.signs 1 0x4051))).map Grid.toRows)
private def box12132_7_gram2_run0 : Option (Grid 12) := box12132_7_gram2_run0Rows.map Grid.ofRows
private theorem box12132_7_gram2_run0_eq : (box12132_7_gram1_left.bind (run row12132Orientation.signs 1 0x4051)) = box12132_7_gram2_run0 := by decide +kernel

private theorem box12132_7_gram2_run : box12132_7_gram1_left.bind (run row12132Orientation.signs 1 0x4051) = box12132_7_gram2_run0 :=
  box12132_7_gram2_run0_eq

private def box12132_7_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_7_gram2_run0 0 0 3 10 (-113944985933378) false).map Grid.toRows)
private def box12132_7_gram2_left : Option (Grid 12) := box12132_7_gram2_leftRows.map Grid.ofRows
private theorem box12132_7_gram2_left_eq : splitChild? row12132Orientation.signs box12132_7_gram2_run0 0 0 3 10 (-113944985933378) false = box12132_7_gram2_left := by decide +kernel

private def box12132_7_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_7_gram2_run0 0 0 3 10 (-113944985933378) true).map Grid.toRows)
private def box12132_7_gram2_right : Option (Grid 12) := box12132_7_gram2_rightRows.map Grid.ofRows
private theorem box12132_7_gram2_right_eq : splitChild? row12132Orientation.signs box12132_7_gram2_run0 0 0 3 10 (-113944985933378) true = box12132_7_gram2_right := by decide +kernel

private theorem box12132_7_gram3_run : box12132_7_gram2_left.bind (run row12132Orientation.signs 0 0x0) = box12132_7_gram2_left :=
  run_from_zero row12132Orientation.signs 0 box12132_7_gram2_left

private def box12132_7_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_7_gram2_left 0 0 1 10 (70704035087894) false).map Grid.toRows)
private def box12132_7_gram3_left : Option (Grid 12) := box12132_7_gram3_leftRows.map Grid.ofRows
private theorem box12132_7_gram3_left_eq : splitChild? row12132Orientation.signs box12132_7_gram2_left 0 0 1 10 (70704035087894) false = box12132_7_gram3_left := by decide +kernel

private def box12132_7_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_7_gram2_left 0 0 1 10 (70704035087894) true).map Grid.toRows)
private def box12132_7_gram3_right : Option (Grid 12) := box12132_7_gram3_rightRows.map Grid.ofRows
private theorem box12132_7_gram3_right_eq : splitChild? row12132Orientation.signs box12132_7_gram2_left 0 0 1 10 (70704035087894) true = box12132_7_gram3_right := by decide +kernel

private def box12132_7_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_7_gram3_left.bind (run row12132Orientation.signs 4 0x5041403191a443a1))).map Grid.toRows)
private def box12132_7_gram4_run0 : Option (Grid 12) := box12132_7_gram4_run0Rows.map Grid.ofRows
private theorem box12132_7_gram4_run0_eq : (box12132_7_gram3_left.bind (run row12132Orientation.signs 4 0x5041403191a443a1)) = box12132_7_gram4_run0 := by decide +kernel

private theorem box12132_7_gram4_run : box12132_7_gram3_left.bind (run row12132Orientation.signs 4 0x5041403191a443a1) = box12132_7_gram4_run0 :=
  box12132_7_gram4_run0_eq

private def box12132_7_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_7_gram4_run0 0 0 1 5 (-123668945490254) false).map Grid.toRows)
private def box12132_7_gram4_left : Option (Grid 12) := box12132_7_gram4_leftRows.map Grid.ofRows
private theorem box12132_7_gram4_left_eq : splitChild? row12132Orientation.signs box12132_7_gram4_run0 0 0 1 5 (-123668945490254) false = box12132_7_gram4_left := by decide +kernel

private def box12132_7_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_7_gram4_run0 0 0 1 5 (-123668945490254) true).map Grid.toRows)
private def box12132_7_gram4_right : Option (Grid 12) := box12132_7_gram4_rightRows.map Grid.ofRows
private theorem box12132_7_gram4_right_eq : splitChild? row12132Orientation.signs box12132_7_gram4_run0 0 0 1 5 (-123668945490254) true = box12132_7_gram4_right := by decide +kernel

private def box12132_7_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_7_gram4_left.bind (run row12132Orientation.signs 10 0x7430431070a57054a05140515041752121505410))).map Grid.toRows)
private def box12132_7_gram5_run0 : Option (Grid 12) := box12132_7_gram5_run0Rows.map Grid.ofRows
private theorem box12132_7_gram5_run0_eq : (box12132_7_gram4_left.bind (run row12132Orientation.signs 10 0x7430431070a57054a05140515041752121505410)) = box12132_7_gram5_run0 := by decide +kernel

private theorem box12132_7_gram5_run : box12132_7_gram4_left.bind (run row12132Orientation.signs 10 0x7430431070a57054a05140515041752121505410) = box12132_7_gram5_run0 :=
  box12132_7_gram5_run0_eq

def box12132_7_gram5 : Tree 12 := .close 10 0x7430431070a57054a05140515041752121505410
private theorem box12132_7_gram5_checked : box12132_7_gram5.checkToFrom row12132Orientation.signs (fun _ => false) box12132_7_gram4_left = true :=
  Tree.checkToFrom_close_eq box12132_7_gram5_run (by decide +kernel)

private def box12132_7_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_7_gram4_right.bind (run row12132Orientation.signs 6 0xa19791a4a19497a191a79751))).map Grid.toRows)
private def box12132_7_gram6_run0 : Option (Grid 12) := box12132_7_gram6_run0Rows.map Grid.ofRows
private theorem box12132_7_gram6_run0_eq : (box12132_7_gram4_right.bind (run row12132Orientation.signs 6 0xa19791a4a19497a191a79751)) = box12132_7_gram6_run0 := by decide +kernel

private theorem box12132_7_gram6_run : box12132_7_gram4_right.bind (run row12132Orientation.signs 6 0xa19791a4a19497a191a79751) = box12132_7_gram6_run0 :=
  box12132_7_gram6_run0_eq

def box12132_7_gram6 : Tree 12 := .close 6 0xa19791a4a19497a191a79751
private theorem box12132_7_gram6_checked : box12132_7_gram6.checkToFrom row12132Orientation.signs (fun _ => false) box12132_7_gram4_right = true :=
  Tree.checkToFrom_close_eq box12132_7_gram6_run (by decide +kernel)

def box12132_7_gram4 : Tree 12 := .split 4 0x5041403191a443a1 1 5 (-123668945490254) box12132_7_gram5 box12132_7_gram6
private theorem box12132_7_gram4_checked : box12132_7_gram4.checkToFrom row12132Orientation.signs (fun _ => false) box12132_7_gram3_left = true :=
  Tree.checkToFrom_split_eq box12132_7_gram4_run box12132_7_gram4_left_eq box12132_7_gram4_right_eq box12132_7_gram5_checked box12132_7_gram6_checked

private def box12132_7_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_7_gram3_right.bind (run row12132Orientation.signs 1 0x51a4))).map Grid.toRows)
private def box12132_7_gram7_run0 : Option (Grid 12) := box12132_7_gram7_run0Rows.map Grid.ofRows
private theorem box12132_7_gram7_run0_eq : (box12132_7_gram3_right.bind (run row12132Orientation.signs 1 0x51a4)) = box12132_7_gram7_run0 := by decide +kernel

private theorem box12132_7_gram7_run : box12132_7_gram3_right.bind (run row12132Orientation.signs 1 0x51a4) = box12132_7_gram7_run0 :=
  box12132_7_gram7_run0_eq

def box12132_7_gram7 : Tree 12 := .close 1 0x51a4
private theorem box12132_7_gram7_checked : box12132_7_gram7.checkToFrom row12132Orientation.signs (fun _ => false) box12132_7_gram3_right = true :=
  Tree.checkToFrom_close_eq box12132_7_gram7_run (by decide +kernel)

def box12132_7_gram3 : Tree 12 := .split 0 0x0 1 10 (70704035087894) box12132_7_gram4 box12132_7_gram7
private theorem box12132_7_gram3_checked : box12132_7_gram3.checkToFrom row12132Orientation.signs (fun _ => false) box12132_7_gram2_left = true :=
  Tree.checkToFrom_split_eq box12132_7_gram3_run box12132_7_gram3_left_eq box12132_7_gram3_right_eq box12132_7_gram4_checked box12132_7_gram7_checked

private def box12132_7_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_7_gram2_right.bind (run row12132Orientation.signs 5 0x50414031431040314310))).map Grid.toRows)
private def box12132_7_gram8_run0 : Option (Grid 12) := box12132_7_gram8_run0Rows.map Grid.ofRows
private theorem box12132_7_gram8_run0_eq : (box12132_7_gram2_right.bind (run row12132Orientation.signs 5 0x50414031431040314310)) = box12132_7_gram8_run0 := by decide +kernel

private theorem box12132_7_gram8_run : box12132_7_gram2_right.bind (run row12132Orientation.signs 5 0x50414031431040314310) = box12132_7_gram8_run0 :=
  box12132_7_gram8_run0_eq

private def box12132_7_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_7_gram8_run0 0 0 1 10 (70940815262761) false).map Grid.toRows)
private def box12132_7_gram8_left : Option (Grid 12) := box12132_7_gram8_leftRows.map Grid.ofRows
private theorem box12132_7_gram8_left_eq : splitChild? row12132Orientation.signs box12132_7_gram8_run0 0 0 1 10 (70940815262761) false = box12132_7_gram8_left := by decide +kernel

private def box12132_7_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_7_gram8_run0 0 0 1 10 (70940815262761) true).map Grid.toRows)
private def box12132_7_gram8_right : Option (Grid 12) := box12132_7_gram8_rightRows.map Grid.ofRows
private theorem box12132_7_gram8_right_eq : splitChild? row12132Orientation.signs box12132_7_gram8_run0 0 0 1 10 (70940815262761) true = box12132_7_gram8_right := by decide +kernel

private def box12132_7_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_7_gram8_left.bind (run row12132Orientation.signs 1 0x91a4))).map Grid.toRows)
private def box12132_7_gram9_run0 : Option (Grid 12) := box12132_7_gram9_run0Rows.map Grid.ofRows
private theorem box12132_7_gram9_run0_eq : (box12132_7_gram8_left.bind (run row12132Orientation.signs 1 0x91a4)) = box12132_7_gram9_run0 := by decide +kernel

private theorem box12132_7_gram9_run : box12132_7_gram8_left.bind (run row12132Orientation.signs 1 0x91a4) = box12132_7_gram9_run0 :=
  box12132_7_gram9_run0_eq

private def box12132_7_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_7_gram9_run0 0 0 1 5 (-123668945490254) false).map Grid.toRows)
private def box12132_7_gram9_left : Option (Grid 12) := box12132_7_gram9_leftRows.map Grid.ofRows
private theorem box12132_7_gram9_left_eq : splitChild? row12132Orientation.signs box12132_7_gram9_run0 0 0 1 5 (-123668945490254) false = box12132_7_gram9_left := by decide +kernel

private def box12132_7_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_7_gram9_run0 0 0 1 5 (-123668945490254) true).map Grid.toRows)
private def box12132_7_gram9_right : Option (Grid 12) := box12132_7_gram9_rightRows.map Grid.ofRows
private theorem box12132_7_gram9_right_eq : splitChild? row12132Orientation.signs box12132_7_gram9_run0 0 0 1 5 (-123668945490254) true = box12132_7_gram9_right := by decide +kernel

private def box12132_7_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_7_gram9_left.bind (run row12132Orientation.signs 13 0x948098508450843095105410431091a797549054405150415410))).map Grid.toRows)
private def box12132_7_gram10_run0 : Option (Grid 12) := box12132_7_gram10_run0Rows.map Grid.ofRows
private theorem box12132_7_gram10_run0_eq : (box12132_7_gram9_left.bind (run row12132Orientation.signs 13 0x948098508450843095105410431091a797549054405150415410)) = box12132_7_gram10_run0 := by decide +kernel

private theorem box12132_7_gram10_run : box12132_7_gram9_left.bind (run row12132Orientation.signs 13 0x948098508450843095105410431091a797549054405150415410) = box12132_7_gram10_run0 :=
  box12132_7_gram10_run0_eq

def box12132_7_gram10 : Tree 12 := .close 13 0x948098508450843095105410431091a797549054405150415410
private theorem box12132_7_gram10_checked : box12132_7_gram10.checkToFrom row12132Orientation.signs (fun _ => false) box12132_7_gram9_left = true :=
  Tree.checkToFrom_close_eq box12132_7_gram10_run (by decide +kernel)

private def box12132_7_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_7_gram9_right.bind (run row12132Orientation.signs 6 0xa19791a4a19497a191a79751))).map Grid.toRows)
private def box12132_7_gram11_run0 : Option (Grid 12) := box12132_7_gram11_run0Rows.map Grid.ofRows
private theorem box12132_7_gram11_run0_eq : (box12132_7_gram9_right.bind (run row12132Orientation.signs 6 0xa19791a4a19497a191a79751)) = box12132_7_gram11_run0 := by decide +kernel

private theorem box12132_7_gram11_run : box12132_7_gram9_right.bind (run row12132Orientation.signs 6 0xa19791a4a19497a191a79751) = box12132_7_gram11_run0 :=
  box12132_7_gram11_run0_eq

def box12132_7_gram11 : Tree 12 := .close 6 0xa19791a4a19497a191a79751
private theorem box12132_7_gram11_checked : box12132_7_gram11.checkToFrom row12132Orientation.signs (fun _ => false) box12132_7_gram9_right = true :=
  Tree.checkToFrom_close_eq box12132_7_gram11_run (by decide +kernel)

def box12132_7_gram9 : Tree 12 := .split 1 0x91a4 1 5 (-123668945490254) box12132_7_gram10 box12132_7_gram11
private theorem box12132_7_gram9_checked : box12132_7_gram9.checkToFrom row12132Orientation.signs (fun _ => false) box12132_7_gram8_left = true :=
  Tree.checkToFrom_split_eq box12132_7_gram9_run box12132_7_gram9_left_eq box12132_7_gram9_right_eq box12132_7_gram10_checked box12132_7_gram11_checked

private def box12132_7_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_7_gram8_right.bind (run row12132Orientation.signs 1 0x51a4))).map Grid.toRows)
private def box12132_7_gram12_run0 : Option (Grid 12) := box12132_7_gram12_run0Rows.map Grid.ofRows
private theorem box12132_7_gram12_run0_eq : (box12132_7_gram8_right.bind (run row12132Orientation.signs 1 0x51a4)) = box12132_7_gram12_run0 := by decide +kernel

private theorem box12132_7_gram12_run : box12132_7_gram8_right.bind (run row12132Orientation.signs 1 0x51a4) = box12132_7_gram12_run0 :=
  box12132_7_gram12_run0_eq

def box12132_7_gram12 : Tree 12 := .close 1 0x51a4
private theorem box12132_7_gram12_checked : box12132_7_gram12.checkToFrom row12132Orientation.signs (fun _ => false) box12132_7_gram8_right = true :=
  Tree.checkToFrom_close_eq box12132_7_gram12_run (by decide +kernel)

def box12132_7_gram8 : Tree 12 := .split 5 0x50414031431040314310 1 10 (70940815262761) box12132_7_gram9 box12132_7_gram12
private theorem box12132_7_gram8_checked : box12132_7_gram8.checkToFrom row12132Orientation.signs (fun _ => false) box12132_7_gram2_right = true :=
  Tree.checkToFrom_split_eq box12132_7_gram8_run box12132_7_gram8_left_eq box12132_7_gram8_right_eq box12132_7_gram9_checked box12132_7_gram12_checked

def box12132_7_gram2 : Tree 12 := .split 1 0x4051 3 10 (-113944985933378) box12132_7_gram3 box12132_7_gram8
private theorem box12132_7_gram2_checked : box12132_7_gram2.checkToFrom row12132Orientation.signs (fun _ => false) box12132_7_gram1_left = true :=
  Tree.checkToFrom_split_eq box12132_7_gram2_run box12132_7_gram2_left_eq box12132_7_gram2_right_eq box12132_7_gram3_checked box12132_7_gram8_checked

private theorem box12132_7_gram13_run : box12132_7_gram1_right.bind (run row12132Orientation.signs 0 0x0) = box12132_7_gram1_right :=
  run_from_zero row12132Orientation.signs 0 box12132_7_gram1_right

private def box12132_7_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_7_gram1_right 0 0 3 10 (-113944985933378) false).map Grid.toRows)
private def box12132_7_gram13_left : Option (Grid 12) := box12132_7_gram13_leftRows.map Grid.ofRows
private theorem box12132_7_gram13_left_eq : splitChild? row12132Orientation.signs box12132_7_gram1_right 0 0 3 10 (-113944985933378) false = box12132_7_gram13_left := by decide +kernel

private def box12132_7_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_7_gram1_right 0 0 3 10 (-113944985933378) true).map Grid.toRows)
private def box12132_7_gram13_right : Option (Grid 12) := box12132_7_gram13_rightRows.map Grid.ofRows
private theorem box12132_7_gram13_right_eq : splitChild? row12132Orientation.signs box12132_7_gram1_right 0 0 3 10 (-113944985933378) true = box12132_7_gram13_right := by decide +kernel

private def box12132_7_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_7_gram13_left.bind (run row12132Orientation.signs 1 0xa173))).map Grid.toRows)
private def box12132_7_gram14_run0 : Option (Grid 12) := box12132_7_gram14_run0Rows.map Grid.ofRows
private theorem box12132_7_gram14_run0_eq : (box12132_7_gram13_left.bind (run row12132Orientation.signs 1 0xa173)) = box12132_7_gram14_run0 := by decide +kernel

private theorem box12132_7_gram14_run : box12132_7_gram13_left.bind (run row12132Orientation.signs 1 0xa173) = box12132_7_gram14_run0 :=
  box12132_7_gram14_run0_eq

private def box12132_7_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_7_gram14_run0 0 0 1 10 (81430220119842) false).map Grid.toRows)
private def box12132_7_gram14_left : Option (Grid 12) := box12132_7_gram14_leftRows.map Grid.ofRows
private theorem box12132_7_gram14_left_eq : splitChild? row12132Orientation.signs box12132_7_gram14_run0 0 0 1 10 (81430220119842) false = box12132_7_gram14_left := by decide +kernel

private def box12132_7_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_7_gram14_run0 0 0 1 10 (81430220119842) true).map Grid.toRows)
private def box12132_7_gram14_right : Option (Grid 12) := box12132_7_gram14_rightRows.map Grid.ofRows
private theorem box12132_7_gram14_right_eq : splitChild? row12132Orientation.signs box12132_7_gram14_run0 0 0 1 10 (81430220119842) true = box12132_7_gram14_right := by decide +kernel

private def box12132_7_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_7_gram14_left.bind (run row12132Orientation.signs 6 0x91a791a4a19491a7975191a4))).map Grid.toRows)
private def box12132_7_gram15_run0 : Option (Grid 12) := box12132_7_gram15_run0Rows.map Grid.ofRows
private theorem box12132_7_gram15_run0_eq : (box12132_7_gram14_left.bind (run row12132Orientation.signs 6 0x91a791a4a19491a7975191a4)) = box12132_7_gram15_run0 := by decide +kernel

private theorem box12132_7_gram15_run : box12132_7_gram14_left.bind (run row12132Orientation.signs 6 0x91a791a4a19491a7975191a4) = box12132_7_gram15_run0 :=
  box12132_7_gram15_run0_eq

def box12132_7_gram15 : Tree 12 := .close 6 0x91a791a4a19491a7975191a4
private theorem box12132_7_gram15_checked : box12132_7_gram15.checkToFrom row12132Orientation.signs (fun _ => false) box12132_7_gram14_left = true :=
  Tree.checkToFrom_close_eq box12132_7_gram15_run (by decide +kernel)

private def box12132_7_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_7_gram14_right.bind (run row12132Orientation.signs 11 0x51a4517454a175915471a1b991a451a4b1a375a1a371))).map Grid.toRows)
private def box12132_7_gram16_run0 : Option (Grid 12) := box12132_7_gram16_run0Rows.map Grid.ofRows
private theorem box12132_7_gram16_run0_eq : (box12132_7_gram14_right.bind (run row12132Orientation.signs 11 0x51a4517454a175915471a1b991a451a4b1a375a1a371)) = box12132_7_gram16_run0 := by decide +kernel

private theorem box12132_7_gram16_run : box12132_7_gram14_right.bind (run row12132Orientation.signs 11 0x51a4517454a175915471a1b991a451a4b1a375a1a371) = box12132_7_gram16_run0 :=
  box12132_7_gram16_run0_eq

def box12132_7_gram16 : Tree 12 := .close 11 0x51a4517454a175915471a1b991a451a4b1a375a1a371
private theorem box12132_7_gram16_checked : box12132_7_gram16.checkToFrom row12132Orientation.signs (fun _ => false) box12132_7_gram14_right = true :=
  Tree.checkToFrom_close_eq box12132_7_gram16_run (by decide +kernel)

def box12132_7_gram14 : Tree 12 := .split 1 0xa173 1 10 (81430220119842) box12132_7_gram15 box12132_7_gram16
private theorem box12132_7_gram14_checked : box12132_7_gram14.checkToFrom row12132Orientation.signs (fun _ => false) box12132_7_gram13_left = true :=
  Tree.checkToFrom_split_eq box12132_7_gram14_run box12132_7_gram14_left_eq box12132_7_gram14_right_eq box12132_7_gram15_checked box12132_7_gram16_checked

private theorem box12132_7_gram17_run : box12132_7_gram13_right.bind (run row12132Orientation.signs 0 0x0) = box12132_7_gram13_right :=
  run_from_zero row12132Orientation.signs 0 box12132_7_gram13_right

private def box12132_7_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_7_gram13_right 0 0 1 10 (86056327526849) false).map Grid.toRows)
private def box12132_7_gram17_left : Option (Grid 12) := box12132_7_gram17_leftRows.map Grid.ofRows
private theorem box12132_7_gram17_left_eq : splitChild? row12132Orientation.signs box12132_7_gram13_right 0 0 1 10 (86056327526849) false = box12132_7_gram17_left := by decide +kernel

private def box12132_7_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_7_gram13_right 0 0 1 10 (86056327526849) true).map Grid.toRows)
private def box12132_7_gram17_right : Option (Grid 12) := box12132_7_gram17_rightRows.map Grid.ofRows
private theorem box12132_7_gram17_right_eq : splitChild? row12132Orientation.signs box12132_7_gram13_right 0 0 1 10 (86056327526849) true = box12132_7_gram17_right := by decide +kernel

private def box12132_7_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_7_gram17_left.bind (run row12132Orientation.signs 6 0x91a791a4a19491a7975191a4))).map Grid.toRows)
private def box12132_7_gram18_run0 : Option (Grid 12) := box12132_7_gram18_run0Rows.map Grid.ofRows
private theorem box12132_7_gram18_run0_eq : (box12132_7_gram17_left.bind (run row12132Orientation.signs 6 0x91a791a4a19491a7975191a4)) = box12132_7_gram18_run0 := by decide +kernel

private theorem box12132_7_gram18_run : box12132_7_gram17_left.bind (run row12132Orientation.signs 6 0x91a791a4a19491a7975191a4) = box12132_7_gram18_run0 :=
  box12132_7_gram18_run0_eq

def box12132_7_gram18 : Tree 12 := .close 6 0x91a791a4a19491a7975191a4
private theorem box12132_7_gram18_checked : box12132_7_gram18.checkToFrom row12132Orientation.signs (fun _ => false) box12132_7_gram17_left = true :=
  Tree.checkToFrom_close_eq box12132_7_gram18_run (by decide +kernel)

private def box12132_7_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_7_gram17_right.bind (run row12132Orientation.signs 3 0x51a4547151a4))).map Grid.toRows)
private def box12132_7_gram19_run0 : Option (Grid 12) := box12132_7_gram19_run0Rows.map Grid.ofRows
private theorem box12132_7_gram19_run0_eq : (box12132_7_gram17_right.bind (run row12132Orientation.signs 3 0x51a4547151a4)) = box12132_7_gram19_run0 := by decide +kernel

private theorem box12132_7_gram19_run : box12132_7_gram17_right.bind (run row12132Orientation.signs 3 0x51a4547151a4) = box12132_7_gram19_run0 :=
  box12132_7_gram19_run0_eq

def box12132_7_gram19 : Tree 12 := .close 3 0x51a4547151a4
private theorem box12132_7_gram19_checked : box12132_7_gram19.checkToFrom row12132Orientation.signs (fun _ => false) box12132_7_gram17_right = true :=
  Tree.checkToFrom_close_eq box12132_7_gram19_run (by decide +kernel)

def box12132_7_gram17 : Tree 12 := .split 0 0x0 1 10 (86056327526849) box12132_7_gram18 box12132_7_gram19
private theorem box12132_7_gram17_checked : box12132_7_gram17.checkToFrom row12132Orientation.signs (fun _ => false) box12132_7_gram13_right = true :=
  Tree.checkToFrom_split_eq box12132_7_gram17_run box12132_7_gram17_left_eq box12132_7_gram17_right_eq box12132_7_gram18_checked box12132_7_gram19_checked

def box12132_7_gram13 : Tree 12 := .split 0 0x0 3 10 (-113944985933378) box12132_7_gram14 box12132_7_gram17
private theorem box12132_7_gram13_checked : box12132_7_gram13.checkToFrom row12132Orientation.signs (fun _ => false) box12132_7_gram1_right = true :=
  Tree.checkToFrom_split_eq box12132_7_gram13_run box12132_7_gram13_left_eq box12132_7_gram13_right_eq box12132_7_gram14_checked box12132_7_gram17_checked

def box12132_7_gram1 : Tree 12 := .split 0 0x0 1 5 (-76467186078221) box12132_7_gram2 box12132_7_gram13
private theorem box12132_7_gram1_checked : box12132_7_gram1.checkToFrom row12132Orientation.signs (fun _ => false) box12132_7_gram0_left = true :=
  Tree.checkToFrom_split_eq box12132_7_gram1_run box12132_7_gram1_left_eq box12132_7_gram1_right_eq box12132_7_gram2_checked box12132_7_gram13_checked

private theorem box12132_7_gram20_run : box12132_7_gram0_right.bind (run row12132Orientation.signs 0 0x0) = box12132_7_gram0_right :=
  run_from_zero row12132Orientation.signs 0 box12132_7_gram0_right

private def box12132_7_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_7_gram0_right 0 0 1 5 (112339851569910) false).map Grid.toRows)
private def box12132_7_gram20_left : Option (Grid 12) := box12132_7_gram20_leftRows.map Grid.ofRows
private theorem box12132_7_gram20_left_eq : splitChild? row12132Orientation.signs box12132_7_gram0_right 0 0 1 5 (112339851569910) false = box12132_7_gram20_left := by decide +kernel

private def box12132_7_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_7_gram0_right 0 0 1 5 (112339851569910) true).map Grid.toRows)
private def box12132_7_gram20_right : Option (Grid 12) := box12132_7_gram20_rightRows.map Grid.ofRows
private theorem box12132_7_gram20_right_eq : splitChild? row12132Orientation.signs box12132_7_gram0_right 0 0 1 5 (112339851569910) true = box12132_7_gram20_right := by decide +kernel

private theorem box12132_7_gram21_run : box12132_7_gram20_left.bind (run row12132Orientation.signs 0 0x0) = box12132_7_gram20_left :=
  run_from_zero row12132Orientation.signs 0 box12132_7_gram20_left

private def box12132_7_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_7_gram20_left 0 0 3 10 (-113944985933378) false).map Grid.toRows)
private def box12132_7_gram21_left : Option (Grid 12) := box12132_7_gram21_leftRows.map Grid.ofRows
private theorem box12132_7_gram21_left_eq : splitChild? row12132Orientation.signs box12132_7_gram20_left 0 0 3 10 (-113944985933378) false = box12132_7_gram21_left := by decide +kernel

private def box12132_7_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_7_gram20_left 0 0 3 10 (-113944985933378) true).map Grid.toRows)
private def box12132_7_gram21_right : Option (Grid 12) := box12132_7_gram21_rightRows.map Grid.ofRows
private theorem box12132_7_gram21_right_eq : splitChild? row12132Orientation.signs box12132_7_gram20_left 0 0 3 10 (-113944985933378) true = box12132_7_gram21_right := by decide +kernel

private theorem box12132_7_gram22_run : box12132_7_gram21_left.bind (run row12132Orientation.signs 0 0x0) = box12132_7_gram21_left :=
  run_from_zero row12132Orientation.signs 0 box12132_7_gram21_left

private def box12132_7_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_7_gram21_left 0 0 1 10 (81430220119842) false).map Grid.toRows)
private def box12132_7_gram22_left : Option (Grid 12) := box12132_7_gram22_leftRows.map Grid.ofRows
private theorem box12132_7_gram22_left_eq : splitChild? row12132Orientation.signs box12132_7_gram21_left 0 0 1 10 (81430220119842) false = box12132_7_gram22_left := by decide +kernel

private def box12132_7_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_7_gram21_left 0 0 1 10 (81430220119842) true).map Grid.toRows)
private def box12132_7_gram22_right : Option (Grid 12) := box12132_7_gram22_rightRows.map Grid.ofRows
private theorem box12132_7_gram22_right_eq : splitChild? row12132Orientation.signs box12132_7_gram21_left 0 0 1 10 (81430220119842) true = box12132_7_gram22_right := by decide +kernel

private def box12132_7_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_7_gram22_left.bind (run row12132Orientation.signs 1 0x91a4))).map Grid.toRows)
private def box12132_7_gram23_run0 : Option (Grid 12) := box12132_7_gram23_run0Rows.map Grid.ofRows
private theorem box12132_7_gram23_run0_eq : (box12132_7_gram22_left.bind (run row12132Orientation.signs 1 0x91a4)) = box12132_7_gram23_run0 := by decide +kernel

private theorem box12132_7_gram23_run : box12132_7_gram22_left.bind (run row12132Orientation.signs 1 0x91a4) = box12132_7_gram23_run0 :=
  box12132_7_gram23_run0_eq

private def box12132_7_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_7_gram23_run0 0 0 1 5 (65138092157877) false).map Grid.toRows)
private def box12132_7_gram23_left : Option (Grid 12) := box12132_7_gram23_leftRows.map Grid.ofRows
private theorem box12132_7_gram23_left_eq : splitChild? row12132Orientation.signs box12132_7_gram23_run0 0 0 1 5 (65138092157877) false = box12132_7_gram23_left := by decide +kernel

private def box12132_7_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_7_gram23_run0 0 0 1 5 (65138092157877) true).map Grid.toRows)
private def box12132_7_gram23_right : Option (Grid 12) := box12132_7_gram23_rightRows.map Grid.ofRows
private theorem box12132_7_gram23_right_eq : splitChild? row12132Orientation.signs box12132_7_gram23_run0 0 0 1 5 (65138092157877) true = box12132_7_gram23_right := by decide +kernel

private def box12132_7_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_7_gram23_left.bind (run row12132Orientation.signs 2 0x75919751))).map Grid.toRows)
private def box12132_7_gram24_run0 : Option (Grid 12) := box12132_7_gram24_run0Rows.map Grid.ofRows
private theorem box12132_7_gram24_run0_eq : (box12132_7_gram23_left.bind (run row12132Orientation.signs 2 0x75919751)) = box12132_7_gram24_run0 := by decide +kernel

private theorem box12132_7_gram24_run : box12132_7_gram23_left.bind (run row12132Orientation.signs 2 0x75919751) = box12132_7_gram24_run0 :=
  box12132_7_gram24_run0_eq

private def box12132_7_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_7_gram24_run0 0 0 3 10 (-160344178163677) false).map Grid.toRows)
private def box12132_7_gram24_left : Option (Grid 12) := box12132_7_gram24_leftRows.map Grid.ofRows
private theorem box12132_7_gram24_left_eq : splitChild? row12132Orientation.signs box12132_7_gram24_run0 0 0 3 10 (-160344178163677) false = box12132_7_gram24_left := by decide +kernel

private def box12132_7_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_7_gram24_run0 0 0 3 10 (-160344178163677) true).map Grid.toRows)
private def box12132_7_gram24_right : Option (Grid 12) := box12132_7_gram24_rightRows.map Grid.ofRows
private theorem box12132_7_gram24_right_eq : splitChild? row12132Orientation.signs box12132_7_gram24_run0 0 0 3 10 (-160344178163677) true = box12132_7_gram24_right := by decide +kernel

private def box12132_7_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_7_gram24_left.bind (run row12132Orientation.signs 7 0xa19791a4a19497a171a991a7a173))).map Grid.toRows)
private def box12132_7_gram25_run0 : Option (Grid 12) := box12132_7_gram25_run0Rows.map Grid.ofRows
private theorem box12132_7_gram25_run0_eq : (box12132_7_gram24_left.bind (run row12132Orientation.signs 7 0xa19791a4a19497a171a991a7a173)) = box12132_7_gram25_run0 := by decide +kernel

private theorem box12132_7_gram25_run : box12132_7_gram24_left.bind (run row12132Orientation.signs 7 0xa19791a4a19497a171a991a7a173) = box12132_7_gram25_run0 :=
  box12132_7_gram25_run0_eq

def box12132_7_gram25 : Tree 12 := .close 7 0xa19791a4a19497a171a991a7a173
private theorem box12132_7_gram25_checked : box12132_7_gram25.checkToFrom row12132Orientation.signs (fun _ => false) box12132_7_gram24_left = true :=
  Tree.checkToFrom_close_eq box12132_7_gram25_run (by decide +kernel)

private theorem box12132_7_gram26_run : box12132_7_gram24_right.bind (run row12132Orientation.signs 0 0x0) = box12132_7_gram24_right :=
  run_from_zero row12132Orientation.signs 0 box12132_7_gram24_right

private def box12132_7_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_7_gram24_right 0 0 1 10 (51288410796311) false).map Grid.toRows)
private def box12132_7_gram26_left : Option (Grid 12) := box12132_7_gram26_leftRows.map Grid.ofRows
private theorem box12132_7_gram26_left_eq : splitChild? row12132Orientation.signs box12132_7_gram24_right 0 0 1 10 (51288410796311) false = box12132_7_gram26_left := by decide +kernel

private def box12132_7_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_7_gram24_right 0 0 1 10 (51288410796311) true).map Grid.toRows)
private def box12132_7_gram26_right : Option (Grid 12) := box12132_7_gram26_rightRows.map Grid.ofRows
private theorem box12132_7_gram26_right_eq : splitChild? row12132Orientation.signs box12132_7_gram24_right 0 0 1 10 (51288410796311) true = box12132_7_gram26_right := by decide +kernel

private def box12132_7_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_7_gram26_left.bind (run row12132Orientation.signs 6 0x917591a4517497a175a154a1))).map Grid.toRows)
private def box12132_7_gram27_run0 : Option (Grid 12) := box12132_7_gram27_run0Rows.map Grid.ofRows
private theorem box12132_7_gram27_run0_eq : (box12132_7_gram26_left.bind (run row12132Orientation.signs 6 0x917591a4517497a175a154a1)) = box12132_7_gram27_run0 := by decide +kernel

private theorem box12132_7_gram27_run : box12132_7_gram26_left.bind (run row12132Orientation.signs 6 0x917591a4517497a175a154a1) = box12132_7_gram27_run0 :=
  box12132_7_gram27_run0_eq

def box12132_7_gram27 : Tree 12 := .close 6 0x917591a4517497a175a154a1
private theorem box12132_7_gram27_checked : box12132_7_gram27.checkToFrom row12132Orientation.signs (fun _ => false) box12132_7_gram26_left = true :=
  Tree.checkToFrom_close_eq box12132_7_gram27_run (by decide +kernel)

private def box12132_7_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_7_gram26_right.bind (run row12132Orientation.signs 3 0x517475a154a1))).map Grid.toRows)
private def box12132_7_gram28_run0 : Option (Grid 12) := box12132_7_gram28_run0Rows.map Grid.ofRows
private theorem box12132_7_gram28_run0_eq : (box12132_7_gram26_right.bind (run row12132Orientation.signs 3 0x517475a154a1)) = box12132_7_gram28_run0 := by decide +kernel

private theorem box12132_7_gram28_run : box12132_7_gram26_right.bind (run row12132Orientation.signs 3 0x517475a154a1) = box12132_7_gram28_run0 :=
  box12132_7_gram28_run0_eq

def box12132_7_gram28 : Tree 12 := .close 3 0x517475a154a1
private theorem box12132_7_gram28_checked : box12132_7_gram28.checkToFrom row12132Orientation.signs (fun _ => false) box12132_7_gram26_right = true :=
  Tree.checkToFrom_close_eq box12132_7_gram28_run (by decide +kernel)

def box12132_7_gram26 : Tree 12 := .split 0 0x0 1 10 (51288410796311) box12132_7_gram27 box12132_7_gram28
private theorem box12132_7_gram26_checked : box12132_7_gram26.checkToFrom row12132Orientation.signs (fun _ => false) box12132_7_gram24_right = true :=
  Tree.checkToFrom_split_eq box12132_7_gram26_run box12132_7_gram26_left_eq box12132_7_gram26_right_eq box12132_7_gram27_checked box12132_7_gram28_checked

def box12132_7_gram24 : Tree 12 := .split 2 0x75919751 3 10 (-160344178163677) box12132_7_gram25 box12132_7_gram26
private theorem box12132_7_gram24_checked : box12132_7_gram24.checkToFrom row12132Orientation.signs (fun _ => false) box12132_7_gram23_left = true :=
  Tree.checkToFrom_split_eq box12132_7_gram24_run box12132_7_gram24_left_eq box12132_7_gram24_right_eq box12132_7_gram25_checked box12132_7_gram26_checked

private def box12132_7_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_7_gram23_right.bind (run row12132Orientation.signs 2 0x92a5a251))).map Grid.toRows)
private def box12132_7_gram29_run0 : Option (Grid 12) := box12132_7_gram29_run0Rows.map Grid.ofRows
private theorem box12132_7_gram29_run0_eq : (box12132_7_gram23_right.bind (run row12132Orientation.signs 2 0x92a5a251)) = box12132_7_gram29_run0 := by decide +kernel

private theorem box12132_7_gram29_run : box12132_7_gram23_right.bind (run row12132Orientation.signs 2 0x92a5a251) = box12132_7_gram29_run0 :=
  box12132_7_gram29_run0_eq

private def box12132_7_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_7_gram29_run0 0 0 3 10 (-160344178163677) false).map Grid.toRows)
private def box12132_7_gram29_left : Option (Grid 12) := box12132_7_gram29_leftRows.map Grid.ofRows
private theorem box12132_7_gram29_left_eq : splitChild? row12132Orientation.signs box12132_7_gram29_run0 0 0 3 10 (-160344178163677) false = box12132_7_gram29_left := by decide +kernel

private def box12132_7_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_7_gram29_run0 0 0 3 10 (-160344178163677) true).map Grid.toRows)
private def box12132_7_gram29_right : Option (Grid 12) := box12132_7_gram29_rightRows.map Grid.ofRows
private theorem box12132_7_gram29_right_eq : splitChild? row12132Orientation.signs box12132_7_gram29_run0 0 0 3 10 (-160344178163677) true = box12132_7_gram29_right := by decide +kernel

private def box12132_7_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_7_gram29_left.bind (run row12132Orientation.signs 5 0x75a3531053a750a2a031))).map Grid.toRows)
private def box12132_7_gram30_run0 : Option (Grid 12) := box12132_7_gram30_run0Rows.map Grid.ofRows
private theorem box12132_7_gram30_run0_eq : (box12132_7_gram29_left.bind (run row12132Orientation.signs 5 0x75a3531053a750a2a031)) = box12132_7_gram30_run0 := by decide +kernel

private theorem box12132_7_gram30_run : box12132_7_gram29_left.bind (run row12132Orientation.signs 5 0x75a3531053a750a2a031) = box12132_7_gram30_run0 :=
  box12132_7_gram30_run0_eq

private def box12132_7_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_7_gram30_run0 0 0 1 10 (47161013687959) false).map Grid.toRows)
private def box12132_7_gram30_left : Option (Grid 12) := box12132_7_gram30_leftRows.map Grid.ofRows
private theorem box12132_7_gram30_left_eq : splitChild? row12132Orientation.signs box12132_7_gram30_run0 0 0 1 10 (47161013687959) false = box12132_7_gram30_left := by decide +kernel

private def box12132_7_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_7_gram30_run0 0 0 1 10 (47161013687959) true).map Grid.toRows)
private def box12132_7_gram30_right : Option (Grid 12) := box12132_7_gram30_rightRows.map Grid.ofRows
private theorem box12132_7_gram30_right_eq : splitChild? row12132Orientation.signs box12132_7_gram30_run0 0 0 1 10 (47161013687959) true = box12132_7_gram30_right := by decide +kernel

private def box12132_7_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_7_gram30_left.bind (run row12132Orientation.signs 5 0x91a797a5719591a475a1))).map Grid.toRows)
private def box12132_7_gram31_run0 : Option (Grid 12) := box12132_7_gram31_run0Rows.map Grid.ofRows
private theorem box12132_7_gram31_run0_eq : (box12132_7_gram30_left.bind (run row12132Orientation.signs 5 0x91a797a5719591a475a1)) = box12132_7_gram31_run0 := by decide +kernel

private theorem box12132_7_gram31_run : box12132_7_gram30_left.bind (run row12132Orientation.signs 5 0x91a797a5719591a475a1) = box12132_7_gram31_run0 :=
  box12132_7_gram31_run0_eq

def box12132_7_gram31 : Tree 12 := .close 5 0x91a797a5719591a475a1
private theorem box12132_7_gram31_checked : box12132_7_gram31.checkToFrom row12132Orientation.signs (fun _ => false) box12132_7_gram30_left = true :=
  Tree.checkToFrom_close_eq box12132_7_gram31_run (by decide +kernel)

private def box12132_7_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_7_gram30_right.bind (run row12132Orientation.signs 1 0xa031))).map Grid.toRows)
private def box12132_7_gram32_run0 : Option (Grid 12) := box12132_7_gram32_run0Rows.map Grid.ofRows
private theorem box12132_7_gram32_run0_eq : (box12132_7_gram30_right.bind (run row12132Orientation.signs 1 0xa031)) = box12132_7_gram32_run0 := by decide +kernel

private theorem box12132_7_gram32_run : box12132_7_gram30_right.bind (run row12132Orientation.signs 1 0xa031) = box12132_7_gram32_run0 :=
  box12132_7_gram32_run0_eq

def box12132_7_gram32 : Tree 12 := .close 1 0xa031
private theorem box12132_7_gram32_checked : box12132_7_gram32.checkToFrom row12132Orientation.signs (fun _ => false) box12132_7_gram30_right = true :=
  Tree.checkToFrom_close_eq box12132_7_gram32_run (by decide +kernel)

def box12132_7_gram30 : Tree 12 := .split 5 0x75a3531053a750a2a031 1 10 (47161013687959) box12132_7_gram31 box12132_7_gram32
private theorem box12132_7_gram30_checked : box12132_7_gram30.checkToFrom row12132Orientation.signs (fun _ => false) box12132_7_gram29_left = true :=
  Tree.checkToFrom_split_eq box12132_7_gram30_run box12132_7_gram30_left_eq box12132_7_gram30_right_eq box12132_7_gram31_checked box12132_7_gram32_checked

private theorem box12132_7_gram33_run : box12132_7_gram29_right.bind (run row12132Orientation.signs 0 0x0) = box12132_7_gram29_right :=
  run_from_zero row12132Orientation.signs 0 box12132_7_gram29_right

private def box12132_7_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_7_gram29_right 0 0 1 10 (51288410796311) false).map Grid.toRows)
private def box12132_7_gram33_left : Option (Grid 12) := box12132_7_gram33_leftRows.map Grid.ofRows
private theorem box12132_7_gram33_left_eq : splitChild? row12132Orientation.signs box12132_7_gram29_right 0 0 1 10 (51288410796311) false = box12132_7_gram33_left := by decide +kernel

private def box12132_7_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_7_gram29_right 0 0 1 10 (51288410796311) true).map Grid.toRows)
private def box12132_7_gram33_right : Option (Grid 12) := box12132_7_gram33_rightRows.map Grid.ofRows
private theorem box12132_7_gram33_right_eq : splitChild? row12132Orientation.signs box12132_7_gram29_right 0 0 1 10 (51288410796311) true = box12132_7_gram33_right := by decide +kernel

private def box12132_7_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_7_gram33_left.bind (run row12132Orientation.signs 21 0x917591a4a194517497a175a1759154919741752171a991a797a272a1a25192512130321021a591a454a1))).map Grid.toRows)
private def box12132_7_gram34_run0 : Option (Grid 12) := box12132_7_gram34_run0Rows.map Grid.ofRows
private theorem box12132_7_gram34_run0_eq : (box12132_7_gram33_left.bind (run row12132Orientation.signs 21 0x917591a4a194517497a175a1759154919741752171a991a797a272a1a25192512130321021a591a454a1)) = box12132_7_gram34_run0 := by decide +kernel

private theorem box12132_7_gram34_run : box12132_7_gram33_left.bind (run row12132Orientation.signs 21 0x917591a4a194517497a175a1759154919741752171a991a797a272a1a25192512130321021a591a454a1) = box12132_7_gram34_run0 :=
  box12132_7_gram34_run0_eq

def box12132_7_gram34 : Tree 12 := .close 21 0x917591a4a194517497a175a1759154919741752171a991a797a272a1a25192512130321021a591a454a1
private theorem box12132_7_gram34_checked : box12132_7_gram34.checkToFrom row12132Orientation.signs (fun _ => false) box12132_7_gram33_left = true :=
  Tree.checkToFrom_close_eq box12132_7_gram34_run (by decide +kernel)

private def box12132_7_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_7_gram33_right.bind (run row12132Orientation.signs 4 0x705275a1759191a4))).map Grid.toRows)
private def box12132_7_gram35_run0 : Option (Grid 12) := box12132_7_gram35_run0Rows.map Grid.ofRows
private theorem box12132_7_gram35_run0_eq : (box12132_7_gram33_right.bind (run row12132Orientation.signs 4 0x705275a1759191a4)) = box12132_7_gram35_run0 := by decide +kernel

private theorem box12132_7_gram35_run : box12132_7_gram33_right.bind (run row12132Orientation.signs 4 0x705275a1759191a4) = box12132_7_gram35_run0 :=
  box12132_7_gram35_run0_eq

def box12132_7_gram35 : Tree 12 := .close 4 0x705275a1759191a4
private theorem box12132_7_gram35_checked : box12132_7_gram35.checkToFrom row12132Orientation.signs (fun _ => false) box12132_7_gram33_right = true :=
  Tree.checkToFrom_close_eq box12132_7_gram35_run (by decide +kernel)

def box12132_7_gram33 : Tree 12 := .split 0 0x0 1 10 (51288410796311) box12132_7_gram34 box12132_7_gram35
private theorem box12132_7_gram33_checked : box12132_7_gram33.checkToFrom row12132Orientation.signs (fun _ => false) box12132_7_gram29_right = true :=
  Tree.checkToFrom_split_eq box12132_7_gram33_run box12132_7_gram33_left_eq box12132_7_gram33_right_eq box12132_7_gram34_checked box12132_7_gram35_checked

def box12132_7_gram29 : Tree 12 := .split 2 0x92a5a251 3 10 (-160344178163677) box12132_7_gram30 box12132_7_gram33
private theorem box12132_7_gram29_checked : box12132_7_gram29.checkToFrom row12132Orientation.signs (fun _ => false) box12132_7_gram23_right = true :=
  Tree.checkToFrom_split_eq box12132_7_gram29_run box12132_7_gram29_left_eq box12132_7_gram29_right_eq box12132_7_gram30_checked box12132_7_gram33_checked

def box12132_7_gram23 : Tree 12 := .split 1 0x91a4 1 5 (65138092157877) box12132_7_gram24 box12132_7_gram29
private theorem box12132_7_gram23_checked : box12132_7_gram23.checkToFrom row12132Orientation.signs (fun _ => false) box12132_7_gram22_left = true :=
  Tree.checkToFrom_split_eq box12132_7_gram23_run box12132_7_gram23_left_eq box12132_7_gram23_right_eq box12132_7_gram24_checked box12132_7_gram29_checked

private def box12132_7_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_7_gram22_right.bind (run row12132Orientation.signs 15 0x705275a17591a1b991a4ba94a194b1a3b49393a1a371a1b991a4b1a3a371))).map Grid.toRows)
private def box12132_7_gram36_run0 : Option (Grid 12) := box12132_7_gram36_run0Rows.map Grid.ofRows
private theorem box12132_7_gram36_run0_eq : (box12132_7_gram22_right.bind (run row12132Orientation.signs 15 0x705275a17591a1b991a4ba94a194b1a3b49393a1a371a1b991a4b1a3a371)) = box12132_7_gram36_run0 := by decide +kernel

private theorem box12132_7_gram36_run : box12132_7_gram22_right.bind (run row12132Orientation.signs 15 0x705275a17591a1b991a4ba94a194b1a3b49393a1a371a1b991a4b1a3a371) = box12132_7_gram36_run0 :=
  box12132_7_gram36_run0_eq

def box12132_7_gram36 : Tree 12 := .close 15 0x705275a17591a1b991a4ba94a194b1a3b49393a1a371a1b991a4b1a3a371
private theorem box12132_7_gram36_checked : box12132_7_gram36.checkToFrom row12132Orientation.signs (fun _ => false) box12132_7_gram22_right = true :=
  Tree.checkToFrom_close_eq box12132_7_gram36_run (by decide +kernel)

def box12132_7_gram22 : Tree 12 := .split 0 0x0 1 10 (81430220119842) box12132_7_gram23 box12132_7_gram36
private theorem box12132_7_gram22_checked : box12132_7_gram22.checkToFrom row12132Orientation.signs (fun _ => false) box12132_7_gram21_left = true :=
  Tree.checkToFrom_split_eq box12132_7_gram22_run box12132_7_gram22_left_eq box12132_7_gram22_right_eq box12132_7_gram23_checked box12132_7_gram36_checked

private theorem box12132_7_gram37_run : box12132_7_gram21_right.bind (run row12132Orientation.signs 0 0x0) = box12132_7_gram21_right :=
  run_from_zero row12132Orientation.signs 0 box12132_7_gram21_right

private def box12132_7_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_7_gram21_right 0 0 1 10 (86702369746827) false).map Grid.toRows)
private def box12132_7_gram37_left : Option (Grid 12) := box12132_7_gram37_leftRows.map Grid.ofRows
private theorem box12132_7_gram37_left_eq : splitChild? row12132Orientation.signs box12132_7_gram21_right 0 0 1 10 (86702369746827) false = box12132_7_gram37_left := by decide +kernel

private def box12132_7_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_7_gram21_right 0 0 1 10 (86702369746827) true).map Grid.toRows)
private def box12132_7_gram37_right : Option (Grid 12) := box12132_7_gram37_rightRows.map Grid.ofRows
private theorem box12132_7_gram37_right_eq : splitChild? row12132Orientation.signs box12132_7_gram21_right 0 0 1 10 (86702369746827) true = box12132_7_gram37_right := by decide +kernel

private def box12132_7_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_7_gram37_left.bind (run row12132Orientation.signs 1 0x91a4))).map Grid.toRows)
private def box12132_7_gram38_run0 : Option (Grid 12) := box12132_7_gram38_run0Rows.map Grid.ofRows
private theorem box12132_7_gram38_run0_eq : (box12132_7_gram37_left.bind (run row12132Orientation.signs 1 0x91a4)) = box12132_7_gram38_run0 := by decide +kernel

private theorem box12132_7_gram38_run : box12132_7_gram37_left.bind (run row12132Orientation.signs 1 0x91a4) = box12132_7_gram38_run0 :=
  box12132_7_gram38_run0_eq

private def box12132_7_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_7_gram38_run0 0 0 1 5 (65138092157877) false).map Grid.toRows)
private def box12132_7_gram38_left : Option (Grid 12) := box12132_7_gram38_leftRows.map Grid.ofRows
private theorem box12132_7_gram38_left_eq : splitChild? row12132Orientation.signs box12132_7_gram38_run0 0 0 1 5 (65138092157877) false = box12132_7_gram38_left := by decide +kernel

private def box12132_7_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_7_gram38_run0 0 0 1 5 (65138092157877) true).map Grid.toRows)
private def box12132_7_gram38_right : Option (Grid 12) := box12132_7_gram38_rightRows.map Grid.ofRows
private theorem box12132_7_gram38_right_eq : splitChild? row12132Orientation.signs box12132_7_gram38_run0 0 0 1 5 (65138092157877) true = box12132_7_gram38_right := by decide +kernel

private def box12132_7_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_7_gram38_left.bind (run row12132Orientation.signs 1 0x9751))).map Grid.toRows)
private def box12132_7_gram39_run0 : Option (Grid 12) := box12132_7_gram39_run0Rows.map Grid.ofRows
private theorem box12132_7_gram39_run0_eq : (box12132_7_gram38_left.bind (run row12132Orientation.signs 1 0x9751)) = box12132_7_gram39_run0 := by decide +kernel

private theorem box12132_7_gram39_run : box12132_7_gram38_left.bind (run row12132Orientation.signs 1 0x9751) = box12132_7_gram39_run0 :=
  box12132_7_gram39_run0_eq

private def box12132_7_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_7_gram39_run0 0 0 3 10 (-67545793703079) false).map Grid.toRows)
private def box12132_7_gram39_left : Option (Grid 12) := box12132_7_gram39_leftRows.map Grid.ofRows
private theorem box12132_7_gram39_left_eq : splitChild? row12132Orientation.signs box12132_7_gram39_run0 0 0 3 10 (-67545793703079) false = box12132_7_gram39_left := by decide +kernel

private def box12132_7_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_7_gram39_run0 0 0 3 10 (-67545793703079) true).map Grid.toRows)
private def box12132_7_gram39_right : Option (Grid 12) := box12132_7_gram39_rightRows.map Grid.ofRows
private theorem box12132_7_gram39_right_eq : splitChild? row12132Orientation.signs box12132_7_gram39_run0 0 0 3 10 (-67545793703079) true = box12132_7_gram39_right := by decide +kernel

private theorem box12132_7_gram40_run : box12132_7_gram39_left.bind (run row12132Orientation.signs 0 0x0) = box12132_7_gram39_left :=
  run_from_zero row12132Orientation.signs 0 box12132_7_gram39_left

private def box12132_7_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_7_gram39_left 0 0 1 10 (53924485609803) false).map Grid.toRows)
private def box12132_7_gram40_left : Option (Grid 12) := box12132_7_gram40_leftRows.map Grid.ofRows
private theorem box12132_7_gram40_left_eq : splitChild? row12132Orientation.signs box12132_7_gram39_left 0 0 1 10 (53924485609803) false = box12132_7_gram40_left := by decide +kernel

private def box12132_7_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_7_gram39_left 0 0 1 10 (53924485609803) true).map Grid.toRows)
private def box12132_7_gram40_right : Option (Grid 12) := box12132_7_gram40_rightRows.map Grid.ofRows
private theorem box12132_7_gram40_right_eq : splitChild? row12132Orientation.signs box12132_7_gram39_left 0 0 1 10 (53924485609803) true = box12132_7_gram40_right := by decide +kernel

private def box12132_7_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_7_gram40_left.bind (run row12132Orientation.signs 6 0x519791a4517497a175a154a1))).map Grid.toRows)
private def box12132_7_gram41_run0 : Option (Grid 12) := box12132_7_gram41_run0Rows.map Grid.ofRows
private theorem box12132_7_gram41_run0_eq : (box12132_7_gram40_left.bind (run row12132Orientation.signs 6 0x519791a4517497a175a154a1)) = box12132_7_gram41_run0 := by decide +kernel

private theorem box12132_7_gram41_run : box12132_7_gram40_left.bind (run row12132Orientation.signs 6 0x519791a4517497a175a154a1) = box12132_7_gram41_run0 :=
  box12132_7_gram41_run0_eq

def box12132_7_gram41 : Tree 12 := .close 6 0x519791a4517497a175a154a1
private theorem box12132_7_gram41_checked : box12132_7_gram41.checkToFrom row12132Orientation.signs (fun _ => false) box12132_7_gram40_left = true :=
  Tree.checkToFrom_close_eq box12132_7_gram41_run (by decide +kernel)

private def box12132_7_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_7_gram40_right.bind (run row12132Orientation.signs 3 0x517475a154a1))).map Grid.toRows)
private def box12132_7_gram42_run0 : Option (Grid 12) := box12132_7_gram42_run0Rows.map Grid.ofRows
private theorem box12132_7_gram42_run0_eq : (box12132_7_gram40_right.bind (run row12132Orientation.signs 3 0x517475a154a1)) = box12132_7_gram42_run0 := by decide +kernel

private theorem box12132_7_gram42_run : box12132_7_gram40_right.bind (run row12132Orientation.signs 3 0x517475a154a1) = box12132_7_gram42_run0 :=
  box12132_7_gram42_run0_eq

def box12132_7_gram42 : Tree 12 := .close 3 0x517475a154a1
private theorem box12132_7_gram42_checked : box12132_7_gram42.checkToFrom row12132Orientation.signs (fun _ => false) box12132_7_gram40_right = true :=
  Tree.checkToFrom_close_eq box12132_7_gram42_run (by decide +kernel)

def box12132_7_gram40 : Tree 12 := .split 0 0x0 1 10 (53924485609803) box12132_7_gram41 box12132_7_gram42
private theorem box12132_7_gram40_checked : box12132_7_gram40.checkToFrom row12132Orientation.signs (fun _ => false) box12132_7_gram39_left = true :=
  Tree.checkToFrom_split_eq box12132_7_gram40_run box12132_7_gram40_left_eq box12132_7_gram40_right_eq box12132_7_gram41_checked box12132_7_gram42_checked

private theorem box12132_7_gram43_run : box12132_7_gram39_right.bind (run row12132Orientation.signs 0 0x0) = box12132_7_gram39_right :=
  run_from_zero row12132Orientation.signs 0 box12132_7_gram39_right

private def box12132_7_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_7_gram39_right 0 0 1 10 (53924485609803) false).map Grid.toRows)
private def box12132_7_gram43_left : Option (Grid 12) := box12132_7_gram43_leftRows.map Grid.ofRows
private theorem box12132_7_gram43_left_eq : splitChild? row12132Orientation.signs box12132_7_gram39_right 0 0 1 10 (53924485609803) false = box12132_7_gram43_left := by decide +kernel

private def box12132_7_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_7_gram39_right 0 0 1 10 (53924485609803) true).map Grid.toRows)
private def box12132_7_gram43_right : Option (Grid 12) := box12132_7_gram43_rightRows.map Grid.ofRows
private theorem box12132_7_gram43_right_eq : splitChild? row12132Orientation.signs box12132_7_gram39_right 0 0 1 10 (53924485609803) true = box12132_7_gram43_right := by decide +kernel

private def box12132_7_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_7_gram43_left.bind (run row12132Orientation.signs 3 0xa57375a153a1))).map Grid.toRows)
private def box12132_7_gram44_run0 : Option (Grid 12) := box12132_7_gram44_run0Rows.map Grid.ofRows
private theorem box12132_7_gram44_run0_eq : (box12132_7_gram43_left.bind (run row12132Orientation.signs 3 0xa57375a153a1)) = box12132_7_gram44_run0 := by decide +kernel

private theorem box12132_7_gram44_run : box12132_7_gram43_left.bind (run row12132Orientation.signs 3 0xa57375a153a1) = box12132_7_gram44_run0 :=
  box12132_7_gram44_run0_eq

def box12132_7_gram44 : Tree 12 := .close 3 0xa57375a153a1
private theorem box12132_7_gram44_checked : box12132_7_gram44.checkToFrom row12132Orientation.signs (fun _ => false) box12132_7_gram43_left = true :=
  Tree.checkToFrom_close_eq box12132_7_gram44_run (by decide +kernel)

private def box12132_7_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_7_gram43_right.bind (run row12132Orientation.signs 3 0x517475a154a1))).map Grid.toRows)
private def box12132_7_gram45_run0 : Option (Grid 12) := box12132_7_gram45_run0Rows.map Grid.ofRows
private theorem box12132_7_gram45_run0_eq : (box12132_7_gram43_right.bind (run row12132Orientation.signs 3 0x517475a154a1)) = box12132_7_gram45_run0 := by decide +kernel

private theorem box12132_7_gram45_run : box12132_7_gram43_right.bind (run row12132Orientation.signs 3 0x517475a154a1) = box12132_7_gram45_run0 :=
  box12132_7_gram45_run0_eq

def box12132_7_gram45 : Tree 12 := .close 3 0x517475a154a1
private theorem box12132_7_gram45_checked : box12132_7_gram45.checkToFrom row12132Orientation.signs (fun _ => false) box12132_7_gram43_right = true :=
  Tree.checkToFrom_close_eq box12132_7_gram45_run (by decide +kernel)

def box12132_7_gram43 : Tree 12 := .split 0 0x0 1 10 (53924485609803) box12132_7_gram44 box12132_7_gram45
private theorem box12132_7_gram43_checked : box12132_7_gram43.checkToFrom row12132Orientation.signs (fun _ => false) box12132_7_gram39_right = true :=
  Tree.checkToFrom_split_eq box12132_7_gram43_run box12132_7_gram43_left_eq box12132_7_gram43_right_eq box12132_7_gram44_checked box12132_7_gram45_checked

def box12132_7_gram39 : Tree 12 := .split 1 0x9751 3 10 (-67545793703079) box12132_7_gram40 box12132_7_gram43
private theorem box12132_7_gram39_checked : box12132_7_gram39.checkToFrom row12132Orientation.signs (fun _ => false) box12132_7_gram38_left = true :=
  Tree.checkToFrom_split_eq box12132_7_gram39_run box12132_7_gram39_left_eq box12132_7_gram39_right_eq box12132_7_gram40_checked box12132_7_gram43_checked

private theorem box12132_7_gram46_run : box12132_7_gram38_right.bind (run row12132Orientation.signs 0 0x0) = box12132_7_gram38_right :=
  run_from_zero row12132Orientation.signs 0 box12132_7_gram38_right

private def box12132_7_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_7_gram38_right 0 0 3 10 (-67545793703079) false).map Grid.toRows)
private def box12132_7_gram46_left : Option (Grid 12) := box12132_7_gram46_leftRows.map Grid.ofRows
private theorem box12132_7_gram46_left_eq : splitChild? row12132Orientation.signs box12132_7_gram38_right 0 0 3 10 (-67545793703079) false = box12132_7_gram46_left := by decide +kernel

private def box12132_7_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_7_gram38_right 0 0 3 10 (-67545793703079) true).map Grid.toRows)
private def box12132_7_gram46_right : Option (Grid 12) := box12132_7_gram46_rightRows.map Grid.ofRows
private theorem box12132_7_gram46_right_eq : splitChild? row12132Orientation.signs box12132_7_gram38_right 0 0 3 10 (-67545793703079) true = box12132_7_gram46_right := by decide +kernel

private theorem box12132_7_gram47_run : box12132_7_gram46_left.bind (run row12132Orientation.signs 0 0x0) = box12132_7_gram46_left :=
  run_from_zero row12132Orientation.signs 0 box12132_7_gram46_left

private def box12132_7_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_7_gram46_left 0 0 1 10 (53924485609803) false).map Grid.toRows)
private def box12132_7_gram47_left : Option (Grid 12) := box12132_7_gram47_leftRows.map Grid.ofRows
private theorem box12132_7_gram47_left_eq : splitChild? row12132Orientation.signs box12132_7_gram46_left 0 0 1 10 (53924485609803) false = box12132_7_gram47_left := by decide +kernel

private def box12132_7_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_7_gram46_left 0 0 1 10 (53924485609803) true).map Grid.toRows)
private def box12132_7_gram47_right : Option (Grid 12) := box12132_7_gram47_rightRows.map Grid.ofRows
private theorem box12132_7_gram47_right_eq : splitChild? row12132Orientation.signs box12132_7_gram46_left 0 0 1 10 (53924485609803) true = box12132_7_gram47_right := by decide +kernel

private def box12132_7_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_7_gram47_left.bind (run row12132Orientation.signs 6 0xa152a2312130321021a5a251))).map Grid.toRows)
private def box12132_7_gram48_run0 : Option (Grid 12) := box12132_7_gram48_run0Rows.map Grid.ofRows
private theorem box12132_7_gram48_run0_eq : (box12132_7_gram47_left.bind (run row12132Orientation.signs 6 0xa152a2312130321021a5a251)) = box12132_7_gram48_run0 := by decide +kernel

private theorem box12132_7_gram48_run : box12132_7_gram47_left.bind (run row12132Orientation.signs 6 0xa152a2312130321021a5a251) = box12132_7_gram48_run0 :=
  box12132_7_gram48_run0_eq

def box12132_7_gram48 : Tree 12 := .close 6 0xa152a2312130321021a5a251
private theorem box12132_7_gram48_checked : box12132_7_gram48.checkToFrom row12132Orientation.signs (fun _ => false) box12132_7_gram47_left = true :=
  Tree.checkToFrom_close_eq box12132_7_gram48_run (by decide +kernel)

private def box12132_7_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_7_gram47_right.bind (run row12132Orientation.signs 4 0x705275a1759191a4))).map Grid.toRows)
private def box12132_7_gram49_run0 : Option (Grid 12) := box12132_7_gram49_run0Rows.map Grid.ofRows
private theorem box12132_7_gram49_run0_eq : (box12132_7_gram47_right.bind (run row12132Orientation.signs 4 0x705275a1759191a4)) = box12132_7_gram49_run0 := by decide +kernel

private theorem box12132_7_gram49_run : box12132_7_gram47_right.bind (run row12132Orientation.signs 4 0x705275a1759191a4) = box12132_7_gram49_run0 :=
  box12132_7_gram49_run0_eq

def box12132_7_gram49 : Tree 12 := .close 4 0x705275a1759191a4
private theorem box12132_7_gram49_checked : box12132_7_gram49.checkToFrom row12132Orientation.signs (fun _ => false) box12132_7_gram47_right = true :=
  Tree.checkToFrom_close_eq box12132_7_gram49_run (by decide +kernel)

def box12132_7_gram47 : Tree 12 := .split 0 0x0 1 10 (53924485609803) box12132_7_gram48 box12132_7_gram49
private theorem box12132_7_gram47_checked : box12132_7_gram47.checkToFrom row12132Orientation.signs (fun _ => false) box12132_7_gram46_left = true :=
  Tree.checkToFrom_split_eq box12132_7_gram47_run box12132_7_gram47_left_eq box12132_7_gram47_right_eq box12132_7_gram48_checked box12132_7_gram49_checked

private theorem box12132_7_gram50_run : box12132_7_gram46_right.bind (run row12132Orientation.signs 0 0x0) = box12132_7_gram46_right :=
  run_from_zero row12132Orientation.signs 0 box12132_7_gram46_right

private def box12132_7_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_7_gram46_right 0 0 1 10 (53924485609803) false).map Grid.toRows)
private def box12132_7_gram50_left : Option (Grid 12) := box12132_7_gram50_leftRows.map Grid.ofRows
private theorem box12132_7_gram50_left_eq : splitChild? row12132Orientation.signs box12132_7_gram46_right 0 0 1 10 (53924485609803) false = box12132_7_gram50_left := by decide +kernel

private def box12132_7_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_7_gram46_right 0 0 1 10 (53924485609803) true).map Grid.toRows)
private def box12132_7_gram50_right : Option (Grid 12) := box12132_7_gram50_rightRows.map Grid.ofRows
private theorem box12132_7_gram50_right_eq : splitChild? row12132Orientation.signs box12132_7_gram46_right 0 0 1 10 (53924485609803) true = box12132_7_gram50_right := by decide +kernel

private def box12132_7_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_7_gram50_left.bind (run row12132Orientation.signs 5 0x321021a521a332a1a251))).map Grid.toRows)
private def box12132_7_gram51_run0 : Option (Grid 12) := box12132_7_gram51_run0Rows.map Grid.ofRows
private theorem box12132_7_gram51_run0_eq : (box12132_7_gram50_left.bind (run row12132Orientation.signs 5 0x321021a521a332a1a251)) = box12132_7_gram51_run0 := by decide +kernel

private theorem box12132_7_gram51_run : box12132_7_gram50_left.bind (run row12132Orientation.signs 5 0x321021a521a332a1a251) = box12132_7_gram51_run0 :=
  box12132_7_gram51_run0_eq

def box12132_7_gram51 : Tree 12 := .close 5 0x321021a521a332a1a251
private theorem box12132_7_gram51_checked : box12132_7_gram51.checkToFrom row12132Orientation.signs (fun _ => false) box12132_7_gram50_left = true :=
  Tree.checkToFrom_close_eq box12132_7_gram51_run (by decide +kernel)

private def box12132_7_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_7_gram50_right.bind (run row12132Orientation.signs 4 0x705275a1759191a4))).map Grid.toRows)
private def box12132_7_gram52_run0 : Option (Grid 12) := box12132_7_gram52_run0Rows.map Grid.ofRows
private theorem box12132_7_gram52_run0_eq : (box12132_7_gram50_right.bind (run row12132Orientation.signs 4 0x705275a1759191a4)) = box12132_7_gram52_run0 := by decide +kernel

private theorem box12132_7_gram52_run : box12132_7_gram50_right.bind (run row12132Orientation.signs 4 0x705275a1759191a4) = box12132_7_gram52_run0 :=
  box12132_7_gram52_run0_eq

def box12132_7_gram52 : Tree 12 := .close 4 0x705275a1759191a4
private theorem box12132_7_gram52_checked : box12132_7_gram52.checkToFrom row12132Orientation.signs (fun _ => false) box12132_7_gram50_right = true :=
  Tree.checkToFrom_close_eq box12132_7_gram52_run (by decide +kernel)

def box12132_7_gram50 : Tree 12 := .split 0 0x0 1 10 (53924485609803) box12132_7_gram51 box12132_7_gram52
private theorem box12132_7_gram50_checked : box12132_7_gram50.checkToFrom row12132Orientation.signs (fun _ => false) box12132_7_gram46_right = true :=
  Tree.checkToFrom_split_eq box12132_7_gram50_run box12132_7_gram50_left_eq box12132_7_gram50_right_eq box12132_7_gram51_checked box12132_7_gram52_checked

def box12132_7_gram46 : Tree 12 := .split 0 0x0 3 10 (-67545793703079) box12132_7_gram47 box12132_7_gram50
private theorem box12132_7_gram46_checked : box12132_7_gram46.checkToFrom row12132Orientation.signs (fun _ => false) box12132_7_gram38_right = true :=
  Tree.checkToFrom_split_eq box12132_7_gram46_run box12132_7_gram46_left_eq box12132_7_gram46_right_eq box12132_7_gram47_checked box12132_7_gram50_checked

def box12132_7_gram38 : Tree 12 := .split 1 0x91a4 1 5 (65138092157877) box12132_7_gram39 box12132_7_gram46
private theorem box12132_7_gram38_checked : box12132_7_gram38.checkToFrom row12132Orientation.signs (fun _ => false) box12132_7_gram37_left = true :=
  Tree.checkToFrom_split_eq box12132_7_gram38_run box12132_7_gram38_left_eq box12132_7_gram38_right_eq box12132_7_gram39_checked box12132_7_gram46_checked

private def box12132_7_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_7_gram37_right.bind (run row12132Orientation.signs 6 0x7052759197a191a4a19491a4))).map Grid.toRows)
private def box12132_7_gram53_run0 : Option (Grid 12) := box12132_7_gram53_run0Rows.map Grid.ofRows
private theorem box12132_7_gram53_run0_eq : (box12132_7_gram37_right.bind (run row12132Orientation.signs 6 0x7052759197a191a4a19491a4)) = box12132_7_gram53_run0 := by decide +kernel

private theorem box12132_7_gram53_run : box12132_7_gram37_right.bind (run row12132Orientation.signs 6 0x7052759197a191a4a19491a4) = box12132_7_gram53_run0 :=
  box12132_7_gram53_run0_eq

def box12132_7_gram53 : Tree 12 := .close 6 0x7052759197a191a4a19491a4
private theorem box12132_7_gram53_checked : box12132_7_gram53.checkToFrom row12132Orientation.signs (fun _ => false) box12132_7_gram37_right = true :=
  Tree.checkToFrom_close_eq box12132_7_gram53_run (by decide +kernel)

def box12132_7_gram37 : Tree 12 := .split 0 0x0 1 10 (86702369746827) box12132_7_gram38 box12132_7_gram53
private theorem box12132_7_gram37_checked : box12132_7_gram37.checkToFrom row12132Orientation.signs (fun _ => false) box12132_7_gram21_right = true :=
  Tree.checkToFrom_split_eq box12132_7_gram37_run box12132_7_gram37_left_eq box12132_7_gram37_right_eq box12132_7_gram38_checked box12132_7_gram53_checked

def box12132_7_gram21 : Tree 12 := .split 0 0x0 3 10 (-113944985933378) box12132_7_gram22 box12132_7_gram37
private theorem box12132_7_gram21_checked : box12132_7_gram21.checkToFrom row12132Orientation.signs (fun _ => false) box12132_7_gram20_left = true :=
  Tree.checkToFrom_split_eq box12132_7_gram21_run box12132_7_gram21_left_eq box12132_7_gram21_right_eq box12132_7_gram22_checked box12132_7_gram37_checked

private theorem box12132_7_gram54_run : box12132_7_gram20_right.bind (run row12132Orientation.signs 0 0x0) = box12132_7_gram20_right :=
  run_from_zero row12132Orientation.signs 0 box12132_7_gram20_right

private def box12132_7_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_7_gram20_right 0 0 3 10 (-113944985933378) false).map Grid.toRows)
private def box12132_7_gram54_left : Option (Grid 12) := box12132_7_gram54_leftRows.map Grid.ofRows
private theorem box12132_7_gram54_left_eq : splitChild? row12132Orientation.signs box12132_7_gram20_right 0 0 3 10 (-113944985933378) false = box12132_7_gram54_left := by decide +kernel

private def box12132_7_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_7_gram20_right 0 0 3 10 (-113944985933378) true).map Grid.toRows)
private def box12132_7_gram54_right : Option (Grid 12) := box12132_7_gram54_rightRows.map Grid.ofRows
private theorem box12132_7_gram54_right_eq : splitChild? row12132Orientation.signs box12132_7_gram20_right 0 0 3 10 (-113944985933378) true = box12132_7_gram54_right := by decide +kernel

private def box12132_7_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_7_gram54_left.bind (run row12132Orientation.signs 4 0x2130321021a5a173))).map Grid.toRows)
private def box12132_7_gram55_run0 : Option (Grid 12) := box12132_7_gram55_run0Rows.map Grid.ofRows
private theorem box12132_7_gram55_run0_eq : (box12132_7_gram54_left.bind (run row12132Orientation.signs 4 0x2130321021a5a173)) = box12132_7_gram55_run0 := by decide +kernel

private theorem box12132_7_gram55_run : box12132_7_gram54_left.bind (run row12132Orientation.signs 4 0x2130321021a5a173) = box12132_7_gram55_run0 :=
  box12132_7_gram55_run0_eq

private def box12132_7_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_7_gram55_run0 0 0 1 10 (81430220119842) false).map Grid.toRows)
private def box12132_7_gram55_left : Option (Grid 12) := box12132_7_gram55_leftRows.map Grid.ofRows
private theorem box12132_7_gram55_left_eq : splitChild? row12132Orientation.signs box12132_7_gram55_run0 0 0 1 10 (81430220119842) false = box12132_7_gram55_left := by decide +kernel

private def box12132_7_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_7_gram55_run0 0 0 1 10 (81430220119842) true).map Grid.toRows)
private def box12132_7_gram55_right : Option (Grid 12) := box12132_7_gram55_rightRows.map Grid.ofRows
private theorem box12132_7_gram55_right_eq : splitChild? row12132Orientation.signs box12132_7_gram55_run0 0 0 1 10 (81430220119842) true = box12132_7_gram55_right := by decide +kernel

private theorem box12132_7_gram56_run : box12132_7_gram55_left.bind (run row12132Orientation.signs 0 0x0) = box12132_7_gram55_left :=
  run_from_zero row12132Orientation.signs 0 box12132_7_gram55_left

private def box12132_7_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_7_gram55_left 0 0 1 5 (159541610981943) false).map Grid.toRows)
private def box12132_7_gram56_left : Option (Grid 12) := box12132_7_gram56_leftRows.map Grid.ofRows
private theorem box12132_7_gram56_left_eq : splitChild? row12132Orientation.signs box12132_7_gram55_left 0 0 1 5 (159541610981943) false = box12132_7_gram56_left := by decide +kernel

private def box12132_7_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_7_gram55_left 0 0 1 5 (159541610981943) true).map Grid.toRows)
private def box12132_7_gram56_right : Option (Grid 12) := box12132_7_gram56_rightRows.map Grid.ofRows
private theorem box12132_7_gram56_right_eq : splitChild? row12132Orientation.signs box12132_7_gram55_left 0 0 1 5 (159541610981943) true = box12132_7_gram56_right := by decide +kernel

private def box12132_7_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_7_gram56_left.bind (run row12132Orientation.signs 19 0x724374a243a2437272a142a14271a251425172312130321021a5a152a2512130321021a5a251))).map Grid.toRows)
private def box12132_7_gram57_run0 : Option (Grid 12) := box12132_7_gram57_run0Rows.map Grid.ofRows
private theorem box12132_7_gram57_run0_eq : (box12132_7_gram56_left.bind (run row12132Orientation.signs 19 0x724374a243a2437272a142a14271a251425172312130321021a5a152a2512130321021a5a251)) = box12132_7_gram57_run0 := by decide +kernel

private theorem box12132_7_gram57_run : box12132_7_gram56_left.bind (run row12132Orientation.signs 19 0x724374a243a2437272a142a14271a251425172312130321021a5a152a2512130321021a5a251) = box12132_7_gram57_run0 :=
  box12132_7_gram57_run0_eq

def box12132_7_gram57 : Tree 12 := .close 19 0x724374a243a2437272a142a14271a251425172312130321021a5a152a2512130321021a5a251
private theorem box12132_7_gram57_checked : box12132_7_gram57.checkToFrom row12132Orientation.signs (fun _ => false) box12132_7_gram56_left = true :=
  Tree.checkToFrom_close_eq box12132_7_gram57_run (by decide +kernel)

private def box12132_7_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_7_gram56_right.bind (run row12132Orientation.signs 6 0x53212130321053a721537531))).map Grid.toRows)
private def box12132_7_gram58_run0 : Option (Grid 12) := box12132_7_gram58_run0Rows.map Grid.ofRows
private theorem box12132_7_gram58_run0_eq : (box12132_7_gram56_right.bind (run row12132Orientation.signs 6 0x53212130321053a721537531)) = box12132_7_gram58_run0 := by decide +kernel

private theorem box12132_7_gram58_run : box12132_7_gram56_right.bind (run row12132Orientation.signs 6 0x53212130321053a721537531) = box12132_7_gram58_run0 :=
  box12132_7_gram58_run0_eq

def box12132_7_gram58 : Tree 12 := .close 6 0x53212130321053a721537531
private theorem box12132_7_gram58_checked : box12132_7_gram58.checkToFrom row12132Orientation.signs (fun _ => false) box12132_7_gram56_right = true :=
  Tree.checkToFrom_close_eq box12132_7_gram58_run (by decide +kernel)

def box12132_7_gram56 : Tree 12 := .split 0 0x0 1 5 (159541610981943) box12132_7_gram57 box12132_7_gram58
private theorem box12132_7_gram56_checked : box12132_7_gram56.checkToFrom row12132Orientation.signs (fun _ => false) box12132_7_gram55_left = true :=
  Tree.checkToFrom_split_eq box12132_7_gram56_run box12132_7_gram56_left_eq box12132_7_gram56_right_eq box12132_7_gram57_checked box12132_7_gram58_checked

private def box12132_7_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_7_gram55_right.bind (run row12132Orientation.signs 32 0x918787a581a5a87591a487a375a3759397a193a1a8919781a371a83198318731532121303210a1b993a753a781a521a591a4ba94a19487a3b1a3b49393a1a8917591a371a1b9819591a4b1a3a371))).map Grid.toRows)
private def box12132_7_gram59_run0 : Option (Grid 12) := box12132_7_gram59_run0Rows.map Grid.ofRows
private theorem box12132_7_gram59_run0_eq : (box12132_7_gram55_right.bind (run row12132Orientation.signs 32 0x918787a581a5a87591a487a375a3759397a193a1a8919781a371a83198318731532121303210a1b993a753a781a521a591a4ba94a19487a3b1a3b49393a1a8917591a371a1b9819591a4b1a3a371)) = box12132_7_gram59_run0 := by decide +kernel

private def box12132_7_gram59_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_7_gram59_run0.bind (run row12132Orientation.signs 7 0x918787a581a5a87591a487a375a3))).map Grid.toRows)
private def box12132_7_gram59_run32 : Option (Grid 12) := box12132_7_gram59_run32Rows.map Grid.ofRows
private theorem box12132_7_gram59_run32_eq : (box12132_7_gram59_run0.bind (run row12132Orientation.signs 7 0x918787a581a5a87591a487a375a3)) = box12132_7_gram59_run32 := by decide +kernel

private theorem box12132_7_gram59_run : box12132_7_gram55_right.bind (run row12132Orientation.signs 39 0x918787a581a5a87591a487a375a3759397a193a1a8919781a371a83198318731532121303210a1b993a753a781a521a591a4ba94a19487a3b1a3b49393a1a8917591a371a1b9819591a4b1a3a371) = box12132_7_gram59_run32 :=
  run_from_eq row12132Orientation.signs 32 7 0x918787a581a5a87591a487a375a3759397a193a1a8919781a371a83198318731532121303210a1b993a753a781a521a591a4ba94a19487a3b1a3b49393a1a8917591a371a1b9819591a4b1a3a371 box12132_7_gram59_run0_eq (box12132_7_gram59_run32_eq)

def box12132_7_gram59 : Tree 12 := .close 39 0x918787a581a5a87591a487a375a3759397a193a1a8919781a371a83198318731532121303210a1b993a753a781a521a591a4ba94a19487a3b1a3b49393a1a8917591a371a1b9819591a4b1a3a371
private theorem box12132_7_gram59_checked : box12132_7_gram59.checkToFrom row12132Orientation.signs (fun _ => false) box12132_7_gram55_right = true :=
  Tree.checkToFrom_close_eq box12132_7_gram59_run (by decide +kernel)

def box12132_7_gram55 : Tree 12 := .split 4 0x2130321021a5a173 1 10 (81430220119842) box12132_7_gram56 box12132_7_gram59
private theorem box12132_7_gram55_checked : box12132_7_gram55.checkToFrom row12132Orientation.signs (fun _ => false) box12132_7_gram54_left = true :=
  Tree.checkToFrom_split_eq box12132_7_gram55_run box12132_7_gram55_left_eq box12132_7_gram55_right_eq box12132_7_gram56_checked box12132_7_gram59_checked

private def box12132_7_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_7_gram54_right.bind (run row12132Orientation.signs 1 0x93a7))).map Grid.toRows)
private def box12132_7_gram60_run0 : Option (Grid 12) := box12132_7_gram60_run0Rows.map Grid.ofRows
private theorem box12132_7_gram60_run0_eq : (box12132_7_gram54_right.bind (run row12132Orientation.signs 1 0x93a7)) = box12132_7_gram60_run0 := by decide +kernel

private theorem box12132_7_gram60_run : box12132_7_gram54_right.bind (run row12132Orientation.signs 1 0x93a7) = box12132_7_gram60_run0 :=
  box12132_7_gram60_run0_eq

private def box12132_7_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_7_gram60_run0 0 0 1 10 (86702369746827) false).map Grid.toRows)
private def box12132_7_gram60_left : Option (Grid 12) := box12132_7_gram60_leftRows.map Grid.ofRows
private theorem box12132_7_gram60_left_eq : splitChild? row12132Orientation.signs box12132_7_gram60_run0 0 0 1 10 (86702369746827) false = box12132_7_gram60_left := by decide +kernel

private def box12132_7_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_7_gram60_run0 0 0 1 10 (86702369746827) true).map Grid.toRows)
private def box12132_7_gram60_right : Option (Grid 12) := box12132_7_gram60_rightRows.map Grid.ofRows
private theorem box12132_7_gram60_right_eq : splitChild? row12132Orientation.signs box12132_7_gram60_run0 0 0 1 10 (86702369746827) true = box12132_7_gram60_right := by decide +kernel

private def box12132_7_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_7_gram60_left.bind (run row12132Orientation.signs 3 0x2130321021a5))).map Grid.toRows)
private def box12132_7_gram61_run0 : Option (Grid 12) := box12132_7_gram61_run0Rows.map Grid.ofRows
private theorem box12132_7_gram61_run0_eq : (box12132_7_gram60_left.bind (run row12132Orientation.signs 3 0x2130321021a5)) = box12132_7_gram61_run0 := by decide +kernel

private theorem box12132_7_gram61_run : box12132_7_gram60_left.bind (run row12132Orientation.signs 3 0x2130321021a5) = box12132_7_gram61_run0 :=
  box12132_7_gram61_run0_eq

private def box12132_7_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_7_gram61_run0 0 0 1 5 (159541610981943) false).map Grid.toRows)
private def box12132_7_gram61_left : Option (Grid 12) := box12132_7_gram61_leftRows.map Grid.ofRows
private theorem box12132_7_gram61_left_eq : splitChild? row12132Orientation.signs box12132_7_gram61_run0 0 0 1 5 (159541610981943) false = box12132_7_gram61_left := by decide +kernel

private def box12132_7_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_7_gram61_run0 0 0 1 5 (159541610981943) true).map Grid.toRows)
private def box12132_7_gram61_right : Option (Grid 12) := box12132_7_gram61_rightRows.map Grid.ofRows
private theorem box12132_7_gram61_right_eq : splitChild? row12132Orientation.signs box12132_7_gram61_run0 0 0 1 5 (159541610981943) true = box12132_7_gram61_right := by decide +kernel

private def box12132_7_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_7_gram61_left.bind (run row12132Orientation.signs 16 0x97a1975191a475a3a132a251a321532121303210a152a2512130321021a5a251))).map Grid.toRows)
private def box12132_7_gram62_run0 : Option (Grid 12) := box12132_7_gram62_run0Rows.map Grid.ofRows
private theorem box12132_7_gram62_run0_eq : (box12132_7_gram61_left.bind (run row12132Orientation.signs 16 0x97a1975191a475a3a132a251a321532121303210a152a2512130321021a5a251)) = box12132_7_gram62_run0 := by decide +kernel

private theorem box12132_7_gram62_run : box12132_7_gram61_left.bind (run row12132Orientation.signs 16 0x97a1975191a475a3a132a251a321532121303210a152a2512130321021a5a251) = box12132_7_gram62_run0 :=
  box12132_7_gram62_run0_eq

def box12132_7_gram62 : Tree 12 := .close 16 0x97a1975191a475a3a132a251a321532121303210a152a2512130321021a5a251
private theorem box12132_7_gram62_checked : box12132_7_gram62.checkToFrom row12132Orientation.signs (fun _ => false) box12132_7_gram61_left = true :=
  Tree.checkToFrom_close_eq box12132_7_gram62_run (by decide +kernel)

private def box12132_7_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_7_gram61_right.bind (run row12132Orientation.signs 13 0x71a4a17474a2a14271424271425172312130321042a5215354a1))).map Grid.toRows)
private def box12132_7_gram63_run0 : Option (Grid 12) := box12132_7_gram63_run0Rows.map Grid.ofRows
private theorem box12132_7_gram63_run0_eq : (box12132_7_gram61_right.bind (run row12132Orientation.signs 13 0x71a4a17474a2a14271424271425172312130321042a5215354a1)) = box12132_7_gram63_run0 := by decide +kernel

private theorem box12132_7_gram63_run : box12132_7_gram61_right.bind (run row12132Orientation.signs 13 0x71a4a17474a2a14271424271425172312130321042a5215354a1) = box12132_7_gram63_run0 :=
  box12132_7_gram63_run0_eq

def box12132_7_gram63 : Tree 12 := .close 13 0x71a4a17474a2a14271424271425172312130321042a5215354a1
private theorem box12132_7_gram63_checked : box12132_7_gram63.checkToFrom row12132Orientation.signs (fun _ => false) box12132_7_gram61_right = true :=
  Tree.checkToFrom_close_eq box12132_7_gram63_run (by decide +kernel)

def box12132_7_gram61 : Tree 12 := .split 3 0x2130321021a5 1 5 (159541610981943) box12132_7_gram62 box12132_7_gram63
private theorem box12132_7_gram61_checked : box12132_7_gram61.checkToFrom row12132Orientation.signs (fun _ => false) box12132_7_gram60_left = true :=
  Tree.checkToFrom_split_eq box12132_7_gram61_run box12132_7_gram61_left_eq box12132_7_gram61_right_eq box12132_7_gram62_checked box12132_7_gram63_checked

private def box12132_7_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_7_gram60_right.bind (run row12132Orientation.signs 21 0x97a297a172a1a291923121309210321093a791a4a19497a193a190312130321021a591a4a19493a191a4))).map Grid.toRows)
private def box12132_7_gram64_run0 : Option (Grid 12) := box12132_7_gram64_run0Rows.map Grid.ofRows
private theorem box12132_7_gram64_run0_eq : (box12132_7_gram60_right.bind (run row12132Orientation.signs 21 0x97a297a172a1a291923121309210321093a791a4a19497a193a190312130321021a591a4a19493a191a4)) = box12132_7_gram64_run0 := by decide +kernel

private theorem box12132_7_gram64_run : box12132_7_gram60_right.bind (run row12132Orientation.signs 21 0x97a297a172a1a291923121309210321093a791a4a19497a193a190312130321021a591a4a19493a191a4) = box12132_7_gram64_run0 :=
  box12132_7_gram64_run0_eq

def box12132_7_gram64 : Tree 12 := .close 21 0x97a297a172a1a291923121309210321093a791a4a19497a193a190312130321021a591a4a19493a191a4
private theorem box12132_7_gram64_checked : box12132_7_gram64.checkToFrom row12132Orientation.signs (fun _ => false) box12132_7_gram60_right = true :=
  Tree.checkToFrom_close_eq box12132_7_gram64_run (by decide +kernel)

def box12132_7_gram60 : Tree 12 := .split 1 0x93a7 1 10 (86702369746827) box12132_7_gram61 box12132_7_gram64
private theorem box12132_7_gram60_checked : box12132_7_gram60.checkToFrom row12132Orientation.signs (fun _ => false) box12132_7_gram54_right = true :=
  Tree.checkToFrom_split_eq box12132_7_gram60_run box12132_7_gram60_left_eq box12132_7_gram60_right_eq box12132_7_gram61_checked box12132_7_gram64_checked

def box12132_7_gram54 : Tree 12 := .split 0 0x0 3 10 (-113944985933378) box12132_7_gram55 box12132_7_gram60
private theorem box12132_7_gram54_checked : box12132_7_gram54.checkToFrom row12132Orientation.signs (fun _ => false) box12132_7_gram20_right = true :=
  Tree.checkToFrom_split_eq box12132_7_gram54_run box12132_7_gram54_left_eq box12132_7_gram54_right_eq box12132_7_gram55_checked box12132_7_gram60_checked

def box12132_7_gram20 : Tree 12 := .split 0 0x0 1 5 (112339851569910) box12132_7_gram21 box12132_7_gram54
private theorem box12132_7_gram20_checked : box12132_7_gram20.checkToFrom row12132Orientation.signs (fun _ => false) box12132_7_gram0_right = true :=
  Tree.checkToFrom_split_eq box12132_7_gram20_run box12132_7_gram20_left_eq box12132_7_gram20_right_eq box12132_7_gram21_checked box12132_7_gram54_checked

def box12132_7_gram0 : Tree 12 := .split 7 0x21303210a1942130321091a451a4 1 5 (17936332745845) box12132_7_gram1 box12132_7_gram20
private theorem box12132_7_gram0_checked : box12132_7_gram0.checkToFrom row12132Orientation.signs (fun _ => false) box12132_7_start = true :=
  Tree.checkToFrom_split_eq box12132_7_gram0_run box12132_7_gram0_left_eq box12132_7_gram0_right_eq box12132_7_gram1_checked box12132_7_gram20_checked

def box12132_7 : CoherenceTree 12 := .box box12132_7_gram0

theorem box12132_7_checked : box12132_7.withAngles row12132Pattern row12132Orientation.signs row12132Cuts
    (fun _ _ => false) (206373934487043, 206743370393976) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12132Pattern) (s := row12132Orientation.signs) (cuts := row12132Cuts)
    (finish := (fun _ _ => false)) (b := (206373934487043, 206743370393976)) (t := box12132_7_gram0)
    box12132_7_start_eq box12132_7_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
