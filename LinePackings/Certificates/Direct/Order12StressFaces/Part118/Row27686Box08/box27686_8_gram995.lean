module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box08.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box08.Bounds

/-! # Gram checks for row 27686 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_8_gram995_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram994_left.bind (run row27686Orientation.signs 9 0x213032102130a2733210213075a132718731))).map Grid.toRows)
private def box27686_8_gram995_run0 : Option (Grid 12) := box27686_8_gram995_run0Rows.map Grid.ofRows
private theorem box27686_8_gram995_run0_eq : (box27686_8_gram994_left.bind (run row27686Orientation.signs 9 0x213032102130a2733210213075a132718731)) = box27686_8_gram995_run0 := by decide +kernel

private theorem box27686_8_gram995_run : box27686_8_gram994_left.bind (run row27686Orientation.signs 9 0x213032102130a2733210213075a132718731) = box27686_8_gram995_run0 :=
  box27686_8_gram995_run0_eq

private def box27686_8_gram995_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram995_run0 0 0 3 7 (133155045552677) false).map Grid.toRows)
private def box27686_8_gram995_left : Option (Grid 12) := box27686_8_gram995_leftRows.map Grid.ofRows
private theorem box27686_8_gram995_left_eq : splitChild? row27686Orientation.signs box27686_8_gram995_run0 0 0 3 7 (133155045552677) false = box27686_8_gram995_left := by decide +kernel

private def box27686_8_gram995_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram995_run0 0 0 3 7 (133155045552677) true).map Grid.toRows)
private def box27686_8_gram995_right : Option (Grid 12) := box27686_8_gram995_rightRows.map Grid.ofRows
private theorem box27686_8_gram995_right_eq : splitChild? row27686Orientation.signs box27686_8_gram995_run0 0 0 3 7 (133155045552677) true = box27686_8_gram995_right := by decide +kernel

private def box27686_8_gram996_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram995_left.bind (run row27686Orientation.signs 2 0x82737031))).map Grid.toRows)
private def box27686_8_gram996_run0 : Option (Grid 12) := box27686_8_gram996_run0Rows.map Grid.ofRows
private theorem box27686_8_gram996_run0_eq : (box27686_8_gram995_left.bind (run row27686Orientation.signs 2 0x82737031)) = box27686_8_gram996_run0 := by decide +kernel

private theorem box27686_8_gram996_run : box27686_8_gram995_left.bind (run row27686Orientation.signs 2 0x82737031) = box27686_8_gram996_run0 :=
  box27686_8_gram996_run0_eq

private def box27686_8_gram996_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram996_run0 0 0 1 10 (88234466724835) false).map Grid.toRows)
private def box27686_8_gram996_left : Option (Grid 12) := box27686_8_gram996_leftRows.map Grid.ofRows
private theorem box27686_8_gram996_left_eq : splitChild? row27686Orientation.signs box27686_8_gram996_run0 0 0 1 10 (88234466724835) false = box27686_8_gram996_left := by decide +kernel

private def box27686_8_gram996_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram996_run0 0 0 1 10 (88234466724835) true).map Grid.toRows)
private def box27686_8_gram996_right : Option (Grid 12) := box27686_8_gram996_rightRows.map Grid.ofRows
private theorem box27686_8_gram996_right_eq : splitChild? row27686Orientation.signs box27686_8_gram996_run0 0 0 1 10 (88234466724835) true = box27686_8_gram996_right := by decide +kernel

private def box27686_8_gram997_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram996_left.bind (run row27686Orientation.signs 13 0x81748493817387a14371983071a884a7807387a282a1a471a271))).map Grid.toRows)
private def box27686_8_gram997_run0 : Option (Grid 12) := box27686_8_gram997_run0Rows.map Grid.ofRows
private theorem box27686_8_gram997_run0_eq : (box27686_8_gram996_left.bind (run row27686Orientation.signs 13 0x81748493817387a14371983071a884a7807387a282a1a471a271)) = box27686_8_gram997_run0 := by decide +kernel

private theorem box27686_8_gram997_run : box27686_8_gram996_left.bind (run row27686Orientation.signs 13 0x81748493817387a14371983071a884a7807387a282a1a471a271) = box27686_8_gram997_run0 :=
  box27686_8_gram997_run0_eq

def box27686_8_gram997 : Tree 12 := .close 13 0x81748493817387a14371983071a884a7807387a282a1a471a271
private theorem box27686_8_gram997_checked : box27686_8_gram997.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram996_left = true :=
  Tree.checkToFrom_close_eq box27686_8_gram997_run (by decide +kernel)

private def box27686_8_gram998_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram996_right.bind (run row27686Orientation.signs 17 0x87a187317184817481738490983084a7807387a17051507387a275a182a1a471a271))).map Grid.toRows)
private def box27686_8_gram998_run0 : Option (Grid 12) := box27686_8_gram998_run0Rows.map Grid.ofRows
private theorem box27686_8_gram998_run0_eq : (box27686_8_gram996_right.bind (run row27686Orientation.signs 17 0x87a187317184817481738490983084a7807387a17051507387a275a182a1a471a271)) = box27686_8_gram998_run0 := by decide +kernel

private theorem box27686_8_gram998_run : box27686_8_gram996_right.bind (run row27686Orientation.signs 17 0x87a187317184817481738490983084a7807387a17051507387a275a182a1a471a271) = box27686_8_gram998_run0 :=
  box27686_8_gram998_run0_eq

def box27686_8_gram998 : Tree 12 := .close 17 0x87a187317184817481738490983084a7807387a17051507387a275a182a1a471a271
private theorem box27686_8_gram998_checked : box27686_8_gram998.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram996_right = true :=
  Tree.checkToFrom_close_eq box27686_8_gram998_run (by decide +kernel)

def box27686_8_gram996 : Tree 12 := .split 2 0x82737031 1 10 (88234466724835) box27686_8_gram997 box27686_8_gram998
private theorem box27686_8_gram996_checked : box27686_8_gram996.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram995_left = true :=
  Tree.checkToFrom_split_eq box27686_8_gram996_run box27686_8_gram996_left_eq box27686_8_gram996_right_eq box27686_8_gram997_checked box27686_8_gram998_checked

private def box27686_8_gram999_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram995_right.bind (run row27686Orientation.signs 11 0x51a7a18787a571a5a1758573713287a1327187317531))).map Grid.toRows)
private def box27686_8_gram999_run0 : Option (Grid 12) := box27686_8_gram999_run0Rows.map Grid.ofRows
private theorem box27686_8_gram999_run0_eq : (box27686_8_gram995_right.bind (run row27686Orientation.signs 11 0x51a7a18787a571a5a1758573713287a1327187317531)) = box27686_8_gram999_run0 := by decide +kernel

private theorem box27686_8_gram999_run : box27686_8_gram995_right.bind (run row27686Orientation.signs 11 0x51a7a18787a571a5a1758573713287a1327187317531) = box27686_8_gram999_run0 :=
  box27686_8_gram999_run0_eq

def box27686_8_gram999 : Tree 12 := .close 11 0x51a7a18787a571a5a1758573713287a1327187317531
private theorem box27686_8_gram999_checked : box27686_8_gram999.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram995_right = true :=
  Tree.checkToFrom_close_eq box27686_8_gram999_run (by decide +kernel)

def box27686_8_gram995 : Tree 12 := .split 9 0x213032102130a2733210213075a132718731 3 7 (133155045552677) box27686_8_gram996 box27686_8_gram999
theorem box27686_8_gram995_checked : box27686_8_gram995.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram994_left = true :=
  Tree.checkToFrom_split_eq box27686_8_gram995_run box27686_8_gram995_left_eq box27686_8_gram995_right_eq box27686_8_gram996_checked box27686_8_gram999_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
