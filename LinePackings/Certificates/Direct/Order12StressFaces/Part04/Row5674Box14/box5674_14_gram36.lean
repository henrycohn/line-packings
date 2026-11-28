module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5674Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5674Box14.Bounds

/-! # Gram checks for row 5674 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box5674_14_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram2_right.bind (run row5674Orientation.signs 8 0x3210b293936221303210b9322130321021303296))).map Grid.toRows)
private def box5674_14_gram36_run0 : Option (Grid 12) := box5674_14_gram36_run0Rows.map Grid.ofRows
private theorem box5674_14_gram36_run0_eq : (box5674_14_gram2_right.bind (run row5674Orientation.signs 8 0x3210b293936221303210b9322130321021303296)) = box5674_14_gram36_run0 := by decide +kernel

private def box5674_14_gram36_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram36_run0.bind (run row5674Orientation.signs 2 0x3210b293))).map Grid.toRows)
private def box5674_14_gram36_run8 : Option (Grid 12) := box5674_14_gram36_run8Rows.map Grid.ofRows
private theorem box5674_14_gram36_run8_eq : (box5674_14_gram36_run0.bind (run row5674Orientation.signs 2 0x3210b293)) = box5674_14_gram36_run8 := by decide +kernel

private theorem box5674_14_gram36_run : box5674_14_gram2_right.bind (run row5674Orientation.signs 10 0x3210b293936221303210b9322130321021303296) = box5674_14_gram36_run8 :=
  run_from_eq row5674Orientation.signs 8 2 0x3210b293936221303210b9322130321021303296 box5674_14_gram36_run0_eq (box5674_14_gram36_run8_eq)

private def box5674_14_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_14_gram36_run8 0 0 7 9 (-164191656871557) false).map Grid.toRows)
private def box5674_14_gram36_left : Option (Grid 12) := box5674_14_gram36_leftRows.map Grid.ofRows
private theorem box5674_14_gram36_left_eq : splitChild? row5674Orientation.signs box5674_14_gram36_run8 0 0 7 9 (-164191656871557) false = box5674_14_gram36_left := by decide +kernel

private def box5674_14_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_14_gram36_run8 0 0 7 9 (-164191656871557) true).map Grid.toRows)
private def box5674_14_gram36_right : Option (Grid 12) := box5674_14_gram36_rightRows.map Grid.ofRows
private theorem box5674_14_gram36_right_eq : splitChild? row5674Orientation.signs box5674_14_gram36_run8 0 0 7 9 (-164191656871557) true = box5674_14_gram36_right := by decide +kernel

private def box5674_14_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram36_left.bind (run row5674Orientation.signs 8 0x321021b63296b18492b6b986819498748673749898a7b49783977693))).map Grid.toRows)
private def box5674_14_gram37_run0 : Option (Grid 12) := box5674_14_gram37_run0Rows.map Grid.ofRows
private theorem box5674_14_gram37_run0_eq : (box5674_14_gram36_left.bind (run row5674Orientation.signs 8 0x321021b63296b18492b6b986819498748673749898a7b49783977693)) = box5674_14_gram37_run0 := by decide +kernel

private def box5674_14_gram37_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram37_run0.bind (run row5674Orientation.signs 6 0x321021b63296b18492b6b986))).map Grid.toRows)
private def box5674_14_gram37_run8 : Option (Grid 12) := box5674_14_gram37_run8Rows.map Grid.ofRows
private theorem box5674_14_gram37_run8_eq : (box5674_14_gram37_run0.bind (run row5674Orientation.signs 6 0x321021b63296b18492b6b986)) = box5674_14_gram37_run8 := by decide +kernel

private theorem box5674_14_gram37_run : box5674_14_gram36_left.bind (run row5674Orientation.signs 14 0x321021b63296b18492b6b986819498748673749898a7b49783977693) = box5674_14_gram37_run8 :=
  run_from_eq row5674Orientation.signs 8 6 0x321021b63296b18492b6b986819498748673749898a7b49783977693 box5674_14_gram37_run0_eq (box5674_14_gram37_run8_eq)

def box5674_14_gram37 : Tree 12 := .close 14 0x321021b63296b18492b6b986819498748673749898a7b49783977693
private theorem box5674_14_gram37_checked : box5674_14_gram37.checkToFrom row5674Orientation.signs (fun _ => false) box5674_14_gram36_left = true :=
  Tree.checkToFrom_close_eq box5674_14_gram37_run (by decide +kernel)

private def box5674_14_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram36_right.bind (run row5674Orientation.signs 2 0x53a7a397))).map Grid.toRows)
private def box5674_14_gram38_run0 : Option (Grid 12) := box5674_14_gram38_run0Rows.map Grid.ofRows
private theorem box5674_14_gram38_run0_eq : (box5674_14_gram36_right.bind (run row5674Orientation.signs 2 0x53a7a397)) = box5674_14_gram38_run0 := by decide +kernel

private theorem box5674_14_gram38_run : box5674_14_gram36_right.bind (run row5674Orientation.signs 2 0x53a7a397) = box5674_14_gram38_run0 :=
  box5674_14_gram38_run0_eq

private def box5674_14_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_14_gram38_run0 0 0 1 9 (69851712734813) false).map Grid.toRows)
private def box5674_14_gram38_left : Option (Grid 12) := box5674_14_gram38_leftRows.map Grid.ofRows
private theorem box5674_14_gram38_left_eq : splitChild? row5674Orientation.signs box5674_14_gram38_run0 0 0 1 9 (69851712734813) false = box5674_14_gram38_left := by decide +kernel

private def box5674_14_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_14_gram38_run0 0 0 1 9 (69851712734813) true).map Grid.toRows)
private def box5674_14_gram38_right : Option (Grid 12) := box5674_14_gram38_rightRows.map Grid.ofRows
private theorem box5674_14_gram38_right_eq : splitChild? row5674Orientation.signs box5674_14_gram38_run0 0 0 1 9 (69851712734813) true = box5674_14_gram38_right := by decide +kernel

private def box5674_14_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram38_left.bind (run row5674Orientation.signs 8 0xa295a2b3ba93b932a39795b6b396b293b9329321))).map Grid.toRows)
private def box5674_14_gram39_run0 : Option (Grid 12) := box5674_14_gram39_run0Rows.map Grid.ofRows
private theorem box5674_14_gram39_run0_eq : (box5674_14_gram38_left.bind (run row5674Orientation.signs 8 0xa295a2b3ba93b932a39795b6b396b293b9329321)) = box5674_14_gram39_run0 := by decide +kernel

private def box5674_14_gram39_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram39_run0.bind (run row5674Orientation.signs 2 0xa295a2b3))).map Grid.toRows)
private def box5674_14_gram39_run8 : Option (Grid 12) := box5674_14_gram39_run8Rows.map Grid.ofRows
private theorem box5674_14_gram39_run8_eq : (box5674_14_gram39_run0.bind (run row5674Orientation.signs 2 0xa295a2b3)) = box5674_14_gram39_run8 := by decide +kernel

private theorem box5674_14_gram39_run : box5674_14_gram38_left.bind (run row5674Orientation.signs 10 0xa295a2b3ba93b932a39795b6b396b293b9329321) = box5674_14_gram39_run8 :=
  run_from_eq row5674Orientation.signs 8 2 0xa295a2b3ba93b932a39795b6b396b293b9329321 box5674_14_gram39_run0_eq (box5674_14_gram39_run8_eq)

private def box5674_14_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_14_gram39_run8 0 0 7 9 (-141622774436083) false).map Grid.toRows)
private def box5674_14_gram39_left : Option (Grid 12) := box5674_14_gram39_leftRows.map Grid.ofRows
private theorem box5674_14_gram39_left_eq : splitChild? row5674Orientation.signs box5674_14_gram39_run8 0 0 7 9 (-141622774436083) false = box5674_14_gram39_left := by decide +kernel

private def box5674_14_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_14_gram39_run8 0 0 7 9 (-141622774436083) true).map Grid.toRows)
private def box5674_14_gram39_right : Option (Grid 12) := box5674_14_gram39_rightRows.map Grid.ofRows
private theorem box5674_14_gram39_right_eq : splitChild? row5674Orientation.signs box5674_14_gram39_run8 0 0 7 9 (-141622774436083) true = box5674_14_gram39_right := by decide +kernel

private def box5674_14_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram39_left.bind (run row5674Orientation.signs 2 0xba32a397))).map Grid.toRows)
private def box5674_14_gram40_run0 : Option (Grid 12) := box5674_14_gram40_run0Rows.map Grid.ofRows
private theorem box5674_14_gram40_run0_eq : (box5674_14_gram39_left.bind (run row5674Orientation.signs 2 0xba32a397)) = box5674_14_gram40_run0 := by decide +kernel

private theorem box5674_14_gram40_run : box5674_14_gram39_left.bind (run row5674Orientation.signs 2 0xba32a397) = box5674_14_gram40_run0 :=
  box5674_14_gram40_run0_eq

def box5674_14_gram40 : Tree 12 := .close 2 0xba32a397
private theorem box5674_14_gram40_checked : box5674_14_gram40.checkToFrom row5674Orientation.signs (fun _ => false) box5674_14_gram39_left = true :=
  Tree.checkToFrom_close_eq box5674_14_gram40_run (by decide +kernel)

private def box5674_14_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram39_right.bind (run row5674Orientation.signs 8 0xba323296b2a592a5a2b3b2a3ba93b3a2a397))).map Grid.toRows)
private def box5674_14_gram41_run0 : Option (Grid 12) := box5674_14_gram41_run0Rows.map Grid.ofRows
private theorem box5674_14_gram41_run0_eq : (box5674_14_gram39_right.bind (run row5674Orientation.signs 8 0xba323296b2a592a5a2b3b2a3ba93b3a2a397)) = box5674_14_gram41_run0 := by decide +kernel

private def box5674_14_gram41_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram41_run0.bind (run row5674Orientation.signs 1 0xba32))).map Grid.toRows)
private def box5674_14_gram41_run8 : Option (Grid 12) := box5674_14_gram41_run8Rows.map Grid.ofRows
private theorem box5674_14_gram41_run8_eq : (box5674_14_gram41_run0.bind (run row5674Orientation.signs 1 0xba32)) = box5674_14_gram41_run8 := by decide +kernel

private theorem box5674_14_gram41_run : box5674_14_gram39_right.bind (run row5674Orientation.signs 9 0xba323296b2a592a5a2b3b2a3ba93b3a2a397) = box5674_14_gram41_run8 :=
  run_from_eq row5674Orientation.signs 8 1 0xba323296b2a592a5a2b3b2a3ba93b3a2a397 box5674_14_gram41_run0_eq (box5674_14_gram41_run8_eq)

def box5674_14_gram41 : Tree 12 := .close 9 0xba323296b2a592a5a2b3b2a3ba93b3a2a397
private theorem box5674_14_gram41_checked : box5674_14_gram41.checkToFrom row5674Orientation.signs (fun _ => false) box5674_14_gram39_right = true :=
  Tree.checkToFrom_close_eq box5674_14_gram41_run (by decide +kernel)

def box5674_14_gram39 : Tree 12 := .split 10 0xa295a2b3ba93b932a39795b6b396b293b9329321 7 9 (-141622774436083) box5674_14_gram40 box5674_14_gram41
private theorem box5674_14_gram39_checked : box5674_14_gram39.checkToFrom row5674Orientation.signs (fun _ => false) box5674_14_gram38_left = true :=
  Tree.checkToFrom_split_eq box5674_14_gram39_run box5674_14_gram39_left_eq box5674_14_gram39_right_eq box5674_14_gram40_checked box5674_14_gram41_checked

private theorem box5674_14_gram42_run : box5674_14_gram38_right.bind (run row5674Orientation.signs 0 0x0) = box5674_14_gram38_right :=
  run_from_zero row5674Orientation.signs 0 box5674_14_gram38_right

private def box5674_14_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_14_gram38_right 0 0 3 9 (-98710370438704) false).map Grid.toRows)
private def box5674_14_gram42_left : Option (Grid 12) := box5674_14_gram42_leftRows.map Grid.ofRows
private theorem box5674_14_gram42_left_eq : splitChild? row5674Orientation.signs box5674_14_gram38_right 0 0 3 9 (-98710370438704) false = box5674_14_gram42_left := by decide +kernel

private def box5674_14_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_14_gram38_right 0 0 3 9 (-98710370438704) true).map Grid.toRows)
private def box5674_14_gram42_right : Option (Grid 12) := box5674_14_gram42_rightRows.map Grid.ofRows
private theorem box5674_14_gram42_right_eq : splitChild? row5674Orientation.signs box5674_14_gram38_right 0 0 3 9 (-98710370438704) true = box5674_14_gram42_right := by decide +kernel

private def box5674_14_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram42_left.bind (run row5674Orientation.signs 8 0xa295a2b3ba93b932a39795b6b396b293b932))).map Grid.toRows)
private def box5674_14_gram43_run0 : Option (Grid 12) := box5674_14_gram43_run0Rows.map Grid.ofRows
private theorem box5674_14_gram43_run0_eq : (box5674_14_gram42_left.bind (run row5674Orientation.signs 8 0xa295a2b3ba93b932a39795b6b396b293b932)) = box5674_14_gram43_run0 := by decide +kernel

private def box5674_14_gram43_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram43_run0.bind (run row5674Orientation.signs 1 0xa295))).map Grid.toRows)
private def box5674_14_gram43_run8 : Option (Grid 12) := box5674_14_gram43_run8Rows.map Grid.ofRows
private theorem box5674_14_gram43_run8_eq : (box5674_14_gram43_run0.bind (run row5674Orientation.signs 1 0xa295)) = box5674_14_gram43_run8 := by decide +kernel

private theorem box5674_14_gram43_run : box5674_14_gram42_left.bind (run row5674Orientation.signs 9 0xa295a2b3ba93b932a39795b6b396b293b932) = box5674_14_gram43_run8 :=
  run_from_eq row5674Orientation.signs 8 1 0xa295a2b3ba93b932a39795b6b396b293b932 box5674_14_gram43_run0_eq (box5674_14_gram43_run8_eq)

private def box5674_14_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_14_gram43_run8 0 0 7 9 (-141622774436083) false).map Grid.toRows)
private def box5674_14_gram43_left : Option (Grid 12) := box5674_14_gram43_leftRows.map Grid.ofRows
private theorem box5674_14_gram43_left_eq : splitChild? row5674Orientation.signs box5674_14_gram43_run8 0 0 7 9 (-141622774436083) false = box5674_14_gram43_left := by decide +kernel

private def box5674_14_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_14_gram43_run8 0 0 7 9 (-141622774436083) true).map Grid.toRows)
private def box5674_14_gram43_right : Option (Grid 12) := box5674_14_gram43_rightRows.map Grid.ofRows
private theorem box5674_14_gram43_right_eq : splitChild? row5674Orientation.signs box5674_14_gram43_run8 0 0 7 9 (-141622774436083) true = box5674_14_gram43_right := by decide +kernel

private def box5674_14_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram43_left.bind (run row5674Orientation.signs 2 0xba32a397))).map Grid.toRows)
private def box5674_14_gram44_run0 : Option (Grid 12) := box5674_14_gram44_run0Rows.map Grid.ofRows
private theorem box5674_14_gram44_run0_eq : (box5674_14_gram43_left.bind (run row5674Orientation.signs 2 0xba32a397)) = box5674_14_gram44_run0 := by decide +kernel

private theorem box5674_14_gram44_run : box5674_14_gram43_left.bind (run row5674Orientation.signs 2 0xba32a397) = box5674_14_gram44_run0 :=
  box5674_14_gram44_run0_eq

def box5674_14_gram44 : Tree 12 := .close 2 0xba32a397
private theorem box5674_14_gram44_checked : box5674_14_gram44.checkToFrom row5674Orientation.signs (fun _ => false) box5674_14_gram43_left = true :=
  Tree.checkToFrom_close_eq box5674_14_gram44_run (by decide +kernel)

private def box5674_14_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram43_right.bind (run row5674Orientation.signs 8 0xba323296b2a592a5a2b3b2a3ba93b3a2a397))).map Grid.toRows)
private def box5674_14_gram45_run0 : Option (Grid 12) := box5674_14_gram45_run0Rows.map Grid.ofRows
private theorem box5674_14_gram45_run0_eq : (box5674_14_gram43_right.bind (run row5674Orientation.signs 8 0xba323296b2a592a5a2b3b2a3ba93b3a2a397)) = box5674_14_gram45_run0 := by decide +kernel

private def box5674_14_gram45_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram45_run0.bind (run row5674Orientation.signs 1 0xba32))).map Grid.toRows)
private def box5674_14_gram45_run8 : Option (Grid 12) := box5674_14_gram45_run8Rows.map Grid.ofRows
private theorem box5674_14_gram45_run8_eq : (box5674_14_gram45_run0.bind (run row5674Orientation.signs 1 0xba32)) = box5674_14_gram45_run8 := by decide +kernel

private theorem box5674_14_gram45_run : box5674_14_gram43_right.bind (run row5674Orientation.signs 9 0xba323296b2a592a5a2b3b2a3ba93b3a2a397) = box5674_14_gram45_run8 :=
  run_from_eq row5674Orientation.signs 8 1 0xba323296b2a592a5a2b3b2a3ba93b3a2a397 box5674_14_gram45_run0_eq (box5674_14_gram45_run8_eq)

def box5674_14_gram45 : Tree 12 := .close 9 0xba323296b2a592a5a2b3b2a3ba93b3a2a397
private theorem box5674_14_gram45_checked : box5674_14_gram45.checkToFrom row5674Orientation.signs (fun _ => false) box5674_14_gram43_right = true :=
  Tree.checkToFrom_close_eq box5674_14_gram45_run (by decide +kernel)

def box5674_14_gram43 : Tree 12 := .split 9 0xa295a2b3ba93b932a39795b6b396b293b932 7 9 (-141622774436083) box5674_14_gram44 box5674_14_gram45
private theorem box5674_14_gram43_checked : box5674_14_gram43.checkToFrom row5674Orientation.signs (fun _ => false) box5674_14_gram42_left = true :=
  Tree.checkToFrom_split_eq box5674_14_gram43_run box5674_14_gram43_left_eq box5674_14_gram43_right_eq box5674_14_gram44_checked box5674_14_gram45_checked

private def box5674_14_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram42_right.bind (run row5674Orientation.signs 8 0xba32a397b296a29595b3ba939263b932))).map Grid.toRows)
private def box5674_14_gram46_run0 : Option (Grid 12) := box5674_14_gram46_run0Rows.map Grid.ofRows
private theorem box5674_14_gram46_run0_eq : (box5674_14_gram42_right.bind (run row5674Orientation.signs 8 0xba32a397b296a29595b3ba939263b932)) = box5674_14_gram46_run0 := by decide +kernel

private theorem box5674_14_gram46_run : box5674_14_gram42_right.bind (run row5674Orientation.signs 8 0xba32a397b296a29595b3ba939263b932) = box5674_14_gram46_run0 :=
  box5674_14_gram46_run0_eq

def box5674_14_gram46 : Tree 12 := .close 8 0xba32a397b296a29595b3ba939263b932
private theorem box5674_14_gram46_checked : box5674_14_gram46.checkToFrom row5674Orientation.signs (fun _ => false) box5674_14_gram42_right = true :=
  Tree.checkToFrom_close_eq box5674_14_gram46_run (by decide +kernel)

def box5674_14_gram42 : Tree 12 := .split 0 0x0 3 9 (-98710370438704) box5674_14_gram43 box5674_14_gram46
private theorem box5674_14_gram42_checked : box5674_14_gram42.checkToFrom row5674Orientation.signs (fun _ => false) box5674_14_gram38_right = true :=
  Tree.checkToFrom_split_eq box5674_14_gram42_run box5674_14_gram42_left_eq box5674_14_gram42_right_eq box5674_14_gram43_checked box5674_14_gram46_checked

def box5674_14_gram38 : Tree 12 := .split 2 0x53a7a397 1 9 (69851712734813) box5674_14_gram39 box5674_14_gram42
private theorem box5674_14_gram38_checked : box5674_14_gram38.checkToFrom row5674Orientation.signs (fun _ => false) box5674_14_gram36_right = true :=
  Tree.checkToFrom_split_eq box5674_14_gram38_run box5674_14_gram38_left_eq box5674_14_gram38_right_eq box5674_14_gram39_checked box5674_14_gram42_checked

def box5674_14_gram36 : Tree 12 := .split 10 0x3210b293936221303210b9322130321021303296 7 9 (-164191656871557) box5674_14_gram37 box5674_14_gram38
theorem box5674_14_gram36_checked : box5674_14_gram36.checkToFrom row5674Orientation.signs (fun _ => false) box5674_14_gram2_right = true :=
  Tree.checkToFrom_split_eq box5674_14_gram36_run box5674_14_gram36_left_eq box5674_14_gram36_right_eq box5674_14_gram37_checked box5674_14_gram38_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
