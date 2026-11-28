module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5674Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5674Box13.Bounds

/-! # Gram checks for row 5674 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box5674_13_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_13_gram2_right.bind (run row5674Orientation.signs 8 0x3210b2939362b9322130321021303296b293))).map Grid.toRows)
private def box5674_13_gram38_run0 : Option (Grid 12) := box5674_13_gram38_run0Rows.map Grid.ofRows
private theorem box5674_13_gram38_run0_eq : (box5674_13_gram2_right.bind (run row5674Orientation.signs 8 0x3210b2939362b9322130321021303296b293)) = box5674_13_gram38_run0 := by decide +kernel

private def box5674_13_gram38_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_13_gram38_run0.bind (run row5674Orientation.signs 1 0x3210))).map Grid.toRows)
private def box5674_13_gram38_run8 : Option (Grid 12) := box5674_13_gram38_run8Rows.map Grid.ofRows
private theorem box5674_13_gram38_run8_eq : (box5674_13_gram38_run0.bind (run row5674Orientation.signs 1 0x3210)) = box5674_13_gram38_run8 := by decide +kernel

private theorem box5674_13_gram38_run : box5674_13_gram2_right.bind (run row5674Orientation.signs 9 0x3210b2939362b9322130321021303296b293) = box5674_13_gram38_run8 :=
  run_from_eq row5674Orientation.signs 8 1 0x3210b2939362b9322130321021303296b293 box5674_13_gram38_run0_eq (box5674_13_gram38_run8_eq)

private def box5674_13_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_13_gram38_run8 0 0 7 9 (-163640562402262) false).map Grid.toRows)
private def box5674_13_gram38_left : Option (Grid 12) := box5674_13_gram38_leftRows.map Grid.ofRows
private theorem box5674_13_gram38_left_eq : splitChild? row5674Orientation.signs box5674_13_gram38_run8 0 0 7 9 (-163640562402262) false = box5674_13_gram38_left := by decide +kernel

private def box5674_13_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_13_gram38_run8 0 0 7 9 (-163640562402262) true).map Grid.toRows)
private def box5674_13_gram38_right : Option (Grid 12) := box5674_13_gram38_rightRows.map Grid.ofRows
private theorem box5674_13_gram38_right_eq : splitChild? row5674Orientation.signs box5674_13_gram38_run8 0 0 7 9 (-163640562402262) true = box5674_13_gram38_right := by decide +kernel

private def box5674_13_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_13_gram38_left.bind (run row5674Orientation.signs 8 0x321021b63296b184819292b682b6b98698748673749898a7b49783977693))).map Grid.toRows)
private def box5674_13_gram39_run0 : Option (Grid 12) := box5674_13_gram39_run0Rows.map Grid.ofRows
private theorem box5674_13_gram39_run0_eq : (box5674_13_gram38_left.bind (run row5674Orientation.signs 8 0x321021b63296b184819292b682b6b98698748673749898a7b49783977693)) = box5674_13_gram39_run0 := by decide +kernel

private def box5674_13_gram39_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_13_gram39_run0.bind (run row5674Orientation.signs 7 0x321021b63296b184819292b682b6))).map Grid.toRows)
private def box5674_13_gram39_run8 : Option (Grid 12) := box5674_13_gram39_run8Rows.map Grid.ofRows
private theorem box5674_13_gram39_run8_eq : (box5674_13_gram39_run0.bind (run row5674Orientation.signs 7 0x321021b63296b184819292b682b6)) = box5674_13_gram39_run8 := by decide +kernel

private theorem box5674_13_gram39_run : box5674_13_gram38_left.bind (run row5674Orientation.signs 15 0x321021b63296b184819292b682b6b98698748673749898a7b49783977693) = box5674_13_gram39_run8 :=
  run_from_eq row5674Orientation.signs 8 7 0x321021b63296b184819292b682b6b98698748673749898a7b49783977693 box5674_13_gram39_run0_eq (box5674_13_gram39_run8_eq)

def box5674_13_gram39 : Tree 12 := .close 15 0x321021b63296b184819292b682b6b98698748673749898a7b49783977693
private theorem box5674_13_gram39_checked : box5674_13_gram39.checkToFrom row5674Orientation.signs (fun _ => false) box5674_13_gram38_left = true :=
  Tree.checkToFrom_close_eq box5674_13_gram39_run (by decide +kernel)

private def box5674_13_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_13_gram38_right.bind (run row5674Orientation.signs 2 0x53a7a397))).map Grid.toRows)
private def box5674_13_gram40_run0 : Option (Grid 12) := box5674_13_gram40_run0Rows.map Grid.ofRows
private theorem box5674_13_gram40_run0_eq : (box5674_13_gram38_right.bind (run row5674Orientation.signs 2 0x53a7a397)) = box5674_13_gram40_run0 := by decide +kernel

private theorem box5674_13_gram40_run : box5674_13_gram38_right.bind (run row5674Orientation.signs 2 0x53a7a397) = box5674_13_gram40_run0 :=
  box5674_13_gram40_run0_eq

private def box5674_13_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_13_gram40_run0 0 0 1 9 (70131484118791) false).map Grid.toRows)
private def box5674_13_gram40_left : Option (Grid 12) := box5674_13_gram40_leftRows.map Grid.ofRows
private theorem box5674_13_gram40_left_eq : splitChild? row5674Orientation.signs box5674_13_gram40_run0 0 0 1 9 (70131484118791) false = box5674_13_gram40_left := by decide +kernel

private def box5674_13_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_13_gram40_run0 0 0 1 9 (70131484118791) true).map Grid.toRows)
private def box5674_13_gram40_right : Option (Grid 12) := box5674_13_gram40_rightRows.map Grid.ofRows
private theorem box5674_13_gram40_right_eq : splitChild? row5674Orientation.signs box5674_13_gram40_run0 0 0 1 9 (70131484118791) true = box5674_13_gram40_right := by decide +kernel

private def box5674_13_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_13_gram40_left.bind (run row5674Orientation.signs 8 0xa295a2b3ba93b932a39795b6b396b293b9329321))).map Grid.toRows)
private def box5674_13_gram41_run0 : Option (Grid 12) := box5674_13_gram41_run0Rows.map Grid.ofRows
private theorem box5674_13_gram41_run0_eq : (box5674_13_gram40_left.bind (run row5674Orientation.signs 8 0xa295a2b3ba93b932a39795b6b396b293b9329321)) = box5674_13_gram41_run0 := by decide +kernel

private def box5674_13_gram41_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_13_gram41_run0.bind (run row5674Orientation.signs 2 0xa295a2b3))).map Grid.toRows)
private def box5674_13_gram41_run8 : Option (Grid 12) := box5674_13_gram41_run8Rows.map Grid.ofRows
private theorem box5674_13_gram41_run8_eq : (box5674_13_gram41_run0.bind (run row5674Orientation.signs 2 0xa295a2b3)) = box5674_13_gram41_run8 := by decide +kernel

private theorem box5674_13_gram41_run : box5674_13_gram40_left.bind (run row5674Orientation.signs 10 0xa295a2b3ba93b932a39795b6b396b293b9329321) = box5674_13_gram41_run8 :=
  run_from_eq row5674Orientation.signs 8 2 0xa295a2b3ba93b932a39795b6b396b293b9329321 box5674_13_gram41_run0_eq (box5674_13_gram41_run8_eq)

private def box5674_13_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_13_gram41_run8 0 0 7 9 (-140980850685607) false).map Grid.toRows)
private def box5674_13_gram41_left : Option (Grid 12) := box5674_13_gram41_leftRows.map Grid.ofRows
private theorem box5674_13_gram41_left_eq : splitChild? row5674Orientation.signs box5674_13_gram41_run8 0 0 7 9 (-140980850685607) false = box5674_13_gram41_left := by decide +kernel

private def box5674_13_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_13_gram41_run8 0 0 7 9 (-140980850685607) true).map Grid.toRows)
private def box5674_13_gram41_right : Option (Grid 12) := box5674_13_gram41_rightRows.map Grid.ofRows
private theorem box5674_13_gram41_right_eq : splitChild? row5674Orientation.signs box5674_13_gram41_run8 0 0 7 9 (-140980850685607) true = box5674_13_gram41_right := by decide +kernel

private def box5674_13_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_13_gram41_left.bind (run row5674Orientation.signs 2 0xba32a397))).map Grid.toRows)
private def box5674_13_gram42_run0 : Option (Grid 12) := box5674_13_gram42_run0Rows.map Grid.ofRows
private theorem box5674_13_gram42_run0_eq : (box5674_13_gram41_left.bind (run row5674Orientation.signs 2 0xba32a397)) = box5674_13_gram42_run0 := by decide +kernel

private theorem box5674_13_gram42_run : box5674_13_gram41_left.bind (run row5674Orientation.signs 2 0xba32a397) = box5674_13_gram42_run0 :=
  box5674_13_gram42_run0_eq

def box5674_13_gram42 : Tree 12 := .close 2 0xba32a397
private theorem box5674_13_gram42_checked : box5674_13_gram42.checkToFrom row5674Orientation.signs (fun _ => false) box5674_13_gram41_left = true :=
  Tree.checkToFrom_close_eq box5674_13_gram42_run (by decide +kernel)

private def box5674_13_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_13_gram41_right.bind (run row5674Orientation.signs 8 0xba323296b2a592a5a2b3b2a3ba93b3a2a397))).map Grid.toRows)
private def box5674_13_gram43_run0 : Option (Grid 12) := box5674_13_gram43_run0Rows.map Grid.ofRows
private theorem box5674_13_gram43_run0_eq : (box5674_13_gram41_right.bind (run row5674Orientation.signs 8 0xba323296b2a592a5a2b3b2a3ba93b3a2a397)) = box5674_13_gram43_run0 := by decide +kernel

private def box5674_13_gram43_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_13_gram43_run0.bind (run row5674Orientation.signs 1 0xba32))).map Grid.toRows)
private def box5674_13_gram43_run8 : Option (Grid 12) := box5674_13_gram43_run8Rows.map Grid.ofRows
private theorem box5674_13_gram43_run8_eq : (box5674_13_gram43_run0.bind (run row5674Orientation.signs 1 0xba32)) = box5674_13_gram43_run8 := by decide +kernel

private theorem box5674_13_gram43_run : box5674_13_gram41_right.bind (run row5674Orientation.signs 9 0xba323296b2a592a5a2b3b2a3ba93b3a2a397) = box5674_13_gram43_run8 :=
  run_from_eq row5674Orientation.signs 8 1 0xba323296b2a592a5a2b3b2a3ba93b3a2a397 box5674_13_gram43_run0_eq (box5674_13_gram43_run8_eq)

def box5674_13_gram43 : Tree 12 := .close 9 0xba323296b2a592a5a2b3b2a3ba93b3a2a397
private theorem box5674_13_gram43_checked : box5674_13_gram43.checkToFrom row5674Orientation.signs (fun _ => false) box5674_13_gram41_right = true :=
  Tree.checkToFrom_close_eq box5674_13_gram43_run (by decide +kernel)

def box5674_13_gram41 : Tree 12 := .split 10 0xa295a2b3ba93b932a39795b6b396b293b9329321 7 9 (-140980850685607) box5674_13_gram42 box5674_13_gram43
private theorem box5674_13_gram41_checked : box5674_13_gram41.checkToFrom row5674Orientation.signs (fun _ => false) box5674_13_gram40_left = true :=
  Tree.checkToFrom_split_eq box5674_13_gram41_run box5674_13_gram41_left_eq box5674_13_gram41_right_eq box5674_13_gram42_checked box5674_13_gram43_checked

private theorem box5674_13_gram44_run : box5674_13_gram40_right.bind (run row5674Orientation.signs 0 0x0) = box5674_13_gram40_right :=
  run_from_zero row5674Orientation.signs 0 box5674_13_gram40_right

private def box5674_13_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_13_gram40_right 0 0 3 9 (-98232667013803) false).map Grid.toRows)
private def box5674_13_gram44_left : Option (Grid 12) := box5674_13_gram44_leftRows.map Grid.ofRows
private theorem box5674_13_gram44_left_eq : splitChild? row5674Orientation.signs box5674_13_gram40_right 0 0 3 9 (-98232667013803) false = box5674_13_gram44_left := by decide +kernel

private def box5674_13_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_13_gram40_right 0 0 3 9 (-98232667013803) true).map Grid.toRows)
private def box5674_13_gram44_right : Option (Grid 12) := box5674_13_gram44_rightRows.map Grid.ofRows
private theorem box5674_13_gram44_right_eq : splitChild? row5674Orientation.signs box5674_13_gram40_right 0 0 3 9 (-98232667013803) true = box5674_13_gram44_right := by decide +kernel

private def box5674_13_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_13_gram44_left.bind (run row5674Orientation.signs 8 0xa295a2b3ba93b932a39795b6b396b293b932))).map Grid.toRows)
private def box5674_13_gram45_run0 : Option (Grid 12) := box5674_13_gram45_run0Rows.map Grid.ofRows
private theorem box5674_13_gram45_run0_eq : (box5674_13_gram44_left.bind (run row5674Orientation.signs 8 0xa295a2b3ba93b932a39795b6b396b293b932)) = box5674_13_gram45_run0 := by decide +kernel

private def box5674_13_gram45_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_13_gram45_run0.bind (run row5674Orientation.signs 1 0xa295))).map Grid.toRows)
private def box5674_13_gram45_run8 : Option (Grid 12) := box5674_13_gram45_run8Rows.map Grid.ofRows
private theorem box5674_13_gram45_run8_eq : (box5674_13_gram45_run0.bind (run row5674Orientation.signs 1 0xa295)) = box5674_13_gram45_run8 := by decide +kernel

private theorem box5674_13_gram45_run : box5674_13_gram44_left.bind (run row5674Orientation.signs 9 0xa295a2b3ba93b932a39795b6b396b293b932) = box5674_13_gram45_run8 :=
  run_from_eq row5674Orientation.signs 8 1 0xa295a2b3ba93b932a39795b6b396b293b932 box5674_13_gram45_run0_eq (box5674_13_gram45_run8_eq)

private def box5674_13_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_13_gram45_run8 0 0 7 9 (-140980850685607) false).map Grid.toRows)
private def box5674_13_gram45_left : Option (Grid 12) := box5674_13_gram45_leftRows.map Grid.ofRows
private theorem box5674_13_gram45_left_eq : splitChild? row5674Orientation.signs box5674_13_gram45_run8 0 0 7 9 (-140980850685607) false = box5674_13_gram45_left := by decide +kernel

private def box5674_13_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_13_gram45_run8 0 0 7 9 (-140980850685607) true).map Grid.toRows)
private def box5674_13_gram45_right : Option (Grid 12) := box5674_13_gram45_rightRows.map Grid.ofRows
private theorem box5674_13_gram45_right_eq : splitChild? row5674Orientation.signs box5674_13_gram45_run8 0 0 7 9 (-140980850685607) true = box5674_13_gram45_right := by decide +kernel

private def box5674_13_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_13_gram45_left.bind (run row5674Orientation.signs 2 0xba32a397))).map Grid.toRows)
private def box5674_13_gram46_run0 : Option (Grid 12) := box5674_13_gram46_run0Rows.map Grid.ofRows
private theorem box5674_13_gram46_run0_eq : (box5674_13_gram45_left.bind (run row5674Orientation.signs 2 0xba32a397)) = box5674_13_gram46_run0 := by decide +kernel

private theorem box5674_13_gram46_run : box5674_13_gram45_left.bind (run row5674Orientation.signs 2 0xba32a397) = box5674_13_gram46_run0 :=
  box5674_13_gram46_run0_eq

def box5674_13_gram46 : Tree 12 := .close 2 0xba32a397
private theorem box5674_13_gram46_checked : box5674_13_gram46.checkToFrom row5674Orientation.signs (fun _ => false) box5674_13_gram45_left = true :=
  Tree.checkToFrom_close_eq box5674_13_gram46_run (by decide +kernel)

private def box5674_13_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_13_gram45_right.bind (run row5674Orientation.signs 8 0xba323296b2a592a5a2b3b2a3ba93b3a2a397))).map Grid.toRows)
private def box5674_13_gram47_run0 : Option (Grid 12) := box5674_13_gram47_run0Rows.map Grid.ofRows
private theorem box5674_13_gram47_run0_eq : (box5674_13_gram45_right.bind (run row5674Orientation.signs 8 0xba323296b2a592a5a2b3b2a3ba93b3a2a397)) = box5674_13_gram47_run0 := by decide +kernel

private def box5674_13_gram47_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_13_gram47_run0.bind (run row5674Orientation.signs 1 0xba32))).map Grid.toRows)
private def box5674_13_gram47_run8 : Option (Grid 12) := box5674_13_gram47_run8Rows.map Grid.ofRows
private theorem box5674_13_gram47_run8_eq : (box5674_13_gram47_run0.bind (run row5674Orientation.signs 1 0xba32)) = box5674_13_gram47_run8 := by decide +kernel

private theorem box5674_13_gram47_run : box5674_13_gram45_right.bind (run row5674Orientation.signs 9 0xba323296b2a592a5a2b3b2a3ba93b3a2a397) = box5674_13_gram47_run8 :=
  run_from_eq row5674Orientation.signs 8 1 0xba323296b2a592a5a2b3b2a3ba93b3a2a397 box5674_13_gram47_run0_eq (box5674_13_gram47_run8_eq)

def box5674_13_gram47 : Tree 12 := .close 9 0xba323296b2a592a5a2b3b2a3ba93b3a2a397
private theorem box5674_13_gram47_checked : box5674_13_gram47.checkToFrom row5674Orientation.signs (fun _ => false) box5674_13_gram45_right = true :=
  Tree.checkToFrom_close_eq box5674_13_gram47_run (by decide +kernel)

def box5674_13_gram45 : Tree 12 := .split 9 0xa295a2b3ba93b932a39795b6b396b293b932 7 9 (-140980850685607) box5674_13_gram46 box5674_13_gram47
private theorem box5674_13_gram45_checked : box5674_13_gram45.checkToFrom row5674Orientation.signs (fun _ => false) box5674_13_gram44_left = true :=
  Tree.checkToFrom_split_eq box5674_13_gram45_run box5674_13_gram45_left_eq box5674_13_gram45_right_eq box5674_13_gram46_checked box5674_13_gram47_checked

private def box5674_13_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_13_gram44_right.bind (run row5674Orientation.signs 8 0xba32a3973296a29595b3ba939263b932))).map Grid.toRows)
private def box5674_13_gram48_run0 : Option (Grid 12) := box5674_13_gram48_run0Rows.map Grid.ofRows
private theorem box5674_13_gram48_run0_eq : (box5674_13_gram44_right.bind (run row5674Orientation.signs 8 0xba32a3973296a29595b3ba939263b932)) = box5674_13_gram48_run0 := by decide +kernel

private theorem box5674_13_gram48_run : box5674_13_gram44_right.bind (run row5674Orientation.signs 8 0xba32a3973296a29595b3ba939263b932) = box5674_13_gram48_run0 :=
  box5674_13_gram48_run0_eq

def box5674_13_gram48 : Tree 12 := .close 8 0xba32a3973296a29595b3ba939263b932
private theorem box5674_13_gram48_checked : box5674_13_gram48.checkToFrom row5674Orientation.signs (fun _ => false) box5674_13_gram44_right = true :=
  Tree.checkToFrom_close_eq box5674_13_gram48_run (by decide +kernel)

def box5674_13_gram44 : Tree 12 := .split 0 0x0 3 9 (-98232667013803) box5674_13_gram45 box5674_13_gram48
private theorem box5674_13_gram44_checked : box5674_13_gram44.checkToFrom row5674Orientation.signs (fun _ => false) box5674_13_gram40_right = true :=
  Tree.checkToFrom_split_eq box5674_13_gram44_run box5674_13_gram44_left_eq box5674_13_gram44_right_eq box5674_13_gram45_checked box5674_13_gram48_checked

def box5674_13_gram40 : Tree 12 := .split 2 0x53a7a397 1 9 (70131484118791) box5674_13_gram41 box5674_13_gram44
private theorem box5674_13_gram40_checked : box5674_13_gram40.checkToFrom row5674Orientation.signs (fun _ => false) box5674_13_gram38_right = true :=
  Tree.checkToFrom_split_eq box5674_13_gram40_run box5674_13_gram40_left_eq box5674_13_gram40_right_eq box5674_13_gram41_checked box5674_13_gram44_checked

def box5674_13_gram38 : Tree 12 := .split 9 0x3210b2939362b9322130321021303296b293 7 9 (-163640562402262) box5674_13_gram39 box5674_13_gram40
theorem box5674_13_gram38_checked : box5674_13_gram38.checkToFrom row5674Orientation.signs (fun _ => false) box5674_13_gram2_right = true :=
  Tree.checkToFrom_split_eq box5674_13_gram38_run box5674_13_gram38_left_eq box5674_13_gram38_right_eq box5674_13_gram39_checked box5674_13_gram40_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
