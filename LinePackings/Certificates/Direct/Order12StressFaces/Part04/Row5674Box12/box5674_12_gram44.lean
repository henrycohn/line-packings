module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5674Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5674Box12.Bounds

/-! # Gram checks for row 5674 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box5674_12_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_12_gram2_right.bind (run row5674Orientation.signs 8 0x9362b932321021303210b29393212130321021303296))).map Grid.toRows)
private def box5674_12_gram44_run0 : Option (Grid 12) := box5674_12_gram44_run0Rows.map Grid.ofRows
private theorem box5674_12_gram44_run0_eq : (box5674_12_gram2_right.bind (run row5674Orientation.signs 8 0x9362b932321021303210b29393212130321021303296)) = box5674_12_gram44_run0 := by decide +kernel

private def box5674_12_gram44_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_12_gram44_run0.bind (run row5674Orientation.signs 3 0x9362b9323210))).map Grid.toRows)
private def box5674_12_gram44_run8 : Option (Grid 12) := box5674_12_gram44_run8Rows.map Grid.ofRows
private theorem box5674_12_gram44_run8_eq : (box5674_12_gram44_run0.bind (run row5674Orientation.signs 3 0x9362b9323210)) = box5674_12_gram44_run8 := by decide +kernel

private theorem box5674_12_gram44_run : box5674_12_gram2_right.bind (run row5674Orientation.signs 11 0x9362b932321021303210b29393212130321021303296) = box5674_12_gram44_run8 :=
  run_from_eq row5674Orientation.signs 8 3 0x9362b932321021303210b29393212130321021303296 box5674_12_gram44_run0_eq (box5674_12_gram44_run8_eq)

private def box5674_12_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_12_gram44_run8 0 0 7 9 (-163089952817595) false).map Grid.toRows)
private def box5674_12_gram44_left : Option (Grid 12) := box5674_12_gram44_leftRows.map Grid.ofRows
private theorem box5674_12_gram44_left_eq : splitChild? row5674Orientation.signs box5674_12_gram44_run8 0 0 7 9 (-163089952817595) false = box5674_12_gram44_left := by decide +kernel

private def box5674_12_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_12_gram44_run8 0 0 7 9 (-163089952817595) true).map Grid.toRows)
private def box5674_12_gram44_right : Option (Grid 12) := box5674_12_gram44_rightRows.map Grid.ofRows
private theorem box5674_12_gram44_right_eq : splitChild? row5674Orientation.signs box5674_12_gram44_run8 0 0 7 9 (-163089952817595) true = box5674_12_gram44_right := by decide +kernel

private def box5674_12_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_12_gram44_left.bind (run row5674Orientation.signs 8 0x312021b6b184819282b698748673749898a7b497839776939873))).map Grid.toRows)
private def box5674_12_gram45_run0 : Option (Grid 12) := box5674_12_gram45_run0Rows.map Grid.ofRows
private theorem box5674_12_gram45_run0_eq : (box5674_12_gram44_left.bind (run row5674Orientation.signs 8 0x312021b6b184819282b698748673749898a7b497839776939873)) = box5674_12_gram45_run0 := by decide +kernel

private def box5674_12_gram45_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_12_gram45_run0.bind (run row5674Orientation.signs 5 0x312021b6b184819282b6))).map Grid.toRows)
private def box5674_12_gram45_run8 : Option (Grid 12) := box5674_12_gram45_run8Rows.map Grid.ofRows
private theorem box5674_12_gram45_run8_eq : (box5674_12_gram45_run0.bind (run row5674Orientation.signs 5 0x312021b6b184819282b6)) = box5674_12_gram45_run8 := by decide +kernel

private theorem box5674_12_gram45_run : box5674_12_gram44_left.bind (run row5674Orientation.signs 13 0x312021b6b184819282b698748673749898a7b497839776939873) = box5674_12_gram45_run8 :=
  run_from_eq row5674Orientation.signs 8 5 0x312021b6b184819282b698748673749898a7b497839776939873 box5674_12_gram45_run0_eq (box5674_12_gram45_run8_eq)

def box5674_12_gram45 : Tree 12 := .close 13 0x312021b6b184819282b698748673749898a7b497839776939873
private theorem box5674_12_gram45_checked : box5674_12_gram45.checkToFrom row5674Orientation.signs (fun _ => false) box5674_12_gram44_left = true :=
  Tree.checkToFrom_close_eq box5674_12_gram45_run (by decide +kernel)

private def box5674_12_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_12_gram44_right.bind (run row5674Orientation.signs 2 0x53a7a397))).map Grid.toRows)
private def box5674_12_gram46_run0 : Option (Grid 12) := box5674_12_gram46_run0Rows.map Grid.ofRows
private theorem box5674_12_gram46_run0_eq : (box5674_12_gram44_right.bind (run row5674Orientation.signs 2 0x53a7a397)) = box5674_12_gram46_run0 := by decide +kernel

private theorem box5674_12_gram46_run : box5674_12_gram44_right.bind (run row5674Orientation.signs 2 0x53a7a397) = box5674_12_gram46_run0 :=
  box5674_12_gram46_run0_eq

private def box5674_12_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_12_gram46_run0 0 0 1 9 (70413143799421) false).map Grid.toRows)
private def box5674_12_gram46_left : Option (Grid 12) := box5674_12_gram46_leftRows.map Grid.ofRows
private theorem box5674_12_gram46_left_eq : splitChild? row5674Orientation.signs box5674_12_gram46_run0 0 0 1 9 (70413143799421) false = box5674_12_gram46_left := by decide +kernel

private def box5674_12_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_12_gram46_run0 0 0 1 9 (70413143799421) true).map Grid.toRows)
private def box5674_12_gram46_right : Option (Grid 12) := box5674_12_gram46_rightRows.map Grid.ofRows
private theorem box5674_12_gram46_right_eq : splitChild? row5674Orientation.signs box5674_12_gram46_run0 0 0 1 9 (70413143799421) true = box5674_12_gram46_right := by decide +kernel

private def box5674_12_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_12_gram46_left.bind (run row5674Orientation.signs 8 0xa2b3ba93a3b2a2b3b396a295ba93b932a39795b6b293b9329321))).map Grid.toRows)
private def box5674_12_gram47_run0 : Option (Grid 12) := box5674_12_gram47_run0Rows.map Grid.ofRows
private theorem box5674_12_gram47_run0_eq : (box5674_12_gram46_left.bind (run row5674Orientation.signs 8 0xa2b3ba93a3b2a2b3b396a295ba93b932a39795b6b293b9329321)) = box5674_12_gram47_run0 := by decide +kernel

private def box5674_12_gram47_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_12_gram47_run0.bind (run row5674Orientation.signs 5 0xa2b3ba93a3b2a2b3b396))).map Grid.toRows)
private def box5674_12_gram47_run8 : Option (Grid 12) := box5674_12_gram47_run8Rows.map Grid.ofRows
private theorem box5674_12_gram47_run8_eq : (box5674_12_gram47_run0.bind (run row5674Orientation.signs 5 0xa2b3ba93a3b2a2b3b396)) = box5674_12_gram47_run8 := by decide +kernel

private theorem box5674_12_gram47_run : box5674_12_gram46_left.bind (run row5674Orientation.signs 13 0xa2b3ba93a3b2a2b3b396a295ba93b932a39795b6b293b9329321) = box5674_12_gram47_run8 :=
  run_from_eq row5674Orientation.signs 8 5 0xa2b3ba93a3b2a2b3b396a295ba93b932a39795b6b293b9329321 box5674_12_gram47_run0_eq (box5674_12_gram47_run8_eq)

private def box5674_12_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_12_gram47_run8 0 0 7 9 (-140339654262072) false).map Grid.toRows)
private def box5674_12_gram47_left : Option (Grid 12) := box5674_12_gram47_leftRows.map Grid.ofRows
private theorem box5674_12_gram47_left_eq : splitChild? row5674Orientation.signs box5674_12_gram47_run8 0 0 7 9 (-140339654262072) false = box5674_12_gram47_left := by decide +kernel

private def box5674_12_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_12_gram47_run8 0 0 7 9 (-140339654262072) true).map Grid.toRows)
private def box5674_12_gram47_right : Option (Grid 12) := box5674_12_gram47_rightRows.map Grid.ofRows
private theorem box5674_12_gram47_right_eq : splitChild? row5674Orientation.signs box5674_12_gram47_run8 0 0 7 9 (-140339654262072) true = box5674_12_gram47_right := by decide +kernel

private def box5674_12_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_12_gram47_left.bind (run row5674Orientation.signs 2 0xba32a397))).map Grid.toRows)
private def box5674_12_gram48_run0 : Option (Grid 12) := box5674_12_gram48_run0Rows.map Grid.ofRows
private theorem box5674_12_gram48_run0_eq : (box5674_12_gram47_left.bind (run row5674Orientation.signs 2 0xba32a397)) = box5674_12_gram48_run0 := by decide +kernel

private theorem box5674_12_gram48_run : box5674_12_gram47_left.bind (run row5674Orientation.signs 2 0xba32a397) = box5674_12_gram48_run0 :=
  box5674_12_gram48_run0_eq

def box5674_12_gram48 : Tree 12 := .close 2 0xba32a397
private theorem box5674_12_gram48_checked : box5674_12_gram48.checkToFrom row5674Orientation.signs (fun _ => false) box5674_12_gram47_left = true :=
  Tree.checkToFrom_close_eq box5674_12_gram48_run (by decide +kernel)

private def box5674_12_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_12_gram47_right.bind (run row5674Orientation.signs 6 0x92a5a2b3b2a3b3a2ba32a397))).map Grid.toRows)
private def box5674_12_gram49_run0 : Option (Grid 12) := box5674_12_gram49_run0Rows.map Grid.ofRows
private theorem box5674_12_gram49_run0_eq : (box5674_12_gram47_right.bind (run row5674Orientation.signs 6 0x92a5a2b3b2a3b3a2ba32a397)) = box5674_12_gram49_run0 := by decide +kernel

private theorem box5674_12_gram49_run : box5674_12_gram47_right.bind (run row5674Orientation.signs 6 0x92a5a2b3b2a3b3a2ba32a397) = box5674_12_gram49_run0 :=
  box5674_12_gram49_run0_eq

def box5674_12_gram49 : Tree 12 := .close 6 0x92a5a2b3b2a3b3a2ba32a397
private theorem box5674_12_gram49_checked : box5674_12_gram49.checkToFrom row5674Orientation.signs (fun _ => false) box5674_12_gram47_right = true :=
  Tree.checkToFrom_close_eq box5674_12_gram49_run (by decide +kernel)

def box5674_12_gram47 : Tree 12 := .split 13 0xa2b3ba93a3b2a2b3b396a295ba93b932a39795b6b293b9329321 7 9 (-140339654262072) box5674_12_gram48 box5674_12_gram49
private theorem box5674_12_gram47_checked : box5674_12_gram47.checkToFrom row5674Orientation.signs (fun _ => false) box5674_12_gram46_left = true :=
  Tree.checkToFrom_split_eq box5674_12_gram47_run box5674_12_gram47_left_eq box5674_12_gram47_right_eq box5674_12_gram48_checked box5674_12_gram49_checked

private theorem box5674_12_gram50_run : box5674_12_gram46_right.bind (run row5674Orientation.signs 0 0x0) = box5674_12_gram46_right :=
  run_from_zero row5674Orientation.signs 0 box5674_12_gram46_right

private def box5674_12_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_12_gram46_right 0 0 3 9 (-97758266283148) false).map Grid.toRows)
private def box5674_12_gram50_left : Option (Grid 12) := box5674_12_gram50_leftRows.map Grid.ofRows
private theorem box5674_12_gram50_left_eq : splitChild? row5674Orientation.signs box5674_12_gram46_right 0 0 3 9 (-97758266283148) false = box5674_12_gram50_left := by decide +kernel

private def box5674_12_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_12_gram46_right 0 0 3 9 (-97758266283148) true).map Grid.toRows)
private def box5674_12_gram50_right : Option (Grid 12) := box5674_12_gram50_rightRows.map Grid.ofRows
private theorem box5674_12_gram50_right_eq : splitChild? row5674Orientation.signs box5674_12_gram46_right 0 0 3 9 (-97758266283148) true = box5674_12_gram50_right := by decide +kernel

private def box5674_12_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_12_gram50_left.bind (run row5674Orientation.signs 7 0xa295a2b3ba9395b6b396b293b932))).map Grid.toRows)
private def box5674_12_gram51_run0 : Option (Grid 12) := box5674_12_gram51_run0Rows.map Grid.ofRows
private theorem box5674_12_gram51_run0_eq : (box5674_12_gram50_left.bind (run row5674Orientation.signs 7 0xa295a2b3ba9395b6b396b293b932)) = box5674_12_gram51_run0 := by decide +kernel

private theorem box5674_12_gram51_run : box5674_12_gram50_left.bind (run row5674Orientation.signs 7 0xa295a2b3ba9395b6b396b293b932) = box5674_12_gram51_run0 :=
  box5674_12_gram51_run0_eq

private def box5674_12_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_12_gram51_run0 0 0 7 9 (-140339654262072) false).map Grid.toRows)
private def box5674_12_gram51_left : Option (Grid 12) := box5674_12_gram51_leftRows.map Grid.ofRows
private theorem box5674_12_gram51_left_eq : splitChild? row5674Orientation.signs box5674_12_gram51_run0 0 0 7 9 (-140339654262072) false = box5674_12_gram51_left := by decide +kernel

private def box5674_12_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_12_gram51_run0 0 0 7 9 (-140339654262072) true).map Grid.toRows)
private def box5674_12_gram51_right : Option (Grid 12) := box5674_12_gram51_rightRows.map Grid.ofRows
private theorem box5674_12_gram51_right_eq : splitChild? row5674Orientation.signs box5674_12_gram51_run0 0 0 7 9 (-140339654262072) true = box5674_12_gram51_right := by decide +kernel

private def box5674_12_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_12_gram51_left.bind (run row5674Orientation.signs 2 0xba32a397))).map Grid.toRows)
private def box5674_12_gram52_run0 : Option (Grid 12) := box5674_12_gram52_run0Rows.map Grid.ofRows
private theorem box5674_12_gram52_run0_eq : (box5674_12_gram51_left.bind (run row5674Orientation.signs 2 0xba32a397)) = box5674_12_gram52_run0 := by decide +kernel

private theorem box5674_12_gram52_run : box5674_12_gram51_left.bind (run row5674Orientation.signs 2 0xba32a397) = box5674_12_gram52_run0 :=
  box5674_12_gram52_run0_eq

def box5674_12_gram52 : Tree 12 := .close 2 0xba32a397
private theorem box5674_12_gram52_checked : box5674_12_gram52.checkToFrom row5674Orientation.signs (fun _ => false) box5674_12_gram51_left = true :=
  Tree.checkToFrom_close_eq box5674_12_gram52_run (by decide +kernel)

private def box5674_12_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_12_gram51_right.bind (run row5674Orientation.signs 8 0xba323296b2a592a5a2b3b2a3ba93b3a2a397))).map Grid.toRows)
private def box5674_12_gram53_run0 : Option (Grid 12) := box5674_12_gram53_run0Rows.map Grid.ofRows
private theorem box5674_12_gram53_run0_eq : (box5674_12_gram51_right.bind (run row5674Orientation.signs 8 0xba323296b2a592a5a2b3b2a3ba93b3a2a397)) = box5674_12_gram53_run0 := by decide +kernel

private def box5674_12_gram53_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_12_gram53_run0.bind (run row5674Orientation.signs 1 0xba32))).map Grid.toRows)
private def box5674_12_gram53_run8 : Option (Grid 12) := box5674_12_gram53_run8Rows.map Grid.ofRows
private theorem box5674_12_gram53_run8_eq : (box5674_12_gram53_run0.bind (run row5674Orientation.signs 1 0xba32)) = box5674_12_gram53_run8 := by decide +kernel

private theorem box5674_12_gram53_run : box5674_12_gram51_right.bind (run row5674Orientation.signs 9 0xba323296b2a592a5a2b3b2a3ba93b3a2a397) = box5674_12_gram53_run8 :=
  run_from_eq row5674Orientation.signs 8 1 0xba323296b2a592a5a2b3b2a3ba93b3a2a397 box5674_12_gram53_run0_eq (box5674_12_gram53_run8_eq)

def box5674_12_gram53 : Tree 12 := .close 9 0xba323296b2a592a5a2b3b2a3ba93b3a2a397
private theorem box5674_12_gram53_checked : box5674_12_gram53.checkToFrom row5674Orientation.signs (fun _ => false) box5674_12_gram51_right = true :=
  Tree.checkToFrom_close_eq box5674_12_gram53_run (by decide +kernel)

def box5674_12_gram51 : Tree 12 := .split 7 0xa295a2b3ba9395b6b396b293b932 7 9 (-140339654262072) box5674_12_gram52 box5674_12_gram53
private theorem box5674_12_gram51_checked : box5674_12_gram51.checkToFrom row5674Orientation.signs (fun _ => false) box5674_12_gram50_left = true :=
  Tree.checkToFrom_split_eq box5674_12_gram51_run box5674_12_gram51_left_eq box5674_12_gram51_right_eq box5674_12_gram52_checked box5674_12_gram53_checked

private def box5674_12_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_12_gram50_right.bind (run row5674Orientation.signs 8 0xba32a3973296a29595b3a2b3ba939263))).map Grid.toRows)
private def box5674_12_gram54_run0 : Option (Grid 12) := box5674_12_gram54_run0Rows.map Grid.ofRows
private theorem box5674_12_gram54_run0_eq : (box5674_12_gram50_right.bind (run row5674Orientation.signs 8 0xba32a3973296a29595b3a2b3ba939263)) = box5674_12_gram54_run0 := by decide +kernel

private theorem box5674_12_gram54_run : box5674_12_gram50_right.bind (run row5674Orientation.signs 8 0xba32a3973296a29595b3a2b3ba939263) = box5674_12_gram54_run0 :=
  box5674_12_gram54_run0_eq

def box5674_12_gram54 : Tree 12 := .close 8 0xba32a3973296a29595b3a2b3ba939263
private theorem box5674_12_gram54_checked : box5674_12_gram54.checkToFrom row5674Orientation.signs (fun _ => false) box5674_12_gram50_right = true :=
  Tree.checkToFrom_close_eq box5674_12_gram54_run (by decide +kernel)

def box5674_12_gram50 : Tree 12 := .split 0 0x0 3 9 (-97758266283148) box5674_12_gram51 box5674_12_gram54
private theorem box5674_12_gram50_checked : box5674_12_gram50.checkToFrom row5674Orientation.signs (fun _ => false) box5674_12_gram46_right = true :=
  Tree.checkToFrom_split_eq box5674_12_gram50_run box5674_12_gram50_left_eq box5674_12_gram50_right_eq box5674_12_gram51_checked box5674_12_gram54_checked

def box5674_12_gram46 : Tree 12 := .split 2 0x53a7a397 1 9 (70413143799421) box5674_12_gram47 box5674_12_gram50
private theorem box5674_12_gram46_checked : box5674_12_gram46.checkToFrom row5674Orientation.signs (fun _ => false) box5674_12_gram44_right = true :=
  Tree.checkToFrom_split_eq box5674_12_gram46_run box5674_12_gram46_left_eq box5674_12_gram46_right_eq box5674_12_gram47_checked box5674_12_gram50_checked

def box5674_12_gram44 : Tree 12 := .split 11 0x9362b932321021303210b29393212130321021303296 7 9 (-163089952817595) box5674_12_gram45 box5674_12_gram46
theorem box5674_12_gram44_checked : box5674_12_gram44.checkToFrom row5674Orientation.signs (fun _ => false) box5674_12_gram2_right = true :=
  Tree.checkToFrom_split_eq box5674_12_gram44_run box5674_12_gram44_left_eq box5674_12_gram44_right_eq box5674_12_gram45_checked box5674_12_gram46_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
