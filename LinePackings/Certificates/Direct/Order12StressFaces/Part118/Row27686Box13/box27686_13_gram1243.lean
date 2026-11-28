module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box13.Bounds

/-! # Gram checks for row 27686 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_13_gram1243_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram1242_left.bind (run row27686Orientation.signs 10 0x213032102130a2733210213075a1847132718731))).map Grid.toRows)
private def box27686_13_gram1243_run0 : Option (Grid 12) := box27686_13_gram1243_run0Rows.map Grid.ofRows
private theorem box27686_13_gram1243_run0_eq : (box27686_13_gram1242_left.bind (run row27686Orientation.signs 10 0x213032102130a2733210213075a1847132718731)) = box27686_13_gram1243_run0 := by decide +kernel

private theorem box27686_13_gram1243_run : box27686_13_gram1242_left.bind (run row27686Orientation.signs 10 0x213032102130a2733210213075a1847132718731) = box27686_13_gram1243_run0 :=
  box27686_13_gram1243_run0_eq

private def box27686_13_gram1243_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram1243_run0 0 0 3 7 (134494717194963) false).map Grid.toRows)
private def box27686_13_gram1243_left : Option (Grid 12) := box27686_13_gram1243_leftRows.map Grid.ofRows
private theorem box27686_13_gram1243_left_eq : splitChild? row27686Orientation.signs box27686_13_gram1243_run0 0 0 3 7 (134494717194963) false = box27686_13_gram1243_left := by decide +kernel

private def box27686_13_gram1243_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram1243_run0 0 0 3 7 (134494717194963) true).map Grid.toRows)
private def box27686_13_gram1243_right : Option (Grid 12) := box27686_13_gram1243_rightRows.map Grid.ofRows
private theorem box27686_13_gram1243_right_eq : splitChild? row27686Orientation.signs box27686_13_gram1243_run0 0 0 3 7 (134494717194963) true = box27686_13_gram1243_right := by decide +kernel

private def box27686_13_gram1244_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram1243_left.bind (run row27686Orientation.signs 2 0x82737031))).map Grid.toRows)
private def box27686_13_gram1244_run0 : Option (Grid 12) := box27686_13_gram1244_run0Rows.map Grid.ofRows
private theorem box27686_13_gram1244_run0_eq : (box27686_13_gram1243_left.bind (run row27686Orientation.signs 2 0x82737031)) = box27686_13_gram1244_run0 := by decide +kernel

private theorem box27686_13_gram1244_run : box27686_13_gram1243_left.bind (run row27686Orientation.signs 2 0x82737031) = box27686_13_gram1244_run0 :=
  box27686_13_gram1244_run0_eq

private def box27686_13_gram1244_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram1244_run0 0 0 1 10 (90268420643304) false).map Grid.toRows)
private def box27686_13_gram1244_left : Option (Grid 12) := box27686_13_gram1244_leftRows.map Grid.ofRows
private theorem box27686_13_gram1244_left_eq : splitChild? row27686Orientation.signs box27686_13_gram1244_run0 0 0 1 10 (90268420643304) false = box27686_13_gram1244_left := by decide +kernel

private def box27686_13_gram1244_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram1244_run0 0 0 1 10 (90268420643304) true).map Grid.toRows)
private def box27686_13_gram1244_right : Option (Grid 12) := box27686_13_gram1244_rightRows.map Grid.ofRows
private theorem box27686_13_gram1244_right_eq : splitChild? row27686Orientation.signs box27686_13_gram1244_run0 0 0 1 10 (90268420643304) true = box27686_13_gram1244_right := by decide +kernel

private def box27686_13_gram1245_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram1244_left.bind (run row27686Orientation.signs 11 0x8174817387a18490984084a7807387a282a1a471a271))).map Grid.toRows)
private def box27686_13_gram1245_run0 : Option (Grid 12) := box27686_13_gram1245_run0Rows.map Grid.ofRows
private theorem box27686_13_gram1245_run0_eq : (box27686_13_gram1244_left.bind (run row27686Orientation.signs 11 0x8174817387a18490984084a7807387a282a1a471a271)) = box27686_13_gram1245_run0 := by decide +kernel

private theorem box27686_13_gram1245_run : box27686_13_gram1244_left.bind (run row27686Orientation.signs 11 0x8174817387a18490984084a7807387a282a1a471a271) = box27686_13_gram1245_run0 :=
  box27686_13_gram1245_run0_eq

def box27686_13_gram1245 : Tree 12 := .close 11 0x8174817387a18490984084a7807387a282a1a471a271
private theorem box27686_13_gram1245_checked : box27686_13_gram1245.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram1244_left = true :=
  Tree.checkToFrom_close_eq box27686_13_gram1245_run (by decide +kernel)

private def box27686_13_gram1246_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram1244_right.bind (run row27686Orientation.signs 32 0x873171a881a771848174817387a187318490984084a771848174807387a1408184a08490a480984084a7a08770838173807387a1a4814081847184a0a4908490a980a94098308173a073807387a1a0517051a321507387a275a182a1a471a271))).map Grid.toRows)
private def box27686_13_gram1246_run0 : Option (Grid 12) := box27686_13_gram1246_run0Rows.map Grid.ofRows
private theorem box27686_13_gram1246_run0_eq : (box27686_13_gram1244_right.bind (run row27686Orientation.signs 32 0x873171a881a771848174817387a187318490984084a771848174807387a1408184a08490a480984084a7a08770838173807387a1a4814081847184a0a4908490a980a94098308173a073807387a1a0517051a321507387a275a182a1a471a271)) = box27686_13_gram1246_run0 := by decide +kernel

private def box27686_13_gram1246_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram1246_run0.bind (run row27686Orientation.signs 16 0x873171a881a771848174817387a187318490984084a771848174807387a14081))).map Grid.toRows)
private def box27686_13_gram1246_run32 : Option (Grid 12) := box27686_13_gram1246_run32Rows.map Grid.ofRows
private theorem box27686_13_gram1246_run32_eq : (box27686_13_gram1246_run0.bind (run row27686Orientation.signs 16 0x873171a881a771848174817387a187318490984084a771848174807387a14081)) = box27686_13_gram1246_run32 := by decide +kernel

private theorem box27686_13_gram1246_run : box27686_13_gram1244_right.bind (run row27686Orientation.signs 48 0x873171a881a771848174817387a187318490984084a771848174807387a1408184a08490a480984084a7a08770838173807387a1a4814081847184a0a4908490a980a94098308173a073807387a1a0517051a321507387a275a182a1a471a271) = box27686_13_gram1246_run32 :=
  run_from_eq row27686Orientation.signs 32 16 0x873171a881a771848174817387a187318490984084a771848174807387a1408184a08490a480984084a7a08770838173807387a1a4814081847184a0a4908490a980a94098308173a073807387a1a0517051a321507387a275a182a1a471a271 box27686_13_gram1246_run0_eq (box27686_13_gram1246_run32_eq)

def box27686_13_gram1246 : Tree 12 := .close 48 0x873171a881a771848174817387a187318490984084a771848174807387a1408184a08490a480984084a7a08770838173807387a1a4814081847184a0a4908490a980a94098308173a073807387a1a0517051a321507387a275a182a1a471a271
private theorem box27686_13_gram1246_checked : box27686_13_gram1246.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram1244_right = true :=
  Tree.checkToFrom_close_eq box27686_13_gram1246_run (by decide +kernel)

def box27686_13_gram1244 : Tree 12 := .split 2 0x82737031 1 10 (90268420643304) box27686_13_gram1245 box27686_13_gram1246
private theorem box27686_13_gram1244_checked : box27686_13_gram1244.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram1243_left = true :=
  Tree.checkToFrom_split_eq box27686_13_gram1244_run box27686_13_gram1244_left_eq box27686_13_gram1244_right_eq box27686_13_gram1245_checked box27686_13_gram1246_checked

private def box27686_13_gram1247_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram1243_right.bind (run row27686Orientation.signs 10 0xa18787a571a5a1758573713287a1327187317531))).map Grid.toRows)
private def box27686_13_gram1247_run0 : Option (Grid 12) := box27686_13_gram1247_run0Rows.map Grid.ofRows
private theorem box27686_13_gram1247_run0_eq : (box27686_13_gram1243_right.bind (run row27686Orientation.signs 10 0xa18787a571a5a1758573713287a1327187317531)) = box27686_13_gram1247_run0 := by decide +kernel

private theorem box27686_13_gram1247_run : box27686_13_gram1243_right.bind (run row27686Orientation.signs 10 0xa18787a571a5a1758573713287a1327187317531) = box27686_13_gram1247_run0 :=
  box27686_13_gram1247_run0_eq

def box27686_13_gram1247 : Tree 12 := .close 10 0xa18787a571a5a1758573713287a1327187317531
private theorem box27686_13_gram1247_checked : box27686_13_gram1247.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram1243_right = true :=
  Tree.checkToFrom_close_eq box27686_13_gram1247_run (by decide +kernel)

def box27686_13_gram1243 : Tree 12 := .split 10 0x213032102130a2733210213075a1847132718731 3 7 (134494717194963) box27686_13_gram1244 box27686_13_gram1247
theorem box27686_13_gram1243_checked : box27686_13_gram1243.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram1242_left = true :=
  Tree.checkToFrom_split_eq box27686_13_gram1243_run box27686_13_gram1243_left_eq box27686_13_gram1243_right_eq box27686_13_gram1244_checked box27686_13_gram1247_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
