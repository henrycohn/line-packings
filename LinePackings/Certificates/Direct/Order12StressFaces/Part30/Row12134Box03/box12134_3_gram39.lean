module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12134Box03.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12134Box03.Bounds

/-! # Gram checks for row 12134 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box12134_3_gram39_run : box12134_3_gram1_right.bind (run row12134Orientation.signs 0 0x0) = box12134_3_gram1_right :=
  run_from_zero row12134Orientation.signs 0 box12134_3_gram1_right

private def box12134_3_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_3_gram1_right 0 0 9 10 (111046945961443) false).map Grid.toRows)
private def box12134_3_gram39_left : Option (Grid 12) := box12134_3_gram39_leftRows.map Grid.ofRows
private theorem box12134_3_gram39_left_eq : splitChild? row12134Orientation.signs box12134_3_gram1_right 0 0 9 10 (111046945961443) false = box12134_3_gram39_left := by decide +kernel

private def box12134_3_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_3_gram1_right 0 0 9 10 (111046945961443) true).map Grid.toRows)
private def box12134_3_gram39_right : Option (Grid 12) := box12134_3_gram39_rightRows.map Grid.ofRows
private theorem box12134_3_gram39_right_eq : splitChild? row12134Orientation.signs box12134_3_gram1_right 0 0 9 10 (111046945961443) true = box12134_3_gram39_right := by decide +kernel

private def box12134_3_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_3_gram39_left.bind (run row12134Orientation.signs 2 0xb4a997a4))).map Grid.toRows)
private def box12134_3_gram40_run0 : Option (Grid 12) := box12134_3_gram40_run0Rows.map Grid.ofRows
private theorem box12134_3_gram40_run0_eq : (box12134_3_gram39_left.bind (run row12134Orientation.signs 2 0xb4a997a4)) = box12134_3_gram40_run0 := by decide +kernel

private theorem box12134_3_gram40_run : box12134_3_gram39_left.bind (run row12134Orientation.signs 2 0xb4a997a4) = box12134_3_gram40_run0 :=
  box12134_3_gram40_run0_eq

private def box12134_3_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_3_gram40_run0 0 0 3 10 (-63937605559043) false).map Grid.toRows)
private def box12134_3_gram40_left : Option (Grid 12) := box12134_3_gram40_leftRows.map Grid.ofRows
private theorem box12134_3_gram40_left_eq : splitChild? row12134Orientation.signs box12134_3_gram40_run0 0 0 3 10 (-63937605559043) false = box12134_3_gram40_left := by decide +kernel

private def box12134_3_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_3_gram40_run0 0 0 3 10 (-63937605559043) true).map Grid.toRows)
private def box12134_3_gram40_right : Option (Grid 12) := box12134_3_gram40_rightRows.map Grid.ofRows
private theorem box12134_3_gram40_right_eq : splitChild? row12134Orientation.signs box12134_3_gram40_run0 0 0 3 10 (-63937605559043) true = box12134_3_gram40_right := by decide +kernel

private def box12134_3_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_3_gram40_left.bind (run row12134Orientation.signs 1 0xb3a7))).map Grid.toRows)
private def box12134_3_gram41_run0 : Option (Grid 12) := box12134_3_gram41_run0Rows.map Grid.ofRows
private theorem box12134_3_gram41_run0_eq : (box12134_3_gram40_left.bind (run row12134Orientation.signs 1 0xb3a7)) = box12134_3_gram41_run0 := by decide +kernel

private theorem box12134_3_gram41_run : box12134_3_gram40_left.bind (run row12134Orientation.signs 1 0xb3a7) = box12134_3_gram41_run0 :=
  box12134_3_gram41_run0_eq

private def box12134_3_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_3_gram41_run0 0 0 3 9 (63937605559042) false).map Grid.toRows)
private def box12134_3_gram41_left : Option (Grid 12) := box12134_3_gram41_leftRows.map Grid.ofRows
private theorem box12134_3_gram41_left_eq : splitChild? row12134Orientation.signs box12134_3_gram41_run0 0 0 3 9 (63937605559042) false = box12134_3_gram41_left := by decide +kernel

private def box12134_3_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_3_gram41_run0 0 0 3 9 (63937605559042) true).map Grid.toRows)
private def box12134_3_gram41_right : Option (Grid 12) := box12134_3_gram41_rightRows.map Grid.ofRows
private theorem box12134_3_gram41_right_eq : splitChild? row12134Orientation.signs box12134_3_gram41_run0 0 0 3 9 (63937605559042) true = box12134_3_gram41_right := by decide +kernel

private def box12134_3_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_3_gram41_left.bind (run row12134Orientation.signs 13 0x9580904340314310403143109783403143b943a987a3a8939083))).map Grid.toRows)
private def box12134_3_gram42_run0 : Option (Grid 12) := box12134_3_gram42_run0Rows.map Grid.ofRows
private theorem box12134_3_gram42_run0_eq : (box12134_3_gram41_left.bind (run row12134Orientation.signs 13 0x9580904340314310403143109783403143b943a987a3a8939083)) = box12134_3_gram42_run0 := by decide +kernel

private theorem box12134_3_gram42_run : box12134_3_gram41_left.bind (run row12134Orientation.signs 13 0x9580904340314310403143109783403143b943a987a3a8939083) = box12134_3_gram42_run0 :=
  box12134_3_gram42_run0_eq

private def box12134_3_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_3_gram42_run0 0 0 9 10 (63937605559042) false).map Grid.toRows)
private def box12134_3_gram42_left : Option (Grid 12) := box12134_3_gram42_leftRows.map Grid.ofRows
private theorem box12134_3_gram42_left_eq : splitChild? row12134Orientation.signs box12134_3_gram42_run0 0 0 9 10 (63937605559042) false = box12134_3_gram42_left := by decide +kernel

private def box12134_3_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_3_gram42_run0 0 0 9 10 (63937605559042) true).map Grid.toRows)
private def box12134_3_gram42_right : Option (Grid 12) := box12134_3_gram42_rightRows.map Grid.ofRows
private theorem box12134_3_gram42_right_eq : splitChild? row12134Orientation.signs box12134_3_gram42_run0 0 0 9 10 (63937605559042) true = box12134_3_gram42_right := by decide +kernel

private def box12134_3_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_3_gram42_left.bind (run row12134Orientation.signs 13 0x93baa3b9b3a7b765a9b4b7a975a9b4a9a9b4b39497a3b4a997a4))).map Grid.toRows)
private def box12134_3_gram43_run0 : Option (Grid 12) := box12134_3_gram43_run0Rows.map Grid.ofRows
private theorem box12134_3_gram43_run0_eq : (box12134_3_gram42_left.bind (run row12134Orientation.signs 13 0x93baa3b9b3a7b765a9b4b7a975a9b4a9a9b4b39497a3b4a997a4)) = box12134_3_gram43_run0 := by decide +kernel

private theorem box12134_3_gram43_run : box12134_3_gram42_left.bind (run row12134Orientation.signs 13 0x93baa3b9b3a7b765a9b4b7a975a9b4a9a9b4b39497a3b4a997a4) = box12134_3_gram43_run0 :=
  box12134_3_gram43_run0_eq

def box12134_3_gram43 : Tree 12 := .close 13 0x93baa3b9b3a7b765a9b4b7a975a9b4a9a9b4b39497a3b4a997a4
private theorem box12134_3_gram43_checked : box12134_3_gram43.checkToFrom row12134Orientation.signs (fun _ => false) box12134_3_gram42_left = true :=
  Tree.checkToFrom_close_eq box12134_3_gram43_run (by decide +kernel)

private def box12134_3_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_3_gram42_right.bind (run row12134Orientation.signs 15 0xb3a7b794b49397838740431093ba84b9a3b9b3a9b39487a3a89340314310))).map Grid.toRows)
private def box12134_3_gram44_run0 : Option (Grid 12) := box12134_3_gram44_run0Rows.map Grid.ofRows
private theorem box12134_3_gram44_run0_eq : (box12134_3_gram42_right.bind (run row12134Orientation.signs 15 0xb3a7b794b49397838740431093ba84b9a3b9b3a9b39487a3a89340314310)) = box12134_3_gram44_run0 := by decide +kernel

private theorem box12134_3_gram44_run : box12134_3_gram42_right.bind (run row12134Orientation.signs 15 0xb3a7b794b49397838740431093ba84b9a3b9b3a9b39487a3a89340314310) = box12134_3_gram44_run0 :=
  box12134_3_gram44_run0_eq

def box12134_3_gram44 : Tree 12 := .close 15 0xb3a7b794b49397838740431093ba84b9a3b9b3a9b39487a3a89340314310
private theorem box12134_3_gram44_checked : box12134_3_gram44.checkToFrom row12134Orientation.signs (fun _ => false) box12134_3_gram42_right = true :=
  Tree.checkToFrom_close_eq box12134_3_gram44_run (by decide +kernel)

def box12134_3_gram42 : Tree 12 := .split 13 0x9580904340314310403143109783403143b943a987a3a8939083 9 10 (63937605559042) box12134_3_gram43 box12134_3_gram44
private theorem box12134_3_gram42_checked : box12134_3_gram42.checkToFrom row12134Orientation.signs (fun _ => false) box12134_3_gram41_left = true :=
  Tree.checkToFrom_split_eq box12134_3_gram42_run box12134_3_gram42_left_eq box12134_3_gram42_right_eq box12134_3_gram43_checked box12134_3_gram44_checked

private theorem box12134_3_gram45_run : box12134_3_gram41_right.bind (run row12134Orientation.signs 0 0x0) = box12134_3_gram41_right :=
  run_from_zero row12134Orientation.signs 0 box12134_3_gram41_right

private def box12134_3_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_3_gram41_right 0 0 9 10 (63937605559042) false).map Grid.toRows)
private def box12134_3_gram45_left : Option (Grid 12) := box12134_3_gram45_leftRows.map Grid.ofRows
private theorem box12134_3_gram45_left_eq : splitChild? row12134Orientation.signs box12134_3_gram41_right 0 0 9 10 (63937605559042) false = box12134_3_gram45_left := by decide +kernel

private def box12134_3_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_3_gram41_right 0 0 9 10 (63937605559042) true).map Grid.toRows)
private def box12134_3_gram45_right : Option (Grid 12) := box12134_3_gram45_rightRows.map Grid.ofRows
private theorem box12134_3_gram45_right_eq : splitChild? row12134Orientation.signs box12134_3_gram41_right 0 0 9 10 (63937605559042) true = box12134_3_gram45_right := by decide +kernel

private def box12134_3_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_3_gram45_left.bind (run row12134Orientation.signs 22 0xb3a9b3a793a7a397a9b4b7949783874084b9b4a9403143bab3a9a9b4b394b8a9b4a943a9a9b4b4a997a4a893))).map Grid.toRows)
private def box12134_3_gram46_run0 : Option (Grid 12) := box12134_3_gram46_run0Rows.map Grid.ofRows
private theorem box12134_3_gram46_run0_eq : (box12134_3_gram45_left.bind (run row12134Orientation.signs 22 0xb3a9b3a793a7a397a9b4b7949783874084b9b4a9403143bab3a9a9b4b394b8a9b4a943a9a9b4b4a997a4a893)) = box12134_3_gram46_run0 := by decide +kernel

private theorem box12134_3_gram46_run : box12134_3_gram45_left.bind (run row12134Orientation.signs 22 0xb3a9b3a793a7a397a9b4b7949783874084b9b4a9403143bab3a9a9b4b394b8a9b4a943a9a9b4b4a997a4a893) = box12134_3_gram46_run0 :=
  box12134_3_gram46_run0_eq

def box12134_3_gram46 : Tree 12 := .close 22 0xb3a9b3a793a7a397a9b4b7949783874084b9b4a9403143bab3a9a9b4b394b8a9b4a943a9a9b4b4a997a4a893
private theorem box12134_3_gram46_checked : box12134_3_gram46.checkToFrom row12134Orientation.signs (fun _ => false) box12134_3_gram45_left = true :=
  Tree.checkToFrom_close_eq box12134_3_gram46_run (by decide +kernel)

private theorem box12134_3_gram47_run : box12134_3_gram45_right.bind (run row12134Orientation.signs 0 0x0) = box12134_3_gram45_right :=
  run_from_zero row12134Orientation.signs 0 box12134_3_gram45_right

private def box12134_3_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_3_gram45_right 0 0 3 9 (87492275760242) false).map Grid.toRows)
private def box12134_3_gram47_left : Option (Grid 12) := box12134_3_gram47_leftRows.map Grid.ofRows
private theorem box12134_3_gram47_left_eq : splitChild? row12134Orientation.signs box12134_3_gram45_right 0 0 3 9 (87492275760242) false = box12134_3_gram47_left := by decide +kernel

private def box12134_3_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_3_gram45_right 0 0 3 9 (87492275760242) true).map Grid.toRows)
private def box12134_3_gram47_right : Option (Grid 12) := box12134_3_gram47_rightRows.map Grid.ofRows
private theorem box12134_3_gram47_right_eq : splitChild? row12134Orientation.signs box12134_3_gram45_right 0 0 3 9 (87492275760242) true = box12134_3_gram47_right := by decide +kernel

private theorem box12134_3_gram48_run : box12134_3_gram47_left.bind (run row12134Orientation.signs 0 0x0) = box12134_3_gram47_left :=
  run_from_zero row12134Orientation.signs 0 box12134_3_gram47_left

private def box12134_3_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_3_gram47_left 0 0 3 10 (-87492275760244) false).map Grid.toRows)
private def box12134_3_gram48_left : Option (Grid 12) := box12134_3_gram48_leftRows.map Grid.ofRows
private theorem box12134_3_gram48_left_eq : splitChild? row12134Orientation.signs box12134_3_gram47_left 0 0 3 10 (-87492275760244) false = box12134_3_gram48_left := by decide +kernel

private def box12134_3_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_3_gram47_left 0 0 3 10 (-87492275760244) true).map Grid.toRows)
private def box12134_3_gram48_right : Option (Grid 12) := box12134_3_gram48_rightRows.map Grid.ofRows
private theorem box12134_3_gram48_right_eq : splitChild? row12134Orientation.signs box12134_3_gram47_left 0 0 3 10 (-87492275760244) true = box12134_3_gram48_right := by decide +kernel

private def box12134_3_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_3_gram48_left.bind (run row12134Orientation.signs 9 0xb3a9b3a793a7b794a97497a3978387a3a893))).map Grid.toRows)
private def box12134_3_gram49_run0 : Option (Grid 12) := box12134_3_gram49_run0Rows.map Grid.ofRows
private theorem box12134_3_gram49_run0_eq : (box12134_3_gram48_left.bind (run row12134Orientation.signs 9 0xb3a9b3a793a7b794a97497a3978387a3a893)) = box12134_3_gram49_run0 := by decide +kernel

private theorem box12134_3_gram49_run : box12134_3_gram48_left.bind (run row12134Orientation.signs 9 0xb3a9b3a793a7b794a97497a3978387a3a893) = box12134_3_gram49_run0 :=
  box12134_3_gram49_run0_eq

def box12134_3_gram49 : Tree 12 := .close 9 0xb3a9b3a793a7b794a97497a3978387a3a893
private theorem box12134_3_gram49_checked : box12134_3_gram49.checkToFrom row12134Orientation.signs (fun _ => false) box12134_3_gram48_left = true :=
  Tree.checkToFrom_close_eq box12134_3_gram49_run (by decide +kernel)

private def box12134_3_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_3_gram48_right.bind (run row12134Orientation.signs 12 0xb3a9b3a7b794b394a97497a3978343b943a9b3a787a3a893))).map Grid.toRows)
private def box12134_3_gram50_run0 : Option (Grid 12) := box12134_3_gram50_run0Rows.map Grid.ofRows
private theorem box12134_3_gram50_run0_eq : (box12134_3_gram48_right.bind (run row12134Orientation.signs 12 0xb3a9b3a7b794b394a97497a3978343b943a9b3a787a3a893)) = box12134_3_gram50_run0 := by decide +kernel

private theorem box12134_3_gram50_run : box12134_3_gram48_right.bind (run row12134Orientation.signs 12 0xb3a9b3a7b794b394a97497a3978343b943a9b3a787a3a893) = box12134_3_gram50_run0 :=
  box12134_3_gram50_run0_eq

def box12134_3_gram50 : Tree 12 := .close 12 0xb3a9b3a7b794b394a97497a3978343b943a9b3a787a3a893
private theorem box12134_3_gram50_checked : box12134_3_gram50.checkToFrom row12134Orientation.signs (fun _ => false) box12134_3_gram48_right = true :=
  Tree.checkToFrom_close_eq box12134_3_gram50_run (by decide +kernel)

def box12134_3_gram48 : Tree 12 := .split 0 0x0 3 10 (-87492275760244) box12134_3_gram49 box12134_3_gram50
private theorem box12134_3_gram48_checked : box12134_3_gram48.checkToFrom row12134Orientation.signs (fun _ => false) box12134_3_gram47_left = true :=
  Tree.checkToFrom_split_eq box12134_3_gram48_run box12134_3_gram48_left_eq box12134_3_gram48_right_eq box12134_3_gram49_checked box12134_3_gram50_checked

private theorem box12134_3_gram51_run : box12134_3_gram47_right.bind (run row12134Orientation.signs 0 0x0) = box12134_3_gram47_right :=
  run_from_zero row12134Orientation.signs 0 box12134_3_gram47_right

private def box12134_3_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_3_gram47_right 0 0 3 10 (-87492275760244) false).map Grid.toRows)
private def box12134_3_gram51_left : Option (Grid 12) := box12134_3_gram51_leftRows.map Grid.ofRows
private theorem box12134_3_gram51_left_eq : splitChild? row12134Orientation.signs box12134_3_gram47_right 0 0 3 10 (-87492275760244) false = box12134_3_gram51_left := by decide +kernel

private def box12134_3_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_3_gram47_right 0 0 3 10 (-87492275760244) true).map Grid.toRows)
private def box12134_3_gram51_right : Option (Grid 12) := box12134_3_gram51_rightRows.map Grid.ofRows
private theorem box12134_3_gram51_right_eq : splitChild? row12134Orientation.signs box12134_3_gram47_right 0 0 3 10 (-87492275760244) true = box12134_3_gram51_right := by decide +kernel

private def box12134_3_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_3_gram51_left.bind (run row12134Orientation.signs 7 0x304143b9b3a7b794978387a3a893))).map Grid.toRows)
private def box12134_3_gram52_run0 : Option (Grid 12) := box12134_3_gram52_run0Rows.map Grid.ofRows
private theorem box12134_3_gram52_run0_eq : (box12134_3_gram51_left.bind (run row12134Orientation.signs 7 0x304143b9b3a7b794978387a3a893)) = box12134_3_gram52_run0 := by decide +kernel

private theorem box12134_3_gram52_run : box12134_3_gram51_left.bind (run row12134Orientation.signs 7 0x304143b9b3a7b794978387a3a893) = box12134_3_gram52_run0 :=
  box12134_3_gram52_run0_eq

def box12134_3_gram52 : Tree 12 := .close 7 0x304143b9b3a7b794978387a3a893
private theorem box12134_3_gram52_checked : box12134_3_gram52.checkToFrom row12134Orientation.signs (fun _ => false) box12134_3_gram51_left = true :=
  Tree.checkToFrom_close_eq box12134_3_gram52_run (by decide +kernel)

private def box12134_3_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_3_gram51_right.bind (run row12134Orientation.signs 7 0x304143b9b3a7b794978387a3a893))).map Grid.toRows)
private def box12134_3_gram53_run0 : Option (Grid 12) := box12134_3_gram53_run0Rows.map Grid.ofRows
private theorem box12134_3_gram53_run0_eq : (box12134_3_gram51_right.bind (run row12134Orientation.signs 7 0x304143b9b3a7b794978387a3a893)) = box12134_3_gram53_run0 := by decide +kernel

private theorem box12134_3_gram53_run : box12134_3_gram51_right.bind (run row12134Orientation.signs 7 0x304143b9b3a7b794978387a3a893) = box12134_3_gram53_run0 :=
  box12134_3_gram53_run0_eq

def box12134_3_gram53 : Tree 12 := .close 7 0x304143b9b3a7b794978387a3a893
private theorem box12134_3_gram53_checked : box12134_3_gram53.checkToFrom row12134Orientation.signs (fun _ => false) box12134_3_gram51_right = true :=
  Tree.checkToFrom_close_eq box12134_3_gram53_run (by decide +kernel)

def box12134_3_gram51 : Tree 12 := .split 0 0x0 3 10 (-87492275760244) box12134_3_gram52 box12134_3_gram53
private theorem box12134_3_gram51_checked : box12134_3_gram51.checkToFrom row12134Orientation.signs (fun _ => false) box12134_3_gram47_right = true :=
  Tree.checkToFrom_split_eq box12134_3_gram51_run box12134_3_gram51_left_eq box12134_3_gram51_right_eq box12134_3_gram52_checked box12134_3_gram53_checked

def box12134_3_gram47 : Tree 12 := .split 0 0x0 3 9 (87492275760242) box12134_3_gram48 box12134_3_gram51
private theorem box12134_3_gram47_checked : box12134_3_gram47.checkToFrom row12134Orientation.signs (fun _ => false) box12134_3_gram45_right = true :=
  Tree.checkToFrom_split_eq box12134_3_gram47_run box12134_3_gram47_left_eq box12134_3_gram47_right_eq box12134_3_gram48_checked box12134_3_gram51_checked

def box12134_3_gram45 : Tree 12 := .split 0 0x0 9 10 (63937605559042) box12134_3_gram46 box12134_3_gram47
private theorem box12134_3_gram45_checked : box12134_3_gram45.checkToFrom row12134Orientation.signs (fun _ => false) box12134_3_gram41_right = true :=
  Tree.checkToFrom_split_eq box12134_3_gram45_run box12134_3_gram45_left_eq box12134_3_gram45_right_eq box12134_3_gram46_checked box12134_3_gram47_checked

def box12134_3_gram41 : Tree 12 := .split 1 0xb3a7 3 9 (63937605559042) box12134_3_gram42 box12134_3_gram45
private theorem box12134_3_gram41_checked : box12134_3_gram41.checkToFrom row12134Orientation.signs (fun _ => false) box12134_3_gram40_left = true :=
  Tree.checkToFrom_split_eq box12134_3_gram41_run box12134_3_gram41_left_eq box12134_3_gram41_right_eq box12134_3_gram42_checked box12134_3_gram45_checked

private def box12134_3_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_3_gram40_right.bind (run row12134Orientation.signs 1 0xb3a7))).map Grid.toRows)
private def box12134_3_gram54_run0 : Option (Grid 12) := box12134_3_gram54_run0Rows.map Grid.ofRows
private theorem box12134_3_gram54_run0_eq : (box12134_3_gram40_right.bind (run row12134Orientation.signs 1 0xb3a7)) = box12134_3_gram54_run0 := by decide +kernel

private theorem box12134_3_gram54_run : box12134_3_gram40_right.bind (run row12134Orientation.signs 1 0xb3a7) = box12134_3_gram54_run0 :=
  box12134_3_gram54_run0_eq

private def box12134_3_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_3_gram54_run0 0 0 3 9 (63937605559042) false).map Grid.toRows)
private def box12134_3_gram54_left : Option (Grid 12) := box12134_3_gram54_leftRows.map Grid.ofRows
private theorem box12134_3_gram54_left_eq : splitChild? row12134Orientation.signs box12134_3_gram54_run0 0 0 3 9 (63937605559042) false = box12134_3_gram54_left := by decide +kernel

private def box12134_3_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_3_gram54_run0 0 0 3 9 (63937605559042) true).map Grid.toRows)
private def box12134_3_gram54_right : Option (Grid 12) := box12134_3_gram54_rightRows.map Grid.ofRows
private theorem box12134_3_gram54_right_eq : splitChild? row12134Orientation.signs box12134_3_gram54_run0 0 0 3 9 (63937605559042) true = box12134_3_gram54_right := by decide +kernel

private def box12134_3_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_3_gram54_left.bind (run row12134Orientation.signs 18 0xb0a4b394a074b49340314310403143bab39443104031431043bab39440314310403143b9))).map Grid.toRows)
private def box12134_3_gram55_run0 : Option (Grid 12) := box12134_3_gram55_run0Rows.map Grid.ofRows
private theorem box12134_3_gram55_run0_eq : (box12134_3_gram54_left.bind (run row12134Orientation.signs 18 0xb0a4b394a074b49340314310403143bab39443104031431043bab39440314310403143b9)) = box12134_3_gram55_run0 := by decide +kernel

private theorem box12134_3_gram55_run : box12134_3_gram54_left.bind (run row12134Orientation.signs 18 0xb0a4b394a074b49340314310403143bab39443104031431043bab39440314310403143b9) = box12134_3_gram55_run0 :=
  box12134_3_gram55_run0_eq

private def box12134_3_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_3_gram55_run0 0 0 9 10 (63937605559042) false).map Grid.toRows)
private def box12134_3_gram55_left : Option (Grid 12) := box12134_3_gram55_leftRows.map Grid.ofRows
private theorem box12134_3_gram55_left_eq : splitChild? row12134Orientation.signs box12134_3_gram55_run0 0 0 9 10 (63937605559042) false = box12134_3_gram55_left := by decide +kernel

private def box12134_3_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_3_gram55_run0 0 0 9 10 (63937605559042) true).map Grid.toRows)
private def box12134_3_gram55_right : Option (Grid 12) := box12134_3_gram55_rightRows.map Grid.ofRows
private theorem box12134_3_gram55_right_eq : splitChild? row12134Orientation.signs box12134_3_gram55_run0 0 0 9 10 (63937605559042) true = box12134_3_gram55_right := by decide +kernel

private def box12134_3_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_3_gram55_left.bind (run row12134Orientation.signs 32 0xb076b7a4b0847084807474838473b75370434031874084b9b8a9b4a953a995b853a84398a9b4b894a894b7a3a89384b9b4a9a9b4b894b39484b9b4a95398a9b4b8948493431084b9b4a9b8a3))).map Grid.toRows)
private def box12134_3_gram56_run0 : Option (Grid 12) := box12134_3_gram56_run0Rows.map Grid.ofRows
private theorem box12134_3_gram56_run0_eq : (box12134_3_gram55_left.bind (run row12134Orientation.signs 32 0xb076b7a4b0847084807474838473b75370434031874084b9b8a9b4a953a995b853a84398a9b4b894a894b7a3a89384b9b4a9a9b4b894b39484b9b4a95398a9b4b8948493431084b9b4a9b8a3)) = box12134_3_gram56_run0 := by decide +kernel

private def box12134_3_gram56_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_3_gram56_run0.bind (run row12134Orientation.signs 6 0xb076b7a4b084708480747483))).map Grid.toRows)
private def box12134_3_gram56_run32 : Option (Grid 12) := box12134_3_gram56_run32Rows.map Grid.ofRows
private theorem box12134_3_gram56_run32_eq : (box12134_3_gram56_run0.bind (run row12134Orientation.signs 6 0xb076b7a4b084708480747483)) = box12134_3_gram56_run32 := by decide +kernel

private theorem box12134_3_gram56_run : box12134_3_gram55_left.bind (run row12134Orientation.signs 38 0xb076b7a4b0847084807474838473b75370434031874084b9b8a9b4a953a995b853a84398a9b4b894a894b7a3a89384b9b4a9a9b4b894b39484b9b4a95398a9b4b8948493431084b9b4a9b8a3) = box12134_3_gram56_run32 :=
  run_from_eq row12134Orientation.signs 32 6 0xb076b7a4b0847084807474838473b75370434031874084b9b8a9b4a953a995b853a84398a9b4b894a894b7a3a89384b9b4a9a9b4b894b39484b9b4a95398a9b4b8948493431084b9b4a9b8a3 box12134_3_gram56_run0_eq (box12134_3_gram56_run32_eq)

def box12134_3_gram56 : Tree 12 := .close 38 0xb076b7a4b0847084807474838473b75370434031874084b9b8a9b4a953a995b853a84398a9b4b894a894b7a3a89384b9b4a9a9b4b894b39484b9b4a95398a9b4b8948493431084b9b4a9b8a3
private theorem box12134_3_gram56_checked : box12134_3_gram56.checkToFrom row12134Orientation.signs (fun _ => false) box12134_3_gram55_left = true :=
  Tree.checkToFrom_close_eq box12134_3_gram56_run (by decide +kernel)

private def box12134_3_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_3_gram55_right.bind (run row12134Orientation.signs 1 0x4310))).map Grid.toRows)
private def box12134_3_gram57_run0 : Option (Grid 12) := box12134_3_gram57_run0Rows.map Grid.ofRows
private theorem box12134_3_gram57_run0_eq : (box12134_3_gram55_right.bind (run row12134Orientation.signs 1 0x4310)) = box12134_3_gram57_run0 := by decide +kernel

private theorem box12134_3_gram57_run : box12134_3_gram55_right.bind (run row12134Orientation.signs 1 0x4310) = box12134_3_gram57_run0 :=
  box12134_3_gram57_run0_eq

private def box12134_3_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_3_gram57_run0 0 0 3 10 (-40382935357843) false).map Grid.toRows)
private def box12134_3_gram57_left : Option (Grid 12) := box12134_3_gram57_leftRows.map Grid.ofRows
private theorem box12134_3_gram57_left_eq : splitChild? row12134Orientation.signs box12134_3_gram57_run0 0 0 3 10 (-40382935357843) false = box12134_3_gram57_left := by decide +kernel

private def box12134_3_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_3_gram57_run0 0 0 3 10 (-40382935357843) true).map Grid.toRows)
private def box12134_3_gram57_right : Option (Grid 12) := box12134_3_gram57_rightRows.map Grid.ofRows
private theorem box12134_3_gram57_right_eq : splitChild? row12134Orientation.signs box12134_3_gram57_run0 0 0 3 10 (-40382935357843) true = box12134_3_gram57_right := by decide +kernel

private def box12134_3_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_3_gram57_left.bind (run row12134Orientation.signs 3 0xa3b9b3a7b7a3))).map Grid.toRows)
private def box12134_3_gram58_run0 : Option (Grid 12) := box12134_3_gram58_run0Rows.map Grid.ofRows
private theorem box12134_3_gram58_run0_eq : (box12134_3_gram57_left.bind (run row12134Orientation.signs 3 0xa3b9b3a7b7a3)) = box12134_3_gram58_run0 := by decide +kernel

private theorem box12134_3_gram58_run : box12134_3_gram57_left.bind (run row12134Orientation.signs 3 0xa3b9b3a7b7a3) = box12134_3_gram58_run0 :=
  box12134_3_gram58_run0_eq

def box12134_3_gram58 : Tree 12 := .close 3 0xa3b9b3a7b7a3
private theorem box12134_3_gram58_checked : box12134_3_gram58.checkToFrom row12134Orientation.signs (fun _ => false) box12134_3_gram57_left = true :=
  Tree.checkToFrom_close_eq box12134_3_gram58_run (by decide +kernel)

private def box12134_3_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_3_gram57_right.bind (run row12134Orientation.signs 19 0xb84084b9b076b0a4b894b7a3b4a370434031431084b9b894b394b4a38493a073403143bab3a7))).map Grid.toRows)
private def box12134_3_gram59_run0 : Option (Grid 12) := box12134_3_gram59_run0Rows.map Grid.ofRows
private theorem box12134_3_gram59_run0_eq : (box12134_3_gram57_right.bind (run row12134Orientation.signs 19 0xb84084b9b076b0a4b894b7a3b4a370434031431084b9b894b394b4a38493a073403143bab3a7)) = box12134_3_gram59_run0 := by decide +kernel

private theorem box12134_3_gram59_run : box12134_3_gram57_right.bind (run row12134Orientation.signs 19 0xb84084b9b076b0a4b894b7a3b4a370434031431084b9b894b394b4a38493a073403143bab3a7) = box12134_3_gram59_run0 :=
  box12134_3_gram59_run0_eq

def box12134_3_gram59 : Tree 12 := .close 19 0xb84084b9b076b0a4b894b7a3b4a370434031431084b9b894b394b4a38493a073403143bab3a7
private theorem box12134_3_gram59_checked : box12134_3_gram59.checkToFrom row12134Orientation.signs (fun _ => false) box12134_3_gram57_right = true :=
  Tree.checkToFrom_close_eq box12134_3_gram59_run (by decide +kernel)

def box12134_3_gram57 : Tree 12 := .split 1 0x4310 3 10 (-40382935357843) box12134_3_gram58 box12134_3_gram59
private theorem box12134_3_gram57_checked : box12134_3_gram57.checkToFrom row12134Orientation.signs (fun _ => false) box12134_3_gram55_right = true :=
  Tree.checkToFrom_split_eq box12134_3_gram57_run box12134_3_gram57_left_eq box12134_3_gram57_right_eq box12134_3_gram58_checked box12134_3_gram59_checked

def box12134_3_gram55 : Tree 12 := .split 18 0xb0a4b394a074b49340314310403143bab39443104031431043bab39440314310403143b9 9 10 (63937605559042) box12134_3_gram56 box12134_3_gram57
private theorem box12134_3_gram55_checked : box12134_3_gram55.checkToFrom row12134Orientation.signs (fun _ => false) box12134_3_gram54_left = true :=
  Tree.checkToFrom_split_eq box12134_3_gram55_run box12134_3_gram55_left_eq box12134_3_gram55_right_eq box12134_3_gram56_checked box12134_3_gram57_checked

private theorem box12134_3_gram60_run : box12134_3_gram54_right.bind (run row12134Orientation.signs 0 0x0) = box12134_3_gram54_right :=
  run_from_zero row12134Orientation.signs 0 box12134_3_gram54_right

private def box12134_3_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_3_gram54_right 0 0 9 10 (63937605559042) false).map Grid.toRows)
private def box12134_3_gram60_left : Option (Grid 12) := box12134_3_gram60_leftRows.map Grid.ofRows
private theorem box12134_3_gram60_left_eq : splitChild? row12134Orientation.signs box12134_3_gram54_right 0 0 9 10 (63937605559042) false = box12134_3_gram60_left := by decide +kernel

private def box12134_3_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_3_gram54_right 0 0 9 10 (63937605559042) true).map Grid.toRows)
private def box12134_3_gram60_right : Option (Grid 12) := box12134_3_gram60_rightRows.map Grid.ofRows
private theorem box12134_3_gram60_right_eq : splitChild? row12134Orientation.signs box12134_3_gram54_right 0 0 9 10 (63937605559042) true = box12134_3_gram60_right := by decide +kernel

private def box12134_3_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_3_gram60_left.bind (run row12134Orientation.signs 32 0xb3a9b3a793a7a397a9b493a4b394a3949783974387404310b4a943a9a9b4b7949783704340318740431084b9b4a943a9a9b440314310b4a943a9a9b44031b8a9b4a943a9a9b4b4a997a4))).map Grid.toRows)
private def box12134_3_gram61_run0 : Option (Grid 12) := box12134_3_gram61_run0Rows.map Grid.ofRows
private theorem box12134_3_gram61_run0_eq : (box12134_3_gram60_left.bind (run row12134Orientation.signs 32 0xb3a9b3a793a7a397a9b493a4b394a3949783974387404310b4a943a9a9b4b7949783704340318740431084b9b4a943a9a9b440314310b4a943a9a9b44031b8a9b4a943a9a9b4b4a997a4)) = box12134_3_gram61_run0 := by decide +kernel

private def box12134_3_gram61_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_3_gram61_run0.bind (run row12134Orientation.signs 5 0xb3a9b3a793a7a397a9b4))).map Grid.toRows)
private def box12134_3_gram61_run32 : Option (Grid 12) := box12134_3_gram61_run32Rows.map Grid.ofRows
private theorem box12134_3_gram61_run32_eq : (box12134_3_gram61_run0.bind (run row12134Orientation.signs 5 0xb3a9b3a793a7a397a9b4)) = box12134_3_gram61_run32 := by decide +kernel

private theorem box12134_3_gram61_run : box12134_3_gram60_left.bind (run row12134Orientation.signs 37 0xb3a9b3a793a7a397a9b493a4b394a3949783974387404310b4a943a9a9b4b7949783704340318740431084b9b4a943a9a9b440314310b4a943a9a9b44031b8a9b4a943a9a9b4b4a997a4) = box12134_3_gram61_run32 :=
  run_from_eq row12134Orientation.signs 32 5 0xb3a9b3a793a7a397a9b493a4b394a3949783974387404310b4a943a9a9b4b7949783704340318740431084b9b4a943a9a9b440314310b4a943a9a9b44031b8a9b4a943a9a9b4b4a997a4 box12134_3_gram61_run0_eq (box12134_3_gram61_run32_eq)

def box12134_3_gram61 : Tree 12 := .close 37 0xb3a9b3a793a7a397a9b493a4b394a3949783974387404310b4a943a9a9b4b7949783704340318740431084b9b4a943a9a9b440314310b4a943a9a9b44031b8a9b4a943a9a9b4b4a997a4
private theorem box12134_3_gram61_checked : box12134_3_gram61.checkToFrom row12134Orientation.signs (fun _ => false) box12134_3_gram60_left = true :=
  Tree.checkToFrom_close_eq box12134_3_gram61_run (by decide +kernel)

private def box12134_3_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_3_gram60_right.bind (run row12134Orientation.signs 25 0x849340314310403143bab394431040314310403143104031431043bab3a9b3944031431043bab394403143104031b4a943a9))).map Grid.toRows)
private def box12134_3_gram62_run0 : Option (Grid 12) := box12134_3_gram62_run0Rows.map Grid.ofRows
private theorem box12134_3_gram62_run0_eq : (box12134_3_gram60_right.bind (run row12134Orientation.signs 25 0x849340314310403143bab394431040314310403143104031431043bab3a9b3944031431043bab394403143104031b4a943a9)) = box12134_3_gram62_run0 := by decide +kernel

private theorem box12134_3_gram62_run : box12134_3_gram60_right.bind (run row12134Orientation.signs 25 0x849340314310403143bab394431040314310403143104031431043bab3a9b3944031431043bab394403143104031b4a943a9) = box12134_3_gram62_run0 :=
  box12134_3_gram62_run0_eq

private def box12134_3_gram62_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_3_gram62_run0 0 0 3 9 (87492275760242) false).map Grid.toRows)
private def box12134_3_gram62_left : Option (Grid 12) := box12134_3_gram62_leftRows.map Grid.ofRows
private theorem box12134_3_gram62_left_eq : splitChild? row12134Orientation.signs box12134_3_gram62_run0 0 0 3 9 (87492275760242) false = box12134_3_gram62_left := by decide +kernel

private def box12134_3_gram62_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_3_gram62_run0 0 0 3 9 (87492275760242) true).map Grid.toRows)
private def box12134_3_gram62_right : Option (Grid 12) := box12134_3_gram62_rightRows.map Grid.ofRows
private theorem box12134_3_gram62_right_eq : splitChild? row12134Orientation.signs box12134_3_gram62_run0 0 0 3 9 (87492275760242) true = box12134_3_gram62_right := by decide +kernel

private def box12134_3_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_3_gram62_left.bind (run row12134Orientation.signs 21 0x304143baa3b9b3a7b794b394a394b49397838740431043bab3a7b794b394a39484939783403187404310))).map Grid.toRows)
private def box12134_3_gram63_run0 : Option (Grid 12) := box12134_3_gram63_run0Rows.map Grid.ofRows
private theorem box12134_3_gram63_run0_eq : (box12134_3_gram62_left.bind (run row12134Orientation.signs 21 0x304143baa3b9b3a7b794b394a394b49397838740431043bab3a7b794b394a39484939783403187404310)) = box12134_3_gram63_run0 := by decide +kernel

private theorem box12134_3_gram63_run : box12134_3_gram62_left.bind (run row12134Orientation.signs 21 0x304143baa3b9b3a7b794b394a394b49397838740431043bab3a7b794b394a39484939783403187404310) = box12134_3_gram63_run0 :=
  box12134_3_gram63_run0_eq

def box12134_3_gram63 : Tree 12 := .close 21 0x304143baa3b9b3a7b794b394a394b49397838740431043bab3a7b794b394a39484939783403187404310
private theorem box12134_3_gram63_checked : box12134_3_gram63.checkToFrom row12134Orientation.signs (fun _ => false) box12134_3_gram62_left = true :=
  Tree.checkToFrom_close_eq box12134_3_gram63_run (by decide +kernel)

private def box12134_3_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_3_gram62_right.bind (run row12134Orientation.signs 7 0x304143bab3a7b794a39497838740))).map Grid.toRows)
private def box12134_3_gram64_run0 : Option (Grid 12) := box12134_3_gram64_run0Rows.map Grid.ofRows
private theorem box12134_3_gram64_run0_eq : (box12134_3_gram62_right.bind (run row12134Orientation.signs 7 0x304143bab3a7b794a39497838740)) = box12134_3_gram64_run0 := by decide +kernel

private theorem box12134_3_gram64_run : box12134_3_gram62_right.bind (run row12134Orientation.signs 7 0x304143bab3a7b794a39497838740) = box12134_3_gram64_run0 :=
  box12134_3_gram64_run0_eq

def box12134_3_gram64 : Tree 12 := .close 7 0x304143bab3a7b794a39497838740
private theorem box12134_3_gram64_checked : box12134_3_gram64.checkToFrom row12134Orientation.signs (fun _ => false) box12134_3_gram62_right = true :=
  Tree.checkToFrom_close_eq box12134_3_gram64_run (by decide +kernel)

def box12134_3_gram62 : Tree 12 := .split 25 0x849340314310403143bab394431040314310403143104031431043bab3a9b3944031431043bab394403143104031b4a943a9 3 9 (87492275760242) box12134_3_gram63 box12134_3_gram64
private theorem box12134_3_gram62_checked : box12134_3_gram62.checkToFrom row12134Orientation.signs (fun _ => false) box12134_3_gram60_right = true :=
  Tree.checkToFrom_split_eq box12134_3_gram62_run box12134_3_gram62_left_eq box12134_3_gram62_right_eq box12134_3_gram63_checked box12134_3_gram64_checked

def box12134_3_gram60 : Tree 12 := .split 0 0x0 9 10 (63937605559042) box12134_3_gram61 box12134_3_gram62
private theorem box12134_3_gram60_checked : box12134_3_gram60.checkToFrom row12134Orientation.signs (fun _ => false) box12134_3_gram54_right = true :=
  Tree.checkToFrom_split_eq box12134_3_gram60_run box12134_3_gram60_left_eq box12134_3_gram60_right_eq box12134_3_gram61_checked box12134_3_gram62_checked

def box12134_3_gram54 : Tree 12 := .split 1 0xb3a7 3 9 (63937605559042) box12134_3_gram55 box12134_3_gram60
private theorem box12134_3_gram54_checked : box12134_3_gram54.checkToFrom row12134Orientation.signs (fun _ => false) box12134_3_gram40_right = true :=
  Tree.checkToFrom_split_eq box12134_3_gram54_run box12134_3_gram54_left_eq box12134_3_gram54_right_eq box12134_3_gram55_checked box12134_3_gram60_checked

def box12134_3_gram40 : Tree 12 := .split 2 0xb4a997a4 3 10 (-63937605559043) box12134_3_gram41 box12134_3_gram54
private theorem box12134_3_gram40_checked : box12134_3_gram40.checkToFrom row12134Orientation.signs (fun _ => false) box12134_3_gram39_left = true :=
  Tree.checkToFrom_split_eq box12134_3_gram40_run box12134_3_gram40_left_eq box12134_3_gram40_right_eq box12134_3_gram41_checked box12134_3_gram54_checked

private def box12134_3_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_3_gram39_right.bind (run row12134Orientation.signs 1 0x91a4))).map Grid.toRows)
private def box12134_3_gram65_run0 : Option (Grid 12) := box12134_3_gram65_run0Rows.map Grid.ofRows
private theorem box12134_3_gram65_run0_eq : (box12134_3_gram39_right.bind (run row12134Orientation.signs 1 0x91a4)) = box12134_3_gram65_run0 := by decide +kernel

private theorem box12134_3_gram65_run : box12134_3_gram39_right.bind (run row12134Orientation.signs 1 0x91a4) = box12134_3_gram65_run0 :=
  box12134_3_gram65_run0_eq

private def box12134_3_gram65_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_3_gram65_run0 0 0 3 10 (-63937605559043) false).map Grid.toRows)
private def box12134_3_gram65_left : Option (Grid 12) := box12134_3_gram65_leftRows.map Grid.ofRows
private theorem box12134_3_gram65_left_eq : splitChild? row12134Orientation.signs box12134_3_gram65_run0 0 0 3 10 (-63937605559043) false = box12134_3_gram65_left := by decide +kernel

private def box12134_3_gram65_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_3_gram65_run0 0 0 3 10 (-63937605559043) true).map Grid.toRows)
private def box12134_3_gram65_right : Option (Grid 12) := box12134_3_gram65_rightRows.map Grid.ofRows
private theorem box12134_3_gram65_right_eq : splitChild? row12134Orientation.signs box12134_3_gram65_run0 0 0 3 10 (-63937605559043) true = box12134_3_gram65_right := by decide +kernel

private theorem box12134_3_gram66_run : box12134_3_gram65_left.bind (run row12134Orientation.signs 0 0x0) = box12134_3_gram65_left :=
  run_from_zero row12134Orientation.signs 0 box12134_3_gram65_left

private def box12134_3_gram66_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_3_gram65_left 0 0 9 10 (158156286363844) false).map Grid.toRows)
private def box12134_3_gram66_left : Option (Grid 12) := box12134_3_gram66_leftRows.map Grid.ofRows
private theorem box12134_3_gram66_left_eq : splitChild? row12134Orientation.signs box12134_3_gram65_left 0 0 9 10 (158156286363844) false = box12134_3_gram66_left := by decide +kernel

private def box12134_3_gram66_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_3_gram65_left 0 0 9 10 (158156286363844) true).map Grid.toRows)
private def box12134_3_gram66_right : Option (Grid 12) := box12134_3_gram66_rightRows.map Grid.ofRows
private theorem box12134_3_gram66_right_eq : splitChild? row12134Orientation.signs box12134_3_gram65_left 0 0 9 10 (158156286363844) true = box12134_3_gram66_right := by decide +kernel

private def box12134_3_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_3_gram66_left.bind (run row12134Orientation.signs 2 0x97bab4a9))).map Grid.toRows)
private def box12134_3_gram67_run0 : Option (Grid 12) := box12134_3_gram67_run0Rows.map Grid.ofRows
private theorem box12134_3_gram67_run0_eq : (box12134_3_gram66_left.bind (run row12134Orientation.signs 2 0x97bab4a9)) = box12134_3_gram67_run0 := by decide +kernel

private theorem box12134_3_gram67_run : box12134_3_gram66_left.bind (run row12134Orientation.signs 2 0x97bab4a9) = box12134_3_gram67_run0 :=
  box12134_3_gram67_run0_eq

private def box12134_3_gram67_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_3_gram67_run0 0 0 3 9 (63937605559042) false).map Grid.toRows)
private def box12134_3_gram67_left : Option (Grid 12) := box12134_3_gram67_leftRows.map Grid.ofRows
private theorem box12134_3_gram67_left_eq : splitChild? row12134Orientation.signs box12134_3_gram67_run0 0 0 3 9 (63937605559042) false = box12134_3_gram67_left := by decide +kernel

private def box12134_3_gram67_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_3_gram67_run0 0 0 3 9 (63937605559042) true).map Grid.toRows)
private def box12134_3_gram67_right : Option (Grid 12) := box12134_3_gram67_rightRows.map Grid.ofRows
private theorem box12134_3_gram67_right_eq : splitChild? row12134Orientation.signs box12134_3_gram67_run0 0 0 3 9 (63937605559042) true = box12134_3_gram67_right := by decide +kernel

private def box12134_3_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_3_gram67_left.bind (run row12134Orientation.signs 1 0xb398))).map Grid.toRows)
private def box12134_3_gram68_run0 : Option (Grid 12) := box12134_3_gram68_run0Rows.map Grid.ofRows
private theorem box12134_3_gram68_run0_eq : (box12134_3_gram67_left.bind (run row12134Orientation.signs 1 0xb398)) = box12134_3_gram68_run0 := by decide +kernel

private theorem box12134_3_gram68_run : box12134_3_gram67_left.bind (run row12134Orientation.signs 1 0xb398) = box12134_3_gram68_run0 :=
  box12134_3_gram68_run0_eq

private def box12134_3_gram68_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_3_gram68_run0 0 0 3 10 (-87492275760244) false).map Grid.toRows)
private def box12134_3_gram68_left : Option (Grid 12) := box12134_3_gram68_leftRows.map Grid.ofRows
private theorem box12134_3_gram68_left_eq : splitChild? row12134Orientation.signs box12134_3_gram68_run0 0 0 3 10 (-87492275760244) false = box12134_3_gram68_left := by decide +kernel

private def box12134_3_gram68_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_3_gram68_run0 0 0 3 10 (-87492275760244) true).map Grid.toRows)
private def box12134_3_gram68_right : Option (Grid 12) := box12134_3_gram68_rightRows.map Grid.ofRows
private theorem box12134_3_gram68_right_eq : splitChild? row12134Orientation.signs box12134_3_gram68_run0 0 0 3 10 (-87492275760244) true = box12134_3_gram68_right := by decide +kernel

private def box12134_3_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_3_gram68_left.bind (run row12134Orientation.signs 14 0x93bab39487a3a89343bab39443bab39443bab39443bab39443bab3a7))).map Grid.toRows)
private def box12134_3_gram69_run0 : Option (Grid 12) := box12134_3_gram69_run0Rows.map Grid.ofRows
private theorem box12134_3_gram69_run0_eq : (box12134_3_gram68_left.bind (run row12134Orientation.signs 14 0x93bab39487a3a89343bab39443bab39443bab39443bab39443bab3a7)) = box12134_3_gram69_run0 := by decide +kernel

private theorem box12134_3_gram69_run : box12134_3_gram68_left.bind (run row12134Orientation.signs 14 0x93bab39487a3a89343bab39443bab39443bab39443bab39443bab3a7) = box12134_3_gram69_run0 :=
  box12134_3_gram69_run0_eq

private def box12134_3_gram69_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_3_gram69_run0 0 0 9 10 (134601616162643) false).map Grid.toRows)
private def box12134_3_gram69_left : Option (Grid 12) := box12134_3_gram69_leftRows.map Grid.ofRows
private theorem box12134_3_gram69_left_eq : splitChild? row12134Orientation.signs box12134_3_gram69_run0 0 0 9 10 (134601616162643) false = box12134_3_gram69_left := by decide +kernel

private def box12134_3_gram69_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_3_gram69_run0 0 0 9 10 (134601616162643) true).map Grid.toRows)
private def box12134_3_gram69_right : Option (Grid 12) := box12134_3_gram69_rightRows.map Grid.ofRows
private theorem box12134_3_gram69_right_eq : splitChild? row12134Orientation.signs box12134_3_gram69_run0 0 0 9 10 (134601616162643) true = box12134_3_gram69_right := by decide +kernel

private def box12134_3_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_3_gram69_left.bind (run row12134Orientation.signs 5 0xa3b9b3a993a797a39783))).map Grid.toRows)
private def box12134_3_gram70_run0 : Option (Grid 12) := box12134_3_gram70_run0Rows.map Grid.ofRows
private theorem box12134_3_gram70_run0_eq : (box12134_3_gram69_left.bind (run row12134Orientation.signs 5 0xa3b9b3a993a797a39783)) = box12134_3_gram70_run0 := by decide +kernel

private theorem box12134_3_gram70_run : box12134_3_gram69_left.bind (run row12134Orientation.signs 5 0xa3b9b3a993a797a39783) = box12134_3_gram70_run0 :=
  box12134_3_gram70_run0_eq

def box12134_3_gram70 : Tree 12 := .close 5 0xa3b9b3a993a797a39783
private theorem box12134_3_gram70_checked : box12134_3_gram70.checkToFrom row12134Orientation.signs (fun _ => false) box12134_3_gram69_left = true :=
  Tree.checkToFrom_close_eq box12134_3_gram70_run (by decide +kernel)

private def box12134_3_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_3_gram69_right.bind (run row12134Orientation.signs 4 0x304143b9b4a943a9))).map Grid.toRows)
private def box12134_3_gram71_run0 : Option (Grid 12) := box12134_3_gram71_run0Rows.map Grid.ofRows
private theorem box12134_3_gram71_run0_eq : (box12134_3_gram69_right.bind (run row12134Orientation.signs 4 0x304143b9b4a943a9)) = box12134_3_gram71_run0 := by decide +kernel

private theorem box12134_3_gram71_run : box12134_3_gram69_right.bind (run row12134Orientation.signs 4 0x304143b9b4a943a9) = box12134_3_gram71_run0 :=
  box12134_3_gram71_run0_eq

def box12134_3_gram71 : Tree 12 := .close 4 0x304143b9b4a943a9
private theorem box12134_3_gram71_checked : box12134_3_gram71.checkToFrom row12134Orientation.signs (fun _ => false) box12134_3_gram69_right = true :=
  Tree.checkToFrom_close_eq box12134_3_gram71_run (by decide +kernel)

def box12134_3_gram69 : Tree 12 := .split 14 0x93bab39487a3a89343bab39443bab39443bab39443bab39443bab3a7 9 10 (134601616162643) box12134_3_gram70 box12134_3_gram71
private theorem box12134_3_gram69_checked : box12134_3_gram69.checkToFrom row12134Orientation.signs (fun _ => false) box12134_3_gram68_left = true :=
  Tree.checkToFrom_split_eq box12134_3_gram69_run box12134_3_gram69_left_eq box12134_3_gram69_right_eq box12134_3_gram70_checked box12134_3_gram71_checked

private def box12134_3_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_3_gram68_right.bind (run row12134Orientation.signs 15 0xb3a9a9b3b39493ba43a9b394431093bab39440314310403143ba43a9b3a7))).map Grid.toRows)
private def box12134_3_gram72_run0 : Option (Grid 12) := box12134_3_gram72_run0Rows.map Grid.ofRows
private theorem box12134_3_gram72_run0_eq : (box12134_3_gram68_right.bind (run row12134Orientation.signs 15 0xb3a9a9b3b39493ba43a9b394431093bab39440314310403143ba43a9b3a7)) = box12134_3_gram72_run0 := by decide +kernel

private theorem box12134_3_gram72_run : box12134_3_gram68_right.bind (run row12134Orientation.signs 15 0xb3a9a9b3b39493ba43a9b394431093bab39440314310403143ba43a9b3a7) = box12134_3_gram72_run0 :=
  box12134_3_gram72_run0_eq

def box12134_3_gram72 : Tree 12 := .close 15 0xb3a9a9b3b39493ba43a9b394431093bab39440314310403143ba43a9b3a7
private theorem box12134_3_gram72_checked : box12134_3_gram72.checkToFrom row12134Orientation.signs (fun _ => false) box12134_3_gram68_right = true :=
  Tree.checkToFrom_close_eq box12134_3_gram72_run (by decide +kernel)

def box12134_3_gram68 : Tree 12 := .split 1 0xb398 3 10 (-87492275760244) box12134_3_gram69 box12134_3_gram72
private theorem box12134_3_gram68_checked : box12134_3_gram68.checkToFrom row12134Orientation.signs (fun _ => false) box12134_3_gram67_left = true :=
  Tree.checkToFrom_split_eq box12134_3_gram68_run box12134_3_gram68_left_eq box12134_3_gram68_right_eq box12134_3_gram69_checked box12134_3_gram72_checked

private theorem box12134_3_gram73_run : box12134_3_gram67_right.bind (run row12134Orientation.signs 0 0x0) = box12134_3_gram67_right :=
  run_from_zero row12134Orientation.signs 0 box12134_3_gram67_right

private def box12134_3_gram73_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_3_gram67_right 0 0 3 9 (87492275760242) false).map Grid.toRows)
private def box12134_3_gram73_left : Option (Grid 12) := box12134_3_gram73_leftRows.map Grid.ofRows
private theorem box12134_3_gram73_left_eq : splitChild? row12134Orientation.signs box12134_3_gram67_right 0 0 3 9 (87492275760242) false = box12134_3_gram73_left := by decide +kernel

private def box12134_3_gram73_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_3_gram67_right 0 0 3 9 (87492275760242) true).map Grid.toRows)
private def box12134_3_gram73_right : Option (Grid 12) := box12134_3_gram73_rightRows.map Grid.ofRows
private theorem box12134_3_gram73_right_eq : splitChild? row12134Orientation.signs box12134_3_gram67_right 0 0 3 9 (87492275760242) true = box12134_3_gram73_right := by decide +kernel

private theorem box12134_3_gram74_run : box12134_3_gram73_left.bind (run row12134Orientation.signs 0 0x0) = box12134_3_gram73_left :=
  run_from_zero row12134Orientation.signs 0 box12134_3_gram73_left

private def box12134_3_gram74_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_3_gram73_left 0 0 3 10 (-87492275760244) false).map Grid.toRows)
private def box12134_3_gram74_left : Option (Grid 12) := box12134_3_gram74_leftRows.map Grid.ofRows
private theorem box12134_3_gram74_left_eq : splitChild? row12134Orientation.signs box12134_3_gram73_left 0 0 3 10 (-87492275760244) false = box12134_3_gram74_left := by decide +kernel

private def box12134_3_gram74_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_3_gram73_left 0 0 3 10 (-87492275760244) true).map Grid.toRows)
private def box12134_3_gram74_right : Option (Grid 12) := box12134_3_gram74_rightRows.map Grid.ofRows
private theorem box12134_3_gram74_right_eq : splitChild? row12134Orientation.signs box12134_3_gram73_left 0 0 3 10 (-87492275760244) true = box12134_3_gram74_right := by decide +kernel

private def box12134_3_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_3_gram74_left.bind (run row12134Orientation.signs 26 0x81a787a4a894719497a387a3849397814381a871847187318193917443ba91a4b394a1949783a1839183817343bab3a787a3a893))).map Grid.toRows)
private def box12134_3_gram75_run0 : Option (Grid 12) := box12134_3_gram75_run0Rows.map Grid.ofRows
private theorem box12134_3_gram75_run0_eq : (box12134_3_gram74_left.bind (run row12134Orientation.signs 26 0x81a787a4a894719497a387a3849397814381a871847187318193917443ba91a4b394a1949783a1839183817343bab3a787a3a893)) = box12134_3_gram75_run0 := by decide +kernel

private theorem box12134_3_gram75_run : box12134_3_gram74_left.bind (run row12134Orientation.signs 26 0x81a787a4a894719497a387a3849397814381a871847187318193917443ba91a4b394a1949783a1839183817343bab3a787a3a893) = box12134_3_gram75_run0 :=
  box12134_3_gram75_run0_eq

def box12134_3_gram75 : Tree 12 := .close 26 0x81a787a4a894719497a387a3849397814381a871847187318193917443ba91a4b394a1949783a1839183817343bab3a787a3a893
private theorem box12134_3_gram75_checked : box12134_3_gram75.checkToFrom row12134Orientation.signs (fun _ => false) box12134_3_gram74_left = true :=
  Tree.checkToFrom_close_eq box12134_3_gram75_run (by decide +kernel)

private def box12134_3_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_3_gram74_right.bind (run row12134Orientation.signs 7 0xa3b9b3a9b3944310403143a9b3a7))).map Grid.toRows)
private def box12134_3_gram76_run0 : Option (Grid 12) := box12134_3_gram76_run0Rows.map Grid.ofRows
private theorem box12134_3_gram76_run0_eq : (box12134_3_gram74_right.bind (run row12134Orientation.signs 7 0xa3b9b3a9b3944310403143a9b3a7)) = box12134_3_gram76_run0 := by decide +kernel

private theorem box12134_3_gram76_run : box12134_3_gram74_right.bind (run row12134Orientation.signs 7 0xa3b9b3a9b3944310403143a9b3a7) = box12134_3_gram76_run0 :=
  box12134_3_gram76_run0_eq

def box12134_3_gram76 : Tree 12 := .close 7 0xa3b9b3a9b3944310403143a9b3a7
private theorem box12134_3_gram76_checked : box12134_3_gram76.checkToFrom row12134Orientation.signs (fun _ => false) box12134_3_gram74_right = true :=
  Tree.checkToFrom_close_eq box12134_3_gram76_run (by decide +kernel)

def box12134_3_gram74 : Tree 12 := .split 0 0x0 3 10 (-87492275760244) box12134_3_gram75 box12134_3_gram76
private theorem box12134_3_gram74_checked : box12134_3_gram74.checkToFrom row12134Orientation.signs (fun _ => false) box12134_3_gram73_left = true :=
  Tree.checkToFrom_split_eq box12134_3_gram74_run box12134_3_gram74_left_eq box12134_3_gram74_right_eq box12134_3_gram75_checked box12134_3_gram76_checked

private def box12134_3_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_3_gram73_right.bind (run row12134Orientation.signs 1 0x8193))).map Grid.toRows)
private def box12134_3_gram77_run0 : Option (Grid 12) := box12134_3_gram77_run0Rows.map Grid.ofRows
private theorem box12134_3_gram77_run0_eq : (box12134_3_gram73_right.bind (run row12134Orientation.signs 1 0x8193)) = box12134_3_gram77_run0 := by decide +kernel

private theorem box12134_3_gram77_run : box12134_3_gram73_right.bind (run row12134Orientation.signs 1 0x8193) = box12134_3_gram77_run0 :=
  box12134_3_gram77_run0_eq

private def box12134_3_gram77_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_3_gram77_run0 0 0 3 10 (-87492275760244) false).map Grid.toRows)
private def box12134_3_gram77_left : Option (Grid 12) := box12134_3_gram77_leftRows.map Grid.ofRows
private theorem box12134_3_gram77_left_eq : splitChild? row12134Orientation.signs box12134_3_gram77_run0 0 0 3 10 (-87492275760244) false = box12134_3_gram77_left := by decide +kernel

private def box12134_3_gram77_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_3_gram77_run0 0 0 3 10 (-87492275760244) true).map Grid.toRows)
private def box12134_3_gram77_right : Option (Grid 12) := box12134_3_gram77_rightRows.map Grid.ofRows
private theorem box12134_3_gram77_right_eq : splitChild? row12134Orientation.signs box12134_3_gram77_run0 0 0 3 10 (-87492275760244) true = box12134_3_gram77_right := by decide +kernel

private def box12134_3_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_3_gram77_left.bind (run row12134Orientation.signs 14 0x10a3a093a031903191a4a183a073a871a19491837083817387a3a893))).map Grid.toRows)
private def box12134_3_gram78_run0 : Option (Grid 12) := box12134_3_gram78_run0Rows.map Grid.ofRows
private theorem box12134_3_gram78_run0_eq : (box12134_3_gram77_left.bind (run row12134Orientation.signs 14 0x10a3a093a031903191a4a183a073a871a19491837083817387a3a893)) = box12134_3_gram78_run0 := by decide +kernel

private theorem box12134_3_gram78_run : box12134_3_gram77_left.bind (run row12134Orientation.signs 14 0x10a3a093a031903191a4a183a073a871a19491837083817387a3a893) = box12134_3_gram78_run0 :=
  box12134_3_gram78_run0_eq

def box12134_3_gram78 : Tree 12 := .close 14 0x10a3a093a031903191a4a183a073a871a19491837083817387a3a893
private theorem box12134_3_gram78_checked : box12134_3_gram78.checkToFrom row12134Orientation.signs (fun _ => false) box12134_3_gram77_left = true :=
  Tree.checkToFrom_close_eq box12134_3_gram78_run (by decide +kernel)

private def box12134_3_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_3_gram77_right.bind (run row12134Orientation.signs 32 0x817487a384938193914381a0a8904310439890a4a09490a3a093a073847140318490431090a470848493a073a04140314310a194918370838173403143ba43a9b3a787a3a893))).map Grid.toRows)
private def box12134_3_gram79_run0 : Option (Grid 12) := box12134_3_gram79_run0Rows.map Grid.ofRows
private theorem box12134_3_gram79_run0_eq : (box12134_3_gram77_right.bind (run row12134Orientation.signs 32 0x817487a384938193914381a0a8904310439890a4a09490a3a093a073847140318490431090a470848493a073a04140314310a194918370838173403143ba43a9b3a787a3a893)) = box12134_3_gram79_run0 := by decide +kernel

private def box12134_3_gram79_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_3_gram79_run0.bind (run row12134Orientation.signs 3 0x817487a38493))).map Grid.toRows)
private def box12134_3_gram79_run32 : Option (Grid 12) := box12134_3_gram79_run32Rows.map Grid.ofRows
private theorem box12134_3_gram79_run32_eq : (box12134_3_gram79_run0.bind (run row12134Orientation.signs 3 0x817487a38493)) = box12134_3_gram79_run32 := by decide +kernel

private theorem box12134_3_gram79_run : box12134_3_gram77_right.bind (run row12134Orientation.signs 35 0x817487a384938193914381a0a8904310439890a4a09490a3a093a073847140318490431090a470848493a073a04140314310a194918370838173403143ba43a9b3a787a3a893) = box12134_3_gram79_run32 :=
  run_from_eq row12134Orientation.signs 32 3 0x817487a384938193914381a0a8904310439890a4a09490a3a093a073847140318490431090a470848493a073a04140314310a194918370838173403143ba43a9b3a787a3a893 box12134_3_gram79_run0_eq (box12134_3_gram79_run32_eq)

def box12134_3_gram79 : Tree 12 := .close 35 0x817487a384938193914381a0a8904310439890a4a09490a3a093a073847140318490431090a470848493a073a04140314310a194918370838173403143ba43a9b3a787a3a893
private theorem box12134_3_gram79_checked : box12134_3_gram79.checkToFrom row12134Orientation.signs (fun _ => false) box12134_3_gram77_right = true :=
  Tree.checkToFrom_close_eq box12134_3_gram79_run (by decide +kernel)

def box12134_3_gram77 : Tree 12 := .split 1 0x8193 3 10 (-87492275760244) box12134_3_gram78 box12134_3_gram79
private theorem box12134_3_gram77_checked : box12134_3_gram77.checkToFrom row12134Orientation.signs (fun _ => false) box12134_3_gram73_right = true :=
  Tree.checkToFrom_split_eq box12134_3_gram77_run box12134_3_gram77_left_eq box12134_3_gram77_right_eq box12134_3_gram78_checked box12134_3_gram79_checked

def box12134_3_gram73 : Tree 12 := .split 0 0x0 3 9 (87492275760242) box12134_3_gram74 box12134_3_gram77
private theorem box12134_3_gram73_checked : box12134_3_gram73.checkToFrom row12134Orientation.signs (fun _ => false) box12134_3_gram67_right = true :=
  Tree.checkToFrom_split_eq box12134_3_gram73_run box12134_3_gram73_left_eq box12134_3_gram73_right_eq box12134_3_gram74_checked box12134_3_gram77_checked

def box12134_3_gram67 : Tree 12 := .split 2 0x97bab4a9 3 9 (63937605559042) box12134_3_gram68 box12134_3_gram73
private theorem box12134_3_gram67_checked : box12134_3_gram67.checkToFrom row12134Orientation.signs (fun _ => false) box12134_3_gram66_left = true :=
  Tree.checkToFrom_split_eq box12134_3_gram67_run box12134_3_gram67_left_eq box12134_3_gram67_right_eq box12134_3_gram68_checked box12134_3_gram73_checked

private def box12134_3_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_3_gram66_right.bind (run row12134Orientation.signs 32 0x817397bab76575b4917487a354b997a8a89595809031917497ba97a8b76575b487a354b9a895b495958050989031917497ba97a8b76575b487a3a895b49595ba84ba54ba54b9b4a991a4a194))).map Grid.toRows)
private def box12134_3_gram80_run0 : Option (Grid 12) := box12134_3_gram80_run0Rows.map Grid.ofRows
private theorem box12134_3_gram80_run0_eq : (box12134_3_gram66_right.bind (run row12134Orientation.signs 32 0x817397bab76575b4917487a354b997a8a89595809031917497ba97a8b76575b487a354b9a895b495958050989031917497ba97a8b76575b487a3a895b49595ba84ba54ba54b9b4a991a4a194)) = box12134_3_gram80_run0 := by decide +kernel

private def box12134_3_gram80_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_3_gram80_run0.bind (run row12134Orientation.signs 6 0x817397bab76575b4917487a3))).map Grid.toRows)
private def box12134_3_gram80_run32 : Option (Grid 12) := box12134_3_gram80_run32Rows.map Grid.ofRows
private theorem box12134_3_gram80_run32_eq : (box12134_3_gram80_run0.bind (run row12134Orientation.signs 6 0x817397bab76575b4917487a3)) = box12134_3_gram80_run32 := by decide +kernel

private theorem box12134_3_gram80_run : box12134_3_gram66_right.bind (run row12134Orientation.signs 38 0x817397bab76575b4917487a354b997a8a89595809031917497ba97a8b76575b487a354b9a895b495958050989031917497ba97a8b76575b487a3a895b49595ba84ba54ba54b9b4a991a4a194) = box12134_3_gram80_run32 :=
  run_from_eq row12134Orientation.signs 32 6 0x817397bab76575b4917487a354b997a8a89595809031917497ba97a8b76575b487a354b9a895b495958050989031917497ba97a8b76575b487a3a895b49595ba84ba54ba54b9b4a991a4a194 box12134_3_gram80_run0_eq (box12134_3_gram80_run32_eq)

private def box12134_3_gram80_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_3_gram80_run32 0 0 3 9 (63937605559042) false).map Grid.toRows)
private def box12134_3_gram80_left : Option (Grid 12) := box12134_3_gram80_leftRows.map Grid.ofRows
private theorem box12134_3_gram80_left_eq : splitChild? row12134Orientation.signs box12134_3_gram80_run32 0 0 3 9 (63937605559042) false = box12134_3_gram80_left := by decide +kernel

private def box12134_3_gram80_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_3_gram80_run32 0 0 3 9 (63937605559042) true).map Grid.toRows)
private def box12134_3_gram80_right : Option (Grid 12) := box12134_3_gram80_rightRows.map Grid.ofRows
private theorem box12134_3_gram80_right_eq : splitChild? row12134Orientation.signs box12134_3_gram80_run32 0 0 3 9 (63937605559042) true = box12134_3_gram80_right := by decide +kernel

private def box12134_3_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_3_gram80_left.bind (run row12134Orientation.signs 21 0xa095a9b395b393baa3b953b9b398b3a7b895b754958054b990319580917497839031917487a3a8939783))).map Grid.toRows)
private def box12134_3_gram81_run0 : Option (Grid 12) := box12134_3_gram81_run0Rows.map Grid.ofRows
private theorem box12134_3_gram81_run0_eq : (box12134_3_gram80_left.bind (run row12134Orientation.signs 21 0xa095a9b395b393baa3b953b9b398b3a7b895b754958054b990319580917497839031917487a3a8939783)) = box12134_3_gram81_run0 := by decide +kernel

private theorem box12134_3_gram81_run : box12134_3_gram80_left.bind (run row12134Orientation.signs 21 0xa095a9b395b393baa3b953b9b398b3a7b895b754958054b990319580917497839031917487a3a8939783) = box12134_3_gram81_run0 :=
  box12134_3_gram81_run0_eq

def box12134_3_gram81 : Tree 12 := .close 21 0xa095a9b395b393baa3b953b9b398b3a7b895b754958054b990319580917497839031917487a3a8939783
private theorem box12134_3_gram81_checked : box12134_3_gram81.checkToFrom row12134Orientation.signs (fun _ => false) box12134_3_gram80_left = true :=
  Tree.checkToFrom_close_eq box12134_3_gram81_run (by decide +kernel)

private def box12134_3_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_3_gram80_right.bind (run row12134Orientation.signs 32 0x807487a384934073a391403193a0a980a180a850431070a84398a09891a490a4a894a194817487a390a3a093a0738471874190314031a18043bab4a870a84398b3a7a89491748193a0937183a0739781708184719031917481939783))).map Grid.toRows)
private def box12134_3_gram82_run0 : Option (Grid 12) := box12134_3_gram82_run0Rows.map Grid.ofRows
private theorem box12134_3_gram82_run0_eq : (box12134_3_gram80_right.bind (run row12134Orientation.signs 32 0x807487a384934073a391403193a0a980a180a850431070a84398a09891a490a4a894a194817487a390a3a093a0738471874190314031a18043bab4a870a84398b3a7a89491748193a0937183a0739781708184719031917481939783)) = box12134_3_gram82_run0 := by decide +kernel

private def box12134_3_gram82_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_3_gram82_run0.bind (run row12134Orientation.signs 14 0x807487a384934073a391403193a0a980a180a850431070a84398a098))).map Grid.toRows)
private def box12134_3_gram82_run32 : Option (Grid 12) := box12134_3_gram82_run32Rows.map Grid.ofRows
private theorem box12134_3_gram82_run32_eq : (box12134_3_gram82_run0.bind (run row12134Orientation.signs 14 0x807487a384934073a391403193a0a980a180a850431070a84398a098)) = box12134_3_gram82_run32 := by decide +kernel

private theorem box12134_3_gram82_run : box12134_3_gram80_right.bind (run row12134Orientation.signs 46 0x807487a384934073a391403193a0a980a180a850431070a84398a09891a490a4a894a194817487a390a3a093a0738471874190314031a18043bab4a870a84398b3a7a89491748193a0937183a0739781708184719031917481939783) = box12134_3_gram82_run32 :=
  run_from_eq row12134Orientation.signs 32 14 0x807487a384934073a391403193a0a980a180a850431070a84398a09891a490a4a894a194817487a390a3a093a0738471874190314031a18043bab4a870a84398b3a7a89491748193a0937183a0739781708184719031917481939783 box12134_3_gram82_run0_eq (box12134_3_gram82_run32_eq)

def box12134_3_gram82 : Tree 12 := .close 46 0x807487a384934073a391403193a0a980a180a850431070a84398a09891a490a4a894a194817487a390a3a093a0738471874190314031a18043bab4a870a84398b3a7a89491748193a0937183a0739781708184719031917481939783
private theorem box12134_3_gram82_checked : box12134_3_gram82.checkToFrom row12134Orientation.signs (fun _ => false) box12134_3_gram80_right = true :=
  Tree.checkToFrom_close_eq box12134_3_gram82_run (by decide +kernel)

def box12134_3_gram80 : Tree 12 := .split 38 0x817397bab76575b4917487a354b997a8a89595809031917497ba97a8b76575b487a354b9a895b495958050989031917497ba97a8b76575b487a3a895b49595ba84ba54ba54b9b4a991a4a194 3 9 (63937605559042) box12134_3_gram81 box12134_3_gram82
private theorem box12134_3_gram80_checked : box12134_3_gram80.checkToFrom row12134Orientation.signs (fun _ => false) box12134_3_gram66_right = true :=
  Tree.checkToFrom_split_eq box12134_3_gram80_run box12134_3_gram80_left_eq box12134_3_gram80_right_eq box12134_3_gram81_checked box12134_3_gram82_checked

def box12134_3_gram66 : Tree 12 := .split 0 0x0 9 10 (158156286363844) box12134_3_gram67 box12134_3_gram80
private theorem box12134_3_gram66_checked : box12134_3_gram66.checkToFrom row12134Orientation.signs (fun _ => false) box12134_3_gram65_left = true :=
  Tree.checkToFrom_split_eq box12134_3_gram66_run box12134_3_gram66_left_eq box12134_3_gram66_right_eq box12134_3_gram67_checked box12134_3_gram80_checked

private def box12134_3_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_3_gram65_right.bind (run row12134Orientation.signs 1 0xb3a7))).map Grid.toRows)
private def box12134_3_gram83_run0 : Option (Grid 12) := box12134_3_gram83_run0Rows.map Grid.ofRows
private theorem box12134_3_gram83_run0_eq : (box12134_3_gram65_right.bind (run row12134Orientation.signs 1 0xb3a7)) = box12134_3_gram83_run0 := by decide +kernel

private theorem box12134_3_gram83_run : box12134_3_gram65_right.bind (run row12134Orientation.signs 1 0xb3a7) = box12134_3_gram83_run0 :=
  box12134_3_gram83_run0_eq

private def box12134_3_gram83_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_3_gram83_run0 0 0 9 10 (158156286363844) false).map Grid.toRows)
private def box12134_3_gram83_left : Option (Grid 12) := box12134_3_gram83_leftRows.map Grid.ofRows
private theorem box12134_3_gram83_left_eq : splitChild? row12134Orientation.signs box12134_3_gram83_run0 0 0 9 10 (158156286363844) false = box12134_3_gram83_left := by decide +kernel

private def box12134_3_gram83_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_3_gram83_run0 0 0 9 10 (158156286363844) true).map Grid.toRows)
private def box12134_3_gram83_right : Option (Grid 12) := box12134_3_gram83_rightRows.map Grid.ofRows
private theorem box12134_3_gram83_right_eq : splitChild? row12134Orientation.signs box12134_3_gram83_run0 0 0 9 10 (158156286363844) true = box12134_3_gram83_right := by decide +kernel

private def box12134_3_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_3_gram83_left.bind (run row12134Orientation.signs 1 0xb4a9))).map Grid.toRows)
private def box12134_3_gram84_run0 : Option (Grid 12) := box12134_3_gram84_run0Rows.map Grid.ofRows
private theorem box12134_3_gram84_run0_eq : (box12134_3_gram83_left.bind (run row12134Orientation.signs 1 0xb4a9)) = box12134_3_gram84_run0 := by decide +kernel

private theorem box12134_3_gram84_run : box12134_3_gram83_left.bind (run row12134Orientation.signs 1 0xb4a9) = box12134_3_gram84_run0 :=
  box12134_3_gram84_run0_eq

private def box12134_3_gram84_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_3_gram84_run0 0 0 3 9 (63937605559042) false).map Grid.toRows)
private def box12134_3_gram84_left : Option (Grid 12) := box12134_3_gram84_leftRows.map Grid.ofRows
private theorem box12134_3_gram84_left_eq : splitChild? row12134Orientation.signs box12134_3_gram84_run0 0 0 3 9 (63937605559042) false = box12134_3_gram84_left := by decide +kernel

private def box12134_3_gram84_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_3_gram84_run0 0 0 3 9 (63937605559042) true).map Grid.toRows)
private def box12134_3_gram84_right : Option (Grid 12) := box12134_3_gram84_rightRows.map Grid.ofRows
private theorem box12134_3_gram84_right_eq : splitChild? row12134Orientation.signs box12134_3_gram84_run0 0 0 3 9 (63937605559042) true = box12134_3_gram84_right := by decide +kernel

private def box12134_3_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_3_gram84_left.bind (run row12134Orientation.signs 13 0xa3b9b3a7a394b7a3431093baa3b9b3a9b39440314310403143a9))).map Grid.toRows)
private def box12134_3_gram85_run0 : Option (Grid 12) := box12134_3_gram85_run0Rows.map Grid.ofRows
private theorem box12134_3_gram85_run0_eq : (box12134_3_gram84_left.bind (run row12134Orientation.signs 13 0xa3b9b3a7a394b7a3431093baa3b9b3a9b39440314310403143a9)) = box12134_3_gram85_run0 := by decide +kernel

private theorem box12134_3_gram85_run : box12134_3_gram84_left.bind (run row12134Orientation.signs 13 0xa3b9b3a7a394b7a3431093baa3b9b3a9b39440314310403143a9) = box12134_3_gram85_run0 :=
  box12134_3_gram85_run0_eq

def box12134_3_gram85 : Tree 12 := .close 13 0xa3b9b3a7a394b7a3431093baa3b9b3a9b39440314310403143a9
private theorem box12134_3_gram85_checked : box12134_3_gram85.checkToFrom row12134Orientation.signs (fun _ => false) box12134_3_gram84_left = true :=
  Tree.checkToFrom_close_eq box12134_3_gram85_run (by decide +kernel)

private def box12134_3_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_3_gram84_right.bind (run row12134Orientation.signs 21 0x43b943a9b3a793a4a394b7a3431093ba43bab3a9b3a7b765b394a39475a34031431040314310403143a9))).map Grid.toRows)
private def box12134_3_gram86_run0 : Option (Grid 12) := box12134_3_gram86_run0Rows.map Grid.ofRows
private theorem box12134_3_gram86_run0_eq : (box12134_3_gram84_right.bind (run row12134Orientation.signs 21 0x43b943a9b3a793a4a394b7a3431093ba43bab3a9b3a7b765b394a39475a34031431040314310403143a9)) = box12134_3_gram86_run0 := by decide +kernel

private theorem box12134_3_gram86_run : box12134_3_gram84_right.bind (run row12134Orientation.signs 21 0x43b943a9b3a793a4a394b7a3431093ba43bab3a9b3a7b765b394a39475a34031431040314310403143a9) = box12134_3_gram86_run0 :=
  box12134_3_gram86_run0_eq

def box12134_3_gram86 : Tree 12 := .close 21 0x43b943a9b3a793a4a394b7a3431093ba43bab3a9b3a7b765b394a39475a34031431040314310403143a9
private theorem box12134_3_gram86_checked : box12134_3_gram86.checkToFrom row12134Orientation.signs (fun _ => false) box12134_3_gram84_right = true :=
  Tree.checkToFrom_close_eq box12134_3_gram86_run (by decide +kernel)

def box12134_3_gram84 : Tree 12 := .split 1 0xb4a9 3 9 (63937605559042) box12134_3_gram85 box12134_3_gram86
private theorem box12134_3_gram84_checked : box12134_3_gram84.checkToFrom row12134Orientation.signs (fun _ => false) box12134_3_gram83_left = true :=
  Tree.checkToFrom_split_eq box12134_3_gram84_run box12134_3_gram84_left_eq box12134_3_gram84_right_eq box12134_3_gram85_checked box12134_3_gram86_checked

private def box12134_3_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_3_gram83_right.bind (run row12134Orientation.signs 6 0x5398b89595ba84bab4a991a4))).map Grid.toRows)
private def box12134_3_gram87_run0 : Option (Grid 12) := box12134_3_gram87_run0Rows.map Grid.ofRows
private theorem box12134_3_gram87_run0_eq : (box12134_3_gram83_right.bind (run row12134Orientation.signs 6 0x5398b89595ba84bab4a991a4)) = box12134_3_gram87_run0 := by decide +kernel

private theorem box12134_3_gram87_run : box12134_3_gram83_right.bind (run row12134Orientation.signs 6 0x5398b89595ba84bab4a991a4) = box12134_3_gram87_run0 :=
  box12134_3_gram87_run0_eq

private def box12134_3_gram87_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_3_gram87_run0 0 0 3 9 (66579508497695) false).map Grid.toRows)
private def box12134_3_gram87_left : Option (Grid 12) := box12134_3_gram87_leftRows.map Grid.ofRows
private theorem box12134_3_gram87_left_eq : splitChild? row12134Orientation.signs box12134_3_gram87_run0 0 0 3 9 (66579508497695) false = box12134_3_gram87_left := by decide +kernel

private def box12134_3_gram87_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_3_gram87_run0 0 0 3 9 (66579508497695) true).map Grid.toRows)
private def box12134_3_gram87_right : Option (Grid 12) := box12134_3_gram87_rightRows.map Grid.ofRows
private theorem box12134_3_gram87_right_eq : splitChild? row12134Orientation.signs box12134_3_gram87_run0 0 0 3 9 (66579508497695) true = box12134_3_gram87_right := by decide +kernel

private def box12134_3_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_3_gram87_left.bind (run row12134Orientation.signs 6 0xa3b9b3a993a8b398a893a983))).map Grid.toRows)
private def box12134_3_gram88_run0 : Option (Grid 12) := box12134_3_gram88_run0Rows.map Grid.ofRows
private theorem box12134_3_gram88_run0_eq : (box12134_3_gram87_left.bind (run row12134Orientation.signs 6 0xa3b9b3a993a8b398a893a983)) = box12134_3_gram88_run0 := by decide +kernel

private theorem box12134_3_gram88_run : box12134_3_gram87_left.bind (run row12134Orientation.signs 6 0xa3b9b3a993a8b398a893a983) = box12134_3_gram88_run0 :=
  box12134_3_gram88_run0_eq

def box12134_3_gram88 : Tree 12 := .close 6 0xa3b9b3a993a8b398a893a983
private theorem box12134_3_gram88_checked : box12134_3_gram88.checkToFrom row12134Orientation.signs (fun _ => false) box12134_3_gram87_left = true :=
  Tree.checkToFrom_close_eq box12134_3_gram88_run (by decide +kernel)

private def box12134_3_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_3_gram87_right.bind (run row12134Orientation.signs 12 0x403197a5958090314310917497ba97a5b76575a3403143a9))).map Grid.toRows)
private def box12134_3_gram89_run0 : Option (Grid 12) := box12134_3_gram89_run0Rows.map Grid.ofRows
private theorem box12134_3_gram89_run0_eq : (box12134_3_gram87_right.bind (run row12134Orientation.signs 12 0x403197a5958090314310917497ba97a5b76575a3403143a9)) = box12134_3_gram89_run0 := by decide +kernel

private theorem box12134_3_gram89_run : box12134_3_gram87_right.bind (run row12134Orientation.signs 12 0x403197a5958090314310917497ba97a5b76575a3403143a9) = box12134_3_gram89_run0 :=
  box12134_3_gram89_run0_eq

private def box12134_3_gram89_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_3_gram89_run0 0 0 3 10 (-40382935357843) false).map Grid.toRows)
private def box12134_3_gram89_left : Option (Grid 12) := box12134_3_gram89_leftRows.map Grid.ofRows
private theorem box12134_3_gram89_left_eq : splitChild? row12134Orientation.signs box12134_3_gram89_run0 0 0 3 10 (-40382935357843) false = box12134_3_gram89_left := by decide +kernel

private def box12134_3_gram89_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_3_gram89_run0 0 0 3 10 (-40382935357843) true).map Grid.toRows)
private def box12134_3_gram89_right : Option (Grid 12) := box12134_3_gram89_rightRows.map Grid.ofRows
private theorem box12134_3_gram89_right_eq : splitChild? row12134Orientation.signs box12134_3_gram89_run0 0 0 3 10 (-40382935357843) true = box12134_3_gram89_right := by decide +kernel

private def box12134_3_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_3_gram89_left.bind (run row12134Orientation.signs 32 0xb0626052b231b3a032a021a0a250a0985098b195b095b1a491a451a490a4b054b1a3a073a081708140319580a180431054b951985098b3a7b0a4a894a19490a380a38193a093a0734391708140818471903191a48193a1838173a194917487a3a8938193))).map Grid.toRows)
private def box12134_3_gram90_run0 : Option (Grid 12) := box12134_3_gram90_run0Rows.map Grid.ofRows
private theorem box12134_3_gram90_run0_eq : (box12134_3_gram89_left.bind (run row12134Orientation.signs 32 0xb0626052b231b3a032a021a0a250a0985098b195b095b1a491a451a490a4b054b1a3a073a081708140319580a180431054b951985098b3a7b0a4a894a19490a380a38193a093a0734391708140818471903191a48193a1838173a194917487a3a8938193)) = box12134_3_gram90_run0 := by decide +kernel

private def box12134_3_gram90_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_3_gram90_run0.bind (run row12134Orientation.signs 18 0xb0626052b231b3a032a021a0a250a0985098b195b095b1a491a451a490a4b054b1a3a073))).map Grid.toRows)
private def box12134_3_gram90_run32 : Option (Grid 12) := box12134_3_gram90_run32Rows.map Grid.ofRows
private theorem box12134_3_gram90_run32_eq : (box12134_3_gram90_run0.bind (run row12134Orientation.signs 18 0xb0626052b231b3a032a021a0a250a0985098b195b095b1a491a451a490a4b054b1a3a073)) = box12134_3_gram90_run32 := by decide +kernel

private theorem box12134_3_gram90_run : box12134_3_gram89_left.bind (run row12134Orientation.signs 50 0xb0626052b231b3a032a021a0a250a0985098b195b095b1a491a451a490a4b054b1a3a073a081708140319580a180431054b951985098b3a7b0a4a894a19490a380a38193a093a0734391708140818471903191a48193a1838173a194917487a3a8938193) = box12134_3_gram90_run32 :=
  run_from_eq row12134Orientation.signs 32 18 0xb0626052b231b3a032a021a0a250a0985098b195b095b1a491a451a490a4b054b1a3a073a081708140319580a180431054b951985098b3a7b0a4a894a19490a380a38193a093a0734391708140818471903191a48193a1838173a194917487a3a8938193 box12134_3_gram90_run0_eq (box12134_3_gram90_run32_eq)

def box12134_3_gram90 : Tree 12 := .close 50 0xb0626052b231b3a032a021a0a250a0985098b195b095b1a491a451a490a4b054b1a3a073a081708140319580a180431054b951985098b3a7b0a4a894a19490a380a38193a093a0734391708140818471903191a48193a1838173a194917487a3a8938193
private theorem box12134_3_gram90_checked : box12134_3_gram90.checkToFrom row12134Orientation.signs (fun _ => false) box12134_3_gram89_left = true :=
  Tree.checkToFrom_close_eq box12134_3_gram90_run (by decide +kernel)

private def box12134_3_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_3_gram89_right.bind (run row12134Orientation.signs 24 0x53b9b3a995a85398b3a793a4b394a394a893a94395804310b495b76575a390314031431043a9917497a3a98340314310))).map Grid.toRows)
private def box12134_3_gram91_run0 : Option (Grid 12) := box12134_3_gram91_run0Rows.map Grid.ofRows
private theorem box12134_3_gram91_run0_eq : (box12134_3_gram89_right.bind (run row12134Orientation.signs 24 0x53b9b3a995a85398b3a793a4b394a394a893a94395804310b495b76575a390314031431043a9917497a3a98340314310)) = box12134_3_gram91_run0 := by decide +kernel

private theorem box12134_3_gram91_run : box12134_3_gram89_right.bind (run row12134Orientation.signs 24 0x53b9b3a995a85398b3a793a4b394a394a893a94395804310b495b76575a390314031431043a9917497a3a98340314310) = box12134_3_gram91_run0 :=
  box12134_3_gram91_run0_eq

def box12134_3_gram91 : Tree 12 := .close 24 0x53b9b3a995a85398b3a793a4b394a394a893a94395804310b495b76575a390314031431043a9917497a3a98340314310
private theorem box12134_3_gram91_checked : box12134_3_gram91.checkToFrom row12134Orientation.signs (fun _ => false) box12134_3_gram89_right = true :=
  Tree.checkToFrom_close_eq box12134_3_gram91_run (by decide +kernel)

def box12134_3_gram89 : Tree 12 := .split 12 0x403197a5958090314310917497ba97a5b76575a3403143a9 3 10 (-40382935357843) box12134_3_gram90 box12134_3_gram91
private theorem box12134_3_gram89_checked : box12134_3_gram89.checkToFrom row12134Orientation.signs (fun _ => false) box12134_3_gram87_right = true :=
  Tree.checkToFrom_split_eq box12134_3_gram89_run box12134_3_gram89_left_eq box12134_3_gram89_right_eq box12134_3_gram90_checked box12134_3_gram91_checked

def box12134_3_gram87 : Tree 12 := .split 6 0x5398b89595ba84bab4a991a4 3 9 (66579508497695) box12134_3_gram88 box12134_3_gram89
private theorem box12134_3_gram87_checked : box12134_3_gram87.checkToFrom row12134Orientation.signs (fun _ => false) box12134_3_gram83_right = true :=
  Tree.checkToFrom_split_eq box12134_3_gram87_run box12134_3_gram87_left_eq box12134_3_gram87_right_eq box12134_3_gram88_checked box12134_3_gram89_checked

def box12134_3_gram83 : Tree 12 := .split 1 0xb3a7 9 10 (158156286363844) box12134_3_gram84 box12134_3_gram87
private theorem box12134_3_gram83_checked : box12134_3_gram83.checkToFrom row12134Orientation.signs (fun _ => false) box12134_3_gram65_right = true :=
  Tree.checkToFrom_split_eq box12134_3_gram83_run box12134_3_gram83_left_eq box12134_3_gram83_right_eq box12134_3_gram84_checked box12134_3_gram87_checked

def box12134_3_gram65 : Tree 12 := .split 1 0x91a4 3 10 (-63937605559043) box12134_3_gram66 box12134_3_gram83
private theorem box12134_3_gram65_checked : box12134_3_gram65.checkToFrom row12134Orientation.signs (fun _ => false) box12134_3_gram39_right = true :=
  Tree.checkToFrom_split_eq box12134_3_gram65_run box12134_3_gram65_left_eq box12134_3_gram65_right_eq box12134_3_gram66_checked box12134_3_gram83_checked

def box12134_3_gram39 : Tree 12 := .split 0 0x0 9 10 (111046945961443) box12134_3_gram40 box12134_3_gram65
theorem box12134_3_gram39_checked : box12134_3_gram39.checkToFrom row12134Orientation.signs (fun _ => false) box12134_3_gram1_right = true :=
  Tree.checkToFrom_split_eq box12134_3_gram39_run box12134_3_gram39_left_eq box12134_3_gram39_right_eq box12134_3_gram40_checked box12134_3_gram65_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
