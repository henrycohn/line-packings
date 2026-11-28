module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row30129Box09.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row30129Box09.Bounds

/-! # Gram checks for row 30129 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box30129_9_gram39_run : box30129_9_gram3_right.bind (run row30129Orientation.signs 0 0x0) = box30129_9_gram3_right :=
  run_from_zero row30129Orientation.signs 0 box30129_9_gram3_right

private def box30129_9_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_9_gram3_right 0 0 4 5 (72287998934570) false).map Grid.toRows)
private def box30129_9_gram39_left : Option (Grid 12) := box30129_9_gram39_leftRows.map Grid.ofRows
private theorem box30129_9_gram39_left_eq : splitChild? row30129Orientation.signs box30129_9_gram3_right 0 0 4 5 (72287998934570) false = box30129_9_gram39_left := by decide +kernel

private def box30129_9_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_9_gram3_right 0 0 4 5 (72287998934570) true).map Grid.toRows)
private def box30129_9_gram39_right : Option (Grid 12) := box30129_9_gram39_rightRows.map Grid.ofRows
private theorem box30129_9_gram39_right_eq : splitChild? row30129Orientation.signs box30129_9_gram3_right 0 0 4 5 (72287998934570) true = box30129_9_gram39_right := by decide +kernel

private def box30129_9_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_9_gram39_left.bind (run row30129Orientation.signs 13 0xb874b754875474b9b487b784b75487545491b495b48575949154))).map Grid.toRows)
private def box30129_9_gram40_run0 : Option (Grid 12) := box30129_9_gram40_run0Rows.map Grid.ofRows
private theorem box30129_9_gram40_run0_eq : (box30129_9_gram39_left.bind (run row30129Orientation.signs 13 0xb874b754875474b9b487b784b75487545491b495b48575949154)) = box30129_9_gram40_run0 := by decide +kernel

private theorem box30129_9_gram40_run : box30129_9_gram39_left.bind (run row30129Orientation.signs 13 0xb874b754875474b9b487b784b75487545491b495b48575949154) = box30129_9_gram40_run0 :=
  box30129_9_gram40_run0_eq

def box30129_9_gram40 : Tree 12 := .close 13 0xb874b754875474b9b487b784b75487545491b495b48575949154
private theorem box30129_9_gram40_checked : box30129_9_gram40.checkToFrom row30129Orientation.signs (fun _ => false) box30129_9_gram39_left = true :=
  Tree.checkToFrom_close_eq box30129_9_gram40_run (by decide +kernel)

private theorem box30129_9_gram41_run : box30129_9_gram39_right.bind (run row30129Orientation.signs 0 0x0) = box30129_9_gram39_right :=
  run_from_zero row30129Orientation.signs 0 box30129_9_gram39_right

private def box30129_9_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_9_gram39_right 0 0 2 8 (-171375553287005) false).map Grid.toRows)
private def box30129_9_gram41_left : Option (Grid 12) := box30129_9_gram41_leftRows.map Grid.ofRows
private theorem box30129_9_gram41_left_eq : splitChild? row30129Orientation.signs box30129_9_gram39_right 0 0 2 8 (-171375553287005) false = box30129_9_gram41_left := by decide +kernel

private def box30129_9_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_9_gram39_right 0 0 2 8 (-171375553287005) true).map Grid.toRows)
private def box30129_9_gram41_right : Option (Grid 12) := box30129_9_gram41_rightRows.map Grid.ofRows
private theorem box30129_9_gram41_right_eq : splitChild? row30129Orientation.signs box30129_9_gram39_right 0 0 2 8 (-171375553287005) true = box30129_9_gram41_right := by decide +kernel

private def box30129_9_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_9_gram41_left.bind (run row30129Orientation.signs 4 0x8652658285628652))).map Grid.toRows)
private def box30129_9_gram42_run0 : Option (Grid 12) := box30129_9_gram42_run0Rows.map Grid.ofRows
private theorem box30129_9_gram42_run0_eq : (box30129_9_gram41_left.bind (run row30129Orientation.signs 4 0x8652658285628652)) = box30129_9_gram42_run0 := by decide +kernel

private theorem box30129_9_gram42_run : box30129_9_gram41_left.bind (run row30129Orientation.signs 4 0x8652658285628652) = box30129_9_gram42_run0 :=
  box30129_9_gram42_run0_eq

private def box30129_9_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_9_gram42_run0 0 0 4 5 (94644550425807) false).map Grid.toRows)
private def box30129_9_gram42_left : Option (Grid 12) := box30129_9_gram42_leftRows.map Grid.ofRows
private theorem box30129_9_gram42_left_eq : splitChild? row30129Orientation.signs box30129_9_gram42_run0 0 0 4 5 (94644550425807) false = box30129_9_gram42_left := by decide +kernel

private def box30129_9_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_9_gram42_run0 0 0 4 5 (94644550425807) true).map Grid.toRows)
private def box30129_9_gram42_right : Option (Grid 12) := box30129_9_gram42_rightRows.map Grid.ofRows
private theorem box30129_9_gram42_right_eq : splitChild? row30129Orientation.signs box30129_9_gram42_run0 0 0 4 5 (94644550425807) true = box30129_9_gram42_right := by decide +kernel

private theorem box30129_9_gram43_run : box30129_9_gram42_left.bind (run row30129Orientation.signs 0 0x0) = box30129_9_gram42_left :=
  run_from_zero row30129Orientation.signs 0 box30129_9_gram42_left

private def box30129_9_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_9_gram42_left 0 0 5 8 (-64117643302412) false).map Grid.toRows)
private def box30129_9_gram43_left : Option (Grid 12) := box30129_9_gram43_leftRows.map Grid.ofRows
private theorem box30129_9_gram43_left_eq : splitChild? row30129Orientation.signs box30129_9_gram42_left 0 0 5 8 (-64117643302412) false = box30129_9_gram43_left := by decide +kernel

private def box30129_9_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_9_gram42_left 0 0 5 8 (-64117643302412) true).map Grid.toRows)
private def box30129_9_gram43_right : Option (Grid 12) := box30129_9_gram43_rightRows.map Grid.ofRows
private theorem box30129_9_gram43_right_eq : splitChild? row30129Orientation.signs box30129_9_gram42_left 0 0 5 8 (-64117643302412) true = box30129_9_gram43_right := by decide +kernel

private def box30129_9_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_9_gram43_left.bind (run row30129Orientation.signs 4 0x856265b886b56582))).map Grid.toRows)
private def box30129_9_gram44_run0 : Option (Grid 12) := box30129_9_gram44_run0Rows.map Grid.ofRows
private theorem box30129_9_gram44_run0_eq : (box30129_9_gram43_left.bind (run row30129Orientation.signs 4 0x856265b886b56582)) = box30129_9_gram44_run0 := by decide +kernel

private theorem box30129_9_gram44_run : box30129_9_gram43_left.bind (run row30129Orientation.signs 4 0x856265b886b56582) = box30129_9_gram44_run0 :=
  box30129_9_gram44_run0_eq

def box30129_9_gram44 : Tree 12 := .close 4 0x856265b886b56582
private theorem box30129_9_gram44_checked : box30129_9_gram44.checkToFrom row30129Orientation.signs (fun _ => false) box30129_9_gram43_left = true :=
  Tree.checkToFrom_close_eq box30129_9_gram44_run (by decide +kernel)

private def box30129_9_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_9_gram43_right.bind (run row30129Orientation.signs 2 0x856265b8))).map Grid.toRows)
private def box30129_9_gram45_run0 : Option (Grid 12) := box30129_9_gram45_run0Rows.map Grid.ofRows
private theorem box30129_9_gram45_run0_eq : (box30129_9_gram43_right.bind (run row30129Orientation.signs 2 0x856265b8)) = box30129_9_gram45_run0 := by decide +kernel

private theorem box30129_9_gram45_run : box30129_9_gram43_right.bind (run row30129Orientation.signs 2 0x856265b8) = box30129_9_gram45_run0 :=
  box30129_9_gram45_run0_eq

def box30129_9_gram45 : Tree 12 := .close 2 0x856265b8
private theorem box30129_9_gram45_checked : box30129_9_gram45.checkToFrom row30129Orientation.signs (fun _ => false) box30129_9_gram43_right = true :=
  Tree.checkToFrom_close_eq box30129_9_gram45_run (by decide +kernel)

def box30129_9_gram43 : Tree 12 := .split 0 0x0 5 8 (-64117643302412) box30129_9_gram44 box30129_9_gram45
private theorem box30129_9_gram43_checked : box30129_9_gram43.checkToFrom row30129Orientation.signs (fun _ => false) box30129_9_gram42_left = true :=
  Tree.checkToFrom_split_eq box30129_9_gram43_run box30129_9_gram43_left_eq box30129_9_gram43_right_eq box30129_9_gram44_checked box30129_9_gram45_checked

private theorem box30129_9_gram46_run : box30129_9_gram42_right.bind (run row30129Orientation.signs 0 0x0) = box30129_9_gram42_right :=
  run_from_zero row30129Orientation.signs 0 box30129_9_gram42_right

private def box30129_9_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_9_gram42_right 0 0 5 8 (-64117643302412) false).map Grid.toRows)
private def box30129_9_gram46_left : Option (Grid 12) := box30129_9_gram46_leftRows.map Grid.ofRows
private theorem box30129_9_gram46_left_eq : splitChild? row30129Orientation.signs box30129_9_gram42_right 0 0 5 8 (-64117643302412) false = box30129_9_gram46_left := by decide +kernel

private def box30129_9_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_9_gram42_right 0 0 5 8 (-64117643302412) true).map Grid.toRows)
private def box30129_9_gram46_right : Option (Grid 12) := box30129_9_gram46_rightRows.map Grid.ofRows
private theorem box30129_9_gram46_right_eq : splitChild? row30129Orientation.signs box30129_9_gram42_right 0 0 5 8 (-64117643302412) true = box30129_9_gram46_right := by decide +kernel

private def box30129_9_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_9_gram46_left.bind (run row30129Orientation.signs 4 0x856265b886b56582))).map Grid.toRows)
private def box30129_9_gram47_run0 : Option (Grid 12) := box30129_9_gram47_run0Rows.map Grid.ofRows
private theorem box30129_9_gram47_run0_eq : (box30129_9_gram46_left.bind (run row30129Orientation.signs 4 0x856265b886b56582)) = box30129_9_gram47_run0 := by decide +kernel

private theorem box30129_9_gram47_run : box30129_9_gram46_left.bind (run row30129Orientation.signs 4 0x856265b886b56582) = box30129_9_gram47_run0 :=
  box30129_9_gram47_run0_eq

def box30129_9_gram47 : Tree 12 := .close 4 0x856265b886b56582
private theorem box30129_9_gram47_checked : box30129_9_gram47.checkToFrom row30129Orientation.signs (fun _ => false) box30129_9_gram46_left = true :=
  Tree.checkToFrom_close_eq box30129_9_gram47_run (by decide +kernel)

private def box30129_9_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_9_gram46_right.bind (run row30129Orientation.signs 2 0x856265b8))).map Grid.toRows)
private def box30129_9_gram48_run0 : Option (Grid 12) := box30129_9_gram48_run0Rows.map Grid.ofRows
private theorem box30129_9_gram48_run0_eq : (box30129_9_gram46_right.bind (run row30129Orientation.signs 2 0x856265b8)) = box30129_9_gram48_run0 := by decide +kernel

private theorem box30129_9_gram48_run : box30129_9_gram46_right.bind (run row30129Orientation.signs 2 0x856265b8) = box30129_9_gram48_run0 :=
  box30129_9_gram48_run0_eq

def box30129_9_gram48 : Tree 12 := .close 2 0x856265b8
private theorem box30129_9_gram48_checked : box30129_9_gram48.checkToFrom row30129Orientation.signs (fun _ => false) box30129_9_gram46_right = true :=
  Tree.checkToFrom_close_eq box30129_9_gram48_run (by decide +kernel)

def box30129_9_gram46 : Tree 12 := .split 0 0x0 5 8 (-64117643302412) box30129_9_gram47 box30129_9_gram48
private theorem box30129_9_gram46_checked : box30129_9_gram46.checkToFrom row30129Orientation.signs (fun _ => false) box30129_9_gram42_right = true :=
  Tree.checkToFrom_split_eq box30129_9_gram46_run box30129_9_gram46_left_eq box30129_9_gram46_right_eq box30129_9_gram47_checked box30129_9_gram48_checked

def box30129_9_gram42 : Tree 12 := .split 4 0x8652658285628652 4 5 (94644550425807) box30129_9_gram43 box30129_9_gram46
private theorem box30129_9_gram42_checked : box30129_9_gram42.checkToFrom row30129Orientation.signs (fun _ => false) box30129_9_gram41_left = true :=
  Tree.checkToFrom_split_eq box30129_9_gram42_run box30129_9_gram42_left_eq box30129_9_gram42_right_eq box30129_9_gram43_checked box30129_9_gram46_checked

private def box30129_9_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_9_gram41_right.bind (run row30129Orientation.signs 2 0x65828652))).map Grid.toRows)
private def box30129_9_gram49_run0 : Option (Grid 12) := box30129_9_gram49_run0Rows.map Grid.ofRows
private theorem box30129_9_gram49_run0_eq : (box30129_9_gram41_right.bind (run row30129Orientation.signs 2 0x65828652)) = box30129_9_gram49_run0 := by decide +kernel

private theorem box30129_9_gram49_run : box30129_9_gram41_right.bind (run row30129Orientation.signs 2 0x65828652) = box30129_9_gram49_run0 :=
  box30129_9_gram49_run0_eq

private def box30129_9_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_9_gram49_run0 0 0 5 8 (-53761727039341) false).map Grid.toRows)
private def box30129_9_gram49_left : Option (Grid 12) := box30129_9_gram49_leftRows.map Grid.ofRows
private theorem box30129_9_gram49_left_eq : splitChild? row30129Orientation.signs box30129_9_gram49_run0 0 0 5 8 (-53761727039341) false = box30129_9_gram49_left := by decide +kernel

private def box30129_9_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_9_gram49_run0 0 0 5 8 (-53761727039341) true).map Grid.toRows)
private def box30129_9_gram49_right : Option (Grid 12) := box30129_9_gram49_rightRows.map Grid.ofRows
private theorem box30129_9_gram49_right_eq : splitChild? row30129Orientation.signs box30129_9_gram49_run0 0 0 5 8 (-53761727039341) true = box30129_9_gram49_right := by decide +kernel

private def box30129_9_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_9_gram49_left.bind (run row30129Orientation.signs 12 0x86b5b2656582865286b5658286b56582865286b5b2856582))).map Grid.toRows)
private def box30129_9_gram50_run0 : Option (Grid 12) := box30129_9_gram50_run0Rows.map Grid.ofRows
private theorem box30129_9_gram50_run0_eq : (box30129_9_gram49_left.bind (run row30129Orientation.signs 12 0x86b5b2656582865286b5658286b56582865286b5b2856582)) = box30129_9_gram50_run0 := by decide +kernel

private theorem box30129_9_gram50_run : box30129_9_gram49_left.bind (run row30129Orientation.signs 12 0x86b5b2656582865286b5658286b56582865286b5b2856582) = box30129_9_gram50_run0 :=
  box30129_9_gram50_run0_eq

private def box30129_9_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_9_gram50_run0 0 0 4 5 (94644550425807) false).map Grid.toRows)
private def box30129_9_gram50_left : Option (Grid 12) := box30129_9_gram50_leftRows.map Grid.ofRows
private theorem box30129_9_gram50_left_eq : splitChild? row30129Orientation.signs box30129_9_gram50_run0 0 0 4 5 (94644550425807) false = box30129_9_gram50_left := by decide +kernel

private def box30129_9_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_9_gram50_run0 0 0 4 5 (94644550425807) true).map Grid.toRows)
private def box30129_9_gram50_right : Option (Grid 12) := box30129_9_gram50_rightRows.map Grid.ofRows
private theorem box30129_9_gram50_right_eq : splitChild? row30129Orientation.signs box30129_9_gram50_run0 0 0 4 5 (94644550425807) true = box30129_9_gram50_right := by decide +kernel

private def box30129_9_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_9_gram50_left.bind (run row30129Orientation.signs 12 0x614221944251b194219464b842b886b5b485915465826152))).map Grid.toRows)
private def box30129_9_gram51_run0 : Option (Grid 12) := box30129_9_gram51_run0Rows.map Grid.ofRows
private theorem box30129_9_gram51_run0_eq : (box30129_9_gram50_left.bind (run row30129Orientation.signs 12 0x614221944251b194219464b842b886b5b485915465826152)) = box30129_9_gram51_run0 := by decide +kernel

private theorem box30129_9_gram51_run : box30129_9_gram50_left.bind (run row30129Orientation.signs 12 0x614221944251b194219464b842b886b5b485915465826152) = box30129_9_gram51_run0 :=
  box30129_9_gram51_run0_eq

private def box30129_9_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_9_gram51_run0 0 0 2 8 (-153322208826587) false).map Grid.toRows)
private def box30129_9_gram51_left : Option (Grid 12) := box30129_9_gram51_leftRows.map Grid.ofRows
private theorem box30129_9_gram51_left_eq : splitChild? row30129Orientation.signs box30129_9_gram51_run0 0 0 2 8 (-153322208826587) false = box30129_9_gram51_left := by decide +kernel

private def box30129_9_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_9_gram51_run0 0 0 2 8 (-153322208826587) true).map Grid.toRows)
private def box30129_9_gram51_right : Option (Grid 12) := box30129_9_gram51_rightRows.map Grid.ofRows
private theorem box30129_9_gram51_right_eq : splitChild? row30129Orientation.signs box30129_9_gram51_run0 0 0 2 8 (-153322208826587) true = box30129_9_gram51_right := by decide +kernel

private def box30129_9_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_9_gram51_left.bind (run row30129Orientation.signs 22 0x65425461645161ba42b965b864b842b8b1a6b486b28686b564b5ba85a685b4856485b185a682658285628652))).map Grid.toRows)
private def box30129_9_gram52_run0 : Option (Grid 12) := box30129_9_gram52_run0Rows.map Grid.ofRows
private theorem box30129_9_gram52_run0_eq : (box30129_9_gram51_left.bind (run row30129Orientation.signs 22 0x65425461645161ba42b965b864b842b8b1a6b486b28686b564b5ba85a685b4856485b185a682658285628652)) = box30129_9_gram52_run0 := by decide +kernel

private theorem box30129_9_gram52_run : box30129_9_gram51_left.bind (run row30129Orientation.signs 22 0x65425461645161ba42b965b864b842b8b1a6b486b28686b564b5ba85a685b4856485b185a682658285628652) = box30129_9_gram52_run0 :=
  box30129_9_gram52_run0_eq

def box30129_9_gram52 : Tree 12 := .close 22 0x65425461645161ba42b965b864b842b8b1a6b486b28686b564b5ba85a685b4856485b185a682658285628652
private theorem box30129_9_gram52_checked : box30129_9_gram52.checkToFrom row30129Orientation.signs (fun _ => false) box30129_9_gram51_left = true :=
  Tree.checkToFrom_close_eq box30129_9_gram52_run (by decide +kernel)

private def box30129_9_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_9_gram51_right.bind (run row30129Orientation.signs 26 0xb864b492b462645161ba64b8b1a6b28686b5ba85a685b485b2854285a682658285628652b1526152614264b842b8b28686b56582))).map Grid.toRows)
private def box30129_9_gram53_run0 : Option (Grid 12) := box30129_9_gram53_run0Rows.map Grid.ofRows
private theorem box30129_9_gram53_run0_eq : (box30129_9_gram51_right.bind (run row30129Orientation.signs 26 0xb864b492b462645161ba64b8b1a6b28686b5ba85a685b485b2854285a682658285628652b1526152614264b842b8b28686b56582)) = box30129_9_gram53_run0 := by decide +kernel

private theorem box30129_9_gram53_run : box30129_9_gram51_right.bind (run row30129Orientation.signs 26 0xb864b492b462645161ba64b8b1a6b28686b5ba85a685b485b2854285a682658285628652b1526152614264b842b8b28686b56582) = box30129_9_gram53_run0 :=
  box30129_9_gram53_run0_eq

def box30129_9_gram53 : Tree 12 := .close 26 0xb864b492b462645161ba64b8b1a6b28686b5ba85a685b485b2854285a682658285628652b1526152614264b842b8b28686b56582
private theorem box30129_9_gram53_checked : box30129_9_gram53.checkToFrom row30129Orientation.signs (fun _ => false) box30129_9_gram51_right = true :=
  Tree.checkToFrom_close_eq box30129_9_gram53_run (by decide +kernel)

def box30129_9_gram51 : Tree 12 := .split 12 0x614221944251b194219464b842b886b5b485915465826152 2 8 (-153322208826587) box30129_9_gram52 box30129_9_gram53
private theorem box30129_9_gram51_checked : box30129_9_gram51.checkToFrom row30129Orientation.signs (fun _ => false) box30129_9_gram50_left = true :=
  Tree.checkToFrom_split_eq box30129_9_gram51_run box30129_9_gram51_left_eq box30129_9_gram51_right_eq box30129_9_gram52_checked box30129_9_gram53_checked

private def box30129_9_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_9_gram50_right.bind (run row30129Orientation.signs 6 0xb194219464b842b8b4859154))).map Grid.toRows)
private def box30129_9_gram54_run0 : Option (Grid 12) := box30129_9_gram54_run0Rows.map Grid.ofRows
private theorem box30129_9_gram54_run0_eq : (box30129_9_gram50_right.bind (run row30129Orientation.signs 6 0xb194219464b842b8b4859154)) = box30129_9_gram54_run0 := by decide +kernel

private theorem box30129_9_gram54_run : box30129_9_gram50_right.bind (run row30129Orientation.signs 6 0xb194219464b842b8b4859154) = box30129_9_gram54_run0 :=
  box30129_9_gram54_run0_eq

private def box30129_9_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_9_gram54_run0 0 0 2 8 (-153322208826587) false).map Grid.toRows)
private def box30129_9_gram54_left : Option (Grid 12) := box30129_9_gram54_leftRows.map Grid.ofRows
private theorem box30129_9_gram54_left_eq : splitChild? row30129Orientation.signs box30129_9_gram54_run0 0 0 2 8 (-153322208826587) false = box30129_9_gram54_left := by decide +kernel

private def box30129_9_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_9_gram54_run0 0 0 2 8 (-153322208826587) true).map Grid.toRows)
private def box30129_9_gram54_right : Option (Grid 12) := box30129_9_gram54_rightRows.map Grid.ofRows
private theorem box30129_9_gram54_right_eq : splitChild? row30129Orientation.signs box30129_9_gram54_run0 0 0 2 8 (-153322208826587) true = box30129_9_gram54_right := by decide +kernel

private def box30129_9_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_9_gram54_left.bind (run row30129Orientation.signs 8 0x54b9b586b48686b56485658285628652))).map Grid.toRows)
private def box30129_9_gram55_run0 : Option (Grid 12) := box30129_9_gram55_run0Rows.map Grid.ofRows
private theorem box30129_9_gram55_run0_eq : (box30129_9_gram54_left.bind (run row30129Orientation.signs 8 0x54b9b586b48686b56485658285628652)) = box30129_9_gram55_run0 := by decide +kernel

private theorem box30129_9_gram55_run : box30129_9_gram54_left.bind (run row30129Orientation.signs 8 0x54b9b586b48686b56485658285628652) = box30129_9_gram55_run0 :=
  box30129_9_gram55_run0_eq

def box30129_9_gram55 : Tree 12 := .close 8 0x54b9b586b48686b56485658285628652
private theorem box30129_9_gram55_checked : box30129_9_gram55.checkToFrom row30129Orientation.signs (fun _ => false) box30129_9_gram54_left = true :=
  Tree.checkToFrom_close_eq box30129_9_gram55_run (by decide +kernel)

private def box30129_9_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_9_gram54_right.bind (run row30129Orientation.signs 19 0x6154615254616451654161ba64b8b1a686b5ba85a685a68265828562b1526152b28686b56582))).map Grid.toRows)
private def box30129_9_gram56_run0 : Option (Grid 12) := box30129_9_gram56_run0Rows.map Grid.ofRows
private theorem box30129_9_gram56_run0_eq : (box30129_9_gram54_right.bind (run row30129Orientation.signs 19 0x6154615254616451654161ba64b8b1a686b5ba85a685a68265828562b1526152b28686b56582)) = box30129_9_gram56_run0 := by decide +kernel

private theorem box30129_9_gram56_run : box30129_9_gram54_right.bind (run row30129Orientation.signs 19 0x6154615254616451654161ba64b8b1a686b5ba85a685a68265828562b1526152b28686b56582) = box30129_9_gram56_run0 :=
  box30129_9_gram56_run0_eq

def box30129_9_gram56 : Tree 12 := .close 19 0x6154615254616451654161ba64b8b1a686b5ba85a685a68265828562b1526152b28686b56582
private theorem box30129_9_gram56_checked : box30129_9_gram56.checkToFrom row30129Orientation.signs (fun _ => false) box30129_9_gram54_right = true :=
  Tree.checkToFrom_close_eq box30129_9_gram56_run (by decide +kernel)

def box30129_9_gram54 : Tree 12 := .split 6 0xb194219464b842b8b4859154 2 8 (-153322208826587) box30129_9_gram55 box30129_9_gram56
private theorem box30129_9_gram54_checked : box30129_9_gram54.checkToFrom row30129Orientation.signs (fun _ => false) box30129_9_gram50_right = true :=
  Tree.checkToFrom_split_eq box30129_9_gram54_run box30129_9_gram54_left_eq box30129_9_gram54_right_eq box30129_9_gram55_checked box30129_9_gram56_checked

def box30129_9_gram50 : Tree 12 := .split 12 0x86b5b2656582865286b5658286b56582865286b5b2856582 4 5 (94644550425807) box30129_9_gram51 box30129_9_gram54
private theorem box30129_9_gram50_checked : box30129_9_gram50.checkToFrom row30129Orientation.signs (fun _ => false) box30129_9_gram49_left = true :=
  Tree.checkToFrom_split_eq box30129_9_gram50_run box30129_9_gram50_left_eq box30129_9_gram50_right_eq box30129_9_gram51_checked box30129_9_gram54_checked

private def box30129_9_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_9_gram49_right.bind (run row30129Orientation.signs 4 0x865265b886b58652))).map Grid.toRows)
private def box30129_9_gram57_run0 : Option (Grid 12) := box30129_9_gram57_run0Rows.map Grid.ofRows
private theorem box30129_9_gram57_run0_eq : (box30129_9_gram49_right.bind (run row30129Orientation.signs 4 0x865265b886b58652)) = box30129_9_gram57_run0 := by decide +kernel

private theorem box30129_9_gram57_run : box30129_9_gram49_right.bind (run row30129Orientation.signs 4 0x865265b886b58652) = box30129_9_gram57_run0 :=
  box30129_9_gram57_run0_eq

def box30129_9_gram57 : Tree 12 := .close 4 0x865265b886b58652
private theorem box30129_9_gram57_checked : box30129_9_gram57.checkToFrom row30129Orientation.signs (fun _ => false) box30129_9_gram49_right = true :=
  Tree.checkToFrom_close_eq box30129_9_gram57_run (by decide +kernel)

def box30129_9_gram49 : Tree 12 := .split 2 0x65828652 5 8 (-53761727039341) box30129_9_gram50 box30129_9_gram57
private theorem box30129_9_gram49_checked : box30129_9_gram49.checkToFrom row30129Orientation.signs (fun _ => false) box30129_9_gram41_right = true :=
  Tree.checkToFrom_split_eq box30129_9_gram49_run box30129_9_gram49_left_eq box30129_9_gram49_right_eq box30129_9_gram50_checked box30129_9_gram57_checked

def box30129_9_gram41 : Tree 12 := .split 0 0x0 2 8 (-171375553287005) box30129_9_gram42 box30129_9_gram49
private theorem box30129_9_gram41_checked : box30129_9_gram41.checkToFrom row30129Orientation.signs (fun _ => false) box30129_9_gram39_right = true :=
  Tree.checkToFrom_split_eq box30129_9_gram41_run box30129_9_gram41_left_eq box30129_9_gram41_right_eq box30129_9_gram42_checked box30129_9_gram49_checked

def box30129_9_gram39 : Tree 12 := .split 0 0x0 4 5 (72287998934570) box30129_9_gram40 box30129_9_gram41
theorem box30129_9_gram39_checked : box30129_9_gram39.checkToFrom row30129Orientation.signs (fun _ => false) box30129_9_gram3_right = true :=
  Tree.checkToFrom_split_eq box30129_9_gram39_run box30129_9_gram39_left_eq box30129_9_gram39_right_eq box30129_9_gram40_checked box30129_9_gram41_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
