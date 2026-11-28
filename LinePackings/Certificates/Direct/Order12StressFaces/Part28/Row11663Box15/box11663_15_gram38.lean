module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11663Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11663Box15.Bounds

/-! # Gram checks for row 11663 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box11663_15_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_15_gram37_left.bind (run row11663Orientation.signs 1 0xb286))).map Grid.toRows)
private def box11663_15_gram38_run0 : Option (Grid 12) := box11663_15_gram38_run0Rows.map Grid.ofRows
private theorem box11663_15_gram38_run0_eq : (box11663_15_gram37_left.bind (run row11663Orientation.signs 1 0xb286)) = box11663_15_gram38_run0 := by decide +kernel

private theorem box11663_15_gram38_run : box11663_15_gram37_left.bind (run row11663Orientation.signs 1 0xb286) = box11663_15_gram38_run0 :=
  box11663_15_gram38_run0_eq

private def box11663_15_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_15_gram38_run0 0 0 0 11 (142466675048307) false).map Grid.toRows)
private def box11663_15_gram38_left : Option (Grid 12) := box11663_15_gram38_leftRows.map Grid.ofRows
private theorem box11663_15_gram38_left_eq : splitChild? row11663Orientation.signs box11663_15_gram38_run0 0 0 0 11 (142466675048307) false = box11663_15_gram38_left := by decide +kernel

private def box11663_15_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_15_gram38_run0 0 0 0 11 (142466675048307) true).map Grid.toRows)
private def box11663_15_gram38_right : Option (Grid 12) := box11663_15_gram38_rightRows.map Grid.ofRows
private theorem box11663_15_gram38_right_eq : splitChild? row11663Orientation.signs box11663_15_gram38_run0 0 0 0 11 (142466675048307) true = box11663_15_gram38_right := by decide +kernel

private theorem box11663_15_gram39_run : box11663_15_gram38_left.bind (run row11663Orientation.signs 0 0x0) = box11663_15_gram38_left :=
  run_from_zero row11663Orientation.signs 0 box11663_15_gram38_left

private def box11663_15_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_15_gram38_left 0 0 3 11 (74831993377561) false).map Grid.toRows)
private def box11663_15_gram39_left : Option (Grid 12) := box11663_15_gram39_leftRows.map Grid.ofRows
private theorem box11663_15_gram39_left_eq : splitChild? row11663Orientation.signs box11663_15_gram38_left 0 0 3 11 (74831993377561) false = box11663_15_gram39_left := by decide +kernel

private def box11663_15_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_15_gram38_left 0 0 3 11 (74831993377561) true).map Grid.toRows)
private def box11663_15_gram39_right : Option (Grid 12) := box11663_15_gram39_rightRows.map Grid.ofRows
private theorem box11663_15_gram39_right_eq : splitChild? row11663Orientation.signs box11663_15_gram38_left 0 0 3 11 (74831993377561) true = box11663_15_gram39_right := by decide +kernel

private theorem box11663_15_gram40_run : box11663_15_gram39_left.bind (run row11663Orientation.signs 0 0x0) = box11663_15_gram39_left :=
  run_from_zero row11663Orientation.signs 0 box11663_15_gram39_left

private def box11663_15_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_15_gram39_left 0 0 8 11 (-158078026403057) false).map Grid.toRows)
private def box11663_15_gram40_left : Option (Grid 12) := box11663_15_gram40_leftRows.map Grid.ofRows
private theorem box11663_15_gram40_left_eq : splitChild? row11663Orientation.signs box11663_15_gram39_left 0 0 8 11 (-158078026403057) false = box11663_15_gram40_left := by decide +kernel

private def box11663_15_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_15_gram39_left 0 0 8 11 (-158078026403057) true).map Grid.toRows)
private def box11663_15_gram40_right : Option (Grid 12) := box11663_15_gram40_rightRows.map Grid.ofRows
private theorem box11663_15_gram40_right_eq : splitChild? row11663Orientation.signs box11663_15_gram39_left 0 0 8 11 (-158078026403057) true = box11663_15_gram40_right := by decide +kernel

private def box11663_15_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_15_gram40_left.bind (run row11663Orientation.signs 1 0xba83))).map Grid.toRows)
private def box11663_15_gram41_run0 : Option (Grid 12) := box11663_15_gram41_run0Rows.map Grid.ofRows
private theorem box11663_15_gram41_run0_eq : (box11663_15_gram40_left.bind (run row11663Orientation.signs 1 0xba83)) = box11663_15_gram41_run0 := by decide +kernel

private theorem box11663_15_gram41_run : box11663_15_gram40_left.bind (run row11663Orientation.signs 1 0xba83) = box11663_15_gram41_run0 :=
  box11663_15_gram41_run0_eq

def box11663_15_gram41 : Tree 12 := .close 1 0xba83
private theorem box11663_15_gram41_checked : box11663_15_gram41.checkToFrom row11663Orientation.signs (fun _ => false) box11663_15_gram40_left = true :=
  Tree.checkToFrom_close_eq box11663_15_gram41_run (by decide +kernel)

private def box11663_15_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_15_gram40_right.bind (run row11663Orientation.signs 2 0x84b996b8))).map Grid.toRows)
private def box11663_15_gram42_run0 : Option (Grid 12) := box11663_15_gram42_run0Rows.map Grid.ofRows
private theorem box11663_15_gram42_run0_eq : (box11663_15_gram40_right.bind (run row11663Orientation.signs 2 0x84b996b8)) = box11663_15_gram42_run0 := by decide +kernel

private theorem box11663_15_gram42_run : box11663_15_gram40_right.bind (run row11663Orientation.signs 2 0x84b996b8) = box11663_15_gram42_run0 :=
  box11663_15_gram42_run0_eq

private def box11663_15_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_15_gram42_run0 0 0 0 11 (108850583747741) false).map Grid.toRows)
private def box11663_15_gram42_left : Option (Grid 12) := box11663_15_gram42_leftRows.map Grid.ofRows
private theorem box11663_15_gram42_left_eq : splitChild? row11663Orientation.signs box11663_15_gram42_run0 0 0 0 11 (108850583747741) false = box11663_15_gram42_left := by decide +kernel

private def box11663_15_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_15_gram42_run0 0 0 0 11 (108850583747741) true).map Grid.toRows)
private def box11663_15_gram42_right : Option (Grid 12) := box11663_15_gram42_rightRows.map Grid.ofRows
private theorem box11663_15_gram42_right_eq : splitChild? row11663Orientation.signs box11663_15_gram42_run0 0 0 0 11 (108850583747741) true = box11663_15_gram42_right := by decide +kernel

private def box11663_15_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_15_gram42_left.bind (run row11663Orientation.signs 6 0x90b660b881b3603232b0b130))).map Grid.toRows)
private def box11663_15_gram43_run0 : Option (Grid 12) := box11663_15_gram43_run0Rows.map Grid.ofRows
private theorem box11663_15_gram43_run0_eq : (box11663_15_gram42_left.bind (run row11663Orientation.signs 6 0x90b660b881b3603232b0b130)) = box11663_15_gram43_run0 := by decide +kernel

private theorem box11663_15_gram43_run : box11663_15_gram42_left.bind (run row11663Orientation.signs 6 0x90b660b881b3603232b0b130) = box11663_15_gram43_run0 :=
  box11663_15_gram43_run0_eq

private def box11663_15_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_15_gram43_run0 0 0 3 11 (52354182665581) false).map Grid.toRows)
private def box11663_15_gram43_left : Option (Grid 12) := box11663_15_gram43_leftRows.map Grid.ofRows
private theorem box11663_15_gram43_left_eq : splitChild? row11663Orientation.signs box11663_15_gram43_run0 0 0 3 11 (52354182665581) false = box11663_15_gram43_left := by decide +kernel

private def box11663_15_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_15_gram43_run0 0 0 3 11 (52354182665581) true).map Grid.toRows)
private def box11663_15_gram43_right : Option (Grid 12) := box11663_15_gram43_rightRows.map Grid.ofRows
private theorem box11663_15_gram43_right_eq : splitChild? row11663Orientation.signs box11663_15_gram43_run0 0 0 3 11 (52354182665581) true = box11663_15_gram43_right := by decide +kernel

private def box11663_15_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_15_gram43_left.bind (run row11663Orientation.signs 32 0x90b880b62183b26360329041403132b0b23082b69183b263438132b0b230813080b6b263603232b0b230b26332b0b230b26332b0b26332b0a38787b3b26332b0b230b130))).map Grid.toRows)
private def box11663_15_gram44_run0 : Option (Grid 12) := box11663_15_gram44_run0Rows.map Grid.ofRows
private theorem box11663_15_gram44_run0_eq : (box11663_15_gram43_left.bind (run row11663Orientation.signs 32 0x90b880b62183b26360329041403132b0b23082b69183b263438132b0b230813080b6b263603232b0b230b26332b0b230b26332b0b26332b0a38787b3b26332b0b230b130)) = box11663_15_gram44_run0 := by decide +kernel

private def box11663_15_gram44_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_15_gram44_run0.bind (run row11663Orientation.signs 2 0x90b880b6))).map Grid.toRows)
private def box11663_15_gram44_run32 : Option (Grid 12) := box11663_15_gram44_run32Rows.map Grid.ofRows
private theorem box11663_15_gram44_run32_eq : (box11663_15_gram44_run0.bind (run row11663Orientation.signs 2 0x90b880b6)) = box11663_15_gram44_run32 := by decide +kernel

private theorem box11663_15_gram44_run : box11663_15_gram43_left.bind (run row11663Orientation.signs 34 0x90b880b62183b26360329041403132b0b23082b69183b263438132b0b230813080b6b263603232b0b230b26332b0b230b26332b0b26332b0a38787b3b26332b0b230b130) = box11663_15_gram44_run32 :=
  run_from_eq row11663Orientation.signs 32 2 0x90b880b62183b26360329041403132b0b23082b69183b263438132b0b230813080b6b263603232b0b230b26332b0b230b26332b0b26332b0a38787b3b26332b0b230b130 box11663_15_gram44_run0_eq (box11663_15_gram44_run32_eq)

private def box11663_15_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_15_gram44_run32 0 0 8 11 (-136711083994815) false).map Grid.toRows)
private def box11663_15_gram44_left : Option (Grid 12) := box11663_15_gram44_leftRows.map Grid.ofRows
private theorem box11663_15_gram44_left_eq : splitChild? row11663Orientation.signs box11663_15_gram44_run32 0 0 8 11 (-136711083994815) false = box11663_15_gram44_left := by decide +kernel

private def box11663_15_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_15_gram44_run32 0 0 8 11 (-136711083994815) true).map Grid.toRows)
private def box11663_15_gram44_right : Option (Grid 12) := box11663_15_gram44_rightRows.map Grid.ofRows
private theorem box11663_15_gram44_right_eq : splitChild? row11663Orientation.signs box11663_15_gram44_run32 0 0 8 11 (-136711083994815) true = box11663_15_gram44_right := by decide +kernel

private def box11663_15_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_15_gram44_left.bind (run row11663Orientation.signs 32 0x936296329381923191a0a1808130213093ba92ba90ba96b8a3b893b892b821b8a0b890b8b19892b682b680b6a2b3a0b3ba83a1839183b2636032823132b09380b23081302130))).map Grid.toRows)
private def box11663_15_gram45_run0 : Option (Grid 12) := box11663_15_gram45_run0Rows.map Grid.ofRows
private theorem box11663_15_gram45_run0_eq : (box11663_15_gram44_left.bind (run row11663Orientation.signs 32 0x936296329381923191a0a1808130213093ba92ba90ba96b8a3b893b892b821b8a0b890b8b19892b682b680b6a2b3a0b3ba83a1839183b2636032823132b09380b23081302130)) = box11663_15_gram45_run0 := by decide +kernel

private def box11663_15_gram45_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_15_gram45_run0.bind (run row11663Orientation.signs 3 0x936296329381))).map Grid.toRows)
private def box11663_15_gram45_run32 : Option (Grid 12) := box11663_15_gram45_run32Rows.map Grid.ofRows
private theorem box11663_15_gram45_run32_eq : (box11663_15_gram45_run0.bind (run row11663Orientation.signs 3 0x936296329381)) = box11663_15_gram45_run32 := by decide +kernel

private theorem box11663_15_gram45_run : box11663_15_gram44_left.bind (run row11663Orientation.signs 35 0x936296329381923191a0a1808130213093ba92ba90ba96b8a3b893b892b821b8a0b890b8b19892b682b680b6a2b3a0b3ba83a1839183b2636032823132b09380b23081302130) = box11663_15_gram45_run32 :=
  run_from_eq row11663Orientation.signs 32 3 0x936296329381923191a0a1808130213093ba92ba90ba96b8a3b893b892b821b8a0b890b8b19892b682b680b6a2b3a0b3ba83a1839183b2636032823132b09380b23081302130 box11663_15_gram45_run0_eq (box11663_15_gram45_run32_eq)

def box11663_15_gram45 : Tree 12 := .close 35 0x936296329381923191a0a1808130213093ba92ba90ba96b8a3b893b892b821b8a0b890b8b19892b682b680b6a2b3a0b3ba83a1839183b2636032823132b09380b23081302130
private theorem box11663_15_gram45_checked : box11663_15_gram45.checkToFrom row11663Orientation.signs (fun _ => false) box11663_15_gram44_left = true :=
  Tree.checkToFrom_close_eq box11663_15_gram45_run (by decide +kernel)

private def box11663_15_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_15_gram44_right.bind (run row11663Orientation.signs 6 0x81b991b8b1989183938090b8))).map Grid.toRows)
private def box11663_15_gram46_run0 : Option (Grid 12) := box11663_15_gram46_run0Rows.map Grid.ofRows
private theorem box11663_15_gram46_run0_eq : (box11663_15_gram44_right.bind (run row11663Orientation.signs 6 0x81b991b8b1989183938090b8)) = box11663_15_gram46_run0 := by decide +kernel

private theorem box11663_15_gram46_run : box11663_15_gram44_right.bind (run row11663Orientation.signs 6 0x81b991b8b1989183938090b8) = box11663_15_gram46_run0 :=
  box11663_15_gram46_run0_eq

def box11663_15_gram46 : Tree 12 := .close 6 0x81b991b8b1989183938090b8
private theorem box11663_15_gram46_checked : box11663_15_gram46.checkToFrom row11663Orientation.signs (fun _ => false) box11663_15_gram44_right = true :=
  Tree.checkToFrom_close_eq box11663_15_gram46_run (by decide +kernel)

def box11663_15_gram44 : Tree 12 := .split 34 0x90b880b62183b26360329041403132b0b23082b69183b263438132b0b230813080b6b263603232b0b230b26332b0b230b26332b0b26332b0a38787b3b26332b0b230b130 8 11 (-136711083994815) box11663_15_gram45 box11663_15_gram46
private theorem box11663_15_gram44_checked : box11663_15_gram44.checkToFrom row11663Orientation.signs (fun _ => false) box11663_15_gram43_left = true :=
  Tree.checkToFrom_split_eq box11663_15_gram44_run box11663_15_gram44_left_eq box11663_15_gram44_right_eq box11663_15_gram45_checked box11663_15_gram46_checked

private def box11663_15_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_15_gram43_right.bind (run row11663Orientation.signs 18 0x81b991ba91a0918484b990b8b4a0403190baa0b3ba83a183a0734381a3b881b370b3b130))).map Grid.toRows)
private def box11663_15_gram47_run0 : Option (Grid 12) := box11663_15_gram47_run0Rows.map Grid.ofRows
private theorem box11663_15_gram47_run0_eq : (box11663_15_gram43_right.bind (run row11663Orientation.signs 18 0x81b991ba91a0918484b990b8b4a0403190baa0b3ba83a183a0734381a3b881b370b3b130)) = box11663_15_gram47_run0 := by decide +kernel

private theorem box11663_15_gram47_run : box11663_15_gram43_right.bind (run row11663Orientation.signs 18 0x81b991ba91a0918484b990b8b4a0403190baa0b3ba83a183a0734381a3b881b370b3b130) = box11663_15_gram47_run0 :=
  box11663_15_gram47_run0_eq

private def box11663_15_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_15_gram47_run0 0 0 8 11 (-136711083994815) false).map Grid.toRows)
private def box11663_15_gram47_left : Option (Grid 12) := box11663_15_gram47_leftRows.map Grid.ofRows
private theorem box11663_15_gram47_left_eq : splitChild? row11663Orientation.signs box11663_15_gram47_run0 0 0 8 11 (-136711083994815) false = box11663_15_gram47_left := by decide +kernel

private def box11663_15_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_15_gram47_run0 0 0 8 11 (-136711083994815) true).map Grid.toRows)
private def box11663_15_gram47_right : Option (Grid 12) := box11663_15_gram47_rightRows.map Grid.ofRows
private theorem box11663_15_gram47_right_eq : splitChild? row11663Orientation.signs box11663_15_gram47_run0 0 0 8 11 (-136711083994815) true = box11663_15_gram47_right := by decide +kernel

private def box11663_15_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_15_gram47_left.bind (run row11663Orientation.signs 1 0xa3b8))).map Grid.toRows)
private def box11663_15_gram48_run0 : Option (Grid 12) := box11663_15_gram48_run0Rows.map Grid.ofRows
private theorem box11663_15_gram48_run0_eq : (box11663_15_gram47_left.bind (run row11663Orientation.signs 1 0xa3b8)) = box11663_15_gram48_run0 := by decide +kernel

private theorem box11663_15_gram48_run : box11663_15_gram47_left.bind (run row11663Orientation.signs 1 0xa3b8) = box11663_15_gram48_run0 :=
  box11663_15_gram48_run0_eq

def box11663_15_gram48 : Tree 12 := .close 1 0xa3b8
private theorem box11663_15_gram48_checked : box11663_15_gram48.checkToFrom row11663Orientation.signs (fun _ => false) box11663_15_gram47_left = true :=
  Tree.checkToFrom_close_eq box11663_15_gram48_run (by decide +kernel)

private def box11663_15_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_15_gram47_right.bind (run row11663Orientation.signs 3 0x81b991b8b198))).map Grid.toRows)
private def box11663_15_gram49_run0 : Option (Grid 12) := box11663_15_gram49_run0Rows.map Grid.ofRows
private theorem box11663_15_gram49_run0_eq : (box11663_15_gram47_right.bind (run row11663Orientation.signs 3 0x81b991b8b198)) = box11663_15_gram49_run0 := by decide +kernel

private theorem box11663_15_gram49_run : box11663_15_gram47_right.bind (run row11663Orientation.signs 3 0x81b991b8b198) = box11663_15_gram49_run0 :=
  box11663_15_gram49_run0_eq

def box11663_15_gram49 : Tree 12 := .close 3 0x81b991b8b198
private theorem box11663_15_gram49_checked : box11663_15_gram49.checkToFrom row11663Orientation.signs (fun _ => false) box11663_15_gram47_right = true :=
  Tree.checkToFrom_close_eq box11663_15_gram49_run (by decide +kernel)

def box11663_15_gram47 : Tree 12 := .split 18 0x81b991ba91a0918484b990b8b4a0403190baa0b3ba83a183a0734381a3b881b370b3b130 8 11 (-136711083994815) box11663_15_gram48 box11663_15_gram49
private theorem box11663_15_gram47_checked : box11663_15_gram47.checkToFrom row11663Orientation.signs (fun _ => false) box11663_15_gram43_right = true :=
  Tree.checkToFrom_split_eq box11663_15_gram47_run box11663_15_gram47_left_eq box11663_15_gram47_right_eq box11663_15_gram48_checked box11663_15_gram49_checked

def box11663_15_gram43 : Tree 12 := .split 6 0x90b660b881b3603232b0b130 3 11 (52354182665581) box11663_15_gram44 box11663_15_gram47
private theorem box11663_15_gram43_checked : box11663_15_gram43.checkToFrom row11663Orientation.signs (fun _ => false) box11663_15_gram42_left = true :=
  Tree.checkToFrom_split_eq box11663_15_gram43_run box11663_15_gram43_left_eq box11663_15_gram43_right_eq box11663_15_gram44_checked box11663_15_gram47_checked

private def box11663_15_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_15_gram42_right.bind (run row11663Orientation.signs 32 0x3182813282312130321082b62183b2302130321082b62183b2302130321021832130321082b6218332b0b2302130321082b62183b26332b0b2308130213082b6b26332b0b230b26332b0b23080b681b360b3b263603232b0b230b130))).map Grid.toRows)
private def box11663_15_gram50_run0 : Option (Grid 12) := box11663_15_gram50_run0Rows.map Grid.ofRows
private theorem box11663_15_gram50_run0_eq : (box11663_15_gram42_right.bind (run row11663Orientation.signs 32 0x3182813282312130321082b62183b2302130321082b62183b2302130321021832130321082b6218332b0b2302130321082b62183b26332b0b2308130213082b6b26332b0b230b26332b0b23080b681b360b3b263603232b0b230b130)) = box11663_15_gram50_run0 := by decide +kernel

private def box11663_15_gram50_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_15_gram50_run0.bind (run row11663Orientation.signs 14 0x3182813282312130321082b62183b2302130321082b62183b2302130))).map Grid.toRows)
private def box11663_15_gram50_run32 : Option (Grid 12) := box11663_15_gram50_run32Rows.map Grid.ofRows
private theorem box11663_15_gram50_run32_eq : (box11663_15_gram50_run0.bind (run row11663Orientation.signs 14 0x3182813282312130321082b62183b2302130321082b62183b2302130)) = box11663_15_gram50_run32 := by decide +kernel

private theorem box11663_15_gram50_run : box11663_15_gram42_right.bind (run row11663Orientation.signs 46 0x3182813282312130321082b62183b2302130321082b62183b2302130321021832130321082b6218332b0b2302130321082b62183b26332b0b2308130213082b6b26332b0b230b26332b0b23080b681b360b3b263603232b0b230b130) = box11663_15_gram50_run32 :=
  run_from_eq row11663Orientation.signs 32 14 0x3182813282312130321082b62183b2302130321082b62183b2302130321021832130321082b6218332b0b2302130321082b62183b26332b0b2308130213082b6b26332b0b230b26332b0b23080b681b360b3b263603232b0b230b130 box11663_15_gram50_run0_eq (box11663_15_gram50_run32_eq)

def box11663_15_gram50 : Tree 12 := .close 46 0x3182813282312130321082b62183b2302130321082b62183b2302130321021832130321082b6218332b0b2302130321082b62183b26332b0b2308130213082b6b26332b0b230b26332b0b23080b681b360b3b263603232b0b230b130
private theorem box11663_15_gram50_checked : box11663_15_gram50.checkToFrom row11663Orientation.signs (fun _ => false) box11663_15_gram42_right = true :=
  Tree.checkToFrom_close_eq box11663_15_gram50_run (by decide +kernel)

def box11663_15_gram42 : Tree 12 := .split 2 0x84b996b8 0 11 (108850583747741) box11663_15_gram43 box11663_15_gram50
private theorem box11663_15_gram42_checked : box11663_15_gram42.checkToFrom row11663Orientation.signs (fun _ => false) box11663_15_gram40_right = true :=
  Tree.checkToFrom_split_eq box11663_15_gram42_run box11663_15_gram42_left_eq box11663_15_gram42_right_eq box11663_15_gram43_checked box11663_15_gram50_checked

def box11663_15_gram40 : Tree 12 := .split 0 0x0 8 11 (-158078026403057) box11663_15_gram41 box11663_15_gram42
private theorem box11663_15_gram40_checked : box11663_15_gram40.checkToFrom row11663Orientation.signs (fun _ => false) box11663_15_gram39_left = true :=
  Tree.checkToFrom_split_eq box11663_15_gram40_run box11663_15_gram40_left_eq box11663_15_gram40_right_eq box11663_15_gram41_checked box11663_15_gram42_checked

private def box11663_15_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_15_gram39_right.bind (run row11663Orientation.signs 32 0xa254a483a28342838243438232b084b9b486b28642a5643264b18231432132b0a490a290a980213092ba90ba84b9b1a963a8b28642a5a49595a492632163613290a18271403132b0a690a490a290a980938092807280b260b430213092ba90ba63a860a8649880b64293409392632163603290a143814031a2b072b032b091a0a690a98093809280b26090ba84b963a860a890a14381b4a091a0a6908490a98090ba619892b680b6a183a07390a184314031a9807230713091ba90baa6b896b893b881b361b3a0b370b3b8a3ba83a1837083a073603290a14381843132b0b13091ba60b8b38781b3a0b3b8a387a3ba83a183a0837083b13084b9a3b882b690b687b381b3b083b263b830b130))).map Grid.toRows)
private def box11663_15_gram51_run0 : Option (Grid 12) := box11663_15_gram51_run0Rows.map Grid.ofRows
private theorem box11663_15_gram51_run0_eq : (box11663_15_gram39_right.bind (run row11663Orientation.signs 32 0xa254a483a28342838243438232b084b9b486b28642a5643264b18231432132b0a490a290a980213092ba90ba84b9b1a963a8b28642a5a49595a492632163613290a18271403132b0a690a490a290a980938092807280b260b430213092ba90ba63a860a8649880b64293409392632163603290a143814031a2b072b032b091a0a690a98093809280b26090ba84b963a860a890a14381b4a091a0a6908490a98090ba619892b680b6a183a07390a184314031a9807230713091ba90baa6b896b893b881b361b3a0b370b3b8a3ba83a1837083a073603290a14381843132b0b13091ba60b8b38781b3a0b3b8a387a3ba83a183a0837083b13084b9a3b882b690b687b381b3b083b263b830b130)) = box11663_15_gram51_run0 := by decide +kernel

private def box11663_15_gram51_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_15_gram51_run0.bind (run row11663Orientation.signs 32 0xa254a483a28342838243438232b084b9b486b28642a5643264b18231432132b0a490a290a980213092ba90ba84b9b1a963a8b28642a5a49595a492632163613290a18271403132b0a690a490a290a980938092807280b260b430213092ba90ba63a860a8649880b64293409392632163603290a143814031a2b072b032b091a0a690a98093809280b26090ba84b963a860a890a14381b4a091a0a6908490a98090ba619892b680b6a183a07390a184314031a9807230713091ba90baa6b896b893b881b361b3a0b370b3b8a3))).map Grid.toRows)
private def box11663_15_gram51_run32 : Option (Grid 12) := box11663_15_gram51_run32Rows.map Grid.ofRows
private theorem box11663_15_gram51_run32_eq : (box11663_15_gram51_run0.bind (run row11663Orientation.signs 32 0xa254a483a28342838243438232b084b9b486b28642a5643264b18231432132b0a490a290a980213092ba90ba84b9b1a963a8b28642a5a49595a492632163613290a18271403132b0a690a490a290a980938092807280b260b430213092ba90ba63a860a8649880b64293409392632163603290a143814031a2b072b032b091a0a690a98093809280b26090ba84b963a860a890a14381b4a091a0a6908490a98090ba619892b680b6a183a07390a184314031a9807230713091ba90baa6b896b893b881b361b3a0b370b3b8a3)) = box11663_15_gram51_run32 := by decide +kernel

private def box11663_15_gram51_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_15_gram51_run32.bind (run row11663Orientation.signs 32 0xa254a483a28342838243438232b084b9b486b28642a5643264b18231432132b0a490a290a980213092ba90ba84b9b1a963a8b28642a5a49595a492632163613290a18271403132b0a690a490a290a980938092807280b260b430213092ba90ba63a860a8649880b64293409392632163603290a143814031a2b072b032b091a0a690a98093809280b26090ba))).map Grid.toRows)
private def box11663_15_gram51_run64 : Option (Grid 12) := box11663_15_gram51_run64Rows.map Grid.ofRows
private theorem box11663_15_gram51_run64_eq : (box11663_15_gram51_run32.bind (run row11663Orientation.signs 32 0xa254a483a28342838243438232b084b9b486b28642a5643264b18231432132b0a490a290a980213092ba90ba84b9b1a963a8b28642a5a49595a492632163613290a18271403132b0a690a490a290a980938092807280b260b430213092ba90ba63a860a8649880b64293409392632163603290a143814031a2b072b032b091a0a690a98093809280b26090ba)) = box11663_15_gram51_run64 := by decide +kernel

private def box11663_15_gram51_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_15_gram51_run64.bind (run row11663Orientation.signs 32 0xa254a483a28342838243438232b084b9b486b28642a5643264b18231432132b0a490a290a980213092ba90ba84b9b1a963a8b28642a5a49595a492632163613290a18271403132b0a690a490))).map Grid.toRows)
private def box11663_15_gram51_run96 : Option (Grid 12) := box11663_15_gram51_run96Rows.map Grid.ofRows
private theorem box11663_15_gram51_run96_eq : (box11663_15_gram51_run64.bind (run row11663Orientation.signs 32 0xa254a483a28342838243438232b084b9b486b28642a5643264b18231432132b0a490a290a980213092ba90ba84b9b1a963a8b28642a5a49595a492632163613290a18271403132b0a690a490)) = box11663_15_gram51_run96 := by decide +kernel

private def box11663_15_gram51_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_15_gram51_run96.bind (run row11663Orientation.signs 6 0xa254a483a283428382434382))).map Grid.toRows)
private def box11663_15_gram51_run128 : Option (Grid 12) := box11663_15_gram51_run128Rows.map Grid.ofRows
private theorem box11663_15_gram51_run128_eq : (box11663_15_gram51_run96.bind (run row11663Orientation.signs 6 0xa254a483a283428382434382)) = box11663_15_gram51_run128 := by decide +kernel

private theorem box11663_15_gram51_run : box11663_15_gram39_right.bind (run row11663Orientation.signs 134 0xa254a483a28342838243438232b084b9b486b28642a5643264b18231432132b0a490a290a980213092ba90ba84b9b1a963a8b28642a5a49595a492632163613290a18271403132b0a690a490a290a980938092807280b260b430213092ba90ba63a860a8649880b64293409392632163603290a143814031a2b072b032b091a0a690a98093809280b26090ba84b963a860a890a14381b4a091a0a6908490a98090ba619892b680b6a183a07390a184314031a9807230713091ba90baa6b896b893b881b361b3a0b370b3b8a3ba83a1837083a073603290a14381843132b0b13091ba60b8b38781b3a0b3b8a387a3ba83a183a0837083b13084b9a3b882b690b687b381b3b083b263b830b130) = box11663_15_gram51_run128 :=
  run_from_eq row11663Orientation.signs 32 102 0xa254a483a28342838243438232b084b9b486b28642a5643264b18231432132b0a490a290a980213092ba90ba84b9b1a963a8b28642a5a49595a492632163613290a18271403132b0a690a490a290a980938092807280b260b430213092ba90ba63a860a8649880b64293409392632163603290a143814031a2b072b032b091a0a690a98093809280b26090ba84b963a860a890a14381b4a091a0a6908490a98090ba619892b680b6a183a07390a184314031a9807230713091ba90baa6b896b893b881b361b3a0b370b3b8a3ba83a1837083a073603290a14381843132b0b13091ba60b8b38781b3a0b3b8a387a3ba83a183a0837083b13084b9a3b882b690b687b381b3b083b263b830b130 box11663_15_gram51_run0_eq (run_from_eq row11663Orientation.signs 32 70 0xa254a483a28342838243438232b084b9b486b28642a5643264b18231432132b0a490a290a980213092ba90ba84b9b1a963a8b28642a5a49595a492632163613290a18271403132b0a690a490a290a980938092807280b260b430213092ba90ba63a860a8649880b64293409392632163603290a143814031a2b072b032b091a0a690a98093809280b26090ba84b963a860a890a14381b4a091a0a6908490a98090ba619892b680b6a183a07390a184314031a9807230713091ba90baa6b896b893b881b361b3a0b370b3b8a3 box11663_15_gram51_run32_eq (run_from_eq row11663Orientation.signs 32 38 0xa254a483a28342838243438232b084b9b486b28642a5643264b18231432132b0a490a290a980213092ba90ba84b9b1a963a8b28642a5a49595a492632163613290a18271403132b0a690a490a290a980938092807280b260b430213092ba90ba63a860a8649880b64293409392632163603290a143814031a2b072b032b091a0a690a98093809280b26090ba box11663_15_gram51_run64_eq (run_from_eq row11663Orientation.signs 32 6 0xa254a483a28342838243438232b084b9b486b28642a5643264b18231432132b0a490a290a980213092ba90ba84b9b1a963a8b28642a5a49595a492632163613290a18271403132b0a690a490 box11663_15_gram51_run96_eq (box11663_15_gram51_run128_eq))))

def box11663_15_gram51 : Tree 12 := .close 134 0xa254a483a28342838243438232b084b9b486b28642a5643264b18231432132b0a490a290a980213092ba90ba84b9b1a963a8b28642a5a49595a492632163613290a18271403132b0a690a490a290a980938092807280b260b430213092ba90ba63a860a8649880b64293409392632163603290a143814031a2b072b032b091a0a690a98093809280b26090ba84b963a860a890a14381b4a091a0a6908490a98090ba619892b680b6a183a07390a184314031a9807230713091ba90baa6b896b893b881b361b3a0b370b3b8a3ba83a1837083a073603290a14381843132b0b13091ba60b8b38781b3a0b3b8a387a3ba83a183a0837083b13084b9a3b882b690b687b381b3b083b263b830b130
private theorem box11663_15_gram51_checked : box11663_15_gram51.checkToFrom row11663Orientation.signs (fun _ => false) box11663_15_gram39_right = true :=
  Tree.checkToFrom_close_eq box11663_15_gram51_run (by decide +kernel)

def box11663_15_gram39 : Tree 12 := .split 0 0x0 3 11 (74831993377561) box11663_15_gram40 box11663_15_gram51
private theorem box11663_15_gram39_checked : box11663_15_gram39.checkToFrom row11663Orientation.signs (fun _ => false) box11663_15_gram38_left = true :=
  Tree.checkToFrom_split_eq box11663_15_gram39_run box11663_15_gram39_left_eq box11663_15_gram39_right_eq box11663_15_gram40_checked box11663_15_gram51_checked

private theorem box11663_15_gram52_run : box11663_15_gram38_right.bind (run row11663Orientation.signs 0 0x0) = box11663_15_gram38_right :=
  run_from_zero row11663Orientation.signs 0 box11663_15_gram38_right

private def box11663_15_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_15_gram38_right 0 0 3 11 (74831993377561) false).map Grid.toRows)
private def box11663_15_gram52_left : Option (Grid 12) := box11663_15_gram52_leftRows.map Grid.ofRows
private theorem box11663_15_gram52_left_eq : splitChild? row11663Orientation.signs box11663_15_gram38_right 0 0 3 11 (74831993377561) false = box11663_15_gram52_left := by decide +kernel

private def box11663_15_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_15_gram38_right 0 0 3 11 (74831993377561) true).map Grid.toRows)
private def box11663_15_gram52_right : Option (Grid 12) := box11663_15_gram52_rightRows.map Grid.ofRows
private theorem box11663_15_gram52_right_eq : splitChild? row11663Orientation.signs box11663_15_gram38_right 0 0 3 11 (74831993377561) true = box11663_15_gram52_right := by decide +kernel

private def box11663_15_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_15_gram52_left.bind (run row11663Orientation.signs 3 0x87b370b3b230))).map Grid.toRows)
private def box11663_15_gram53_run0 : Option (Grid 12) := box11663_15_gram53_run0Rows.map Grid.ofRows
private theorem box11663_15_gram53_run0_eq : (box11663_15_gram52_left.bind (run row11663Orientation.signs 3 0x87b370b3b230)) = box11663_15_gram53_run0 := by decide +kernel

private theorem box11663_15_gram53_run : box11663_15_gram52_left.bind (run row11663Orientation.signs 3 0x87b370b3b230) = box11663_15_gram53_run0 :=
  box11663_15_gram53_run0_eq

private def box11663_15_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_15_gram53_run0 0 0 8 11 (-158078026403057) false).map Grid.toRows)
private def box11663_15_gram53_left : Option (Grid 12) := box11663_15_gram53_leftRows.map Grid.ofRows
private theorem box11663_15_gram53_left_eq : splitChild? row11663Orientation.signs box11663_15_gram53_run0 0 0 8 11 (-158078026403057) false = box11663_15_gram53_left := by decide +kernel

private def box11663_15_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_15_gram53_run0 0 0 8 11 (-158078026403057) true).map Grid.toRows)
private def box11663_15_gram53_right : Option (Grid 12) := box11663_15_gram53_rightRows.map Grid.ofRows
private theorem box11663_15_gram53_right_eq : splitChild? row11663Orientation.signs box11663_15_gram53_run0 0 0 8 11 (-158078026403057) true = box11663_15_gram53_right := by decide +kernel

private def box11663_15_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_15_gram53_left.bind (run row11663Orientation.signs 1 0xba83))).map Grid.toRows)
private def box11663_15_gram54_run0 : Option (Grid 12) := box11663_15_gram54_run0Rows.map Grid.ofRows
private theorem box11663_15_gram54_run0_eq : (box11663_15_gram53_left.bind (run row11663Orientation.signs 1 0xba83)) = box11663_15_gram54_run0 := by decide +kernel

private theorem box11663_15_gram54_run : box11663_15_gram53_left.bind (run row11663Orientation.signs 1 0xba83) = box11663_15_gram54_run0 :=
  box11663_15_gram54_run0_eq

def box11663_15_gram54 : Tree 12 := .close 1 0xba83
private theorem box11663_15_gram54_checked : box11663_15_gram54.checkToFrom row11663Orientation.signs (fun _ => false) box11663_15_gram53_left = true :=
  Tree.checkToFrom_close_eq box11663_15_gram54_run (by decide +kernel)

private def box11663_15_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_15_gram53_right.bind (run row11663Orientation.signs 1 0xa3b8))).map Grid.toRows)
private def box11663_15_gram55_run0 : Option (Grid 12) := box11663_15_gram55_run0Rows.map Grid.ofRows
private theorem box11663_15_gram55_run0_eq : (box11663_15_gram53_right.bind (run row11663Orientation.signs 1 0xa3b8)) = box11663_15_gram55_run0 := by decide +kernel

private theorem box11663_15_gram55_run : box11663_15_gram53_right.bind (run row11663Orientation.signs 1 0xa3b8) = box11663_15_gram55_run0 :=
  box11663_15_gram55_run0_eq

private def box11663_15_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_15_gram55_run0 0 0 0 11 (176082766348873) false).map Grid.toRows)
private def box11663_15_gram55_left : Option (Grid 12) := box11663_15_gram55_leftRows.map Grid.ofRows
private theorem box11663_15_gram55_left_eq : splitChild? row11663Orientation.signs box11663_15_gram55_run0 0 0 0 11 (176082766348873) false = box11663_15_gram55_left := by decide +kernel

private def box11663_15_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_15_gram55_run0 0 0 0 11 (176082766348873) true).map Grid.toRows)
private def box11663_15_gram55_right : Option (Grid 12) := box11663_15_gram55_rightRows.map Grid.ofRows
private theorem box11663_15_gram55_right_eq : splitChild? row11663Orientation.signs box11663_15_gram55_run0 0 0 0 11 (176082766348873) true = box11663_15_gram55_right := by decide +kernel

private def box11663_15_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_15_gram55_left.bind (run row11663Orientation.signs 20 0x21838172873272b032b02130b32032a882b6b26332b0b230723032a8a2b882b6b23032b0b23032b0))).map Grid.toRows)
private def box11663_15_gram56_run0 : Option (Grid 12) := box11663_15_gram56_run0Rows.map Grid.ofRows
private theorem box11663_15_gram56_run0_eq : (box11663_15_gram55_left.bind (run row11663Orientation.signs 20 0x21838172873272b032b02130b32032a882b6b26332b0b230723032a8a2b882b6b23032b0b23032b0)) = box11663_15_gram56_run0 := by decide +kernel

private theorem box11663_15_gram56_run : box11663_15_gram55_left.bind (run row11663Orientation.signs 20 0x21838172873272b032b02130b32032a882b6b26332b0b230723032a8a2b882b6b23032b0b23032b0) = box11663_15_gram56_run0 :=
  box11663_15_gram56_run0_eq

def box11663_15_gram56 : Tree 12 := .close 20 0x21838172873272b032b02130b32032a882b6b26332b0b230723032a8a2b882b6b23032b0b23032b0
private theorem box11663_15_gram56_checked : box11663_15_gram56.checkToFrom row11663Orientation.signs (fun _ => false) box11663_15_gram55_left = true :=
  Tree.checkToFrom_close_eq box11663_15_gram56_run (by decide +kernel)

private def box11663_15_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_15_gram55_right.bind (run row11663Orientation.signs 7 0x312032b621b332b0b230b130b320))).map Grid.toRows)
private def box11663_15_gram57_run0 : Option (Grid 12) := box11663_15_gram57_run0Rows.map Grid.ofRows
private theorem box11663_15_gram57_run0_eq : (box11663_15_gram55_right.bind (run row11663Orientation.signs 7 0x312032b621b332b0b230b130b320)) = box11663_15_gram57_run0 := by decide +kernel

private theorem box11663_15_gram57_run : box11663_15_gram55_right.bind (run row11663Orientation.signs 7 0x312032b621b332b0b230b130b320) = box11663_15_gram57_run0 :=
  box11663_15_gram57_run0_eq

def box11663_15_gram57 : Tree 12 := .close 7 0x312032b621b332b0b230b130b320
private theorem box11663_15_gram57_checked : box11663_15_gram57.checkToFrom row11663Orientation.signs (fun _ => false) box11663_15_gram55_right = true :=
  Tree.checkToFrom_close_eq box11663_15_gram57_run (by decide +kernel)

def box11663_15_gram55 : Tree 12 := .split 1 0xa3b8 0 11 (176082766348873) box11663_15_gram56 box11663_15_gram57
private theorem box11663_15_gram55_checked : box11663_15_gram55.checkToFrom row11663Orientation.signs (fun _ => false) box11663_15_gram53_right = true :=
  Tree.checkToFrom_split_eq box11663_15_gram55_run box11663_15_gram55_left_eq box11663_15_gram55_right_eq box11663_15_gram56_checked box11663_15_gram57_checked

def box11663_15_gram53 : Tree 12 := .split 3 0x87b370b3b230 8 11 (-158078026403057) box11663_15_gram54 box11663_15_gram55
private theorem box11663_15_gram53_checked : box11663_15_gram53.checkToFrom row11663Orientation.signs (fun _ => false) box11663_15_gram52_left = true :=
  Tree.checkToFrom_split_eq box11663_15_gram53_run box11663_15_gram53_left_eq box11663_15_gram53_right_eq box11663_15_gram54_checked box11663_15_gram55_checked

private def box11663_15_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_15_gram52_right.bind (run row11663Orientation.signs 12 0x2130a28082b6b8a38173a073b230b38787a37083a3b887b3))).map Grid.toRows)
private def box11663_15_gram58_run0 : Option (Grid 12) := box11663_15_gram58_run0Rows.map Grid.ofRows
private theorem box11663_15_gram58_run0_eq : (box11663_15_gram52_right.bind (run row11663Orientation.signs 12 0x2130a28082b6b8a38173a073b230b38787a37083a3b887b3)) = box11663_15_gram58_run0 := by decide +kernel

private theorem box11663_15_gram58_run : box11663_15_gram52_right.bind (run row11663Orientation.signs 12 0x2130a28082b6b8a38173a073b230b38787a37083a3b887b3) = box11663_15_gram58_run0 :=
  box11663_15_gram58_run0_eq

private def box11663_15_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_15_gram58_run0 0 0 0 11 (176082766348873) false).map Grid.toRows)
private def box11663_15_gram58_left : Option (Grid 12) := box11663_15_gram58_leftRows.map Grid.ofRows
private theorem box11663_15_gram58_left_eq : splitChild? row11663Orientation.signs box11663_15_gram58_run0 0 0 0 11 (176082766348873) false = box11663_15_gram58_left := by decide +kernel

private def box11663_15_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_15_gram58_run0 0 0 0 11 (176082766348873) true).map Grid.toRows)
private def box11663_15_gram58_right : Option (Grid 12) := box11663_15_gram58_rightRows.map Grid.ofRows
private theorem box11663_15_gram58_right_eq : splitChild? row11663Orientation.signs box11663_15_gram58_run0 0 0 0 11 (176082766348873) true = box11663_15_gram58_right := by decide +kernel

private def box11663_15_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_15_gram58_left.bind (run row11663Orientation.signs 10 0x83212130321021838132823121303210218332b0))).map Grid.toRows)
private def box11663_15_gram59_run0 : Option (Grid 12) := box11663_15_gram59_run0Rows.map Grid.ofRows
private theorem box11663_15_gram59_run0_eq : (box11663_15_gram58_left.bind (run row11663Orientation.signs 10 0x83212130321021838132823121303210218332b0)) = box11663_15_gram59_run0 := by decide +kernel

private theorem box11663_15_gram59_run : box11663_15_gram58_left.bind (run row11663Orientation.signs 10 0x83212130321021838132823121303210218332b0) = box11663_15_gram59_run0 :=
  box11663_15_gram59_run0_eq

def box11663_15_gram59 : Tree 12 := .close 10 0x83212130321021838132823121303210218332b0
private theorem box11663_15_gram59_checked : box11663_15_gram59.checkToFrom row11663Orientation.signs (fun _ => false) box11663_15_gram58_left = true :=
  Tree.checkToFrom_close_eq box11663_15_gram59_run (by decide +kernel)

private def box11663_15_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_15_gram58_right.bind (run row11663Orientation.signs 10 0x321032a821877280a2b872b870b872a882b6b230))).map Grid.toRows)
private def box11663_15_gram60_run0 : Option (Grid 12) := box11663_15_gram60_run0Rows.map Grid.ofRows
private theorem box11663_15_gram60_run0_eq : (box11663_15_gram58_right.bind (run row11663Orientation.signs 10 0x321032a821877280a2b872b870b872a882b6b230)) = box11663_15_gram60_run0 := by decide +kernel

private theorem box11663_15_gram60_run : box11663_15_gram58_right.bind (run row11663Orientation.signs 10 0x321032a821877280a2b872b870b872a882b6b230) = box11663_15_gram60_run0 :=
  box11663_15_gram60_run0_eq

def box11663_15_gram60 : Tree 12 := .close 10 0x321032a821877280a2b872b870b872a882b6b230
private theorem box11663_15_gram60_checked : box11663_15_gram60.checkToFrom row11663Orientation.signs (fun _ => false) box11663_15_gram58_right = true :=
  Tree.checkToFrom_close_eq box11663_15_gram60_run (by decide +kernel)

def box11663_15_gram58 : Tree 12 := .split 12 0x2130a28082b6b8a38173a073b230b38787a37083a3b887b3 0 11 (176082766348873) box11663_15_gram59 box11663_15_gram60
private theorem box11663_15_gram58_checked : box11663_15_gram58.checkToFrom row11663Orientation.signs (fun _ => false) box11663_15_gram52_right = true :=
  Tree.checkToFrom_split_eq box11663_15_gram58_run box11663_15_gram58_left_eq box11663_15_gram58_right_eq box11663_15_gram59_checked box11663_15_gram60_checked

def box11663_15_gram52 : Tree 12 := .split 0 0x0 3 11 (74831993377561) box11663_15_gram53 box11663_15_gram58
private theorem box11663_15_gram52_checked : box11663_15_gram52.checkToFrom row11663Orientation.signs (fun _ => false) box11663_15_gram38_right = true :=
  Tree.checkToFrom_split_eq box11663_15_gram52_run box11663_15_gram52_left_eq box11663_15_gram52_right_eq box11663_15_gram53_checked box11663_15_gram58_checked

def box11663_15_gram38 : Tree 12 := .split 1 0xb286 0 11 (142466675048307) box11663_15_gram39 box11663_15_gram52
theorem box11663_15_gram38_checked : box11663_15_gram38.checkToFrom row11663Orientation.signs (fun _ => false) box11663_15_gram37_left = true :=
  Tree.checkToFrom_split_eq box11663_15_gram38_run box11663_15_gram38_left_eq box11663_15_gram38_right_eq box11663_15_gram39_checked box11663_15_gram52_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
