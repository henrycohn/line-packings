module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11663Box09.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11663Box09.Bounds

/-! # Gram checks for row 11663 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box11663_9_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_9_gram47_right.bind (run row11663Orientation.signs 1 0xb230))).map Grid.toRows)
private def box11663_9_gram93_run0 : Option (Grid 12) := box11663_9_gram93_run0Rows.map Grid.ofRows
private theorem box11663_9_gram93_run0_eq : (box11663_9_gram47_right.bind (run row11663Orientation.signs 1 0xb230)) = box11663_9_gram93_run0 := by decide +kernel

private theorem box11663_9_gram93_run : box11663_9_gram47_right.bind (run row11663Orientation.signs 1 0xb230) = box11663_9_gram93_run0 :=
  box11663_9_gram93_run0_eq

private def box11663_9_gram93_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_9_gram93_run0 0 0 3 11 (69358615698395) false).map Grid.toRows)
private def box11663_9_gram93_left : Option (Grid 12) := box11663_9_gram93_leftRows.map Grid.ofRows
private theorem box11663_9_gram93_left_eq : splitChild? row11663Orientation.signs box11663_9_gram93_run0 0 0 3 11 (69358615698395) false = box11663_9_gram93_left := by decide +kernel

private def box11663_9_gram93_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_9_gram93_run0 0 0 3 11 (69358615698395) true).map Grid.toRows)
private def box11663_9_gram93_right : Option (Grid 12) := box11663_9_gram93_rightRows.map Grid.ofRows
private theorem box11663_9_gram93_right_eq : splitChild? row11663Orientation.signs box11663_9_gram93_run0 0 0 3 11 (69358615698395) true = box11663_9_gram93_right := by decide +kernel

private def box11663_9_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_9_gram93_left.bind (run row11663Orientation.signs 3 0x213032b6b230))).map Grid.toRows)
private def box11663_9_gram94_run0 : Option (Grid 12) := box11663_9_gram94_run0Rows.map Grid.ofRows
private theorem box11663_9_gram94_run0_eq : (box11663_9_gram93_left.bind (run row11663Orientation.signs 3 0x213032b6b230)) = box11663_9_gram94_run0 := by decide +kernel

private theorem box11663_9_gram94_run : box11663_9_gram93_left.bind (run row11663Orientation.signs 3 0x213032b6b230) = box11663_9_gram94_run0 :=
  box11663_9_gram94_run0_eq

private def box11663_9_gram94_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_9_gram94_run0 0 0 8 11 (-69094882116934) false).map Grid.toRows)
private def box11663_9_gram94_left : Option (Grid 12) := box11663_9_gram94_leftRows.map Grid.ofRows
private theorem box11663_9_gram94_left_eq : splitChild? row11663Orientation.signs box11663_9_gram94_run0 0 0 8 11 (-69094882116934) false = box11663_9_gram94_left := by decide +kernel

private def box11663_9_gram94_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_9_gram94_run0 0 0 8 11 (-69094882116934) true).map Grid.toRows)
private def box11663_9_gram94_right : Option (Grid 12) := box11663_9_gram94_rightRows.map Grid.ofRows
private theorem box11663_9_gram94_right_eq : splitChild? row11663Orientation.signs box11663_9_gram94_run0 0 0 8 11 (-69094882116934) true = box11663_9_gram94_right := by decide +kernel

private theorem box11663_9_gram95_run : box11663_9_gram94_left.bind (run row11663Orientation.signs 0 0x0) = box11663_9_gram94_left :=
  run_from_zero row11663Orientation.signs 0 box11663_9_gram94_left

private def box11663_9_gram95_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_9_gram94_left 0 0 0 11 (171375553287004) false).map Grid.toRows)
private def box11663_9_gram95_left : Option (Grid 12) := box11663_9_gram95_leftRows.map Grid.ofRows
private theorem box11663_9_gram95_left_eq : splitChild? row11663Orientation.signs box11663_9_gram94_left 0 0 0 11 (171375553287004) false = box11663_9_gram95_left := by decide +kernel

private def box11663_9_gram95_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_9_gram94_left 0 0 0 11 (171375553287004) true).map Grid.toRows)
private def box11663_9_gram95_right : Option (Grid 12) := box11663_9_gram95_rightRows.map Grid.ofRows
private theorem box11663_9_gram95_right_eq : splitChild? row11663Orientation.signs box11663_9_gram94_left 0 0 0 11 (171375553287004) true = box11663_9_gram95_right := by decide +kernel

private def box11663_9_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_9_gram95_left.bind (run row11663Orientation.signs 5 0xb32032b6b26332b0b230))).map Grid.toRows)
private def box11663_9_gram96_run0 : Option (Grid 12) := box11663_9_gram96_run0Rows.map Grid.ofRows
private theorem box11663_9_gram96_run0_eq : (box11663_9_gram95_left.bind (run row11663Orientation.signs 5 0xb32032b6b26332b0b230)) = box11663_9_gram96_run0 := by decide +kernel

private theorem box11663_9_gram96_run : box11663_9_gram95_left.bind (run row11663Orientation.signs 5 0xb32032b6b26332b0b230) = box11663_9_gram96_run0 :=
  box11663_9_gram96_run0_eq

def box11663_9_gram96 : Tree 12 := .close 5 0xb32032b6b26332b0b230
private theorem box11663_9_gram96_checked : box11663_9_gram96.checkToFrom row11663Orientation.signs (fun _ => false) box11663_9_gram95_left = true :=
  Tree.checkToFrom_close_eq box11663_9_gram96_run (by decide +kernel)

private def box11663_9_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_9_gram95_right.bind (run row11663Orientation.signs 8 0x321032b621b3b26332b0b230b130b320))).map Grid.toRows)
private def box11663_9_gram97_run0 : Option (Grid 12) := box11663_9_gram97_run0Rows.map Grid.ofRows
private theorem box11663_9_gram97_run0_eq : (box11663_9_gram95_right.bind (run row11663Orientation.signs 8 0x321032b621b3b26332b0b230b130b320)) = box11663_9_gram97_run0 := by decide +kernel

private theorem box11663_9_gram97_run : box11663_9_gram95_right.bind (run row11663Orientation.signs 8 0x321032b621b3b26332b0b230b130b320) = box11663_9_gram97_run0 :=
  box11663_9_gram97_run0_eq

def box11663_9_gram97 : Tree 12 := .close 8 0x321032b621b3b26332b0b230b130b320
private theorem box11663_9_gram97_checked : box11663_9_gram97.checkToFrom row11663Orientation.signs (fun _ => false) box11663_9_gram95_right = true :=
  Tree.checkToFrom_close_eq box11663_9_gram97_run (by decide +kernel)

def box11663_9_gram95 : Tree 12 := .split 0 0x0 0 11 (171375553287004) box11663_9_gram96 box11663_9_gram97
private theorem box11663_9_gram95_checked : box11663_9_gram95.checkToFrom row11663Orientation.signs (fun _ => false) box11663_9_gram94_left = true :=
  Tree.checkToFrom_split_eq box11663_9_gram95_run box11663_9_gram95_left_eq box11663_9_gram95_right_eq box11663_9_gram96_checked box11663_9_gram97_checked

private def box11663_9_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_9_gram94_right.bind (run row11663Orientation.signs 12 0xb06360326398329892b682b6b89696b893b893b6b89696b8))).map Grid.toRows)
private def box11663_9_gram98_run0 : Option (Grid 12) := box11663_9_gram98_run0Rows.map Grid.ofRows
private theorem box11663_9_gram98_run0_eq : (box11663_9_gram94_right.bind (run row11663Orientation.signs 12 0xb06360326398329892b682b6b89696b893b893b6b89696b8)) = box11663_9_gram98_run0 := by decide +kernel

private theorem box11663_9_gram98_run : box11663_9_gram94_right.bind (run row11663Orientation.signs 12 0xb06360326398329892b682b6b89696b893b893b6b89696b8) = box11663_9_gram98_run0 :=
  box11663_9_gram98_run0_eq

def box11663_9_gram98 : Tree 12 := .close 12 0xb06360326398329892b682b6b89696b893b893b6b89696b8
private theorem box11663_9_gram98_checked : box11663_9_gram98.checkToFrom row11663Orientation.signs (fun _ => false) box11663_9_gram94_right = true :=
  Tree.checkToFrom_close_eq box11663_9_gram98_run (by decide +kernel)

def box11663_9_gram94 : Tree 12 := .split 3 0x213032b6b230 8 11 (-69094882116934) box11663_9_gram95 box11663_9_gram98
private theorem box11663_9_gram94_checked : box11663_9_gram94.checkToFrom row11663Orientation.signs (fun _ => false) box11663_9_gram93_left = true :=
  Tree.checkToFrom_split_eq box11663_9_gram94_run box11663_9_gram94_left_eq box11663_9_gram94_right_eq box11663_9_gram95_checked box11663_9_gram98_checked

private theorem box11663_9_gram99_run : box11663_9_gram93_right.bind (run row11663Orientation.signs 0 0x0) = box11663_9_gram93_right :=
  run_from_zero row11663Orientation.signs 0 box11663_9_gram93_right

private def box11663_9_gram99_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_9_gram93_right 0 0 8 11 (-69094882116934) false).map Grid.toRows)
private def box11663_9_gram99_left : Option (Grid 12) := box11663_9_gram99_leftRows.map Grid.ofRows
private theorem box11663_9_gram99_left_eq : splitChild? row11663Orientation.signs box11663_9_gram93_right 0 0 8 11 (-69094882116934) false = box11663_9_gram99_left := by decide +kernel

private def box11663_9_gram99_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_9_gram93_right 0 0 8 11 (-69094882116934) true).map Grid.toRows)
private def box11663_9_gram99_right : Option (Grid 12) := box11663_9_gram99_rightRows.map Grid.ofRows
private theorem box11663_9_gram99_right_eq : splitChild? row11663Orientation.signs box11663_9_gram93_right 0 0 8 11 (-69094882116934) true = box11663_9_gram99_right := by decide +kernel

private def box11663_9_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_9_gram99_left.bind (run row11663Orientation.signs 1 0x82b6))).map Grid.toRows)
private def box11663_9_gram100_run0 : Option (Grid 12) := box11663_9_gram100_run0Rows.map Grid.ofRows
private theorem box11663_9_gram100_run0_eq : (box11663_9_gram99_left.bind (run row11663Orientation.signs 1 0x82b6)) = box11663_9_gram100_run0 := by decide +kernel

private theorem box11663_9_gram100_run : box11663_9_gram99_left.bind (run row11663Orientation.signs 1 0x82b6) = box11663_9_gram100_run0 :=
  box11663_9_gram100_run0_eq

private def box11663_9_gram100_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_9_gram100_run0 0 0 0 11 (171375553287004) false).map Grid.toRows)
private def box11663_9_gram100_left : Option (Grid 12) := box11663_9_gram100_leftRows.map Grid.ofRows
private theorem box11663_9_gram100_left_eq : splitChild? row11663Orientation.signs box11663_9_gram100_run0 0 0 0 11 (171375553287004) false = box11663_9_gram100_left := by decide +kernel

private def box11663_9_gram100_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_9_gram100_run0 0 0 0 11 (171375553287004) true).map Grid.toRows)
private def box11663_9_gram100_right : Option (Grid 12) := box11663_9_gram100_rightRows.map Grid.ofRows
private theorem box11663_9_gram100_right_eq : splitChild? row11663Orientation.signs box11663_9_gram100_run0 0 0 0 11 (171375553287004) true = box11663_9_gram100_right := by decide +kernel

private theorem box11663_9_gram101_run : box11663_9_gram100_left.bind (run row11663Orientation.signs 0 0x0) = box11663_9_gram100_left :=
  run_from_zero row11663Orientation.signs 0 box11663_9_gram100_left

private def box11663_9_gram101_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_9_gram100_left 0 0 3 11 (92379220116636) false).map Grid.toRows)
private def box11663_9_gram101_left : Option (Grid 12) := box11663_9_gram101_leftRows.map Grid.ofRows
private theorem box11663_9_gram101_left_eq : splitChild? row11663Orientation.signs box11663_9_gram100_left 0 0 3 11 (92379220116636) false = box11663_9_gram101_left := by decide +kernel

private def box11663_9_gram101_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_9_gram100_left 0 0 3 11 (92379220116636) true).map Grid.toRows)
private def box11663_9_gram101_right : Option (Grid 12) := box11663_9_gram101_rightRows.map Grid.ofRows
private theorem box11663_9_gram101_right_eq : splitChild? row11663Orientation.signs box11663_9_gram100_left 0 0 3 11 (92379220116636) true = box11663_9_gram101_right := by decide +kernel

private def box11663_9_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_9_gram101_left.bind (run row11663Orientation.signs 32 0xb862b8328231b23021303210b286218382312130321082b62183b23021303210218321308120321082b621838172873232b0b280b230213082b672b3b26372b032b0b230723087b370b3b26332b0b230))).map Grid.toRows)
private def box11663_9_gram102_run0 : Option (Grid 12) := box11663_9_gram102_run0Rows.map Grid.ofRows
private theorem box11663_9_gram102_run0_eq : (box11663_9_gram101_left.bind (run row11663Orientation.signs 32 0xb862b8328231b23021303210b286218382312130321082b62183b23021303210218321308120321082b621838172873232b0b280b230213082b672b3b26372b032b0b230723087b370b3b26332b0b230)) = box11663_9_gram102_run0 := by decide +kernel

private def box11663_9_gram102_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_9_gram102_run0.bind (run row11663Orientation.signs 8 0xb862b8328231b23021303210b2862183))).map Grid.toRows)
private def box11663_9_gram102_run32 : Option (Grid 12) := box11663_9_gram102_run32Rows.map Grid.ofRows
private theorem box11663_9_gram102_run32_eq : (box11663_9_gram102_run0.bind (run row11663Orientation.signs 8 0xb862b8328231b23021303210b2862183)) = box11663_9_gram102_run32 := by decide +kernel

private theorem box11663_9_gram102_run : box11663_9_gram101_left.bind (run row11663Orientation.signs 40 0xb862b8328231b23021303210b286218382312130321082b62183b23021303210218321308120321082b621838172873232b0b280b230213082b672b3b26372b032b0b230723087b370b3b26332b0b230) = box11663_9_gram102_run32 :=
  run_from_eq row11663Orientation.signs 32 8 0xb862b8328231b23021303210b286218382312130321082b62183b23021303210218321308120321082b621838172873232b0b280b230213082b672b3b26372b032b0b230723087b370b3b26332b0b230 box11663_9_gram102_run0_eq (box11663_9_gram102_run32_eq)

def box11663_9_gram102 : Tree 12 := .close 40 0xb862b8328231b23021303210b286218382312130321082b62183b23021303210218321308120321082b621838172873232b0b280b230213082b672b3b26372b032b0b230723087b370b3b26332b0b230
private theorem box11663_9_gram102_checked : box11663_9_gram102.checkToFrom row11663Orientation.signs (fun _ => false) box11663_9_gram101_left = true :=
  Tree.checkToFrom_close_eq box11663_9_gram102_run (by decide +kernel)

private def box11663_9_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_9_gram101_right.bind (run row11663Orientation.signs 8 0x617076b361b370b360b3603232b0b130))).map Grid.toRows)
private def box11663_9_gram103_run0 : Option (Grid 12) := box11663_9_gram103_run0Rows.map Grid.ofRows
private theorem box11663_9_gram103_run0_eq : (box11663_9_gram101_right.bind (run row11663Orientation.signs 8 0x617076b361b370b360b3603232b0b130)) = box11663_9_gram103_run0 := by decide +kernel

private theorem box11663_9_gram103_run : box11663_9_gram101_right.bind (run row11663Orientation.signs 8 0x617076b361b370b360b3603232b0b130) = box11663_9_gram103_run0 :=
  box11663_9_gram103_run0_eq

private def box11663_9_gram103_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_9_gram103_run0 0 0 8 11 (-91983619744444) false).map Grid.toRows)
private def box11663_9_gram103_left : Option (Grid 12) := box11663_9_gram103_leftRows.map Grid.ofRows
private theorem box11663_9_gram103_left_eq : splitChild? row11663Orientation.signs box11663_9_gram103_run0 0 0 8 11 (-91983619744444) false = box11663_9_gram103_left := by decide +kernel

private def box11663_9_gram103_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_9_gram103_run0 0 0 8 11 (-91983619744444) true).map Grid.toRows)
private def box11663_9_gram103_right : Option (Grid 12) := box11663_9_gram103_rightRows.map Grid.ofRows
private theorem box11663_9_gram103_right_eq : splitChild? row11663Orientation.signs box11663_9_gram103_run0 0 0 8 11 (-91983619744444) true = box11663_9_gram103_right := by decide +kernel

private def box11663_9_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_9_gram103_left.bind (run row11663Orientation.signs 32 0x108280628132603282316031632121306120321061982183608281326032823121303210218332b0b2802130321080b6218332b0b26021303210609880b62183603232b0b260213090b860b890b680b660b8603161b8619891ba90baa183ba73a073807396b8a3b882b687b381b3))).map Grid.toRows)
private def box11663_9_gram104_run0 : Option (Grid 12) := box11663_9_gram104_run0Rows.map Grid.ofRows
private theorem box11663_9_gram104_run0_eq : (box11663_9_gram103_left.bind (run row11663Orientation.signs 32 0x108280628132603282316031632121306120321061982183608281326032823121303210218332b0b2802130321080b6218332b0b26021303210609880b62183603232b0b260213090b860b890b680b660b8603161b8619891ba90baa183ba73a073807396b8a3b882b687b381b3)) = box11663_9_gram104_run0 := by decide +kernel

private def box11663_9_gram104_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_9_gram104_run0.bind (run row11663Orientation.signs 23 0x108280628132603282316031632121306120321061982183608281326032823121303210218332b0b28021303210))).map Grid.toRows)
private def box11663_9_gram104_run32 : Option (Grid 12) := box11663_9_gram104_run32Rows.map Grid.ofRows
private theorem box11663_9_gram104_run32_eq : (box11663_9_gram104_run0.bind (run row11663Orientation.signs 23 0x108280628132603282316031632121306120321061982183608281326032823121303210218332b0b28021303210)) = box11663_9_gram104_run32 := by decide +kernel

private theorem box11663_9_gram104_run : box11663_9_gram103_left.bind (run row11663Orientation.signs 55 0x108280628132603282316031632121306120321061982183608281326032823121303210218332b0b2802130321080b6218332b0b26021303210609880b62183603232b0b260213090b860b890b680b660b8603161b8619891ba90baa183ba73a073807396b8a3b882b687b381b3) = box11663_9_gram104_run32 :=
  run_from_eq row11663Orientation.signs 32 23 0x108280628132603282316031632121306120321061982183608281326032823121303210218332b0b2802130321080b6218332b0b26021303210609880b62183603232b0b260213090b860b890b680b660b8603161b8619891ba90baa183ba73a073807396b8a3b882b687b381b3 box11663_9_gram104_run0_eq (box11663_9_gram104_run32_eq)

def box11663_9_gram104 : Tree 12 := .close 55 0x108280628132603282316031632121306120321061982183608281326032823121303210218332b0b2802130321080b6218332b0b26021303210609880b62183603232b0b260213090b860b890b680b660b8603161b8619891ba90baa183ba73a073807396b8a3b882b687b381b3
private theorem box11663_9_gram104_checked : box11663_9_gram104.checkToFrom row11663Orientation.signs (fun _ => false) box11663_9_gram103_left = true :=
  Tree.checkToFrom_close_eq box11663_9_gram104_run (by decide +kernel)

private def box11663_9_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_9_gram103_right.bind (run row11663Orientation.signs 3 0x96b8a3b893b8))).map Grid.toRows)
private def box11663_9_gram105_run0 : Option (Grid 12) := box11663_9_gram105_run0Rows.map Grid.ofRows
private theorem box11663_9_gram105_run0_eq : (box11663_9_gram103_right.bind (run row11663Orientation.signs 3 0x96b8a3b893b8)) = box11663_9_gram105_run0 := by decide +kernel

private theorem box11663_9_gram105_run : box11663_9_gram103_right.bind (run row11663Orientation.signs 3 0x96b8a3b893b8) = box11663_9_gram105_run0 :=
  box11663_9_gram105_run0_eq

private def box11663_9_gram105_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_9_gram105_run0 0 0 0 11 (153322208826586) false).map Grid.toRows)
private def box11663_9_gram105_left : Option (Grid 12) := box11663_9_gram105_leftRows.map Grid.ofRows
private theorem box11663_9_gram105_left_eq : splitChild? row11663Orientation.signs box11663_9_gram105_run0 0 0 0 11 (153322208826586) false = box11663_9_gram105_left := by decide +kernel

private def box11663_9_gram105_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_9_gram105_run0 0 0 0 11 (153322208826586) true).map Grid.toRows)
private def box11663_9_gram105_right : Option (Grid 12) := box11663_9_gram105_rightRows.map Grid.ofRows
private theorem box11663_9_gram105_right_eq : splitChild? row11663Orientation.signs box11663_9_gram105_run0 0 0 0 11 (153322208826586) true = box11663_9_gram105_right := by decide +kernel

private def box11663_9_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_9_gram105_left.bind (run row11663Orientation.signs 32 0x9142924142a5a2544293a483a28321838143a3924361823184b964b991b8b498619821839243938264328132843182319321432132b0b4302130421084b992b6b2866493429381326132823140319321432132b0b430213043204210b286429321838231403193214321402132b02130b286928642a54293a283218343918231932132b0213091b892b6b2862183a2739132813282b072b032b0b280213082b032b0b26060b892b681b3b26332b0b130))).map Grid.toRows)
private def box11663_9_gram106_run0 : Option (Grid 12) := box11663_9_gram106_run0Rows.map Grid.ofRows
private theorem box11663_9_gram106_run0_eq : (box11663_9_gram105_left.bind (run row11663Orientation.signs 32 0x9142924142a5a2544293a483a28321838143a3924361823184b964b991b8b498619821839243938264328132843182319321432132b0b4302130421084b992b6b2866493429381326132823140319321432132b0b430213043204210b286429321838231403193214321402132b02130b286928642a54293a283218343918231932132b0213091b892b6b2862183a2739132813282b072b032b0b280213082b032b0b26060b892b681b3b26332b0b130)) = box11663_9_gram106_run0 := by decide +kernel

private def box11663_9_gram106_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_9_gram106_run0.bind (run row11663Orientation.signs 32 0x9142924142a5a2544293a483a28321838143a3924361823184b964b991b8b498619821839243938264328132843182319321432132b0b4302130421084b992b6b2866493429381326132823140319321432132b0b430213043204210b286429321838231403193214321402132b02130))).map Grid.toRows)
private def box11663_9_gram106_run32 : Option (Grid 12) := box11663_9_gram106_run32Rows.map Grid.ofRows
private theorem box11663_9_gram106_run32_eq : (box11663_9_gram106_run0.bind (run row11663Orientation.signs 32 0x9142924142a5a2544293a483a28321838143a3924361823184b964b991b8b498619821839243938264328132843182319321432132b0b4302130421084b992b6b2866493429381326132823140319321432132b0b430213043204210b286429321838231403193214321402132b02130)) = box11663_9_gram106_run32 := by decide +kernel

private def box11663_9_gram106_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_9_gram106_run32.bind (run row11663Orientation.signs 24 0x9142924142a5a2544293a483a28321838143a3924361823184b964b991b8b49861982183924393826432813284318231))).map Grid.toRows)
private def box11663_9_gram106_run64 : Option (Grid 12) := box11663_9_gram106_run64Rows.map Grid.ofRows
private theorem box11663_9_gram106_run64_eq : (box11663_9_gram106_run32.bind (run row11663Orientation.signs 24 0x9142924142a5a2544293a483a28321838143a3924361823184b964b991b8b49861982183924393826432813284318231)) = box11663_9_gram106_run64 := by decide +kernel

private theorem box11663_9_gram106_run : box11663_9_gram105_left.bind (run row11663Orientation.signs 88 0x9142924142a5a2544293a483a28321838143a3924361823184b964b991b8b498619821839243938264328132843182319321432132b0b4302130421084b992b6b2866493429381326132823140319321432132b0b430213043204210b286429321838231403193214321402132b02130b286928642a54293a283218343918231932132b0213091b892b6b2862183a2739132813282b072b032b0b280213082b032b0b26060b892b681b3b26332b0b130) = box11663_9_gram106_run64 :=
  run_from_eq row11663Orientation.signs 32 56 0x9142924142a5a2544293a483a28321838143a3924361823184b964b991b8b498619821839243938264328132843182319321432132b0b4302130421084b992b6b2866493429381326132823140319321432132b0b430213043204210b286429321838231403193214321402132b02130b286928642a54293a283218343918231932132b0213091b892b6b2862183a2739132813282b072b032b0b280213082b032b0b26060b892b681b3b26332b0b130 box11663_9_gram106_run0_eq (run_from_eq row11663Orientation.signs 32 24 0x9142924142a5a2544293a483a28321838143a3924361823184b964b991b8b498619821839243938264328132843182319321432132b0b4302130421084b992b6b2866493429381326132823140319321432132b0b430213043204210b286429321838231403193214321402132b02130 box11663_9_gram106_run32_eq (box11663_9_gram106_run64_eq))

def box11663_9_gram106 : Tree 12 := .close 88 0x9142924142a5a2544293a483a28321838143a3924361823184b964b991b8b498619821839243938264328132843182319321432132b0b4302130421084b992b6b2866493429381326132823140319321432132b0b430213043204210b286429321838231403193214321402132b02130b286928642a54293a283218343918231932132b0213091b892b6b2862183a2739132813282b072b032b0b280213082b032b0b26060b892b681b3b26332b0b130
private theorem box11663_9_gram106_checked : box11663_9_gram106.checkToFrom row11663Orientation.signs (fun _ => false) box11663_9_gram105_left = true :=
  Tree.checkToFrom_close_eq box11663_9_gram106_run (by decide +kernel)

private def box11663_9_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_9_gram105_right.bind (run row11663Orientation.signs 16 0xb8212130b820b1203210218382b032b0b280213082b6b28681b382b032b0b230))).map Grid.toRows)
private def box11663_9_gram107_run0 : Option (Grid 12) := box11663_9_gram107_run0Rows.map Grid.ofRows
private theorem box11663_9_gram107_run0_eq : (box11663_9_gram105_right.bind (run row11663Orientation.signs 16 0xb8212130b820b1203210218382b032b0b280213082b6b28681b382b032b0b230)) = box11663_9_gram107_run0 := by decide +kernel

private theorem box11663_9_gram107_run : box11663_9_gram105_right.bind (run row11663Orientation.signs 16 0xb8212130b820b1203210218382b032b0b280213082b6b28681b382b032b0b230) = box11663_9_gram107_run0 :=
  box11663_9_gram107_run0_eq

def box11663_9_gram107 : Tree 12 := .close 16 0xb8212130b820b1203210218382b032b0b280213082b6b28681b382b032b0b230
private theorem box11663_9_gram107_checked : box11663_9_gram107.checkToFrom row11663Orientation.signs (fun _ => false) box11663_9_gram105_right = true :=
  Tree.checkToFrom_close_eq box11663_9_gram107_run (by decide +kernel)

def box11663_9_gram105 : Tree 12 := .split 3 0x96b8a3b893b8 0 11 (153322208826586) box11663_9_gram106 box11663_9_gram107
private theorem box11663_9_gram105_checked : box11663_9_gram105.checkToFrom row11663Orientation.signs (fun _ => false) box11663_9_gram103_right = true :=
  Tree.checkToFrom_split_eq box11663_9_gram105_run box11663_9_gram105_left_eq box11663_9_gram105_right_eq box11663_9_gram106_checked box11663_9_gram107_checked

def box11663_9_gram103 : Tree 12 := .split 8 0x617076b361b370b360b3603232b0b130 8 11 (-91983619744444) box11663_9_gram104 box11663_9_gram105
private theorem box11663_9_gram103_checked : box11663_9_gram103.checkToFrom row11663Orientation.signs (fun _ => false) box11663_9_gram101_right = true :=
  Tree.checkToFrom_split_eq box11663_9_gram103_run box11663_9_gram103_left_eq box11663_9_gram103_right_eq box11663_9_gram104_checked box11663_9_gram105_checked

def box11663_9_gram101 : Tree 12 := .split 0 0x0 3 11 (92379220116636) box11663_9_gram102 box11663_9_gram103
private theorem box11663_9_gram101_checked : box11663_9_gram101.checkToFrom row11663Orientation.signs (fun _ => false) box11663_9_gram100_left = true :=
  Tree.checkToFrom_split_eq box11663_9_gram101_run box11663_9_gram101_left_eq box11663_9_gram101_right_eq box11663_9_gram102_checked box11663_9_gram103_checked

private def box11663_9_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_9_gram100_right.bind (run row11663Orientation.signs 2 0x32b0b230))).map Grid.toRows)
private def box11663_9_gram108_run0 : Option (Grid 12) := box11663_9_gram108_run0Rows.map Grid.ofRows
private theorem box11663_9_gram108_run0_eq : (box11663_9_gram100_right.bind (run row11663Orientation.signs 2 0x32b0b230)) = box11663_9_gram108_run0 := by decide +kernel

private theorem box11663_9_gram108_run : box11663_9_gram100_right.bind (run row11663Orientation.signs 2 0x32b0b230) = box11663_9_gram108_run0 :=
  box11663_9_gram108_run0_eq

private def box11663_9_gram108_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_9_gram108_run0 0 0 3 11 (92379220116636) false).map Grid.toRows)
private def box11663_9_gram108_left : Option (Grid 12) := box11663_9_gram108_leftRows.map Grid.ofRows
private theorem box11663_9_gram108_left_eq : splitChild? row11663Orientation.signs box11663_9_gram108_run0 0 0 3 11 (92379220116636) false = box11663_9_gram108_left := by decide +kernel

private def box11663_9_gram108_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_9_gram108_run0 0 0 3 11 (92379220116636) true).map Grid.toRows)
private def box11663_9_gram108_right : Option (Grid 12) := box11663_9_gram108_rightRows.map Grid.ofRows
private theorem box11663_9_gram108_right_eq : splitChild? row11663Orientation.signs box11663_9_gram108_run0 0 0 3 11 (92379220116636) true = box11663_9_gram108_right := by decide +kernel

private def box11663_9_gram109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_9_gram108_left.bind (run row11663Orientation.signs 4 0xb32032b6b263b230))).map Grid.toRows)
private def box11663_9_gram109_run0 : Option (Grid 12) := box11663_9_gram109_run0Rows.map Grid.ofRows
private theorem box11663_9_gram109_run0_eq : (box11663_9_gram108_left.bind (run row11663Orientation.signs 4 0xb32032b6b263b230)) = box11663_9_gram109_run0 := by decide +kernel

private theorem box11663_9_gram109_run : box11663_9_gram108_left.bind (run row11663Orientation.signs 4 0xb32032b6b263b230) = box11663_9_gram109_run0 :=
  box11663_9_gram109_run0_eq

def box11663_9_gram109 : Tree 12 := .close 4 0xb32032b6b263b230
private theorem box11663_9_gram109_checked : box11663_9_gram109.checkToFrom row11663Orientation.signs (fun _ => false) box11663_9_gram108_left = true :=
  Tree.checkToFrom_close_eq box11663_9_gram109_run (by decide +kernel)

private def box11663_9_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_9_gram108_right.bind (run row11663Orientation.signs 8 0x213082b672b6b23087b370b332b0b130))).map Grid.toRows)
private def box11663_9_gram110_run0 : Option (Grid 12) := box11663_9_gram110_run0Rows.map Grid.ofRows
private theorem box11663_9_gram110_run0_eq : (box11663_9_gram108_right.bind (run row11663Orientation.signs 8 0x213082b672b6b23087b370b332b0b130)) = box11663_9_gram110_run0 := by decide +kernel

private theorem box11663_9_gram110_run : box11663_9_gram108_right.bind (run row11663Orientation.signs 8 0x213082b672b6b23087b370b332b0b130) = box11663_9_gram110_run0 :=
  box11663_9_gram110_run0_eq

private def box11663_9_gram110_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_9_gram110_run0 0 0 8 11 (-91983619744444) false).map Grid.toRows)
private def box11663_9_gram110_left : Option (Grid 12) := box11663_9_gram110_leftRows.map Grid.ofRows
private theorem box11663_9_gram110_left_eq : splitChild? row11663Orientation.signs box11663_9_gram110_run0 0 0 8 11 (-91983619744444) false = box11663_9_gram110_left := by decide +kernel

private def box11663_9_gram110_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_9_gram110_run0 0 0 8 11 (-91983619744444) true).map Grid.toRows)
private def box11663_9_gram110_right : Option (Grid 12) := box11663_9_gram110_rightRows.map Grid.ofRows
private theorem box11663_9_gram110_right_eq : splitChild? row11663Orientation.signs box11663_9_gram110_run0 0 0 8 11 (-91983619744444) true = box11663_9_gram110_right := by decide +kernel

private def box11663_9_gram111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_9_gram110_left.bind (run row11663Orientation.signs 7 0x3182813221303210218382b681b3))).map Grid.toRows)
private def box11663_9_gram111_run0 : Option (Grid 12) := box11663_9_gram111_run0Rows.map Grid.ofRows
private theorem box11663_9_gram111_run0_eq : (box11663_9_gram110_left.bind (run row11663Orientation.signs 7 0x3182813221303210218382b681b3)) = box11663_9_gram111_run0 := by decide +kernel

private theorem box11663_9_gram111_run : box11663_9_gram110_left.bind (run row11663Orientation.signs 7 0x3182813221303210218382b681b3) = box11663_9_gram111_run0 :=
  box11663_9_gram111_run0_eq

def box11663_9_gram111 : Tree 12 := .close 7 0x3182813221303210218382b681b3
private theorem box11663_9_gram111_checked : box11663_9_gram111.checkToFrom row11663Orientation.signs (fun _ => false) box11663_9_gram110_left = true :=
  Tree.checkToFrom_close_eq box11663_9_gram111_run (by decide +kernel)

private theorem box11663_9_gram112_run : box11663_9_gram110_right.bind (run row11663Orientation.signs 0 0x0) = box11663_9_gram110_right :=
  run_from_zero row11663Orientation.signs 0 box11663_9_gram110_right

private def box11663_9_gram112_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_9_gram110_right 0 0 0 11 (189428897747422) false).map Grid.toRows)
private def box11663_9_gram112_left : Option (Grid 12) := box11663_9_gram112_leftRows.map Grid.ofRows
private theorem box11663_9_gram112_left_eq : splitChild? row11663Orientation.signs box11663_9_gram110_right 0 0 0 11 (189428897747422) false = box11663_9_gram112_left := by decide +kernel

private def box11663_9_gram112_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_9_gram110_right 0 0 0 11 (189428897747422) true).map Grid.toRows)
private def box11663_9_gram112_right : Option (Grid 12) := box11663_9_gram112_rightRows.map Grid.ofRows
private theorem box11663_9_gram112_right_eq : splitChild? row11663Orientation.signs box11663_9_gram110_right 0 0 0 11 (189428897747422) true = box11663_9_gram112_right := by decide +kernel

private def box11663_9_gram113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_9_gram112_left.bind (run row11663Orientation.signs 10 0xb280b230321082b62183b2638172873272b032b0))).map Grid.toRows)
private def box11663_9_gram113_run0 : Option (Grid 12) := box11663_9_gram113_run0Rows.map Grid.ofRows
private theorem box11663_9_gram113_run0_eq : (box11663_9_gram112_left.bind (run row11663Orientation.signs 10 0xb280b230321082b62183b2638172873272b032b0)) = box11663_9_gram113_run0 := by decide +kernel

private theorem box11663_9_gram113_run : box11663_9_gram112_left.bind (run row11663Orientation.signs 10 0xb280b230321082b62183b2638172873272b032b0) = box11663_9_gram113_run0 :=
  box11663_9_gram113_run0_eq

def box11663_9_gram113 : Tree 12 := .close 10 0xb280b230321082b62183b2638172873272b032b0
private theorem box11663_9_gram113_checked : box11663_9_gram113.checkToFrom row11663Orientation.signs (fun _ => false) box11663_9_gram112_left = true :=
  Tree.checkToFrom_close_eq box11663_9_gram113_run (by decide +kernel)

private def box11663_9_gram114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_9_gram112_right.bind (run row11663Orientation.signs 6 0xb280b23082b6b26332b0b230))).map Grid.toRows)
private def box11663_9_gram114_run0 : Option (Grid 12) := box11663_9_gram114_run0Rows.map Grid.ofRows
private theorem box11663_9_gram114_run0_eq : (box11663_9_gram112_right.bind (run row11663Orientation.signs 6 0xb280b23082b6b26332b0b230)) = box11663_9_gram114_run0 := by decide +kernel

private theorem box11663_9_gram114_run : box11663_9_gram112_right.bind (run row11663Orientation.signs 6 0xb280b23082b6b26332b0b230) = box11663_9_gram114_run0 :=
  box11663_9_gram114_run0_eq

def box11663_9_gram114 : Tree 12 := .close 6 0xb280b23082b6b26332b0b230
private theorem box11663_9_gram114_checked : box11663_9_gram114.checkToFrom row11663Orientation.signs (fun _ => false) box11663_9_gram112_right = true :=
  Tree.checkToFrom_close_eq box11663_9_gram114_run (by decide +kernel)

def box11663_9_gram112 : Tree 12 := .split 0 0x0 0 11 (189428897747422) box11663_9_gram113 box11663_9_gram114
private theorem box11663_9_gram112_checked : box11663_9_gram112.checkToFrom row11663Orientation.signs (fun _ => false) box11663_9_gram110_right = true :=
  Tree.checkToFrom_split_eq box11663_9_gram112_run box11663_9_gram112_left_eq box11663_9_gram112_right_eq box11663_9_gram113_checked box11663_9_gram114_checked

def box11663_9_gram110 : Tree 12 := .split 8 0x213082b672b6b23087b370b332b0b130 8 11 (-91983619744444) box11663_9_gram111 box11663_9_gram112
private theorem box11663_9_gram110_checked : box11663_9_gram110.checkToFrom row11663Orientation.signs (fun _ => false) box11663_9_gram108_right = true :=
  Tree.checkToFrom_split_eq box11663_9_gram110_run box11663_9_gram110_left_eq box11663_9_gram110_right_eq box11663_9_gram111_checked box11663_9_gram112_checked

def box11663_9_gram108 : Tree 12 := .split 2 0x32b0b230 3 11 (92379220116636) box11663_9_gram109 box11663_9_gram110
private theorem box11663_9_gram108_checked : box11663_9_gram108.checkToFrom row11663Orientation.signs (fun _ => false) box11663_9_gram100_right = true :=
  Tree.checkToFrom_split_eq box11663_9_gram108_run box11663_9_gram108_left_eq box11663_9_gram108_right_eq box11663_9_gram109_checked box11663_9_gram110_checked

def box11663_9_gram100 : Tree 12 := .split 1 0x82b6 0 11 (171375553287004) box11663_9_gram101 box11663_9_gram108
private theorem box11663_9_gram100_checked : box11663_9_gram100.checkToFrom row11663Orientation.signs (fun _ => false) box11663_9_gram99_left = true :=
  Tree.checkToFrom_split_eq box11663_9_gram100_run box11663_9_gram100_left_eq box11663_9_gram100_right_eq box11663_9_gram101_checked box11663_9_gram108_checked

private def box11663_9_gram115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_9_gram99_right.bind (run row11663Orientation.signs 11 0x96b8b89696b8b89696b8b89696b8b89696b8b89696b8))).map Grid.toRows)
private def box11663_9_gram115_run0 : Option (Grid 12) := box11663_9_gram115_run0Rows.map Grid.ofRows
private theorem box11663_9_gram115_run0_eq : (box11663_9_gram99_right.bind (run row11663Orientation.signs 11 0x96b8b89696b8b89696b8b89696b8b89696b8b89696b8)) = box11663_9_gram115_run0 := by decide +kernel

private theorem box11663_9_gram115_run : box11663_9_gram99_right.bind (run row11663Orientation.signs 11 0x96b8b89696b8b89696b8b89696b8b89696b8b89696b8) = box11663_9_gram115_run0 :=
  box11663_9_gram115_run0_eq

def box11663_9_gram115 : Tree 12 := .close 11 0x96b8b89696b8b89696b8b89696b8b89696b8b89696b8
private theorem box11663_9_gram115_checked : box11663_9_gram115.checkToFrom row11663Orientation.signs (fun _ => false) box11663_9_gram99_right = true :=
  Tree.checkToFrom_close_eq box11663_9_gram115_run (by decide +kernel)

def box11663_9_gram99 : Tree 12 := .split 0 0x0 8 11 (-69094882116934) box11663_9_gram100 box11663_9_gram115
private theorem box11663_9_gram99_checked : box11663_9_gram99.checkToFrom row11663Orientation.signs (fun _ => false) box11663_9_gram93_right = true :=
  Tree.checkToFrom_split_eq box11663_9_gram99_run box11663_9_gram99_left_eq box11663_9_gram99_right_eq box11663_9_gram100_checked box11663_9_gram115_checked

def box11663_9_gram93 : Tree 12 := .split 1 0xb230 3 11 (69358615698395) box11663_9_gram94 box11663_9_gram99
theorem box11663_9_gram93_checked : box11663_9_gram93.checkToFrom row11663Orientation.signs (fun _ => false) box11663_9_gram47_right = true :=
  Tree.checkToFrom_split_eq box11663_9_gram93_run box11663_9_gram93_left_eq box11663_9_gram93_right_eq box11663_9_gram94_checked box11663_9_gram99_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
