module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11663Box08.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11663Box08.Bounds

/-! # Gram checks for row 11663 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box11663_8_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_8_gram49_right.bind (run row11663Orientation.signs 1 0xb230))).map Grid.toRows)
private def box11663_8_gram95_run0 : Option (Grid 12) := box11663_8_gram95_run0Rows.map Grid.ofRows
private theorem box11663_8_gram95_run0_eq : (box11663_8_gram49_right.bind (run row11663Orientation.signs 1 0xb230)) = box11663_8_gram95_run0 := by decide +kernel

private theorem box11663_8_gram95_run : box11663_8_gram49_right.bind (run row11663Orientation.signs 1 0xb230) = box11663_8_gram95_run0 :=
  box11663_8_gram95_run0_eq

private def box11663_8_gram95_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_8_gram95_run0 0 0 3 11 (68451477373796) false).map Grid.toRows)
private def box11663_8_gram95_left : Option (Grid 12) := box11663_8_gram95_leftRows.map Grid.ofRows
private theorem box11663_8_gram95_left_eq : splitChild? row11663Orientation.signs box11663_8_gram95_run0 0 0 3 11 (68451477373796) false = box11663_8_gram95_left := by decide +kernel

private def box11663_8_gram95_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_8_gram95_run0 0 0 3 11 (68451477373796) true).map Grid.toRows)
private def box11663_8_gram95_right : Option (Grid 12) := box11663_8_gram95_rightRows.map Grid.ofRows
private theorem box11663_8_gram95_right_eq : splitChild? row11663Orientation.signs box11663_8_gram95_run0 0 0 3 11 (68451477373796) true = box11663_8_gram95_right := by decide +kernel

private theorem box11663_8_gram96_run : box11663_8_gram95_left.bind (run row11663Orientation.signs 0 0x0) = box11663_8_gram95_left :=
  run_from_zero row11663Orientation.signs 0 box11663_8_gram95_left

private def box11663_8_gram96_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_8_gram95_left 0 0 8 11 (-68451477373796) false).map Grid.toRows)
private def box11663_8_gram96_left : Option (Grid 12) := box11663_8_gram96_leftRows.map Grid.ofRows
private theorem box11663_8_gram96_left_eq : splitChild? row11663Orientation.signs box11663_8_gram95_left 0 0 8 11 (-68451477373796) false = box11663_8_gram96_left := by decide +kernel

private def box11663_8_gram96_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_8_gram95_left 0 0 8 11 (-68451477373796) true).map Grid.toRows)
private def box11663_8_gram96_right : Option (Grid 12) := box11663_8_gram96_rightRows.map Grid.ofRows
private theorem box11663_8_gram96_right_eq : splitChild? row11663Orientation.signs box11663_8_gram95_left 0 0 8 11 (-68451477373796) true = box11663_8_gram96_right := by decide +kernel

private def box11663_8_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_8_gram96_left.bind (run row11663Orientation.signs 2 0x32b6b230))).map Grid.toRows)
private def box11663_8_gram97_run0 : Option (Grid 12) := box11663_8_gram97_run0Rows.map Grid.ofRows
private theorem box11663_8_gram97_run0_eq : (box11663_8_gram96_left.bind (run row11663Orientation.signs 2 0x32b6b230)) = box11663_8_gram97_run0 := by decide +kernel

private theorem box11663_8_gram97_run : box11663_8_gram96_left.bind (run row11663Orientation.signs 2 0x32b6b230) = box11663_8_gram97_run0 :=
  box11663_8_gram97_run0_eq

private def box11663_8_gram97_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_8_gram97_run0 0 0 0 11 (170618141446817) false).map Grid.toRows)
private def box11663_8_gram97_left : Option (Grid 12) := box11663_8_gram97_leftRows.map Grid.ofRows
private theorem box11663_8_gram97_left_eq : splitChild? row11663Orientation.signs box11663_8_gram97_run0 0 0 0 11 (170618141446817) false = box11663_8_gram97_left := by decide +kernel

private def box11663_8_gram97_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_8_gram97_run0 0 0 0 11 (170618141446817) true).map Grid.toRows)
private def box11663_8_gram97_right : Option (Grid 12) := box11663_8_gram97_rightRows.map Grid.ofRows
private theorem box11663_8_gram97_right_eq : splitChild? row11663Orientation.signs box11663_8_gram97_run0 0 0 0 11 (170618141446817) true = box11663_8_gram97_right := by decide +kernel

private def box11663_8_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_8_gram97_left.bind (run row11663Orientation.signs 6 0x632032b660b3b26332b0b230))).map Grid.toRows)
private def box11663_8_gram98_run0 : Option (Grid 12) := box11663_8_gram98_run0Rows.map Grid.ofRows
private theorem box11663_8_gram98_run0_eq : (box11663_8_gram97_left.bind (run row11663Orientation.signs 6 0x632032b660b3b26332b0b230)) = box11663_8_gram98_run0 := by decide +kernel

private theorem box11663_8_gram98_run : box11663_8_gram97_left.bind (run row11663Orientation.signs 6 0x632032b660b3b26332b0b230) = box11663_8_gram98_run0 :=
  box11663_8_gram98_run0_eq

def box11663_8_gram98 : Tree 12 := .close 6 0x632032b660b3b26332b0b230
private theorem box11663_8_gram98_checked : box11663_8_gram98.checkToFrom row11663Orientation.signs (fun _ => false) box11663_8_gram97_left = true :=
  Tree.checkToFrom_close_eq box11663_8_gram98_run (by decide +kernel)

private def box11663_8_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_8_gram97_right.bind (run row11663Orientation.signs 1 0xb320))).map Grid.toRows)
private def box11663_8_gram99_run0 : Option (Grid 12) := box11663_8_gram99_run0Rows.map Grid.ofRows
private theorem box11663_8_gram99_run0_eq : (box11663_8_gram97_right.bind (run row11663Orientation.signs 1 0xb320)) = box11663_8_gram99_run0 := by decide +kernel

private theorem box11663_8_gram99_run : box11663_8_gram97_right.bind (run row11663Orientation.signs 1 0xb320) = box11663_8_gram99_run0 :=
  box11663_8_gram99_run0_eq

def box11663_8_gram99 : Tree 12 := .close 1 0xb320
private theorem box11663_8_gram99_checked : box11663_8_gram99.checkToFrom row11663Orientation.signs (fun _ => false) box11663_8_gram97_right = true :=
  Tree.checkToFrom_close_eq box11663_8_gram99_run (by decide +kernel)

def box11663_8_gram97 : Tree 12 := .split 2 0x32b6b230 0 11 (170618141446817) box11663_8_gram98 box11663_8_gram99
private theorem box11663_8_gram97_checked : box11663_8_gram97.checkToFrom row11663Orientation.signs (fun _ => false) box11663_8_gram96_left = true :=
  Tree.checkToFrom_split_eq box11663_8_gram97_run box11663_8_gram97_left_eq box11663_8_gram97_right_eq box11663_8_gram98_checked box11663_8_gram99_checked

private def box11663_8_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_8_gram96_right.bind (run row11663Orientation.signs 16 0xb063b0826032b230b3206398329892b682b6b896b23096b893b893b6b89696b8))).map Grid.toRows)
private def box11663_8_gram100_run0 : Option (Grid 12) := box11663_8_gram100_run0Rows.map Grid.ofRows
private theorem box11663_8_gram100_run0_eq : (box11663_8_gram96_right.bind (run row11663Orientation.signs 16 0xb063b0826032b230b3206398329892b682b6b896b23096b893b893b6b89696b8)) = box11663_8_gram100_run0 := by decide +kernel

private theorem box11663_8_gram100_run : box11663_8_gram96_right.bind (run row11663Orientation.signs 16 0xb063b0826032b230b3206398329892b682b6b896b23096b893b893b6b89696b8) = box11663_8_gram100_run0 :=
  box11663_8_gram100_run0_eq

def box11663_8_gram100 : Tree 12 := .close 16 0xb063b0826032b230b3206398329892b682b6b896b23096b893b893b6b89696b8
private theorem box11663_8_gram100_checked : box11663_8_gram100.checkToFrom row11663Orientation.signs (fun _ => false) box11663_8_gram96_right = true :=
  Tree.checkToFrom_close_eq box11663_8_gram100_run (by decide +kernel)

def box11663_8_gram96 : Tree 12 := .split 0 0x0 8 11 (-68451477373796) box11663_8_gram97 box11663_8_gram100
private theorem box11663_8_gram96_checked : box11663_8_gram96.checkToFrom row11663Orientation.signs (fun _ => false) box11663_8_gram95_left = true :=
  Tree.checkToFrom_split_eq box11663_8_gram96_run box11663_8_gram96_left_eq box11663_8_gram96_right_eq box11663_8_gram97_checked box11663_8_gram100_checked

private theorem box11663_8_gram101_run : box11663_8_gram95_right.bind (run row11663Orientation.signs 0 0x0) = box11663_8_gram95_right :=
  run_from_zero row11663Orientation.signs 0 box11663_8_gram95_right

private def box11663_8_gram101_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_8_gram95_right 0 0 8 11 (-68451477373796) false).map Grid.toRows)
private def box11663_8_gram101_left : Option (Grid 12) := box11663_8_gram101_leftRows.map Grid.ofRows
private theorem box11663_8_gram101_left_eq : splitChild? row11663Orientation.signs box11663_8_gram95_right 0 0 8 11 (-68451477373796) false = box11663_8_gram101_left := by decide +kernel

private def box11663_8_gram101_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_8_gram95_right 0 0 8 11 (-68451477373796) true).map Grid.toRows)
private def box11663_8_gram101_right : Option (Grid 12) := box11663_8_gram101_rightRows.map Grid.ofRows
private theorem box11663_8_gram101_right_eq : splitChild? row11663Orientation.signs box11663_8_gram95_right 0 0 8 11 (-68451477373796) true = box11663_8_gram101_right := by decide +kernel

private def box11663_8_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_8_gram101_left.bind (run row11663Orientation.signs 1 0x82b6))).map Grid.toRows)
private def box11663_8_gram102_run0 : Option (Grid 12) := box11663_8_gram102_run0Rows.map Grid.ofRows
private theorem box11663_8_gram102_run0_eq : (box11663_8_gram101_left.bind (run row11663Orientation.signs 1 0x82b6)) = box11663_8_gram102_run0 := by decide +kernel

private theorem box11663_8_gram102_run : box11663_8_gram101_left.bind (run row11663Orientation.signs 1 0x82b6) = box11663_8_gram102_run0 :=
  box11663_8_gram102_run0_eq

private def box11663_8_gram102_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_8_gram102_run0 0 0 0 11 (170618141446817) false).map Grid.toRows)
private def box11663_8_gram102_left : Option (Grid 12) := box11663_8_gram102_leftRows.map Grid.ofRows
private theorem box11663_8_gram102_left_eq : splitChild? row11663Orientation.signs box11663_8_gram102_run0 0 0 0 11 (170618141446817) false = box11663_8_gram102_left := by decide +kernel

private def box11663_8_gram102_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_8_gram102_run0 0 0 0 11 (170618141446817) true).map Grid.toRows)
private def box11663_8_gram102_right : Option (Grid 12) := box11663_8_gram102_rightRows.map Grid.ofRows
private theorem box11663_8_gram102_right_eq : splitChild? row11663Orientation.signs box11663_8_gram102_run0 0 0 0 11 (170618141446817) true = box11663_8_gram102_right := by decide +kernel

private theorem box11663_8_gram103_run : box11663_8_gram102_left.bind (run row11663Orientation.signs 0 0x0) = box11663_8_gram102_left :=
  run_from_zero row11663Orientation.signs 0 box11663_8_gram102_left

private def box11663_8_gram103_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_8_gram102_left 0 0 3 11 (91561698861648) false).map Grid.toRows)
private def box11663_8_gram103_left : Option (Grid 12) := box11663_8_gram103_leftRows.map Grid.ofRows
private theorem box11663_8_gram103_left_eq : splitChild? row11663Orientation.signs box11663_8_gram102_left 0 0 3 11 (91561698861648) false = box11663_8_gram103_left := by decide +kernel

private def box11663_8_gram103_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_8_gram102_left 0 0 3 11 (91561698861648) true).map Grid.toRows)
private def box11663_8_gram103_right : Option (Grid 12) := box11663_8_gram103_rightRows.map Grid.ofRows
private theorem box11663_8_gram103_right_eq : splitChild? row11663Orientation.signs box11663_8_gram102_left 0 0 3 11 (91561698861648) true = box11663_8_gram103_right := by decide +kernel

private def box11663_8_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_8_gram103_left.bind (run row11663Orientation.signs 32 0x103232812130321082b62183b83281328231b2302130321082b62183b263b2302130321082b621838172873232b0b280b230213082b672b3b26372b032b0b23087b370b3b26332b0b230))).map Grid.toRows)
private def box11663_8_gram104_run0 : Option (Grid 12) := box11663_8_gram104_run0Rows.map Grid.ofRows
private theorem box11663_8_gram104_run0_eq : (box11663_8_gram103_left.bind (run row11663Orientation.signs 32 0x103232812130321082b62183b83281328231b2302130321082b62183b263b2302130321082b621838172873232b0b280b230213082b672b3b26372b032b0b23087b370b3b26332b0b230)) = box11663_8_gram104_run0 := by decide +kernel

private def box11663_8_gram104_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_8_gram104_run0.bind (run row11663Orientation.signs 5 0x103232812130321082b6))).map Grid.toRows)
private def box11663_8_gram104_run32 : Option (Grid 12) := box11663_8_gram104_run32Rows.map Grid.ofRows
private theorem box11663_8_gram104_run32_eq : (box11663_8_gram104_run0.bind (run row11663Orientation.signs 5 0x103232812130321082b6)) = box11663_8_gram104_run32 := by decide +kernel

private theorem box11663_8_gram104_run : box11663_8_gram103_left.bind (run row11663Orientation.signs 37 0x103232812130321082b62183b83281328231b2302130321082b62183b263b2302130321082b621838172873232b0b280b230213082b672b3b26372b032b0b23087b370b3b26332b0b230) = box11663_8_gram104_run32 :=
  run_from_eq row11663Orientation.signs 32 5 0x103232812130321082b62183b83281328231b2302130321082b62183b263b2302130321082b621838172873232b0b280b230213082b672b3b26372b032b0b23087b370b3b26332b0b230 box11663_8_gram104_run0_eq (box11663_8_gram104_run32_eq)

def box11663_8_gram104 : Tree 12 := .close 37 0x103232812130321082b62183b83281328231b2302130321082b62183b263b2302130321082b621838172873232b0b280b230213082b672b3b26372b032b0b23087b370b3b26332b0b230
private theorem box11663_8_gram104_checked : box11663_8_gram104.checkToFrom row11663Orientation.signs (fun _ => false) box11663_8_gram103_left = true :=
  Tree.checkToFrom_close_eq box11663_8_gram104_run (by decide +kernel)

private def box11663_8_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_8_gram103_right.bind (run row11663Orientation.signs 13 0xb26332b0b26332b0b26332b0b26332b081b360b3b26332b0b130))).map Grid.toRows)
private def box11663_8_gram105_run0 : Option (Grid 12) := box11663_8_gram105_run0Rows.map Grid.ofRows
private theorem box11663_8_gram105_run0_eq : (box11663_8_gram103_right.bind (run row11663Orientation.signs 13 0xb26332b0b26332b0b26332b0b26332b081b360b3b26332b0b130)) = box11663_8_gram105_run0 := by decide +kernel

private theorem box11663_8_gram105_run : box11663_8_gram103_right.bind (run row11663Orientation.signs 13 0xb26332b0b26332b0b26332b0b26332b081b360b3b26332b0b130) = box11663_8_gram105_run0 :=
  box11663_8_gram105_run0_eq

private def box11663_8_gram105_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_8_gram105_run0 0 0 8 11 (-91561698861648) false).map Grid.toRows)
private def box11663_8_gram105_left : Option (Grid 12) := box11663_8_gram105_leftRows.map Grid.ofRows
private theorem box11663_8_gram105_left_eq : splitChild? row11663Orientation.signs box11663_8_gram105_run0 0 0 8 11 (-91561698861648) false = box11663_8_gram105_left := by decide +kernel

private def box11663_8_gram105_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_8_gram105_run0 0 0 8 11 (-91561698861648) true).map Grid.toRows)
private def box11663_8_gram105_right : Option (Grid 12) := box11663_8_gram105_rightRows.map Grid.ofRows
private theorem box11663_8_gram105_right_eq : splitChild? row11663Orientation.signs box11663_8_gram105_run0 0 0 8 11 (-91561698861648) true = box11663_8_gram105_right := by decide +kernel

private def box11663_8_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_8_gram105_left.bind (run row11663Orientation.signs 17 0x31828132823121303210218321303210218321303210218332b0213082b6b26332b0))).map Grid.toRows)
private def box11663_8_gram106_run0 : Option (Grid 12) := box11663_8_gram106_run0Rows.map Grid.ofRows
private theorem box11663_8_gram106_run0_eq : (box11663_8_gram105_left.bind (run row11663Orientation.signs 17 0x31828132823121303210218321303210218321303210218332b0213082b6b26332b0)) = box11663_8_gram106_run0 := by decide +kernel

private theorem box11663_8_gram106_run : box11663_8_gram105_left.bind (run row11663Orientation.signs 17 0x31828132823121303210218321303210218321303210218332b0213082b6b26332b0) = box11663_8_gram106_run0 :=
  box11663_8_gram106_run0_eq

def box11663_8_gram106 : Tree 12 := .close 17 0x31828132823121303210218321303210218321303210218332b0213082b6b26332b0
private theorem box11663_8_gram106_checked : box11663_8_gram106.checkToFrom row11663Orientation.signs (fun _ => false) box11663_8_gram105_left = true :=
  Tree.checkToFrom_close_eq box11663_8_gram106_run (by decide +kernel)

private def box11663_8_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_8_gram105_right.bind (run row11663Orientation.signs 11 0x60b8609890b890b6603232b096b8a3b893b8b26332b0))).map Grid.toRows)
private def box11663_8_gram107_run0 : Option (Grid 12) := box11663_8_gram107_run0Rows.map Grid.ofRows
private theorem box11663_8_gram107_run0_eq : (box11663_8_gram105_right.bind (run row11663Orientation.signs 11 0x60b8609890b890b6603232b096b8a3b893b8b26332b0)) = box11663_8_gram107_run0 := by decide +kernel

private theorem box11663_8_gram107_run : box11663_8_gram105_right.bind (run row11663Orientation.signs 11 0x60b8609890b890b6603232b096b8a3b893b8b26332b0) = box11663_8_gram107_run0 :=
  box11663_8_gram107_run0_eq

private def box11663_8_gram107_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_8_gram107_run0 0 0 0 11 (152370809019771) false).map Grid.toRows)
private def box11663_8_gram107_left : Option (Grid 12) := box11663_8_gram107_leftRows.map Grid.ofRows
private theorem box11663_8_gram107_left_eq : splitChild? row11663Orientation.signs box11663_8_gram107_run0 0 0 0 11 (152370809019771) false = box11663_8_gram107_left := by decide +kernel

private def box11663_8_gram107_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_8_gram107_run0 0 0 0 11 (152370809019771) true).map Grid.toRows)
private def box11663_8_gram107_right : Option (Grid 12) := box11663_8_gram107_rightRows.map Grid.ofRows
private theorem box11663_8_gram107_right_eq : splitChild? row11663Orientation.signs box11663_8_gram107_run0 0 0 0 11 (152370809019771) true = box11663_8_gram107_right := by decide +kernel

private def box11663_8_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_8_gram107_left.bind (run row11663Orientation.signs 32 0x42a5a2544293a483a3929382436184b964b9b498619892b6b286a283924364328132613284318231932143218490b43021304210619840314321402132b0b286928642a564934293a28321838132849143918231932132b0213091b890b880b6b28692862183a27391328132603282b072b032b0b280213080b6928670b382b0b260b130))).map Grid.toRows)
private def box11663_8_gram108_run0 : Option (Grid 12) := box11663_8_gram108_run0Rows.map Grid.ofRows
private theorem box11663_8_gram108_run0_eq : (box11663_8_gram107_left.bind (run row11663Orientation.signs 32 0x42a5a2544293a483a3929382436184b964b9b498619892b6b286a283924364328132613284318231932143218490b43021304210619840314321402132b0b286928642a564934293a28321838132849143918231932132b0213091b890b880b6b28692862183a27391328132603282b072b032b0b280213080b6928670b382b0b260b130)) = box11663_8_gram108_run0 := by decide +kernel

private def box11663_8_gram108_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_8_gram108_run0.bind (run row11663Orientation.signs 32 0x42a5a2544293a483a3929382436184b964b9b498619892b6b286a283924364328132613284318231932143218490b43021304210619840314321402132b0b286928642a5))).map Grid.toRows)
private def box11663_8_gram108_run32 : Option (Grid 12) := box11663_8_gram108_run32Rows.map Grid.ofRows
private theorem box11663_8_gram108_run32_eq : (box11663_8_gram108_run0.bind (run row11663Orientation.signs 32 0x42a5a2544293a483a3929382436184b964b9b498619892b6b286a283924364328132613284318231932143218490b43021304210619840314321402132b0b286928642a5)) = box11663_8_gram108_run32 := by decide +kernel

private def box11663_8_gram108_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_8_gram108_run32.bind (run row11663Orientation.signs 2 0x42a5a254))).map Grid.toRows)
private def box11663_8_gram108_run64 : Option (Grid 12) := box11663_8_gram108_run64Rows.map Grid.ofRows
private theorem box11663_8_gram108_run64_eq : (box11663_8_gram108_run32.bind (run row11663Orientation.signs 2 0x42a5a254)) = box11663_8_gram108_run64 := by decide +kernel

private theorem box11663_8_gram108_run : box11663_8_gram107_left.bind (run row11663Orientation.signs 66 0x42a5a2544293a483a3929382436184b964b9b498619892b6b286a283924364328132613284318231932143218490b43021304210619840314321402132b0b286928642a564934293a28321838132849143918231932132b0213091b890b880b6b28692862183a27391328132603282b072b032b0b280213080b6928670b382b0b260b130) = box11663_8_gram108_run64 :=
  run_from_eq row11663Orientation.signs 32 34 0x42a5a2544293a483a3929382436184b964b9b498619892b6b286a283924364328132613284318231932143218490b43021304210619840314321402132b0b286928642a564934293a28321838132849143918231932132b0213091b890b880b6b28692862183a27391328132603282b072b032b0b280213080b6928670b382b0b260b130 box11663_8_gram108_run0_eq (run_from_eq row11663Orientation.signs 32 2 0x42a5a2544293a483a3929382436184b964b9b498619892b6b286a283924364328132613284318231932143218490b43021304210619840314321402132b0b286928642a5 box11663_8_gram108_run32_eq (box11663_8_gram108_run64_eq))

def box11663_8_gram108 : Tree 12 := .close 66 0x42a5a2544293a483a3929382436184b964b9b498619892b6b286a283924364328132613284318231932143218490b43021304210619840314321402132b0b286928642a564934293a28321838132849143918231932132b0213091b890b880b6b28692862183a27391328132603282b072b032b0b280213080b6928670b382b0b260b130
private theorem box11663_8_gram108_checked : box11663_8_gram108.checkToFrom row11663Orientation.signs (fun _ => false) box11663_8_gram107_left = true :=
  Tree.checkToFrom_close_eq box11663_8_gram108_run (by decide +kernel)

private def box11663_8_gram109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_8_gram107_right.bind (run row11663Orientation.signs 12 0xb820b08680b260b2608282b0b280b82082b6b28682b0b230))).map Grid.toRows)
private def box11663_8_gram109_run0 : Option (Grid 12) := box11663_8_gram109_run0Rows.map Grid.ofRows
private theorem box11663_8_gram109_run0_eq : (box11663_8_gram107_right.bind (run row11663Orientation.signs 12 0xb820b08680b260b2608282b0b280b82082b6b28682b0b230)) = box11663_8_gram109_run0 := by decide +kernel

private theorem box11663_8_gram109_run : box11663_8_gram107_right.bind (run row11663Orientation.signs 12 0xb820b08680b260b2608282b0b280b82082b6b28682b0b230) = box11663_8_gram109_run0 :=
  box11663_8_gram109_run0_eq

def box11663_8_gram109 : Tree 12 := .close 12 0xb820b08680b260b2608282b0b280b82082b6b28682b0b230
private theorem box11663_8_gram109_checked : box11663_8_gram109.checkToFrom row11663Orientation.signs (fun _ => false) box11663_8_gram107_right = true :=
  Tree.checkToFrom_close_eq box11663_8_gram109_run (by decide +kernel)

def box11663_8_gram107 : Tree 12 := .split 11 0x60b8609890b890b6603232b096b8a3b893b8b26332b0 0 11 (152370809019771) box11663_8_gram108 box11663_8_gram109
private theorem box11663_8_gram107_checked : box11663_8_gram107.checkToFrom row11663Orientation.signs (fun _ => false) box11663_8_gram105_right = true :=
  Tree.checkToFrom_split_eq box11663_8_gram107_run box11663_8_gram107_left_eq box11663_8_gram107_right_eq box11663_8_gram108_checked box11663_8_gram109_checked

def box11663_8_gram105 : Tree 12 := .split 13 0xb26332b0b26332b0b26332b0b26332b081b360b3b26332b0b130 8 11 (-91561698861648) box11663_8_gram106 box11663_8_gram107
private theorem box11663_8_gram105_checked : box11663_8_gram105.checkToFrom row11663Orientation.signs (fun _ => false) box11663_8_gram103_right = true :=
  Tree.checkToFrom_split_eq box11663_8_gram105_run box11663_8_gram105_left_eq box11663_8_gram105_right_eq box11663_8_gram106_checked box11663_8_gram107_checked

def box11663_8_gram103 : Tree 12 := .split 0 0x0 3 11 (91561698861648) box11663_8_gram104 box11663_8_gram105
private theorem box11663_8_gram103_checked : box11663_8_gram103.checkToFrom row11663Orientation.signs (fun _ => false) box11663_8_gram102_left = true :=
  Tree.checkToFrom_split_eq box11663_8_gram103_run box11663_8_gram103_left_eq box11663_8_gram103_right_eq box11663_8_gram104_checked box11663_8_gram105_checked

private def box11663_8_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_8_gram102_right.bind (run row11663Orientation.signs 1 0x32b0))).map Grid.toRows)
private def box11663_8_gram110_run0 : Option (Grid 12) := box11663_8_gram110_run0Rows.map Grid.ofRows
private theorem box11663_8_gram110_run0_eq : (box11663_8_gram102_right.bind (run row11663Orientation.signs 1 0x32b0)) = box11663_8_gram110_run0 := by decide +kernel

private theorem box11663_8_gram110_run : box11663_8_gram102_right.bind (run row11663Orientation.signs 1 0x32b0) = box11663_8_gram110_run0 :=
  box11663_8_gram110_run0_eq

private def box11663_8_gram110_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_8_gram110_run0 0 0 3 11 (91561698861648) false).map Grid.toRows)
private def box11663_8_gram110_left : Option (Grid 12) := box11663_8_gram110_leftRows.map Grid.ofRows
private theorem box11663_8_gram110_left_eq : splitChild? row11663Orientation.signs box11663_8_gram110_run0 0 0 3 11 (91561698861648) false = box11663_8_gram110_left := by decide +kernel

private def box11663_8_gram110_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_8_gram110_run0 0 0 3 11 (91561698861648) true).map Grid.toRows)
private def box11663_8_gram110_right : Option (Grid 12) := box11663_8_gram110_rightRows.map Grid.ofRows
private theorem box11663_8_gram110_right_eq : splitChild? row11663Orientation.signs box11663_8_gram110_run0 0 0 3 11 (91561698861648) true = box11663_8_gram110_right := by decide +kernel

private def box11663_8_gram111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_8_gram110_left.bind (run row11663Orientation.signs 5 0xb32032b6b26332b0b230))).map Grid.toRows)
private def box11663_8_gram111_run0 : Option (Grid 12) := box11663_8_gram111_run0Rows.map Grid.ofRows
private theorem box11663_8_gram111_run0_eq : (box11663_8_gram110_left.bind (run row11663Orientation.signs 5 0xb32032b6b26332b0b230)) = box11663_8_gram111_run0 := by decide +kernel

private theorem box11663_8_gram111_run : box11663_8_gram110_left.bind (run row11663Orientation.signs 5 0xb32032b6b26332b0b230) = box11663_8_gram111_run0 :=
  box11663_8_gram111_run0_eq

def box11663_8_gram111 : Tree 12 := .close 5 0xb32032b6b26332b0b230
private theorem box11663_8_gram111_checked : box11663_8_gram111.checkToFrom row11663Orientation.signs (fun _ => false) box11663_8_gram110_left = true :=
  Tree.checkToFrom_close_eq box11663_8_gram111_run (by decide +kernel)

private def box11663_8_gram112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_8_gram110_right.bind (run row11663Orientation.signs 5 0x213032b0b23032b0b130))).map Grid.toRows)
private def box11663_8_gram112_run0 : Option (Grid 12) := box11663_8_gram112_run0Rows.map Grid.ofRows
private theorem box11663_8_gram112_run0_eq : (box11663_8_gram110_right.bind (run row11663Orientation.signs 5 0x213032b0b23032b0b130)) = box11663_8_gram112_run0 := by decide +kernel

private theorem box11663_8_gram112_run : box11663_8_gram110_right.bind (run row11663Orientation.signs 5 0x213032b0b23032b0b130) = box11663_8_gram112_run0 :=
  box11663_8_gram112_run0_eq

private def box11663_8_gram112_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_8_gram112_run0 0 0 8 11 (-91561698861648) false).map Grid.toRows)
private def box11663_8_gram112_left : Option (Grid 12) := box11663_8_gram112_leftRows.map Grid.ofRows
private theorem box11663_8_gram112_left_eq : splitChild? row11663Orientation.signs box11663_8_gram112_run0 0 0 8 11 (-91561698861648) false = box11663_8_gram112_left := by decide +kernel

private def box11663_8_gram112_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_8_gram112_run0 0 0 8 11 (-91561698861648) true).map Grid.toRows)
private def box11663_8_gram112_right : Option (Grid 12) := box11663_8_gram112_rightRows.map Grid.ofRows
private theorem box11663_8_gram112_right_eq : splitChild? row11663Orientation.signs box11663_8_gram112_run0 0 0 8 11 (-91561698861648) true = box11663_8_gram112_right := by decide +kernel

private def box11663_8_gram113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_8_gram112_left.bind (run row11663Orientation.signs 6 0x823121303210218382b681b3))).map Grid.toRows)
private def box11663_8_gram113_run0 : Option (Grid 12) := box11663_8_gram113_run0Rows.map Grid.ofRows
private theorem box11663_8_gram113_run0_eq : (box11663_8_gram112_left.bind (run row11663Orientation.signs 6 0x823121303210218382b681b3)) = box11663_8_gram113_run0 := by decide +kernel

private theorem box11663_8_gram113_run : box11663_8_gram112_left.bind (run row11663Orientation.signs 6 0x823121303210218382b681b3) = box11663_8_gram113_run0 :=
  box11663_8_gram113_run0_eq

def box11663_8_gram113 : Tree 12 := .close 6 0x823121303210218382b681b3
private theorem box11663_8_gram113_checked : box11663_8_gram113.checkToFrom row11663Orientation.signs (fun _ => false) box11663_8_gram112_left = true :=
  Tree.checkToFrom_close_eq box11663_8_gram113_run (by decide +kernel)

private theorem box11663_8_gram114_run : box11663_8_gram112_right.bind (run row11663Orientation.signs 0 0x0) = box11663_8_gram112_right :=
  run_from_zero row11663Orientation.signs 0 box11663_8_gram112_right

private def box11663_8_gram114_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_8_gram112_right 0 0 0 11 (188865473873862) false).map Grid.toRows)
private def box11663_8_gram114_left : Option (Grid 12) := box11663_8_gram114_leftRows.map Grid.ofRows
private theorem box11663_8_gram114_left_eq : splitChild? row11663Orientation.signs box11663_8_gram112_right 0 0 0 11 (188865473873862) false = box11663_8_gram114_left := by decide +kernel

private def box11663_8_gram114_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_8_gram112_right 0 0 0 11 (188865473873862) true).map Grid.toRows)
private def box11663_8_gram114_right : Option (Grid 12) := box11663_8_gram114_rightRows.map Grid.ofRows
private theorem box11663_8_gram114_right_eq : splitChild? row11663Orientation.signs box11663_8_gram112_right 0 0 0 11 (188865473873862) true = box11663_8_gram114_right := by decide +kernel

private def box11663_8_gram115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_8_gram114_left.bind (run row11663Orientation.signs 5 0xb280b23082b6b28682b0))).map Grid.toRows)
private def box11663_8_gram115_run0 : Option (Grid 12) := box11663_8_gram115_run0Rows.map Grid.ofRows
private theorem box11663_8_gram115_run0_eq : (box11663_8_gram114_left.bind (run row11663Orientation.signs 5 0xb280b23082b6b28682b0)) = box11663_8_gram115_run0 := by decide +kernel

private theorem box11663_8_gram115_run : box11663_8_gram114_left.bind (run row11663Orientation.signs 5 0xb280b23082b6b28682b0) = box11663_8_gram115_run0 :=
  box11663_8_gram115_run0_eq

def box11663_8_gram115 : Tree 12 := .close 5 0xb280b23082b6b28682b0
private theorem box11663_8_gram115_checked : box11663_8_gram115.checkToFrom row11663Orientation.signs (fun _ => false) box11663_8_gram114_left = true :=
  Tree.checkToFrom_close_eq box11663_8_gram115_run (by decide +kernel)

private def box11663_8_gram116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_8_gram114_right.bind (run row11663Orientation.signs 5 0xb28082b6b26332b0b230))).map Grid.toRows)
private def box11663_8_gram116_run0 : Option (Grid 12) := box11663_8_gram116_run0Rows.map Grid.ofRows
private theorem box11663_8_gram116_run0_eq : (box11663_8_gram114_right.bind (run row11663Orientation.signs 5 0xb28082b6b26332b0b230)) = box11663_8_gram116_run0 := by decide +kernel

private theorem box11663_8_gram116_run : box11663_8_gram114_right.bind (run row11663Orientation.signs 5 0xb28082b6b26332b0b230) = box11663_8_gram116_run0 :=
  box11663_8_gram116_run0_eq

def box11663_8_gram116 : Tree 12 := .close 5 0xb28082b6b26332b0b230
private theorem box11663_8_gram116_checked : box11663_8_gram116.checkToFrom row11663Orientation.signs (fun _ => false) box11663_8_gram114_right = true :=
  Tree.checkToFrom_close_eq box11663_8_gram116_run (by decide +kernel)

def box11663_8_gram114 : Tree 12 := .split 0 0x0 0 11 (188865473873862) box11663_8_gram115 box11663_8_gram116
private theorem box11663_8_gram114_checked : box11663_8_gram114.checkToFrom row11663Orientation.signs (fun _ => false) box11663_8_gram112_right = true :=
  Tree.checkToFrom_split_eq box11663_8_gram114_run box11663_8_gram114_left_eq box11663_8_gram114_right_eq box11663_8_gram115_checked box11663_8_gram116_checked

def box11663_8_gram112 : Tree 12 := .split 5 0x213032b0b23032b0b130 8 11 (-91561698861648) box11663_8_gram113 box11663_8_gram114
private theorem box11663_8_gram112_checked : box11663_8_gram112.checkToFrom row11663Orientation.signs (fun _ => false) box11663_8_gram110_right = true :=
  Tree.checkToFrom_split_eq box11663_8_gram112_run box11663_8_gram112_left_eq box11663_8_gram112_right_eq box11663_8_gram113_checked box11663_8_gram114_checked

def box11663_8_gram110 : Tree 12 := .split 1 0x32b0 3 11 (91561698861648) box11663_8_gram111 box11663_8_gram112
private theorem box11663_8_gram110_checked : box11663_8_gram110.checkToFrom row11663Orientation.signs (fun _ => false) box11663_8_gram102_right = true :=
  Tree.checkToFrom_split_eq box11663_8_gram110_run box11663_8_gram110_left_eq box11663_8_gram110_right_eq box11663_8_gram111_checked box11663_8_gram112_checked

def box11663_8_gram102 : Tree 12 := .split 1 0x82b6 0 11 (170618141446817) box11663_8_gram103 box11663_8_gram110
private theorem box11663_8_gram102_checked : box11663_8_gram102.checkToFrom row11663Orientation.signs (fun _ => false) box11663_8_gram101_left = true :=
  Tree.checkToFrom_split_eq box11663_8_gram102_run box11663_8_gram102_left_eq box11663_8_gram102_right_eq box11663_8_gram103_checked box11663_8_gram110_checked

private def box11663_8_gram117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_8_gram101_right.bind (run row11663Orientation.signs 16 0x96b863b8b89696b8b89696b8b89696b8b89696b8b89696b8b89696b8b89696b8))).map Grid.toRows)
private def box11663_8_gram117_run0 : Option (Grid 12) := box11663_8_gram117_run0Rows.map Grid.ofRows
private theorem box11663_8_gram117_run0_eq : (box11663_8_gram101_right.bind (run row11663Orientation.signs 16 0x96b863b8b89696b8b89696b8b89696b8b89696b8b89696b8b89696b8b89696b8)) = box11663_8_gram117_run0 := by decide +kernel

private theorem box11663_8_gram117_run : box11663_8_gram101_right.bind (run row11663Orientation.signs 16 0x96b863b8b89696b8b89696b8b89696b8b89696b8b89696b8b89696b8b89696b8) = box11663_8_gram117_run0 :=
  box11663_8_gram117_run0_eq

private def box11663_8_gram117_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_8_gram117_run0 0 0 0 11 (170618141446817) false).map Grid.toRows)
private def box11663_8_gram117_left : Option (Grid 12) := box11663_8_gram117_leftRows.map Grid.ofRows
private theorem box11663_8_gram117_left_eq : splitChild? row11663Orientation.signs box11663_8_gram117_run0 0 0 0 11 (170618141446817) false = box11663_8_gram117_left := by decide +kernel

private def box11663_8_gram117_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_8_gram117_run0 0 0 0 11 (170618141446817) true).map Grid.toRows)
private def box11663_8_gram117_right : Option (Grid 12) := box11663_8_gram117_rightRows.map Grid.ofRows
private theorem box11663_8_gram117_right_eq : splitChild? row11663Orientation.signs box11663_8_gram117_run0 0 0 0 11 (170618141446817) true = box11663_8_gram117_right := by decide +kernel

private def box11663_8_gram118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_8_gram117_left.bind (run row11663Orientation.signs 32 0x64b9b4808490403143616493436161b861324391913081306130213064b993b8a0b890b893b692b690b680b681b2603232b0b280b260213060b882b680b6b89660b3b263603232b0b130))).map Grid.toRows)
private def box11663_8_gram118_run0 : Option (Grid 12) := box11663_8_gram118_run0Rows.map Grid.ofRows
private theorem box11663_8_gram118_run0_eq : (box11663_8_gram117_left.bind (run row11663Orientation.signs 32 0x64b9b4808490403143616493436161b861324391913081306130213064b993b8a0b890b893b692b690b680b681b2603232b0b280b260213060b882b680b6b89660b3b263603232b0b130)) = box11663_8_gram118_run0 := by decide +kernel

private def box11663_8_gram118_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_8_gram118_run0.bind (run row11663Orientation.signs 5 0x64b9b480849040314361))).map Grid.toRows)
private def box11663_8_gram118_run32 : Option (Grid 12) := box11663_8_gram118_run32Rows.map Grid.ofRows
private theorem box11663_8_gram118_run32_eq : (box11663_8_gram118_run0.bind (run row11663Orientation.signs 5 0x64b9b480849040314361)) = box11663_8_gram118_run32 := by decide +kernel

private theorem box11663_8_gram118_run : box11663_8_gram117_left.bind (run row11663Orientation.signs 37 0x64b9b4808490403143616493436161b861324391913081306130213064b993b8a0b890b893b692b690b680b681b2603232b0b280b260213060b882b680b6b89660b3b263603232b0b130) = box11663_8_gram118_run32 :=
  run_from_eq row11663Orientation.signs 32 5 0x64b9b4808490403143616493436161b861324391913081306130213064b993b8a0b890b893b692b690b680b681b2603232b0b280b260213060b882b680b6b89660b3b263603232b0b130 box11663_8_gram118_run0_eq (box11663_8_gram118_run32_eq)

private def box11663_8_gram118_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_8_gram118_run32 0 0 3 11 (91561698861648) false).map Grid.toRows)
private def box11663_8_gram118_left : Option (Grid 12) := box11663_8_gram118_leftRows.map Grid.ofRows
private theorem box11663_8_gram118_left_eq : splitChild? row11663Orientation.signs box11663_8_gram118_run32 0 0 3 11 (91561698861648) false = box11663_8_gram118_left := by decide +kernel

private def box11663_8_gram118_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_8_gram118_run32 0 0 3 11 (91561698861648) true).map Grid.toRows)
private def box11663_8_gram118_right : Option (Grid 12) := box11663_8_gram118_rightRows.map Grid.ofRows
private theorem box11663_8_gram118_right_eq : splitChild? row11663Orientation.signs box11663_8_gram118_run32 0 0 3 11 (91561698861648) true = box11663_8_gram118_right := by decide +kernel

private def box11663_8_gram119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_8_gram118_left.bind (run row11663Orientation.signs 1 0xb083))).map Grid.toRows)
private def box11663_8_gram119_run0 : Option (Grid 12) := box11663_8_gram119_run0Rows.map Grid.ofRows
private theorem box11663_8_gram119_run0_eq : (box11663_8_gram118_left.bind (run row11663Orientation.signs 1 0xb083)) = box11663_8_gram119_run0 := by decide +kernel

private theorem box11663_8_gram119_run : box11663_8_gram118_left.bind (run row11663Orientation.signs 1 0xb083) = box11663_8_gram119_run0 :=
  box11663_8_gram119_run0_eq

def box11663_8_gram119 : Tree 12 := .close 1 0xb083
private theorem box11663_8_gram119_checked : box11663_8_gram119.checkToFrom row11663Orientation.signs (fun _ => false) box11663_8_gram118_left = true :=
  Tree.checkToFrom_close_eq box11663_8_gram119_run (by decide +kernel)

private def box11663_8_gram120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_8_gram118_right.bind (run row11663Orientation.signs 25 0x42a5a254429392319321a490a2902130321092b62193a073b2639063a092923140312130a3b893b863b870b36032436132b0))).map Grid.toRows)
private def box11663_8_gram120_run0 : Option (Grid 12) := box11663_8_gram120_run0Rows.map Grid.ofRows
private theorem box11663_8_gram120_run0_eq : (box11663_8_gram118_right.bind (run row11663Orientation.signs 25 0x42a5a254429392319321a490a2902130321092b62193a073b2639063a092923140312130a3b893b863b870b36032436132b0)) = box11663_8_gram120_run0 := by decide +kernel

private theorem box11663_8_gram120_run : box11663_8_gram118_right.bind (run row11663Orientation.signs 25 0x42a5a254429392319321a490a2902130321092b62193a073b2639063a092923140312130a3b893b863b870b36032436132b0) = box11663_8_gram120_run0 :=
  box11663_8_gram120_run0_eq

def box11663_8_gram120 : Tree 12 := .close 25 0x42a5a254429392319321a490a2902130321092b62193a073b2639063a092923140312130a3b893b863b870b36032436132b0
private theorem box11663_8_gram120_checked : box11663_8_gram120.checkToFrom row11663Orientation.signs (fun _ => false) box11663_8_gram118_right = true :=
  Tree.checkToFrom_close_eq box11663_8_gram120_run (by decide +kernel)

def box11663_8_gram118 : Tree 12 := .split 37 0x64b9b4808490403143616493436161b861324391913081306130213064b993b8a0b890b893b692b690b680b681b2603232b0b280b260213060b882b680b6b89660b3b263603232b0b130 3 11 (91561698861648) box11663_8_gram119 box11663_8_gram120
private theorem box11663_8_gram118_checked : box11663_8_gram118.checkToFrom row11663Orientation.signs (fun _ => false) box11663_8_gram117_left = true :=
  Tree.checkToFrom_split_eq box11663_8_gram118_run box11663_8_gram118_left_eq box11663_8_gram118_right_eq box11663_8_gram119_checked box11663_8_gram120_checked

private def box11663_8_gram121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_8_gram117_right.bind (run row11663Orientation.signs 10 0x632060b832b6b89660b3b263b063603232b0b230))).map Grid.toRows)
private def box11663_8_gram121_run0 : Option (Grid 12) := box11663_8_gram121_run0Rows.map Grid.ofRows
private theorem box11663_8_gram121_run0_eq : (box11663_8_gram117_right.bind (run row11663Orientation.signs 10 0x632060b832b6b89660b3b263b063603232b0b230)) = box11663_8_gram121_run0 := by decide +kernel

private theorem box11663_8_gram121_run : box11663_8_gram117_right.bind (run row11663Orientation.signs 10 0x632060b832b6b89660b3b263b063603232b0b230) = box11663_8_gram121_run0 :=
  box11663_8_gram121_run0_eq

def box11663_8_gram121 : Tree 12 := .close 10 0x632060b832b6b89660b3b263b063603232b0b230
private theorem box11663_8_gram121_checked : box11663_8_gram121.checkToFrom row11663Orientation.signs (fun _ => false) box11663_8_gram117_right = true :=
  Tree.checkToFrom_close_eq box11663_8_gram121_run (by decide +kernel)

def box11663_8_gram117 : Tree 12 := .split 16 0x96b863b8b89696b8b89696b8b89696b8b89696b8b89696b8b89696b8b89696b8 0 11 (170618141446817) box11663_8_gram118 box11663_8_gram121
private theorem box11663_8_gram117_checked : box11663_8_gram117.checkToFrom row11663Orientation.signs (fun _ => false) box11663_8_gram101_right = true :=
  Tree.checkToFrom_split_eq box11663_8_gram117_run box11663_8_gram117_left_eq box11663_8_gram117_right_eq box11663_8_gram118_checked box11663_8_gram121_checked

def box11663_8_gram101 : Tree 12 := .split 0 0x0 8 11 (-68451477373796) box11663_8_gram102 box11663_8_gram117
private theorem box11663_8_gram101_checked : box11663_8_gram101.checkToFrom row11663Orientation.signs (fun _ => false) box11663_8_gram95_right = true :=
  Tree.checkToFrom_split_eq box11663_8_gram101_run box11663_8_gram101_left_eq box11663_8_gram101_right_eq box11663_8_gram102_checked box11663_8_gram117_checked

def box11663_8_gram95 : Tree 12 := .split 1 0xb230 3 11 (68451477373796) box11663_8_gram96 box11663_8_gram101
theorem box11663_8_gram95_checked : box11663_8_gram95.checkToFrom row11663Orientation.signs (fun _ => false) box11663_8_gram49_right = true :=
  Tree.checkToFrom_split_eq box11663_8_gram95_run box11663_8_gram95_left_eq box11663_8_gram95_right_eq box11663_8_gram96_checked box11663_8_gram101_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
