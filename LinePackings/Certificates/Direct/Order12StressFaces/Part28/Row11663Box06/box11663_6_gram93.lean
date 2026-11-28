module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11663Box06.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11663Box06.Bounds

/-! # Gram checks for row 11663 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box11663_6_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_6_gram51_right.bind (run row11663Orientation.signs 1 0xb230))).map Grid.toRows)
private def box11663_6_gram93_run0 : Option (Grid 12) := box11663_6_gram93_run0Rows.map Grid.ofRows
private theorem box11663_6_gram93_run0_eq : (box11663_6_gram51_right.bind (run row11663Orientation.signs 1 0xb230)) = box11663_6_gram93_run0 := by decide +kernel

private theorem box11663_6_gram93_run : box11663_6_gram51_right.bind (run row11663Orientation.signs 1 0xb230) = box11663_6_gram93_run0 :=
  box11663_6_gram93_run0_eq

private def box11663_6_gram93_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_6_gram93_run0 0 0 8 11 (-66641564686245) false).map Grid.toRows)
private def box11663_6_gram93_left : Option (Grid 12) := box11663_6_gram93_leftRows.map Grid.ofRows
private theorem box11663_6_gram93_left_eq : splitChild? row11663Orientation.signs box11663_6_gram93_run0 0 0 8 11 (-66641564686245) false = box11663_6_gram93_left := by decide +kernel

private def box11663_6_gram93_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_6_gram93_run0 0 0 8 11 (-66641564686245) true).map Grid.toRows)
private def box11663_6_gram93_right : Option (Grid 12) := box11663_6_gram93_rightRows.map Grid.ofRows
private theorem box11663_6_gram93_right_eq : splitChild? row11663Orientation.signs box11663_6_gram93_run0 0 0 8 11 (-66641564686245) true = box11663_6_gram93_right := by decide +kernel

private def box11663_6_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_6_gram93_left.bind (run row11663Orientation.signs 1 0x82b6))).map Grid.toRows)
private def box11663_6_gram94_run0 : Option (Grid 12) := box11663_6_gram94_run0Rows.map Grid.ofRows
private theorem box11663_6_gram94_run0_eq : (box11663_6_gram93_left.bind (run row11663Orientation.signs 1 0x82b6)) = box11663_6_gram94_run0 := by decide +kernel

private theorem box11663_6_gram94_run : box11663_6_gram93_left.bind (run row11663Orientation.signs 1 0x82b6) = box11663_6_gram94_run0 :=
  box11663_6_gram94_run0_eq

private def box11663_6_gram94_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_6_gram94_run0 0 0 3 11 (66641564686244) false).map Grid.toRows)
private def box11663_6_gram94_left : Option (Grid 12) := box11663_6_gram94_leftRows.map Grid.ofRows
private theorem box11663_6_gram94_left_eq : splitChild? row11663Orientation.signs box11663_6_gram94_run0 0 0 3 11 (66641564686244) false = box11663_6_gram94_left := by decide +kernel

private def box11663_6_gram94_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_6_gram94_run0 0 0 3 11 (66641564686244) true).map Grid.toRows)
private def box11663_6_gram94_right : Option (Grid 12) := box11663_6_gram94_rightRows.map Grid.ofRows
private theorem box11663_6_gram94_right_eq : splitChild? row11663Orientation.signs box11663_6_gram94_run0 0 0 3 11 (66641564686244) true = box11663_6_gram94_right := by decide +kernel

private def box11663_6_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_6_gram94_left.bind (run row11663Orientation.signs 8 0xb32032b6b0636032b230b32032b6b230))).map Grid.toRows)
private def box11663_6_gram95_run0 : Option (Grid 12) := box11663_6_gram95_run0Rows.map Grid.ofRows
private theorem box11663_6_gram95_run0_eq : (box11663_6_gram94_left.bind (run row11663Orientation.signs 8 0xb32032b6b0636032b230b32032b6b230)) = box11663_6_gram95_run0 := by decide +kernel

private theorem box11663_6_gram95_run : box11663_6_gram94_left.bind (run row11663Orientation.signs 8 0xb32032b6b0636032b230b32032b6b230) = box11663_6_gram95_run0 :=
  box11663_6_gram95_run0_eq

def box11663_6_gram95 : Tree 12 := .close 8 0xb32032b6b0636032b230b32032b6b230
private theorem box11663_6_gram95_checked : box11663_6_gram95.checkToFrom row11663Orientation.signs (fun _ => false) box11663_6_gram94_left = true :=
  Tree.checkToFrom_close_eq box11663_6_gram95_run (by decide +kernel)

private theorem box11663_6_gram96_run : box11663_6_gram94_right.bind (run row11663Orientation.signs 0 0x0) = box11663_6_gram94_right :=
  run_from_zero row11663Orientation.signs 0 box11663_6_gram94_right

private def box11663_6_gram96_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_6_gram94_right 0 0 0 11 (169125404029472) false).map Grid.toRows)
private def box11663_6_gram96_left : Option (Grid 12) := box11663_6_gram96_leftRows.map Grid.ofRows
private theorem box11663_6_gram96_left_eq : splitChild? row11663Orientation.signs box11663_6_gram94_right 0 0 0 11 (169125404029472) false = box11663_6_gram96_left := by decide +kernel

private def box11663_6_gram96_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_6_gram94_right 0 0 0 11 (169125404029472) true).map Grid.toRows)
private def box11663_6_gram96_right : Option (Grid 12) := box11663_6_gram96_rightRows.map Grid.ofRows
private theorem box11663_6_gram96_right_eq : splitChild? row11663Orientation.signs box11663_6_gram94_right 0 0 0 11 (169125404029472) true = box11663_6_gram96_right := by decide +kernel

private def box11663_6_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_6_gram96_left.bind (run row11663Orientation.signs 2 0xb26332b0))).map Grid.toRows)
private def box11663_6_gram97_run0 : Option (Grid 12) := box11663_6_gram97_run0Rows.map Grid.ofRows
private theorem box11663_6_gram97_run0_eq : (box11663_6_gram96_left.bind (run row11663Orientation.signs 2 0xb26332b0)) = box11663_6_gram97_run0 := by decide +kernel

private theorem box11663_6_gram97_run : box11663_6_gram96_left.bind (run row11663Orientation.signs 2 0xb26332b0) = box11663_6_gram97_run0 :=
  box11663_6_gram97_run0_eq

private def box11663_6_gram97_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_6_gram97_run0 0 0 3 11 (89930292986377) false).map Grid.toRows)
private def box11663_6_gram97_left : Option (Grid 12) := box11663_6_gram97_leftRows.map Grid.ofRows
private theorem box11663_6_gram97_left_eq : splitChild? row11663Orientation.signs box11663_6_gram97_run0 0 0 3 11 (89930292986377) false = box11663_6_gram97_left := by decide +kernel

private def box11663_6_gram97_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_6_gram97_run0 0 0 3 11 (89930292986377) true).map Grid.toRows)
private def box11663_6_gram97_right : Option (Grid 12) := box11663_6_gram97_rightRows.map Grid.ofRows
private theorem box11663_6_gram97_right_eq : splitChild? row11663Orientation.signs box11663_6_gram97_run0 0 0 3 11 (89930292986377) true = box11663_6_gram97_right := by decide +kernel

private def box11663_6_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_6_gram97_left.bind (run row11663Orientation.signs 27 0xb862b8328231b2302130321082b62183b263b2302130321021838172873272b032b0b280b2307230213082b687b370b3b26332b0b230))).map Grid.toRows)
private def box11663_6_gram98_run0 : Option (Grid 12) := box11663_6_gram98_run0Rows.map Grid.ofRows
private theorem box11663_6_gram98_run0_eq : (box11663_6_gram97_left.bind (run row11663Orientation.signs 27 0xb862b8328231b2302130321082b62183b263b2302130321021838172873272b032b0b280b2307230213082b687b370b3b26332b0b230)) = box11663_6_gram98_run0 := by decide +kernel

private theorem box11663_6_gram98_run : box11663_6_gram97_left.bind (run row11663Orientation.signs 27 0xb862b8328231b2302130321082b62183b263b2302130321021838172873272b032b0b280b2307230213082b687b370b3b26332b0b230) = box11663_6_gram98_run0 :=
  box11663_6_gram98_run0_eq

def box11663_6_gram98 : Tree 12 := .close 27 0xb862b8328231b2302130321082b62183b263b2302130321021838172873272b032b0b280b2307230213082b687b370b3b26332b0b230
private theorem box11663_6_gram98_checked : box11663_6_gram98.checkToFrom row11663Orientation.signs (fun _ => false) box11663_6_gram97_left = true :=
  Tree.checkToFrom_close_eq box11663_6_gram98_run (by decide +kernel)

private def box11663_6_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_6_gram97_right.bind (run row11663Orientation.signs 7 0xb26332b081b360b3b26332b0b130))).map Grid.toRows)
private def box11663_6_gram99_run0 : Option (Grid 12) := box11663_6_gram99_run0Rows.map Grid.ofRows
private theorem box11663_6_gram99_run0_eq : (box11663_6_gram97_right.bind (run row11663Orientation.signs 7 0xb26332b081b360b3b26332b0b130)) = box11663_6_gram99_run0 := by decide +kernel

private theorem box11663_6_gram99_run : box11663_6_gram97_right.bind (run row11663Orientation.signs 7 0xb26332b081b360b3b26332b0b130) = box11663_6_gram99_run0 :=
  box11663_6_gram99_run0_eq

private def box11663_6_gram99_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_6_gram99_run0 0 0 8 11 (-89930292986378) false).map Grid.toRows)
private def box11663_6_gram99_left : Option (Grid 12) := box11663_6_gram99_leftRows.map Grid.ofRows
private theorem box11663_6_gram99_left_eq : splitChild? row11663Orientation.signs box11663_6_gram99_run0 0 0 8 11 (-89930292986378) false = box11663_6_gram99_left := by decide +kernel

private def box11663_6_gram99_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_6_gram99_run0 0 0 8 11 (-89930292986378) true).map Grid.toRows)
private def box11663_6_gram99_right : Option (Grid 12) := box11663_6_gram99_rightRows.map Grid.ofRows
private theorem box11663_6_gram99_right_eq : splitChild? row11663Orientation.signs box11663_6_gram99_run0 0 0 8 11 (-89930292986378) true = box11663_6_gram99_right := by decide +kernel

private def box11663_6_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_6_gram99_left.bind (run row11663Orientation.signs 14 0x31828132823121303210218332b0b280213082b680b6b263603232b0))).map Grid.toRows)
private def box11663_6_gram100_run0 : Option (Grid 12) := box11663_6_gram100_run0Rows.map Grid.ofRows
private theorem box11663_6_gram100_run0_eq : (box11663_6_gram99_left.bind (run row11663Orientation.signs 14 0x31828132823121303210218332b0b280213082b680b6b263603232b0)) = box11663_6_gram100_run0 := by decide +kernel

private theorem box11663_6_gram100_run : box11663_6_gram99_left.bind (run row11663Orientation.signs 14 0x31828132823121303210218332b0b280213082b680b6b263603232b0) = box11663_6_gram100_run0 :=
  box11663_6_gram100_run0_eq

def box11663_6_gram100 : Tree 12 := .close 14 0x31828132823121303210218332b0b280213082b680b6b263603232b0
private theorem box11663_6_gram100_checked : box11663_6_gram100.checkToFrom row11663Orientation.signs (fun _ => false) box11663_6_gram99_left = true :=
  Tree.checkToFrom_close_eq box11663_6_gram100_run (by decide +kernel)

private def box11663_6_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_6_gram99_right.bind (run row11663Orientation.signs 11 0x213080b660b8609892b690b6603282b096b893b890b8))).map Grid.toRows)
private def box11663_6_gram101_run0 : Option (Grid 12) := box11663_6_gram101_run0Rows.map Grid.ofRows
private theorem box11663_6_gram101_run0_eq : (box11663_6_gram99_right.bind (run row11663Orientation.signs 11 0x213080b660b8609892b690b6603282b096b893b890b8)) = box11663_6_gram101_run0 := by decide +kernel

private theorem box11663_6_gram101_run : box11663_6_gram99_right.bind (run row11663Orientation.signs 11 0x213080b660b8609892b690b6603282b096b893b890b8) = box11663_6_gram101_run0 :=
  box11663_6_gram101_run0_eq

private def box11663_6_gram101_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_6_gram101_run0 0 0 0 11 (150501138800687) false).map Grid.toRows)
private def box11663_6_gram101_left : Option (Grid 12) := box11663_6_gram101_leftRows.map Grid.ofRows
private theorem box11663_6_gram101_left_eq : splitChild? row11663Orientation.signs box11663_6_gram101_run0 0 0 0 11 (150501138800687) false = box11663_6_gram101_left := by decide +kernel

private def box11663_6_gram101_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_6_gram101_run0 0 0 0 11 (150501138800687) true).map Grid.toRows)
private def box11663_6_gram101_right : Option (Grid 12) := box11663_6_gram101_rightRows.map Grid.ofRows
private theorem box11663_6_gram101_right_eq : splitChild? row11663Orientation.signs box11663_6_gram101_run0 0 0 0 11 (150501138800687) true = box11663_6_gram101_right := by decide +kernel

private def box11663_6_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_6_gram101_left.bind (run row11663Orientation.signs 32 0xa25442934253a452a4904320421053a790b6a29342939043a392a0929341924190414031752193214321402191b8609892b690b6b28642a5519472b34293a2839083a073a39281324391823193217130213091b892b680b6b28670b3218391328132603282b072b032b0b280b260b130))).map Grid.toRows)
private def box11663_6_gram102_run0 : Option (Grid 12) := box11663_6_gram102_run0Rows.map Grid.ofRows
private theorem box11663_6_gram102_run0_eq : (box11663_6_gram101_left.bind (run row11663Orientation.signs 32 0xa25442934253a452a4904320421053a790b6a29342939043a392a0929341924190414031752193214321402191b8609892b690b6b28642a5519472b34293a2839083a073a39281324391823193217130213091b892b680b6b28670b3218391328132603282b072b032b0b280b260b130)) = box11663_6_gram102_run0 := by decide +kernel

private def box11663_6_gram102_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_6_gram102_run0.bind (run row11663Orientation.signs 24 0xa25442934253a452a4904320421053a790b6a29342939043a392a0929341924190414031752193214321402191b86098))).map Grid.toRows)
private def box11663_6_gram102_run32 : Option (Grid 12) := box11663_6_gram102_run32Rows.map Grid.ofRows
private theorem box11663_6_gram102_run32_eq : (box11663_6_gram102_run0.bind (run row11663Orientation.signs 24 0xa25442934253a452a4904320421053a790b6a29342939043a392a0929341924190414031752193214321402191b86098)) = box11663_6_gram102_run32 := by decide +kernel

private theorem box11663_6_gram102_run : box11663_6_gram101_left.bind (run row11663Orientation.signs 56 0xa25442934253a452a4904320421053a790b6a29342939043a392a0929341924190414031752193214321402191b8609892b690b6b28642a5519472b34293a2839083a073a39281324391823193217130213091b892b680b6b28670b3218391328132603282b072b032b0b280b260b130) = box11663_6_gram102_run32 :=
  run_from_eq row11663Orientation.signs 32 24 0xa25442934253a452a4904320421053a790b6a29342939043a392a0929341924190414031752193214321402191b8609892b690b6b28642a5519472b34293a2839083a073a39281324391823193217130213091b892b680b6b28670b3218391328132603282b072b032b0b280b260b130 box11663_6_gram102_run0_eq (box11663_6_gram102_run32_eq)

def box11663_6_gram102 : Tree 12 := .close 56 0xa25442934253a452a4904320421053a790b6a29342939043a392a0929341924190414031752193214321402191b8609892b690b6b28642a5519472b34293a2839083a073a39281324391823193217130213091b892b680b6b28670b3218391328132603282b072b032b0b280b260b130
private theorem box11663_6_gram102_checked : box11663_6_gram102.checkToFrom row11663Orientation.signs (fun _ => false) box11663_6_gram101_left = true :=
  Tree.checkToFrom_close_eq box11663_6_gram102_run (by decide +kernel)

private def box11663_6_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_6_gram101_right.bind (run row11663Orientation.signs 13 0xb82182b0b28081302130b820321021b882b6b28682b0b230b130))).map Grid.toRows)
private def box11663_6_gram103_run0 : Option (Grid 12) := box11663_6_gram103_run0Rows.map Grid.ofRows
private theorem box11663_6_gram103_run0_eq : (box11663_6_gram101_right.bind (run row11663Orientation.signs 13 0xb82182b0b28081302130b820321021b882b6b28682b0b230b130)) = box11663_6_gram103_run0 := by decide +kernel

private theorem box11663_6_gram103_run : box11663_6_gram101_right.bind (run row11663Orientation.signs 13 0xb82182b0b28081302130b820321021b882b6b28682b0b230b130) = box11663_6_gram103_run0 :=
  box11663_6_gram103_run0_eq

def box11663_6_gram103 : Tree 12 := .close 13 0xb82182b0b28081302130b820321021b882b6b28682b0b230b130
private theorem box11663_6_gram103_checked : box11663_6_gram103.checkToFrom row11663Orientation.signs (fun _ => false) box11663_6_gram101_right = true :=
  Tree.checkToFrom_close_eq box11663_6_gram103_run (by decide +kernel)

def box11663_6_gram101 : Tree 12 := .split 11 0x213080b660b8609892b690b6603282b096b893b890b8 0 11 (150501138800687) box11663_6_gram102 box11663_6_gram103
private theorem box11663_6_gram101_checked : box11663_6_gram101.checkToFrom row11663Orientation.signs (fun _ => false) box11663_6_gram99_right = true :=
  Tree.checkToFrom_split_eq box11663_6_gram101_run box11663_6_gram101_left_eq box11663_6_gram101_right_eq box11663_6_gram102_checked box11663_6_gram103_checked

def box11663_6_gram99 : Tree 12 := .split 7 0xb26332b081b360b3b26332b0b130 8 11 (-89930292986378) box11663_6_gram100 box11663_6_gram101
private theorem box11663_6_gram99_checked : box11663_6_gram99.checkToFrom row11663Orientation.signs (fun _ => false) box11663_6_gram97_right = true :=
  Tree.checkToFrom_split_eq box11663_6_gram99_run box11663_6_gram99_left_eq box11663_6_gram99_right_eq box11663_6_gram100_checked box11663_6_gram101_checked

def box11663_6_gram97 : Tree 12 := .split 2 0xb26332b0 3 11 (89930292986377) box11663_6_gram98 box11663_6_gram99
private theorem box11663_6_gram97_checked : box11663_6_gram97.checkToFrom row11663Orientation.signs (fun _ => false) box11663_6_gram96_left = true :=
  Tree.checkToFrom_split_eq box11663_6_gram97_run box11663_6_gram97_left_eq box11663_6_gram97_right_eq box11663_6_gram98_checked box11663_6_gram99_checked

private def box11663_6_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_6_gram96_right.bind (run row11663Orientation.signs 3 0xb23032b0b230))).map Grid.toRows)
private def box11663_6_gram104_run0 : Option (Grid 12) := box11663_6_gram104_run0Rows.map Grid.ofRows
private theorem box11663_6_gram104_run0_eq : (box11663_6_gram96_right.bind (run row11663Orientation.signs 3 0xb23032b0b230)) = box11663_6_gram104_run0 := by decide +kernel

private theorem box11663_6_gram104_run : box11663_6_gram96_right.bind (run row11663Orientation.signs 3 0xb23032b0b230) = box11663_6_gram104_run0 :=
  box11663_6_gram104_run0_eq

private def box11663_6_gram104_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_6_gram104_run0 0 0 3 11 (89930292986377) false).map Grid.toRows)
private def box11663_6_gram104_left : Option (Grid 12) := box11663_6_gram104_leftRows.map Grid.ofRows
private theorem box11663_6_gram104_left_eq : splitChild? row11663Orientation.signs box11663_6_gram104_run0 0 0 3 11 (89930292986377) false = box11663_6_gram104_left := by decide +kernel

private def box11663_6_gram104_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_6_gram104_run0 0 0 3 11 (89930292986377) true).map Grid.toRows)
private def box11663_6_gram104_right : Option (Grid 12) := box11663_6_gram104_rightRows.map Grid.ofRows
private theorem box11663_6_gram104_right_eq : splitChild? row11663Orientation.signs box11663_6_gram104_run0 0 0 3 11 (89930292986377) true = box11663_6_gram104_right := by decide +kernel

private def box11663_6_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_6_gram104_left.bind (run row11663Orientation.signs 7 0x312032b621b3b26332b0b230b130))).map Grid.toRows)
private def box11663_6_gram105_run0 : Option (Grid 12) := box11663_6_gram105_run0Rows.map Grid.ofRows
private theorem box11663_6_gram105_run0_eq : (box11663_6_gram104_left.bind (run row11663Orientation.signs 7 0x312032b621b3b26332b0b230b130)) = box11663_6_gram105_run0 := by decide +kernel

private theorem box11663_6_gram105_run : box11663_6_gram104_left.bind (run row11663Orientation.signs 7 0x312032b621b3b26332b0b230b130) = box11663_6_gram105_run0 :=
  box11663_6_gram105_run0_eq

def box11663_6_gram105 : Tree 12 := .close 7 0x312032b621b3b26332b0b230b130
private theorem box11663_6_gram105_checked : box11663_6_gram105.checkToFrom row11663Orientation.signs (fun _ => false) box11663_6_gram104_left = true :=
  Tree.checkToFrom_close_eq box11663_6_gram105_run (by decide +kernel)

private def box11663_6_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_6_gram104_right.bind (run row11663Orientation.signs 32 0x3120218782b672b672b3b2637182873287217280b2302130321082b672b32183b2638172873232b0b230213082b672b672b3b263726332b0b23087b376b370b3b26332b0))).map Grid.toRows)
private def box11663_6_gram106_run0 : Option (Grid 12) := box11663_6_gram106_run0Rows.map Grid.ofRows
private theorem box11663_6_gram106_run0_eq : (box11663_6_gram104_right.bind (run row11663Orientation.signs 32 0x3120218782b672b672b3b2637182873287217280b2302130321082b672b32183b2638172873232b0b230213082b672b672b3b263726332b0b23087b376b370b3b26332b0)) = box11663_6_gram106_run0 := by decide +kernel

private def box11663_6_gram106_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_6_gram106_run0.bind (run row11663Orientation.signs 2 0x31202187))).map Grid.toRows)
private def box11663_6_gram106_run32 : Option (Grid 12) := box11663_6_gram106_run32Rows.map Grid.ofRows
private theorem box11663_6_gram106_run32_eq : (box11663_6_gram106_run0.bind (run row11663Orientation.signs 2 0x31202187)) = box11663_6_gram106_run32 := by decide +kernel

private theorem box11663_6_gram106_run : box11663_6_gram104_right.bind (run row11663Orientation.signs 34 0x3120218782b672b672b3b2637182873287217280b2302130321082b672b32183b2638172873232b0b230213082b672b672b3b263726332b0b23087b376b370b3b26332b0) = box11663_6_gram106_run32 :=
  run_from_eq row11663Orientation.signs 32 2 0x3120218782b672b672b3b2637182873287217280b2302130321082b672b32183b2638172873232b0b230213082b672b672b3b263726332b0b23087b376b370b3b26332b0 box11663_6_gram106_run0_eq (box11663_6_gram106_run32_eq)

def box11663_6_gram106 : Tree 12 := .close 34 0x3120218782b672b672b3b2637182873287217280b2302130321082b672b32183b2638172873232b0b230213082b672b672b3b263726332b0b23087b376b370b3b26332b0
private theorem box11663_6_gram106_checked : box11663_6_gram106.checkToFrom row11663Orientation.signs (fun _ => false) box11663_6_gram104_right = true :=
  Tree.checkToFrom_close_eq box11663_6_gram106_run (by decide +kernel)

def box11663_6_gram104 : Tree 12 := .split 3 0xb23032b0b230 3 11 (89930292986377) box11663_6_gram105 box11663_6_gram106
private theorem box11663_6_gram104_checked : box11663_6_gram104.checkToFrom row11663Orientation.signs (fun _ => false) box11663_6_gram96_right = true :=
  Tree.checkToFrom_split_eq box11663_6_gram104_run box11663_6_gram104_left_eq box11663_6_gram104_right_eq box11663_6_gram105_checked box11663_6_gram106_checked

def box11663_6_gram96 : Tree 12 := .split 0 0x0 0 11 (169125404029472) box11663_6_gram97 box11663_6_gram104
private theorem box11663_6_gram96_checked : box11663_6_gram96.checkToFrom row11663Orientation.signs (fun _ => false) box11663_6_gram94_right = true :=
  Tree.checkToFrom_split_eq box11663_6_gram96_run box11663_6_gram96_left_eq box11663_6_gram96_right_eq box11663_6_gram97_checked box11663_6_gram104_checked

def box11663_6_gram94 : Tree 12 := .split 1 0x82b6 3 11 (66641564686244) box11663_6_gram95 box11663_6_gram96
private theorem box11663_6_gram94_checked : box11663_6_gram94.checkToFrom row11663Orientation.signs (fun _ => false) box11663_6_gram93_left = true :=
  Tree.checkToFrom_split_eq box11663_6_gram94_run box11663_6_gram94_left_eq box11663_6_gram94_right_eq box11663_6_gram95_checked box11663_6_gram96_checked

private def box11663_6_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_6_gram93_right.bind (run row11663Orientation.signs 9 0x93b8b89696b8b89696b8b89696b8b89696b8))).map Grid.toRows)
private def box11663_6_gram107_run0 : Option (Grid 12) := box11663_6_gram107_run0Rows.map Grid.ofRows
private theorem box11663_6_gram107_run0_eq : (box11663_6_gram93_right.bind (run row11663Orientation.signs 9 0x93b8b89696b8b89696b8b89696b8b89696b8)) = box11663_6_gram107_run0 := by decide +kernel

private theorem box11663_6_gram107_run : box11663_6_gram93_right.bind (run row11663Orientation.signs 9 0x93b8b89696b8b89696b8b89696b8b89696b8) = box11663_6_gram107_run0 :=
  box11663_6_gram107_run0_eq

private def box11663_6_gram107_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_6_gram107_run0 0 0 3 11 (66641564686244) false).map Grid.toRows)
private def box11663_6_gram107_left : Option (Grid 12) := box11663_6_gram107_leftRows.map Grid.ofRows
private theorem box11663_6_gram107_left_eq : splitChild? row11663Orientation.signs box11663_6_gram107_run0 0 0 3 11 (66641564686244) false = box11663_6_gram107_left := by decide +kernel

private def box11663_6_gram107_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_6_gram107_run0 0 0 3 11 (66641564686244) true).map Grid.toRows)
private def box11663_6_gram107_right : Option (Grid 12) := box11663_6_gram107_rightRows.map Grid.ofRows
private theorem box11663_6_gram107_right_eq : splitChild? row11663Orientation.signs box11663_6_gram107_run0 0 0 3 11 (66641564686244) true = box11663_6_gram107_right := by decide +kernel

private def box11663_6_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_6_gram107_left.bind (run row11663Orientation.signs 12 0xb063b082603232b0b230b3206398329893b692b682b6b230))).map Grid.toRows)
private def box11663_6_gram108_run0 : Option (Grid 12) := box11663_6_gram108_run0Rows.map Grid.ofRows
private theorem box11663_6_gram108_run0_eq : (box11663_6_gram107_left.bind (run row11663Orientation.signs 12 0xb063b082603232b0b230b3206398329893b692b682b6b230)) = box11663_6_gram108_run0 := by decide +kernel

private theorem box11663_6_gram108_run : box11663_6_gram107_left.bind (run row11663Orientation.signs 12 0xb063b082603232b0b230b3206398329893b692b682b6b230) = box11663_6_gram108_run0 :=
  box11663_6_gram108_run0_eq

def box11663_6_gram108 : Tree 12 := .close 12 0xb063b082603232b0b230b3206398329893b692b682b6b230
private theorem box11663_6_gram108_checked : box11663_6_gram108.checkToFrom row11663Orientation.signs (fun _ => false) box11663_6_gram107_left = true :=
  Tree.checkToFrom_close_eq box11663_6_gram108_run (by decide +kernel)

private def box11663_6_gram109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_6_gram107_right.bind (run row11663Orientation.signs 20 0xb063603264b996b8b89696b893b863b8b89696b893b6b89696b863b8b89696b8b89696b8b89696b8))).map Grid.toRows)
private def box11663_6_gram109_run0 : Option (Grid 12) := box11663_6_gram109_run0Rows.map Grid.ofRows
private theorem box11663_6_gram109_run0_eq : (box11663_6_gram107_right.bind (run row11663Orientation.signs 20 0xb063603264b996b8b89696b893b863b8b89696b893b6b89696b863b8b89696b8b89696b8b89696b8)) = box11663_6_gram109_run0 := by decide +kernel

private theorem box11663_6_gram109_run : box11663_6_gram107_right.bind (run row11663Orientation.signs 20 0xb063603264b996b8b89696b893b863b8b89696b893b6b89696b863b8b89696b8b89696b8b89696b8) = box11663_6_gram109_run0 :=
  box11663_6_gram109_run0_eq

private def box11663_6_gram109_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_6_gram109_run0 0 0 0 11 (166902843193097) false).map Grid.toRows)
private def box11663_6_gram109_left : Option (Grid 12) := box11663_6_gram109_leftRows.map Grid.ofRows
private theorem box11663_6_gram109_left_eq : splitChild? row11663Orientation.signs box11663_6_gram109_run0 0 0 0 11 (166902843193097) false = box11663_6_gram109_left := by decide +kernel

private def box11663_6_gram109_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_6_gram109_run0 0 0 0 11 (166902843193097) true).map Grid.toRows)
private def box11663_6_gram109_right : Option (Grid 12) := box11663_6_gram109_rightRows.map Grid.ofRows
private theorem box11663_6_gram109_right_eq : splitChild? row11663Orientation.signs box11663_6_gram109_run0 0 0 0 11 (166902843193097) true = box11663_6_gram109_right := by decide +kernel

private def box11663_6_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_6_gram109_left.bind (run row11663Orientation.signs 32 0x93b8b39621949342436193213290213063b821b890b8619893b690b680b6b39642a542939243643291326132603243619321a490a2903290b1308130213063b821b890b8619893b690b680b6b39642a54293a0936432913261326032436140319321a490a2903290b1308130213063b890b860b893b690b680b6b39642a54293a093a09264326032436140319321a490a2903290213063b821b890b860b8619890b680b642a5a093643261326032436140319321a49032908130213064b921b890b860b8619890b680b642a54293a09361326032436140319321a490a2903290b4808130213064b921b890b860b8b498619890b680b6a0934093a092613260324361403193218490a29032908130213090b860b890b680b68493649360324361403132906493a093a073a392a0924361932191b821b8619890b661324391813061302130a0b890b860b892b682b680b681b29132603232b0b280213060b892b682b680b670b360b3b263603232b0b130))).map Grid.toRows)
private def box11663_6_gram110_run0 : Option (Grid 12) := box11663_6_gram110_run0Rows.map Grid.ofRows
private theorem box11663_6_gram110_run0_eq : (box11663_6_gram109_left.bind (run row11663Orientation.signs 32 0x93b8b39621949342436193213290213063b821b890b8619893b690b680b6b39642a542939243643291326132603243619321a490a2903290b1308130213063b821b890b8619893b690b680b6b39642a54293a0936432913261326032436140319321a490a2903290b1308130213063b890b860b893b690b680b6b39642a54293a093a09264326032436140319321a490a2903290213063b821b890b860b8619890b680b642a5a093643261326032436140319321a49032908130213064b921b890b860b8619890b680b642a54293a09361326032436140319321a490a2903290b4808130213064b921b890b860b8b498619890b680b6a0934093a092613260324361403193218490a29032908130213090b860b890b680b68493649360324361403132906493a093a073a392a0924361932191b821b8619890b661324391813061302130a0b890b860b892b682b680b681b29132603232b0b280213060b892b682b680b670b360b3b263603232b0b130)) = box11663_6_gram110_run0 := by decide +kernel

private def box11663_6_gram110_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_6_gram110_run0.bind (run row11663Orientation.signs 32 0x93b8b39621949342436193213290213063b821b890b8619893b690b680b6b39642a542939243643291326132603243619321a490a2903290b1308130213063b821b890b8619893b690b680b6b39642a54293a0936432913261326032436140319321a490a2903290b1308130213063b890b860b893b690b680b6b39642a54293a093a09264326032436140319321a490a2903290213063b821b890b860b8619890b680b642a5a093643261326032436140319321a49032908130213064b921b890b860b8619890b680b642a54293a09361326032436140319321a490a2903290b4808130213064b921b890b860b8b498619890b680b6a0934093a092613260324361403193218490a29032908130213090b860b890b680b68493649360324361403132906493a093a073a392a0924361))).map Grid.toRows)
private def box11663_6_gram110_run32 : Option (Grid 12) := box11663_6_gram110_run32Rows.map Grid.ofRows
private theorem box11663_6_gram110_run32_eq : (box11663_6_gram110_run0.bind (run row11663Orientation.signs 32 0x93b8b39621949342436193213290213063b821b890b8619893b690b680b6b39642a542939243643291326132603243619321a490a2903290b1308130213063b821b890b8619893b690b680b6b39642a54293a0936432913261326032436140319321a490a2903290b1308130213063b890b860b893b690b680b6b39642a54293a093a09264326032436140319321a490a2903290213063b821b890b860b8619890b680b642a5a093643261326032436140319321a49032908130213064b921b890b860b8619890b680b642a54293a09361326032436140319321a490a2903290b4808130213064b921b890b860b8b498619890b680b6a0934093a092613260324361403193218490a29032908130213090b860b890b680b68493649360324361403132906493a093a073a392a0924361)) = box11663_6_gram110_run32 := by decide +kernel

private def box11663_6_gram110_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_6_gram110_run32.bind (run row11663Orientation.signs 32 0x93b8b39621949342436193213290213063b821b890b8619893b690b680b6b39642a542939243643291326132603243619321a490a2903290b1308130213063b821b890b8619893b690b680b6b39642a54293a0936432913261326032436140319321a490a2903290b1308130213063b890b860b893b690b680b6b39642a54293a093a09264326032436140319321a490a2903290213063b821b890b860b8619890b680b642a5a093643261326032436140319321a49032908130213064b921b890b860b8619890b680b642a54293a09361326032436140319321a490a2903290b4808130213064b921b890b860b8b498))).map Grid.toRows)
private def box11663_6_gram110_run64 : Option (Grid 12) := box11663_6_gram110_run64Rows.map Grid.ofRows
private theorem box11663_6_gram110_run64_eq : (box11663_6_gram110_run32.bind (run row11663Orientation.signs 32 0x93b8b39621949342436193213290213063b821b890b8619893b690b680b6b39642a542939243643291326132603243619321a490a2903290b1308130213063b821b890b8619893b690b680b6b39642a54293a0936432913261326032436140319321a490a2903290b1308130213063b890b860b893b690b680b6b39642a54293a093a09264326032436140319321a490a2903290213063b821b890b860b8619890b680b642a5a093643261326032436140319321a49032908130213064b921b890b860b8619890b680b642a54293a09361326032436140319321a490a2903290b4808130213064b921b890b860b8b498)) = box11663_6_gram110_run64 := by decide +kernel

private def box11663_6_gram110_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_6_gram110_run64.bind (run row11663Orientation.signs 32 0x93b8b39621949342436193213290213063b821b890b8619893b690b680b6b39642a542939243643291326132603243619321a490a2903290b1308130213063b821b890b8619893b690b680b6b39642a54293a0936432913261326032436140319321a490a2903290b1308130213063b890b860b893b690b680b6b39642a54293a093a09264326032436140319321a490a2903290213063b821b890b860b8619890b680b642a5a0936432613260324361))).map Grid.toRows)
private def box11663_6_gram110_run96 : Option (Grid 12) := box11663_6_gram110_run96Rows.map Grid.ofRows
private theorem box11663_6_gram110_run96_eq : (box11663_6_gram110_run64.bind (run row11663Orientation.signs 32 0x93b8b39621949342436193213290213063b821b890b8619893b690b680b6b39642a542939243643291326132603243619321a490a2903290b1308130213063b821b890b8619893b690b680b6b39642a54293a0936432913261326032436140319321a490a2903290b1308130213063b890b860b893b690b680b6b39642a54293a093a09264326032436140319321a490a2903290213063b821b890b860b8619890b680b642a5a0936432613260324361)) = box11663_6_gram110_run96 := by decide +kernel

private def box11663_6_gram110_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_6_gram110_run96.bind (run row11663Orientation.signs 32 0x93b8b39621949342436193213290213063b821b890b8619893b690b680b6b39642a542939243643291326132603243619321a490a2903290b1308130213063b821b890b8619893b690b680b6b39642a54293a0936432913261326032436140319321a490a2903290b1308130213063b8))).map Grid.toRows)
private def box11663_6_gram110_run128 : Option (Grid 12) := box11663_6_gram110_run128Rows.map Grid.ofRows
private theorem box11663_6_gram110_run128_eq : (box11663_6_gram110_run96.bind (run row11663Orientation.signs 32 0x93b8b39621949342436193213290213063b821b890b8619893b690b680b6b39642a542939243643291326132603243619321a490a2903290b1308130213063b821b890b8619893b690b680b6b39642a54293a0936432913261326032436140319321a490a2903290b1308130213063b8)) = box11663_6_gram110_run128 := by decide +kernel

private def box11663_6_gram110_run160Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_6_gram110_run128.bind (run row11663Orientation.signs 24 0x93b8b39621949342436193213290213063b821b890b8619893b690b680b6b39642a54293924364329132613260324361))).map Grid.toRows)
private def box11663_6_gram110_run160 : Option (Grid 12) := box11663_6_gram110_run160Rows.map Grid.ofRows
private theorem box11663_6_gram110_run160_eq : (box11663_6_gram110_run128.bind (run row11663Orientation.signs 24 0x93b8b39621949342436193213290213063b821b890b8619893b690b680b6b39642a54293924364329132613260324361)) = box11663_6_gram110_run160 := by decide +kernel

private theorem box11663_6_gram110_run : box11663_6_gram109_left.bind (run row11663Orientation.signs 184 0x93b8b39621949342436193213290213063b821b890b8619893b690b680b6b39642a542939243643291326132603243619321a490a2903290b1308130213063b821b890b8619893b690b680b6b39642a54293a0936432913261326032436140319321a490a2903290b1308130213063b890b860b893b690b680b6b39642a54293a093a09264326032436140319321a490a2903290213063b821b890b860b8619890b680b642a5a093643261326032436140319321a49032908130213064b921b890b860b8619890b680b642a54293a09361326032436140319321a490a2903290b4808130213064b921b890b860b8b498619890b680b6a0934093a092613260324361403193218490a29032908130213090b860b890b680b68493649360324361403132906493a093a073a392a0924361932191b821b8619890b661324391813061302130a0b890b860b892b682b680b681b29132603232b0b280213060b892b682b680b670b360b3b263603232b0b130) = box11663_6_gram110_run160 :=
  run_from_eq row11663Orientation.signs 32 152 0x93b8b39621949342436193213290213063b821b890b8619893b690b680b6b39642a542939243643291326132603243619321a490a2903290b1308130213063b821b890b8619893b690b680b6b39642a54293a0936432913261326032436140319321a490a2903290b1308130213063b890b860b893b690b680b6b39642a54293a093a09264326032436140319321a490a2903290213063b821b890b860b8619890b680b642a5a093643261326032436140319321a49032908130213064b921b890b860b8619890b680b642a54293a09361326032436140319321a490a2903290b4808130213064b921b890b860b8b498619890b680b6a0934093a092613260324361403193218490a29032908130213090b860b890b680b68493649360324361403132906493a093a073a392a0924361932191b821b8619890b661324391813061302130a0b890b860b892b682b680b681b29132603232b0b280213060b892b682b680b670b360b3b263603232b0b130 box11663_6_gram110_run0_eq (run_from_eq row11663Orientation.signs 32 120 0x93b8b39621949342436193213290213063b821b890b8619893b690b680b6b39642a542939243643291326132603243619321a490a2903290b1308130213063b821b890b8619893b690b680b6b39642a54293a0936432913261326032436140319321a490a2903290b1308130213063b890b860b893b690b680b6b39642a54293a093a09264326032436140319321a490a2903290213063b821b890b860b8619890b680b642a5a093643261326032436140319321a49032908130213064b921b890b860b8619890b680b642a54293a09361326032436140319321a490a2903290b4808130213064b921b890b860b8b498619890b680b6a0934093a092613260324361403193218490a29032908130213090b860b890b680b68493649360324361403132906493a093a073a392a0924361 box11663_6_gram110_run32_eq (run_from_eq row11663Orientation.signs 32 88 0x93b8b39621949342436193213290213063b821b890b8619893b690b680b6b39642a542939243643291326132603243619321a490a2903290b1308130213063b821b890b8619893b690b680b6b39642a54293a0936432913261326032436140319321a490a2903290b1308130213063b890b860b893b690b680b6b39642a54293a093a09264326032436140319321a490a2903290213063b821b890b860b8619890b680b642a5a093643261326032436140319321a49032908130213064b921b890b860b8619890b680b642a54293a09361326032436140319321a490a2903290b4808130213064b921b890b860b8b498 box11663_6_gram110_run64_eq (run_from_eq row11663Orientation.signs 32 56 0x93b8b39621949342436193213290213063b821b890b8619893b690b680b6b39642a542939243643291326132603243619321a490a2903290b1308130213063b821b890b8619893b690b680b6b39642a54293a0936432913261326032436140319321a490a2903290b1308130213063b890b860b893b690b680b6b39642a54293a093a09264326032436140319321a490a2903290213063b821b890b860b8619890b680b642a5a0936432613260324361 box11663_6_gram110_run96_eq (run_from_eq row11663Orientation.signs 32 24 0x93b8b39621949342436193213290213063b821b890b8619893b690b680b6b39642a542939243643291326132603243619321a490a2903290b1308130213063b821b890b8619893b690b680b6b39642a54293a0936432913261326032436140319321a490a2903290b1308130213063b8 box11663_6_gram110_run128_eq (box11663_6_gram110_run160_eq)))))

private def box11663_6_gram110_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_6_gram110_run160 0 0 3 11 (90091158352884) false).map Grid.toRows)
private def box11663_6_gram110_left : Option (Grid 12) := box11663_6_gram110_leftRows.map Grid.ofRows
private theorem box11663_6_gram110_left_eq : splitChild? row11663Orientation.signs box11663_6_gram110_run160 0 0 3 11 (90091158352884) false = box11663_6_gram110_left := by decide +kernel

private def box11663_6_gram110_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_6_gram110_run160 0 0 3 11 (90091158352884) true).map Grid.toRows)
private def box11663_6_gram110_right : Option (Grid 12) := box11663_6_gram110_rightRows.map Grid.ofRows
private theorem box11663_6_gram110_right_eq : splitChild? row11663Orientation.signs box11663_6_gram110_run160 0 0 3 11 (90091158352884) true = box11663_6_gram110_right := by decide +kernel

private def box11663_6_gram111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_6_gram110_left.bind (run row11663Orientation.signs 5 0x90626032923121303210))).map Grid.toRows)
private def box11663_6_gram111_run0 : Option (Grid 12) := box11663_6_gram111_run0Rows.map Grid.ofRows
private theorem box11663_6_gram111_run0_eq : (box11663_6_gram110_left.bind (run row11663Orientation.signs 5 0x90626032923121303210)) = box11663_6_gram111_run0 := by decide +kernel

private theorem box11663_6_gram111_run : box11663_6_gram110_left.bind (run row11663Orientation.signs 5 0x90626032923121303210) = box11663_6_gram111_run0 :=
  box11663_6_gram111_run0_eq

def box11663_6_gram111 : Tree 12 := .close 5 0x90626032923121303210
private theorem box11663_6_gram111_checked : box11663_6_gram111.checkToFrom row11663Orientation.signs (fun _ => false) box11663_6_gram110_left = true :=
  Tree.checkToFrom_close_eq box11663_6_gram111_run (by decide +kernel)

private def box11663_6_gram112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_6_gram110_right.bind (run row11663Orientation.signs 5 0x90626032923121303210))).map Grid.toRows)
private def box11663_6_gram112_run0 : Option (Grid 12) := box11663_6_gram112_run0Rows.map Grid.ofRows
private theorem box11663_6_gram112_run0_eq : (box11663_6_gram110_right.bind (run row11663Orientation.signs 5 0x90626032923121303210)) = box11663_6_gram112_run0 := by decide +kernel

private theorem box11663_6_gram112_run : box11663_6_gram110_right.bind (run row11663Orientation.signs 5 0x90626032923121303210) = box11663_6_gram112_run0 :=
  box11663_6_gram112_run0_eq

def box11663_6_gram112 : Tree 12 := .close 5 0x90626032923121303210
private theorem box11663_6_gram112_checked : box11663_6_gram112.checkToFrom row11663Orientation.signs (fun _ => false) box11663_6_gram110_right = true :=
  Tree.checkToFrom_close_eq box11663_6_gram112_run (by decide +kernel)

def box11663_6_gram110 : Tree 12 := .split 184 0x93b8b39621949342436193213290213063b821b890b8619893b690b680b6b39642a542939243643291326132603243619321a490a2903290b1308130213063b821b890b8619893b690b680b6b39642a54293a0936432913261326032436140319321a490a2903290b1308130213063b890b860b893b690b680b6b39642a54293a093a09264326032436140319321a490a2903290213063b821b890b860b8619890b680b642a5a093643261326032436140319321a49032908130213064b921b890b860b8619890b680b642a54293a09361326032436140319321a490a2903290b4808130213064b921b890b860b8b498619890b680b6a0934093a092613260324361403193218490a29032908130213090b860b890b680b68493649360324361403132906493a093a073a392a0924361932191b821b8619890b661324391813061302130a0b890b860b892b682b680b681b29132603232b0b280213060b892b682b680b670b360b3b263603232b0b130 3 11 (90091158352884) box11663_6_gram111 box11663_6_gram112
private theorem box11663_6_gram110_checked : box11663_6_gram110.checkToFrom row11663Orientation.signs (fun _ => false) box11663_6_gram109_left = true :=
  Tree.checkToFrom_split_eq box11663_6_gram110_run box11663_6_gram110_left_eq box11663_6_gram110_right_eq box11663_6_gram111_checked box11663_6_gram112_checked

private def box11663_6_gram113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_6_gram109_right.bind (run row11663Orientation.signs 8 0x312032b821b882b6b26332b0b230b130))).map Grid.toRows)
private def box11663_6_gram113_run0 : Option (Grid 12) := box11663_6_gram113_run0Rows.map Grid.ofRows
private theorem box11663_6_gram113_run0_eq : (box11663_6_gram109_right.bind (run row11663Orientation.signs 8 0x312032b821b882b6b26332b0b230b130)) = box11663_6_gram113_run0 := by decide +kernel

private theorem box11663_6_gram113_run : box11663_6_gram109_right.bind (run row11663Orientation.signs 8 0x312032b821b882b6b26332b0b230b130) = box11663_6_gram113_run0 :=
  box11663_6_gram113_run0_eq

def box11663_6_gram113 : Tree 12 := .close 8 0x312032b821b882b6b26332b0b230b130
private theorem box11663_6_gram113_checked : box11663_6_gram113.checkToFrom row11663Orientation.signs (fun _ => false) box11663_6_gram109_right = true :=
  Tree.checkToFrom_close_eq box11663_6_gram113_run (by decide +kernel)

def box11663_6_gram109 : Tree 12 := .split 20 0xb063603264b996b8b89696b893b863b8b89696b893b6b89696b863b8b89696b8b89696b8b89696b8 0 11 (166902843193097) box11663_6_gram110 box11663_6_gram113
private theorem box11663_6_gram109_checked : box11663_6_gram109.checkToFrom row11663Orientation.signs (fun _ => false) box11663_6_gram107_right = true :=
  Tree.checkToFrom_split_eq box11663_6_gram109_run box11663_6_gram109_left_eq box11663_6_gram109_right_eq box11663_6_gram110_checked box11663_6_gram113_checked

def box11663_6_gram107 : Tree 12 := .split 9 0x93b8b89696b8b89696b8b89696b8b89696b8 3 11 (66641564686244) box11663_6_gram108 box11663_6_gram109
private theorem box11663_6_gram107_checked : box11663_6_gram107.checkToFrom row11663Orientation.signs (fun _ => false) box11663_6_gram93_right = true :=
  Tree.checkToFrom_split_eq box11663_6_gram107_run box11663_6_gram107_left_eq box11663_6_gram107_right_eq box11663_6_gram108_checked box11663_6_gram109_checked

def box11663_6_gram93 : Tree 12 := .split 1 0xb230 8 11 (-66641564686245) box11663_6_gram94 box11663_6_gram107
theorem box11663_6_gram93_checked : box11663_6_gram93.checkToFrom row11663Orientation.signs (fun _ => false) box11663_6_gram51_right = true :=
  Tree.checkToFrom_split_eq box11663_6_gram93_run box11663_6_gram93_left_eq box11663_6_gram93_right_eq box11663_6_gram94_checked box11663_6_gram107_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
